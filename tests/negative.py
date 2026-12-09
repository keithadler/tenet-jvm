#!/usr/bin/env python3
"""Mutation tests: take a valid export, damage it in one targeted way, and require that tenet-jvm rejects it.

    python3 tests/negative.py

The unmodified export must be accepted; every mutant must be rejected (exit code 1). A mutant that is
accepted is a soundness hole, a mutant that crashes (exit code other than 0 or 1) is a bug.
"""
import copy, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LAUNCHER = os.path.join(ROOT, "bin", "tenet-jvm")
SOURCE = os.path.join(HERE, "exports", "nat_add_comm.ndjson")


def load():
    return [json.loads(l) for l in open(SOURCE)]


def key(rec):
    return next(k for k in rec if k not in ("in", "il", "ie"))


def find(recs, kind):
    return [r for r in recs if key(r) == kind]


def inductive(recs, i):
    return find(recs, "inductive")[i]["inductive"]


def by_name(recs, which):
    """The inductive block containing a type whose first rec is the n-th recursor."""
    return find(recs, "inductive")[which]["inductive"]


# Each mutator edits the record list in place.
def thm_wrong_value(recs):
    # give a later theorem the proof of an earlier one (so the id is already defined)
    a, b = find(recs, "thm")[0]["thm"], find(recs, "thm")[1]["thm"]
    b["value"] = a["value"]

def thm_undeclared_universe(recs):
    for r in find(recs, "thm"):
        if r["thm"]["levelParams"]:
            r["thm"]["levelParams"] = []
            return
    raise SystemExit("no theorem with universe parameters in the source export")

def def_wrong_type(recs):
    ds = find(recs, "def")
    ds[1]["def"]["type"] = ds[0]["def"]["type"]

def rec_rules_swapped(recs):
    rules = inductive(recs, 0)["recs"][0]["rules"]
    rules[0]["rhs"], rules[1]["rhs"] = rules[1]["rhs"], rules[0]["rhs"]

def rec_rule_field_count(recs):
    inductive(recs, 0)["recs"][0]["rules"][1]["nfields"] = 2

def rec_wrong_type(recs):
    a, b = inductive(recs, 0)["recs"][0], inductive(recs, 1)["recs"][0]
    b["type"] = a["type"]

def rec_k_flag_flipped(recs):
    for r in find(recs, "inductive"):
        rec = r["inductive"]["recs"][0]
        rec["k"] = not rec["k"]
        return

def rec_k_flag_on_nat(recs):
    inductive(recs, 0)["recs"][0]["k"] = True

def ind_isrec_flipped(recs):
    t = inductive(recs, 0)["types"][0]
    t["isRec"] = not t["isRec"]

def ind_num_params(recs):
    t = inductive(recs, 1)["types"][0]
    t["numParams"] += 1

def ind_num_indices(recs):
    t = inductive(recs, 1)["types"][0]
    t["numIndices"] += 1

def ind_num_nested(recs):
    inductive(recs, 0)["types"][0]["numNested"] = 1

def ind_ctor_dropped_from_type(recs):
    inductive(recs, 0)["types"][0]["ctors"].pop()

def ctor_cidx(recs):
    inductive(recs, 0)["ctors"][1]["cidx"] = 0

def ctor_field_count(recs):
    inductive(recs, 0)["ctors"][1]["numFields"] = 0

def rec_extra_orphan(recs):
    blk = inductive(recs, 0)
    extra = copy.deepcopy(blk["recs"][0])
    first = next(i for i, r in enumerate(recs) if key(r) == "inductive")
    extra["name"] = [r["in"] for r in recs[:first] if "in" in r][-1]   # a name defined before the block
    extra["all"] = []
    blk["recs"].append(extra)


def ind_field_universe_too_big(recs):
    # Put HAdd.{u,v,w} in Sort 3 (Type 2) while its field hAdd : α → β → γ stays at level max u v w + 1,
    # which exceeds 3 for large u. The kernel must refuse the constructor ("too big"); a level comparison
    # that treats a constant left-hand side as "at least anything" accepts this.
    names = {}
    for r in recs:
        if "str" in r:
            names[r["in"]] = (names.get(r["str"]["pre"], "") + "." + r["str"]["str"]).lstrip(".")
    ex = {r["ie"]: r for r in recs if "ie" in r}
    nl = max(r["il"] for r in recs if "il" in r) + 1
    ne = max(ex) + 1
    blk_i = next(i for i, r in enumerate(recs) if key(r) == "inductive"
                 and any(names[t["name"]] == "HAdd" for t in r["inductive"]["types"]))
    t = next(t for t in recs[blk_i]["inductive"]["types"] if names[t["name"]] == "HAdd")
    # level 3 = succ (succ (succ 0)); level 0 is the implicit id 0
    new = [{"succ": 0, "il": nl}, {"succ": nl, "il": nl + 1}, {"succ": nl + 1, "il": nl + 2}, {"sort": nl + 2, "ie": ne}]
    # rebuild the Pi telescope of the type with the new Sort at its end
    chain, e = [], ex[t["type"]]
    while key(e) == "forallE":
        chain.append(e)
        e = ex[e["forallE"]["body"]]
    assert key(e) == "sort"
    body = ne
    for b in reversed(chain):
        ne += 1
        f = copy.deepcopy(b)
        f["ie"], f["forallE"]["body"] = ne, body
        new.append(f)
        body = ne
    t["type"] = body
    recs[blk_i:blk_i] = new


def ind_num_params_wraps_32_bits(recs):
    # numParams + 2^32 everywhere in one block: read modulo 2^32 this is the unmodified, valid block (lean4#16279)
    blk = inductive(recs, 1)
    for part in ("types", "ctors", "recs"):
        for d in blk[part]:
            d["numParams"] += 2 ** 32

def proj_index_wraps_32_bits(recs):
    # a projection index of idx + 2^32: read modulo 2^32 it is the valid projection it was
    for r in recs:
        if "proj" in r:
            r["proj"]["idx"] += 2 ** 32
            return
    raise SystemExit("no projection in the source export")


MUTANTS = [ind_num_params_wraps_32_bits, proj_index_wraps_32_bits, ind_field_universe_too_big, thm_wrong_value, thm_undeclared_universe, def_wrong_type, rec_rules_swapped, rec_rule_field_count, rec_wrong_type,
           rec_k_flag_flipped, rec_k_flag_on_nat, ind_isrec_flipped, ind_num_params, ind_num_indices, ind_num_nested,
           ind_ctor_dropped_from_type, ctor_cidx, ctor_field_count, rec_extra_orphan]


def run_file(path):
    p = subprocess.run([LAUNCHER, "--keep-going", path], capture_output=True, text=True, timeout=120)
    rejected = sorted(l.split(":")[0].split()[-1] for l in p.stdout.splitlines() if l.startswith("REJECTED"))
    return p.returncode, rejected, p.stdout


def as_version(name, old, new):
    """A copy of an export whose metadata claims another Lean version; returns its path."""
    text = open(os.path.join(HERE, "exports", name)).read()
    stamp = '"version":"%s"}}}' % old
    assert text.count(stamp) == 1, f"{name}: expected one Lean version stamp {old}"
    f = tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False)
    f.write(text.replace(stamp, '"version":"%s"}}}' % new))
    f.close()
    return f.name


# Which rules apply depends on the Lean that wrote the export (Lean 4.37 changed three; see docs/divergences.md).
# Each row: export, the version it is presented as (None: as written), the declarations that must be rejected.
# Lean's own kernel, 4.36.0 and 4.37.0-rc1, gives these verdicts on the same files.
VERSIONED = [
    ("eta437.ndjson", None, []),
    ("eta437.ndjson", ("4.37.0-rc1", "4.36.0"), ["Eta437.andMajor", "Eta437.partialCtor"]),
    ("acc436.ndjson", None, []),
    ("acc436.ndjson", ("4.36.0", "4.37.0"), ["Acc436.accReduces"]),
    ("partial_constructor_eta.ndjson", None, ["Eta437.boxEta"]),
    ("partial_constructor_eta.ndjson", ("4.37.0-rc1", "4.36.0"), ["Eta437.andMajor", "Eta437.boxEta", "Eta437.partialCtor"]),
]

VERSIONS = {
    "4.37.0-rc1": True, "4.37.0": True, "v4.37.1": True, "4.38.0-rc1": True, "5.0.0": True,
    "4.37.0-nightly-2026-10-21": True, "4.38.0-nightly-2026-11-20": True,
    "4.37.0-nightly-2026-10-20": False, "4.36.0": False, "4.36.0-rc2": False, "4.35.0": False, "4.12.0": False,
    "n/a": False, "garbage": False, "": False,
}


def version_checks():
    bad = 0
    for name, ver, expect in VERSIONED:
        path = as_version(name, *ver) if ver else os.path.join(HERE, "exports", name)
        try:
            code, rejected, _ = run_file(path)
        finally:
            if ver:
                os.unlink(path)
        good = rejected == sorted(expect) and code == (1 if expect else 0)
        shown = f"as Lean {ver[1]}" if ver else "as written"
        print(f"{'ok' if good else 'WRONG':8} {name} {shown}: rejected {rejected or 'nothing'}")
        bad += not good
    java = os.environ.get("JAVA", "java")
    out = subprocess.run([java, "-cp", os.path.join(ROOT, "out"), "tenet.LeanVersion", *VERSIONS], capture_output=True, text=True).stdout.split()
    good = out == [str(v).lower() for v in VERSIONS.values()]
    print(f"{'ok' if good else 'WRONG':8} LeanVersion.kernelHasEta437 on {len(VERSIONS)} version strings")
    bad += not good
    # An inductive whose constructor has a loose bound variable; the reason matters, since the file has no recursors
    # and would be rejected for that alone.
    code, _, out = run_file(os.path.join(HERE, "exports", "loose_bvar_inductive.ndjson"))
    good = code == 1 and "constructor type has free variables: T.mk" in out
    print(f"{'ok' if good else 'WRONG':8} loose_bvar_inductive.ndjson is rejected for the loose bound variable")
    bad += not good
    return bad


def run(recs):
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False) as f:
        for r in recs:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")
        path = f.name
    try:
        p = subprocess.run([LAUNCHER, path], capture_output=True, text=True, timeout=120)
        return p.returncode, p.stdout
    finally:
        os.unlink(path)


def run_text(text):
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False) as f:
        f.write(text)
        path = f.name
    try:
        return subprocess.run([LAUNCHER, path], capture_output=True, text=True, timeout=120).returncode
    finally:
        os.unlink(path)


def input_checks():
    """Things that are not exports at all must not be accepted as empty exports."""
    good = open(SOURCE).read()
    first = good.split("\n", 1)[0]
    cases = {
        "empty file": "",
        "blank lines only": "\n\n",
        "no metadata record": good.split("\n", 1)[1],
        "wrong format major version": good.replace('"format":{"version":"3.1.0"}', '"format":{"version":"9.0.0"}', 1),
        "garbage": "this is not json\n",
        "truncated mid-line": good[: len(good) // 2],
    }
    bad = 0
    for name, text in cases.items():
        code = run_text(text)
        verdict = "ok" if code == 1 else f"ACCEPTED({code})" if code == 0 else f"CRASH({code})"
        print(f"{verdict:8} input: {name}")
        bad += code != 1
    # A format newer than the checker reads is declined (2): no verdict, rather than one under the wrong rules.
    for version in ("3.2.0", "3.10.0", "3.2"):
        code = run_text(good.replace('"format":{"version":"3.1.0"}', '"format":{"version":"%s"}' % version, 1))
        print(f"{'ok' if code == 2 else f'WRONG({code})':8} declined: format {version}")
        bad += code != 2
    return bad


# Exports that must be accepted: each one is a declaration an earlier version of the checker wrongly rejected.
POSITIVE = {
    "copy_potential.ndjson": "structure in Type (u+1) with a Nat field: u+2 >= 1 (navier-stokes-euler, arena)",
    "nat_shift_huge.ndjson": "Nat.shiftLeft 0 and Nat.shiftRight 42 by 2^64 reduce to 0 (arena bugs/nat-shift-huge)",
}


def nested_ctor_checks():
    """Ignored nested constructor arguments must be typechecked in ctor scope (not dropped unseen)."""
    def build(variant):
        recs = [{"meta": {"format": {"version": "3.1.0"}, "lean": {"version": "4.36.0"}}}]
        names, exprs, lvls = {}, {}, {}

        def nm(s):
            if s in names:
                return names[s]
            if "." in s:
                pre_s, leaf = s.rsplit(".", 1)
                pre = nm(pre_s)
            else:
                pre, leaf = 0, s
            i = len(names) + 1
            names[s] = i
            recs.append({"in": i, "str": {"pre": pre, "str": leaf}})
            return i

        def ex(k, v):
            key_t = (k, json.dumps(v, sort_keys=True))
            if key_t not in exprs:
                i = len(exprs)
                exprs[key_t] = i
                recs.append({"ie": i, k: v})
            return exprs[key_t]

        l1 = 1
        recs.append({"il": l1, "succ": 0})
        u_nm = nm("u")
        lu = 2
        recs.append({"il": lu, "param": u_nm})
        sort0 = ex("sort", 0)
        sort1 = ex("sort", l1)
        sortu = ex("sort", lu)
        A = nm("A")
        B = nm("B")
        a_nm = nm("a")
        t_nm = nm("t")
        motive = nm("motive")
        m1 = nm("motive_1")
        m2 = nm("motive_2")
        ih = nm("ih")
        bvar0 = ex("bvar", 0)
        bvar1 = ex("bvar", 1)
        bvar2 = ex("bvar", 2)
        bvar3 = ex("bvar", 3)
        bvar4 = ex("bvar", 4)
        bvar5 = ex("bvar", 5)

        if variant == "honest_ctor":
            Box = nm("Box")
            Box_mk = nm("Box.mk")
            Box_rec = nm("Box.rec")
            Box_c = ex("const", {"name": Box, "us": []})
            box_ty = ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": sort1, "name": a_nm, "type": bvar0}), "name": A, "type": sort1})
            box_mk_ty = ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "implicit", "body": ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar1, "fn": Box_c})}), "name": a_nm, "type": bvar0}), "name": A, "type": sort1})
            box_target = ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar1, "fn": Box_c})})
            box_mk_c = ex("const", {"name": Box_mk, "us": []})
            box_mk_app = ex("app", {"arg": bvar1, "fn": ex("app", {"arg": bvar2, "fn": box_mk_c})})
            box_motive_ty = ex("forallE", {"binderInfo": "default", "body": sortu, "name": t_nm, "type": box_target})
            box_rec_ty = ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": bvar2}), "name": t_nm, "type": ex("app", {"arg": bvar2, "fn": ex("app", {"arg": bvar3, "fn": Box_c})})}), "name": nm("mk"), "type": ex("app", {"arg": box_mk_app, "fn": bvar0})}), "name": motive, "type": box_motive_ty}), "name": a_nm, "type": bvar0}), "name": A, "type": sort1})
            box_rec_rhs = ex("lam", {"binderInfo": "implicit", "body": ex("lam", {"binderInfo": "implicit", "body": ex("lam", {"binderInfo": "implicit", "body": ex("lam", {"binderInfo": "default", "body": bvar0, "name": nm("mk"), "type": ex("app", {"arg": box_mk_app, "fn": bvar0})}), "name": motive, "type": box_motive_ty}), "name": a_nm, "type": bvar0}), "name": A, "type": sort1})
            recs.append({"inductive": {"types": [{"all": [Box], "ctors": [Box_mk], "isRec": False, "isReflexive": False, "isUnsafe": False, "levelParams": [], "name": Box, "numIndices": 0, "numNested": 0, "numParams": 2, "type": box_ty}], "ctors": [{"cidx": 0, "induct": Box, "isUnsafe": False, "levelParams": [], "name": Box_mk, "numFields": 0, "numParams": 2, "type": box_mk_ty}], "recs": [{"all": [Box], "isUnsafe": False, "k": False, "levelParams": [u_nm], "name": Box_rec, "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 2, "rules": [{"ctor": Box_mk, "nfields": 0, "rhs": box_rec_rhs}], "type": box_rec_ty}]}})

            E = nm("E")
            E_base = nm("E.base")
            E_mk = nm("E.mk")
            E_rec = nm("E.rec")
            E_rec1 = nm("E.rec_1")
            E_c = ex("const", {"name": E, "us": []})
            E_base_c = ex("const", {"name": E_base, "us": []})
            box_E_base = ex("app", {"arg": E_base_c, "fn": ex("app", {"arg": E_c, "fn": Box_c})})
            e_mk_ty = ex("forallE", {"binderInfo": "default", "body": E_c, "name": nm("x"), "type": box_E_base})
            m1_ty = ex("forallE", {"binderInfo": "default", "body": sortu, "name": t_nm, "type": E_c})
            m2_ty = ex("forallE", {"binderInfo": "default", "body": sortu, "name": t_nm, "type": box_E_base})
            minor_base_ty = ex("app", {"arg": E_base_c, "fn": bvar1})
            box_mk_E_base = ex("app", {"arg": E_base_c, "fn": ex("app", {"arg": E_c, "fn": box_mk_c})})
            minor_mk2_ty = ex("app", {"arg": box_mk_E_base, "fn": bvar2})
            minor_mk1_ty = ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": ex("app", {"arg": bvar1, "fn": ex("const", {"name": E_mk, "us": []})}), "fn": bvar4}), "name": ih, "type": ex("app", {"arg": bvar0, "fn": bvar2})}), "name": nm("x"), "type": box_E_base})

            def wrap_rec(is_pi, tail):
                f = "forallE" if is_pi else "lam"
                i0 = "implicit" if is_pi else "default"
                t4 = ex(f, {"binderInfo": "default", "body": tail, "name": nm("mk_1"), "type": minor_mk2_ty})
                t3 = ex(f, {"binderInfo": "default", "body": t4, "name": nm("mk"), "type": minor_mk1_ty})
                t2 = ex(f, {"binderInfo": "default", "body": t3, "name": nm("base"), "type": minor_base_ty})
                t1 = ex(f, {"binderInfo": i0, "body": t2, "name": m2, "type": m2_ty})
                return ex(f, {"binderInfo": i0, "body": t1, "name": m1, "type": m1_ty})

            e_rec_ty = wrap_rec(True, ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": ex("bvar", 5)}), "name": t_nm, "type": E_c}))
            e_rec1_ty = wrap_rec(True, ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": ex("bvar", 4)}), "name": t_nm, "type": box_E_base}))
            e_rec_base_rhs = wrap_rec(False, bvar2)
            e_rec_mk_rhs = wrap_rec(False, ex("lam", {"binderInfo": "default", "body": ex("app", {"arg": ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar1, "fn": ex("app", {"arg": bvar2, "fn": ex("app", {"arg": bvar3, "fn": ex("app", {"arg": bvar4, "fn": ex("app", {"arg": bvar5, "fn": ex("const", {"name": E_rec1, "us": [lu]})})})})})})}), "fn": ex("app", {"arg": bvar0, "fn": bvar2})}), "name": nm("x"), "type": box_E_base}))
            e_rec1_rhs = wrap_rec(False, bvar0)
            recs.append({"inductive": {
                "types": [{"all": [E], "ctors": [E_base, E_mk], "isRec": True, "isReflexive": False, "isUnsafe": False, "levelParams": [], "name": E, "numIndices": 0, "numNested": 1, "numParams": 0, "type": sort1}],
                "ctors": [
                    {"cidx": 0, "induct": E, "isUnsafe": False, "levelParams": [], "name": E_base, "numFields": 0, "numParams": 0, "type": E_c},
                    {"cidx": 1, "induct": E, "isUnsafe": False, "levelParams": [], "name": E_mk, "numFields": 1, "numParams": 0, "type": e_mk_ty},
                ],
                "recs": [
                    {"all": [E], "isUnsafe": False, "k": False, "levelParams": [u_nm], "name": E_rec, "numIndices": 0, "numMinors": 3, "numMotives": 2, "numParams": 0, "rules": [{"ctor": E_base, "nfields": 0, "rhs": e_rec_base_rhs}, {"ctor": E_mk, "nfields": 1, "rhs": e_rec_mk_rhs}], "type": e_rec_ty},
                    {"all": [E], "isUnsafe": False, "k": False, "levelParams": [u_nm], "name": E_rec1, "numIndices": 0, "numMinors": 3, "numMotives": 2, "numParams": 0, "rules": [{"ctor": Box_mk, "nfields": 0, "rhs": e_rec1_rhs}], "type": e_rec1_ty},
                ],
            }})
            return recs

        Ign = nm("Ign")
        Ign_mk = nm("Ign.mk")
        Ign_rec = nm("Ign.rec")
        Ign_c = ex("const", {"name": Ign, "us": []})
        ign_ty = ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": sort1, "name": B, "type": sort1}), "name": A, "type": sort1})
        ign_target = ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar1, "fn": Ign_c})})
        ign_mk_c = ex("const", {"name": Ign_mk, "us": []})
        ign_mk_ty = ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar1, "fn": ex("app", {"arg": bvar2, "fn": Ign_c})}), "name": nm("b"), "type": bvar0}), "name": B, "type": sort1}), "name": A, "type": sort1})
        ign_motive_ty = ex("forallE", {"binderInfo": "default", "body": sortu, "name": t_nm, "type": ign_target})
        ign_mk_b_app = ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar2, "fn": ex("app", {"arg": bvar3, "fn": ign_mk_c})})})
        ign_minor_ty = ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": ign_mk_b_app, "fn": bvar1}), "name": nm("b"), "type": bvar1})
        ign_rec_ty = ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "implicit", "body": ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": bvar2}), "name": t_nm, "type": ex("app", {"arg": bvar2, "fn": ex("app", {"arg": bvar3, "fn": Ign_c})})}), "name": nm("mk"), "type": ign_minor_ty}), "name": motive, "type": ign_motive_ty}), "name": B, "type": sort1}), "name": A, "type": sort1})
        ign_rec_rhs = ex("lam", {"binderInfo": "implicit", "body": ex("lam", {"binderInfo": "implicit", "body": ex("lam", {"binderInfo": "implicit", "body": ex("lam", {"binderInfo": "default", "body": ex("lam", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": bvar1}), "name": nm("b"), "type": bvar2}), "name": nm("mk"), "type": ign_minor_ty}), "name": motive, "type": ign_motive_ty}), "name": B, "type": sort1}), "name": A, "type": sort1})
        recs.append({"inductive": {"types": [{"all": [Ign], "ctors": [Ign_mk], "isRec": False, "isReflexive": False, "isUnsafe": False, "levelParams": [], "name": Ign, "numIndices": 0, "numNested": 0, "numParams": 2, "type": ign_ty}], "ctors": [{"cidx": 0, "induct": Ign, "isUnsafe": False, "levelParams": [], "name": Ign_mk, "numFields": 1, "numParams": 2, "type": ign_mk_ty}], "recs": [{"all": [Ign], "isUnsafe": False, "k": False, "levelParams": [u_nm], "name": Ign_rec, "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 2, "rules": [{"ctor": Ign_mk, "nfields": 1, "rhs": ign_rec_rhs}], "type": ign_rec_ty}]}})

        T = nm("T")
        T_leaf = nm("T.leaf")
        T_node = nm("T.node")
        T_rec = nm("T.rec")
        T_rec1 = nm("T.rec_1")
        T_c = ex("const", {"name": T, "us": []})
        ignored_arg = {
            "honest_param": T_c,
            "ill_typed_param": ex("const", {"name": T_leaf, "us": []}),
            "rec_in_param": ex("const", {"name": T_rec, "us": [0]}),
        }[variant]
        ign_T = ex("app", {"arg": T_c, "fn": ex("app", {"arg": ignored_arg, "fn": Ign_c})})
        t_node_ty = ex("forallE", {"binderInfo": "default", "body": T_c, "name": nm("x"), "type": ign_T})
        m1_ty = ex("forallE", {"binderInfo": "default", "body": sortu, "name": t_nm, "type": T_c})
        m2_ty = ex("forallE", {"binderInfo": "default", "body": sortu, "name": t_nm, "type": ign_T})
        minor_leaf_ty = ex("app", {"arg": ex("const", {"name": T_leaf, "us": []}), "fn": bvar1})
        minor_node_ty = ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": ex("app", {"arg": bvar1, "fn": ex("const", {"name": T_node, "us": []})}), "fn": bvar4}), "name": ih, "type": ex("app", {"arg": bvar0, "fn": bvar2})}), "name": nm("x"), "type": ign_T})
        minor_mk2_ty = ex("forallE", {"binderInfo": "default", "body": ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": ex("app", {"arg": bvar1, "fn": ex("app", {"arg": T_c, "fn": ex("app", {"arg": ignored_arg, "fn": ign_mk_c})})}), "fn": bvar4}), "name": ih, "type": ex("app", {"arg": bvar0, "fn": bvar4})}), "name": nm("b"), "type": T_c})

        def wrap_t_rec(is_pi, tail):
            f = "forallE" if is_pi else "lam"
            i0 = "implicit" if is_pi else "default"
            t4 = ex(f, {"binderInfo": "default", "body": tail, "name": nm("mk"), "type": minor_mk2_ty})
            t3 = ex(f, {"binderInfo": "default", "body": t4, "name": nm("node"), "type": minor_node_ty})
            t2 = ex(f, {"binderInfo": "default", "body": t3, "name": nm("leaf"), "type": minor_leaf_ty})
            t1 = ex(f, {"binderInfo": i0, "body": t2, "name": m2, "type": m2_ty})
            return ex(f, {"binderInfo": i0, "body": t1, "name": m1, "type": m1_ty})

        t_rec_ty = wrap_t_rec(True, ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": ex("bvar", 5)}), "name": t_nm, "type": T_c}))
        t_rec1_ty = wrap_t_rec(True, ex("forallE", {"binderInfo": "default", "body": ex("app", {"arg": bvar0, "fn": ex("bvar", 4)}), "name": t_nm, "type": ign_T}))
        t_rec_leaf_rhs = wrap_t_rec(False, bvar2)
        t_rec_node_rhs = wrap_t_rec(False, ex("lam", {"binderInfo": "default", "body": ex("app", {"arg": ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar1, "fn": ex("app", {"arg": bvar2, "fn": ex("app", {"arg": bvar3, "fn": ex("app", {"arg": bvar4, "fn": ex("app", {"arg": bvar5, "fn": ex("const", {"name": T_rec1, "us": [lu]})})})})})})}), "fn": ex("app", {"arg": bvar0, "fn": bvar2})}), "name": nm("x"), "type": ign_T}))
        t_rec1_rhs = wrap_t_rec(False, ex("lam", {"binderInfo": "default", "body": ex("app", {"arg": ex("app", {"arg": bvar0, "fn": ex("app", {"arg": bvar1, "fn": ex("app", {"arg": bvar2, "fn": ex("app", {"arg": bvar3, "fn": ex("app", {"arg": bvar4, "fn": ex("app", {"arg": bvar5, "fn": ex("const", {"name": T_rec, "us": [lu]})})})})})})}), "fn": ex("app", {"arg": bvar0, "fn": bvar1})}), "name": nm("b"), "type": T_c}))
        recs.append({"inductive": {
            "types": [{"all": [T], "ctors": [T_leaf, T_node], "isRec": True, "isReflexive": False, "isUnsafe": False, "levelParams": [], "name": T, "numIndices": 0, "numNested": 1, "numParams": 0, "type": sort1}],
            "ctors": [
                {"cidx": 0, "induct": T, "isUnsafe": False, "levelParams": [], "name": T_leaf, "numFields": 0, "numParams": 0, "type": T_c},
                {"cidx": 1, "induct": T, "isUnsafe": False, "levelParams": [], "name": T_node, "numFields": 1, "numParams": 0, "type": t_node_ty},
            ],
            "recs": [
                {"all": [T], "isUnsafe": False, "k": False, "levelParams": [u_nm], "name": T_rec, "numIndices": 0, "numMinors": 3, "numMotives": 2, "numParams": 0, "rules": [{"ctor": T_leaf, "nfields": 0, "rhs": t_rec_leaf_rhs}, {"ctor": T_node, "nfields": 1, "rhs": t_rec_node_rhs}], "type": t_rec_ty},
                {"all": [T], "isUnsafe": False, "k": False, "levelParams": [u_nm], "name": T_rec1, "numIndices": 0, "numMinors": 3, "numMotives": 2, "numParams": 0, "rules": [{"ctor": Ign_mk, "nfields": 1, "rhs": t_rec1_rhs}], "type": t_rec1_ty},
            ],
        }})
        return recs

    bad = 0
    cases = [
        ("honest_ctor", "nested: honest earlier ctor in ignored param", 0, None),
        ("honest_param", "nested: honest type in ignored param", 0, None),
        ("ill_typed_param", "nested: ill-typed term in ignored param", 1, "REJECTED inductive T:"),
        ("rec_in_param", "nested: T.rec in ignored param", 1, "unknown constant T.rec"),
    ]
    for variant, label, want, expect_msg in cases:
        code, out = run(build(variant))
        ok = code == want and (expect_msg is None or expect_msg in out)
        reason = "" if ok else "  " + out.strip()[:120]
        print(f"{'ok' if ok else f'WRONG({code})':8} {label}{reason}")
        bad += not ok
    return bad


def main():
    bad = 0
    code, out = run(load())
    print(f"{'ok' if code == 0 else 'FAIL':5} unmodified export is accepted")
    bad += code != 0
    for name, why in POSITIVE.items():
        code = subprocess.run([LAUNCHER, os.path.join(HERE, "exports", name)], capture_output=True, text=True, timeout=120).returncode
        print(f"{'ok' if code == 0 else f'REJECTED({code})':8} accepted: {name}  ({why})")
        bad += code != 0
    for m in MUTANTS:
        recs = load()
        m(recs)
        code, out = run(recs)
        verdict = {1: "ok", 0: "ACCEPTED"}.get(code, f"CRASH({code})")
        reason = next((l for l in out.splitlines() if l.startswith("REJECTED")), "")[:110]
        print(f"{verdict:8} {m.__name__:30} {reason}")
        bad += code != 1
    bad += input_checks()
    bad += version_checks()
    bad += nested_ctor_checks()
    print(f"\n{len(MUTANTS)} mutants, {len(POSITIVE)} must-accept exports, 6 malformed inputs, {len(VERSIONED) + 2} version/closedness and 4 nested ctor checks, {bad} problem(s)")
    sys.exit(1 if bad else 0)


main()
