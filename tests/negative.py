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


def run(recs, extra_env=None):
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False) as f:
        for r in recs:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")
        path = f.name
    try:
        env = None
        if extra_env:
            env = os.environ.copy()
            env.update(extra_env)
        p = subprocess.run([LAUNCHER, path], capture_output=True, text=True, timeout=120, env=env)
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


class ExportBuilder:
    """Minimal NDJSON 3.1.0 builder starting either empty or from a Nat+Eq prelude."""

    def __init__(self, with_nat_eq=True):
        if with_nat_eq:
            self.recs = load()[:101]
            self.names = {"Nat": 1, "Nat.zero": 2, "Nat.succ": 3, "u": 6, "Eq": 12, "Eq.refl": 20}
            self.nid, self.lid, self.eid = 23, 4, 73
            self.nat = 1
            self.zero = 6
            self.prop = 37
            self.type0 = 0
            self.lzero = 0
            self.lone = 1
        else:
            self.recs = [load()[0]]
            self.names = {}
            self.nid, self.lid, self.eid = 1, 1, 0
            self.lzero = 0
            self.lone = self.level_succ(0)
            self.prop = self.sort(self.lzero)
            self.type0 = self.sort(self.lone)

    def name(self, dotted):
        if dotted in self.names:
            return self.names[dotted]
        pre = 0
        acc = []
        for part in dotted.split("."):
            acc.append(part)
            key_name = ".".join(acc)
            if key_name not in self.names:
                i = self.nid
                self.nid += 1
                self.recs.append({"in": i, "str": {"pre": pre, "str": part}})
                self.names[key_name] = i
            pre = self.names[key_name]
        return pre

    def level_param(self, n):
        i = self.lid
        self.lid += 1
        self.recs.append({"il": i, "param": self.name(n)})
        return i

    def level_succ(self, l):
        i = self.lid
        self.lid += 1
        self.recs.append({"il": i, "succ": l})
        return i

    def emit_expr(self, body):
        i = self.eid
        self.eid += 1
        body["ie"] = i
        self.recs.append(body)
        return i

    def bvar(self, idx):
        return self.emit_expr({"bvar": idx})

    def sort(self, l):
        return self.emit_expr({"sort": l})

    def cnst(self, dotted, us=()):
        return self.emit_expr({"const": {"name": self.name(dotted), "us": list(us)}})

    def app(self, fn, arg):
        return self.emit_expr({"app": {"fn": fn, "arg": arg}})

    def apps(self, fn, *args):
        for a in args:
            fn = self.app(fn, a)
        return fn

    def lam(self, nm, ty, body, info="default"):
        return self.emit_expr({"lam": {"binderInfo": info, "body": body, "name": self.name(nm), "type": ty}})

    def pi(self, nm, ty, body, info="default"):
        return self.emit_expr({"forallE": {"binderInfo": info, "body": body, "name": self.name(nm), "type": ty}})

    def nat_lit(self, n):
        return self.emit_expr({"natVal": str(n)})

    def str_lit(self, s):
        return self.emit_expr({"strVal": s})

    def axiom(self, dotted, ty, lps=()):
        n = self.name(dotted)
        self.recs.append({"axiom": {"isUnsafe": False, "levelParams": [self.name(p) for p in lps], "name": n, "type": ty}})

    def defn(self, dotted, ty, val):
        n = self.name(dotted)
        self.recs.append({"def": {"all": [n], "hints": {"regular": 1}, "levelParams": [], "name": n, "safety": "safe", "type": ty, "value": val}})

    def thm(self, dotted, ty, val):
        n = self.name(dotted)
        self.recs.append({"thm": {"all": [n], "levelParams": [], "name": n, "type": ty, "value": val}})

    def empty_inductive(self, dotted, sort_expr):
        n = self.name(dotted)
        u = self.name("u")
        lu = self.level_param("u")
        sort_u = self.sort(lu)
        rec = self.name(dotted + ".rec")
        self_e = self.cnst(dotted)
        motive_ty = self.pi("x", self_e, sort_u)
        motive_x = self.app(self.bvar(1), self.bvar(0))
        rec_ty = self.pi("motive", motive_ty, self.pi("t", self_e, motive_x), "implicit")
        self.recs.append({"inductive": {
            "ctors": [],
            "recs": [{"all": [n], "isUnsafe": False, "k": False, "levelParams": [u], "name": rec,
                      "numIndices": 0, "numMinors": 0, "numMotives": 1, "numParams": 0, "rules": [], "type": rec_ty}],
            "types": [{"all": [n], "ctors": [], "isRec": False, "isReflexive": False, "isUnsafe": False,
                       "levelParams": [], "name": n, "numIndices": 0, "numNested": 0, "numParams": 0, "type": sort_expr}],
        }})

    def eq_refl(self, ty, u_lvl, lhs, rhs):
        eq_ty = self.apps(self.cnst("Eq", [u_lvl]), ty, lhs, rhs)
        refl = self.apps(self.cnst("Eq.refl", [u_lvl]), ty, rhs)
        return eq_ty, refl


def primitive_checks():
    bad = 0
    total = 0

    def check(label, recs, want, extra_env=None):
        nonlocal bad, total
        total += 1
        code, out = run(recs, extra_env=extra_env)
        ok = code == want
        reason = "" if ok else "  " + next((l for l in out.splitlines() if l.startswith("REJECTED") or l.startswith("ERROR")), out.strip())[:140]
        print(f"{'ok' if ok else f'WRONG({code})':8} {label}{reason}")
        bad += not ok

    # 1. Nat.log2 is not natively reduced by Lean's kernel (arena bugs/nat-log2-not-native).
    for suffix, lhs_arg, rhs_val, want in [
        ("honest", 8, 0, 0),
        ("forged", 8, 3, 1),
    ]:
        b = ExportBuilder()
        b.defn("Nat.log2", b.pi("_", b.nat, b.nat), b.lam("n", b.nat, b.zero))
        ty, pf = b.eq_refl(b.nat, b.lone, b.app(b.cnst("Nat.log2"), b.nat_lit(lhs_arg)), b.nat_lit(rhs_val))
        b.thm("check", ty, pf)
        check(f"prim: Nat.log2 {suffix}", b.recs, want)

    # 2. Numeric literals require genuine Nat (Nat := False cannot typecheck `3 : False`).
    b = ExportBuilder(with_nat_eq=False)
    b.empty_inductive("False", b.prop)
    b.defn("Nat", b.prop, b.cnst("False"))
    b.defn("boom", b.cnst("False"), b.nat_lit(3))
    check("prim: forged Nat literal type rejected", b.recs, 1)
    check("prim: forged Nat literal accepted with TENET_NO_PRIMITIVE_CHECK=1", b.recs, 0, {"TENET_NO_PRIMITIVE_CHECK": "1"})

    # 3. Native Nat ops validate equations (Nat.add := fun a _ => a) and sampled ops (Nat.div := fun _ _ => 17).
    for op_name, ret_idx, true_rhs, fake_rhs in [
        ("Nat.add", 1, 2, 4),   # returns first arg a (de Bruijn 1)
        ("Nat.div", None, 17, 3),
    ]:
        for rhs, want_normal, want_unchecked, tag in [
            (true_rhs, 0, 1, "honest"),
            (fake_rhs, 1, 0, "forged"),
        ]:
            b = ExportBuilder()
            body = b.bvar(ret_idx) if ret_idx is not None else b.nat_lit(17)
            b.defn(op_name, b.pi("_", b.nat, b.pi("_", b.nat, b.nat)),
                   b.lam("a", b.nat, b.lam("b", b.nat, body)))
            arg0, arg1 = (2, 2) if op_name == "Nat.add" else (17, 5)
            ty, pf = b.eq_refl(b.nat, b.lone, b.apps(b.cnst(op_name), b.nat_lit(arg0), b.nat_lit(arg1)), b.nat_lit(rhs))
            b.thm("check", ty, pf)
            check(f"prim: {op_name} {tag}", b.recs, want_normal)
            check(f"prim: {op_name} {tag} with TENET_NO_PRIMITIVE_CHECK=1", b.recs, want_unchecked, {"TENET_NO_PRIMITIVE_CHECK": "1"})

    # 4. Native Nat predicates returning Bool validate against Bool.true/Bool.false.
    for rhs_name, want_normal, want_unchecked, tag in [
        ("Bool.true", 0, 1, "honest"),
        ("Bool.false", 1, 0, "forged"),
    ]:
        b = ExportBuilder()
        b.axiom("Bool", b.type0)
        bool_e = b.cnst("Bool")
        b.axiom("Bool.true", bool_e)
        b.axiom("Bool.false", bool_e)
        b.defn("Nat.beq", b.pi("_", b.nat, b.pi("_", b.nat, bool_e)),
               b.lam("a", b.nat, b.lam("b", b.nat, b.cnst("Bool.true"))))
        ty, pf = b.eq_refl(bool_e, b.lone, b.apps(b.cnst("Nat.beq"), b.nat_lit(0), b.nat_lit(1)), b.cnst(rhs_name))
        b.thm("check", ty, pf)
        check(f"prim: Nat.beq {tag}", b.recs, want_normal)
        check(f"prim: Nat.beq {tag} with TENET_NO_PRIMITIVE_CHECK=1", b.recs, want_unchecked, {"TENET_NO_PRIMITIVE_CHECK": "1"})

    # 5. String literals validate String and expansion constants (Char.ofNat, List, String.ofList).
    for honest_char, forge_string_prop, want_normal, want_unchecked, label in [
        (True, False, 0, 0, "honest String literal"),
        (False, False, 1, 0, "forged Char.ofNat"),
        (True, True, 1, 0, "forged String := False"),
    ]:
        b = ExportBuilder()
        if forge_string_prop:
            b.empty_inductive("False", b.prop)
            b.defn("String", b.prop, b.cnst("False"))
            b.defn("boom", b.cnst("False"), b.str_lit("ab"))
        else:
            b.axiom("Char", b.type0)
            char_e = b.cnst("Char")
            b.axiom("Char.ofNat", b.pi("_", b.nat if honest_char else char_e, char_e))
            u = "su"
            lu = b.level_param(u)
            type_u = b.sort(b.level_succ(lu))
            b.axiom("List", b.pi("_", type_u, type_u), [u])
            list_a = b.app(b.cnst("List", [lu]), b.bvar(0))
            b.axiom("List.nil", b.pi("a", type_u, list_a, "implicit"), [u])
            b.axiom("List.cons", b.pi("a", type_u, b.pi("_", b.bvar(0), b.pi("_", b.app(b.cnst("List", [lu]), b.bvar(1)), b.app(b.cnst("List", [lu]), b.bvar(2)))), "implicit"), [u])
            b.empty_inductive("String", b.type0)
            str_e = b.cnst("String")
            list_char = b.app(b.cnst("List", [b.lzero]), char_e)
            b.axiom("String.ofList", b.pi("_", list_char, str_e))
            b.defn("s", str_e, b.str_lit("ab"))
        check(f"prim: {label}", b.recs, want_normal)
        if not honest_char or forge_string_prop:
            check(f"prim: {label} with TENET_NO_PRIMITIVE_CHECK=1", b.recs, want_unchecked, {"TENET_NO_PRIMITIVE_CHECK": "1"})

    # 6. Spoofed optParam cannot pass a non-defeq binder off as stripped in InductiveChecker.
    for honest_opt, want_opt, tag in [
        (True, 0, "honest"),
        (False, 1, "hostile"),
    ]:
        b = ExportBuilder(with_nat_eq=False)
        b.axiom("A", b.type0)
        b.axiom("B", b.type0)
        b.axiom("dflt", b.cnst("A"))
        opt_ty = b.pi("a", b.type0, b.pi("_", b.bvar(0), b.type0))
        opt_val = b.lam("a", b.type0, b.lam("d", b.bvar(0), b.bvar(1) if honest_opt else b.cnst("B")))
        b.defn("optParam", opt_ty, opt_val)
        wrapped = b.apps(b.cnst("optParam"), b.cnst("A"), b.cnst("dflt"))
        i_ty = b.pi("p", wrapped, b.type0)
        c_ty = b.pi("p", wrapped, b.app(b.cnst("I"), b.bvar(0)))
        u_lvl = b.level_param("u")
        sort_u = b.sort(u_lvl)
        p_a = b.cnst("A")
        i_n, mk_n, rec_n, u_n = b.name("I"), b.name("I.mk"), b.name("I.rec"), b.name("u")
        # Inside (p : A):
        #   motive : (t : I p) -> Sort u
        #   minor  : motive (I.mk p)            [p is bvar 1 under motive]
        #   t      : I p                        [p is bvar 2 under motive, minor]
        #   ret    : motive t                   [motive is bvar 2, t is bvar 0]
        motive_ty = b.pi("t", b.app(b.cnst("I"), b.bvar(0)), sort_u)
        minor_ty = b.app(b.bvar(0), b.app(b.cnst("I.mk"), b.bvar(1)))
        rec_ty = b.pi("p", p_a,
                 b.pi("motive", motive_ty,
                 b.pi("minor", minor_ty,
                 b.pi("t", b.app(b.cnst("I"), b.bvar(2)), b.app(b.bvar(2), b.bvar(0)), "default"),
                 "default"), "implicit"), "implicit")
        # Rule rhs: fun {p} {motive} minor => minor
        rule_rhs = b.lam("p", p_a,
                   b.lam("motive", motive_ty,
                   b.lam("minor", minor_ty, b.bvar(0), "default"), "implicit"), "implicit")
        b.recs.append({"inductive": {
            "ctors": [{"cidx": 0, "induct": i_n, "isUnsafe": False, "levelParams": [], "name": mk_n,
                       "numFields": 0, "numParams": 1, "type": c_ty}],
            "recs": [{"all": [i_n], "isUnsafe": False, "k": False, "levelParams": [u_n], "name": rec_n,
                      "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 1,
                      "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rule_rhs}], "type": rec_ty}],
            "types": [{"all": [i_n], "ctors": [mk_n], "isRec": False, "isReflexive": False, "isUnsafe": False,
                       "levelParams": [], "name": i_n, "numIndices": 0, "numNested": 0, "numParams": 1, "type": i_ty}],
        }})
        check(f"ind: {tag} optParam annotation", b.recs, want_opt)

    return bad, total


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
    prim_bad, prim_total = primitive_checks()
    bad += prim_bad
    print(f"\n{len(MUTANTS)} mutants, {len(POSITIVE)} must-accept exports, 6 malformed inputs, {len(VERSIONED) + 2} version and closedness checks, {prim_total} primitive/Nat.log2 checks, {bad} problem(s)")
    sys.exit(1 if bad else 0)


main()
