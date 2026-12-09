package tenet;

import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Verifies that constants trusted by literal typing and native arithmetic match the definitions they name.
 * Without this, an export can declare e.g. `Nat : Prop := False` and offer `3` as a proof of `False`, or
 * declare `Nat.add := fun a _ => a` and have the kernel evaluate `Nat.add 2 2` to `4` instead of `2`.
 */
public final class Primitives {
    private Primitives() { }

    /** Turn validation off when TENET_NO_PRIMITIVE_CHECK is set (matches Lean's trust-by-name behavior). */
    public static final boolean VALIDATE = System.getenv("TENET_NO_PRIMITIVE_CHECK") == null;

    public enum Primitive {
        NAT_LITERAL_TYPE,
        STRING_LITERAL_TYPE,
        NAT_SUCC, NAT_PRED, NAT_ADD, NAT_SUB, NAT_MUL, NAT_POW, NAT_BEQ, NAT_BLE,
        NAT_DIV, NAT_MOD, NAT_GCD, NAT_LAND, NAT_LOR, NAT_XOR, NAT_SHIFT_LEFT, NAT_SHIFT_RIGHT
    }

    private static final Map<Name, Primitive> BY_NAME = Map.ofEntries(
        Map.entry(Names.NAT_SUCC, Primitive.NAT_SUCC),
        Map.entry(Names.NAT_ADD, Primitive.NAT_ADD),
        Map.entry(Names.NAT_SUB, Primitive.NAT_SUB),
        Map.entry(Names.NAT_MUL, Primitive.NAT_MUL),
        Map.entry(Names.NAT_POW, Primitive.NAT_POW),
        Map.entry(Names.NAT_BEQ, Primitive.NAT_BEQ),
        Map.entry(Names.NAT_BLE, Primitive.NAT_BLE),
        Map.entry(Names.NAT_DIV, Primitive.NAT_DIV),
        Map.entry(Names.NAT_MOD, Primitive.NAT_MOD),
        Map.entry(Names.NAT_GCD, Primitive.NAT_GCD),
        Map.entry(Names.NAT_LAND, Primitive.NAT_LAND),
        Map.entry(Names.NAT_LOR, Primitive.NAT_LOR),
        Map.entry(Names.NAT_XOR, Primitive.NAT_XOR),
        Map.entry(Names.NAT_SHIFT_LEFT, Primitive.NAT_SHIFT_LEFT),
        Map.entry(Names.NAT_SHIFT_RIGHT, Primitive.NAT_SHIFT_RIGHT)
    );

    private static final Set<Name> CACHE_DEPS = Set.of(
        Names.NAT, Names.NAT_ZERO, Names.NAT_SUCC, Names.NAT_PRED,
        Names.NAT_ADD, Names.NAT_SUB, Names.NAT_MUL, Names.NAT_POW,
        Names.NAT_BEQ, Names.NAT_BLE, Names.NAT_DIV, Names.NAT_MOD,
        Names.NAT_GCD, Names.NAT_LAND, Names.NAT_LOR, Names.NAT_XOR,
        Names.NAT_SHIFT_LEFT, Names.NAT_SHIFT_RIGHT,
        Names.STRING, Names.STRING_MK, Names.STRING_OF_LIST,
        Names.CHAR, Names.CHAR_OF_NAT, Names.LIST, Names.LIST_CONS, Names.LIST_NIL,
        Names.BOOL, Names.BOOL_TRUE, Names.BOOL_FALSE
    );

    static Primitive forNatOp(Name n) { return BY_NAME.get(n); }

    static boolean affectsCache(Name n) { return CACHE_DEPS.contains(n); }

    private static Name nameOf(Primitive p) {
        switch (p) {
            case NAT_LITERAL_TYPE: return Names.NAT;
            case STRING_LITERAL_TYPE: return Names.STRING;
            case NAT_SUCC: return Names.NAT_SUCC;
            case NAT_PRED: return Names.NAT_PRED;
            case NAT_ADD: return Names.NAT_ADD;
            case NAT_SUB: return Names.NAT_SUB;
            case NAT_MUL: return Names.NAT_MUL;
            case NAT_POW: return Names.NAT_POW;
            case NAT_BEQ: return Names.NAT_BEQ;
            case NAT_BLE: return Names.NAT_BLE;
            case NAT_DIV: return Names.NAT_DIV;
            case NAT_MOD: return Names.NAT_MOD;
            case NAT_GCD: return Names.NAT_GCD;
            case NAT_LAND: return Names.NAT_LAND;
            case NAT_LOR: return Names.NAT_LOR;
            case NAT_XOR: return Names.NAT_XOR;
            case NAT_SHIFT_LEFT: return Names.NAT_SHIFT_LEFT;
            case NAT_SHIFT_RIGHT: return Names.NAT_SHIFT_RIGHT;
            default: throw new KernelException("unknown primitive " + p);
        }
    }

    /** Check one primitive without throwing; invalid primitives refuse the shortcut rather than rejecting. */
    static boolean check(Env env, Primitive p) {
        try {
            return checkCore(env, p);
        } catch (KernelException | StackOverflowError e) {
            return false;
        }
    }

    private static boolean checkCore(Env env, Primitive p) {
        if (p == Primitive.NAT_LITERAL_TYPE) return checkNatLiteralType(env);
        if (p == Primitive.STRING_LITERAL_TYPE) return checkStringLiteralType(env);
        if (!env.primitiveOk(Primitive.NAT_LITERAL_TYPE)) return false;

        Name name = nameOf(p);
        Decl info = env.get(name);
        if (info == null || !info.levelParams.isEmpty() || TypeChecker.rank(info) != 0) return false;

        Expr nat = Expr.cnst(Names.NAT, List.of());
        Expr natArrowNat = arrow(nat, nat);
        if (p == Primitive.NAT_SUCC) {
            return info instanceof Decl.Ctor && sameType(env, info.type(), natArrowNat);
        }
        if (!(info instanceof Decl.Def)) return false;

        boolean toBool = p == Primitive.NAT_BEQ || p == Primitive.NAT_BLE;
        Expr result = toBool ? Expr.cnst(Names.BOOL, List.of()) : nat;
        if (toBool && !checkBoolType(env)) return false;
        Expr expected = p == Primitive.NAT_PRED ? natArrowNat : arrow(nat, arrow(nat, result));
        if (!sameType(env, info.type(), expected)) return false;

        // Run equations and samples with native arithmetic shortcuts disabled so a primitive cannot license itself.
        TypeChecker tc = new TypeChecker(env, true);
        tc.cacheFailures = false;
        Expr f = Expr.cnst(name, List.of());
        Expr zero = Expr.cnst(Names.NAT_ZERO, List.of());
        Expr succ = Expr.cnst(Names.NAT_SUCC, List.of());
        Expr trueE = Expr.cnst(Names.BOOL_TRUE, List.of());
        Expr falseE = Expr.cnst(Names.BOOL_FALSE, List.of());
        if (toBool && tc.isDefEq(trueE, falseE)) return false;

        Expr x = tc.mkLocal(Name.of("x"), nat, "default");
        Expr y = tc.mkLocal(Name.of("y"), nat, "default");

        switch (p) {
            case NAT_PRED:
                return tc.isDefEq(Expr.app(f, zero), zero)
                    && tc.isDefEq(Expr.app(f, Expr.app(succ, x)), x);
            case NAT_ADD:
                return tc.isDefEq(Expr.apps(f, x, zero), x)
                    && tc.isDefEq(Expr.apps(f, x, Expr.app(succ, y)), Expr.app(succ, Expr.apps(f, x, y)));
            case NAT_SUB:
                return env.primitiveOk(Primitive.NAT_PRED)
                    && tc.isDefEq(Expr.apps(f, x, zero), x)
                    && tc.isDefEq(Expr.apps(f, x, Expr.app(succ, y)),
                        Expr.app(Expr.cnst(Names.NAT_PRED, List.of()), Expr.apps(f, x, y)));
            case NAT_MUL:
                return env.primitiveOk(Primitive.NAT_ADD)
                    && tc.isDefEq(Expr.apps(f, x, zero), zero)
                    && tc.isDefEq(Expr.apps(f, x, Expr.app(succ, y)),
                        Expr.apps(Expr.cnst(Names.NAT_ADD, List.of()), Expr.apps(f, x, y), x));
            case NAT_POW:
                return env.primitiveOk(Primitive.NAT_MUL)
                    && tc.isDefEq(Expr.apps(f, x, zero), Expr.app(succ, zero))
                    && tc.isDefEq(Expr.apps(f, x, Expr.app(succ, y)),
                        Expr.apps(Expr.cnst(Names.NAT_MUL, List.of()), Expr.apps(f, x, y), x));
            case NAT_BEQ:
                return tc.isDefEq(Expr.apps(f, zero, zero), trueE)
                    && tc.isDefEq(Expr.apps(f, zero, Expr.app(succ, y)), falseE)
                    && tc.isDefEq(Expr.apps(f, Expr.app(succ, x), zero), falseE)
                    && tc.isDefEq(Expr.apps(f, Expr.app(succ, x), Expr.app(succ, y)), Expr.apps(f, x, y));
            case NAT_BLE:
                // Four clauses, matching Lean versions that pattern-match both arguments on the zero cases.
                return tc.isDefEq(Expr.apps(f, zero, zero), trueE)
                    && tc.isDefEq(Expr.apps(f, zero, Expr.app(succ, y)), trueE)
                    && tc.isDefEq(Expr.apps(f, Expr.app(succ, x), zero), falseE)
                    && tc.isDefEq(Expr.apps(f, Expr.app(succ, x), Expr.app(succ, y)), Expr.apps(f, x, y));
            default:
                for (int[] s : samples(p)) {
                    if (!tc.isDefEq(Expr.apps(f, Expr.nat(s[0]), Expr.nat(s[1])), Expr.nat(s[2]))) return false;
                }
                return samples(p).length > 0;
        }
    }

    private static boolean checkNatLiteralType(Env env) {
        Decl natDecl = env.get(Names.NAT);
        if (!(natDecl instanceof Decl.Inductive)) return false;
        Decl.Inductive ind = (Decl.Inductive) natDecl;
        if (!ind.levelParams.isEmpty() || ind.isUnsafe || ind.numParams != 0 || ind.numIndices != 0) return false;
        if (ind.ctors.size() != 2 || !ind.ctors.get(0).equals(Names.NAT_ZERO) || !ind.ctors.get(1).equals(Names.NAT_SUCC)) {
            return false;
        }
        if (!sameType(env, ind.type(), Expr.sort(Level.ONE))) return false;
        Expr nat = Expr.cnst(Names.NAT, List.of());
        Decl z = env.get(Names.NAT_ZERO);
        Decl sc = env.get(Names.NAT_SUCC);
        return z instanceof Decl.Ctor && z.levelParams.isEmpty() && TypeChecker.rank(z) == 0 && z.type().equals(nat)
            && sc instanceof Decl.Ctor && sc.levelParams.isEmpty() && TypeChecker.rank(sc) == 0
            && sc.type().equals(arrow(nat, nat));
    }

    private static boolean checkBoolType(Env env) {
        Decl b = env.get(Names.BOOL);
        Decl t = env.get(Names.BOOL_TRUE);
        Decl f = env.get(Names.BOOL_FALSE);
        return b != null && t != null && f != null
            && b.levelParams.isEmpty() && t.levelParams.isEmpty() && f.levelParams.isEmpty()
            && TypeChecker.rank(b) == 0 && TypeChecker.rank(t) == 0 && TypeChecker.rank(f) == 0;
    }

    private static boolean checkStringLiteralType(Env env) {
        if (!env.primitiveOk(Primitive.NAT_LITERAL_TYPE)) return false;
        Decl sDecl = env.get(Names.STRING);
        if (!(sDecl instanceof Decl.Inductive)) return false;
        Decl.Inductive ind = (Decl.Inductive) sDecl;
        if (!ind.levelParams.isEmpty() || ind.isUnsafe || ind.numParams != 0 || ind.numIndices != 0) return false;
        if (!sameType(env, ind.type(), Expr.sort(Level.ONE))) return false;

        if (!env.contains(Names.CHAR) || !env.contains(Names.LIST)
                || !env.contains(Names.CHAR_OF_NAT) || !env.contains(Names.LIST_CONS) || !env.contains(Names.LIST_NIL)) {
            return false;
        }
        Name builder = env.contains(Names.STRING_OF_LIST) ? Names.STRING_OF_LIST : Names.STRING_MK;
        Decl ctor = env.get(builder);
        if (ctor == null || !ctor.levelParams.isEmpty() || TypeChecker.rank(ctor) != 0) return false;

        Expr strConst = Expr.cnst(Names.STRING, List.of());
        Expr listChar = Expr.app(Expr.cnst(Names.LIST, List.of(Level.ZERO)), Expr.cnst(Names.CHAR, List.of()));
        if (!sameType(env, ctor.type(), arrow(listChar, strConst))) return false;

        TypeChecker tc = new TypeChecker(env, true);
        tc.cacheFailures = false;
        Expr built = tc.strLitToCtor("a");
        return tc.isDefEq(tc.check(built), strConst);
    }

    private static int[][] samples(Primitive p) {
        switch (p) {
            case NAT_DIV: return new int[][] {{17, 5, 3}, {5, 17, 0}, {12, 3, 4}, {7, 1, 7}, {9, 0, 0}, {0, 4, 0}};
            case NAT_MOD: return new int[][] {{17, 5, 2}, {5, 17, 5}, {12, 3, 0}, {7, 1, 0}, {9, 0, 9}, {0, 4, 0}};
            case NAT_GCD: return new int[][] {{12, 18, 6}, {17, 5, 1}, {0, 7, 7}, {7, 0, 7}, {9, 9, 9}};
            case NAT_LAND: return new int[][] {{12, 10, 8}, {7, 8, 0}, {255, 15, 15}, {0, 9, 0}};
            case NAT_LOR: return new int[][] {{12, 10, 14}, {7, 8, 15}, {0, 9, 9}, {5, 5, 5}};
            case NAT_XOR: return new int[][] {{12, 10, 6}, {7, 8, 15}, {0, 9, 9}, {5, 5, 0}};
            case NAT_SHIFT_LEFT: return new int[][] {{1, 4, 16}, {3, 2, 12}, {5, 0, 5}, {0, 3, 0}};
            case NAT_SHIFT_RIGHT: return new int[][] {{16, 4, 1}, {12, 2, 3}, {5, 0, 5}, {3, 5, 0}};
            default: return new int[0][];
        }
    }

    private static Expr arrow(Expr dom, Expr cod) {
        return Expr.pi(Name.of("_"), dom, cod, "default");
    }

    private static boolean sameType(Env env, Expr declared, Expr expected) {
        if (declared.equals(expected)) return true;
        TypeChecker tc = new TypeChecker(env, true);
        tc.cacheFailures = false;
        return tc.isDefEq(declared, expected);
    }
}
