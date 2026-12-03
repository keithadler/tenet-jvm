package tenet;

/** Names of constants the kernel treats specially. */
public final class Names {
    private Names() { }

    public static final Name NAT = Name.of("Nat");
    public static final Name NAT_ZERO = Name.of("Nat.zero");
    public static final Name NAT_SUCC = Name.of("Nat.succ");
    public static final Name NAT_PRED = Name.of("Nat.pred");
    public static final Name NAT_ADD = Name.of("Nat.add");
    public static final Name NAT_SUB = Name.of("Nat.sub");
    public static final Name NAT_MUL = Name.of("Nat.mul");
    public static final Name NAT_POW = Name.of("Nat.pow");
    public static final Name NAT_DIV = Name.of("Nat.div");
    public static final Name NAT_MOD = Name.of("Nat.mod");
    public static final Name NAT_GCD = Name.of("Nat.gcd");
    public static final Name NAT_LAND = Name.of("Nat.land");
    public static final Name NAT_LOR = Name.of("Nat.lor");
    public static final Name NAT_XOR = Name.of("Nat.xor");
    public static final Name NAT_SHIFT_LEFT = Name.of("Nat.shiftLeft");
    public static final Name NAT_SHIFT_RIGHT = Name.of("Nat.shiftRight");
    public static final Name NAT_BEQ = Name.of("Nat.beq");
    public static final Name NAT_BLE = Name.of("Nat.ble");
    public static final Name STRING = Name.of("String");
    public static final Name STRING_MK = Name.of("String.mk");
    public static final Name STRING_OF_LIST = Name.of("String.ofList");
    public static final Name CHAR = Name.of("Char");
    public static final Name CHAR_OF_NAT = Name.of("Char.ofNat");
    public static final Name LIST = Name.of("List");
    public static final Name LIST_CONS = Name.of("List.cons");
    public static final Name LIST_NIL = Name.of("List.nil");
    public static final Name BOOL = Name.of("Bool");
    public static final Name BOOL_TRUE = Name.of("Bool.true");
    public static final Name BOOL_FALSE = Name.of("Bool.false");
    public static final Name EQ = Name.of("Eq");
    public static final Name EQ_REFL = Name.of("Eq.refl");
    public static final Name QUOT = Name.of("Quot");
    public static final Name QUOT_MK = Name.of("Quot.mk");
    public static final Name QUOT_LIFT = Name.of("Quot.lift");
    public static final Name QUOT_IND = Name.of("Quot.ind");
}
