import Std
#check @UInt8.toNat_ofNat
#check @UInt8.toNat_ofNat'
#check @UInt8.ofNat_toNat
#check @UInt8.toNat_eq_mod
#check @UInt8.toNat_lt
#check @UInt8.toNat_inj
#check @Nat.add_mul_mod_self_right
#check @Nat.add_mul_div_right
#check @Nat.mod_eq_of_lt
#check @Nat.mod_eq_of_lt
#check @Nat.add_mul_mod_self_left
example (a b c : Nat) : (a + b * c) % c = a % c := Nat.add_mul_mod_self_right ..
example (a b : Nat) (h : b > 0) : (a + b) / b = a / b + 1 := Nat.add_div_right a (by omega) |>.trans (Nat.succ_div ..)
#check @Nat.add_div_right
#check @Nat.div_eq_of_lt
#check @Nat.mul_div_cancel
#check @Nat.mul_comm
#check @Nat.mod_add_div
#check @UInt8.ext
#check @UInt8.toNat_inj
#check @UInt8.toNat_inj
