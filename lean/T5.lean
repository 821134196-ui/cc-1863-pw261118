import Std
#check Nat.div_div_eq_div_mul
#check Nat.div_eq
#check Nat.div_eq_iff_lt
#check Nat.div_mul_cancel
#check Nat.mul_div_right
#check Nat.mod_mul_right_mod
#check Nat.div_mod_eq_mod_mul_div
example (a : Nat) : a / 65536 = a / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
