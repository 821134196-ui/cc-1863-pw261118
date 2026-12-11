import Std
example (a b c : Nat) : a * (b + c) = a * b + a * c := by ring
example (a b : Nat) : a + b = b + a := by omega
example (a b c : Nat) : a * b * c = a * (b * c) := by ring
#check Nat.div_mul_add_mod
#check Nat.div_add_mod
#check Nat.mod_add_div
#check Nat.div_eq_of_lt
#check List.range_succ
#check List.map_append
#check List.map_range_succ
#check List.take_append_drop
#check List.drop_append_of_le_length
#check List.take_append_of_le_length
#check List.flatMap_append
#check List.flatMap_assoc
#check List.getLast?
#check List.getLast?_eq_getElem?
#check List.length_take
#check List.length_drop
#check Nat.pow_succ
#check Nat.pow_zero
example (k : Nat) : 256 ^ (k+1) = 256 ^ k * 256 := by rw [Nat.pow_succ]
