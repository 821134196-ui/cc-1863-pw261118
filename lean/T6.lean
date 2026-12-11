import Std
#check Nat.add_mul
#check Nat.mul_add
#check Nat.left_distrib
#check Nat.right_distrib
#check Nat.mul_assoc
example (i n b : Nat) : (i + n + 1) * b = (i + 1) * b + n * b := by
  rw [Nat.add_mul]
  congr 1
  omega
example (i n b : Nat) : (i + n + 1) * b = (i + 1) * b + n * b := by
  have : i + n + 1 = (i + 1) + n := by omega
  rw [this, Nat.add_mul]
example (a b c : Nat) : (a + b) * c = a*c + b*c := Nat.add_mul a b c
example (a b c : Nat) : a * b + a * c = a * (b + c) := (Nat.mul_add a b c).symm
example (a b c : Nat) : a * (b * c) = a * b * c := by rw [Nat.mul_assoc]
