import Std
namespace Strip
abbrev Byte := UInt8
abbrev Bytes := List Byte
def u16le (lo hi : Byte) : Nat := lo.toNat + 256 * hi.toNat
def u16lo (n : Nat) : Byte := UInt8.ofNat (n % 256)
def u16hi (n : Nat) : Byte := UInt8.ofNat ((n / 256) % 256)

theorem u16le_lt (lo hi : Byte) : u16le lo hi < 65536 := by
  unfold u16le
  have h1 : lo.toNat < 256 := lo.toNat_lt
  have h2 : hi.toNat < 256 := hi.toNat_lt
  omega

theorem u16le_mk (n : Nat) (h : n < 65536) : u16le (u16lo n) (u16hi n) = n := by
  unfold u16le u16lo u16hi
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have h1 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt h1]
  have h2 : n / 256 % 256 = n / 256 := by
    apply Nat.mod_eq_of_lt; omega
  rw [h2]
  have := Nat.mod_add_div n 256
  omega

theorem u16_split (lo hi : Byte) (n : Nat) (h : u16le lo hi = n) :
    u16lo n = lo ∧ u16hi n = hi := by
  have hlt := u16le_lt lo hi
  have hn : n < 65536 := by omega
  constructor
  · apply UInt8.toNat_inj.mp
    simp only [u16lo, UInt8.toNat_ofNat']
    have : n % 256 = lo.toNat := by
      unfold u16le at h
      have hlo : lo.toNat < 256 := lo.toNat_lt
      have heq : (lo.toNat + 256 * hi.toNat) % 256 = lo.toNat := by
        rw [Nat.mul_comm 256 hi.toNat, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hlo
      rw [← h]; exact heq
    rw [this, Nat.mod_eq_of_lt lo.toNat_lt]
  · apply UInt8.toNat_inj.mp
    simp only [u16hi, UInt8.toNat_ofNat']
    have hd : n / 256 = hi.toNat := by
      unfold u16le at h
      rw [← h]
      have hdiv : (lo.toNat + 256 * hi.toNat) / 256 = hi.toNat := by
        rw [Nat.mul_comm 256 hi.toNat, Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
        rw [Nat.div_eq_of_lt lo.toNat_lt]
        omega
      exact hdiv
    rw [hd]
    have hlt2 : UInt8.toNat hi < 256 := by
      have := UInt8.toNat_lt hi; omega
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2]
end Strip
