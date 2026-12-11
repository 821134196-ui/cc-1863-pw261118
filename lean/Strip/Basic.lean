import Std

/-!
# Strip upload format — basic definitions

The file is a sequence of blocks.  A block is

* 8-byte little-endian strip number,
* 2-byte little-endian row count (1 … 256),
* 4-byte little-endian encoded body length (1 … 131072),

followed by the encoded body, then a 4-byte little-endian checksum equal to
`Σ (i+1)·bᵢ mod 2³²` over the decoded bytes.  A body is a sequence of commands:
tag `00` + non-zero 16-bit length + literal bytes, or tag `01` + non-zero
16-bit count + one repeated byte.  The decoded body length must be exactly
`rows * 256`.
-/

namespace Strip

abbrev Byte := UInt8
abbrev Bytes := List Byte

/-! ## Little-endian scalars -/

def u16le (lo hi : Byte) : Nat := lo.toNat + 256 * hi.toNat
def u16lo (n : Nat) : Byte := UInt8.ofNat (n % 256)
def u16hi (n : Nat) : Byte := UInt8.ofNat (n / 256 % 256)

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

/-- A successful 16-bit read reconstructs the two bytes it came from. -/
theorem u16_split (lo hi : Byte) (n : Nat) (h : u16le lo hi = n) :
    u16lo n = lo ∧ u16hi n = hi := by
  have hlt := u16le_lt lo hi
  have hn : n < 65536 := by omega
  constructor
  · apply UInt8.toNat_inj.mp
    simp only [u16lo, UInt8.toNat_ofNat']
    have hlen : n % 256 = lo.toNat := by
      unfold u16le at h
      have hlo : lo.toNat < 256 := lo.toNat_lt
      have heq : (lo.toNat + 256 * hi.toNat) % 256 = lo.toNat := by
        rw [Nat.mul_comm 256 hi.toNat, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hlo
      rw [← h]; exact heq
    rw [hlen, Nat.mod_eq_of_lt lo.toNat_lt]
  · apply UInt8.toNat_inj.mp
    simp only [u16hi, UInt8.toNat_ofNat']
    have hd : n / 256 = hi.toNat := by
      unfold u16le at h
      rw [← h]
      rw [Nat.mul_comm 256 hi.toNat, Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
      rw [Nat.div_eq_of_lt lo.toNat_lt]
      omega
    rw [hd]
    have hlt2 : UInt8.toNat hi < 256 := by
      have := UInt8.toNat_lt hi; omega
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2]

def u32le (b0 b1 b2 b3 : Byte) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

def u32lo (n : Nat) : Byte := UInt8.ofNat (n % 256)
def u32b1 (n : Nat) : Byte := UInt8.ofNat (n / 256 % 256)
def u32b2 (n : Nat) : Byte := UInt8.ofNat (n / 65536 % 256)
def u32b3 (n : Nat) : Byte := UInt8.ofNat (n / 16777216 % 256)

def u32Bytes (n : Nat) : Bytes := [u32lo n, u32b1 n, u32b2 n, u32b3 n]

/-- Little-endian serialisation of a 32-bit value is injective below 2³². -/
theorem u32le_mk (n : Nat) (h : n < 4294967296) :
    u32le (u32lo n) (u32b1 n) (u32b2 n) (u32b3 n) = n := by
  unfold u32le u32lo u32b1 u32b2 u32b3
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have e0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  have e1 : n / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have e2 : n / 65536 % 256 < 256 := Nat.mod_lt _ (by decide)
  have e3 : n / 16777216 % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt e0, Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2, Nat.mod_eq_of_lt e3]
  have := Nat.mod_add_div n 256
  omega

/-- `u32le` can never exceed 2³²−1. -/
theorem u32le_lt (a b c d : Byte) : u32le a b c d < 4294967296 := by
  unfold u32le
  have h1 : a.toNat < 256 := a.toNat_lt
  have h2 : b.toNat < 256 := b.toNat_lt
  have h3 : c.toNat < 256 := c.toNat_lt
  have h4 : d.toNat < 256 := d.toNat_lt
  omega

def u64le (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
  4294967296 * b4.toNat + 1099511627776 * b5.toNat +
  281474976710656 * b6.toNat + 72057594037927936 * b7.toNat

def u64Bytes (n : Nat) : Bytes :=
  [ UInt8.ofNat (n % 256), UInt8.ofNat (n / 256 % 256),
    UInt8.ofNat (n / 65536 % 256), UInt8.ofNat (n / 16777216 % 256),
    UInt8.ofNat (n / 1099511627776 % 256), UInt8.ofNat (n / 281474976710656 % 256),
    UInt8.ofNat (n / 72057594037927936 % 256), UInt8.ofNat (n / 18446744073709551616 % 256) ]


theorem u8_mod_lt (n : Nat) : n % 256 < 256 := Nat.mod_lt _ (by decide)

/-! ## Commands -/

inductive Cmd where
  | lit (bs : Bytes)
  | run (n : Nat) (b : Byte)
deriving Repr, DecidableEq

def Cmd.out : Cmd → Bytes
  | .lit bs => bs
  | .run n b => List.replicate n b

def Cmd.outSize : Cmd → Nat
  | .lit bs => bs.length
  | .run n _ => n

theorem Cmd.out_length (c : Cmd) : c.out.length = c.outSize := by
  cases c with
  | lit bs => rfl
  | run n b => simp [Cmd.out, Cmd.outSize]

def Cmd.encSize : Cmd → Nat
  | .lit bs => 3 + bs.length
  | .run _ _ => 4

/-- The 16-bit length field of a command must be non-zero. -/
def Cmd.ok : Cmd → Bool
  | .lit bs => 1 ≤ bs.length && bs.length ≤ 65535
  | .run n _ => 1 ≤ n && n ≤ 65535

def Cmd.encode : Cmd → Bytes
  | .lit bs => 0 :: u16lo bs.length :: u16hi bs.length :: bs
  | .run n b => 1 :: u16lo n :: u16hi n :: [b]

theorem Cmd.ok_bounds {c : Cmd} (h : c.ok = true) :
    (match c with
     | .lit bs => 1 ≤ bs.length ∧ bs.length ≤ 65535
     | .run n _ => 1 ≤ n ∧ n ≤ 65535) := by
  cases c with
  | lit bs => simpa [Cmd.ok] using h
  | run n b => simpa [Cmd.ok] using h

theorem Cmd.ok_size_lt (c : Cmd) (h : c.ok = true) : c.outSize < 65536 := by
  cases c with
  | lit bs => have := (Cmd.ok_bounds h).2; simp [Cmd.outSize] at *; omega
  | run n b => have := (Cmd.ok_bounds h).2; simp [Cmd.outSize] at *; omega

theorem Cmd.ok_size_pos (c : Cmd) (h : c.ok = true) : 1 ≤ c.outSize := by
  cases c with
  | lit bs => have := (Cmd.ok_bounds h).1; simp [Cmd.outSize] at *; omega
  | run n b => have := (Cmd.ok_bounds h).1; simp [Cmd.outSize] at *; omega

theorem Cmd.encode_length (c : Cmd) : c.encode.length = c.encSize := by
  cases c with
  | lit bs => simp [Cmd.encode, Cmd.encSize]; omega
  | run n b => simp [Cmd.encode, Cmd.encSize]

theorem Cmd.encode_size (c : Cmd) (h : c.ok = true) : c.encode.length ≤ 65538 := by
  cases c with
  | lit bs =>
    simp only [Cmd.encode, List.length_cons]
    have := (Cmd.ok_bounds h).2
    omega
  | run n b => simp [Cmd.encode]

/-! ## Blocks -/

structure Block where
  no : Nat
  rows : Nat
  cmds : List Cmd
deriving Repr, DecidableEq

def Block.out (b : Block) : Bytes := b.cmds.flatMap Cmd.out
def Block.body (b : Block) : Bytes := b.cmds.flatMap Cmd.encode

def Block.outSize (b : Block) : Nat := (b.cmds.map Cmd.outSize).sum
def Block.encSize (b : Block) : Nat := (b.cmds.map Cmd.encSize).sum

theorem flatMap_out_length (cs : List Cmd) :
    (cs.flatMap Cmd.out).length = (cs.map Cmd.outSize).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Cmd.out_length]
    rw [ih]

theorem flatMap_encode_length (cs : List Cmd) :
    (cs.flatMap Cmd.encode).length = (cs.map Cmd.encSize).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Cmd.encode_length]
    rw [ih]

theorem Block.out_length (b : Block) : b.out.length = b.outSize :=
  flatMap_out_length b.cmds

theorem Block.body_length (b : Block) : b.body.length = b.encSize :=
  flatMap_encode_length b.cmds

/-- Structural validity of a block. -/
structure Block.Valid (b : Block) : Prop where
  rows_pos : 1 ≤ b.rows
  rows_le : b.rows ≤ 256
  body_pos : 1 ≤ b.encSize
  body_le : b.encSize ≤ 131072
  cmds_pos : 1 ≤ b.cmds.length
  cmds_ok : ∀ c ∈ b.cmds, c.ok = true
  size_ok : b.outSize = b.rows * 256

/-! ## Checksum -/

/-- `Σ (i+1)·bᵢ` over the decoded bytes. -/
def weightedSum (bs : Bytes) : Nat :=
  (bs.zipIdx.map (fun p => (p.2 + 1) * p.1.toNat)).sum

/-- The checksum stored on the wire (mod 2³²). -/
def checksum (bs : Bytes) : UInt32 := UInt32.ofNat (weightedSum bs % 2 ^ 32)

/-- Parsing the four checksum bytes. -/
def parseChecksum (bs : Bytes) : Option Nat :=
  match bs with
  | [b0, b1, b2, b3] => some (u32le b0 b1 b2 b3)
  | _ => none

/-- Checksum condition for a decoded body. -/
def checksumOk (decoded : Bytes) (stored : Nat) : Prop :=
  stored = weightedSum decoded % 2 ^ 32

/-- Computable checksum check, used by the executable model. -/
def checksumCheck (decoded : Bytes) (stored : Nat) : Bool :=
  stored == weightedSum decoded % 2 ^ 32

theorem checksumCheck_iff (bs : Bytes) (s : Nat) :
    checksumCheck bs s = true ↔ checksumOk bs s := by
  unfold checksumCheck checksumOk
  simp [beq_iff_eq]

end Strip
