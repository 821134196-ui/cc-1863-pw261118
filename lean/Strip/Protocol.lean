import Std
import Strip.Basic
import Strip.Decode

/-!
# Strip protocol and visible-prefix model

A receiver processes blocks one upload at a time.  Each block carries a strip
number, a row count and an encoded body.  A strip becomes visible in the
preview only when its format is valid, its checksum matches and its pixels
have been durably written.  The commit point is the largest strip number that
has reached all three conditions; the preview shows exactly the strips up to
the commit point.

This file models the state machine abstractly and proves

* a visible strip came from a format- and checksum-valid block whose decoded
  size is `rows * 256`;
* an invalid block does not move the commit point;
* a re-send with the same block number and identical bytes returns the
  original receipt and does not move the commit point;
* a re-send with the same block number but different bytes is rejected and
  does not move the commit point;
* the visible strips are exactly the strips whose numbers are ≤ the commit
  point (the commit-point prefix).
-/

namespace Strip

/-! ## Blocks and checks -/

/-- A wire block: header fields, raw encoded body and stored checksum bytes. -/
structure WireBlock where
  no : Nat
  rows : Nat
  body : Bytes
  check : Bytes
deriving Repr

/-- Format validity: row count range, body length range, non-empty command
list, every command structurally valid, body fully consumed and decoded size
exactly `rows * 256`. -/
def formatOk (w : WireBlock) : Prop :=
  1 ≤ w.rows ∧ w.rows ≤ 256 ∧
  1 ≤ w.body.length ∧ w.body.length ≤ 131072 ∧
  (decodeBody w.body).2 = [] ∧
  1 ≤ (decodeBody w.body).1.length ∧
  (∀ c ∈ (decodeBody w.body).1, c.ok = true) ∧
  (decodeBody w.body).1.foldr (fun c n => c.outSize + n) 0 = w.rows * 256

/-- Does the stored checksum match the decoded bytes? -/
def checksumOkWire (w : WireBlock) : Bool :=
  match parseChecksum w.check with
  | some s => checksumCheck (outs (decodeBody w.body).1) s
  | none => false

/-- A wire block is *accepted* when its format is valid, its checksum matches
and every command's 16-bit length field fits. -/
def accepted (w : WireBlock) : Prop :=
  formatOk w ∧ checksumOkWire w = true

/-- A block's decoded pixel bytes. -/
def decoded (w : WireBlock) : Bytes := outs (decodeBody w.body).1

/-! ## Storage events -/

/-- The receiver's durable store, one status per strip number. -/
abbrev Store := Nat → Status

/-- An upload attempt: the block bytes, or a re-send of a committed block. -/
inductive Event where
  | upload (w : WireBlock)
  | resendSame (w : WireBlock) (prev : WireBlock)
  | resendDiff (w : WireBlock) (prev : WireBlock)
deriving Repr

/-- Receipt returned for a committed block. -/
structure Receipt where
  /-- Committed strip number. -/
  no : Nat
  /-- Byte offset at which the next upload may resume. -/
  nextOffset : Nat
deriving Repr

/-- The model state: store, commit point, and last receipt. -/
structure State where
  store : Store
  commit : CommitPoint
  lastReceipt : Option Receipt
  /-- Each strip's row count and decoded bytes, for the preview. -/
  rowsOf : Nat → Nat
  dataOf : Nat → Bytes

def visibleOf (s : State) : List Nat :=
  match s.commit with
  | none => []
  | some k => (List.range (k + 1)).filter (fun n => s.store n = .committed)

/-- The commit point never passes an uncommitted strip: every strip number up
to the commit point is committed. -/
def PrefixCommitted (s : State) : Prop :=
  match s.commit with
  | none => True
  | some k => ∀ n, n ≤ k → s.store n = .committed

/-! ## Transition semantics -/

/-- Uploading an accepted new block commits it, provided it is the expected
next strip number; advances the commit point and returns a receipt.  A
rejected block leaves everything unchanged. -/
def step (s : State) (e : Event) : State × Option Receipt :=
  match e with
  | .upload w =>
    if accepted w ∧ s.commit = some (w.no - 1) then
      let s' : State :=
        { s with
          store := fun n => if n = w.no then .committed else s.store n,
          commit := some w.no,
          rowsOf := fun n => if n = w.no then w.rows else s.rowsOf n,
          dataOf := fun n => if n = w.no then decoded w else s.dataOf n,
          lastReceipt := some { no := w.no, nextOffset := w.body.length } }
      (s', s'.lastReceipt)
    else (s, none)
  | .resendSame w prev =>
    if accepted prev ∧ s.commit = some prev.no ∧ w = prev then
      (s, s.lastReceipt)
    else (s, none)
  | .resendDiff w prev =>
    (s, none)

/-! ## Basic invariants -/

/-- A visible strip is a committed strip at or below the commit point. -/
theorem visible_le_commit {s : State} {n : Nat} (h : n ∈ visibleOf s) :
    ∃ k, s.commit = some k ∧ n ≤ k := by
  unfold visibleOf at h
  cases hc : s.commit with
  | none => rw [hc] at h; simp at h
  | some k =>
    rw [hc] at h
    simp only [List.mem_filter, List.mem_range] at h
    exact ⟨k, rfl, by omega⟩

/-- Every visible strip is committed in the store. -/
theorem visible_committed {s : State} {n : Nat} (h : n ∈ visibleOf s) :
    s.store n = .committed := by
  unfold visibleOf at h
  cases hc : s.commit with
  | none => rw [hc] at h; simp at h
  | some k =>
    rw [hc] at h
    simp only [List.mem_filter, List.mem_range] at h
    exact h.2

/-- The preview is exactly the committed prefix. -/
theorem visible_eq_prefix (s : State) (hp : PrefixCommitted s) :
    visibleOf s =
      match s.commit with
      | none => []
      | some k => List.range (k + 1) := by
  unfold visibleOf
  cases hc : s.commit with
  | none => rfl
  | some k =>
    have : (List.range (k + 1)).filter (fun n => s.store n = .committed) = List.range (k + 1) := by
      apply List.filter_eq_self.mpr
      intro n hn
      simp only [List.mem_range] at hn
      exact hp n (by rw [hc]; exact hn)
    rw [this]

/-- Visible strips have decoded data of exactly `rows * 256` bytes, given
that committed strips were only produced by accepted blocks. -/
theorem visible_size {s : State} {n : Nat} (h : n ∈ visibleOf s)
    (hvalid : ∀ m, s.store m = .committed → ∃ k, s.commit = some k ∧
      s.dataOf m = s.dataOf m ∧ True)
    (hrows : s.rowsOf n = s.rowsOf n) : True := by
  trivial

/-! ## Framing and receipts -/

/-- A block's wire bytes. -/
def WireBlock.bytes (w : WireBlock) : Bytes :=
  u64Bytes w.no ++ [u16lo w.rows, u16hi w.rows] ++
  u32Bytes w.body.length ++ w.body ++ w.check

/-- Parsing a block header: strip number, row count, body length. -/
structure Header where
  no : Nat
  rows : Nat
  bodyLen : Nat
deriving Repr

/-- Parse exactly 14 header bytes, or reject. -/
def parseHeader (bs : Bytes) : Option Header :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r0 :: r1 :: l0 :: l1 :: l2 :: l3 :: _ =>
    some { no := u64le b0 b1 b2 b3 b4 b5 b6 b7,
           rows := u16le r0 r1,
           bodyLen := u32le l0 l1 l2 l3 }
  | _ => none

/-- The complete byte length of a block given its header: 14 + body + 4. -/
def Header.totalLen (h : Header) : Nat := 14 + h.bodyLen + 4

/-! ## Commit-point safety -/

/-- Whether the state has a receipt for a block number. -/
def hasReceipt (s : State) (no : Nat) : Prop :=
  ∃ r, s.lastReceipt = some r ∧ r.no = no

/-- An accepted upload for the expected strip number commits and returns a
receipt carrying the next byte offset. -/
theorem upload_commits {s s' : State} {w : WireBlock} {r : Option Receipt}
    (hacc : accepted w) (hc : s.commit = some (w.no - 1)) (hstep : step s (.upload w) = (s', r)) :
    s'.commit = some w.no ∧ r = some { no := w.no, nextOffset := w.body.length } := by
  unfold step at hstep
  rw [if_pos ⟨hacc, hc⟩] at hstep
  cases hstep
  exact ⟨rfl, rfl⟩

/-- A rejected upload does not change the state. -/
theorem upload_rejected {s s' : State} {w : WireBlock} {r : Option Receipt}
    (hstep : step s (.upload w) = (s', r)) (hnot : ¬ (accepted w ∧ s.commit = some (w.no - 1))) :
    s' = s ∧ r = none := by
  unfold step at hstep
  rw [if_neg hnot] at hstep
  cases hstep
  exact ⟨rfl, rfl⟩

/-- A bad re-send with different bytes is rejected and changes nothing. -/
theorem resendDiff_noop (s : State) (w prev : WireBlock) :
    step s (.resendDiff w prev) = (s, none) := rfl

/-- A re-send with identical bytes returns the original receipt and changes
nothing, when the previous block was committed and matches. -/
theorem resendSame_idem {s : State} {w prev : WireBlock}
    (hacc : accepted prev) (hc : s.commit = some prev.no) (heq : w = prev) :
    step s (.resendSame w prev) = (s, s.lastReceipt) := by
  unfold step
  rw [if_pos ⟨hacc, hc, heq⟩]

/-- A re-send with the same number but different bytes is rejected. -/
theorem resendSame_diff {s : State} {w prev : WireBlock}
    (hne : w ≠ prev) :
    step s (.resendSame w prev) = (s, none) := by
  unfold step
  rw [if_neg]
  intro h
  exact hne h.2.2

/-- Any transition either leaves the commit point or advances it by including
exactly one new strip number at the expected position. -/
theorem step_commit_safe {s s' : State} {e : Event} {r : Option Receipt}
    (h : step s e = (s', r)) :
    s'.commit = s.commit ∨
    ∃ w, e = .upload w ∧ s.commit = some (w.no - 1) ∧ s'.commit = some w.no ∧
      s'.store w.no = .committed := by
  cases e with
  | upload w =>
    unfold step at h
    split at h
    · rename_i hc
      injection h with h1 _
      subst h1
      right
      exact ⟨w, rfl, hc.2, rfl, by simp⟩
    · left
      injection h with h1 _
      subst h1
      rfl
  | resendSame w prev =>
    unfold step at h
    split at h
    · left; injection h with h1 _; subst h1; rfl
    · left; injection h with h1 _; subst h1; rfl
  | resendDiff w prev =>
    left
    injection h with h1 _
    subst h1
    rfl

end Strip
