import Std
import Strip.Basic

/-!
# Streaming decoding of command bodies

`parseStep` inspects the front of a byte string and either rejects it
(`invalid`), asks for more bytes (`need`) or yields one command and the rest.
`parseFuel f bs` greedily runs at most `f` steps.  We prove:

* a step consumes at least its header, so greedy parsing terminates;
* `decodeBody` (fuel = input length) is saturated;
* `decodeBody (s ++ t)` = decode `s`, then decode the remainder glued to `t`
  (the split-independence / streaming theorem);
* encoded well-formed command lists round-trip.
-/

namespace Strip

open Cmd

/-! ## One step -/

inductive PStep where
  | invalid
  | need
  | ok (c : Cmd) (rest : Bytes)

def parseTail (tag : Byte) (lo hi : Byte) (data : Bytes) : PStep :=
  if tag.toNat = 0 then
    if u16le lo hi = 0 then .invalid
    else if u16le lo hi ≤ data.length then
      .ok (.lit (data.take (u16le lo hi))) (data.drop (u16le lo hi))
    else .need
  else if tag.toNat = 1 then
    match data with
    | b :: rest => if u16le lo hi = 0 then .invalid else .ok (.run (u16le lo hi) b) rest
    | [] => .need
  else .invalid

def parseStep : Bytes → PStep
  | [] => .need
  | tag :: rest =>
    match rest with
    | lo :: hi :: data => parseTail tag lo hi data
    | _ => .need

theorem parseStep_three (tag lo hi : Byte) (data : Bytes) :
    parseStep (tag :: lo :: hi :: data) = parseTail tag lo hi data := rfl

theorem parseTail_length {tag lo hi : Byte} {data : Bytes} {c : Cmd} {rest : Bytes}
    (h : parseTail tag lo hi data = .ok c rest) : rest.length + 3 ≤ data.length + 2 := by
  unfold parseTail at h
  by_cases h0 : tag.toNat = 0
  · rw [if_pos h0] at h
    by_cases hz : u16le lo hi = 0
    · rw [if_pos hz] at h; cases h
    · rw [if_neg hz] at h
      by_cases hle : u16le lo hi ≤ data.length
      · rw [if_pos hle] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_drop]
        omega
      · rw [if_neg hle] at h; cases h
  · rw [if_neg h0] at h
    by_cases h1 : tag.toNat = 1
    · rw [if_pos h1] at h
      match hd : data with
      | [] => simp [hd] at h
      | b :: r =>
        simp only [hd] at h
        by_cases hz : u16le lo hi = 0
        · rw [if_pos hz] at h; cases h
        · rw [if_neg hz] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [List.length_cons]
          omega
    · rw [if_neg h1] at h; cases h

theorem parseStep_length {bs : Bytes} {c : Cmd} {rest : Bytes}
    (h : parseStep bs = .ok c rest) : rest.length < bs.length := by
  match bs with
  | [] => simp [parseStep] at h
  | tag :: tl =>
    match tl with
    | [] => simp [parseStep] at h
    | [_] => simp [parseStep] at h
    | lo :: hi :: data =>
      rw [parseStep_three] at h
      have := parseTail_length h
      simp only [List.length_cons]
      omega

/-! ## Appending bytes -/

theorem parseTail_append_ok {tag lo hi : Byte} {data : Bytes} {c : Cmd} {rest : Bytes}
    (h : parseTail tag lo hi data = .ok c rest) (more : Bytes) :
    parseTail tag lo hi (data ++ more) = .ok c (rest ++ more) := by
  unfold parseTail at h ⊢
  by_cases h0 : tag.toNat = 0
  · rw [if_pos h0] at h ⊢
    by_cases hz : u16le lo hi = 0
    · rw [if_pos hz] at h; cases h
    · rw [if_neg hz] at h ⊢
      by_cases hle : u16le lo hi ≤ data.length
      · rw [if_pos hle] at h
        have hle2 : u16le lo hi ≤ (data ++ more).length := by
          simp only [List.length_append]; omega
        rw [if_pos hle2]
        obtain ⟨rfl, rfl⟩ := h
        rw [List.drop_append_of_le_length hle, List.take_append_of_le_length hle]
      · rw [if_neg hle] at h; cases h
  · rw [if_neg h0] at h ⊢
    by_cases h1 : tag.toNat = 1
    · rw [if_pos h1] at h ⊢
      match data with
      | [] => cases h
      | b :: r =>
        simp only [List.cons_append]
        have h' : (if u16le lo hi = 0 then (PStep.invalid : PStep)
          else .ok (.run (u16le lo hi) b) r) = .ok c rest := h
        by_cases hz : u16le lo hi = 0
        · rw [if_pos hz] at h'; cases h'
        · rw [if_neg hz]
          rw [if_neg hz] at h'
          cases h'
          rfl
    · rw [if_neg h1] at h; cases h

theorem parseStep_append {bs : Bytes} {c : Cmd} {rest : Bytes} (more : Bytes)
    (h : parseStep bs = .ok c rest) : parseStep (bs ++ more) = .ok c (rest ++ more) := by
  match bs with
  | [] => simp [parseStep] at h
  | tag :: tl =>
    match tl with
    | [] => simp [parseStep] at h
    | [_] => simp [parseStep] at h
    | lo :: hi :: data =>
      have h3 := parseStep_three tag lo hi data
      have h3' := parseStep_three tag lo hi (data ++ more)
      rw [h3] at h
      rw [show tag :: lo :: hi :: data ++ more = tag :: lo :: hi :: (data ++ more) from rfl, h3']
      exact parseTail_append_ok h more

/-- Encoding a valid command parses back exactly. -/
theorem parseStep_encode (c : Cmd) (hc : c.ok = true) (more : Bytes) :
    parseStep (c.encode ++ more) = .ok c more := by
  have hb := Cmd.ok_bounds hc
  cases c with
  | lit bs =>
    simp only [Cmd.outSize] at hb
    have hlen : bs.length < 65536 := by omega
    have hne : bs.length ≠ 0 := by omega
    change parseStep (0 :: u16lo bs.length :: u16hi bs.length :: (bs ++ more)) = .ok (.lit bs) more
    rw [parseStep_three]
    simp only [parseTail]
    rw [if_pos (by decide : (0 : Byte).toNat = 0), u16le_mk bs.length hlen, if_neg hne]
    have hle : bs.length ≤ (bs ++ more).length := by simp
    rw [if_pos hle, List.take_left, List.drop_left]
  | run n b =>
    simp only [Cmd.outSize] at hb
    have hlen : n < 65536 := by omega
    have hne : n ≠ 0 := by omega
    change parseStep (1 :: u16lo n :: u16hi n :: b :: more) = .ok (.run n b) more
    simp only [parseStep, parseTail]
    rw [if_neg (by decide : ¬ (1 : Byte).toNat = 0), if_pos (by decide : (1 : Byte).toNat = 1),
        u16le_mk n hlen, if_neg hne]

/-! ## Fuel-driven greedy parse -/

def parseFuel : Nat → Bytes → List Cmd × Bytes
  | 0, bs => ([], bs)
  | f + 1, bs =>
    match parseStep bs with
    | .ok c rest =>
      let p := parseFuel f rest
      (c :: p.1, p.2)
    | _ => ([], bs)

theorem parseFuel_zero (bs : Bytes) : parseFuel 0 bs = ([], bs) := rfl

theorem parseFuel_succ_ok {f : Nat} {bs : Bytes} {c : Cmd} {rest : Bytes}
    (h : parseStep bs = .ok c rest) :
    parseFuel (f + 1) bs = (c :: (parseFuel f rest).1, (parseFuel f rest).2) := by
  simp only [parseFuel]
  rw [h]

theorem parseFuel_succ_stop {f : Nat} {bs : Bytes}
    (h : ∀ c r, parseStep bs ≠ .ok c r) :
    parseFuel (f + 1) bs = ([], bs) := by
  unfold parseFuel
  split
  · rename_i c r heq; exact absurd heq (h c r)
  · rfl

theorem parseFuel_nostep {f : Nat} {bs : Bytes}
    (h : ∀ c r, parseStep bs ≠ .ok c r) :
    parseFuel f bs = ([], bs) := by
  cases f with
  | zero => rfl
  | succ f => exact parseFuel_succ_stop h

/-- Extra fuel only continues parsing from where the first fuel ran out. -/
theorem parseFuel_add (f g : Nat) (bs : Bytes) :
    parseFuel (f + g) bs =
      ((parseFuel f bs).1 ++ (parseFuel g (parseFuel f bs).2).1,
       (parseFuel g (parseFuel f bs).2).2) := by
  induction f generalizing bs with
  | zero => simp [parseFuel_zero]
  | succ f ih =>
    rw [Nat.succ_add]
    cases hs : parseStep bs with
    | ok c rest =>
      rw [parseFuel_succ_ok hs, ih rest, parseFuel_succ_ok hs]
      simp
    | need =>
      have hn : ∀ c r, parseStep bs ≠ .ok c r := fun c r hc => by rw [hs] at hc; cases hc
      show parseFuel (Nat.succ (f + g)) bs =
        ((parseFuel (Nat.succ f) bs).1 ++ (parseFuel g (parseFuel (Nat.succ f) bs).2).1,
         (parseFuel g (parseFuel (Nat.succ f) bs).2).2)
      rw [parseFuel_succ_stop (f := f + g) hn, parseFuel_succ_stop (f := f) hn,
          parseFuel_nostep hn]
      simp [parseFuel_zero]
    | invalid =>
      have hn : ∀ c r, parseStep bs ≠ .ok c r := fun c r hc => by rw [hs] at hc; cases hc
      show parseFuel (Nat.succ (f + g)) bs =
        ((parseFuel (Nat.succ f) bs).1 ++ (parseFuel g (parseFuel (Nat.succ f) bs).2).1,
         (parseFuel g (parseFuel (Nat.succ f) bs).2).2)
      rw [parseFuel_succ_stop (f := f + g) hn, parseFuel_succ_stop (f := f) hn,
          parseFuel_nostep hn]
      simp [parseFuel_zero]

def Saturated (bs : Bytes) : Prop := ∀ c r, parseStep bs ≠ .ok c r

theorem parseFuel_saturated (f : Nat) (bs : Bytes) (h : bs.length ≤ f) :
    Saturated (parseFuel f bs).2 := by
  induction f generalizing bs with
  | zero =>
    have : bs = [] := by
      match bs with
      | [] => rfl
      | _ :: _ => simp at h
    subst this
    intro c r hc
    simp [parseFuel_zero, parseStep] at hc
  | succ f ih =>
    cases hs : parseStep bs with
    | ok c rest =>
      rw [parseFuel_succ_ok hs]
      exact ih rest (by have := parseStep_length hs; omega)
    | need =>
      rw [parseFuel_succ_stop (fun c r hc => by rw [hs] at hc; cases hc)]
      intro c r hc
      rw [hs] at hc; cases hc
    | invalid =>
      rw [parseFuel_succ_stop (fun c r hc => by rw [hs] at hc; cases hc)]
      intro c r hc
      rw [hs] at hc; cases hc

/-- Saturated parses do not change when given more fuel. -/
theorem parseFuel_stable {f g : Nat} {bs : Bytes}
    (h : Saturated (parseFuel f bs).2) :
    parseFuel (f + g) bs = parseFuel f bs := by
  rw [parseFuel_add]
  generalize hp : parseFuel f bs = p at h ⊢
  obtain ⟨cs, r⟩ := p
  simp only at h ⊢
  rw [parseFuel_nostep (f := g) h]
  simp

/-- One-shot decode of a byte body: parse with fuel equal to its length. -/
def decodeBody (bs : Bytes) : List Cmd × Bytes := parseFuel bs.length bs

theorem decodeBody_nil : decodeBody [] = ([], []) := rfl

theorem parseFuel_length_eq {bs : Bytes} {n : Nat} (hn : bs.length ≤ n) :
    parseFuel bs.length bs = parseFuel n bs := by
  have hn' : n = bs.length + (n - bs.length) := by omega
  rw [hn']
  exact (parseFuel_stable (parseFuel_saturated bs.length bs (Nat.le_refl _))).symm

theorem decodeBody_succ_ok {bs : Bytes} {c : Cmd} {rest : Bytes}
    (h : parseStep bs = .ok c rest) (hne : bs ≠ []) :
    decodeBody bs = (c :: (decodeBody rest).1, (decodeBody rest).2) := by
  match bs with
  | [] => contradiction
  | hd :: tl =>
    have hlen : (hd :: tl).length = ((hd :: tl).length - 1) + 1 := by
      simp only [List.length_cons]; omega
    have hge : rest.length ≤ tl.length := by
      have := parseStep_length h
      simp only [List.length_cons] at this
      omega
    have hlen2 : (hd :: tl).length - 1 = tl.length := by
      simp only [List.length_cons]; omega
    unfold decodeBody
    rw [hlen, parseFuel_succ_ok h, hlen2, parseFuel_length_eq hge]

theorem decodeBody_nonstep {bs : Bytes} (h : ∀ c r, parseStep bs ≠ .ok c r) :
    decodeBody bs = ([], bs) := by
  match bs with
  | [] => rfl
  | hd :: tl =>
    have hlen : (hd :: tl).length = ((hd :: tl).length - 1) + 1 := by
      simp only [List.length_cons]; omega
    unfold decodeBody
    rw [hlen, parseFuel_succ_stop h]

/-! ## Split independence -/

/-- Decoding `s ++ t` equals decoding `s` and then decoding `s`'s leftover
glued to `t`.  This is the streaming theorem: any split gives one-shot
decoding. -/
theorem decodeBody_append (s t : Bytes) :
    decodeBody (s ++ t) =
      ((decodeBody s).1 ++ (decodeBody ((decodeBody s).2 ++ t)).1,
       (decodeBody ((decodeBody s).2 ++ t)).2) := by
  suffices H : ∀ n, ∀ (s : Bytes), s.length = n → ∀ t,
      decodeBody (s ++ t) =
        ((decodeBody s).1 ++ (decodeBody ((decodeBody s).2 ++ t)).1,
         (decodeBody ((decodeBody s).2 ++ t)).2) from H s.length s rfl t
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs t
    match s with
    | [] => simp [decodeBody_nil]
    | hd :: tl =>
      have hs' : (hd :: tl).length = n := hs
      by_cases hstep : ∃ c rest, parseStep (hd :: tl) = .ok c rest
      · obtain ⟨c, rest, hst⟩ := hstep
        have hd1 : decodeBody (hd :: tl) = (c :: (decodeBody rest).1, (decodeBody rest).2) :=
          decodeBody_succ_ok hst (by simp)
        have hstep2 : parseStep (hd :: (tl ++ t)) = .ok c (rest ++ t) := by
          rw [show hd :: (tl ++ t) = (hd :: tl) ++ t from rfl]
          exact parseStep_append t hst
        have hd2 : decodeBody (hd :: (tl ++ t)) =
            (c :: (decodeBody (rest ++ t)).1, (decodeBody (rest ++ t)).2) :=
          decodeBody_succ_ok hstep2 (by simp)
        have hres : rest.length < n := by
          have hpt := parseStep_length hst
          simp only [List.length_cons] at hpt hs'
          omega
        rw [show (hd :: tl) ++ t = hd :: (tl ++ t) from rfl, hd2, hd1]
        rw [ih rest.length hres rest rfl t]
        simp
      · have hns : ∀ c r, parseStep (hd :: tl) ≠ .ok c r := fun c r hc => hstep ⟨c, r, hc⟩
        have hd1 : decodeBody (hd :: tl) = ([], hd :: tl) := decodeBody_nonstep hns
        rw [show (hd :: tl) ++ t = hd :: (tl ++ t) from rfl, hd1]
        simp

/-! ## Chunked feeding equals one-shot decoding -/

/-- A chunked decoder's buffer: bytes not yet consumed plus commands already
emitted. -/
structure FeedState where
  /-- Bytes not yet consumed (a proper prefix of a command). -/
  pend : Bytes
  /-- Commands emitted so far. -/
  acc : List Cmd
deriving Repr

/-- Feed one chunk: parse as much as possible, keep the unconsumed suffix. -/
def feed (st : FeedState) (chunk : Bytes) : FeedState :=
  let r := decodeBody (st.pend ++ chunk)
  { pend := r.2, acc := st.acc ++ r.1 }

def feedAll (st : FeedState) : List Bytes → FeedState
  | [] => st
  | c :: cs => feedAll (feed st c) cs

theorem feed_pend (st : FeedState) (chunk : Bytes) :
    (feed st chunk).pend = (decodeBody (st.pend ++ chunk)).2 := by
  simp [feed]

theorem feed_acc (st : FeedState) (chunk : Bytes) :
    (feed st chunk).acc = st.acc ++ (decodeBody (st.pend ++ chunk)).1 := by
  simp [feed]

theorem feed_pend_saturated (st : FeedState) (chunk : Bytes) :
    Saturated (feed st chunk).pend := by
  rw [feed_pend]
  unfold decodeBody
  exact parseFuel_saturated _ _ (by simp)

/-- Feeding arbitrary chunks equals one-shot decoding of the concatenation,
provided the initial pending buffer cannot start a command. -/
theorem feedAll_eq_decodeBody_aux :
    ∀ (st : FeedState) (chunks : List Bytes),
      Saturated st.pend →
      (feedAll st chunks).pend = (decodeBody (st.pend ++ chunks.flatten)).2 ∧
      (feedAll st chunks).acc = st.acc ++ (decodeBody (st.pend ++ chunks.flatten)).1 := by
  intro st chunks
  induction chunks generalizing st with
  | nil =>
    intro hsat
    simp only [feedAll, List.flatten_nil, List.append_nil]
    rw [decodeBody_nonstep hsat]
    exact ⟨rfl, by simp⟩
  | cons c cs ih =>
    intro hsat
    simp only [feedAll]
    have hst' : Saturated (feed st c).pend := feed_pend_saturated st c
    have hrec := ih (feed st c) hst'
    have hsplit := decodeBody_append (st.pend ++ c) cs.flatten
    have hflat : (st.pend ++ (c :: cs).flatten) = (st.pend ++ c) ++ cs.flatten := by simp
    have hp : (feed st c).pend = (decodeBody (st.pend ++ c)).2 := feed_pend st c
    have ha : (feed st c).acc = st.acc ++ (decodeBody (st.pend ++ c)).1 := feed_acc st c
    simp only [hflat]
    rw [hsplit]
    refine ⟨?_, ?_⟩
    · rw [hrec.1, hp]
    · rw [hrec.2, ha, hp]
      simp only [List.append_assoc]

/-- The streaming decoder agrees with one-shot decoding for any chunking. -/
theorem feedAll_eq_decodeBody (chunks : List Bytes) :
    (feedAll ⟨[], []⟩ chunks).pend = (decodeBody chunks.flatten).2 ∧
    (feedAll ⟨[], []⟩ chunks).acc = (decodeBody chunks.flatten).1 := by
  have h := feedAll_eq_decodeBody_aux ⟨[], []⟩ chunks (fun c r hc => by cases hc)
  simpa using h

end Strip
