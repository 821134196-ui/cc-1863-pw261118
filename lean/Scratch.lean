import Std
import Strip.Basic
import Strip.Decode
namespace Strip

/-- If the front cannot step, no extension can step in a way that uses only
the front's bytes.  We need: `parseStep (a ++ t)` succeeds iff `parseStep a`
succeeds, because `parseStep` only depends on a bounded prefix. -/
example (a t : Bytes) : (∃ c r, parseStep (a ++ t) = .ok c r) → (∃ c r, parseStep a = .ok c r) := by
  intro ⟨c, r, h⟩
  -- Step on a++t consumes ≤ 4 header bytes + declared payload.
  -- If a is a prefix and the step on a++t succeeded, then trimming the input
  -- to its consumed prefix and re-parsing gives the same step; that prefix
  -- is not necessarily inside a.  So this statement is false when `a` is
  -- shorter than the header.  Check: a = [], t = [0,1,0,65], parseStep t = ok.
  sorry

end Strip
