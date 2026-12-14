module

public import Proofs.Beal.VariableLocalRank
import Mathlib.Tactic

/-! # Relative unit rank for conductor 143

Five cyclic differences and five six-by-six inverses are checked in
the prime field. The generic separation theorem gives rank thirty.
-/

@[expose] public section
namespace Proofs.Beal.Variable143Rank
open VariableLocalMatrix VariableLocalRank
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 11) :
    Nonempty (Layer 13 11 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by obtain ⟨k,h⟩ := hm; omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · apply packed 13 11 1 3107044092955 4336294
      15445889589286849151164967942040675529 <;> decide +kernel
  · apply packed 13 11 3 241031301104 4336294
      27723145313161414755520714199266601491 <;> decide +kernel
  · apply packed 13 11 5 236136668394 4336294
      9782909590465512737985269084405281399 <;> decide +kernel
  · apply packed 13 11 7 243656578814 4336294
      16817791873101538651073896710545098169 <;> decide +kernel
  · apply packed 13 11 9 247549327894 4336294
      11538908025533329380173993421115788691 <;> decide +kernel

theorem thirteen {K : Type*} [Field K] [Algebra (ZMod 11) K]
    {z : K} (hz : IsPrimitiveRoot z 13) : FullRank 13 11 z := by
  refine full_rank hz (by decide) (by decide) ?_ layers
  exact (orderOf_eq_iff (by decide : 0 < 13-1)).mpr (by decide +kernel)

#print axioms thirteen

end Proofs.Beal.Variable143Rank
