module

public import Proofs.Beal.VariableLocalRank
import Mathlib.Tactic

/-! # Relative unit rank for conductor 91

Three six-by-six inverse matrices and the full order of 7 modulo 13
give rank eighteen for the local test.
-/

@[expose] public section
namespace Proofs.Beal.Variable91Rank
open VariableLocalMatrix VariableLocalRank
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (Layer 13 7 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 := by obtain ⟨k,h⟩ := hm; omega
  rcases this with rfl|rfl|rfl
  · apply packed 13 7 1 51519383195 4336294
      1322645292081672607090746808401 <;> decide +kernel
  · apply packed 13 7 3 33804834112 4336294
      1935256201888913919245757451993 <;> decide +kernel
  · apply packed 13 7 5 39615760576 4336294
      226243915327123059804814362343 <;> decide +kernel

theorem thirteen {K : Type*} [Field K] [Algebra (ZMod 7) K]
    {z : K} (hz : IsPrimitiveRoot z 13) : FullRank 13 7 z := by
  refine full_rank hz (by decide) (by decide) ?_ layers
  exact (orderOf_eq_iff (by decide : 0 < 13-1)).mpr (by decide +kernel)

#print axioms thirteen

end Proofs.Beal.Variable91Rank
