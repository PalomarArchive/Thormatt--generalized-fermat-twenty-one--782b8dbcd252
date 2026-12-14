module

public import Proofs.Beal.VariableSplitPlaceClosure
import Mathlib.Tactic

/-! # An invariant additive valuation on every algebraic overfield -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceIsometry
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceClosure
open scoped Valued
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

attribute [local instance] VariableSplitPlaceClosure.rank

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

def order (x : Ω) := (rational Ω x).choose

theorem spec (x : Ω) : size (order Ω x) = spectralNorm K Ω x := (rational Ω x).choose_spec

def v : AddValuation Ω (WithTop ℚ) := AddValuation.of (order Ω) (by
    apply strict.injective
    rw [spec,spectralNorm_zero,top]) (by
    apply strict.injective
    rw [spec,spectralNorm_one,←WithTop.coe_zero,coe]
    simp) (by
    intro x y
    have t := (isNonarchimedean_spectralNorm (K:=K) (L:=Ω)) x y
    rw [min_le_iff,←strict.le_iff_ge,←strict.le_iff_ge,spec,spec,spec,←le_max_iff]
    exact t) (by
    intro x y
    apply strict.injective
    rw [add,spec,spec,spec]
    exact spectralAlgNorm_mul x y)

theorem value (x : Ω) : size (v Ω x) = spectralNorm K Ω x := spec Ω x

theorem compat (x : K) : v Ω (algebraMap K Ω x) =
    WithTop.map (fun n : ℤ => (n:ℚ)) (data.v x) := by
  apply strict.injective
  rw [value,base,spectralNorm_extends]

theorem fixed (σ : Gal(Ω/K)) (x : Ω) : v Ω (σ x) = v Ω x := by
  apply strict.injective
  rw [value,value,←spectralNorm_eq_of_equiv σ x]

#print axioms compat
#print axioms fixed

end
end Proofs.Beal.VariableSplitPlaceIsometry
