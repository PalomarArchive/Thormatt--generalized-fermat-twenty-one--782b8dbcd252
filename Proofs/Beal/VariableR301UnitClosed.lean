module

public import Proofs.Beal.VariableR301UnitBoundary
public import Proofs.Beal.VariableSplitSymbolBoundaryZero
import Mathlib.Tactic

/-! # Local projection and zero boundary for the signed unit family

The global exterior identity has right side T ∧ D. The first factor
is a 43rd power in the local field since the embedding factors through
the first radical extension. Thus every pair of local characters gives
zero. The left translation by s rotates the local arguments.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitClosed
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitWord VariableR301UnitBoundary VariableSplitSymbolCoordinate
open VariableSplitSymbolBoundaryZero VariableSplitFiltrationTop VariableSplitFiltrationResidue
open VariableSplitFiltrationStep
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

abbrev J (m : ℕ) := Δ × Index m
variable (m : ℕ)

variable {K : Type*} [Field K] (ι : E →+* K)

def arg (k : J m) := ι (b k.1 (A m k.2))

variable {m} (hm : VariableR301Centered.Good m)
include hm in
theorem projected {P : Place K 43} (w : Action P)
    (hz : w.z = 3^m) (ext : ∀ x, ι (b s x) = w.σ (ι x)) :
    Projected w (arg m ι) (a m) := by
  refine ⟨(Equiv.mulLeft s).prodCongr (Equiv.refl (Index m)),?_⟩
  rintro ⟨d,i⟩
  change ι (b (s*d) (A m i)) = w.σ (ι (b d (A m i))) ∧ w.z * a m (s*d,i) = a m (d,i)
  rw [map_mul,AlgEquiv.mul_apply,ext,hz]
  exact ⟨rfl,weight hm d i⟩

private def pull (L : K → ZMod 43) (x : E) : ZMod 43 := by
  classical
  exact if x = 0 then 0 else L (ι x)

private theorem pulled {L : K → ZMod 43} (h : Character L) : Functional (pull ι L) := by
  classical
  refine ⟨by simp [pull],?_⟩
  intro x y hx hy
  simp only [pull,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),map_mul]
  exact h ((map_ne_zero_iff ι ι.injective).mpr hx) ((map_ne_zero_iff ι ι.injective).mpr hy)

private theorem kills {L : K → ZMod 43} (h : Character L) {t : K} (ht : t^43 = ι (T m)) :
    pull ι L (T m) = 0 := by
  classical
  by_cases e : T m = 0
  · simp [pull,e]
  have nt : t ≠ 0 := by
    intro z
    exact e (ι.map_eq_zero_iff.mp (ht.symm.trans (by rw [z,zero_pow (by decide)])))
  rw [pull,ite_eq_right e,←ht]
  have p := h.zpow nt (43:ℤ)
  rw [zpow_ofNat] at p
  rw [p,show ((43:ℤ):ZMod 43) = 0 by decide,zero_mul]

include hm in
theorem closed {t : K} (ht : t^43 = ι (T m)) : Closed (arg m ι) (a m) := by
  classical
  intro L M h k
  have v := exterior hm _ _ (pulled ι h) (pulled ι k)
  rw [kills ι h ht,kills ι k ht,zero_mul,mul_zero,sub_zero] at v
  refine Eq.trans (Finset.sum_congr rfl ?_) v
  rintro ⟨d,i⟩ _
  have hx : b d (A m i) ≠ 0 := (map_ne_zero_iff _ (b d).injective).mpr (terms hm i).1
  have hy : 1-b d (A m i) ≠ 0 :=
    sub_ne_zero.mpr fun e => (terms hm i).2.1 ((b d).injective (e.symm.trans (map_one _).symm))
  simp only [wedge,arg,pull,ite_eq_right hx,ite_eq_right hy,map_sub,map_one]

#print axioms projected
#print axioms closed
end
end Proofs.Beal.VariableR301UnitClosed
