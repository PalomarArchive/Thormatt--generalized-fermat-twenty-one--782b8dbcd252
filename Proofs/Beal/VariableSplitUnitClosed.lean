module

public import Proofs.Beal.VariableSplitUnitFinal
public import Proofs.Beal.VariableSplitSymbolBoundaryZero
import Mathlib.Tactic

/-! # Local projection and zero boundary for the signed unit family

The global exterior identity has right side T ∧ D₄. The first factor
is a 29th power in the local field since the embedding factors through
the first radical extension. Thus every pair of local characters gives
zero. The left translation by s rotates the local arguments.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitClosed
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitWord VariableSplitUnitBoundary VariableSplitSymbolCoordinate
open VariableSplitSymbolBoundaryZero VariableSplitFiltrationTop VariableSplitFiltrationResidue
open VariableSplitFiltrationStep
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

abbrev J := Δ × Index

variable {K : Type*} [Field K] (ι : E →+* K)

def arg (k : J) := ι (b k.1 (A k.2))

theorem projected {P : Place K 29} (w : Action P)
    (hz : w.z = 2^19) (ext : ∀ x, ι (b s x) = w.σ (ι x)) :
    Projected w (arg ι) a := by
  refine ⟨(Equiv.mulLeft s).prodCongr (Equiv.refl Index),?_⟩
  rintro ⟨d,i⟩
  change ι (b (s*d) (A i)) = w.σ (ι (b d (A i))) ∧ w.z * a (s*d,i) = a (d,i)
  rw [map_mul,AlgEquiv.mul_apply,ext,hz]
  exact ⟨rfl,weight d i⟩

private def pull (L : K → ZMod 29) (x : E) : ZMod 29 := by
  classical
  exact if x = 0 then 0 else L (ι x)

private theorem pulled {L : K → ZMod 29} (h : Character L) : Functional (pull ι L) := by
  classical
  refine ⟨by simp [pull],?_⟩
  intro x y hx hy
  simp only [pull,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),map_mul]
  exact h ((map_ne_zero_iff ι ι.injective).mpr hx) ((map_ne_zero_iff ι ι.injective).mpr hy)

private theorem kills {L : K → ZMod 29} (h : Character L) {t : K} (ht : t^29 = ι T) :
    pull ι L T = 0 := by
  classical
  by_cases e : T = 0
  · simp [pull,e]
  have nt : t ≠ 0 := by
    intro z
    exact e (ι.map_eq_zero_iff.mp (ht.symm.trans (by rw [z,zero_pow (by decide)])))
  rw [pull,ite_eq_right e,←ht]
  have p := h.zpow nt (29:ℤ)
  rw [zpow_ofNat] at p
  rw [p,show ((29:ℤ):ZMod 29) = 0 by decide,zero_mul]

theorem closed {t : K} (ht : t^29 = ι T) : Closed (arg ι) a := by
  classical
  intro L M h k
  have v := exterior _ _ (pulled ι h) (pulled ι k)
  rw [kills ι h ht,kills ι k ht,zero_mul,mul_zero,sub_zero] at v
  refine Eq.trans (Finset.sum_congr rfl ?_) v
  rintro ⟨d,i⟩ _
  have hx : b d (A i) ≠ 0 := (map_ne_zero_iff _ (b d).injective).mpr (terms i).1
  have hy : 1-b d (A i) ≠ 0 :=
    sub_ne_zero.mpr fun e => (terms i).2.1 ((b d).injective (e.symm.trans (map_one _).symm))
  simp only [wedge,arg,pull,ite_eq_right hx,ite_eq_right hy,map_sub,map_one]

#print axioms projected
#print axioms closed
end
end Proofs.Beal.VariableSplitUnitClosed
