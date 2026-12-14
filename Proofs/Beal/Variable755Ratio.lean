module

public import Proofs.Beal.Variable755ClassNumber
public import Proofs.Beal.Variable755Lower
public import Proofs.Beal.Variable755Transfer
public import Proofs.Beal.Variable755Real
import Mathlib.Tactic

/-! # The two class conditions at (151,5)

The class number of the tame field has exact five-part 25. The two
witnesses exhaust it. They disappear under the ratio map and are both
inverted by the involution fixing the 151st roots.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Ratio
open NumberField VariableClassAction Variable755Field
open Variable755Power (ratio)
open Variable755Lower (G lower)
open Variable755Involution (s fix)
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem exact_part : 25 ∣ classNumber K ∧ ¬125 ∣ classNumber K :=
  ⟨Variable755Lower.divides,Variable755ClassNumber.class_number_bound⟩

theorem residual {H : Subgroup G} (hH : Nat.card H = 25) : Nat.Coprime 5 H.index := by
  apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
  intro h
  have bound := H.card_mul_index
  rw [hH,Nat.card_eq_fintype_card (α:=G)] at bound
  apply exact_part.2
  change 25*5 ∣ Fintype.card G
  rw [←bound]
  exact Nat.mul_dvd_mul_left _ h

theorem ratio_prime : Nat.Coprime 5 (Nat.card (ratio K E J).range) := by
  obtain ⟨H,hH,ker,_⟩ := lower
  rw [← Subgroup.index_ker]
  exact (residual hH).of_dvd_right (Subgroup.index_dvd_of_le ker)

theorem inv (x : G) (hx : x^5=1) : action K s x = x⁻¹ := by
  obtain ⟨H,hH,_,hs⟩ := lower
  apply hs
  apply (QuotientGroup.eq_one_iff x).mp
  have cop := residual hH
  rw [Subgroup.index_eq_card] at cop
  rw [←orderOf_eq_one_iff,← Nat.dvd_one,←cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow,hx]; rfl))
    (orderOf_dvd_natCard _)

theorem no_inverted : VariableDetection.NoInvertedClasses 5 J :=
  Variable755Transfer.no_inverted ratio_prime

theorem norm_classes : VariableRealFactor.NormClasses 5 (CyclotomicField 151 ℚ) :=
  Variable755Real.norm_classes s fix inv

theorem small : Nat.Coprime 5 (classNumber (CyclotomicField 151 ℚ)) :=
  Variable755Real.class_number s fix inv

#print axioms exact_part
#print axioms ratio_prime
#print axioms inv
#print axioms no_inverted
#print axioms norm_classes
#print axioms small

end
end Proofs.Beal.Variable755Ratio
