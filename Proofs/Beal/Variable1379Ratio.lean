module

public import Proofs.Beal.Variable1379ClassNumber
public import Proofs.Beal.Variable1379Lower
public import Proofs.Beal.Variable1379Transfer
public import Proofs.Beal.Variable1379Real
import Mathlib.Tactic

/-! # The two class conditions at (197,7)

The class number of the tame field has exact seven-part 7. The witness
generates the full seven-primary subgroup. Its image under the ratio map
is trivial and the involution fixing the 197th roots acts by inversion.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Ratio
open NumberField VariableClassAction Variable1379Field
open Variable755Power (ratio)
open Variable1379Lower (G lower)
open Variable1379Involution (s fix)
open scoped Variable1379Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem exact_part : 7 ∣ classNumber K ∧ ¬49 ∣ classNumber K :=
  ⟨Variable1379Lower.divides,Variable1379ClassNumber.class_number_bound⟩

theorem residual {H : Subgroup G} (hH : Nat.card H = 7) : Nat.Coprime 7 H.index := by
  apply (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
  intro h
  have bound := H.card_mul_index
  rw [hH,Nat.card_eq_fintype_card (α:=G)] at bound
  apply exact_part.2
  change 7*7 ∣ Fintype.card G
  rw [←bound]
  exact Nat.mul_dvd_mul_left _ h

theorem ratio_prime : Nat.Coprime 7 (Nat.card (ratio K E J).range) := by
  obtain ⟨H,hH,ker,_⟩ := lower
  rw [← Subgroup.index_ker]
  exact (residual hH).of_dvd_right (Subgroup.index_dvd_of_le ker)

theorem inv (x : G) (hx : x^7=1) : action K s x = x⁻¹ := by
  obtain ⟨H,hH,_,hs⟩ := lower
  apply hs
  apply (QuotientGroup.eq_one_iff x).mp
  have cop := residual hH
  rw [Subgroup.index_eq_card] at cop
  rw [←orderOf_eq_one_iff,← Nat.dvd_one,←cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow,hx]; rfl))
    (orderOf_dvd_natCard _)

theorem no_inverted : VariableDetection.NoInvertedClasses 7 J :=
  Variable1379Transfer.no_inverted ratio_prime

theorem norm_classes : VariableRealFactor.NormClasses 7 (CyclotomicField 197 ℚ) :=
  Variable1379Real.norm_classes s fix inv

theorem small : Nat.Coprime 7 (classNumber (CyclotomicField 197 ℚ)) :=
  Variable1379Real.class_number s fix inv

#print axioms exact_part
#print axioms ratio_prime
#print axioms inv
#print axioms no_inverted
#print axioms norm_classes
#print axioms small

end
end Proofs.Beal.Variable1379Ratio
