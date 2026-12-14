module

public import Proofs.Beal.VariableThreeSupport
public import Proofs.Beal.VariableExclusion
import Mathlib.Tactic

/-! # Signed representatives with an extra prime in the scale

The old good-prime computation applies away from the added prime.
At that prime the action on the residue field is a Frobenius power,
so every inverted representative has order zero.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeExclusion
open NumberField IsDedekindDomain VariableAwayFields VariableThreeSupport
open VariableCover VariableLocalization VariableExclusion VariableExceptional
noncomputable section
set_option maxHeartbeats 1400000

variable {p q ℓ : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact ℓ.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable (h : Range p q) (condition : AtPrime h ℓ)
include condition

theorem orders {ξ β s w : E} (hξ : IsPrimitiveRoot ξ q) (fix : j E h ξ = ξ)
    (odd : Odd p) (hw : IsPrimitiveRoot w p) (hs : Scale p q w s)
    (hb : β = (ℓ:E)*s*((1+w)/(1-w))) (x : Eˣ) (inverted : j E h (x:E) = (x:E)⁻¹)
    (good : ∀ v : HeightOneSpectrum (𝓞 E), (∃ γ, v.valuation E (2*β) = γ^q) →
      (q:ℤ) ∣ WithZero.log (v.valuation E (x:E))) (v : HeightOneSpectrum (𝓞 E)) :
    (q:ℤ) ∣ WithZero.log (v.valuation E (x:E)) := by
  by_cases bad : (ℓ : 𝓞 E) ∈ v.asIdeal
  · rw [order_zero E h condition inverted v bad]
    exact dvd_zero _
  by_cases cond : (p : 𝓞 E) ∈ v.asIdeal
  · rw [exceptional_order (j E h) hξ fix inverted v cond]
    exact dvd_zero _
  have u : v.valuation E (ℓ:E) = 1 := by
    simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K:=E)).mpr bad
  obtain ⟨γ,hγ⟩ := good_beta odd hw hs rfl v
    (by simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K:=E)).mpr cond)
  apply good v
  refine ⟨γ,?_⟩
  rw [hb,mul_assoc (ℓ:E),mul_left_comm,map_mul,u,one_mul,hγ]

variable [Fact (Odd q)] {F : Type*} [Field F] [Algebra F E] {d : F}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]

theorem representatives {ξ β s w : E}
    (hξ : IsPrimitiveRoot ξ q) (jξ : j E h ξ = ξ) (odd : Odd p)
    (hw : IsPrimitiveRoot w p) (hs : Scale p q w s)
    (hb : β = (ℓ:E)*s*((1+w)/(1-w))) (hβ : β^2 = algebraMap F E d)
    (fix : ∀ a : F, j E h (algebraMap F E a) = algebraMap F E a) (neg : j E h β = -β)
    (P : ClassGroup (Cover q d)) :
    ∃ x : Eˣ, signedCharacter q β hβ P = powerClass q x ∧ Admissible q (j E h) x := by
  obtain ⟨x,hx,inv,good⟩ := VariableGoodPrime.representative β hβ (j E h).toRingHom fix neg P
  exact ⟨x,hx,inv,orders E h condition hξ jξ odd hw hs hb x inv good⟩

#print axioms orders
#print axioms representatives
end
end Proofs.Beal.VariableThreeExclusion
