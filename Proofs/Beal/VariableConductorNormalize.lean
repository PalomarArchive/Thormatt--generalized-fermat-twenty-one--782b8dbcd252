module

public import Proofs.Beal.VariableConductorTrace
public import Proofs.Beal.VariableTransfer
import all Proofs.Beal.VariableTransfer
import Mathlib.Tactic

/-! # A conjugate pair of relatively prime integral ideals

Replace a stable fractional ideal I by I/(I+jI). The conjugates now
sum to one and their quotient still represents the original quotient.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorNormalize
open NumberField VariableClassAction FractionalIdeal
open VariableQuotient (FI)
noncomputable section
set_option maxHeartbeats 1100000
variable {E : Type*} [Field E] [NumberField E]
variable (I : (FI E)ˣ) (j : E ≃+* E)

def common : (FI E)ˣ :=
  Units.mk0 ((I : FI E) + (ideal E j I : FI E)) (by
    intro h
    rw [←FractionalIdeal.sup_eq_add] at h
    exact I.ne_zero (le_bot_iff.mp (le_sup_left.trans_eq h)))

theorem common_fixed (σ : E ≃+* E) (hi : ideal E σ I = I)
    (hj : ideal E σ (ideal E j I) = ideal E j I) :
    ideal E σ (common I j) = common I j := by
  apply Units.ext
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ)
    ((I : FI E) + (ideal E j I : FI E)) = (I : FI E) + (ideal E j I : FI E)
  rw [map_add]
  exact congrArg₂ (· + ·) (congrArg Units.val hi) (congrArg Units.val hj)

theorem common_self (hj : j^2=1) : ideal E j (common I j) = common I j := by
  apply Units.ext
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv j)
    ((I : FI E) + (ideal E j I : FI E)) = (I : FI E) + (ideal E j I : FI E)
  rw [map_add,add_comm (I : FI E)]
  change (ideal E j I : FI E) + (ideal E j (ideal E j I) : FI E) = _
  rw [←ideal_mul,←pow_two,hj,ideal_one]

def reduced : (FI E)ˣ := I / common I j

theorem fixed (σ : E ≃+* E) (h : σ*j=j*σ) (hi : ideal E σ I = I) :
    ideal E σ (reduced I j) = reduced I j := by
  rw [reduced,map_div,common_fixed I j σ hi (by rw [←ideal_mul,h,ideal_mul,hi]),hi]

theorem quotient (hj : j^2=1) :
    reduced I j / ideal E j (reduced I j) = I / ideal E j I := by
  rw [reduced,map_div,common_self I j hj]
  exact div_div_div_cancel_right _ _ _

theorem sum (hj : j^2=1) :
    (reduced I j : FI E) + (ideal E j (reduced I j) : FI E) = 1 := by
  rw [reduced,map_div,common_self I j hj,div_eq_mul_inv,div_eq_mul_inv,
    Units.val_mul,Units.val_mul,←add_mul]
  exact (common I j).val_inv

theorem integral (hj : j^2=1) :
    ∃ A : Ideal (𝓞 E), (A:FI E) = (reduced I j : FI E) ∧
      A ⊔ A.map (RingOfIntegers.mapRingEquiv j).toRingHom = ⊤ := by
  have h := sum I j hj
  have le : (reduced I j : FI E) ≤ 1 := by
    rw [←h,←FractionalIdeal.sup_eq_add]
    exact le_sup_left
  obtain ⟨A,ha⟩ := le_one_iff_exists_coeIdeal.mp le
  refine ⟨A,ha,(coeIdeal_inj (K:=E)).mp ?_⟩
  rw [coeIdeal_sup,coeIdeal_top,←VariableTransfer.transport,ha]
  exact h

theorem stable_integral {A : Ideal (𝓞 E)} (ha : (A:FI E) = (I:FI E))
    (σ : E ≃+* E) (hi : ideal E σ I = I) : A.map (RingOfIntegers.mapRingEquiv σ).toRingHom = A := by
  apply (coeIdeal_inj (K:=E)).mp
  rw [←VariableTransfer.transport,ha]
  exact congrArg Units.val hi

#print axioms quotient
#print axioms integral
#print axioms fixed
#print axioms stable_integral
end
end Proofs.Beal.VariableConductorNormalize
