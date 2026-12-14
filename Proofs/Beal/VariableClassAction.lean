module

public import Proofs.Beal.VariableQuotient
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.Tactic

/-! # The action of field automorphisms on ideal classes

The induced permutation on invertible fractional ideals preserves
principal ideals. Descent through the surjective class map gives an
action on the class group compatible with multiplication and powers.
-/

@[expose] public section
namespace Proofs.Beal.VariableClassAction

open NumberField FractionalIdeal
open VariableQuotient (FI)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000

variable (E : Type*) [Field E] [NumberField E]

/-- Transport of invertible fractional ideals along a field automorphism. -/
def ideal (σ : E ≃+* E) : (FI E)ˣ ≃* (FI E)ˣ :=
  Units.mapEquiv (ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ)).toMulEquiv

theorem ideal_one (I : (FI E)ˣ) : ideal E 1 I = I := by
  have h : RingOfIntegers.mapRingEquiv (1 : E ≃+* E) = RingEquiv.refl (𝓞 E) := by
    ext
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv (1 : E ≃+* E)) _ = _
  rw [h,ringEquivOfRingEquiv_refl]
  rfl

theorem ideal_mul (σ τ : E ≃+* E) (I : (FI E)ˣ) :
    ideal E (σ*τ) I = ideal E σ (ideal E τ I) := by
  have h : RingOfIntegers.mapRingEquiv (σ*τ) =
      (RingOfIntegers.mapRingEquiv τ).trans (RingOfIntegers.mapRingEquiv σ) := by
    ext
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv (σ*τ)) _ = _
  rw [h,ringEquivOfRingEquiv_trans_apply E E E]
  rfl

theorem principal (σ : E ≃+* E) {I : (FI E)ˣ} (hi : ClassGroup.mk E I = 1) :
    ClassGroup.mk E (ideal E σ I) = 1 := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at hi ⊢
  obtain ⟨x,hx⟩ := hi
  use IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (RingOfIntegers.mapRingEquiv σ) x
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ) (I:FI E) = _
  rw [hx,ringEquivOfRingEquiv_spanSingleton]

theorem onto : Function.Surjective (ClassGroup.mk E (R := 𝓞 E)) :=
  ClassGroup.induction E (fun I => ⟨I,rfl⟩)

def descend (σ : E ≃+* E) : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E) :=
  MonoidHom.liftOfSurjective (ClassGroup.mk E) (onto E)
    ⟨(ClassGroup.mk E).comp (ideal E σ).toMonoidHom, fun _ h => principal E σ h⟩

theorem descend_mk (σ : E ≃+* E) (I : (FI E)ˣ) :
    descend E σ (ClassGroup.mk E I) = ClassGroup.mk E (ideal E σ I) :=
  MonoidHom.liftOfRightInverse_comp_apply ..

theorem descend_one (x : ClassGroup (𝓞 E)) : descend E 1 x = x := by
  obtain ⟨I,rfl⟩ := onto E x
  rw [descend_mk,ideal_one]

theorem descend_mul (σ τ : E ≃+* E) (x : ClassGroup (𝓞 E)) :
    descend E (σ*τ) x = descend E σ (descend E τ x) := by
  obtain ⟨I,rfl⟩ := onto E x
  rw [descend_mk,descend_mk,descend_mk,ideal_mul]

/-- Field automorphisms act by automorphisms of the ideal class group. -/
def action : (E ≃+* E) →* MulAut (ClassGroup (𝓞 E)) where
  toFun σ :=
    { toFun := descend E σ
      invFun := descend E σ⁻¹
      map_mul' := map_mul _
      left_inv := fun x => by rw [← descend_mul,inv_mul_cancel,descend_one]
      right_inv := fun x => by rw [← descend_mul,mul_inv_cancel,descend_one] }
  map_one' := MulEquiv.ext (descend_one E)
  map_mul' σ τ := MulEquiv.ext (descend_mul E σ τ)

theorem action_mk (σ : E ≃+* E) (I : (FI E)ˣ) :
    action E σ (ClassGroup.mk E I) = ClassGroup.mk E (ideal E σ I) :=
  descend_mk E σ I

theorem action_inverted (σ : E ≃+* E) (I : (FI E)ˣ)
    (hinv : ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ) (I:FI E) = (I:FI E)⁻¹) :
    action E σ (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹ := by
  have h : ideal E σ I = I⁻¹ := Units.ext (by rw [Units.val_inv_eq_inv_val]; exact hinv)
  rw [action_mk,h,map_inv]

#print axioms action
#print axioms action_mk
#print axioms action_inverted

end
end Proofs.Beal.VariableClassAction
