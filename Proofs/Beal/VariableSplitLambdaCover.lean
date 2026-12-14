module

public import Proofs.Beal.VariableSplitLambdaPower
public import Proofs.Beal.VariableSplitTorsion
import Mathlib.Tactic

/-! # Exact prime-power depth on cyclic covers

The orbit ideal is the extension of a principal norm ideal. Thus the
full orbit acts trivially on classes, including classes supported at
the branch primes.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLambdaCover
open VariableCover VariableCyclic VariableSplitThirdChain Finset
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {k : Type*} [Field k] {q : ℕ} [Fact q.Prime]
    (d r : k) (hr : IsPrimitiveRoot r q) [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)
local notation "ρ" => rotateClass (d:=d) r hr.pow_eq_one

theorem class_norm (P : J) : ∏ i ∈ range q, ρ^[i] P = 1 := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let T (H : (Ideal (Cover q d))⁰) : (Ideal (Cover q d))⁰ :=
    ⟨turnIdeal d r hr H.val,mem_nonZeroDivisors_of_ne_zero
      ((Ideal.map_eq_bot_iff_of_injective (rotation q d r hr.pow_eq_one).injective).not.mpr
        (nonZeroDivisors.coe_ne_zero H))⟩
  have step : Function.Semiconj ClassGroup.mk0 T ρ :=
    fun H => (ClassGroup.map_mk0 _ (rotation q d r hr.pow_eq_one).injective H).symm
  have val : Function.Semiconj Subtype.val T (turnIdeal d r hr) := fun _ => rfl
  have image (i : ℕ) : ρ^[i] (ClassGroup.mk0 I) = ClassGroup.mk0 (T^[i] I) :=
    (step.iterate_right i I).symm
  simp only [image,←map_prod]
  rw [ClassGroup.mk0_eq_one_iff]
  have h : ((∏ i ∈ range q, T^[i] I : (Ideal (Cover q d))⁰) : Ideal (Cover q d)) =
      orbit q (turnIdeal d r hr) (I:Ideal (Cover q d)) := by
    rw [Submonoid.coe_finsetProd]
    exact prod_congr rfl fun i _ => val.iterate_right i I
  rw [h,←ideal_orbit,←span_generator,Ideal.map_span,Set.image_singleton]
  exact ⟨_,rfl⟩

theorem convert_power {H : Type*} [CommGroup H] (χ : J →* H)
    (invariant : ∀ P, χ (ρ P) = χ P) (m : ℕ) (Q : J) :
    ∃ A : J, (D ρ)^[(q-1)*m] A = Q^(q^m : ℕ) ∧ χ A = χ Q ^ ((-1:ℤ)^m) :=
  VariableSplitLambdaPower.convert_power ρ (class_norm d r hr) χ invariant m Q

variable [CharZero k] [Fact (Odd q)] {β : k} (hb : β^2=d) (ne : β≠0)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne

theorem signed (m : ℕ) (Q : J) :
    ∃ A : J, (D ρ)^[(q-1)*m] A = Q^(q^m : ℕ) ∧ χ A = χ Q ^ ((-1:ℤ)^m) :=
  convert_power (H:=PowerClasses q k) d r hr (VariableSplitSigned.signedCharacter q hb ne) (VariableSplitTorsion.invariant r hr hb ne) m Q

#print axioms class_norm
#print axioms convert_power
#print axioms signed
end
end Proofs.Beal.VariableSplitLambdaCover
