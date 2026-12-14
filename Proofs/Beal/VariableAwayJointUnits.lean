module

public import Proofs.Beal.VariableJointRank
public import Proofs.Beal.VariableAwayAssembly
public import Proofs.Beal.VariableLocalizationTest
import all Proofs.Beal.VariableLocalizationTest
import Mathlib.Tactic

/-! # Relative units detected jointly above q

A primitive root in the residue field gives one embedding. We take all
such embeddings into the same field. Each separately contributes its
derivative equations. The injectivity assertion concerns their product.
No order or parity assumption on the residue degree is used.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwayJointUnits
open NumberField VariableAmbient VariableOrbit VariableLocalization VariableLocalizationTest
open VariableDetection VariableCover VariableAwayAssembly
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

abbrev Roots (p : ℕ) (L : Type*) [Field L] := {w : L // IsPrimitiveRoot w p}

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {L : Type*} [Field L] [Finite L] [CharP L q] [Algebra (ZMod q) L]
    {E : Type*} [Field E] [NumberField E] {z η : E}

private theorem row_of_trivial (hz : IsPrimitiveRoot z p) (hη : IsPrimitiveRoot η q)
    (cop : q.Coprime p) (j : E ≃+* E) (jz : j z = z⁻¹) (jη : j η = η)
    (g : E →+* T q L) {w : L} (hw : IsPrimitiveRoot w p) (fz : g z = Z q w)
    (fη : g η = ξ q L) (a : Grid p q → ZMod q)
    (h : powerMap q g (relativeClass q j (word (factor hz hη cop) a)) = 1)
    (m : ℕ) (odd : Odd m) (bound : m+2 ≤ q) : VariableLocalMatrix.row w a m = 0 := by
  obtain ⟨y,hy,eq⟩ := VariableLocalizationTest.root j g _ h
  have neg := mapped_word hz hη cop (g.comp j.toRingHom) a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, jz, jη,
    map_inv₀, fz, fη, inv_pow] at neg
  rw [mapped_word, neg, fz, fη] at eq
  obtain ⟨t,ht⟩ := VariableIntegral.word_reduces hw a hy eq
  exact VariableLocalMatrix.equations hw cop a ht (by obtain ⟨k,hk⟩ := odd; omega) bound

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    [ho : Fact (Odd q)] (h : VariableAwayFields.Range p q)

/-- Joint injectivity for the actual cyclotomic embeddings, with no residue degree test. -/
theorem units (base : Roots p L)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m))
    (u : (𝓞 E)ˣ) (hu : ∀ a : Roots p L,
      powerMap q (f E h a.property) (relativeClass q (VariableAwayFields.j E h) u) = 1) :
    relativeClass q (VariableAwayFields.j E h) u = 1 := by
  have hz := VariableAwayFields.z_primitive E h
  have ht := VariableAwayFields.xi_primitive E h
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have jz := VariableAwayFields.j_z E h hz.pow_eq_one
  have jt := VariableAwayFields.j_xi E h ht.pow_eq_one
  refine family_detection hz ht cop (VariableAwayFields.primitive E h)
    (hp.out.odd_of_ne_two (h.odd).ne') (VariableAwayFields.degree E h)
    (VariableAwayFields.j E h) jt (VariableAwayFields.fixed E h) (U := fun _ : Roots p L => T q L)
    (fun a => f E h a.property) ?_ u hu
  intro a ha
  apply VariableJointRank.full_rank base.property cop ho.out layers a
  intro w hw
  exact row_of_trivial hz ht cop _ jz jt (f E h hw) hw (f_z E h hw) (f_xi E h hw)
    a (ha ⟨w,hw⟩)

#print axioms units
end
end Proofs.Beal.VariableAwayJointUnits
