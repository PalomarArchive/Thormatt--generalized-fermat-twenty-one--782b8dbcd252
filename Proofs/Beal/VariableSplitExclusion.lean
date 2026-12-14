module

public import Proofs.Beal.VariableExclusion
public import Proofs.Beal.VariableSplitTorsion
public import Proofs.Beal.VariableSplitLocalization
public import Proofs.Beal.VariableTorsion
import Mathlib.Tactic

/-! # Saturation modulo the rational branch classes

Use the product of the local class groups, with one rotation and one
involution on each factor. Global detection applies to the whole tuple.
The intersection of inverted and fixed character values is trivial.
At each place the remaining possible value is a power of the branch value.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitExclusion

open VariableCover VariableLocalization VariableKernel VariableExclusion
open VariableSplitStable
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [NumberField E] [Algebra k E] [FiniteDimensional k E]
  {d : k} [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hβ : β^2 = algebraMap k E d)
  (cop : (Module.finrank k E).Coprime q) (j : E ≃+* E)
  (reps : ∀ P, ∃ x : Eˣ, signedCharacter q β hβ P = powerClass q x ∧ Admissible q j x)

variable {ι : Type*} {l : ι → Type*} [∀ a, Field (l a)] [∀ a, CharZero (l a)]
  {e : ∀ a, l a} [∀ a, IsDedekindDomain (Cover q (e a))]
  (i : ∀ a, k →+* l a) (hi : ∀ a, i a d = e a) (f : ∀ a, E →+* l a)
  (square : ∀ a, (f a).comp (algebraMap k E) = i a)
  (b : ∀ a, l a) (hb : ∀ a, b a ^ 2 = e a) (ne : ∀ a, b a ≠ 0)
  (sign : ∀ a, f a β = b a)
  (detect : ∀ x, Admissible q j x → (∀ a, powerMap q (f a) (powerClass q x) = 1) →
    powerClass q x = 1)
  (H : ∀ a, l a →+* l a)
  (inverted : ∀ a x, Admissible q j x → powerMap q (H a) (powerMap q (f a) (powerClass q x)) =
    (powerMap q (f a) (powerClass q x))⁻¹)

local notation "χ" => fun a => VariableSplitSigned.signedCharacter q (hb a) (ne a)
local notation "T" => fun a => generator q (b a) (hb a)

include hr cop reps square sign detect inverted

theorem simultaneous
    (nonzero : ∀ a, (χ) a ((T) a) ≠ 1)
    (torsion : ∀ a, powerMap q (H a) ((χ) a ((T) a)) = (χ) a ((T) a))
    (m : ℕ) (Q : ∀ a, ClassGroup (Cover q (e a)))
    (power : ∃ P, ∀ a, classMap q (i a) (hi a) P = (Q a)^(q^m : ℕ))
    (fixed : ∀ a, powerMap q (H a) ((χ) a (Q a)) = (χ) a (Q a)) :
    ∀ a, ∃ n : ℤ, (χ) a (Q a) = ((χ) a ((T) a))^n := by
  let L := ∀ a, ClassGroup (Cover q (e a))
  let loc : ClassGroup (Cover q d) →* L := {
    toFun := fun P a => classMap q (i a) (hi a) P
    map_one' := funext fun _ => map_one _
    map_mul' := fun P R => funext fun _ => map_mul _ P R }
  have roots (a) := hr.map_of_injective (i a).injective
  let turn (a) := rotateClass (d := e a) (i a r) (roots a).pow_eq_one
  let rot : L →* L := {
    toFun := fun P a => turn a (P a)
    map_one' := funext fun a => map_one (turn a)
    map_mul' := fun P R => funext fun a => map_mul (turn a) (P a) (R a) }
  have comm (P) : loc (rotateClass r hr.pow_eq_one P) = rot (loc P) :=
    funext fun a => rotate_commutes q (i a) (hi a) r _ _ _ rfl P
  have period (P : L) : rot^[q] P = P := by
    funext a
    have proj : Function.Semiconj (fun Z : L => Z a) rot (turn a) := fun _ => rfl
    exact (proj.iterate_right q P).trans (VariableCyclic.class_period (e a) _ (roots a) (P a))
  let V := ∀ a, PowerClasses q (l a)
  let φ : L →* V := {
    toFun := fun P a => (χ) a (P a)
    map_one' := funext fun a => map_one ((χ) a)
    map_mul' := fun P R => funext fun a => map_mul ((χ) a) (P a) (R a) }
  let τ : V →* V := {
    toFun := fun z a => powerMap q (H a) (z a)
    map_one' := funext fun a => map_one (powerMap q (H a))
    map_mul' := fun z u => funext fun a => map_mul (powerMap q (H a)) (z a) (u a) }
  have invariant (P : L) : φ (rot P) = φ P := funext fun a =>
    VariableSplitTorsion.invariant _ (roots a) (hb a) (ne a) (P a)
  have mapped (P) (a) : φ (loc P) a = powerMap q (f a) (signedCharacter q β hβ P) :=
    VariableSplitLocalization.signed_character_map q (i a) (hi a) (f a) (square a) β hβ
      (hb a) (ne a) (sign a) P
  have det (P) (h : φ (loc P) = 1) : signedCharacter q β hβ P = 1 := by
    obtain ⟨x,hx,good⟩ := reps P
    rw [hx]
    apply detect x good
    intro a
    rw [← hx, ← mapped P a,h]
    rfl
  have inv (P) : τ (φ (loc P)) = (φ (loc P))⁻¹ := by
    obtain ⟨x,hx,good⟩ := reps P
    funext a
    change powerMap q (H a) (φ (loc P) a) = (φ (loc P) a)⁻¹
    rw [mapped,hx]
    exact inverted a x good
  have faith (P : L) (eq : rot P = P) (z : φ P = 1) : P = 1 := funext fun a =>
    VariableSplitTorsion.faithful _ (roots a) (hb a) (ne a) (nonzero a)
      (P a) (congrFun eq a) (congrFun z a)
  have fix (P : L) (eq : rot P = P) : τ (φ P) = φ P := by
    funext a
    obtain ⟨n,hn⟩ := VariableSplitTorsion.fixed_power _ (roots a) (hb a) (ne a)
      (P a) (congrFun eq a)
    change powerMap q (H a) ((χ) a (P a)) = (χ) a (P a)
    rw [hn,map_zpow,map_zpow,torsion a]
  obtain ⟨P,hP⟩ := power
  obtain ⟨t,ht,equal⟩ := VariableTorsion.character_fixed_classes
    (G := ClassGroup (Cover q d)) (L := L) (C := PowerClasses q E) (D := V) (q := q) Fact.out Fact.out
    loc (rotateClass r hr.pow_eq_one) rot comm period (signedCharacter q β hβ) φ invariant det
    (divide r hr β hβ cop) (show ∀ z : V, z^q=1 from fun z => funext fun a => classes_exponent (z a))
    τ inv faith fix m Q ⟨P,funext hP⟩ (show τ (φ Q) = φ Q from funext fun a => fixed a)
  intro a
  obtain ⟨n,hn⟩ := VariableSplitTorsion.fixed_power _ (roots a) (hb a) (ne a)
    (t a) (congrFun ht a)
  refine ⟨n,?_⟩
  have val : (χ) a (t a) = (χ) a (Q a) := congrFun equal a
  rw [← val,hn,map_zpow]

#print axioms simultaneous

end
end Proofs.Beal.VariableSplitExclusion
