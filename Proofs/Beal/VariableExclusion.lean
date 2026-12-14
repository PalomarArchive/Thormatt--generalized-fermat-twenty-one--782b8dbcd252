module

public import Proofs.Beal.VariableKernel
public import Proofs.Beal.VariableExceptional
public import Proofs.Beal.VariableSaturation
import Mathlib.Tactic

/-! # Local exclusion at one or several nonsplit places

The signed character has a representative inverted by the branch
involution and with every order divisible by q. Detecting these classes
after localization suffices for saturation. In a family, the detection
may use all places together. Only the selected place needs an involution
inverting the localized character.
-/

@[expose] public section
namespace Proofs.Beal.VariableExclusion
open IsDedekindDomain NumberField
open VariableCover VariableLocalization VariableKernel VariableExceptional
noncomputable section

variable {p q : ℕ} {k E : Type*} [Field k] [Field E] [NumberField E]
  [Algebra k E] {d : k}

/-- The two arithmetic conditions needed on a representative. -/
def Admissible (q : ℕ) (j : E ≃+* E) (x : Eˣ) : Prop :=
  j (x:E) = (x:E)⁻¹ ∧ ∀ v : HeightOneSpectrum (𝓞 E),
    (q:ℤ) ∣ WithZero.log (v.valuation E (x:E))

abbrev powerClass (q : ℕ) {T : Type*} [Field T] := QuotientGroup.mk' (powers q T)

omit [NumberField E] in
/-- An embedding intertwining the local involution with conjugation
composed with j carries conjugation-fixed classes to inverted ones. -/
theorem inverse_of_conjugate_fixed {U : Type*} [Field U] (j : E ≃+* E)
    (c : E →+* E) (f : E →+* U) (H : U →+* U)
    (compat : ∀ x, H (f x) = f (c (j x))) (x : Eˣ)
    (inv : j (x:E) = (x:E)⁻¹) (fixed : powerMap q c (powerClass q x) = powerClass q x) :
    powerMap q H (powerMap q f (powerClass q x)) = (powerMap q f (powerClass q x))⁻¹ := by
  calc
    _ = (powerMap q f (powerMap q c (powerClass q x)))⁻¹ := by
      change powerClass q (Units.map H.toMonoidHom (Units.map f.toMonoidHom x)) =
        (powerClass q (Units.map f.toMonoidHom (Units.map c.toMonoidHom x)))⁻¹
      rw [← map_inv]
      apply congrArg _
      apply Units.ext
      rw [Units.val_inv_eq_inv_val]
      change H (f (x:E)) = (f (c (x:E)))⁻¹
      rw [compat, inv, map_inv₀, map_inv₀]
    _ = _ := by rw [fixed]

variable [Fact q.Prime] [Fact (Odd q)]
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]

/-- Uniform representatives on each of the three scales. -/
theorem representatives [Fact p.Prime] [IsCyclotomicExtension {p*q} ℚ E]
    (j : E ≃+* E) {ξ β s w : E} (hξ : IsPrimitiveRoot ξ q) (jξ : j ξ = ξ)
    (odd : Odd p) (hw : IsPrimitiveRoot w p) (hs : Scale p q w s)
    (hb : β = s * ((1+w)/(1-w))) (hβ : β^2 = algebraMap k E d)
    (fix : ∀ a : k, j (algebraMap k E a) = algebraMap k E a) (neg : j β = -β)
    (P : ClassGroup (Cover q d)) :
    ∃ x : Eˣ, signedCharacter q β hβ P = powerClass q x ∧ Admissible q j x := by
  obtain ⟨x,hx,inv,good⟩ := VariableGoodPrime.representative β hβ j.toRingHom fix neg P
  exact ⟨x,hx,inv,orders j hξ jξ odd hw hs hb x inv good⟩

section Global
variable [FiniteDimensional k E] (r : k) (hr : IsPrimitiveRoot r q)
  (β : E) (hβ : β^2 = algebraMap k E d) (cop : (Module.finrank k E).Coprime q)
  (j : E ≃+* E)
  (reps : ∀ P, ∃ x : Eˣ, signedCharacter q β hβ P = powerClass q x ∧ Admissible q j x)

include hr cop reps

section One
variable {l U : Type*} [Field l] [Field U] [Algebra l U] {e : l}
  [IsDedekindDomain (Cover q e)] [Fact (Irreducible (branchPoly e))]
  (i : k →+* l) (hi : i d = e) (f : E →+* U)
  (square : f.comp (algebraMap k E) = (algebraMap l U).comp i)
  (b : U) (hb : b^2 = algebraMap l U e) (sign : f β = b)

include square sign in
/-- A fixed value at any depth of local q-power division is trivial. -/
theorem exclusion
    (detect : ∀ x, Admissible q j x → powerMap q f (powerClass q x) = 1 → powerClass q x = 1)
    (H : U →+* U)
    (inverted : ∀ x, Admissible q j x →
      powerMap q H (powerMap q f (powerClass q x)) = (powerMap q f (powerClass q x))⁻¹)
    (m : ℕ) (Q : ClassGroup (Cover q e))
    (power : Q^(q^m : ℕ) ∈ Set.range (classMap q i hi))
    (fixed : powerMap q H (signedCharacter q b hb Q) = signedCharacter q b hb Q) :
    signedCharacter q b hb Q = 1 := by
  have hi' := hr.map_of_injective i.injective
  refine VariableSaturation.exclude (q := q) Fact.out (classMap q i hi)
    (rotateClass r hr.pow_eq_one) (rotateClass (i r) hi'.pow_eq_one)
    (rotate_commutes q i hi r _ (i r) _ rfl) (VariableCyclic.class_period e (i r) hi')
    (VariableFixed.isogeny_injective e (i r) hi') (signedCharacter q β hβ)
    (signedCharacter q b hb) ?_ ?_ (divide r hr β hβ cop) Fact.out classes_exponent
    (powerMap q H) ?_ m Q power fixed
  · intro P
    have h := signed_isogeny (i r) hi' b hb P
    rw [map_div, div_eq_one] at h
    exact h.symm
  · intro P
    obtain ⟨x,hx,good⟩ := reps P
    rw [signed_character_map q i hi f square β hβ b hb sign,hx]
    exact detect x good
  · intro P
    obtain ⟨x,hx,good⟩ := reps P
    rw [signed_character_map q i hi f square β hβ b hb sign,hx]
    exact inverted x good

end One

section Family
variable {ι : Type*} {l U : ι → Type*}
  [∀ a, Field (l a)] [∀ a, Field (U a)] [∀ a, Algebra (l a) (U a)]
  {e : ∀ a, l a} [∀ a, IsDedekindDomain (Cover q (e a))]
  [∀ a, Fact (Irreducible (branchPoly (e a)))]
  (i : ∀ a, k →+* l a) (hi : ∀ a, i a d = e a) (f : ∀ a, E →+* U a)
  (square : ∀ a, (f a).comp (algebraMap k E) = (algebraMap (l a) (U a)).comp (i a))
  (b : ∀ a, U a) (hb : ∀ a, b a ^ 2 = algebraMap (l a) (U a) (e a))
  (sign : ∀ a, f a β = b a)
  (detect : ∀ x, Admissible q j x → (∀ a, powerMap q (f a) (powerClass q x) = 1) →
    powerClass q x = 1)

include square hb sign detect

/-- Saturation of the diagonal image using joint detection. The same
global class lifts every component, including at the final step. -/
theorem simultaneous_saturation (m : ℕ) (Q : ∀ a, ClassGroup (Cover q (e a)))
    (power : ∃ P, ∀ a, classMap q (i a) (hi a) P = (Q a)^(q^m : ℕ)) :
    ∃ P, ∀ a, classMap q (i a) (hi a) P = Q a := by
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
  have once (P : L) (hp : P / rot P ∈ Set.range loc) : P ∈ Set.range loc := by
    obtain ⟨R,hR⟩ := hp
    obtain ⟨x,hx,good⟩ := reps R
    have trivial : signedCharacter q β hβ R = 1 := by
      rw [hx]
      refine detect x good fun a => ?_
      rw [← hx, ← signed_character_map q (i a) (hi a) (f a) (square a) β hβ
        (b a) (hb a) (sign a)]
      change signedCharacter q (b a) (hb a) (loc R a) = 1
      rw [hR]
      exact signed_isogeny _ (roots a) (b a) (hb a) (P a)
    obtain ⟨S,hS⟩ := divide r hr β hβ cop R trivial
    refine ⟨S, ?_⟩
    have eq : loc S / rot (loc S) = P / rot P := by rw [← comm, ← map_div,hS,hR]
    exact funext fun a => VariableFixed.isogeny_injective (e a) _ (roots a) (congrFun eq a)
  obtain ⟨P,hP⟩ := power
  obtain ⟨S,hS⟩ := VariableSaturation.saturated_of_rotation (q := q) Fact.out loc
    (rotateClass r hr.pow_eq_one) rot comm period once m Q ⟨P,funext hP⟩
  exact ⟨S,fun a => congrFun hS a⟩

theorem simultaneous_exclusion (a : ι) (H : U a →+* U a)
    (inverted : ∀ x, Admissible q j x → powerMap q H (powerMap q (f a) (powerClass q x)) =
      (powerMap q (f a) (powerClass q x))⁻¹)
    (m : ℕ) (Q : ∀ t, ClassGroup (Cover q (e t)))
    (power : ∃ P, ∀ t, classMap q (i t) (hi t) P = (Q t)^(q^m : ℕ))
    (fixed : powerMap q H (signedCharacter q (b a) (hb a) (Q a)) =
      signedCharacter q (b a) (hb a) (Q a)) :
    signedCharacter q (b a) (hb a) (Q a) = 1 := by
  obtain ⟨P,hP⟩ := simultaneous_saturation r hr β hβ cop j reps i hi f square b hb sign
    detect m Q power
  obtain ⟨x,hx,good⟩ := reps P
  rw [← hP a, signed_character_map q (i a) (hi a) (f a) (square a) β hβ
    (b a) (hb a) (sign a), hx] at fixed ⊢
  let v := powerMap q (f a) (powerClass q x)
  have sq : v^2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr (fixed.symm.trans (inverted x good))
  obtain ⟨n,hn⟩ := (Fact.out : Odd q)
  have h := (congrArg (fun n : ℕ => v^n) hn).symm.trans (classes_exponent v)
  rwa [pow_succ, pow_mul, sq, one_pow, one_mul] at h

end Family
end Global

#print axioms representatives
#print axioms inverse_of_conjugate_fixed
#print axioms exclusion
#print axioms simultaneous_saturation
#print axioms simultaneous_exclusion

end
end Proofs.Beal.VariableExclusion
