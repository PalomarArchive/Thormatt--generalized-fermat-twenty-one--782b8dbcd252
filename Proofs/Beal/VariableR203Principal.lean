module

public import Proofs.Beal.VariableR203Virtual
import Mathlib.Tactic

/-! # Separating the exceptional eigenvalue of a virtual class

Assume the class number has q-adic valuation one and a single
virtual element has nonprincipal root ideal. An eigenclass with a
different eigenvalue has a unit representative. Only the class of
the generator modulo q-th powers needs to be an eigenvector.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Principal
open NumberField IsDedekindDomain FractionalIdeal
open VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass Admissible)
open VariableQuotient (FI ideal_root)
open scoped nonZeroDivisors
noncomputable section

variable {q : ℕ} [hq : Fact q.Prime] {E : Type*} [Field E] [NumberField E]

private def image (q : ℕ) (E : Type*) [Field E] [NumberField E] :
    Subgroup (PowerClasses q E) := ((powerClass q).comp (asUnit E)).range

private instance normal (q : ℕ) (E : Type*) [Field E] [NumberField E] :
    (image q E).Normal := by
  constructor
  intro a ha b
  rwa [mul_comm b, mul_assoc, mul_inv_cancel,mul_one]

private abbrev proj (q : ℕ) (E : Type*) [Field E] [NumberField E] :=
  QuotientGroup.mk' (image q E)

omit [NumberField E] in
theorem eq_class {x y : Eˣ} :
    powerClass q x = powerClass q y ↔ ∃ z : E, (x:E) = (y:E) * z^q := by
  rw [← div_eq_one,← _root_.map_div (powerClass q) x y,trivial_iff,Units.val_div_eq_div_val]
  exact exists_congr (fun z => by rw [div_eq_iff y.ne_zero,mul_comm])

theorem no_unit {A : 𝓞 E} (nz : A ≠ 0) {I : Ideal (𝓞 E)}
    (base : Ideal.span {A} = I^q) (bad : ¬ I.IsPrincipal)
    (u : (𝓞 E)ˣ) (y : E) (eq : (A:E) = (u:E)*y^q) : False := by
  obtain ⟨J,hJ,b⟩ := VariableR203Virtual.fractional nz base bad
  have h : (spanSingleton (𝓞 E)⁰ y)^q = (J:FI E)^q := by
    rw [hJ, ← map_pow]
    exact spanSingleton_eq_spanSingleton.mpr ⟨u,eq.symm⟩
  have n : (J:FI E)^q ≠ 0 := pow_ne_zero _ J.ne_zero
  have r := ideal_root hq.out.ne_zero n (by
    intro P
    rw [count_pow]
    exact dvd_mul_right _ _)
  apply b
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  exact ⟨y,r.unique rfl h⟩

theorem decompose_class (size : ¬ q^2 ∣ classNumber E) {A : 𝓞 E} (nz : A ≠ 0)
    {I : Ideal (𝓞 E)} (base : Ideal.span {A} = I^q) (bad : ¬ I.IsPrincipal)
    {a : Eˣ} (ha : (a:E) = (A:E)) {j : E ≃+* E} {x : Eˣ}
    (good : Admissible q j x) :
    ∃ k : ℕ, k < q ∧ ∃ u : (𝓞 E)ˣ,
      powerClass q x = powerClass q (asUnit E u) * powerClass q a ^ k := by
  obtain ⟨k,hk,u,y,h⟩ := VariableR203Virtual.decompose size nz base bad good
  refine ⟨k,hk,u,?_⟩
  rw [← map_pow,← map_mul,eq_class]
  exact ⟨y,by rw [Units.val_mul,Units.val_pow_eq_pow_val,ha,mul_assoc]; exact h⟩

private theorem unit_zero (q : ℕ) (u : (𝓞 E)ˣ) :
    proj q E (powerClass q (asUnit E u)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

theorem separate (size : ¬ q^2 ∣ classNumber E) {A : 𝓞 E} (nz : A ≠ 0)
    {I : Ideal (𝓞 E)} (base : Ideal.span {A} = I^q) (bad : ¬ I.IsPrincipal)
    (σ : E ≃+* E) {b d : ℕ}
    (eigen : ∃ t : E, σ (A:E) = (A:E)^d * t^q)
    {j : E ≃+* E} {x : Eˣ} (good : Admissible q j x)
    (wt : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ b)
    (distinct : ¬ d ≡ b [MOD q]) :
    ∃ u : (𝓞 E)ˣ, powerClass q x = powerClass q (asUnit E u) := by
  let a := Units.mk0 (A:E) (show (A:E) ≠ 0 by exact_mod_cast nz)
  obtain ⟨k,hk,u,h⟩ := decompose_class size nz base bad (a:=a) rfl good
  have ne : proj q E (powerClass q a) ≠ 1 := by
    intro z
    have mem : powerClass q a ∈ image q E := (QuotientGroup.eq_one_iff _).mp z
    obtain ⟨v,hv⟩ := mem
    change powerClass q (asUnit E v) = powerClass q a at hv
    obtain ⟨y,hy⟩ := eq_class.mp hv.symm
    exact no_unit nz base bad v y hy
  have ord : orderOf (proj q E (powerClass q a)) = q := by
    apply orderOf_eq_prime _ ne
    rw [←map_pow,VariableKernel.classes_exponent,map_one]
  have act : powerMap q σ.toRingHom (powerClass q a) = powerClass q a ^ d := by
    change powerClass q (Units.map σ.toMonoidHom a) = _
    rw [←map_pow,eq_class,Units.val_pow_eq_pow_val]
    exact eigen
  let v := Units.map (RingOfIntegers.mapRingEquiv σ).toMonoidHom u
  have acted : powerMap q σ.toRingHom (powerClass q (asUnit E u)) =
      powerClass q (asUnit E v) := rfl
  rw [h,map_mul,map_pow,act,acted] at wt
  have hw := congrArg (proj q E) wt
  simp only [map_mul,map_pow,unit_zero,one_mul,←pow_mul] at hw
  have r := pow_eq_pow_iff_modEq.mp hw
  rw [ord, mul_comm k b] at r
  have zero : k = 0 := by
    by_contra z
    exact distinct (Nat.ModEq.cancel_right_of_coprime
      (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) hk)) r)
  exact ⟨u,by rw [h,zero,pow_zero,mul_one]⟩

#print axioms eq_class
#print axioms no_unit
#print axioms decompose_class
#print axioms separate
end
end Proofs.Beal.VariableR203Principal
