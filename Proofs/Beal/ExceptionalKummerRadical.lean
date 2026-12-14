module

public import Proofs.Beal.ExceptionalClassAction
import all Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # The odd singular classes in the exceptional Kummer argument -/

@[expose] public section
namespace Proofs.Beal.ExceptionalKummerRadical

open NumberField IsDedekindDomain FractionalIdeal VariableCover VariableLocalization
open VariableQuotient (FI)
open VariableExclusion (powerClass)
open VariableDetection (asUnit relativeClass)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {E : Type*} [Field E] [NumberField E]

private theorem principal_one (x : Eˣ) :
    ClassGroup.mk E (toPrincipalIdeal (𝓞 E) E x) = 1 := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff,coe_toPrincipalIdeal]
  exact ⟨x,rfl⟩

private theorem transport (σ : E ≃+* E) (x : Eˣ) :
    VariableClassAction.ideal E σ (toPrincipalIdeal (𝓞 E) E x) =
      toPrincipalIdeal (𝓞 E) E ((Units.map σ.toMonoidHom) x) := by
  apply Units.ext
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ)
    ((toPrincipalIdeal (𝓞 E) E x).val) = _
  rw [coe_toPrincipalIdeal,ringEquivOfRingEquiv_spanSingleton,VariableDetection.induced_on_field,coe_toPrincipalIdeal]
  rfl

private theorem cancel_fifth {I J : (FI E)ˣ} (eq : I^5 = J^5) : I=J := by
  obtain ⟨_,_,uniq⟩ := VariableQuotient.ideal_root (K:=E) (I:=(1:FI E)) (by decide : 5 ≠ 0)
    one_ne_zero (by intro v; simp [count_one])
  apply div_eq_one.mp
  apply Units.ext
  have h : ((I/J).val)^5 = 1 := by rw [← Units.val_pow_eq_pow_val,div_pow,eq,div_self',Units.val_one]
  exact (uniq _ h).trans (uniq 1 (one_pow _)).symm

/-- Even when the inversion holds only modulo fifth powers, the induced
    action inverts the ideal class of the fifth root of the principal ideal. -/
theorem root_inverted (σ : E ≃+* E) (x : Eˣ) (I : (FI E)ˣ)
    (root : I^5 = toPrincipalIdeal (𝓞 E) E x)
    (inv : powerMap 5 σ.toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹) :
    VariableClassAction.action E σ (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹ := by
  let P := toPrincipalIdeal (𝓞 E) E
  let v := (Units.map σ.toMonoidHom) x
  have hv : powerClass 5 (v*x) = 1 := by
    rw [map_mul]
    change powerMap 5 σ.toRingHom (powerClass 5 x) * _ = _
    rw [inv,inv_mul_cancel]
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff _).mp hv
  change b^5 = v*x at hb
  have eq : VariableClassAction.ideal E σ I * I = P b := by
    apply cancel_fifth
    rw [mul_pow,← map_pow,root,transport,← map_mul,← hb,map_pow]
  rw [VariableClassAction.action_mk]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,eq,principal_one]

/-- An everywhere-singular representative has an invertible fractional ideal
    as fifth root. The input uses the actual normalized valuations. -/
theorem singular_root (x : Eˣ)
    (singular : ∀ v : HeightOneSpectrum (𝓞 E), (5:ℤ) ∣ WithZero.log (v.valuation E (x:E))) :
    ∃ I : (FI E)ˣ, I^5 = toPrincipalIdeal (𝓞 E) E x := by
  have nz := (spanSingleton_ne_zero_iff (S:=(𝓞 E)⁰)).mpr x.ne_zero
  obtain ⟨I,root,_⟩ := VariableQuotient.ideal_root (by decide : 5 ≠ 0) nz (fun v => by
    rw [VariableQuotient.principal_count v x.ne_zero]
    exact dvd_neg.mpr (singular v))
  have hi : I ≠ 0 := by rintro rfl; simp at root; exact nz root.symm
  exact ⟨Units.mk0 I hi, Units.ext (by rw [Units.val_pow_eq_pow_val,coe_toPrincipalIdeal]; exact root)⟩

private theorem unit_of_root (x : Eˣ) (I : (FI E)ˣ)
    (root : I^5 = toPrincipalIdeal (𝓞 E) E x) (one : ClassGroup.mk E I = 1) :
    ∃ u : (𝓞 E)ˣ, powerClass 5 x = powerClass 5 (asUnit E u) := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at one
  obtain ⟨y,hy⟩ := one
  have eq := congrArg Units.val root
  rw [Units.val_pow_eq_pow_val,hy,← map_pow,coe_toPrincipalIdeal] at eq
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp eq
  refine ⟨u,div_eq_one.mp ?_⟩
  rw [← _root_.map_div (powerClass 5) x (asUnit E u),VariableDetection.trivial_iff]
  use y
  rw [Units.val_div_eq_div_val]
  change (x:E)/(u:E)=y^5
  rw [← hu]
  exact mul_div_cancel_left₀ _ (Units.coe_ne_zero u)

variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p*5} ℚ E] [IsCMField E]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Odd 5) := ⟨by decide⟩

private theorem odd_unit (hp : 5 < p) (x : Eˣ) (u : (𝓞 E)ˣ)
    (unit : powerClass 5 x = powerClass 5 (asUnit E u))
    (hj : powerMap 5 (VariableFields.j E hp).toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹)
    (hc : powerMap 5 (IsCMField.complexConj E).toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹) :
    powerClass 5 x = 1 := by
  let j := VariableFields.j E hp
  let a := powerClass 5 x
  have sqr : relativeClass 5 j u = a^2 := by
    change powerClass 5 (asUnit E u / Units.map j.toMonoidHom (asUnit E u)) = _
    rw [map_div]
    change powerClass 5 (asUnit E u) / powerMap 5 j.toRingHom (powerClass 5 (asUnit E u)) = _
    rw [← unit,hj,div_inv_eq_mul,pow_two]
  have fixed := VariableDetection.relative_conjugate j (VariableFields.xi_primitive E hp)
    (VariableFields.j_xi E hp (VariableFields.xi_primitive E hp).pow_eq_one)
    ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega))
    ((Nat.coprime_primes (by decide : Nat.Prime 5) (Fact.out : Nat.Prime p)).mpr hp.ne) u
  rw [sqr,map_pow] at fixed
  change powerMap 5 (IsCMField.complexConj E).toRingHom a = a⁻¹ at hc
  rw [hc,inv_pow] at fixed
  have four : a^4=1 := by
    calc a^4 = a^2 * a^2 := by group
         _ = 1 := by nth_rw 1 [← fixed]; exact inv_mul_cancel _
  exact (one_mul a).symm.trans ((congrArg (· * a) four.symm).trans
    ((pow_succ a 4).symm.trans (VariableKernel.classes_exponent a)))

/-- A singular fifth-power class inverted by both involutions vanishes as soon
    as the corresponding odd ideal-class component vanishes. -/
theorem singular_trivial (hp : 5 < p)
    (odd : ∀ C : ClassGroup (𝓞 E), C^5=1 →
      VariableClassAction.action E (VariableFields.j E hp) C = C⁻¹ →
      VariableClassAction.action E (IsCMField.complexConj E).toRingEquiv C = C⁻¹ → C=1)
    (x : Eˣ) (val : ∀ v : HeightOneSpectrum (𝓞 E), (5:ℤ) ∣ WithZero.log (v.valuation E (x:E)))
    (hj : powerMap 5 (VariableFields.j E hp).toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹)
    (hc : powerMap 5 (IsCMField.complexConj E).toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹) :
    ∃ y : E, (x:E) = y^5 := by
  obtain ⟨I,root⟩ := singular_root x val
  have five : ClassGroup.mk E I ^ 5 = 1 := by rw [← map_pow,root,principal_one]
  obtain ⟨u,hu⟩ := unit_of_root x I root (odd _ five (root_inverted _ x I root hj)
    (root_inverted (IsCMField.complexConj E).toRingEquiv x I root hc))
  exact (VariableDetection.trivial_iff 5 x).mp (odd_unit hp x u hu hj hc)

open ExceptionalClassAction ExceptionalStickelberger

/-- Apply the verified two-generator test to an actual odd ideal class. -/
theorem odd_component (hp : 5<p) (table : ℕ) (t u : G p)
    (coords : Generates p table t u) (smooth : Smoothing p E)
    (tn : t^((p-1)/2) = VariableFields.exponent hp)
    (u2 : u^2 = (-1)*VariableFields.exponent hp)
    (kill : ∀ (T U : Module.End ℤ (Classes E)), Commute T U →
      (∀ x, unitAction p table T U x = 0) → ∀ a, 5 • a = 0 →
      (T^((p-1)/2)) a = -a → (U^2) a=a → a=0)
    (x : ClassGroup (𝓞 E)) (five : x^5=1)
    (hj : VariableClassAction.action E (VariableFields.j E hp) x = x⁻¹)
    (hc : VariableClassAction.action E (IsCMField.complexConj E).toRingEquiv x = x⁻¹) :
    x=1 := by
  let j := VariableFields.exponent hp
  let ρ := operator p E
  let a := Additive.ofMul x
  have comm : Commute (ρ t) (ρ u) := by
    change ρ t * ρ u = ρ u * ρ t
    rw [← map_mul,← map_mul,mul_comm t u]
  have jx : ρ j a = -a := by
    change VariableClassAction.action E ((IsCyclotomicExtension.Rat.galEquivZMod (p*5) E).symm j⁻¹).toRingEquiv x = _
    rw [show j⁻¹=j from Units.ext rfl]
    exact hj
  have cx : ρ (-1) a = -a := by
    change VariableClassAction.action E ((IsCyclotomicExtension.Rat.galEquivZMod (p*5) E).symm
      ((-1 : G p)⁻¹)).toRingEquiv x = _
    rw [inv_neg_one,conjugation]
    exact hc
  apply congrArg Additive.toMul (kill (ρ t) (ρ u) comm (unit_sum table t u coords smooth) a five ?_ ?_)
  · rw [← map_pow,tn]; exact jx
  · rw [← map_pow,u2,map_mul,mul_apply_eq_comp,jx,map_neg,cx,neg_neg]

end
end Proofs.Beal.ExceptionalKummerRadical
