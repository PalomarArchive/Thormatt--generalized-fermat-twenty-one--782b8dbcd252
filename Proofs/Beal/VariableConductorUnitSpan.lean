module

public import Proofs.Beal.VariableConductorUnitRank
public import Proofs.Beal.VariableConductorAmbiguous
import all Proofs.Beal.VariableOrbit
import Mathlib.Tactic

/-! # Norms of mixed circular units in a cyclic tame layer

The numerator of the d-th norm witness comes from 1−z ξ^d and the
denominator from 1−z⁻¹ ξ^d. Specialization in the full cyclotomic field
proves independence in the lower field. The quadratic rank calculation
then supplies a norm preimage for every inverted lower unit.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorUnitSpan
open NumberField Polynomial VariableOrbit VariableConductorNormData
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
  {E : Type*} [Field E] [NumberField E] {z ξ : E}
  (hz : IsPrimitiveRoot z p) (hξ : IsPrimitiveRoot ξ q) (cop : q.Coprime p)

private def mixed (d : J q) : (𝓞 E)ˣ :=
  (first_unit (primitive_product hz
    (hξ.pow_of_coprime (d.val+1) (exponent_coprime hq.out d)) cop) cop).unit

private theorem mixed_val (d : J q) :
    (mixed hz hξ cop d:E) = 1-z*ξ^(d.val+1) := rfl

variable [Fact ℓ.Prime] [IsCyclotomicExtension {p*q} ℚ E]

omit hq in
private theorem separate {A : Type*} [Field A] (h : q.Coprime p)
    {a b x y : A} (ha : a^p = 1) (hb : b^q = 1) (hx : x^p = 1) (hy : y^q = 1)
    (eq : a*b = x*y) : a = x := by
  have hx0 : x ≠ 0 := by
    intro he
    rw [he,zero_pow hp.out.ne_zero] at hx
    exact zero_ne_one hx
  have he := congrArg (· ^ q) eq
  rw [mul_pow,mul_pow,hb,hy,mul_one,mul_one] at he
  have hd : (a/x)^p = 1 := by rw [div_pow,ha,hx,div_one]
  have hd' : (a/x)^q = 1 := by rw [div_pow,he,div_self (pow_ne_zero q hx0)]
  apply (div_eq_one_iff_eq hx0).mp
  rw [← orderOf_eq_one_iff,← Nat.dvd_one,← h]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd') (orderOf_dvd_of_pow_eq_one hd)

include cop in
set_option backward.isDefEq.respectTransparency false in
private theorem place (C : Certificate p q ℓ) (i : J q) :
    ∃ f : 𝓞 E →+* ZMod ℓ, f hz.toInteger = C.r ∧ f hξ.toInteger = C.t^(i.val+1) := by
  have h := primitive_product hz hξ cop
  have root := primitive_product C.r_primitive (C.t_power i) cop
  let f : 𝓞 E →ₐ[ℤ] ZMod ℓ := h.integralPowerBasis.lift (C.r*C.t^(i.val+1)) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 E) E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ (z*ξ)) = 0
    rw [← show cyclotomic (p*q) ℤ = minpoly ℤ (z*ξ) from
      cyclotomic_eq_minpoly h (NeZero.pos _),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact root.isRoot_cyclotomic (NeZero.pos _))
  have eq : f hz.toInteger * f hξ.toInteger = C.r*C.t^(i.val+1) := by
    rw [←map_mul]
    change f h.toInteger = _
    rw [←h.integralPowerBasis_gen]
    exact PowerBasis.lift_gen ..
  have hr := separate cop
    (by rw [←map_pow,hz.toInteger_isPrimitiveRoot.pow_eq_one,map_one])
    (by rw [←map_pow,hξ.toInteger_isPrimitiveRoot.pow_eq_one,map_one])
    C.rp (C.t_power i).pow_eq_one eq
  rw [hr] at eq
  exact ⟨f.toRingHom,hr,mul_left_cancel₀ (C.r_primitive.ne_zero hp.out.ne_zero) eq⟩

variable {K : Type*} [Field K] [NumberField K] [Algebra K E] [FiniteDimensional K E]

private theorem norm_val (x : (𝓞 E)ˣ) : (unitNorm K x : K) = Algebra.norm K (x:E) :=
  Algebra.algebraMap_intNorm (L := E) (x:𝓞 E)

omit [NumberField K] [FiniteDimensional K E] in
private theorem lift_val (x : (𝓞 K)ˣ) : (liftUnit E x:E) = algebraMap K E (x:K) := by
  change algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) x) = _
  rw [←IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 K) K E]

variable [IsGalois K E] (degq : Module.finrank K E = q) (τ : E ≃ₐ[K] E)
  (gen : ∀ σ, σ ∈ Subgroup.zpowers τ) (τz : τ z = z^4) (τξ : τ ξ = ξ)

include degq gen τz τξ in
omit [IsCyclotomicExtension {p*q} ℚ E] in
private theorem norm_mixed (d : J q) :
    algebraMap K E (unitNorm K (mixed hz hξ cop d) : K) = part p q z ξ d := by
  classical
  have card : Nat.card (E ≃ₐ[K] E) = q := (IsGalois.card_aut_eq_finrank K E).trans degq
  have ord : orderOf τ = q := (orderOf_eq_card_of_forall_mem_zpowers gen).trans card
  let e := fun i : Fin q => τ^i.val
  have inj : Function.Injective e := fun i j h => Fin.ext (pow_injOn_Iio_orderOf
    (by rw [ord]; exact i.isLt) (by rw [ord]; exact j.isLt) h)
  have bij : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card e).mpr
    exact ⟨inj,by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,card]⟩
  have action (a : ℕ) : (τ^a) z = z^(4^a) ∧ (τ^a) ξ = ξ := by
    induction a with
    | zero => rw [pow_zero,pow_zero,pow_one]; exact ⟨rfl,rfl⟩
    | succ a ha =>
      rw [pow_succ]
      change (τ^a) (τ z) = _ ∧ (τ^a) (τ ξ) = _
      rw [τz,τξ,map_pow,ha.1,ha.2,←pow_mul,pow_succ]
      exact ⟨rfl,rfl⟩
  rw [norm_val,mixed_val,Algebra.norm_eq_prod_automorphisms,part]
  symm
  refine Fintype.prod_equiv (Equiv.ofBijective e bij) _ _ ?_
  intro i
  change _ = (τ^i.val) (1-z*ξ^(d.val+1))
  rw [map_sub,map_one,map_mul,map_pow,(action i.val).1,(action i.val).2,
    ←pow_eq_pow_mod _ hz.pow_eq_one]

include hz hξ cop in
omit [IsGalois K E] [NumberField K] [FiniteDimensional K E] in
private theorem independent (C : Certificate p q ℓ) (v : J q → (𝓞 K)ˣ)
    (eq : ∀ i, algebraMap K E (v i:K) * part p q z⁻¹ ξ i = part p q z ξ i)
    (a : J q → ZMod q) (ha : ∃ y : (𝓞 K)ˣ, word v a = y^q) : a = 0 := by
  choose red hr ht using place hz hξ cop C
  have hx : hz.toInteger * hz.inv.toInteger = 1 := RingOfIntegers.ext
    (mul_inv_cancel₀ (hz.ne_zero hp.out.ne_zero))
  apply C.norm_independent red (fun d => liftUnit E (v d)) hx hr ht _ a
  · obtain ⟨y,hy⟩ := ha
    refine ⟨liftUnit E y,?_⟩
    simpa only [word,map_prod,map_pow] using congrArg (liftUnit E) hy
  · intro d
    apply RingOfIntegers.coe_injective
    simp only [part,map_mul,map_prod,map_sub,map_one,map_pow,lift_val]
    exact eq d

variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {q} ℚ L]
  [Algebra L K] [FiniteDimensional L K]

/-- Every inverted integral unit in K is a norm of an integral unit in E. -/
theorem inverted (C : Certificate p q ℓ)
    (hz : IsPrimitiveRoot z p) (hξ : IsPrimitiveRoot ξ q) (cop : q.Coprime p)
    (odd : Odd q) (deg₂ : Module.finrank L K = 2) (degq : Module.finrank K E = q)
    (τ : E ≃ₐ[K] E) (gen : ∀ σ, σ ∈ Subgroup.zpowers τ) (τz : τ z = z^4) (τξ : τ ξ = ξ)
    (j : E ≃+* E) (jz : j z = z⁻¹) (jξ : j ξ = ξ)
    (j₀ : K ≃+* K) (fix : ∀ x : L, j₀ (algebraMap L K x) = algebraMap L K x)
    (compat : ∀ x : K, j (algebraMap K E x) = algebraMap K E (j₀ x))
    (u : (𝓞 K)ˣ) (hu : j (algebraMap K E (u:K)) = (algebraMap K E (u:K))⁻¹) :
    ∃ v : (𝓞 E)ˣ, Algebra.norm K (v:E) = (u:K) := by
  let x := fun d => mixed hz hξ cop d / mixed hz.inv hξ cop d
  let v := fun d => unitNorm K (x d)
  have upper := norm_mixed hz hξ cop degq τ gen τz τξ
  have lower := norm_mixed hz.inv hξ cop degq τ gen (by rw [map_inv₀,τz,inv_pow]) τξ
  have vr (d : J q) : algebraMap K E (v d:K) = part p q z ξ d / part p q z⁻¹ ξ d := by
    change algebraMap K E (unitNorm K (mixed hz hξ cop d / mixed hz.inv hξ cop d):K) = _
    rw [_root_.map_div]
    change algebraMap K E (VariableDetection.asUnit K
      (unitNorm K (mixed hz hξ cop d) / unitNorm K (mixed hz.inv hξ cop d)):K) = _
    rw [_root_.map_div,Units.val_div_eq_div_val,map_div₀,←upper,←lower]
    rfl
  have inv (d : J q) : j₀ (v d:K) = (v d:K)⁻¹ := by
    apply (algebraMap K E).injective
    rw [←compat,map_inv₀,vr,map_div₀,inv_div]
    simp only [part,map_prod,map_sub,map_one,map_mul,map_pow,jz,jξ,map_inv₀,inv_inv]
  have eq (d : J q) : algebraMap K E (v d:K) * part p q z⁻¹ ξ d = part p q z ξ d := by
    apply (eq_div_iff _).mp (vr d)
    rw [←lower]
    exact (_root_.map_ne_zero _).mpr (Units.coe_ne_zero _)
  have hi : j₀ (u:K) = (u:K)⁻¹ := (algebraMap K E).injective (by rw [←compat,hu,map_inv₀])
  obtain ⟨a,w,hw⟩ := VariableConductorUnitRank.span odd deg₂ j₀ fix v inv
    (independent hz hξ cop C v eq) u hi
  refine ⟨word x a * liftUnit E w,?_⟩
  rw [←norm_val,map_mul,norm_lift,degq,hw]
  simp only [word,map_prod,map_pow,v]

/-- The inverted norm condition for cyclic descent follows without needing
a prior field-norm preimage. -/
theorem unitNorms (C : Certificate p q ℓ)
    (hz : IsPrimitiveRoot z p) (hξ : IsPrimitiveRoot ξ q) (cop : q.Coprime p)
    (odd : Odd q) (deg₂ : Module.finrank L K = 2) (degq : Module.finrank K E = q)
    (τ : E ≃ₐ[K] E) (gen : ∀ σ, σ ∈ Subgroup.zpowers τ) (τz : τ z = z^4) (τξ : τ ξ = ξ)
    (j : E ≃+* E) (jz : j z = z⁻¹) (jξ : j ξ = ξ)
    (j₀ : K ≃+* K) (fix : ∀ x : L, j₀ (algebraMap L K x) = algebraMap L K x)
    (compat : ∀ x : K, j (algebraMap K E x) = algebraMap K E (j₀ x)) :
    VariableConductorAmbiguous.UnitNorms K E j :=
  fun u hu _ => inverted C hz hξ cop odd deg₂ degq τ gen τz τξ j jz jξ j₀ fix compat u hu

#print axioms inverted
#print axioms unitNorms

end
end Proofs.Beal.VariableConductorUnitSpan
