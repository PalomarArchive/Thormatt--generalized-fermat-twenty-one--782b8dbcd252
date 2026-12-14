module

public import Proofs.Beal.FortyOneWitt
public import Proofs.Beal.FortyOneDerivatives
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Tactic

/-! # Integral reduction in the conductor-287 field at seven

Over the Witt ring of 𝔽₇⁴⁰ the shifted seventh cyclotomic polynomial
is Eisenstein. Its root ξ − 1 generates the integral order and reduces
to T in the power series quotient modulo T⁶.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneIntegral

open Polynomial
open FortyOneWitt (K W has_residue_root)
open FortyOneDerivatives (Truncated scalar T sixth_zero residueFactor)
open scoped nonZeroDivisors
noncomputable section
set_option maxRecDepth 5000

abbrev Unramified := FractionRing W
def residueRoot : K := has_residue_root.choose
theorem residue_primitive : IsPrimitiveRoot residueRoot 41 := has_residue_root.choose_spec

def liftRoot := WittVector.teichmuller 7 residueRoot

theorem lift_primitive : IsPrimitiveRoot liftRoot 41 := by
  apply residue_primitive.map_of_injective (f:=WittVector.teichmuller 7)
  exact fun _ _ h => congrArg (fun x : W => x.coeff 0) h

instance : CharZero W := by
  let i := algebraMap (ZMod 7) K
  let f := (WittVector.map i (p:=7)).comp (WittVector.equiv 7).symm.toRingHom
  exact charZero_of_injective_ringHom (f:=f)
    ((WittVector.map_injective i i.injective).comp (WittVector.equiv 7).symm.injective)

private abbrev maximal : Ideal W := Ideal.span {(7:W)}
private theorem prime_seven : Prime (7:W) := (WittVector.irreducible 7).prime
private def shifted : W[X] := X^6 + C 7*X^5 + C 21*X^4 + C 35*X^3 + C 35*X^2 + C 21*X + C 7
private theorem shifted_monic : shifted.Monic := by unfold shifted; monicity <;> decide
private theorem shifted_degree : shifted.natDegree = 6 := by
  unfold shifted
  compute_degree <;> norm_num

private theorem shifted_eq : (cyclotomic 7 W).comp (X+1) = shifted := by
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_comp, pow_comp, X_comp]
  simp only [shifted, map_ofNat]
  ring

private theorem eisenstein : shifted.IsEisensteinAt maximal := by
  apply shifted_monic.isEisensteinAt_of_mem_of_notMem
  · exact ((Ideal.span_singleton_prime (by norm_num)).mpr prime_seven).ne_top
  · intro n hn
    rw [shifted_degree] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow, coeff_X]
    all_goals first | (refine ⟨3, ?_⟩; norm_num; done) | exact ⟨5, by norm_num⟩
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [shifted, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C_zero]
    norm_num
    rintro ⟨c,hc⟩
    apply prime_seven.not_isUnit
    exact isUnit_of_dvd_one ⟨c, mul_left_cancel₀ (by norm_num : (7:W) ≠ 0)
      (by linear_combination hc)⟩

/-- Adjoining ξ to the Witt fraction field has degree six. -/
theorem cyclotomic_irreducible : Irreducible (cyclotomic 7 Unramified) := by
  rw [← map_cyclotomic 7 (algebraMap W Unramified)]
  apply ((cyclotomic.monic 7 W).irreducible_iff_irreducible_map_fraction_map (K:=Unramified)).mp
  apply (MulEquiv.irreducible_iff (taylorEquiv (1:W))).mp
  change Irreducible (taylor 1 (cyclotomic 7 W))
  rw [taylor_apply, C_1, shifted_eq]
  exact eisenstein.irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr prime_seven)
    shifted_monic.isPrimitive (by rw [shifted_degree]; decide)

abbrev phi := cyclotomic 7 Unramified
instance : Fact (Irreducible phi) := ⟨cyclotomic_irreducible⟩
abbrev Ambient := AdjoinRoot phi
instance : CharZero Ambient := charZero_of_injective_ringHom (AdjoinRoot.of phi).injective

def z : Ambient := AdjoinRoot.of phi (algebraMap W Unramified liftRoot)
abbrev xi := AdjoinRoot.root phi

theorem z_primitive : IsPrimitiveRoot z 41 :=
  (lift_primitive.map_of_injective (IsFractionRing.injective W Unramified)).map_of_injective
    (AdjoinRoot.of phi).injective

theorem xi_primitive : IsPrimitiveRoot xi 7 := by
  apply (isRoot_cyclotomic_iff (n:=7)).mp
  simpa only [phi, map_cyclotomic] using AdjoinRoot.isRoot_root phi

private local instance : IsCyclotomicExtension {7} Unramified Ambient := by
  apply (IsCyclotomicExtension.iff_singleton _ _ _).mpr
  refine ⟨⟨xi,xi_primitive⟩,fun x => ?_⟩
  have le := Algebra.adjoin_mono (R:=Unramified)
    (Set.singleton_subset_iff.mpr xi_primitive.pow_eq_one : {xi} ⊆ {w : Ambient | w^7=1})
  apply le
  rw [AdjoinRoot.adjoinRoot_eq_top]
  trivial

private abbrev fieldBasis := xi_primitive.subOnePowerBasis Unramified
private theorem gen_integral : IsIntegral W fieldBasis.gen := by
  rw [IsPrimitiveRoot.subOnePowerBasis_gen]
  apply IsIntegral.sub _ isIntegral_one
  apply IsIntegral.of_pow (by decide : 0<7)
  rw [xi_primitive.pow_eq_one]
  exact isIntegral_one

private theorem gen_minpoly : minpoly W fieldBasis.gen = shifted := by
  apply Polynomial.map_injective (algebraMap W Unramified) (IsFractionRing.injective W Unramified)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' Unramified gen_integral,
    IsPrimitiveRoot.subOnePowerBasis_gen, xi_primitive.minpoly_sub_one_eq_cyclotomic_comp
    cyclotomic_irreducible, ← shifted_eq, map_comp, map_cyclotomic]
  simp

abbrev order := Algebra.adjoin W ({xi-1} : Set Ambient)

/-- Every element of the local field integral over the Witt ring is in W[ξ−1]. -/
theorem integral_in_order {y : Ambient} (hy : IsIntegral W y) : y ∈ order := by
  obtain ⟨f,hf⟩ := fieldBasis.exists_eq_aeval' y
  obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors W) f
  obtain ⟨n,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) prime_seven.irreducible
  have he := congrArg (aeval fieldBasis.gen) e
  rw [aeval_map_algebraMap, ← IsScalarTower.algebraMap_smul Unramified b f, map_smul, ←hf] at he
  have mem := Polynomial.aeval_mem_adjoin_singleton W fieldBasis.gen
    (p:=IsLocalization.integerNormalization (nonZeroDivisors W) f)
  rw [he, IsScalarTower.algebraMap_smul Unramified b y, hv, mul_smul] at mem
  have unscaled := order.smul_mem mem (↑v⁻¹:W)
  rw [←mul_smul, Units.inv_mul, one_smul] at unscaled
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    prime_seven gen_integral hy unscaled (by rw [gen_minpoly]; exact eisenstein)

abbrev coefficient := scalar.comp (WittVector.constantCoeff (p:=7) (R:=K))
instance : Algebra W (Truncated K) := coefficient.toAlgebra
abbrev uniformizer : order := ⟨xi-1, Algebra.self_mem_adjoin_singleton W _⟩
instance : Module.IsTorsionFree W Ambient :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap Unramified Ambient).injective.comp (IsFractionRing.injective W Unramified))

theorem xi_sub_integral : IsIntegral W (xi-1) := gen_integral
abbrev integralBasis := Algebra.adjoin.powerBasis' xi_sub_integral

def reduceHom : order →ₐ[W] Truncated K :=
  integralBasis.lift (T K) (by
    have eq : minpoly W integralBasis.gen = minpoly W fieldBasis.gen := by
      rw [←minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective order Ambient),
        Algebra.adjoin.powerBasis'_gen]
      rfl
    rw [eq, gen_minpoly]
    simp only [shifted, map_add, map_pow, aeval_X, map_mul, map_ofNat]
    have seven : (7:Truncated K) = 0 := CharP.cast_eq_zero _ 7
    have h21 : (21:Truncated K) = 0 := by
      rw [show (21:Truncated K) = 7*3 by norm_num, seven, zero_mul]
    have h35 : (35:Truncated K) = 0 := by
      rw [show (35:Truncated K) = 7*5 by norm_num, seven, zero_mul]
    rw [sixth_zero, seven, h21, h35]
    ring)

def reduce : order →+* Truncated K := reduceHom.toRingHom

theorem reduce_uniformizer : reduce uniformizer = T K := by
  have eq : integralBasis.gen = uniformizer := Algebra.adjoin.powerBasis'_gen _
  rw [←eq]
  exact PowerBasis.lift_gen ..

def xiOrder : order := uniformizer + 1
def zOrder : order := algebraMap W order liftRoot
theorem xi_val : (xiOrder : Ambient) = xi := sub_add_cancel ..
theorem z_val : (zOrder : Ambient) = z := rfl
theorem reduce_xi : reduce xiOrder = 1 + T K := by
  rw [xiOrder, reduce.map_add, reduce_uniformizer, reduce.map_one, add_comm]
theorem reduce_z : reduce zOrder = scalar residueRoot := by
  change reduceHom (algebraMap W order liftRoot) = _
  rw [AlgHom.commutes]
  rfl

/-- A denominator of the form 1−zᵐξⁿ is invertible in the order. -/
theorem unit_factor (m n : ℕ) (hm : ¬41 ∣ m*7) : IsUnit (1 - zOrder^m * xiOrder^n) := by
  have iw : IsUnit (1-liftRoot^(m*7)) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (1-liftRoot^(m*7)) ≠ 0
    rw [map_sub, map_one, map_pow]
    change 1-residueRoot^(m*7) ≠ 0
    intro zero
    exact hm (residue_primitive.dvd_of_pow_eq_one _ (sub_eq_zero.mp zero).symm)
  have seventh : xiOrder^7 = 1 := Subtype.ext (by
    change (xiOrder:Ambient)^7 = 1
    rw [xi_val, xi_primitive.pow_eq_one])
  have product : IsUnit (1-(zOrder^m*xiOrder^n)^7) := by
    rw [mul_pow, ←pow_mul zOrder, pow_right_comm xiOrder n 7, seventh, one_pow, mul_one]
    simpa only [map_sub, map_one, map_pow, zOrder] using iw.map (algebraMap W order)
  rw [←mul_neg_geom_sum _ 7] at product
  exact isUnit_of_mul_isUnit_left product

private theorem isIntegral_order (x : order) : IsIntegral W (x : Ambient) := by
  have inc : order ≤ integralClosure W Ambient := Algebra.adjoin_le
    (Set.singleton_subset_iff.mpr xi_sub_integral)
  exact inc x.property

/-- The root need only be given in the ambient field. Integrality follows from
the denominator being a unit and places the root in the domain of reduction. -/
theorem reduce_seventh_ratio (a b : order) (hb : IsUnit b) {y : Ambient}
    (eq : (a:Ambient) = y^7 * (b:Ambient)) :
    ∃ t : Truncated K, reduce a = t^7 * reduce b := by
  let v : order := a * (↑(hb.unit⁻¹) : order)
  have val : y^7 = (v : Ambient) := by
    change y^7 = (a:Ambient) * ((hb.unit⁻¹:orderˣ):order)
    rw [eq]
    have cancel : (b:Ambient) * (((hb.unit⁻¹:orderˣ):order):Ambient) = 1 :=
      congrArg Subtype.val (show b * (↑(hb.unit⁻¹):order) = 1 by
        simpa only [hb.unit_spec] using Units.mul_inv hb.unit)
    rw [mul_assoc, cancel, mul_one]
  have hy : IsIntegral W y := IsIntegral.of_pow (by decide : 0 < 7) (val ▸ isIntegral_order v)
  let t : order := ⟨y, integral_in_order hy⟩
  have h : a = t^7 * b := Subtype.ext eq
  exact ⟨reduce t, by rw [h, map_mul, map_pow]⟩

private def word (e : Fin 20 → Fin 3 → ZMod 7) (m : Fin 20 → ℕ) : order :=
  ∏ a, ∏ b, (1-zOrder^(m a)*xiOrder^(b.val+1))^(e a b).val

private theorem word_val (e : Fin 20 → Fin 3 → ZMod 7) (m : Fin 20 → ℕ) :
    (word e m : Ambient) = ∏ a, ∏ b, (1-z^(m a)*xi^(b.val+1))^(e a b).val := by
  change order.val (word e m) = _
  simp only [word, map_prod, map_pow, map_sub, map_mul, map_one]
  simp only [show order.val zOrder = z from z_val, show order.val xiOrder = xi from xi_val]

private theorem reduce_word (e : Fin 20 → Fin 3 → ZMod 7) (m : Fin 20 → ℕ) :
    reduce (word e m) = ∏ a, ∏ b, residueFactor (residueRoot^(m a)) (b.val+1) ^ (e a b).val := by
  simp only [word, residueFactor, map_prod, map_pow, map_sub, map_mul, map_one, reduce_z, reduce_xi]

private theorem negative {k : Type*} [Field k] {w : k} (hw : IsPrimitiveRoot w 41)
    (a : Fin 20) : w^(41-(a.val+1)) = (w^(a.val+1))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add, Nat.sub_add_cancel (by omega : a.val+1 ≤ 41), hw.pow_eq_one]

/-- Reduction of the cleared product preserves the actual exponents and the
seventh-power relation in the truncated algebra. -/
theorem word_reduces (e : Fin 20 → Fin 3 → ZMod 7) {y : Ambient}
    (h : (∏ a, ∏ b, (1-z^(a.val+1)*xi^(b.val+1))^(e a b).val) =
      y^7 * ∏ a, ∏ b, (1-(z^(a.val+1))⁻¹*xi^(b.val+1))^(e a b).val) :
    ∃ t : Truncated K,
      (∏ a, ∏ b, residueFactor (residueRoot^(a.val+1)) (b.val+1) ^ (e a b).val) =
      t^7 * ∏ a, ∏ b, residueFactor ((residueRoot^(a.val+1))⁻¹) (b.val+1) ^ (e a b).val := by
  let p := fun a : Fin 20 => a.val+1
  let q := fun a : Fin 20 => 41-(a.val+1)
  have den : ∀ a, ¬41 ∣ q a * 7 := by decide
  have hb : IsUnit (word e q) := by
    apply Finset.univ.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one
    intro a _
    apply Finset.univ.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one
    intro b _
    exact (unit_factor (q a) _ (den a)).pow _
  have eq : (word e p : Ambient) = y^7 * (word e q : Ambient) := by
    rw [word_val, word_val]
    simpa only [p, q, negative z_primitive] using h
  obtain ⟨t,ht⟩ := reduce_seventh_ratio _ _ hb eq
  refine ⟨t, ?_⟩
  simpa only [reduce_word, p, q, negative residue_primitive] using ht

/-- Independence of the sixty ratios modulo seventh powers in the local field. -/
theorem independent (e : Fin 20 → Fin 3 → ZMod 7) {y : Ambient}
    (h : (∏ a, ∏ b, (1-z^(a.val+1)*xi^(b.val+1))^(e a b).val) =
      y^7 * ∏ a, ∏ b, (1-(z^(a.val+1))⁻¹*xi^(b.val+1))^(e a b).val) :
    e = 0 := by
  obtain ⟨t,ht⟩ := word_reduces e h
  exact FortyOneDerivatives.independent residue_primitive e ht

#print axioms integral_in_order
#print axioms xi_primitive
#print axioms z_primitive
#print axioms reduce_xi
#print axioms reduce_z
#print axioms word_reduces
#print axioms independent

end
end Proofs.Beal.FortyOneIntegral
