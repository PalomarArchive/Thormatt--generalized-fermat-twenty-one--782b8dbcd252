module

public import Proofs.Beal.NinetySevenRotation
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import all Proofs.Beal.NinetySevenRotation
import Mathlib.Tactic

/-! # Integral reduction of an actual fifth root at the conductor-485 place -/

@[expose] public section
namespace Proofs.Beal.NinetySevenIntegralReduction
open Polynomial NinetySevenRotation
open scoped nonZeroDivisors
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem xi_primitive : IsPrimitiveRoot xi 5 :=
  fifthRoot_primitive.map_of_injective (f:=small.subtype) small.subtype_injective
private local instance : IsCyclotomicExtension {5} Unramified Ambient := by
  apply (IsCyclotomicExtension.iff_singleton _ _ _).mpr
  refine ⟨⟨xi,xi_primitive⟩,fun x => ?_⟩
  have le := Algebra.adjoin_mono (R:=Unramified)
    (Set.singleton_subset_iff.mpr xi_primitive.pow_eq_one :
      {xi} ⊆ {w : Ambient | w^5=1})
  apply le
  rw [AdjoinRoot.adjoinRoot_eq_top]
  trivial

private abbrev fieldBasis := xi_primitive.subOnePowerBasis Unramified
private theorem gen_integral : IsIntegral Integers fieldBasis.gen := by
  rw [IsPrimitiveRoot.subOnePowerBasis_gen]
  apply IsIntegral.sub _ isIntegral_one
  apply IsIntegral.of_pow (by decide : 0<5)
  rw [xi_primitive.pow_eq_one]
  exact isIntegral_one

private theorem shifted_eq : (cyclotomic 5 Integers).comp (X+1)=shifted := by
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_comp,pow_comp,X_comp]
  simp only [shifted,map_ofNat]
  ring

private theorem gen_minpoly : minpoly Integers fieldBasis.gen=shifted := by
  apply Polynomial.map_injective (algebraMap Integers Unramified) (IsFractionRing.injective Integers Unramified)
  rw [←minpoly.isIntegrallyClosed_eq_field_fractions' Unramified gen_integral,
    IsPrimitiveRoot.subOnePowerBasis_gen,xi_primitive.minpoly_sub_one_eq_cyclotomic_comp
    cyclotomic_irreducible,←shifted_eq,map_comp,map_cyclotomic]
  simp

private theorem eisenstein : (minpoly Integers fieldBasis.gen).IsEisensteinAt maximal := by
  rw [gen_minpoly]
  have mon : shifted.Monic := by unfold shifted; monicity <;> decide
  have deg : shifted.natDegree=4 := by unfold shifted; compute_degree <;> norm_num
  apply mon.isEisensteinAt_of_mem_of_notMem
  · exact ((Ideal.span_singleton_prime (by norm_num)).mpr prime_five).ne_top
  · intro n hn
    rw [deg] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_X_pow,coeff_X]
    all_goals exact ⟨2,by norm_num⟩
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simp only [shifted,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C_zero]
    norm_num
    rintro ⟨c,hc⟩
    apply prime_five.not_isUnit
    exact isUnit_of_dvd_one ⟨c,mul_left_cancel₀ (by norm_num : (5:Integers)≠0) (by linear_combination hc)⟩

abbrev order := Algebra.adjoin Integers ({xi-1} : Set Ambient)

/-- Integrality places the root in the order on which the residue map is defined. -/
theorem integral_in_order {y : Ambient} (hy : IsIntegral Integers y) : y∈order := by
  obtain ⟨f,hf⟩ := fieldBasis.exists_eq_aeval' y
  obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Integers) f
  obtain ⟨n,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) prime_five.irreducible
  have he := congrArg (aeval fieldBasis.gen) e
  rw [aeval_map_algebraMap,←IsScalarTower.algebraMap_smul Unramified b f,map_smul,←hf] at he
  have mem := Polynomial.aeval_mem_adjoin_singleton Integers fieldBasis.gen
    (p:=IsLocalization.integerNormalization (nonZeroDivisors Integers) f)
  rw [he,IsScalarTower.algebraMap_smul Unramified b y,hv,mul_smul] at mem
  have unscaled := order.smul_mem mem (↑v⁻¹:Integers)
  rw [←mul_smul,Units.inv_mul,one_smul] at unscaled
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    prime_five gen_integral hy unscaled eisenstein

abbrev modulus := (X:Residue[X])^4
abbrev Truncated := AdjoinRoot modulus
abbrev T : Truncated := AdjoinRoot.root modulus
abbrev scalar : Residue →+* Truncated := AdjoinRoot.of modulus
def constant : Truncated →+* Residue :=
  AdjoinRoot.lift (RingHom.id Residue) 0 (by simp [modulus])
theorem constant_scalar (x : Residue) : constant (scalar x)=x := AdjoinRoot.lift_of _
theorem constant_T : constant T=0 := AdjoinRoot.lift_root _
instance : CharP Truncated 5 :=
  charP_of_injective_ringHom (show Function.Injective scalar from (show Function.LeftInverse constant scalar
    from constant_scalar).injective) 5

theorem fourth_zero : T^4=0 := by
  simpa only [modulus,eval₂_pow,eval₂_X] using AdjoinRoot.eval₂_root modulus

/-- Through degree three, ξ reduces to exp(T) in the chosen coordinate. -/
def parameter : Truncated := T*(1+scalar ((2:Residue)⁻¹)*T+scalar ((6:Residue)⁻¹)*T^2)
theorem nilpotent_parameter : parameter^4=0 := by rw [parameter,mul_pow,fourth_zero,zero_mul]

abbrev coefficient := scalar.comp (WittVector.constantCoeff (p:=5) (R:=Residue))
instance : Algebra Integers Truncated := coefficient.toAlgebra
abbrev uniformizer : order := ⟨xi-1,Algebra.self_mem_adjoin_singleton Integers _⟩
instance : Module.IsTorsionFree Integers Ambient :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap Unramified Ambient).injective.comp (IsFractionRing.injective Integers Unramified))

theorem xi_sub_integral : IsIntegral Integers (xi-1) := gen_integral
abbrev integralBasis := Algebra.adjoin.powerBasis' xi_sub_integral

def reduceHom : order →ₐ[Integers] Truncated :=
  integralBasis.lift parameter (by
    have eq : minpoly Integers integralBasis.gen=minpoly Integers fieldBasis.gen := by
      rw [←minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective order Ambient),
        Algebra.adjoin.powerBasis'_gen]
      rfl
    rw [eq,gen_minpoly]
    simp only [shifted,map_add,map_pow,aeval_X,map_mul,map_ofNat]
    have five : (5:Truncated)=0 := CharP.cast_eq_zero _ 5
    have ten : (10:Truncated)=0 := by rw [show (10:Truncated)=5+5 by norm_num,five,zero_add]
    rw [nilpotent_parameter,five,ten]
    ring)

def reduce : order →+* Truncated := by exact reduceHom.toRingHom

theorem reduce_uniformizer : reduce uniformizer=parameter := by
  have eq : integralBasis.gen=uniformizer := Algebra.adjoin.powerBasis'_gen _
  rw [←eq]
  exact PowerBasis.lift_gen ..

def xiOrder : order := uniformizer+1
def zOrder : order := algebraMap Integers order liftRoot
theorem xi_val : (xiOrder:Ambient)=xi := sub_add_cancel ..
theorem z_val : (zOrder:Ambient)=z := rfl
theorem reduce_xi : reduce xiOrder=1+parameter := by rw [xiOrder,reduce.map_add,reduce_uniformizer,reduce.map_one,add_comm]
theorem reduce_z : reduce zOrder=scalar residueRoot := by
  change reduceHom (algebraMap Integers order liftRoot)=_
  rw [AlgHom.commutes]
  rfl

/-- Frobenius kills each positive degree and is the residue Frobenius on constants. -/
theorem fifth_is_constant (x : Truncated) : x^5=scalar ((constant x)^5) := by
  have eq : frobenius Truncated 5 = (scalar.comp (frobenius Residue 5)).comp constant := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      change (scalar a)^5=scalar ((constant (scalar a))^5)
      rw [constant_scalar,map_pow]
    · change T^5=scalar ((constant T)^5)
      rw [show T^5=T^4*T by ring,fourth_zero,zero_mul,constant_T,zero_pow (by decide : 5≠0),map_zero]
  exact DFunLike.congr_fun eq x

/-- Each denominator in the unit test has an inverse in the integral order. -/
theorem unit_factor (m n : ℕ) (hm : ¬97∣m*5) : IsUnit (1-zOrder^m*xiOrder^n) := by
  have iw : IsUnit (1-liftRoot^(m*5)) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (1-liftRoot^(m*5))≠0
    rw [map_sub,map_one,map_pow]
    change 1-residueRoot^(m*5)≠0
    intro zero
    exact hm (residue_primitive.dvd_of_pow_eq_one _ (sub_eq_zero.mp zero).symm)
  have fifth : xiOrder^5=1 := Subtype.ext (by change (xiOrder:Ambient)^5=1; rw [xi_val,xi_primitive.pow_eq_one])
  have product : IsUnit (1-(zOrder^m*xiOrder^n)^5) := by
    rw [mul_pow,←pow_mul zOrder,pow_right_comm xiOrder n 5,fifth,one_pow,mul_one]
    simpa only [map_sub,map_one,map_pow,zOrder] using iw.map (algebraMap Integers order)
  rw [←mul_neg_geom_sum _ 5] at product
  exact isUnit_of_mul_isUnit_left product

private theorem isIntegral_order (x : order) : IsIntegral Integers (x:Ambient) := by
  have inc : order ≤ integralClosure Integers Ambient := Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (show IsIntegral Integers (xi-1) from gen_integral))
  exact inc x.property

/-- For a relation between integral elements with invertible denominator the fifth
root may lie anywhere in the local field. Reduction gives a scalar multiple. -/
theorem reduce_fifth_ratio (a b : order) (hb : IsUnit b) {y : Ambient}
    (eq : (a:Ambient)=y^5*(b:Ambient)) :
    ∃ c : Residue, reduce a=scalar c*reduce b := by
  let v : order := a*(↑(hb.unit⁻¹):order)
  have val : y^5=(v:Ambient) := by
    change y^5=(a:Ambient)*((hb.unit⁻¹:orderˣ):order)
    rw [eq]
    have cancel : (b:Ambient)*(((hb.unit⁻¹:orderˣ):order):Ambient)=1 :=
      congrArg Subtype.val (show b*(↑(hb.unit⁻¹):order)=1 by simpa only [hb.unit_spec] using Units.mul_inv hb.unit)
    rw [mul_assoc,cancel,mul_one]
  have hy : IsIntegral Integers y := IsIntegral.of_pow (by decide : 0<5) (val ▸ isIntegral_order v)
  let t : order := ⟨y,integral_in_order hy⟩
  have h : a=t^5*b := Subtype.ext eq
  exact ⟨(constant (reduce t))^5,by rw [h,map_mul,map_pow,fifth_is_constant]⟩

def residueFactor (m n : ℕ) := 1-scalar (residueRoot^m)*(1+parameter)^n
private def factor (m n : ℕ) := 1-zOrder^m*xiOrder^n
private theorem reduce_factor (m n : ℕ) : reduce (factor m n)=residueFactor m n := by
  unfold factor residueFactor
  rw [reduce.map_sub,reduce.map_one,reduce.map_mul,reduce.map_pow,reduce.map_pow,reduce_z,reduce_xi,scalar.map_pow]

theorem scalar_cross {a b : Truncated} (eq : ∃ c, a=scalar c*b) :
    a*scalar (constant b)=b*scalar (constant a) := by
  obtain ⟨c,rfl⟩ := eq
  rw [map_mul,constant_scalar,map_mul]
  ring

/-- Test any cleared cyclotomic unit word directly from its equality in the
ambient field. Both products retain all four coefficients in the residue algebra. -/
theorem word_reduces {I : Type*} [Fintype I] (a b n e : I → ℕ)
    (den : ∀ i, ¬97∣b i*5) {y : Ambient}
    (eq : (∏ i, (1-z^(a i)*xi^(n i))^(e i)) = y^5*∏ i, (1-z^(b i)*xi^(n i))^(e i)) :
    let A := ∏ i, residueFactor (a i) (n i) ^ e i
    let B := ∏ i, residueFactor (b i) (n i) ^ e i
    A*scalar (constant B)=B*scalar (constant A) := by
  classical
  let A := ∏ i, factor (a i) (n i)^e i
  let B := ∏ i, factor (b i) (n i)^e i
  have unit : IsUnit B := Finset.univ.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => (unit_factor (b i) (n i) (den i)).pow (e i))
  have valA : (A:Ambient)=∏ i, (1-z^(a i)*xi^(n i))^(e i) := by
    change order.val A=_
    simp only [A,factor,map_prod,map_pow,map_sub,map_mul,map_one]
    simp only [show order.val zOrder=z from z_val,show order.val xiOrder=xi from xi_val]
  have valB : (B:Ambient)=∏ i, (1-z^(b i)*xi^(n i))^(e i) := by
    change order.val B=_
    simp only [B,factor,map_prod,map_pow,map_sub,map_mul,map_one]
    simp only [show order.val zOrder=z from z_val,show order.val xiOrder=xi from xi_val]
  have h := scalar_cross (reduce_fifth_ratio A B unit (y:=y) (by rw [valA,valB,eq]))
  simpa only [A,B,map_prod,map_pow,reduce_factor] using h

end
end Proofs.Beal.NinetySevenIntegralReduction
