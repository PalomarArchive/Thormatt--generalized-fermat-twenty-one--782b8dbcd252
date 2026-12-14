module

public import Proofs.Beal.VariableOrbitUnits
public import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.Tactic

/-! # Weighted products from an integral autocorrelation certificate

A coefficient function on the additive residue group has constant
autocorrelation away from zero. Its polynomial value at any primitive
root times the value at the inverse root is the jump at zero.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobi
open NumberField VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

abbrev starO (N : ℕ) [NeZero N] [IsCMField (E N)] :=
  IsCMField.ringOfIntegersComplexConj (E N)

variable {N : ℕ} [NeZero N] (coeff weight : ZMod N → ℕ)

def J {R : Type*} [CommRing R] (z : R) : R :=
  ∑ i : ZMod N, (coeff i : R) * z^i.val

def A : O N := ∏ i : ZMod N, J coeff (gen N^i.val) ^ weight i

theorem map_J {R S : Type*} [CommRing R] [CommRing S] {H : Type*}
    [FunLike H R S] [RingHomClass H R S] (f : H) (z : R) :
    f (J coeff z) = J coeff (f z) := by
  simp only [J,map_sum,map_mul,map_natCast,map_pow]

theorem gen_star (N : ℕ) [NeZero N] [IsCMField (E N)] : gen N * starO N (gen N) = 1 := by
  apply RingOfIntegers.coe_injective
  rw [map_mul,map_one]
  change generator N * IsCMField.complexConj (E N) (generator N) = 1
  have eq : IsCMField.complexConj (E N) (generator N) = (generator N)⁻¹ := by
    let φ : E N →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one
      (by rw [←map_pow,(generator_primitive N).pow_eq_one,map_one]) (NeZero.ne N)
  rw [eq,mul_inv_cancel₀ ((generator_primitive N).ne_zero (NeZero.ne N))]

theorem shift {R : Type*} [CommRing R] {z v : R}
    (h : z^N = 1) (hv : z*v=1) (f g : ZMod N → R) :
    (∑ i : ZMod N, f i * z^i.val) * (∑ i : ZMod N, g i * v^i.val) =
    ∑ d : ZMod N, (∑ i : ZMod N, f (d+i) * g i) * z^d.val := by
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Equiv.coe_addRight, ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]
  rw [show ∀ a b c d e : R, a * (b * c) * (d * e) = a * d * b * (c * e) from
    fun _ _ _ _ _ => by ring, ← mul_pow,hv,one_pow,mul_one]

theorem sum_zero {R : Type*} [CommRing R] [IsDomain R] (hN : 1<N)
    {z : R} (h : IsPrimitiveRoot z N) : ∑ d : ZMod N, z^d.val = 0 := by
  have he : (∑ d : ZMod N, z^d.val) * z = ∑ d : ZMod N, z^d.val := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i => z^i.val))
    have e : (1:ZMod N).val = 1 := by simpa using ZMod.val_natCast_of_lt hN
    simp only [Equiv.coe_addRight,ZMod.val_add, ←pow_eq_pow_mod _ h.pow_eq_one,e,pow_succ]
  exact (mul_left_cancel₀ (sub_ne_zero.mpr (h.ne_one hN)) (show
    (z-1) * (∑ d : ZMod N, z^d.val) = (z-1)*0 by
    rw [sub_mul,one_mul,mul_comm z,he,sub_self,mul_zero]))

variable {B ℓ : ℕ} (hN : 1<N)
    (correlation : ∀ d : ZMod N,
      (∑ i : ZMod N, coeff (d+i) * coeff i) = B + if d = 0 then ℓ else 0)
    (cop : ∀ i, weight i ≠ 0 → i.val.Coprime N)

include hN correlation

theorem pair {R : Type*} [CommRing R] [IsDomain R] {z v : R} (h : IsPrimitiveRoot z N)
    (hv : z*v=1) : J coeff z * J coeff v = (ℓ:R) := by
  unfold J
  rw [shift h.pow_eq_one hv]
  simp only [←Nat.cast_mul,←Nat.cast_sum,correlation,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
    add_mul,Finset.sum_add_distrib,←Finset.mul_sum,sum_zero hN h,mul_zero,zero_add]
  simp

include cop
variable [IsCMField (E N)]

theorem anti : A coeff weight * starO N (A coeff weight) = (ℓ:O N)^(∑ i, weight i) := by
  unfold A
  rw [map_prod,←Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow,map_J,map_pow,←mul_pow]
  by_cases hi : weight i = 0
  · simp [hi]
  rw [pair coeff hN correlation ((primitive N).pow_of_coprime i.val (cop i hi))
    (by rw [←mul_pow,gen_star,one_pow])]

theorem nonzero (hl : ℓ ≠ 0) : A coeff weight ≠ 0 := by
  intro he
  have h := anti coeff weight hN correlation cop
  rw [he,zero_mul] at h
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hl) h.symm

#print axioms anti
#print axioms nonzero
#print axioms pair
#print axioms gen_star
end
end Proofs.Beal.VariableOrbitJacobi
