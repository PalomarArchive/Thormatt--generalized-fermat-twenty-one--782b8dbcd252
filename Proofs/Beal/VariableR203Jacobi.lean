module

public import Proofs.Beal.VariableR203OrbitUnits
public import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.Tactic

/-! # A weighted Jacobi product in conductor 203

The packed coefficients count the discrete logarithms of x(1-x) in
the field with 2437 elements, to base 2, taken modulo 203. Only the
checked autocorrelation and the separate residue tables are used.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Jacobi

open NumberField VariableR203OrbitUnits
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
set_option exponentiation.threshold 2000

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
scoped instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {203}) ⟨203,rfl,by decide⟩

abbrev starO := IsCMField.ringOfIntegersComplexConj E

def coeff (i : Conductor) : ℕ :=
  180745487814161120859448899397266923170874670451054814104481057873305983372352774021149630199264575759484494318805755939365421699744906879117299526237714209915720617664084514359391066245770089361851746981412810881141817389218550267076705081050807483010234237888351768503654459139276312427399810545772538322 / 32^i.val % 32

def weight (i : Conductor) : ℕ :=
  if i.val % 7 = 0 ∨ i.val % 29 = 0 then 0 else
  ((if i.val % 7 = 1 ∨ i.val % 7 = 2 ∨ i.val % 7 = 4 then 1 else 28) * i.val^18) % 29

def J {R : Type*} [CommRing R] (z : R) : R :=
  ∑ i : Conductor, (coeff i : R) * z^i.val

def A : O := ∏ i : Conductor, J (gen^i.val) ^ weight i

theorem weight_coprime : ∀ i : Conductor, weight i ≠ 0 → i.val.Coprime 203 := by
  decide +kernel

theorem weight_sum : ∑ i : Conductor, weight i = 2436 := by
  decide +kernel

theorem correlation : ∀ d : Conductor,
    (∑ i : Conductor, coeff (d+i) * coeff i) = 29196 + if d = 0 then 2437 else 0 := by
  decide +kernel

theorem map_J {R S : Type*} [CommRing R] [CommRing S] {H : Type*}
    [FunLike H R S] [RingHomClass H R S] (f : H) (z : R) :
    f (J z) = J (f z) := by
  simp only [J, map_sum, map_mul, map_natCast, map_pow]

theorem gen_star : gen * starO gen = 1 := by
  apply RingOfIntegers.coe_injective
  rw [map_mul,map_one]
  change generator * IsCMField.complexConj E generator = 1
  have eq : IsCMField.complexConj E generator = generator⁻¹ := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,generator_primitive.pow_eq_one,map_one])
      (by decide : 203 ≠ 0)
  rw [eq, mul_inv_cancel₀ (generator_primitive.ne_zero (by decide))]

theorem shift {R : Type*} [CommRing R] {z v : R}
    (h : z^203 = 1) (hv : z*v=1) (f g : Conductor → R) :
    (∑ i : Conductor, f i * z^i.val) * (∑ i : Conductor, g i * v^i.val) =
    ∑ d : Conductor, (∑ i : Conductor, f (d+i) * g i) * z^d.val := by
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Equiv.coe_addRight, ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]
  rw [show ∀ a b c d e : R, a * (b * c) * (d * e) = a * d * b * (c * e) from
    fun _ _ _ _ _ => by ring, ← mul_pow,hv,one_pow,mul_one]

theorem sum_zero {z : O} (h : IsPrimitiveRoot z 203) :
    ∑ d : Conductor, z^d.val = 0 := by
  have he : (∑ d : Conductor, z^d.val) * z = ∑ d : Conductor, z^d.val := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Conductor)) (fun i => z^i.val))
    simp only [Equiv.coe_addRight,ZMod.val_add, ← pow_eq_pow_mod _ h.pow_eq_one, show (1 : Conductor).val = 1 by rfl, pow_succ]
  exact (mul_left_cancel₀ (sub_ne_zero.mpr (h.ne_one (by decide))) (show
    (z-1) * (∑ d : Conductor, z^d.val) = (z-1)*0 by
    rw [sub_mul,one_mul,mul_comm z,he,sub_self,mul_zero]))

theorem pair {z v : O} (h : IsPrimitiveRoot z 203) (hv : z*v=1) :
    J z * J v = 2437 := by
  unfold J
  rw [shift h.pow_eq_one hv]
  simp only [← Nat.cast_mul, ← Nat.cast_sum,correlation,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
    add_mul,Finset.sum_add_distrib, ← Finset.mul_sum,sum_zero h,mul_zero,zero_add]
  simp

theorem anti : A * starO A = (2437^84:O)^29 := by
  unfold A
  rw [map_prod, ← Finset.prod_mul_distrib, ← pow_mul, show 84*29 = ∑ i : Conductor, weight i from weight_sum.symm, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_J, map_pow, ← mul_pow]
  by_cases hi : weight i = 0
  · simp [hi]
  rw [pair (primitive.pow_of_coprime i.val (weight_coprime i hi))
    (by rw [← mul_pow,gen_star,one_pow])]

theorem nonzero : A ≠ 0 := by
  intro he
  have h := anti
  rw [he, zero_mul] at h
  exact (by norm_num : (2437^84:O)^29 ≠ 0) h.symm

#print axioms anti
#print axioms nonzero
#print axioms correlation
#print axioms weight_sum
#print axioms gen_star

end
end Proofs.Beal.VariableR203Jacobi
