module

public import Proofs.Beal.VariableSplitVanishing
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # From six residue identities to one global congruence

The sum of six unnormalized Fourier projectors is the scalar seven.
Seven is invertible modulo 841. On each projector a primitive seventh
root acts by one of the six rational scalars tested in SplitVanishing.
This gives divisibility by the thirtieth power of ξ−1 in the full ring
of integers, without choosing a place over 29.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitInterpolation
open NumberField VariableSplitVanishing
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

private def root (i : Fin 6) : B := (190:B)^(i.val+1)
private theorem root_spec : ∀ i : Fin 6, root i ^ 7 = 1 ∧ root i ≠ 1 := by decide +kernel
private theorem root_sum : ∀ k : Fin 7,
    ∑ i : Fin 6, (root i^6)^k.val = (if k = 0 then 7 else 0) - 1 := by decide +kernel

variable {R : Type*} [CommRing R] {x y : R} (f : B →+* R)

private def projector (x : R) (i : Fin 6) : R :=
  ∑ k : Fin 7, (x * f (root i)^6)^k.val

private theorem sum_projector (hx : ∑ k : Fin 7, x^k.val = 0) :
    ∑ i : Fin 6, projector f x i = 7 := by
  unfold projector
  rw [Finset.sum_comm]
  have each (k : Fin 7) :
      ∑ i : Fin 6, (x * f (root i)^6)^k.val = x^k.val * (if k=0 then 7 else 0) - x^k.val := by
    simp only [mul_pow,←Finset.mul_sum,←map_pow,←map_sum,root_sum,map_sub,map_one,
      apply_ite f,map_ofNat,map_zero,mul_sub,mul_one]
  simp_rw [each]
  rw [Finset.sum_sub_distrib,hx,sub_zero]
  simp [mul_ite]

private theorem proj_action (hx : x^7 = 1) (i : Fin 6) :
    x * projector f x i = f (root i) * projector f x i := by
  let t := f (root i)
  have ht : t^7=1 := by rw [show t=f (root i) from rfl,←map_pow,(root_spec i).1,map_one]
  let u := x*t^6
  have hu : u^7=1 := by unfold u; rw [mul_pow,hx,pow_right_comm t,ht,one_pow,one_mul]
  have h : (u-1) * projector f x i = 0 := by
    change (u-1) * (∑ k : Fin 7, u^k.val) = 0
    rw [Fin.sum_univ_eq_sum_range]
    rw [mul_geom_sum,hu,sub_self]
  have e : x = t*u := by unfold u; rw [mul_left_comm,←pow_succ',ht,mul_one]
  change x*_ = t*_
  calc
    _ = (t*u)*projector f x i := congrArg (· * projector f x i) e
    _ = _ := by linear_combination t * h

private theorem prod_congr {ι : Type*} [Fintype ι] {a b : ι → R} {v : R}
    (h : ∀ i, a i * v = b i * v) : (∏ i, a i)*v = (∏ i, b i)*v := by
  classical
  suffices ∀ s : Finset ι, (∏ i ∈ s, a i)*v = (∏ i ∈ s, b i)*v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_assoc,ih,←mul_assoc,
      mul_comm (a i),mul_assoc,h,←mul_assoc,mul_comm _ (b i)]

private theorem pow_congr {a b v : R} (h : a*v=b*v) (n : ℕ) : a^n*v=b^n*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_assoc,h,mul_left_comm,ih,mul_left_comm,←mul_assoc]

private theorem product_congr {a b v : R} (h : a*v=b*v) (n : Bool) :
    product n a y * v = product n b y * v := by
  apply prod_congr
  intro i
  apply prod_congr
  intro t
  apply pow_congr
  rw [sub_mul,sub_mul,mul_comm (a^_),mul_comm (b^_),mul_assoc,mul_assoc,pow_congr h]

include f in
theorem interpolate (hx : x^7=1) (hx' : ∑ k : Fin 7, x^k.val=0)
    (hy : y^29=1) (hs : ∑ k : I, y^k.val=0) (hr : (29:R)*(y-1)^2=0) :
    product true x y = product false x y := by
  have h7 : IsUnit (7:R) := by
    have u : IsUnit (7:B) := isUnit_iff_dvd_one.mpr ⟨(721:B),by decide⟩
    simpa only [map_ofNat] using u.map f
  apply h7.mul_left_inj.mp
  rw [←sum_projector f hx', Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [product_congr (proj_action f hx i),product_congr (proj_action f hx i) false,
    vanish f (root_spec i).1 (root_spec i).2 hy hs hr]

private theorem map_product {S : Type*} [CommRing S] (g : R →+* S) (n : Bool) (u v : R) :
    g (product n u v) = product n (g u) (g v) := by
  simp only [product,map_prod,map_pow,map_one,map_sub,map_mul]

variable {E : Type*} [Field E] {Z X : E}
variable (hZ : IsPrimitiveRoot Z 7) (hX : IsPrimitiveRoot X 29)

open scoped VariableSplitAuxiliary in
theorem global_congruence :
    (hX.toInteger-1)^30 ∣
      product true hZ.toInteger hX.toInteger - product false hZ.toInteger hX.toInteger := by
  let J : Ideal (𝓞 E) := Ideal.span {(hX.toInteger-1)^30}
  let S := (𝓞 E) ⧸ J
  let g : 𝓞 E →+* S := Ideal.Quotient.mk J
  have test (t : 𝓞 E) : g t = 0 ↔ (hX.toInteger-1)^30 ∣ t :=
    (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton
  have d : (hX.toInteger-1)^28 ∣ (29:𝓞 E) := by
    simpa only [Nat.cast_ofNat] using
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 29 hX).dvd
  have h0 : ((841:ℕ):S)=0 := by
    rw [←map_natCast g]
    apply (test _).mpr
    rw [show 841=29^2 by decide,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_dvd_pow _ (show 30 ≤ 28*2 by decide)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd d 2)
  let f' := ZMod.castHom (ringChar.dvd h0) S
  have hr : (29:S)*(g hX.toInteger - 1)^2=0 := by
    rw [←map_one g,←map_sub,←map_pow,←map_ofNat g,←map_mul]
    apply (test _).mpr
    rw [show 30=28+2 by decide,pow_add]
    exact mul_dvd_mul_right d _
  have hzsum : ∑ k : Fin 7, (g hZ.toInteger)^k.val = 0 := by
    simp only [←map_pow,←map_sum,Fin.sum_univ_eq_sum_range,
      hZ.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide),map_zero]
  have hysum : ∑ k : I, (g hX.toInteger)^k.val = 0 := by
    change ∑ k : Fin 29, (g hX.toInteger)^k.val = 0
    simp only [←map_pow,←map_sum,Fin.sum_univ_eq_sum_range,
      hX.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide),map_zero]
  rw [←test,map_sub,map_product,map_product,sub_eq_zero]
  exact interpolate f' (by rw [←map_pow,hZ.toInteger_isPrimitiveRoot.pow_eq_one,map_one])
    hzsum (by rw [←map_pow,hX.toInteger_isPrimitiveRoot.pow_eq_one,map_one]) hysum hr

#print axioms interpolate
#print axioms global_congruence
end
end Proofs.Beal.VariableSplitInterpolation
