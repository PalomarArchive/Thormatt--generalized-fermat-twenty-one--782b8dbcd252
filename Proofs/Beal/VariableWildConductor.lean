module

public import Proofs.Beal.VariableWildConstant
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-! # Testing a constant word at the conductor prime

Reduction at ζ = 1 sends the circular unit of index n to n². The
constant word therefore squares to one by Wilson's theorem. On the
positive diagonal with p ∤ a+b, the remaining factor 4 must be a qth
power modulo p. This test uses no information modulo q².
-/

@[expose] public section
namespace Proofs.Beal.VariableWildConductor
open NumberField Polynomial VariableRealFactor VariableUnits VariableWildConstant
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p)
include hz

set_option backward.isDefEq.respectTransparency false in
private theorem place : ∃ f : 𝓞 K →+* ZMod p, f hz.toInteger = 1 := by
  let f : 𝓞 K →ₐ[ℤ] ZMod p := hz.integralPowerBasis.lift 1 (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [←show cyclotomic p ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz hp.out.pos,
      aeval_def,eval₂_eq_eval_map,map_cyclotomic,eval_one_cyclotomic_prime,ZMod.natCast_self])
  refine ⟨f.toRingHom,?_⟩
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

variable [IsCMField K]

omit [IsCyclotomicExtension {p} ℚ K] in
private theorem geom (i : J p) :
    embed K (circular hz i : O K) =
      (∑ j ∈ Finset.range (i.val+2), hz.toInteger^j) *
      (∑ j ∈ Finset.range (i.val+2), (hz.toInteger^(p-1))^j) := by
  let x := hz.toInteger
  let y := x^(p-1)
  have xy : x*y = 1 := by
    rw [show x*y = x*x^(p-1) from rfl, ←pow_succ',Nat.sub_add_cancel hp.out.one_le]
    exact hz.toInteger_isPrimitiveRoot.pow_eq_one
  have nx : x ≠ 1 := hz.toInteger_isPrimitiveRoot.ne_one hp.out.one_lt
  have ny : y ≠ 1 := by intro h; rw [h,mul_one] at xy; exact nx xy
  have e : 2-(x+y) = (x-1)*(y-1) := by linear_combination -xy
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr nx) (sub_ne_zero.mpr ny))
  rw [←e,circular_embed,e,mul_mul_mul_comm,mul_geom_sum,mul_geom_sum]
  have hn : x^(i.val+2)*y^(i.val+2) = 1 := by rw [←mul_pow,xy,one_pow]
  change 2-(x^(i.val+2)+y^(i.val+2)) = (x^(i.val+2)-1)*(y^(i.val+2)-1)
  linear_combination -hn

theorem residue (hpo : Odd p) :
    ∃ φ : O K →+* ZMod p, φ (delta hz) = 0 ∧ φ (allUnits hz : O K)^2 = 1 := by
  obtain ⟨f,hf⟩ := place hz
  let φ := f.comp (embed K).toRingHom
  have e : embed K (delta hz) = 2-(hz.toInteger+hz.toInteger^(p-1)) := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    change algebraMap (𝓞 K) K (algebraMap (O K) (𝓞 K) (delta hz)) = _
    rw [←IsScalarTower.algebraMap_apply,map_sub,map_ofNat,map_add,map_pow]
    change algebraMap (O K) K (delta hz) = 2-(z+z^(p-1))
    rw [map_delta hz]
    have inv : z^(p-1) = z⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le,hz.pow_eq_one])
    rw [inv]
  refine ⟨φ,?_,?_⟩
  · change f (embed K (delta hz)) = 0
    rw [e,map_sub,map_ofNat,map_add,map_pow,hf,one_pow]
    ring
  have val (i : J p) : φ (circular hz i:O K) = ((i.val+2:ℕ):ZMod p)^2 := by
    change f (embed K _) = _
    simp only [geom,map_mul,map_sum,map_pow,hf,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,pow_two]
  have fact : (∏ i : J p, (i.val+2:ℕ)) = Nat.factorial ((p-1)/2) := by
    rw [Nat.factorial_eq_prod_range_add_one,←Fin.prod_univ_eq_prod_range]
    have h : (p-1)/2-1+1 = (p-1)/2 := by obtain ⟨m,hm⟩ := hpo; have := hp.out.one_lt; omega
    have aux (m : ℕ) : (∏ i : Fin m, (i.val+2:ℕ)) = ∏ i : Fin (m+1), (i.val+1:ℕ) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero,zero_add,one_mul,Fin.val_succ,Nat.add_assoc]
    exact (aux ((p-1)/2-1)).trans (by rw [h])
  simp only [allUnits,Units.coe_prod,map_prod,val,Finset.prod_pow]
  rw [←Nat.cast_prod,fact]
  have wilson := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq hpo
  rw [ZMod.wilsons_lemma] at wilson
  have h := congrArg (fun t : ZMod p => t^2) wilson
  rw [mul_pow,pow_right_comm (-1:ZMod p),neg_one_sq,one_pow,one_mul] at h
  exact h.symm

variable {k : ZMod q} {w : O K} {a b u : ℤ}

theorem positive (hl : 2 < q) (hd : q ∣ p-1) (test : (4:ZMod p)^((p-1)/q) ≠ 1)
    (hs : a+b=u^q) (ram : ¬ (p:ℤ) ∣ a+b)
    (eq : quadratic hz a b = (4-delta hz) * (unitWord hz (fun _ => k):O K) * w^q) :
    False := by
  obtain ⟨φ,hδ,hU⟩ := residue hz (odd_conductor hl hd)
  let v := φ (allUnits hz:O K)^k.val
  have hv : v^q = v := by
    have hv2 : v^2 = 1 := by unfold v; rw [pow_right_comm,hU,one_pow]
    obtain ⟨m,hm⟩ := hq.out.odd_of_ne_two hl.ne'
    rw [hm,pow_succ,pow_mul,hv2,one_pow,one_mul]
  have hu : (u:ZMod p) ≠ 0 := by
    rw [hs,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_pow] at ram
    exact fun h => ram (by rw [h,zero_pow hq.out.ne_zero])
  have H : ((u:ZMod p)^2)^q = 4*(v*φ w)^q := by
    have h := congrArg φ eq
    rw [quadratic,map_sub,map_pow,map_add,map_intCast,map_intCast,map_mul,hδ,zero_mul,
      sub_zero,←Int.cast_add,hs,Int.cast_pow,map_mul,map_mul,map_sub,map_ofNat,hδ,
      sub_zero,constant_word,Units.val_pow_eq_pow_val,map_pow,map_pow] at h
    rw [pow_right_comm,mul_pow,hv,←mul_assoc]
    exact h
  have nv : v*φ w ≠ 0 := by
    intro h
    rw [h,zero_pow hq.out.ne_zero,mul_zero] at H
    exact pow_ne_zero _ (pow_ne_zero _ hu) H
  have h := congrArg (fun x : ZMod p => x^((p-1)/q)) H
  rw [mul_pow,←pow_mul _ q,←pow_mul _ q,Nat.mul_div_cancel' hd,
    ZMod.pow_card_sub_one_eq_one (pow_ne_zero 2 hu),
    ZMod.pow_card_sub_one_eq_one nv,mul_one] at h
  exact test h.symm

#print axioms residue
#print axioms positive
end
end Proofs.Beal.VariableWildConductor
