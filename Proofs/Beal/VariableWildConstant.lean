module

public import Proofs.Beal.VariableUnits
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Constant circular words at prime conductor

Pairing the nonzero residues with their negatives gives p as the
product of the circular units times δ^((p−1)/2). If q is odd and divides
p−1, multiplying a constant word by an even power of p produces a qth
power without denominators.
-/

@[expose] public section
namespace Proofs.Beal.VariableWildConstant
open NumberField VariableRealFactor VariableUnits
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z p)

private def pair (z : K) (n : ℕ) := (1-z^n)*(1-(z^n)⁻¹)

include hz in
omit [Fact p.Prime] in
private theorem pairs {n : ℕ} (hn : n+n+1 = p) :
    (∏ i : Fin n, pair z (i.val+1)) = (p:K) := by
  subst p
  have h := IsPrimitiveRoot.prod_one_sub_pow_eq_order hz
  rw [←Fin.prod_univ_eq_prod_range] at h
  rw [Nat.cast_add,Nat.cast_one,←h]
  unfold pair
  rw [Finset.prod_mul_distrib,Fin.prod_univ_add (a:=n) (b:=n)]
  refine congrArg₂ (· * ·) rfl ?_
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  have e : (z^(i.val+1))⁻¹ = z^((Fin.natAdd n (Fin.revPerm i)).val+1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_add]
    have num : i.val+1+((Fin.natAdd n (Fin.revPerm i)).val+1) = n+n+1 := by
      simp only [Fin.val_natAdd,Fin.revPerm_apply,Fin.val_rev]
      omega
    rw [num,hz.pow_eq_one]
  rw [e]

omit hq in
theorem odd_conductor (hl : 2 < q) (hd : q ∣ p-1) : Odd p := by
  have ho := hp.out.one_lt
  have le := Nat.le_of_dvd (show 0 < p-1 by omega) hd
  exact hp.out.odd_of_ne_two (by omega)

variable [NumberField K] [IsCMField K]

def allUnits : (O K)ˣ := ∏ i : J p, circular hz i

include hz
private theorem pair_delta {n : ℕ} (h : IsPrimitiveRoot (z^n) p) :
    algebraMap (O K) K (delta h) = pair z n := by
  have nz := hz.ne_zero hp.out.ne_zero
  rw [map_delta,pair]
  field_simp
  ring

theorem product (hpo : Odd p) : delta hz ^ ((p-1)/2) * (allUnits hz:O K) = p := by
  have size : Fintype.card (J p) = (p-1)/2-1 := Fintype.card_fin _
  have ho := hp.out.one_lt
  obtain ⟨m,hm⟩ := hpo
  have first : algebraMap (O K) K (delta hz) = pair z 1 := by
    rw [map_delta,pair,pow_one]
    have nz := hz.ne_zero hp.out.ne_zero
    field_simp
    ring
  have mid : delta hz ^ ((p-1)/2) * (allUnits hz:O K) =
      delta hz * ∏ i : J p, delta hz * (circular hz i:O K) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      size, allUnits, Units.coe_prod]
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega)]
  apply FaithfulSMul.algebraMap_injective (O K) K
  have h := pairs hz (n:=((p-1)/2-1)+1) (by omega)
  rw [Fin.prod_univ_succ] at h
  rw [mid,map_mul,map_prod,map_natCast,first,←h]
  refine congrArg₂ (· * ·) rfl ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [circular_spec]
  exact pair_delta hz _

omit [IsCMField K] [Fact q.Prime] in
theorem constant_word (k : ZMod q) :
    unitWord hz (fun _ => k) = allUnits hz ^ k.val := by
  simp [unitWord,allUnits,Finset.prod_pow]

theorem clear (hl : 2 < q) (hd : q ∣ p-1) (k : ZMod q) :
    ∃ r < q, ∃ v : O K, (p:O K)^(2*r)*(unitWord hz (fun _ => k):O K) = v^q := by
  have hpo := odd_conductor hl hd
  have h₂ : (2:ZMod q) ≠ 0 := by
    rw [←Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  let r := (-k / 2 : ZMod q).val
  have dr : q ∣ 2*r+k.val := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_two,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      mul_comm,div_mul_cancel₀ _ h₂,neg_add_cancel]
  obtain ⟨m,hm⟩ := dr
  obtain ⟨n,hn⟩ := hd
  have exp : (p-1)/2 * (2*r) = n*r*q := by
    have even : (p-1)/2 * 2 = p-1 := by obtain ⟨l,he⟩ := hpo; omega
    rw [←mul_assoc,even,hn]
    ring
  refine ⟨r,ZMod.val_lt _,delta hz ^ (n*r)*(allUnits hz:O K)^m,?_⟩
  rw [constant_word,Units.val_pow_eq_pow_val,←product hz hpo,mul_pow,mul_assoc,
    ←pow_add,hm,mul_pow,←pow_mul,←pow_mul,←pow_mul,exp,Nat.mul_comm q m]

#print axioms product
#print axioms clear
end
end Proofs.Beal.VariableWildConstant
