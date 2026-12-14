module

public import Proofs.Beal.VariableOrbitUnits
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

/-! # Logarithmic derivative ring at a prime dividing a cyclotomic conductor

For N = p q with p prime to q and a primitive p-th root z in F_q,
send the cyclotomic generator to any primitive translate of zT.
Here T is a root of Φ_q in characteristic q. The derivative T(T−1) d/dT
descends to this ring and annihilates every constant.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLocalMap
open VariableOrbitUnits Polynomial TrivSqZeroExt NumberField
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable (q : ℕ) [Fact q.Prime]

abbrev B := AdjoinRoot (cyclotomic q (ZMod q))
abbrev D := TrivSqZeroExt (B q) (B q)
def T : B q := AdjoinRoot.root _

def Flat {N : ℕ} [NeZero N] (u : O N) : Prop :=
  ∀ φ : O N →+* B q, ∃ c : ZMod q, φ u = algebraMap (ZMod q) (B q) c

theorem cyclo : cyclotomic q (ZMod q) = (X-1)^(q-1) := by
  simpa only [one_mul,cyclotomic_one] using
    (cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod q)
      (show ¬q ∣ 1 from (Fact.out : q.Prime).not_dvd_one))

theorem T_root : aeval (T q) (cyclotomic q (ZMod q)) = 0 := by
  rw [T,aeval_def,AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root _

theorem T_nil : (T q-1)^(q-1)=0 := by
  simpa only [cyclo,map_pow,map_sub,map_one,aeval_X] using T_root q

theorem T_pow : T q ^ q = 1 := by
  obtain ⟨f,h⟩ := cyclotomic.dvd_X_pow_sub_one q (ZMod q)
  have e := congrArg (aeval (T q)) h
  simpa only [map_sub,map_one,map_pow,aeval_X,map_mul,T_root,zero_mul,sub_eq_zero] using e

def jet : D q := ⟨T q,T q*(T q-1)⟩

private theorem jet_nil : (jet q-1)^(q-1)=0 := by
  apply TrivSqZeroExt.ext
  · rw [fst_pow,fst_sub,fst_one,fst_zero]
    exact T_nil q
  · rw [snd_pow,fst_sub,snd_sub,fst_one,snd_one,snd_zero,sub_zero,smul_eq_mul]
    change (q-1) • ((T q-1)^(q-1).pred*(T q*(T q-1)))=0
    have lo := (Fact.out : q.Prime).two_le
    rw [mul_left_comm,←pow_succ,show (q-1).pred+1=q-1 by rw [Nat.pred_eq_sub_one]; omega,T_nil,mul_zero,smul_zero]

def deriv : B q →ₐ[ZMod q] D q :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId (ZMod q) (D q)) (jet q) (by
    change aeval (jet q) (cyclotomic q (ZMod q)) = 0
    simp only [cyclo,map_pow,map_sub,map_one,aeval_X,jet_nil])

theorem deriv_T : deriv q (T q) = jet q := AdjoinRoot.liftAlgHom_root ..

theorem deriv_fst (u : B q) : (deriv q u).fst = u := by
  have e : (fstHom (ZMod q) (B q) (B q)).comp (deriv q) = AlgHom.id (ZMod q) (B q) := by
    apply AdjoinRoot.algHom_ext
    change (deriv q (T q)).fst=T q
    rw [deriv_T]
    rfl
  exact DFunLike.congr_fun e u

theorem deriv_constant (c : ZMod q) : (deriv q (algebraMap (ZMod q) (B q) c)).snd = 0 := by
  rw [AlgHom.commutes]
  rfl

variable {q} {N p : ℕ} [NeZero N]

theorem at_flat {r : O N} (h : Flat q r) (φ : O N →+* B q) : (deriv q (φ r)).snd = 0 := by
  obtain ⟨c,hc⟩ := h φ
  rw [hc,deriv_constant]

def x (z : ZMod q) := algebraMap (ZMod q) (B q) z * T q
def y (z : ZMod q) := deriv q (x z)

theorem y_fst (z : ZMod q) : (y z).fst = x z := deriv_fst ..

theorem y_snd (z : ZMod q) : (y z).snd = (y z).fst * (T q-1) := by
  rw [y_fst,y,x,map_mul,deriv_T,snd_mul,deriv_constant,deriv_fst,smul_zero,add_zero,smul_eq_mul]
  change algebraMap (ZMod q) (B q) z*(T q*(T q-1))=_
  rw [mul_assoc]

variable (hN : N=p*q) (hpq : ¬ q ∣ p) {z : ZMod q} (hz : IsPrimitiveRoot z p)

omit [NeZero N] in
include hz hN in
theorem x_pow : x z ^ N = 1 := by
  rw [hN,x,mul_pow,←map_pow,pow_mul,hz.pow_eq_one,one_pow,map_one,one_mul,
    mul_comm p q,pow_mul,T_pow,one_pow]

omit [NeZero N] in
include hN hpq hz in
private theorem poly_zero (a : G N) :
    aeval ((x z)^(a:ZMod N).val) (cyclotomic N (ZMod q)) = 0 := by
  have hcop := (ZMod.val_coe_unit_coprime a).of_dvd_right (show p∣N from ⟨q,hN⟩)
  let _ : NeZero (p:ZMod q) := ⟨fun e => hpq ((ZMod.natCast_eq_zero_iff p q).mp e)⟩
  let c := z^(a:ZMod N).val
  let u := (x z)^(a:ZMod N).val
  have r : aeval (algebraMap (ZMod q) (B q) c) (cyclotomic p (ZMod q)) = 0 := by
    have h : eval c (cyclotomic p (ZMod q)) = 0 :=
      ((hz.pow_of_coprime _ hcop).isRoot_cyclotomic
        (Nat.pos_of_ne_zero (fun e : p=0 => hpq (e.symm ▸ dvd_zero _)))).eq_zero
    rw [aeval_def,eval₂_at_apply,h,map_zero]
  have d : T q-1 ∣ u - algebraMap (ZMod q) (B q) c := by
    unfold u x c
    rw [mul_pow,map_pow,←mul_sub_one]
    exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one (T q) _) _
  have aux : T q-1 ∣ aeval u (cyclotomic p (ZMod q)) := by
    rw [←sub_zero (aeval u _),←r,←eval_map_algebraMap,←eval_map_algebraMap]
    exact d.trans (sub_dvd_eval_sub _ _ _)
  have eq : cyclotomic N (ZMod q) = cyclotomic p (ZMod q)^(q-1) := by
    rw [hN,cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod q) hpq]
  rw [eq,map_pow]
  exact zero_dvd_iff.mp ((T_nil q) ▸ pow_dvd_pow_of_dvd aux (q-1))

def reduce (a : G N) : O N →ₐ[ℤ] B q :=
  (generator_primitive N).integralPowerBasis.lift ((x z)^(a:ZMod N).val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (O N) (E N)) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ (generator N)) = 0
    rw [←show cyclotomic N ℤ = minpoly ℤ (generator N) from cyclotomic_eq_minpoly
      (generator_primitive N) (NeZero.pos _),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    have e := poly_zero hN hpq hz a
    rwa [aeval_def,eval₂_eq_eval_map,map_cyclotomic] at e)

theorem reduce_gen (a : G N) :
    reduce hN hpq hz a (gen N) = x z ^ (a:ZMod N).val := by
  change reduce hN hpq hz a (generator_primitive N).toInteger = _
  rw [←(generator_primitive N).integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

variable (q) in
def ell (i j : ℕ) : B q →ₗ[ZMod q] ZMod q :=
  ((lcoeff (ZMod q) i) - (lcoeff (ZMod q) j)).comp
    (AdjoinRoot.modByMonicHom (cyclotomic.monic q (ZMod q)))

private theorem ell_small (i j : ℕ) {k : ℕ} (hk : k<q-1) :
    ell q i j (T q^k) = (if k=i then 1 else 0) - (if k=j then 1 else 0) := by
  have deg : degree (X^k:(ZMod q)[X]) < degree (cyclotomic q (ZMod q)) := by
    rw [degree_X_pow,degree_eq_natDegree (cyclotomic_ne_zero q _),natDegree_cyclotomic,
      Nat.totient_prime (Fact.out : q.Prime)]
    exact_mod_cast hk
  rw [T,←AdjoinRoot.mk_X,←map_pow,ell,LinearMap.comp_apply,
    AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff (cyclotomic.monic q _)).mpr deg]
  simp only [LinearMap.sub_apply,lcoeff_apply,coeff_X_pow,eq_comm]

theorem ell_power {i j : ℕ} (hi : i<q-1) (hj : j<q-1) (k : ℕ) :
    ell q i j (T q^k) = (if k%q=i then 1 else 0) - (if k%q=j then 1 else 0) := by
  rw [pow_eq_pow_mod k (T_pow q)]
  by_cases h : k%q<q-1
  · exact ell_small _ _ h
  have lt := Nat.mod_lt k (Fact.out : q.Prime).pos
  rw [show k%q=q-1 by omega]
  have zero := T_root q
  simp only [cyclotomic_prime,map_sum] at zero
  have eq : Finset.range q = Finset.range (q-1+1) := by rw [Nat.sub_add_cancel
    (Fact.out : q.Prime).one_lt.le]
  rw [eq,Finset.sum_range_succ] at zero
  simp only [map_pow,aeval_X] at zero
  have e := congrArg (ell q i j) zero
  rw [map_add,map_sum,map_zero] at e
  have aux : ∑ a ∈ Finset.range (q-1), ell q i j (T q^a)=0 := by
    rw [Finset.sum_congr rfl (fun a ha => ell_small i j (Finset.mem_range.mp ha))]
    simp [Finset.sum_sub_distrib,hi,hj]
  rw [aux,zero_add] at e
  simp [e,hi.ne',hj.ne']

#print axioms reduce_gen
#print axioms ell_power
#print axioms at_flat
end
end Proofs.Beal.VariableOrbitLocalMap
