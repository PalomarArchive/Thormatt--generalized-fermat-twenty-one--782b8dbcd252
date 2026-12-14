module

public import Proofs.Beal.VariableOrbitLocalMap
import Mathlib.Tactic

/-! # The first local logarithmic coordinate of the relative units

Write zT for the reduction of a primitive root. The value for 1−(zT)^a
uses a geometric sum of length q. Only the difference between coefficients
zero and one is needed. This difference descends through Φ_q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLocalLog
open VariableOrbitUnits VariableOrbitLocalMap
open TrivSqZeroExt Polynomial NumberField
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {N p q : ℕ} [NeZero N] [Fact q.Prime] (hN : N=p*q)
  (hpq : ¬ q ∣ p) {z : ZMod q} (hz : IsPrimitiveRoot z p)

def image (a : G N) : O N →+* D q :=
  (VariableOrbitLocalMap.deriv q).toRingHom.comp (reduce hN hpq hz a).toRingHom

def logarithm (a : G N) (u : U N) : B q :=
  (image hN hpq hz a (u⁻¹:U N)).fst * (image hN hpq hz a u).snd

local notation "φ" => image hN hpq hz
local notation "lg" => logarithm hN hpq hz

private theorem unit_product (a : G N) (u : U N) :
    (φ a (u⁻¹:U N)).fst * (φ a u).fst = 1 := by
  rw [←fst_mul,←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,map_one,fst_one]

theorem logarithm_mul (a : G N) (u v : U N) : lg a (u*v) = lg a u + lg a v := by
  simp only [logarithm,mul_inv,Units.val_mul,map_mul,fst_mul,snd_mul,
    op_smul_eq_smul,smul_eq_mul]
  linear_combination
    (φ a (v⁻¹:U N)).fst * (φ a v).snd * unit_product hN hpq hz a u +
    (φ a (u⁻¹:U N)).fst * (φ a u).snd * unit_product hN hpq hz a v

def digit (a : G N) : U N →* Multiplicative (ZMod q) where
  toFun u := Multiplicative.ofAdd (ell q 0 1 (lg a u))
  map_one' := by simp [logarithm]
  map_mul' u v := by rw [logarithm_mul,map_add]; rfl

theorem flat (a : G N) (u : U N) (h : Flat q (u:O N)) : digit hN hpq hz a u = 1 := by
  have e : (φ a u).snd = 0 := at_flat h (reduce hN hpq hz a).toRingHom
  change Multiplicative.ofAdd (ell q 0 1 (lg a u)) = 1
  rw [logarithm,e,mul_zero,map_zero]; rfl

theorem digit_power (a : G N) (u : U N) : digit hN hpq hz a (u^q)=1 := by
  apply Multiplicative.toAdd.injective
  rw [map_pow,toAdd_pow,toAdd_one,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem image_power (a b : G N) :
    φ a (gen N ^ (b:ZMod N).val) = y z ^ ((a*b: G N):ZMod N).val := by
  change deriv q (reduce hN hpq hz a _) = _
  rw [map_pow,reduce_gen,←pow_mul,Units.val_mul,ZMod.val_mul,y,←map_pow (deriv q),
    ←pow_eq_pow_mod _ (x_pow hN hz)]

private theorem snd_power (z : ZMod q) (n : ℕ) :
    ((y z)^n).snd = (n:B q)*(x z)^n*(T q-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [snd_pow,y_snd,y_fst,Nat.pred_succ,smul_eq_mul,nsmul_eq_mul,pow_succ]
    ring

private def geo (z : ZMod q) (a : ℕ) : B q :=
  ∑ i ∈ Finset.range q, (x z)^(a*(i+1))*(T q-1)

private def scale (z : ZMod q) (a : ℕ) : ZMod q := -(a:ZMod q)*(1-z^a)⁻¹

private theorem geo_mul (z : ZMod q) (a : ℕ) :
    (1-x z^a)*geo z a = algebraMap (ZMod q) (B q) (1-z^a) * x z^a*(T q-1) := by
  have eq : geo z a = (∑ i ∈ Finset.range q,(x z^a)^i)*x z^a*(T q-1) := by
    simp only [geo,pow_mul,pow_succ,Finset.sum_mul]
  have h : (x z^a)^q=algebraMap (ZMod q) (B q) (z^a) := by
    rw [←pow_mul,mul_comm a,pow_mul,x,mul_pow,T_pow,mul_one,←map_pow,
      ZMod.pow_card z,map_pow]
  rw [eq,map_sub,map_one,←h]
  have h' := mul_geom_sum (x z^a) q
  linear_combination -x z^a*(T q-1)*h'

private theorem first_log (hp : 1 < p) (k : G N) (u : U N) (a : ℕ) (ha : a.Coprime N)
    (hu : φ k u = 1-y z^a) : lg k u = scale z a • geo z a := by
  have nz : 1-z^a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hd := (hz.pow_eq_one_iff_dvd a).mp h.symm
    exact hp.ne' (((ha.of_dvd_right (show p∣N from ⟨q,hN⟩)).gcd_eq_one.symm.trans
      (Nat.gcd_eq_right hd)).symm)
  have m : scale z a * (1-z^a) = -(a:ZMod q) := by
    rw [scale,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  have d : (φ k u).snd = (φ k u).fst*(scale z a • geo z a) := by
    rw [hu,snd_sub,snd_one,zero_sub,fst_sub,fst_one,fst_pow,y_fst,snd_power,Algebra.smul_def]
    change -((a:B q)*x z^a*(T q-1)) = (1-x z^a)*(algebraMap (ZMod q) (B q) (scale z a)*geo z a)
    rw [mul_left_comm,geo_mul,←mul_assoc,←mul_assoc,←map_mul,m,map_neg,map_natCast]
    ring
  rw [logarithm,d,←mul_assoc,unit_product,one_mul]

def diff (q k : ℕ) : ZMod q :=
  (if k%q=0 then 1 else 0) - (if k%q=1 then 1 else 0)

def term (z : ZMod q) (a : ℕ) : ZMod q :=
  -(a:ZMod q)*(1-z^a)⁻¹ *
    ∑ i ∈ Finset.range q, z^(a*(i+1)) * (diff q (a*(i+1)+1) - diff q (a*(i+1)))

private theorem combo (hq : 2 < q) (z : ZMod q) (a : ℕ) :
    ell q 0 1 (scale z a • geo z a) = term z a := by
  rw [map_smul,smul_eq_mul,geo,map_sum,term]
  apply congrArg (scale z a * ·)
  apply Finset.sum_congr rfl
  intro i _
  let k := a*(i+1)
  change ell q 0 1 (x z^k*(T q-1)) = z^k*(diff q (k+1)-diff q k)
  rw [x,mul_pow,←map_pow,mul_assoc,←Algebra.smul_def,map_smul,smul_eq_mul,
    mul_sub,mul_one,←pow_succ,map_sub,ell_power (by omega) (by omega),
    ell_power (by omega) (by omega)]
  rfl

variable (h₀ : Valid N (1-X))

theorem digit_first (hp : 1 < p) (hq : 2 < q) (a b : G N) :
    digit hN hpq hz a (factor h₀ b) =
      Multiplicative.ofAdd (term z ((a*b:G N):ZMod N).val) := by
  have h : φ a (factor h₀ b) = 1-y z^((a*b:G N):ZMod N).val := by
    rw [factor_val,map_sub,aeval_X,map_one,map_sub,map_one,image_power]
  change Multiplicative.ofAdd (ell q 0 1 (lg a _)) = _
  rw [first_log hN hpq hz hp _ _ _ (ZMod.val_coe_unit_coprime (a*b)) h,combo hq]

def pair (z : ZMod q) (a : ZMod N) : ZMod q :=
  term z a.val + term z (-a).val

theorem digit_pair (hp : 1 < p) (hq : 2 < q) (a b : G N) :
    digit hN hpq hz a (realFactor h₀ b) =
      Multiplicative.ofAdd (pair z ((a*b:G N):ZMod N)) := by
  rw [realFactor,map_mul,digit_first hN hpq hz h₀ hp hq,digit_first hN hpq hz h₀ hp hq,
    mul_neg,Units.val_neg]
  rfl

#print axioms digit_power
#print axioms digit_pair
end
end Proofs.Beal.VariableOrbitLocalLog
