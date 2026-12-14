module
public import Proofs.Beal.VariableR203LocalMap
public import Proofs.Beal.VariableR203LocalRank
import Mathlib.Tactic

/-! # Logarithmic derivative of the relative orbit at conductor 203

On a unit, divide its coordinate in the square-zero ideal by the ordinary
reduction. Project onto the difference of coefficients zero and one.
The geometric sum formula for the inverse of 1−yᵃ has 29 terms.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203LocalLog
open VariableR203OrbitUnits VariableR203LocalMap VariableR203LocalRank
open TrivSqZeroExt NumberField
noncomputable section

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem cop (k : H) : (place k).val.Coprime 7 :=
  (exponents k).1.of_dvd_right (by decide)

def image (k : H) : O →+* D :=
  VariableR203LocalMap.deriv.toRingHom.comp (reduce (place k).val (cop k)).toRingHom

def logarithm (k : H) (u : U) : B :=
  (image k (u⁻¹:U)).fst * (image k u).snd

private theorem unit_product (k : H) (u : U) :
    (image k (u⁻¹:U)).fst * (image k u).fst = 1 := by
  rw [←fst_mul,←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,map_one,fst_one]

theorem logarithm_mul (k : H) (u v : U) :
    logarithm k (u*v) = logarithm k u + logarithm k v := by
  simp only [logarithm,mul_inv,Units.val_mul,map_mul,fst_mul,snd_mul,
    op_smul_eq_smul,smul_eq_mul]
  linear_combination
    (image k (v⁻¹:U)).fst * (image k v).snd * unit_product k u +
    (image k (u⁻¹:U)).fst * (image k u).snd * unit_product k v

def digit (k : H) : U →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (ell 0 1 (logarithm k u))
  map_one' := by simp [logarithm]
  map_mul' u v := by rw [logarithm_mul,map_add]; rfl

theorem flat (k : H) (u : U) (h : Flat (u:O)) : digit k u = 1 := by
  have z : (image k u).snd = 0 := at_flat h (reduce _ (cop k)).toRingHom
  change Multiplicative.ofAdd (ell 0 1 (logarithm k u)) = 1
  rw [logarithm,z,mul_zero,map_zero]; rfl

theorem digit_power (k : H) (u : U) : digit k (u^29)=1 := by
  apply Multiplicative.toAdd.injective
  rw [map_pow,toAdd_pow,toAdd_one,nsmul_eq_mul,
    show ((29:ℕ):F)=0 by decide,zero_mul]

def first (a : Conductor) (ha : a.val.Coprime 203) : U :=
  (first_unit (primitive.pow_of_coprime a.val ha)).unit

def basic (i : H) : U := first (place i) (exponents i).1 *
  first (-place i) (exponents i).2

private def x : B := algebraMap F B 7*T

private theorem image_power (k : H) (a : Conductor) :
    image k (gen^a.val) = y^(place k * a).val := by
  change deriv (reduce _ (cop k) _) = _
  rw [map_pow,reduce_gen,←pow_mul,ZMod.val_mul,y,←map_pow (deriv)]
  have h : (algebraMap F B 7*T)^203=1 := by
    rw [mul_pow,←map_pow,show (7:F)^203=1 by decide,map_one,one_mul,
      show 203=29*7 by decide,pow_mul,T_pow,one_pow]
  rw [pow_eq_pow_mod ((place k).val*a.val) h]

private theorem snd_power (n : ℕ) : (y^n).snd = (n:B)*x^n*(T-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [snd_pow,y_snd,y_fst,Nat.pred_succ,smul_eq_mul,nsmul_eq_mul,pow_succ]
    unfold x
    ring

private def geo (a : ℕ) : B :=
  ∑ i ∈ Finset.range 29, x^(a*(i+1))*(T-1)

private def scale (a : ℕ) : F := -(a:F)*(1-7^a)⁻¹

private theorem geo_mul (a : ℕ) :
    (1-x^a)*geo a = algebraMap F B (1-7^a) * x^a*(T-1) := by
  have eq : geo a = (∑ i ∈ Finset.range 29,(x^a)^i)*x^a*(T-1) := by
    simp only [geo,pow_mul,pow_succ,Finset.sum_mul]
  have p : (x^a)^29=algebraMap F B (7^a) := by
    rw [←pow_mul,mul_comm a,pow_mul,x,mul_pow,T_pow,mul_one,←map_pow,
      show (7:F)^29=7 by decide,map_pow]
  rw [eq,map_sub,map_one,←p]
  have h := mul_geom_sum (x^a) 29
  linear_combination -x^a*(T-1)*h

private theorem first_log (k : H) (u : U) (a : ℕ) (ha : a.Coprime 203)
    (hu : image k u = 1-y^a) : logarithm k u = scale a • geo a := by
  have h7 : 1-(7:F)^a ≠ 0 := by
    rw [pow_eq_pow_mod a (by decide : (7:F)^7=1)]
    have hh : a.Coprime 7 := ha.of_dvd_right (by decide)
    have nz : a%7 ≠ 0 := fun h => (by decide : ¬7=1)
      ((Nat.coprime_iff_gcd_eq_one.mp hh) ▸ (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)).symm)
    exact (show ∀ j : Fin 7, j.val ≠ 0 → 1-(7:F)^j.val ≠ 0 by decide) ⟨a%7,by omega⟩ nz
  have m : scale a * (1-7^a) = -(a:F) := by
    rw [scale,mul_assoc,inv_mul_cancel₀ h7,mul_one]
  have d : (image k u).snd = (image k u).fst*(scale a • geo a) := by
    rw [hu,snd_sub,snd_one,zero_sub,fst_sub,fst_one,fst_pow,y_fst,snd_power,Algebra.smul_def]
    change -((a:B)*x^a*(T-1)) = (1-x^a)*(algebraMap F B (scale a)*geo a)
    rw [mul_left_comm,geo_mul,←mul_assoc,←mul_assoc,←map_mul,m,map_neg,map_natCast]
    ring
  rw [logarithm,d,←mul_assoc,unit_product,one_mul]

private theorem combo (a : ℕ) :
    ell 0 1 (scale a • geo a) = term a := by
  rw [map_smul,smul_eq_mul,geo,map_sum,term]
  apply congrArg (scale a * ·)
  apply Finset.sum_congr rfl
  intro i _
  let k := a*(i+1)
  change ell 0 1 (x^k*(T-1)) = (7:F)^k*(diff (k+1)-diff k)
  rw [x,mul_pow,←map_pow,mul_assoc,←Algebra.smul_def,map_smul,smul_eq_mul,
    mul_sub,mul_one,←pow_succ,map_sub,ell_power,ell_power]
  rfl

private theorem digit_first (k : H) (a : Conductor) (ha : a.val.Coprime 203) :
    digit k (first a ha) = Multiplicative.ofAdd (term (place k*a).val) := by
  have cop' : (place k*a).val.Coprime 203 := by
    rw [ZMod.val_mul,ZMod.coprime_mod_iff_coprime]
    exact (exponents k).1.mul_left ha
  have h : image k (first a ha) = 1-y^(place k*a).val := by
    change image k (1-gen^a.val) = _
    rw [map_sub,map_one,image_power]
  change Multiplicative.ofAdd (ell 0 1 (logarithm k _)) = _
  rw [first_log k _ _ cop' h,combo]

theorem digit_basic (k i : H) :
    digit k (basic i) = Multiplicative.ofAdd (pair (i+k)) := by
  rw [basic,map_mul,digit_first,digit_first,mul_neg,←place_add,add_comm k]
  rfl

theorem digit_test (k i : H) :
    digit k (basic i / basic (i+42)) = Multiplicative.ofAdd (test (i+k)) := by
  rw [map_div,digit_basic,digit_basic,show i+42+k=i+k+42 by abel]
  rfl

#print axioms flat
#print axioms digit_power
#print axioms digit_test
end
end Proofs.Beal.VariableR203LocalLog
