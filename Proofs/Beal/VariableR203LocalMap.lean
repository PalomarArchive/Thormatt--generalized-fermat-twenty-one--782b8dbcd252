module

public import Proofs.Beal.VariableR203OrbitUnits
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

/-! # Reduction and a differential at 29

The truncated derivative T(T−1) d/dT respects the relation
Φ₂₉(T)=(T−1)^28 in characteristic 29. We record it by lifting to the
square-zero extension. Every constant residue has zero derivative.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203LocalMap
open VariableR203OrbitUnits Polynomial TrivSqZeroExt NumberField
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

abbrev B := AdjoinRoot (cyclotomic 29 F)
abbrev D := TrivSqZeroExt B B
def T : B := AdjoinRoot.root _

def Flat (r : O) : Prop := ∀ φ : O →+* B, ∃ c : F, φ r = algebraMap F B c

theorem cyclo : cyclotomic 29 F = (X - 1)^28 := by
  simpa only [one_mul,cyclotomic_one] using
    (cyclotomic_mul_prime_eq_pow_of_not_dvd F (by decide : ¬29 ∣ 1))

theorem T_root : aeval T (cyclotomic 29 F) = 0 := by
  rw [T,aeval_def,AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root _

theorem T_nil : (T-1)^28=0 := by
  simpa only [cyclo,map_pow,map_sub,map_one,aeval_X] using T_root

theorem T_pow : T^29=1 := by
  obtain ⟨f,h⟩ := cyclotomic.dvd_X_pow_sub_one 29 F
  have e := congrArg (aeval T) h
  simpa only [map_sub,map_one,map_pow,aeval_X,map_mul,T_root,zero_mul,sub_eq_zero] using e

def jet : D := ⟨T,T*(T-1)⟩

private theorem jet_nil : (jet-1)^28=0 := by
  apply TrivSqZeroExt.ext
  · rw [fst_pow,fst_sub,fst_one,fst_zero]
    exact T_nil
  · rw [snd_pow,fst_sub,snd_sub,fst_one,snd_one,snd_zero,sub_zero,smul_eq_mul]
    change 28 • ((T-1)^27*(T*(T-1)))=0
    rw [show (T-1)^27*(T*(T-1))=T*(T-1)^28 by ring,T_nil,mul_zero,smul_zero]

def deriv : B →ₐ[F] D :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId F D) jet (by
    change aeval jet (cyclotomic 29 F) = 0
    simp only [cyclo,map_pow,map_sub,map_one,aeval_X,jet_nil])

theorem deriv_T : deriv T = jet := AdjoinRoot.liftAlgHom_root ..

theorem deriv_fst (u : B) : (deriv u).fst = u := by
  have e : (fstHom F B B).comp deriv = AlgHom.id F B := by
    apply AdjoinRoot.algHom_ext
    change (deriv T).fst=T
    rw [deriv_T]
    rfl
  exact DFunLike.congr_fun e u

theorem deriv_constant (c : F) : (deriv (algebraMap F B c)).snd = 0 := by
  rw [deriv.commutes]
  rfl

theorem at_flat {r : O} (h : Flat r) (φ : O →+* B) : (deriv (φ r)).snd = 0 := by
  obtain ⟨c,hc⟩ := h φ
  rw [hc,deriv_constant]

private theorem seven_root : IsPrimitiveRoot (7:F) 7 := by
  refine ⟨by decide, ?_⟩
  intro n hn
  have h : (7:F)^(n%7)=1 := (pow_eq_pow_mod n (by decide : (7:F)^7=1)).symm.trans hn
  exact Nat.dvd_of_mod_eq_zero
    ((show ∀ i : Fin 7, (7:F)^i.val=1 → i.val=0 by decide) ⟨n%7,by omega⟩ h)

private theorem poly_zero {a : ℕ} (ha : a.Coprime 7) :
    aeval ((algebraMap F B 7*T)^a) (cyclotomic 203 F) = 0 := by
  let c := (7:F)^a
  let u := (algebraMap F B 7*T)^a
  have r : aeval (algebraMap F B c) (cyclotomic 7 F) = 0 := by
    have h : eval c (cyclotomic 7 F) = 0 :=
      ((seven_root.pow_of_coprime a ha).isRoot_cyclotomic (by decide)).eq_zero
    rw [aeval_def,eval₂_at_apply,h,map_zero]
  have d : T-1 ∣ u - algebraMap F B c := by
    unfold u c
    rw [mul_pow,map_pow,←mul_sub_one]
    exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one T a) _
  have aux : T-1 ∣ aeval u (cyclotomic 7 F) := by
    rw [←sub_zero (aeval u _),←r,←eval_map_algebraMap,←eval_map_algebraMap]
    exact d.trans (sub_dvd_eval_sub _ _ _)
  rw [show 203=7*29 by decide,cyclotomic_mul_prime_eq_pow_of_not_dvd F (by decide : ¬29 ∣ 7),
    map_pow]
  exact zero_dvd_iff.mp (T_nil ▸ pow_dvd_pow_of_dvd aux 28)

def reduce (a : ℕ) (ha : a.Coprime 7) : O →ₐ[ℤ] B :=
  generator_primitive.integralPowerBasis.lift ((algebraMap F B 7*T)^a) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap O E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ generator) = 0
    rw [← show cyclotomic 203 ℤ = minpoly ℤ generator from cyclotomic_eq_minpoly
      generator_primitive (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    have e := poly_zero ha
    rwa [aeval_def,eval₂_eq_eval_map,map_cyclotomic] at e)

theorem reduce_gen (a : ℕ) (ha : a.Coprime 7) :
    reduce a ha gen = (algebraMap F B 7*T)^a := by
  change reduce a ha generator_primitive.toInteger = _
  rw [← generator_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def y : D := deriv (algebraMap F B 7*T)
def f : O →+* D := deriv.toRingHom.comp (reduce 1 (by decide)).toRingHom

theorem f_gen : f gen = y := by
  change deriv (reduce 1 _ gen) = y
  rw [reduce_gen,pow_one]; rfl

theorem y_fst : y.fst = algebraMap F B 7*T := deriv_fst _

theorem y_snd : y.snd = y.fst * (T-1) := by
  rw [y_fst,y,map_mul,deriv_T,snd_mul,deriv_constant,deriv_fst,smul_zero,add_zero,smul_eq_mul]
  change algebraMap F B 7*(T*(T-1))=_
  rw [mul_assoc]

def ell (i j : Fin 28) : B →ₗ[F] F :=
  ((lcoeff F i.val) - (lcoeff F j.val)).comp
    (AdjoinRoot.modByMonicHom (cyclotomic.monic 29 F))

private theorem ell_small (i j : Fin 28) {k : ℕ} (hk : k<28) :
    ell i j (T^k) = (if k=i.val then 1 else 0) - (if k=j.val then 1 else 0) := by
  have deg : degree (X^k:F[X]) < degree (cyclotomic 29 F) := by
    rw [degree_X_pow, degree_eq_natDegree (cyclotomic_ne_zero 29 F),natDegree_cyclotomic]
    exact_mod_cast show k<Nat.totient 29 from hk.trans_le (by decide)
  rw [T,←AdjoinRoot.mk_X,←map_pow,ell,LinearMap.comp_apply,
    AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff (cyclotomic.monic 29 F)).mpr deg]
  simp only [LinearMap.sub_apply,lcoeff_apply,coeff_X_pow,eq_comm]

theorem ell_power (i j : Fin 28) (k : ℕ) :
    ell i j (T^k) = (if k%29=i.val then 1 else 0) - (if k%29=j.val then 1 else 0) := by
  rw [pow_eq_pow_mod k T_pow]
  by_cases h : k%29<28
  · exact ell_small _ _ h
  rw [show k%29=28 by omega]
  have z := T_root
  simp only [cyclotomic_prime,map_sum] at z
  rw [Finset.sum_range_succ] at z
  simp only [map_pow,aeval_X] at z
  have e := congrArg (ell i j) z
  rw [map_add,map_sum,map_zero] at e
  have aux : ∑ a ∈ Finset.range 28, ell i j (T^a)=0 := by
    rw [Finset.sum_congr rfl (fun a ha => ell_small i j (Finset.mem_range.mp ha))]
    simp [Finset.sum_sub_distrib,i.isLt,j.isLt]
  rw [aux,zero_add] at e
  simp [e,show 28≠i.val by omega,show 28≠j.val by omega]

#print axioms f_gen
#print axioms ell_power
#print axioms at_flat

end
end Proofs.Beal.VariableR203LocalMap
