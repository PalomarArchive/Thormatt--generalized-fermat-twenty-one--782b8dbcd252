module

public import Proofs.Beal.VariableR301BranchUnit
public import Proofs.Beal.VariableR301SymbolUnits
import Mathlib.Tactic

/-! # The translated seventh-root symbols and their common target

Every translated symbol and its complement are local units at every
finite place away from seven. The target has the same support bound.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitTarget
open NumberField IsDedekindDomain VariableSplitSymbolSupport
open VariableR301Admissible (z ξ hz hξ)
open VariableR301BranchUnit (D D_eq)
open VariableSplitInflation (extUnit)
open VariableOrbitSevenVirtual (Away)
open VariableR301SymbolUnits (Argument argument)
open scoped VariableR301GlobalField
local notation "Base" => VariableOrbitUnits.E 301
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

theorem z_ne {i : ℕ} (hi : ¬7 ∣ i) : z^i ≠ 1 :=
  fun h => hi ((hz.pow_eq_one_iff_dvd i).mp h)

def A (i j m : ℕ) : Base := (1-z^i*ξ)/(1+z^(i+j)*ξ^(m+1))

theorem factor43 (i m : ℕ) : (z^i*ξ^m)^43 = z^i := by
  rw [mul_pow,pow_right_comm ξ,hξ.pow_eq_one,one_pow,mul_one,pow_right_comm z,
    pow_eq_pow_of_modEq (show 43 ≡ 1 [MOD 7] by decide) hz.pow_eq_one,pow_one]

theorem minus_ne (i m : ℕ) (hi : ¬7 ∣ i) : 1-z^i*ξ^m ≠ 0 := by
  intro h
  apply z_ne hi
  rw [←factor43 i m,←sub_eq_zero.mp h,one_pow]

theorem plus_ne (i m : ℕ) (hi : ¬7 ∣ i) : 1+z^i*ξ^m ≠ 0 := by
  intro h
  have ne := minus_ne (i*2) (m*2) (mt (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp
    (not_or.mpr ⟨hi,by decide⟩))
  rw [pow_mul,pow_mul,←mul_pow] at ne
  exact ne (by rw [show 1-(z^i*ξ^m)^2 = (1-z^i*ξ^m)*(1+z^i*ξ^m) by ring,h,mul_zero])

theorem complement (i j m : ℕ) (hij : ¬7 ∣ i+j) :
    1-A i j m = z^i*ξ*(1+z^j*ξ^m)/(1+z^(i+j)*ξ^(m+1)) := by
  have h := plus_ne (i+j) (m+1) hij
  rw [A,eq_div_iff h,sub_mul,div_mul_cancel₀ _ h,pow_add,pow_succ]
  ring

theorem terms (i j m : ℕ) (hi : ¬7 ∣ i) (hj : ¬7 ∣ j) (hij : ¬7 ∣ i+j) :
    A i j m ≠ 0 ∧ A i j m ≠ 1 ∧ Argument (A i j m) := by
  refine ⟨div_ne_zero (by simpa using minus_ne i 1 hi) (plus_ne _ _ hij),?_,?_⟩
  · apply Ne.symm
    apply sub_ne_zero.mp
    rw [complement _ _ _ hij]
    have h := mul_ne_zero (pow_ne_zero i (hz.ne_zero (by decide))) (hξ.ne_zero (by decide))
    exact div_ne_zero (mul_ne_zero h (plus_ne j m hj)) (plus_ne _ _ hij)
  · have arg := argument hz.pow_eq_one hξ.pow_eq_one 0 i 1 1 j m
    convert arg using 1
    rw [A,pow_add,pow_succ]
    ring

variable (L : Type*) [Field L] [NumberField L] [Algebra Base L]

theorem H_unit (v : HeightOneSpectrum (𝓞 L)) (hp : (7:𝓞 L) ∉ v.asIdeal)
    (i : ℕ) (hi : ¬7 ∣ i) : v.valuation L (algebraMap Base L (1-z^i)) = 1 := by
  rw [map_sub,map_one]
  have p : (algebraMap Base L (z^i))^7 = 1 := by
    rw [←map_pow,pow_right_comm z,hz.pow_eq_one,one_pow,map_one]
  exact unit_diff v (by decide : (7:ℕ) ≠ 0) hp p
    ((map_ne_one_iff _ (algebraMap Base L).injective).mpr (z_ne hi))

theorem away : Away 7 43 (extUnit Base L D) := by
  intro v hp
  change (43:ℤ) ∣ WithZero.log (v.valuation L (algebraMap Base L (D:Base)))
  rw [D_eq,map_mul,map_mul,map_pow,map_pow,map_mul,map_mul,map_pow,map_pow,
    H_unit L v hp 4 (by decide),H_unit L v hp 2 (by decide),
    show 1-z = 1-z^1 by rw [pow_one],H_unit L v hp 1 (by decide)]
  simp

theorem root_unit (v : HeightOneSpectrum (𝓞 L)) (i m : ℕ) :
    v.valuation L (algebraMap Base L (z^i*ξ^m)) = 1 := by
  apply unit_pow v (by decide : (43*7:ℕ) ≠ 0)
  rw [←map_pow,pow_mul,factor43,pow_right_comm z,
    hz.pow_eq_one,one_pow,map_one,map_one]

theorem minus_unit (v : HeightOneSpectrum (𝓞 L)) (hp : (7:𝓞 L) ∉ v.asIdeal)
    (i m : ℕ) (hi : ¬7 ∣ i) : v.valuation L (algebraMap Base L (1-z^i*ξ^m)) = 1 := by
  let x := algebraMap Base L (z^i*ξ^m)
  have hx : v.valuation L x = 1 := root_unit L v i m
  have hs : v.valuation L (∑ k ∈ Finset.range 43, x^k) ≤ 1 :=
    (v.valuation L).map_sum_le fun _ _ => by rw [map_pow,hx,one_pow]
  rw [map_sub,map_one]
  change v.valuation L (1-x) = 1
  apply le_antisymm ((v.valuation L).map_sub_le (map_one _).le hx.le)
  refine le_trans ?_ (mul_le_of_le_one_right' hs)
  have e : (1-x)*(∑ k ∈ Finset.range 43, x^k) = algebraMap Base L (1-z^i) := by
    rw [←neg_sub x 1,neg_mul,mul_geom_sum,neg_sub,map_sub,map_one]
    unfold x
    rw [←map_pow,factor43]
  rw [←map_mul,e,H_unit L v hp i hi]

theorem plus_unit (v : HeightOneSpectrum (𝓞 L)) (hp : (7:𝓞 L) ∉ v.asIdeal)
    (i m : ℕ) (hi : ¬7 ∣ i) : v.valuation L (algebraMap Base L (1+z^i*ξ^m)) = 1 := by
  let x := z^i*ξ^m
  have h2 : ¬7 ∣ i*2 := mt (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp
    (not_or.mpr ⟨hi,by decide⟩)
  have e : 1-z^(i*2)*ξ^(m*2) = (1-x)*(1+x) := by
    unfold x
    rw [pow_mul,pow_mul]
    ring
  have h := minus_unit L v hp (i*2) (m*2) h2
  rw [e,map_mul,map_mul,show v.valuation L (algebraMap Base L (1-x)) = 1 from
    minus_unit L v hp i m hi,one_mul] at h
  exact h

theorem local_units (v : HeightOneSpectrum (𝓞 L)) (hp : (7:𝓞 L) ∉ v.asIdeal)
    (i j m : ℕ) (hi : ¬7 ∣ i) (hj : ¬7 ∣ j) (hij : ¬7 ∣ i+j) :
    v.valuation L (algebraMap Base L (A i j m)) = 1 ∧
    v.valuation L (algebraMap Base L (1-A i j m)) = 1 := by
  have e : v.valuation L (algebraMap Base L (z^i*ξ)) = 1 := by
    simpa using root_unit L v i 1
  have t : v.valuation L (algebraMap Base L (1-z^i*ξ)) = 1 := by
    simpa using minus_unit L v hp i 1 hi
  constructor
  · rw [A,map_div₀,map_div₀,t,plus_unit L v hp _ _ hij,div_one]
  · rw [complement _ _ _ hij,map_div₀,map_div₀,map_mul,map_mul,e,
      plus_unit L v hp j m hj,plus_unit L v hp _ _ hij,mul_one,div_one]

#print axioms terms
#print axioms away
#print axioms local_units

end
end Proofs.Beal.VariableR301UnitTarget
