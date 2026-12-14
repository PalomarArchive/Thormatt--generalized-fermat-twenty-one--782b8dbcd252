module

public import Proofs.Beal.VariableSplitGoodPrime
public import Proofs.Beal.VariableSplitUnitBranches
import Mathlib.Tactic

/-! # Virtuality outside 7 of the second signed class

For the two infinity models it is essential to keep the entire factor
2β. On the ramified model its dyadic valuation comes from 2^29, so
the same argument applies at dyadic primes.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGoodAway
open NumberField IsDedekindDomain VariableCover VariableSplitVirtualBase
  VariableSplitUnitBranches VariableR203OrbitUnits VariableR203Kernel VariableCusp
  VariableSplitInflation VariableSplitUnitTarget VariableSplitUnitAction
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 425000
set_option maxRecDepth 7000

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [NumberField L] {b d : L}
  [IsDedekindDomain (Cover 29 d)] (hb : b^2=d) (ne : b ≠ 0)

def Good (b : L) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 L), (7:𝓞 L) ∉ v.asIdeal →
    ∃ γ, v.valuation L (2*b) = γ^29

omit [IsDedekindDomain (Cover 29 d)] in
include ne in
theorem good_of_away {u : Lˣ} (he : (u:L) = ((2*b)⁻¹)^2) (hu : Away u) : Good b := by
  intro v hv
  have h := hu v hv
  rw [he,map_pow,map_inv₀,WithZero.log_pow,WithZero.log_inv,nsmul_eq_mul] at h
  obtain ⟨m,hm⟩ : (29:ℤ) ∣ WithZero.log (v.valuation L (2*b)) := by omega
  refine ⟨WithZero.exp m,?_⟩
  have h0 := (v.valuation L).ne_zero_iff.mpr (mul_ne_zero (two_ne_zero (α:=L)) ne)
  rw [←WithZero.exp_log h0,hm,←WithZero.exp_nsmul,nsmul_eq_mul]
  norm_num

theorem away (good : Good b) (P : ClassGroup (Cover 29 d)) {x : Lˣ}
    (eq : powerClass 29 x = VariableSplitSigned.signedCharacter 29 hb ne P) : Away x := by
  obtain ⟨w,e,s⟩ := VariableSplitGoodPrime.representative hb ne P
  exact Away.of_powerClass (fun v hv => s v (good v hv)) (eq.trans e)

theorem of_generator {u : Lˣ} (he : (u:L) = ((2*b)⁻¹)^2) (hu : Away u)
    (P : ClassGroup (Cover 29 d)) {x : Lˣ}
    (eq : powerClass 29 x = VariableSplitSigned.signedCharacter 29 hb ne P) : Away x :=
  away hb ne (good_of_away ne he hu) P eq

section Branches
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
local notation "i" => algebraMap E L

theorem good (br : Branch) : Good (i (β br)) := by
  intro v hv
  have h7 := (v.valuation_eq_one_iff_notMem (K:=L)).mpr hv
  simp only [map_ofNat] at h7
  have h1' : v.valuation L (i (1-z)) = 1 := by
    simpa only [pow_one] using H_unit L v hv 1 (by decide)
  have h2' : v.valuation L (i (1+z)) = 1 := by
    have e : 1+z=(1-z^2)/(1-z) := by
      rw [eq_div_iff minus_ne]
      ring
    rw [e,map_div₀,map_div₀,H_unit L v hv 2 (by decide),h1',div_one]
  have hd : v.valuation L (i disc) = 1 := by
    have a := congrArg (fun x => v.valuation L (i x)) disc_eq
    have hz' : v.valuation L (i z)=1 := by
      simpa only [pow_one,pow_zero,mul_one] using root_unit L v 1 0
    rw [map_pow,map_pow,h1',one_pow,map_mul,map_mul,map_neg,Valuation.map_neg,hz',one_mul] at a
    exact a.symm
  rw [β,←map_ofNat (algebraMap E L) 2,←map_mul (algebraMap E L),←mul_assoc,map_mul (algebraMap E L),map_mul (v.valuation L),
    map_div₀,map_div₀,h2',h1',div_one,mul_one]
  cases br with
  | axis =>
    refine ⟨1,?_⟩
    rw [Branch.scale,mul_div_cancel₀ _ (by norm_num : (2:E) ≠ 0),map_pow,map_pow,hd,
      one_pow,one_pow]
  | unramified =>
    refine ⟨1,?_⟩
    rw [Branch.scale,mul_div_cancel₀ _ (by norm_num : (2:E) ≠ 0),map_pow,map_pow,map_natCast]
    norm_num [h7]
  | ramified =>
    refine ⟨v.valuation L 2,?_⟩
    rw [Branch.scale,←mul_assoc,←pow_succ',map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
      map_ofNat,map_natCast]
    norm_num [h7]

theorem generator_away (br : Branch) : Away (extUnit E L (η br)) := by
  intro v hv
  obtain ⟨γ,hγ⟩ := good L br v hv
  change (29:ℤ) ∣ WithZero.log (v.valuation L (i (((2 * β br)⁻¹)^2)))
  rw [map_pow,map_inv₀,map_mul,map_ofNat,map_pow,map_inv₀,hγ,
    WithZero.log_pow,WithZero.log_inv,WithZero.log_pow]
  simp only [nsmul_eq_mul]
  omega

end Branches
#print axioms of_generator
#print axioms generator_away
end
end Proofs.Beal.VariableSplitGoodAway
