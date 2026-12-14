module

public import Proofs.Beal.VariableSplitWittInclude
import Mathlib.Tactic

/-! # Frobenius-fixed coefficients descend to the prime residue field -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittDescend
open Polynomial VariableWitt VariableAmbient VariableSplitWittInclude
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K 29] [CharP L 29]

abbrev F := ZMod 29
variable (i : F →+* L)

omit [Finite L] in
theorem elementary (x : F) : frobenius L 29 (i x) = i x := by
  change (i x)^29 = i x
  rw [←map_pow,ZMod.pow_card]

omit [Finite L] in
theorem fixed (x : W 29 F) :
    WittVector.map (frobenius L 29) (WittVector.map i x) = WittVector.map i x := by
  ext n
  rw [WittVector.map_coeff,WittVector.map_coeff,elementary i]

omit [Finite L] in
theorem integer (x : W 29 L) (e : WittVector.map (frobenius L 29) x = x) :
    ∃ a : W 29 F, WittVector.map i a = x := by
  have w (n : ℕ) : ∃ a : F, i a = x.coeff n := by
    have he : x.coeff n ^ 29 = x.coeff n := congrArg (fun z => z.coeff n) e
    have hs := (Subfield.mem_bot_iff_pow_eq_self L 29).mpr he
    exact RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield L) ≤ i.fieldRange) hs)
  choose a ha using w
  refine ⟨WittVector.mk 29 a,?_⟩
  ext n
  exact ha n

local notation "j" => algebraMap (W 29 L) (U 29 L)
local notation "φ" => frobenius L 29

theorem clear (x : U 29 L) : ∃ n : ℕ, ∃ a : W 29 L, (29:U 29 L)^n*x=j a := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (W 29 L) x
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) (prime_q 29 L).irreducible
  refine ⟨n,↑u⁻¹*a,?_⟩
  have nz : j b≠0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb)
  rw [←e,←mul_div_assoc,div_eq_iff nz,hu,map_mul,map_mul,map_pow,map_natCast]
  calc
    _ = (j (↑u⁻¹))*(j ↑u)*((29:U 29 L)^n*j a) := by rw [←map_mul,Units.inv_mul,map_one,one_mul]
    _ = _ := by ring

omit [Finite L] in
theorem fixed_frac (x : U 29 F) : frac φ (frac i x) = frac i x := by
  have h : (frac φ).comp (frac i) = frac i := by
    apply IsFractionRing.ringHom_ext (A:=W 29 F)
    intro y
    rw [RingHom.comp_apply,frac_algebra,frac_algebra,fixed]
  exact DFunLike.congr_fun h x

theorem descend (x : U 29 L) (e : frac φ x=x) : ∃ y : U 29 F, frac i y=x := by
  obtain ⟨n,a,ha⟩ := clear x
  have h : WittVector.map φ a = a := by
    apply IsFractionRing.injective (W 29 L) (U 29 L)
    rw [←frac_algebra,←ha,map_mul,map_pow,map_ofNat,e]
  obtain ⟨b,rfl⟩ := integer i a h
  refine ⟨algebraMap _ (U 29 F) b / 29^n,?_⟩
  rw [map_div₀,frac_algebra,map_pow,map_ofNat,div_eq_iff (pow_ne_zero _ (by norm_num : (29:U 29 L)≠0)),
    ←ha,mul_comm]

#print axioms integer
#print axioms descend

end
end Proofs.Beal.VariableSplitWittDescend
