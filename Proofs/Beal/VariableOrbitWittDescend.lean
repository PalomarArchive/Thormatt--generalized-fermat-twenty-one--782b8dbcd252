module

public import Proofs.Beal.VariableOrbitWittInclude
import Mathlib.Tactic

/-! # Frobenius-fixed coefficients descend to the prime residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWittDescend
open Polynomial VariableWitt VariableAmbient VariableOrbitWittInclude
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable (q : ℕ) [Fact q.Prime]
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K q] [CharP L q]

local notation "F" => ZMod q
variable (i : ZMod q →+* L)

omit [Finite L] in
theorem elementary (x : F) : frobenius L q (i x) = i x := by
  change (i x)^q = i x
  rw [←map_pow,ZMod.pow_card]

omit [Finite L] in
theorem fixed (x : W q F) :
    WittVector.map (frobenius L q) (WittVector.map i x) = WittVector.map i x := by
  ext n
  rw [WittVector.map_coeff,WittVector.map_coeff,elementary q i]

omit [Finite L] in
theorem integer (x : W q L) (e : WittVector.map (frobenius L q) x = x) :
    ∃ a : W q F, WittVector.map i a = x := by
  have w (n : ℕ) : ∃ a : F, i a = x.coeff n := by
    have he : x.coeff n ^ q = x.coeff n := congrArg (fun z => z.coeff n) e
    have hs := (Subfield.mem_bot_iff_pow_eq_self L q).mpr he
    exact RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield L) ≤ i.fieldRange) hs)
  choose a ha using w
  refine ⟨WittVector.mk q a,?_⟩
  ext n
  exact ha n

local notation "j" => algebraMap (W q L) (U q L)
local notation "φ" => frobenius L q

theorem clear (x : U q L) : ∃ n : ℕ, ∃ a : W q L, (q:U q L)^n*x=j a := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (W q L) x
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) (prime_q q L).irreducible
  refine ⟨n,↑u⁻¹*a,?_⟩
  have nz : j b≠0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb)
  rw [←e,←mul_div_assoc,div_eq_iff nz,hu,map_mul,map_mul,map_pow,map_natCast]
  calc
    _ = (j (↑u⁻¹))*(j ↑u)*((q:U q L)^n*j a) := by rw [←map_mul,Units.inv_mul,map_one,one_mul]
    _ = _ := by ring

omit [Finite L] in
theorem fixed_frac (x : U q F) : frac q φ (frac q i x) = frac q i x := by
  have h : (frac q φ).comp (frac q i) = frac q i := by
    apply IsFractionRing.ringHom_ext (A:=W q F)
    intro y
    rw [RingHom.comp_apply,frac_algebra,frac_algebra,fixed]
  exact DFunLike.congr_fun h x

theorem descend (x : U q L) (e : frac q φ x=x) : ∃ y : U q F, frac q i y=x := by
  obtain ⟨n,a,ha⟩ := clear q x
  have h : WittVector.map φ a = a := by
    apply IsFractionRing.injective (W q L) (U q L)
    rw [←frac_algebra,←ha,map_mul,map_pow,map_natCast,e]
  obtain ⟨b,rfl⟩ := integer q i a h
  refine ⟨algebraMap _ (U q F) b / (q:U q F)^n,?_⟩
  rw [map_div₀,frac_algebra,map_pow,map_natCast,div_eq_iff (pow_ne_zero _ (by exact_mod_cast (NeZero.ne q) : (q:U q L)≠0)),
    ←ha,mul_comm]

#print axioms integer
#print axioms descend

end
end Proofs.Beal.VariableOrbitWittDescend
