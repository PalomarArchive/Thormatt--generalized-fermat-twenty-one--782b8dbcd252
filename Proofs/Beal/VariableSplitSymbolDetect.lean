module

public import Proofs.Beal.VariableSplitSymbolTower
import Mathlib.Tactic

/-! # From the cochain values to global weights and local detection

The scalar action on a Kummer class has one fewer cyclotomic twist
than the signed symbol sum. A nonzero character on any element of a
local decomposition group rules out local triviality of that class.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolDetect
open VariableSplitSymbolKummer VariableSplitSymbolAction VariableSplitInflation
open VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1200000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {L M : Type*} [Field L] [Field M] [Algebra L M]
    {ξ : M} {d : Gal(M/L) → ZMod 29} {x : Lˣ}

theorem local_ne (hξ : IsPrimitiveRoot ξ 29) (h : Represents ξ d x)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = i (f z))
    (g : Gal(M/L)) (fix : g ξ = ξ)
    (lifts : ∀ a b, r a = i b → g a = a) (ne : d g ≠ 0) :
    powerMap 29 f (powerClass 29 x) ≠ 1 := by
  intro kill
  obtain ⟨y,hy⟩ := (trivial_iff 29 (Units.map f.toMonoidHom x)).mp kill
  change f (x:L) = y^29 at hy
  obtain ⟨a,ha,ga⟩ := h
  have nz : a ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 29 ≠ 0)] at ha
    exact x.ne_zero ((algebraMap L M).map_eq_zero_iff.mp ha)
  have ey : (r a)^29 = (i y)^29 := by rw [←map_pow,←ha,ex,hy,map_pow]
  have root : (i y / r a)^29 = 1 := by
    rw [div_pow,←ey,div_self (pow_ne_zero _ ((map_ne_zero_iff r r.injective).mpr nz))]
  obtain ⟨n,_,hn⟩ := (hξ.map_of_injective r.injective).eq_pow_of_pow_eq_one root
  have hold : g (ξ^n*a) = ξ^n*a := by
    apply lifts _ y
    rw [map_mul,map_pow,hn,div_mul_cancel₀ _ ((map_ne_zero_iff r r.injective).mpr nz)]
  rw [map_mul,map_pow,fix] at hold
  have hg := mul_left_cancel₀ (pow_ne_zero n (hξ.ne_zero (by decide))) hold
  apply ne
  apply VariableSplitSymbolCochain.unique hξ
  apply mul_right_cancel₀ nz
  rw [←ga,hg,ZMod.val_zero,pow_zero,one_mul]

variable [FiniteDimensional L M] [IsGalois L M] {s : L ≃+* L} {S : M ≃+* M}
    (ex : ∀ x, S (algebraMap L M x) = algebraMap L M (s x))

theorem twist (hξ : IsPrimitiveRoot ξ 29) (hs : S ξ = ξ^2)
    (h : Represents ξ d x)
    (wt : ∀ g, 2^2*d (conjugate ex g) = 2^19*d g) :
    act s (powerClass 29 x) = powerClass 29 x ^ 13 := by
  apply eigen ex hξ hs h
  intro g
  apply mul_left_cancel₀ (by decide : (2 : ZMod 29) ≠ 0)
  rw [←mul_assoc,←mul_assoc,show (2:ZMod 29)*(↑(2:ℕ))=2^2 by decide,
    show (2:ZMod 29)*(↑(13:ℕ))=2^19 by decide,wt]

theorem sign (hξ : IsPrimitiveRoot ξ 29) (hs : S ξ = ξ)
    (h : Represents ξ d x)
    (wt : ∀ g, d (conjugate ex g) = -d g) :
    act s (powerClass 29 x) = (powerClass 29 x)⁻¹ := by
  have he : act s (powerClass 29 x) = (powerClass 29 x)^28 := by
    apply eigen ex hξ (show S ξ = ξ^1 by rw [hs,pow_one]) h
    intro g
    rw [wt,Nat.cast_one,one_mul,show ((28:ℕ):ZMod 29) = -1 by decide,neg_one_mul]
  rw [he,eq_inv_iff_mul_eq_one,←pow_succ]
  exact VariableKernel.classes_exponent _

#print axioms local_ne
#print axioms twist
#print axioms sign
end
end Proofs.Beal.VariableSplitSymbolDetect
