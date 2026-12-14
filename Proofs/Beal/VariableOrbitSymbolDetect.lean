module

public import Proofs.Beal.VariableOrbitSymbolTower
import Mathlib.Tactic

/-! # From the cochain values to global weights and local detection

The scalar action on a Kummer class has one fewer cyclotomic twist
than the signed symbol sum. A nonzero character on any element of a
local decomposition group rules out local triviality of that class.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSymbolDetect
open VariableOrbitSymbolKummer VariableOrbitSymbolAction
open VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
noncomputable section
variable {ℓ : ℕ} [Fact ℓ.Prime]
set_option maxHeartbeats 1200000

variable {L M : Type*} [Field L] [Field M] [Algebra L M]
    {ξ : M} {d : Gal(M/L) → ZMod ℓ} {x : Lˣ}

theorem local_ne (hξ : IsPrimitiveRoot ξ ℓ) (h : Represents ξ d x)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = i (f z))
    (g : Gal(M/L)) (fix : g ξ = ξ)
    (lifts : ∀ a b, r a = i b → g a = a) (ne : d g ≠ 0) :
    powerMap ℓ f (powerClass ℓ x) ≠ 1 := by
  intro kill
  obtain ⟨y,hy⟩ := (trivial_iff ℓ (Units.map f.toMonoidHom x)).mp kill
  change f (x:L) = y^ℓ at hy
  obtain ⟨a,ha,ga⟩ := h
  have nz : a ≠ 0 := by
    intro z
    rw [z,zero_pow (NeZero.ne ℓ)] at ha
    exact x.ne_zero ((algebraMap L M).map_eq_zero_iff.mp ha)
  have ey : (r a)^ℓ = (i y)^ℓ := by rw [←map_pow,←ha,ex,hy,map_pow]
  have root : (i y / r a)^ℓ = 1 := by
    rw [div_pow,←ey,div_self (pow_ne_zero _ ((map_ne_zero_iff r r.injective).mpr nz))]
  obtain ⟨n,_,hn⟩ := (hξ.map_of_injective r.injective).eq_pow_of_pow_eq_one root
  have hold : g (ξ^n*a) = ξ^n*a := by
    apply lifts _ y
    rw [map_mul,map_pow,hn,div_mul_cancel₀ _ ((map_ne_zero_iff r r.injective).mpr nz)]
  rw [map_mul,map_pow,fix] at hold
  have hg := mul_left_cancel₀ (pow_ne_zero n (hξ.ne_zero (NeZero.ne ℓ))) hold
  apply ne
  apply VariableSplitSymbolCochain.unique hξ
  apply mul_right_cancel₀ nz
  rw [←ga,hg,ZMod.val_zero,pow_zero,one_mul]

variable [FiniteDimensional L M] [IsGalois L M] {s : L ≃+* L} {S : M ≃+* M}
    (ex : ∀ x, S (algebraMap L M x) = algebraMap L M (s x))

theorem twist {b a : ℕ} {r : ZMod ℓ} (hξ : IsPrimitiveRoot ξ ℓ) (hs : S ξ = ξ^b)
    (h : Represents ξ d x) (nz : (b:ZMod ℓ) ≠ 0) (he : (b:ZMod ℓ)*a=r)
    (wt : ∀ g, (b:ZMod ℓ)^2*d (conjugate ex g) = r*d g) :
    act ℓ s (powerClass ℓ x) = powerClass ℓ x ^ a := by
  apply eigen ex hξ hs h
  intro g
  apply mul_left_cancel₀ nz
  rw [←mul_assoc,←mul_assoc,←sq,he,wt]

theorem sign (hξ : IsPrimitiveRoot ξ ℓ) (hs : S ξ = ξ)
    (h : Represents ξ d x)
    (wt : ∀ g, d (conjugate ex g) = -d g) :
    act ℓ s (powerClass ℓ x) = (powerClass ℓ x)⁻¹ := by
  have he : act ℓ s (powerClass ℓ x) = (powerClass ℓ x)^(ℓ-1) := by
    apply eigen ex hξ (show S ξ = ξ^1 by rw [hs,pow_one]) h
    intro g
    rw [wt,Nat.cast_one,one_mul,show ((ℓ-1:ℕ):ZMod ℓ) = -1 by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)),ZMod.natCast_self,Nat.cast_one,zero_sub],neg_one_mul]
  rw [he,eq_inv_iff_mul_eq_one,←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ))]
  exact VariableKernel.classes_exponent _

#print axioms local_ne
#print axioms twist
#print axioms sign
end
end Proofs.Beal.VariableOrbitSymbolDetect
