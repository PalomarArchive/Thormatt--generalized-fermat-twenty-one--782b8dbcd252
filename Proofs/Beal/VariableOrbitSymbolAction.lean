module

public import Proofs.Beal.VariableOrbitSymbolKummer
public import Proofs.Beal.VariableSplitInflation
import Mathlib.Tactic

/-! # Twisting a Kummer character under a lifted automorphism

If S lifts s and raises ξ to the bth power, conjugate each relative
Galois automorphism by S inverse on the left, then multiply the
character by b. This gives the character of s applied to the class.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSymbolAction
open VariableOrbitSymbolKummer VariableCover
open VariableExclusion (powerClass)
noncomputable section
variable {ℓ : ℕ} [Fact ℓ.Prime]
set_option maxHeartbeats 1200000

open VariableLocalization
abbrev act (p : ℕ) {F : Type*} [Field F] (A : F ≃+* F) := powerMap p A.toRingHom

omit [Fact ℓ.Prime] in
theorem component {F : Type*} [Field F] (A : F ≃+* F) (x : Fˣ) :
    act ℓ A (powerClass ℓ x) = powerClass ℓ (Units.map A.toMonoidHom x) := rfl

variable {L M : Type*} [Field L] [Field M] [Algebra L M]
  {s : L ≃+* L} {S : M ≃+* M}
  (ex : ∀ x, S (algebraMap L M x) = algebraMap L M (s x))

def conjugate (ex : ∀ x, S (algebraMap L M x) = algebraMap L M (s x))
    (g : Gal(M/L)) : Gal(M/L) :=
  { (S.trans g.toRingEquiv).trans S.symm with
    commutes' := fun x => by
      change S.symm (g (S (algebraMap L M x))) = _
      rw [ex,g.commutes,←ex,S.symm_apply_apply] }

theorem apply_conjugate (g : Gal(M/L)) (x : M) :
    S (conjugate ex g x) = g (S x) := S.apply_symm_apply _

variable {ξ : M} {b : ℕ} {x y : Lˣ} {d e : Gal(M/L) → ZMod ℓ}

theorem represented (hξ : IsPrimitiveRoot ξ ℓ) (hs : S ξ = ξ^b)
    (h : Represents ξ d x) :
    Represents ξ (fun g => (b:ZMod ℓ)*d (conjugate ex g)) (Units.map s.toMonoidHom x) := by
  obtain ⟨a,ha,ga⟩ := h
  refine ⟨S a,?_,?_⟩
  · change algebraMap L M (s (x:L)) = _
    rw [←ex,ha,map_pow]
  · intro g
    rw [←apply_conjugate ex g,ga,map_mul,map_pow,hs,scale_pow hξ,pow_right_comm]

variable [FiniteDimensional L M] [IsGalois L M]

include ex in
theorem eigen (hξ : IsPrimitiveRoot ξ ℓ) (hs : S ξ = ξ^b)
    (h : Represents ξ d x) {a : ℕ}
    (he : ∀ g, (b:ZMod ℓ)*d (conjugate ex g) = (a:ZMod ℓ)*d g) :
    act ℓ s (powerClass ℓ x) = powerClass ℓ x ^ a := by
  have q := represented ex hξ hs h
  rw [show (fun g => (b:ZMod ℓ)*d (conjugate ex g)) =
    (fun g => (a:ZMod ℓ)*d g) from funext he] at q
  rw [component,←map_pow]
  exact q.eq hξ (h.pow hξ a)

include ex in
theorem diff (hξ : IsPrimitiveRoot ξ ℓ) (hs : S ξ = ξ)
    (h : Represents ξ d x) (k : Represents ξ e y)
    (he : ∀ g, d (conjugate ex g) - d g = e g) :
    act ℓ s (powerClass ℓ x) / powerClass ℓ x = powerClass ℓ y := by
  have q := represented ex hξ (show S ξ = ξ^1 by rw [hs,pow_one]) h
  have eq : (fun g => ((1:ℕ):ZMod ℓ)*d (conjugate ex g)) = (fun g => e g + d g) := by
    funext g
    rw [Nat.cast_one,one_mul,←he g,sub_add_cancel]
  rw [eq] at q
  rw [component,div_eq_iff_eq_mul,←map_mul]
  exact q.eq hξ (k.mul hξ h)

#print axioms represented
#print axioms eigen
#print axioms diff
end
end Proofs.Beal.VariableOrbitSymbolAction
