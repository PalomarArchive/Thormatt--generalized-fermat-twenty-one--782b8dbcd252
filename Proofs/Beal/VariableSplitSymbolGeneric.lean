module

public import Proofs.Beal.VariableSplitSymbolSpecialize
public import Proofs.Beal.VariableSplitSymbolParameters
public import Proofs.Beal.VariableSplitSymbolExtension
import Mathlib.Tactic

/-! # A generic five-term identity specializes to arbitrary compatible symbols

Translate both parameters by the given point in a formal disk. Over its
fraction field, the generic identity applies to the simultaneous lift of
all the roots. Each coefficientwise automorphism fixes the generic field
and respects specialization, proving the original identity pointwise.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolGeneric
open VariableSplitSymbolDisk VariableSplitSymbolSwap
open VariableSplitSymbolSpecialize VariableSplitSymbolParameters
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime] {k Ω : Type*} [Field k] [Field Ω]
  [Algebra (K k) Ω] [IsAlgClosure (K k) Ω] {ζ : k}
  {L Γ : Type*} [Field L] [CharZero L] [Group Γ] [MulSemiringAction Γ L]

/-- Vanishing for one generic tuple implies vanishing at every
compatible point over a characteristic-zero field containing k. -/
theorem specialize (d₀ : Five q Gal(Ω/K k) (algebraMap (K k) Ω (ground k ζ)))
    (dx : d₀.x^q = algebraMap (K k) Ω (coord k 0))
    (dy : d₀.y^q = algebraMap (K k) Ω (coord k 1))
    (vanish : ∀ t, d₀.χ t = 0)
    (ι : k →+* L) (fix : ∀ (g : Γ) (x : k), g • ι x = ι x)
    {ξ : L} (d : Five q Γ ξ) (hξ : ι ζ = ξ) (g : Γ) : d.χ g = 0 := by
  let u : I → L := fun i => if i = 0 then d.x^q else d.y^q
  have hu (i : I) : g • u i = u i := by
    unfold u
    split
    · exact d.X.invariant g
    · exact d.Y.invariant g
  let : Algebra (K k) (F L) := (emb ι u).toAlgebra
  have he : const L ξ = algebraMap (K k) (F L) (ground k ζ) := by
    change _ = emb ι u _
    rw [emb_ground,hξ]
  have h (z : K k) (t : Gal(F L/K k)) :
      t • algebraMap (K k) (F L) z = algebraMap (K k) (F L) z := t.commutes z
  have rx : Reads (algebraMap (K k) (F L) (coord k 0)) (d.x^q) :=
    read_coord ι u 0
  have ry : Reads (algebraMap (K k) (F L) (coord k 1)) (d.y^q) :=
    read_coord ι u 1
  obtain ⟨e,ex,ey,agree⟩ := lift_five d
    (Δ := Gal(F L/K k)) (fun t => by rw [he,h]) (h _) (h _) rx ry
  let t : Gal(F L/K k) := { act L g with commutes' := act_fixed ι u g (fix g) hu }
  have hg : Compatible L t g := fun r => act_read g r
  rw [←agree t g hg]
  exact VariableSplitSymbolExtension.extend d₀ dx dy vanish e he ex ey t

#print axioms specialize
end
end Proofs.Beal.VariableSplitSymbolGeneric
