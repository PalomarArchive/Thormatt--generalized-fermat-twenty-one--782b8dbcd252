module

public import Proofs.Beal.VariableSplitSymbolSymmetry
public import Proofs.Beal.VariableSplitSymbolFiveKummer
public import Proofs.Beal.VariableSplitSymbolFiveInversion
public import Proofs.Beal.VariableSplitSymbolGeneric
public import Proofs.Beal.VariableSplitSymbolTuple
public import Proofs.Beal.VariableSplitSymbolFactor
import Mathlib.Tactic

/-! # Universal five-term vanishing by inversion, exchange and specialization

The only required support statement concerns a Kummer representative
over the field in two independent variables. Its nonconstant part must
be fixed by coefficient conjugation, modulo q-th powers. Exchange then
kills the residual constant and the formal disk gives all specializations.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolUniversal
open VariableSplitSymbolSwap VariableSplitSymbolParameters VariableSplitSymbolSymmetry
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime] [NeZero (2 : ZMod q)]
    {L Γ : Type*} [Field L] [CharZero L] [Group Γ] [MulSemiringAction Γ L] {ξ : L}

def Support (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra (K k) Ω]
    [IsAlgClosure (K k) Ω] {ζ : k} {H : K k}
    (d : Five q Gal(Ω/K k) (algebraMap (K k) Ω (ground k ζ))),
    d.x^q = algebraMap (K k) Ω (coord k 0) →
    d.y^q = algebraMap (K k) Ω (coord k 1) →
    ∀ {z : Ω}, z ≠ 0 → z^q = algebraMap (K k) Ω H →
    (∀ g : Gal(Ω/K k), g z = (algebraMap (K k) Ω (ground k ζ))^(d.χ g).val * z) →
    ∀ i : K k ≃+* K k, i (coord k 0) = coord k 0 → i (coord k 1) = coord k 1 →
    ∃ (h : k) (P w : K k), H = ground k h * P * w^q ∧ i P = P

theorem vanish_of_support (supp : Support q) (odd : Odd q) (d : Five q Γ ξ) (g : Γ) :
    d.χ g = 0 := by
  obtain ⟨k,fk,ck,ζ,σ,ι,prim,inv,root,fix⟩ :=
    coefficient (NeZero.pos q) d.X.prim d.X.fix
  let Ω := AlgebraicClosure (K k)
  obtain ⟨d₀,dx,dy⟩ := VariableSplitSymbolTuple.generic Ω prim
  refine VariableSplitSymbolGeneric.specialize d₀ dx dy ?_ ι fix d root g
  have pg := prim.map_of_injective (ground k).injective
  obtain ⟨H,z,nz,hz,rep⟩ := VariableSplitSymbolFiveKummer.realize pg d₀
  obtain ⟨h,P,w,fac,ip⟩ := supp d₀ dx dy nz hz rep (twist σ) (twist_coord σ 0) (twist_coord σ 1)
  have hi : twist σ (ground k ζ) = (ground k ζ)⁻¹ := by rw [twist_ground,inv,map_inv₀]
  exact VariableSplitSymbolFiveInversion.supported_mod d₀ dx dy (twist σ) hi
    (twist_coord σ 0) (twist_coord σ 1) nz hz rep odd (exchange k) (exchange_ground ζ)
    (by rw [exchange_coord,Equiv.swap_apply_left])
    (by rw [exchange_coord,Equiv.swap_apply_right]) fac ip (exchange_ground h)
    (by rw [twist_ground,exchange_ground])

/-- The compatible five-term character vanishes for every odd prime
and every action in characteristic zero. -/
theorem vanish (odd : Odd q) (d : Five q Γ ξ) (g : Γ) : d.χ g = 0 := by
  refine vanish_of_support ?_ odd d g
  intro k Ω _ _ _ _ _ ζ H t dx dy z nz hz rep i ix iy
  exact VariableSplitSymbolFactor.factor t dx dy nz hz rep i ix iy

#print axioms vanish_of_support
#print axioms vanish
end
end Proofs.Beal.VariableSplitSymbolUniversal
