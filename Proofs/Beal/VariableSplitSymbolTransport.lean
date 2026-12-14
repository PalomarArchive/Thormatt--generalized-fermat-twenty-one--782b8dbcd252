module

public import Proofs.Beal.VariableSplitSymbolNatural
import Mathlib.Tactic

/-! # Equivariance of the two Kummer coordinates and the cyclic cochain

An embedding of the coefficient fields intertwining one pair of group
elements transports the defining equations. If the root of unity changes
by k, the two Kummer coordinates acquire weight one and c weight two.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolTransport
open VariableSplitSymbolProduct VariableSplitSymbolCochain VariableSplitSymbolNatural
noncomputable section
set_option maxHeartbeats 650000

variable {q k : ℕ} [NeZero q] {L M : Type*} [Field L] [Field M]
  {Γ Δ : Type*} [Group Γ] [Group Δ] [MulSemiringAction Γ L] [MulSemiringAction Δ M]
  {ξ α β γ : L} {η γ' : M}

variable (d : Data q Γ ξ α β γ)
include d

/-- Transport if the target uses exactly the image of γ and the image of ξ. -/
theorem mapped (f : L →+* M) (hξ : f ξ = η)
    (e : Data q Δ η (f α) (f β) (f γ)) {g : Δ} {g' : Γ}
    (he : ∀ x : L, g • f x = f (g' • x)) :
    e.m g = d.m g' ∧ e.n g = d.n g' ∧ e.c g = d.c g' := by
  have hm : e.m g = d.m g' := by
    apply unique e.prim
    apply mul_right_cancel₀ e.a
    rw [←e.m_spec,he,d.m_spec,map_mul,map_pow,hξ]
  refine ⟨hm,?_,?_⟩
  · apply unique e.prim
    apply mul_right_cancel₀ e.b
    rw [←e.n_spec,he,d.n_spec,map_mul,map_pow,hξ]
  · apply unique e.prim
    apply mul_right_cancel₀ (normalized_ne e.prim e.pair e.b (e.m g).val)
    rw [←e.c_spec,he,←map_div₀,d.c_spec,map_mul,map_pow,map_normalized,hξ,hm]

/-- The target may have a different group, field, primitive root, and γ. -/
theorem along (f : L →+* M) (hξ : f ξ = η^k)
    (other : Data q Δ η (f α) (f β) γ') {g : Δ} {g' : Γ}
    (he : ∀ x : L, g • f x = f (g' • x)) :
    other.m g = (k:ZMod q) * d.m g' ∧ other.n g = (k:ZMod q) * d.n g' ∧
      other.c g = (k:ZMod q)^2 * d.c g' := by
  have e : Data q Δ (η^k) (f α) (f β) (f γ) := {
    prim := hξ ▸ d.prim.map_of_injective f.injective
    fix := fun t => by rw [smul_pow',other.fix]
    a := other.a
    b := other.b
    pair := other.pair
    invariant := other.invariant
    root := by rw [←map_pow,d.root,map_div₀,map_G,map_G,map_one,hξ] }
  obtain ⟨hm,hn,hc⟩ := mapped d f hξ e he
  rw [←hm,←hn,←hc]
  exact natural other e g

/-- Naturality for a field automorphism intertwining g and g'. -/
theorem transport (σ : L ≃+* L) {k : ℕ} (hσ : σ ξ = ξ^k) {γ' : L}
    (other : Data q Γ ξ (σ α) (σ β) γ') {g g' : Γ}
    (he : ∀ x : L, g • σ x = σ (g' • x)) :
    other.m g = (k:ZMod q) * d.m g' ∧ other.n g = (k:ZMod q) * d.n g' ∧
      other.c g = (k:ZMod q)^2 * d.c g' :=
  along d σ.toRingHom hσ other he

#print axioms mapped
#print axioms along
#print axioms transport
end
end Proofs.Beal.VariableSplitSymbolTransport
