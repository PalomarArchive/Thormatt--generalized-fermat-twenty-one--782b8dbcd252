module

public import Proofs.Beal.VariableSplitSymbolTower
public import Proofs.Beal.VariableSplitSymbolTransport
import Mathlib.Tactic

/-! # Reindex a signed sum of lifted Steinberg symbols

The action must transport the first two roots themselves. The third
root need not be transported. The factor on the cochain is the square
of the cyclotomic character.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolProjector
open VariableSplitSymbolCochain VariableSplitCocycle VariableSplitSymbolRestriction
open VariableSplitSymbolAction VariableSplitSymbolTower
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1000000

variable {M G : Type*} [Field M] [Group G] [MulSemiringAction G M] {ξ : M}
    {σ : M ≃+* M} {k : ℕ} (hσ : σ ξ = ξ^k)
    {g t : G} (he : ∀ x : M, g • σ x = σ (t • x))

include hσ he in
theorem term {x y z x' y' z' : M}
    (d : Data 29 G ξ x y z) (d' : Data 29 G ξ x' y' z')
    (hx : x' = σ x) (hy : y' = σ y) :
    alternating d'.c d'.m d'.n g = (k:ZMod 29)^2 * alternating d.c d.m d.n t := by
  subst x' y'
  obtain ⟨hm,hn,hc⟩ := VariableSplitSymbolTransport.transport d σ hσ d' he
  unfold alternating
  rw [hm,hn,hc]
  ring

variable {I : Type*} [Fintype I] {α β γ : I → M} {a : I → ZMod 29} {r : ZMod 29}

structure Orbit (σ : M ≃+* M) (r : ZMod 29) (α β : I → M) (a : I → ZMod 29) where
  perm : Equiv.Perm I
  left : ∀ i, α (perm i) = σ (α i)
  right : ∀ i, β (perm i) = σ (β i)
  coeff : ∀ i, r * a (perm i) = a i

include hσ he in
theorem reindex (D : ∀ i, Data 29 G ξ (α i) (β i) (γ i)) (p : Orbit σ r α β a) :
    (k:ZMod 29)^2 * sum D a t = r * sum D a g := by
  unfold sum
  conv_rhs => rw [←Equiv.sum_comp p.perm (fun i => a i * alternating (D i).c (D i).m (D i).n g)]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term hσ he (D i) (D (p.perm i)) (p.left i) (p.right i),←mul_assoc r,p.coeff]
  ring

variable {E L : Type*} [Field E] [Field L] [Algebra E L]
    [Algebra L M] [Algebra E M] [IsScalarTower E L M] {s : L ≃+* L}

include hσ in
theorem projected (ex : ∀ x, σ (algebraMap L M x) = algebraMap L M (s x))
    (D : ∀ i, Data 29 Gal(M/E) ξ (α i) (β i) (γ i)) (p : Orbit σ r α β a)
    (g : Gal(M/L)) :
    (k:ZMod 29)^2 * -sum D a (lower E L M (conjugate ex g)) =
      r * -sum D a (lower E L M g) := by
  rw [mul_neg,mul_neg]
  exact congrArg Neg.neg (reindex hσ (fun x => (apply_conjugate ex g x).symm) D p)

#print axioms term
#print axioms reindex
#print axioms projected
end
end Proofs.Beal.VariableSplitSymbolProjector
