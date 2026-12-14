module

public import Proofs.Beal.VariableSplitSymbolReciprocal
public import Proofs.Beal.VariableSplitSymbolTransport
import Mathlib.Tactic

/-! # The generic five-term constant vanishes by swapping the two variables

The swap exchanges the first two terms and inverts each of the last
three, with exactly the required choice of complementary roots. This
negates the signed cochain. If it is represented by a Kummer element
fixed by the swap, it is also unchanged, hence zero for odd q.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolSwap
open VariableSplitSymbolCochain VariableSplitSymbolReciprocal
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 800000

/-- Compatible roots of X, Y, 1−X, 1−Y and X−Y, respectively.
The last three pairs use ratios of these same roots. -/
structure Five (q : ℕ) (Γ : Type*) [Group Γ] {L : Type*} [Field L]
    [MulSemiringAction Γ L] (ξ : L) where
  x : L
  y : L
  a : L
  b : L
  t : L
  γX : L
  γY : L
  γR : L
  γS : L
  γZ : L
  X : Data q Γ ξ x a γX
  Y : Data q Γ ξ y b γY
  R : Data q Γ ξ (y/x) (t/x) γR
  S : Data q Γ ξ ((y*a)/(x*b)) (t/(x*b)) γS
  Z : Data q Γ ξ (a/b) (t/b) γZ

variable {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {ξ : L}

abbrev C {α β γ : L} (d : Data q Γ ξ α β γ) := alternating d.c d.m d.n

def Five.χ (d : Five q Γ ξ) (g : Γ) : ZMod q :=
  C d.X g - C d.Y g + C d.R g - C d.S g + C d.Z g

/-- An extension of the exchange of X and Y, fixing the generator. -/
structure Swap (d : Five q Γ ξ) (σ : L ≃+* L) : Prop where
  root : σ ξ = ξ
  x : σ d.x = d.y
  y : σ d.y = d.x
  a : σ d.a = d.b
  b : σ d.b = d.a
  t : σ d.t = -d.t

variable {σ : L ≃+* L} {g g' : Γ}

private theorem translated {u v w u' v' w' : L} (d : Data q Γ ξ u v w)
    (other : Data q Γ ξ u' v' w') (hξ : σ ξ = ξ)
    (hu : σ u = u') (hv : σ v = v') (he : ∀ z : L, g • σ z = σ (g' • z)) :
    C d g' = C other g := by
  subst u' v'
  obtain ⟨m,n,c⟩ := VariableSplitSymbolTransport.transport d σ (k:=1)
    (by rw [hξ,pow_one]) other he
  simp only [C,alternating,m,n,c,Nat.cast_one,one_pow,one_mul]

variable [NeZero (2 : ZMod q)]

private theorem invert_quotient {u v t γ : L}
    (d : Data q Γ ξ (u/v) (t/v) γ) (odd : Odd q) (hξ : σ ξ = ξ)
    (hu : σ u = v) (hv : σ v = u) (ht : σ t = -t) (nz : v ≠ 0)
    (he : ∀ z : L, g • σ z = σ (g' • z)) :
    C d g' = -C d g := by
  obtain ⟨r,hr⟩ := odd
  have e := reciprocal_data d (VariableSplitSymbolInversion.inverted d) hr
  have ha : σ (u/v) = (u/v)⁻¹ := by rw [map_div₀,hu,hv,inv_div]
  have hb : σ (t/v) = -(t/v)/(u/v) := by
    rw [map_div₀,ht,hv,neg_div,neg_div,div_div_div_cancel_right₀ nz]
  exact (translated d e hξ ha hb he).trans (reciprocal d e ⟨r,hr⟩ g)

namespace Swap

variable {d : Five q Γ ξ} (s : Swap d σ)
include s

theorem sign (odd : Odd q) (he : ∀ z : L, g • σ z = σ (g' • z)) :
    d.χ g' = -d.χ g := by
  have hr := invert_quotient d.R odd s.root s.y s.x s.t d.X.a he
  have hs := invert_quotient d.S odd s.root (by rw [map_mul,s.y,s.a])
    (by rw [map_mul,s.x,s.b]) s.t (mul_ne_zero d.X.a d.Y.b) he
  have hz := invert_quotient d.Z odd s.root s.a s.b s.t d.Y.b he
  rw [Five.χ,Five.χ,translated d.X d.Y s.root s.x s.a he,translated d.Y d.X s.root s.y s.b he,
    hr,hs,hz]
  abel

/-- It suffices that σ fixes the Kummer representative r^q.
Its chosen q-th root r need not be fixed. -/
theorem constant (odd : Odd q)
    (pull : ∀ g : Γ, ∃ g' : Γ, ∀ z : L, g • σ z = σ (g' • z))
    {r : L} (nr : r ≠ 0) (fixed : σ (r^q) = r^q)
    (rep : ∀ g : Γ, g • r = ξ^(d.χ g).val * r) (g : Γ) :
    d.χ g = 0 := by
  obtain ⟨g',he⟩ := pull g
  have h : (σ r/r)^q = 1 := by rw [div_pow,←map_pow,fixed,div_self (pow_ne_zero q nr)]
  obtain ⟨i,_,hi⟩ := d.X.prim.eq_pow_of_pow_eq_one h
  have eq := (div_eq_iff nr).mp hi.symm
  have action := he r
  rw [eq,smul_mul',smul_pow',d.X.fix,rep,rep,map_mul,map_pow,s.root,eq,mul_left_comm] at action
  have same : d.χ g = d.χ g' := unique d.X.prim
    (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i (d.X.prim.ne_zero (NeZero.ne q))) nr) action)
  rw [s.sign odd he] at same
  apply mul_left_cancel₀ (NeZero.ne (2 : ZMod q))
  rw [mul_zero,two_mul,←eq_neg_iff_add_eq_zero]
  exact same

end Swap

#print axioms Swap.sign
#print axioms Swap.constant
end
end Proofs.Beal.VariableSplitSymbolSwap
