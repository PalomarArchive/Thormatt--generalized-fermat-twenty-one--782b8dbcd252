module

public import Proofs.Beal.VariableSplitSymbolJetSymbol
import Mathlib.Tactic

/-! # The five-term relation on Laurent lifts

The five lifted expressions may be evaluated with exactly additive
choices of log jets. The resulting identity already holds over the
rationals, before reduction modulo the square of the prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetFive
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolVariation
open VariableSplitSymbolJetProject VariableSplitSymbolJetSymbol
open PowerSeries
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

variable {p h m N : ℕ} [Fact p.Prime]

private theorem entry_mul (x y : Entry p h N) :
    (x*y).v = x.v+y.v ∧ (x*y).f=x.f+y.f := ⟨rfl,rfl⟩

private theorem entry_div (x y : Entry p h N) :
    (x/y).v = x.v-y.v ∧ (x/y).f=x.f-y.f := ⟨rfl,(sub_eq_add_neg ..).symm⟩

private def form (x y : Entry p h N) := B x.v y.v x.f y.f

private theorem five_form (x y a b t : Entry p h N) :
    form x a - form y b + form (y/x) (t/x) -
    form (y*a/(x*b)) (t/(x*b)) + form (a/b) (t/b) = 0 := by
  simp only [form,(entry_div _ _).1,(entry_div _ _).2,(entry_mul _ _).1,(entry_mul _ _).2,
    B,D_add,D_sub,Int.cast_add,Int.cast_sub]
  ring

def project (p h m : ℕ) : S →+ ℚ where
  toFun a := J p h m (integral a) / 2
  map_zero' := by simp [J,integral]
  map_add' f g := by
    simp only [J,integral,coeff_mk,map_add]
    ring

theorem five (m : ℕ) (x y a b t : Entry p h N) :
    symbol m x a - symbol m y b + symbol m (y/x) (t/x) -
      symbol m (y*a/(x*b)) (t/(x*b)) + symbol m (a/b) (t/b) = 0 := by
  have e := congrArg (project p h m) (five_form x y a b t)
  rw [map_add,map_sub,map_add,map_sub,map_zero] at e
  exact e

theorem pairs {x y a b t : Entry p h N}
    (xa : x.val+a.val=1) (yb : y.val+b.val=1) (xt : x.val-y.val=t.val) :
    (y/x).val+(t/x).val=1 ∧
    (y*a/(x*b)).val+(t/(x*b)).val=1 ∧
    (a/b).val+(t/b).val=1 := by
  have hx := x.nz
  have hb := b.nz
  simp only [Entry.val_div,Entry.val_mul,←add_div,←xt]
  refine ⟨?_,?_,?_⟩
  · rw [div_eq_iff hx]; ring
  · rw [div_eq_iff (mul_ne_zero hx hb)]
    linear_combination y.val*xa - x.val*yb
  · rw [div_eq_iff hb]
    linear_combination xa-yb

#print axioms five
#print axioms pairs
end
end Proofs.Beal.VariableSplitSymbolJetFive
