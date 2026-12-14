module

public import Proofs.Beal.VariableSplitSymbolJetFive
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! # Reduction of rational jets and five projected symbols modulo p² -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetResidue
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetSymbol
noncomputable section
set_option maxHeartbeats 900000

variable {p h m N : ℕ} [Fact p.Prime] {x y : ℚ}

def integral (hx : At p 0 x) : ℤ_[p] :=
  ⟨x,by
    change ‖(x:ℚ_[p])‖ ≤ 1
    rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_ratCast]
    by_cases e : x = 0
    · simp [e]
    exact hx e⟩

def red (hx : At p 0 x) : ZMod (p^2) := PadicInt.toZModPow 2 (integral hx)

theorem red_sub (hx : At p 0 x) (hy : At p 0 y) :
    red (hx.sub hy) = red hx - red hy := by
  unfold red
  rw [←map_sub]
  apply congrArg
  apply Subtype.ext
  change ((x-y:ℚ):ℚ_[p]) = (x:ℚ_[p]) - (y:ℚ_[p])
  exact Rat.cast_sub _ _

theorem red_add (hx : At p 0 x) (hy : At p 0 y) :
    red (hx.add hy) = red hx + red hy := by
  unfold red
  rw [←map_add]
  apply congrArg
  apply Subtype.ext
  change ((x+y:ℚ):ℚ_[p]) = (x:ℚ_[p]) + (y:ℚ_[p])
  exact Rat.cast_add _ _

theorem red_mul (hx : At p 0 x) (hy : At p 0 y) :
    red (hx.mul hy) = red hx * red hy := by
  unfold red
  rw [←map_mul]
  apply congrArg
  apply Subtype.ext
  change ((x*y:ℚ):ℚ_[p]) = (x:ℚ_[p]) * (y:ℚ_[p])
  exact Rat.cast_mul _ _

theorem red_int (n : ℤ) : red (At.int (p:=p) n) = n := by
  unfold red
  rw [←map_intCast (PadicInt.toZModPow 2 : ℤ_[p] →+* _)]
  apply congrArg
  apply Subtype.ext
  change ((n:ℚ):ℚ_[p]) = ((n:ℤ_[p]):ℚ_[p])
  rw [Rat.cast_intCast,PadicInt.coe_intCast]

theorem red_zero (hx : At p 0 x) : red hx = 0 ↔ At p 2 x := by
  by_cases nx : x = 0
  · subst x
    have e : integral hx = 0 := Subtype.ext (Rat.cast_zero)
    simp [red,e,At]
  have n : integral hx ≠ 0 := by
    intro e
    have h : (x:ℚ_[p]) = 0 := congrArg Subtype.val e
    exact nx (Rat.cast_eq_zero.mp h)
  have v : padicValRat p x = (integral hx).valuation := by
    rw [←PadicInt.valuation_coe]
    exact (Padic.valuation_ratCast _).symm
  rw [red,←RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation _ n,
    At,v]
  constructor
  · intro h _; omega
  · intro h; specialize h nx; omega

theorem red_eq (hx : At p 0 x) (hy : At p 0 y) :
    red hx = red hy ↔ At p 2 (x-y) := by
  rw [←sub_eq_zero,←red_sub,red_zero]

def eval (j : Window p h m N) (x y : Entry p h N) : ZMod (p^2) :=
  red (integral_symbol j x y)

theorem same (j : Window p h m N) {x y x' y' : Entry p h N}
    (a : x.val+y.val=1) (b : x'.val+y'.val=1) (ex : x.Same x') (ey : y.Same y') :
    eval j x' y' = eval j x y :=
  (red_eq _ _).mpr (VariableSplitSymbolJetSymbol.same j a b ex ey)

theorem five (j : Window p h m N) (x y a b t : Entry p h N) :
    eval j x a - eval j y b + eval j (y/x) (t/x) -
      eval j (y*a/(x*b)) (t/(x*b)) + eval j (a/b) (t/b) = 0 := by
  unfold eval
  rw [←red_sub,←red_add,←red_sub,←red_add,red_zero,VariableSplitSymbolJetFive.five]
  exact At.zero

#print axioms red_zero
#print axioms same
#print axioms five
end
end Proofs.Beal.VariableSplitSymbolJetResidue
