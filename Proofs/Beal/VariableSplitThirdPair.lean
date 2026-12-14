module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! # Integer coefficient tables specialized at a root and a variable

Rows are in ascending powers of X. Their entries are in ascending
powers of the cyclotomic root. No reduction convention is needed to
evaluate the table in a commutative ring.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdPair
open Polynomial
noncomputable section

abbrev Rows := List (List ℤ)
variable {R S : Type*} [CommRing R] [CommRing S]

def line (w : R) (l : List ℤ) : R := l.foldr (fun (c : ℤ) a => (c:R) + w*a) 0
def poly (w : R) (s : Rows) : R[X] := s.foldr (fun l p => C (line w l) + X*p) 0
def rescale (k : R) (u : R[X]) : R[X] := u.comp (C k * X)

theorem line_map (f : R →+* S) (w : R) (l : List ℤ) :
    f (line w l) = line (f w) l := by
  induction l with
  | nil => exact map_zero f
  | cons a l ih =>
    change f ((a:R)+w*line w l) = (a:S)+f w*line (f w) l
    rw [map_add,map_intCast,map_mul,ih]

theorem poly_map (f : R →+* S) (w : R) (s : Rows) :
    (poly w s).map f = poly (f w) s := by
  induction s with
  | nil => exact Polynomial.map_zero _
  | cons a l ih =>
    change (C (line w a)+X*poly w l).map f = C (line (f w) a)+X*poly (f w) l
    rw [Polynomial.map_add,map_C,line_map,Polynomial.map_mul,map_X,ih]

theorem poly_coeff (w : R) (s : Rows) (i : ℕ) :
    (poly w s).coeff i = line w (s[i]?.getD []) := by
  induction s generalizing i with
  | nil => simp [poly,line]
  | cons a l ih =>
    change (C (line w a)+X*poly w l).coeff i = _
    cases i with
    | zero => simp
    | succ i => rw [coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul,ih];rfl

theorem degree (w : R) (s : Rows) : (poly w s).natDegree ≤ s.length - 1 := by
  by_cases e : s=[]
  · simp [e,poly]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [poly_coeff,List.getElem?_eq_none (by omega)]
  rfl

#print axioms poly_map
#print axioms poly_coeff
#print axioms degree
end
end Proofs.Beal.VariableSplitThirdPair
