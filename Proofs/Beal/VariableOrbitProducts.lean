module

public import Proofs.Beal.VariableOrbitPack
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Exact products of character sums on a rectangular index set

A row is a sum of signed monomials. Rows are multiplied in the group ring of
the cyclic group of root exponents, independently of the structure of the
character group. A list of factors (1-X^d) can kill lower-order evaluations
before the packed check. Each is then cancelled at a primitive root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProducts
open VariableOrbitPack Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

abbrev Row := List (ℤ × ℕ)

def value {M : Type*} [CommRing M] (x : M) (r : Row) : M :=
  (r.map fun t => (t.1:M)*x^t.2).sum

def mass (r : Row) : ℕ := (r.map fun t => t.1.natAbs).sum

def code (B n : ℕ) : List Row → ℤ
  | [] => 1
  | r :: l => (value (B:ℤ) r * code B n l) % modulus B n

def weight (l : List Row) : ℕ := (l.map mass).prod

def mask (d : List ℕ) : List Row := d.map fun j => [(1,0),(-1,j)]

variable {M : Type*} [CommRing M] (B n : ℕ) (x : M)

theorem row (r : Row) : Bound B n x (value x r) (value (B:ℤ) r) (mass r) := by
  induction r with
  | nil => exact Bound.zero
  | cons t r h =>
    simpa only [value,mass,List.map_cons,List.sum_cons,Int.cast_id]
      using (Bound.atom t.1 t.2).add h

theorem rows (l : List Row) :
    Bound B n x (l.map (value x)).prod (code B n l) (weight l) := by
  induction l with
  | nil => exact Bound.one
  | cons t l h =>
    simpa only [code,weight,List.map_cons,List.prod_cons]
      using ((row B n x t).mul h).reduce

def Check (B n : ℕ) (d : List ℕ) (l : List Row) (u : ℤ) : Prop :=
  (code B n l + (-u)) * code B n (mask d) % modulus B n = 0 ∧
  (weight l + (-u).natAbs)*weight (mask d)+1 < B

instance (d : List ℕ) (l : List Row) (u : ℤ) : Decidable (Check B n d l u) := by
  unfold Check
  infer_instance

theorem check_mul {d : List ℕ} {l : List Row} {u : ℤ}
    (hn : 0<n) (hx : x^n = 1) (hc : Check B n d l u) :
    ((l.map (value x)).prod - (u:M)) * ((mask d).map (value x)).prod = 0 := by
  rw [sub_eq_add_neg,←Int.cast_neg]
  exact (((rows B n x l).add (Bound.const (-u))).mul (rows B n x (mask d))).zero_value
    hc.1 hc.2 hn hx

theorem mask_ne [IsDomain M] (hx : IsPrimitiveRoot x n) (d : List ℕ)
    (ok : ∀ j ∈ d, 0<j ∧ j<n) :
    ((mask d).map (value x)).prod ≠ 0 := by
  induction d with
  | nil => exact one_ne_zero
  | cons j d ih =>
    obtain ⟨hj,h'⟩ := ok j (List.mem_cons_self ..)
    change value x [(1,0),(-1,j)] * ((mask d).map (value x)).prod ≠ 0
    refine mul_ne_zero ?_ (ih fun i hi => ok i (List.mem_cons_of_mem _ hi))
    have e := (hx.pow_ne_one_of_pos_of_lt hj.ne' h').symm
    simpa [value,sub_eq_add_neg] using sub_ne_zero.mpr e

theorem sound [IsDomain M] {d : List ℕ} {l : List Row} {u : ℤ}
    (hn : 0<n) (hx : IsPrimitiveRoot x n) (ok : ∀ j ∈ d, 0<j ∧ j<n)
    (hc : Check B n d l u) : (l.map (value x)).prod = (u:M) :=
  sub_eq_zero.mp ((mul_eq_zero.mp (check_mul B n x hn hx.pow_eq_one hc)).resolve_right
    (mask_ne n x hx d ok))

variable {r s : ℕ}

def table (f : Fin r → Fin s → Row) : List Row :=
  (List.finRange r).flatMap fun i => (List.finRange s).map (f i)

theorem table_prod (f : Fin r → Fin s → Row) :
    ((table f).map (value x)).prod = ∏ i, ∏ j, value x (f i j) := by
  have flat (l : List (Fin r)) :
      ((l.flatMap fun i => (List.finRange s).map (f i)).map (value x)).prod =
        (l.map fun i => ∏ j, value x (f i j)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]
      congr 1
      rw [List.map_map,←List.prod_toFinset _ (List.nodup_finRange _)]
      simp
  rw [table,flat,←List.prod_toFinset _ (List.nodup_finRange _)]
  simp

theorem rectangle [IsDomain M] {d : List ℕ} {u : ℤ} (f : Fin r → Fin s → Row)
    (hn : 0<n) (hx : IsPrimitiveRoot x n) (ok : ∀ j ∈ d, 0<j ∧ j<n)
    (hc : Check B n d (table f) u) : (∏ i, ∏ j, value x (f i j)) = (u:M) := by
  rw [←table_prod]
  exact sound B n x hn hx ok hc

def terms (m : ℕ) (e : ℕ → ℕ) : Row :=
  ((List.range m).filter fun a => a.Coprime m).map fun (a : ℕ) => ((a:ℤ), e a)

def numerator (m : ℕ) (e : ℕ → ℕ) (x : M) : M :=
  ∑ a ∈ range m, if a.Coprime m then (a:M)*x^(e a) else 0

theorem sum (m : ℕ) (e : ℕ → ℕ) :
    value x (terms m e) = numerator m e x := by
  unfold value terms numerator
  rw [List.map_map,←List.sum_toFinset _ (List.nodup_range.filter _),List.toFinset_filter,
    List.toFinset_range,Finset.sum_filter]
  simp

theorem unit : value x [(1,0)] = 1 := by simp [value]

/-- Reading the small packed row back as at most n coefficients lets the
large-radix product reuse a single coefficient for each exponent. -/
def digits (B : ℕ) : ℕ → ℕ → ℕ → Row
  | 0, _, _ => []
  | n+1, i, c => ((c%B:ℕ),i) :: digits B n (i+1) (c/B)

def dense (B n : ℕ) (r : Row) : Row :=
  digits B n 0 (value (B:ℤ) r).toNat

/-- This agreement test is independent of how the dense row was obtained. -/
def Same (B : ℕ) (r t : Row) : Prop :=
  value (B:ℤ) r = value (B:ℤ) t ∧ mass r + mass t + 1 < B

instance (r t : Row) : Decidable (Same B r t) := by
  unfold Same
  infer_instance

theorem same {a b : Row} (hn : 0<n) (hx : x^n=1)
    (e : Same B a b) : value x a = value x b := by
  have hb := (Bound.const (B:=B) (n:=n) (z:=x) (-1)).mul (row B n x b)
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,Int.natAbs_neg,Int.natAbs_one,one_mul] at hb
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact ((row B n x a).add hb).zero_value (by rw [e.1,add_neg_cancel,Int.zero_emod]) e.2 hn hx

#print axioms same
#print axioms sound
#print axioms rectangle
#print axioms sum
end Proofs.Beal.VariableOrbitProducts
