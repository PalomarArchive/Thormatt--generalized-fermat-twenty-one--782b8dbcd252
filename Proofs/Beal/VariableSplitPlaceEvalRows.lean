module

public import Proofs.Beal.VariableSplitPlaceTableMain
public import Proofs.Beal.VariableSplitPlaceCertificate
import Mathlib.Tactic

/-! # Executable conductor 203 row formulas

The positive entries are base-1024 digits of the derivative certificates.
At zero use the Fermat quotient times the inverse of 28 modulo 841.
The two columns are logarithms of quotients, so subtract the same
denominator column from each numerator.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceEvalRows
open VariableSplitPlaceCertificate VariableSplitPlaceTableMain

def coeff (a n : ℕ) : ℕ := a / 1024^n % 1024

def monoWord : ℕ :=
  2032784639648641137018280503928364710832835632756736016852097418771270700165923689014576046566870532364104193940482989963755681232618727478313258453672502108044628073933424932064739377823664403383142151823444545270133731592504320

def base (d i : ℕ) : ℕ := (((1+d*(645^i%841))%841)^28+840)*811%841

def neg (i n : ℕ) : ℕ :=
  if n=0 then base 840 i else coeff (negatives[i%7]?.getD 0) n

def pos (i m n : ℕ) : ℕ :=
  if n=0 then base 1 i else coeff ((rows[i%7]?.getD [])[m]?.getD 0) n

def mon (_i n : ℕ) : ℕ := if n=0 then 0 else coeff monoWord n

def left (i j m n : ℕ) : ℕ := neg i n + 840*pos (i+j) (m+1) n

def right (i j m n : ℕ) : ℕ := mon i n + pos j m n + 840*pos (i+j) (m+1) n

def f (e i j m : ℕ) : ℕ × ℕ × ℕ :=
  values (left (e*i) (e*j) m) (right (e*i) (e*j) m)

theorem range (e i j m : ℕ) : (f e i j m).1<841 ∧
    (f e i j m).2.1<841 ∧ (f e i j m).2.2<841 :=
  VariableSplitPlaceTableMain.range _ _

#print axioms range
end Proofs.Beal.VariableSplitPlaceEvalRows
