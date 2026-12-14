module

public import Proofs.Beal.VariableR301PlaceTableMain
public import Proofs.Beal.VariableR301PlaceCertificate
import Mathlib.Tactic

/-! # Executable conductor 301 row formulas

The positive entries are base-2048 digits of the derivative certificates.
At zero use the Fermat quotient times the inverse of 42 modulo 1849.
The two columns are logarithms of quotients, so subtract the same
denominator column from each numerator.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceEvalRows
open VariableR301PlaceCertificate VariableR301PlaceTableMain

def coeff (a n : ℕ) : ℕ := a / 2048^n % 2048

def monoWord : ℕ :=
  15149851245721073835827441289152456166440592334395430877143569761065812480600712926389716643782357296302212348812954045316930762205720727736233870353999931089749687578400312954926051795591069114657965135736329770425482453024332876401999617341151584455106466237024212735987943714395134799337925546787581162686464

def base (d i : ℕ) : ℕ := (((1+d*(1208^i%1849))%1849)^42+1848)*1805%1849

def neg (i n : ℕ) : ℕ :=
  if n=0 then base 1848 i else coeff (negatives[i%7]?.getD 0) n

def pos (i m n : ℕ) : ℕ :=
  if n=0 then base 1 i else coeff ((rows[i%7]?.getD [])[m]?.getD 0) n

def mon (_i n : ℕ) : ℕ := if n=0 then 0 else coeff monoWord n

def left (i j m n : ℕ) : ℕ := neg i n + 1848*pos (i+j) (m+1) n

def right (i j m n : ℕ) : ℕ := mon i n + pos j m n + 1848*pos (i+j) (m+1) n

def f (m e i j n : ℕ) : ℕ × ℕ × ℕ :=
  values m (left (e*i) (e*j) n) (right (e*i) (e*j) n)

theorem range (m e i j n : ℕ) : (f m e i j n).1<1849 ∧
    (f m e i j n).2.1<1849 ∧ (f m e i j n).2.2<1849 :=
  VariableR301PlaceTableMain.range _ _ _

#print axioms range
end Proofs.Beal.VariableR301PlaceEvalRows
