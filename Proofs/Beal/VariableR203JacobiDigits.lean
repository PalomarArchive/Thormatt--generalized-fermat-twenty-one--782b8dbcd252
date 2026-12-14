module

public import Proofs.Beal.VariableR203JacobiPrimes
import Mathlib.Tactic

/-! # Logarithmic derivative of the Jacobi product modulo 29

Two cyclic convolutions in finite tables. The first comes from the
derivative times its conjugate factor, the second from the weighted
sum and projection to the difference of coordinates 2 and 3.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203JacobiDigits

open VariableR203OrbitUnits VariableR203Jacobi VariableR203JacobiPrimes
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

def moment (d : Conductor) : F :=
  ↑((172134206245140950358014983523649517355026719377282935164311002671979990601716560706511426843988918716288991729562224667674473201130321241380959171994816963565457220135011085603969171871151941196194422809586623853919991731287038413651838645225740607915804945563190862771498564679724591661972003019347468544 : ℕ) / 32^d.val % 32)

theorem moment_eq : ∀ d : Conductor, moment d =
    ↑(∑ i : Conductor, (d+i).val * coeff (d+i) * coeff i : ℕ) := by
  apply by_rows
  intro i
  fin_cases i <;> decide +kernel

def eps (n : ℕ) : F :=
  (if n % 29 = 2 then 1 else 0) - (if n % 29 = 3 then 1 else 0)

def delta (n : ℕ) : F := 7^(n%7) * (eps (n+1) - eps n)

def row (i : Conductor) : F :=
  ↑((72539989199227590950507552768396048301697293732364978859383321239243457240211401977836855297091271220541886888417775708656917278585584344228616967737804903195636611071985781607393984390528411344838115455044502741996270256153127281615186944244369680885058492055934029667948257483377175938028906441226112192 : ℕ) / 32^i.val % 32)

theorem row_eq : ∀ i : Conductor, row i =
    (weight i:F) * i.val * ∑ d : Conductor, moment d * delta (i.val*d.val) := by
  apply by_rows
  intro i
  fin_cases i <;> decide +kernel

theorem digit : ∑ i : Conductor, (weight i:F) * i.val *
    (∑ d : Conductor, moment d * delta (i.val*d.val)) = 6 := by
  simp_rw [←row_eq]
  decide +kernel

#print axioms moment_eq
#print axioms digit
end
end Proofs.Beal.VariableR203JacobiDigits
