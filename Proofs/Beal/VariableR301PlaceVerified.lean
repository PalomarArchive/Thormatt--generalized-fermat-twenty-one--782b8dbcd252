module

public import Proofs.Beal.VariableR301PlaceCertificate
import Mathlib.Tactic.IntervalCases

/-! # Kernel checks of all 119 logarithmic derivative rows -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceVerified
open VariableR301PlaceCertificate VariableR301PlaceCheck
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem monomial : Valid 0 1 1 mono := by decide +kernel

theorem negative : ∀ i : Fin 7, i.val ≠ 0 →
    Valid 1 ((-(1208^i.val:ℤ))%1849).toNat 1 (minus i.val) := by
  decide +kernel

theorem row_0 : ∀ m : Fin 16,
    Valid 1 ((1208^0:ℤ)%1849).toNat m.val (plus 0 m.val) := by
  decide +kernel

theorem row_1 : ∀ m : Fin 16,
    Valid 1 ((1208^1:ℤ)%1849).toNat m.val (plus 1 m.val) := by
  decide +kernel

theorem row_2 : ∀ m : Fin 16,
    Valid 1 ((1208^2:ℤ)%1849).toNat m.val (plus 2 m.val) := by
  decide +kernel

theorem row_3 : ∀ m : Fin 16,
    Valid 1 ((1208^3:ℤ)%1849).toNat m.val (plus 3 m.val) := by
  decide +kernel

theorem row_4 : ∀ m : Fin 16,
    Valid 1 ((1208^4:ℤ)%1849).toNat m.val (plus 4 m.val) := by
  decide +kernel

theorem row_5 : ∀ m : Fin 16,
    Valid 1 ((1208^5:ℤ)%1849).toNat m.val (plus 5 m.val) := by
  decide +kernel

theorem row_6 : ∀ m : Fin 16,
    Valid 1 ((1208^6:ℤ)%1849).toNat m.val (plus 6 m.val) := by
  decide +kernel

theorem positive (i m : ℕ) (hi : i<7) (hm : m<16) :
    Valid 1 ((1208^i:ℤ)%1849).toNat m (plus i m) := by
  interval_cases i
  · exact row_0 ⟨m,hm⟩
  · exact row_1 ⟨m,hm⟩
  · exact row_2 ⟨m,hm⟩
  · exact row_3 ⟨m,hm⟩
  · exact row_4 ⟨m,hm⟩
  · exact row_5 ⟨m,hm⟩
  · exact row_6 ⟨m,hm⟩

#print axioms monomial
#print axioms negative
#print axioms positive
end Proofs.Beal.VariableR301PlaceVerified
