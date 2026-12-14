module

public import Proofs.Beal.VariableR301PlaceGridBase
import Mathlib.Tactic

/-! # Signed residue of the 195 conductor-301 rows at weight 7

The kernel checks the blocks against the polynomial certificate.
The sum modulo 1849 is 989 = 23 · 43.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceEvalSeven
open VariableR301PlaceEvalRows VariableR301PlaceGridBase
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
set_option Elab.async false

private theorem b0 : block 7 0 = 86 := by decide +kernel
private theorem b1 : block 7 1 = 1161 := by decide +kernel
private theorem b2 : block 7 2 = 387 := by decide +kernel
private theorem b3 : block 7 3 = 860 := by decide +kernel
private theorem b4 : block 7 4 = 86 := by decide +kernel
private theorem b5 : block 7 5 = 559 := by decide +kernel
private theorem b6 : block 7 6 = 43 := by decide +kernel
private theorem b7 : block 7 7 = 387 := by decide +kernel
private theorem b8 : block 7 8 = 946 := by decide +kernel
private theorem b9 : block 7 9 = 1462 := by decide +kernel
private theorem b10 : block 7 10 = 1548 := by decide +kernel
private theorem b11 : block 7 11 = 43 := by decide +kernel
private theorem b12 : block 7 12 = 1505 := by decide +kernel
private theorem b13 : block 7 13 = 1118 := by decide +kernel
private theorem b14 : block 7 14 = 1032 := by decide +kernel
private theorem b15 : block 7 15 = 1204 := by decide +kernel
private theorem b16 : block 7 16 = 1462 := by decide +kernel
private theorem b17 : block 7 17 = 129 := by decide +kernel
private theorem b18 : block 7 18 = 1462 := by decide +kernel
private theorem b19 : block 7 19 = 688 := by decide +kernel
private theorem b20 : block 7 20 = 1462 := by decide +kernel
private theorem b21 : block 7 21 = 1505 := by decide +kernel
private theorem b22 : block 7 22 = 946 := by decide +kernel
private theorem b23 : block 7 23 = 0 := by decide +kernel
private theorem b24 : block 7 24 = 1720 := by decide +kernel
private theorem b25 : block 7 25 = 86 := by decide +kernel
private theorem b26 : block 7 26 = 1247 := by decide +kernel
private theorem b27 : block 7 27 = 946 := by decide +kernel
private theorem b28 : block 7 28 = 0 := by decide +kernel
private theorem b29 : block 7 29 = 860 := by decide +kernel
private theorem b30 : block 7 30 = 473 := by decide +kernel
private theorem b31 : block 7 31 = 0 := by decide +kernel
private theorem b32 : block 7 32 = 516 := by decide +kernel
private theorem b33 : block 7 33 = 1032 := by decide +kernel
private theorem b34 : block 7 34 = 1419 := by decide +kernel
private theorem b35 : block 7 35 = 645 := by decide +kernel
private theorem b36 : block 7 36 = 1505 := by decide +kernel
private theorem b37 : block 7 37 = 1075 := by decide +kernel
private theorem b38 : block 7 38 = 731 := by decide +kernel
private theorem b39 : block 7 39 = 774 := by decide +kernel
private theorem b40 : block 7 40 = 559 := by decide +kernel
private theorem b41 : block 7 41 = 1548 := by decide +kernel
private theorem b42 : block 7 42 = 1118 := by decide +kernel
private theorem b43 : block 7 43 = 774 := by decide +kernel
private theorem b44 : block 7 44 = 258 := by decide +kernel
private theorem b45 : block 7 45 = 1075 := by decide +kernel
private theorem b46 : block 7 46 = 731 := by decide +kernel
private theorem b47 : block 7 47 = 688 := by decide +kernel
private theorem b48 : block 7 48 = 817 := by decide +kernel
private theorem b49 : block 7 49 = 1032 := by decide +kernel
private theorem b50 : block 7 50 = 602 := by decide +kernel
private theorem b51 : block 7 51 = 0 := by decide +kernel
private theorem b52 : block 7 52 = 1763 := by decide +kernel
private theorem b53 : block 7 53 = 1290 := by decide +kernel
private theorem b54 : block 7 54 = 1075 := by decide +kernel
private theorem b55 : block 7 55 = 301 := by decide +kernel
private theorem b56 : block 7 56 = 860 := by decide +kernel
private theorem b57 : block 7 57 = 559 := by decide +kernel
private theorem b58 : block 7 58 = 946 := by decide +kernel
private theorem b59 : block 7 59 = 516 := by decide +kernel
private theorem b60 : block 7 60 = 989 := by decide +kernel
private theorem b61 : block 7 61 = 1462 := by decide +kernel
private theorem b62 : block 7 62 = 430 := by decide +kernel
private theorem b63 : block 7 63 = 129 := by decide +kernel
private theorem b64 : block 7 64 = 129 := by decide +kernel

private theorem last : rest 7 65 = 0 := by decide +kernel

theorem result : compute 7 (f 7) = 989 := by
  apply finish
  exact chain b0 (chain b1 (chain b2 (chain b3 (chain b4 (chain b5 (chain b6 (chain b7 (
    chain b8 (chain b9 (chain b10 (chain b11 (chain b12 (chain b13 (chain b14 (chain b15 (
    chain b16 (chain b17 (chain b18 (chain b19 (chain b20 (chain b21 (chain b22 (chain b23 (
    chain b24 (chain b25 (chain b26 (chain b27 (chain b28 (chain b29 (chain b30 (chain b31 (
    chain b32 (chain b33 (chain b34 (chain b35 (chain b36 (chain b37 (chain b38 (chain b39 (
    chain b40 (chain b41 (chain b42 (chain b43 (chain b44 (chain b45 (chain b46 (chain b47 (
    chain b48 (chain b49 (chain b50 (chain b51 (chain b52 (chain b53 (chain b54 (chain b55 (
    chain b56 (chain b57 (chain b58 (chain b59 (chain b60 (chain b61 (chain b62 (chain b63 (
    chain b64 last))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem check : compute 7 (f 7) ≠ 0 := by rw [result]; decide

#print axioms result
#print axioms check
end Proofs.Beal.VariableR301PlaceEvalSeven
