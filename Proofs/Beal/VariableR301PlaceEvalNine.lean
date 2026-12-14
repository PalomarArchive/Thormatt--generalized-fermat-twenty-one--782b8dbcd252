module

public import Proofs.Beal.VariableR301PlaceGridBase
import Mathlib.Tactic

/-! # Signed residue of the 195 conductor-301 rows at weight 9

The kernel checks the blocks against the polynomial certificate.
The sum modulo 1849 is 430 = 10 · 43.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceEvalNine
open VariableR301PlaceEvalRows VariableR301PlaceGridBase
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
set_option Elab.async false

private theorem b0 : block 9 0 = 817 := by decide +kernel
private theorem b1 : block 9 1 = 1333 := by decide +kernel
private theorem b2 : block 9 2 = 731 := by decide +kernel
private theorem b3 : block 9 3 = 172 := by decide +kernel
private theorem b4 : block 9 4 = 1290 := by decide +kernel
private theorem b5 : block 9 5 = 258 := by decide +kernel
private theorem b6 : block 9 6 = 1419 := by decide +kernel
private theorem b7 : block 9 7 = 1075 := by decide +kernel
private theorem b8 : block 9 8 = 1677 := by decide +kernel
private theorem b9 : block 9 9 = 1247 := by decide +kernel
private theorem b10 : block 9 10 = 602 := by decide +kernel
private theorem b11 : block 9 11 = 301 := by decide +kernel
private theorem b12 : block 9 12 = 817 := by decide +kernel
private theorem b13 : block 9 13 = 1118 := by decide +kernel
private theorem b14 : block 9 14 = 559 := by decide +kernel
private theorem b15 : block 9 15 = 989 := by decide +kernel
private theorem b16 : block 9 16 = 43 := by decide +kernel
private theorem b17 : block 9 17 = 1290 := by decide +kernel
private theorem b18 : block 9 18 = 1634 := by decide +kernel
private theorem b19 : block 9 19 = 1763 := by decide +kernel
private theorem b20 : block 9 20 = 1075 := by decide +kernel
private theorem b21 : block 9 21 = 43 := by decide +kernel
private theorem b22 : block 9 22 = 774 := by decide +kernel
private theorem b23 : block 9 23 = 1419 := by decide +kernel
private theorem b24 : block 9 24 = 1505 := by decide +kernel
private theorem b25 : block 9 25 = 301 := by decide +kernel
private theorem b26 : block 9 26 = 387 := by decide +kernel
private theorem b27 : block 9 27 = 817 := by decide +kernel
private theorem b28 : block 9 28 = 774 := by decide +kernel
private theorem b29 : block 9 29 = 1462 := by decide +kernel
private theorem b30 : block 9 30 = 1161 := by decide +kernel
private theorem b31 : block 9 31 = 1720 := by decide +kernel
private theorem b32 : block 9 32 = 860 := by decide +kernel
private theorem b33 : block 9 33 = 1376 := by decide +kernel
private theorem b34 : block 9 34 = 1290 := by decide +kernel
private theorem b35 : block 9 35 = 1677 := by decide +kernel
private theorem b36 : block 9 36 = 645 := by decide +kernel
private theorem b37 : block 9 37 = 43 := by decide +kernel
private theorem b38 : block 9 38 = 1806 := by decide +kernel
private theorem b39 : block 9 39 = 1290 := by decide +kernel
private theorem b40 : block 9 40 = 172 := by decide +kernel
private theorem b41 : block 9 41 = 86 := by decide +kernel
private theorem b42 : block 9 42 = 1204 := by decide +kernel
private theorem b43 : block 9 43 = 602 := by decide +kernel
private theorem b44 : block 9 44 = 1290 := by decide +kernel
private theorem b45 : block 9 45 = 1591 := by decide +kernel
private theorem b46 : block 9 46 = 43 := by decide +kernel
private theorem b47 : block 9 47 = 1634 := by decide +kernel
private theorem b48 : block 9 48 = 903 := by decide +kernel
private theorem b49 : block 9 49 = 1419 := by decide +kernel
private theorem b50 : block 9 50 = 1376 := by decide +kernel
private theorem b51 : block 9 51 = 1763 := by decide +kernel
private theorem b52 : block 9 52 = 989 := by decide +kernel
private theorem b53 : block 9 53 = 1204 := by decide +kernel
private theorem b54 : block 9 54 = 645 := by decide +kernel
private theorem b55 : block 9 55 = 602 := by decide +kernel
private theorem b56 : block 9 56 = 1333 := by decide +kernel
private theorem b57 : block 9 57 = 602 := by decide +kernel
private theorem b58 : block 9 58 = 1591 := by decide +kernel
private theorem b59 : block 9 59 = 1763 := by decide +kernel
private theorem b60 : block 9 60 = 1376 := by decide +kernel
private theorem b61 : block 9 61 = 387 := by decide +kernel
private theorem b62 : block 9 62 = 0 := by decide +kernel
private theorem b63 : block 9 63 = 1333 := by decide +kernel
private theorem b64 : block 9 64 = 1677 := by decide +kernel

private theorem last : rest 9 65 = 0 := by decide +kernel

theorem result : compute 9 (f 9) = 430 := by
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

theorem check : compute 9 (f 9) ≠ 0 := by rw [result]; decide

#print axioms result
#print axioms check
end Proofs.Beal.VariableR301PlaceEvalNine
