module

public import Proofs.Beal.VariableConductorMatrix
import Mathlib.Tactic

/-! # The folded digit and three exceptional words at 197

Digits of the seven-adic logarithm repeat with period seven. Each
nonconstant word is packed in radix seven, with the exponent at 2
in the units place.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379KernelData
open VariableMatrix VariableUnits
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def digits (i : Fin 197) : ℤ :=
  let a := i.val % 7
  if a = 4 then 3 else if a = 3 ∨ a = 5 then -2 else if a = 2 ∨ a = 6 then 1 else 0

def inv (i : J 197) : Fin 197 :=
  Fin.ofNat 197
    (3626843362888521874341486304539777793433648478019222202953146347223469221454177234006064302645121841358517118302902066963708887960906271177744874076199105108252487100916873821797240771505913671180407588374770925502314207371
    / 197^i.val)

def c : DigitData 197 7 where
  d := digits
  inv := inv
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel

def unpack (n : ℕ) : Word 197 7 := fun j => ((n / 7^j.val % 7 : ℕ) : ZMod 7)

def K0 : Word 197 7 := fun _ => 1
def K1 : Word 197 7 := unpack 253003691231002783699068088000120594134688591737966273845612361352791080138925120
def Jord : Word 197 7 := unpack 56346643300887984036114420067069865004857240435994308111540752172576383872995404

def comb (a b t : ZMod 7) : Word 197 7 :=
  fun j => a + b*K1 j + t*Jord j

#print axioms c
end Proofs.Beal.Variable1379KernelData
