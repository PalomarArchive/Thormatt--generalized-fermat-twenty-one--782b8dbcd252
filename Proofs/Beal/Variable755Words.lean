module

public import Proofs.Beal.VariableConductorMatrix
import Mathlib.Tactic

/-! # The folded digit and four exceptional words at 151

Digits for the five-adic logarithm repeat with period five. Each of
the three nonconstant words is packed in radix five, with the exponent
at 2 in the units place.
-/

@[expose] public section
namespace Proofs.Beal.Variable755KernelData
open VariableMatrix VariableUnits
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def digits (i : Fin 151) : ℤ :=
  if i.val % 5 = 3 then -1 else if i.val % 5 = 2 ∨ i.val % 5 = 4 then 1 else 0

def inv (i : J 151) : Fin 151 :=
  Fin.ofNat 151
    (173955088227649042744039832685798085919609688052201339108663144764550212145465231446915990537423087766769121452823277095084069945431751827745603040874972921556825
    / 151^i.val)

def c : DigitData 151 5 where
  d := digits
  inv := inv
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel

def unpack (n : ℕ) : Word 151 5 := fun j => ((n / 5^j.val % 5 : ℕ) : ZMod 5)

def K0 : Word 151 5 := fun _ => 1
def K1 : Word 151 5 := unpack 67766974034651071861316454783082504462892582001
def K2 : Word 151 5 := unpack 51177183192919088128521252656364800934600830171880
def Jord : Word 151 5 := unpack 215840447832587997144799943171010017340328922706399

def comb (a b d t : ZMod 5) : Word 151 5 :=
  fun j => a + b*K1 j + d*K2 j + t*Jord j

#print axioms c
end Proofs.Beal.Variable755KernelData
