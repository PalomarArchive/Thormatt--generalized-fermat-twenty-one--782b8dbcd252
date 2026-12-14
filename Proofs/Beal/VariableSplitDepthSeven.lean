module

public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableSplitAssembly
import Mathlib.Tactic

/-! # The two distinguished residues of the seventh root

The first shift may vanish at other roots. Here we evaluate the lift
at 7 and 7^4 = 23 modulo 29 and carry the two nonvanishing tests to
arbitrary finite extensions.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthSeven
open VariableCusp VariableWitt VariableSplitWitt VariableSplitResidue
  VariableCharacter VariableResidue
set_option maxHeartbeats 650000
set_option maxRecDepth 7600

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[44,88,102,740,189,827],
     [44,88,102,740,189,827],
     [26,0,11,6,6,11],
     [17,0,8,12,12,8],[]⟩
  | .unramified =>
    ⟨[536,231,353,475,597,719],
     [536,231,353,475,597,719],
     [20,0,26,2,2,26],
     [17,0,8,12,12,8],[]⟩
  | .ramified =>
    ⟨[241,482,722,121,361,601],
     [241,482,722,121,361,601],
     [14,0,26,2,2,26],
     [17,0,8,12,12,8],[]⟩

theorem lift (br : Branch) : (data br).liftCheck 7 29 br := by
  cases br <;> decide +kernel

abbrev F := ZMod 29

theorem prim : IsPrimitiveRoot (7 : F) 7 := by
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

theorem fourth : (7:F)^4=23 := by decide

theorem prim4 : IsPrimitiveRoot ((7 : F)^4) 7 := by
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

def firstValue : Branch → F
  | .axis => 7
  | .unramified => 5
  | .ramified => 28

def fourthValue : Branch → F
  | .axis => 13
  | .unramified => 24
  | .ramified => 18

theorem values (br : Branch) :
    ev (7:F) ((data br).s 29)=firstValue br ∧
    ev ((7:F)^4) ((data br).s 29)=fourthValue br := by
  cases br <;> decide +kernel

noncomputable section
variable (h : VariableAwayFields.Range 7 29) (br : Branch) (odd : Odd 29)

theorem at_first : Shift h br odd prim := by
  rw [Shift,(residues h odd prim (lift br)).2,←VariableAwayResidue.Cert.ev_s,(values br).1]
  cases br <;> decide

theorem at_fourth : Shift h br odd prim4 := by
  rw [Shift,(residues h odd prim4 (lift br)).2,←VariableAwayResidue.Cert.ev_s,(values br).2]
  cases br <;> decide

theorem shifts {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M) :
    Shift h br odd (prim.map_of_injective i.injective) ∧
    Shift h br odd (prim4.map_of_injective i.injective) :=
  ⟨Shift.map h br odd prim (at_first h br odd) i,
    Shift.map h br odd prim4 (at_fourth h br odd) i⟩

#print axioms values
#print axioms shifts
end
end Proofs.Beal.VariableSplitDepthSeven
