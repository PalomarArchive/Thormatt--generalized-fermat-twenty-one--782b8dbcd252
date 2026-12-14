module

public import Proofs.Beal.VariableWildSplit
public import Proofs.Beal.Variable1379KernelData
public import Proofs.Beal.Variable1379SievePlaces
public import Proofs.Beal.Variable1379Digits
public import Proofs.Beal.Variable1379Rank
public import Proofs.Beal.Variable1379Ratio
import Mathlib.Tactic

/-! # The even-order application at 197 and 7

The three unit parameters are tested at places over 27581.
Frobenius to the power 49 inverts the primitive roots modulo seven.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Example
open NumberField VariableMultiples Variable1379KernelData Variable1379Digits Variable1379Rank
open Variable1379Field (E)
open scoped Variable1379Field
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def control : VariableWildDisk.Control 197 7 where
  dvd := by decide
  large := by decide
  data := c
  allowed f := ∃ k i t, f = comb k i t
  folded := folded

def certificate : VariableWildEven.Certificate 197 7 where
  control := control
  positive := .inl (by decide)
  layers := layers197
  axis := axis197
  axisLift := axisLift197
  axisCheck := axisCheck197
  ram := ram197
  ramLift := ramLift197

theorem coverage : certificate.Coverage :=
  .inl ⟨(VariableSieveCriterion.inverts_iff_even certificate.range).mp
    ⟨49,by decide,by decide⟩,ramCheck197⟩

theorem sieve {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {197} ℚ K] {z : K} (hz : IsPrimitiveRoot z 197) :
    VariableWildSieve.Sieve hz control where
  axis := by
    rintro a b u f w hab hs ⟨k,i,t,rfl⟩ eq
    obtain ⟨rfl,rfl,rfl⟩ := Variable1379SievePlaces.axis hz hab hs eq
    funext x
    simp [comb]
  positive := by
    rintro a b f w hab ⟨k,i,t,rfl⟩ eq
    obtain ⟨rfl,rfl⟩ := Variable1379SievePlaces.positive hz hab eq
    exact ⟨k,by funext x; simp [comb]⟩
  negative := by
    rintro a b f w hab ⟨k,i,t,rfl⟩ eq
    obtain ⟨rfl,rfl⟩ := Variable1379SievePlaces.negative hz hab eq
    exact ⟨k,by funext x; simp [comb]⟩

theorem excluded : Excluded 197 7 := by
  let B := CyclotomicField 197 ℚ
  let _ : IsCyclotomicExtension {197} ℚ B := CyclotomicField.isCyclotomicExtension 197 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField B (S := {197}) ⟨197,rfl,by decide⟩
  let _ := IsCyclotomicExtension.Rat.isCMField E (S := {1379}) ⟨1379,rfl,by decide⟩
  let _ : Fact (Odd 7) := ⟨by decide⟩
  intro a b c nz prim
  exact certificate.excluded_of_minus coverage E (K:=B)
    (sieve (IsCyclotomicExtension.zeta_spec 197 ℚ B))
    Variable1379Ratio.no_inverted Variable1379Ratio.norm_classes nz prim

#print axioms coverage
#print axioms sieve
#print axioms excluded
end
end Proofs.Beal.Variable1379Example
