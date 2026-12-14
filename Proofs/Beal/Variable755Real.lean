module

public import Proofs.Beal.Variable755RealCubic
public import Proofs.Beal.Variable755RealPower
public import Proofs.Beal.Variable755Sextic
public import Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # The real class test for 151

Descent via the degree-six subfield proves the full class number
prime to five, hence the norm-class condition for the real factor.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Real
open NumberField VariableClassAction VariableRealFactor
open Variable755Field (K E J)
open Variable755RealCubic
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {755}) ⟨755,rfl,by decide⟩

variable (s : K ≃+* K)
    (fix : ∀ x : K, IsCMField.complexConj E (J (x:E)) = (x:E) → s x = x)
    (inv : ∀ x : ClassGroup (𝓞 K), x^5=1 → action K s x = x⁻¹)

include fix inv in
theorem class_number : Nat.Coprime 5 (classNumber B) := by
  have per : τ^25 = 1 := by
    have card : Nat.card Gal(B/C) = 25 := (IsGalois.card_aut_eq_finrank C B).trans degree
    have e : τ ^ Nat.card Gal(B/C) = 1 := pow_card_eq_one'
    rwa [card] at e
  exact Variable755RealPower.class_number_coprime τ gen (k:=2) per
    (fun u _ => Variable755Sextic.norms prim degree τ gen (τ_pow prim.pow_eq_one) six u)
    (Variable755RealPower.stable prim τ gen (sextic s fix inv))

include fix inv in
theorem norm_classes : NormClasses 5 (CyclotomicField 151 ℚ) :=
  NormClasses.of_full (class_number s fix inv)

#print axioms class_number
#print axioms norm_classes
end
end Proofs.Beal.Variable755Real
