module

public import Proofs.Beal.VariableR203Formula
public import Proofs.Beal.VariableR203Bernoulli
import Mathlib.Tactic

/-! # The full class number at conductor 203 contains exactly one factor of 29

The exact odd product, the even correction and the residue index are
independent inputs. The integer identity also records the quotient of
the class number by the index of the corrected orbit.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203ClassNumber
open NumberField
open VariableR203Zeta (E)
open VariableR203OrbitUnits (orbitUnits index_prime_to_29)
set_option maxHeartbeats 950000

theorem integral_formula :
    1250440252022892672 * classNumber E =
      29 * 6391644225114764905906176 * orbitUnits.index := by
  have eq := VariableR203Formula.class_number_formula
  rw [VariableR203Bernoulli.odd_product,VariableR203Even.evenFactor] at eq
  have eq' : (1250440252022892672:ℝ) * classNumber E =
      29 * 6391644225114764905906176 * orbitUnits.index := by
    push_cast at eq
    linarith only [eq]
  exact_mod_cast eq'

theorem exact_part : 29 ∣ classNumber E ∧ ¬ 29^2 ∣ classNumber E := by
  have p : Nat.Prime 29 := by decide
  have first : 29 ∣ 1250440252022892672 * classNumber E := by
    rw [integral_formula,mul_assoc]
    exact dvd_mul_right _ _
  refine ⟨(p.dvd_mul.mp first).resolve_left (by decide),?_⟩
  intro h
  have hd := h.trans (dvd_mul_left (classNumber E) 1250440252022892672)
  rw [integral_formula,mul_assoc,sq] at hd
  have bad := Nat.dvd_of_mul_dvd_mul_left p.pos hd
  exact index_prime_to_29 ((p.dvd_mul.mp bad).resolve_left (by decide))

theorem class_number_29 :
    29 ∣ classNumber (CyclotomicField 203 ℚ) ∧
    ¬ 29^2 ∣ classNumber (CyclotomicField 203 ℚ) := exact_part

#print axioms integral_formula
#print axioms class_number_29
end Proofs.Beal.VariableR203ClassNumber
