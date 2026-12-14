module

public import Proofs.Beal.VariableOrbitEven
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic

/-! # The class equation from a corrected logarithm product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFormula
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Finset Polynomial VariableOrbitUnits
open VariableOrbitDistribution (correctedLog)
open scoped Classical
variable {N : ℕ} [NeZero N] {F : ℤ[X]} (hN : 2<N) (valid : Valid N F)
local notation "K" => E N
local notation "d" => (Nat.totient N / 2 : ℕ)

def count (N : ℕ) := if Even N then N else 2*N

def even (N : ℕ) [NeZero N] :=
  univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ χ.Even)

include hN in
theorem class_number (B L C : ℝ)
    (res : Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K = Real.pi^d * B * L)
    (corr : (∏ χ ∈ even N, ‖correctedLog F χ‖) = C*L) :
    C * 2^d * (classNumber K:ℝ) =
      (count N:ℝ) * (d:ℝ) * B * ((orbitUnits valid).index:ℝ) := by
  have eq := congrArg (fun z : ℝ => z * C) res
  have prod : L*C = (d:ℝ) * NumberField.Units.regulator K * (orbitUnits valid).index :=
    (mul_comm L C).trans (corr.symm.trans (VariableOrbitEven.even_product hN valid))
  have tors : NumberField.Units.torsionOrder K = count N :=
    IsCyclotomicExtension.Rat.torsionOrder_eq (n:=N) («K»:=K)
  rw [mul_assoc _ L,prod,dedekindZeta_residue_def,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K hN,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two N K,
    tors,pow_zero,one_mul,←mul_div_assoc,mul_pow] at eq
  have r := NumberField.Units.regulator_pos K
  have ht : (0:ℝ)<count N := by
    exact_mod_cast (show 0<count N by unfold count;split <;> omega)
  have dc : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.mpr
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hπ := Real.pi_pos
  field_simp at eq
  linarith only [eq]

include hN in
theorem integral (R C : ℕ) (L : ℝ)
    (res : Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K =
      Real.pi^d * ((R:ℝ)*2^d/count N) * L)
    (corr : (∏ χ ∈ even N, ‖correctedLog F χ‖) = (C:ℝ)*L) :
    C * classNumber K = d * R * (orbitUnits valid).index := by
  have eq := class_number hN valid _ _ _ res corr
  have ht : (0:ℝ)<count N := by
    exact_mod_cast (show 0<count N by unfold count;split <;> omega)
  have out : (C:ℝ) * classNumber K = (d:ℝ) * R * (orbitUnits valid).index := by
    field_simp at eq
    linarith only [eq]
  exact_mod_cast out

#print axioms class_number
#print axioms integral

end
end Proofs.Beal.VariableOrbitFormula
