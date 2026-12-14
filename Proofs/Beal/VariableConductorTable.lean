module

public import Proofs.Beal.VariableConductorNormForm
public import Proofs.Beal.VariableConductorRelation
import Mathlib.Tactic

/-! # Short principal norm relations in conductor 253

Each row has target n, a smaller cofactor m and the coefficients of an
integer with absolute norm n m. Galois transitivity transfers a relation
at one prime to all primes over the same rational prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorTable
open NumberField VariableConductorQuadratic VariableConductorRelation
open VariableConductorNormForm (Coeffs)

/-- Absolute norm target n, cofactor m, and coefficients of A(w)+v B(w). -/
structure Row where
  n : ℕ
  m : ℕ
  c : Coeffs

def check (e : Bool) (r : Row) : Bool :=
  decide (0 < r.m ∧ r.m < r.n ∧ VariableConductorNormForm.norm e r.c = r.n*r.m)

variable {F : Type*} [Field F] [NumberField F] {e : Bool}

theorem sound (model : Model F e) (rows : List Row) (checked : rows.all (check e)) :
    ∀ n ∈ rows.map Row.n, Step F n := by
  let _ := model.galois
  intro n hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  obtain ⟨pos,small,h⟩ := of_decide_eq_true (List.all_eq_true.mp checked r hr :
    decide (0 < r.m ∧ r.m < r.n ∧ VariableConductorNormForm.norm e r.c = r.n*r.m) = true)
  obtain ⟨x,hx⟩ := model.exists_norm r.c
  exact short pos small (principal (hx.trans h))

#print axioms sound

end Proofs.Beal.VariableConductorTable
