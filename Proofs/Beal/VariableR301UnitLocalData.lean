module

public import Proofs.Beal.VariableR301UnitClosed
public import Proofs.Beal.VariableR301LocalData
import Mathlib.Tactic

/-! # Local lifts of the 195 symbol rows at both weights -/

@[expose] public section
namespace Proofs.Beal
open VariableR301UnitAction VariableR301UnitObstruction VariableR301UnitClosed
open VariableSplitSymbolTorsionLift
open VariableR301UnitTorsion (bar)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
local notation "E" => VariableOrbitUnits.E 301
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {ι : E →+* K}

namespace VariableR301UnitLocalData
def coeff (m : ℕ) (k : J m) : ZMod (43^2) := (a m k).val

theorem coeff_red (m : ℕ) (k : J m) : red (coeff m k) = a m k := by
  rw [coeff,map_natCast,ZMod.natCast_zmod_val]

def flip {m : ℕ} (k : J m) : J m := (bar*k.1,k.2)

/-- Two equivariant first-root families evaluated at the chosen place. -/
def RealRoots (m : ℕ) (ι : E →+* K) (α β : J m → Ω) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (σ : M ≃+* M) (e : M →+* Ω)
    (u v : J m → M),
    (∀ x, e (algebraMap E M x) = algebraMap K Ω (ι x)) ∧
    (∀ x, σ (algebraMap E M x) = algebraMap E M (b bar x)) ∧
    (∀ k, u k ^ 43 = algebraMap E M (b k.1 (A m k.2))) ∧
    (∀ k, v k ^ 43 = algebraMap E M (1-b k.1 (A m k.2))) ∧
    (∀ k, σ (u k) = u (flip k)) ∧ (∀ k, σ (v k) = v (flip k)) ∧
    (∀ k, e (u k) = α k) ∧ ∀ k, e (v k) = β k


end VariableR301UnitLocalData

open VariableR301UnitLocalData
namespace VariableR301LocalData.Base
variable {m : ℕ} (h : Base m ι)
def residue (r : Ω → ZMod (43^2)) (α β : J m → Ω) : ZMod (43^2) :=
  ∑ k, coeff m k * (h.D (arg m ι k) -
    (h.L (arg m ι k) * r (β k) - h.L (1-arg m ι k) * r (α k)))

def Nonzero (Ω : Type*) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ {r : Ω → ZMod (43^2)}, Lift h.R r → ∀ {α β : J m → Ω},
    RealRoots m ι α β → h.residue r α β ≠ 0

end VariableR301LocalData.Base

#print axioms VariableR301UnitLocalData.coeff_red
#print axioms VariableR301LocalData.Base.residue
end
end Proofs.Beal
