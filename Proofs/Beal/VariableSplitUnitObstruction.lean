module

public import Proofs.Beal.VariableSplitUnitTarget
public import Proofs.Beal.VariableSplitSymbolAssembled
public import Proofs.Beal.VariableSplitSingleBoundary
import Mathlib.Tactic

/-! # The unit certificate as a single signed obstruction

The 130 rows are transported by the group of order 56. Multiplication
by the inverse weight is the correct convention for left translation.
All nondegeneracy and transformation conditions follow from the checked
row ranges and the action on the two roots of unity.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitObstruction
open NumberField Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitUnitAction VariableSplitSingleBoundary VariableSplitSection
open VariableSplitKummer VariableSplitCentered VariableSplitInflation
open VariableSplitSymbolExterior VariableSplitSymbolAssembled VariableSplitOne
open VariableSplitSymbolUnits (Argument)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

abbrev Index := Fin rows.length

def sign (d : Δ) : ZMod 29 := if d.1 = 1 then 1 else -1

def A (i : Index) : E :=
  let r := rows.get i
  VariableSplitUnitTarget.A r.1 r.2.1 r.2.2.1

def a (k : Δ × Index) : ZMod 29 :=
  ((rows.get k.2).2.2.2 : ZMod 29) * sign k.1 * (k.1.2 : ZMod 29)^9 / 56

def Exterior : Prop :=
  Boundary (fun k : Δ × Index => b k.1 (A k.2)) a
    (algebraMap O E (VariableR203Kernel.t:O)) (VariableSplitUnitTarget.D4:E)

theorem valid_row (i : Index) : good (rows.get i) := valid.2 _ (List.get_mem _ _)

theorem terms (i : Index) : A i ≠ 0 ∧ A i ≠ 1 ∧ Argument (A i) := by
  obtain ⟨hi,hj,hij,_⟩ := valid_row i
  exact VariableSplitUnitTarget.terms _ _ _ hi hj hij

theorem sign_mul (d e : Δ) : sign (d*e) = sign d * sign e := by
  let f := fun x : Multiplicative (ZMod 2) => if x = 1 then (1:ZMod 29) else -1
  exact (by decide : ∀ x y, f (x*y) = f x * f y) d.1 e.1

theorem scale (d k : Δ) (i : Index) :
    a (d*k,i) = (sign d * (d.2:ZMod 29)^9) * a (k,i) := by
  simp only [a,sign_mul,Prod.snd_mul,Units.val_mul,mul_pow]
  ring

theorem weight (k : Δ) (i : Index) : 2^19 * a (s*k,i) = a (k,i) := by
  rw [scale,←mul_assoc,show (2:ZMod 29)^19*(sign s*(s.2:ZMod 29)^9) = 1 by decide,one_mul]

theorem negative (k : Δ) (i : Index) : (-1) * a (jIndex*k,i) = a (k,i) := by
  rw [scale,←mul_assoc,show (-1:ZMod 29)*(sign jIndex*(jIndex.2:ZMod 29)^9) = 1 by decide,one_mul]

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω]

theorem detects (u : Δ →* Gal(L/ℚ)) (ext : ∀ d, Extends (b d) (u d))
    {τ : Gal(L/E)} (ne : τ ≠ 1) {x : L} (nx : x ≠ 0)
    (hx : x^29 = algebraMap E L (algebraMap O E (VariableR203Kernel.t:O)))
    (rotate : τ x = algebraMap E L ξ * x)
    (bound : Exterior) {f : L →+* K} {ℓ : Kˣ → ZMod 29}
    (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y) (test : LocalTest Ω b u A a f ℓ) :
    Detects (u jIndex).toRingEquiv (u s).toRingEquiv τ.toRingEquiv f
      (powerClass 29 (extUnit E L VariableSplitUnitTarget.D4)) := by
  intro w hw nw tw eq
  exact obstruction cop b u ext b_s b_j ne nx hx rotate
    (VariableSplitUnitTarget.away L) A (fun i => (terms i).1) (fun i => (terms i).2.1)
    (fun i => (terms i).2.2) a weight negative bound add test hw nw tw eq

#print axioms terms
#print axioms weight
#print axioms negative
#print axioms detects

end
end Proofs.Beal.VariableSplitUnitObstruction
