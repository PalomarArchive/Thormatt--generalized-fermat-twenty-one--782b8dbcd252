module

public import Proofs.Beal.VariableR301UnitTarget
public import Proofs.Beal.VariableR301SymbolAssembled
public import Proofs.Beal.VariableR301CubicData
public import Proofs.Beal.VariableR301DefectAway
import Mathlib.Tactic

/-! # The 195 signed symbols and the common detection target -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitObstruction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Polynomial VariableOrbitUnits
open VariableR301UnitAction (Δ b s jIndex b_s b_j cop)
open VariableR301CubicData
open VariableR301Admissible (ξ)
open VariableR301Centered (Good)
open VariableR301BranchUnit (D)
open VariableSplitSection (Extends)
open VariableR301LiftAction (poly value)
open VariableOrbitSymbolExterior VariableR301SymbolAssembled
open VariableR301SymbolUnits (Argument)
open VariableR301DefectAway (Test)
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "Base" => E 301

abbrev Index (m : ℕ) := Fin (rows m).length

def sign (d : Δ) : ZMod 43 := if d.1 = 1 then 1 else -1

def A (m : ℕ) (i : Index m) : Base :=
  let r := (rows m).get i
  VariableR301UnitTarget.A r.1 r.2.1 r.2.2.1

def a (m : ℕ) (k : Δ × Index m) : ZMod 43 :=
  (((rows m).get k.2).2.2.2 : ZMod 43) * sign k.1 * (k.1.2 : ZMod 43)^(42-m) / 84

def Exterior (m : ℕ) : Prop :=
  Boundary (fun k : Δ × Index m => b k.1 (A m k.2)) (a m) (value m) (D:Base)

variable {m : ℕ} (hm : Good m)

include hm in
theorem valid_row (i : Index m) : good ((rows m).get i) := (valid hm).2 _ (List.get_mem _ _)

include hm in
theorem terms (i : Index m) : A m i ≠ 0 ∧ A m i ≠ 1 ∧ Argument (A m i) := by
  obtain ⟨hi,hj,hij,_⟩ := valid_row hm i
  exact VariableR301UnitTarget.terms _ _ _ hi hj hij

theorem sign_mul (d e : Δ) : sign (d*e) = sign d * sign e := by
  let f := fun x : Multiplicative (ZMod 2) => if x = 1 then (1:ZMod 43) else -1
  exact (by decide : ∀ x y, f (x*y) = f x * f y) d.1 e.1

theorem scale (d k : Δ) (i : Index m) :
    a m (d*k,i) = (sign d * (d.2:ZMod 43)^(42-m)) * a m (k,i) := by
  simp only [a,sign_mul,Prod.snd_mul,Units.val_mul,mul_pow]
  ring

include hm in
theorem weight (k : Δ) (i : Index m) : 3^m * a m (s*k,i) = a m (k,i) := by
  rw [scale,←mul_assoc,show (3:ZMod 43)^m*(sign s*(s.2:ZMod 43)^(42-m)) = 1 by
    rcases hm with rfl|rfl <;> decide,one_mul]

theorem negative (k : Δ) (i : Index m) : (-1) * a m (jIndex*k,i) = a m (k,i) := by
  rw [scale,←mul_assoc,show (jIndex.2:ZMod 43) = 1 by rfl,one_pow,mul_one,
      show (-1:ZMod 43) * sign jIndex = 1 by decide,one_mul]

variable {L : Type} [Field L] [NumberField L] [Algebra Base L]
    [IsSplittingField Base L (poly m)]
    {Ω : Type*} [Field Ω] [Algebra VariableR301PlacePrime.K Ω] [IsAlgClosed Ω]
    [IsGalois VariableR301PlacePrime.K Ω]

include hm in
theorem detects (u : Δ →* Gal(L/ℚ)) (ext : ∀ d, Extends (b d) (u d))
    {τ : Gal(L/Base)} (ne : τ ≠ 1)
    (uniq : VariableR301SymbolCriterion.Unique (u s) (u jIndex) τ m)
    {x : L} (nx : x ≠ 0)
    (hx : x^43 = algebraMap Base L (value m))
    (rotate : τ x = algebraMap Base L ξ * x)
    (bound : Exterior m) {f : L →+* VariableR301PlacePrime.K} {ℓ : VariableR301PlacePrime.Kˣ → ZMod 43}
    (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y)
    (test : LocalTest Ω b u (A m) (a m) f ℓ) : Test m τ u f := by
  rintro _ ⟨w,rfl,hw⟩ nw tw eq
  exact obstruction hm cop b u ext b_s b_j ne uniq nx hx rotate
    (VariableR301UnitTarget.away L) (A m) (fun i => (terms hm i).1)
    (fun i => (terms hm i).2.1) (fun i => (terms hm i).2.2) (a m) (weight hm)
    negative bound add test hw nw tw eq

#print axioms terms
#print axioms weight
#print axioms negative
#print axioms detects

end
end Proofs.Beal.VariableR301UnitObstruction
