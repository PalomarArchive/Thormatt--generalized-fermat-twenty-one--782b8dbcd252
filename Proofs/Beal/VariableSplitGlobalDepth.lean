module

public import Proofs.Beal.VariableSplitGlobalSign
public import Proofs.Beal.VariableSplitGlobalWeight
public import Proofs.Beal.VariableSplitGlobalKernel
import Mathlib.Tactic

/-! # Global obstruction at interior and terminal depths

Each division point gives an inverted virtual class of known tame
weight. Interior local information puts it on the exceptional line.
At terminal depth its weight alone forces the class to vanish.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalDepth
open Polynomial VariableR203OrbitUnits VariableR203Kernel VariableSplitCentered
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitKummer
open VariableSplitGlobalVirtual VariableSplitGlobalKernel
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 5500

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {k : Type*} [Field k] [Algebra k E] {d : k}
    [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover 29 d)]
    [IsDedekindDomain (Cover 29 (algebraMap k E d))]
    (r : k) (hr : IsPrimitiveRoot r 29) (β : E) (hb : β^2=algebraMap k E d)
    (ne : β ≠ 0) (good : VariableSplitGoodAway.Good β)
    (s : k →+* k) (sd : s d = d) (sr : s r = r^2)
    (σ : E ≃+* E) (hs : σ generator = generator^176)
    (sq : σ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp s) (sb : σ β = β)
    (j : E ≃+* E) (hj : j generator = generator^146)
    (ji : j.toRingHom.comp (algebraMap k E) = algebraMap k E) (jb : j β = -β)
    (n : ℕ) (P : ClassGroup (Cover 29 d))
    (fixed : classMap 29 s sd ((D (rotateClass r hr.pow_eq_one))^[n] P) =
      (D (rotateClass r hr.pow_eq_one))^[n] P)

local notation "χ" => signedCharacter 29 β hb

include ne good sr hs sq sb hj ji jb fixed

theorem candidate : Candidate σ n (χ P) := by
  refine VariableSplitGlobalVirtual.candidate hj hs ?_ ?_ ?_
  · exact VariableSplitGlobalWeight.weight r hr β hb s sd sr σ.toRingHom sq sb n P fixed
  · exact VariableSplitGlobalSign.inverted β hb ne j.toRingHom ji jb P
  · exact fun _ e => VariableSplitGlobalSign.away β hb ne good P e

local notation "hyp" => candidate r hr β hb ne good s sd sr σ hs sq sb j hj ji jb n P fixed

theorem terminal (m : ℕ) (e : n = 28*m) : χ P = 1 :=
  VariableSplitGlobalCompare.endpoint hyp m e

theorem interior (loc : Local σ (χ P)) {m : ℕ} (lt : n < 28*m) (nz : χ P ≠ 1) :
    OnLine (χ P) ∧ n%28 = 9 ∧ n+19 ≤ 28*m := by
  have h := hyp
  have e := of_local h loc
  exact ⟨e,depth h e nz,gap h e nz lt⟩

theorem exceptional (L : Type*) [Field L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]
    (loc : Local σ (χ P)) {m : ℕ} (lt : n < 28*m) (nz : χ P ≠ 1) :
    powerMap 29 (algebraMap E L) (χ P) = 1 ∧ n+19 ≤ 28*m := by
  have h := hyp
  have e := of_local h loc
  exact ⟨dies L e,gap h e nz lt⟩

#print axioms candidate
#print axioms terminal
#print axioms interior
#print axioms exceptional
end
end Proofs.Beal.VariableSplitGlobalDepth
