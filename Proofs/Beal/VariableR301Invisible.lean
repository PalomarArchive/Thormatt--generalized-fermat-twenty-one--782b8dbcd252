module

public import Proofs.Beal.VariableOrbitInvisiblePair
public import Proofs.Beal.VariableOrbitRelativeFlat
public import Proofs.Beal.VariableR301Detect
public import Proofs.Beal.VariableR301Local
import Mathlib.Tactic

/-! # All invisible virtual classes at conductor 301 lie on two unit lines -/

@[expose] public section
namespace Proofs.Beal.VariableR301Invisible
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableDetection VariableLocalization
open VariableExclusion (Admissible powerClass)
open VariableOrbitInvisible (Invisible)
open VariableOrbitInvisiblePair (Regular)
open VariableR301Jacobi (A nonzero)
open VariableR301JacobiClass (witness local_nonunit)
open VariableR301JacobiEigen (first second)
open VariableR301Local (line)
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Odd 43) := ⟨by decide⟩
variable {j σ : E 301 ≃+* E 301} {x : (E 301)ˣ}

theorem regular (k : ℕ) (hk : k=6 ∨ k=8) : Regular 43 (A k) := by
  have e := VariableR301Jacobi.anti k hk
  rw [←pow_mul] at e
  intro R _ φ h
  exact Regular.of_pair (q:=43) (ℓ:=3011) e (by decide) (by decide) φ h

theorem unit (hs : σ (generator 301) = generator 301^218)
    (good : Admissible 43 j x) (inv : Invisible 43 (powerClass 43 x)) :
    ∃ u : U 301, powerClass 43 x = powerClass 43 (asUnit (E 301) u) := by
  have l : 6=6 ∨ 6=8 := Or.inl rfl
  have r : 8=6 ∨ 8=8 := Or.inr rfl
  obtain ⟨I,hI,nI⟩ := witness 6 l
  obtain ⟨J,hJ,nJ⟩ := witness 8 r
  let a := Units.mk0 (A 6:E 301) (by exact_mod_cast nonzero 6 l)
  let b := Units.mk0 (A 8:E 301) (by exact_mod_cast nonzero 8 r)
  obtain ⟨t,ht⟩ := first σ hs
  obtain ⟨s,hb⟩ := second σ hs
  obtain ⟨k,m,hk,hm,u,eq⟩ := VariableOrbitPrincipalPair.decompose_class
    VariableR301ClassNumber.valuation.2 (nonzero 6 l) hI nI (nonzero 8 r) hJ nJ σ
    (d:=21) (e:=31) ⟨1,t,by simpa using ht⟩ ⟨1,s,by simpa using hb⟩
    (by decide) (a:=a) (b:=b) rfl rfl good
  exact ⟨u,VariableOrbitInvisiblePair.remove (a:=a) (b:=b) (A:=A 6) (B:=A 8) rfl rfl
    (regular 6 l) (regular 8 r) (local_nonunit 6 l) (local_nonunit 8 r) σ
    (first σ hs) (second σ hs) (by decide) inv hk hm u eq⟩

theorem kernel (hj : j (generator 301) = generator 301^216)
    (hs : σ (generator 301) = generator 301^218)
    (good : Admissible 43 j x) (inv : Invisible 43 (powerClass 43 x)) :
    ∃ a b : ZMod 43, powerClass 43 x = line 7 ^ a.val * line 9 ^ b.val := by
  obtain ⟨u,hu⟩ := unit hs good inv
  obtain ⟨v,hv,flat⟩ := VariableOrbitRelativeFlat.relative good inv hu
  rw [hv]
  exact VariableR301Local.kernel hj v flat

#print axioms regular
#print axioms unit
#print axioms kernel

end
end Proofs.Beal.VariableR301Invisible
