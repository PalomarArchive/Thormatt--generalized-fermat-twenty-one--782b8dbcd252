module

public import Proofs.Beal.VariableSplitDepthSpectrum
public import Proofs.Beal.VariableSplitDepthDigits
public import Proofs.Beal.VariableSplitThirdAmbient
public import Proofs.Beal.VariableSplitWittTame
import Mathlib.Tactic

/-! # The three depth restrictions in the actual Witt extensions

For the interior weight dichotomy the shift may be zero. For a double
division or the endpoint test only the two verified shifts are needed.
The rotation is the image of the distinguished 29th root.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthWitt
open NumberField VariableWitt VariableAmbient VariableCover VariableLocalization
  VariableSplitThirdChain VariableSplitWitt VariableSplitWittDisk VariableCusp
  VariableSplitDepthLocal VariableSplitDefectLocal
open VariableSplitWittTame (tame)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7500

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [Finite L] [CharP L 29] {w : L}
    (h : VariableAwayFields.Range 7 29) (br : Branch) (odd : Odd 29)
    (hw : IsPrimitiveRoot w 7) [IsDedekindDomain (Cover 29 (localCurve 7 29 br w))]

local notation "G" => ClassGroup (Cover 29 (localCurve 7 29 br w))
local notation "λ₀" => D (rotateClass (d:=localCurve 7 29 br w) (ξ 29 L)
    (IsPrimitiveRoot.pow_eq_one (ξ_primitive 29 L)))
local notation "χ₀" => χ h br odd hw
local notation "T₀" => VariableSplitAssembly.generator h br odd hw
local notation "σ" => RingEquiv.toRingHom (tame L)

theorem interior (P A : G) {j m : ℕ} (gap : j < 28*m)
    (root : λ₀^[j] P=A^(29^m:ℕ)) :
    powerMap 29 σ (χ₀ P)=χ₀ P ∨ powerMap 29 σ (χ₀ P)=χ₀ P ^ 22 := by
  apply VariableSplitDepthSpectrum.interior (ξ 29 L) (ξ_primitive 29 L)
    (localSquare h br odd hw) (localNe h br odd hw) σ P A gap root
  exact VariableSplitThirdAmbient.dichotomy (ξ 29 L) (ξ_primitive 29 L)
    (localSquare h br odd hw) (localNe h br odd hw) σ (VariableSplitWittTame.fixed _)
    (VariableSplitWittTame.fixed _) (VariableSplitWittTame.root L) j

theorem twice (hs : Shift h br odd hw) (P A : G) {j m : ℕ}
    (gap : j+2 ≤ 28*m) (root : λ₀^[j] P=A^(29^m:ℕ)) (triv : χ₀ P=1) :
    ∃ Y : G, P=λ₀ (λ₀ Y) :=
  VariableSplitDepthLocal.twice (ξ 29 L) (ξ_primitive 29 L)
    (localSquare h br odd hw) (localNe h br odd hw) (VariableSplitAssembly.nonzero h br odd hw hs)
    P A gap root triv

theorem double {U : Type*} [Field U] {c r : U} [IsDedekindDomain (Cover 29 c)]
    (f : U →+* T 29 L) (fe : f c=localCurve 7 29 br w) (hr : IsPrimitiveRoot r 29)
    (fr : f r=ξ 29 L) (hs : Shift h br odd hw) (P : ClassGroup (Cover 29 c)) (A : G)
    {j m : ℕ} (gap : j+2 ≤ 28*m)
    (root : λ₀^[j] (classMap 29 f fe P)=A^(29^m:ℕ)) (triv : χ₀ (classMap 29 f fe P)=1) :
    DoubleAt f fe r hr P := by
  obtain ⟨Y,e⟩ := twice h br odd hw hs _ A gap root triv
  refine ⟨Y,?_⟩
  dsimp only
  simpa only [fr] using e

theorem endpoint (hs : Shift h br odd hw) (P A : G) {m : ℕ}
    (root : λ₀^[28*m] P=A^(29^m:ℕ)) (triv : χ₀ P=1)
    (out : ∀ n : ℤ, χ₀ A ≠ (χ₀ T₀)^n) : False := by
  obtain ⟨n,e⟩ := VariableSplitDepthSpectrum.endpoint (ξ 29 L) (ξ_primitive 29 L)
    (localSquare h br odd hw) (localNe h br odd hw) (VariableSplitAssembly.nonzero h br odd hw hs)
    P A root triv
  exact out n e

#print axioms interior
#print axioms double
#print axioms endpoint
end
end Proofs.Beal.VariableSplitDepthWitt
