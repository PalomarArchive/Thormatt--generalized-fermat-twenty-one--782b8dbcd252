module

public import Proofs.Beal.VariableSplitDepthWitt
public import Proofs.Beal.VariableSplitLocalization
import Mathlib.Tactic

/-! # The depth profile of one global division point at each split place

Specialize a common global class to an enlarged Witt ring. Its local
division depth and terminal digit come from the original global point.
We carry the rotation and the signed character along the same embedding.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthProfile
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableCusp VariableCover VariableSplitThirdChain
open VariableAwayAssembly (f real)
open VariableAwayJointDisk (curve beta beta_square)
open VariableSplitWitt (TestAt)
open VariableSplitWittDisk
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {7*29} ℚ E]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range 7 29) (hv : IsPrimitiveRoot v 7) (br : Branch)
    (odd : Odd 29) {M : Type*} [Field M] [Finite M] [CharP M 29]

include h odd in
theorem local_dedekind {x : M} (hx : IsPrimitiveRoot x 7) :
    IsDedekindDomain (Cover 29 (localCurve 7 29 br x)) := by
  exact cover_dedekind 29 fun hz =>
    pow_ne_zero 2 (localNe h br odd hx) ((localSquare h br odd hx).trans hz)

local notation "d₀" => curve E h hv br
local notation "λ₁" => D (rotateClass (d:=d₀) (VariableAwayFields.r E h)
    (IsPrimitiveRoot.pow_eq_one (VariableAwayFields.primitive E h)))

variable {i : ZMod 29 →+* M} (solves : VariableSplitSamples.Solves 29 i)
    {w : ZMod 29} (hw : IsPrimitiveRoot w 7)
    [Fact (Irreducible (branchPoly (curve E h hv br)))]
    [IsDedekindDomain (Cover 29 (curve E h hv br))]
    [IsDedekindDomain (Cover 29 (localCurve 7 29 br (i w)))]
    {a b : ℤ} {U U₀ : Option (F B × F B)}

local notation "hi" => IsPrimitiveRoot.map_of_injective hw (RingHom.injective i)
local notation "G" => ClassGroup (Cover 29 (localCurve 7 29 br (i w)))
local notation "λ₂" => D (rotateClass (d:=localCurve 7 29 br (i w)) (ξ 29 M)
    (IsPrimitiveRoot.pow_eq_one (ξ_primitive 29 M)))
local notation "χ₀" => χ h br odd hi
local notation "T₀" => VariableSplitAssembly.generator h br odd hi
local notation "loc" => classMap 29 (baseMap E h hi) (curve_map E h hv br odd hi)

include solves in
theorem profile (global : Global hv 29 a b br U U₀)
    {β : E} (hb : β^2=algebraMap (VariableAwayFields.k E h) E d₀)
    (be : beta E h hv br=β)
    (n : ℕ) (P : ClassGroup (Cover 29 d₀))
    (eq : λ₁^[n] P = globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2) :
    χ₀ (loc P) = powerMap 29 (f E h hi) (signedCharacter 29 β hb P) ∧
    ∃ A : G, λ₂^[n] (loc P) = A^(29^(br.depth 29 a b):ℕ) ∧
      (TestAt h br odd hw → ∀ j : ℤ, χ₀ A ≠ (χ₀ T₀)^j) := by
  constructor
  · apply VariableSplitLocalization.signed_character_map 29 (baseMap E h hi)
      (curve_map E h hv br odd hi) (f E h hi) rfl β hb
      (localSquare h br odd hi) (localNe h br odd hi)
    rw [←be,sign]
  obtain ⟨A,root,_,test⟩ := VariableSplitAssembly.division E h hv br odd hw solves global
  refine ⟨A,?_,test⟩
  rw [←VariableSplitDepthLocal.transport (ξ 29 M) (ξ_primitive 29 M)
    (baseMap E h hi) (curve_map E h hv br odd hi) (VariableAwayFields.primitive E h)
    (VariableAwayAssembly.f_xi E h hi),eq]
  exact root

#print axioms local_dedekind
#print axioms profile
end
end Proofs.Beal.VariableSplitDepthProfile
