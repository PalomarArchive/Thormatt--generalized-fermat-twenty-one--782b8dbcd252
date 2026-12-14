module

public import Proofs.Beal.VariableR301PlaceScalar
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! # The chosen 43rd root generates the entire split completion -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceImage
open VariableR301PlacePrime VariableR301PlaceTame
open VariableR301PlacePadic VariableR301PlaceScalar VariableR301PlaceUniformizer
open IntermediateField
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

local notation "generator" => VariableOrbitUnits.generator 301
local notation "generator_primitive" => VariableOrbitUnits.generator_primitive 301

theorem generator_eq : ι generator = w * χ^37 := by
  change ι generator = ι (generator^43) * (ι (generator^7))^37
  rw [←map_pow,←map_mul,←pow_mul,←pow_add]
  apply congrArg ι
  exact (pow_one generator).symm.trans
    (pow_eq_pow_of_modEq (show Nat.ModEq 301 1 (43+7*37) by decide) (generator_primitive).pow_eq_one)

/-- The scalar field contains the seventh root. Together with χ it
contains the global generator and hence the entire dense subfield. -/
theorem dense_mem (S : Subfield K) (hs : ∀ a, j a ∈ S) (hχ : χ ∈ S)
    (x : E) : ι x ∈ S := by
  have hw : w ∈ S := by rw [←base_Z,base_eq]; exact hs _
  have hg : ι generator ∈ S := by rw [generator_eq]; exact S.mul_mem hw (S.pow_mem hχ _)
  have hx : x ∈ Algebra.adjoin ℚ ({generator} : Set E) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top generator_primitive]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem a ha => obtain rfl : a = generator := ha; exact hg
  | algebraMap r =>
    change ι (r:E) ∈ S
    rw [map_ratCast,←map_ratCast j]
    exact hs _
  | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb

/-- The simple extension is finite dimensional over the complete scalar
field, hence closed. The dense subfield forces equality. -/
theorem whole (S : Subfield K) (hs : ∀ a, j a ∈ S) (hχ : χ ∈ S) (x : K) : x ∈ S := by
  let : Algebra ℚ_[43] K := j.toAlgebra
  let : ContinuousSMul ℚ_[43] K :=
    ⟨show Continuous (fun p : ℚ_[43] × K => j p.1 * p.2) from
      (cont_j.comp continuous_fst).mul continuous_snd⟩
  let D := IntermediateField.adjoin ℚ_[43] ({χ}:Set K)
  have dχ : χ ∈ D := mem_adjoin_simple_self _ _
  have h : IsIntegral ℚ_[43] χ := by
    refine ⟨Polynomial.cyclotomic 43 _,Polynomial.cyclotomic.monic _ _,?_⟩
    rw [Polynomial.eval₂_eq_eval_map,Polynomial.map_cyclotomic]
    exact prim.isRoot_cyclotomic (by decide)
  let : FiniteDimensional ℚ_[43] D.toSubalgebra.toSubmodule :=
    IntermediateField.adjoin.finiteDimensional h
  have hc : IsClosed (D : Set K) := D.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have dense : DenseRange ι := place.denseRange_algebraMap E
  have hd : x ∈ D := dense.induction_on (p:=fun y => y ∈ D) x hc
    (dense_mem D.toSubfield D.algebraMap_mem dχ)
  have le : D ≤ S.toIntermediateField (K:=ℚ_[43]) hs := adjoin_simple_le_iff.mpr hχ
  exact le hd

#print axioms dense_mem
#print axioms whole

end
end Proofs.Beal.VariableR301PlaceImage
