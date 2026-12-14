module

public import Proofs.Beal.VariableSplitPlaceData
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Tactic

/-! # Rational depths on algebraic extensions by the spectral norm -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceClosure
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceOrder VariableSplitPlaceData
open VariableSplitPlaceUniformizer VariableSplitFiltrationStep WithZero
open scoped Valued
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

open MonoidWithZeroHom WithZeroMulInt
local instance rank : Valuation.RankOne V where
  hom' := (toNNReal (by norm_num : (2:NNReal) ≠ 0)).comp ValueGroup₀.embedding
  strictMono' := (toNNReal_strictMono (by norm_num : (1:NNReal)<2)).comp ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := ⟨π,V.ne_zero_iff.mpr data.uniform_ne,((small _).mp uniform.ge).ne⟩

def size : WithTop ℚ → ℝ := WithTop.recTopCoe 0 (fun a => ‖π‖ ^ (a:ℝ))

theorem pos : 0 < ‖π‖ := norm_pos_iff.mpr data.uniform_ne
theorem lt : ‖π‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr ((small _).mp uniform.ge)

theorem coe (a : ℚ) : size a = ‖π‖ ^ (a:ℝ) := rfl
theorem top : size ⊤ = 0 := rfl

theorem strict : StrictAnti size := by
  intro a b h
  cases a with
  | top => exact (not_top_lt h).elim
  | coe a =>
    cases b with
    | top => exact Real.rpow_pos_of_pos pos _
    | coe b =>
      rw [coe,coe]
      exact Real.rpow_lt_rpow_of_exponent_gt pos lt (by exact_mod_cast WithTop.coe_lt_coe.mp h)

theorem add (a b : WithTop ℚ) : size (a+b) = size a * size b := by
  cases a with
  | top => simp [top]
  | coe a =>
    cases b with
    | top => simp [top]
    | coe b => rw [←WithTop.coe_add,coe,coe,coe,Rat.cast_add,Real.rpow_add pos]

theorem base (x : K) : size (WithTop.map (fun n : ℤ => (n:ℚ)) (data.v x)) = ‖x‖ := by
  by_cases hx : x=0
  · rw [hx,data.v.map_zero,WithTop.map_top,top,norm_zero]
  obtain ⟨n,u,hu,rfl⟩ := factor data hx
  have un : ‖u‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr ((unit _).mp hu)
  rw [data.v.map_mul,value,show data.v u = 0 from hu,add_zero,WithTop.map_coe,coe,
    Rat.cast_intCast,Real.rpow_intCast,norm_mul,norm_zpow,un,mul_one]
  rfl

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem rational (x : Ω) : ∃ a : WithTop ℚ, size a = spectralNorm K Ω x := by
  by_cases hx : x=0
  · exact ⟨⊤,by rw [hx,spectralNorm_zero,top]⟩
  let p := minpoly K x
  have hp : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx
  obtain ⟨n,u,hu,e⟩ := factor data hp
  have un : ‖u‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr ((unit _).mp hu)
  refine ⟨↑((n:ℚ)*(1/(p.natDegree:ℚ))),?_⟩
  rw [coe,Rat.cast_mul,Rat.cast_intCast,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
    Real.rpow_mul pos.le,Real.rpow_intCast,spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  change _ = ‖p.coeff 0‖ ^ (1/(p.natDegree:ℝ))
  rw [e,norm_mul,norm_zpow,un,mul_one]
  rfl

#print axioms base
#print axioms rational

end
end Proofs.Beal.VariableSplitPlaceClosure
