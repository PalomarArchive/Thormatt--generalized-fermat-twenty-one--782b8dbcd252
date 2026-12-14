module

public import Proofs.Beal.VariableSplitWittDescend
public import Proofs.Beal.VariableSplitWittTame
public import Proofs.Beal.VariableSplitDefectInflate
import Mathlib.Tactic

/-! # Fixed points of coefficient Frobenius in the full Witt cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittGal
open Polynomial VariableWitt VariableAmbient VariableSplitWittInclude
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K 29] [CharP L 29]

local notation "F" => ZMod 29
local notation "φ" => frobenius L 29

theorem map_poly (i : K →+* L) (p : (U 29 K)[X]) :
    VariableSplitWittInclude.ext i (AdjoinRoot.mk (phi 29 K) p) =
      AdjoinRoot.mk (phi 29 L) (p.map (frac i)) := by
  have h : (VariableSplitWittInclude.ext i).comp (AdjoinRoot.mk (phi 29 K)) =
      (AdjoinRoot.mk (phi 29 L)).comp (mapRingHom (frac i)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,coe_mapRingHom,map_C]
      exact VariableSplitWittInclude.base _ _
    · simp only [RingHom.comp_apply,coe_mapRingHom,map_X]
      exact VariableSplitWittInclude.root _
  exact DFunLike.congr_fun h p

variable (i : F →+* L)

theorem poly_descend (p : (U 29 L)[X]) (e : p.map (frac φ) = p) :
    ∃ q : (U 29 F)[X], q.map (frac i) = p := by
  have h (n : ℕ) : ∃ a : U 29 F, frac i a = p.coeff n := by
    apply VariableSplitWittDescend.descend i
    rw [←coeff_map,e]
  choose a ha using h
  refine ⟨∑ n ∈ Finset.range (p.natDegree+1), C (a n)*X^n,?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,ha]
  exact p.as_sum_range_C_mul_X_pow.symm

theorem fixed (x : T 29 F) :
    VariableSplitWittInclude.ext φ (VariableSplitWittInclude.ext i x) =
      VariableSplitWittInclude.ext i x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [map_poly,map_poly,map_map,show (frac φ).comp (frac i) = frac i from
      RingHom.ext (VariableSplitWittDescend.fixed_frac i)]

theorem descend (z : T 29 L) (e : VariableSplitWittInclude.ext φ z=z) :
    ∃ x : T 29 F, VariableSplitWittInclude.ext i x=z := by
  obtain ⟨p,hp,rfl⟩ := (AdjoinRoot.powerBasis (cyclotomic_ne_zero 29 (U 29 L))).exists_eq_aeval z
  rw [AdjoinRoot.powerBasis_dim] at hp
  rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.aeval_eq] at e ⊢
  rw [map_poly] at e
  have eq : p.map (frac φ) = p := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.mp e)
    exact natDegree_sub_le _ _ |>.trans_lt (max_lt (natDegree_map_le.trans_lt hp) hp)
  obtain ⟨q,rfl⟩ := poly_descend i p eq
  exact ⟨AdjoinRoot.mk (phi 29 F) q,map_poly i q⟩

theorem descent : VariableSplitDefectInflate.Descends (VariableSplitWittInclude.ext i)
    (VariableSplitWittTame.tame L) := by
  intro z h
  apply descend i z
  exact h (action (frobeniusEquiv L 29)) (fixed i) fun x =>
    (VariableSplitWittTame.natural φ x).symm

#print axioms descend
#print axioms descent

end
end Proofs.Beal.VariableSplitWittGal
