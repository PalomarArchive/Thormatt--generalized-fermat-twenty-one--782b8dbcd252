module

public import Proofs.Beal.VariableOrbitWittDescend
import Mathlib.Tactic

/-! # Fixed points of coefficient Frobenius in the full Witt cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWittGal
open Polynomial VariableWitt VariableAmbient VariableOrbitWittInclude
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable (q : ℕ) [Fact q.Prime]
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K q] [CharP L q]

local notation "F" => ZMod q
local notation "φ" => frobenius L q

theorem map_poly (i : K →+* L) (p : (U q K)[X]) :
    VariableOrbitWittInclude.ext q i (AdjoinRoot.mk (phi q K) p) =
      AdjoinRoot.mk (phi q L) (p.map (frac q i)) := by
  have h : (VariableOrbitWittInclude.ext q i).comp (AdjoinRoot.mk (phi q K)) =
      (AdjoinRoot.mk (phi q L)).comp (mapRingHom (frac q i)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,coe_mapRingHom,map_C]
      exact VariableOrbitWittInclude.base q _ _
    · simp only [RingHom.comp_apply,coe_mapRingHom,map_X]
      exact VariableOrbitWittInclude.root q _
  exact DFunLike.congr_fun h p

variable (i : ZMod q →+* L)

theorem poly_descend (p : (U q L)[X]) (e : p.map (frac q φ) = p) :
    ∃ P : (U q F)[X], P.map (frac q i) = p := by
  have h (n : ℕ) : ∃ a : U q F, frac q i a = p.coeff n := by
    apply VariableOrbitWittDescend.descend q i
    rw [←coeff_map,e]
  choose a ha using h
  refine ⟨∑ n ∈ Finset.range (p.natDegree+1), C (a n)*X^n,?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,ha]
  exact p.as_sum_range_C_mul_X_pow.symm

theorem fixed (x : T q F) :
    VariableOrbitWittInclude.ext q φ (VariableOrbitWittInclude.ext q i x) =
      VariableOrbitWittInclude.ext q i x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [map_poly,map_poly,map_map,show (frac q φ).comp (frac q i) = frac q i from
      RingHom.ext (VariableOrbitWittDescend.fixed_frac q i)]

theorem descend (z : T q L) (e : VariableOrbitWittInclude.ext q φ z=z) :
    ∃ x : T q F, VariableOrbitWittInclude.ext q i x=z := by
  obtain ⟨p,hp,rfl⟩ := (AdjoinRoot.powerBasis (cyclotomic_ne_zero q (U q L))).exists_eq_aeval z
  rw [AdjoinRoot.powerBasis_dim] at hp
  rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.aeval_eq] at e ⊢
  rw [map_poly] at e
  have eq : p.map (frac q φ) = p := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.mp e)
    exact natDegree_sub_le _ _ |>.trans_lt (max_lt (natDegree_map_le.trans_lt hp) hp)
  obtain ⟨P,rfl⟩ := poly_descend q i p eq
  exact ⟨AdjoinRoot.mk (phi q F) P,map_poly q i P⟩

#print axioms fixed
#print axioms descend

end
end Proofs.Beal.VariableOrbitWittGal
