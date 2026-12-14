module

public import Proofs.Beal.VariableKernel
public import Proofs.Beal.VariableSplitLocalization
import Mathlib.Tactic

/-! # One more division over a field splitting the branch

Reduce the class downstairs, where the branch is irreducible. Extend
its graph before applying the norm criterion. The auxiliary extension
is then a splitting field of degree prime to q over the new base,
even when the degree of the new base over the old is divisible by q.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPreimage
open Polynomial VariableCover VariableMumford VariableGraph
  VariableFunctionNormTransfer VariableLocalization VariableKernel
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]
  {d : k} [Fact (Irreducible (branchPoly d))]
  [IsDedekindDomain (Cover q d)]
  [IsDedekindDomain (Cover q (algebraMap k L d))]

local notation "i" => algebraMap k L

theorem divide (r : L) (hr : IsPrimitiveRoot r q) (β : L) (hβ : β^2 = i d)
    (P : ClassGroup (Cover q d)) (trivial : signedCharacter q β hβ P = 1) :
    ∃ Q : ClassGroup (Cover q (i d)),
      Q / rotateClass r hr.pow_eq_one Q = classMap q i (d:=d) rfl P := by
  classical
  have dn : d ≠ 0 := by
    intro h
    have root : IsRoot (branchPoly d) 0 := by simp [IsRoot,branchPoly,h]
    have eq := degree_eq_one_of_irreducible_of_root (Fact.out : Irreducible (branchPoly d)) root
    have n : (branchPoly d).natDegree = 1 := natDegree_eq_of_degree_eq_some eq
    rw [branchPoly,natDegree_X_pow_sub_C] at n
    contradiction
  obtain ⟨u,v,mon,deg,_,cn,cv,rfl⟩ := VariableMumford.representative P
  let U := u.map i
  let V := v.map i
  let M := U.SplittingField
  let j := algebraMap L M
  have sp : (u.map (algebraMap k M)).Splits := by
    rw [IsScalarTower.algebraMap_eq k L M]
    simpa only [U,Polynomial.map_map] using SplittingField.splits U
  have s := signed_power M β hβ dn u v mon cv cn sp trivial
  have cv' : U ∣ branchPolynomial q (-(i d)) - V^2 := by
    simpa only [coe_mapRingHom,U,V,Polynomial.map_sub,Polynomial.map_pow,branchPolynomial,
      Polynomial.map_X,map_C,map_neg,Polynomial.map_neg] using map_dvd (mapRingHom i) cv
  have eq : classMap q i (d:=d) rfl (ClassGroup.mk0 (graphIdeal q d u v)) =
      ClassGroup.mk0 (graphIdeal q (i d) U V) := by
    rw [classMap,ClassGroup.map_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext (graph_map i rfl u v))
  rw [eq]
  obtain ⟨p,hp,span,ep⟩ := norm_polynomial M ((map_ne_zero i).mpr dn) U V (mon.map i)
    cv' (SplittingField.splits U)
  apply lift_from_extension (i d) r hr (graphIdeal q (i d) U V) p hp span
    (genus_coprime U (natDegree_map_le.trans deg))
  rw [ep]
  have src : (algebraMap L M).comp i = algebraMap k M :=
    (IsScalarTower.algebraMap_eq k L M).symm
  unfold U V
  rw [Polynomial.map_map,Polynomial.map_map,src]
  exact split_norm_of_ratio _ (j β) _ (hr.map_of_injective j.injective)
    (by rw [←map_pow,hβ]) _ _ (fun _ hx => by
      simpa only [IsScalarTower.algebraMap_apply k L M] using root_condition M u v mon cv cn hx) s

#print axioms divide
end
end Proofs.Beal.VariableSplitPreimage
