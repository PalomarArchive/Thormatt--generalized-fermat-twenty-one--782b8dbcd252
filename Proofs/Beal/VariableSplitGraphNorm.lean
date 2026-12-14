module

public import Proofs.Beal.VariableGraph
public import Proofs.Beal.VariableSplitGraphScale
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # Branch evaluations of the ordinate polynomial after rescaling

Scaling every abscissa by c and the ordinate by β multiplies each
ordinate factor at βr by β. The root multiset has cardinality 14,
so the sign in the norm formula is positive even for repeated roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphNorm
open Polynomial VariableGraph VariableSplitGraphScale
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {k : Type*} [Field k] (l : Type*) [Field l] [Algebra k l] [IsAlgClosed l]
variable {u v p : k[X]} {β c : k}
local notation "i" => algebraMap k l

theorem at_scalar (hu : u.Monic) (du : u.natDegree = 14) (dv : v.natDegree ≤ 13)
    (hc : c ≠ 0)
    (hp : p.map i = ordinatePoly ((scaleRoots u c).map i).roots ((C β * S c⁻¹ v).map i))
    (r : k) :
    p.eval (β*r) = β^14 * resultant u (v-C r) 14 13 := by
  have hc' := (map_ne_zero i).mpr hc
  have hm : i u.leadingCoeff ≠ 0 := by rw [hu.leadingCoeff,map_one];exact one_ne_zero
  have ds : (u.map i).natDegree = 14 := (natDegree_map i).trans du
  have card := (IsAlgClosed.splits (u.map i)).natDegree_eq_card_roots.symm.trans ds
  have gd : ((v-C r).map i).natDegree ≤ 13 := by
    apply natDegree_map_le.trans
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C];omega
  have res := resultant_eq_prod_eval _ _ 13 gd (IsAlgClosed.splits (u.map i))
  rw [ds,(hu.map i).leadingCoeff,one_pow,one_mul] at res
  have ev : (fun x : l => ((C β * S c⁻¹ v).map i).eval (i c*x) - i (β*r)) =
      fun x : l => i β * ((v-C r).map i).eval x := by
    funext x
    rw [Polynomial.map_mul,map_C,eval_mul,eval_C,S,coe_compRingHom_apply,
      Polynomial.map_comp,Polynomial.map_mul,map_C,map_X,eval_comp,eval_mul,
      eval_C,eval_X,map_inv₀,inv_mul_cancel_left₀ hc',Polynomial.map_sub,map_C,
      eval_sub,eval_C,map_mul,mul_sub]
  apply (algebraMap k l).injective
  rw [←eval_map_apply,hp,ordinate_eval,map_scaleRoots u c i hm,
    roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hc'),Multiset.card_map,card,Multiset.map_map,
    show (-1:l)^14=1 by norm_num,one_mul,map_mul i (β^14),map_pow,←resultant_map_map,res]
  simp only [Function.comp_def,ev]
  rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,card]

theorem values (hu : u.Monic) (du : u.natDegree = 14) (dv : v.natDegree ≤ 13)
    (hc : c ≠ 0)
    (hp : p.map i = ordinatePoly ((scaleRoots u c).map i).roots ((C β * S c⁻¹ v).map i)) :
    p.eval β = β^14 * resultant u (v-1) 14 13 ∧
    p.eval (-β) = β^14 * resultant u (v+1) 14 13 := by
  constructor
  · have e := at_scalar l hu du dv hc hp 1
    rw [mul_one,C_1] at e
    exact e
  · have e := at_scalar l hu du dv hc hp (-1)
    rw [mul_neg,mul_one,C_neg,C_1,sub_neg_eq_add] at e
    exact e

#print axioms at_scalar
#print axioms values
end Proofs.Beal.VariableSplitGraphNorm
