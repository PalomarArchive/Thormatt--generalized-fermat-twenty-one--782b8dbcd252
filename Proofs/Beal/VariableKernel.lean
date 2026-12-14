module

public import Proofs.Beal.VariableGraph
public import Proofs.Beal.VariableFunctionNormTransfer
public import Proofs.Beal.FortyOneSplitSymbol
public import Proofs.Beal.VariableFixed
import Mathlib.Tactic

/-! # Exactness of the signed character in variable odd prime degree

After adjoining a branch ordinate, a reduced graph representative splits
over a field of degree prime to q. Its signed ratio supplies a norm via
the Kummer symbol. Transfer and cyclic ideal descent give division over
the ground field. A trivial fixed subgroup gives uniqueness.
-/

@[expose] public section
namespace Proofs.Beal.VariableKernel
open Polynomial VariableCover VariableMumford VariableGraph VariableFunctionNormTransfer
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

section Split

variable {L : Type*} [Field L]
local notation "R" => RatFunc L
local notation "f" => (RatFunc.C : L →+* RatFunc L)

private def constUnit (x : L) : (RatFunc L)ˣ := by
  classical
  exact if h : x ≠ 0 then Units.mk0 (f x) ((map_ne_zero f).mpr h) else 1

private theorem const_val {x : L} (h : x ≠ 0) : (constUnit x : R) = f x := by
  simp [constUnit,h]

private def line (b : L) : (RatFunc L)ˣ :=
  Units.mk0 (RatFunc.X - f b) (by
    simpa only [map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
      using RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b))

private theorem line_val (b : L) : (line b : R) = RatFunc.X - f b := rfl

private theorem product (s : Multiset L) (g : L → L) (n : ∀ i ∈ s, g i ≠ 0) :
    ((s.map (fun i => constUnit (g i))).prod : R) = f (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Units.val_mul, map_mul]
    rw [const_val (n i (Multiset.mem_cons_self ..)),ih fun j hj =>
      n j (Multiset.mem_cons_of_mem hj)]

private theorem line_product (s : Multiset L) (v : L[X]) :
    ((s.map (fun x => line (v.eval x))).prod : R) =
      algebraMap L[X] R (ordinatePoly s v) := by
  induction s using Multiset.induction_on with
  | empty => simp [ordinatePoly]
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Units.val_mul, line_val, ih,
      ordinatePoly,map_mul,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]

theorem split_norm_of_ratio [CharZero L] (d e r : L) (hr : IsPrimitiveRoot r q) (he : e^2 = d)
    (s : Multiset L) (v : L[X])
    (curve : ∀ x ∈ s, x ≠ 0 ∧ x^q = (v.eval x)^2-d)
    (ratio : ∃ w : L, w^q = (s.map (fun x => v.eval x-e)).prod /
      (s.map (fun x => v.eval x+e)).prod) :
    HasNorm q d (algebraMap L[X] R (ordinatePoly s v)) := by
  let A := line e
  let B := line (-e)
  let a (x : L) := constUnit (v.eval x-e)
  let c (x : L) := constUnit (v.eval x+e)
  let t (x : L) := line (v.eval x)
  have ab : (A : R)*(B : R) = radicand d := by
    rw [show A = line e from rfl,show B = line (-e) from rfl,line_val,line_val,map_neg,
      radicand,← he,map_pow]
    ring
  have factor (x : L) (hx : x ∈ s) :
      (v.eval x-e)*(v.eval x+e) = x^q := by rw [(curve x hx).2,← he]; ring
  have nz (x : L) (hx : x ∈ s) : v.eval x-e ≠ 0 ∧ v.eval x+e ≠ 0 :=
    mul_ne_zero_iff.mp ((factor x hx).symm ▸ pow_ne_zero q (curve x hx).1)
  have rel : ∀ x ∈ s, (t x : R) = (A : R) - (a x : R) ∧
      (t x : R) = (B : R) - (c x : R) ∧ (∃ y : Rˣ, a x * c x = y^q) := by
    intro x hx
    obtain ⟨na,nc⟩ := nz x hx
    refine ⟨?_,?_,constUnit x,?_⟩
    · simp only [t,A,a,line_val,const_val na,map_sub]; ring
    · simp only [t,B,c,line_val,const_val nc,map_add,map_neg]; ring
    · apply Units.ext
      rw [Units.val_mul,Units.val_pow_eq_pow_val,const_val (curve x hx).1]
      simp only [a,c,const_val na,const_val nc,← map_mul,factor x hx,map_pow]
  have witness : ∃ u : Rˣ, (s.map a).prod / (s.map c).prod = u^q := by
    obtain ⟨w,hw⟩ := ratio
    have pw : (((s.map a).prod / (s.map c).prod : Rˣ) : R) = f w ^ q := by
      rw [Units.val_div_eq_div_val,← map_pow,hw,map_div₀]
      exact congrArg₂ (· / ·) (product s _ fun x hx => (nz x hx).1)
        (product s _ fun x hx => (nz x hx).2)
    have nw : w ≠ 0 := by
      intro z
      apply ((s.map a).prod / (s.map c).prod).ne_zero
      rw [pw,z,map_zero,zero_pow (NeZero.ne q)]
    exact ⟨constUnit w,Units.ext (by rw [pw,Units.val_pow_eq_pow_val,const_val nw])⟩
  have hi : Irreducible (X^q-C ((A : R)*(B : R))) := by
    rw [ab]; exact radicand_irreducible q d
  have norm := FortyOneSplitSymbol.norm_of_ratio (hr.map_of_injective (RatFunc.C : L →+* R).injective)
    (Fact.out : Odd q) A B hi s a c t rel witness
  dsimp only [t] at norm
  rw [ab,line_product] at norm
  exact norm

end Split

theorem classes_exponent {q : ℕ} {T : Type*} [Field T] (v : PowerClasses q T) : v^q = 1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (powers q T) v
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

theorem signed_isogeny {k T : Type*} [Field k] [Field T] [Algebra k T]
    {q : ℕ} [NeZero q] [Fact (Odd q)] {d : k}
    [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
    (r : k) (hr : IsPrimitiveRoot r q) (B : T) (hB : B^2 = algebraMap k T d)
    (P : ClassGroup (Cover q d)) :
    signedCharacter q B hB (P / rotateClass r hr.pow_eq_one P) = 1 := by
  let v := signedCharacter q B hB (P / rotateClass r hr.pow_eq_one P)
  have half : v^(q/2+1) = 1 := character_isogeny B hB r hr.pow_eq_one P
  have deg : (q/2+1)*2 = q+1 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd q)
    omega
  calc
    v = v^q * v := by rw [classes_exponent]; exact (one_mul v).symm
    _ = (v^(q/2+1))^2 := by rw [← pow_mul, deg, pow_succ]
    _ = 1 := by rw [half, one_pow]

section Descent
variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]

variable {k T : Type*} [Field k] [Field T] [CharZero T]
  [Algebra k T] [FiniteDimensional k T] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]

/-- Division in the original affine class group, with no extension of
constants in the conclusion. The auxiliary field T can be any finite
extension of degree prime to q containing a branch point. -/
theorem divide (r : k) (hr : IsPrimitiveRoot r q) (β : T) (hβ : β^2 = algebraMap k T d)
    (cop : (Module.finrank k T).Coprime q) (P : ClassGroup (Cover q d))
    (trivial : signedCharacter q β hβ P = 1) :
    ∃ Q : ClassGroup (Cover q d), Q / rotateClass r hr.pow_eq_one Q = P := by
  classical
  have dn : d ≠ 0 := by
    intro h
    have root : IsRoot (branchPoly d) 0 := by simp [IsRoot,branchPoly,h]
    have eq := degree_eq_one_of_irreducible_of_root (Fact.out : Irreducible (branchPoly d)) root
    have n : (branchPoly d).natDegree = 1 := natDegree_eq_of_degree_eq_some eq
    rw [branchPoly,natDegree_X_pow_sub_C] at n
    contradiction
  obtain ⟨u,v,mon,deg,_,cn,cv,rfl⟩ := VariableMumford.representative P
  let U := u.map (algebraMap k T)
  let L := U.SplittingField
  let : SMul k L := Algebra.toSMul
  let : Module k L := Algebra.toModule
  let : FiniteDimensional k L := Module.Finite.trans T L
  have degree : (Module.finrank k L).Coprime q := by
    rw [← Module.finrank_mul_finrank k T L,Nat.coprime_mul_iff_left]
    exact ⟨cop, genus_coprime U (natDegree_map_le.trans deg)⟩
  have sp : (u.map (algebraMap k L)).Splits := by
    rw [IsScalarTower.algebraMap_eq k T L]
    simpa only [U,Polynomial.map_map] using SplittingField.splits U
  obtain ⟨p,hp,span,eq⟩ := norm_polynomial L dn u v mon cv sp
  apply lift_from_extension d r hr (graphIdeal q d u v) p hp span degree
  rw [eq]
  exact split_norm_of_ratio _ (algebraMap T L β) _ (hr.map_of_injective (algebraMap k L).injective)
    (by rw [← map_pow,hβ,← IsScalarTower.algebraMap_apply]) _ _
    (fun _ hx => root_condition L u v mon cv cn hx)
    (signed_power L β hβ dn u v mon cv cn sp trivial)

/-- Exactness, with uniqueness furnished by the absence of fixed classes. -/
theorem kernel (r : k) (hr : IsPrimitiveRoot r q) (β : T) (hβ : β^2 = algebraMap k T d)
    (cop : (Module.finrank k T).Coprime q) (P : ClassGroup (Cover q d)) :
    signedCharacter q β hβ P = 1 ↔
      ∃! Q : ClassGroup (Cover q d), Q / rotateClass r hr.pow_eq_one Q = P := by
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := divide r hr β hβ cop P h
    exact ⟨Q,hQ,fun _ hx => VariableFixed.isogeny_injective d r hr (hx.trans hQ.symm)⟩
  · rintro ⟨Q,rfl,_⟩
    exact signed_isogeny r hr β hβ Q

end Descent

#print axioms signed_isogeny
#print axioms split_norm_of_ratio
#print axioms divide
#print axioms kernel

end
end Proofs.Beal.VariableKernel
