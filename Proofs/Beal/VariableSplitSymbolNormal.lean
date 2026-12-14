module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

/-! # A normal field for a finite family of radicals

Over a normal number field L, split the product of the rational minimal
polynomials of the radicands evaluated at X^q. The resulting field is
normal over the rationals and is generated over L by q-th roots of
elements in L. If L contains μ_q, the relative group has exponent
dividing q.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolNormal
open Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {L : Type*} [Field L] [NumberField L] {I : Type*} [Fintype I]

def polynomial (q : ℕ) (A : I → L) : ℚ[X] :=
  ∏ i, expand ℚ q (minpoly ℚ (A i))

abbrev base (q : ℕ) (A : I → L) : L[X] := (polynomial q A).map (algebraMap ℚ L)
abbrev Layer (q : ℕ) (A : I → L) := (base q A).SplittingField

variable {q : ℕ} [NeZero q] (A : I → L)

theorem nonzero : polynomial q A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun i _ => (expand_ne_zero (NeZero.pos q)).mpr
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R:=ℚ) (A i)))

omit [NeZero q] in
theorem factor (i : I) : X^q - C (A i) ∣ base q A := by
  have h : (X-C (A i)) ∣ (minpoly ℚ (A i)).map (algebraMap ℚ L) :=
    dvd_iff_isRoot.mpr (by rw [IsRoot.def,eval_map_algebraMap,minpoly.aeval])
  have t := map_dvd (expand L q) h
  rw [_root_.map_sub,expand_X,expand_C] at t
  apply dvd_trans t
  rw [←map_expand]
  exact Polynomial.map_dvd _ (Finset.dvd_prod_of_mem
    (fun j => expand ℚ q (minpoly ℚ (A j))) (Finset.mem_univ i))

theorem exists_root (i : I) : ∃ x : Layer q A, x^q = algebraMap L (Layer q A) (A i) := by
  have h := (IsSplittingField.splits (Layer q A) (base q A)).of_dvd
    (Polynomial.map_ne_zero (Polynomial.map_ne_zero (nonzero A)))
    (Polynomial.map_dvd _ (factor (q:=q) A i))
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at h
  obtain ⟨x,hx⟩ := h.exists_eval_eq_zero
    (degree_ne_of_natDegree_ne (by rw [natDegree_X_pow_sub_C]; exact NeZero.ne q))
  rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hx
  exact ⟨x,hx⟩

def root (q : ℕ) [NeZero q] (A : I → L) (i : I) : Layer q A := (exists_root A i).choose

theorem root_pow (i : I) : root q A i ^ q = algebraMap L (Layer q A) (A i) :=
  (exists_root A i).choose_spec

variable [Normal ℚ L]

theorem splitting : ∃ p : ℚ[X], p ≠ 0 ∧ IsSplittingField ℚ L p := by
  obtain ⟨p,h⟩ := Normal.exists_isSplittingField ℚ L
  by_cases hp : p = 0
  · subst p
    refine ⟨1,one_ne_zero,⟨by simp,?_⟩⟩
    simpa using h.adjoin_rootSet'
  exact ⟨p,hp,h⟩

theorem normal : Normal ℚ (Layer q A) := by
  obtain ⟨p,hp,h⟩ := splitting (L:=L)
  have : IsSplittingField ℚ (Layer q A) (p * polynomial q A) :=
    IsSplittingField.mul (K:=L) (Layer q A) p (polynomial q A) hp (nonzero A)
  exact Normal.of_isSplittingField (p * polynomial q A)

omit [NeZero q] in
theorem power_mem {x : Layer q A} (hx : x ∈ (base q A).rootSet (Layer q A)) :
    ∃ a : L, algebraMap L (Layer q A) a = x^q := by
  have h := (mem_rootSet.mp hx).2
  simp only [base,polynomial,Polynomial.map_prod,map_expand,map_prod,expand_aeval] at h
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h
  apply (‹Normal ℚ L›.splits (A i)).mem_range_of_isRoot
    (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R:=ℚ) (A i))))
  rw [IsRoot.def,eval_map_algebraMap]
  exact hi

omit [NumberField L] [Normal ℚ L] in
theorem power_fixed {F : Type*} [Field F] [Algebra L F] {ξ : L}
    (prim : IsPrimitiveRoot ξ q) (g : Gal(F/L)) {x : F} {a : L}
    (hx : algebraMap L F a = x^q) : (g^q) x = x := by
  by_cases z : x = 0
  · simp [z]
  have hu : (g x / x)^q = 1 := by
    rw [div_pow,←map_pow,←hx,g.commutes,hx,div_self (pow_ne_zero q z)]
  have hξ := prim.map_of_injective (algebraMap L F).injective
  obtain ⟨n,_,hn⟩ := hξ.eq_pow_of_pow_eq_one hu
  have e : g x = (algebraMap L F ξ)^n * x := (div_eq_iff z).mp hn.symm
  have it (m : ℕ) : (g^m) x = ((algebraMap L F ξ)^n)^m * x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,map_pow,g.commutes,
        e,pow_succ _ m,mul_assoc]
  rw [it,pow_right_comm,hξ.pow_eq_one,one_pow,one_mul]

theorem exponent {ξ : L} (prim : IsPrimitiveRoot ξ q) (g : Gal(Layer q A/L)) : g^q = 1 := by
  apply Polynomial.Gal.ext (p:=base q A)
  intro x hx
  obtain ⟨a,ha⟩ := power_mem A hx
  exact power_fixed prim g ha

#print axioms root_pow
#print axioms normal
#print axioms exponent

end
end Proofs.Beal.VariableSplitSymbolNormal
