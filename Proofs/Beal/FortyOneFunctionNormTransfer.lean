module

public import Proofs.Beal.FortyOneCyclic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-! # Transfer from a split divisor to the degree-seven affine cover

Extending constants by a degree coprime to seven preserves the norm test for
the cover x⁷ = y² − d. A splitting field for a cubic and the two branch
points has this property. The fraction field of the cover realizes the
septic extension, so we can clear denominators and apply the cyclic ideal lift.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneFunctionNormTransfer

open Polynomial FortyOneCover FortyOneCyclic
open scoped RatFunc nonZeroDivisors
noncomputable section

abbrev Septic {F : Type*} [Field F] (a : F) := AdjoinRoot (X^7 - C a)

section Radicand
variable {K : Type*} [Field K]

abbrev radicand (d : K) : RatFunc K := RatFunc.X ^ 2 - RatFunc.C d
abbrev HasNorm (d : K) (f : RatFunc K) := ∃ v : Septic (radicand d), Algebra.norm (RatFunc K) v = f

private theorem clear_seventh (p q : K[X]) (hq : q ≠ 0) (z : RatFunc K)
    (eq : z ^ 7 = algebraMap _ (RatFunc K) p / algebraMap _ (RatFunc K) q) :
    z.num ^ 7 * q = p * z.denom ^ 7 := by
  apply RatFunc.algebraMap_injective K
  simp only [map_mul, map_pow]
  nth_rw 1 [← z.num_div_denom] at eq
  rw [div_pow, div_eq_div_iff (pow_ne_zero 7 (RatFunc.algebraMap_ne_zero z.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero hq)] at eq
  exact eq

private theorem irreducible_poly (p : K[X]) (hp : p ≠ 0) (hdeg : ¬ 7 ∣ p.natDegree) :
    Irreducible (X ^ 7 - C (algebraMap _ (RatFunc K) p)) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro z eq
  have prod := clear_seventh p 1 one_ne_zero z (by simpa using eq)
  rw [mul_one] at prod
  have deg := congrArg natDegree prod
  rw [natDegree_mul hp (pow_ne_zero 7 z.denom_ne_zero), natDegree_pow, natDegree_pow] at deg
  omega

theorem radicand_irreducible (d : K) : Irreducible (X ^ 7 - C (radicand d)) := by
  have H := irreducible_poly (X ^ 2 - C d) (X_pow_sub_C_ne_zero (by decide) d)
    (by rw [natDegree_X_pow_sub_C]; decide)
  simpa only [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using H

end Radicand

section Transfer
variable {F : Type*} [Field F] {T : Type*} [Field T] [Algebra F T]

private def extension (a : F) : Septic a →+* Septic (algebraMap F T a) :=
  AdjoinRoot.map (algebraMap F T) _ _ (by simp)

private theorem extension_scalar (a c : F) :
    extension (T := T) a (algebraMap F _ c) = algebraMap T _ (algebraMap F T c) :=
  AdjoinRoot.map_of _ _ _ _ c

private theorem septic_rank (a : F) : Module.finrank F (Septic a) = 7 := by
  rw [show Module.finrank F (Septic a) = _ from finrank_quotient_span_eq_natDegree,
    natDegree_X_pow_sub_C]

/-- If a base element becomes a norm after a prime-to-seven extension, it is
already a norm in the original septic field. The two towers have a common
top field, so transitivity gives a norm equal to the constant-degree power. -/
theorem descend (a f : F) (cop : (Module.finrank F T).Coprime 7)
    [Fact (Irreducible (X ^ 7 - C a))]
    [Fact (Irreducible (X ^ 7 - C (algebraMap F T a)))]
    (v : Septic (algebraMap F T a)) (hv : Algebra.norm T v = algebraMap F T f) :
    ∃ w : Septic a, Algebra.norm F w = f := by
  let M := Septic (algebraMap F T a)
  let Q := Septic a
  let : Algebra Q M := (extension (T := T) a).toAlgebra
  let : IsScalarTower F Q M := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    exact (extension_scalar (T := T) a c).symm
  let : FiniteDimensional F Q := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C a (by decide : 7 ≠ 0))).finite
  let n := Module.finrank F T
  let h : Q := Algebra.norm Q v
  have hnorm : Algebra.norm F h = f ^ n := by
    change Algebra.norm F (Algebra.norm Q v) = _
    rw [Algebra.norm_norm, ← Algebra.norm_norm (S := T), hv, Algebra.norm_algebraMap]
  by_cases hz : f = 0
  · exact ⟨0, hz ▸ Algebra.norm_zero⟩
  let N : Q →*₀ F := { Algebra.norm F with map_zero' := Algebra.norm_zero }
  let u := n.gcdA 7
  let t := n.gcdB 7
  have bez : (n : ℤ) * u + 7 * t = 1 := by
    have eq := Nat.gcd_eq_gcd_ab n 7
    rw [show n.gcd 7 = 1 from cop] at eq
    exact eq.symm
  refine ⟨h ^ u * (algebraMap F Q f) ^ t, ?_⟩
  change N (_ * _) = _
  rw [map_mul, map_zpow₀, map_zpow₀]
  change Algebra.norm F h ^ u * Algebra.norm F (algebraMap F Q f) ^ t = f
  rw [hnorm, Algebra.norm_algebraMap, septic_rank a]
  rw [← zpow_natCast f n, ← zpow_mul, ← zpow_natCast f 7, ← zpow_mul, ← zpow_add₀ hz]
  change f ^ ((n : ℤ) * u + 7 * t) = f
  rw [bez, zpow_one]

end Transfer

section Constants
variable {k l : Type*} [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
attribute [local instance] Polynomial.algebra

private theorem polynomial_map (p : k[X]) :
    algebraMap (RatFunc k) (RatFunc l) (algebraMap k[X] (RatFunc k) p) =
      algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)) := by
  rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) (RatFunc l),
    IsScalarTower.algebraMap_apply k[X] l[X] (RatFunc l)]
  rfl

private theorem radicand_map (d : k) : algebraMap (RatFunc k) (RatFunc l) (radicand d) =
    radicand (algebraMap k l d) := by
  have eq := polynomial_map (l := l) (X^2-C d)
  simpa only [map_sub, map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_C,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C] using eq

/-- Transfer back to the original rational function field, using the actual
extension of constants. The degree of the rational-function extension equals
the degree of the extension of constants. -/
theorem descend_polynomial (d : k) (p : k[X]) (cop : (Module.finrank k l).Coprime 7)
    (up : HasNorm (algebraMap k l d) (algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)))) :
    HasNorm d (algebraMap k[X] (RatFunc k) p) := by
  let := Fact.mk (radicand_irreducible d)
  have eq := radicand_map (l := l) d
  let : Fact (Irreducible (X^7 - C (algebraMap (RatFunc k) (RatFunc l) (radicand d)))) := by
    rw [eq]; exact ⟨radicand_irreducible _⟩
  have cop' : (Module.finrank (RatFunc k) (RatFunc l)).Coprime 7 := by
    rw [RatFunc.finrank_ratFunc_ratFunc]; exact cop
  unfold HasNorm at up
  rw [← eq, ← polynomial_map] at up
  obtain ⟨v, hv⟩ := up
  exact descend _ _ cop' v hv

end Constants

section Splitting
variable {k : Type*} [Field k] [CharZero k]

/-- A polynomial of degree below seven has a splitting field of degree
prime to seven. The Galois action is faithful on its distinct roots, so
the result includes repeated factors. -/
theorem splitting_coprime (u : k[X]) (deg : u.natDegree < 7) :
    (Module.finrank k u.SplittingField).Coprime 7 := by
  classical
  let L := u.SplittingField
  let : Fact ((u.map (algebraMap k L)).Splits) := ⟨SplittingField.splits u⟩
  let : IsGalois k L := { to_normal := Normal.of_isSplittingField u }
  have card := Subgroup.card_dvd_of_injective _ (Polynomial.Gal.galActionHom_injective u L)
  have bound : Nat.card (u.rootSet L) ≤ 6 := (u.ncard_rootSet_le L).trans (by omega)
  have div : Module.finrank k L ∣ Nat.factorial 6 := by
    calc
      Module.finrank k L = Nat.card u.Gal := (IsGalois.card_aut_eq_finrank k L).symm
      _ ∣ Nat.card (Equiv.Perm (u.rootSet L)) := card
      _ = (Nat.card (u.rootSet L)).factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
      _ ∣ Nat.factorial 6 := Nat.factorial_dvd_factorial bound
  exact Nat.Coprime.of_dvd_left div (by decide : (Nat.factorial 6).Coprime 7)

theorem cubic_coprime (u : k[X]) (deg : u.natDegree ≤ 3) :
    (Module.finrank k u.SplittingField).Coprime 7 :=
  splitting_coprime u (by omega)

/-- A single splitting field for the divisor and both branch points. -/
abbrev Split (d : k) (u : k[X]) := (u * branchPoly d).SplittingField

theorem split_coprime (d : k) (u : k[X]) (deg : u.natDegree ≤ 3) :
    (Module.finrank k (Split d u)).Coprime 7 := by
  apply splitting_coprime
  refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
  rw [branchPoly, natDegree_X_pow_sub_C]
  omega

omit [CharZero k] in
theorem split_branch (d : k) (u : k[X]) (hu : u ≠ 0) :
    (u.map (algebraMap k (Split d u))).Splits ∧
      ∃ β : Split d u, algebraMap k (Split d u) d = β^2 := by
  let i := algebraMap k (Split d u)
  have h : ((u * branchPoly d).map i).Splits := SplittingField.splits _
  have beq : (branchPoly d).map i = X^2 - C (i d) := by
    simp only [branchPoly, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rw [Polynomial.map_mul, beq] at h
  have um : u.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).mpr hu
  obtain ⟨sp, br⟩ := (splits_mul um (X_pow_sub_C_ne_zero (by decide) (i d))).mp h
  obtain ⟨β,hβ⟩ := br.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide)]; norm_num)
  exact ⟨sp, β, (sub_eq_zero.mp (by simpa using hβ : β^2 - i d = 0)).symm⟩

end Splitting

section Fractions
variable {k : Type*} [Field k] (d : k)
local instance : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance : Module.Finite k[X] (Cover d) := (basis d).finite
variable [IsDedekindDomain (Cover d)]
local notation "M" => FractionRing (Cover d)
local notation "F" => RatFunc k

theorem fraction_rank : Module.finrank F M = 7 := by
  rw [IsFractionRing.finrank_eq k[X] F (Cover d) M,
    Module.finrank_eq_card_basis (sevenBasis d), Fintype.card_fin]

theorem branch_in_fraction :
    algebraMap F M (radicand d) = algebraMap (Cover d) M (algebraMap k[X] _ (branchPoly d)) := by
  have h : radicand d = algebraMap k[X] F (branchPoly d) := by
    simp only [radicand, branchPoly, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The field obtained by adjoining the seventh root to the rational function
field is precisely the fraction field of the affine cover. -/
def functionFieldEquiv : Septic (radicand d) ≃ₐ[F] M := by
  let := Fact.mk (radicand_irreducible d)
  let R := Septic (radicand d)
  let i := algebraMap (Cover d) M
  let H : R →ₐ[F] M := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (i (x d)) (by
    change aeval (i (x d)) (X^7 - C (radicand d)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, x_seventh, branch_in_fraction, sub_self])
  have rank : Module.finrank F R = Module.finrank F M := by
    rw [fraction_rank, show Module.finrank F R = _ from finrank_quotient_span_eq_natDegree,
      natDegree_X_pow_sub_C]
  let : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [fraction_rank]; decide)
  exact AlgEquiv.ofBijective H ⟨H.injective,
    (LinearEquiv.ofInjectiveOfFinrankEq H.toLinearMap H.injective rank).surjective⟩

private theorem norm_integral (a : Cover d) :
    Algebra.norm F (algebraMap (Cover d) M a) = algebraMap k[X] F (Algebra.norm k[X] a) := by
  exact Algebra.norm_localization k[X] k[X]⁰ a

/-- Clear the two affine denominators in the equation of field norms. -/
theorem clear_norm (p : k[X]) (hp : p ≠ 0) (witness : HasNorm d (algebraMap k[X] F p)) :
    ∃ a b : Cover d, a ≠ 0 ∧ b ≠ 0 ∧ p * Algebra.norm k[X] b = Algebra.norm k[X] a := by
  obtain ⟨w, hw⟩ := witness
  let E := functionFieldEquiv d
  let i := algebraMap (Cover d) M
  have eq : Algebra.norm F (E w) = algebraMap k[X] F p := (Algebra.norm_eq_of_algEquiv E w).trans hw
  obtain ⟨a, b, bn, ab⟩ := IsFractionRing.div_surjective (Cover d) (E w)
  have nb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp bn
  have ib : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr nb
  have id : i a = E w * i b := (div_eq_iff ib).mp ab
  have norm := congrArg (Algebra.norm F) id
  rw [map_mul, eq, norm_integral d, norm_integral d, ← map_mul] at norm
  have prod := (RatFunc.algebraMap_injective k) norm.symm
  refine ⟨a, b, ?_, nb, prod⟩
  rintro rfl
  rw [Algebra.norm_zero] at prod
  exact mul_ne_zero hp (Algebra.norm_ne_zero_iff.mpr nb) prod

/-- Clear denominators and lift the ideal class through the difference of
the identity and rotation whenever its norm generator is a field norm. -/
theorem lift (r : k) (hr : IsPrimitiveRoot r 7) (I : (Ideal (Cover d))⁰)
    (p : k[X]) (hp : p ≠ 0)
    (span : Ideal.relNorm k[X] (I : Ideal (Cover d)) = Ideal.span {p})
    (witness : HasNorm d (algebraMap k[X] F p)) :
    ∃ Q : ClassGroup (Cover d), Q / rotateClass r hr.pow_eq_one Q = ClassGroup.mk0 I := by
  obtain ⟨a,b,ha,hb,eq⟩ := clear_norm d p hp witness
  exact norm_lift d r hr I a b ha hb (by rw [span, Ideal.span_singleton_mul_span_singleton, eq])

theorem lift_from_extension {l : Type*} [Field l] [Algebra k l] [FiniteDimensional k l]
    (r : k) (hr : IsPrimitiveRoot r 7) (I : (Ideal (Cover d))⁰)
    (p : k[X]) (hp : p ≠ 0)
    (span : Ideal.relNorm k[X] (I : Ideal (Cover d)) = Ideal.span {p})
    (cop : (Module.finrank k l).Coprime 7)
    (up : HasNorm (algebraMap k l d) (algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)))) :
    ∃ Q : ClassGroup (Cover d), Q / rotateClass r hr.pow_eq_one Q = ClassGroup.mk0 I :=
  lift d r hr I p hp span (descend_polynomial d p cop up)

end Fractions

#print axioms descend
#print axioms descend_polynomial
#print axioms splitting_coprime
#print axioms split_coprime
#print axioms split_branch
#print axioms clear_norm
#print axioms lift_from_extension

end
end Proofs.Beal.FortyOneFunctionNormTransfer
