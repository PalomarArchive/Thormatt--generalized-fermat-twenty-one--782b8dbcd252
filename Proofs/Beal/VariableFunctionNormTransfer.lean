module

public import Proofs.Beal.VariableCyclic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! # Transfer from a splitting field back to the affine cover

Norm transitivity and Bézout give descent through a constant extension
of degree coprime to ℓ. For a polynomial of degree below the prime ℓ
this includes its full splitting field, even with repeated factors.
The reduced graph can be split after adjoining a branch ordinate.
-/

@[expose] public section
namespace Proofs.Beal.VariableFunctionNormTransfer

open Polynomial VariableCover VariableCyclic
open scoped RatFunc nonZeroDivisors
noncomputable section

variable {ℓ : ℕ} [prime : Fact ℓ.Prime]

abbrev Radical (ℓ : ℕ) {F : Type*} [Field F] (a : F) := AdjoinRoot (X^ℓ - C a)

section Radicand
variable {K : Type*} [Field K]

abbrev radicand (d : K) : RatFunc K := RatFunc.X ^ 2 - RatFunc.C d
abbrev HasNorm (ℓ : ℕ) (d : K) (f : RatFunc K) := ∃ v : Radical ℓ (radicand d), Algebra.norm (RatFunc K) v = f

omit prime in
private theorem clear_power (p q : K[X]) (hq : q ≠ 0) (z : RatFunc K)
    (eq : z ^ ℓ = algebraMap _ (RatFunc K) p / algebraMap _ (RatFunc K) q) :
    z.num ^ ℓ * q = p * z.denom ^ ℓ := by
  apply RatFunc.algebraMap_injective K
  simp only [map_mul, map_pow]
  nth_rw 1 [← z.num_div_denom] at eq
  rw [div_pow, div_eq_div_iff (pow_ne_zero ℓ (RatFunc.algebraMap_ne_zero z.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero hq)] at eq
  exact eq

private theorem irreducible_poly (p : K[X]) (hp : p ≠ 0) (hdeg : ¬ ℓ ∣ p.natDegree) :
    Irreducible (X ^ ℓ - C (algebraMap _ (RatFunc K) p)) := by
  apply irreducible_X_pow_sub_C_of_prime prime.out
  intro z eq
  have prod := clear_power (ℓ:=ℓ) p 1 one_ne_zero z (by simpa using eq)
  rw [mul_one] at prod
  have deg := congrArg natDegree prod
  rw [natDegree_mul hp (pow_ne_zero ℓ z.denom_ne_zero), natDegree_pow, natDegree_pow] at deg
  apply hdeg
  have eq : p.natDegree = ℓ*z.num.natDegree - ℓ*z.denom.natDegree := by omega
  rw [eq]
  exact Nat.dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)

theorem radicand_irreducible (ℓ : ℕ) [prime : Fact ℓ.Prime] [Fact (Odd ℓ)] (d : K) : Irreducible (X ^ ℓ - C (radicand d)) := by
  have H := irreducible_poly (ℓ:=ℓ) (X ^ 2 - C d) (X_pow_sub_C_ne_zero (by decide) d)
    (by
      rw [natDegree_X_pow_sub_C]
      intro h
      have := Nat.le_of_dvd (by decide : 0<2) h
      obtain ⟨j,hj⟩ := (Fact.out : Odd ℓ)
      have := prime.out.two_le
      omega)
  simpa only [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using H

end Radicand

section Transfer
variable {F : Type*} [Field F] {T : Type*} [Field T] [Algebra F T]

private def extension (a : F) : Radical ℓ a →+* Radical ℓ (algebraMap F T a) :=
  AdjoinRoot.map (algebraMap F T) _ _ (by simp)

omit prime in
private theorem extension_scalar (a c : F) :
    extension (ℓ:=ℓ) (T := T) a (algebraMap F _ c) = algebraMap T _ (algebraMap F T c) :=
  AdjoinRoot.map_of _ _ _ _ c

omit prime in
private theorem radical_rank (a : F) : Module.finrank F (Radical ℓ a) = ℓ := by
  rw [show Module.finrank F (Radical ℓ a) = _ from finrank_quotient_span_eq_natDegree,
    natDegree_X_pow_sub_C]

/-- If a base element becomes a norm after a prime-to-ℓ extension, it is
already a norm in the original radical extension. The two towers have a common
top field, so transitivity gives a norm equal to the constant-degree power. -/
theorem descend (a f : F) (cop : (Module.finrank F T).Coprime ℓ)
    [Fact (Irreducible (X ^ ℓ - C a))]
    [Fact (Irreducible (X ^ ℓ - C (algebraMap F T a)))]
    (v : Radical ℓ (algebraMap F T a)) (hv : Algebra.norm T v = algebraMap F T f) :
    ∃ w : Radical ℓ a, Algebra.norm F w = f := by
  let M := Radical ℓ (algebraMap F T a)
  let Q := Radical ℓ a
  let : Algebra Q M := (extension (ℓ:=ℓ) (T := T) a).toAlgebra
  let : IsScalarTower F Q M := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    exact (extension_scalar (ℓ:=ℓ) (T := T) a c).symm
  let : FiniteDimensional F Q := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C a prime.out.ne_zero)).finite
  let n := Module.finrank F T
  let h : Q := Algebra.norm Q v
  have hnorm : Algebra.norm F h = f ^ n := by
    change Algebra.norm F (Algebra.norm Q v) = _
    rw [Algebra.norm_norm, ← Algebra.norm_norm (S := T), hv, Algebra.norm_algebraMap]
  by_cases hz : f = 0
  · exact ⟨0, hz ▸ Algebra.norm_zero⟩
  let N : Q →*₀ F := { Algebra.norm F with map_zero' := Algebra.norm_zero }
  let u := n.gcdA ℓ
  let t := n.gcdB ℓ
  have bez : (n : ℤ) * u + ℓ * t = 1 := by
    have eq := Nat.gcd_eq_gcd_ab n ℓ
    rw [show n.gcd ℓ = 1 from cop] at eq
    exact eq.symm
  refine ⟨h ^ u * (algebraMap F Q f) ^ t, ?_⟩
  change N (_ * _) = _
  rw [map_mul, map_zpow₀, map_zpow₀]
  change Algebra.norm F h ^ u * Algebra.norm F (algebraMap F Q f) ^ t = f
  rw [hnorm, Algebra.norm_algebraMap, radical_rank (ℓ:=ℓ) a]
  rw [← zpow_natCast f n, ← zpow_mul, ← zpow_natCast f ℓ, ← zpow_mul, ← zpow_add₀ hz]
  change f ^ ((n : ℤ) * u + ℓ * t) = f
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
theorem descend_polynomial [Fact (Odd ℓ)] (d : k) (p : k[X]) (cop : (Module.finrank k l).Coprime ℓ)
    (up : HasNorm ℓ (algebraMap k l d) (algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)))) :
    HasNorm ℓ d (algebraMap k[X] (RatFunc k) p) := by
  let := Fact.mk (radicand_irreducible ℓ d)
  have eq := radicand_map (l := l) d
  let : Fact (Irreducible (X^ℓ - C (algebraMap (RatFunc k) (RatFunc l) (radicand d)))) := by
    rw [eq]; exact ⟨radicand_irreducible ℓ _⟩
  have cop' : (Module.finrank (RatFunc k) (RatFunc l)).Coprime ℓ := by
    rw [RatFunc.finrank_ratFunc_ratFunc]; exact cop
  unfold HasNorm at up
  rw [← eq, ← polynomial_map] at up
  obtain ⟨v, hv⟩ := up
  exact descend _ _ cop' v hv

end Constants

section Splitting
variable {k : Type*} [Field k] [CharZero k]

/-- A polynomial of degree below ℓ has a splitting field of degree
prime to ℓ. The Galois action is faithful on its distinct roots, so
the result includes repeated factors. -/
theorem splitting_coprime (u : k[X]) (deg : u.natDegree < ℓ) :
    (Module.finrank k u.SplittingField).Coprime ℓ := by
  classical
  let L := u.SplittingField
  let : Fact ((u.map (algebraMap k L)).Splits) := ⟨SplittingField.splits u⟩
  let : IsGalois k L := { to_normal := Normal.of_isSplittingField u }
  have card := Subgroup.card_dvd_of_injective _ (Polynomial.Gal.galActionHom_injective u L)
  have bound : Nat.card (u.rootSet L) ≤ ℓ-1 := (u.ncard_rootSet_le L).trans (by omega)
  have div : Module.finrank k L ∣ Nat.factorial (ℓ-1) := by
    calc
      Module.finrank k L = Nat.card u.Gal := (IsGalois.card_aut_eq_finrank k L).symm
      _ ∣ Nat.card (Equiv.Perm (u.rootSet L)) := card
      _ = (Nat.card (u.rootSet L)).factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
      _ ∣ Nat.factorial (ℓ-1) := Nat.factorial_dvd_factorial bound
  exact Nat.Coprime.of_dvd_left div (Nat.Coprime.symm (prime.out.coprime_iff_not_dvd.mpr
    (by rw [Nat.Prime.dvd_factorial prime.out]; have := prime.out.pos; omega)))

theorem genus_coprime (u : k[X]) (deg : u.natDegree ≤ ℓ/2) :
    (Module.finrank k u.SplittingField).Coprime ℓ :=
  splitting_coprime u (by have := prime.out.pos; omega)

end Splitting

section Fractions
variable {k : Type*} [Field k] (d : k)
variable [IsDedekindDomain (Cover ℓ d)] [Fact (Odd ℓ)]
local notation "M" => FractionRing (Cover ℓ d)
local notation "F" => RatFunc k

omit [Fact (Odd ℓ)] in
theorem fraction_rank : Module.finrank F M = ℓ := by
  rw [IsFractionRing.finrank_eq k[X] F (Cover ℓ d) M,
    Module.finrank_eq_card_basis (finBasis ℓ d), Fintype.card_fin]

omit [Fact (Odd ℓ)] in
theorem branch_in_fraction :
    algebraMap F M (radicand d) = algebraMap (Cover ℓ d) M (algebraMap k[X] _ (branchPoly d)) := by
  have h : radicand d = algebraMap k[X] F (branchPoly d) := by
    simp only [radicand, branchPoly, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The field obtained by adjoining the ℓ-th root to the rational function
field is precisely the fraction field of the affine cover. -/
def functionFieldEquiv : Radical ℓ (radicand d) ≃ₐ[F] M := by
  let := Fact.mk (radicand_irreducible ℓ d)
  let R := Radical ℓ (radicand d)
  let i := algebraMap (Cover ℓ d) M
  let H : R →ₐ[F] M := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (i (x ℓ d)) (by
    change aeval (i (x ℓ d)) (X^ℓ - C (radicand d)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, x_pow, branch_in_fraction, sub_self])
  have rank : Module.finrank F R = Module.finrank F M := by
    rw [fraction_rank, show Module.finrank F R = _ from finrank_quotient_span_eq_natDegree,
      natDegree_X_pow_sub_C]
  let : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [fraction_rank]; exact prime.out.pos)
  exact AlgEquiv.ofBijective H ⟨H.injective,
    (LinearEquiv.ofInjectiveOfFinrankEq H.toLinearMap H.injective rank).surjective⟩

omit [Fact (Odd ℓ)] in
private theorem norm_integral (a : Cover ℓ d) :
    Algebra.norm F (algebraMap (Cover ℓ d) M a) = algebraMap k[X] F (Algebra.norm k[X] a) := by
  exact Algebra.norm_localization k[X] k[X]⁰ a

/-- Clear the two affine denominators in the equation of field norms. -/
theorem clear_norm (p : k[X]) (hp : p ≠ 0) (witness : HasNorm ℓ d (algebraMap k[X] F p)) :
    ∃ a b : Cover ℓ d, a ≠ 0 ∧ b ≠ 0 ∧ p * Algebra.norm k[X] b = Algebra.norm k[X] a := by
  obtain ⟨w, hw⟩ := witness
  let E := functionFieldEquiv (ℓ:=ℓ) d
  let i := algebraMap (Cover ℓ d) M
  have eq : Algebra.norm F (E w) = algebraMap k[X] F p := (Algebra.norm_eq_of_algEquiv E w).trans hw
  obtain ⟨a, b, bn, ab⟩ := IsFractionRing.div_surjective (Cover ℓ d) (E w)
  have nb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp bn
  have ib : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr nb
  have id : i a = E w * i b := (div_eq_iff ib).mp ab
  have norm := congrArg (Algebra.norm F) id
  rw [map_mul, eq, norm_integral (ℓ:=ℓ) d, norm_integral (ℓ:=ℓ) d, ← map_mul] at norm
  have prod := (RatFunc.algebraMap_injective k) norm.symm
  refine ⟨a, b, ?_, nb, prod⟩
  rintro rfl
  rw [Algebra.norm_zero] at prod
  exact mul_ne_zero hp (Algebra.norm_ne_zero_iff.mpr nb) prod

/-- Clear denominators and lift the ideal class through the difference of
the identity and rotation whenever its norm generator is a field norm. -/
theorem lift (r : k) (hr : IsPrimitiveRoot r ℓ) (I : (Ideal (Cover ℓ d))⁰)
    (p : k[X]) (hp : p ≠ 0)
    (span : Ideal.relNorm k[X] (I : Ideal (Cover ℓ d)) = Ideal.span {p})
    (witness : HasNorm ℓ d (algebraMap k[X] F p)) :
    ∃ Q : ClassGroup (Cover ℓ d), Q / rotateClass r hr.pow_eq_one Q = ClassGroup.mk0 I := by
  obtain ⟨a,b,ha,hb,eq⟩ := clear_norm d p hp witness
  exact norm_lift d r hr I a b ha hb (by rw [span, Ideal.span_singleton_mul_span_singleton, eq])

theorem lift_from_extension {l : Type*} [Field l] [Algebra k l] [FiniteDimensional k l]
    (r : k) (hr : IsPrimitiveRoot r ℓ) (I : (Ideal (Cover ℓ d))⁰)
    (p : k[X]) (hp : p ≠ 0)
    (span : Ideal.relNorm k[X] (I : Ideal (Cover ℓ d)) = Ideal.span {p})
    (cop : (Module.finrank k l).Coprime ℓ)
    (up : HasNorm ℓ (algebraMap k l d) (algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)))) :
    ∃ Q : ClassGroup (Cover ℓ d), Q / rotateClass r hr.pow_eq_one Q = ClassGroup.mk0 I :=
  lift d r hr I p hp span (descend_polynomial d p cop up)

end Fractions

#print axioms descend
#print axioms descend_polynomial
#print axioms splitting_coprime
#print axioms genus_coprime
#print axioms clear_norm
#print axioms lift_from_extension

end
end Proofs.Beal.VariableFunctionNormTransfer
