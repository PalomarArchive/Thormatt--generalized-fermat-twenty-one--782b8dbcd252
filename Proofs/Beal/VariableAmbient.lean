module

public import Proofs.Beal.VariableWitt
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Tactic

/-! # The tame cyclotomic extension of the unramified coefficient field

The translated q-th cyclotomic polynomial is Eisenstein over the Witt
ring. The coefficient involution fixes the q-th root of unity, and a
second involution inverts this root while fixing the coefficient field.
-/

@[expose] public section
namespace Proofs.Beal.VariableAmbient

open Polynomial VariableWitt
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

variable (q : ℕ) [hq : Fact q.Prime] (L : Type*) [Field L] [Finite L] [CharP L q]

abbrev U := FractionRing (W q L)
abbrev phi := cyclotomic q (U q L)
def shifted : (W q L)[X] := (cyclotomic q (W q L)).comp (X+1)

omit [Finite L] [CharP L q] in
theorem shifted_monic : (shifted q L).Monic := by
  rw [shifted, show (X+1 : (W q L)[X]) = X+C 1 by simp]
  exact (cyclotomic.monic _ _).comp (monic_X_add_C _) (by rw [natDegree_X_add_C]; decide)

omit [Finite L] in
theorem shifted_degree : (shifted q L).natDegree = q-1 := by
  rw [shifted, show (X+1 : (W q L)[X]) = X+C 1 by simp, natDegree_comp,
    natDegree_X_add_C, mul_one, natDegree_cyclotomic, Nat.totient_prime hq.out]

theorem prime_q : Prime (q:W q L) := (WittVector.irreducible q).prime

theorem eisenstein : (shifted q L).IsEisensteinAt (Ideal.span {(q:W q L)}) := by
  apply (shifted_monic q L).isEisensteinAt_of_mem_of_notMem
  · exact ((Ideal.span_singleton_prime (prime_q q L).ne_zero).mpr (prime_q q L)).ne_top
  · intro i hi
    let f := (cyclotomic q ℤ).comp (X+1)
    let h := Int.castRingHom (W q L)
    have eq : f.map h = shifted q L := by
      rw [show f = (cyclotomic q ℤ).comp (X+1) from rfl, Polynomial.map_comp, map_cyclotomic,
        Polynomial.map_add, Polynomial.map_one, map_X, shifted]
    rw [← eq] at hi ⊢
    have h₀ := (cyclotomic_comp_X_add_one_isEisensteinAt q).mem (hi.trans_le natDegree_map_le)
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at h₀
    rw [Ideal.mem_span_singleton, coeff_map]
    simpa only [map_natCast] using map_dvd h h₀
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, shifted, coeff_zero_eq_eval_zero,
      eval_comp, eval_add, eval_X, eval_one, zero_add, eval_one_cyclotomic_prime, sq]
    intro hd
    exact (prime_q q L).not_isUnit (isUnit_of_dvd_one
      ((mul_dvd_mul_iff_left (prime_q q L).ne_zero).mp (by simpa only [mul_one] using hd)))

theorem cyclotomic_irreducible : Irreducible (cyclotomic q (U q L)) := by
  rw [← map_cyclotomic q (algebraMap (W q L) (U q L))]
  apply ((cyclotomic.monic q (W q L)).irreducible_iff_irreducible_map_fraction_map (K:=U q L)).mp
  apply (MulEquiv.irreducible_iff (taylorEquiv (1:W q L))).mp
  change Irreducible (taylor 1 (cyclotomic q (W q L)))
  rw [taylor_apply, C_1]
  exact (eisenstein q L).irreducible
    ((Ideal.span_singleton_prime (prime_q q L).ne_zero).mpr (prime_q q L))
    (shifted_monic q L).isPrimitive (by rw [shifted_degree]; have := hq.out.two_le; omega)

scoped instance phi_irreducible : Fact (Irreducible (phi q L)) := ⟨cyclotomic_irreducible q L⟩

abbrev T := AdjoinRoot (phi q L)
abbrev ξ := AdjoinRoot.root (phi q L)
abbrev incl : W q L →+* T q L := (AdjoinRoot.of (phi q L)).comp (algebraMap (W q L) (U q L))

scoped instance charZero : CharZero (T q L) :=
  charZero_of_injective_ringHom (AdjoinRoot.of (phi q L)).injective

theorem incl_injective : Function.Injective (incl q L) :=
  (AdjoinRoot.of (phi q L)).injective.comp (IsFractionRing.injective (W q L) (U q L))

theorem ξ_primitive : IsPrimitiveRoot (ξ q L) q := by
  apply (isRoot_cyclotomic_iff (n:=q)).mp
  simpa only [phi, map_cyclotomic] using AdjoinRoot.isRoot_root (phi q L)

theorem degree : Module.finrank (U q L) (T q L) = q-1 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (cyclotomic_ne_zero q (U q L))),
    AdjoinRoot.powerBasis_dim, natDegree_cyclotomic, Nat.totient_prime hq.out]

theorem degree_coprime : (Module.finrank (U q L) (T q L)).Coprime q := by
  rw [degree, Nat.coprime_comm, hq.out.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by have := hq.out.two_le; omega) (by have := hq.out.two_le; omega)

variable {L}
def Z (w : L) := incl q L (liftRoot q w)

theorem Z_primitive {p : ℕ} {w : L} (hw : IsPrimitiveRoot w p) : IsPrimitiveRoot (Z q w) p :=
  (liftRoot_primitive q hw).map_of_injective (incl_injective q L)

variable (j : L →+* L)

def fieldFrob : U q L →+* U q L :=
  IsFractionRing.map (WittVector.map_injective (p:=q) j j.injective)

omit [Finite L] in
theorem fieldFrob_apply (x : W q L) :
    fieldFrob q j (algebraMap (W q L) (U q L) x) =
      algebraMap (W q L) (U q L) (integerFrob q j x) := by
  unfold fieldFrob IsFractionRing.map
  rw [IsLocalization.map_eq]

omit [Finite L] in
theorem fieldFrob_involutive (hj : Function.Involutive j) :
    Function.Involutive (fieldFrob q j) := by
  have eq : (fieldFrob q j).comp (fieldFrob q j) = RingHom.id (U q L) := by
    apply IsFractionRing.ringHom_ext (A:=W q L)
    intro x
    simp only [RingHom.comp_apply, fieldFrob_apply, integerFrob_involutive q j hj x, RingHom.id_apply]
  exact DFunLike.congr_fun eq

/-- The coefficient automorphism extended to fix the q-th root. -/
def J : T q L →+* T q L :=
  AdjoinRoot.map (fieldFrob q j) (phi q L) (phi q L) (by rw [map_cyclotomic])

/-- The involution over the unramified field inverting the q-th root. -/
def H (L : Type*) [Field L] [Finite L] [CharP L q] : T q L →+* T q L :=
  AdjoinRoot.lift (AdjoinRoot.of (phi q L)) ((ξ q L)⁻¹) (by
    rw [eval₂_eq_eval_map]
    simp only [phi, map_cyclotomic]
    exact (ξ_primitive q L).inv.isRoot_cyclotomic hq.out.pos)

theorem J_of (y : U q L) :
    J q j (AdjoinRoot.of (phi q L) y) = AdjoinRoot.of (phi q L) (fieldFrob q j y) :=
  AdjoinRoot.map_of _ _ _ _ _

theorem H_of (y : U q L) : H q L (AdjoinRoot.of (phi q L) y) = AdjoinRoot.of (phi q L) y :=
  AdjoinRoot.lift_of _

theorem J_incl (y : W q L) : J q j (incl q L y) = incl q L (integerFrob q j y) := by
  rw [incl, RingHom.comp_apply, J_of, fieldFrob_apply]
  rfl

theorem H_incl (y : W q L) : H q L (incl q L y) = incl q L y := H_of q _

theorem J_Z {w : L} (hw : w ≠ 0) (hneg : j w=w⁻¹) :
    J q j (Z q w) = (Z q w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Z, J_incl, ← map_mul, liftRoot_inverse q j hw hneg, map_one]

theorem J_ξ : J q j (ξ q L) = ξ q L := AdjoinRoot.map_root _ _ _ _
theorem H_Z (w : L) : H q L (Z q w) = Z q w := H_incl q _
theorem H_ξ (L : Type*) [Field L] [Finite L] [CharP L q] : H q L (ξ q L) = (ξ q L)⁻¹ :=
  AdjoinRoot.lift_root _

theorem J_involutive (hj : Function.Involutive j) : Function.Involutive (J q j) := by
  have eq : (J q j).comp (J q j) = RingHom.id (T q L) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, J_of, fieldFrob_involutive q j hj x, RingHom.id_apply]
    · change J q j (J q j (ξ q L)) = ξ q L
      rw [J_ξ, J_ξ]
  exact DFunLike.congr_fun eq

theorem H_involutive (L : Type*) [Field L] [Finite L] [CharP L q] :
    Function.Involutive (H q L) := by
  have eq : (H q L).comp (H q L) = RingHom.id (T q L) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, H_of, RingHom.id_apply]
    · change H q L (H q L (ξ q L)) = ξ q L
      rw [H_ξ, map_inv₀, H_ξ, inv_inv]
  exact DFunLike.congr_fun eq

theorem JH_commute : Function.Commute (J q j) (H q L) := by
  have eq : (J q j).comp (H q L) = (H q L).comp (J q j) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, J_of, H_of]
    · change J q j (H q L (ξ q L)) = H q L (J q j (ξ q L))
      rw [H_ξ, map_inv₀, J_ξ, H_ξ]
  exact DFunLike.congr_fun eq

/-- Fixed coefficient field after adjoining the tame root. -/
def base : Subfield (T q L) := (J q j).eqLocusField (RingHom.id (T q L))
abbrev k := ↥(base q j)

theorem mem_base {z : T q L} : z ∈ base q j ↔ J q j z = z := Iff.rfl

theorem fixed (a : k q j) : J q j (algebraMap (k q j) (T q L) a) =
    algebraMap (k q j) (T q L) a := a.property

def root : k q j := ⟨ξ q L, J_ξ q j⟩

theorem root_primitive : IsPrimitiveRoot (root q j) q :=
  (show IsPrimitiveRoot ((base q j).subtype (root q j)) q from ξ_primitive q L).of_map_of_injective
    (base q j).subtype.injective

def ι : R q j →+* k q j :=
  ((incl q L).comp (lift q j)).codRestrict (base q j) (by
    intro r
    rw [mem_base, RingHom.comp_apply, J_incl, lift_fixed])

theorem square (r : R q j) :
    algebraMap (k q j) (T q L) (ι q j r) = incl q L (lift q j r) := rfl

theorem ι_injective : Function.Injective (ι q j) := by
  intro a b h
  have e := congrArg (algebraMap (k q j) (T q L)) h
  rw [square, square] at e
  exact lift_injective q j (incl_injective q L e)

theorem nonsquare {d : R q j} {b : W q L} (hb : b ≠ 0)
    (hneg : integerFrob q j b = -b) (hsq : lift q j d = b^2) (y : k q j) :
    y^2 ≠ ι q j d := by
  intro he
  have h := congrArg (algebraMap (k q j) (T q L)) he
  rw [map_pow, square, hsq, map_pow] at h
  have eq : J q j (incl q L b) = incl q L b := by
    have f := fixed q j y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · rwa [e] at f
    · rwa [e, map_neg, neg_inj] at f
  rw [J_incl, hneg, map_neg] at eq
  exact hb ((map_eq_zero_iff (incl q L) (incl_injective q L)).mp
    (CharZero.neg_eq_self_iff.mp eq))

#print axioms J_involutive
#print axioms H_involutive
#print axioms JH_commute
#print axioms ι_injective
#print axioms nonsquare

#print axioms eisenstein
#print axioms cyclotomic_irreducible
#print axioms ξ_primitive
#print axioms degree
end
end Proofs.Beal.VariableAmbient
