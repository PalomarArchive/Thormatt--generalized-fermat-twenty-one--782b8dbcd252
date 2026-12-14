module

public import Proofs.Beal.ElevenAffineDedekind
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! # The two projections of the variable-degree hyperelliptic cover

The presentations over the abscissa and ordinate lines are isomorphic.
For nonzero degree in characteristic zero the first yields the Dedekind
property. The second gives the integral basis and norm, including the
specialization formula at either branch. Neither construction needs a
nonsplit branch or a primitive root of unity.
-/

@[expose] public section
namespace Proofs.Beal.VariableCover

open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] (q : ℕ)

/-- The hyperelliptic presentation uses abscissa X and ordinate Y. -/
def branchPolynomial (c : k) : k[X] := X^q - C c

abbrev CoordinateRing (c : k) := QuadraticAlgebra k[X] (branchPolynomial q c) 0
abbrev ordinate (c : k) : CoordinateRing q c := QuadraticAlgebra.omega

theorem ordinate_sq (c : k) :
    ordinate q c ^ 2 = algebraMap k[X] (CoordinateRing q c) (branchPolynomial q c) := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

theorem eq_re_add_im_mul {c : k} (z : CoordinateRing q c) :
    z = algebraMap k[X] _ z.re + algebraMap k[X] _ z.im * ordinate q c := by
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

theorem curve_dedekind [NeZero q] [CharZero k] (c : k) (hc : c ≠ 0) :
    IsDedekindDomain (CoordinateRing q c) := by
  apply ElevenAffineDedekind.isDedekindDomain _
    (separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr (NeZero.ne q)) hc).squarefree
  intro hu
  have h := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_X_pow_sub_C] at h
  exact NeZero.ne q h

/-- The polynomial of the two branch ordinates of the cyclic degree q cover. -/
def branchPoly (d : k) : k[X] := X^2-C d
def coverPoly (d : k) : k[X][X] := X^q-C (branchPoly d)
abbrev Cover (d : k) := AdjoinRoot (coverPoly q d)
abbrev Curve (d : k) := CoordinateRing q (-d)

def abscissa (d : k) : Curve q d := algebraMap k[X] _ X
def atY (d : k) : k[X] →+* Curve q d :=
  eval₂RingHom ((algebraMap k[X] (Curve q d)).comp C) (ordinate q (-d))

theorem atY_branch (d : k) : atY q d (branchPoly d)=abscissa q d^q := by
  simp only [atY,branchPoly,map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C,RingHom.comp_apply,
    ordinate_sq,branchPolynomial,map_neg,sub_neg_eq_add,map_add,abscissa]
  ring

def toCurve (d : k) : Cover q d →+* Curve q d :=
  AdjoinRoot.lift (atY q d) (abscissa q d) (by simp [coverPoly,atY_branch])

def x (d : k) := AdjoinRoot.root (coverPoly q d)
def y (d : k) := algebraMap k[X] (Cover q d) X
def constMap (d : k) := (algebraMap k[X] (Cover q d)).comp C
def atX (d : k) : k[X] →+* Cover q d := eval₂RingHom (constMap q d) (x q d)

theorem x_pow (d : k) : x q d^q=algebraMap k[X] (Cover q d) (branchPoly d) := by
  have h := AdjoinRoot.mk_self (f:=coverPoly q d)
  change AdjoinRoot.mk (coverPoly q d) (X^q-C (branchPoly d))=0 at h
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h

theorem atX_branch (d : k) : atX q d (branchPolynomial q (-d))=y q d^2 := by
  rw [branchPolynomial,map_sub,map_pow]
  rw [show atX q d X=x q d from eval₂_X ..,show atX q d (C (-d))=constMap q d (-d) from eval₂_C ..]
  rw [map_neg,sub_neg_eq_add,x_pow]
  change (algebraMap k[X] (Cover q d)) (X^2-C d)+(algebraMap k[X] (Cover q d)) (C d)=_
  rw [map_sub,map_pow,sub_add_cancel]
  rfl

def fromCurve (d : k) : Curve q d →+* Cover q d where
  toFun z := atX q d z.re+atX q d z.im*y q d
  map_zero' := by simp
  map_one' := by change atX q d 1+atX q d 0*y q d=1; rw [map_one,map_zero,zero_mul,add_zero]
  map_add' z w := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add,add_mul]; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,
      zero_mul,add_zero,atX_branch]
    ring

@[simp] theorem fromCurve_poly (d : k) (p : k[X]) :
    fromCurve q d (algebraMap k[X] _ p)=atX q d p := by simp [fromCurve]
@[simp] theorem fromCurve_y (d : k) : fromCurve q d (ordinate q (-d))=y q d := by simp [fromCurve,ordinate]

theorem fromCurve_atY (d : k) (p : k[X]) :
    fromCurve q d (atY q d p)=algebraMap k[X] _ p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf,hg]
  | monomial n a =>
    simp [←C_mul_X_pow_eq_monomial,atY,atX,constMap,y]

theorem toCurve_atX (d : k) (p : k[X]) :
    toCurve q d (atX q d p)=algebraMap k[X] _ p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf,hg]
  | monomial n a =>
    simp [←C_mul_X_pow_eq_monomial,atX,constMap,x,toCurve,AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of,AdjoinRoot.lift_root,atY,abscissa]

def curveEquiv (d : k) : Cover q d ≃+* Curve q d :=
  RingEquiv.ofRingHom (toCurve q d) (fromCurve q d) (by
    apply RingHom.ext
    intro z
    change toCurve q d (atX q d z.re+atX q d z.im*y q d)=z
    rw [map_add,map_mul,toCurve_atX,toCurve_atX]
    rw [show toCurve q d (y q d)=ordinate q (-d) by simp [toCurve,y,AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of,atY]]
    exact (eq_re_add_im_mul q z).symm) (by
    apply RingHom.ext
    intro z
    change fromCurve q d (toCurve q d z)=z
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add f g hf hg => simpa only [map_add] using congrArg₂ (·+·) hf hg
      | monomial n a =>
        simp [←C_mul_X_pow_eq_monomial,toCurve,fromCurve_atY,abscissa,
          atX,AdjoinRoot.mk_C,AdjoinRoot.mk_X,x])

theorem cover_monic [NeZero q] (d : k) : (coverPoly q d).Monic := monic_X_pow_sub_C _ (NeZero.ne q)
theorem cover_degree (d : k) : (coverPoly q d).natDegree=q := natDegree_X_pow_sub_C _
variable [NeZero q]

abbrev basis (d : k) := AdjoinRoot.powerBasis' (cover_monic q d)

theorem cover_dedekind [CharZero k] {d : k} (hd : d≠0) : IsDedekindDomain (Cover q d) := by
  let : IsDedekindDomain (Curve q d) := curve_dedekind q _ (neg_ne_zero.mpr hd)
  let e := (curveEquiv q d).symm
  let : IsDomain (Cover q d) := (curveEquiv q d).injective.isDomain _
  let : IsIntegrallyClosed (Cover q d) := IsIntegrallyClosed.of_equiv e
  let : IsNoetherianRing (Cover q d) := isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  let : Module.Finite k[X] (Cover q d) := (basis q d).finite
  let : Ring.DimensionLEOne (Cover q d) := Ring.DimensionLEOne.of_isIntegral k[X] (Cover q d)
  exact { }

theorem norm_x [Fact (Odd q)] (d : k) : Algebra.norm k[X] (x q d)=branchPoly d := by
  have hmin : minpoly k[X] (x q d)=coverPoly q d := by
    apply eq_of_monic_of_dvd_of_natDegree_le (cover_monic q d) (minpoly.monic (basis q d).isIntegral_gen)
    · apply AdjoinRoot.mk_eq_zero.mp
      rw [←AdjoinRoot.aeval_eq]
      exact minpoly.aeval _ _
    · exact (basis q d).natDegree_minpoly.le
  change Algebra.norm k[X] (basis q d).gen=_
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  change (-1:k[X])^(coverPoly q d).natDegree*(minpoly k[X] (x q d)).coeff 0=_
  rw [hmin,cover_degree]
  simp [coverPoly, (Fact.out : Odd q).neg_one_pow, (NeZero.ne q).symm]

section Specialization

variable {T : Type*} [Field T] (s : k[X] →+* T) {d : k} (hs : s (branchPoly d)=0)

/-- Specialization at a branch point, sending the abscissa to zero. -/
def specialize : Cover q d →+* T :=
  AdjoinRoot.lift s 0 (by simp [coverPoly,hs,zero_pow (NeZero.ne q)])

theorem x_dvd_of_specialize_zero (hsKernel : ∀ p, s p=0 → branchPoly d ∣ p)
    {z : Cover q d} (hz : specialize q s hs z=0) : x q d ∣ z := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    obtain ⟨aux,hq⟩ := hsKernel (p.coeff 0) (by simpa [specialize,AdjoinRoot.lift_mk,eval₂_at_zero] using hz)
    have split := congrArg (AdjoinRoot.mk (coverPoly q d)) (divX_mul_X_add p)
    simp only [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at split
    rw [←split,hq,map_mul]
    apply dvd_add
    · exact dvd_mul_left _ _
    · rw [←AdjoinRoot.algebraMap_eq,←x_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (NeZero.ne q)) _

omit [NeZero q] in
theorem det_scalar_add_nilpotent {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n T}
    (hn : IsNilpotent N) (a : T) : (Matrix.scalar n a + N).det=a^Fintype.card n := by
  have hcp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (M := -N) hn.neg
  have eq := sub_eq_zero.mp hcp.eq_zero
  have h := congrArg (Polynomial.eval a) eq
  simpa only [Matrix.eval_charpoly,sub_neg_eq_add,eval_pow,eval_X] using h

/-- At total ramification the determinant of multiplication specializes to the
q-th power of the value in the residue field. -/
theorem specialize_norm (z : Cover q d) : s (Algebra.norm k[X] z) = specialize q s hs z^q := by
  classical
  let b := (basis q d).basis
  let M := s.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have scalar (p : k[X]) : M (algebraMap k[X] _ p)=Matrix.scalar _ (s p) := by
    change s.mapMatrix (Algebra.leftMulMatrix b (algebraMap k[X] _ p))=_
    rw [AlgHom.commutes]
    ext i j
    by_cases hij : i=j <;> simp [Matrix.algebraMap_eq_diagonal,Matrix.scalar_apply,hij]
  have mx : M (x q d)^q=0 := by
    rw [←map_pow,x_pow,scalar,hs,map_zero]
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    let aux := AdjoinRoot.mk (coverPoly q d) p.divX
    let a := p.coeff 0
    have split : aux*x q d+algebraMap k[X] (Cover q d) a=AdjoinRoot.mk _ p := by
      have e := congrArg (AdjoinRoot.mk (coverPoly q d)) (divX_mul_X_add p)
      simp only [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at e
      exact e
    have nil : IsNilpotent (M (aux*x q d)) := by
      refine ⟨q,?_⟩
      rw [←map_pow,mul_pow,map_mul,map_pow,map_pow,mx,mul_zero]
    rw [Algebra.norm_eq_matrix_det b,RingHom.map_det]
    change (M (AdjoinRoot.mk _ p)).det=_
    rw [←split,map_add,scalar,add_comm,det_scalar_add_nilpotent nil]
    have ev : specialize q s hs (x q d)=0 := AdjoinRoot.lift_root ..
    have ea : specialize q s hs (algebraMap k[X] _ a)=s a := AdjoinRoot.lift_of ..
    simp only [map_add,map_mul,ev,mul_zero,zero_add,ea,Fintype.card_fin]
    rw [show (basis q d).dim=q from cover_degree q d]

end Specialization
/-- Rotation of the abscissa is an automorphism over the entire ordinate line. -/
def scaleHom (d z : k) (hz : z^q=1) : Cover q d →ₐ[k[X]] Cover q d :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (algebraMap k[X] _ (C z)*x q d) (by
    change (X^q-C (branchPoly d)).eval₂ (algebraMap k[X] (Cover q d)) _=0
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,mul_pow,←map_pow,←map_pow,hz,map_one,map_one,one_mul,x_pow,sub_self])

omit [NeZero q] in
theorem scale_x (d z : k) (hz : z^q=1) :
    scaleHom q d z hz (x q d)=algebraMap k[X] _ (C z)*x q d := AdjoinRoot.liftAlgHom_root ..

theorem scale_inverse (d z w : k) (hz : z^q=1) (hw : w^q=1) (hzw : w*z=1) :
    (scaleHom q d z hz).comp (scaleHom q d w hw)=AlgHom.id _ _ := by
  apply (basis q d).algHom_ext
  change scaleHom q d z hz (scaleHom q d w hw (x q d))=x q d
  rw [scale_x,map_mul,AlgHom.commutes,scale_x,←mul_assoc,←map_mul,←map_mul,hzw,map_one,map_one,one_mul]

def rotation (d z : k) (hz : z^q=1) : Cover q d ≃ₐ[k[X]] Cover q d :=
  let hi : z⁻¹^q=1 := by rw [inv_pow,hz,inv_one]
  let nz : z≠0 := fun h => by simp [h, zero_pow (NeZero.ne q)] at hz
  AlgEquiv.ofAlgHom (scaleHom q d z hz) (scaleHom q d z⁻¹ hi)
    (scale_inverse q _ _ _ hz hi (inv_mul_cancel₀ nz))
    (scale_inverse q _ _ _ hi hz (mul_inv_cancel₀ nz))


/-- The power basis with its indices transported to the actual degree. -/
def finBasis (d : k) : Module.Basis (Fin q) k[X] (Cover q d) :=
  (basis q d).basis.reindex (finCongr (cover_degree q d))

theorem basis_val (d : k) (j : Fin q) : finBasis q d j = x q d^j.val := by
  rw [finBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

variable {q} {d : k}

scoped instance freeCover : Module.Free k[X] (Cover q d) :=
  Module.Free.of_basis (basis q d).basis

scoped instance finiteCover : Module.Finite k[X] (Cover q d) := (basis q d).finite

variable [IsDedekindDomain (Cover q d)]

def rotateClass (z : k) (hz : z^q=1) : ClassGroup (Cover q d) →* ClassGroup (Cover q d) :=
  ClassGroup.map (rotation q d z hz).toRingHom (rotation q d z hz).injective

#print axioms curveEquiv
#print axioms cover_dedekind
#print axioms norm_x
#print axioms specialize_norm
#print axioms rotation

end
end Proofs.Beal.VariableCover
