module

public import Proofs.Beal.ElevenAffineDedekind
public import Proofs.Beal.ElevenKummerHom
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! # The ordinate projection and seventh-power descent on the genus-three curve

Projection to the ordinate gives a free degree-seven cover, cyclic over
fields containing the seventh roots of unity. The
signed ratio of the two branch evaluations kills principal ideals modulo
seventh powers and recovers ordinary evaluation after taking its fourth power.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCover

open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k]

/-- The hyperelliptic presentation uses abscissa X and ordinate Y. -/
def branchPolynomial (c : k) : k[X] := X^7 - C c

abbrev CoordinateRing (c : k) := QuadraticAlgebra k[X] (branchPolynomial c) 0
abbrev ordinate (c : k) : CoordinateRing c := QuadraticAlgebra.omega

theorem ordinate_sq (c : k) :
    ordinate c ^ 2 = algebraMap k[X] (CoordinateRing c) (branchPolynomial c) := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

theorem eq_re_add_im_mul {c : k} (z : CoordinateRing c) :
    z = algebraMap k[X] _ z.re + algebraMap k[X] _ z.im * ordinate c := by
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

theorem septic_isDedekindDomain [CharZero k] (c : k) (hc : c ≠ 0) :
    IsDedekindDomain (CoordinateRing c) := by
  apply ElevenAffineDedekind.isDedekindDomain _
    (separable_X_pow_sub_C c (by norm_num) hc).squarefree
  intro hu
  have h := natDegree_eq_zero_of_isUnit hu
  simp at h

/-- The polynomial of the two branch ordinates of the cyclic degree-seven cover. -/
def branchPoly (d : k) : k[X] := X^2-C d
def coverPoly (d : k) : k[X][X] := X^7-C (branchPoly d)
abbrev Cover (d : k) := AdjoinRoot (coverPoly d)
abbrev Curve (d : k) := CoordinateRing (-d)

def abscissa (d : k) : Curve d := algebraMap k[X] _ X
def atY (d : k) : k[X] →+* Curve d :=
  eval₂RingHom ((algebraMap k[X] (Curve d)).comp C) (ordinate (-d))

theorem atY_branch (d : k) : atY d (branchPoly d)=abscissa d^7 := by
  simp only [atY,branchPoly,map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C,RingHom.comp_apply,
    ordinate_sq,branchPolynomial,map_neg,sub_neg_eq_add,map_add,abscissa]
  ring

def toCurve (d : k) : Cover d →+* Curve d :=
  AdjoinRoot.lift (atY d) (abscissa d) (by simp [coverPoly,atY_branch])

def x (d : k) := AdjoinRoot.root (coverPoly d)
def y (d : k) := algebraMap k[X] (Cover d) X
def constMap (d : k) := (algebraMap k[X] (Cover d)).comp C
def atX (d : k) : k[X] →+* Cover d := eval₂RingHom (constMap d) (x d)

theorem x_seventh (d : k) : x d^7=algebraMap k[X] (Cover d) (branchPoly d) := by
  have h := AdjoinRoot.mk_self (f:=coverPoly d)
  change AdjoinRoot.mk (coverPoly d) (X^7-C (branchPoly d))=0 at h
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h

theorem atX_branch (d : k) : atX d (branchPolynomial (-d))=y d^2 := by
  rw [branchPolynomial,map_sub,map_pow]
  rw [show atX d X=x d from eval₂_X ..,show atX d (C (-d))=constMap d (-d) from eval₂_C ..]
  rw [map_neg,sub_neg_eq_add,x_seventh]
  change (algebraMap k[X] (Cover d)) (X^2-C d)+(algebraMap k[X] (Cover d)) (C d)=_
  rw [map_sub,map_pow,sub_add_cancel]
  rfl

def fromCurve (d : k) : Curve d →+* Cover d where
  toFun z := atX d z.re+atX d z.im*y d
  map_zero' := by simp
  map_one' := by change atX d 1+atX d 0*y d=1; rw [map_one,map_zero,zero_mul,add_zero]
  map_add' z w := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add,add_mul]; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,
      zero_mul,add_zero,atX_branch]
    ring

@[simp] theorem fromCurve_poly (d : k) (p : k[X]) :
    fromCurve d (algebraMap k[X] _ p)=atX d p := by simp [fromCurve]
@[simp] theorem fromCurve_y (d : k) : fromCurve d (ordinate (-d))=y d := by simp [fromCurve,ordinate]

theorem fromCurve_atY (d : k) (p : k[X]) :
    fromCurve d (atY d p)=algebraMap k[X] _ p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf,hg]
  | monomial n a =>
    simp [←C_mul_X_pow_eq_monomial,atY,atX,constMap,y]

theorem toCurve_atX (d : k) (p : k[X]) :
    toCurve d (atX d p)=algebraMap k[X] _ p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf,hg]
  | monomial n a =>
    simp [←C_mul_X_pow_eq_monomial,atX,constMap,x,toCurve,AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of,AdjoinRoot.lift_root,atY,abscissa]

def curveEquiv (d : k) : Cover d ≃+* Curve d :=
  RingEquiv.ofRingHom (toCurve d) (fromCurve d) (by
    apply RingHom.ext
    intro z
    change toCurve d (atX d z.re+atX d z.im*y d)=z
    rw [map_add,map_mul,toCurve_atX,toCurve_atX]
    rw [show toCurve d (y d)=ordinate (-d) by simp [toCurve,y,AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of,atY]]
    exact (eq_re_add_im_mul z).symm) (by
    apply RingHom.ext
    intro z
    change fromCurve d (toCurve d z)=z
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add f g hf hg => simpa only [map_add] using congrArg₂ (·+·) hf hg
      | monomial n a =>
        simp [←C_mul_X_pow_eq_monomial,toCurve,fromCurve_atY,abscissa,
          atX,AdjoinRoot.mk_C,AdjoinRoot.mk_X,x])

theorem cover_monic (d : k) : (coverPoly d).Monic := monic_X_pow_sub_C _ (by decide)
theorem cover_degree (d : k) : (coverPoly d).natDegree=7 := natDegree_X_pow_sub_C _
abbrev basis (d : k) := AdjoinRoot.powerBasis' (cover_monic d)

theorem cover_dedekind [CharZero k] {d : k} (hd : d≠0) : IsDedekindDomain (Cover d) := by
  let : IsDedekindDomain (Curve d) := septic_isDedekindDomain _ (neg_ne_zero.mpr hd)
  let e := (curveEquiv d).symm
  let : IsDomain (Cover d) := (curveEquiv d).injective.isDomain _
  let : IsIntegrallyClosed (Cover d) := IsIntegrallyClosed.of_equiv e
  let : IsNoetherianRing (Cover d) := isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  let : Module.Finite k[X] (Cover d) := (basis d).finite
  let : Ring.DimensionLEOne (Cover d) := Ring.DimensionLEOne.of_isIntegral k[X] (Cover d)
  exact { }

theorem norm_x (d : k) : Algebra.norm k[X] (x d)=branchPoly d := by
  have hmin : minpoly k[X] (x d)=coverPoly d := by
    apply eq_of_monic_of_dvd_of_natDegree_le (cover_monic d) (minpoly.monic (basis d).isIntegral_gen)
    · apply AdjoinRoot.mk_eq_zero.mp
      rw [←AdjoinRoot.aeval_eq]
      exact minpoly.aeval _ _
    · exact (basis d).natDegree_minpoly.le
  change Algebra.norm k[X] (basis d).gen=_
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  change (-1:k[X])^(coverPoly d).natDegree*(minpoly k[X] (x d)).coeff 0=_
  rw [hmin,cover_degree]
  simp [coverPoly]
  ring

section Specialization

variable {T : Type*} [Field T] (s : k[X] →+* T) {d : k} (hs : s (branchPoly d)=0)

/-- Specialization at a branch point, sending the abscissa to zero. -/
def specialize : Cover d →+* T :=
  AdjoinRoot.lift s 0 (by simp [coverPoly,hs])

theorem x_dvd_of_specialize_zero (hsKernel : ∀ p, s p=0 → branchPoly d ∣ p)
    {z : Cover d} (hz : specialize s hs z=0) : x d ∣ z := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    obtain ⟨q,hq⟩ := hsKernel (p.coeff 0) (by simpa [specialize,AdjoinRoot.lift_mk,eval₂_at_zero] using hz)
    have split := congrArg (AdjoinRoot.mk (coverPoly d)) (divX_mul_X_add p)
    simp only [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at split
    rw [←split,hq,map_mul]
    apply dvd_add
    · exact dvd_mul_left _ _
    · rw [←AdjoinRoot.algebraMap_eq,←x_seventh]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 7≠0)) _

theorem det_scalar_add_nilpotent {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n T}
    (hn : IsNilpotent N) (a : T) : (Matrix.scalar n a + N).det=a^Fintype.card n := by
  have hcp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (M := -N) hn.neg
  have eq := sub_eq_zero.mp hcp.eq_zero
  have h := congrArg (Polynomial.eval a) eq
  simpa only [Matrix.eval_charpoly,sub_neg_eq_add,eval_pow,eval_X] using h

/-- At total ramification the determinant of multiplication specializes to the
seventh power of the value in the residue field. -/
theorem specialize_norm (z : Cover d) : s (Algebra.norm k[X] z) = specialize s hs z^7 := by
  classical
  let b := (basis d).basis
  let M := s.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have scalar (p : k[X]) : M (algebraMap k[X] _ p)=Matrix.scalar _ (s p) := by
    change s.mapMatrix (Algebra.leftMulMatrix b (algebraMap k[X] _ p))=_
    rw [AlgHom.commutes]
    ext i j
    by_cases hij : i=j <;> simp [Matrix.algebraMap_eq_diagonal,Matrix.scalar_apply,hij]
  have mx : M (x d)^7=0 := by
    rw [←map_pow,x_seventh,scalar,hs,map_zero]
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    let q := AdjoinRoot.mk (coverPoly d) p.divX
    let a := p.coeff 0
    have split : q*x d+algebraMap k[X] (Cover d) a=AdjoinRoot.mk _ p := by
      have e := congrArg (AdjoinRoot.mk (coverPoly d)) (divX_mul_X_add p)
      simp only [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at e
      exact e
    have nil : IsNilpotent (M (q*x d)) := by
      refine ⟨7,?_⟩
      rw [←map_pow,mul_pow,map_mul,map_pow,map_pow,mx,mul_zero]
    rw [Algebra.norm_eq_matrix_det b,RingHom.map_det]
    change (M (AdjoinRoot.mk _ p)).det=_
    rw [←split,map_add,scalar,add_comm,det_scalar_add_nilpotent nil]
    have ev : specialize s hs (x d)=0 := AdjoinRoot.lift_root ..
    have ea : specialize s hs (algebraMap k[X] _ a)=s a := AdjoinRoot.lift_of ..
    simp only [map_add,map_mul,ev,mul_zero,zero_add,ea,Fintype.card_fin]
    rw [show (basis d).dim=7 from cover_degree d]

end Specialization
/-- Rotation of the abscissa is an automorphism over the entire ordinate line. -/
def scaleHom (d z : k) (hz : z^7=1) : Cover d →ₐ[k[X]] Cover d :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (algebraMap k[X] _ (C z)*x d) (by
    change (X^7-C (branchPoly d)).eval₂ (algebraMap k[X] (Cover d)) _=0
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,mul_pow,←map_pow,←map_pow,hz,map_one,map_one,one_mul,x_seventh,sub_self])

theorem scale_x (d z : k) (hz : z^7=1) :
    scaleHom d z hz (x d)=algebraMap k[X] _ (C z)*x d := AdjoinRoot.liftAlgHom_root ..

theorem scale_inverse (d z w : k) (hz : z^7=1) (hw : w^7=1) (hzw : w*z=1) :
    (scaleHom d z hz).comp (scaleHom d w hw)=AlgHom.id _ _ := by
  apply (basis d).algHom_ext
  change scaleHom d z hz (scaleHom d w hw (x d))=x d
  rw [scale_x,map_mul,AlgHom.commutes,scale_x,←mul_assoc,←map_mul,←map_mul,hzw,map_one,map_one,one_mul]

def rotation (d z : k) (hz : z^7=1) : Cover d ≃ₐ[k[X]] Cover d :=
  let hi : z⁻¹^7=1 := by rw [inv_pow,hz,inv_one]
  let nz : z≠0 := fun h => by simp [h] at hz
  AlgEquiv.ofAlgHom (scaleHom d z hz) (scaleHom d z⁻¹ hi)
    (scale_inverse _ _ _ hz hi (inv_mul_cancel₀ nz))
    (scale_inverse _ _ _ hi hz (mul_inv_cancel₀ nz))

section Character

open ElevenBranchSymbol ElevenKummerHom

variable {T : Type*} [Field T] [Algebra k T] {d : k} [Fact (Irreducible (branchPoly d))]
variable (B : T) (hB : B^2=algebraMap k T d)

def evalRoot (v : T) : k[X] →+* T := (aeval v).toRingHom

omit [Fact (Irreducible (branchPoly d))] in
include hB in
theorem evalRoot_branch : evalRoot B (branchPoly d)=0 := by simp [evalRoot,branchPoly,hB]
omit [Fact (Irreducible (branchPoly d))] in
include hB in
theorem neg_square : (-B)^2=algebraMap k T d := by simpa only [neg_sq] using hB

def rootMap : AdjoinRoot (branchPoly d) →+* T :=
  AdjoinRoot.lift (algebraMap k T) B (evalRoot_branch B hB)

theorem branch_kernel (v : T) (hv : v^2=algebraMap k T d) (p : k[X]) :
    evalRoot v p=0 ↔ branchPoly d ∣ p := by
  rw [←AdjoinRoot.mk_eq_zero]
  exact (map_eq_zero (rootMap v hv) (a:=AdjoinRoot.mk _ p))

def signedSymbol : k[X]⁰ →* Tˣ :=
  (Units.map (rootMap B hB).toMonoidHom).comp (symbol (branchPoly d)) /
    (Units.map (rootMap (-B) (neg_square B hB)).toMonoidHom).comp (symbol (branchPoly d))

theorem signed_unramified (p : k[X]⁰) (hp : ¬ branchPoly d ∣ (p:k[X])) :
    (signedSymbol B hB p:T)=evalRoot B (p:k[X])/evalRoot (-B) (p:k[X]) := by
  simp only [signedSymbol,MonoidHom.div_apply,MonoidHom.comp_apply,Units.val_div_eq_div_val,Units.coe_map]
  change rootMap B hB (symbol (branchPoly d) p : AdjoinRoot _) /
    rootMap (-B) (neg_square B hB) (symbol (branchPoly d) p : AdjoinRoot _) = _
  rw [symbol_of_not_dvd _ _ hp]
  simp only [signedValue,map_div₀,map_mul,map_pow,map_neg,map_one]
  have atRoot (v : T) (hv : v^2=algebraMap k T d) (q : k[X]) :
      rootMap v hv (AdjoinRoot.mk _ q)=evalRoot v q := AdjoinRoot.lift_mk ..
  have atConst (v : T) (hv : v^2=algebraMap k T d) (a : k) :
      rootMap v hv (algebraMap k _ a)=algebraMap k T a := AdjoinRoot.lift_of ..
  rw [atRoot,atRoot,atConst,atConst]
  have lc := (algebraMap k T).injective.ne (leadingCoeff_ne_zero.mpr (nonZeroDivisors.coe_ne_zero p))
  have ln : algebraMap k T (p:k[X]).leadingCoeff≠0 := by simpa only [map_zero] using lc
  rw [div_div_div_cancel_right₀ ln,mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

def seventhPowers (T : Type*) [Field T] := (powMonoidHom 7 : Tˣ →* Tˣ).range
abbrev SeventhClasses (T : Type*) [Field T] := Tˣ ⧸ seventhPowers T

variable [IsDedekindDomain (Cover d)]
local instance freeCover : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance finiteCover : Module.Finite k[X] (Cover d) := (basis d).finite

def normPolynomial (z : Cover d) (hz : z≠0) : k[X]⁰ :=
  ⟨Algebra.norm k[X] z,mem_nonZeroDivisors_of_ne_zero (Algebra.norm_ne_zero_iff.mpr hz)⟩

/-- The branch factor has trivial signed character. For all other factors,
the determinant at either branch is a seventh power. -/
theorem principal_seventh (z : Cover d) (hz : z≠0) :
    signedSymbol B hB (normPolynomial z hz)∈seventhPowers T := by
  generalize hn : (Algebra.norm k[X] z).natDegree=n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    let p := normPolynomial z hz
    by_cases hdvd : branchPoly d ∣ (p:k[X])
    · have zeroNorm := (branch_kernel B hB _).mpr hdvd
      change evalRoot B (Algebra.norm k[X] z)=0 at zeroNorm
      rw [specialize_norm _ (evalRoot_branch B hB),pow_eq_zero_iff (by decide : 7≠0)] at zeroNorm
      obtain ⟨w,hw⟩ := x_dvd_of_specialize_zero _ (evalRoot_branch B hB)
        (fun q => (branch_kernel B hB q).mp) zeroNorm
      have nw : w≠0 := fun he => hz (by rw [hw,he,mul_zero])
      have norm := congrArg (Algebra.norm k[X]) hw
      rw [map_mul,norm_x] at norm
      have smaller := congrArg natDegree norm
      rw [natDegree_mul (Fact.out : Irreducible (branchPoly d)).ne_zero (Algebra.norm_ne_zero_iff.mpr nw),
        show (branchPoly d).natDegree=2 from natDegree_X_pow_sub_C _,hn] at smaller
      let b : k[X]⁰ := ⟨branchPoly d,mem_nonZeroDivisors_of_ne_zero (Fact.out : Irreducible _).ne_zero⟩
      have hb : signedSymbol B hB b=1 := by
        change Units.map _ (symbol _ b) / Units.map _ (symbol _ b)=1
        rw [show symbol _ b=1 from symbol_branch _,map_one,map_one,div_one]
      rw [show normPolynomial z hz=b*normPolynomial w nw from Subtype.ext norm,map_mul,hb,one_mul]
      exact ih _ (by omega) w nw rfl
    · have plus := specialize_norm (evalRoot B) (evalRoot_branch B hB) z
      have minus := specialize_norm (evalRoot (-B)) (evalRoot_branch (-B) (neg_square B hB)) z
      have val := signed_unramified B hB p hdvd
      change (signedSymbol B hB p:T)=evalRoot B (Algebra.norm k[X] z)/evalRoot (-B) (Algebra.norm k[X] z) at val
      rw [plus,minus,←div_pow] at val
      let r := specialize _ (evalRoot_branch B hB) z / specialize _ (evalRoot_branch (-B) (neg_square B hB)) z
      have nr : r≠0 := by
        intro hr
        exact (Units.ne_zero (signedSymbol B hB p)) (val.trans ((congrArg (·^7) hr).trans (zero_pow (by decide))))
      exact ⟨Units.mk0 r nr,Units.ext val.symm⟩

def normGenerator (I : (Ideal (Cover d))⁰) : k[X]⁰ :=
  ⟨Submodule.IsPrincipal.generator (Ideal.relNorm k[X] (I : Ideal (Cover d))),
    mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.coe_ne_zero I
      (Ideal.relNorm_eq_bot_iff.mp ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr h))⟩

omit [Fact (Irreducible (branchPoly d))] in
theorem span_generator (I : (Ideal (Cover d))⁰) :
    Ideal.span {(normGenerator I:k[X])}=Ideal.relNorm k[X] (I:Ideal (Cover d)) :=
  Ideal.span_singleton_generator _

theorem signed_generator_eq (I : (Ideal (Cover d))⁰) (p : k[X]⁰)
    (eq : Ideal.relNorm k[X] (I:Ideal (Cover d))=Ideal.span {(p:k[X])}) :
    signedSymbol B hB (normGenerator I)=signedSymbol B hB p := by
  have h := symbol_eq_of_associated (branchPoly d)
    (Ideal.span_singleton_eq_span_singleton.mp ((span_generator I).trans eq))
  change Units.map _ (symbol _ (normGenerator I)) / Units.map _ (symbol _ (normGenerator I))=_
  rw [h]
  rfl

def idealCharacter : (Ideal (Cover d))⁰ →* Tˣ where
  toFun I := signedSymbol B hB (normGenerator I)
  map_one' := by
    exact (signed_generator_eq B hB 1 1 (by simp)).trans (map_one _)
  map_mul' I J := by
    apply (signed_generator_eq B hB (I*J) (normGenerator I*normGenerator J) ?_).trans (map_mul _ _ _)
    change Ideal.relNorm k[X] ((I:Ideal (Cover d))*(J:Ideal (Cover d)))=_
    rw [map_mul,←span_generator,←span_generator,Ideal.span_singleton_mul_span_singleton]
    rfl

/-- The signed branch ratio descends through principal ideals. -/
def signedCharacter : ClassGroup (Cover d) →* SeventhClasses T :=
  descendIdealHom ((QuotientGroup.mk' (seventhPowers T)).comp (idealCharacter B hB)) (by
    intro z hz
    apply (QuotientGroup.eq_one_iff _).mpr
    change signedSymbol B hB (normGenerator (principalIdeal z hz))∈seventhPowers T
    rw [signed_generator_eq B hB _ (normPolynomial z hz) (by
      change Ideal.relNorm k[X] (Ideal.span {z})=Ideal.span {Algebra.norm k[X] z}
      rw [Ideal.relNorm_singleton,Algebra.intNorm_eq_norm])]
    exact principal_seventh B hB z hz)

/-- Taking the fourth power of the signed ratio recovers ordinary evaluation,
since four is the inverse of two modulo seven. -/
def curveCharacter : ClassGroup (Cover d) →* SeventhClasses T :=
  { toFun := fun P => (signedCharacter B hB P)^4
    map_one' := by rw [map_one,one_pow]
    map_mul' := by intro P Q; rw [map_mul]; exact mul_pow (signedCharacter B hB P) (signedCharacter B hB Q) 4 }

theorem character_mk0 (I : (Ideal (Cover d))⁰) :
    curveCharacter B hB (ClassGroup.mk0 I)=
      ((QuotientGroup.mk' (seventhPowers T)) (signedSymbol B hB (normGenerator I)))^4 := by
  change (signedCharacter B hB (ClassGroup.mk0 I))^4=_
  rw [signedCharacter,descendIdealHom_mk0]
  rfl

def rotateClass (z : k) (hz : z^7=1) : ClassGroup (Cover d) →* ClassGroup (Cover d) :=
  ClassGroup.map (rotation d z hz).toRingHom (rotation d z hz).injective

theorem character_rotate (z : k) (hz : z^7=1) (P : ClassGroup (Cover d)) :
    curveCharacter B hB (rotateClass z hz P)=curveCharacter B hB P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let e := rotation d z hz
  change curveCharacter B hB (ClassGroup.map e.toRingHom e.injective (ClassGroup.mk0 I))=_
  rw [ClassGroup.map_mk0 e.toRingHom e.injective I,character_mk0,character_mk0]
  congr 3
  apply Subtype.ext
  change Submodule.IsPrincipal.generator (Ideal.relNorm k[X] ((I:Ideal (Cover d)).map (rotation d z hz)))=_
  rw [Ideal.relNorm_map_algEquiv]
  rfl

/-- The ordinary character kills every image of the isogeny one minus rotation. -/
theorem character_isogeny (z : k) (hz : z^7=1) (P : ClassGroup (Cover d)) :
    curveCharacter B hB (P / rotateClass z hz P)=1 := by
  rw [_root_.map_div,character_rotate]
  exact div_self' (curveCharacter B hB P)

/-- The ideal of an ordinary rational point on the cyclic cover. -/
def pointEvaluation (a b : k) (hc : a^7=b^2-d) : Cover d →+* k :=
  AdjoinRoot.lift (evalRingHom b) a (by
    rw [coverPoly,eval₂_sub,eval₂_X_pow,eval₂_C]
    change a^7-(branchPoly d).eval b=0
    simp [branchPoly,hc])

omit [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover d)] in
theorem pointEvaluation_base (a b : k) (hc : a^7=b^2-d) (p : k[X]) :
    pointEvaluation a b hc (algebraMap k[X] _ p)=p.eval b := AdjoinRoot.lift_of ..

def pointIdeal (a b : k) (hc : a^7=b^2-d) := RingHom.ker (pointEvaluation a b hc)

omit [Fact (Irreducible (branchPoly d))] in
theorem pointNorm [CharZero k] (a b : k) (hc : a^7=b^2-d) :
    Ideal.relNorm k[X] (pointIdeal a b hc)=Ideal.span {X-C b} := by
  classical
  let P := pointIdeal a b hc
  let p := RingHom.ker (evalRingHom b)
  have surj : Function.Surjective (pointEvaluation a b hc) :=
    fun t => ⟨algebraMap k[X] _ (C t),(pointEvaluation_base a b hc _).trans (eval_C ..)⟩
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ surj
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun t => ⟨C t,eval_C ..⟩)
  let : P.LiesOver p := ⟨by
    ext q
    exact (pointEvaluation_base a b hc q).symm.congr_left⟩
  have deg : P.inertiaDeg k[X]=1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal p P]
    let := Ideal.Quotient.field p
    let := Ideal.Quotient.field P
    apply Module.finrank_of_bijective_algebraMap
    refine ⟨FaithfulSMul.algebraMap_injective (k[X] ⧸ p) (Cover d ⧸ P),?_⟩
    intro u
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨Ideal.Quotient.mk p (C (pointEvaluation a b hc w)),?_⟩
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    apply Ideal.Quotient.eq.mpr
    change pointEvaluation a b hc (_-w)=0
    rw [map_sub,pointEvaluation_base,eval_C,sub_self]
  change Ideal.relNorm k[X] P=_
  rw [Ideal.relNorm_eq_pow_of_isMaximal P p,deg,pow_one]
  exact ker_evalRingHom b

omit [Fact (Irreducible (branchPoly d))] in
theorem pointNonzero (a b : k) (hc : a^7=b^2-d) : pointIdeal a b hc≠⊥ := by
  intro eq
  have m : algebraMap k[X] (Cover d) (X-C b)∈pointIdeal a b hc := by
    change pointEvaluation a b hc _=0
    rw [pointEvaluation_base,eval_sub,eval_X,eval_C,sub_self]
  rw [eq,Ideal.mem_bot] at m
  exact (X_sub_C_ne_zero b) ((FaithfulSMul.algebraMap_injective k[X] (Cover d)) (m.trans (map_zero _).symm))

def pointIdealClass (a b : k) (hc : a^7=b^2-d) : ClassGroup (Cover d) :=
  ClassGroup.mk0 ⟨pointIdeal a b hc,mem_nonZeroDivisors_of_ne_zero (pointNonzero a b hc)⟩

/-- The signed ideal character evaluated at a rational point. -/
theorem signed_point [CharZero k] (a b : k) (hc : a^7=b^2-d) :
    ∃ t : Tˣ, (t:T)=(algebraMap k T b-B)/(algebraMap k T b+B) ∧
      signedCharacter B hB (pointIdealClass a b hc)=QuotientGroup.mk' (seventhPowers T) t := by
  let q : k[X]⁰ := ⟨X-C b,mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩
  have nd : ¬branchPoly d ∣ (q:k[X]) := by
    intro h
    have deg := natDegree_le_of_dvd h (X_sub_C_ne_zero b)
    rw [show (branchPoly d).natDegree=2 from natDegree_X_pow_sub_C _,
      show (q:k[X]).natDegree=1 from natDegree_X_sub_C b] at deg
    omega
  refine ⟨signedSymbol B hB q,?_,?_⟩
  · rw [signed_unramified _ _ _ nd]
    simp only [q,evalRoot,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_sub,aeval_X,aeval_C]
    rw [show B-algebraMap k T b= -(algebraMap k T b-B) by abel,
      show -B-algebraMap k T b= -(algebraMap k T b+B) by abel,neg_div_neg_eq]
  · rw [pointIdealClass,signedCharacter,descendIdealHom_mk0]
    change QuotientGroup.mk' (seventhPowers T) (signedSymbol B hB (normGenerator _))=_
    let I : (Ideal (Cover d))⁰ := ⟨pointIdeal a b hc,mem_nonZeroDivisors_of_ne_zero (pointNonzero a b hc)⟩
    have nI : Ideal.relNorm k[X] (I:Ideal (Cover d))=Ideal.span {(q:k[X])} := pointNorm a b hc
    exact congrArg (QuotientGroup.mk' (seventhPowers T)) (signed_generator_eq B hB I q nI)

theorem ordinary_point [CharZero k] (a b : k) (hc : a^7=b^2-d) (a0 : a≠0) :
    ∃ u : Tˣ, (u:T)=algebraMap k T b-B ∧
      curveCharacter B hB (pointIdealClass a b hc)=QuotientGroup.mk' (seventhPowers T) u := by
  obtain ⟨t,ht,he⟩ := signed_point B hB a b hc
  let i := algebraMap k T
  have product : (i b-B)*(i b+B)=i a^7 := by
    have h := congrArg i hc
    rw [map_pow,map_sub,map_pow] at h
    change B^2=i d at hB
    linear_combination -hB-h
  have na : i a≠0 := (map_ne_zero i).mpr a0
  have pos := (mul_ne_zero_iff.mp (product ▸ pow_ne_zero 7 na))
  let u := Units.mk0 _ pos.1
  let r := Units.mk0 (i a) na
  change (t:T)=(i b-B)/(i b+B) at ht
  have eq : t^4=u*(u/r^4)^7 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_div_eq_div_val,Units.val_mk0,u,r]
    have ev : (t:T)=(i b-B)^2/(i a)^7 := by
      rw [ht,←product]
      field_simp [pos.1,pos.2]
    rw [ev]
    ring
  refine ⟨u,rfl,?_⟩
  change (signedCharacter B hB (pointIdealClass a b hc))^4=_
  rw [he,←map_pow,eq,map_mul]
  have zero : QuotientGroup.mk' (seventhPowers T) ((u/r^4)^7)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [zero]; exact mul_one (QuotientGroup.mk' (seventhPowers T) u)

/-- Closed point formula for the signed character. The exponent is the residue
degree over the ordinate. Products of these values handle arbitrary effective
divisors with multiplicities by the class-group homomorphism law. -/
theorem signed_closed_point [CharZero k] (P : Ideal (Cover d)) [P.IsMaximal]
    (nz : P≠⊥) (p : k[X]) (hp : Irreducible p) (away : ¬branchPoly d ∣ p)
    [P.LiesOver (Ideal.span {p})] :
    ∃ t : Tˣ, (t:T)=evalRoot B p/evalRoot (-B) p ∧
      signedCharacter B hB (ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero nz⟩)=
        (QuotientGroup.mk' (seventhPowers T) t)^P.inertiaDeg k[X] := by
  let prime : k[X]⁰ := ⟨p,mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
  let I : (Ideal (Cover d))⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero nz⟩
  have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  have norm : Ideal.relNorm k[X] (I:Ideal (Cover d))=Ideal.span {((prime^P.inertiaDeg k[X]:k[X]⁰):k[X])} := by
    rw [Ideal.relNorm_eq_pow_of_isMaximal P (Ideal.span {p}),Ideal.span_singleton_pow]
    rfl
  refine ⟨signedSymbol B hB prime,signed_unramified B hB prime away,?_⟩
  rw [signedCharacter,descendIdealHom_mk0]
  change QuotientGroup.mk' (seventhPowers T) (signedSymbol B hB (normGenerator I))=_
  rw [signed_generator_eq B hB I _ norm,map_pow,map_pow]

end Character

#print axioms cover_dedekind
#print axioms character_isogeny
#print axioms signed_point
#print axioms ordinary_point
#print axioms signed_closed_point

end
end Proofs.Beal.FortyOneCover
