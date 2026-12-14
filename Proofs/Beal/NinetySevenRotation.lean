module

public import Proofs.Beal.SeventeenCyclicIdealLift
public import Proofs.Beal.SeventeenLocalInterpolation
public import Proofs.Beal.SeventeenOcticJacobian
import all Proofs.Beal.SeventeenOcticJacobian
import all Proofs.Beal.SeventeenLocalInterpolation
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! # Fifth torsion on the local curves for exponent 97 -/

@[expose] public section
namespace Proofs.Beal.NinetySevenRotation
open Polynomial ElevenMumfordReduce ElevenAffineRing SeventeenCurveDescent SeventeenRotationKernel
open scoped nonZeroDivisors
noncomputable section

section Quintic
variable {k : Type*} [Field k] [CharZero k] {d : k} (nonsquare : ∀ y : k, y^2 ≠ d)
variable {z : k} (hz : IsPrimitiveRoot z 5)

include nonsquare in
omit [CharZero k] in
private theorem parameter_ne_zero : d ≠ 0 := fun h => nonsquare 0 (by simp [h])

variable [IsDedekindDomain (Cover d)]
include nonsquare hz in
private theorem fixed (P : ClassGroup (Cover d))
    (fix : rotateClass z hz.pow_eq_one P=P) : P=1 := by
  let : IsDedekindDomain (Curve d) :=
    ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr (parameter_ne_zero nonsquare))
  let e := ClassGroup.mulEquiv (curveEquiv d).symm
  obtain ⟨u,v,mon,deg,_,cu,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P)
  have pp : P=pairClass d u v := e.symm_apply_eq.mp rep
  rw [pp,rotate_pair] at fix
  let s := substitute z u
  have hn := hz.ne_zero (by decide : 5≠0)
  have sd : s.natDegree=u.natDegree := by rw [show s=u.comp (C z*X) from rfl,natDegree_comp,
    natDegree_C_mul_X _ hn,mul_one]
  have sn : s≠0 := fun h => mon.ne_zero ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hn)).mp h)
  have cv : u∣branchPolynomial (-d)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cu
  have ce : (branchPolynomial (-d)).comp (C z*X)=branchPolynomial (-d) := by
    simp only [branchPolynomial,sub_comp,pow_comp,X_comp,C_comp,mul_pow,←map_pow,hz.pow_eq_one,
      map_one,one_mul]
  have cs := map_dvd (compRingHom (C z*X)) cv
  simp only [coe_compRingHom_apply,sub_comp,pow_comp,ce] at cs
  obtain ⟨coef,hcoef⟩ := reduced_abscissas (branchPolynomial_squarefree (neg_ne_zero.mpr (parameter_ne_zero nonsquare)))
    two_ne_zero mon.ne_zero sn deg (sd ▸ deg) cv cs (e.injective fix.symm)
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp coef.isUnit
  rw [←ha] at hcoef
  have c0 := SeventeenKummerEvaluation.constant_ne_zero nonsquare (by simpa [branchPolynomial] using cv)
  rw [coeff_zero_eq_eval_zero] at c0
  have atZero := congrArg (eval 0) hcoef
  change _=(u.comp (C z*X)).eval 0 at atZero
  simp only [eval_comp,eval_mul,eval_C,eval_X,mul_zero] at atZero
  have a1 : a=1 := mul_left_cancel₀ c0 (atZero.trans (mul_one _).symm)
  have lc := congrArg leadingCoeff hcoef
  change _=(u.comp (C z*X)).leadingCoeff at lc
  rw [leadingCoeff_mul,mon.leadingCoeff,one_mul,leadingCoeff_C,leadingCoeff_comp (by rw [natDegree_C_mul_X _ hn]; decide),
    mon.leadingCoeff,one_mul,leadingCoeff_C_mul_X,a1] at lc
  have h5 := hz.dvd_of_pow_eq_one _ lc.symm
  have u1 := mon.natDegree_eq_zero.mp (show u.natDegree=0 by omega)
  rw [pp,u1,pairClass,SeventeenOcticJacobian.pair_one,map_one]

include nonsquare hz in
/-- Multiplication by five on the curve class group is injective over any
characteristic-zero field containing the rotation and missing the branch roots. -/
theorem fifth_injective :
    Function.Injective (fun P : Additive (ClassGroup (Cover d)) => (5:ℕ) • P) := by
  let turn := (rotateClass (d:=d) z hz.pow_eq_one).toAdditive
  let step (x : Additive (ClassGroup (Cover d))) := x-turn x
  have inj : Function.Injective step := by
    intro x y eqn
    have same : rotateClass z hz.pow_eq_one (x.toMul/y.toMul)=x.toMul/y.toMul := by
      rw [_root_.map_div]
      exact (div_eq_div_iff_div_eq_div.mp (congrArg Additive.toMul eqn)).symm
    exact Additive.toMul.injective (div_eq_one.mp (fixed nonsquare hz _ same))
  have orbit (x : Additive (ClassGroup (Cover d))) :
      x+turn x+turn (turn x)+turn (turn (turn x))+turn (turn (turn (turn x)))=0 := by
    let v := x+turn x+turn (turn x)+turn (turn (turn x))+turn (turn (turn (turn x)))
    have h : turn (turn (turn (turn (turn x))))=x :=
      SeventeenCyclicIdealLift.class_period d z hz x.toMul
    have invariant : turn v=v := by simp only [v,map_add,h]; abel
    exact Additive.toMul.injective (fixed nonsquare hz v.toMul (congrArg Additive.toMul invariant))
  have fourth (x : Additive (ClassGroup (Cover d))) : step (step (step (step x)))=
      -turn (5 • x)+turn (turn (5 • x))-turn (turn (turn (5 • x))) := by
    simp only [step,map_sub,map_nsmul]
    linear_combination (norm := abel) orbit x
  intro x y eqn
  apply inj
  apply inj
  apply inj
  apply inj
  rw [fourth,fourth]
  change (5:ℕ) • x=(5:ℕ) • y at eqn
  rw [eqn]
end Quintic

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

abbrev Residue := GaloisField 5 96
abbrev Integers := WittVector 5 Residue
abbrev Unramified := FractionRing Integers

theorem has_residue_root : ∃ u : Residue, IsPrimitiveRoot u 97 := by
  have divides : 97 ∣ Nat.card Residueˣ := by
    rw [Nat.card_units,GaloisField.card 5 96 (by decide)]
    decide +kernel
  obtain ⟨u,ord⟩ := exists_prime_orderOf_dvd_card' (G:=Residueˣ) 97 divides
  exact ⟨u,IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ord)⟩

def residueRoot : Residue := Classical.choose has_residue_root
private theorem residue_primitive : IsPrimitiveRoot residueRoot 97 := Classical.choose_spec has_residue_root

def liftRoot := WittVector.teichmuller 5 residueRoot
private theorem lift_primitive : IsPrimitiveRoot liftRoot 97 := by
  apply residue_primitive.map_of_injective (f:=WittVector.teichmuller 5)
  exact fun _ _ h => congrArg (fun x : Integers => x.coeff 0) h

instance : CharZero Integers := by
  let i := algebraMap (ZMod 5) Residue
  let f := (WittVector.map i (p:=5)).comp (WittVector.equiv 5).symm.toRingHom
  exact charZero_of_injective_ringHom (f:=f)
    ((WittVector.map_injective i i.injective).comp (WittVector.equiv 5).symm.injective)

private abbrev integerFrob := WittVector.map (iterateFrobenius Residue 5 48) (p:=5)
def fieldFrob : Unramified →+* Unramified :=
  IsFractionRing.map (WittVector.map_injective (p:=5) _ (iterateFrobenius Residue 5 48).injective)

private theorem frob_root : fieldFrob (algebraMap Integers Unramified liftRoot) =
    (algebraMap Integers Unramified liftRoot)⁻¹ := by
  have product : iterateFrobenius Residue 5 48 residueRoot * residueRoot = 1 := by
    change residueRoot^(5^48) * residueRoot = 1
    rw [←pow_succ]
    apply (residue_primitive.pow_eq_one_iff_dvd _).mpr
    decide +kernel
  have h : integerFrob liftRoot * liftRoot = 1 := by
    unfold integerFrob liftRoot
    rw [WittVector.map_teichmuller,←map_mul,product,map_one]
  apply eq_inv_of_mul_eq_one_left
  unfold fieldFrob IsFractionRing.map
  rw [IsLocalization.map_eq,←map_mul,h,map_one]

private abbrev maximal : Ideal Integers := Ideal.span {(5:Integers)}
private theorem prime_five : Prime (5:Integers) := (WittVector.irreducible 5).prime
private def shifted : Integers[X] := X^4+C 5*X^3+C 10*X^2+C 10*X+C 5

private theorem shifted_irr : Irreducible shifted := by
  have mon : shifted.Monic := by unfold shifted; monicity <;> decide
  have deg : shifted.degree=4 := by unfold shifted; compute_degree <;> norm_num
  obtain ⟨_,hunit,_⟩ := prime_five
  apply irreducible_of_eisenstein_criterion (P:=maximal)
    ((Ideal.span_singleton_prime (by norm_num)).mpr prime_five)
  · rw [mon,Ideal.mem_span_singleton]
    exact fun h => hunit (isUnit_of_dvd_one h)
  · intro n hn
    rw [deg] at hn
    have lt : n<4 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_X_pow,coeff_X]
    all_goals exact ⟨2,by norm_num⟩
  · rw [deg]; decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simp only [shifted,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C_zero]
    norm_num
    intro e
    obtain ⟨c,hc⟩ := e
    apply hunit
    apply isUnit_of_dvd_one
    exact ⟨c,mul_left_cancel₀ (by norm_num : (5:Integers)≠0) (by linear_combination hc)⟩
  · exact mon.isPrimitive

/-- The fifth cyclotomic polynomial stays irreducible even over the larger
unramified conductor-97 local field. -/
theorem cyclotomic_irreducible : Irreducible (cyclotomic 5 Unramified) := by
  rw [←map_cyclotomic 5 (algebraMap Integers Unramified)]
  apply ((cyclotomic.monic 5 Integers).irreducible_iff_irreducible_map_fraction_map (K:=Unramified)).mp
  apply (MulEquiv.irreducible_iff (taylorEquiv (1:Integers))).mp
  have eq : taylorEquiv (1:Integers) (cyclotomic 5 Integers)=shifted := by
    rw [cyclotomic_prime]
    have tx : taylorEquiv (1:Integers) X=X+C 1 := taylor_X 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_pow,tx]
    unfold shifted
    simp only [map_ofNat,map_one]
    norm_num
    ring
  rw [eq]
  exact shifted_irr


abbrev phi := cyclotomic 5 Unramified
instance : Fact (Irreducible phi) := ⟨cyclotomic_irreducible⟩
abbrev Ambient := AdjoinRoot phi

def conjugation : Ambient →+* Ambient := AdjoinRoot.map fieldFrob phi phi (by rw [map_cyclotomic])
instance : CharZero Ambient :=
  charZero_of_injective_ringHom (AdjoinRoot.of phi).injective

def z : Ambient := AdjoinRoot.of phi (algebraMap Integers Unramified liftRoot)
theorem z_primitive : IsPrimitiveRoot z 97 :=
  (lift_primitive.map_of_injective (IsFractionRing.injective Integers Unramified)).map_of_injective
    (AdjoinRoot.of phi).injective
theorem conjugate_z : conjugation z=z⁻¹ := by
  unfold conjugation z
  rw [AdjoinRoot.map_of,frob_root,map_inv₀]


/-- The embedding of the rational 5-adic integers and their fraction field. -/
def padicIntegers : ℤ_[5] →+* Integers :=
  (WittVector.map (algebraMap (ZMod 5) Residue)).comp (WittVector.equiv 5).symm.toRingHom

def padics : ℚ_[5] →+* Unramified := IsFractionRing.map (j:=padicIntegers)
  ((WittVector.map_injective _ (algebraMap (ZMod 5) Residue).injective).comp
    (WittVector.equiv 5).symm.injective)

private theorem frob_padics (a : ℚ_[5]) : fieldFrob (padics a)=padics a := by
  have h : fieldFrob.comp padics = padics := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[5])
    intro b
    simp only [RingHom.comp_apply,padics,fieldFrob,IsFractionRing.map,IsLocalization.map_eq]
    apply congrArg (algebraMap Integers Unramified)
    ext n
    simp only [padicIntegers,RingHom.comp_apply,WittVector.map_coeff]
    exact DFunLike.congr_fun (Subsingleton.elim
      ((iterateFrobenius Residue 5 48).comp (algebraMap (ZMod 5) Residue))
      (algebraMap (ZMod 5) Residue)) _
  exact DFunLike.congr_fun h a

abbrev xi := AdjoinRoot.root phi
abbrev traceZ := z+z⁻¹
/-- The coefficient field of the rotated curve, generated over ℚ₅ by the real
cyclotomic trace and the fifth root. The branch root lives upstairs. -/
def small : Subfield Ambient :=
  Subfield.closure (Set.range ((AdjoinRoot.of phi).comp padics) ∪ {traceZ,xi})

private theorem fixed_on_small (y : small) : conjugation (y:Ambient)=(y:Ambient) := by
  have le : small ≤ conjugation.eqLocusField (RingHom.id Ambient) := by
    apply Subfield.closure_le.mpr
    rintro x (⟨a,rfl⟩ | hx)
    · change conjugation (AdjoinRoot.of phi (padics a))=AdjoinRoot.of phi (padics a)
      unfold conjugation
      rw [AdjoinRoot.map_of,frob_padics]
    · rcases hx with (rfl | hx)
      · change conjugation (z+z⁻¹)=z+z⁻¹
        rw [map_add,map_inv₀,conjugate_z,inv_inv,add_comm]
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact AdjoinRoot.map_root fieldFrob phi phi _
  exact le y.property

def fifthRoot : small := ⟨xi,Subfield.subset_closure (Or.inr (Or.inr rfl))⟩
theorem fifthRoot_primitive : IsPrimitiveRoot fifthRoot 5 := by
  apply IsPrimitiveRoot.of_map_of_injective (f:=small.subtype) _ small.subtype_injective
  change IsPrimitiveRoot (AdjoinRoot.root phi) 5
  apply (isRoot_cyclotomic_iff (n:=5)).mp
  simpa only [phi,map_cyclotomic] using AdjoinRoot.isRoot_root phi

def delta : small := 2 - (⟨traceZ,Subfield.subset_closure (Or.inr (Or.inl rfl))⟩ : small)
def ratio : Ambient := (1+z)/(1-z)

private theorem z_ne_zero : z≠0 := z_primitive.ne_zero (by decide : 97≠0)
private theorem z_ne_one : z≠1 := z_primitive.ne_one (by decide)
private theorem z_ne_neg_one : z≠ -1 := by
  intro h
  have bad := z_primitive.pow_eq_one
  rw [h] at bad
  norm_num at bad

private theorem delta_identity : (delta:Ambient)*z = -(z-1)^2 := by
  change (2-(z+z⁻¹))*z=_
  field_simp [z_ne_zero]
  ring

private theorem delta_ne_zero : delta ≠ 0 := by
  intro h
  have eqn := delta_identity
  rw [h] at eqn
  simp only [Subfield.coe_zero,zero_mul,zero_eq_neg,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero] at eqn
  exact z_ne_one eqn

private theorem ratio_ne_zero : ratio≠0 := by
  apply div_ne_zero
  · intro h
    exact z_ne_neg_one (eq_neg_of_add_eq_zero_right h)
  · exact sub_ne_zero.mpr z_ne_one.symm

private theorem ratio_conjugate : conjugation ratio= -ratio := by
  unfold ratio
  simp only [map_div₀,map_add,map_sub,map_one,conjugate_z]
  have hi : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr z_ne_one).symm
  rw [div_eq_iff hi,←neg_div,div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr z_ne_one.symm)]
  field_simp [z_ne_zero]
  ring

private theorem ratio_square : (delta:Ambient)*(ratio^2)=(delta:Ambient)-4 := by
  change (2-(z+z⁻¹))*((1+z)/(1-z))^2=2-(z+z⁻¹)-4
  field_simp [z_ne_zero,sub_ne_zero.mpr z_ne_one.symm]
  ring

inductive Branch where | evenBase | oddUnramified | oddRamified

def branchScale {k : Type*} [Field k] (d : k) : Branch → k
  | .evenBase => d^3/2
  | .oddUnramified => 97/2
  | .oddRamified => 16*97^4

abbrev scale := branchScale delta

def beta (b : Branch) : Ambient := (scale b:Ambient)*ratio
def parameter (b : Branch) : small := scale b ^ 2 * ((delta-4)/delta)

theorem parameter_eq (b : Branch) : (parameter b:Ambient)=beta b ^ 2 := by
  have nz : (delta:Ambient)≠0 := (map_ne_zero small.subtype).mpr delta_ne_zero
  have h : ((delta:Ambient)-4)/(delta:Ambient)=ratio^2 :=
    (div_eq_iff nz).mpr (by rw [mul_comm,ratio_square])
  change (scale b:Ambient)^2 * (((delta:Ambient)-4)/(delta:Ambient)) = ((scale b:Ambient)*ratio)^2
  rw [h,mul_pow]

theorem branch_nonsquare (b : Branch) (y : small) : y^2≠parameter b := by
  have sc : scale b ≠ 0 := by cases b <;> simp [scale,branchScale,delta_ne_zero]
  have nz : beta b ≠ 0 := mul_ne_zero ((map_ne_zero small.subtype).mpr sc) ratio_ne_zero
  have anti : conjugation (beta b) = -beta b := by
    rw [beta,map_mul,fixed_on_small,ratio_conjugate,mul_neg]
  intro eqn
  have h : (y:Ambient)^2=beta b^2 := (congrArg Subtype.val eqn).trans (parameter_eq b)
  have hy := fixed_on_small y
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with pos | neg
  · rw [pos,anti] at hy
    exact nz (CharZero.neg_eq_self_iff.mp hy)
  · rw [neg,map_neg,anti,neg_neg] at hy
    exact nz (CharZero.eq_neg_self_iff.mp hy)

instance (b : Branch) : IsDedekindDomain (Cover (parameter b)) :=
  cover_dedekind (parameter_ne_zero (branch_nonsquare b))

/-- No hypothesis on the arithmetic of an integer solution or on an abstract
Jacobian is required for this local cancellation. -/
theorem local_five_injective (b : Branch) :
    Function.Injective (fun P : Additive (ClassGroup (Cover (parameter b))) => (5:ℕ) • P) :=
  fifth_injective (branch_nonsquare b) fifthRoot_primitive

instance (b : Branch) : Fact (Irreducible (branchPoly (parameter b))) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) (branch_nonsquare b)⟩

abbrev CurveGroup (b : Branch) := Additive (ClassGroup (Cover (parameter b)))
abbrev Values := Additive (FifthClasses Ambient)

def character (b : Branch) : CurveGroup b →+ Values :=
  (signedCharacter (beta b) (d:=parameter b) (parameter_eq b).symm).toAdditive

theorem point_character (b : Branch) (x y : small) (hc : x^5=y^2-parameter b) :
    ∃ t : Ambientˣ, (t:Ambient)=((y:Ambient)-beta b)/((y:Ambient)+beta b) ∧
      character b (Additive.ofMul (pointIdealClass x y hc)) =
        Additive.ofMul (QuotientGroup.mk' (fifthPowers Ambient) t) :=
  signed_point (beta b) (parameter_eq b).symm x y hc

private theorem character_exponent (v : Values) : (5:ℕ) • v=0 := by
  apply Additive.toMul.injective
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (fifthPowers Ambient) v.toMul
  simp only [toMul_nsmul,toMul_zero,←hu,←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

/-- A divided class correct up to finite torsion can be made exact without
changing the signed ratio. The premise refers to the actual candidate Q. -/
theorem correct_division (b : Branch) (P Q : CurveGroup b) (m : ℕ)
    (finite : IsOfFinAddOrder (P-(5^m : ℕ) • Q)) :
    ∃ T : CurveGroup b, (5^m : ℕ) • T=P ∧ character b T=character b Q := by
  exact SeventeenDivision.correct_torsion (L:=CurveGroup b) (V:=Values) (character b) character_exponent
    (SeventeenLocalInterpolation.order_prime_to_five (local_five_injective b) finite)
    (addOrderOf_nsmul_eq_zero _)

/-- The smaller coefficient field where the sample logarithms are computed. -/
def realBase : Subfield Ambient :=
  Subfield.closure (Set.range ((AdjoinRoot.of phi).comp padics) ∪ {traceZ})

def inclusion : realBase →+* small := Subfield.inclusion (by
  apply Subfield.closure_mono
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hx)))

def realDelta : realBase := 2 - (⟨traceZ,Subfield.subset_closure (Or.inr rfl)⟩ : realBase)
def realParameter (b : Branch) : realBase := branchScale realDelta b ^ 2 * ((realDelta-4)/realDelta)

theorem parameter_maps (b : Branch) : inclusion (realParameter b)=parameter b := by
  cases b <;> rfl

private theorem real_nonsquare (b : Branch) (v : realBase) : v^2≠realParameter b := by
  intro eqn
  exact branch_nonsquare b (inclusion v) (by rw [←map_pow,eqn,parameter_maps])

instance (b : Branch) : IsDedekindDomain (Cover (realParameter b)) :=
  cover_dedekind (parameter_ne_zero (real_nonsquare b))

abbrev RealGroup (b : Branch) := Additive (ClassGroup (Cover (realParameter b)))

def extend (b : Branch) : RealGroup b →+ CurveGroup b :=
  (SeventeenCurveLocalization.classMap inclusion (parameter_maps b)).toAdditive

theorem extend_injective (b : Branch) : Function.Injective (extend b) := by
  let : IsDedekindDomain (Curve (realParameter b)) :=
    ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr (parameter_ne_zero (real_nonsquare b)))
  let : IsDedekindDomain (Curve (parameter b)) :=
    ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr (parameter_ne_zero (branch_nonsquare b)))
  intro P Q eqn
  apply Additive.toMul.injective
  exact SeventeenOcticJacobian.classMap_injective inclusion (parameter_maps b)
    (parameter_ne_zero (branch_nonsquare b)) (congrArg Additive.toMul eqn)

theorem real_five_injective (b : Branch) :
    Function.Injective (fun P : RealGroup b => (5:ℕ) • P) := by
  intro P Q h
  apply extend_injective b
  apply local_five_injective b
  exact (map_nsmul (extend b) 5 P).symm.trans ((congrArg (extend b) h).trans (map_nsmul (extend b) 5 Q))

/-- The correction can be performed before adjoining the rotation, in the
same field as the 96 samples, preserving their upstairs signed character. -/
theorem real_correct_division (b : Branch) (P Q : RealGroup b) (m : ℕ)
    (finite : IsOfFinAddOrder (P-(5^m : ℕ) • Q)) :
    ∃ T : RealGroup b, (5^m : ℕ) • T=P ∧ character b (extend b T)=character b (extend b Q) :=
  SeventeenDivision.correct_torsion (L:=RealGroup b) (V:=Values)
    ((character b).comp (extend b)) character_exponent
    (SeventeenLocalInterpolation.order_prime_to_five (real_five_injective b) finite)
    (addOrderOf_nsmul_eq_zero _)

/-- Adjoining the rotating fifth root does not turn an unramified non-fifth
power into a fifth power. The norm has degree four for this particular field. -/
theorem fifth_descends {a : Unramified} {w : Ambient} (eqn : w^5=algebraMap Unramified Ambient a) :
    ∃ v : Unramified, v^5=a := by
  have degree : Module.finrank Unramified Ambient=4 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis (cyclotomic_ne_zero 5 Unramified)),
      AdjoinRoot.powerBasis_dim,natDegree_cyclotomic]
    decide
  have h := congrArg (Algebra.norm Unramified) eqn
  rw [map_pow,Algebra.norm_algebraMap,degree] at h
  by_cases az : a=0
  · exact ⟨0,by simp [az]⟩
  refine ⟨a/Algebra.norm Unramified w,?_⟩
  rw [div_pow,h,div_eq_iff (pow_ne_zero _ az)]
  ring

end
end Proofs.Beal.NinetySevenRotation
