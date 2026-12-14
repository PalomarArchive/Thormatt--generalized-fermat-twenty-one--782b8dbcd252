module

public import Proofs.Beal.VariablePoint
public import Proofs.Beal.ElevenKummerHom
import Mathlib.Tactic

/-! # The nonsplit branch character in arbitrary odd degree

Multiply the norm generators of the point ideals and compare their
evaluations at the two conjugate branch ordinates. At a ramified factor,
remove the common branch polynomial. The resulting ratio on principal
ideals is a q-th power by specialization. This defines a character of
the class group invariant under all rotations of the abscissa.
-/

@[expose] public section
namespace Proofs.Beal.VariableCover
open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] (q : ℕ)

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
  have atRoot (v : T) (hv : v^2=algebraMap k T d) (aux : k[X]) :
      rootMap v hv (AdjoinRoot.mk _ aux)=evalRoot v aux := AdjoinRoot.lift_mk ..
  have atConst (v : T) (hv : v^2=algebraMap k T d) (a : k) :
      rootMap v hv (algebraMap k _ a)=algebraMap k T a := AdjoinRoot.lift_of ..
  rw [atRoot,atRoot,atConst,atConst]
  have lc := (algebraMap k T).injective.ne (leadingCoeff_ne_zero.mpr (nonZeroDivisors.coe_ne_zero p))
  have ln : algebraMap k T (p:k[X]).leadingCoeff≠0 := by simpa only [map_zero] using lc
  rw [div_div_div_cancel_right₀ ln,mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

def powers (T : Type*) [Field T] := (powMonoidHom q : Tˣ →* Tˣ).range
abbrev PowerClasses (T : Type*) [Field T] := Tˣ ⧸ powers q T

variable {q} [NeZero q] [IsDedekindDomain (Cover q d)]

def normPolynomial (z : Cover q d) (hz : z≠0) : k[X]⁰ :=
  ⟨Algebra.norm k[X] z,mem_nonZeroDivisors_of_ne_zero (Algebra.norm_ne_zero_iff.mpr hz)⟩

/-- The branch factor has trivial signed character. For all other factors,
the determinant at either branch is a q-th power. -/
theorem principal_power [Fact (Odd q)] (z : Cover q d) (hz : z≠0) :
    signedSymbol B hB (normPolynomial z hz)∈powers q T := by
  generalize hn : (Algebra.norm k[X] z).natDegree=n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    let p := normPolynomial z hz
    by_cases hdvd : branchPoly d ∣ (p:k[X])
    · have zeroNorm := (branch_kernel B hB _).mpr hdvd
      change evalRoot B (Algebra.norm k[X] z)=0 at zeroNorm
      rw [specialize_norm q _ (evalRoot_branch B hB),pow_eq_zero_iff (NeZero.ne q)] at zeroNorm
      obtain ⟨w,hw⟩ := x_dvd_of_specialize_zero q _ (evalRoot_branch B hB)
        (fun aux => (branch_kernel B hB aux).mp) zeroNorm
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
    · have plus := specialize_norm q (evalRoot B) (evalRoot_branch B hB) z
      have minus := specialize_norm q (evalRoot (-B)) (evalRoot_branch (-B) (neg_square B hB)) z
      have val := signed_unramified B hB p hdvd
      change (signedSymbol B hB p:T)=evalRoot B (Algebra.norm k[X] z)/evalRoot (-B) (Algebra.norm k[X] z) at val
      rw [plus,minus,←div_pow] at val
      let r := specialize q _ (evalRoot_branch B hB) z / specialize q _ (evalRoot_branch (-B) (neg_square B hB)) z
      have nr : r≠0 := by
        intro hr
        exact (Units.ne_zero (signedSymbol B hB p)) (val.trans ((congrArg (·^q) hr).trans (zero_pow (NeZero.ne q))))
      exact ⟨Units.mk0 r nr,Units.ext val.symm⟩

def normGenerator (I : (Ideal (Cover q d))⁰) : k[X]⁰ :=
  ⟨Submodule.IsPrincipal.generator (Ideal.relNorm k[X] (I : Ideal (Cover q d))),
    mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.coe_ne_zero I
      (Ideal.relNorm_eq_bot_iff.mp ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr h))⟩

omit [Fact (Irreducible (branchPoly d))] in
theorem span_generator (I : (Ideal (Cover q d))⁰) :
    Ideal.span {(normGenerator I:k[X])}=Ideal.relNorm k[X] (I:Ideal (Cover q d)) :=
  Ideal.span_singleton_generator _

theorem signed_generator_eq (I : (Ideal (Cover q d))⁰) (p : k[X]⁰)
    (eq : Ideal.relNorm k[X] (I:Ideal (Cover q d))=Ideal.span {(p:k[X])}) :
    signedSymbol B hB (normGenerator I)=signedSymbol B hB p := by
  have h := symbol_eq_of_associated (branchPoly d)
    (Ideal.span_singleton_eq_span_singleton.mp ((span_generator I).trans eq))
  change Units.map _ (symbol _ (normGenerator I)) / Units.map _ (symbol _ (normGenerator I))=_
  rw [h]
  rfl

variable (q)

def idealCharacter : (Ideal (Cover q d))⁰ →* Tˣ where
  toFun I := signedSymbol B hB (normGenerator I)
  map_one' := by
    exact (signed_generator_eq B hB 1 1 (by simp)).trans (map_one _)
  map_mul' I J := by
    apply (signed_generator_eq B hB (I*J) (normGenerator I*normGenerator J) ?_).trans (map_mul _ _ _)
    change Ideal.relNorm k[X] ((I:Ideal (Cover q d))*(J:Ideal (Cover q d)))=_
    rw [map_mul,←span_generator,←span_generator,Ideal.span_singleton_mul_span_singleton]
    rfl

variable [Fact (Odd q)]

/-- The signed branch ratio descends through principal ideals. -/
def signedCharacter : ClassGroup (Cover q d) →* PowerClasses q T :=
  descendIdealHom ((QuotientGroup.mk' (powers q T)).comp (idealCharacter q B hB)) (by
    intro z hz
    apply (QuotientGroup.eq_one_iff _).mpr
    change signedSymbol B hB (normGenerator (principalIdeal z hz))∈powers q T
    rw [signed_generator_eq B hB _ (normPolynomial z hz) (by
      change Ideal.relNorm k[X] (Ideal.span {z})=Ideal.span {Algebra.norm k[X] z}
      rw [Ideal.relNorm_singleton,Algebra.intNorm_eq_norm])]
    exact principal_power B hB z hz)

/-- Raising the signed ratio to the inverse of two modulo q recovers
the ordinary branch evaluation. -/
def curveCharacter : ClassGroup (Cover q d) →* PowerClasses q T :=
  { toFun := fun P => (signedCharacter q B hB P)^(q/2+1)
    map_one' := by rw [map_one,one_pow]
    map_mul' := by intro P Q; rw [map_mul]; exact mul_pow (signedCharacter q B hB P) (signedCharacter q B hB Q) (q/2+1) }

variable {q}

theorem character_mk0 (I : (Ideal (Cover q d))⁰) :
    curveCharacter q B hB (ClassGroup.mk0 I)=
      ((QuotientGroup.mk' (powers q T)) (signedSymbol B hB (normGenerator I)))^(q/2+1) := by
  change (signedCharacter q B hB (ClassGroup.mk0 I))^(q/2+1)=_
  rw [signedCharacter,descendIdealHom_mk0]
  rfl

theorem character_rotate (z : k) (hz : z^q=1) (P : ClassGroup (Cover q d)) :
    curveCharacter q B hB (rotateClass z hz P)=curveCharacter q B hB P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let e := rotation q d z hz
  change curveCharacter q B hB (ClassGroup.map e.toRingHom e.injective (ClassGroup.mk0 I))=_
  rw [ClassGroup.map_mk0 e.toRingHom e.injective I,character_mk0,character_mk0]
  congr 3
  apply Subtype.ext
  change Submodule.IsPrincipal.generator (Ideal.relNorm k[X] ((I:Ideal (Cover q d)).map (rotation q d z hz)))=_
  rw [Ideal.relNorm_map_algEquiv]
  rfl

/-- The ordinary character kills every image of the isogeny one minus rotation. -/
theorem character_isogeny (z : k) (hz : z^q=1) (P : ClassGroup (Cover q d)) :
    curveCharacter q B hB (P / rotateClass z hz P)=1 := by
  rw [_root_.map_div,character_rotate]
  exact div_self' (curveCharacter q B hB P)

/-- The signed ideal character evaluated at a rational point. -/
theorem signed_point [CharZero k] (a b : k) (hc : a^q=b^2-d) :
    ∃ t : Tˣ, (t:T)=(algebraMap k T b-B)/(algebraMap k T b+B) ∧
      signedCharacter q B hB (pointIdealClass a b hc)=QuotientGroup.mk' (powers q T) t := by
  let aux : k[X]⁰ := ⟨X-C b,mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩
  have nd : ¬branchPoly d ∣ (aux:k[X]) := by
    intro h
    have deg := natDegree_le_of_dvd h (X_sub_C_ne_zero b)
    rw [show (branchPoly d).natDegree=2 from natDegree_X_pow_sub_C _,
      show (aux:k[X]).natDegree=1 from natDegree_X_sub_C b] at deg
    omega
  refine ⟨signedSymbol B hB aux,?_,?_⟩
  · rw [signed_unramified _ _ _ nd]
    simp only [aux,evalRoot,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_sub,aeval_X,aeval_C]
    rw [show B-algebraMap k T b= -(algebraMap k T b-B) by abel,
      show -B-algebraMap k T b= -(algebraMap k T b+B) by abel,neg_div_neg_eq]
  · rw [pointIdealClass,signedCharacter,descendIdealHom_mk0]
    change QuotientGroup.mk' (powers q T) (signedSymbol B hB (normGenerator _))=_
    let I := pointElement a b hc
    have nI : Ideal.relNorm k[X] (I:Ideal (Cover q d))=Ideal.span {(aux:k[X])} := pointNorm a b hc
    exact congrArg (QuotientGroup.mk' (powers q T)) (signed_generator_eq B hB I aux nI)

theorem ordinary_point [CharZero k] (a b : k) (hc : a^q=b^2-d) (a0 : a≠0) :
    ∃ u : Tˣ, (u:T)=algebraMap k T b-B ∧
      curveCharacter q B hB (pointIdealClass a b hc)=QuotientGroup.mk' (powers q T) u := by
  obtain ⟨t,ht,he⟩ := signed_point B hB a b hc
  let i := algebraMap k T
  have product : (i b-B)*(i b+B)=i a^q := by
    have h := congrArg i hc
    rw [map_pow,map_sub,map_pow] at h
    change B^2=i d at hB
    linear_combination -hB-h
  have na : i a≠0 := (map_ne_zero i).mpr a0
  have pos := (mul_ne_zero_iff.mp (product ▸ pow_ne_zero q na))
  let u := Units.mk0 _ pos.1
  let r := Units.mk0 (i a) na
  change (t:T)=(i b-B)/(i b+B) at ht
  have eq : t^(q/2+1)=u*(u/r^(q/2+1))^q := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_div_eq_div_val,Units.val_mk0,u,r]
    have ev : (t:T)=(i b-B)^2/(i a)^q := by
      rw [ht,←product]
      field_simp [pos.1,pos.2]
    have hdeg : 2*(q/2+1) = q+1 := by
      obtain ⟨m,hm⟩ := (Fact.out : Odd q)
      omega
    rw [ev, div_pow, ← pow_mul, hdeg, pow_succ', div_pow, ← pow_mul,
      ← pow_mul, Nat.mul_comm (q/2+1) q, mul_div_assoc]
  refine ⟨u,rfl,?_⟩
  change (signedCharacter q B hB (pointIdealClass a b hc))^(q/2+1)=_
  rw [he,←map_pow,eq,map_mul]
  have zero : QuotientGroup.mk' (powers q T) ((u/r^(q/2+1))^q)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [zero]; exact mul_one (QuotientGroup.mk' (powers q T) u)

/-- Closed point formula for the signed character. The exponent is the residue
degree over the ordinate. Products of these values handle arbitrary effective
divisors with multiplicities by the class-group homomorphism law. -/
theorem signed_closed_point [CharZero k] (P : Ideal (Cover q d)) [P.IsMaximal]
    (nz : P≠⊥) (p : k[X]) (hp : Irreducible p) (away : ¬branchPoly d ∣ p)
    [P.LiesOver (Ideal.span {p})] :
    ∃ t : Tˣ, (t:T)=evalRoot B p/evalRoot (-B) p ∧
      signedCharacter q B hB (ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero nz⟩)=
        (QuotientGroup.mk' (powers q T) t)^P.inertiaDeg k[X] := by
  let prime : k[X]⁰ := ⟨p,mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
  let I : (Ideal (Cover q d))⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero nz⟩
  have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  have norm : Ideal.relNorm k[X] (I:Ideal (Cover q d))=Ideal.span {((prime^P.inertiaDeg k[X]:k[X]⁰):k[X])} := by
    rw [Ideal.relNorm_eq_pow_of_isMaximal P (Ideal.span {p}),Ideal.span_singleton_pow]
    rfl
  refine ⟨signedSymbol B hB prime,signed_unramified B hB prime away,?_⟩
  rw [signedCharacter,descendIdealHom_mk0]
  change QuotientGroup.mk' (powers q T) (signedSymbol B hB (normGenerator I))=_
  rw [signed_generator_eq B hB I _ norm,map_pow,map_pow]

#print axioms principal_power
#print axioms character_isogeny
#print axioms signed_point
#print axioms ordinary_point
#print axioms signed_closed_point

end
end Proofs.Beal.VariableCover
