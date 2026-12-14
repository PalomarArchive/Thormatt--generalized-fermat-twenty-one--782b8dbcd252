module

public import Proofs.Beal.VariableSigned
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # A cyclic lift of ideals for the variable-degree cover -/

@[expose] public section
namespace Proofs.Beal.VariableCyclic

open Polynomial VariableCover
open scoped nonZeroDivisors
noncomputable section

open Finset

def orbit {A : Type*} [CommMonoid A] (n : ℕ) (f : A → A) (a : A) :=
  ∏ i ∈ range n, f^[i] a

variable {q : ℕ} [NeZero q]

section CoverNorm
variable {k : Type*} [Field k] (d r : k) (hr : IsPrimitiveRoot r q)
local notation "ι" => algebraMap k[X] (Cover q d)
local notation "rot" => scaleHom q d r hr.pow_eq_one

omit [NeZero q] in
theorem rot_x (n : ℕ) : (rot^n) (x q d)=ι (C (r^n))*x q d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,AlgHom.commutes,scale_x,←mul_assoc,
      ←map_mul,←map_mul,←pow_succ]

omit [NeZero q] in
theorem rot_iterate (n : ℕ) (z : Cover q d) : (rot^n) z = rot^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, Function.iterate_succ_apply']

theorem rotation_period : rot^q=1 := by
  apply (basis q d).algHom_ext
  change (rot^q) (x q d)=x q d
  rw [rot_x d r hr,hr.pow_eq_one,map_one,map_one,one_mul]

variable [IsDedekindDomain (Cover q d)]

variable (q) in
theorem x_ne_zero : x q d≠0 := by
  intro x0
  have h := x_pow q d
  rw [x0,zero_pow (NeZero.ne q)] at h
  have : branchPoly d=0 := (FaithfulSMul.algebraMap_injective k[X] (Cover q d)) (h.symm.trans (map_zero ι).symm)
  exact X_pow_sub_C_ne_zero (by decide : 0<2) d this

/-- Diagonalizing multiplication in the distinct evaluation rows gives
the element norm as the product over the actual cyclic action. -/
theorem element_orbit (z : Cover q d) : ι (Algebra.norm k[X] z)=orbit q rot z := by
  classical
  let B := finBasis q d
  let nodes (i : Fin q) := (rot^i.val) (x q d)
  let V := Matrix.vandermonde nodes
  let M := RingHom.mapMatrix ι (Algebra.leftMulMatrix B z)
  let D := Matrix.diagonal fun i : Fin q => (rot^i.val) z
  have nd : Function.Injective nodes := by
    intro i j h
    change (rot^i.val) (x q d)=(rot^j.val) (x q d) at h
    rw [rot_x d r hr,rot_x d r hr] at h
    have eq := (FaithfulSMul.algebraMap_injective k[X] (Cover q d)) (mul_right_cancel₀ (x_ne_zero q d) h)
    exact Fin.ext (hr.pow_inj i.isLt j.isLt (C_injective eq))
  have vn : V.det≠0 := Matrix.det_vandermonde_ne_zero_iff.mpr nd
  have values (i : Fin q) (a : Cover q d) :
      (rot^i.val) a = ∑ b, ι (B.repr a b)*nodes i^b.val := by
    conv_lhs => rw [←B.sum_repr a]
    simp only [map_sum,Algebra.smul_def,map_mul,AlgHom.commutes]
    apply Finset.sum_congr rfl
    intro b _
    rw [show B b=x q d^b.val from basis_val q d b,map_pow]
  have eq : V*M=D*V := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [D,Matrix.diagonal_mul, V,Matrix.vandermonde_apply,M,RingHom.mapMatrix_apply,
      Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
    calc
      _=(rot^i.val) (z*B j) := by rw [values]; apply Finset.sum_congr rfl; intro b _; exact mul_comm _ _
      _=_ := by rw [map_mul,show B j=x q d^j.val from basis_val q d j,map_pow]
  have det := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm D.det] at det
  have finish := mul_left_cancel₀ vn det
  rw [Algebra.norm_eq_matrix_det B,RingHom.map_det]
  change M.det=_
  rw [finish,Matrix.det_diagonal]
  rw [orbit, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => rot_iterate d r hr i.val z

def turnIdeal := Ideal.mapHom (rotation q d r hr.pow_eq_one).toRingHom

omit [IsDedekindDomain (Cover q d)] in
theorem ideal_principal (a : Cover q d) :
    turnIdeal d r hr (Ideal.span {a})=Ideal.span {rot a} := by
  change Ideal.map _ _=_
  rw [Ideal.map_span,Set.image_singleton]
  rfl

omit [IsDedekindDomain (Cover q d)] in
private theorem orbit_principal (a : Cover q d) :
    orbit q (turnIdeal d r hr) (Ideal.span {a}) = Ideal.span {orbit q rot a} := by
  have step (i : ℕ) : (turnIdeal d r hr)^[i] (Ideal.span {a}) = Ideal.span {rot^[i] a} := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, ideal_principal,
        Function.iterate_succ_apply']
  have all (n : ℕ) : orbit n (turnIdeal d r hr) (Ideal.span {a}) =
      Ideal.span {orbit n rot a} := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      unfold orbit at *
      rw [prod_range_succ, prod_range_succ, ih, step, Ideal.span_singleton_mul_span_singleton]
  exact all q

omit [IsDedekindDomain (Cover q d)] in
private theorem orbit_mul (I J : Ideal (Cover q d)) :
    orbit q (turnIdeal d r hr) (I*J) =
      orbit q (turnIdeal d r hr) I * orbit q (turnIdeal d r hr) J := by
  rw [orbit, orbit, orbit, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_mul]

theorem norm_le_orbit (I : Ideal (Cover q d)) :
    (Ideal.relNorm k[X] I).map ι≤orbit q (turnIdeal d r hr) I := by
  rw [Ideal.map_relNorm]
  apply Ideal.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change ι (Algebra.intNorm k[X] (Cover q d) z)∈_
  rw [Algebra.intNorm_eq_norm,element_orbit d r hr]
  have mem (Q : Ideal (Cover q d)) (v : Cover q d) (h : v∈Q) : rot v∈turnIdeal d r hr Q :=
    Ideal.mem_map_of_mem (rotation q d r hr.pow_eq_one).toRingHom h
  have step (n : ℕ) : rot^[n] z ∈ (turnIdeal d r hr)^[n] I := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact mem _ _ ih
  have aux (n : ℕ) : orbit n rot z ∈ orbit n (turnIdeal d r hr) I := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      unfold orbit at *
      rw [prod_range_succ, prod_range_succ]
      exact Ideal.mul_mem_mul ih (step n)
  exact aux q

/-- Extended relative norm equals the product of the ideal images,
including the ideals at ramified primes. -/
theorem ideal_orbit (I : Ideal (Cover q d)) :
    (Ideal.relNorm k[X] I).map ι=orbit q (turnIdeal d r hr) I := by
  by_cases iz : I=⊥
  · rw [iz]
    have zero : orbit q (turnIdeal d r hr) ⊥ = ⊥ :=
      Finset.prod_eq_zero (mem_range.mpr (NeZero.pos q)) rfl
    simp [zero]
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot iz
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have jn : J≠⊥ := by
    intro e
    rw [e,Ideal.mul_bot,Ideal.span_singleton_eq_bot] at hJ
    exact an hJ
  let F (P : Ideal (Cover q d)) := (Ideal.relNorm k[X] P).map ι
  let G := orbit q (turnIdeal d r hr)
  have eq : F I*F J=G I*G J := by
    simp only [F,G,←Ideal.map_mul,←map_mul,←orbit_mul,←hJ,Ideal.relNorm_singleton,
      Ideal.map_span,Set.image_singleton,Algebra.intNorm_eq_norm,element_orbit d r hr,orbit_principal]
  have fj : F J≠⊥ := (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective k[X] (Cover q d))).not.mpr
    ((Ideal.relNorm_eq_bot_iff (R:=k[X])).not.mpr jn)
  apply le_antisymm (norm_le_orbit d r hr I)
  change G I≤F I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right fj).mp
  apply Ideal.dvd_iff_le.mpr
  exact (Ideal.mul_mono_right (I:=G I) (norm_le_orbit d r hr J)).trans eq.symm.le

omit [IsDedekindDomain (Cover q d)] in
theorem ideal_period (I : Ideal (Cover q d)) :
    (turnIdeal d r hr)^[q] I = I := by
  have step (n : ℕ) : (turnIdeal d r hr)^[n] I = I.map (rot^n).toRingHom := by
    induction n with
    | zero => exact (Ideal.map_id I).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      change ((I.map (rot^n).toRingHom).map (rot).toRingHom) = _
      rw [Ideal.map_map]
      rfl
  rw [step, rotation_period d r hr]
  exact Ideal.map_id I

end CoverNorm

section Cyclic
variable {A : Type*} [CommSemiring A]

/-- The i-th term takes its first i factors from u and the rest from v. -/
def mixedTerm (q : ℕ) (f : A →+* A) (u v : A) (i : ℕ) :=
  orbit i f u * orbit (q-i) f (f^[i] v)

def mixed (q : ℕ) (f : A →+* A) (u v : A) :=
  ∑ i ∈ range q, mixedTerm q f u v i

omit [NeZero q] in
theorem mixed_zero (f : A →+* A) (u v : A) : mixedTerm q f u v 0 = orbit q f v := by
  simp [mixedTerm, orbit]

omit [NeZero q] in
theorem mixed_last (f : A →+* A) (u v : A) : mixedTerm q f u v q = orbit q f u := by
  simp [mixedTerm, orbit]

omit [NeZero q] in
private theorem mixed_step (f : A →+* A) (u v : A) (period : f^[q] v = v)
    {i : ℕ} (hi : i < q) :
    u * f (mixedTerm q f u v i) = v * mixedTerm q f u v (i+1) := by
  have left : u * f (orbit i f u) = orbit (i+1) f u := by
    rw [orbit, orbit, map_prod, prod_range_succ', mul_comm]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have right : f (orbit (q-i) f (f^[i] v)) = orbit (q-(i+1)) f (f^[i+1] v) * v := by
    have comm (n : ℕ) (x : A) : f (orbit n f x) = orbit n f (f x) := by
      simp only [orbit, map_prod, ← Function.iterate_succ_apply', Function.iterate_succ_apply]
    rw [comm, ← Function.iterate_succ_apply' f i v, show q-i = q-(i+1)+1 by omega, orbit,
      prod_range_succ, ← Function.iterate_add_apply, show q-(i+1)+(i+1) = q by omega, period]
    rfl
  rw [mixedTerm, mixedTerm, map_mul, ← mul_assoc, left, right]
  ac_rfl

/-- Clearing the denominators of the cyclic partial products gives a
witness using only addition and multiplication in a commutative semiring. -/
theorem mixed_identity (f : A →+* A) (u v : A) (h : orbit q f u = orbit q f v)
    (period : f^[q] v = v) : u * f (mixed q f u v) = v * mixed q f u v := by
  have shift : (∑ i ∈ range q, mixedTerm q f u v (i+1)) = mixed q f u v := by
    have ends : mixedTerm q f u v q = mixedTerm q f u v 0 := by
      rw [mixed_zero, mixed_last, h]
    unfold mixed
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    change q = n+1 at hn
    conv_lhs => arg 1; rw [hn]
    conv_rhs => arg 1; rw [hn]
    rw [sum_range_succ, sum_range_succ' (mixedTerm q f u v), ← hn, ends]
  conv_lhs => rw [mixed, map_sum, mul_sum]
  rw [← shift, mul_sum]
  exact sum_congr rfl fun _ hi => mixed_step f u v period (mem_range.mp hi)

end Cyclic

section Lift
variable {k : Type*} [Field k] (d r : k) (hr : IsPrimitiveRoot r q)
  [IsDedekindDomain (Cover q d)]
local notation "ι" => algebraMap k[X] (Cover q d)

theorem norm_lift (I : (Ideal (Cover q d))⁰) (a b : Cover q d) (an : a≠0) (bn : b≠0)
    (eq : Ideal.relNorm k[X] (I:Ideal (Cover q d))*Ideal.span {Algebra.norm k[X] b}=
      Ideal.span {Algebra.norm k[X] a}) :
    ∃ Q : ClassGroup (Cover q d), Q/rotateClass r hr.pow_eq_one Q=ClassGroup.mk0 I := by
  let f := turnIdeal d r hr
  let U := (I:Ideal (Cover q d))*Ideal.span {b}
  let V := Ideal.span {a}
  have orb : orbit q f U=orbit q f V := by
    change orbit q f ((I:Ideal (Cover q d))*Ideal.span {b})=orbit q f (Ideal.span {a})
    rw [orbit_mul,←ideal_orbit,orbit_principal,orbit_principal,
      ←element_orbit d r hr,←element_orbit d r hr]
    have he := congrArg (Ideal.map ι) eq
    simpa only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] using he
  let J := mixed q f U V
  have jn : J≠⊥ := by
    intro h
    have le : orbit q f V ≤ J := by
      rw [← mixed_zero (q := q) f U V]
      change _ ≤ ∑ i ∈ range q, mixedTerm q f U V i
      exact Finset.single_le_sum (f := mixedTerm q f U V) (fun _ _ => bot_le)
        (mem_range.mpr (NeZero.pos q))
    have zv := le_antisymm (h ▸ le) bot_le
    change orbit q f (Ideal.span {a})=⊥ at zv
    rw [orbit_principal,←element_orbit d r hr,Ideal.span_singleton_eq_bot] at zv
    exact (Algebra.norm_ne_zero_iff.mpr an)
      ((FaithfulSMul.algebraMap_injective k[X] (Cover q d)) (zv.trans (map_zero ι).symm))
  let JJ : (Ideal (Cover q d))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero jn⟩
  let aa := ElevenKummerHom.principalIdeal a an
  let bb := ElevenKummerHom.principalIdeal b bn
  let fJ : (Ideal (Cover q d))⁰ := ⟨f J,mem_nonZeroDivisors_of_ne_zero
    ((Ideal.map_eq_bot_iff_of_injective (rotation q d r hr.pow_eq_one).injective).not.mpr jn)⟩
  have ideals : I*bb*fJ=aa*JJ := Subtype.ext (mixed_identity f U V orb (ideal_period d r hr V))
  have pr (z : Cover q d) (nz : z≠0) : ClassGroup.mk0 (ElevenKummerHom.principalIdeal z nz)=1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨z,rfl⟩⟩
  have cl := congrArg ClassGroup.mk0 ideals
  simp only [map_mul,aa,bb,pr,one_mul,mul_one] at cl
  refine ⟨ClassGroup.mk0 JJ,?_⟩
  rw [div_eq_iff_eq_mul,rotateClass,ClassGroup.map_mk0 (rotation q d r hr.pow_eq_one).toRingHom (rotation q d r hr.pow_eq_one).injective JJ]
  exact cl.symm

theorem class_period (P : ClassGroup (Cover q d)) :
    (rotateClass (d:=d) r hr.pow_eq_one)^[q] P = P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let f := rotateClass (d:=d) r hr.pow_eq_one
  let t := turnIdeal d r hr
  let T (H : (Ideal (Cover q d))⁰) : (Ideal (Cover q d))⁰ := ⟨t H.val,mem_nonZeroDivisors_of_ne_zero
    ((Ideal.map_eq_bot_iff_of_injective (rotation q d r hr.pow_eq_one).injective).not.mpr
      (nonZeroDivisors.coe_ne_zero H))⟩
  have step : Function.Semiconj ClassGroup.mk0 T f :=
    fun H => (ClassGroup.map_mk0 _ (rotation q d r hr.pow_eq_one).injective H).symm
  rw [← step.iterate_right q I]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  have val : Function.Semiconj Subtype.val T t := fun _ => rfl
  exact (val.iterate_right q I).trans (ideal_period d r hr _)

end Lift

#print axioms element_orbit
#print axioms ideal_orbit
#print axioms mixed_identity
#print axioms norm_lift
#print axioms class_period

end
end Proofs.Beal.VariableCyclic
