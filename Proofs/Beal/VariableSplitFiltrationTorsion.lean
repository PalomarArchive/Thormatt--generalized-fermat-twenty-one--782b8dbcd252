module

public import Proofs.Beal.VariableSplitFiltrationUnit
import Mathlib.Tactic

/-! # The first logarithmic coordinate of an integral unit

For a representative with arbitrary nonzero constant term, the
coordinate is the linear coefficient divided by the constant term.
This description needs only precision two in the uniformizer.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationTorsion
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationLift VariableSplitFiltrationCoordinates
  VariableSplitFiltrationLog
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
  {P : Place K p} {x : K} {c : ZMod p} {U V : (ZMod p)[X]}

theorem first_deriv (U : (ZMod p)[X]) :
    U.coeff 1=(derivative U).eval 0 := by
  rw [←coeff_zero_eq_eval_zero,coeff_derivative]
  simp

theorem linear_mul (U V : (ZMod p)[X]) :
    (U*V).coeff 1 = U.coeff 1*V.coeff 0+U.coeff 0*V.coeff 1 := by
  rw [first_deriv,derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    first_deriv U,first_deriv V,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

theorem log_one (h : U.coeff 0=1) :
    (logarithm U).coeff 1=U.coeff 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have z : U.eval 0=1 := by rwa [←coeff_zero_eq_eval_zero]
  have d : (derivative (B p)).eval 0=1 := by rw [←coeff_zero_eq_eval_zero,B_derivative (by omega)]
  rw [first_deriv,first_deriv U,logarithm,map_neg,derivative_comp,map_sub,
    derivative_one,zero_sub,neg_mul,neg_neg,Polynomial.eval_mul,eval_comp,
    Polynomial.eval_sub,eval_one,z,sub_self,d,mul_one]

theorem agree {k : ℕ} (hk : k<p-1) (e : image p U=image p V) :
    U.coeff k=V.coeff k := by
  rw [←sub_eq_zero,←map_sub] at e
  have h : X^(p-1) ∣ U-V :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
  rw [←sub_eq_zero,←coeff_sub]
  exact X_pow_dvd_iff.mp h k hk

/-- The polynomial chosen here serves only to define a total function. -/
def poly (P : Place K p) (x : K) : (ZMod p)[X] :=
  if h : 0≤P.v x then (approximate P (p-1) h).choose.map (Int.castRingHom (ZMod p))
  else 0

def linear (P : Place K p) (x : K) : ZMod p :=
  (poly P x).coeff 1 / (poly P x).coeff 0

theorem reads (hx : 0≤P.v x) : reduce P x = image p (poly P x) := by
  rw [reduce,poly,dite_eq_left hx,dite_eq_left hx]
  rfl

theorem constant (hx : 0≤P.v x) : (poly P x).coeff 0=P.r x := by
  have hp := (Fact.out : p.Prime).two_le
  rw [poly,dite_eq_left hx,coeff_map]
  change (((approximate P (p-1) hx).choose.coeff 0 : ℤ) : ZMod p) = _
  rw [←res_ev P,eq_comm,equal_res hx (ev_ok P _)]
  exact (approximate P (p-1) hx).choose_spec.lower (by omega)

theorem linear_eq (large : 3<p) (hx : 0≤P.v x)
    (e : reduce P x=image p U) : linear P x = U.coeff 1 / U.coeff 0 := by
  rw [reads hx] at e
  rw [linear,agree (show 1<p-1 by omega) e,agree (show 0<p-1 by omega) e]

theorem normalized (large : 3<p) (hx : UnitAt P x)
    (e : reduce P x=image p (C (P.r x)*U)) (u : U.coeff 0=1) :
    linear P x = (logarithm U).coeff 1 := by
  rw [linear_eq large hx.int e,log_one u,coeff_C_mul,coeff_C_mul,u,mul_one]
  field_simp [hx.res]

theorem linear_mul_unit (ram : P.π^(p-1)= -(p:K)) (large : 3<p)
    {y : K} (hx : UnitAt P x) (hy : UnitAt P y) :
    linear P (x*y)=linear P x+linear P y := by
  have h : reduce P (x*y)=image p (poly P x*poly P y) := by
    rw [reduce_mul ram hx.int hy.int,reads hx.int,reads hy.int,map_mul]
  have eq : (poly P x*poly P y).coeff 0=P.r x*P.r y := by
    rw [coeff_zero_eq_eval_zero,Polynomial.eval_mul,←coeff_zero_eq_eval_zero,
      ←coeff_zero_eq_eval_zero,constant hx.int,constant hy.int]
  rw [linear_eq large (hx.mul hy).int h,linear_mul,eq,linear,linear,constant hx.int,constant hy.int]
  field_simp [hx.res,hy.res]

theorem linear_scalar (ram : P.π^(p-1)= -(p:K)) (large : 3<p) (hc : c≠0) :
    linear P (P.s c)=0 := by
  rw [linear_eq large (UnitAt.int (P.sec hc)) (VariableSplitFiltrationUnit.scalar ram hc)]
  simp

theorem difference (ram : P.π^(p-1)= -(p:K)) (large : 3<p)
    {y : K} (hx : 0≤P.v x) (hy : 0≤P.v y) (e : Near P (x-y) 2) :
    linear P x=linear P y := by
  have f := ((approximate P (p-1) hx).choose_spec.lower (show 2≤p-1 by omega))
  have g := ((approximate P (p-1) hy).choose_spec.lower (show 2≤p-1 by omega))
  let F := (approximate P (p-1) hx).choose
  let G := (approximate P (p-1) hy).choose
  have q : Near P (ev P (F-G)) 2 := by
    rw [map_sub,show ev P F-ev P G=(x-y)-(x-ev P F)+(y-ev P G) by ring]
    exact VariableSplitFiltrationPower.add (e.sub f) g
  have d := X_pow_dvd_iff.mp (first_block ram q (by omega))
  have eq : ∀ i : ℕ, i<2 → (poly P x).coeff i=(poly P y).coeff i := by
    intro i hi
    rw [poly,dite_eq_left hx,poly,dite_eq_left hy,←sub_eq_zero,←coeff_sub,←Polynomial.map_sub]
    exact d i hi
  rw [linear,linear,eq 1 (by decide),eq 0 (by decide)]

#print axioms normalized
#print axioms linear_mul_unit
#print axioms difference
end
end Proofs.Beal.VariableSplitFiltrationTorsion
