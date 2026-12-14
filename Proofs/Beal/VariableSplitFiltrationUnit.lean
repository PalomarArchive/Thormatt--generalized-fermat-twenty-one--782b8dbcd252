module

public import Proofs.Beal.VariableSplitFiltrationLift
import Mathlib.Tactic

/-! # Coordinates for local units

The multiplicative section reduces to constants, and a unit has a
representative c·U with U(0)=1. The resulting polynomial for the
deep test at x=π^(p+i)a is c X^i U.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationUnit
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationPower
  VariableSplitFiltrationReduce VariableSplitFiltrationLift
  VariableSplitFiltrationCoordinates
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
  {P : Place K p} {x a : K} {c : ZMod p} {U : (ZMod p)[X]}

theorem scalar_power (P : Place K p) (hc : c≠0) (n : ℕ) :
    P.s c^n=P.s (c^n) := by
  induction n with
  | zero => simp [P.s_one]
  | succ n ih => rw [pow_succ,pow_succ,ih,P.s_mul (pow_ne_zero _ hc) hc]

theorem scalar_approx (ram : P.π^(p-1)= -(p:K)) (hc : c≠0) :
    Near P (P.s c - (c.val:K)^p) (p+1) := by
  have z : UnitAt P (P.s c) := P.sec hc
  have t : Near P (P.s c - (c.val:K)) 1 := by
    rw [←equal_res z.int (nat_int P _),P.lift hc,res_nat,ZMod.natCast_zmod_val]
  have h : Principal P ((c.val:K)/P.s c) := by
    rw [Principal,show (1:K) - c.val/P.s c = (P.s c - c.val)/P.s c by field_simp [z.ne]]
    exact t.div z
  have q := (principal_power ram h).byInt z.int
  rw [div_pow,scalar_power _ hc,ZMod.pow_card,sub_mul,one_mul,div_mul_cancel₀ _ z.ne] at q
  exact q

theorem scalar (ram : P.π^(p-1)= -(p:K)) (hc : c≠0) :
    reduce P (P.s c)=image p (C c) := by
  let F : ℤ[X] := C (c.val:ℤ)^p
  have h : Near P (P.s c-ev P F) (p-1) := by
    rw [show ev P F=(c.val:K)^p by rw [show F=C (c.val:ℤ)^p from rfl,
      map_pow,ev_C,Int.cast_natCast]]
    exact (scalar_approx ram hc).lower (by omega)
  rw [reduce_eq ram h,convert_eq]
  rw [show F=C (c.val:ℤ)^p from rfl,Polynomial.map_pow,Polynomial.map_C,map_natCast,ZMod.natCast_zmod_val,←map_pow,ZMod.pow_card]

theorem reduce_power (ram : P.π^(p-1)= -(p:K)) (i : ℕ) :
    reduce P (P.π^i)=image p (X^i) := by
  have h := reduce_ev ram (X^i)
  rwa [map_pow,ev_X,convert_eq,Polynomial.map_pow,Polynomial.map_X] at h

theorem represent (ram : P.π^(p-1)= -(p:K)) (ha : UnitAt P a) :
    ∃ U : (ZMod p)[X], U.coeff 0=1 ∧ reduce P a=image p (C (P.r a)*U) := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨F,hF⟩ := approximate P (p-1) ha.int
  have eq : P.r a=(F.coeff 0:ZMod p) := by
    rw [←res_ev P F,equal_res ha.int (ev_ok P F)]
    exact hF.lower (by omega)
  let T := F.map (Int.castRingHom (ZMod p))
  have hT : T.coeff 0=P.r a := by simpa [T] using eq.symm
  refine ⟨C (P.r a)⁻¹*T,?_,?_⟩
  · rw [coeff_C_mul,hT,inv_mul_cancel₀ ha.res]
  · rw [←mul_assoc,←map_mul,mul_inv_cancel₀ ha.res,map_one,one_mul,reduce_eq ram hF]
    rfl

theorem deep (ram : P.π^(p-1)= -(p:K)) (ha : UnitAt P a)
    (h : reduce P a=image p (C c*U)) (i : ℕ) :
    reduce P (P.π^(p+i)*a/P.π^p)=image p (C c*X^i*U) := by
  rw [show P.π^(p+i)*a/P.π^p=P.π^i*a by rw [pow_add,mul_assoc];field_simp [P.uniform_ne],
    reduce_mul ram (P.power i).int ha.int,reduce_power ram,h,←map_mul,
    show X^i*(C c*U)=C c*X^i*U by ring]

#print axioms scalar
#print axioms represent
#print axioms deep
end
end Proofs.Beal.VariableSplitFiltrationUnit
