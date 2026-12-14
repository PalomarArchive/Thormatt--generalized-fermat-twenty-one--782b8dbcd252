module

public import Proofs.Beal.VariableSplitFiltrationPower
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! # Integral polynomial expansions

Every integral element admits an integer polynomial approximation in
π to any prescribed finite depth. Up to the first ramification block
the reduction of the polynomial is unique modulo X^n.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationReduce
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationPower
noncomputable section
set_option maxHeartbeats 960000

variable {K : Type*} [Field K] {p n : ℕ} {P : Place K p} {x y : K}

def ev (P : Place K p) : ℤ[X] →+* K := eval₂RingHom (Int.castRingHom K) P.π

theorem ev_X (P : Place K p) : ev P X=P.π := eval₂_X ..

theorem ev_C (P : Place K p) (i : ℤ) : ev P (C i)=(i:K) := eval₂_C ..

theorem res_zero (P : Place K p) : P.r 0=0 := (P.ker (by simp)).mpr (by simp)

theorem res_neg (h : 0≤P.v x) : P.r (-x)= -P.r x := by
  simpa [res_zero] using P.sub (by simp : 0≤P.v 0) h

theorem res_add (h : 0≤P.v x) (k : 0≤P.v y) : P.r (x+y)=P.r x+P.r y := by
  simpa [res_neg k] using P.sub h (show 0≤P.v (-y) by rwa [P.v.map_neg])

theorem res_nat (P : Place K p) (m : ℕ) : P.r (m:K)=(m:ZMod p) := by
  induction m with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,res_zero]
  | succ m ih => rw [Nat.cast_succ,Nat.cast_succ,res_add (nat_int P _) (by simp),ih,P.one]

theorem int_ok (P : Place K p) (m : ℤ) : 0≤P.v (m:K) := by
  cases m with
  | ofNat k => simpa using nat_int P k
  | negSucc k =>
    rw [show ((Int.negSucc k):K)= -((k+1:ℕ):K) by norm_cast,P.v.map_neg]
    exact nat_int P _

theorem res_int (P : Place K p) (m : ℤ) : P.r (m:K)=(m:ZMod p) := by
  cases m with
  | ofNat k => simpa using res_nat P k
  | negSucc k =>
    rw [show ((Int.negSucc k):K)= -((k+1:ℕ):K) by norm_cast,
      res_neg (nat_int P _),res_nat]
    norm_cast

theorem ev_ok (P : Place K p) (F : ℤ[X]) : 0≤P.v (ev P F) := by
  induction F using Polynomial.induction_on' with
  | add a b i j => rw [map_add];exact P.v.map_le_add i j
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,ev_X,ev_C]
    exact times (int_ok P _) (P.power n).int

theorem decomposition (P : Place K p) (F : ℤ[X]) :
    ev P F=P.π*ev P F.divX+(F.coeff 0:K) := by
  conv_lhs => rw [←X_mul_divX_add F]
  rw [map_add,map_mul,ev_X,ev_C]

theorem res_ev (P : Place K p) (F : ℤ[X]) : P.r (ev P F)=(F.coeff 0:ZMod p) := by
  have h : Near P (P.π*ev P F.divX) 1 := by
    simpa using (P.power 1).byInt (ev_ok P F.divX)
  rw [decomposition,res_add h.int (int_ok P _),(P.ker h.int).mpr (by simpa [Near] using h),
    zero_add,res_int]

theorem equal_res (hx : 0≤P.v x) (hy : 0≤P.v y) :
    P.r x=P.r y ↔ Near P (x-y) 1 := by
  rw [←sub_eq_zero,←P.sub hx hy,P.ker (P.v.map_le_sub hx hy),Near,Nat.cast_one]

theorem lower (h : Near P (P.π*x) (n+1)) : Near P x n := by
  rw [Near,P.v.map_mul,P.uniform,Nat.cast_add,Nat.cast_one,add_comm (n:WithTop ℤ),
    WithTop.add_le_add_iff_left (show (1:WithTop ℤ) ≠ ⊤ by simp)] at h
  exact h

variable [Fact p.Prime]

theorem approximate (P : Place K p) (n : ℕ) (h : 0≤P.v x) :
    ∃ F : ℤ[X], Near P (x-ev P F) n := by
  induction n generalizing x with
  | zero => exact ⟨0,by simpa [Near] using h⟩
  | succ n ih =>
    let z := (P.r x).val
    have he : Near P (x-(z:K)) 1 :=
      (equal_res h (nat_int P _)).mp (by rw [res_nat];exact (ZMod.natCast_zmod_val _).symm)
    obtain ⟨y,hy,eq⟩ := factor he
    rw [pow_one] at eq
    obtain ⟨F,hF⟩ := ih hy
    refine ⟨X*F+C (z:ℤ),?_⟩
    rw [map_add,map_mul,ev_X,ev_C,Int.cast_natCast,
      show x-(P.π*ev P F+z)=(y-ev P F)*P.π by linear_combination eq]
    exact hF.mul (by simpa using P.power 1)

section
omit [Fact p.Prime]

theorem prime_depth (ram : P.π^(p-1)= -(p:K)) : P.v (p:K)=((p-1:ℕ):WithTop ℤ) := by
  rw [←P.v.map_neg,←ram,P.v.map_pow,P.uniform]
  simp

theorem prime_divides {F : ℤ[X]} (h : Near P (ev P F) 1) : (p:ℤ)∣F.coeff 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [←res_ev P F,P.ker (ev_ok _ _)]
  simpa [Near] using h

theorem divided {F : ℤ[X]} (ram : P.π^(p-1)= -(p:K))
    (h : Near P (ev P F) (n+1)) (limit : n+1≤p-1) :
    Near P (ev P F.divX) n := by
  have d := prime_divides (h.lower (by omega))
  have a : Near P (F.coeff 0:K) (p-1) := by
    obtain ⟨j,e⟩ := d
    rw [e,Int.cast_mul,Int.cast_natCast]
    exact Near.byInt (show Near P (p:K) (p-1) from (prime_depth ram).ge) (int_ok P j)
  have m := h.sub (a.lower limit)
  rw [decomposition P F,add_sub_cancel_right] at m
  exact lower m

theorem coeff_dvd {F : ℤ[X]} (ram : P.π^(p-1)= -(p:K))
    (h : Near P (ev P F) n) (limit : n≤p-1) {k : ℕ} (hk : k<n) :
    (p:ℤ) ∣ F.coeff k := by
  induction n generalizing F k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => exact prime_divides (h.lower (by omega))
    | succ k =>
      have q := ih (divided ram h limit) (by omega) (show k<n by omega)
      simpa using q

end

theorem first_block {F : ℤ[X]} (ram : P.π^(p-1)= -(p:K))
    (h : Near P (ev P F) n) (limit : n≤p-1) :
    X^n∣F.map (Int.castRingHom (ZMod p)) := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_map]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (coeff_dvd ram h limit hk)

#print axioms approximate
#print axioms first_block
end
end Proofs.Beal.VariableSplitFiltrationReduce
