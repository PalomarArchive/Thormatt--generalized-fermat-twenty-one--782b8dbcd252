module

public import Proofs.Beal.VariableSplitFiltrationCoordinates
public import Proofs.Beal.VariableSplitFiltrationReduce
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

/-! # Truncation at the first ramification block

The chosen integer polynomial approximation can be replaced by any
other approximation with the same precision. The resulting residue
map is additive and multiplicative on integral elements and sends
the uniformizer to the variable.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLift
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationPower
  VariableSplitFiltrationReduce VariableSplitFiltrationCoordinates
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
  {P : Place K p} {x y : K} {F G : ℤ[X]}

def convert (p : ℕ) [Fact p.Prime] : ℤ[X] →+* Truncated p :=
  (image p).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))

theorem convert_eq (p : ℕ) [Fact p.Prime] (F : ℤ[X]) :
    convert p F = image p (F.map (Int.castRingHom (ZMod p))) := rfl

theorem unique (ram : P.π^(p-1)= -(p:K))
    (h : Near P (x-ev P F) (p-1)) (k : Near P (x-ev P G) (p-1)) :
    convert p F = convert p G := by
  have q : Near P (ev P (F-G)) (p-1) := by
    rw [map_sub,show ev P F - ev P G = (x-ev P G)-(x-ev P F) by ring]
    exact k.sub h
  rw [←sub_eq_zero,←map_sub,convert_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (first_block ram q le_rfl))

def reduce (P : Place K p) (x : K) : Truncated p :=
  if h : 0≤P.v x then convert p (approximate P (p-1) h).choose else 0

theorem reduce_eq (ram : P.π^(p-1)= -(p:K)) (h : Near P (x-ev P F) (p-1)) :
    reduce P x = convert p F := by
  have hi : 0≤P.v x := by
    simpa using P.v.map_le_add h.int (ev_ok P F)
  rw [reduce,dite_eq_left hi]
  exact unique ram (approximate P (p-1) hi).choose_spec h

theorem reduce_ev (ram : P.π^(p-1)= -(p:K)) (F : ℤ[X]) :
    reduce P (ev P F) = convert p F :=
  reduce_eq ram (by simp [Near])

theorem reduce_one (ram : P.π^(p-1)= -(p:K)) : reduce P 1=1 := by
  simpa using reduce_ev ram 1

theorem reduce_pi (ram : P.π^(p-1)= -(p:K)) : reduce P P.π=image p X := by
  rw [←ev_X P,reduce_ev ram,convert_eq,Polynomial.map_X]

theorem reduce_zero (ram : P.π^(p-1)= -(p:K)) (h : Near P x (p-1)) : reduce P x=0 := by
  simpa using reduce_eq (F:=0) ram (by simpa using h)

theorem reduce_add (ram : P.π^(p-1)= -(p:K)) (hx : 0≤P.v x) (hy : 0≤P.v y) :
    reduce P (x+y)=reduce P x+reduce P y := by
  obtain ⟨F,hF⟩ := approximate P (p-1) hx
  obtain ⟨G,hG⟩ := approximate P (p-1) hy
  rw [reduce_eq ram hF,reduce_eq ram hG,←map_add]
  apply reduce_eq ram
  rw [map_add,show x+y-(ev P F+ev P G)=(x-ev P F)+(y-ev P G) by ring]
  exact add hF hG

theorem reduce_mul (ram : P.π^(p-1)= -(p:K)) (hx : 0≤P.v x) (hy : 0≤P.v y) :
    reduce P (x*y)=reduce P x*reduce P y := by
  obtain ⟨F,hF⟩ := approximate P (p-1) hx
  obtain ⟨G,hG⟩ := approximate P (p-1) hy
  rw [reduce_eq ram hF,reduce_eq ram hG,←map_mul]
  apply reduce_eq ram
  rw [map_mul,show x*y-ev P F*ev P G=(x-ev P F)*y+(y-ev P G)*ev P F by ring]
  exact add (hF.byInt hy) (hG.byInt (ev_ok P F))

theorem converse {n : ℕ} (ram : P.π^(p-1)= -(p:K)) (hn : n≤p-1)
    (h : X^n ∣ F.map (Int.castRingHom (ZMod p))) : Near P (ev P F) n := by
  induction n generalizing F with
  | zero => simpa [Near] using ev_ok P F
  | succ n ih =>
    have d := X_pow_dvd_iff.mp h
    have t := d 0 (Nat.zero_lt_succ n)
    rw [coeff_map] at t
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t
    have a : Near P (F.coeff 0:K) (p-1) := by
      rw [hm,Int.cast_mul,Int.cast_natCast]
      exact Near.byInt (show Near P (p:K) (p-1) from (prime_depth ram).ge) (int_ok P m)
    have b : Near P (ev P F.divX) n := by
      apply ih (by omega)
      apply X_pow_dvd_iff.mpr
      intro i hi
      simpa using d (i+1) (Nat.succ_lt_succ hi)
    rw [decomposition,mul_comm]
    exact add (b.mul (by simpa using P.power 1)) (a.lower hn)

theorem reads_iff (ram : P.π^(p-1)= -(p:K)) (hx : 0≤P.v x) :
    reduce P x = convert p F ↔ Near P (x-ev P F) (p-1) := by
  refine ⟨fun eq => ?_,reduce_eq ram⟩
  obtain ⟨G,hG⟩ := approximate P (p-1) hx
  rw [reduce_eq ram hG,←sub_eq_zero,←map_sub,convert_eq] at eq
  have a := converse (F:=G-F) ram le_rfl
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  rw [map_sub] at a
  simpa using add hG a

theorem kernel (ram : P.π^(p-1)= -(p:K)) (hx : 0≤P.v x) :
    reduce P x=0 ↔ Near P x (p-1) := by
  simpa using reads_iff (F:=0) ram hx

theorem onto (ram : P.π^(p-1)= -(p:K)) (u : Truncated p) :
    ∃ x : K, 0≤P.v x ∧ reduce P x=u := by
  obtain ⟨G,hG⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨F,hF⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective G
  refine ⟨ev P F,ev_ok P F,?_⟩
  rw [reduce_ev ram,convert_eq,hF]
  exact hG

variable {w : AddValuation K (WithTop ℚ)}

omit [Fact p.Prime] in
theorem depth (compat : ∀ x, w x=WithTop.map (fun n : ℤ => (n:ℚ)) (P.v x))
    {n : ℕ} (h : (n:WithTop ℚ)≤w x) : Near P x n := by
  rw [compat] at h
  unfold Near
  cases e : P.v x with
  | top => exact le_top
  | coe i =>
    rw [e,WithTop.map_coe] at h
    norm_cast at h ⊢

omit [Fact p.Prime] in
theorem integral (compat : ∀ x, w x=WithTop.map (fun n : ℤ => (n:ℚ)) (P.v x))
    (h : 0≤w x) : 0≤P.v x :=
  (depth (n:=0) compat (by simpa using h)).int

def residue (ram : P.π^(p-1)= -(p:K))
    (compat : ∀ x, w x=WithTop.map (fun n : ℤ => (n:ℚ)) (P.v x)) : Residue p w where
  r := reduce P
  one := reduce_one ram
  add hx hy := reduce_add ram (integral compat hx) (integral compat hy)
  mul hx hy := reduce_mul ram (integral compat hx) (integral compat hy)
  vanishes h := reduce_zero ram (depth compat h)

#print axioms kernel
#print axioms onto
#print axioms residue
#print axioms reduce_pi
end
end Proofs.Beal.VariableSplitFiltrationLift
