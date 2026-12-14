module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # The last two layers of a flat unit

Suppose π+1 has order dividing q, π^(q−1) divides q, and Frobenius
is trivial modulo π. Then every principal unit has q-th power one
modulo π^(q+1). An eigenvalue distinct from the characters of layers
q−1 and q therefore promotes flatness to the depth needed for local roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFlatLayers
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {R : Type*} [CommRing R] {π x u v r : R} {q : ℕ} [Fact q.Prime]

def jac (q : ℕ) (d x : R) : R :=
  x * ∑ k ∈ Finset.Ioo 0 q, d^(k-1) * x^(q-k-1) * ↑(Nat.choose q k / q)

theorem expansion (q : ℕ) [Fact q.Prime] (d x : R) :
    (d+x)^q = d^q+x^q+q*d*jac q d x := by
  rw [add_pow_prime_eq (Fact.out : q.Prime),jac,mul_assoc ((q:R)*d)]

theorem jac_residue {d : R} (hd : π ∣ d) (hx : π ∣ x-1) :
    π ∣ 1 - jac q d x := by
  let f := Ideal.Quotient.mk (Ideal.span {π})
  have test (a : R) : f a = 0 ↔ π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hd' := (test _).mpr hd
  have hx' := (test _).mpr hx
  rw [map_sub,map_one,sub_eq_zero] at hx'
  rw [←test,map_sub,map_one,sub_eq_zero]
  simp only [jac,map_mul,map_sum,map_pow,map_natCast,hd',hx',one_mul,one_pow,mul_one]
  rw [Finset.sum_eq_single 1]
  · simp [Nat.div_self (Fact.out : q.Prime).pos]
  · intro k hk hn
    have h := (Finset.mem_Ioo.mp hk).1
    rw [zero_pow (show k-1 ≠ 0 by omega),zero_mul]
  · exact fun h => (h (Finset.mem_Ioo.mpr ⟨by decide,(Fact.out : q.Prime).one_lt⟩)).elim

theorem principal (ram : π^(q-1) ∣ (q:R)) (root : (π+1)^q=1)
    (fro : ∀ a : R, π ∣ a^q-a) (hv : π ∣ v-1) : π^(q+1) ∣ v^q-1 := by
  obtain ⟨a,ha⟩ := hv
  have hn := (Fact.out : q.Prime).pos
  have hj : π ∣ jac q (π*a) 1 - jac q π 1 := by
    have x := jac_residue (q:=q) (dvd_refl π) (show π ∣ (1:R)-1 by simp)
    have y := jac_residue (q:=q) (dvd_mul_right π a) (show π ∣ (1:R)-1 by simp)
    simpa using dvd_sub x y
  have hc : π^q ∣ (q:R)*π := by
    simpa only [←pow_succ,Nat.sub_add_cancel hn] using mul_dvd_mul_right ram π
  have e : v^q-1 = π^q*(a^q-a) + (q:R)*π*a*(jac q (π*a) 1 - jac q π 1) := by
    rw [sub_eq_iff_eq_add.mp ha,expansion,mul_pow,one_pow]
    rw [expansion,one_pow] at root
    linear_combination a*root
  rw [e,pow_succ π q]
  exact dvd_add (mul_dvd_mul_left _ (fro a)) (mul_dvd_mul (dvd_mul_of_dvd_left hc a) hj)

variable [IsDomain R] {σ : R →+* R} {b e : ℕ}

theorem raise (ram : π^(q-1) ∣ (q:R)) (root : (π+1)^q=1) (nz : π ≠ 0)
    (fro : ∀ a : R, π ∣ a^q-a) (fixed : ∀ a : R, π ∣ σ a - a)
    (rot : σ π=π*r) (hr : π ∣ r-(b:R)) (hu : σ u=u^e*v^q)
    {d : ℕ} (hd : 0<d) (max : d≤q) (ne : (b:ZMod q)^d ≠ e)
    (start : π^d ∣ u-1) : π^(d+1) ∣ u-1 := by
  let S := R ⧸ Ideal.span ({π} : Set R)
  let f : R →+* S := Ideal.Quotient.mk _
  have test (a : R) : f a=0 ↔ π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have fx {a c : R} (h : π ∣ a-c) : f a=f c := by
    rw [←sub_eq_zero,←map_sub,test]
    exact h
  have h1 := fx ((dvd_pow_self _ hd.ne').trans start)
  rw [map_one] at h1
  have vh : π ∣ v-1 := by
    have hh := congrArg f hu
    rw [fx (fixed u),map_mul,map_pow,h1,one_pow,one_mul,fx (fro v)] at hh
    rw [←test,map_sub,map_one,←hh,sub_self]
  have extra := principal ram root fro vh
  obtain ⟨a,ha⟩ := start
  let s := ∑ i ∈ Finset.range e, u^i
  have hs : f s = (e:S) := by simp [s,map_sum,h1]
  have eq : π^d*(r^d*σ a-a*s) = u^e*(v^q-1) := by
    have h := congrArg σ ha
    rw [map_sub,map_one,map_mul,map_pow,rot,mul_pow] at h
    have h' : π^d*a*s=u^e-1 := by unfold s; rw [←ha,mul_geom_sum]
    rw [mul_sub,←mul_assoc,←h,←mul_assoc,h',hu]
    ring
  have h2 : π ∣ r^d*σ a-a*s := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero d nz)).mp
    rw [eq]
    exact dvd_mul_of_dvd_right ((pow_succ π d) ▸
      ((pow_dvd_pow _ (Nat.succ_le_succ max)).trans extra)) _
  have h3 := fx h2
  rw [map_mul,map_pow,fx hr,map_natCast,fx (fixed a),map_mul,hs] at h3
  have zq : ((q:ℕ):S)=0 := by
    rw [←map_natCast f,test]
    exact (dvd_pow_self _ (by have := (Fact.out : q.Prime).one_lt;omega : q-1 ≠ 0)).trans ram
  let g := ZMod.castHom (ringChar.dvd zq) S
  have unit : IsUnit ((b:S)^d-e) := by
    simpa only [map_sub,map_pow,map_natCast] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map g
  have small : π ∣ a := by
    rw [←test]
    apply unit.mul_right_inj.mp
    rw [mul_zero,sub_mul,h3,mul_comm (e:S),sub_self]
  rw [ha,pow_succ]
  exact mul_dvd_mul_left _ small

theorem lift (ram : π^(q-1) ∣ (q:R)) (root : (π+1)^q=1) (nz : π ≠ 0)
    (fro : ∀ a : R, π ∣ a^q-a) (fixed : ∀ a : R, π ∣ σ a - a)
    (rot : σ π=π*r) (hr : π ∣ r-(b:R)) (hu : σ u=u^e*v^q)
    (low : (b:ZMod q)^(q-1) ≠ e) (high : (b:ZMod q)^q ≠ e)
    (start : π^(q-1) ∣ u-1) : π^(q+1) ∣ u-1 := by
  have hq := (Fact.out : q.Prime).one_lt
  apply raise ram root nz fro fixed rot hr hu (by omega) le_rfl high
  simpa only [Nat.sub_add_cancel hq.le] using
    raise ram root nz fro fixed rot hr hu (by omega) (by omega) low start

omit [IsDomain R] in
theorem step (hq : 2<q) (ram : Associated (π^(q-1)) (q:R)) (n : ℕ)
    (hx : π ∣ x-1) (err : π^(n+(q+1)) ∣ u-x^q) :
    ∃ z : R, π^(n+2) ∣ z-x ∧ π ∣ z-1 ∧ π^(n+1+(q+1)) ∣ u-z^q := by
  have exp : n+(q+1)=q-1+(n+2) := by omega
  have h₀ : (q:R)*π^(n+2) ∣ u-x^q := by
    apply Dvd.dvd.trans _ err
    rw [exp,pow_add π (q-1)]
    exact mul_dvd_mul_right ram.symm.dvd _
  obtain ⟨t,ht⟩ := h₀
  let d := π^(n+2)*t
  have hd : π^(n+2) ∣ d := dvd_mul_right _ _
  have hd' : π ∣ d := (dvd_pow_self _ (by omega : n+2 ≠ 0)).trans hd
  have h₁ : π^(n+1+(q+1)) ∣ d^q := by
    apply Dvd.dvd.trans _ (pow_dvd_pow_of_dvd hd q)
    rw [←pow_mul]
    apply pow_dvd_pow
    nlinarith
  have h₂ : π^(n+1+(q+1)) ∣ (q:R)*d*(1-jac q d x) := by
    rw [show n+1+(q+1)=q-1+(n+2)+1 by omega,pow_succ,pow_add]
    exact mul_dvd_mul (mul_dvd_mul ram.dvd hd) (jac_residue hd' hx)
  refine ⟨d+x,by rwa [add_sub_cancel_right],?_,?_⟩
  · rw [add_sub_assoc]
    exact dvd_add hd' hx
  · rw [expansion,show u-(d^q+x^q+(q:R)*d*jac q d x) =
        (q:R)*d*(1-jac q d x)-d^q by
      have e : u-x^q=(q:R)*d := by rw [ht,mul_assoc]
      linear_combination e]
    exact dvd_sub h₂ h₁

omit [IsDomain R] in
theorem sequence (hq : 2<q) (ram : Associated (π^(q-1)) (q:R))
    (start : π^(q+1) ∣ u-1) :
    ∃ x : ℕ → R, ∀ n, π^(n+(q+1)) ∣ u-(x n)^q ∧ π^(n+2) ∣ x (n+1)-x n := by
  let Stage (n : ℕ) := {x : R // π ∣ x-1 ∧ π^(n+(q+1)) ∣ u-x^q}
  let base : Stage 0 := ⟨1,by simp,by simpa using start⟩
  have next (n : ℕ) (x : Stage n) : ∃ z : Stage (n+1), π^(n+2) ∣ z.val-x.val := by
    obtain ⟨z,hz,hz',e⟩ := step hq ram n x.property.1 x.property.2
    exact ⟨⟨z,hz',e⟩,hz⟩
  let x (n : ℕ) : Stage n := Nat.rec (motive:=Stage) base (fun i y => (next i y).choose) n
  exact ⟨fun n => (x n).val,fun n => ⟨(x n).property.2,(next n (x n)).choose_spec⟩⟩

#print axioms principal
#print axioms lift
#print axioms sequence
end
end Proofs.Beal.VariableOrbitFlatLayers
