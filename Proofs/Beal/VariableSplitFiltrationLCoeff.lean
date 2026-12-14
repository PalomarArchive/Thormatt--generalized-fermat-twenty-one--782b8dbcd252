module

public import Proofs.Beal.VariableSplitFiltrationLFamily
public import Proofs.Beal.VariableSplitFiltrationCancel
public import Proofs.Beal.VariableSplitFiltrationTorsion
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Logarithmic coefficients on low degrees of a formal ratio

We reduce an Euler derivative equation through degree m. A factor
with nonzero constant coefficient can be cancelled at that precision.
This applies to general quotient lifts of local elements.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLCoeff
open Polynomial VariableSplitFiltrationLog VariableSplitFiltrationCancel
  VariableSplitFiltrationLReduction VariableSplitSymbolJets
  VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetPolynomial
noncomputable section
set_option maxHeartbeats 1400000

variable {p h m N k : ℕ} [Fact p.Prime] {a b f : S}
  {U V W : (ZMod p)[X]} {c : ZMod p}

open Classical in
def digit (p : ℕ) [Fact p.Prime] (x : ℚ) : ZMod p :=
  if t : At p 0 x then res t else 0

theorem digit_res {x : ℚ} (t : At p 0 x) : digit p x=res t := by
  rw [digit,dite_eq_left t]

def Fits (p m : ℕ) [Fact p.Prime] (a : S) (U : (ZMod p)[X]) : Prop :=
  ∀ i : ℕ, i≤m → digit p (PowerSeries.coeff i a)=U.coeff i

theorem Fits.poly (m : ℕ) (F : ℤ[X]) :
    Fits p m (series F) (F.map (Int.castRingHom (ZMod p))) := by
  intro i _
  rw [coeff_series,digit_res (At.int _),res_int,coeff_map]
  rfl

theorem Fits.exists_poly (p m : ℕ) [Fact p.Prime] (a : S) :
    ∃ U : (ZMod p)[X], Fits p m a U := by
  refine ⟨∑ i ∈ Finset.range (m+1), C (digit p (PowerSeries.coeff i a))*X^i,?_⟩
  intro i hi
  simp [Nat.lt_succ_of_le hi]

theorem Fits.transfer (e : Fits p m a U) (q : ∀ i, i≤m → U.coeff i=V.coeff i) :
    Fits p m a V := fun i hi => (e i hi).trans (q i hi)

theorem Fits.mul (e : Fits p m a U) (g : Fits p m b V)
    (da : Bound p 0 N 0 a) (db : Bound p 0 N 0 b) (mn : m≤N) :
    Fits p m (a*b) (U*V) := by
  intro i hi
  let t (z : ℕ × ℕ) := PowerSeries.coeff z.1 a * PowerSeries.coeff z.2 b
  let q (z : ℕ × ℕ) := U.coeff z.1 * V.coeff z.2
  have i₁ (z : ℕ × ℕ) (hz : z∈Finset.antidiagonal i) : z.1≤m := by
    have := Finset.mem_antidiagonal.mp hz
    omega
  have i₂ (z : ℕ × ℕ) (hz : z∈Finset.antidiagonal i) : z.2≤m := by
    have := Finset.mem_antidiagonal.mp hz
    omega
  have r (z : ℕ × ℕ) (hz : z∈Finset.antidiagonal i) : At p 0 (t z) :=
    (da.plain _ ((i₁ z hz).trans mn)).mul (db.plain _ ((i₂ z hz).trans mn))
  rw [PowerSeries.coeff_mul,Polynomial.coeff_mul]
  change digit p (∑ z∈Finset.antidiagonal i, t z)=∑ z∈Finset.antidiagonal i, q z
  rw [digit_res (At.sum _ t r)]
  apply res_sum _ t q r
  intro z hz
  have d := da.plain _ ((i₁ z hz).trans mn)
  have w := db.plain _ ((i₂ z hz).trans mn)
  exact (res_mul d w).trans (congrArg₂ (· * ·)
    ((digit_res d).symm.trans (e _ (i₁ z hz)))
    ((digit_res w).symm.trans (g _ (i₂ z hz))))

theorem cancel (nz : V.coeff 0≠0) (t : X^(m+1) ∣ U*V-W*V) :
    X^(m+1) ∣ U-W := by
  have cp : IsCoprime X V := by
    refine ⟨-C (V.coeff 0)⁻¹*V.divX,C (V.coeff 0)⁻¹,?_⟩
    have q := X_mul_divX_add V
    have e : C (V.coeff 0)⁻¹ * C (V.coeff 0)=1 := by rw [←map_mul,inv_mul_cancel₀ nz,map_one]
    linear_combination -C (V.coeff 0)⁻¹*q + e
  apply cp.pow_left.dvd_of_dvd_mul_right
  rwa [sub_mul]

theorem Fits.cancel (e : Fits p m (a*b) (U*V)) (g : Fits p m b V)
    (da : Bound p 0 N 0 a) (db : Bound p 0 N 0 b) (mn : m≤N) (nz : V.coeff 0≠0) :
    Fits p m a U := by
  obtain ⟨W,d⟩ := Fits.exists_poly p m a
  have t := d.mul g da db mn
  have x : X^(m+1) ∣ W*V-U*V := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,←t i (by omega),←e i (by omega),sub_self]
  apply d.transfer
  intro i hi
  rw [←sub_eq_zero,←coeff_sub]
  exact X_pow_dvd_iff.mp (VariableSplitFiltrationLCoeff.cancel nz x) i (by omega)

theorem Fits.euler (e : Fits p m a U)
    (da : Bound p 0 N 0 a) (mn : m≤N) :
    Fits p m (D a) (VariableSplitFiltrationCancel.euler U) := by
  intro i hi
  have r := da.plain _ (hi.trans mn)
  rw [coeff_D,digit_res (r.mul (At.nat i)),res_mul r (At.nat i),res_nat,←digit_res r,
    e i hi,euler_coeff,mul_comm]

theorem low (j : Window p h m N) (g : Logs p h N a f) (hi : k≤m) :
    At p 0 (PowerSeries.coeff k f) := by
  have hn := j.cutoff
  have hm := j.high
  have hr := j.ram
  by_cases z : k=0
  · subst k
    exact (g.zero j).mono (by decide)
  exact VariableSplitFiltrationLScale.coefficient g (by omega)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem euler_scalar (c : ZMod p) (U : (ZMod p)[X]) :
    euler (C c*U)=C c*euler U := by
  ext i
  rw [euler_coeff,coeff_C_mul,coeff_C_mul,euler_coeff,mul_left_comm]

theorem low_eq (j : Window p h m N) (g : Logs p h N a f) (e : Fits p m a (C c*U))
    (nz : c≠0) (u : U.coeff 0=1) (pos : 0<k) (hi : k≤m) :
    res (low j g hi)=(logarithm U).coeff k := by
  have mn : m≤N := by have := j.cutoff;omega
  have a₁ := e.euler g.integral mn
  have t : Fits p m (D f*a) (euler (logarithm U)*(C c*U)) := by
    rw [mul_comm (D f),g.deriv]
    apply a₁.transfer
    intro i it
    have ii : i<p := by have := j.ram;have := j.high;omega
    rw [euler_scalar,mul_left_comm,coeff_C_mul,coeff_C_mul]
    rw [←sub_eq_zero,←mul_sub,←coeff_sub]
    rw [←neg_sub]
    rw [coeff_neg, X_pow_dvd_iff.mp (euler_log u) i ii,neg_zero,mul_zero]
  have d := t.cancel e g.derivative g.integral mn (by rwa [coeff_C_mul,u,mul_one])
  have q := d k hi
  have r := low j g hi
  rw [coeff_D,digit_res (r.mul (At.nat k)),res_mul r (At.nat k),res_nat,euler_coeff,
    mul_comm (k:ZMod p)] at q
  exact mul_right_cancel₀ (cast_ne (by have := j.ram;have := j.high;omega) pos) q

#print axioms Fits.cancel
#print axioms low_eq
end
end Proofs.Beal.VariableSplitFiltrationLCoeff
