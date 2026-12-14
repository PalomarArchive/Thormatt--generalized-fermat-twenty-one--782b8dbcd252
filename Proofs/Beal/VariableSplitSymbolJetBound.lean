module

public import Proofs.Beal.VariableSplitSymbolJets
import Mathlib.Tactic

/-! # Denominators and the finite weight projection

The three projected degrees are units modulo p. At other indices
through the cutoff, dividing by the index loses at most one digit.
Multiplication by p + X^h telescopes under the finite projection.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetBound
open VariableSplitSymbolJets PowerSeries
noncomputable section
set_option maxHeartbeats 950000

structure Window (p h m N : ℕ) : Prop where
  prime : p.Prime
  ram : h+1 = p
  low : 3 ≤ m
  high : m < h
  cutoff : N = m+2*h

def J (p h m : ℕ) (f : S) : ℚ :=
  coeff m f - (p:ℚ)*coeff (m+h) f + (p:ℚ)^2 * coeff (m+2*h) f

def integral (f : S) : S := PowerSeries.mk fun n => coeff n f / n

def relation (p h : ℕ) : S := C (p:ℚ) + X^h

variable {p h m N : ℕ} {f g : S} {r : ℤ}

theorem integral_sub (f g : S) : integral (f-g) = integral f - integral g := by
  ext n
  simp [integral,sub_div]

theorem integral_two (f : S) : integral (2*f) = 2*integral f := by
  ext n
  simp [integral,mul_div_assoc]

theorem J_sub (f g : S) : J p h m (f-g) = J p h m f - J p h m g := by
  simp only [J,map_sub]
  ring

theorem J_two (f : S) : J p h m (2*f) = 2*J p h m f := by
  simp only [J,coeff_ofNat_mul]
  ring

private theorem less_two {n : ℕ} (hn : 0 < n) (hm : n < p^2) :
    padicValRat p n ≤ 1 := by
  rw [padicValRat.of_nat]
  by_contra! lt
  have h : p^2 ∣ n := (pow_dvd_pow p (show 2 ≤ multiplicity p n by omega)).trans
    (pow_multiplicity_dvd p n)
  exact hm.not_ge (Nat.le_of_dvd hn h)

theorem recover {n : ℕ} {x : ℚ} (hn : ¬p ∣ n) (hx : At p r (x*n)) [Fact p.Prime] :
    At p r x := by
  have nn : n ≠ 0 := fun e => hn (by rw [e]; exact dvd_zero _)
  have e : padicValRat p n ≤ 0 := by
    rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd hn]
    simp
  exact (At.of_mul (Nat.cast_ne_zero.mpr nn) e hx).mono (by omega)

namespace Window
variable (w : Window p h m N)
include w

theorem below : N < p^2 := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := w
  have : 4 ≤ h := by omega
  nlinarith

theorem units : (¬p ∣ m) ∧ (¬p ∣ m+h) ∧ (¬p ∣ m+2*h) := by
  obtain ⟨_,hr,hl,hh,_⟩ := w
  refine ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),?_,?_⟩
  · intro hd
    have e : p ∣ m-1 := by
      rw [show m-1=m+h-p by omega]
      exact Nat.dvd_sub hd (dvd_refl p)
    exact (Nat.le_of_dvd (by omega) e).not_gt (by omega)
  · intro hd
    have e : p ∣ m-2 := by
      rw [show m-2=m+2*h-2*p by omega]
      exact Nat.dvd_sub hd (dvd_mul_left _ _)
    exact (Nat.le_of_dvd (by omega) e).not_gt (by omega)

theorem integrate (df : Bound p h N (r+1) (D f))
    (z : At p r (coeff 0 f)) : Bound p h N r f := by
  have : Fact p.Prime := ⟨w.prime⟩
  intro i hi
  by_cases e : i = 0
  · simpa [e] using z
  have a := df i hi
  rw [coeff_D] at a
  exact (At.of_mul (Nat.cast_ne_zero.mpr e)
    (less_two (Nat.pos_of_ne_zero e) (hi.trans_lt w.below)) a).mono (by omega)

theorem log_bounds (df : Bound p 0 N 0 (D f)) (z : At p 0 (coeff 0 f)) :
    Bound p 0 N (-1) f ∧ Bound p h N 0 f := by
  have : Fact p.Prime := ⟨w.prime⟩
  have d (i : ℕ) (hi : i ≤ N) : At p 0 (coeff i f * i) := by
    rw [←coeff_D]
    exact df.plain _ hi
  have a : Bound p 0 N (-1) f := by
    apply Bound.of_plain
    intro i hi
    by_cases e : i = 0
    · exact e ▸ z.mono (by decide)
    exact At.of_mul (Nat.cast_ne_zero.mpr e)
      (less_two (Nat.pos_of_ne_zero e) (hi.trans_lt w.below)) (d i hi)
  refine ⟨a,?_⟩
  intro i hi
  by_cases e : i = 0
  · simpa [e] using z
  by_cases small : i < p
  · exact (recover (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero e) small)
      (d i hi)).mono (sub_le_self _ (Int.natCast_nonneg _))
  have hp := w.ram
  have hh := w.high
  have nh := Nat.div_pos (show h ≤ i by omega) (show 0 < h by omega)
  exact (a.plain i hi).mono (by omega)

theorem integral_D (f : S) : J p h m (integral (D f)) = J p h m f := by
  have hl := w.low
  have e (n : ℕ) (hn : m ≤ n) : coeff n (integral (D f)) = coeff n f := by
    rw [integral,coeff_mk,coeff_D,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  unfold J
  rw [e _ (by omega),e _ (by omega),e _ (by omega)]

private theorem extract (hf : Bound p h N r f) :
    At p r (coeff m f) ∧ At p (r-1) (coeff (m+h) f) ∧ At p (r-2) (coeff (m+2*h) f) := by
  have hh := w.high
  have hn := w.cutoff
  have h₁ : (m+h)/h = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h₂ : (m+2*h)/h = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  exact ⟨by simpa [Nat.div_eq_of_lt hh] using hf m (by omega),
    by simpa [h₁] using hf (m+h) (by omega),
    by simpa [h₂] using hf (m+2*h) (by omega)⟩

private theorem combine (x : At p r (coeff m f)) (y : At p (r-1) (coeff (m+h) f))
    (z : At p (r-2) (coeff (m+2*h) f)) : At p r (J p h m f) := by
  have : Fact p.Prime := ⟨w.prime⟩
  rw [J,sq]
  exact (x.sub ((At.prime.mul y).mono (by omega))).add
    (((At.prime.mul At.prime).mul z).mono (by omega))

theorem project (hf : Bound p h N r f) : At p r (J p h m f) := by
  obtain ⟨x,y,z⟩ := w.extract hf
  exact w.combine x y z

theorem project_integral (hf : Bound p h N r f) : At p r (J p h m (integral f)) := by
  have : Fact p.Prime := ⟨w.prime⟩
  have div (n : ℕ) (e : ℤ) (hn : ¬p ∣ n) (hx : At p e (coeff n f)) :
      At p e (coeff n (integral f)) := by
    apply recover hn
    have nz : n ≠ 0 := fun a => hn (by rw [a]; exact dvd_zero _)
    rw [integral,coeff_mk,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr nz)]
    exact hx
  obtain ⟨x,y,z⟩ := w.extract hf
  obtain ⟨a,b,c⟩ := w.units
  exact w.combine (div _ _ a x) (div _ _ b y) (div _ _ c z)

theorem telescope (hf : Bound p 0 N (-1) f) :
    At p 2 (J p h m (relation p h * f)) := by
  have : Fact p.Prime := ⟨w.prime⟩
  have e : J p h m (relation p h * f) = (p:ℚ)^3 * coeff (m+2*h) f := by
    have hh := w.high
    rw [J,relation,add_mul,map_add,map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_right hh.not_ge,coeff_X_pow_mul,
      show m+2*h = m+h+h by omega,coeff_X_pow_mul]
    ring
  rw [e,pow_succ,sq]
  exact (((At.prime.mul At.prime).mul At.prime).mul
    (hf.plain _ (le_of_eq w.cutoff.symm))).mono (by decide)
end Window

#print axioms Window.log_bounds
#print axioms Window.integral_D
#print axioms Window.integrate
#print axioms Window.project_integral
#print axioms Window.telescope
end
end Proofs.Beal.VariableSplitSymbolJetBound
