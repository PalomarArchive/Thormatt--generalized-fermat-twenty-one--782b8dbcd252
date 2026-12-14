module

public import Proofs.Beal.VariableSplitSymbolJetLow
public import Proofs.Beal.VariableSplitFiltrationLReduction
import Mathlib.Tactic

/-! # The only pole of the middle logarithmic convolution

In total degree m+h a log can have a simple pole only at index p.
Multiplication by p and the Euler derivative therefore give exactly
one surviving term. The corresponding low convolution is integral.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetPole
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitFiltrationLReduction VariableSplitSymbolJetSymbol PowerSeries
noncomputable section
set_option maxHeartbeats 1200000

variable {p h m N : ℕ} [Fact p.Prime] {f g a b : S} {s t : ZMod p} {x y : ℚ}

def Reads (p : ℕ) [Fact p.Prime] (x : ℚ) (s : ZMod p) : Prop :=
  ∃ h : At p 0 x, res h = s

namespace Reads
theorem uniq (a : Reads p x s) (b : Reads p x t) : s=t :=
  a.choose_spec.symm.trans b.choose_spec

theorem eq (a : Reads p x s) (e : At p 1 (y-x)) : Reads p y s := by
  have b : At p 0 y := by simpa using (e.mono (show (0:ℤ) ≤ 1 by decide)).add a.choose
  exact ⟨b, ((res_eq _ _).mpr e).trans a.choose_spec⟩

theorem zero (e : At p 1 x) : Reads p x 0 := ⟨e.mono (by decide),(res_zero _).mpr e⟩
theorem nat (p : ℕ) [Fact p.Prime] (n : ℕ) : Reads p n n := ⟨_,res_nat n⟩
theorem int (p : ℕ) [Fact p.Prime] (n : ℤ) : Reads p n n := ⟨_,res_int n⟩

theorem add (a : Reads p x s) (b : Reads p y t) : Reads p (x+y) (s+t) :=
  ⟨_, (res_add a.choose b.choose).trans (congrArg₂ (· + ·) a.choose_spec b.choose_spec)⟩

theorem sub (a : Reads p x s) (b : Reads p y t) : Reads p (x-y) (s-t) :=
  ⟨_, (res_sub a.choose b.choose).trans (congrArg₂ (· - ·) a.choose_spec b.choose_spec)⟩

theorem neg (a : Reads p x s) : Reads p (-x) (-s) := by
  simpa using (zero (p:=p) At.zero).sub a

theorem mul (a : Reads p x s) (b : Reads p y t) : Reads p (x*y) (s*t) :=
  ⟨_, (res_mul a.choose b.choose).trans (congrArg₂ (· * ·) a.choose_spec b.choose_spec)⟩

theorem pow (a : Reads p x s) (n : ℕ) : Reads p (x^n) (s^n) := by
  induction n with
  | zero => simpa using nat p 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul a

theorem sum {ι : Type*} (u : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (w : ∀ i∈u, Reads p (f i) (g i)) : Reads p (∑ i∈u, f i) (∑ i∈u, g i) :=
  ⟨_, res_sum u f g (fun i hi => (w i hi).choose) (fun i hi => (w i hi).choose_spec)⟩

end Reads

open Classical in
def low (p : ℕ) [Fact p.Prime] (f : S) (i : ℕ) : ZMod p :=
  if h : At p 0 (coeff i f) then res h else 0

theorem low_read {i : ℕ} (x : At p 0 (coeff i f)) :
    Reads p (coeff i f) (low p f i) := ⟨x,by rw [low,dite_eq_left x]⟩

theorem regular (_j : Window p h m N) (x : Logs p h N a f) {i : ℕ}
    (hi : i ≤ N) (hd : ¬ p ∣ i) : At p 0 (coeff i f) :=
  recover hd (by rw [←coeff_D];exact x.derivative.plain _ hi)

theorem small (j : Window p h m N) (x : Logs p h N a f) {i : ℕ} (hi : i ≤ m) :
    Reads p (coeff i f) (low p f i) := by
  apply low_read
  by_cases e : i=0
  · subst i;exact (x.zero j).mono (by decide)
  have := j.high
  have := j.ram
  have := j.cutoff
  exact regular j x (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem small_zero (j : Window p h m N) (x : Logs p h N a f) : low p f 0 = 0 :=
  (small j x (Nat.zero_le _)).uniq (Reads.zero (x.zero j))

theorem derivative_p (j : Window p h m N) (x : Logs p h N a f) :
    Reads p (p * coeff p f) (low p f 1) := by
  have u := ((small j x (i:=1) (by have := j.low;omega)).neg.pow p).neg
  rw [ZMod.pow_card,neg_neg] at u
  apply u.eq
  rw [sub_neg_eq_add,mul_comm,←coeff_D]
  exact VariableSplitSymbolJetLow.pole j x

theorem low_product (j : Window p h m N) (x : Logs p h N a f) (y : Logs p h N b g) :
    Reads p (coeff m (f*D g))
      (∑ i ∈ Finset.range (m+1), low p f i * (low p g (m-i) * (↑(m-i:ℕ)))) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Reads.sum
  intro i hi
  dsimp
  rw [coeff_D]
  exact (small j x (by rw [Finset.mem_range] at hi;omega)).mul
    ((small j y (Nat.sub_le m i)).mul (Reads.nat p _))

theorem middle_product (j : Window p h m N) (x : Logs p h N a f) (y : Logs p h N b g) :
    Reads p (p * coeff (m+h) (f*D g))
      (low p f 1 * (low p g (m-1) * (↑(m-1:ℕ)))) := by
  have := j.low
  have := j.high
  have := j.cutoff
  have := j.ram
  let v := low p f 1 * (low p g (m-1) * (↑(m-1:ℕ)))
  have e : (∑ i ∈ Finset.range (m+h+1), if i=p then v else 0) = v := by
    simp [show p<m+h+1 by omega]
  change Reads p _ v
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum,←e]
  apply Reads.sum
  intro i hi
  dsimp
  rw [Finset.mem_range] at hi
  by_cases a : i=p
  · subst i
    rw [ite_eq_left rfl,←mul_assoc,show m+h-p=m-1 by omega,coeff_D]
    exact (derivative_p j x).mul ((small j y (Nat.sub_le m 1)).mul (Reads.nat p _))
  rw [ite_eq_right a]
  apply Reads.zero
  refine At.prime.mul (s:=0) ?_
  refine At.mul (r:=0) (s:=0) ?_ (y.derivative.plain _ (by omega))
  by_cases bi : i=0
  · subst i;exact (x.zero j).mono (by decide)
  apply regular j x (by omega)
  intro hd
  by_cases ci : i<p
  · exact ci.not_ge (Nat.le_of_dvd (by omega) hd)
  have dv : p∣i-p := Nat.dvd_sub hd (dvd_refl p)
  have := Nat.le_of_dvd (by omega) dv
  omega

#print axioms derivative_p
#print axioms low_product
#print axioms middle_product
end
end Proofs.Beal.VariableSplitSymbolJetPole
