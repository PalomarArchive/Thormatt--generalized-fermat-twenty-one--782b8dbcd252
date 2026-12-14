module

public import Proofs.Beal.VariableSplitFiltrationLReduction
public import Proofs.Beal.VariableSplitSymbolJetBound
import Mathlib.Tactic

/-! # Recovering scaled logarithm coefficients from a finite table

The table contains the constant of a logarithm and the positive
coefficients of its Euler derivative. The projections use 29^b f_n
in block b. At n=29 or 58 the block factor cancels the denominator
before reduction, so no extra residue digit is required.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTable
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetResidue
  VariableSplitFiltrationLReduction PowerSeries
noncomputable section
set_option maxHeartbeats 1200000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

abbrev Z := ZMod (29^2)
abbrev T := ℕ → Z

def Holds (x : ℚ) (s : Z) : Prop := ∃ h : At 29 0 x, red h=s

def Reads (f : S) (t : T) : Prop :=
  ∀ n : ℕ, n≤75 → Holds (if n=0 then coeff 0 f else (n:ℚ)*coeff n f) (t n)

/-- Base-1024 digits are inverse representatives through 75.
The identity at every unit argument is checked below. -/
def inv (n : ℕ) : ℕ :=
  933958853969626692774894481454750312743498999513834250080577295553165732442405148519569837932660704472960079025813842425920700147487453001325889069588099943929995372925401828312635142208296311575775534329788791156276762824934400 /
  1024^n % 1024

theorem inverse (n : ℕ) (hn : n≤75) (d : ¬29∣n) : (n:Z)*inv n=1 := by
  have check : ∀ i : Fin 76, ¬29∣i.val → (i.val:Z)*inv i.val=1 := by decide +kernel
  exact check ⟨n,by omega⟩ d

def scaled (t : T) (b n : ℕ) : Z :=
  if n=0 then 29^b*t 0
  else if 29 ∣ n then 29^(b-1)*t n*inv (n/29)
  else 29^b*t n*inv n

variable {s t : Z} {x y : ℚ} {b n : ℕ}

namespace Holds

theorem value (a : Holds x s) (h : At 29 0 x) : red h = s := a.choose_spec

theorem nat (n : ℕ) : Holds n n := ⟨_,red_nat _⟩

theorem zero : Holds 0 0 := by simpa using nat 0

theorem add (a : Holds x s) (b : Holds y t) : Holds (x+y) (s+t) :=
  ⟨_,(red_add a.choose b.choose).trans (congrArg₂ (· + ·) a.choose_spec b.choose_spec)⟩

theorem sub (a : Holds x s) (b : Holds y t) : Holds (x-y) (s-t) :=
  ⟨_,(red_sub a.choose b.choose).trans (congrArg₂ (· - ·) a.choose_spec b.choose_spec)⟩

theorem mul (a : Holds x s) (b : Holds y t) : Holds (x*y) (s*t) :=
  ⟨_,(red_mul a.choose b.choose).trans (congrArg₂ (· * ·) a.choose_spec b.choose_spec)⟩

theorem pow (a : Holds x s) (n : ℕ) : Holds (x^n) (s^n) := by
  induction n with
  | zero => simpa using nat 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul a

theorem factor (b : ℕ) : Holds (29^b) (29^b) :=
  (show Holds 29 29 by simpa using nat 29).pow b

theorem sum {ι : Type*} (u : Finset ι) (f : ι → ℚ) (g : ι → Z)
    (h : ∀ i∈u, Holds (f i) (g i)) : Holds (∑ i∈u, f i) (∑ i∈u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact zero
  | insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem remove (hn : n≤75) (d : ¬29 ∣ n) (a : Holds (x*n) s) : Holds x (s*inv n) := by
  have hx := recover d a.choose
  have r : red hx*n=s := by
    rw [←red_nat,←red_mul hx (At.nat n)]
    exact a.choose_spec
  exact ⟨hx,by rw [←r,mul_assoc,inverse n hn d,mul_one]⟩

theorem divide (hn : n≤75) (d : ¬29 ∣ n) (a : Holds x s) : Holds (x/n) (s*inv n) := by
  apply remove hn d
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by rintro rfl;exact d (dvd_zero _)))]
  exact a

end Holds

variable {f : S} {u : T}

theorem Reads.deriv (r : Reads f u) (hn : n≤75) (nz : 0<n) :
    Holds (coeff n (D f)) (u n) := by
  rw [coeff_D,mul_comm]
  simpa only [ite_eq_right (ne_of_gt nz)] using r n hn

theorem Reads.scaled (r : Reads f u) (b n : ℕ) (hn : n≤75)
    (safe : n<29 ∨ 0<b) : Holds (29^b * coeff n f) (scaled u b n) := by
  have t := r n hn
  unfold VariableSplitPlaceTable.scaled
  split
  · subst n
    rw [ite_eq_left rfl] at t
    exact (Holds.factor b).mul t
  · rename_i nz
    rw [ite_eq_right nz] at t
    split
    · rename_i hd
      have z : ¬29 ∣ n/29 := by omega
      have e : b-1+1=b := by omega
      have w : (n:ℚ)=29*↑(n/29:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
      apply Holds.remove (by omega) z
      have a := (Holds.factor (b-1)).mul t
      rw [w] at a
      rw [show (29:ℚ)^b * coeff n f * ↑(n/29:ℕ) =
          29^(b-1)* (29*↑(n/29:ℕ)*coeff n f) by
        have h : (29:ℚ)^b=29^(b-1)*29 := by rw [←pow_succ,e]
        rw [h];ring]
      exact a
    · rename_i hd
      apply Holds.remove hn hd
      rw [mul_assoc,mul_comm (coeff n f)]
      exact (Holds.factor b).mul t

#print axioms Reads.scaled
end
end Proofs.Beal.VariableSplitPlaceTable
