module

public import Proofs.Beal.VariableOrbitJacobi
import Mathlib.Tactic

/-! # Two Jacobi products of level 301

The packed coefficients count logarithms of x(1-x) to base 2 in
the field with 3011 elements, reduced modulo 301. The autocorrelation
and every finite residue calculation are checked directly.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Jacobi
open NumberField VariableOrbitUnits
open VariableOrbitJacobi (starO)
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2100

scoped instance cm : IsCMField (E 301) :=
  IsCyclotomicExtension.Rat.isCMField (E 301) (S := {301}) ⟨301,rfl,by decide⟩

def coeff (i : ZMod 301) : ℕ :=
  290687108697568943809062051289087445290113917248994409504453587816396173235050353035183803334945806061163904545686982414272025766954959892494309424720488771473852485846268815027344409464045397401264739380342990933362471130383814570508847690209486868163454762129405999752139086155464799040631804224486304528733651432799389855334600401955266554259882083924030096817895821478837119851106158634956669119841401644183995244122213073683663217807538237716503116 / 32^i.val % 32

def weight (k : ℕ) (i : ZMod 301) : ℕ :=
  (#[0,1,6,7,36,37,42][i.val%7]! * i.val^k) % 43

abbrev J {R : Type*} [CommRing R] (z : R) := VariableOrbitJacobi.J coeff z

abbrev A (k : ℕ) := VariableOrbitJacobi.A coeff (weight k)

theorem by_rows (p : ZMod 301 → Prop)
    (rows : ∀ i : Fin 7, ∀ j : Fin 43, p (↑(43*i.val + j.val : ℕ))) :
    ∀ a : ZMod 301, p a := by
  intro a
  have ha := a.val_lt
  specialize rows ⟨a.val / 43,by omega⟩ ⟨a.val % 43,by omega⟩
  simpa only [Nat.div_add_mod,ZMod.natCast_zmod_val] using rows

theorem correlation : ∀ d : ZMod 301,
    (∑ i : ZMod 301, coeff (d+i) * coeff i) = 30070 + if d = 0 then 3011 else 0 := by
  apply by_rows
  intro i
  fin_cases i <;> decide +kernel

theorem gen_star : gen 301 * starO 301 (gen 301) = 1 := VariableOrbitJacobi.gen_star 301

variable (k : ℕ) (hk : k=6 ∨ k=8)
include hk

theorem weight_coprime : ∀ i, weight k i ≠ 0 → i.val.Coprime 301 := by
  rcases hk with rfl|rfl <;> decide +kernel

theorem weight_sum : ∑ i, weight k i = 5418 := by
  rcases hk with rfl|rfl <;> decide +kernel

theorem anti : A k * starO 301 (A k) = ((3011:O 301)^126)^43 := by
  have eq := VariableOrbitJacobi.anti coeff (weight k) (by decide) correlation (weight_coprime k hk)
  rw [weight_sum k hk] at eq
  rw [←pow_mul]
  exact eq

theorem nonzero : A k ≠ 0 :=
  VariableOrbitJacobi.nonzero coeff (weight k) (by decide) correlation (weight_coprime k hk) (by decide)

#print axioms anti
#print axioms nonzero
#print axioms correlation
#print axioms weight_sum
#print axioms gen_star
end
end Proofs.Beal.VariableR301Jacobi
