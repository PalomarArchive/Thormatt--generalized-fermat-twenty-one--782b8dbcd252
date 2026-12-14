module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Transport of a primitive character product identity

The target may have nilpotents. Requiring that all proper powers differ
from one by a unit separates the desired cyclotomic factor in this ring.
No separability assumption on the target ring is used.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Transport
open Polynomial Finset
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ} {t : R}

structure Place (n : ℕ) (t : R) : Prop where
  period : t^n = 1
  lower : ∀ d ∈ n.divisors.erase n, IsUnit (t^d - 1)

variable (hn : 0 < n)
include hn

private theorem eval_all (x : R) :
    (∏ d ∈ n.divisors, aeval x (cyclotomic d ℤ)) = x^n-1 := by
  rw [←map_prod,prod_cyclotomic_eq_X_pow_sub_one hn,map_sub,map_pow,aeval_X,map_one]

theorem Place.root (h : Place n t) : aeval t (cyclotomic n ℤ) = 0 := by
  have unit : IsUnit (∏ d ∈ n.divisors.erase n, aeval t (cyclotomic d ℤ)) := by
    apply IsUnit.prod_iff.mpr
    intro d hd
    have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_erase.mp hd).2).1 hn
    have u := h.lower d hd
    rw [←eval_all pos] at u
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => aeval t (cyclotomic j ℤ))
      (Nat.mem_divisors.mpr ⟨dvd_rfl,pos.ne'⟩ : d ∈ d.divisors)) u
  apply unit.mul_right_eq_zero.mp
  rw [prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩),eval_all hn,h.period,sub_self]

theorem transfer {z : ℂ} (hz : IsPrimitiveRoot z n) (h : Place n t)
    {f g : ℤ[X]} (he : aeval z f = aeval z g) : aeval t f = aeval t g := by
  have dv := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
    (show aeval z (f-g) = 0 by rw [map_sub,he,sub_self])
  rw [←cyclotomic_eq_minpoly hz hn] at dv
  obtain ⟨u,hu⟩ := dv
  apply sub_eq_zero.mp
  rw [←map_sub,hu,map_mul,h.root hn,zero_mul]

#print axioms transfer
end
end Proofs.Beal.Variable497Transport
