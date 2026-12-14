module

public import Proofs.Beal.ElevenBranchSymbol
public import Proofs.Beal.VariablePoint
import Mathlib.Tactic

/-! # Leading values at the two rational branches

At β the local coordinate x satisfies x^q = (y-β)(y+β).
Remove each y-β from the polynomial and replace it by 1/(2β).
This is exactly the leading coefficient with respect to x^q.
The ratio of the two leading values is unchanged by scalar multiples.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbol
open Polynomial ElevenBranchSymbol VariableCover
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] [CharZero k] {β d : k}

local instance linear (b : k) : Fact (Irreducible (X - C b)) := ⟨irreducible_X_sub_C b⟩

variable (ne : β ≠ 0)

def side (ne : β ≠ 0) : k[X]⁰ →* kˣ where
  toFun p := Units.mk0 ((branchFreePart (X-C β) p).eval β /
      (2*β)^multiplicity (X-C β) (p:k[X]))
    (div_ne_zero (fun h => not_dvd_branchFreePart _ _ (dvd_iff_isRoot.mpr h))
      (pow_ne_zero _ (mul_ne_zero two_ne_zero ne)))
  map_one' := by
    apply Units.ext
    have h : ¬ X-C β ∣ ((1:k[X]⁰):k[X]) := fun e => by
      have h := dvd_iff_isRoot.mp e
      simp [IsRoot] at h
    rw [Units.val_mk0,branchFreePart_eq_of_not_dvd _ _ h,
      multiplicity_eq_zero_of_not_dvd h,pow_zero,div_one,OneMemClass.coe_one,eval_one,Units.val_one]
  map_mul' p r := by
    apply Units.ext
    simp only [Units.val_mk0,branchFreePart_mul,eval_mul,Units.val_mul]
    have h := multiplicity_mul (irreducible_X_sub_C β).prime (show
      FiniteMultiplicity (X-C β) ((p:k[X]) * (r:k[X])) from finiteOrder (X-C β) (p*r))
    rw [Submonoid.coe_mul,h,pow_add,div_mul_div_comm]

include ne

theorem side_eval (p : k[X]⁰) (h : (p:k[X]).eval β ≠ 0) : (side ne p : k) = (p:k[X]).eval β := by
  have nd : ¬ X-C β ∣ (p:k[X]) := fun e => h (dvd_iff_isRoot.mp e)
  change (branchFreePart (X-C β) p).eval β / (2*β)^multiplicity (X-C β) (p:k[X]) = _
  rw [branchFreePart_eq_of_not_dvd _ _ nd, multiplicity_eq_zero_of_not_dvd nd,pow_zero,div_one]

theorem side_once (p : k[X]⁰) (g : k[X]) (h : (p:k[X]) = (X-C β)*g) (hg : g.eval β ≠ 0) :
    (side ne p : k) = g.eval β / (2*β) := by
  have nd : ¬ X-C β ∣ g := fun e => hg (dvd_iff_isRoot.mp e)
  have eq : (p:k[X]) = (X-C β)^1*g := by rw [pow_one,h]
  have fin := finiteOrder (X-C β) p
  rw [eq] at fin
  have hm : multiplicity (X-C β) (p:k[X]) = 1 := by
    rw [eq,multiplicity_mul (irreducible_X_sub_C β).prime fin,
      multiplicity_pow_self_of_prime (irreducible_X_sub_C β).prime,
      multiplicity_eq_zero_of_not_dvd nd,add_zero]
  change (branchFreePart (X-C β) p).eval β / (2*β)^multiplicity (X-C β) (p:k[X]) = _
  rw [branchFreePart_eq_of_factor _ _ eq nd,hm,pow_one]

theorem side_branch (hβ : β^2=d) (p : k[X]⁰) (h : (p:k[X])=branchPoly d) : side ne p = 1 := by
  have nz := mul_ne_zero (two_ne_zero (α:=k)) ne
  have e : (p:k[X]) = (X-C β)*(X+C β) := by
    rw [h,mul_comm,← sq_sub_sq,← map_pow,hβ,branchPoly]
  apply Units.ext
  rw [side_once ne p _ e (by simpa [two_mul] using nz),eval_add,eval_X,eval_C,
    ← two_mul,div_self nz,Units.val_one]

def ratio (ne : β ≠ 0) : k[X]⁰ →* kˣ := side ne / side (neg_ne_zero.mpr ne)

theorem unramified (p : k[X]⁰) (h : (p:k[X]).eval β ≠ 0) (hn : (p:k[X]).eval (-β) ≠ 0) :
    (ratio ne p : k) = (p:k[X]).eval β / (p:k[X]).eval (-β) := by
  rw [ratio,MonoidHom.div_apply,Units.val_div_eq_div_val,side_eval _ _ h,side_eval _ _ hn]

theorem branch (hβ : β^2=d) (p : k[X]⁰) (h : (p:k[X])=branchPoly d) : ratio ne p = 1 := by
  rw [ratio,MonoidHom.div_apply,side_branch _ hβ p h,side_branch _ ((neg_sq β).trans hβ) p h,div_one]

theorem linear_branch (p : k[X]⁰) (h : (p:k[X])=X-C β) :
    (ratio ne p : k) = -((2*β)^2)⁻¹ := by
  have ev : (p:k[X]).eval (-β) = -(2*β) := by rw [h,eval_sub,eval_X,eval_C]; ring
  rw [ratio,MonoidHom.div_apply,Units.val_div_eq_div_val,
    side_once ne p 1 (by rw [h,mul_one]) (by simp),
    side_eval _ _ (by rw [ev]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero ne)),ev,eval_one]
  simp [div_eq_mul_inv,pow_two]

theorem associated {p r : k[X]⁰} (h : Associated (p:k[X]) (r:k[X])) : ratio ne p = ratio ne r := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨v, hv⟩ := ha
  let w : k[X]⁰ := ⟨C (v:k),mem_nonZeroDivisors_of_ne_zero (by simp)⟩
  have hw : (w:k[X])=u := (congrArg C hv).trans hau
  have heq : p*w=r := Subtype.ext (by change (p:k[X])*(w:k[X])=r; rwa [hw])
  have ew : ratio ne w = 1 := by
    apply Units.ext
    rw [unramified ne w (by simp [w]) (by simp [w])]
    simp [w]
  rw [← heq,map_mul,ew,mul_one]

#print axioms side_branch
#print axioms linear_branch
#print axioms associated

end
end Proofs.Beal.VariableSplitSymbol
