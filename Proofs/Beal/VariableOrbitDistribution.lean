module

public import Proofs.Beal.SeventeenLogDistribution
import all Proofs.Beal.SeventeenLogDistribution
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! # Distribution of geometric corrections for Dirichlet logarithms -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitDistribution
open Finset DirichletCharacter ZMod Polynomial SeventeenLogDistribution
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {N : ℕ} [NeZero N]

/-- Logarithmic Fourier coefficient for a polynomial orbit at level `N`. -/
def correctedLog (F : ℤ[X]) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖aeval (stdAddChar j) F‖ : ℂ)

/-- A geometric factor formed on the `l`-th powers of the roots. -/
def geom (m : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range m, z^k

def correction (l m : ℕ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖geom m (stdAddChar j ^ l)‖ : ℂ)

theorem geometric (m : ℕ) (z : ℂ) : 1-z^m = (1-z)*geom m z := by
  rw [geom,←neg_sub z,neg_mul,mul_geom_sum,neg_sub]

variable {d l m b : ℕ}

/-- Invariance of the weights under the kernel of reduction implies that
a nonzero coefficient comes from a character of the smaller level. -/
theorem supported (hN : N=d*l) (χ : DirichletCharacter ℂ N)
    (ne : correction l m χ ≠ 0) : χ.conductor ∣ d := by
  subst N
  have : NeZero d := ⟨left_ne_zero_of_mul (NeZero.ne (d*l))⟩
  have hd := dvd_mul_right d l
  rw [←mem_conductorSet_iff_conductor_dvd χ hd,mem_conductorSet_iff]
  apply (factorsThrough_iff_ker_unitsMap hd).mpr
  intro u hu
  apply Units.ext
  change χ u = 1
  have reduced := congrArg (fun v : (ZMod d)ˣ => (v:ZMod d)) (MonoidHom.mem_ker.mp hu)
  change _ = (1 : ZMod d) at reduced
  rw [ZMod.unitsMap_val,ZMod.cast_eq_val] at reduced
  have hm := (ZMod.natCast_eq_natCast_iff ..).mp (reduced.trans Nat.cast_one.symm)
  have h : (l:ZMod (d*l)) * u = l := by
    have e := (ZMod.natCast_eq_natCast_iff ..).mpr
      (show l * (u:ZMod (d*l)).val ≡ l * 1 [MOD d*l] by
        simpa only [mul_comm l d] using hm.mul_left' l)
    simpa only [Nat.cast_mul,natCast_zmod_val,Nat.cast_one,mul_one] using e
  have fixed (j : ZMod (d*l)) : stdAddChar ((u : ZMod (d*l))*j)^l = stdAddChar j^l := by
    rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,h]
  have eq : χ u * correction l m χ = correction l m χ := by
    rw [correction,mul_sum]
    apply Fintype.sum_equiv u.mulLeft
    intro j
    change _ = χ ((u:ZMod (d*l))*j) * (Real.log ‖geom m (stdAddChar ((u:ZMod (d*l))*j)^l)‖ : ℂ)
    rw [fixed,map_mul,mul_assoc]
  exact mul_right_cancel₀ ne (eq.trans (one_mul _).symm)

private theorem cast_sum (f : ZMod N → ℂ) :
    ∑ j, f j = ∑ n ∈ range N, f (n : ZMod N) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    exact congrArg f (natCast_zmod_val j).symm

variable [NeZero d] [NeZero l]

private theorem count_lifts (cop : l.Coprime d) (f : ZMod d → ℂ) :
    (∑ n ∈ range (d*l), (f n - if l ∣ n then f n else 0)) = ((l : ℂ)-1) * ∑ j, f j := by
  have perm : ∑ n ∈ range d, f ((l*n : ℕ) : ZMod d) = ∑ j, f j := by
    let u := unitOfCoprime l cop
    have eq := cast_sum (fun j : ZMod d => f (l*j))
    simp only [Nat.cast_mul]
    exact eq.symm.trans (Equiv.sum_comp u.mulLeft f)
  rw [sum_sub_distrib,multiples (d:=d) (l:=l) (fun n => f n),perm,sum_blocks]
  have val (k a : ℕ) : ((d*k+a : ℕ) : ZMod d) = a := by simp
  simp_rw [val]
  rw [←cast_sum,sum_const,card_range,nsmul_eq_mul]
  ring

/-- The powers map contributes `l-1` lifts to each weight after discarding
the unique multiple of `l`. -/
theorem induced (cop : l.Coprime d) (hl : l.Prime) (m : ℕ)
    (ψ : DirichletCharacter ℂ d) :
    correction l m (changeLevel (dvd_mul_right d l) ψ) =
      ((l:ℂ)-1) * ∑ j, ψ j * (Real.log ‖geom m (stdAddChar j)‖ : ℂ) := by
  let f (j : ZMod d) := ψ j * (Real.log ‖geom m (stdAddChar j)‖ : ℂ)
  rw [correction,cast_sum]
  refine Eq.trans ?_ (count_lifts cop f)
  apply sum_congr rfl
  intro n _
  have phase : stdAddChar (n : ZMod (d*l)) ^ l = stdAddChar (n : ZMod d) := phase_pow d l n
  rw [phase,induced_value hl ψ n,sub_mul,ite_mul,zero_mul]

/-- Reindexing the logarithms by `m` scales the character by its value
on the inverse `b` of `m`. -/
theorem shifted (hd : d ≠ 1) (hb : (m:ZMod d)*b=1) (ψ : DirichletCharacter ℂ d) :
    (∑ j, ψ j * (Real.log ‖geom m (stdAddChar j)‖ : ℂ)) =
      (ψ (b:ZMod d) - 1) * logSum ψ := by
  let w (j : ZMod d) : ℂ := Real.log ‖1 - stdAddChar j‖
  have nz {j : ZMod d} (hj : j ≠ 0) : 1 - stdAddChar j ≠ 0 := fun e =>
    hj (injective_stdAddChar ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
  have scaled (j : ZMod d) :
      ψ j * (Real.log ‖geom m (stdAddChar j)‖ : ℂ) = ψ j * w (m*j) - ψ j * w j := by
    by_cases hj : j=0
    · simp [hj, ψ.map_zero' hd]
    have n : (m:ZMod d)*j ≠ 0 := by
      intro e
      apply hj
      rw [←one_mul j,←hb,mul_right_comm,e,zero_mul]
    have factor : 1 - stdAddChar ((m:ZMod d)*j) = (1-stdAddChar j)*geom m (stdAddChar j) := by
      rw [←nsmul_eq_mul,AddChar.map_nsmul_eq_pow,geometric]
    have h := right_ne_zero_of_mul (factor ▸ nz n : (1-stdAddChar j)*geom m (stdAddChar j) ≠ 0)
    unfold w
    rw [factor,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (nz hj)) (norm_ne_zero_iff.mpr h),
      Complex.ofReal_add,mul_add,add_sub_cancel_left]
  have perm : ∑ j, ψ j * w (m*j) = ψ (b:ZMod d) * logSum ψ := by
    let u : (ZMod d)ˣ := ⟨b,m,(mul_comm _ _).trans hb,hb⟩
    rw [logSum,mul_sum]
    symm
    apply Fintype.sum_equiv u.mulLeft
    intro j
    change ψ (b:ZMod d) * (ψ j * w j) = ψ (b*j) * w (m*(b*j))
    rw [←mul_assoc (m:ZMod d),hb,one_mul,map_mul,mul_assoc]
  simp_rw [scaled]
  rw [sum_sub_distrib,perm,sub_mul,one_mul]
  rfl

#print axioms supported
#print axioms induced
#print axioms shifted

end
end Proofs.Beal.VariableOrbitDistribution
