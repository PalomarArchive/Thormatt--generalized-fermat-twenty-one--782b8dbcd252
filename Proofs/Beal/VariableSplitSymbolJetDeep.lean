module

public import Proofs.Beal.VariableSplitSymbolJetPole
public import Proofs.Beal.VariableSplitFiltrationLCoeff
import Mathlib.Tactic

/-! # The projected primitive on the deep disk

If A=X^n a and n>p, then g=log(1−A) agrees with −A through
weight one. The primitive is 2A−fA after doubling. The last
projected block of fA still contributes in degree p. Its value
cancels the degree-one term of the unit logarithm.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetDeep
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetPole VariableSplitSymbolVariation VariableSplitSymbolJetProject
  VariableSplitSymbolJetSymbol VariableSplitFiltrationCancel PowerSeries
open VariableSplitFiltrationLCoeff (Fits digit_res)
noncomputable section
set_option maxHeartbeats 1400000

variable {p h m N n i : ℕ} [Fact p.Prime] {f g a y : S}
  {P Y : Polynomial (ZMod p)}

private theorem derivative_Xn (n : ℕ) : D (X^n) = (X:S)^n*n := by
  rw [D,derivative_X_pow,map_natCast]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ];ring

theorem primitive (j : Window p h m N) (x : Logs p h N a f)
    (e : Bound p h N 2 (g + X^n*a)) :
    At p 2 (2 * digit p h m n 0 f g - J p h m (2*(X^n*a) - f*(X^n*a))) := by
  let z := X^n*a
  have df : D z = z * (D f + n) := by
    unfold z
    rw [D_mul,derivative_Xn,←x.deriv]
    ring
  have l := (j.log_bounds x.derivative ((x.zero j).mono (by decide))).2
  have d : Bound p h N 0 (D f + n) := by
    apply x.derivative.weighted.add
    simpa using (Bound.integer (p:=p) (h:=h) (N:=N) n)
  have b : Bound p h N 2 (B n 0 f g - D (2*z - f*z)) := by
    have t : B n 0 f g - D (2*z - f*z) =
        D (f*(g+z)) - 2*((g+z)*(D f+n)) := by
      rw [B,D_sub,D_mul,D_two,D_mul f z,D_mul f (g+z),D_add,df,Int.cast_natCast,Int.cast_zero]
      ring
    rw [t]
    exact (l.mul e).deriv.sub (e.mul d).twice
  have t := j.project_integral b
  rw [integral_sub,J_sub,j.integral_D] at t
  rw [digit,mul_div_cancel₀ _ (by norm_num)]
  exact t

theorem top (j : Window p h m N) (x : Logs p h N a f)
    (hy : Bound p 0 N 0 y) :
    Reads p (p * coeff (m-1+h) (f*y)) (low p f 1 * low p y (m-1-1)) := by
  have := j.low
  have := j.high
  have := j.cutoff
  have := j.ram
  have e : (∑ k ∈ Finset.range (m-1+h+1),
      if k=p then low p f 1 * low p y (m-1-1) else 0) =
      low p f 1 * low p y (m-1-1) := by simp [show p<m-1+h+1 by omega]
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum,←e]
  apply Reads.sum
  intro k hk
  dsimp
  rw [Finset.mem_range] at hk
  by_cases a : k=p
  · subst k
    rw [ite_eq_left rfl,←mul_assoc,show m-1+h-p=m-1-1 by omega]
    exact (derivative_p j x).mul (low_read (hy.plain _ (by omega)))
  rw [ite_eq_right a]
  apply Reads.zero
  refine At.prime.mul (s:=0) ?_
  refine At.mul (r:=0) (s:=0) ?_ (hy.plain _ (by omega))
  by_cases bi : k=0
  · subst k;exact (x.zero j).mono (by decide)
  apply regular j x (by omega)
  intro hd
  by_cases ci : k<p
  · exact ci.not_ge (Nat.le_of_dvd (by omega) hd)
  have dv : p∣k-p := Nat.dvd_sub hd (dvd_refl p)
  have := Nat.le_of_dvd (by omega) dv
  omega

def quotient (p h m : ℕ) (t : S) : ℚ :=
  -(coeff (m-1) t) + p * coeff (m-1+h) t

omit [Fact p.Prime] in
theorem shift (j : Window p h m N) (t : S) :
    J p h m ((X:S)^p*t) = p * quotient p h m t := by
  have := j.ram
  have := j.low
  have := j.high
  rw [J,coeff_X_pow_mul',ite_eq_right (by omega),
    show m+h=m-1+p by omega,coeff_X_pow_mul,show m+2*h=m-1+h+p by omega,coeff_X_pow_mul,
    quotient]
  ring

theorem product (j : Window p h m N) (x : Logs p h N a f)
    (hy : Bound p 0 N 0 y) (fp : Fits p m f P) (yp : Fits p m y Y) :
    Reads p (coeff (m-1) (f*y)) ((P*Y).coeff (m-1)) := by
  have := j.cutoff
  rw [coeff_mul,Polynomial.coeff_mul]
  apply Reads.sum
  intro k hk
  have := Finset.mem_antidiagonal.mp hk
  have u := VariableSplitFiltrationLCoeff.low j x (k:=k.1) (by omega)
  have v := hy.plain k.2 (by omega)
  exact Reads.mul ⟨u,(digit_res u).symm.trans (fp _ (by omega))⟩
    ⟨v,(digit_res v).symm.trans (yp _ (by omega))⟩

def base (P Y : Polynomial (ZMod p)) (m : ℕ) :=
  -2 * Y.coeff (m-1) + (tailLog P*Y).coeff (m-1)

theorem residue (j : Window p h m N) (x : Logs p h N a f)
    (hy : Bound p 0 N 0 y) (fp : Fits p m f P) (yp : Fits p m y Y) :
    Reads p (quotient p h m (2*y-f*y)) (base P Y m) := by
  have := j.low
  have := j.cutoff
  have e := top j x hy
  have u (k : ℕ) (hk : k ≤ m) : low p y k = Y.coeff k := by
    have b := hy.plain k (by omega)
    exact (low_read b).uniq ⟨b,(digit_res b).symm.trans (yp _ hk)⟩
  have ef : low p f 1 = P.coeff 1 := fp _ (by omega)
  rw [ef,u _ (by omega)] at e
  have two : Reads p 2 2 := by simpa using Reads.nat p 2
  have z := hy.plain (m-1) (by omega)
  have r : Reads p (coeff (m-1) y) (Y.coeff (m-1)) :=
    ⟨z,(digit_res z).symm.trans (yp _ (by omega))⟩
  have t : Reads p (p*(2*coeff (m-1+h) y)) 0 :=
    Reads.zero (At.prime.mul (two.choose.mul (hy.plain _ (by omega))))
  rw [quotient,map_sub,map_sub,coeff_ofNat_mul,coeff_ofNat_mul,mul_sub]
  have q := ((two.mul r).sub (product j x hy fp yp)).neg.add (t.sub e)
  have a : (Polynomial.C (P.coeff 1)*Polynomial.X*Y).coeff (m-1) =
      P.coeff 1 * Y.coeff (m-1-1) := by
    rw [mul_assoc,mul_comm Polynomial.X,Polynomial.coeff_C_mul,
      show m-1=m-1-1+1 by omega,Polynomial.coeff_mul_X,Nat.add_sub_cancel]
  rw [base,tailLog,sub_mul P,Polynomial.coeff_sub,a]
  convert q using 1
  ring

#print axioms primitive
#print axioms residue
end
end Proofs.Beal.VariableSplitSymbolJetDeep
