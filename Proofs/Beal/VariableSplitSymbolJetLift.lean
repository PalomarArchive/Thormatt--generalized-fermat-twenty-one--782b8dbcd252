module

public import Proofs.Beal.VariableSplitSymbolJetLog
import Mathlib.Tactic

/-! # Recover relative variation from two coefficient blocks

For an integral series c, vanishing of cᵢ − p cᵢ₊ₕ modulo p² for
0 ≤ i < h gives c = (p + X^h) U up to filtered weight two. This
property is preserved under multiplication by any integral series.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetLift
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolVariation
open VariableSplitSymbolJetProject VariableSplitSymbolJetLog PowerSeries
noncomputable section
set_option maxHeartbeats 1150000

def Blocks (p h : ℕ) (a : S) : Prop :=
  ∀ n : ℕ, n < h → At p 2 (coeff n a - (p:ℚ)*coeff (n+h) a)

variable {p h m N : ℕ} {a b f g F : S}

private def block (h : ℕ) (f : S) : S :=
  PowerSeries.mk fun n => if n < h then coeff (n+h) f else 0

theorem of_blocks (j : Window p h m N) (u : Bound p 0 N 0 a) (e : Blocks p h a) :
    Relative p h N a := by
  have : Fact p.Prime := ⟨j.prime⟩
  have hn := j.cutoff
  have hb : Bound p 0 N 0 (block h a) := by
    apply Bound.of_plain
    intro n _
    rw [block,coeff_mk]
    split
    · exact u.plain _ (by omega)
    · exact At.zero
  refine ⟨u,block h a,hb,?_⟩
  have hr : Bound p 0 N 0 (relation p h) := by
    apply Bound.of_plain
    intro n _
    rw [relation,map_add,coeff_C,coeff_X_pow]
    apply At.add
    · split
      · exact At.nat _
      · exact At.zero
    · split
      · simpa using (At.nat (p:=p) 1)
      · exact At.zero
  intro n nn
  by_cases l : n < h
  · rw [Nat.div_eq_of_lt l,map_sub,relation,add_mul,map_add,coeff_C_mul,coeff_X_pow_mul',
      ite_eq_right l.not_ge,add_zero,block,coeff_mk,ite_eq_left l]
    simpa using e n l
  by_cases t : n < 2*h
  · have e₁ : h ≤ n := by omega
    have e₂ : n-h < h := by omega
    rw [map_sub,relation,add_mul,map_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left e₁,
      block,coeff_mk,ite_eq_right l,coeff_mk,ite_eq_left e₂,Nat.sub_add_cancel e₁,
      mul_zero,zero_add,sub_self]
    exact At.zero
  have lt : 2 ≤ n/h := (Nat.le_div_iff_mul_le (by have := j.high; omega)).mpr (by omega)
  exact ((u.sub (hr.mul hb)).plain n nn).mono (by omega)

theorem mul (r : Relative p h N a) (u : Bound p 0 N 0 b) [Fact p.Prime] :
    Relative p h N (a*b) := by
  obtain ⟨U,hu,e⟩ := r.difference
  refine ⟨r.integral.mul u,U*b,hu.mul u,?_⟩
  rw [←mul_assoc,←sub_mul]
  exact e.mul u.weighted

theorem positive (j : Window p h m N) (r : Relative p h N a) :
    Bound p h N 1 a := by
  have : Fact p.Prime := ⟨j.prime⟩
  have hh : h ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.high)
  have hx : Bound p h N 1 (X^h) := by
    intro n _
    rw [coeff_X_pow]
    split
    · subst n
      rw [Nat.div_self (Nat.pos_of_ne_zero hh)]
      simpa using (At.nat (p:=p) 1)
    · exact At.zero
  have hrel : Bound p h N 1 (relation p h) := (Bound.const At.prime).add hx
  obtain ⟨U,hu,e⟩ := r.difference
  simpa only [sub_add_cancel] using (e.mono (by decide : (1:ℤ) ≤ 2)).add (hrel.mul hu.weighted)

private theorem binomial [Fact p.Prime] {x : ℚ} (hx : At p 1 x) (n : ℕ) :
    At p 2 ((1+x)^n-1-n*x) := by
  induction n with
  | zero => simpa using (At.zero (p:=p) (r:=2))
  | succ n ih =>
    have h₁ := ih.mul (((At.nat (p:=p) 1).add (hx.mono (by decide : (0:ℤ) ≤ 1))))
    have h₂ := (At.nat n).mul (hx.mul hx)
    convert h₁.add h₂ using 1
    · norm_num
    · push_cast
      rw [pow_succ]
      ring

private theorem log_zero (j : Window p h m N) (x : Logs p h N a f)
    (y : Logs p h N b g) (r : Relative p h N F) (e : b = a*(1+F)) :
    At p 2 (coeff 0 (R f g F)) := by
  have : Fact p.Prime := ⟨j.prime⟩
  have h₁ := j.high
  have h₂ := j.ram
  have t : At p 1 (constantCoeff F) := by
    simpa [coeff_zero_eq_constantCoeff_apply] using positive j r 0 (Nat.zero_le _)
  have bF := binomial t h
  have tF : At p 1 ((1+constantCoeff F)^h-1) := by
    simpa only [sub_add_cancel] using (bF.mono (by decide : (1:ℤ) ≤ 2)).add ((At.nat h).mul t)
  have z := y.base
  rw [e,map_mul,map_add,map_one,mul_pow] at z
  have z₁ := (x.base.add bF).add (x.fermat.mul tF)
  have d : At p 2 (constantCoeff g-constantCoeff f-constantCoeff F) := by
    apply recover (n:=h) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    convert z₁.sub z using 1
    ring
  rw [R,coeff_zero_eq_constantCoeff_apply,map_add,map_sub,map_mul,map_sub,map_mul,
    map_ofNat,map_pow]
  convert (d.add d).add (t.mul t) using 1
  ring

theorem change (j : Window p h m N) (x : Logs p h N a f) (y : Logs p h N b g)
    (r : Relative p h N F) (e : b = a*(1+F)) : Change p h N f g F := by
  have : Fact p.Prime := ⟨j.prime⟩
  refine ⟨x.derivative,y.derivative,(x.zero j).mono (by decide),
    log_zero j x y r e,positive j r,?_⟩
  have dy := y.deriv
  rw [e,D_mul,←x.deriv,D_add,show D 1 = 0 by rw [D,derivative_one,mul_zero]] at dy
  apply mul_left_cancel₀ x.nz
  linear_combination dy

/-- The common denominator can be cleared before checking the blocks. -/
theorem changes (j : Window p h m N) (x : Logs p h N a f) (y : Logs p h N b g)
    (r : Relative p h N (b-a)) :
    ∃ F : S, b = a*(1+F) ∧ Relative p h N F ∧ Change p h N f g F := by
  have : Fact p.Prime := ⟨j.prime⟩
  have t := mul r x.inverse_integral
  have e : b = a*(1+(b-a)*a⁻¹) := by
    rw [mul_add,mul_one,mul_left_comm,PowerSeries.mul_inv_cancel _ x.ne,mul_one,add_sub_cancel]
  exact ⟨_,e,t,change j x y t e⟩

#print axioms of_blocks
#print axioms change
#print axioms changes
end
end Proofs.Beal.VariableSplitSymbolJetLift
