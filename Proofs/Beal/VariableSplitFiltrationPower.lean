module

public import Proofs.Beal.VariableSplitFiltration
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic

/-! # Principal p-th powers for a cyclotomic uniformizer

If π^(p−1) = −p, the two lowest terms of the p-th power of a
principal unit cancel to one further degree by Frobenius in the
prime residue field. This makes every principal quotient through
depth p an elementary abelian p-group.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationPower
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {p n : ℕ} {P : Place K p} {x y u : K}

theorem neg (h : Near P x n) : Near P (-x) n := by
  rwa [Near,P.v.map_neg]

theorem add (h : Near P x n) (g : Near P y n) : Near P (x+y) n :=
  P.v.map_le_add h g

theorem times (h : 0 ≤ P.v x) (g : 0 ≤ P.v y) : 0 ≤ P.v (x*y) := by
  rw [P.v.map_mul]
  exact add_nonneg h g

theorem nat_int (P : Place K p) (k : ℕ) : 0 ≤ P.v (k:K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact P.v.map_le_add ih (by simp)

theorem factor (h : Near P x n) : ∃ u, 0 ≤ P.v u ∧ x=P.π^n*u := by
  refine ⟨x/P.π^n,?_,(mul_div_cancel₀ _ (pow_ne_zero _ P.uniform_ne)).symm⟩
  rw [div_eq_mul_inv,P.v.map_mul,P.v.map_inv]
  have t : P.v (P.π^n)=n := by simp [P.v.map_pow,P.uniform]
  rw [t]
  exact le_trans (show 0 ≤ (n:WithTop ℤ) + -(n:WithTop ℤ) by norm_cast;simp)
    (add_le_add_left h _)

theorem residue_pow (hx : 0 ≤ P.v x) (k : ℕ) :
    0≤P.v (x^k) ∧ P.r (x^k)=P.r x^k := by
  induction k with
  | zero => simp [P.one]
  | succ k ih =>
    rw [pow_succ,pow_succ,P.mul ih.1 hx,ih.2]
    exact ⟨times ih.1 hx,rfl⟩

theorem middle (a : K) (hp : 2≤p) :
    (a+1)^p=1+(p:K)*a+a^p+
      ∑ i ∈ Finset.range (p-2), a^(i+2)*(p.choose (i+2):K) := by
  rw [add_pow,Finset.sum_range_succ]
  have t : p-2+1+1=p := by omega
  have e := Finset.sum_range_succ' (fun i => a^i*(p.choose i:K)) (p-2+1)
  rw [t,Finset.sum_range_succ' (fun i => a^(i+1)*(p.choose (i+1):K))] at e
  simp only [one_pow,mul_one,e,Nat.choose_self,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,pow_zero,pow_one,zero_add]
  ring

variable [Fact p.Prime]

theorem middle_bound (ram : P.π^(p-1)= -(p:K)) (h : Near P x 1) (k : ℕ)
    (k2 : 2≤k) (kp : k<p) : Near P (x^k*(p.choose k:K)) (p+1) := by
  obtain ⟨m,e⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) kp
  have r : Near P (p:K) (p-1) := by
    rw [show (p:K) = -P.π^(p-1) by rw [ram,neg_neg]]
    exact neg (P.power _)
  have a : Near P (x^k) k := by
    obtain ⟨v,hv,s⟩ := factor h
    rw [pow_one] at s
    rw [s,mul_pow]
    exact (P.power _).byInt (residue_pow hv _).1
  rw [e,Nat.cast_mul]
  exact (a.mul (r.byInt (nat_int P m))).lower (by omega)

theorem binomial (ram : P.π^(p-1)= -(p:K)) (hu : 0 ≤ P.v u) :
    Near P ((P.π*u+1)^p-1) (p+1) := by
  have hp := (Fact.out : p.Prime).two_le
  have b : Near P (P.π*u) 1 := by simpa using (P.power 1).byInt hu
  have r : Near P (u^p-u) 1 := by
    have g := residue_pow hu p
    have e := (P.ker (P.v.map_le_sub g.1 hu)).mp (by
      rw [P.sub g.1 hu,g.2,ZMod.pow_card,sub_self])
    simpa [Near] using e
  rw [middle (P.π*u) hp,show (p:K) = -P.π^(p-1) by rw [ram,neg_neg],
    show 1+-P.π^(p-1)*(P.π*u)+(P.π*u)^p=1+P.π^p*(u^p-u) by
      have t : P.π^(p-1)*P.π=P.π^p := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      rw [mul_pow]
      linear_combination -u*t,add_assoc,add_sub_cancel_left]
  apply add ((P.power _).mul r)
  apply P.v.map_le_sum
  intro i hi
  have := Finset.mem_range.mp hi
  exact middle_bound ram b _ (by omega) (by omega)

theorem principal_power (ram : P.π^(p-1)= -(p:K)) (hx : Principal P x) :
    Near P (1-x^p) (p+1) := by
  have h := neg (show Near P (1-x) 1 from hx)
  rw [neg_sub] at h
  obtain ⟨v,hv,e⟩ := factor h
  rw [pow_one] at e
  have q := neg (binomial ram hv)
  rwa [←e,sub_add_cancel,neg_sub] at q

#print axioms principal_power
end
end Proofs.Beal.VariableSplitFiltrationPower
