module

public import Proofs.Beal.VariableScalarLift
public import Proofs.Beal.VariableSum
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # The surviving slopes when q exactly divides p−1

The cofactor has residue p a^(p−1) when a+b vanishes modulo q².
For q dividing p−1 this cannot be a q-th power unless p is one
modulo q². The same obstruction excludes the two ramified slopes
away from infinity. The ordinary positive diagonal remains.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorSlope
open VariableSlope VariableScalarLift VariableSum
noncomputable section
set_option maxHeartbeats 950000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem not_axis (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1) : ¬ AxisException p q := by
  intro h
  have first : (p:ZMod q) = 1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at hd
    exact hd
  have same : (p:ZMod (q^2))^q = 1 :=
    (pow_eq (y:=1) (by rw [map_natCast,map_one,first])).trans (one_pow _)
  have e : (p:ZMod (q^2)) = 1 := by
    have he := (congrArg (· * (p:ZMod (q^2))) h).trans (one_mul _)
    change (p:ZMod (q^2))^(q-1)*p = p at he
    rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le,same] at he
    exact he.symm
  apply hnd
  rwa [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero]

omit hp hq in
theorem cofactor_mod {a b : ℤ} (hs : (q:ℤ)^2 ∣ a+b) :
    (cofactor p a b : ZMod (q^2)) = (p:ZMod (q^2))*(a:ZMod (q^2))^(p-1) := by
  have eq : (a:ZMod (q^2)) + b = 0 := by
    rw [←Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    exact hs
  have same := eq_neg_of_add_eq_zero_left eq
  simp only [cofactor,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,←same,←pow_add]
  rw [Finset.sum_congr (s₂:=Finset.range p) (g:=fun _ => (a:ZMod (q^2))^(p-1)) rfl
    (fun i hi => by rw [show i+(p-1-i)=p-1 by have := Finset.mem_range.mp hi; omega])]
  simp

theorem unramified_impossible (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1)
    {a b v : ℤ} (hs : (q:ℤ)^2 ∣ a+b) (hu : ¬ (q:ℤ) ∣ a*b)
    (hv : cofactor p a b = v^q) : False := by
  have ha : red q (a:ZMod (q^2)) ≠ 0 := by
    rw [map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hu (dvd_mul_of_dvd_left h b)
  have hred : red q (p:ZMod (q^2)) ≠ 0 := by
    have e := hd
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at e
    rw [map_natCast,e]
    exact one_ne_zero
  have h := cofactor_mod (p:=p) hs
  rw [hv,Int.cast_pow] at h
  apply not_axis hd hnd
  obtain ⟨m,hm⟩ := hd
  exact quotient (by rw [map_pow]; exact pow_ne_zero _ ha) hred
    (y:=(a:ZMod (q^2))^m) (by rw [←pow_mul,Nat.mul_comm,←hm]) h.symm

theorem not_ramified_equal (hl : 2 < q) (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1)
    (away : ¬ q ∣ p) : ¬ EqualException p q 1 := by
  intro he
  have nonzero : red q (p:ZMod (q^2)) ≠ 0 := by
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact away
  have ordinary : ((2:ZMod (q^2))^(p-1))^(q-1) = 1 := by
    obtain ⟨m,hm⟩ := hd
    rw [hm,Nat.mul_comm,pow_mul]
    exact qth (by rw [map_pow]; exact pow_ne_zero _ (two_red hl))
  apply preserve nonzero (not_axis hd hnd) away
  simpa only [EqualException,pow_one,mul_pow,ordinary,one_mul] using he

theorem branches (hl : 2 < q) (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1)
    (away : ¬ q ∣ p) {a b c u v : ℤ} {e : ℕ}
    (hab : IsCoprime a b) (he : e=0 ∨ e=1) (heq : a^p+b^p=c^q)
    (hs : a+b=(p:ℤ)^((q-1)*e)*u^q) (hv : cofactor p a b=(p:ℤ)^e*v^q)
    (hf : crossDifference q (a:ZMod (q^2)) b = 0) :
    (e=0 ∧ (q:ℤ)^2 ∣ a*b ∧ ¬ (q:ℤ) ∣ u) ∨
    (e=0 ∧ (q:ℤ)^2 ∣ a-b) ∨
    (e=1 ∧ (q:ℤ)^2 ∣ a+b ∧ (q:ℤ) ∣ u ∧ ¬ (q:ℤ) ∣ a*b) := by
  rcases VariableScalarLift.integer_branches hl away hab he heq hs hf with
    ⟨_,_,bad⟩|⟨d,bad⟩|axis|⟨d,u0,good⟩
  · exact (not_axis hd hnd bad).elim
  · rcases he with rfl|rfl
    · exact .inr (.inl ⟨rfl,d⟩)
    · exact (not_ramified_equal hl hd hnd away bad).elim
  · exact .inl axis
  · rcases he with rfl|rfl
    · exact (unramified_impossible hd hnd d good (v:=v) (by simpa using hv)).elim
    · exact .inr (.inr ⟨rfl,d,u0,good⟩)

#print axioms not_axis
#print axioms cofactor_mod
#print axioms unramified_impossible
#print axioms not_ramified_equal
#print axioms branches
end
end Proofs.Beal.VariableConductorSlope
