module

public import Proofs.Beal.VariableConductorOrbit
import Mathlib.Tactic

/-! # Induction by the absolute norm of the prime ideal

Factor a known ideal of norm n m and remove one prime over the residue
characteristic at n. Its norm is n by Galois transitivity. Deal with
the cofactor by induction and cancel in the class group.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorRelation
open NumberField Ideal VariableConductorMinkowski
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
variable {F : Type*} [Field F] [NumberField F]
variable {P I A B : Ideal (𝓞 F)} {p n m : ℕ}

def Smaller (F : Type*) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ Q : Ideal (𝓞 F), Q.IsMaximal → Q.absNorm < n → Good Q

def Step (F : Type*) [Field F] [NumberField F] (n : ℕ) : Prop :=
  1 < n → Smaller F n → ∀ P : Ideal (𝓞 F), P.IsMaximal → n ∣ P.absNorm → Good P

def Witness (F : Type*) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∃ A : Ideal (𝓞 F), A.absNorm=n ∧ Good A

theorem principal {x : 𝓞 F} (hn : (Algebra.norm ℤ x).natAbs=n) :
    Witness F n := by
  refine ⟨span {x},?_,?_⟩
  · rwa [absNorm_span_singleton]
  · rw [Good,span_singleton_pow]
    exact ⟨_,rfl⟩

theorem cancel (h : A*B ≠ 0) (both : Good (A*B)) (right : Good B) : Good A := by
  let U : (Ideal (𝓞 F))⁰ := ⟨A,mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul h)⟩
  let V : (Ideal (𝓞 F))⁰ := ⟨B,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul h)⟩
  have hh := (good_iff (U*V)).mp both
  rw [map_mul,mul_pow,(good_iff V).mp right,mul_one] at hh
  exact (good_iff U).mpr hh

variable [IsGalois ℚ F]

theorem transfer (hp : p.Prime) (hP : P.IsMaximal) (hd : p ∣ P.absNorm)
    (nz : I ≠ 0) (gi : Good I) (hi : p ∣ I.absNorm)
    (rest : ∀ B : Ideal (𝓞 F), P.absNorm*B.absNorm=I.absNorm → Good B) :
    Good P := by
  obtain ⟨A,B,h,eq,action⟩ := VariableConductorOrbit.factor hp hP hd hi
  subst I
  apply action
  exact cancel nz gi (rest B (by rw [map_mul,eq]))

theorem small (hp : p.Prime) (hP : P.IsMaximal) (hd : p ∣ P.absNorm)
    (row : Witness F n) (hi : p ∣ n) (pos : 0 < n) (bound : n ≤ P.absNorm) : Good P := by
  obtain ⟨I,hn,hg⟩ := row
  have ne : I ≠ 0 := fun e => pos.ne' (by rw [←hn,e,map_zero])
  refine transfer hp hP hd ne hg (hn.symm ▸ hi) ?_
  intro B hb
  rw [hn] at hb
  have bp : 0 < B.absNorm := Nat.pos_of_ne_zero fun z => pos.ne' (by rw [←hb,z,mul_zero])
  have one : B.absNorm = 1 := by
    apply Nat.le_antisymm _ bp
    apply Nat.le_of_mul_le_mul_left _ (pos.trans_le bound)
    change P.absNorm * B.absNorm ≤ P.absNorm*1
    rwa [hb,mul_one]
  rw [Ideal.absNorm_eq_one_iff.mp one]
  rw [Good,←Ideal.one_eq_top,one_pow]
  exact (isPrincipalSubmonoid _).one_mem

theorem seed (pos : 0 < n) (row : Witness F n) : Step F n := by
  intro lt _ P hP hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd lt.ne'
  have ne := hP.ne_bot_of_isIntegral_int P
  exact small hp hP (hd.trans hn) row hd pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ne)) hn)

theorem step (pos : 0 < m) (row : Witness F (n*m))
    (smooth : Smaller F n → ∀ Q : Ideal (𝓞 F), Q.IsMaximal → Q.absNorm ∣ m → Good Q) :
    Step F n := by
  intro lt prev P hP hn
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd lt.ne'
  have np : 0 < n := by omega
  obtain ⟨I,hi,good⟩ := row
  have ne : I ≠ 0 := fun e => (Nat.mul_pos np pos).ne' (by rw [←hi,e,map_zero])
  refine transfer hp hP (dvd.trans hn) ne good (by rw [hi]; exact dvd_mul_of_dvd_left dvd _) ?_
  intro B hb
  have hnz := (Nat.mul_pos np pos).ne'
  have nz : B ≠ 0 := fun z => hnz (by rw [←hi,←hb,z,map_zero,mul_zero])
  obtain ⟨r,hr⟩ := hn
  rw [hi,hr,mul_assoc] at hb
  have e := Nat.eq_of_mul_eq_mul_left np hb
  apply good_of_factors nz
  intro Q hQ h
  exact smooth prev Q hQ ((absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)).trans
    (e ▸ dvd_mul_left _ _))

theorem short (pos : 0 < m) (small : m<n) (row : Witness F (n*m)) : Step F n := by
  apply step pos row
  exact fun prev Q hQ hd => prev Q hQ ((Nat.le_of_dvd pos hd).trans_lt small)

#print axioms principal
#print axioms transfer
#print axioms small
#print axioms step
#print axioms short
end
end Proofs.Beal.VariableConductorRelation
