module

public import Proofs.Beal.VariableConductorFrobenius
public import Proofs.Beal.VariableConductorDiscriminant
public import Proofs.Beal.VariableConductorShort
public import Proofs.Beal.VariableConductorRealRows
public import Proofs.Beal.VariableConductorImaginaryRows
public import Proofs.Beal.VariableConductorPrimeTest
public import Proofs.Beal.VariableConductorTwo
import Mathlib.Tactic

/-! # Conductor 253 class tests by norm induction

A table key k can serve every prime of norm divisible by k.
The induction number is the norm of the prime being proved, so proper
key divisors and repeated residual degrees require no separate argument.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorBound253
open NumberField VariableConductorMinkowski VariableConductorQuadratic
open VariableConductorPrimeTest VariableConductorRelation VariableConductorTwo
open VariableAwayFields VariableConductorKlein VariableConductorSubfields
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {F : Type*} [Field F] [NumberField F]

def Covers (e : Bool) (keys : List ℕ) : Prop :=
  ∀ {n p f : ℕ}, p.Prime → 0 < f → n=p^f → n ≤ 46000 →
    ¬2 ∣ n → ¬11 ∣ n → ¬23 ∣ n →
    (n%11=1 ∨ n%11=10) ∧
      (∃ t : ℕ, t^2%23=((if e && n%11==10 then 22 else 1)*n)%23) →
    ∃ k ∈ keys, 1<k ∧ k ∣ n

private theorem prime_power {n p r d f : ℕ} (hp : p.Prime) (eq : n=p^f)
    (hr : r.Prime) (hd : r ∣ n) (le : r^d ≤ n) : r^d ∣ n := by
  subst n
  have h := (Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hd)
  rcases h with h|h
  · exact False.elim (hr.ne_one h)
  subst r
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)

def Estimate (F : Type*) [Field F] [NumberField F] : Prop :=
  Nat.Coprime 11 (classNumber F) ∧ ∀ x : ClassGroup (𝓞 F), x^6=1

private theorem class_test {keys : List ℕ} {e : Bool} (m : Model F e)
    (hb : bound F ≤ (46000:ℕ)) (steps : ∀ k ∈ keys, Step F k)
    (h₂ : (if e then 1024 else 32) ∈ keys) (h₁₁ : (if e then 11 else 121) ∈ keys)
    (h₂₃ : 23 ∈ keys) (cover : Covers e keys)
    (necessary : ∀ P : Ideal (𝓞 F), P.IsMaximal → ¬11 ∣ P.absNorm → ¬23 ∣ P.absNorm →
      (P.absNorm%11=1 ∨ P.absNorm%11=10) ∧
        ∃ t : ℕ, t^2%23=((if e && P.absNorm%11==10 then 22 else 1)*P.absNorm)%23) :
    Estimate F := by
  have key (P : Ideal (𝓞 F)) (hP : P.IsMaximal) (le : P.absNorm ≤ 46000) :
      ∃ k ∈ keys, 1<k ∧ k ∣ P.absNorm := by
    obtain ⟨p,f,hf,_,hp,eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    by_cases d₂ : 2 ∣ P.absNorm
    · have low := two_bound m hP d₂
      refine ⟨_,h₂,by cases e <;> decide,?_⟩
      cases e
      · exact prime_power hp eq (by decide : Nat.Prime 2) d₂ (d:=5) low
      · exact prime_power hp eq (by decide : Nat.Prime 2) d₂ (d:=10) low
    by_cases d₁₁ : 11 ∣ P.absNorm
    · refine ⟨_,h₁₁,by cases e <;> decide,?_⟩
      cases e
      · exact prime_power hp eq (by decide : Nat.Prime 11) d₁₁ (d:=2) (eleven_bound m hP d₁₁)
      · exact d₁₁
    by_cases d₂₃ : 23 ∣ P.absNorm
    · exact ⟨23,h₂₃,by decide,d₂₃⟩
    exact cover hp hf eq le d₂ d₁₁ d₂₃ (necessary P hP d₁₁ d₂₃)
  suffices good : ∀ P : Ideal (𝓞 F), P.IsMaximal → P.absNorm ≤ 46000 → Good P from
    ⟨class_number hb good, class_power hb good⟩
  intro P hP le
  induction hn : P.absNorm using Nat.strong_induction_on generalizing P with
  | ind n prev =>
    obtain ⟨k,hk,gt,hd⟩ := key P hP le
    apply steps k hk gt _ P hP hd
    intro Q hQ lt
    have lt' := lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt
      Ideal.absNorm_eq_zero_iff.mp (hP.ne_bot_of_isIntegral_int P))) hd)
    exact prev Q.absNorm (lt'.trans_eq hn) Q hQ (lt'.le.trans le) rfl

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {23*11} ℚ E]
    (h : Range 23 11) (odd : Odd 11)

theorem estimates (cr : Covers true VariableConductorRealRows.keys)
    (ci : Covers false (VariableConductorImaginaryRows.keys ++ [23,32,131,197,307,353,463])) :
    Estimate (realField E h odd) ∧ Estimate (imaginaryField E h odd) := by
  constructor
  · let m := real_model E h odd
    let _ := real E h odd
    apply class_test m (real_bound m.degree m.discr_dvd) (VariableConductorRealRows.good m)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) cr
    intro P hP
    exact VariableConductorFrobenius.necessary E h odd true P _ rfl
  · let m := imaginary_model E h odd
    refine class_test m (imaginary_bound m.degree m.discr_dvd) ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ci ?_
    · intro k hk
      rcases List.mem_append.mp hk with hk|hk
      · exact VariableConductorImaginaryRows.good m k hk
      · exact VariableConductorShort.good m k hk
    · intro P hP
      exact VariableConductorFrobenius.necessary E h odd false P _ rfl

#print axioms estimates
end
end Proofs.Beal.VariableConductorBound253
