module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Finite coverage of prime powers in the conductor-253 sieve

The admissible residue classes are computed modulo 253. In each one
either a known key divides the candidate norm, or a trial divisor d
rules out a prime power by n ∤ d^16. Completeness of the list of trial
divisors is unnecessary. Every surviving candidate must have a key.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorCoverage

def admitted (e : Bool) (r : ℕ) : Bool :=
  ((r%11==1) || (r%11==10)) && (r%23 != 0) &&
    (List.range 23).any fun t => t^2%23 == ((if e && r%11==10 then 22 else 1)*r)%23

def trial : List ℕ :=
  [3,5,7,13,17,19,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,
   107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]

/-- A direct membership test handles the common case k=n. -/
def mask : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| mask ks

theorem mem_mask (n : ℕ) (keys : List ℕ) : (mask keys).testBit n = true ↔ n ∈ keys := by
  induction keys with
  | nil => simp [mask]
  | cons k ks ih =>
    rw [mask,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=k)]

def check (keys : List ℕ) (n : ℕ) : Bool :=
  (n == 1 || n%2 == 0 || 46000 < n) || (mask keys).testBit n ||
  trial.any (fun d => 1 < d && n%d == 0 && d^16%n != 0) ||
  keys.any (fun k => 1 < k && n%k == 0)

def verify (e : Bool) (keys : List ℕ) : Bool :=
  (List.range 253).all fun r =>
    !admitted e r || (List.range 182).all fun i => check keys (r + 253*i)

private theorem residue {n : ℕ} {e : Bool} (h23 : ¬23 ∣ n)
    (res : (n%11=1 ∨ n%11=10) ∧
      ∃ t : ℕ, t^2%23=((if e && n%11==10 then 22 else 1)*n)%23) :
    admitted e (n%253) := by
  obtain ⟨h,t,ht⟩ := res
  have h₁ := Nat.mod_mod_of_dvd n (by decide : 11 ∣ 253)
  have h₂ := Nat.mod_mod_of_dvd n (by decide : 23 ∣ 253)
  simp only [admitted,h₁,h₂,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    List.any_eq_true]
  refine ⟨⟨h,mt Nat.dvd_of_mod_eq_zero h23⟩,t%23,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  rw [←Nat.pow_mod,ht]
  exact (Nat.ModEq.mul_left _ (show n%253 ≡ n [MOD 23] from h₂)).symm

private theorem composite {n p f d : ℕ} (hp : p.Prime) (eq : n=p^f) (bound : n ≤ 46000)
    (lt : 1 < d) (hd : d ∣ n) : n ∣ d^16 := by
  have hf : f ≤ 16 := by
    by_contra! h
    have hle : (2:ℕ)^16 ≤ p^f :=
      (Nat.pow_le_pow_left hp.two_le _).trans (Nat.pow_le_pow_right hp.pos h.le)
    omega
  obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd lt.ne'
  have sp : s = p := (Nat.prime_dvd_prime_iff_eq hs hp).mp
    (hs.dvd_of_dvd_pow (show s ∣ p^f from eq ▸ hsd.trans hd))
  rw [eq]
  exact (pow_dvd_pow p hf).trans (pow_dvd_pow_of_dvd (sp ▸ hsd) 16)

theorem covers {e : Bool} {keys : List ℕ} (verified : verify e keys)
    {n p f : ℕ} (hp : p.Prime) (hf : 0<f) (eq : n=p^f) (bound : n ≤ 46000)
    (h2 : ¬2 ∣ n) (h23 : ¬23 ∣ n)
    (res : (n%11=1 ∨ n%11=10) ∧
      ∃ t : ℕ, t^2%23=((if e && n%11==10 then 22 else 1)*n)%23) :
    ∃ k ∈ keys, 1<k ∧ k ∣ n := by
  have h := List.all_eq_true.mp verified (n%253) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [residue h23 res,Bool.not_true,Bool.false_or] at h
  have test := List.all_eq_true.mp h (n/253) (List.mem_range.mpr (by omega))
  rw [Nat.mod_add_div] at test
  have hn : n ≠ 1 := by rw [eq]; exact (one_lt_pow₀ hp.one_lt hf.ne').ne'
  have ho : n%2 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h2
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    hn,ho,not_lt.mpr bound,false_or,or_false,List.any_eq_true] at test
  rcases test with (hit | ⟨d,_,⟨lt,dv⟩,bad⟩) | ⟨k,mem,lt,dv⟩
  · exact ⟨n,(mem_mask _ _).mp hit,by rw [eq]; exact one_lt_pow₀ hp.one_lt hf.ne',dvd_refl n⟩
  · exact (bad (Nat.mod_eq_zero_of_dvd (composite hp eq bound lt (Nat.dvd_of_mod_eq_zero dv)))).elim
  · exact ⟨k,mem,lt,Nat.dvd_of_mod_eq_zero dv⟩

#print axioms covers
end Proofs.Beal.VariableConductorCoverage
