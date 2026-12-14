module

public import Proofs.Beal.VariableSplitWeights
import Mathlib.Tactic

/-! # A criterion for descent with several exceptional tame weights -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWeightCriterion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSplitWeights

variable {q g : ℕ} [Fact q.Prime] {C : Type*} [CommGroup C]
    {I : Type*} {L : I → Type*} [∀ i, CommGroup (L i)] {P : Type*}

/-- The data for one branch. The class of a point is denoted by χ.
The map D takes the rotation difference and X is the initial point.
The same weight can have a whole eigenspace, described by `line`.
Only the membership and the action on its elements are used. -/
structure Branch (q g : ℕ) (P C : Type*) [CommGroup C] (L : I → Type*)
    [∀ i, CommGroup (L i)] where
  D : P → P
  X : P
  χ : P → C
  σ : C →* C
  loc : ∀ i, C →* L i
  line : ℕ → C → Prop
  S : Finset ℕ
  A : Finset ℕ
  r : ℕ
  gen : IsPrimitiveRoot (g : ZMod q) (q-1)
  tests : Tests q S
  tor : ∀ x : C, x^q = 1
  divide : ∀ y, χ y = 1 → ∃ z, D z = y
  weight : ∀ n y, D^[n] y = X → σ (χ y) ^ (g^n:ℕ) = χ y
  missing : ∀ y b, b ∈ insert 0 A → σ (χ y) = χ y ^ (g^b:ℕ) → χ y = 1
  allowed : ∀ n y, n < (q-1)*r → D^[n] y = X →
    ∀ i, loc i (χ y) ≠ 1 → ∃ b ∈ A, loc i (σ (χ y)) = loc i (χ y) ^ (g^b:ℕ)
  kernel : ∀ y, (∀ i, loc i (χ y) = 1) → ∃ t : ℕ → C,
    χ y = ∏ m ∈ S, t m ∧ ∀ m ∈ S, line m (t m) ∧ σ (t m) = t m ^ (g^m:ℕ)
  second : ∀ m ∈ S, ∀ n y, (q-1) ∣ m+n → n+2 ≤ (q-1)*r → D^[n] y = X →
    line m (χ y) → χ y ≠ 1 → False
  endpoint : ∀ y, D^[(q-1)*r] y = X → χ y = 1 → False

variable (B : Branch q g P C L)

theorem invisible {n : ℕ} {y : P} (lt : n < (q-1)*B.r) (e : B.D^[n] y=B.X) :
    ∀ i, B.loc i (B.χ y)=1 := by
  intro i
  by_contra nz
  obtain ⟨b,hb,eq⟩ := B.allowed n y lt e i nz
  have act := B.weight n y e
  have loc := congrArg (B.loc i) act
  rw [map_pow,eq,←pow_mul] at loc
  have tor : B.loc i (B.χ y) ^ q = 1 := by rw [←map_pow,B.tor,map_one]
  have mod := VariableSplitMulti.eigen_eq tor nz (loc.trans (pow_one _).symm)
  have wt : B.σ (B.χ y) = B.χ y ^ (g^b:ℕ) := by
    conv_rhs => rw [←act]
    rw [←pow_mul,Nat.mul_comm,pow_eq_pow_of_modEq
      ((ZMod.natCast_eq_natCast_iff ..).mp mod) (B.tor _),pow_one]
  exact nz (by rw [B.missing y b (Finset.mem_insert_of_mem hb) wt,map_one])

theorem interior {n : ℕ} {y : P} (lt : n < (q-1)*B.r) (e : B.D^[n] y=B.X) :
    B.χ y=1 := by
  by_contra nz
  obtain ⟨t,prod,good⟩ := B.kernel y (invisible B lt e)
  obtain ⟨m,hm,eq,dvd,gap⟩ := select B.tests B.gen B.σ t (fun _ _ => B.tor _)
    (fun j hj => (good j hj).2) prod (B.weight n y e) lt nz
  have := (B.tests m hm).1
  exact B.second m hm n y dvd (by omega) e (eq.symm ▸ (good m hm).1) nz

include B in
theorem excluded : False := by
  have reach (n : ℕ) (h : n ≤ (q-1)*B.r) : ∃ y, B.D^[n] y=B.X := by
    induction n with
    | zero => exact ⟨B.X,rfl⟩
    | succ n ih =>
      obtain ⟨y,e⟩ := ih (by omega)
      obtain ⟨z,hz⟩ := B.divide y (interior B h e)
      exact ⟨z,by rw [Function.iterate_succ_apply,hz,e]⟩
  obtain ⟨y,e⟩ := reach _ le_rfl
  apply B.endpoint y e
  apply B.missing y 0 (by simp)
  rw [pow_zero,pow_one]
  have a := B.weight _ _ e
  have mod : g^((q-1)*B.r) ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul,
      B.gen.pow_eq_one,one_pow]
  rwa [pow_eq_pow_of_modEq mod (B.tor _),pow_one] at a

#print axioms invisible
#print axioms interior
#print axioms excluded

end
end Proofs.Beal.VariableSplitWeightCriterion
