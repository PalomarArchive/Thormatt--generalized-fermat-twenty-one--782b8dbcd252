module

public import Proofs.Beal.VariableSplitWeightCriterion
public import Proofs.Beal.VariableSplitTameCompare
public import Proofs.Beal.VariableSplitTameWeight
import Mathlib.Tactic

/-! # A uniform second obstruction on a nonsplit cyclic cover -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameDescent
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTameCompare

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [CharZero E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

local notation "G" => ClassGroup (Cover q d)
local notation "δ" => D (rotateClass (d:=d) r hr.pow_eq_one)
local notation "χ" => signedCharacter q β hb

variable (cop : (Module.finrank k E).Coprime q) (g : ℕ) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : k →+* k) (sd : s d=d) (sr : s r=r^g)
    (ext : σ.comp (algebraMap k E)=(algebraMap k E).comp s) (sb : σ β=β)
    (fixed : classMap q s sd X = X)
    (missing : ∀ Q : ClassGroup (Cover q d), powerMap q σ (signedCharacter q β hb Q) = signedCharacter q β hb Q → signedCharacter q β hb Q=1)
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)] [∀ v, CharZero (K v)]
    (e b : ∀ v, K v) [∀ v, IsDedekindDomain (Cover q (e v))]
    (i : ∀ v, k →+* K v) (fe : ∀ v, i v d=e v) (f : ∀ v, E →+* K v)
    (sq : ∀ v, (f v).comp (algebraMap k E)=i v)
    (h : ∀ v, b v ^ 2=e v) (ne : ∀ v, b v≠0) (sign : ∀ v, f v β=b v)
    (u : ∀ v, K v →+* K v) (ub : ∀ v, u v (b v)=b v) (uf : ∀ v x, f v (σ x)=u v (f v x))

local notation "φ" => powerMap q σ
local notation "π" => fun v => powerMap q (f v)

variable (A : ∀ v, ClassGroup (Cover q (e v)))
    (root : ∀ v, classMap q (i v) (fe v) X=A v^(q^m:ℕ))
    (nz : ∀ v, VariableSplitSigned.signedCharacter q (h v) (ne v) (generator q (b v) (h v))≠1)
    (test : ∃ v, ∀ a : ℤ, VariableSplitSigned.signedCharacter q (h v) (ne v) (A v) ≠
      (VariableSplitSigned.signedCharacter q (h v) (ne v) (generator q (b v) (h v)))^a)
    (S : Finset ℕ) (tests : VariableSplitWeights.Tests q S)
    (basis : ℕ → PowerClasses q E)
    (eig : ∀ w ∈ S, powerMap q σ (basis w) = basis w ^ (g^w:ℕ))
    (kernel : ∀ Q : ClassGroup (Cover q d), (∀ v, powerMap q (f v) (signedCharacter q β hb Q)=1) →
      ∃ a : ℕ → ℕ, signedCharacter q β hb Q=∏ w ∈ S, basis w ^ a w)
    (block : ∀ w ∈ S, ∀ Q : ClassGroup (Cover q d), ∀ a : ℕ, signedCharacter q β hb Q = basis w ^ a → signedCharacter q β hb Q ≠ 1 →
      (∀ v, Twice r hr (i v) (fe v) Q) → False)

include cop gen sr ext sb fixed missing sq sign ub uf root nz test tests eig kernel block in
theorem excluded : False := by
  have weight (n : ℕ) (Q : G) (eq : δ^[n] Q=X) : φ (χ Q) ^ (g^n:ℕ) = χ Q :=
    VariableSplitTameWeight.weight r hr β hb g s sd sr σ ext sb n Q (by rw [eq,fixed])
  have localFixed (n : ℕ) (Q : G) (lt : n < (q-1)*m) (eq : δ^[n] Q=X) (v : I) :
      (π) v (φ (χ Q)) = (π) v (χ Q) :=
    inside r hr β hb σ X m (i v) (fe v) (f v) (sq v) (h v) (ne v) (sign v) (nz v)
      (A v) (root v) (u v) (ub v) (uf v) n Q lt eq
  refine VariableSplitWeightCriterion.excluded (q:=q) (g:=g) (P:=G) (C:=PowerClasses q E)
    (I:=I) (L:=fun v => PowerClasses q (K v)) {
    D := δ, X := X, «χ» := χ, σ := φ, loc := π, S := S, A := {0}, r := m
    line := fun w c => ∃ a : ℕ, c = basis w ^ a
    gen := gen, tests := tests, tor := VariableKernel.classes_exponent
    divide := VariableKernel.divide r hr β hb cop
    weight := weight
    missing := ?_, allowed := ?_, kernel := ?_, second := ?_, endpoint := ?_ }
  · intro Q w hw eq
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self 0),Finset.mem_singleton] at hw
    rw [hw,pow_zero,pow_one] at eq
    exact missing Q eq
  · intro n Q lt eq v _
    exact ⟨0,by simp,by rw [pow_zero,pow_one];exact localFixed n Q lt eq v⟩
  · intro Q z
    obtain ⟨a,ha⟩ := kernel Q z
    refine ⟨fun w => basis w ^ a w,ha,fun w hw => ⟨⟨a w,rfl⟩,?_⟩⟩
    rw [map_pow,eig w hw,pow_right_comm]
  · rintro w hw n Q _ gap eq ⟨a,ha⟩ nQ
    apply block w hw Q a ha nQ
    intro v
    apply double r hr β hb X m (i v) (fe v) (f v) (sq v) (h v) (ne v) (sign v) (nz v)
      (A v) (root v) n Q gap eq
    by_contra bad
    have act := weight n Q eq
    have z := congrArg ((π) v) act
    rw [map_pow,localFixed n Q (by omega) eq v] at z
    have mod := VariableSplitMulti.eigen_eq (VariableKernel.classes_exponent _) bad
      (z.trans (pow_one _).symm)
    rw [pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).mp mod)
      (VariableKernel.classes_exponent _),pow_one] at act
    exact nQ (missing Q act)
  · obtain ⟨v,hv⟩ := test
    exact terminal r hr β hb X m (i v) (fe v) (f v) (sq v) (h v) (ne v) (sign v)
      (nz v) (A v) (root v) hv

#print axioms excluded

end
end Proofs.Beal.VariableSplitTameDescent
