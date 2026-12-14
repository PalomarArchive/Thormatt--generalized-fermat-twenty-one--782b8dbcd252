module

public import Proofs.Beal.VariableSplitLambdaCover
public import Proofs.Beal.VariableSplitTorsion
public import Proofs.Beal.VariableSplitLocalization
import Mathlib.Tactic

/-! # Recovering the entire remaining division depth at a good shift -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameDouble
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableSplitTorsion VariableSplitStable
  VariableSplitThirdChain
variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]

private theorem parts {G : Type*} [CommGroup G] (phi : G →* G) (P X : G) {j n : ℕ}
    (hn : j ≤ n) (h : phi^[j] P = phi^[n] X) : phi^[j] (P / phi^[n-j] X)=1 := by
  have e (m : ℕ) (x y : G) : phi^[m] (x/y) = phi^[m] x/phi^[m] y := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_div]
  rw [e,h,←Function.iterate_add_apply,Nat.add_sub_cancel' hn,div_self']

variable {K : Type*} [Field K] [CharZero K] {d b : K} [IsDedekindDomain (Cover q d)]
    (r : K) (hr : IsPrimitiveRoot r q) (hb : b^2=d) (ne : b≠0)

local notation "G" => ClassGroup (Cover q d)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "ρ" => rotateClass (d:=d) r (IsPrimitiveRoot.pow_eq_one hr)
local notation "λ₀" => D ρ
local notation "T" => generator q b hb

theorem correction (P A : G) {j m : ℕ} (gap : j ≤ (q-1)*m) (root : λ₀^[j] P=A^(q^m:ℕ)) :
    ∃ X : G, λ₀^[j] (P / λ₀^[(q-1)*m-j] X) = 1 ∧ χ X=χ A^((-1:ℤ)^m) := by
  obtain ⟨X,h,e⟩ := VariableSplitLambdaCover.signed d r hr hb ne m A
  exact ⟨X,parts λ₀ P X gap (root.trans h.symm),e⟩

theorem killed (X : G) {i : ℕ} (hi : 0 < i) : χ (λ₀^[i] X)=1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply',D_apply,map_div,invariant r hr hb ne,div_self']

theorem fixed (nz : χ T ≠ 1) (n : ℕ) (x : G) (hx : (λ₀)^[n] x = 1) : ρ x = x := by
  induction n generalizing x with
  | zero =>
    change x = 1 at hx
    rw [hx,map_one]
  | succ n ih =>
    have h : λ₀ x = 1 := faithful r hr hb ne nz _ (ih _ hx)
      (by rw [D_apply,map_div,invariant r hr hb ne,div_self'])
    exact (div_eq_one.mp h).symm

theorem full_gap (nz : χ T ≠ 1) (P A : G) {j m : ℕ} (gap : j < (q-1)*m)
    (root : λ₀^[j] P=A^(q^m:ℕ)) (triv : χ P=1) :
    ∃ Y : G, P=λ₀^[(q-1)*m-j] Y ∧ χ Y=χ A^((-1:ℤ)^m) := by
  obtain ⟨X,h,e⟩ := correction r hr hb ne P A gap.le root
  have zero := faithful r hr hb ne nz _ (fixed r hr hb ne nz j _ h)
    (by rw [map_div,triv,killed r hr hb ne _ (by omega),div_one])
  exact ⟨X,div_eq_one.mp zero,e⟩

theorem twice (nz : χ T ≠ 1) (P A : G) {j m : ℕ} (gap : j+2 ≤ (q-1)*m)
    (root : λ₀^[j] P=A^(q^m:ℕ)) (triv : χ P=1) :
    ∃ Y : G, P=λ₀ (λ₀ Y) := by
  obtain ⟨X,e,_⟩ := full_gap r hr hb ne nz P A (by omega : j < (q-1)*m) root triv
  refine ⟨λ₀^[(q-1)*m-j-2] X,?_⟩
  conv_lhs => rw [e,show (q-1)*m-j = ((q-1)*m-j-2)+1+1 by omega,
    Function.iterate_succ_apply',Function.iterate_succ_apply']

section Transfer
variable {L : Type*} [Field L] {c : L} [IsDedekindDomain (Cover q c)]
  (f : L →+* K) (e : f c=d) {z : L} (hz : IsPrimitiveRoot z q)

omit [CharZero K] [Fact (Odd q)] in
theorem transport (fr : f z=r) (P : ClassGroup (Cover q c)) (j : ℕ) :
    classMap q f e ((D (rotateClass z hz.pow_eq_one))^[j] P) =
      λ₀^[j] (classMap q f e P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',D_apply,D_apply,map_div,
      rotate_commutes q f e z hz.pow_eq_one r hr.pow_eq_one fr,ih]

end Transfer

#print axioms full_gap
#print axioms twice
#print axioms transport

end
end Proofs.Beal.VariableSplitTameDouble
