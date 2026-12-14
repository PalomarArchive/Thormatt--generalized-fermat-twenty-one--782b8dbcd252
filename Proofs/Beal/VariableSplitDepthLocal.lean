module

public import Proofs.Beal.VariableSplitDefectLocal
public import Proofs.Beal.VariableSplitLambdaCover
public import Proofs.Beal.VariableSplitThirdDichotomy
import Mathlib.Tactic

/-! # Deep local roots and two further divisions at a good shift

Convert the prescribed 29-power to a power of the endomorphism D.
At a good branch the only correction is in ker D, where the signed
character is faithful. A divisible first class therefore has no
correction at all.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthLocal
open VariableCover VariableLocalization VariableSplitTorsion VariableSplitStable
  VariableSplitThirdChain VariableSplitDefectLocal
noncomputable section
set_option maxHeartbeats 510000
set_option maxRecDepth 6800
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

private theorem parts {G : Type*} [CommGroup G] (phi : G →* G) (P X : G) {j n : ℕ}
    (hn : j ≤ n) (h : phi^[j] P = phi^[n] X) : phi^[j] (P / phi^[n-j] X)=1 := by
  have e (m : ℕ) (x y : G) : phi^[m] (x/y) = phi^[m] x/phi^[m] y := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_div]
  rw [e,h,←Function.iterate_add_apply,Nat.add_sub_cancel' hn,div_self']

variable {K : Type*} [Field K] [CharZero K] {d b : K} [IsDedekindDomain (Cover 29 d)]
    (r : K) (hr : IsPrimitiveRoot r 29) (hb : b^2=d) (ne : b≠0)

local notation "G" => ClassGroup (Cover 29 d)
local notation "χ" => VariableSplitSigned.signedCharacter 29 hb ne
local notation "ρ" => rotateClass (d:=d) r (IsPrimitiveRoot.pow_eq_one hr)
local notation "λ₀" => D ρ
local notation "T" => generator 29 b hb

theorem correction (P A : G) {j m : ℕ} (gap : j ≤ 28*m) (root : λ₀^[j] P=A^(29^m:ℕ)) :
    ∃ X : G, λ₀^[j] (P / λ₀^[28*m-j] X) = 1 ∧ χ X=χ A^((-1:ℤ)^m) := by
  obtain ⟨X,h,e⟩ := VariableSplitLambdaCover.signed d r hr hb ne m A
  exact ⟨X,parts λ₀ P X gap (root.trans h.symm),e⟩

theorem killed (X : G) {i : ℕ} (hi : 0 < i) : χ (λ₀^[i] X)=1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply',D_apply,map_div,invariant r hr hb ne,div_self']

theorem twice (nz : χ T ≠ 1) (P A : G) {j m : ℕ} (gap : j+2 ≤ 28*m)
    (root : λ₀^[j] P=A^(29^m:ℕ)) (triv : χ P=1) :
    ∃ Y : G, P=λ₀ (λ₀ Y) := by
  obtain ⟨X,h,_⟩ := correction r hr hb ne P A (by omega : j ≤ 28*m) root
  have zero := faithful r hr hb ne nz _ (VariableSplitThirdDichotomy.fixed r hr hb ne nz j _ h)
    (by rw [map_div,triv,killed r hr hb ne _ (by omega),div_one])
  refine ⟨λ₀^[28*m-j-2] X,?_⟩
  rw [div_eq_one.mp zero,show 28*m-j = (28*m-j-2)+1+1 by omega,
    Function.iterate_succ_apply',Function.iterate_succ_apply']
  congr 1

section Transfer
variable {L : Type*} [Field L] {c : L} [IsDedekindDomain (Cover 29 c)]
  (f : L →+* K) (e : f c=d) {z : L} (hz : IsPrimitiveRoot z 29)

omit [CharZero K] in
theorem transport (fr : f z=r) (P : ClassGroup (Cover 29 c)) (j : ℕ) :
    classMap 29 f e ((D (rotateClass z hz.pow_eq_one))^[j] P) =
      λ₀^[j] (classMap 29 f e P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',D_apply,D_apply,map_div,
      rotate_commutes 29 f e z hz.pow_eq_one r hr.pow_eq_one fr,ih]

include hr in
theorem double (fr : f z=r) (nz : χ T ≠ 1) (P Q : ClassGroup (Cover 29 c))
    (pre : Q / rotateClass z hz.pow_eq_one Q=P) (A : G) {j m : ℕ} (gap : j+2 ≤ 28*m)
    (root : classMap 29 f e ((D (rotateClass z hz.pow_eq_one))^[j] P)=A^(29^m:ℕ)) :
    DoubleAt f e z hz P := by
  rw [transport r hr f e hz fr] at root
  have triv : χ (classMap 29 f e P)=1 := by
    rw [←pre,map_div,rotate_commutes 29 f e z hz.pow_eq_one r hr.pow_eq_one fr,
      map_div,invariant r hr hb ne,div_self']
  subst r
  exact twice _ hr hb ne nz _ A gap root triv

end Transfer
#print axioms correction
#print axioms twice
#print axioms double
end
end Proofs.Beal.VariableSplitDepthLocal
