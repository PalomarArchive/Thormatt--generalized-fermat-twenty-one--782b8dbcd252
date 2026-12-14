module

public import Proofs.Beal.VariableSplitTameLine
public import Proofs.Beal.VariableSplitPreimageDefect
import Mathlib.Tactic

/-! # A branch difference equation with prescribed local lines -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameDefect
open VariableCover VariableLocalization VariableSplitTameLine VariableSplitPreimageDefect
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

/-- Arithmetic obstruction over the extension. The character of a preimage must
solve a difference equation with nonzero exponent, obey the auxiliary condition
`Good`, and lie on the branch line under each chosen embedding. -/
def Solution (q : ℕ) {L : Type*} [Field L] {ι : Type*} {M : ι → Type*}
    [∀ a, Field (M a)] (τ : L →+* L) (η : PowerClasses q L)
    (f : ∀ a, L →+* M a) (Good : PowerClasses q L → Prop) : Prop :=
  ∃ x : PowerClasses q L, ∃ n : ℤ, ¬ (q:ℤ) ∣ n ∧
    powerMap q τ x / x = η^n ∧ Good x ∧ ∀ a, OnLine q (f a) x η

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E L : Type*} [Field k] [Field E] [Field L] [CharZero L]
  [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
  {d : k} {β : E} [Fact (Irreducible (branchPoly d))]
  [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q (algebraMap k L d))]
  (hβ : β^2=algebraMap k E d) (ne : β≠0) (r : k) (hr : IsPrimitiveRoot r q)
  (v : Lˣ) (hv : (v:L)=((2*algebraMap E L β)⁻¹)^2)
  (P : ClassGroup (Cover q d))

local notation "j" => algebraMap k L
local notation "l" => algebraMap E L
local notation "η" => QuotientGroup.mk' (powers q L) v

variable (τ : L →+* L) (fix : ∀ x : E, τ (algebraMap E L x)=algebraMap E L x)

local notation "nb" => Iff.mpr (_root_.map_ne_zero l) ne
local notation "χL" => VariableSplitSigned.signedCharacter q (square hβ L) nb
local notation "hrL" => IsPrimitiveRoot.map_of_injective hr (RingHom.injective j)
local notation "td" => DFunLike.congr_fun (fix_comp τ fix k) d

/-- The input needed to transfer any additional arithmetic conditions, such
as support and sign, from a preimage with its actual class-group defect. -/
def Transfers (Good : PowerClasses q L → Prop) : Prop :=
  ∀ Q : ClassGroup (Cover q (j d)),
    Q/rotateClass (j r) (IsPrimitiveRoot.pow_eq_one hrL) Q = classMap q j (d:=d) rfl P →
    ∀ n : ℤ, ¬ (q:ℤ) ∣ n →
    classMap q τ td Q / Q = (VariableSplitStable.generator q (l β) (square hβ L))^n →
    powerMap q τ (χL Q) / χL Q = η^n → Good (χL Q)

variable {ι : Type*} {M : ι → Type*} [∀ a, Field (M a)] [∀ a, CharZero (M a)]
  (f : ∀ a, L →+* M a) (i : ∀ a, k →+* M a) (sq : ∀ a, (f a).comp (algebraMap k L)=i a)
  {e : ∀ a, M a} [∀ a, IsDedekindDomain (Cover q (e a))]
  (fe : ∀ a, i a d=e a) (nz : signedCharacter q β hβ P≠1)
  (dies : powerMap q (algebraMap E L) (signedCharacter q β hβ P)=1)
  (twice : ∀ a, VariableSplitTameCompare.Twice r hr (i a) (fe a) P)

include hv sq nz dies twice in
theorem solution (desc : ∀ z : L, τ z=z → ∃ y : E, l y=z)
    {Good : PowerClasses q L → Prop}
    (good : Transfers hβ ne r hr v P τ fix Good) : Solution q τ η f Good := by
  have tr : τ (j r)=j r := DFunLike.congr_fun (fix_comp τ fix k) r
  obtain ⟨Q,pre,n,hn,defQ,rel⟩ :=
    defect hβ τ fix ne (j r) hrL tr desc v hv P nz dies
  refine ⟨χL Q,n,hn,rel,good Q pre n hn defQ rel,?_⟩
  exact fun a => line j rfl (f a) (i a) (sq a) (fe a)
    (square hβ L) nb r hr v hv Q P pre (twice a)

#print axioms solution

end
end Proofs.Beal.VariableSplitTameDefect
