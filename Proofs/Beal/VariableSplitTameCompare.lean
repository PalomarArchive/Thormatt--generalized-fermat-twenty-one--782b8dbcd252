module

public import Proofs.Beal.VariableSplitTameLocal
import Mathlib.Tactic

/-! # Three consequences of a single local power root -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameCompare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTameDouble VariableSplitTameLocal

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

local notation "G" => ClassGroup (Cover q d)
local notation "δ" => D (rotateClass (d:=d) r hr.pow_eq_one)
local notation "χ" => signedCharacter q β hb

variable {K : Type*} [Field K] [CharZero K] {e b : K} [IsDedekindDomain (Cover q e)]
  (i : k →+* K) (fe : i d=e) (f : E →+* K) (sq : f.comp (algebraMap k E)=i)
  (h : b^2=e) (ne : b≠0) (sign : f β=b)

local notation "loc" => classMap q i fe
local notation "φ" => powerMap q f
local notation "rl" => IsPrimitiveRoot.map_of_injective hr (RingHom.injective i)
local notation "λ₀" => D (rotateClass (d:=e) (i r) (IsPrimitiveRoot.pow_eq_one rl))
local notation "τ" => VariableSplitSigned.signedCharacter q h ne
local notation "T" => generator q b h

def Twice (Q : G) : Prop :=
  ∃ Y : ClassGroup (Cover q e), loc Q=λ₀ (λ₀ Y)

include sq sign fe h ne
variable (nz : VariableSplitSigned.signedCharacter q h ne (generator q b h) ≠ 1)
  (A : ClassGroup (Cover q e)) (root : classMap q i fe X = A^(q^m:ℕ))
include nz root

theorem inside (s : K →+* K) (sb : s b=b) (ext : ∀ x, f (σ x) = s (f x))
    (n : ℕ) (Q : G) (lt : n < (q-1)*m) (eq : δ^[n] Q=X) :
    φ (powerMap q σ (χ Q)) = φ (χ Q) := by
  have comm (c : PowerClasses q E) : φ (powerMap q σ c) = powerMap q s (φ c) := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (powers q E) c
    exact congrArg (QuotientGroup.mk' (powers q K))
      (show Units.map f.toMonoidHom (Units.map σ.toMonoidHom u) =
        Units.map s.toMonoidHom (Units.map f.toMonoidHom u) from Units.ext (ext u))
  rw [comm,←VariableSplitLocalization.signed_character_map q i fe f sq β hb h ne sign]
  apply fixed_local (i r) rl h ne s sb nz _ A lt
  rw [←transport (i r) rl i fe hr rfl,eq,root]

theorem double (n : ℕ) (Q : G) (gap : n+2 ≤ (q-1)*m) (eq : δ^[n] Q=X)
    (zero : φ (χ Q)=1) : Twice r hr i fe Q := by
  apply twice (i r) rl h ne nz _ A gap
  · rw [←transport (i r) rl i fe hr rfl,eq,root]
  · rw [VariableSplitLocalization.signed_character_map q i fe f sq β hb h ne sign,zero]

theorem terminal (out : ∀ j : ℤ, τ A ≠ (τ T)^j)
    (Q : G) (eq : δ^[(q-1)*m] Q=X) (triv : χ Q=1) : False := by
  obtain ⟨j,ej⟩ := endpoint (i r) rl h ne nz (loc Q) A (m:=m)
    (by rw [←transport (i r) rl i fe hr rfl,eq,root])
    (by rw [VariableSplitLocalization.signed_character_map q i fe f sq β hb h ne sign,triv,map_one])
  exact out j ej

#print axioms inside
#print axioms double
#print axioms terminal

end
end Proofs.Beal.VariableSplitTameCompare
