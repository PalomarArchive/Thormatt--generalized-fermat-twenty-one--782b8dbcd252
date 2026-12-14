module

public import Proofs.Beal.VariableSplitGoodPrime
public import Proofs.Beal.VariableSplitDefectSign
import Mathlib.Tactic

/-! # Virtuality and sign for a lifted branch character -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameSign
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {L : Type*} [Field L] [NumberField L]

/-- A power class has a representative with orders divisible by q
at all primes where the branch separation has q-divisible order. -/
def Virtual (q : ℕ) (z : L) (x : PowerClasses q L) : Prop :=
  ∃ y : Lˣ, x = QuotientGroup.mk' (powers q L) y ∧
    ∀ p : HeightOneSpectrum (𝓞 L), (∃ γ, p.valuation L z = γ^q) →
      (q:ℤ) ∣ WithZero.log (p.valuation L (y:L))

def Good (q : ℕ) (b : L) (J : L →+* L) (η x : PowerClasses q L) : Prop :=
  Virtual q (2*b) x ∧ ∃ m : ℤ, x * powerMap q J x = η^m

variable {k : Type*} [Field k] {d : k} [IsDedekindDomain (Cover q d)]
    {b e : L} [IsDedekindDomain (Cover q e)]
    (i : k →+* L) (fe : i d=e) (hb : b^2=e) (ne : b ≠ 0)
    (r : k) (hr : IsPrimitiveRoot r q) (J : L →+* L)
    (ji : J.comp i=i) (jb : J b= -b) (v : Lˣ) (hv : (v:L)=((2*b)⁻¹)^2)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "ρ" => rotateClass (d:=e) (i r) (IsPrimitiveRoot.pow_eq_one (IsPrimitiveRoot.map_of_injective hr (RingHom.injective i)))

include ji jb hv in
theorem good (P : ClassGroup (Cover q d)) (Q : ClassGroup (Cover q e))
    (pre : Q / ρ Q=classMap q i fe P) :
    Good q b J (QuotientGroup.mk' (powers q L) v) (χ Q) := by
  have fix (y : k) : J (i y)=i y := DFunLike.congr_fun ji y
  have jd : J e=e := by rw [←fe,fix]
  refine ⟨VariableSplitGoodPrime.representative hb ne Q,?_⟩
  apply VariableSplitDefectSign.negative hb ne (i r) (hr.map_of_injective i.injective)
    J jd (fix r) jb v hv Q
  rw [pre]
  exact VariableSplitCoverAction.class_fixed q i fe jd ji P

#print axioms good

end
end Proofs.Beal.VariableSplitTameSign
