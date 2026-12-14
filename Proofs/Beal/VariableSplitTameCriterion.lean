module

public import Proofs.Beal.VariableSplitTameDescent
public import Proofs.Beal.VariableSplitTameArithmetic
import Mathlib.Tactic

/-! # The arithmetic criterion for split places with nonzero branch classes -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameCriterion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableSplitStable VariableSplitTameArithmetic
open VariableSplitTameSign (Virtual)

section Sign
variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover q d)]
    [IsDedekindDomain (Cover q (algebraMap k E d))]
    (β : E) (hb : β^2=algebraMap k E d) (ne : β ≠ 0)

local notation "i" => algebraMap k E
local notation "χ" => signedCharacter q β hb

variable [CharZero E]

theorem base (P : ClassGroup (Cover q d)) :
    VariableSplitSigned.signedCharacter q hb ne (classMap q i rfl P) = χ P := by
  rw [VariableSplitLocalization.signed_character_map q i rfl (RingHom.id E)
    (RingHom.id_comp _) β hb hb ne rfl]
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (powers q E) (χ P)
  rw [←hx]
  rfl

include ne in
theorem inverted (j : E →+* E) (ji : j.comp i = i) (jb : j β = -β)
    (P : ClassGroup (Cover q d)) : powerMap q j (χ P) = (χ P)⁻¹ := by
  have jd : j (i d) = i d := DFunLike.congr_fun ji d
  have n := neg_ne_zero.mpr ne
  have h := (neg_sq β).trans hb
  rw [←base β hb ne,
    ←VariableSplitCoverAction.signed_character_map q j jd ne n jb hb h,
    VariableSplitCoverAction.class_fixed q i rfl jd ji,
    VariableSplitCoverAction.signed_neg q ne hb]

end Sign

def Admissible {E : Type*} [Field E] [NumberField E] (q : ℕ)
    (β : E) (j : E →+* E) (x : PowerClasses q E) : Prop :=
  Virtual q (2*β) x ∧ powerMap q j x=x⁻¹

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [NumberField E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

variable (cop : (Module.finrank k E).Coprime q) (g : ℕ) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : k →+* k) (sd : s d=d) (sr : s r=r^g)
    (ext : σ.comp (algebraMap k E)=(algebraMap k E).comp s) (sb : σ β=β)
    (fixed : classMap q s sd X = X)
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)] [∀ v, CharZero (K v)]
    (e b : ∀ v, K v) [∀ v, IsDedekindDomain (Cover q (e v))]
    (i : ∀ v, k →+* K v) (fe : ∀ v, i v d=e v) (f : ∀ v, E →+* K v)
    (sq : ∀ v, (f v).comp (algebraMap k E)=i v)
    (h : ∀ v, b v ^ 2=e v) (ne : ∀ v, b v≠0) (sign : ∀ v, f v β=b v)
    (u : ∀ v, K v →+* K v) (ub : ∀ v, u v (b v)=b v) (uf : ∀ v x, f v (σ x)=u v (f v x))

variable (A : ∀ v, ClassGroup (Cover q (e v)))
    (root : ∀ v, classMap q (i v) (fe v) X=A v^(q^m:ℕ))
    (nz : ∀ v, VariableSplitSigned.signedCharacter q (h v) (ne v) (generator q (b v) (h v))≠1)
    (test : ∃ v, ∀ a : ℤ, VariableSplitSigned.signedCharacter q (h v) (ne v) (A v) ≠
      (VariableSplitSigned.signedCharacter q (h v) (ne v) (generator q (b v) (h v)))^a)
    (S : Finset ℕ) (tests : VariableSplitWeights.Tests q S)
    (basis : ℕ → PowerClasses q E)
    (eig : ∀ w ∈ S, powerMap q σ (basis w) = basis w ^ (g^w:ℕ))
    (nb : β≠0) (j : E →+* E) (ji : j.comp (algebraMap k E)=algebraMap k E)
    (jb : j β= -β)
    (missing : ∀ x, Admissible q β j x → powerMap q σ x=x → x=1)
    (kernel : ∀ x, Admissible q β j x → (∀ v, powerMap q (f v) x=1) →
      ∃ a : ℕ → ℕ, x=∏ w ∈ S, basis w ^ a w)
    (block : ∀ w ∈ S, Blocked q β i (basis w))

include hr hb cop gen sr ext sb fixed sq sign ub uf root nz test tests eig nb ji jb missing kernel block in
/-- The only global power class tests are the absence of weight zero,
a list of generators for the invisible classes, and one arithmetic
obstruction over a degree-q field for each generator on the list. -/
theorem excluded : False := by
  let _ := cover_dedekind q (show algebraMap k E d ≠ 0 by rw [←hb];exact pow_ne_zero _ nb)
  have adm (P : ClassGroup (Cover q d)) : Admissible q β j (signedCharacter q β hb P) := by
    refine ⟨?_,inverted β hb nb j ji jb P⟩
    rw [←base β hb nb]
    exact VariableSplitGoodPrime.representative hb nb _
  exact VariableSplitTameDescent.excluded r hr β hb σ X m cop g gen s sd sr ext sb fixed
    (fun Q => missing _ (adm Q)) e b i fe f sq h ne sign u ub uf A root nz test
    S tests basis eig (fun Q => kernel _ (adm Q))
    (fun w hw => VariableSplitTameArithmetic.block hb nb r hr i fe (block w hw))

#print axioms inverted
#print axioms excluded

end
end Proofs.Beal.VariableSplitTameCriterion
