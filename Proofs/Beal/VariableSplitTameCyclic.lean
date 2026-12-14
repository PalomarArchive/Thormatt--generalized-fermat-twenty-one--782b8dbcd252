module

public import Proofs.Beal.VariableSplitTameDefect
import Mathlib.Tactic

/-! # Restriction to a cyclic extension of prime degree -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameCyclic
open VariableCover VariableLocalization VariableSplitTameDefect VariableSplitTameLine
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

section Fixed
variable {E L : Type*} [Field E] [Field L] [Algebra E L] {q : ℕ} [Fact q.Prime]
  (deg : Module.finrank E L=q) (τ : Gal(L/E)) (nt : τ ≠ 1)

include nt deg in
/-- The fixed field of a nonidentity automorphism of a prime-degree
extension is the base field, since there is no proper intermediate field. -/
theorem descent (z : L) (hz : τ z=z) : ∃ y : E, algebraMap E L y=z := by
  let F : IntermediateField E L :=
    { τ.toRingEquiv.toRingHom.eqLocusField (RingHom.id L) with
      algebraMap_mem' := τ.commutes }
  have hp : Nat.Prime (Module.finrank E L) := deg.symm ▸ Fact.out
  rcases (IntermediateField.isSimpleOrder_of_finrank_prime E L hp).eq_bot_or_eq_top F with h|h
  · apply IntermediateField.mem_bot.mp
    rw [←h]
    exact hz
  · apply False.elim
    apply nt
    apply AlgEquiv.ext
    intro x
    change x ∈ F
    rw [h]
    exact IntermediateField.mem_top

end Fixed

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E L : Type*} [Field k] [Field E] [Field L] [CharZero L]
  [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
  {d : k} {β : E} [Fact (Irreducible (branchPoly d))]
  [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q (algebraMap k L d))]
  (hβ : β^2=algebraMap k E d) (ne : β≠0) (r : k) (hr : IsPrimitiveRoot r q)
  (v : Lˣ) (hv : (v:L)=((2*algebraMap E L β)⁻¹)^2)
  (P : ClassGroup (Cover q d))

local notation "η" => QuotientGroup.mk' (powers q L) v

variable (deg : Module.finrank E L=q) (τ : Gal(L/E)) (nt : τ ≠ 1)
local notation "t" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv τ)

variable {ι : Type*} {M : ι → Type*} [∀ a, Field (M a)] [∀ a, CharZero (M a)]
  (f : ∀ a, L →+* M a) (i : ∀ a, k →+* M a) (sq : ∀ a, (f a).comp (algebraMap k L)=i a)
  {e : ∀ a, M a} [∀ a, IsDedekindDomain (Cover q (e a))]
  (fe : ∀ a, i a d=e a) (nz : signedCharacter q β hβ P≠1)
  (dies : powerMap q (algebraMap E L) (signedCharacter q β hβ P)=1)
  (twice : ∀ a, VariableSplitTameCompare.Twice r hr (i a) (fe a) P)

include hv sq nz dies twice deg nt in
theorem solution {Good : PowerClasses q L → Prop}
    (good : Transfers hβ ne r hr v P t τ.commutes Good) : Solution q t η f Good :=
  VariableSplitTameDefect.solution hβ ne r hr v hv P t τ.commutes
    f i sq fe nz dies twice (descent deg τ nt) good

include ne hv sq nz dies twice deg nt in
/-- Without any auxiliary condition the obstruction still gives the
difference equation with all its local restrictions. -/
theorem equation :
    ∃ x : PowerClasses q L, ∃ n : ℤ, ¬ (q:ℤ) ∣ n ∧
      powerMap q t x / x = η^n ∧ ∀ a, OnLine q (f a) x η := by
  obtain ⟨x,n,hn,eq,_,places⟩ :=
    solution hβ ne r hr v hv P deg τ nt f i sq fe nz dies twice
      (Good:=fun _ => True) (by intro _ _ _ _ _ _; trivial)
  exact ⟨x,n,hn,eq,places⟩

#print axioms descent
#print axioms solution
#print axioms equation

end
end Proofs.Beal.VariableSplitTameCyclic
