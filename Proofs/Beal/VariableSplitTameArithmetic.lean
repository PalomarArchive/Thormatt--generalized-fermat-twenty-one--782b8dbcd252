module

public import Proofs.Beal.VariableSplitTameSign
public import Proofs.Beal.VariableSplitTameCyclic
import Mathlib.Tactic

/-! # A purely arithmetic obstruction for one exceptional line -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameArithmetic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableSplitPreimageDefect
open VariableSplitTameDefect VariableSplitTameSign

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)]

/-- The data at one weight live over a degree-q extension that kills
its basis class. Only the extensions of the k-places are prescribed.
The forbidden solution is expressed entirely in field power classes. -/
def Blocked (q : ℕ) (β : E) (i : ∀ v, k →+* K v) (c : PowerClasses q E) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L) (_ : Algebra k L)
      (_ : IsScalarTower k E L) (τ : Gal(L/E)) (J : L →+* L) (v : Lˣ) (f : ∀ a, L →+* K a),
    Module.finrank E L=q ∧ τ ≠ 1 ∧ powerMap q (algebraMap E L) c=1 ∧
    J.comp (algebraMap k L)=algebraMap k L ∧ J (algebraMap E L β) = -algebraMap E L β ∧
    (v:L) = ((2*algebraMap E L β)⁻¹)^2 ∧ (∀ a, (f a).comp (algebraMap k L)=i a) ∧
    ¬ Solution q τ.toRingEquiv.toRingHom (QuotientGroup.mk' (powers q L) v) f
      (Good q (algebraMap E L β) J (QuotientGroup.mk' (powers q L) v))

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover q d)]
    {β : E} (hb : β^2=algebraMap k E d) (ne : β≠0) (r : k) (hr : IsPrimitiveRoot r q)
    [∀ v, CharZero (K v)] (i : ∀ v, k →+* K v) {e : ∀ v, K v}
    [∀ v, IsDedekindDomain (Cover q (e v))] (fe : ∀ v, i v d=e v)

include ne in
theorem block {c : PowerClasses q E} (test : Blocked q β i c)
    (P : ClassGroup (Cover q d)) (a : ℕ) (eq : signedCharacter q β hb P = c^a)
    (nz : signedCharacter q β hb P≠1)
    (twice : ∀ j, VariableSplitTameCompare.Twice r hr (i j) (fe j) P) : False := by
  obtain ⟨L,fl,nl,ae,ak,tow,τ,J,v,f,deg,nt,kill,ji,jb,hv,sq,forbidden⟩ := test
  have nb : algebraMap E L β≠0 := (_root_.map_ne_zero _).mpr ne
  have hd : algebraMap k L d≠0 := by rw [←square hb L];exact pow_ne_zero _ nb
  let _ := cover_dedekind q hd
  have dies : powerMap q (algebraMap E L) (signedCharacter q β hb P)=1 := by
    rw [eq,map_pow,kill,one_pow]
  apply forbidden
  apply VariableSplitTameCyclic.solution hb ne r hr v hv P deg τ nt f i sq fe nz dies twice
  intro Q pre n _ _ _
  exact VariableSplitTameSign.good (algebraMap k L) rfl (square hb L) nb r hr J ji jb v hv P Q pre

#print axioms block

end
end Proofs.Beal.VariableSplitTameArithmetic
