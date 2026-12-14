module

public import Proofs.Beal.VariableSplitWittDisk
public import Proofs.Beal.VariableSplitTorsion
public import Proofs.Beal.VariableSplitDigit
import Mathlib.Tactic

/-! # The global obstruction and the rational branch generator

The global branch ordinate is negated by the involution and is nonzero
at a chosen split localization. Its square is therefore a nonsquare in
the global fixed field. Locally, the chosen branch generator has signed
digit twice the shift. The quotient of the two specialized point classes
can be divided while avoiding every power of that generator's character
at any place with a successful tangent test.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitAssembly
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real)
open VariableAwayJointDisk (curve beta beta_square beta_neg)
open VariableSplitWitt (disk TestAt Shift)
open VariableSplitWittDisk
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)

include odd hw in
theorem nonsquare (y : VariableAwayFields.k E h) : y^2 ≠ curve E h hv br := by
  intro he
  have hy := congrArg (algebraMap (VariableAwayFields.k E h) E) he
  rw [map_pow,←beta_square] at hy
  have eq : VariableAwayFields.j E h (beta E h hv br) = beta E h hv br := by
    have fixed := VariableAwayFields.fixed E h y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with e|e
    · rwa [e] at fixed
    · rwa [e,map_neg,neg_inj] at fixed
  rw [beta_neg] at eq
  exact localNe h br odd hw (by
    rw [←sign E h hv br odd hw,CharZero.neg_eq_self_iff.mp eq,map_zero])

variable [Fact (Odd q)]

section Generator
variable [IsDedekindDomain (Cover q (localCurve p q br w))]

abbrev generator :=
  VariableSplitStable.generator q (localBeta h br odd hw) (localSquare h br odd hw)

theorem reads :
    Reads q (ρ q L) (incl q L) (χ h br odd hw (generator h br odd hw))
      (2*shift q (ρ q L (disk h br odd hw).E)) := by
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  obtain ⟨z,hz,hχ⟩ := VariableSplitTorsion.signed_generator (q:=q)
    (localSquare h br odd hw) (localNe h br odd hw)
  rw [show χ h br odd hw (generator h br odd hw) = _ from hχ]
  exact VariableSplitDigit.reads (ρ q L) hg (disk h br odd hw).digit z hz

theorem nonzero (hs : Shift h br odd hw) : χ h br odd hw (generator h br odd hw) ≠ 1 :=
  VariableSplitLocal.ne_one (reads h br odd hw) odd hs (VariableSplitWitt.detect odd)

theorem H_fixed :
    powerMap q (H q L) (χ h br odd hw (generator h br odd hw)) =
      χ h br odd hw (generator h br odd hw) :=
  VariableSplitWitt.fixed (reads h br odd hw)

end Generator

variable {a b : ℤ} {P P₀ : Option (F B × F B)}

theorem division {M : Type*} [Field M] [Finite M] [CharP M q]
    {i : L →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve p q br (i w)))]
    (global : Global hv q a b br P P₀) :
    let hi := hw.map_of_injective i.injective
    let D := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    ∃ u : ClassGroup (Cover q (localCurve p q br (i w))),
      classMap q (baseMap E h hi) (curve_map E h hv br odd hi) D = u^(q^(br.depth q a b) : ℕ) ∧
      powerMap q (H q M) (χ h br odd hi u) = χ h br odd hi u ∧
      (TestAt h br odd hw → ∀ n : ℤ, χ h br odd hi u ≠
        (χ h br odd hi (generator h br odd hi))^n) := by
  intro hi D
  obtain ⟨u,t,eq,hd,out⟩ := VariableSplitWittDisk.division E h hv br odd hw solves global
  exact ⟨u,eq,VariableSplitWitt.fixed hd,fun test =>
    VariableSplitLocal.ne_power hd (reads h br odd hi) (out test) (VariableSplitWitt.detect odd)⟩

#print axioms nonsquare
#print axioms reads
#print axioms nonzero
#print axioms H_fixed
#print axioms division

end
end Proofs.Beal.VariableSplitAssembly
