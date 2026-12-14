module

public import Proofs.Beal.VariableConductorSplitDisk
public import Proofs.Beal.VariableSplitTorsion
public import Proofs.Beal.VariableSplitDigit
import Mathlib.Tactic

/-! # Characters for the conductor twists at split places

The signed square root is negated globally and stays nonzero at every
localization. The same conductor exponent enters the branch generator
and the divided point character.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorSplitAssembly
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real)
open VariableSplitWittDisk (baseMap)
open VariableConductorSplitDisk
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (r : ℕ)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)

include odd hw in
theorem nonsquare (y : VariableAwayFields.k E h) : y^2 ≠ curve E h hv r := by
  intro he
  have hy := congrArg (algebraMap (VariableAwayFields.k E h) E) he
  rw [map_pow,←beta_square] at hy
  have eq : VariableAwayFields.j E h (beta E h hv r) = beta E h hv r := by
    have fixed := VariableAwayFields.fixed E h y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with e|e
    · rwa [e] at fixed
    · rwa [e,map_neg,neg_inj] at fixed
  rw [beta_neg] at eq
  exact localNe h r odd hw (by
    rw [←sign E h hv r odd hw,CharZero.neg_eq_self_iff.mp eq,map_zero])

variable [Fact (Odd q)]

section Generator
variable [IsDedekindDomain (Cover q (localCurve p q r w))]

abbrev generator :=
  VariableSplitStable.generator q (localBeta h r odd hw) (localSquare h r odd hw)

theorem reads :
    Reads q (ρ q L) (incl q L) (χ h r odd hw (generator h r odd hw))
      (2*shift q (ρ q L (disk h r odd hw).E)) := by
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  obtain ⟨z,hz,hχ⟩ := VariableSplitTorsion.signed_generator (q:=q)
    (localSquare h r odd hw) (localNe h r odd hw)
  rw [show χ h r odd hw (generator h r odd hw) = _ from hχ]
  exact VariableSplitDigit.reads (ρ q L) hg (disk h r odd hw).digit z hz

theorem nonzero (hs : Shift h r odd hw) : χ h r odd hw (generator h r odd hw) ≠ 1 :=
  VariableSplitLocal.ne_one (reads h r odd hw) odd hs (VariableSplitWitt.detect odd)

theorem H_fixed :
    powerMap q (H q L) (χ h r odd hw (generator h r odd hw)) =
      χ h r odd hw (generator h r odd hw) :=
  VariableSplitWitt.fixed (reads h r odd hw)

end Generator

variable {a b : ℤ} {P P₀ : Option (F B × F B)}

theorem division {M : Type*} [Field M] [Finite M] [CharP M q]
    {i : L →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv r))]
    [IsDedekindDomain (Cover q (localCurve p q r (i w)))]
    (global : VariableConductorPoint.Global hv q a b r P P₀) :
    let hi := hw.map_of_injective i.injective
    let D := globalPointClass (real E h hv) global.onCurve.1 /
      globalPointClass (real E h hv) global.onCurve.2
    ∃ u : ClassGroup (Cover q (localCurve p q r (i w))),
      classMap q (baseMap E h hi) (curve_map E h hv r odd hi) D = u^(q^(Branch.ramified.depth q a b) : ℕ) ∧
      powerMap q (H q M) (χ h r odd hi u) = χ h r odd hi u ∧
      (TestAt h r odd hw → ∀ n : ℤ, χ h r odd hi u ≠
        (χ h r odd hi (generator h r odd hi))^n) := by
  intro hi D
  obtain ⟨u,t,eq,hd,out⟩ := VariableConductorSplitDisk.division E h hv r odd hw solves global
  exact ⟨u,eq,VariableSplitWitt.fixed hd,fun test =>
    VariableSplitLocal.ne_power hd (reads h r odd hi) (out test) (VariableSplitWitt.detect odd)⟩

#print axioms nonsquare
#print axioms reads
#print axioms nonzero
#print axioms H_fixed
#print axioms division

end
end Proofs.Beal.VariableConductorSplitAssembly
