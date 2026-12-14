module

public import Proofs.Beal.VariableSplitModels
public import Proofs.Beal.VariableConductorSplitAssembly
import Mathlib.Tactic

/-! # Exclusion of twisted infinity points by split characters

Use one simultaneous extension of the residue field and the same
global pair at every localization. The final criterion only needs the
ordinary ramified lift and a nonvanishing eliminant, independently of
the conductor exponent in that pair.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorSplitModels

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover
open VariableAwayJointUnits VariableDetection VariableConductorSplitDisk
open VariableSplitWittDisk (baseMap)
open VariableSplitModels (roots_surjective)
open VariableConductorTwists (eliminant)
open VariableCharacter (shift)
open VariableResidue (ev)
open VariableAwayAssembly (real f H_f)
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 7900

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] [IsCMField E]
variable {L : Type*} [Field L] [Finite L] [CharP L q]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (base : Roots p L)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m))
    (minus : NoInvertedClasses q (VariableAwayFields.j E h))

variable {a b : ℤ} {r : ℕ} {P P₀ : Option (F B × F B)}

include base layers minus

/-- An individual twist only needs a nonzero generator at each root and
one good root for the resultant. -/
theorem exclude_of_tests
    (shifts : ∀ a : Roots p L, Shift h r ho.out a.property)
    (hitAt : ∃ a : Roots p L, TestAt h r ho.out a.property)
    (global : VariableConductorPoint.Global hv q a b r P P₀) : False := by
  obtain ⟨M,field,finite,char,ι,solves⟩ := VariableSplitSamples.finite_extension q L
  let _ : Algebra (ZMod q) M := (ZMod.castHom (dvd_refl q) M).toAlgebra
  let _ : Nonempty (Roots p L) := ⟨base⟩
  let roots (t : Roots p L) : Roots p M := ⟨ι t.val,t.property.map_of_injective ι.injective⟩
  let d := curve E h hv r
  let e := fun t : Roots p L => localCurve p q r (ι t.val)
  let i := fun t : Roots p L => baseMap E h (roots t).property
  let g := fun t : Roots p L => f E h (roots t).property
  let b' := fun t : Roots p L => localBeta h r ho.out (roots t).property
  have hi (t : Roots p L) : i t d = e t := curve_map E h hv r ho.out (roots t).property
  have hb (t : Roots p L) : b' t ^ 2 = e t := localSquare h r ho.out (roots t).property
  have ne (t : Roots p L) : b' t ≠ 0 := localNe h r ho.out (roots t).property
  have glob : ∀ y, y^2 ≠ d := VariableConductorSplitAssembly.nonsquare E h hv r ho.out base.property
  let _ : Fact (Irreducible (branchPoly d)) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : IsDedekindDomain (Cover q d) :=
    cover_dedekind q (fun hz : d = 0 => glob 0 (by rw [hz]; simp))
  let _ : ∀ t, IsDedekindDomain (Cover q (e t)) :=
    fun t => cover_dedekind q (fun hz : e t = 0 => pow_ne_zero 2 (ne t) ((hb t).trans hz))
  let D := globalPointClass (real E h hv) global.onCurve.1 /
    globalPointClass (real E h hv) global.onCurve.2
  let charAt := fun t => VariableSplitSigned.signedCharacter q (hb t) (ne t)
  let gen := fun t => VariableSplitStable.generator q (b' t) (hb t)
  let m := Branch.ramified.depth q a b
  have lift (s : Roots p L) : ∃ u : ClassGroup (Cover q (e s)),
      classMap q (i s) (hi s) D = u^(q^m : ℕ) ∧
      powerMap q (H q M) (charAt s u) = charAt s u ∧
      (TestAt h r ho.out s.property → ∀ n : ℤ, charAt s u ≠ (charAt s (gen s))^n) :=
    VariableConductorSplitAssembly.division E h hv r ho.out s.property solves global
  choose Q power fixed hit using lift
  obtain ⟨t,test⟩ := hitAt
  have cp := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have odd := hp.out.odd_of_ne_two h.odd.ne'
  have hξ := (VariableAwayFields.primitive E h).map_of_injective
    (algebraMap (VariableAwayFields.k E h) E).injective
  have fj := VariableAwayFields.fixed E h (VariableAwayFields.r E h)
  have reps := VariableExclusion.representatives (VariableAwayFields.j E h) hξ fj odd
    (VariableAwayJointDisk.root E h hv) (scale E h hv r) (show beta E h hv r = _ from rfl)
    (beta_square E h hv r) (VariableAwayFields.fixed E h) (beta_neg E h hv r)
  have unit (u : (𝓞 E)ˣ)
      (hu : ∀ a, powerMap q (g a) (relativeClass q (VariableAwayFields.j E h) u) = 1) :
      relativeClass q (VariableAwayFields.j E h) u = 1 := by
    apply VariableAwayJointUnits.units E h (roots base) layers u
    intro w
    obtain ⟨s,hs⟩ := roots_surjective base ι w
    have eq : roots s = w := Subtype.ext hs
    rw [←eq]
    exact hu s
  have detect := detect_family (VariableAwayFields.j E h) minus (U := fun _ : Roots p L => T q M)
    g unit
  have result := VariableSplitExclusion.simultaneous (l := fun _ : Roots p L => T q M)
    (VariableAwayFields.r E h) (VariableAwayFields.primitive E h) (beta E h hv r)
    (beta_square E h hv r) (VariableAwayFields.degree_coprime E h ho.out)
    (VariableAwayFields.j E h) reps i hi g (fun _ => rfl) b' hb ne
    (fun s => sign E h hv r ho.out (roots s).property) detect (fun _ => H q M)
    (fun s => inverted (VariableAwayFields.j E h) hξ fj odd cp minus (g s) (H q M)
      (H_f E h (roots s).property))
    (fun s => VariableConductorSplitAssembly.nonzero h r ho.out (roots s).property
      (Shift.map h r ho.out s.property (shifts s) ι))
    (fun s => VariableConductorSplitAssembly.H_fixed h r ho.out (roots s).property)
    m Q ⟨D,power⟩ fixed t
  obtain ⟨n,hn⟩ := result
  exact hit t test n hn

/-- A single untwisted lift suffices for every conductor exponent.
The eliminant hypothesis guarantees both local tests at every root. -/
theorem exclude {c : VariableAwayResidue.Cert}
    (hd : q ∣ p-1) (hc : c.liftCheck p q .ramified)
    (good : ∀ w : Roots p L, eliminant q (shift q (ev w.val c.E)) (ev w.val c.G) ≠ 0)
    (global : VariableConductorPoint.Global hv q a b r P P₀) : False :=
  exclude_of_tests E h hv base layers minus
    (fun s => (tests h r ho.out s.property hd hc (good s)).1)
    ⟨base,(tests h r ho.out base.property hd hc (good base)).2⟩ global

#print axioms exclude_of_tests
#print axioms exclude

end
end Proofs.Beal.VariableConductorSplitModels
