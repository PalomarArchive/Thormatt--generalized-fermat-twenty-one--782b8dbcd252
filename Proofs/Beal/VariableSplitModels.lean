module

public import Proofs.Beal.VariableSomeModels
public import Proofs.Beal.VariableSplitAssembly
public import Proofs.Beal.VariableSplitExclusion
import Mathlib.Tactic

/-! # One unramified extension for all split places

Every p-th root in the larger residue field comes from the original one.
Thus enlarging to solve the Artin–Schreier equations costs no rows of the
global unit test. We keep a common depth for all the local divisions.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitModels

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover
open VariableAwayJointUnits VariableDetection VariableSplitWittDisk
open VariableAwayAssembly (real f H_f)
open VariableAwayJointDisk (curve beta beta_square beta_neg scale)
open VariableSplitWitt (Shift TestAt)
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
    (shifts : ∀ (br : Branch) (a : Roots p L), Shift h br ho.out a.property)
    (tests : ∀ br : Branch, ∃ a : Roots p L, TestAt h br ho.out a.property)
    (minus : NoInvertedClasses q (VariableAwayFields.j E h))

omit [Finite L] [CharP L q] in
include base in
theorem roots_surjective {M : Type*} [Field M] (ι : L →+* M) (w : Roots p M) :
    ∃ a : Roots p L, ι a.val = w.val := by
  obtain ⟨n,_,hn⟩ := (base.property.map_of_injective ι.injective).eq_pow_of_pow_eq_one
    w.property.pow_eq_one
  have h : ι (base.val^n) = w.val := by rw [map_pow,hn]
  have prim : IsPrimitiveRoot (ι (base.val^n)) p := h.symm ▸ w.property
  exact ⟨⟨_,prim.of_map_of_injective ι.injective⟩,h⟩

include base layers shifts tests minus in
theorem exclude {a b : ℤ} {br : Branch} {P P₀ : Option (F B × F B)}
    (global : Global hv q a b br P P₀) : False := by
  obtain ⟨M,field,finite,char,ι,solves⟩ := VariableSplitSamples.finite_extension q L
  let _ : Algebra (ZMod q) M := (ZMod.castHom (dvd_refl q) M).toAlgebra
  let _ : Nonempty (Roots p L) := ⟨base⟩
  let roots (t : Roots p L) : Roots p M := ⟨ι t.val,t.property.map_of_injective ι.injective⟩
  let d := curve E h hv br
  let e := fun t : Roots p L => localCurve p q br (ι t.val)
  let i := fun t : Roots p L => baseMap E h (roots t).property
  let g := fun t : Roots p L => f E h (roots t).property
  let b' := fun t : Roots p L => localBeta h br ho.out (roots t).property
  have hi (t : Roots p L) : i t d = e t := curve_map E h hv br ho.out (roots t).property
  have hb (t : Roots p L) : b' t ^ 2 = e t := localSquare h br ho.out (roots t).property
  have ne (t : Roots p L) : b' t ≠ 0 := localNe h br ho.out (roots t).property
  have glob : ∀ y, y^2 ≠ d := VariableSplitAssembly.nonsquare E h hv br ho.out base.property
  let _ : Fact (Irreducible (branchPoly d)) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : IsDedekindDomain (Cover q d) :=
    cover_dedekind q (fun hz : d = 0 => glob 0 (by rw [hz]; simp))
  let _ : ∀ t, IsDedekindDomain (Cover q (e t)) :=
    fun t => cover_dedekind q (fun hz : e t = 0 => pow_ne_zero 2 (ne t) ((hb t).trans hz))
  let D := globalPointClass (real E h hv) (global.onCurve ho.out).1 /
    globalPointClass (real E h hv) (global.onCurve ho.out).2
  let charAt := fun t => VariableSplitSigned.signedCharacter q (hb t) (ne t)
  let gen := fun t => VariableSplitStable.generator q (b' t) (hb t)
  let m := br.depth q a b
  have lift (s : Roots p L) : ∃ u : ClassGroup (Cover q (e s)),
      classMap q (i s) (hi s) D = u^(q^m : ℕ) ∧
      powerMap q (H q M) (charAt s u) = charAt s u ∧
      (TestAt h br ho.out s.property → ∀ n : ℤ, charAt s u ≠ (charAt s (gen s))^n) :=
    VariableSplitAssembly.division E h hv br ho.out s.property solves global
  choose Q power fixed hit using lift
  obtain ⟨t,test⟩ := tests br
  have cp := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have odd := hp.out.odd_of_ne_two h.odd.ne'
  have hξ := (VariableAwayFields.primitive E h).map_of_injective
    (algebraMap (VariableAwayFields.k E h) E).injective
  have fj := VariableAwayFields.fixed E h (VariableAwayFields.r E h)
  have reps := VariableExclusion.representatives (VariableAwayFields.j E h) hξ fj odd
    (VariableAwayJointDisk.root E h hv) (scale E h hv br) (show beta E h hv br = _ from rfl)
    (beta_square E h hv br) (VariableAwayFields.fixed E h) (beta_neg E h hv br)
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
    (VariableAwayFields.r E h) (VariableAwayFields.primitive E h) (beta E h hv br)
    (beta_square E h hv br) (VariableAwayFields.degree_coprime E h ho.out)
    (VariableAwayFields.j E h) reps i hi g (fun _ => rfl) b' hb ne
    (fun s => sign E h hv br ho.out (roots s).property) detect (fun _ => H q M)
    (fun s => inverted (VariableAwayFields.j E h) hξ fj odd cp minus (g s) (H q M)
      (H_f E h (roots s).property))
    (fun s => VariableSplitAssembly.nonzero h br ho.out (roots s).property
      (Shift.map h br ho.out s.property (shifts br s) ι))
    (fun s => VariableSplitAssembly.H_fixed h br ho.out (roots s).property)
    m Q ⟨D,power⟩ fixed t
  obtain ⟨n,hn⟩ := result
  exact hit t test n hn

#print axioms roots_surjective
#print axioms exclude

end
end Proofs.Beal.VariableSplitModels
