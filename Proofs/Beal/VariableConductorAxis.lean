module

public import Proofs.Beal.VariableSomeModels
public import Proofs.Beal.VariableSplitModels
public import Proofs.Beal.VariableConductorPoint
public import Proofs.Beal.VariableConductorRoots
import Mathlib.Tactic

/-! # Branchwise exclusion

Only the axis uses the ordinary ordinate scale here. Form the simultaneous
character for one branch without requiring certificates on the unused curves.
The other possibility is an infinity point with one exponent r < q.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorAxis
open NumberField VariableRealFactor VariableSubstitution VariableCusp

theorem choose {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCMField B] {v : B}
    (hv : IsPrimitiveRoot v p) (odd : Odd q) (hpq : q ≠ p) {a b : ℤ} (hn : a*b ≠ 0)
    (branches : VariableConductorRoots.Branches hv q a b) :
    (∃ P P₀, Global hv q a b .axis P P₀) ∨
      (∃ r < q, ∃ P P₀, VariableConductorPoint.Global hv q a b r P P₀) := by
  obtain ⟨_,u,y,hu,_,h⟩ := branches
  rcases h with ⟨hp',ha,hq',hs,hQ⟩|⟨_,_,hqu,hqab,hs,r,hr,hQ⟩
  · left
    have ax : Axis hv q a b u y := by
      refine ⟨hp',ha,hq',hs,hQ,?_⟩
      apply axis_point odd (D_ne_zero hv) (by exact_mod_cast hu) (by exact_mod_cast hs)
      simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast] using
        congrArg (algebraMap (O B) (F B)) hQ
    have hd := (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0)).trans ha
    rcases (Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd hd with h₁|h₂
    · refine ⟨_,_,.axis u y (-1) hn ax (by decide) ?_⟩
      rw [←hs,show a-b-(-1)*(a+b) = a*2 by ring]
      exact dvd_mul_of_dvd_left h₁ _
    · refine ⟨_,_,.axis u y 1 hn ax (by decide) ?_⟩
      rw [←hs,show a-b-1*(a+b) = b*(-2) by ring]
      exact dvd_mul_of_dvd_left h₂ _
  · exact .inr ⟨r,hr,VariableConductorPoint.choose_points hv odd hpq hu hqu hqab hs hQ⟩

#print axioms choose

namespace EvenOrder
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableAwayAssembly VariableCover
open VariableAwayJointUnits VariableDetection VariableAwayJointDisk
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] [IsCMField E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] [Algebra (ZMod q) L]
    {j : L →+* L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch) (base : Roots p L)
    (neg : ∀ a : Roots p L, j a.val = a.val⁻¹)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m))
    (tests : ∃ a : Roots p L, VariableWeakDisk.TestAt h br a.property (neg a) ho.out)
    (minus : NoInvertedClasses q (VariableAwayFields.j E h))

include base layers tests minus in
theorem exclude {a b : ℤ} {P P₀ : Option (F B × F B)}
    (global : Global hv q a b br P P₀) : False := by
  let _ : Nonempty (Roots p L) := ⟨base⟩
  let d := curve E h hv br
  let e := fun t : Roots p L => localCurve h br ho.out t.property (neg t)
  let i := fun t : Roots p L => baseMap E h t.property (neg t)
  let g := fun t : Roots p L => f E h t.property
  let b' := fun t : Roots p L => localBeta h br ho.out t.property (neg t)
  have hi (t : Roots p L) : i t d = e t := curve_map E h hv br ho.out t.property (neg t)
  have hb (t : Roots p L) : b' t ^ 2 = algebraMap (k q j) (T q L) (e t) :=
    localSquare h br ho.out t.property (neg t)
  have glob : ∀ y, y^2 ≠ d := nonsquare E h hv br ho.out base.property (neg base)
  have loc (t : Roots p L) : ∀ y, y^2 ≠ e t :=
    VariableAwayDisk.nonsquare h.ne h.odd ho.out t.property (neg t) br
  let _ : Fact (Irreducible (branchPoly d)) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : ∀ t, Fact (Irreducible (branchPoly (e t))) :=
    fun t => ⟨irreducible_X_pow_sub_C_of_prime (by decide) (loc t)⟩
  let _ : IsDedekindDomain (Cover q d) :=
    cover_dedekind q (fun hz : d = 0 => glob 0 (by rw [hz]; simp))
  let _ : ∀ t, IsDedekindDomain (Cover q (e t)) :=
    fun t => cover_dedekind q (fun hz : e t = 0 => loc t 0 (by rw [hz]; simp))
  let D := globalPointClass (real E h hv) (global.onCurve ho.out).1 /
    globalPointClass (real E h hv) (global.onCurve ho.out).2
  let χ := fun t => signedCharacter q (b' t) (hb t)
  let m := br.depth q a b
  have lift (s : Roots p L) : ∃ u : ClassGroup (Cover q (e s)),
      classMap q (i s) (hi s) D = u^(q^m : ℕ) ∧
      powerMap q (H q L) (χ s u) = χ s u ∧
        (VariableWeakDisk.TestAt h br s.property (neg s) ho.out → χ s u ≠ 1) :=
    VariableWeakDisk.division E h hv br ho.out s.property (neg s) global
  choose Q power fixed hit using lift
  obtain ⟨t,test⟩ := tests
  have nontrivial := hit t test
  have cp := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have odd := hp.out.odd_of_ne_two h.odd.ne'
  have hξ := (VariableAwayFields.primitive E h).map_of_injective
    (algebraMap (VariableAwayFields.k E h) E).injective
  have fj := VariableAwayFields.fixed E h (VariableAwayFields.r E h)
  have reps := VariableExclusion.representatives (VariableAwayFields.j E h) hξ fj odd
    (VariableAwayJointDisk.root E h hv) (scale E h hv br) (show beta E h hv br = _ from rfl)
    (beta_square E h hv br) (VariableAwayFields.fixed E h) (beta_neg E h hv br)
  have detect := detect_family (VariableAwayFields.j E h) minus (U := fun _ : Roots p L => T q L)
    g (VariableAwayJointUnits.units E h base layers)
  exact nontrivial (VariableExclusion.simultaneous_exclusion
    (l := fun _ : Roots p L => k q j) (U := fun _ : Roots p L => T q L)
    (VariableAwayFields.r E h) (VariableAwayFields.primitive E h) (beta E h hv br)
    (beta_square E h hv br) (VariableAwayFields.degree_coprime E h ho.out)
    (VariableAwayFields.j E h) reps i hi g (fun _ => rfl) b' hb
    (fun s => VariableAwayJointDisk.sign E h hv br ho.out s.property (neg s)) detect t (H q L)
    (inverted (VariableAwayFields.j E h) hξ fj odd cp minus (g t) (H q L) (H_f E h t.property))
    m Q ⟨D,power⟩ (fixed t))

#print axioms exclude

end
end EvenOrder

namespace Split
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
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch) (base : Roots p L)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m))
    (shifts : ∀ (a : Roots p L), Shift h br ho.out a.property)
    (tests : ∃ a : Roots p L, TestAt h br ho.out a.property)
    (minus : NoInvertedClasses q (VariableAwayFields.j E h))

include base layers shifts tests minus in
theorem exclude {a b : ℤ} {P P₀ : Option (F B × F B)}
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
  obtain ⟨t,test⟩ := tests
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
    obtain ⟨s,hs⟩ := VariableSplitModels.roots_surjective base ι w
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
      (Shift.map h br ho.out s.property (shifts s) ι))
    (fun s => VariableSplitAssembly.H_fixed h br ho.out (roots s).property)
    m Q ⟨D,power⟩ fixed t
  obtain ⟨n,hn⟩ := result
  exact hit t test n hn

#print axioms exclude

end
end Split

end Proofs.Beal.VariableConductorAxis
