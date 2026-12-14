module

public import Proofs.Beal.VariableAwayJointUnits
public import Proofs.Beal.VariableJointDepth
public import Proofs.Beal.VariableThreeAssembly
public import Proofs.Beal.VariableThreeExclusion
import Mathlib.Tactic

/-! # One successful local character for the coefficient three

Keep the full tuple for unit detection. All its components have the same
depth, so a single nontrivial fixed character gives the contradiction.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeModels
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableAwayAssembly VariableCover
open VariableAwayJointUnits VariableDetection VariableThreeAssembly
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] [IsCMField E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] [Algebra (ZMod q) L]
    {j : L →+* L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (h3 : q ≠ 3)
    (support : VariableThreeSupport.AtPrime h 3) (hv : IsPrimitiveRoot v p) (base : Roots p L)
    (neg : ∀ a : Roots p L, j a.val = a.val⁻¹)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m))
    (tests : ∀ br : Bool, ∃ a : Roots p L, VariableThreeAssembly.TestAt h br h3 a.property (neg a) ho.out)
    (minus : NoInvertedClasses q (VariableAwayFields.j E h))

include base layers tests minus support in
theorem exclude {br : Bool} {a b : ℤ} {P P₀ : Option (F B × F B)}
    (global : VariableThreePoint.Global hv q a b br P P₀) : False := by
  let _ : Nonempty (Roots p L) := ⟨base⟩
  let d := curve E h hv br
  let e := fun t : Roots p L => localCurve h br h3 ho.out t.property (neg t)
  let i := fun t : Roots p L => baseMap E h t.property (neg t)
  let g := fun t : Roots p L => f E h t.property
  let b' := fun t : Roots p L => localBeta h br h3 ho.out t.property (neg t)
  have hi (t : Roots p L) : i t d = e t := curve_map E h hv br h3 ho.out t.property (neg t)
  have hb (t : Roots p L) : b' t ^ 2 = algebraMap (k q j) (T q L) (e t) :=
    localSquare h br h3 ho.out t.property (neg t)
  have glob : ∀ y, y^2 ≠ d := nonsquare E h hv br h3 ho.out base.property (neg base)
  have loc (t : Roots p L) : ∀ y, y^2 ≠ e t :=
    VariableThreeDisk.nonsquare h.ne h.odd h3 ho.out t.property (neg t) br
  let _ : Fact (Irreducible (branchPoly d)) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : ∀ t, Fact (Irreducible (branchPoly (e t))) :=
    fun t => ⟨irreducible_X_pow_sub_C_of_prime (by decide) (loc t)⟩
  let _ : IsDedekindDomain (Cover q d) :=
    cover_dedekind q (fun hz : d = 0 => glob 0 (by rw [hz]; simp))
  let _ : ∀ t, IsDedekindDomain (Cover q (e t)) :=
    fun t => cover_dedekind q (fun hz : e t = 0 => loc t 0 (by rw [hz]; simp))
  let D := globalPointClass (real E h hv) global.onCurve.1 /
    globalPointClass (real E h hv) global.onCurve.2
  let χ := fun t => signedCharacter q (b' t) (hb t)
  let m := Branch.ramified.depth q a b
  have lift (s : Roots p L) : ∃ u : ClassGroup (Cover q (e s)),
      classMap q (i s) (hi s) D = u^(q^m : ℕ) ∧
      powerMap q (H q L) (χ s u) = χ s u ∧
        (VariableThreeAssembly.TestAt h br h3 s.property (neg s) ho.out → χ s u ≠ 1) :=
    VariableThreeAssembly.division E h hv br h3 ho.out s.property (neg s) global
  choose Q power fixed hit using lift
  obtain ⟨t,test⟩ := tests br
  have nontrivial := hit t test
  have cp := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have odd := hp.out.odd_of_ne_two h.odd.ne'
  have hξ := (VariableAwayFields.primitive E h).map_of_injective
    (algebraMap (VariableAwayFields.k E h) E).injective
  have fj := VariableAwayFields.fixed E h (VariableAwayFields.r E h)
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have reps := VariableThreeExclusion.representatives E h support hξ fj odd
    (VariableThreeAssembly.root E h hv) (scale E h hv br) (decomposed E h hv br)
    (beta_square E h hv br) (VariableAwayFields.fixed E h) (beta_neg E h hv br)
  have detect := detect_family (VariableAwayFields.j E h) minus (U := fun _ : Roots p L => T q L)
    g (VariableAwayJointUnits.units E h base layers)
  exact nontrivial (VariableExclusion.simultaneous_exclusion
    (l := fun _ : Roots p L => k q j) (U := fun _ : Roots p L => T q L)
    (VariableAwayFields.r E h) (VariableAwayFields.primitive E h) (beta E h hv br)
    (beta_square E h hv br) (VariableAwayFields.degree_coprime E h ho.out)
    (VariableAwayFields.j E h) reps i hi g (fun _ => rfl) b' hb
    (fun s => VariableThreeAssembly.sign E h hv br h3 ho.out s.property (neg s)) detect t (H q L)
    (inverted (VariableAwayFields.j E h) hξ fj odd cp minus (g t) (H q L) (H_f E h t.property))
    m Q ⟨D,power⟩ (fixed t))

#print axioms exclude

end
end Proofs.Beal.VariableThreeModels
