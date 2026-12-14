module

public import Proofs.Beal.VariableJointUnits
public import Proofs.Beal.VariableJointDepth
public import Proofs.Beal.VariableJointDisk
import Mathlib.Tactic

/-! # The diagonal obstruction over several places

At every primitive root the same global class admits a local division
whose character is fixed and nontrivial. At minimum depth these divisions
must lift together, forcing the character there to be inverted as well.
-/

@[expose] public section
namespace Proofs.Beal.VariableJointModels
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableAssembly VariableCover
open VariableJointUnits VariableDetection VariableJointDisk
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] [IsCMField E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] [Algebra (ZMod q) L]
    {j : L →+* L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
variable (h : q < p) (hv : IsPrimitiveRoot v p) (base : Roots p L)
    (neg : ∀ a : Roots p L, j a.val = a.val⁻¹)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m))
    (tests : ∀ a : Roots p L, VariableModels.Tests h a.property (neg a) ho.out)
    (minus : NoInvertedClasses q (VariableFields.j E h))

include base layers tests minus in
theorem exclude {a b : ℤ} {br : Branch} {P P₀ : Option (F B × F B)}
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
    VariableWittDisk.nonsquare h ho.out t.property (neg t) br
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
  let test := fun (t : Roots p L) (u : ClassGroup (Cover q (e t))) =>
    powerMap q (H q L) (χ t u) = χ t u ∧ χ t u ≠ 1
  obtain ⟨m,Q,t,power,fixed,nontrivial⟩ :=
    VariableJointDepth.synchronize q (fun t => classMap q (i t) (hi t) D) test
      (fun t => division E h hv br ho.out t.property (neg t) global (tests t))
  have cp := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have odd := hp.out.odd_of_ne_two (hq.out.two_le.trans_lt h).ne'
  have hξ := (VariableFields.primitive E h).map_of_injective
    (algebraMap (VariableFields.k E h) E).injective
  have fj := VariableFields.fixed E h (VariableFields.r E h)
  have reps := VariableExclusion.representatives (VariableFields.j E h) hξ fj odd
    (VariableJointDisk.root E h hv) (scale E h hv br) (show beta E h hv br = _ from rfl)
    (beta_square E h hv br) (VariableFields.fixed E h) (beta_neg E h hv br)
  have detect := detect_family (VariableFields.j E h) minus (U := fun _ : Roots p L => T q L)
    g (VariableJointUnits.units E h base layers)
  exact nontrivial (VariableExclusion.simultaneous_exclusion
    (l := fun _ : Roots p L => k q j) (U := fun _ : Roots p L => T q L)
    (VariableFields.r E h) (VariableFields.primitive E h) (beta E h hv br)
    (beta_square E h hv br) (VariableFields.degree_coprime E h ho.out)
    (VariableFields.j E h) reps i hi g (fun _ => rfl) b' hb
    (fun s => VariableJointDisk.sign E h hv br ho.out s.property (neg s)) detect t (H q L)
    (inverted (VariableFields.j E h) hξ fj odd cp minus (g t) (H q L) (H_f E h t.property))
    m Q ⟨D,power⟩ fixed)

include hv base layers tests minus in
theorem integer_excluded_of_minus
    (scalarTests : VariableSlope.ScalarTests p q) (cert : VariableMatrix.Certificate p q)
    (norm : NormClasses q B) {a b c : ℤ}
    (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) : a^p+b^p ≠ c^q := by
  intro eq
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨br,P,P₀,global⟩ := choose_points hv hab
    (descent hv h hl scalarTests (VariableFields.minus E h minus) norm
      (VariableMatrix.unit_detection h hl cert) prim eq hc)
  exact exclude E h hv base neg layers tests minus global

#print axioms exclude
#print axioms integer_excluded_of_minus
end
end Proofs.Beal.VariableJointModels
