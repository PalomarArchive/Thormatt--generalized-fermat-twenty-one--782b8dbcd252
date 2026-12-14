module

public import Proofs.Beal.VariableConductorDisk
public import Proofs.Beal.VariableConductorPoint
public import Proofs.Beal.VariableWeakDisk
import Mathlib.Tactic

public import Proofs.Beal.VariableAwayResidue

/-! # Simultaneous division on the twisted infinity curves

The test comes from a single polynomial at the untwisted lift. The
same embedding works for each exponent of the conductor.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorAssembly
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableAwayAssembly VariableCover
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L} {j : L →+* L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (r : ℕ)

abbrev curve := real E h hv (constant (D hv) (VariableConductorPoint.scale p q r))
def scalar : E := algebraMap (VariableAwayFields.k E h) E (real E h hv (VariableConductorPoint.scale p q r))
def beta : E := scalar E h hv r * ((1+embed E h hv v)/(1-embed E h hv v))

omit [IsCMField B] in
theorem root : IsPrimitiveRoot (embed E h hv v) p := VariableAwayJointDisk.root E h hv

theorem scale : VariableExceptional.Scale p q (embed E h hv v) (scalar E h hv r) := by
  refine .inr (.inr ⟨q-1+r,?_⟩)
  simp only [scalar,VariableConductorPoint.scale,map_pow,map_mul,map_natCast,map_ofNat]

theorem beta_square :
    beta E h hv r ^ 2 = algebraMap (VariableAwayFields.k E h) E (curve E h hv r) := by
  rw [beta,scalar,real_compat,curve,real_compat,map_constant]
  simp only [map_pow,map_mul,map_div₀,map_add,map_sub,map_one]

theorem beta_neg : VariableAwayFields.j E h (beta E h hv r) = -beta E h hv r := by
  let u := embed E h hv v
  have hu : u ≠ 0 := (root E h hv).ne_zero hp.out.ne_zero
  have n : u ≠ 1 := (root E h hv).ne_one hp.out.one_lt
  have e : (1+u⁻¹)/(1-u⁻¹) = -((1+u)/(1-u)) := by
    have hi : 1-u⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using n)
    field_simp [hi,sub_ne_zero.mpr n.symm]
    ring
  have cj : VariableAwayFields.j E h u = u⁻¹ :=
    VariableAwayFields.embed_conj E h hv (VariableAwayAssembly.root E h)
  change VariableAwayFields.j E h (scalar E h hv r * ((1+u)/(1-u))) =
    -(scalar E h hv r * ((1+u)/(1-u)))
  rw [map_mul,scalar,VariableAwayFields.fixed,map_div₀,map_add,map_sub,map_one,cj,e,mul_neg]

abbrev TestAt (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹) (ho : Odd q) : Prop :=
  (VariableConductorDisk.disk h.ne h.odd ho hw hneg r).Test infinityTarget

variable (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹)

abbrev localCurve := ι q j (VariableConductorDisk.constant h.ne h.odd odd hw hneg r)
abbrev localBeta := incl q L (VariableConductorDisk.disk h.ne h.odd odd hw hneg r).β

theorem sign : f E h hw (beta E h hv r) = localBeta h r odd hw hneg := by
  rw [localBeta,VariableConductorDisk.sign,beta,scalar,real_compat,map_mul,map_div₀,map_add,
    map_sub,map_one,f_embed]
  simp only [VariableConductorPoint.map_scale]

theorem localSquare :
    localBeta h r odd hw hneg ^ 2 = algebraMap (k q j) (T q L) (localCurve h r odd hw hneg) :=
  (VariableConductorDisk.disk h.ne h.odd odd hw hneg r).beta_square
    (VariableConductorDisk.square h.ne h.odd odd hw hneg r)

theorem curve_map :
    baseMap E h hw hneg (curve E h hv r) = localCurve h r odd hw hneg := by
  apply (algebraMap (k q j) (T q L)).injective
  rw [baseMap_apply,← beta_square,map_pow,sign E h hv r odd hw hneg,localSquare]

include odd hw hneg in
theorem nonsquare (y : VariableAwayFields.k E h) : y^2 ≠ curve E h hv r := by
  intro eq
  apply VariableConductorDisk.nonsquare h.ne h.odd odd hw hneg r (baseMap E h hw hneg y)
  rw [← map_pow,eq,curve_map E h hv r odd hw hneg]

open VariableResidue (ev)
open VariableCharacter (shift)
open VariableConductorTwists (eliminant)

include odd hw hneg in
theorem test_of_eliminant {c : VariableAwayResidue.Cert} (hd : q ∣ p-1)
    (hc : c.liftCheck p q .ramified)
    (good : eliminant q (shift q (ev w c.E)) (ev w c.G) ≠ 0) :
    TestAt h r hw hneg odd := by
  let A := VariableAwayDisk.disk h.ne h.odd odd hw hneg .ramified
  let D := VariableConductorDisk.disk h.ne h.odd odd hw hneg r
  obtain ⟨hg,he⟩ := VariableAwayResidue.Cert.residues h.ne h.odd odd hw hneg hc
  obtain ⟨m,hm⟩ := hd
  have hp1 : p = 1 + q*m := by have := hp.out.one_lt; omega
  rw [←hg,←he] at good
  have ne : A.γ ≠ 0 := fun d => A.nonzero (by rw [d,map_zero])
  have ht := VariableConductorTwists.twisted_test (ρ q L) (k:=r) (E':=D.E)
    hp1 ne A.digit D.digit good
  have first : D.transport infinityTarget 0 = ρ q L D.γ := by
    simp [Disk.transport,infinityTarget]
  have total : ∑ i ∈ Finset.range (q/2), D.transport infinityTarget i = ρ q L D.γ := by
    rw [Finset.sum_eq_single 0]
    · exact first
    · intro i _ hi
      simp [Disk.transport,infinityTarget,hi]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by have := hq.out.two_le; omega))).elim
  change D.Test infinityTarget
  rw [Disk.Test,first,total]
  exact ht.2

#print axioms test_of_eliminant

variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

/-- Every specialization has a divided class at the depth of the global
sum. Its signed character is fixed and the local test detects nontriviality. -/
theorem division
    [IsDedekindDomain (Cover q (curve E h hv r))]
    [IsDedekindDomain (Cover q (localCurve h r odd hw hneg))]
    [Fact (Irreducible (branchPoly (localCurve h r odd hw hneg)))]
    (global : VariableConductorPoint.Global hv q a b r P P₀) :
    let D := globalPointClass (real E h hv) global.onCurve.1 /
      globalPointClass (real E h hv) global.onCurve.2
    let χ := signedCharacter q (localBeta h r odd hw hneg) (localSquare h r odd hw hneg)
    ∃ u : ClassGroup (Cover q (localCurve h r odd hw hneg)),
      classMap q (baseMap E h hw hneg) (curve_map E h hv r odd hw hneg) D =
        u^(q^(Branch.ramified.depth q a b) : ℕ) ∧
      powerMap q (H q L) (χ u) = χ u ∧ (TestAt h r hw hneg odd → χ u ≠ 1) := by
  intro D χ
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := VariableConductorDisk.disk h.ne h.odd odd hw hneg r
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv r odd hw hneg
  obtain ⟨t,t₀,r₀,l,pair⟩ := global.common_parameters hg A.onto A.kernel
    (localReal E h hw hneg hv) (ι_injective q j)
    ((baseMap E h hw hneg).comp (real E h hv)) (integral E h hw hneg hv) hd hc hs hr
  obtain ⟨u,eq,hfix,hne⟩ := A.weak_obstruction hg pos (ι_injective q j)
    (VariableConductorDisk.square h.ne h.odd odd hw hneg r) hs hr pair.positive pair.difference
    pair.scalar pair.moments (degree_coprime q L) (H q L) (H_incl q)
  refine ⟨u,?_,hfix,hne⟩
  dsimp only [D]
  rw [map_div,globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point,
    globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point₀,eq]

#print axioms division
#print axioms scale
#print axioms beta_neg
#print axioms curve_map
#print axioms nonsquare

end
end Proofs.Beal.VariableConductorAssembly
