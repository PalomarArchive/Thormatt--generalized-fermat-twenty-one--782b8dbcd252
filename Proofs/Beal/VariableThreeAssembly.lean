module

public import Proofs.Beal.VariableThreeDisk
public import Proofs.Beal.VariableThreePoint
public import Proofs.Beal.VariableWeakDisk
import Mathlib.Tactic

/-! # Specialization and division on the coefficient three curves

The two possible powers of the conductor give two ordinate scales.
Each equals three times a scale already handled away from three.
The same pair of points specializes at all residue embeddings.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeAssembly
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
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)

variable (e : Bool)

abbrev curve := real E h hv (constant (D hv) (VariableThreePoint.scale p q e))
def scalar : E := algebraMap (VariableAwayFields.k E h) E (real E h hv (VariableThreePoint.scale p q e))
def beta : E := scalar E h hv e * ((1+embed E h hv v)/(1-embed E h hv v))

omit [IsCMField B] in
theorem root : IsPrimitiveRoot (embed E h hv v) p := VariableAwayJointDisk.root E h hv

def factor (p q : ℕ) (e : Bool) : E :=
  if e then 2^(q-1)*(p:E)^(q-1) else (p:E)^(VariableRealUnit.scale p q)/2

omit [IsCMField B] in
theorem scale : VariableExceptional.Scale p q (embed E h hv v) (factor E p q e) := by
  cases e
  · exact .inr (.inl ⟨VariableRealUnit.scale p q,rfl⟩)
  · exact .inr (.inr ⟨q-1,rfl⟩)

theorem decomposed : beta E h hv e = ((3:ℕ):E)*factor E p q e *
    ((1+embed E h hv v)/(1-embed E h hv v)) := by
  unfold beta scalar
  cases e <;> simp only [VariableThreePoint.scale,factor,Bool.false_eq_true,
    ite_false,ite_true,map_ofNat,map_natCast,map_div₀,map_mul,map_pow,Nat.cast_ofNat] <;> ring

theorem beta_square :
    beta E h hv e ^ 2 = algebraMap (VariableAwayFields.k E h) E (curve E h hv e) := by
  rw [beta,scalar,real_compat,curve,real_compat,map_constant]
  cases e <;> simp [VariableThreePoint.scale,map_div₀]

theorem beta_neg : VariableAwayFields.j E h (beta E h hv e) = -beta E h hv e := by
  let u := embed E h hv v
  have hu : u ≠ 0 := (root E h hv).ne_zero hp.out.ne_zero
  have n : u ≠ 1 := (root E h hv).ne_one hp.out.one_lt
  have inv : (1+u⁻¹)/(1-u⁻¹) = -((1+u)/(1-u)) := by
    have hi : 1-u⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using n)
    field_simp [hi,sub_ne_zero.mpr n.symm]
    ring
  have cj : VariableAwayFields.j E h u = u⁻¹ :=
    VariableAwayFields.embed_conj E h hv (VariableAwayAssembly.root E h)
  change VariableAwayFields.j E h (scalar E h hv e * ((1+u)/(1-u))) =
    -(scalar E h hv e * ((1+u)/(1-u)))
  rw [map_mul,scalar,VariableAwayFields.fixed,map_div₀,map_add,map_sub,map_one,cj,inv,mul_neg]

variable (h3 : q ≠ 3)

abbrev TestAt (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹) (ho : Odd q) : Prop :=
  (VariableThreeDisk.disk h.ne h.odd h3 ho hw hneg e).Test infinityTarget

variable (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹)

abbrev localCurve := ι q j (VariableThreeDisk.constant h.ne h.odd h3 odd hw hneg e)
abbrev localBeta := incl q L (VariableThreeDisk.disk h.ne h.odd h3 odd hw hneg e).β

theorem sign : f E h hw (beta E h hv e) = localBeta h e h3 odd hw hneg := by
  rw [localBeta,VariableThreeDisk.sign,beta,scalar,real_compat,map_mul,map_div₀,map_add,
    map_sub,map_one,f_embed]
  cases e <;> simp only [VariableThreePoint.scale,VariableThreeDisk.scale,Bool.false_eq_true,
    ite_false,ite_true,map_mul,map_pow,map_div₀,map_natCast,map_ofNat]

theorem localSquare :
    localBeta h e h3 odd hw hneg ^ 2 = algebraMap (k q j) (T q L) (localCurve h e h3 odd hw hneg) :=
  (VariableThreeDisk.disk h.ne h.odd h3 odd hw hneg e).beta_square
    (VariableThreeDisk.square h.ne h.odd h3 odd hw hneg e)

theorem curve_map :
    baseMap E h hw hneg (curve E h hv e) = localCurve h e h3 odd hw hneg := by
  apply (algebraMap (k q j) (T q L)).injective
  rw [baseMap_apply,← beta_square,map_pow,sign E h hv e h3 odd hw hneg,localSquare]

include h3 odd hw hneg in
theorem nonsquare (y : VariableAwayFields.k E h) : y^2 ≠ curve E h hv e := by
  intro eq
  apply VariableThreeDisk.nonsquare h.ne h.odd h3 odd hw hneg e (baseMap E h hw hneg y)
  rw [← map_pow,eq,curve_map E h hv e h3 odd hw hneg]

variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

/-- Every specialization has a divided class at the depth of the global
sum. Its signed character is fixed and the local test detects nontriviality. -/
theorem division
    [IsDedekindDomain (Cover q (curve E h hv e))]
    [IsDedekindDomain (Cover q (localCurve h e h3 odd hw hneg))]
    [Fact (Irreducible (branchPoly (localCurve h e h3 odd hw hneg)))]
    (global : VariableThreePoint.Global hv q a b e P P₀) :
    let D := globalPointClass (real E h hv) global.onCurve.1 /
      globalPointClass (real E h hv) global.onCurve.2
    let χ := signedCharacter q (localBeta h e h3 odd hw hneg) (localSquare h e h3 odd hw hneg)
    ∃ u : ClassGroup (Cover q (localCurve h e h3 odd hw hneg)),
      classMap q (baseMap E h hw hneg) (curve_map E h hv e h3 odd hw hneg) D =
        u^(q^(Branch.ramified.depth q a b) : ℕ) ∧
      powerMap q (H q L) (χ u) = χ u ∧ (TestAt h e h3 hw hneg odd → χ u ≠ 1) := by
  intro D χ
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := VariableThreeDisk.disk h.ne h.odd h3 odd hw hneg e
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv e h3 odd hw hneg
  obtain ⟨t,t₀,r,l,pair⟩ := global.common_parameters hg A.onto A.kernel
    (localReal E h hw hneg hv) (ι_injective q j)
    ((baseMap E h hw hneg).comp (real E h hv)) (integral E h hw hneg hv) hd hc hs hr
  obtain ⟨u,eq,hfix,hne⟩ := A.weak_obstruction hg pos (ι_injective q j)
    (VariableThreeDisk.square h.ne h.odd h3 odd hw hneg e) hs hr pair.positive pair.difference
    pair.scalar pair.moments (degree_coprime q L) (H q L) (H_incl q)
  refine ⟨u,?_,hfix,hne⟩
  dsimp only [D]
  rw [map_div,globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point,
    globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point₀,eq]

#print axioms decomposed
#print axioms division
#print axioms scale
#print axioms beta_neg
#print axioms curve_map
#print axioms nonsquare

end
end Proofs.Beal.VariableThreeAssembly
