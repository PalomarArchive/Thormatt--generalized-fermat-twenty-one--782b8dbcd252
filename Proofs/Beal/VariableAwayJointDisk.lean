module

public import Proofs.Beal.VariablePointFamily
public import Proofs.Beal.VariableAwayAssembly
public import Proofs.Beal.VariableAwayDisk
public import Proofs.Beal.VariableAwayNumerators
import Mathlib.Tactic

/-! # Specializing the same divisor in both prime orders

At each compatible residue root the two global point classes specialize
to classes whose quotient admits local division. The tangent tests use the
same prime-field scale and the same three branches in either prime order.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwayJointDisk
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
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)

/-- Tests for the three local branches at a primitive residue root. -/
def Tests (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹) (ho : Odd q) : Prop :=
  ∀ (br : Branch) (δ : K j), (δ : L) = 2 - (w^q+(w^q)⁻¹) →
    (VariableAwayDisk.disk h.ne h.odd ho hw hneg br).Test
      (br.target (q/2) δ (π q j (VariableAwayDisk.origin h.ne h.odd ho hw hneg br)))

abbrev curve := real E h hv (constant (D hv) (br.scale p q (D hv)))
def scalar : E := algebraMap (VariableAwayFields.k E h) E (real E h hv (br.scale p q (D hv)))
def beta : E := scalar E h hv br * ((1+embed E h hv v)/(1-embed E h hv v))

omit [IsCMField B] in
theorem root : IsPrimitiveRoot (embed E h hv v) p := hv.map_of_injective (embed E h hv).injective

theorem scale : VariableExceptional.Scale p q (embed E h hv v) (scalar E h hv br) := by
  have e : algebraMap (VariableAwayFields.k E h) E (real E h hv (D hv)) =
      2-(embed E h hv v+(embed E h hv v)⁻¹) := by
    rw [real_compat,map_D,map_sub,map_add,map_ofNat,map_inv₀]
  cases br with
  | axis =>
    refine .inl ⟨(q-1)/2+1,?_⟩
    simp only [scalar,Branch.scale,map_div₀,map_pow,map_ofNat,e]
  | unramified =>
    refine .inr (.inl ⟨VariableRealUnit.scale p q,?_⟩)
    simp only [scalar,Branch.scale,map_div₀,map_pow,map_ofNat,map_natCast]
  | ramified =>
    refine .inr (.inr ⟨q-1,?_⟩)
    simp only [scalar,Branch.scale,map_mul,map_pow,map_ofNat,map_natCast]

theorem beta_square :
    beta E h hv br ^ 2 = algebraMap (VariableAwayFields.k E h) E (curve E h hv br) := by
  rw [beta,scalar,real_compat,curve,real_compat,map_constant]
  simp only [map_pow,map_mul,map_div₀,map_add,map_sub,map_one]

theorem beta_neg : VariableAwayFields.j E h (beta E h hv br) = -beta E h hv br := by
  let u := embed E h hv v
  have hu : u ≠ 0 := (root E h hv).ne_zero hp.out.ne_zero
  have n : u ≠ 1 := (root E h hv).ne_one hp.out.one_lt
  have e : (1+u⁻¹)/(1-u⁻¹) = -((1+u)/(1-u)) := by
    have hi : 1-u⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using n)
    field_simp [hi,sub_ne_zero.mpr n.symm]
    ring
  have cj : VariableAwayFields.j E h u = u⁻¹ :=
    VariableAwayFields.embed_conj E h hv (VariableAwayAssembly.root E h)
  change VariableAwayFields.j E h (scalar E h hv br * ((1+u)/(1-u))) =
    -(scalar E h hv br * ((1+u)/(1-u)))
  rw [map_mul,scalar,VariableAwayFields.fixed,map_div₀,map_add,map_sub,map_one,cj,e,mul_neg]

variable (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹)

abbrev localCurve := ι q j (VariableAwayDisk.constant h.ne h.odd odd hw hneg br)
abbrev localBeta := incl q L (VariableAwayDisk.disk h.ne h.odd odd hw hneg br).β

theorem sign : f E h hw (beta E h hv br) = localBeta h br odd hw hneg := by
  have he : f E h hw (embed E h hv (algebraMap (F B) B (D hv))) =
      2 - ((Z q w)^q + ((Z q w)^q)⁻¹) := by
    rw [map_D,map_sub,map_ofNat,map_add,map_inv₀,map_sub,map_ofNat,map_add,map_inv₀,f_embed]
  rw [localBeta,VariableAwayDisk.sign,beta,scalar,real_compat,map_mul,map_div₀,map_add,map_sub,
    map_one,f_embed]
  cases br <;> simp only [Branch.scale,map_div₀,map_pow,map_mul,map_ofNat,map_natCast,he]

theorem localSquare :
    localBeta h br odd hw hneg ^ 2 = algebraMap (k q j) (T q L) (localCurve h br odd hw hneg) :=
  (VariableAwayDisk.disk h.ne h.odd odd hw hneg br).beta_square (VariableAwayDisk.square h.ne h.odd odd hw hneg br)

theorem curve_map :
    baseMap E h hw hneg (curve E h hv br) = localCurve h br odd hw hneg := by
  apply (algebraMap (k q j) (T q L)).injective
  rw [baseMap_apply,← beta_square,map_pow,sign E h hv br odd hw hneg,localSquare]

include odd hw hneg in
theorem nonsquare (y : VariableAwayFields.k E h) : y^2 ≠ curve E h hv br := by
  intro eq
  apply VariableAwayDisk.nonsquare h.ne h.odd odd hw hneg br (baseMap E h hw hneg y)
  rw [← map_pow,eq,curve_map E h hv br odd hw hneg]

variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

/-- Each local quotient of point classes divides to some depth. Its final
value is fixed by inversion on the tame root and has nontrivial character. -/
theorem division
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve h br odd hw hneg))]
    [Fact (Irreducible (branchPoly (localCurve h br odd hw hneg)))]
    (global : Global hv q a b br P P₀) (test : VariableAwayJointDisk.Tests h hw hneg odd) :
    let D := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    let χ := signedCharacter q (localBeta h br odd hw hneg) (localSquare h br odd hw hneg)
    ∃ (m : ℕ) (u : ClassGroup (Cover q (localCurve h br odd hw hneg))),
      classMap q (baseMap E h hw hneg) (curve_map E h hv br odd hw hneg) D = u^(q^m : ℕ) ∧
      powerMap q (H q L) (χ u) = χ u ∧ χ u ≠ 1 := by
  intro D χ
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := VariableAwayDisk.disk h.ne h.odd odd hw hneg br
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv br odd hw hneg
  obtain ⟨t,t₀,r,m,l,pair⟩ := global.away_parameters hg pos h.ne A.onto A.kernel
    (localReal E h hw hneg hv) (ι_injective q j)
    ((baseMap E h hw hneg).comp (real E h hv)) (integral E h hw hneg hv) hd hc hs hr
  obtain ⟨u,eq,hfix,hne⟩ := A.obstruction hg pos (ι_injective q j)
    (VariableAwayDisk.square h.ne h.odd odd hw hneg br) hs hr pair.positive pair.difference pair.scalar
    pair.moments (test br _ (delta_residue E h hw hneg hv)) (degree_coprime q L)
    (H q L) (H_incl q)
  refine ⟨m,u,?_,hfix,hne⟩
  dsimp only [D]
  rw [map_div,globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point,
    globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point₀,eq]

#print axioms division
#print axioms scale
#print axioms beta_neg
#print axioms curve_map
#print axioms nonsquare

end
end Proofs.Beal.VariableAwayJointDisk
