module

public import Proofs.Beal.VariableSplitPlaceUniformizer
public import Proofs.Beal.VariableSplitFixedPrime
import Mathlib.Tactic

/-! # Extension of the tame generator to the specified completion -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceAction
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceOrder VariableSplitPlaceTame
open VariableSplitComplement VariableSplitFixedPrime NumberField
open IsDedekindDomain HeightOneSpectrum WithZero UniformSpace
open scoped Pointwise Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

theorem stable : δ E • place.asIdeal = place.asIdeal := by
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : O, δ E • y = x := ⟨(δ E)⁻¹ • x,smul_inv_smul _ _⟩
  rw [Ideal.smul_mem_pointwise_smul_iff]
  have e := delta_inertia place.asIdeal above y
  exact ⟨fun h => sub_add_cancel (δ E • y) y ▸ place.asIdeal.add_mem e h,
    fun h => sub_sub_cancel (δ E • y) y ▸ place.asIdeal.sub_mem h e⟩

theorem integral_action (x : O) : place.intValuation (δ E • x) = place.intValuation x := by
  by_cases h : x=0
  · simp [h]
  have g : δ E • x ≠ 0 := by
    intro e
    apply h
    rw [←inv_smul_smul (δ E) x,e,smul_zero]
  have iff (n : ℕ) : place.intValuation (δ E • x) ≤ exp (-(n:ℤ)) ↔
      place.intValuation x ≤ exp (-(n:ℤ)) := by
    rw [place.intValuation_le_pow_iff_mem,place.intValuation_le_pow_iff_mem]
    have eq : δ E • place.asIdeal^n = place.asIdeal^n := by rw [smul_pow',stable]
    have t := Ideal.smul_mem_pointwise_smul_iff (a:=δ E) (S:=place.asIdeal^n) (x:=x)
    rwa [eq] at t
  apply le_antisymm
  · conv_rhs => rw [place.intValuation_eq_exp_neg_multiplicity h]
    exact (iff _).mpr (place.intValuation_eq_exp_neg_multiplicity h).le
  · conv_rhs => rw [place.intValuation_eq_exp_neg_multiplicity g]
    exact (iff _).mp (place.intValuation_eq_exp_neg_multiplicity g).le

theorem field_action (x : E) : place.valuation E (δ E x) = place.valuation E x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,show δ E (algebraMap O E a) = algebraMap O E (δ E • a) from rfl,
    show δ E (algebraMap O E b) = algebraMap O E (δ E • b) from rfl]
  simp only [Valuation.map_div,place.valuation_of_algebraMap,integral_action]

abbrev W := WithVal (place.valuation E)
def d : W ≃+* W :=
  (WithVal.equiv _).trans ((δ E).toRingEquiv.trans (WithVal.equiv _).symm)

theorem continuous_of_fixed (f : W ≃+* W) (e : ∀ x, Valued.v (f x) = Valued.v x) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero]
  apply (Valued.hasBasis_nhds_zero W ℤᵐ⁰).tendsto_right_iff.mpr
  intro i _
  filter_upwards [(Valued.hasBasis_nhds_zero W ℤᵐ⁰).mem_of_mem (i:=i) trivial] with x hx
  change Valued.v.restrict (f x) < i.val
  rwa [Valued.v.restrict_inj.mpr (e x)]

theorem dc : Continuous d := continuous_of_fixed d (fun x => field_action x.ofVal)
theorem dic : Continuous d.symm := continuous_of_fixed d.symm (fun x => by
  have e : Valued.v (d (d.symm x)) = Valued.v (d.symm x) := field_action (d.symm x).ofVal
  rw [d.apply_symm_apply] at e
  exact e.symm)

def σ : K ≃+* K := (adicCompletion.equiv E place).trans
  ((Completion.mapRingEquiv d dc dic).trans (adicCompletion.equiv E place).symm)

theorem action (x : E) : σ (ι x) = ι (δ E x) := by
  apply (adicCompletion.equiv E place).injective
  exact Completion.mapRingHom_coe dc (WithVal.toVal _ x)

theorem cont : Continuous σ :=
  (adicCompletion.continuous_ofCompletion E place).comp
    ((Completion.continuous_map (f:=d)).comp (adicCompletion.continuous_toCompletion E place))

open WithZeroTopology in
theorem isometry (x : K) : V (σ x) = V x := by
  have dense : DenseRange ι := place.denseRange_algebraMap E
  have c : Continuous V.restrict := Valued.continuous_valuation
  apply V.restrict_inj.mp
  apply congrFun (dense.equalizer (c.comp cont) c _) x
  funext y
  simp only [Function.comp_apply,action,V.restrict_inj,v_field,field_action]

theorem period : σ^28 = 1 := by
  have e (n : ℕ) : Continuous (σ^n : K ≃+* K) ∧
      ∀ y, (σ^n) (ι y) = ι ((δ E^n) y) := by
    induction n with
    | zero => exact ⟨continuous_id,fun _ => rfl⟩
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact ⟨cont.comp ih.1,fun y => by change σ ((σ^n) (ι y)) = _; rw [ih.2,action]; rfl⟩
  have dense : DenseRange ι := place.denseRange_algebraMap E
  apply DFunLike.ext'
  apply dense.equalizer (e 28).1 continuous_id
  funext y
  rw [Function.comp_apply,(e 28).2,←delta_order E,pow_orderOf_eq_one]
  rfl

#print axioms action
#print axioms isometry
#print axioms period

end
end Proofs.Beal.VariableSplitPlaceAction
