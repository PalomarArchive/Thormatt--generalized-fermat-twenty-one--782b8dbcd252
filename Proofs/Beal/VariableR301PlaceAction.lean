module

public import Proofs.Beal.VariableR301PlaceUniformizer
import Mathlib.Tactic

/-! # Extension of the tame generator to the specified completion -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceAction
open VariableR301PlacePrime VariableR301PlaceOrder VariableR301PlaceTame
open VariableR301GlobalField (tameGal)
open NumberField
open IsDedekindDomain HeightOneSpectrum WithZero UniformSpace
open scoped Pointwise Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

theorem tame_pow : tameGal ^ 42 = 1 := by
  unfold VariableR301GlobalField.tameGal
  rw [←map_pow]
  rw [show (⟨218,29,by decide,by decide⟩ : (ZMod 301)ˣ)^42=1 by decide,map_one]

theorem inertia (y : O) : tameGal • y - y ∈ place.asIdeal := by
  let a := MulSemiringAction.toRingHom Gal(E/ℚ) O tameGal
  have eq : (red.comp a).toIntAlgHom = red.toIntAlgHom := by
    apply (VariableOrbitUnits.generator_primitive 301).integralPowerBasis.algHom_ext
    rw [IsPrimitiveRoot.integralPowerBasis_gen]
    change red (a gen) = red gen
    rw [show a gen = gen^218 from RingOfIntegers.ext VariableR301GlobalField.hs,
      map_pow, red_gen]
    decide
  change tameGal • y - y ∈ RingHom.ker red
  rw [RingHom.mem_ker,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun eq y

theorem stable : tameGal • place.asIdeal = place.asIdeal := by
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : O, tameGal • y = x := ⟨(tameGal)⁻¹ • x,smul_inv_smul _ _⟩
  rw [Ideal.smul_mem_pointwise_smul_iff]
  have e := inertia y
  exact ⟨fun h => sub_add_cancel (tameGal • y) y ▸ place.asIdeal.add_mem e h,
    fun h => sub_sub_cancel (tameGal • y) y ▸ place.asIdeal.sub_mem h e⟩

theorem integral_action (x : O) : place.intValuation (tameGal • x) = place.intValuation x := by
  by_cases h : x=0
  · simp [h]
  have g : tameGal • x ≠ 0 := by
    intro e
    apply h
    rw [←inv_smul_smul (tameGal) x,e,smul_zero]
  have iff (n : ℕ) : place.intValuation (tameGal • x) ≤ exp (-(n:ℤ)) ↔
      place.intValuation x ≤ exp (-(n:ℤ)) := by
    rw [place.intValuation_le_pow_iff_mem,place.intValuation_le_pow_iff_mem]
    have eq : tameGal • place.asIdeal^n = place.asIdeal^n := by rw [smul_pow',stable]
    have t := Ideal.smul_mem_pointwise_smul_iff (a:=tameGal) (S:=place.asIdeal^n) (x:=x)
    rwa [eq] at t
  apply le_antisymm
  · conv_rhs => rw [place.intValuation_eq_exp_neg_multiplicity h]
    exact (iff _).mpr (place.intValuation_eq_exp_neg_multiplicity h).le
  · conv_rhs => rw [place.intValuation_eq_exp_neg_multiplicity g]
    exact (iff _).mp (place.intValuation_eq_exp_neg_multiplicity g).le

theorem field_action (x : E) : place.valuation E (tameGal x) = place.valuation E x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,show tameGal (algebraMap O E a) = algebraMap O E (tameGal • a) from rfl,
    show tameGal (algebraMap O E b) = algebraMap O E (tameGal • b) from rfl]
  simp only [Valuation.map_div,place.valuation_of_algebraMap,integral_action]

abbrev W := WithVal (place.valuation E)
def d : W ≃+* W :=
  (WithVal.equiv _).trans ((tameGal).toRingEquiv.trans (WithVal.equiv _).symm)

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

theorem action (x : E) : σ (ι x) = ι (tameGal x) := by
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

theorem period : σ^42 = 1 := by
  have e (n : ℕ) : Continuous (σ^n : K ≃+* K) ∧
      ∀ y, (σ^n) (ι y) = ι ((tameGal^n) y) := by
    induction n with
    | zero => exact ⟨continuous_id,fun _ => rfl⟩
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact ⟨cont.comp ih.1,fun y => by change σ ((σ^n) (ι y)) = _; rw [ih.2,action]; rfl⟩
  have dense : DenseRange ι := place.denseRange_algebraMap E
  apply DFunLike.ext'
  apply dense.equalizer (e 42).1 continuous_id
  funext y
  rw [Function.comp_apply,(e 42).2,tame_pow]
  rfl

#print axioms action
#print axioms isometry
#print axioms period

end
end Proofs.Beal.VariableR301PlaceAction
