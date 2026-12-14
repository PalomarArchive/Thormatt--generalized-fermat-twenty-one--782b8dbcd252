module

public import Proofs.Beal.NinetySevenRotation
public import Proofs.Beal.SeventeenOcticPrimitives
public import Proofs.Beal.SeventeenReductionCharts
public import Mathlib.RingTheory.WittVector.Complete
import all Proofs.Beal.NinetySevenRotation
import Mathlib.Tactic

/-! # Integral logarithm coordinates on the three conductor-97 curves -/

@[expose] public section
namespace Proofs.Beal.NinetySevenLocalDivision
open NinetySevenRotation SeventeenDiskPrimitives PowerSeries Filter
open scoped Topology
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

abbrev frob := iterateFrobenius Residue 5 48
def realResidue := frob.eqLocusField (RingHom.id Residue)
abbrev O := WittVector 5 realResidue
abbrev red : O →+* realResidue := WittVector.constantCoeff
abbrev includeInteger : O →+* Integers := WittVector.map realResidue.subtype
abbrev toAmbient : O →+* Ambient :=
  ((AdjoinRoot.of phi).comp (algebraMap Integers Unramified)).comp includeInteger

theorem include_injective : Function.Injective includeInteger :=
  WittVector.map_injective _ realResidue.subtype_injective

instance : CharZero O := show CharZero O from includeInteger.charZero

private theorem period (n : ℕ) : residueRoot^(n%97)=residueRoot^n := by
  rw [residue_primitive.eq_orderOf,pow_mod_orderOf]

private theorem frob_residue : frob residueRoot=residueRoot^96 := by
  change residueRoot^(5^48)=residueRoot^96
  rw [←period (5^48)]
  rfl

def integralTrace := liftRoot + liftRoot^96

theorem trace_fixed : WittVector.map frob integralTrace=integralTrace := by
  have first : WittVector.map frob liftRoot=liftRoot^96 := by
    unfold liftRoot
    rw [WittVector.map_teichmuller,frob_residue,map_pow]
  have second : (liftRoot^96)^96=liftRoot := by
    rw [←pow_mul,show 96*96=97*95+1 by decide,pow_add,pow_mul,lift_primitive.pow_eq_one]
    simp
  rw [integralTrace,map_add,map_pow,first,second,add_comm]

/-- Coefficientwise descent of the actual cyclotomic trace through the Witt map. -/
def trace : O := WittVector.mk 5 (fun n => ⟨integralTrace.coeff n,
  (congrArg (fun w : Integers => w.coeff n) trace_fixed : _)⟩)

theorem include_trace : includeInteger trace=integralTrace := by ext; rfl

theorem ambient_trace : toAmbient trace=traceZ := by
  have inv : z^96=z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ,z_primitive.pow_eq_one])
  change AdjoinRoot.of phi (algebraMap Integers Unramified (includeInteger trace))=_
  rw [include_trace,integralTrace,map_add,map_add,map_pow,map_pow]
  exact congrArg (z+·) inv

def d : O := 2-trace

private theorem residue_ne_zero : residueRoot ≠ 0 := residue_primitive.ne_zero (by decide : 97≠0)
private theorem residue_ne_one : residueRoot ≠ 1 := residue_primitive.ne_one (by decide)
private theorem residue_ne_neg_one : residueRoot ≠ -1 := by
  intro h
  have bad := residue_primitive.pow_eq_one
  rw [h] at bad
  norm_num at bad
  exact (by decide : ¬ 5 ∣ 2) ((CharP.cast_eq_zero_iff Residue 5 2).mp (by linear_combination -bad))

private theorem red_trace : (red trace : Residue)=residueRoot+residueRoot⁻¹ := by
  have inv : residueRoot^96=residueRoot⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ,residue_primitive.pow_eq_one])
  change WittVector.constantCoeff integralTrace=_
  rw [integralTrace,map_add,map_pow]
  change residueRoot+residueRoot^96=_
  rw [inv]

theorem d_unit : IsUnit d := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  intro h
  have hz : 2-(residueRoot+residueRoot⁻¹)=0 := by
    have eqn : (red d : Residue)=0 := congrArg Subtype.val h
    change realResidue.subtype (red (2-trace))=0 at eqn
    simpa only [map_sub,map_ofNat,show realResidue.subtype (red trace)=_ from red_trace] using eqn
  have sq : (residueRoot-1)^2=0 := by
    field_simp [residue_ne_zero] at hz
    linear_combination -hz
  exact residue_ne_one (sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp sq))

theorem nat_unit (n : ℕ) (hn : ¬5∣n) : IsUnit (n:O) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change red (n:O) ≠ 0
  rw [map_natCast]
  exact mt (CharP.cast_eq_zero_iff realResidue 5 n).mp hn

def scaleInteger : Branch → O
  | .evenBase => d^3 * (↑((nat_unit 2 (by decide)).unit⁻¹) : O)
  | .oddUnramified => 97 * (↑((nat_unit 2 (by decide)).unit⁻¹) : O)
  | .oddRamified => 16*97^4

def curveConstant (b : Branch) := scaleInteger b ^ 2 * (d-4) * ↑d_unit.unit⁻¹

private theorem mapped_inv {k : Type*} [Field k] (f : O →+* k) {a : O} (u : IsUnit a) :
    f (↑u.unit⁻¹ : O) = (f a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  calc
    _ = f ((↑u.unit⁻¹ : O) * ↑u.unit) := by rw [map_mul,u.unit_spec]
    _ = 1 := by rw [Units.inv_mul,map_one]

theorem maps_constant (b : Branch) :
    toAmbient (curveConstant b)=(realParameter b : Ambient) := by
  have hd : toAmbient d=(realDelta:Ambient) := by simp only [d,map_sub,map_ofNat,ambient_trace]; rfl
  have hs : toAmbient (scaleInteger b)=realBase.subtype (branchScale realDelta b) := by
    cases b
    · change toAmbient (d^3 * _)=(realDelta:Ambient)^3/2
      rw [map_mul,map_pow,hd,mapped_inv,map_natCast,div_eq_mul_inv]
      norm_num
    · change toAmbient (97 * _)=(97:Ambient)/2
      rw [map_mul,mapped_inv,map_ofNat,map_natCast,div_eq_mul_inv]
      norm_num
    · change toAmbient (16*97^4)=16*(97:Ambient)^4
      rw [map_mul,map_pow,map_ofNat,map_ofNat]
  change toAmbient (scaleInteger b ^ 2 * (d-4) * _) =
    (realBase.subtype (branchScale realDelta b))^2 * (((realDelta:Ambient)-4)/(realDelta:Ambient))
  rw [map_mul,map_mul,map_pow,map_sub,map_ofNat,mapped_inv,hs,hd,div_eq_mul_inv,mul_assoc]

def center (b : Branch) : O := (-curveConstant b)^(5^47)

private theorem residue_cycle (v : realResidue) : v^(5^48)=v := Subtype.ext v.property

/-- The sample coordinates each have dimension 48 over the prime residue field. -/
theorem residue_card : Nat.card realResidue=5^48 := by
  classical
  let k := GaloisField 5 48
  have cardK : Nat.card k=5^48 := GaloisField.card 5 48 (by decide)
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=ZMod 5) (K:=k) (L:=Residue)
    (by rw [GaloisField.finrank 5 (by decide : 48≠0),GaloisField.finrank 5 (by decide : 96≠0)]; decide)
  let into (x : k) : realResidue := ⟨i x,by
    change (i x)^(5^48)=i x
    let _ : Fintype k := Fintype.ofFinite k
    rw [←map_pow,←cardK,Nat.card_eq_fintype_card,FiniteField.pow_card]⟩
  apply le_antisymm
  swap
  · rw [←cardK]
    exact Nat.card_le_card_of_injective into (fun _ _ h => i.injective (congrArg Subtype.val h))
  let _ : Fintype realResidue := Fintype.ofFinite _
  have upper := Polynomial.card_le_degree_of_subset_roots (R:=realResidue)
    (p:=Polynomial.X^(5^48)-Polynomial.X) (Z:=Finset.univ) (fun v _ => by
      rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero (by decide : 1<5^48))]
      simp only [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
        residue_cycle,sub_self])
  simpa only [Finset.card_univ,Fintype.card_eq_nat_card,
    Polynomial.natDegree_X_pow_sub_X (by decide : 1<5^48)] using upper

theorem center_reduces (b : Branch) : red (center b)^5= -red (curveConstant b) := by
  rw [center,map_pow,map_neg,←pow_mul,←pow_succ,residue_cycle]

def fiveIdeal : Ideal O := Ideal.span {(5:O)}
noncomputable scoped instance : WithIdeal O := ⟨fiveIdeal⟩
noncomputable scoped instance : WithIdeal realResidue := ⟨⊥⟩

private instance : CompleteSpace O :=
  ((IsAdic.isAdicComplete_iff (I:=fiveIdeal) rfl).mp WittVector.isAdicCompleteIdealSpanP).1
private instance : T2Space O :=
  ((IsAdic.isAdicComplete_iff (I:=fiveIdeal) rfl).mp WittVector.isAdicCompleteIdealSpanP).2
private instance : T2Space realResidue :=
  (IsAdic.isHausdorff_iff (I:=(⊥:Ideal realResidue)) rfl).mp inferInstance

private theorem red_continuous : Continuous red := by
  apply (WithIdeal.uniformContinuous_of_map_le (f:=red) ?_).continuous
  change (Ideal.span {(5:O)}).map red ≤ ⊥
  rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have h5 : (5:realResidue)=0 := CharP.cast_eq_zero realResidue 5
  simp [h5]

private theorem adic_basis (U : Set O) (hu : U∈𝓝 (0:O)) :
    ∃ n : ℕ, ∀ a : O, 5^n ∣ a → a∈U := by
  obtain ⟨n,_,hn⟩ := fiveIdeal.hasBasis_nhds_zero_adic.mem_iff.mp hu
  exact ⟨n,fun a ha => hn (by simpa [fiveIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using ha)⟩

/-- The actual Witt ring of the real residue field supports convergent
integrals on the full closed unit disk, including every sample parameter. -/
theorem disk_values (b : Branch) :
    ∃ (S G : O⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C (center b)*X^2)^5+C (curveConstant b)*X^10 ∧
      ∀ (m : ℕ) (u : O),
        red (A.value m u)=(if m=0 then (red u)^3/3-red (center b)*(red u)^5/2 else 0) ∧
        red (L.value m u)=(if m=0 then red u-(red (center b))^2*(red u)^5 else red u) := by
  have ideal : center b^5+curveConstant b∈fiveIdeal := by
    apply (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr
    change red (center b^5+curveConstant b)=0
    rw [map_add,map_pow,center_reduces,neg_add_cancel]
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp ideal
  exact disk_primitive_values red red_continuous nat_unit adic_basis _ v _ hv.symm

open SeventeenCurveDescent SeventeenCurveLocalization

/-- A signed square root on the analytic disk gives the affine point in the
actual (smaller) curve group. Transport to the rotation field computes exactly
the sampled ratio, including its sign. -/
theorem sample_point (b : Branch) {T S : realBase} (unitT : T ≠ 0)
    (square : S^2=(1+(-realParameter b)^(5^47)*T^2)^5+realParameter b*T^10) :
    let X := (-realParameter b)^(5^47)+T⁻¹^2
    let Y := S/T^5
    ∃ (hc : X^5=Y^2-realParameter b) (v : Ambientˣ),
      (v:Ambient)=(realBase.subtype S-beta b*(realBase.subtype T)^5)/
        (realBase.subtype S+beta b*(realBase.subtype T)^5) ∧
      character b (extend b (Additive.ofMul (pointIdealClass X Y hc))) =
        Additive.ofMul (QuotientGroup.mk' (fifthPowers Ambient) v) := by
  let x := (-realParameter b)^(5^47)
  let X := x+T⁻¹^2
  let Y := S/T^5
  have hc : X^5=Y^2-realParameter b := by
    dsimp only [X,Y]
    change S^2=(1+x*T^2)^5+realParameter b*T^10 at square
    field_simp [unitT]
    linear_combination -square
  have hi : (inclusion X)^5=(inclusion Y)^2-parameter b := by
    rw [←map_pow,←map_pow,←parameter_maps,←map_sub,hc]
  obtain ⟨v,ratio,hv⟩ := point_character b (inclusion X) (inclusion Y) hi
  refine ⟨hc,v,?_,?_⟩
  · rw [ratio]
    change (realBase.subtype Y - beta b)/(realBase.subtype Y + beta b)=_
    simp only [Y,map_div₀,map_pow]
    have hn : realBase.subtype T ≠ 0 := (map_ne_zero _).mpr unitT
    rw [div_sub',div_add',div_div_div_cancel_right₀]
    · rw [mul_comm (realBase.subtype T ^ 5)]
    all_goals exact pow_ne_zero 5 hn
  · have maps := point_class_map inclusion (parameter_maps b) X Y hc _ _ hi rfl rfl
    change character b (Additive.ofMul (classMap inclusion (parameter_maps b) (pointIdealClass X Y hc)))=_
    rw [maps]
    exact hv

local instance : ContinuousSMul ℤ_[5] ℚ_[5] where
  continuous_smul := show Continuous (fun v : ℤ_[5] × ℚ_[5] => (v.1:ℚ_[5])*v.2) from
    (continuous_subtype_val.comp continuous_fst).mul continuous_snd

def lattice : (Fin 96 → ℤ_[5]) →ₗ[ℤ_[5]] (Fin 96 → ℚ_[5]) :=
  LinearMap.pi fun i => (Algebra.linearMap ℤ_[5] ℚ_[5]).comp (LinearMap.proj i)

/-- Exact interpolation in the sample field. The analytic inputs are explicit:
a compact group topology, the two logarithm coordinates with torsion kernel,
and their values at the actual divisor and the 96 chosen curve classes. -/
theorem division_from_integrals (b : Branch)
    [TopologicalSpace (RealGroup b)] [CompactSpace (RealGroup b)]
    (logarithm : RealGroup b →+ (Fin 96 → ℚ_[5])) (cont : Continuous logarithm)
    (torsion : ∀ P, logarithm P=0 → IsOfFinAddOrder P)
    (samples : Fin 96 → RealGroup b) (P : RealGroup b) (m : ℕ)
    (A : Matrix (Fin 96) (Fin 96) ℤ_[5]) (v : Fin 96 → ℤ_[5]) (weights : Fin 96 → ℕ)
    (columns : ∀ j, logarithm (samples j)=lattice (fun i => A i j))
    (rank : (A.map (PadicInt.toZMod (p:=5))).det ≠ 0)
    (residue : ∀ i, PadicInt.toZMod (v i)=PadicInt.toZMod (A.mulVec (fun j => (weights j : ℤ_[5])) i))
    (divided : logarithm P=(5^m : ℕ) • lattice v) :
    ∃ Q : RealGroup b, (5^m : ℕ) • Q=P ∧
      character b (extend b Q)=∑ j, weights j • character b (extend b (samples j)) := by
  let chi := (character b).comp (extend b)
  obtain ⟨U,reading,characterU⟩ := SeventeenLocalInterpolation.exact_sample (V:=Values) logarithm cont chi
    character_exponent lattice A samples columns v weights rank residue
  have equal : logarithm P=(5^m : ℕ) • logarithm U := by rw [reading]; exact divided
  obtain ⟨Q,eqn,same⟩ := real_correct_division b P U m
    (torsion _ (by rw [map_sub,map_nsmul,equal,sub_self]))
  exact ⟨Q,eqn,same.trans characterU⟩

end
end Proofs.Beal.NinetySevenLocalDivision
