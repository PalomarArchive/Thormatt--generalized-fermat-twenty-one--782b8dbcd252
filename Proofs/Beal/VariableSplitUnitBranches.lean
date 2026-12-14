module

public import Proofs.Beal.VariableSplitUnitObstruction
public import Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # The three generator evaluations reduce to D₄

Use the same three scales as the global point construction. On the
axis the extra factor in the signed evaluation is an explicit 29th
power. Both infinity constants are rational, so the fourth-power
rotation cancels them in the quotient of conjugate classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitBranches
open NumberField Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitUnitAction VariableSplitUnitObstruction VariableSplitSection
open VariableSplitKummer VariableSplitCentered VariableSplitInflation VariableSplitVirtualBase
open VariableSplitSymbolAssembled VariableSplitOne VariableCusp
open VariableSplitUnitTarget (H D4)
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

def disc : E := 2-(z+z⁻¹)
def β (br : Branch) : E := br.scale 7 29 disc * ((1+z)/(1-z))

theorem minus_ne : 1-z ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by decide)).symm
theorem plus_ne : 1+z ≠ 0 := by
  simpa using VariableSplitUnitTarget.plus_ne 1 0 (by decide)

theorem disc_eq : (1-z)^2 = -z*disc := by
  have h : z ≠ 0 := hz.ne_zero (by decide)
  rw [disc,neg_mul,mul_sub,mul_add,mul_inv_cancel₀ h]
  ring

theorem disc_ne : disc ≠ 0 := by
  intro h
  exact pow_ne_zero 2 minus_ne (by rw [disc_eq,h,mul_zero])

theorem scale_ne (br : Branch) : 2 * br.scale 7 29 disc ≠ 0 := by
  have h2 : (2:E) ≠ 0 := by norm_num
  have h7 : ((7:ℕ):E) ≠ 0 := by norm_num
  apply mul_ne_zero h2
  cases br with
  | axis => exact div_ne_zero (pow_ne_zero _ disc_ne) h2
  | unramified => exact div_ne_zero (pow_ne_zero _ h7) h2
  | ramified => exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7)

def η (br : Branch) : Eˣ := Units.mk0 (((2 * β br)⁻¹)^2) (by
  rw [β,←mul_assoc]
  exact pow_ne_zero 2 (inv_ne_zero (mul_ne_zero (scale_ne br) (div_ne_zero plus_ne minus_ne))))

def constant (br : Branch) : Eˣ := Units.mk0 (((2 * br.scale 7 29 disc)⁻¹)^2)
  (pow_ne_zero 2 (inv_ne_zero (scale_ne br)))

abbrev h1 := H 1 (by decide)
abbrev h2 := H 2 (by decide)
abbrev h4 := H 4 (by decide)

theorem ratio : (↑(h1/h2) : E) = (1+z)⁻¹ := by
  rw [Units.val_div_eq_div_val]
  change (1-z^1)/(1-z^2) = (1+z)⁻¹
  rw [pow_one,show 1-z^2=(1-z)*(1+z) by ring,div_mul_eq_div_div,div_self minus_ne,one_div]

theorem axis_class : powerClass 29 (η .axis) = powerClass 29 ((h1/h2)^2) := by
  apply VariableR203Principal.eq_class.mpr
  refine ⟨-z/disc,?_⟩
  rw [Units.val_pow_eq_pow_val,ratio]
  change ((2 * (disc^15/2 * ((1+z)/(1-z))))⁻¹)^2 = _
  rw [←mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:E) ≠ 0),mul_inv,inv_div,
    mul_pow,div_pow,disc_eq,←inv_pow,←pow_mul,div_pow,
    show (-z)^29 = -z by
      rw [show 29=2*14+1 by rfl,pow_succ,pow_mul,neg_sq,←pow_mul,
        show 2*14=7*4 by rfl,pow_mul,hz.pow_eq_one,one_pow,one_mul]]
  have h : (disc^(15*2))⁻¹ * disc = (disc^29)⁻¹ := by
    rw [show 15*2=29+1 by rfl,pow_succ disc 29,mul_inv,mul_assoc,inv_mul_cancel₀ disc_ne,mul_one]
  rw [div_eq_mul_inv,div_eq_mul_inv,←h]
  simp only [inv_pow]
  ring

theorem infinity_class (br : Branch) :
    η br = (h1^2/h2)^2 * constant br := by
  have e : h1^2/h2 = h1 * (h1/h2) := by rw [sq,mul_div_assoc]
  apply Units.ext
  rw [e,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mul,ratio]
  change ((2*(br.scale 7 29 disc * ((1+z)/(1-z))))⁻¹)^2 =
    ((1-z^1)*(1+z)⁻¹)^2 * ((2*br.scale 7 29 disc)⁻¹)^2
  rw [←mul_assoc,mul_inv,inv_div,div_eq_mul_inv,pow_one,mul_pow,mul_comm]

theorem constant_fixed {br : Branch} (h : br ≠ .axis) :
    four (constant br:E) = (constant br:E) := by
  change four (((2 * br.scale 7 29 disc)⁻¹)^2) = _
  change _ = ((2 * br.scale 7 29 disc)⁻¹)^2
  cases br with
  | axis => exact (h rfl).elim
  | unramified | ramified =>
    simp only [Branch.scale,map_pow,map_inv₀,map_mul,map_ofNat,map_div₀,map_natCast]

variable {L : Type} [Field L] [NumberField L] [Algebra E L]

abbrev cl (L : Type) [Field L] [Algebra E L] (x : Eˣ) : PowerClasses 29 L :=
  powerClass 29 (extUnit E L x)

theorem rotate_class {R : Gal(L/ℚ)} (lift : Extends four R)
    {x y : Eˣ} (e : four (x:E) = (y:E)) :
    act R.toRingEquiv (cl L x) = cl L y := by
  apply congrArg (powerClass 29)
  apply Units.ext
  exact (lift (x:E)).trans (congrArg (algebraMap E L) e)

theorem branches {R : Gal(L/ℚ)} (lift : Extends four R) (br : Branch) :
    (act R.toRingEquiv (cl L (η br)) = (cl L h4/cl L h1)^2 ∧
      cl L (η br) = (cl L h1/cl L h2)^2) ∨
      ∃ c, act R.toRingEquiv (cl L (η br)) = (cl L h4^2/cl L h1)^2*c ∧
        cl L (η br) = (cl L h1^2/cl L h2)^2*c := by
  have e1 : act R.toRingEquiv (cl L h1) = cl L h4 := rotate_class lift (by
    change four (1-z^1) = 1-z^4
    rw [pow_one,map_sub,map_one,four_z])
  have e2 : act R.toRingEquiv (cl L h2) = cl L h1 := rotate_class lift (by
    change four (1-z^2) = 1-z^1
    rw [map_sub,map_one,map_pow,four_z,←pow_mul,show 4*2=7+1 by rfl,pow_succ,
      hz.pow_eq_one,one_mul,pow_one])
  by_cases h : br = .axis
  · subst br
    have e := congrArg (res E L) axis_class
    change cl L (η .axis) = cl L ((h1/h2)^2) at e
    have eq : cl L (η .axis) = (cl L h1/cl L h2)^2 := by
      rw [e]
      simp only [cl,map_pow,_root_.map_div]
    exact .inl ⟨by rw [eq,map_pow,_root_.map_div,e1,e2],eq⟩
  · have ef : act R.toRingEquiv (cl L (constant br)) = cl L (constant br) :=
      rotate_class lift (constant_fixed h)
    have eq : cl L (η br) = (cl L h1^2/cl L h2)^2*cl L (constant br) := by
      rw [infinity_class]
      simp only [cl,map_mul,map_pow,_root_.map_div]
    exact .inr ⟨_,by rw [eq,map_mul,map_pow,_root_.map_div,map_pow,e1,e2,ef],eq⟩

variable [IsSplittingField E L (radical 29 (centered hz hξ : O))]
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω]

theorem exclude (u : Δ →* Gal(L/ℚ)) (ext : ∀ d, Extends (b d) (u d))
    {R : Gal(L/ℚ)} (lift : Extends four R)
    (comm : ∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv)
    {τ : Gal(L/E)} (ne : τ ≠ 1) {x : L} (nx : x ≠ 0)
    (hx : x^29 = algebraMap E L (algebraMap O E (VariableR203Kernel.t:O)))
    (rotate : τ x = algebraMap E L ξ * x)
    (bound : Exterior) {f : L →+* K} {ℓ : Kˣ → ZMod 29}
    (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y) (test : LocalTest Ω b u A a f ℓ)
    (br : Branch) {w : Lˣ} (hw : Away w)
    (nw : act (u jIndex).toRingEquiv (powerClass 29 w) = (powerClass 29 w)⁻¹)
    (tw : act (u s).toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13)
    (same : act τ.toRingEquiv (powerClass 29 w) / powerClass 29 w = cl L (η br))
    (one : powerMap 29 f (powerClass 29 w) = 1)
    (fourth : powerMap 29 f (act R.toRingEquiv (powerClass 29 w)) = 1) : False := by
  have det := detects u ext ne nx hx rotate bound add test
  rw [VariableSplitUnitTarget.D4_target] at det
  exact transfer (comm jIndex) (comm s) (VariableSplitUnitRotation.relative lift τ)
    det hw nw tw same (branches lift br) one fourth

#print axioms axis_class
#print axioms infinity_class
#print axioms constant_fixed
#print axioms branches
#print axioms exclude

end
end Proofs.Beal.VariableSplitUnitBranches
