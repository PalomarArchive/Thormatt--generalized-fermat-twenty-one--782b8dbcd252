module

public import Proofs.Beal.FortyOneFields
public import Proofs.Beal.FortyOneSamples
public import Proofs.Beal.FortyOneTangents
public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic

/-! # The three families of sample points in the Witt ring at seven

Lift the branch parameters and choose the square root of the translated
radicand congruent to one. At the Teichmüller sample parameters, reduction
modulo 49 recovers both the prescribed ordinate and the signed unit.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneWittPoints

open FortyOneWitt (K W R reduce residue π)
open FortyOneIntegral (Unramified liftRoot lift_primitive)
open FortyOneFields (integerFrob fieldFrob fieldFrob_apply frob_root)
open FortyOneCharacter (Branch ratio)
open FortyOneDigit (num den)
open FortyOneSamples (Index)
noncomputable section
set_option maxRecDepth 6000

theorem unit_of_reduce {x : W} (hx : IsUnit (reduce x)) : IsUnit x :=
  WittVector.isUnit_of_coeff_zero_ne_zero x ((FortyOneWitt.isUnit_iff _).mp hx)

theorem reduce_liftRoot : reduce liftRoot = FortyOneWitt.w := rfl

theorem map_num {A : Type*} [CommRing A] (f : W →+* A) (b : Branch) (x : W) :
    f (num b x) = num b (f x) := by
  cases b <;> simp [num, map_ofNat]

theorem map_den {A : Type*} [CommRing A] (f : W →+* A) (b : Branch) (x : W) :
    f (den b x) = den b (f x) := by
  cases b <;> simp [den, map_ofNat]

theorem gamma_den (b : Branch) : IsUnit (den b liftRoot) := by
  apply unit_of_reduce
  rw [map_den, reduce_liftRoot]
  exact (FortyOneSamples.unit_facts b).1

theorem beta_den (b : Branch) : IsUnit (den b (liftRoot^7)) := by
  apply unit_of_reduce
  rw [map_den, map_pow, reduce_liftRoot]
  exact FortyOneSamples.unit_den b

def gamma (b : Branch) : W := num b liftRoot * (↑((gamma_den b).unit⁻¹) : W)
def beta (b : Branch) : W := num b (liftRoot^7) * (↑((beta_den b).unit⁻¹) : W)
def origin (b : Branch) : W := -(gamma b)^2

theorem gamma_spec (b : Branch) : gamma b * den b liftRoot = num b liftRoot := by
  rw [gamma, mul_assoc, show (↑((gamma_den b).unit⁻¹) : W) * den b liftRoot = 1
    from (gamma_den b).unit.inv_mul, mul_one]

theorem beta_spec (b : Branch) : beta b * den b (liftRoot^7) = num b (liftRoot^7) := by
  rw [beta, mul_assoc, show (↑((beta_den b).unit⁻¹) : W) * den b (liftRoot^7) = 1
    from (beta_den b).unit.inv_mul, mul_one]

theorem reduce_gamma (b : Branch) : reduce (gamma b) = FortyOneSamples.Γ b := by
  apply (FortyOneSamples.unit_facts b).1.mul_right_cancel
  rw [FortyOneSamples.gamma_spec]
  simpa only [map_mul, map_den, map_num, reduce_liftRoot] using congrArg reduce (gamma_spec b)

theorem reduce_beta (b : Branch) : reduce (beta b) = FortyOneSamples.β b := by
  apply (FortyOneSamples.unit_den b).mul_right_cancel
  rw [FortyOneSamples.beta_spec]
  simpa only [map_mul, map_den, map_num, map_pow, reduce_liftRoot] using congrArg reduce (beta_spec b)

theorem residue_gamma (b : Branch) : residue (gamma b) = π (FortyOneSamples.Γ b) := by
  rw [←reduce_gamma, FortyOneWitt.π_reduce]

theorem residue_beta (b : Branch) : residue (beta b) = residue (gamma b)^7 := by
  rw [residue_gamma, ←FortyOneSamples.beta_reduces, ←reduce_beta, FortyOneWitt.π_reduce]

theorem gamma_unit (b : Branch) : IsUnit (gamma b) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change residue (gamma b) ≠ 0
  rw [residue_gamma]
  exact FortyOneSamples.gamma_nonzero b

theorem beta_unit (b : Branch) : IsUnit (beta b) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change residue (beta b) ≠ 0
  rw [residue_beta, residue_gamma]
  exact pow_ne_zero _ (FortyOneSamples.gamma_nonzero b)

private theorem value (b : Branch) {x v : W} (hx : IsPrimitiveRoot x 41)
    (hd : IsUnit (den b x)) (hv : v * den b x = num b x) :
    algebraMap W Unramified v =
      FortyOneTangents.beta b (algebraMap W Unramified x) := by
  let f := algebraMap W Unramified
  have hz := hx.map_of_injective (IsFractionRing.injective W Unramified)
  have h₁ : 1 - f x ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by decide)).symm
  have h₀ : f x ≠ 0 := hz.ne_zero (by decide)
  have hn : den b (f x) ≠ 0 := by rw [←map_den]; exact (hd.map f).ne_zero
  have eq := congrArg f hv
  rw [map_mul, map_num, map_den] at eq
  apply mul_right_cancel₀ hn
  change f v * den b (f x) = FortyOneTangents.beta b (f x) * den b (f x)
  rw [eq]
  cases b <;> simp only [FortyOneTangents.beta, FortyOneTangents.delta, ratio, num, den] <;>
    field_simp
  ring

theorem gamma_value (b : Branch) :
    algebraMap W Unramified (gamma b) =
      FortyOneTangents.beta b (algebraMap W Unramified liftRoot) :=
  value b lift_primitive (gamma_den b) (gamma_spec b)

theorem beta_value (b : Branch) :
    algebraMap W Unramified (beta b) =
      FortyOneTangents.beta b ((algebraMap W Unramified liftRoot)^7) := by
  rw [←map_pow]
  exact value b (lift_primitive.pow_of_coprime 7 (by decide)) (beta_den b) (beta_spec b)

private theorem negative (b : Branch) {x : Unramified} (hx : x ≠ 0)
    (h : fieldFrob x = x⁻¹) :
    fieldFrob (FortyOneTangents.beta b x) = -FortyOneTangents.beta b x := by
  have hr : fieldFrob (ratio x) = -ratio x := by
    simp only [ratio, map_div₀, map_one, map_sub, map_add, h]
    rw [show 1 + x⁻¹ = (1+x)/x by field_simp; ring,
      show 1 - x⁻¹ = -(1-x)/x by field_simp; ring, div_div_div_cancel_right₀ hx, div_neg]
  have hd : fieldFrob (FortyOneTangents.delta x) = FortyOneTangents.delta x := by
    simp [FortyOneTangents.delta, h, add_comm, map_ofNat]
  cases b <;> simp only [FortyOneTangents.beta, map_mul, map_div₀, map_pow, map_ofNat,
    hd, hr, mul_neg]

theorem gamma_negative (b : Branch) : integerFrob (gamma b) = -gamma b := by
  apply IsFractionRing.injective W Unramified
  rw [←fieldFrob_apply, map_neg, gamma_value]
  exact negative b ((lift_primitive.map_of_injective
    (IsFractionRing.injective W Unramified)).ne_zero (by decide)) frob_root

theorem beta_negative (b : Branch) : integerFrob (beta b) = -beta b := by
  apply IsFractionRing.injective W Unramified
  rw [←fieldFrob_apply, map_neg, beta_value]
  apply negative
  · exact pow_ne_zero _ ((lift_primitive.map_of_injective
      (IsFractionRing.injective W Unramified)).ne_zero (by decide))
  · rw [map_pow, frob_root, inv_pow]

theorem origin_fixed (b : Branch) : integerFrob (origin b) = origin b := by
  rw [origin, map_neg, map_pow, gamma_negative, neg_sq]

theorem origin_congruent (b : Branch) : (7:W) ∣ origin b ^ 7 + beta b ^ 2 := by
  rw [←FortyOneWitt.residue_zero, map_add, map_pow, map_pow, residue_beta,
    origin, map_neg, map_pow]
  ring

def radicand (b : Branch) (t : W) : W :=
  (1 + origin b * t^2)^7 + beta b ^ 2 * t^14

theorem radicand_residue (b : Branch) (t : W) : residue (radicand b t) = 1 := by
  simp only [radicand, origin, map_add, map_mul, map_one, map_pow, map_neg, residue_beta]
  grind only

private theorem two_ne : (2:K) ≠ 0 := fun h =>
  (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 2).mp h)

open Polynomial in
private theorem hensel_square (D : W) (hd : residue D = 1) :
    ∃! s : W, s^2 = D ∧ residue s = 1 := by
  let : IsAdicComplete (RingHom.ker residue) W := by
    rw [FortyOneWitt.residue, WittVector.ker_constantCoeff]
    infer_instance
  let f : W[X] := X^2 - C D
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have root : f.eval 1 ∈ RingHom.ker residue := by
    change residue (f.eval 1) = 0
    rw [show f.eval 1 = 1 - D by simp [f], map_sub, map_one, hd, sub_self]
  have der : IsUnit (Ideal.Quotient.mk (RingHom.ker residue) (f.derivative.eval 1)) := by
    apply IsUnit.map
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue (f.derivative.eval 1) ≠ 0
    simpa [f, derivative_X_pow, map_ofNat, one_add_one_eq_two] using two_ne
  obtain ⟨s,h,hs⟩ := HenselianRing.is_henselian f mon 1 root der
  have sq : s^2 = D := by simpa [f, IsRoot.def, sub_eq_zero] using h
  have res : residue s = 1 := by
    simpa only [map_sub, map_one, sub_eq_zero] using (show residue (s-1) = 0 from hs)
  refine ⟨s, ⟨sq,res⟩, ?_⟩
  rintro y ⟨hy,hr⟩
  have unit : IsUnit (y+s) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue (y+s) ≠ 0
    rw [map_add, hr, res, one_add_one_eq_two]
    exact two_ne
  apply unit.mul_right_cancel
  linear_combination hy - sq

/-- On the translated disk the residue condition selects a unique square root. -/
theorem square_root_one (b : Branch) (t : W) :
    ∃! s : W, s^2 = radicand b t ∧ residue s = 1 :=
  hensel_square _ (radicand_residue b t)

def S (b : Branch) (t : W) : W := (square_root_one b t).choose

theorem S_spec (b : Branch) (t : W) :
    S b t ^ 2 = radicand b t ∧ residue (S b t) = 1 :=
  (square_root_one b t).choose_spec.1

theorem S_unique (b : Branch) (t : W) {y : W} (hy : y^2 = radicand b t)
    (hr : residue y = 1) : y = S b t :=
  (square_root_one b t).choose_spec.2 _ ⟨hy, hr⟩

theorem S_congruent (b : Branch) (t : W) : (7:W) ∣ S b t - 1 := by
  rw [←FortyOneWitt.residue_zero, map_sub, map_one, (S_spec b t).2, sub_self]

theorem square_root_congruent (b : Branch) (t : W) :
    ∃! s : W, s^2 = (1 + origin b * t^2)^7 + beta b ^ 2 * t^14 ∧ (7:W) ∣ s-1 := by
  simp only [←FortyOneWitt.residue_zero, map_sub, map_one, sub_eq_zero]
  exact square_root_one b t

theorem S_unit (b : Branch) (t : W) : IsUnit (S b t) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change residue (S b t) ≠ 0
  rw [(S_spec b t).2]
  exact one_ne_zero

theorem S_fixed (b : Branch) {t : W} (ht : integerFrob t = t) :
    integerFrob (S b t) = S b t := by
  apply S_unique
  · rw [← map_pow, (S_spec b t).1, radicand]
    simp only [map_add, map_one, map_mul, map_pow, origin_fixed, beta_negative, neg_sq, ht]
  · change FortyOneSamples.j (residue (S b t)) = 1
    rw [(S_spec b t).2, map_one]

def parameter (b : Branch) (i : Index) : W :=
  WittVector.teichmuller 7 ((i:K) / π (FortyOneSamples.Γ b))

theorem reduce_parameter (b : Branch) (i : Index) :
    reduce (parameter b i) = FortyOneSamples.parameter b i := rfl

theorem parameter_fixed (b : Branch) (i : Index) :
    integerFrob (parameter b i) = parameter b i := by
  rw [parameter, FortyOneFields.integerFrob, WittVector.map_teichmuller]
  exact congrArg (WittVector.teichmuller 7) (FortyOneSamples.parameter_fixed b i)

theorem parameter_normalization (b : Branch) (i : Index) :
    residue (gamma b * parameter b i) = i := by
  rw [←FortyOneWitt.π_reduce, map_mul reduce, reduce_gamma, reduce_parameter]
  exact FortyOneSamples.parameter_normalization b i

theorem reduce_radicand (b : Branch) (i : Index) :
    reduce (radicand b (parameter b i)) = FortyOneSamples.square b i := by
  simp only [radicand, origin, map_add, map_one, map_mul, map_neg, map_pow,
    reduce_parameter, reduce_beta, reduce_gamma, FortyOneSamples.square, FortyOneSamples.offset]
  ring

theorem reduce_S (b : Branch) (i : Index) :
    reduce (S b (parameter b i)) = FortyOneSamples.S b i := by
  have unit : IsUnit (reduce (S b (parameter b i)) + FortyOneSamples.S b i) := by
    rw [FortyOneWitt.isUnit_iff, map_add, FortyOneWitt.π_reduce, (S_spec b _).2,
      FortyOneSamples.S_reduces, one_add_one_eq_two]
    exact two_ne
  have sq : reduce (S b (parameter b i)) ^ 2 = FortyOneSamples.S b i ^ 2 := by
    rw [←map_pow, (S_spec b _).1, reduce_radicand, (FortyOneSamples.S_spec b i).1]
  apply unit.mul_right_cancel
  linear_combination sq

def offset (b : Branch) (i : Index) := beta b * parameter b i ^ 7

theorem reduce_offset (b : Branch) (i : Index) :
    reduce (offset b i) = FortyOneSamples.offset b i := by
  rw [offset, map_mul, map_pow, reduce_beta, reduce_parameter]
  rfl

theorem ratio_units (b : Branch) (i : Index) :
    IsUnit (S b (parameter b i) + offset b i) ∧ IsUnit (S b (parameter b i) - offset b i) := by
  constructor <;> apply unit_of_reduce <;>
    simp only [map_add, map_sub, reduce_S, reduce_offset]
  · exact (FortyOneSamples.ratio_units b i).1
  · exact (FortyOneSamples.ratio_units b i).2

def signed (b : Branch) (i : Index) : Wˣ :=
  (ratio_units b i).2.unit / (ratio_units b i).1.unit

theorem signed_spec (b : Branch) (i : Index) :
    (signed b i:W) * (S b (parameter b i) + beta b * parameter b i ^ 7) =
      S b (parameter b i) - beta b * parameter b i ^ 7 :=
  congrArg Units.val (div_mul_cancel (ratio_units b i).2.unit (ratio_units b i).1.unit)

theorem reduce_signed (b : Branch) (i : Index) :
    Units.map reduce.toMonoidHom (signed b i) = FortyOneSamples.signed b i := by
  apply Units.ext
  change reduce (signed b i:W) = _
  apply (FortyOneSamples.ratio_units b i).1.mul_right_cancel
  rw [FortyOneSamples.signed_spec]
  have eq := congrArg reduce (signed_spec b i)
  change reduce ((signed b i : W) * (S b (parameter b i) + offset b i)) =
    reduce (S b (parameter b i) - offset b i) at eq
  simpa only [map_mul, map_add, map_sub, reduce_S, reduce_offset] using eq

theorem signed_exists (b : Branch) (i : Index) :
    ∃ u : Wˣ, (u:W) * (S b (parameter b i) + beta b * parameter b i ^ 7) =
      S b (parameter b i) - beta b * parameter b i ^ 7 ∧
      Units.map reduce.toMonoidHom u = FortyOneSamples.signed b i :=
  ⟨signed b i, signed_spec b i, reduce_signed b i⟩

#print axioms gamma_negative
#print axioms beta_negative
#print axioms square_root_one
#print axioms square_root_congruent
#print axioms S_fixed
#print axioms parameter_fixed
#print axioms reduce_S
#print axioms signed_spec
#print axioms reduce_signed
#print axioms signed_exists

end
end Proofs.Beal.FortyOneWittPoints
