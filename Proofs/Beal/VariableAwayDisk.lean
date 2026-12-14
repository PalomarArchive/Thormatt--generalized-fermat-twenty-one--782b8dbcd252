module

public import Proofs.Beal.VariableWittDisk
import Mathlib.Tactic

/-! # Integral disks for distinct odd primes in either order

The formulas for the ordinates, the denominator and the involution are
those of `VariableWittDisk`. Distinctness makes the conductor a unit and
preserves the order of the root under Frobenius. The bound on the
conductor excludes the root −1 in the numerator.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwayDisk

open VariableWitt VariableAmbient VariableCusp
open VariableWittDisk (num den gamma map_num gamma_spec gamma_value gamma_negative gamma_sq_fixed value)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {L : Type*} [Field L]
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite L] [CharP L q]
variable {w : L} {j : L →+* L}

omit [Finite L] in
private theorem two_ne (odd : Odd q) : (2:L) ≠ 0 := by
  obtain ⟨g,hg⟩ := odd
  exact residue_two_ne hg.symm

omit [Finite L] in
private theorem conductor_ne (hpq : q ≠ p) : (p:L) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff L q, Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one,hpq⟩

omit [Finite L] [CharP L q] in
theorem power_primitive (hpq : q ≠ p) (hw : IsPrimitiveRoot w p) : IsPrimitiveRoot (w^q) p :=
  hw.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr hpq)

omit [Finite L] in
theorem num_nonzero (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    num p q br w ≠ 0 := by
  have plus : 1+w ≠ 0 := by
    intro h
    have e : w = -1 := eq_neg_of_add_eq_zero_right h
    have hd := hw.dvd_of_pow_eq_one 2 (by rw [e,neg_one_sq])
    have := Nat.le_of_dvd (by decide : 0<2) hd
    exact hp'.not_ge this
  unfold num
  apply mul_ne_zero _ plus
  cases br
  · exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm)))
  · exact pow_ne_zero _ (conductor_ne hpq)
  · exact mul_ne_zero (pow_ne_zero _ (two_ne odd)) (pow_ne_zero _ (conductor_ne hpq))

omit [Finite L] in
theorem gamma_nonzero (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    ρ q L (gamma p q br w) ≠ 0 := by
  have h := congrArg (ρ q L) (gamma_spec odd hw br)
  rw [map_mul, map_num, residue_liftRoot] at h
  exact left_ne_zero_of_mul (h ▸ num_nonzero hpq hp' odd hw br)

omit [Finite L] in
theorem gamma_residue_power (hpq : q ≠ p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    ρ q L (gamma p q br (w^q)) = ρ q L (gamma p q br w)^q := by
  have h := gamma_value odd hw br ((frobenius L q).comp (ρ q L))
  rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, frobenius_def, residue_liftRoot] at h
  rw [gamma_value odd (power_primitive hpq hw) br, residue_liftRoot,h]

theorem digit_exists (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    ∃ E : W q L, gamma p q br (w^q) = gamma p q br w ^ q * (1+q*E) := by
  have hd : (q:W q L) ∣ gamma p q br (w^q)-gamma p q br w ^ q := by
    apply (kernel q L _).mp
    rw [map_sub,map_pow,gamma_residue_power hpq odd hw br,sub_self]
  have hu : IsUnit (gamma p q br w) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (gamma_nonzero hpq hp' odd hw br)
  obtain ⟨t,ht⟩ := hd
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (hu.pow q)
  refine ⟨t*z,?_⟩
  linear_combination ht - q*t*hz

private theorem beta_negative (hpq : q ≠ p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) :
    integerFrob q j (gamma p q br (w^q)) = -gamma p q br (w^q) :=
  gamma_negative odd (power_primitive hpq hw) (by rw [map_pow,hneg,inv_pow]) br

def origin (_hpq : q ≠ p) (_hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) : R q j :=
  -(lift_range q j _ (gamma_sq_fixed odd hw hneg br)).choose

def constant (hpq : q ≠ p) (_hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) : R q j :=
  (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) br)).choose

variable (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch)

/-- The two integral lifts and the digit of their quotient. -/
def disk : Disk q (π q j) (ρ q L) (origin hpq hp' odd hw hneg br) (constant hpq hp' odd hw hneg br) where
  lift := lift q j
  incl := (K j).subtype
  compat := compat q j
  onto := onto q (K j)
  kernel := kernel q (K j)
  ontoW := onto q L
  kernelW := kernel q L
  j := j
  fixed := fun a => a.property
  range := fun b h => ⟨⟨b,h⟩,rfl⟩
  γ := gamma p q br w
  β := gamma p q br (w^q)
  E := (digit_exists hpq hp' odd hw br).choose
  nonzero := gamma_nonzero hpq hp' odd hw br
  neg := by
    change ρ q L (integerFrob q j (gamma p q br w)) = -ρ q L (gamma p q br w)
    rw [gamma_negative odd hw hneg, map_neg]
  origin := by
    rw [origin,map_neg,(lift_range q j _ (gamma_sq_fixed odd hw hneg br)).choose_spec]
  square := (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) br)).choose_spec
  digit := (digit_exists hpq hp' odd hw br).choose_spec

theorem square (b : R q j) :
    algebraMap (k q j) (T q L) (ι q j b) = incl q L ((disk hpq hp' odd hw hneg br).lift b) := rfl

theorem sign :
    incl q L (disk hpq hp' odd hw hneg br).β =
      br.scale p q (2-(Z q w^q+(Z q w^q)⁻¹)) * ((1+Z q w^q)/(1-Z q w^q)) := by
  change incl q L (gamma p q br (w^q)) = value p q br (Z q w ^ q)
  rw [gamma_value odd (power_primitive hpq hw) br, liftRoot_pow, map_pow, Z]

theorem nonsquare (y : k q j) : y^2 ≠ ι q j (constant hpq hp' odd hw hneg br) := by
  have hb : gamma p q br (w^q) ≠ 0 := by
    intro e
    apply gamma_nonzero hpq hp' odd (power_primitive hpq hw) br
    rw [e,map_zero]
  exact VariableAmbient.nonsquare q j hb (beta_negative hpq odd hw hneg br)
    (disk hpq hp' odd hw hneg br).square y

theorem residue_gamma : ρ q L (disk hpq hp' odd hw hneg br).γ = value p q br w := by
  change ρ q L (gamma p q br w) = _
  rw [gamma_value odd hw br, residue_liftRoot]

#print axioms power_primitive
#print axioms digit_exists
#print axioms disk
#print axioms sign
#print axioms nonsquare

end
end Proofs.Beal.VariableAwayDisk
