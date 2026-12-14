module

public import Proofs.Beal.VariableAmbient
public import Proofs.Beal.VariableLocal
public import Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # Integral disks for the three translated branches

Evaluate the same rational function at a Teichmüller root and at its
q-th power. The resulting elements are anti-invariant. Their squares
therefore descend to the fixed coefficient ring, and their quotient
after Frobenius gives the first correction digit.
-/

@[expose] public section
namespace Proofs.Beal.VariableWittDisk

open VariableWitt VariableAmbient VariableCusp
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {A B : Type*} [CommRing A] [CommRing B]

def num (p q : ℕ) (br : Branch) (z : A) : A :=
  (match br with
   | .axis => (-(1-z)^2)^((q-1)/2+1)
   | .unramified => (p:A)^(VariableRealUnit.scale p q)
   | .ramified => 2^(q-1)*(p:A)^(q-1)) * (1+z)

def den (q : ℕ) (br : Branch) (z : A) : A :=
  (match br with
   | .axis => 2*z^((q-1)/2+1)
   | .unramified => 2
   | .ramified => 1) * (1-z)

theorem map_num (f : A →+* B) (p q : ℕ) (br : Branch) (z : A) :
    f (num p q br z) = num p q br (f z) := by
  cases br <;> simp only [num,map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_ofNat,map_natCast]

theorem map_den (f : A →+* B) (q : ℕ) (br : Branch) (z : A) :
    f (den q br z) = den q br (f z) := by
  cases br <;> simp only [den,map_mul,map_sub,map_pow,map_one,map_ofNat]

variable {L : Type*} [Field L]

def value (p q : ℕ) (br : Branch) (z : L) : L :=
  br.scale p q (2-(z+z⁻¹)) * ((1+z)/(1-z))

theorem value_spec (p q : ℕ) (br : Branch) {z : L} (hz : z ≠ 0)
    (h₁ : 1-z ≠ 0) (h₂ : (2:L) ≠ 0) :
    value p q br z * den q br z = num p q br z := by
  have e : 2-(z+z⁻¹) = -(1-z)^2 / z := by field_simp; ring
  rw [value,e]
  cases br <;> simp only [Branch.scale, den, num, div_pow] <;> field_simp

theorem value_inverse (p q : ℕ) (br : Branch) {z : L} (hz : z ≠ 0)
    (h₁ : 1-z ≠ 0) : value p q br z⁻¹ = -value p q br z := by
  have hi : 1-z⁻¹ ≠ 0 := by simpa [sub_ne_zero] using (sub_ne_zero.mp h₁).symm
  have e : (1+z⁻¹)/(1-z⁻¹) = -((1+z)/(1-z)) := by
    rw [← neg_div, div_eq_div_iff hi h₁]
    field_simp
    ring
  rw [value,value,e,inv_inv,add_comm z⁻¹,mul_neg]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite L] [CharP L q]
variable {w : L} {j : L →+* L}

omit [Finite L] in
private theorem two_ne (odd : Odd q) : (2:L) ≠ 0 := by
  obtain ⟨g,hg⟩ := odd
  exact residue_two_ne hg.symm

omit [Finite L] in
private theorem conductor_ne (hpq : q<p) : (p:L) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff L q, Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one,hpq.ne⟩

omit [Finite L] [CharP L q] in
theorem power_primitive (hpq : q<p) (hw : IsPrimitiveRoot w p) : IsPrimitiveRoot (w^q) p :=
  hw.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr hpq.ne)

omit [Finite L] in
theorem den_unit (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    IsUnit (den q br (liftRoot q w)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change ρ q L (den q br (liftRoot q w)) ≠ 0
  rw [map_den, residue_liftRoot]
  unfold den
  apply mul_ne_zero _ (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm)
  cases br
  · exact mul_ne_zero (two_ne odd) (pow_ne_zero _ (hw.ne_zero hp.out.ne_zero))
  · exact two_ne odd
  · exact one_ne_zero

omit [Finite L] in
theorem num_nonzero (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    num p q br w ≠ 0 := by
  have plus : 1+w ≠ 0 := by
    intro h
    have e : w = -1 := eq_neg_of_add_eq_zero_right h
    have hd := hw.dvd_of_pow_eq_one 2 (by rw [e,neg_one_sq])
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := hq.out.two_le
    omega
  unfold num
  apply mul_ne_zero _ plus
  cases br
  · exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm)))
  · exact pow_ne_zero _ (conductor_ne hpq)
  · exact mul_ne_zero (pow_ne_zero _ (two_ne odd)) (pow_ne_zero _ (conductor_ne hpq))

def gamma (p q : ℕ) [Fact q.Prime] (br : Branch) (w : L) : W q L :=
  num p q br (liftRoot q w) * Ring.inverse (den q br (liftRoot q w))

omit [Finite L] in
theorem gamma_spec (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    gamma p q br w * den q br (liftRoot q w) = num p q br (liftRoot q w) := by
  rw [gamma, mul_assoc, Ring.inverse_mul_cancel _ (den_unit odd hw br), mul_one]

omit [Finite L] in
theorem gamma_nonzero (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    ρ q L (gamma p q br w) ≠ 0 := by
  have h := congrArg (ρ q L) (gamma_spec odd hw br)
  rw [map_mul, map_num, residue_liftRoot] at h
  exact left_ne_zero_of_mul (h ▸ num_nonzero hpq odd hw br)

omit [Finite L] in
theorem gamma_value {F : Type*} [Field F] (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (br : Branch) (f : W q L →+* F) :
    f (gamma p q br w) = value p q br (f (liftRoot q w)) := by
  have h := congrArg f (gamma_spec odd hw br)
  rw [map_mul, map_den, map_num] at h
  have hd := ((den_unit odd hw br).map f).ne_zero
  rw [map_den] at hd
  have hz : f (liftRoot q w) ≠ 0 := by
    have u := WittVector.isUnit_of_coeff_zero_ne_zero (liftRoot q w) (hw.ne_zero hp.out.ne_zero)
    exact (u.map f).ne_zero
  have h₂ : (2:F) ≠ 0 := by
    have u := WittVector.isUnit_of_coeff_zero_ne_zero (2:W q L)
      (show ρ q L 2 ≠ 0 by rw [map_ofNat]; exact two_ne odd)
    simpa only [map_ofNat] using (u.map f).ne_zero
  exact mul_right_cancel₀ hd (h.trans (value_spec p q br hz (right_ne_zero_of_mul hd) h₂).symm)

theorem gamma_negative (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w=w⁻¹) (br : Branch) :
    integerFrob q j (gamma p q br w) = -gamma p q br w := by
  apply incl_injective q L
  have hz := (Z_primitive q hw).ne_zero hp.out.ne_zero
  have h₁ := sub_ne_zero.mpr ((Z_primitive q hw).ne_one hp.out.one_lt).symm
  have e := gamma_value odd hw br ((incl q L).comp (integerFrob q j))
  change incl q L (integerFrob q j (gamma p q br w)) =
    value p q br (incl q L (integerFrob q j (liftRoot q w))) at e
  rw [← J_incl q j (liftRoot q w)] at e
  rw [e, map_neg, gamma_value odd hw br]
  change value p q br (J q j (Z q w)) = -value p q br (Z q w)
  rw [J_Z q j (hw.ne_zero hp.out.ne_zero) hneg, value_inverse p q br hz h₁]

omit [Finite L] in
theorem gamma_residue_power (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    ρ q L (gamma p q br (w^q)) = ρ q L (gamma p q br w)^q := by
  have h := gamma_value odd hw br ((frobenius L q).comp (ρ q L))
  rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, frobenius_def, residue_liftRoot] at h
  rw [gamma_value odd (power_primitive hpq hw) br, residue_liftRoot,h]

theorem digit_exists (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (br : Branch) :
    ∃ E : W q L, gamma p q br (w^q) = gamma p q br w ^ q * (1+q*E) := by
  have hd : (q:W q L) ∣ gamma p q br (w^q)-gamma p q br w ^ q := by
    apply (kernel q L _).mp
    rw [map_sub,map_pow,gamma_residue_power hpq odd hw br,sub_self]
  have hu : IsUnit (gamma p q br w) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (gamma_nonzero hpq odd hw br)
  obtain ⟨t,ht⟩ := hd
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (hu.pow q)
  refine ⟨t*z,?_⟩
  linear_combination ht - q*t*hz

theorem gamma_sq_fixed (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) :
    integerFrob q j (gamma p q br w ^ 2) = gamma p q br w ^ 2 := by
  rw [map_pow, gamma_negative odd hw hneg, neg_sq]

private theorem beta_negative (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) :
    integerFrob q j (gamma p q br (w^q)) = -gamma p q br (w^q) :=
  gamma_negative odd (power_primitive hpq hw) (by rw [map_pow,hneg,inv_pow]) br

def origin (_hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) : R q j :=
  -(lift_range q j _ (gamma_sq_fixed odd hw hneg br)).choose

def constant (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) : R q j :=
  (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) br)).choose

variable (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch)

/-- The two integral lifts and the digit of their quotient. -/
def disk : Disk q (π q j) (ρ q L) (origin hpq odd hw hneg br) (constant hpq odd hw hneg br) where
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
  E := (digit_exists hpq odd hw br).choose
  nonzero := gamma_nonzero hpq odd hw br
  neg := by
    change ρ q L (integerFrob q j (gamma p q br w)) = -ρ q L (gamma p q br w)
    rw [gamma_negative odd hw hneg, map_neg]
  origin := by
    rw [origin,map_neg,(lift_range q j _ (gamma_sq_fixed odd hw hneg br)).choose_spec]
  square := (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) br)).choose_spec
  digit := (digit_exists hpq odd hw br).choose_spec

theorem square (b : R q j) :
    algebraMap (k q j) (T q L) (ι q j b) = incl q L ((disk hpq odd hw hneg br).lift b) := rfl

theorem sign :
    incl q L (disk hpq odd hw hneg br).β =
      br.scale p q (2-(Z q w^q+(Z q w^q)⁻¹)) * ((1+Z q w^q)/(1-Z q w^q)) := by
  change incl q L (gamma p q br (w^q)) = value p q br (Z q w ^ q)
  rw [gamma_value odd (power_primitive hpq hw) br, liftRoot_pow, map_pow, Z]

theorem nonsquare (y : k q j) : y^2 ≠ ι q j (constant hpq odd hw hneg br) := by
  have hb : gamma p q br (w^q) ≠ 0 := by
    intro e
    apply gamma_nonzero hpq odd (power_primitive hpq hw) br
    rw [e,map_zero]
  exact VariableAmbient.nonsquare q j hb (beta_negative hpq odd hw hneg br)
    (disk hpq odd hw hneg br).square y

theorem residue_gamma : ρ q L (disk hpq odd hw hneg br).γ = value p q br w := by
  change ρ q L (gamma p q br w) = _
  rw [gamma_value odd hw br, residue_liftRoot]

#print axioms gamma_negative
#print axioms disk
#print axioms sign
#print axioms nonsquare

end
end Proofs.Beal.VariableWittDisk
