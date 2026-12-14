module

public import Proofs.Beal.VariableAwayDisk
import Mathlib.Tactic

public import Proofs.Beal.VariableConductorPoint
public import Proofs.Beal.VariableConductorTwists

/-! # Infinity with a free conductor twist

Multiplication by p^r changes both Teichmüller values by the same
factor. The resulting correction digit is computed in the Witt ring.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorDisk

open VariableWitt VariableAmbient VariableCusp
open VariableAwayDisk (power_primitive)
open VariableConductorPoint (scale)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {L : Type*} [Field L]
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite L] [CharP L q]
variable {w : L} {j : L →+* L}

def gamma (p q : ℕ) [Fact q.Prime] (r : ℕ) (w : L) : W q L :=
  (p:W q L)^r * VariableWittDisk.gamma p q .ramified w

omit [Finite L] in
theorem gamma_value {F : Type*} [Field F] (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (r : ℕ) (f : W q L →+* F) :
    f (gamma p q r w) = scale p q r *((1+f (liftRoot q w))/(1-f (liftRoot q w))) := by
  rw [gamma,map_mul,map_pow,map_natCast,VariableWittDisk.gamma_value odd hw,
    VariableWittDisk.value,VariableConductorPoint.scale_eq,Branch.scale]
  simp only [mul_assoc]

omit [Finite L] in
theorem gamma_nonzero (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (r : ℕ) : ρ q L (gamma p q r w) ≠ 0 := by
  have ne : (p:L) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff L q]
    exact hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr hpq)
  rw [gamma,map_mul,map_pow,map_natCast]
  exact mul_ne_zero (pow_ne_zero _ ne) (VariableAwayDisk.gamma_nonzero hpq hp' odd hw _)

theorem gamma_negative (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w=w⁻¹)
    (r : ℕ) : integerFrob q j (gamma p q r w) = -gamma p q r w := by
  rw [gamma,map_mul,map_pow,map_natCast,VariableWittDisk.gamma_negative odd hw hneg,mul_neg]

theorem gamma_sq_fixed (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w=w⁻¹)
    (r : ℕ) : integerFrob q j (gamma p q r w ^ 2) = gamma p q r w ^ 2 := by
  rw [map_pow,gamma_negative odd hw hneg,neg_sq]

omit [Finite L] in
theorem gamma_residue_power (hpq : q ≠ p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (r : ℕ) : ρ q L (gamma p q r (w^q)) = ρ q L (gamma p q r w)^q := by
  simp only [gamma,map_mul,map_pow,map_natCast,VariableAwayDisk.gamma_residue_power hpq odd hw]
  rw [mul_pow,pow_right_comm,show (p:L)^q = p from map_natCast (frobenius L q) p]

theorem digit_exists (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (r : ℕ) :
    ∃ E : W q L, gamma p q r (w^q) = gamma p q r w ^ q * (1+q*E) := by
  have hd : (q:W q L) ∣ gamma p q r (w^q)-gamma p q r w ^ q := by
    apply (kernel q L _).mp
    rw [map_sub,map_pow,gamma_residue_power hpq odd hw,sub_self]
  have hu : IsUnit (gamma p q r w) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (gamma_nonzero hpq hp' odd hw r)
  obtain ⟨t,ht⟩ := hd
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (hu.pow q)
  refine ⟨t*z,?_⟩
  linear_combination ht - q*t*hz

def origin (_hpq : q ≠ p) (_hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (r : ℕ) : R q j :=
  -(lift_range q j _ (gamma_sq_fixed odd hw hneg r)).choose

def constant (hpq : q ≠ p) (_hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (r : ℕ) : R q j :=
  (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) r)).choose

variable (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (r : ℕ)

/-- The two scaled integral lifts, with the digit recomputed in the Witt ring. -/
def disk : Disk q (π q j) (ρ q L) (origin hpq hp' odd hw hneg r)
    (constant hpq hp' odd hw hneg r) where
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
  γ := gamma p q r w
  β := gamma p q r (w^q)
  E := (digit_exists hpq hp' odd hw r).choose
  nonzero := gamma_nonzero hpq hp' odd hw r
  neg := by
    change ρ q L (integerFrob q j (gamma p q r w)) = -ρ q L (gamma p q r w)
    rw [gamma_negative odd hw hneg,map_neg]
  origin := by
    rw [origin,map_neg,(lift_range q j _ (gamma_sq_fixed odd hw hneg r)).choose_spec]
  square := (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) r)).choose_spec
  digit := (digit_exists hpq hp' odd hw r).choose_spec

theorem square (b : R q j) :
    algebraMap (k q j) (T q L) (ι q j b) = incl q L ((disk hpq hp' odd hw hneg r).lift b) := rfl

theorem sign :
    incl q L (disk hpq hp' odd hw hneg r).β =
      scale p q r *((1+Z q w^q)/(1-Z q w^q)) := by
  change incl q L (gamma p q r (w^q)) = _
  rw [gamma_value odd (power_primitive hpq hw),liftRoot_pow,map_pow,Z]

theorem nonsquare (y : k q j) : y^2 ≠ ι q j (constant hpq hp' odd hw hneg r) := by
  have hb : gamma p q r (w^q) ≠ 0 := by
    intro eq
    apply gamma_nonzero hpq hp' odd (power_primitive hpq hw) r
    rw [eq,map_zero]
  exact VariableAmbient.nonsquare q j hb
    (gamma_negative odd (power_primitive hpq hw) (by rw [map_pow,hneg,inv_pow]) r)
    (disk hpq hp' odd hw hneg r).square y

theorem residue_gamma : ρ q L (disk hpq hp' odd hw hneg r).γ =
    scale p q r *((1+w)/(1-w)) := by
  change ρ q L (gamma p q r w) = _
  rw [gamma_value odd hw,residue_liftRoot]

#print axioms digit_exists
#print axioms disk
#print axioms sign
#print axioms nonsquare

end
end Proofs.Beal.VariableConductorDisk
