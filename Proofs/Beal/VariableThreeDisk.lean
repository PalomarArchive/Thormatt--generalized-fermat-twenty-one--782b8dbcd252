module

public import Proofs.Beal.VariableAwayDisk
import Mathlib.Tactic

/-! # Both infinity disks for a coefficient of three

The sum contains one extra factor of 3. This multiplies the two
Teichmüller values by 3 in both branches. The correction digit is computed
after the scaling, so it incorporates the contribution of this factor.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeDisk

open VariableWitt VariableAmbient VariableCusp
open VariableAwayDisk (power_primitive)
open VariableWittDisk (num den)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- True when the conductor divides the sum of the bases. -/
def branch (e : Bool) : Branch := if e then .ramified else .unramified

def scale {F : Type*} [Field F] (p q : ℕ) (e : Bool) : F :=
  if e then 3*2^(q-1)*(p:F)^(q-1) else 3*(p:F)^(VariableRealUnit.scale p q)/2

variable {L : Type*} [Field L]
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite L] [CharP L q]
variable {w : L} {j : L →+* L}

def gamma (p q : ℕ) [Fact q.Prime] (e : Bool) (w : L) : W q L :=
  3*VariableWittDisk.gamma p q (branch e) w

omit [Finite L] in
theorem gamma_spec (odd : Odd q) (hw : IsPrimitiveRoot w p) (e : Bool) :
    gamma p q e w * den q (branch e) (liftRoot q w) =
      3*num p q (branch e) (liftRoot q w) := by
  rw [gamma,mul_assoc,VariableWittDisk.gamma_spec odd hw]

omit [Finite L] in
theorem gamma_value {F : Type*} [Field F] (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (e : Bool) (f : W q L →+* F) :
    f (gamma p q e w) = scale p q e *((1+f (liftRoot q w))/(1-f (liftRoot q w))) := by
  rw [gamma,map_mul,map_ofNat,VariableWittDisk.gamma_value odd hw,VariableWittDisk.value]
  cases e <;> simp only [branch,scale,Branch.scale,Bool.false_eq_true,ite_false,ite_true] <;> ring

omit [Finite L] in
theorem gamma_nonzero (hpq : q ≠ p) (hp' : 2 < p) (h3 : q ≠ 3) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (e : Bool) : ρ q L (gamma p q e w) ≠ 0 := by
  have ne : (3:L) ≠ 0 := by
    have n : (↑(3:ℕ):L) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff L q,Nat.dvd_prime (by decide : Nat.Prime 3)]
      exact not_or.mpr ⟨hq.out.ne_one,h3⟩
    simpa using n
  rw [gamma,map_mul,map_ofNat]
  exact mul_ne_zero ne (VariableAwayDisk.gamma_nonzero hpq hp' odd hw _)

theorem gamma_negative (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w=w⁻¹)
    (e : Bool) : integerFrob q j (gamma p q e w) = -gamma p q e w := by
  rw [gamma,map_mul,map_ofNat,VariableWittDisk.gamma_negative odd hw hneg,mul_neg]

theorem gamma_sq_fixed (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w=w⁻¹)
    (e : Bool) : integerFrob q j (gamma p q e w ^ 2) = gamma p q e w ^ 2 := by
  rw [map_pow,gamma_negative odd hw hneg,neg_sq]

omit [Finite L] in
theorem gamma_residue_power (hpq : q ≠ p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (e : Bool) : ρ q L (gamma p q e (w^q)) = ρ q L (gamma p q e w)^q := by
  rw [gamma,gamma,map_mul,map_mul,map_ofNat,VariableAwayDisk.gamma_residue_power hpq odd hw,
    mul_pow,show (3:L)^q = 3 from map_ofNat (frobenius L q) 3]

theorem digit_exists (hpq : q ≠ p) (hp' : 2 < p) (h3 : q ≠ 3) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (e : Bool) :
    ∃ E : W q L, gamma p q e (w^q) = gamma p q e w ^ q * (1+q*E) := by
  have hd : (q:W q L) ∣ gamma p q e (w^q)-gamma p q e w ^ q := by
    apply (kernel q L _).mp
    rw [map_sub,map_pow,gamma_residue_power hpq odd hw,sub_self]
  have hu : IsUnit (gamma p q e w) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (gamma_nonzero hpq hp' h3 odd hw e)
  obtain ⟨t,ht⟩ := hd
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (hu.pow q)
  refine ⟨t*z,?_⟩
  linear_combination ht - q*t*hz

def origin (_hpq : q ≠ p) (_hp' : 2 < p) (_h3 : q ≠ 3) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (e : Bool) : R q j :=
  -(lift_range q j _ (gamma_sq_fixed odd hw hneg e)).choose

def constant (hpq : q ≠ p) (_hp' : 2 < p) (_h3 : q ≠ 3) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (e : Bool) : R q j :=
  (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) e)).choose

variable (hpq : q ≠ p) (hp' : 2 < p) (h3 : q ≠ 3) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (e : Bool)

/-- The two scaled integral lifts, with the digit recomputed in the Witt ring. -/
def disk : Disk q (π q j) (ρ q L) (origin hpq hp' h3 odd hw hneg e)
    (constant hpq hp' h3 odd hw hneg e) where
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
  γ := gamma p q e w
  β := gamma p q e (w^q)
  E := (digit_exists hpq hp' h3 odd hw e).choose
  nonzero := gamma_nonzero hpq hp' h3 odd hw e
  neg := by
    change ρ q L (integerFrob q j (gamma p q e w)) = -ρ q L (gamma p q e w)
    rw [gamma_negative odd hw hneg,map_neg]
  origin := by
    rw [origin,map_neg,(lift_range q j _ (gamma_sq_fixed odd hw hneg e)).choose_spec]
  square := (lift_range q j _ (gamma_sq_fixed odd (power_primitive hpq hw)
    (by rw [map_pow,hneg,inv_pow] : j (w^q)=(w^q)⁻¹) e)).choose_spec
  digit := (digit_exists hpq hp' h3 odd hw e).choose_spec

theorem square (b : R q j) :
    algebraMap (k q j) (T q L) (ι q j b) = incl q L ((disk hpq hp' h3 odd hw hneg e).lift b) := rfl

theorem sign :
    incl q L (disk hpq hp' h3 odd hw hneg e).β =
      scale p q e *((1+Z q w^q)/(1-Z q w^q)) := by
  change incl q L (gamma p q e (w^q)) = _
  rw [gamma_value odd (power_primitive hpq hw),liftRoot_pow,map_pow,Z]

theorem nonsquare (y : k q j) : y^2 ≠ ι q j (constant hpq hp' h3 odd hw hneg e) := by
  have hb : gamma p q e (w^q) ≠ 0 := by
    intro eq
    apply gamma_nonzero hpq hp' h3 odd (power_primitive hpq hw) e
    rw [eq,map_zero]
  exact VariableAmbient.nonsquare q j hb
    (gamma_negative odd (power_primitive hpq hw) (by rw [map_pow,hneg,inv_pow]) e)
    (disk hpq hp' h3 odd hw hneg e).square y

theorem residue_gamma : ρ q L (disk hpq hp' h3 odd hw hneg e).γ =
    scale p q e *((1+w)/(1-w)) := by
  change ρ q L (gamma p q e w) = _
  rw [gamma_value odd hw,residue_liftRoot]

#print axioms digit_exists
#print axioms disk
#print axioms sign
#print axioms nonsquare

end
end Proofs.Beal.VariableThreeDisk
