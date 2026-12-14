module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic

/-! # The two unramified coefficient rings

For a finite field L with automorphism j, the smaller Witt ring consists
exactly of the vectors fixed by the induced automorphism. In even residue
degree, half the Frobenius orbit acts by inversion on the p-th roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableWitt

noncomputable section
set_option maxHeartbeats 700000

variable (q : ℕ) [hq : Fact q.Prime] (L : Type*) [Field L]

abbrev W := WittVector q L
abbrev ρ : W q L →+* L := WittVector.constantCoeff

/-- The characteristic-zero embedding comes from the prime field. -/
scoped instance charZero [CharP L q] : CharZero (W q L) := by
  let i : ZMod q →+* L := ZMod.castHom dvd_rfl L
  let f := (WittVector.map i (p:=q)).comp (WittVector.equiv q).symm.toRingHom
  exact charZero_of_injective_ringHom (f:=f)
    ((WittVector.map_injective i i.injective).comp (WittVector.equiv q).symm.injective)

theorem onto : Function.Surjective (ρ q L) := fun y => ⟨WittVector.teichmuller q y,rfl⟩

theorem kernel [CharP L q] [Finite L] (x : W q L) : ρ q L x = 0 ↔ (q:W q L) ∣ x := by
  rw [← Ideal.mem_span_singleton]
  exact (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).symm

theorem complete [CharP L q] [Finite L] :
    IsAdicComplete (Ideal.span {(q:W q L)}) (W q L) := inferInstance

theorem integrallyClosed [CharP L q] [Finite L] : IsIntegrallyClosed (W q L) := inferInstance

variable {L} (j : L →+* L)

def K := j.eqLocusField (RingHom.id L)
abbrev R := W q (K j)
abbrev π : R q j →+* K j := ρ q (K j)
abbrev lift : R q j →+* W q L := WittVector.map (K j).subtype
abbrev integerFrob : W q L →+* W q L := WittVector.map j

theorem compat (r : R q j) : ρ q L (lift q j r) = (K j).subtype (π q j r) := rfl

omit [Fact q.Prime] in
theorem mem_K {a : L} : a ∈ K j ↔ j a = a := Iff.rfl

theorem lift_injective : Function.Injective (lift q j) :=
  WittVector.map_injective _ (K j).subtype.injective

theorem lift_fixed (r : R q j) : integerFrob q j (lift q j r) = lift q j r := by
  ext n
  exact (r.coeff n).property

theorem lift_range (x : W q L) (h : integerFrob q j x = x) : ∃ r, lift q j r = x := by
  have hx (n : ℕ) : j (x.coeff n) = x.coeff n := congrArg (fun y : W q L => y.coeff n) h
  exact ⟨WittVector.mk q fun n => ⟨x.coeff n,hx n⟩,rfl⟩

theorem integerFrob_involutive (hj : Function.Involutive j) :
    Function.Involutive (integerFrob q j) := by
  intro x
  ext n
  exact hj _

def liftRoot (w : L) : W q L := WittVector.teichmuller q w

@[simp] theorem residue_liftRoot (w : L) : ρ q L (liftRoot q w) = w := rfl

theorem liftRoot_pow (w : L) (n : ℕ) : liftRoot q (w^n) = (liftRoot q w)^n :=
  map_pow (WittVector.teichmuller q) _ _

theorem liftRoot_primitive {p : ℕ} {w : L} (hw : IsPrimitiveRoot w p) :
    IsPrimitiveRoot (liftRoot q w) p :=
  hw.map_of_injective (f:=WittVector.teichmuller q) (fun _ _ h => congrArg (ρ q L) h)

theorem liftRoot_inverse {w : L} (hw : w ≠ 0) (hneg : j w = w⁻¹) :
    integerFrob q j (liftRoot q w) * liftRoot q w = 1 := by
  rw [integerFrob, liftRoot, WittVector.map_teichmuller, ← map_mul, hneg, inv_mul_cancel₀ hw, map_one]

section ResidueField
variable {p n : ℕ} [hp : Fact p.Prime]

omit hq in
/-- Half of an even order gives the inverse residue action. -/
theorem half_order (hn : 0<n) (ho : orderOf (q:ZMod p) = 2*n) : p ∣ q^n+1 := by
  have h : ((q:ZMod p)^n)^2 = 1^2 := by
    rw [← pow_mul, Nat.mul_comm n, ← ho, pow_orderOf_eq_one, one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · have hdiv := orderOf_dvd_of_pow_eq_one he
    rw [ho] at hdiv
    have := Nat.le_of_dvd hn hdiv
    omega
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, he, neg_add_cancel]

omit hp in
theorem frobenius_inverts [CharP L q] {w : L} (hw : IsPrimitiveRoot w p)
    (hn : p ∣ q^n+1) : iterateFrobenius L q n w = w⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [iterateFrobenius_def, ← pow_succ]
  exact (hw.pow_eq_one_iff_dvd _).mpr hn

theorem frobenius_involutive [CharP L q] [Finite L] (hc : Nat.card L = q^(2*n)) :
    Function.Involutive (iterateFrobenius L q n) := by
  let _ := Fintype.ofFinite L
  intro x
  rw [← iterateFrobenius_add_apply, iterateFrobenius_def, ← two_mul, ← hc, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

theorem residue_root (hn : 0<n) (hd : p ∣ q^n+1) :
    ∃ w : GaloisField q (2*n), IsPrimitiveRoot w p ∧
      iterateFrobenius (GaloisField q (2*n)) q n w = w⁻¹ := by
  have divides : p ∣ Nat.card (GaloisField q (2*n))ˣ := by
    rw [Nat.card_units, GaloisField.card q (2*n) (by omega), Nat.mul_comm 2 n, pow_mul]
    have h := Nat.one_le_pow n q hq.out.pos
    rw [show (q^n)^2-1 = (q^n+1)*(q^n-1) by
      rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]; omega]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=(GaloisField q (2*n))ˣ) p divides
  have hw : IsPrimitiveRoot (u:GaloisField q (2*n)) p :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)
  exact ⟨_,hw,frobenius_inverts q hw hd⟩

end ResidueField

#print axioms kernel
#print axioms complete
#print axioms integrallyClosed
#print axioms lift_range
#print axioms half_order
#print axioms residue_root

end
end Proofs.Beal.VariableWitt
