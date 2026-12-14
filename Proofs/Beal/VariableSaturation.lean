module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.Subring.Basic

/-! # Saturation under rotations of prime power order

If a subgroup H of an abelian group L is stable under a rotation r
whose order divides q^d, and the preimage of H by 1-r lies in H,
then L/H has no q-primary torsion. The group L itself may have torsion.

The proof works inside the subring of endomorphisms preserving H.
Expanding 1 = ((1-r)+r)^(q^d) there gives (1-r)^(q^d) = qT with
T preserving H. Thus qx in H implies x in H by q^d successive
applications of the preimage condition.
-/

@[expose] public section
namespace Proofs.Beal.VariableSaturation

variable {q : ℕ}

/-- The rotation difference is nilpotent modulo q in any ring. -/
theorem rotation_difference {R : Type*} [Ring R] (hq : q.Prime) (d : ℕ)
    (r : R) (hr : r^(q^d) = 1) :
    ∃ t : R, (1-r)^(q^d) = q * t := by
  have hc : Commute (1-r) r := (Commute.one_left r).sub_left (Commute.refl r)
  obtain ⟨t, ht⟩ := hc.exists_add_pow_prime_pow_eq hq d
  rw [sub_add_cancel, one_pow, hr, mul_assoc (q : R), mul_assoc (q : R),
    add_right_comm, eq_comm, add_eq_right] at ht
  exact ⟨-_, by rw [mul_neg, ← add_eq_zero_iff_eq_neg]; exact ht⟩

section Additive
variable {A : Type*} [AddCommGroup A]

private def preserving (H : AddSubgroup A) : Subring (AddMonoid.End A) where
  carrier := {f | ∀ x ∈ H, f x ∈ H}
  zero_mem' _ _ := H.zero_mem
  one_mem' _ h := h
  neg_mem' h x hx := H.neg_mem (h x hx)
  add_mem' h k x hx := H.add_mem (h x hx) (k x hx)
  mul_mem' h k x hx := h _ (k x hx)

theorem nsmul_saturated (hq : q.Prime) (d : ℕ) (H : AddSubgroup A) (r : AddMonoid.End A)
    (stable : ∀ x ∈ H, r x ∈ H) (period : ∀ x, r^[q^d] x = x)
    (once : ∀ x, x - r x ∈ H → x ∈ H) (x : A) (hx : q • x ∈ H) : x ∈ H := by
  let u : preserving H := ⟨r,stable⟩
  have per : u^(q^d) = 1 := by
    apply Subtype.ext
    apply DFunLike.ext
    exact period
  obtain ⟨t, ht⟩ := rotation_difference hq d u per
  have ev := congrArg (fun a : preserving H => (a : AddMonoid.End A) x) ht
  change (fun y => y - r y)^[q^d] x = q • (t : AddMonoid.End A) x at ev
  rw [← map_nsmul] at ev
  have iter (n : ℕ) (y : A) (hy : (fun z => z - r z)^[n] y ∈ H) : y ∈ H := by
    induction n generalizing y with
    | zero => exact hy
    | succ n ih => exact once y (ih _ hy)
  apply iter (q^d) x
  rw [ev]
  exact t.property _ hx

end Additive

variable {G L : Type*} [CommGroup G] [CommGroup L]

/-- Saturation requires only injectivity of the rotation difference
on the quotient by H. The order of the rotation may be a prime power. -/
theorem subgroup_saturated (hq : q.Prime) (d : ℕ) (H : Subgroup L) (r : L →* L)
    (stable : ∀ x ∈ H, r x ∈ H) (period : ∀ x, r^[q^d] x = x)
    (once : ∀ x, x / r x ∈ H → x ∈ H)
    (m : ℕ) (x : L) (hx : x^(q^m : ℕ) ∈ H) : x ∈ H := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    have h : x^q ∈ H := ih (x^q) (by rw [← pow_mul, ← pow_succ']; exact hx)
    exact nsmul_saturated hq d H.toAddSubgroup r.toAdditive stable period once
      (Additive.ofMul x) h

/-- Descent along the rotation implies descent along every power of q. -/
theorem saturated_of_rotation (hq : q.Prime) (loc : G →* L) (s : G →* G) (r : L →* L)
    (comm : ∀ x, loc (s x) = r (loc x)) (period : ∀ x, r^[q] x = x)
    (once : ∀ x, x / r x ∈ Set.range loc → x ∈ Set.range loc)
    (m : ℕ) (x : L) (hx : x^(q^m : ℕ) ∈ Set.range loc) : x ∈ Set.range loc := by
  apply subgroup_saturated hq 1 loc.range r _ (by simpa only [pow_one]) once m x hx
  rintro _ ⟨y,rfl⟩
  exact ⟨s y, comm y⟩

/-- If the rotation difference is injective, every q-power map is injective. -/
theorem power_injective_of_rotation (hq : q.Prime) (r : L →* L) (period : ∀ x, r^[q] x = x)
    (inj : Function.Injective (fun x => x / r x)) (m : ℕ) :
    Function.Injective (fun x : L => x^(q^m : ℕ)) := by
  intro x y h
  change x^(q^m : ℕ) = y^(q^m : ℕ) at h
  have hs : x / y ∈ (⊥ : Subgroup L) := by
    apply subgroup_saturated hq 1 ⊥ r _ (by simpa only [pow_one]) _ m
    · rw [Subgroup.mem_bot, div_pow, h, div_self']
    · simp
    · intro z hz
      apply Subgroup.mem_bot.mpr
      apply inj
      change z / r z = 1 / r 1
      rw [map_one, div_self']
      exact Subgroup.mem_bot.mp hz
  exact div_eq_one.mp (Subgroup.mem_bot.mp hs)

section Detection

variable {C D : Type*} [Group C] [Group D]
  (hq : q.Prime) (loc : G →* L) (s : G →* G) (r : L →* L)
  (comm : ∀ x, loc (s x) = r (loc x))
  (period : ∀ x, r^[q] x = x)
  (inj : Function.Injective (fun x => x / r x))
  (globalChar : G →* C) (localChar : L →* D)
  (invariant : ∀ x, localChar (r x) = localChar x)
  (detect : ∀ x, localChar (loc x) = 1 → globalChar x = 1)
  (lift : ∀ x, globalChar x = 1 → ∃ y, y / s y = x)

include hq comm period inj invariant detect lift

/-- It suffices to detect trivial characters of global classes in the
local group. The global lift only needs to exist in this kernel. -/
theorem saturated_of_detection (m : ℕ) (x : L)
    (hx : x^(q^m : ℕ) ∈ Set.range loc) : x ∈ Set.range loc := by
  apply saturated_of_rotation hq loc s r comm period _ m x hx
  rintro u ⟨g,hg⟩
  have trivial : localChar (loc g) = 1 := by
    rw [hg, map_div, invariant, div_self']
  obtain ⟨w, hw⟩ := lift g (detect g trivial)
  refine ⟨w, inj ?_⟩
  change loc w / r (loc w) = u / r u
  rw [← comm, ← map_div, hw, hg]

/-- A fixed local signed value must vanish when a q-power of its class
is global and global images have inverted values. The local involution
is only used through its values on this character. -/
theorem exclude (odd : Odd q) (exponent : ∀ z : D, z^q = 1) (τ : D → D)
    (inverted : ∀ y, τ (localChar (loc y)) = (localChar (loc y))⁻¹)
    (m : ℕ) (x : L) (hx : x^(q^m : ℕ) ∈ Set.range loc)
    (fixed : τ (localChar x) = localChar x) : localChar x = 1 := by
  obtain ⟨y,hy⟩ := saturated_of_detection hq loc s r comm period inj globalChar localChar
    invariant detect lift m x hx
  have inv := inverted y
  rw [hy, fixed] at inv
  have sq : localChar x ^ 2 = 1 := by rw [pow_two, mul_eq_one_iff_eq_inv]; exact inv
  obtain ⟨n, hn⟩ := odd
  have h := exponent (localChar x)
  rwa [hn, pow_succ, pow_mul, sq, one_pow, one_mul] at h

end Detection

#print axioms rotation_difference
#print axioms subgroup_saturated
#print axioms saturated_of_rotation
#print axioms power_injective_of_rotation
#print axioms saturated_of_detection
#print axioms exclude

end Proofs.Beal.VariableSaturation
