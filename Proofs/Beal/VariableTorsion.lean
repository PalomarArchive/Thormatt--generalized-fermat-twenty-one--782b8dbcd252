module

public import Proofs.Beal.VariableSaturation

/-! # Character descent modulo the local branch classes

For a local rotation r let λ x = x / r x. Given a subgroup T of local
classes stable under r and closed under taking λ-preimages, enlarge the
image of localization by T. If all character values on T are fixed by
the local involution and the values on global images are inverted,
the enlarged image is saturated for powers of q.

In particular one can take T to be the rotation-fixed subgroup when the
local character detects its nonidentity elements. This is the situation
that arises when the quadratic branch splits at a residue place.
-/

@[expose] public section
namespace Proofs.Beal.VariableTorsion

variable {G L C D : Type*} [CommGroup G] [CommGroup L] [Group C] [Group D]
  {q : ℕ}

def fixedClasses (r : L →* L) : Subgroup L where
  carrier := {x | r x = x}
  one_mem' := map_one _
  mul_mem' := by
    intro x y hx hy
    exact (map_mul r x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' := by
    intro x hx
    exact (map_inv r x).trans (congrArg Inv.inv hx)

theorem mem_fixedClasses (r : L →* L) (x : L) :
    x ∈ fixedClasses r ↔ r x = x := Iff.rfl

/-- The difference of a class and its rotate has trivial character.
Thus a rotation-fixed difference must be the identity if the character
detects the rotation-fixed classes. -/
theorem preimage_fixed (r : L →* L) (localChar : L →* D)
    (invariant : ∀ x, localChar (r x) = localChar x)
    (faithful : ∀ x, r x = x → localChar x = 1 → x = 1)
    (x : L) (h : x / r x ∈ fixedClasses r) : x ∈ fixedClasses r := by
  apply Eq.symm
  apply div_eq_one.mp
  apply faithful _ h
  rw [map_div, invariant, div_self']

private theorem vanish (odd : Odd q) (exponent : ∀ z : D, z^q = 1)
    {z : D} (h : z = z⁻¹) : z = 1 := by
  have sq : z^2 = 1 := by rw [pow_two, mul_eq_one_iff_eq_inv]; exact h
  obtain ⟨n,hn⟩ := odd
  have e := exponent z
  rwa [hn, pow_succ, pow_mul, sq, one_pow, one_mul] at e

variable (hq : q.Prime) (odd : Odd q)
  (loc : G →* L) (s : G →* G) (r : L →* L)
  (comm : ∀ x, loc (s x) = r (loc x)) (period : ∀ x, r^[q] x = x)
  (globalChar : G →* C) (localChar : L →* D)
  (invariant : ∀ x, localChar (r x) = localChar x)
  (detect : ∀ x, localChar (loc x) = 1 → globalChar x = 1)
  (lift : ∀ x, globalChar x = 1 → ∃ y, y / s y = x)
  (exponent : ∀ z : D, z^q = 1) (τ : D →* D)
  (inverted : ∀ y, τ (localChar (loc y)) = (localChar (loc y))⁻¹)

include hq odd comm period invariant detect lift exponent inverted

/-- Descent of a local q-power preimage, modulo T. -/
theorem saturated_modulo (T : Subgroup L) (stable : ∀ x ∈ T, r x ∈ T)
    (preimage : ∀ x, x / r x ∈ T → x ∈ T)
    (fixed : ∀ t ∈ T, τ (localChar t) = localChar t)
    (m : ℕ) (x : L) (hx : x^(q^m : ℕ) ∈ loc.range ⊔ T) : x ∈ loc.range ⊔ T := by
  apply VariableSaturation.subgroup_saturated hq 1 (loc.range ⊔ T) r _
    (by simpa only [pow_one]) _ m x hx
  · intro u hu
    obtain ⟨_,⟨g,rfl⟩,t,ht,rfl⟩ := Subgroup.mem_sup.mp hu
    rw [map_mul, ← comm]
    exact Subgroup.mul_mem_sup ⟨s g,rfl⟩ (stable t ht)
  · intro u hu
    obtain ⟨_,⟨g,rfl⟩,t,ht,hgt⟩ := Subgroup.mem_sup.mp hu
    have val : localChar (loc g) = (localChar t)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← map_mul, hgt, map_div, invariant, div_self']
    have fix : τ (localChar (loc g)) = localChar (loc g) := by
      rw [val, map_inv, fixed t ht]
    have triv := vanish odd exponent (fix.symm.trans (inverted g))
    obtain ⟨w,hw⟩ := lift g (detect g triv)
    have ht' : u / loc w ∈ T := by
      apply preimage
      rw [map_div, div_div_div_comm, ← comm, ← map_div, hw, ← hgt, mul_div_cancel_left]
      exact ht
    exact Subgroup.mem_sup.mpr ⟨loc w,⟨w,rfl⟩,u / loc w,ht',mul_div_cancel _ _⟩

/-- The only possible fixed characters of such preimages come from T. -/
theorem character_modulo (T : Subgroup L) (stable : ∀ x ∈ T, r x ∈ T)
    (preimage : ∀ x, x / r x ∈ T → x ∈ T)
    (fixed : ∀ t ∈ T, τ (localChar t) = localChar t)
    (m : ℕ) (x : L) (hx : x^(q^m : ℕ) ∈ loc.range ⊔ T)
    (fx : τ (localChar x) = localChar x) :
    ∃ t ∈ T, localChar t = localChar x := by
  have hu := saturated_modulo hq odd loc s r comm period globalChar localChar
    invariant detect lift exponent τ inverted T stable preimage fixed m x hx
  obtain ⟨_,⟨g,rfl⟩,t,ht,rfl⟩ := Subgroup.mem_sup.mp hu
  rw [map_mul, map_mul, inverted, fixed t ht] at fx
  have triv := vanish odd exponent (mul_right_cancel fx.symm)
  exact ⟨t,ht,by rw [map_mul, triv, one_mul]⟩

/-- At a split branch, detection on the fixed subgroup suffices to
force the local character into the image of that subgroup. -/
theorem character_fixed_classes
    (faithful : ∀ x, r x = x → localChar x = 1 → x = 1)
    (fixed : ∀ x, r x = x → τ (localChar x) = localChar x)
    (m : ℕ) (x : L) (hx : x^(q^m : ℕ) ∈ Set.range loc)
    (fx : τ (localChar x) = localChar x) :
    ∃ t, r t = t ∧ localChar t = localChar x := by
  exact character_modulo hq odd loc s r comm period globalChar localChar
    invariant detect lift exponent τ inverted (fixedClasses r)
    (fun _ h => (mem_fixedClasses r _).mpr (congrArg r ((mem_fixedClasses r _).mp h)))
    (preimage_fixed r localChar invariant faithful) fixed m x
    ((show loc.range ≤ loc.range ⊔ fixedClasses r from le_sup_left) hx) fx

#print axioms preimage_fixed
#print axioms saturated_modulo
#print axioms character_modulo
#print axioms character_fixed_classes

end Proofs.Beal.VariableTorsion
