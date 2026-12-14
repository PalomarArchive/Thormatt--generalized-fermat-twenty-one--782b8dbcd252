module

public import Proofs.Beal.FortyOneFixed
public import Proofs.Beal.FortyOneLocalization
import Mathlib.Tactic

/-! # Seventh-power saturation on the nonsplit cyclic cover

For a rotation ρ of order seven with no nontrivial fixed class, the sum
of the seven rotations vanishes in additive notation. The sixth power
of 1 − ρ is therefore seven times an integral polynomial in ρ. This gives
injectivity of seventh powers and converts division by seven into six
successive divisions by 1 − ρ.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneSaturation
open FortyOneCover FortyOneCyclic FortyOneLocalization
noncomputable section

section Groups
variable {G L : Type*} [CommGroup G] [CommGroup L]

private def step (r : L →* L) (x : L) := x / r x

-- In additive notation, −ρ + 2ρ² − 3ρ³ + 2ρ⁴ − ρ⁵.
private def multiplier (r : L →* L) (x : L) :=
  (r (r x))^2 * (r (r (r (r x))))^2 /
    (r x * (r (r (r x)))^3 * r (r (r (r (r x)))))

private theorem sixth (r : L →* L) (period : ∀ x, r (r (r (r (r (r (r x)))))) = x)
    (inj : Function.Injective (fun x => x / r x)) (x : L) :
    (step r)^[6] x = multiplier r (x^7) := by
  let v := x * r x * r (r x) * r (r (r x)) * r (r (r (r x))) *
    r (r (r (r (r x)))) * r (r (r (r (r (r x)))))
  have fix : r v = v := by simp only [v, map_mul, period]; ac_rfl
  have one : v = 1 := inj (by
    change v / r v = 1 / r 1
    rw [fix, map_one, div_self', div_self'])
  have sum := congrArg Additive.ofMul one
  simp only [v, ofMul_mul, ofMul_one] at sum
  apply Additive.ofMul.injective
  change Additive.ofMul (step r (step r (step r (step r (step r (step r x)))))) = _
  simp only [step, multiplier, _root_.map_div, map_pow, ofMul_div, ofMul_mul, ofMul_pow]
  linear_combination (norm := abel) sum

/-- Injectivity of the rotation difference implies that of seventh powers. -/
theorem seventh_injective_of_rotation (r : L →* L)
    (period : ∀ x, r (r (r (r (r (r (r x)))))) = x)
    (inj : Function.Injective (fun x => x / r x)) :
    Function.Injective (fun x : L => x^7) := by
  intro x y eq
  apply (show Function.Injective (step r) from inj).iterate 6
  rw [sixth r period inj, sixth r period inj]
  exact congrArg (multiplier r) eq

/-- If every local rotation preimage of a global class is global, the
same holds for every local seventh-power preimage, at arbitrary depth. -/
theorem saturated_of_rotation (loc : G →* L) (s : G →* G) (r : L →* L)
    (comm : ∀ x, loc (s x) = r (loc x))
    (period : ∀ x, r (r (r (r (r (r (r x)))))) = x)
    (inj : Function.Injective (fun x => x / r x))
    (once : ∀ x, x / r x ∈ Set.range loc → x ∈ Set.range loc)
    (m : ℕ) (q : L) (hq : q^(7^m : ℕ) ∈ Set.range loc) : q ∈ Set.range loc := by
  have iterate (n : ℕ) (x : L) (h : (step r)^[n] x ∈ Set.range loc) : x ∈ Set.range loc := by
    induction n generalizing x with
    | zero => exact h
    | succ n ih => exact once x (ih (step r x) h)
  induction m generalizing q with
  | zero => simpa using hq
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih (q^7) (by rw [← pow_mul, ← pow_succ']; exact hq)
    apply iterate 6
    rw [sixth r period inj, ← hp]
    exact ⟨multiplier s p, by simp only [multiplier, _root_.map_div, map_pow, map_mul, comm]⟩

end Groups

section Cover
variable {k : Type*} [Field k] (d r : k) (hr : IsPrimitiveRoot r 7)
  [IsDedekindDomain (Cover d)] [Fact (Irreducible (branchPoly d))]

include hr in
/-- Seventh powers on the affine class group of the nonsplit cover are
injective, with no hypothesis on the finiteness of that group. -/
theorem seventh_injective :
    Function.Injective (fun P : ClassGroup (Cover d) => P^7) :=
  seventh_injective_of_rotation (rotateClass r hr.pow_eq_one) (class_period d r hr)
    (FortyOneFixed.isogeny_injective d r hr)

include hr in
theorem power_injective (m : ℕ) :
    Function.Injective (fun P : ClassGroup (Cover d) => P^(7^m : ℕ)) := by
  induction m with
  | zero => intro P Q h; simpa using h
  | succ m ih =>
    intro P Q h
    apply seventh_injective d r hr
    apply ih
    simpa only [pow_succ' 7 m, pow_mul] using h

theorem classes_exponent {T : Type*} [Field T] (v : SeventhClasses T) : v^7 = 1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (seventhPowers T) v
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

variable {d} {T : Type*} [Field T] [Algebra k T]

theorem signed_isogeny (B : T) (hB : B^2 = algebraMap k T d) (P : ClassGroup (Cover d)) :
    signedCharacter B hB (P / rotateClass r hr.pow_eq_one P) = 1 := by
  let v := signedCharacter B hB (P / rotateClass r hr.pow_eq_one P)
  have four : v^4 = 1 := character_isogeny B hB r hr.pow_eq_one P
  calc
    v = v^7 * v := by rw [classes_exponent]; exact (one_mul v).symm
    _ = (v^4)^2 := by rw [← pow_mul, ← pow_succ]
    _ = 1 := by rw [four, one_pow]

end Cover

section Localization
variable {k l T U : Type*} [Field k] [Field l] [Field T] [Field U]
  [Algebra k T] [Algebra l U] (i : k →+* l) {d : k} {e : l} (h : i d = e)
  [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)]
  [Fact (Irreducible (branchPoly d))] [Fact (Irreducible (branchPoly e))]

/-- Detection is required only on characters of global classes. Global
division by 1 − ρ is needed only on the kernel of that character. -/
theorem saturated (r : k) (hr : IsPrimitiveRoot r 7)
    (B : T) (hB : B^2 = algebraMap k T d) (b : U) (hb : b^2 = algebraMap l U e)
    (detect : ∀ P, signedCharacter b hb (classMap i h P) = 1 → signedCharacter B hB P = 1)
    (lift : ∀ P, signedCharacter B hB P = 1 → ∃ W, W / rotateClass r hr.pow_eq_one W = P)
    (m : ℕ) (q : ClassGroup (Cover e)) (hq : q^(7^m : ℕ) ∈ Set.range (classMap i h)) :
    q ∈ Set.range (classMap i h) := by
  have hi : IsPrimitiveRoot (i r) 7 := hr.map_of_injective i.injective
  have inj := FortyOneFixed.isogeny_injective e (i r) hi
  apply saturated_of_rotation (classMap i h) (rotateClass r hr.pow_eq_one)
    (rotateClass (i r) hi.pow_eq_one) (rotate_commutes i h r _ (i r) _ rfl)
    (class_period e (i r) hi) inj _ m q hq
  rintro x ⟨p,hp⟩
  obtain ⟨w,hw⟩ := lift p (detect p (by rw [hp]; exact signed_isogeny (i r) hi b hb x))
  refine ⟨w, inj ?_⟩
  change classMap i h w / rotateClass (i r) hi.pow_eq_one (classMap i h w) = _
  rw [← rotate_commutes i h r hr.pow_eq_one (i r) hi.pow_eq_one rfl,
    ← _root_.map_div, hw, hp]

end Localization

#print axioms seventh_injective
#print axioms power_injective
#print axioms saturated

end
end Proofs.Beal.FortyOneSaturation
