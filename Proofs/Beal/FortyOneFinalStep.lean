module

public import Proofs.Beal.FortyOneNumerators
public import Proofs.Beal.FortyOneDiskClass
import Mathlib.Tactic

/-! # From corrected local division to the signature (41, 41, 7)

A primitive signed solution supplies a pair of global points and a
weighted collection of samples with matching moments. The signed
character excludes every corrected division of that pair using these
samples. The local division implication is an explicit hypothesis.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneFinalStep

open FortyOneWitt (K W R residue π w)
open FortyOneFields (integerFrob)
open FortyOneCharacter (Branch combine first third fifth)
open FortyOneSamples (Index signed)
open FortyOneWittPoints (parameter gamma origin)
open FortyOneNumerators (δ RealParameter Pair)
open FortyOneCurves (globalD localD loc)
open FortyOneBases (baseMap realMap)
open FortyOneDiskClass (disk samples correction)
open FortyOneLocalPower (incl)

noncomputable section
set_option maxRecDepth 6000

/-- Moments of the actual sample parameters, reduced in the Witt residue field. -/
def Moments (b : Branch) (t₀ r : W) (n : Index → ℤ) : Prop :=
  let z := residue (origin b)
  let u := fun i => residue (parameter b i)
  (∑ i, (n i : K) * (u i + z^3*(u i)^7)) = residue r ∧
  (∑ i, (n i : K) * (5*((u i)^3-z^2*(u i)^7))) = residue r*(residue t₀)^2 ∧
  (∑ i, (n i : K) * (3*((u i)^5+z*(u i)^7))) = residue r*(residue t₀)^4

/-- The corrected division statement on the translated disk. -/
def LocalDivision : Prop :=
  ∀ (b : Branch) (t t₀ r : W) (m : ℕ) (ht : integerFrob t = t) (ht₀ : integerFrob t₀ = t₀)
    (n : Index → ℤ), 1 ≤ m → t-t₀ = 7^m*r → Moments b t₀ r n →
    ∃ (a c e : W) (ha : integerFrob a = a) (hc : integerFrob c = c) (he : integerFrob e = e),
      residue a = 1 ∧ residue c = 2 ∧ residue e = 3 ∧
      disk b t ht / disk b t₀ ht₀ = (samples b n * correction b a c e ha hc he)^(7^m : ℕ)

/-- A real parameter gives a class in the image of localization.
The zero parameter gives the identity class. -/
theorem real_localizes {b : Branch} {s : W} (hs : integerFrob s = s)
    (hr : RealParameter b s) : disk b s hs ∈ Set.range (loc b) := by
  rcases hr with rfl | ⟨ns,A,B,hc,hx,hy⟩
  · exact ⟨1, (map_one _).trans (FortyOneDiskClass.disk_zero b).symm⟩
  have hc' : realMap A ^ 7 = realMap B ^ 2 - globalD b := by
    rw [← map_pow, hc, map_sub, map_pow, FortyOneCurves.globalD_realMap]
  have ni := (map_ne_zero_iff incl FortyOneDiskClass.incl_injective).mpr ns
  refine ⟨FortyOneCover.pointIdealClass _ _ hc', ?_⟩
  rw [FortyOneDiskClass.disk_of_ne b s hs ns]
  apply FortyOneLocalization.point_class_map baseMap
    (show baseMap (globalD b) = localD b from rfl)
  · apply Subtype.ext
    rw [FortyOneBases.baseMap_apply, FortyOneDiskClass.X_val, add_comm]
    exact sub_eq_iff_eq_add.mp ((eq_div_iff (pow_ne_zero 2 ni)).mpr hx)
  · apply Subtype.ext
    rw [FortyOneBases.baseMap_apply, FortyOneDiskClass.Y_val]
    exact (eq_div_iff (pow_ne_zero 7 ni)).mpr hy

theorem delta_formula : residue δ = FortyOneTangents.delta ((π w)^7) := by
  have hi : (π w)^34 = ((π w)^7)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    exact FortyOneWitt.residue_primitive.pow_eq_one
  rw [δ, FortyOneBases.wittTrace, map_sub, map_ofNat, map_add, map_pow, map_pow]
  change 2 - ((π w)^7 + (π w)^34) = _
  rw [hi]
  rfl

private theorem scale_sum (n : Index → ℤ) (f : K → K) (a : K) (g : Index → K)
    (h : ∀ i : Index, f i = a * g i) :
    combine Finset.univ n Subtype.val f = a * ∑ i, (n i : K) * g i := by
  rw [combine, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h, mul_left_comm]

/-- Undoing the three powers of the scaling factor gives exactly the
three unscaled local moments, with the same obstructed signed product. -/
theorem weights {b : Branch} {t t₀ r : W} {m : ℕ} {l : K} (p : Pair b t t₀ r m l) :
    ∃ n : Index → ℤ, Moments b t₀ r n ∧ ¬ ∃ y : R, ((∏ i, signed b i ^ n i : Rˣ) : R) = y^7 := by
  have hg : residue (gamma b) * FortyOneDigit.den b (π w) = FortyOneDigit.num b (π w) := by
    have h := congrArg residue (FortyOneWittPoints.gamma_spec b)
    rw [map_mul, FortyOneWittPoints.map_den, FortyOneWittPoints.map_num] at h
    exact h
  obtain ⟨h₁,h₃,h₅⟩ := FortyOneTangents.scaled_targets FortyOneWitt.residue_primitive b hg
  rw [← delta_formula] at h₁ h₃ h₅
  obtain ⟨n,f₁,f₃,f₅,bad⟩ := FortyOneSamples.obstructed b p.scalar
  let u := fun i => residue (parameter b i)
  let z := residue (origin b)
  let g := residue (gamma b)
  have ng : g ≠ 0 := by
    rw [show g = π (FortyOneSamples.Γ b) from FortyOneWittPoints.residue_gamma b]
    exact FortyOneSamples.gamma_nonzero b
  have eu (i : Index) : (i:K) = g * u i := by
    simpa only [g,u,map_mul] using (FortyOneWittPoints.parameter_normalization b i).symm
  have ez : z = -g^2 := by simp only [z,g,origin,map_neg,map_pow]
  refine ⟨n,?_,bad⟩
  have e₁ := scale_sum n first g (fun i => u i + z^3*(u i)^7)
    (by intro i; rw [first,eu,ez]; ring)
  have e₃ := scale_sum n third (g^3) (fun i => 5*((u i)^3-z^2*(u i)^7))
    (by intro i; rw [third,eu,ez]; ring)
  have e₅ := scale_sum n fifth (g^5) (fun i => 3*((u i)^5+z*(u i)^7))
    (by intro i; rw [fifth,eu,ez]; ring)
  refine ⟨?_,?_,?_⟩
  · have h := p.moments 1 (by decide)
    rw [Nat.sub_self, pow_zero, mul_one] at h
    apply mul_left_cancel₀ ng
    rw [← e₁, f₁, ← h₁, h, mul_left_comm]
  · have h := p.moments 3 (by decide)
    apply mul_left_cancel₀ (pow_ne_zero 3 ng)
    rw [← e₃, f₃, ← h₃, h, mul_left_comm]
  · have h := p.moments 5 (by decide)
    apply mul_left_cancel₀ (pow_ne_zero 5 ng)
    rw [← e₅, f₅, ← h₅, h, mul_left_comm]

/-- The difference of the real points cannot be the indicated power
for any correction preserving the three residue classes. -/
theorem exclude {b : Branch} {t t₀ r : W} {m : ℕ} {l : K} (p : Pair b t t₀ r m l)
    (n : Index → ℤ) (bad : ¬ ∃ y : R, ((∏ i, signed b i ^ n i : Rˣ) : R) = y^7)
    (a c e : W) (ha : integerFrob a = a) (hc : integerFrob c = c) (he : integerFrob e = e)
    (ra : residue a = 1) (rc : residue c = 2) (re : residue e = 3) :
    disk b t p.fixed / disk b t₀ p.fixed₀ ≠
      (samples b n * correction b a c e ha hc he)^(7^m : ℕ) := by
  obtain ⟨P,hP⟩ := real_localizes p.fixed p.point
  obtain ⟨Q,hQ⟩ := real_localizes p.fixed₀ p.point₀
  intro h
  apply FortyOneDiskClass.exclude_corrected b n bad a c e ha hc he ra rc re m
  exact ⟨P/Q, by rw [map_div, hP, hQ, h]⟩

/-- A solution yields explicit witnesses to failure of corrected local
division, with the weights having all three prescribed moments. -/
theorem obstruction {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^41+b^41=c^7) (hn : a*b*c ≠ 0) :
    ∃ (br : Branch) (t t₀ r : W) (m : ℕ) (l : K) (p : Pair br t t₀ r m l)
      (n : Index → ℤ), Moments br t₀ r n ∧
      ∀ (x y z : W) (hx : integerFrob x = x) (hy : integerFrob y = y)
        (hz : integerFrob z = z), residue x = 1 → residue y = 2 → residue z = 3 →
        disk br t p.fixed / disk br t₀ p.fixed₀ ≠
          (samples br n * correction br x y z hx hy hz)^(7^m : ℕ) := by
  obtain ⟨br,t,t₀,r,m,l,p⟩ := FortyOneNumerators.parameters hg he hn
  obtain ⟨n,hm,bad⟩ := weights p
  exact ⟨br,t,t₀,r,m,l,p,n,hm,exclude p n bad⟩

/-- Conditional signature theorem for primitive signed inputs. -/
theorem no_solution (div : LocalDivision) {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^41+b^41=c^7) (hn : a*b*c ≠ 0) : False := by
  obtain ⟨br,t,t₀,r,m,_,p,n,hm,ban⟩ := obstruction hg he hn
  obtain ⟨x,y,z,hx,hy,hz,rx,ry,rz,h⟩ :=
    div br t t₀ r m p.fixed p.fixed₀ n p.positive p.difference hm
  exact ban x y z hx hy hz rx ry rz h

#print axioms real_localizes
#print axioms weights
#print axioms obstruction
#print axioms no_solution

end
end Proofs.Beal.FortyOneFinalStep
