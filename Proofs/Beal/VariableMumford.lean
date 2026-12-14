module

public import Proofs.Beal.VariableCover
public import Proofs.Beal.ElevenMumfordReduce
import Mathlib.Tactic

/-! # Bounded representatives on an odd-degree hyperelliptic curve

The quadratic presentation lets us factor an ideal into a principal factor
and a graph. Replacing u by the monic associate of (X^N+d-v²)/u decreases
the degree whenever it exceeds the genus. The resulting graph avoids x = 0
because the two branch ordinates are conjugate over the ground field.

The coordinate and reduction arguments generalize FortyOneMumford. The final class comparison takes place on the cyclic cover.
-/

@[expose] public section
namespace Proofs.Beal.VariableMumford

open Polynomial VariableCover
open ElevenMumfordReduce (IdealClassEquiv span_pair_mul_span_singleton)
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] {c d : k} {N : ℕ}

section Form
open Ideal

section coordinates
@[simp] theorem re_algebraMap_mul (p : k[X]) (z : CoordinateRing N c) :
    (algebraMap k[X] _ p * z).re = p * z.re := by
  simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]

@[simp] theorem im_algebraMap_mul (p : k[X]) (z : CoordinateRing N c) :
    (algebraMap k[X] _ p * z).im = p * z.im := by
  simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]

/-- Multiplication by `y` sends `a + b y` to `b f + a y`. Its second coordinate is `a`. -/
@[simp] theorem im_ordinate_mul (z : CoordinateRing N c) : (ordinate N c * z).im = z.re := by
  simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

@[simp] theorem re_ordinate_mul (z : CoordinateRing N c) :
    (ordinate N c * z).re = branchPolynomial N c * z.im := by
  simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

/-- The odd degree rules out equality with a square. -/
theorem sub_sq_ne_zero [Fact (Odd N)] (v : k[X]) : branchPolynomial N c - v ^ 2 ≠ 0 := by
  intro h
  have hd := congrArg natDegree (sub_eq_zero.mp h)
  rw [natDegree_pow, branchPolynomial, natDegree_X_pow_sub_C] at hd
  obtain ⟨j,hj⟩ := (Fact.out : Odd N)
  omega

end coordinates

/-! ## Two auxiliary ideals of `k[X]` attached to an ideal of `A` -/

section aux

variable (I : Ideal (CoordinateRing N c))

/-- The ideal of second coordinates `{ im z : z ∈ I }`. -/
def imIdeal : Ideal k[X] where
  carrier := {p | ∃ z ∈ I, z.im = p}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, I.add_mem hz hw, by simp⟩
  zero_mem' := ⟨0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro a _ ⟨z, hz, rfl⟩
    exact ⟨algebraMap k[X] _ a * z, I.mul_mem_left _ hz, by simp⟩

/-- The ideal `{ p : h p ∈ I }`. -/
def quotIdeal (h : k[X]) : Ideal k[X] where
  carrier := {p | algebraMap k[X] (CoordinateRing N c) (h * p) ∈ I}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, mul_add, map_add] at hp hq ⊢
    exact I.add_mem hp hq
  zero_mem' := by simp
  smul_mem' := by
    intro a p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hp ⊢
    rw [mul_left_comm, map_mul]
    exact I.mul_mem_left _ hp

theorem mem_imIdeal {I : Ideal (CoordinateRing N c)} {z : CoordinateRing N c} (hz : z ∈ I) :
    z.im ∈ imIdeal I := ⟨z, hz, rfl⟩

/-- The contraction `I ∩ k[X]` lies in `imIdeal I`. -/
theorem mem_imIdeal_of_algebraMap_mem {I : Ideal (CoordinateRing N c)} {r : k[X]}
    (hr : algebraMap k[X] _ r ∈ I) : r ∈ imIdeal I :=
  ⟨ordinate N c * algebraMap k[X] _ r, I.mul_mem_left _ hr, by
    rw [im_ordinate_mul, QuadraticAlgebra.algebraMap_re]⟩

theorem imIdeal_ne_bot {I : Ideal (CoordinateRing N c)} (hI : I ≠ ⊥) : imIdeal I ≠ ⊥ := by
  intro hP
  apply hI
  rw [eq_bot_iff]
  intro z hz
  have h1 : z.im = 0 := by
    have := mem_imIdeal hz
    rwa [hP, mem_bot] at this
  have h2 : z.re = 0 := by
    have := mem_imIdeal (I.mul_mem_left (ordinate N c) hz)
    rwa [hP, mem_bot, im_ordinate_mul] at this
  rw [mem_bot]
  exact QuadraticAlgebra.ext h2 h1

end aux

/-! ## The Mumford form -/

/-- **Mumford form.** Every nonzero ideal of `k[X][y]/(y² − (X⁷ − c))` is
`(h) · (u, y − v)` with `h ≠ 0`, `u` monic, `deg v < deg u` and `u ∣ v² − f`. -/
theorem exists_mumford_form [Fact (Odd N)] (I : Ideal (CoordinateRing N c)) (hI : I ≠ ⊥) :
    ∃ (h u v : k[X]), h ≠ 0 ∧ u.Monic ∧ v.degree < u.degree ∧
      u ∣ v ^ 2 - branchPolynomial N c ∧
      I = Ideal.span {algebraMap k[X] (CoordinateRing N c) h} *
        Ideal.span {algebraMap k[X] (CoordinateRing N c) u,
          ordinate N c - algebraMap k[X] (CoordinateRing N c) v} := by
  set ι := algebraMap k[X] (CoordinateRing N c) with hι
  set y := ordinate N c
  -- Step 1. the ideal of second coordinates is `(h)`, `h ≠ 0`.
  set h := Submodule.IsPrincipal.generator (imIdeal I) with hh
  have hP (p : k[X]) : p ∈ imIdeal I ↔ h ∣ p :=
    Submodule.IsPrincipal.mem_iff_generator_dvd _
  have h0 : h ≠ 0 := fun h0 =>
    imIdeal_ne_bot hI ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr h0)
  -- Step 2. an element `z₀ = h (y − v₀)` of `I`.
  obtain ⟨z₀, hz₀, hz₀im⟩ := Submodule.IsPrincipal.generator_mem (imIdeal I)
  obtain ⟨w, hw⟩ := (hP _).mp (mem_imIdeal (I.mul_mem_left y hz₀))
  rw [im_ordinate_mul] at hw
  set v₀ := -w
  have hz₀' : z₀ = ι h * (y - ι v₀) := by
    rw [eq_re_add_im_mul N z₀, hz₀im, hw]
    simp only [v₀, map_mul, map_neg]
    ring
  -- Step 3. `{p : h p ∈ I} = (u)` with `u` monic.
  set g := Submodule.IsPrincipal.generator (quotIdeal I h)
  have hQ (p : k[X]) : p ∈ quotIdeal I h ↔ g ∣ p :=
    Submodule.IsPrincipal.mem_iff_generator_dvd _
  have hfv : branchPolynomial N c - v₀ ^ 2 ∈ quotIdeal I h := by
    change ι (h * (branchPolynomial N c - v₀ ^ 2)) ∈ I
    have he : ι (h * (branchPolynomial N c - v₀ ^ 2)) = (y + ι v₀) * z₀ := by
      rw [hz₀', map_mul, map_sub, ← ordinate_sq]
      simp only [map_pow]
      ring
    rw [he]
    exact I.mul_mem_left _ hz₀
  have hg0 : g ≠ 0 := by
    intro hg
    have := (hQ _).mp hfv
    rw [hg, zero_dvd_iff] at this
    exact sub_sq_ne_zero v₀ this
  set u := g * C g.leadingCoeff⁻¹ with hu
  have hum : u.Monic := monic_mul_leadingCoeff_inv hg0
  have hug : u ∣ g := ⟨C g.leadingCoeff, by
    rw [hu, mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), C_1, mul_one]⟩
  have huQ : u ∈ quotIdeal I h :=
    (quotIdeal I h).mul_mem_right _ (Submodule.IsPrincipal.generator_mem _)
  have hQu (p : k[X]) (hp : p ∈ quotIdeal I h) : u ∣ p := hug.trans ((hQ p).mp hp)
  -- Step 4. reduce `v₀` modulo `u`.
  set v := v₀ %ₘ u
  set q := v₀ /ₘ u
  have hv₀ : v₀ = v + u * q := (modByMonic_add_div v₀ u).symm
  refine ⟨h, u, v, h0, hum, degree_modByMonic_lt v₀ hum, ?_, ?_⟩
  · -- `u ∣ v² − f`
    obtain ⟨t, ht⟩ := hQu _ hfv
    refine ⟨-t - q * (2 * v + u * q), ?_⟩
    linear_combination (-1 : k[X]) * ht - (v + u * q + v₀) * hv₀
  · apply le_antisymm
    · -- `I ⊆ (h)(u, y − v)`
      intro z hz
      obtain ⟨b, hb⟩ := (hP _).mp (mem_imIdeal hz)
      have hr : ι (z.re - b * (-(h * v₀))) ∈ I := by
        have he : ι (z.re - b * (-(h * v₀))) = z - ι b * z₀ := by
          conv_rhs => rw [eq_re_add_im_mul N z, hb, hz₀']
          simp only [map_sub, map_mul, map_neg]
          ring
        rw [he]
        exact I.sub_mem hz (I.mul_mem_left _ hz₀)
      obtain ⟨s, hs⟩ := (hP _).mp (mem_imIdeal_of_algebraMap_mem hr)
      have hsQ : s ∈ quotIdeal I h := by
        change ι (h * s) ∈ I
        rwa [← hs]
      obtain ⟨t, ht⟩ := hQu _ hsQ
      have hzre : z.re = h * (u * t) - b * h * v₀ := by
        linear_combination hs + ht * h
      have hzf : z = ι h * (ι (t - b * q) * ι u + ι b * (y - ι v)) := by
        rw [eq_re_add_im_mul N z, hzre, hb, hv₀]
        simp only [map_sub, map_mul, map_add]
        ring
      rw [hzf]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩)
    · -- `(h)(u, y − v) ⊆ I`
      rw [Ideal.mul_le]
      intro a ha e he
      obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.mp he
      have h1 : ι h * ι u ∈ I := by rw [← map_mul]; exact huQ
      have h2 : ι h * (y - ι v) ∈ I := by
        have he2 : ι h * (y - ι v) = z₀ + ι (h * u) * ι q := by
          rw [hz₀', hv₀]
          simp only [map_add, map_mul]
          ring
        rw [he2]
        exact I.add_mem hz₀ (I.mul_mem_right _ huQ)
      have he3 : a' * ι h * (α * ι u + β * (y - ι v)) =
          a' * α * (ι h * ι u) + a' * β * (ι h * (y - ι v)) := by ring
      rw [he3]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)

end Form

section Reduction

local notation "ι" => algebraMap k[X] (CoordinateRing N c)

theorem ordinate_sub_mul_add (v : k[X]) :
    (ordinate N c - ι v) * (ordinate N c + ι v) = ι (branchPolynomial N c - v ^ 2) := by
  rw [map_sub, map_pow, ← ordinate_sq]
  ring

theorem ordinate_sub_ne_zero (v : k[X]) : ordinate N c - ι v ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [ordinate, QuadraticAlgebra.algebraMap_im] at this

theorem algebraMap_ne_zero {p : k[X]} (hp : p ≠ 0) : ι p ≠ 0 :=
  fun h => hp (QuadraticAlgebra.algebraMap_injective (h.trans (map_zero _).symm))

/-! ### Mumford ideals -/

/-- The Mumford ideal `(u, y − v)`. -/
noncomputable def mumfordIdeal (N : ℕ) (c : k) (u v : k[X]) : Ideal (CoordinateRing N c) :=
  Ideal.span {algebraMap k[X] (CoordinateRing N c) u, ordinate N c - algebraMap k[X] (CoordinateRing N c) v}

theorem mumfordIdeal_ne_bot (u v : k[X]) : mumfordIdeal N c u v ≠ ⊥ := by
  intro h
  have hm : ordinate N c - ι v ∈ mumfordIdeal N c u v := Ideal.subset_span (by simp)
  rw [h, Ideal.mem_bot] at hm
  exact ordinate_sub_ne_zero v hm

/-- The second entry only matters modulo the first. -/
theorem mumfordIdeal_congr {u v v' : k[X]} (h : u ∣ v - v') :
    mumfordIdeal N c u v = mumfordIdeal N c u v' := by
  obtain ⟨t, ht⟩ := h
  have he : ordinate N c - ι v = (ordinate N c - ι v') + (-ι t) * ι u := by
    rw [sub_eq_iff_eq_add.mp ht, map_add, map_mul]; ring
  rw [mumfordIdeal, mumfordIdeal, he, Ideal.span_pair_add_mul_left]

/-- Scaling the first entry by a nonzero constant changes nothing. -/
theorem mumfordIdeal_mul_C {a : k} (ha : a ≠ 0) (u v : k[X]) :
    mumfordIdeal N c (u * C a) v = mumfordIdeal N c u v := by
  have hu : IsUnit (ι (C a)) := (isUnit_C.mpr (Ne.isUnit ha)).map ι
  rw [mumfordIdeal, mumfordIdeal, Ideal.span_insert, Ideal.span_insert (ι u), map_mul,
    Ideal.span_singleton_mul_right_unit hu]

/-! ### The direct identity and the reduction step (no hypotheses) -/

/-- If `u w = f − v²` then `(u, y − v)·(w) = (w, y + v)·(y − v)`. -/
theorem mumfordIdeal_mul_span_eq {u w v : k[X]} (h : u * w = branchPolynomial N c - v ^ 2) :
    mumfordIdeal N c u v * Ideal.span {ι w} =
      mumfordIdeal N c w (-v) * Ideal.span {ordinate N c - ι v} := by
  have key : ι u * ι w = (ordinate N c + ι v) * (ordinate N c - ι v) := by
    rw [← map_mul, h, mul_comm, ordinate_sub_mul_add]
  rw [mumfordIdeal, mumfordIdeal, span_pair_mul_span_singleton, span_pair_mul_span_singleton,
    key, map_neg, sub_neg_eq_add, Set.pair_comm, mul_comm (ordinate N c - ι v) (ι w)]

/-- The quotient `(f − v²)/u`. -/
noncomputable def reduceQuot (N : ℕ) (c : k) (u v : k[X]) : k[X] := (branchPolynomial N c - v ^ 2) / u

/-- The reduced first entry is the monic associate of `(f − v²)/u` (this is `normalize`). -/
noncomputable def reduceU (N : ℕ) (c : k) (u v : k[X]) : k[X] :=
  reduceQuot N c u v * C (reduceQuot N c u v).leadingCoeff⁻¹

/-- The reduced second entry `(−v) mod u'`. -/
noncomputable def reduceV (N : ℕ) (c : k) (u v : k[X]) : k[X] := (-v) % reduceU N c u v

section step

variable {u v : k[X]} (hu : u ≠ 0) (hd : u ∣ v ^ 2 - branchPolynomial N c)
include hu hd

theorem mul_reduceQuot : u * reduceQuot N c u v = branchPolynomial N c - v ^ 2 := by
  apply EuclideanDomain.mul_div_cancel' hu
  rw [← neg_sub]
  exact dvd_neg.mpr hd

variable [Fact (Odd N)]

theorem reduceQuot_ne_zero : reduceQuot N c u v ≠ 0 := by
  intro h
  have := mul_reduceQuot hu hd
  rw [h, mul_zero] at this
  exact sub_sq_ne_zero v this.symm

theorem reduceU_monic : (reduceU N c u v).Monic :=
  monic_mul_leadingCoeff_inv (reduceQuot_ne_zero hu hd)

theorem reduceU_ne_zero : reduceU N c u v ≠ 0 := (reduceU_monic hu hd).ne_zero

theorem reduceU_mul_C : reduceU N c u v * C (reduceQuot N c u v).leadingCoeff = reduceQuot N c u v := by
  have hl : (reduceQuot N c u v).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (reduceQuot_ne_zero hu hd)
  rw [reduceU, mul_assoc, ← C_mul, inv_mul_cancel₀ hl, C_1, mul_one]

theorem degree_reduceV_lt : (reduceV N c u v).degree < (reduceU N c u v).degree :=
  degree_mod_lt _ (reduceU_ne_zero hu hd)

omit hu hd in
omit [Fact (Odd N)] in
theorem reduceU_dvd_reduceV_add : reduceU N c u v ∣ reduceV N c u v - (-v) := by
  have h := EuclideanDomain.div_add_mod (-v) (reduceU N c u v)
  refine ⟨-((-v) / reduceU N c u v), ?_⟩
  rw [reduceV]
  linear_combination h

/-- The reduced pair is again a Mumford pair. -/
theorem reduceU_dvd : reduceU N c u v ∣ reduceV N c u v ^ 2 - branchPolynomial N c := by
  obtain ⟨t, ht⟩ := reduceU_dvd_reduceV_add (N:=N) (c := c) (u := u) (v := v)
  have h1 := mul_reduceQuot hu hd
  have h2 := reduceU_mul_C hu hd
  refine ⟨reduceU N c u v * t ^ 2 - 2 * v * t - u * C (reduceQuot N c u v).leadingCoeff, ?_⟩
  rw [sub_eq_iff_eq_add.mp ht]
  linear_combination h1 + u * h2

/-- `reduceU` is the normalization of `(f − v²)/u`. -/
theorem reduceU_eq_normalize [DecidableEq k] : reduceU N c u v = normalize (reduceQuot N c u v) := by
  rw [normalize_apply, coe_normUnit_of_ne_zero (reduceQuot_ne_zero hu hd), reduceU]

theorem mumfordIdeal_reduceU (w : k[X]) :
    mumfordIdeal N c (reduceU N c u v) w = mumfordIdeal N c (reduceQuot N c u v) w :=
  mumfordIdeal_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr (reduceQuot_ne_zero hu hd))) _ _

theorem mumfordIdeal_reduce_eq :
    mumfordIdeal N c (reduceU N c u v) (reduceV N c u v) = mumfordIdeal N c (reduceQuot N c u v) (-v) := by
  rw [mumfordIdeal_congr (reduceU_dvd_reduceV_add (N:=N) (c := c) (u := u) (v := v)), mumfordIdeal_reduceU hu hd]

/-- Reduction preserves the class via `(u, y−v)·((f−v²)/u) = (u', y−v')·(y−v)`. -/
theorem mumfordIdeal_reduce_mul :
    mumfordIdeal N c u v * Ideal.span {ι (reduceQuot N c u v)} =
      mumfordIdeal N c (reduceU N c u v) (reduceV N c u v) * Ideal.span {ordinate N c - ι v} := by
  rw [mumfordIdeal_reduce_eq hu hd]
  exact mumfordIdeal_mul_span_eq (mul_reduceQuot hu hd)

theorem mumfordIdeal_reduce_equiv :
    IdealClassEquiv (mumfordIdeal N c u v) (mumfordIdeal N c (reduceU N c u v) (reduceV N c u v)) :=
  ⟨_, _, algebraMap_ne_zero (reduceQuot_ne_zero hu hd), ordinate_sub_ne_zero v,
    mumfordIdeal_reduce_mul hu hd⟩

/-- The degree drops as soon as `deg u > N / 2`. -/
theorem natDegree_reduceU_lt (hv : v.degree < u.degree) (h4 : N / 2 < u.natDegree) :
    (reduceU N c u v).natDegree < u.natDegree := by
  have hq := reduceQuot_ne_zero hu hd
  have hl : (reduceQuot N c u v).leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
  have hsum : u.natDegree + (reduceQuot N c u v).natDegree =
      (branchPolynomial N c - v ^ 2).natDegree := by
    rw [← mul_reduceQuot hu hd, natDegree_mul hu hq]
  have hle := natDegree_sub_le (branchPolynomial N c) (v ^ 2)
  rw [show (branchPolynomial N c).natDegree = N from natDegree_X_pow_sub_C _, natDegree_pow] at hle
  rw [reduceU, natDegree_mul_C hl]
  have hvu : v.natDegree = 0 ∨ v.natDegree < u.natDegree := by
    by_cases hv0 : v = 0
    · left; rw [hv0, natDegree_zero]
    · exact Or.inr (natDegree_lt_natDegree hv0 hv)
  rcases hvu with h0 | h0 <;> rcases le_total N (2 * v.natDegree) with h7 | h7
  · rw [max_eq_right h7] at hle; omega
  · rw [max_eq_left h7] at hle; omega
  · rw [max_eq_right h7] at hle; omega
  · rw [max_eq_left h7] at hle; omega

end step

/-- Every Mumford pair is equivalent to one with `deg u₀ ≤ N / 2`. -/
theorem mumford_normal_form [Fact (Odd N)] [IsDomain (CoordinateRing N c)] (u v : k[X]) (hu : u.Monic)
    (hd : u ∣ v ^ 2 - branchPolynomial N c) (hv : v.degree < u.degree) :
    ∃ u₀ v₀ : k[X], u₀.Monic ∧ u₀.natDegree ≤ N / 2 ∧ v₀.degree < u₀.degree ∧
      u₀ ∣ v₀ ^ 2 - branchPolynomial N c ∧
      IdealClassEquiv (mumfordIdeal N c u v) (mumfordIdeal N c u₀ v₀) := by
  induction hn : u.natDegree using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    by_cases h3 : n ≤ N / 2
    · exact ⟨u, v, hu, hn ▸ h3, hv, hd, IdealClassEquiv.refl _⟩
    · have h0 := hu.ne_zero
      obtain ⟨u₀, v₀, h₁, h₂, h₃, h₄, h₅⟩ := ih _ (hn ▸ natDegree_reduceU_lt h0 hd hv (by omega))
        (reduceU N c u v) (reduceV N c u v) (reduceU_monic h0 hd) (reduceU_dvd h0 hd)
        (degree_reduceV_lt h0 hd) rfl
      exact ⟨u₀, v₀, h₁, h₂, h₃, h₄, (mumfordIdeal_reduce_equiv h0 hd).trans h₅⟩

end Reduction

/-- The graph ideal viewed on the cyclic cover. -/
def graph (N : ℕ) (d : k) (u v : k[X]) : Ideal (Cover N d) := (mumfordIdeal N (-d) u v).map (fromCurve N d)

theorem graph_span (u v : k[X]) :
    graph N d u v = Ideal.span {atX N d u, y N d - atX N d v} := by
  simp only [graph, mumfordIdeal, Ideal.map_span, Set.image_pair, map_sub, fromCurve_y, fromCurve_poly]

theorem graph_ne_zero (u v : k[X]) : graph N d u v ≠ ⊥ :=
  (Ideal.map_eq_bot_iff_of_injective (curveEquiv N d).symm.injective).not.mpr (mumfordIdeal_ne_bot u v)

def graphIdeal (N : ℕ) (d : k) [IsDedekindDomain (Cover N d)] (u v : k[X]) : (Ideal (Cover N d))⁰ :=
  ⟨graph N d u v, mem_nonZeroDivisors_of_ne_zero (graph_ne_zero u v)⟩

theorem avoids_zero [Fact (Odd N)] [Fact (Irreducible (branchPoly d))] {u v : k[X]}
    (hd : u ∣ v^2 - branchPolynomial N (-d)) : u.eval 0 ≠ 0 := by
  intro hz
  obtain ⟨w, hw⟩ := hd
  have h := congrArg (eval 0) hw
  simp [branchPolynomial, hz, (Fact.out : Odd N).pos.ne'] at h
  have root : IsRoot (branchPoly d) (v.eval 0) := by
    rw [IsRoot, branchPoly, eval_sub, eval_pow, eval_X, eval_C]
    exact h
  have eq := degree_eq_one_of_irreducible_of_root (Fact.out : Irreducible (branchPoly d)) root
  have n : (branchPoly d).natDegree = 1 := natDegree_eq_of_degree_eq_some eq
  rw [branchPoly, natDegree_X_pow_sub_C] at n
  contradiction

/-- Every class of the cyclic cover has a reduced graph representative
of degree at most the genus, disjoint from the branch prime. -/
theorem representative [Fact (Odd N)] [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover N d)]
    (P : ClassGroup (Cover N d)) :
    ∃ u v : k[X], u.Monic ∧ u.natDegree ≤ N / 2 ∧ v.degree < u.degree ∧ u.eval 0 ≠ 0 ∧
      u ∣ branchPolynomial N (-d) - v^2 ∧ P = ClassGroup.mk0 (graphIdeal N d u v) := by
  let : IsDomain (Curve N d) := (curveEquiv N d).symm.injective.isDomain _
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective P
  let J := I.val.map (curveEquiv N d)
  have nj : J ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective (curveEquiv N d).injective).not.mpr
    (nonZeroDivisors.coe_ne_zero I)
  have back : J.map (fromCurve N d) = I.val := by
    change (I.val.map (curveEquiv N d)).map (curveEquiv N d).symm = _
    rw [Ideal.map_symm]
    ext z
    exact Ideal.apply_mem_of_equiv_iff
  obtain ⟨h,u,v,nh,hu,hv,hd,eq⟩ := exists_mumford_form J nj
  obtain ⟨p,q,hp,dp,dq,hpq,α,β,na,nb,rel⟩ := mumford_normal_form u v hu hd hv
  refine ⟨p,q,hp,dp,dq,avoids_zero hpq,?_,?_⟩
  · rw [← neg_sub]
    exact dvd_neg.mpr hpq
  · let t := algebraMap k[X] (Curve N d) h
    have nt : t ≠ 0 := algebraMap_ne_zero nh
    have comp : Ideal.span {α} * J = Ideal.span {t*β} * mumfordIdeal N (-d) p q := by
      change J = Ideal.span {t} * mumfordIdeal N (-d) u v at eq
      rw [eq, ← Ideal.span_singleton_mul_span_singleton, mul_left_comm, mul_comm (Ideal.span {α}),
        rel]
      ac_rfl
    have nonzero (z : Curve N d) (nz : z ≠ 0) : fromCurve N d z ≠ 0 :=
      fun hz => nz ((curveEquiv N d).symm.injective (hz.trans (map_zero _).symm))
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨fromCurve N d α, fromCurve N d (t*β), nonzero _ na, nonzero _ (mul_ne_zero nt nb), ?_⟩
    have mapped := congrArg (Ideal.map (fromCurve N d)) comp
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, back] at mapped
    exact mapped

#print axioms representative

end
end Proofs.Beal.VariableMumford
