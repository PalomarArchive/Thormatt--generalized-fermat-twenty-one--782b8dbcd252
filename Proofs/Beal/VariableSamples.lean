module

public import Proofs.Beal.VariableCharacter
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! # Exact span of the odd moments in variable characteristic

Two prime-field coefficient extractions suffice. Scaling isolates one odd
power at a time. Translating and extracting the linear term of that power
then produces an arbitrary value in the chosen coordinate.

For split samples the first moment lies in the image of the Artin–Schreier
map. This is the only restriction, even after discarding the two excluded
parameters. For anti-invariant samples this map acts bijectively on the
negative subspace of a finite field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSamples
noncomputable section
open Finset VariableCharacter

variable {K : Type*} [Field K] {q : ℕ}

section Interpolation
variable [Fact q.Prime] [CharP K q]

private def lift (b : (ZMod q)ˣ) : ℤ := (b : ZMod q).val

private def weight (d : ℕ) (b : (ZMod q)ˣ) : ℤ := -(lift b)^(q-1-d)

private theorem orthogonal {d i : ℕ} (hd : 0 < d) (hd' : d < q-1) (hi : i < q-1) :
    (∑ b : (ZMod q)ˣ, (weight d b : K) * (lift b : K)^i) = if i = d then 1 else 0 := by
  have test : q-1 ∣ q-1-d+i ↔ i = d := by
    constructor
    · intro h
      have h₁ := Nat.le_of_dvd (by omega : 0 < q-1-d+i) h
      have h₂ := Nat.dvd_sub h (dvd_refl (q-1))
      by_contra ne
      have := Nat.le_of_dvd (by omega : 0 < q-1-d+i-(q-1)) h₂
      omega
    · rintro rfl
      rw [Nat.sub_add_cancel hd'.le]
  let φ : ZMod q →+* K := ZMod.castHom dvd_rfl K
  have hφ (b : (ZMod q)ˣ) : (lift b : K) = φ b := by
    rw [lift, Int.cast_natCast, ← map_natCast φ, ZMod.natCast_zmod_val]
  simp only [weight, Int.cast_neg, Int.cast_pow, neg_mul, ← pow_add, hφ, sum_neg_distrib]
  simp only [← map_pow, ← map_sum, FiniteField.sum_pow_units, ZMod.card, test]
  split <;> simp

private theorem linear_term {d : ℕ} (hd : 0 < d) (hd' : d < q-1) (x y : K) :
    (∑ b : (ZMod q)ˣ, (weight 1 b : K) * ((lift b : K)*x+y)^d) =
      x * y^(d-1) * d := by
  simp only [add_pow, mul_sum]
  rw [sum_comm, sum_eq_single 1]
  · simp only [pow_one, Nat.choose_one_right]
    calc
      _ = (∑ b : (ZMod q)ˣ, (weight 1 b : K) * (lift b : K)^1) *
          (x * y^(d-1) * d) := by
        rw [sum_mul]
        exact sum_congr rfl fun b _ => by ring
      _ = _ := by rw [orthogonal (by decide) (by omega) (by omega), ite_eq_left rfl, one_mul]
  · intro i hi hne
    have hi' := mem_range.mp hi
    calc
      _ = (∑ b : (ZMod q)ˣ, (weight 1 b : K) * (lift b : K)^i) *
          (x^i * y^(d-i) * d.choose i) := by
        rw [sum_mul]
        exact sum_congr rfl fun b _ => by rw [mul_pow]; ring
      _ = _ := by rw [orthogonal (by decide) (by omega) (by omega), ite_eq_right hne, zero_mul]
  · exact fun h => False.elim (h (mem_range.mpr (by omega)))

private def powers (q : ℕ) (x : K) (k : Fin (q/2)) : K := x^(2*k.val+1)

variable {ι : Type*} (f : ι → K)

private def lattice (q : ℕ) (f : ι → K) : Submodule ℤ (Fin (q/2) → K) :=
  Submodule.span ℤ (Set.range fun i => powers q (f i))

omit [Fact q.Prime] in
private theorem degree (odd : Odd q) (k : Fin (q/2)) : 2*k.val+1 < q-1 := by
  obtain ⟨r,hr⟩ := odd
  omega

private theorem isolate (odd : Odd q) (k : Fin (q/2)) (z : K)
    (hz : ∀ b : ℤ, ∃ i, f i = b*z) :
    Pi.single k (powers q z k) ∈ lattice q f := by
  have h (b : (ZMod q)ˣ) : powers q (lift b*z) ∈ lattice q f := by
    obtain ⟨i,hi⟩ := hz (lift b)
    exact Submodule.subset_span ⟨i,congrArg (powers q) hi⟩
  have e : Pi.single k (powers q z k) =
      ∑ b : (ZMod q)ˣ, weight (2*k.val+1) b • powers q (lift b*z) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, powers, mul_pow, ← mul_assoc, ← sum_mul,
      orthogonal (by omega : 0 < 2*k.val+1) (degree odd k) (degree odd i)]
    by_cases eq : i = k
    · subst i
      simp
    · rw [Pi.single_eq_of_ne eq, ite_eq_right (by omega), zero_mul]
  rw [e]
  exact Submodule.sum_mem _ fun b _ => (lattice q f).smul_mem _ (h b)

private theorem generate (odd : Odd q) (k : Fin (q/2)) (x y : K)
    (h : ∀ b c : ℤ, ∃ i, f i = b*(c*x+y)) :
    Pi.single k (x * y^(2*k.val) * ↑(2*k.val+1)) ∈ lattice q f := by
  have e : (Pi.single k (x * y^(2*k.val) * ↑(2*k.val+1)) : Fin (q/2) → K) =
      ∑ b : (ZMod q)ˣ, weight 1 b • Pi.single k (powers q (lift b*x+y) k) := by
    funext i
    simp only [Finset.sum_apply]
    by_cases eq : i = k
    · subst i
      simp only [Pi.smul_apply, Pi.single_eq_same]
      simp only [zsmul_eq_mul, powers]
      exact (linear_term (by omega) (degree odd k) x y).symm
    · simp [Pi.single_eq_of_ne eq]
  rw [e]
  exact Submodule.sum_mem _ fun b _ =>
    (lattice q f).smul_mem _ (isolate f odd k _ fun a => h a (lift b))

omit [Fact q.Prime] in
private theorem denom (odd : Odd q) (k : Fin (q/2)) :
    (↑(2*k.val+1) : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K q]
  have := degree odd k
  exact fun h => by have := Nat.le_of_dvd (by omega) h; omega

private def slope (d : ℕ) (y : K) : K := y / (y^(2*d) * ↑(2*d+1))

private theorem span (odd : Odd q) (u : Fin (q/2) → K)
    (h : ∀ k (b c : ℤ), ∃ i, f i = b*(c*slope k.val (u k)+u k)) :
    u ∈ lattice q f := by
  have e : u = ∑ k, (Pi.single k (u k) : Fin (q/2) → K) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.sum_mem _ fun k _ => ?_
  have eq : slope k.val (u k) * (u k)^(2*k.val) * ↑(2*k.val+1) = u k := by
    rw [slope, mul_assoc]
    by_cases hz : u k = 0
    · simp [hz]
    · exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hz) (denom odd k))
  exact eq ▸ generate f odd k (slope k.val (u k)) (u k) (h k)

private theorem realize [Fintype ι] (odd : Odd q) (v : ℕ → K) (g : K) (hg : g-g^q = v 0)
    (h : ∀ k < q/2, ∀ b c : ℤ, ∃ i,
      f i = b*(c*slope k (↑(2*k+1)*v k+g^q)+(↑(2*k+1)*v k+g^q))) :
    ∃ w : ι → ℤ, ∀ k < q/2, combine univ w f (moment q k) = v k := by
  let u : Fin (q/2) → K := fun k => ↑(2*k.val+1)*v k.val+g^q
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (span f odd u fun k => h k.val k.isLt)
  have hd (k : ℕ) (hk : k < q/2) :
      combine univ w f (fun x => x^(2*k+1)) = ↑(2*k+1)*v k+g^q := by
    have eq := congrFun hw ⟨k,hk⟩
    simp only [Finset.sum_apply, Pi.smul_apply] at eq
    simpa only [combine, powers, zsmul_eq_mul, u] using eq
  have hq : q.Prime := Fact.out
  have h0 : combine univ w f id = g := by
    have := hq.two_le
    simpa [combine, ← hg] using hd 0 (by omega)
  refine ⟨w,fun k hk => ?_⟩
  have hpow : combine univ w f (fun x => x^q) = g^q := by
    rw [combine_pow _ _ _ hq, h0]
  have eq : combine univ w f (moment q k) =
      (combine univ w f (fun x => x^(2*k+1)) - combine univ w f (fun x => x^q)) /
        ↑(2*k+1) := by
    simp only [combine, moment, ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib]
  rw [eq, hd k hk, hpow, add_sub_cancel_right, mul_div_cancel_left₀ _ (denom odd ⟨k,hk⟩)]

end Interpolation

variable [CharP K q]

/-- The anti-invariant sample parameters. -/
abbrev Negative (j : K →+* K) := {x : K // j x = -x}

/-- The kernel of the first coordinate is the prime field, so it has zero
intersection with the negative subspace. -/
theorem first_surjective [Finite K] (hq : q.Prime) (odd : Odd q) (j : K →+* K)
    {y : K} (hy : j y = -y) : ∃ g : Negative j, (g:K) - (g:K)^q = y := by
  let _ : Fact q.Prime := ⟨hq⟩
  have two : (2 : K) ≠ 0 := by
    have ne : ¬ q ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hq.two_le
      obtain ⟨k,hk⟩ := odd
      omega
    exact_mod_cast mt (CharP.cast_eq_zero_iff K q 2).mp ne
  let f : Negative j → Negative j := fun x => ⟨(x:K)-(x:K)^q, by
    rw [map_sub, map_pow, x.property, odd.neg_pow, neg_sub_neg, neg_sub]⟩
  have inj : Function.Injective f := by
    intro x z e
    have h : (x:K)-(x:K)^q = (z:K)-(z:K)^q := congrArg Subtype.val e
    have hf : ((x:K)-(z:K))^q = (x:K)-(z:K) := by rw [sub_pow_char]; linear_combination -h
    obtain ⟨n,hn⟩ := (mem_bot_iff_intCast q K).mp
      ((Subfield.mem_bot_iff_pow_eq_self K q).mpr hf)
    have fixed : j ((x:K)-(z:K)) = (x:K)-(z:K) := by rw [← hn, map_intCast]
    rw [map_sub, x.property, z.property] at fixed
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show 2*((x:K)-(z:K)) = 0 by linear_combination -fixed)).resolve_left two
  obtain ⟨g,hg⟩ := Finite.surjective_of_injective inj ⟨y,hy⟩
  exact ⟨g,congrArg Subtype.val hg⟩

/-- All anti-invariant targets are attainable by one common system of
integer weights. No assumption on the order of the endomorphism is needed. -/
theorem coordinates [Finite K] (hq : q.Prime) (odd : Odd q) (j : K →+* K)
    [Fintype (Negative j)] {v : ℕ → K} (hv : ∀ k < q/2, j (v k) = -v k) :
    ∃ w : Negative j → ℤ, ∀ k < q/2, combine univ w Subtype.val (moment q k) = v k := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,hg⟩ := first_surjective hq odd j (hv 0 (by have := hq.two_le; omega))
  refine realize (fun x : Negative j => (x:K)) odd v g hg ?_
  intro k hk b c
  let y : K := ↑(2*k+1)*v k+(g:K)^q
  have hy : j y = -y := by
    unfold y
    rw [map_add, map_mul, map_natCast, hv k hk,
      map_pow, g.property, odd.neg_pow]
    ring
  have hs : j (slope k y) = -slope k y := by
    rw [slope, map_div₀, map_mul, map_pow, hy, map_natCast,
      (even_two_mul k).neg_pow, neg_div]
  refine ⟨⟨b*(c*slope k y+y), ?_⟩, rfl⟩
  rw [map_mul, map_intCast, map_add, map_mul, map_intCast, hs, hy]
  ring

/-- In the split case the first coordinate is the only obstruction.
The weights may vanish at both excluded parameters. -/
theorem split_iff [Fintype K] (hq : q.Prime) (odd : Odd q) {v : ℕ → K} :
    (∃ w : K → ℤ, w 1 = 0 ∧ w (-1) = 0 ∧
      ∀ k < q/2, combine univ w id (moment q k) = v k) ↔
    ∃ g, g-g^q = v 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  classical
  constructor
  · rintro ⟨w,_,_,hw⟩
    exact ⟨combine univ w id id, (combine_first univ w id hq).symm.trans
      (hw 0 (by have := hq.two_le; omega))⟩
  · rintro ⟨g,hg⟩
    obtain ⟨w,hw⟩ := realize (id : K → K) odd v g hg fun _ _ _ _ => ⟨_,rfl⟩
    refine ⟨fun x => if x = 1 ∨ x = -1 then 0 else w x, by simp, by simp, ?_⟩
    intro k hk
    rw [← hw k hk]
    apply sum_congr rfl
    intro x _
    simp only [id_eq]
    split
    · rename_i h
      rcases h with rfl | rfl
      · simp [moment]
      · simp [moment, odd.neg_one_pow, (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow]
    · rfl

end
end Proofs.Beal.VariableSamples

#print axioms Proofs.Beal.VariableSamples.first_surjective
#print axioms Proofs.Beal.VariableSamples.coordinates
#print axioms Proofs.Beal.VariableSamples.split_iff
