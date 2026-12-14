module

public import Proofs.Beal.FortyOneCharacter
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Spanning the three logarithm coordinates in residue characteristic seven

The two higher coordinates separate using only the sample scalings 1, 2 and 3.
Second and fourth finite differences recover arbitrary targets. The first
coordinate is invertible on the negative subspace of the Frobenius involution.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneLocalSpan
open FortyOneCharacter

variable {K : Type*} [Field K] [CharP K 7] (j : K →+* K)

abbrev Negative := {x : K // j x = -x}
def sample (x : Negative j) : K × K × K := (first x, third x, fifth x)
def lattice : Submodule ℤ (K × K × K) := Submodule.span ℤ (Set.range (sample j))

private theorem scaled {x : K} (hx : j x = -x) :
    (0,x^3,0) ∈ lattice j ∧ (0,0,x^5) ∈ lattice j := by
  let u : Negative j := ⟨x,hx⟩
  let v : Negative j := ⟨2*x, by rw [map_mul,map_ofNat,hx,mul_neg]⟩
  let w : Negative j := ⟨3*x, by rw [map_mul,map_ofNat,hx,mul_neg]⟩
  have h (t : Negative j) : sample j t ∈ lattice j := Submodule.subset_span ⟨t,rfl⟩
  have h₃ : (0,x^3,0) = sample j u + sample j v - sample j w := by
    ext <;> simp only [sample, u, v, w, first, third, fifth, Prod.fst_sub, Prod.fst_add,
      Prod.snd_add, Prod.snd_sub] <;> grind only
  have h₅ : (0,0,x^5) = (4:ℤ) • sample j u + sample j v - (2:ℤ) • sample j w := by
    ext <;> simp [sample, u, v, w, first, third, fifth, zsmul_eq_mul] <;> grind only
  rw [h₃,h₅]
  exact ⟨(lattice j).sub_mem ((lattice j).add_mem (h u) (h v)) (h w),
    (lattice j).sub_mem ((lattice j).add_mem ((lattice j).smul_mem (4:ℤ) (h u)) (h v))
      ((lattice j).smul_mem (2:ℤ) (h w))⟩

private theorem cubes {g y : K} (hg : j g = -g) (gn : g ≠ 0) (hy : j y = -y) :
    (0,y,0) ∈ lattice j := by
  let u := -y/g^2
  have hu : j u = -u := by simp [u,hy,hg,neg_div]
  have h₁ := (scaled j (x := u+g) (by rw [map_add,hu,hg]; ring)).1
  have h₂ := (scaled j (x := u-g) (by rw [map_sub,hu,hg]; ring)).1
  have e : (0,y,0) = (0,(u+g)^3,0) + (0,(u-g)^3,0) - (2:ℤ) • ((0,u^3,0) : K × K × K) := by
    have h : u*g^2 = -y := div_mul_cancel₀ _ (pow_ne_zero _ gn)
    ext <;> simp [zsmul_eq_mul]
    grind only
  rw [e]
  exact (lattice j).sub_mem ((lattice j).add_mem h₁ h₂)
    ((lattice j).smul_mem (2:ℤ) (scaled j hu).1)

private theorem fifths {g y : K} (hg : j g = -g) (gn : g ≠ 0) (hy : j y = -y) :
    (0,0,y) ∈ lattice j := by
  let u := y/g^4
  have hu : j u = -u := by simp [u,hy,hg,neg_div,show (-g)^4 = g^4 by ring]
  have h₁ := (scaled j (x := u+2*g) (by rw [map_add,map_mul,map_ofNat,hu,hg]; ring)).2
  have h₂ := (scaled j (x := u-2*g) (by rw [map_sub,map_mul,map_ofNat,hu,hg]; ring)).2
  have h₃ := (scaled j (x := u+g) (by rw [map_add,hu,hg]; ring)).2
  have h₄ := (scaled j (x := u-g) (by rw [map_sub,hu,hg]; ring)).2
  have e : (0,0,y) = ((0,0,(u+2*g)^5) : K × K × K) + (0,0,(u-2*g)^5)
        - (4:ℤ) • ((0,0,(u+g)^5) + ((0,0,(u-g)^5) : K × K × K))
        + (6:ℤ) • ((0,0,u^5) : K × K × K) := by
    have h : u*g^4 = y := div_mul_cancel₀ _ (pow_ne_zero _ gn)
    ext <;> simp [zsmul_eq_mul]
    grind only
  rw [e]
  exact (lattice j).add_mem ((lattice j).sub_mem ((lattice j).add_mem h₁ h₂)
      ((lattice j).smul_mem (4:ℤ) ((lattice j).add_mem h₃ h₄)))
    ((lattice j).smul_mem (6:ℤ) (scaled j hu).2)

variable [Finite K]

private theorem first_surjective (hj : ∀ z, j z = z^(7^20 : ℕ)) {y : K} (hy : j y = -y) :
    ∃ x : Negative j, first (x:K) = y := by
  let f : Negative j → Negative j := fun x => ⟨first (x:K), by
    rw [first,map_sub,map_pow,x.property]
    ring⟩
  have hi : Function.Injective f := by
    intro x y h
    have he : (x:K) - (x:K)^7 = (y:K) - (y:K)^7 := congrArg Subtype.val h
    have hf : ((x:K)-(y:K))^7 = (x:K)-(y:K) := by grind only
    have ha (n : ℕ) : ((x:K)-(y:K))^(7^n : ℕ) = (x:K)-(y:K) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, hf]
    have hfix := (hj ((x:K)-(y:K))).trans (ha 20)
    rw [map_sub, x.property, y.property] at hfix
    apply Subtype.ext
    grind only
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨y,hy⟩
  exact ⟨x,congrArg Subtype.val hx⟩

/-- Every triple of anti-invariant coordinates is an integral combination of
samples from the same negative subspace. -/
theorem span (hj : ∀ z, j z = z^(7^20 : ℕ)) {g a b c : K}
    (hg : j g = -g) (gn : g ≠ 0) (ha : j a = -a) (hb : j b = -b) (hc : j c = -c) :
    (a,b,c) ∈ lattice j := by
  obtain ⟨x,hx⟩ := first_surjective j hj ha
  have ht : j (third (x:K)) = -third (x:K) := by
    rw [third, map_mul, map_ofNat, map_sub, map_pow, map_pow, x.property]
    ring
  have hf : j (fifth (x:K)) = -fifth (x:K) := by
    rw [fifth, map_mul, map_ofNat, map_sub, map_pow, map_pow, x.property]
    ring
  have s : sample j x ∈ lattice j := Submodule.subset_span ⟨x,rfl⟩
  have t := cubes j (y := b-third (x:K)) hg gn (by rw [map_sub,hb,ht]; ring)
  have u := fifths j (y := c-fifth (x:K)) hg gn (by rw [map_sub,hc,hf]; ring)
  have eq : (a,b,c) = sample j x + (0,b-third (x:K),0) + (0,0,c-fifth (x:K)) := by
    ext <;> simp [sample,hx]
  rw [eq]
  exact (lattice j).add_mem ((lattice j).add_mem s t) u

theorem coordinates [Fintype (Negative j)] (hj : ∀ z, j z = z^(7^20 : ℕ)) {g a b c : K}
    (hg : j g = -g) (gn : g ≠ 0) (ha : j a = -a) (hb : j b = -b) (hc : j c = -c) :
    ∃ weight : Negative j → ℤ,
      combine Finset.univ weight Subtype.val first = a ∧
      combine Finset.univ weight Subtype.val third = b ∧
      combine Finset.univ weight Subtype.val fifth = c := by
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (span j hj hg gn ha hb hc)
  refine ⟨w,?_⟩
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    sample] at hw
  simpa only [combine, zsmul_eq_mul] using hw

end Proofs.Beal.FortyOneLocalSpan

#print axioms Proofs.Beal.FortyOneLocalSpan.span
#print axioms Proofs.Beal.FortyOneLocalSpan.coordinates
