module

public import Proofs.Beal.VariableOrbitMatrix
import Mathlib.Tactic

/-! # Missing characters in a finite logarithmic convolution

A single dual vector need only recover the difference across an involution,
up to a sum of characters. The surviving multiplicative classes are explicit
character products. This also works for more than one missing character.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLocalRank
noncomputable section

variable {q : ℕ} {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
  {I : Type*} [Fintype I]
local notation "F" => ZMod q

structure Missing (r u : H → F) (J : H) (c : F) (ψ : I → H → F) : Prop where
  involution : J+J=0
  char : ∀ i d k, ψ i (d+k) = ψ i d * ψ i k
  dual : ∀ d, ∑ j, r (d+j)*u j =
    (if d=0 then 1 else 0) - (if d=J then 1 else 0) - c*(∑ i, ψ i d)

variable {r u : H → ZMod q} {J : H} {c : ZMod q} {ψ : I → H → ZMod q}

theorem Missing.shifted (h : Missing r u J c ψ) (d k : H) :
    ∑ j, r (d+j)*u (j+k) =
      (if d=k then 1 else 0) - (if d=k+J then 1 else 0) - c*(∑ i, ψ i (d-k)) := by
  have eq := h.dual (d-k)
  simp only [sub_eq_iff_eq_add',add_zero] at eq
  rw [←eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change r (d+j)*u (j+k) = r (d-k+(j+k))*u (j+k)
  rw [show d-k+(j+k)=d+j by abel]

def coordinate (ψ : I → H → F) (c : F) (e : H → F) (i : I) :=
  c * ∑ d, e d * ψ i d

theorem Missing.difference (h : Missing r u J c ψ) (e : H → F)
    (zero : ∀ j, ∑ d, e d * r (d+j)=0) (k : H) :
    e k - e (k+J) = ∑ i, ψ i (-k)*coordinate ψ c e i := by
  have extra : ∑ d, e d*(c*∑ i, ψ i (d-k)) = ∑ i, ψ i (-k)*coordinate ψ c e i := by
    simp_rw [coordinate,Finset.mul_sum,sub_eq_add_neg,h.char]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    ring
  apply sub_eq_zero.mp
  calc
    _ = ∑ d, e d*((if d=k then 1 else 0) - (if d=k+J then 1 else 0) - c*(∑ i, ψ i (d-k))) := by
      rw [←extra]
      simp [mul_sub,Finset.sum_sub_distrib]
    _ = ∑ d, e d*(∑ j, r (d+j)*u (j+k)) := by simp_rw [h.shifted]
    _ = ∑ j, (∑ d, e d*r (d+j))*u (j+k) := by
      simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [zero]

variable [NeZero q] {M : Type*} [CommGroup M]

omit [Fintype I] in
private theorem split_sum (x : M) (hx : x^q = 1) (f : I → F) (s : Finset I) :
    x^((∑ i ∈ s, f i).val) = ∏ i ∈ s, x^(f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,ZMod.val_add,
      ←pow_eq_pow_mod _ hx,pow_add,ih]

private theorem split_sub (x : M) (hx : x^q=1) (a b : F) :
    x^(a-b).val = x^a.val / x^b.val := by
  rw [eq_div_iff_mul_eq',←pow_add,pow_eq_pow_mod _ hx,←ZMod.val_add,sub_add_cancel]

/-- The line attached to the character ψ has exponent ψ(−k) on the k-th translate. -/
def line (a : H → M) (χ : H → F) := ∏ k, (a k)^(χ (-k)).val

theorem Missing.expand (h : Missing r u J c ψ) (a : H → M)
    (ha : ∀ k, (a k)^q = 1) (e : H → F) (zero : ∀ j, ∑ d, e d * r (d+j)=0) :
    ∏ k, (a k/a (k+J))^(e k).val =
      ∏ i, line a (ψ i)^(coordinate ψ c e i).val := by
  have den : ∏ k, a (k+J)^(e k).val = ∏ k, a k^(e (k+J)).val := by
    apply Fintype.prod_equiv (Equiv.addRight J)
    intro k
    change a (k+J)^(e k).val = a (k+J)^(e (k+J+J)).val
    rw [add_assoc,h.involution,add_zero]
  calc
    _ = ∏ k, a k ^ (e k - e (k+J)).val := by
      simp_rw [split_sub _ (ha _),div_pow,Finset.prod_div_distrib,den]
    _ = ∏ k, ∏ i, (a k ^ (ψ i (-k)).val)^(coordinate ψ c e i).val := by
      apply Finset.prod_congr rfl
      intro k _
      rw [h.difference e zero,split_sum _ (ha k)]
      apply Finset.prod_congr rfl
      intro i _
      rw [ZMod.val_mul,←pow_eq_pow_mod _ (ha k),pow_mul]
    _ = _ := by rw [Finset.prod_comm]; simp only [line,Finset.prod_pow]

omit [DecidableEq H] [NeZero q] in
theorem line_eigen (a : H → M) (ha : ∀ k, (a k)^q = 1)
    (χ : H → F) (mul : ∀ d k, χ (d+k)=χ d * χ k) (s : H)
    (σ : M →* M) (hs : ∀ k, σ (a k) = a (k+s)) :
    σ (line a χ) = (line a χ)^(χ s).val := by
  rw [line,map_prod,←Finset.prod_pow]
  apply Fintype.prod_equiv (Equiv.addRight s)
  intro d
  change σ (a d ^ (χ (-d)).val) = (a (d+s) ^ (χ (-(d+s))).val) ^ (χ s).val
  rw [map_pow,hs,←pow_mul,pow_eq_pow_mod (_*_) (ha (d+s)),←ZMod.val_mul,←mul]
  rw [show -(d+s)+s = -d by abel]

#print axioms Missing.difference
#print axioms Missing.expand
#print axioms line_eigen
end
end Proofs.Beal.VariableOrbitLocalRank
