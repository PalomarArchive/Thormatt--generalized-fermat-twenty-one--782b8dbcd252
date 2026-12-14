module

public import Proofs.Beal.FortyOneSymbol
public import Proofs.Beal.FortyOneHilbert
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Tactic

/-! # The norm calculation on a split hyperelliptic divisor

Write A = Y − β, B = Y + β and a = b − β, c = b + β at a point (x,b).
For t = A − a = B − c, bilinearity and the linear norm relation give

    (AB,t) = (A,a) (B,c) (ac,t) = (A,a) (B,c).

We only adjoin radicals of A, B, a and c. There is no need for a radical
of t. The formula multiplies over a multiset, so it applies in all degrees,
with multiplicities. Hilbert 90 turns the vanishing into an actual norm.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneSplitSymbol
open Polynomial FortyOneSymbol
noncomputable section
set_option maxHeartbeats 900000

variable {F M : Type*} [Field F] [Field M] [Algebra F M]
  {p : ℕ} [NeZero p] {ζ : F} {α β : M} {k l : Gal(M/F) → ZMod p}
local notation "ι" => algebraMap F M

private theorem nonzero {a : Fˣ} (h : α^p = ι (a : F)) : α ≠ 0 := by
  intro e
  apply (map_ne_zero ι).mpr a.ne_zero
  rw [← h,e,zero_pow (NeZero.ne p)]

private theorem unique (hz : IsPrimitiveRoot ζ p) (n : α ≠ 0)
    (h : Acts ζ α k) (g : Acts ζ α l) : k = l := by
  funext σ
  apply ZMod.val_injective
  apply (hz.map_of_injective (ι).injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact mul_right_cancel₀ n ((h σ).symm.trans (g σ))

private theorem linear (hz : IsPrimitiveRoot ζ p) (odd : Odd p)
    (n : α ≠ 0) (h : Acts ζ α k) (w : F) (t : Fˣ)
    (ht : ι (t : F) = α^p - ι w ^ p) : symbol k t = 1 := by
  have hn : Acts ζ (-α) k := by intro σ; rw [map_neg,h σ,mul_neg]
  apply linear_norm hz hn (neg_ne_zero.mpr n) (-w)
  rw [ht,map_neg,odd.neg_pow,odd.neg_pow,neg_sub_neg]

theorem difference (hz : IsPrimitiveRoot ζ p) (odd : Odd p)
    (A a t : Fˣ) (hA : α^p = ι (A : F)) (ha : β^p = ι (a : F))
    (hk : Acts ζ α k) (hl : Acts ζ β l)
    (ht : (t : F) = (A : F) - (a : F)) :
    symbol k t = symbol k a * symbol l t := by
  have diag : symbol l a = 1 := by
    apply linear hz odd (nonzero ha) hl 0
    rw [map_zero,zero_pow (NeZero.ne p),sub_zero,ha]
  have div : (α/β)^p = ι ((A/a : Fˣ) : F) := by
    rw [div_pow,hA,ha,Units.val_div_eq_div_val,map_div₀]
  obtain ⟨m,hm⟩ := exists_action hz div
  have eq : m+l = k := by
    apply unique hz (nonzero hA) _ hk
    simpa only [div_mul_cancel₀ _ (nonzero ha)] using hm.mul hl hz
  have rel : symbol m (t/a) = 1 := by
    apply linear hz odd (nonzero div) hm 1
    rw [div,Units.val_div_eq_div_val,Units.val_div_eq_div_val,ht,sub_div,
      div_self a.ne_zero,map_sub,map_one,one_pow]
  rw [_root_.map_div,div_eq_one (G := Target F M)] at rel
  rw [← eq,symbol_add _ _ (hm.add hz (nonzero div)) (hl.add hz (nonzero ha)),
    symbol_add _ _ (hm.add hz (nonzero div)) (hl.add hz (nonzero ha)),diag,mul_one (M := Target F M),rel]

theorem point (hz : IsPrimitiveRoot ζ p) (odd : Odd p)
    (A B : Fˣ) (hA : α^p = ι (A : F)) (hB : β^p = ι (B : F))
    (hk : Acts ζ α k) (hl : Acts ζ β l)
    (a c t : Fˣ) (ta : (t : F) = (A : F) - (a : F)) (tc : (t : F) = (B : F) - (c : F))
    (ac : ∃ x : Fˣ, a*c = x^p)
    (ra : ∃ γ : M, γ^p = ι (a : F)) (rc : ∃ δ : M, δ^p = ι (c : F)) :
    symbol (k+l) t = symbol k a * symbol l c := by
  obtain ⟨γ,ha⟩ := ra
  obtain ⟨δ,hc⟩ := rc
  obtain ⟨x,hx⟩ := ac
  obtain ⟨m,hm⟩ := exists_action hz ha
  obtain ⟨n,hn⟩ := exists_action hz hc
  have zero := (hm.mul hn hz).zero_of_power hz x (by
    rw [mul_pow,ha,hc,← map_mul,← Units.val_mul,hx,Units.val_pow_eq_pow_val,map_pow])
  rw [symbol_add _ _ (hk.add hz (nonzero hA)) (hl.add hz (nonzero hB)),
    difference hz odd A a t hA ha hk hm ta,difference hz odd B c t hB hc hl hn tc,
    mul_mul_mul_comm (G := Target F M),← symbol_add _ _ (hm.add hz (nonzero ha)) (hn.add hz (nonzero hc)),
    zero,symbol_zero,mul_one (M := Target F M)]

variable {I : Type*}

theorem divisor (hz : IsPrimitiveRoot ζ p) (odd : Odd p)
    (A B : Fˣ) (hA : α^p = ι (A : F)) (hB : β^p = ι (B : F))
    (hk : Acts ζ α k) (hl : Acts ζ β l)
    (s : Multiset I) (a c t : I → Fˣ)
    (h : ∀ i ∈ s, (t i : F) = (A : F) - (a i : F) ∧ (t i : F) = (B : F) - (c i : F) ∧
      (∃ x : Fˣ, a i * c i = x^p) ∧ (∃ γ : M, γ^p = ι (a i : F)) ∧ (∃ δ : M, δ^p = ι (c i : F))) :
    symbol (k+l) (s.map t).prod = symbol k (s.map a).prod * symbol l (s.map c).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.prod_zero,map_one,mul_one (M := Target F M)]
  | cons i s ih =>
    obtain ⟨ta,tc,ac,ra,rc⟩ := h i (Multiset.mem_cons_self ..)
    simp only [Multiset.map_cons,Multiset.prod_cons,map_mul]
    rw [point hz odd A B hA hB hk hl _ _ _ ta tc ac ra rc,
      ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)),mul_mul_mul_comm (G := Target F M)]

omit [NeZero p] in
private theorem both_powers (odd : Odd p) (s : Multiset I) (a c : I → Fˣ)
    (pair : ∀ i ∈ s, ∃ x : Fˣ, a i*c i=x^p)
    (ratio : ∃ w : Fˣ, (s.map a).prod / (s.map c).prod = w^p) :
    (∃ u : Fˣ, (s.map a).prod = u^p) ∧ (∃ v : Fˣ, (s.map c).prod = v^p) := by
  have product : ∃ b : Fˣ, (s.map a).prod * (s.map c).prod = b^p := by
    clear ratio
    induction s using Multiset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | cons i s ih =>
      obtain ⟨x,hx⟩ := pair i (Multiset.mem_cons_self ..)
      obtain ⟨y,hy⟩ := ih (fun j hj => pair j (Multiset.mem_cons_of_mem hj))
      exact ⟨x*y,by rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
        mul_mul_mul_comm,hx,hy,mul_pow]⟩
  obtain ⟨b,hb⟩ := product
  obtain ⟨w,hw⟩ := ratio
  have half (u z : Fˣ) (h : u^2=z^p) : ∃ v : Fˣ, u=v^p := by
    obtain ⟨m,e⟩ := odd
    refine ⟨u / z^m,?_⟩
    rw [div_pow,pow_right_comm z,← h,← pow_mul,eq_div_iff_mul_eq',← pow_succ',e]
  constructor
  · refine half _ (b*w) ?_
    rw [mul_pow,← hb,← hw]
    rw [sq,mul_assoc,mul_div_cancel]
  · refine half _ (b/w) ?_
    rw [div_pow,← hb,← hw]
    rw [sq,div_div_eq_mul_div,mul_assoc,mul_div_cancel_left]

theorem norm_in_extension [Fact p.Prime] [FiniteDimensional F M] [IsGalois F M]
    (hz : IsPrimitiveRoot ζ p) (odd : Odd p)
    (A B : Fˣ) (hi : Irreducible (X^p-C ((A : F)*(B : F))))
    (hA : α^p = ι (A : F)) (hB : β^p = ι (B : F))
    (s : Multiset I) (a c t : I → Fˣ)
    (h : ∀ i ∈ s, (t i : F) = (A : F) - (a i : F) ∧ (t i : F) = (B : F) - (c i : F) ∧
      (∃ x : Fˣ, a i * c i = x^p) ∧ (∃ γ : M, γ^p = ι (a i : F)) ∧ (∃ δ : M, δ^p = ι (c i : F)))
    (ratio : ∃ w : Fˣ, (s.map a).prod / (s.map c).prod = w^p) :
    ∃ v : AdjoinRoot (X^p-C ((A : F)*(B : F))), Algebra.norm F v = ((s.map t).prod : F) := by
  obtain ⟨k,hk⟩ := exists_action hz hA
  obtain ⟨l,hl⟩ := exists_action hz hB
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := both_powers odd s a c (fun i hi => (h i hi).2.2.1) ratio
  have rel := divisor hz odd A B hA hB hk hl s a c t h
  rw [hu,hv,symbol_power k (hk.add hz (nonzero hA)),symbol_power l (hl.add hz (nonzero hB)),
    mul_one (M := Target F M)] at rel
  obtain ⟨f,hn,hf⟩ := (vanishes ..).mp rel
  have act := hk.mul hl hz
  have n := mul_ne_zero (nonzero hA) (nonzero hB)
  refine FortyOneHilbert.recover_prime hi (α*β) (by rw [mul_pow,hA,hB,map_mul])
    (k+l) (act.add hz n) ?_ f hn hf
  intro σ
  rw [act σ]
  constructor
  · intro e
    rw [e,ZMod.val_zero,pow_zero,one_mul]
  · intro e
    apply ZMod.val_injective
    apply (hz.map_of_injective (ι).injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    apply mul_right_cancel₀ n
    rw [e,ZMod.val_zero,pow_zero,one_mul]

/-- Any finite split divisor with trivial ratio gives a norm. Neither
distinct support nor a genus bound is needed. -/
theorem norm_of_ratio [CharZero F] [Fact p.Prime]
    (hz : IsPrimitiveRoot ζ p) (odd : Odd p)
    (A B : Fˣ) (hi : Irreducible (X^p-C ((A : F)*(B : F))))
    (s : Multiset I) (a c t : I → Fˣ)
    (h : ∀ i ∈ s, (t i : F) = (A : F) - (a i : F) ∧ (t i : F) = (B : F) - (c i : F) ∧
      (∃ x : Fˣ, a i * c i = x^p))
    (ratio : ∃ w : Fˣ, (s.map a).prod / (s.map c).prod = w^p) :
    ∃ v : AdjoinRoot (X^p-C ((A : F)*(B : F))), Algebra.norm F v = ((s.map t).prod : F) := by
  classical
  let S := (A ::ₘ B ::ₘ ((s.map a) + (s.map c))).toFinset
  let P := ∏ x ∈ S, (X^p-C (x : F))
  let L := P.SplittingField
  let : IsGalois F L := { to_normal := Normal.of_isSplittingField P }
  have pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ =>
    X_pow_sub_C_ne_zero (NeZero.pos p) (x : F))
  have radical (x : Fˣ) (hx : x ∈ S) : ∃ γ : L, γ^p = algebraMap F L (x : F) := by
    have dv : X^p-C (x : F) ∣ P := Finset.dvd_prod_of_mem (fun y : Fˣ => X^p-C (y : F)) hx
    have sp := (SplittingField.splits P).of_dvd (Polynomial.map_ne_zero pn)
      (Polynomial.map_dvd (algebraMap F L) dv)
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] at sp
    obtain ⟨γ,hγ⟩ := sp.exists_eval_eq_zero (by
      rw [degree_X_pow_sub_C (NeZero.pos p)]
      exact_mod_cast NeZero.ne p)
    exact ⟨γ,by simpa only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hγ⟩
  obtain ⟨α,hA⟩ := radical A (by simp [S])
  obtain ⟨β,hB⟩ := radical B (by simp [S])
  apply norm_in_extension hz odd A B hi hA hB s a c t _ ratio
  intro i hi
  obtain ⟨ta,tc,ac⟩ := h i hi
  exact ⟨ta,tc,ac,radical (a i) (by
    simp only [S,Multiset.mem_toFinset,Multiset.mem_cons,Multiset.mem_add]
    exact Or.inr (Or.inr (Or.inl (Multiset.mem_map_of_mem _ hi)))),
    radical (c i) (by
      simp only [S,Multiset.mem_toFinset,Multiset.mem_cons,Multiset.mem_add]
      exact Or.inr (Or.inr (Or.inr (Multiset.mem_map_of_mem _ hi))))⟩

#print axioms difference
#print axioms point
#print axioms divisor
#print axioms norm_of_ratio

end
end Proofs.Beal.FortyOneSplitSymbol
