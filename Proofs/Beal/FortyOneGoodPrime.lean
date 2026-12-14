module

public import Proofs.Beal.FortyOneGraph
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Tactic

/-! # Good-prime valuations of the signed genus-three character

A graph representative splits over an extension of degree at most six.
The split ratio has valuation a seventh power away from 2β. Since every
ramification index is less than seven, this property descends.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneGoodPrime

open Polynomial IsDedekindDomain NumberField
open FortyOneCover FortyOneMumford FortyOneGraph
open scoped nonZeroDivisors
noncomputable section

section Valuations
variable {K : Type*} [Field K]

/-- For an actual affine point the valuation of the ratio is one of three
explicit seventh powers whenever 2B is a valuation unit. -/
theorem point_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {x y B : K} (h : y^2=x^7+B^2) (hx : x≠0) (good : V (2*B)=1) :
    V ((y-B)/(y+B))=1 ∨ V ((y-B)/(y+B))=(V x)^7 ∨ V ((y-B)/(y+B))=((V x)⁻¹)^7 := by
  have hp : (y-B)*(y+B)=x^7 := by linear_combination h
  have hn : (y-B)*(y+B)≠0 := hp ▸ pow_ne_zero 7 hx
  have hden : V (y+B)≠0 := V.ne_zero_iff.mpr (right_ne_zero_of_mul hn)
  have hm : V (y-B)*V (y+B)=(V x)^7 := by rw [←map_mul,hp,map_pow]
  have hd : V ((y+B)-(y-B))=1 := by convert good using 2; ring
  rw [map_div₀]
  rcases lt_trichotomy (V (y-B)) (V (y+B)) with lt|eq|gt
  · have hh : V (y+B)=1 := (V.map_sub_eq_of_lt_left lt).symm.trans hd
    exact Or.inr (Or.inl (by simpa [hh] using hm))
  · exact Or.inl (by rw [eq,div_self hden])
  · have hh : V (y-B)=1 := (V.map_sub_eq_of_lt_right gt).symm.trans hd
    exact Or.inr (Or.inr (by rw [hh,one_div,inv_pow,←hm,hh,one_mul]))

/-- Allow repeated abscissas and repeated ordinate factors. -/
theorem divisor_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (s : Multiset K) (f : K → K) (B : K)
    (points : ∀ a ∈ s, a ≠ 0 ∧ a^7 = (f a)^2 - B^2) (good : V (2*B)=1) :
    ∃ γ : Γ, V ((s.map (fun r => f r-B)).prod / (s.map (fun r => f r+B)).prod) = γ^7 := by
  rw [← Multiset.prod_map_div]
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | cons r s ih =>
    obtain ⟨nz, h⟩ := points r (by simp)
    obtain ⟨b,hb⟩ := ih (fun t ht => points t (Multiset.mem_cons_of_mem ht))
    have pt : ∃ a : Γ, V ((f r-B)/(f r+B)) = a^7 := by
      rcases point_valuation V (y := f r) (B := B) (x := r) (by linear_combination -h)
        nz good with h1 | h2 | h3
      · exact ⟨1, by simpa using h1⟩
      · exact ⟨V r, h2⟩
      · exact ⟨(V r)⁻¹, h3⟩
    obtain ⟨a,ha⟩ := pt
    exact ⟨a*b, by simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ha, hb, mul_pow]⟩

/-- A cubic has at most three distinct roots, so the Galois group of its
splitting field has order at most six. -/
theorem splitting_degree [CharZero K] (u : K[X]) (hd : u.natDegree≤3) :
    Module.finrank K u.SplittingField≤6 := by
  classical
  let L := u.SplittingField
  let : IsGalois K L := IsGalois.mk
  let : Fact ((u.map (algebraMap K L)).Splits) := ⟨SplittingField.splits _⟩
  rw [←IsGalois.card_aut_eq_finrank]
  change Nat.card u.Gal≤6
  calc
    _ ≤ Nat.card (Equiv.Perm (u.rootSet L)) :=
      Nat.card_le_card_of_injective _ (Gal.galActionHom_injective u L)
    _ = (u.rootSet L).ncard.factorial := by rw [Nat.card_perm,Nat.card_coe_set_eq]
    _ ≤ (3:ℕ).factorial := Nat.factorial_le ((u.ncard_rootSet_le L).trans hd)
    _ = 6 := by decide

private theorem order_descends {L : Type*} [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (degree : Module.finrank K L ≤ 6) (B y : K)
    (up : ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (2*algebraMap K L B)=1 →
      ∃ γ, w.valuation L (algebraMap K L y) = γ^7)
    (p : HeightOneSpectrum (𝓞 K)) (good : p.valuation K (2*B)=1) :
    (7:ℤ) ∣ WithZero.log (p.valuation K y) := by
  classical
  let ι := algebraMap K L
  let G := L ≃ₐ[K] L
  have : IsGaloisGroup G (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  obtain ⟨q,hmax,hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) p.asIdeal
  let w : HeightOneSpectrum (𝓞 L) := ⟨q,hmax.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q⟩
  let : w.asIdeal.LiesOver p.asIdeal := hover
  let e := q.ramificationIdx (𝓞 K)
  have he : 0<e := Ideal.ramificationIdx_pos_of_isDedekindDomain' q p.ne_bot
  have he6 : e≤6 := by
    let Q : p.asIdeal.primesOver (𝓞 L) := ⟨q,hmax.isPrime,hover⟩
    let : Fintype (p.asIdeal.primesOver (𝓞 L)) := Fintype.ofFinite _
    calc
      e ≤ q.ramificationIdx (𝓞 K)*q.inertiaDeg (𝓞 K) :=
        Nat.le_mul_of_pos_right _ (q.inertiaDeg_pos (𝓞 K))
      _ ≤ ∑ a : p.asIdeal.primesOver (𝓞 L), a.val.ramificationIdx (𝓞 K)*a.val.inertiaDeg (𝓞 K) :=
        Finset.single_le_sum (f:=fun a : p.asIdeal.primesOver (𝓞 L) =>
          a.val.ramificationIdx (𝓞 K)*a.val.inertiaDeg (𝓞 K)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
      _ = Nat.card G := p.asIdeal.sum_ramification_inertia_eq_card (𝓞 L) (G:=G)
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
      _ ≤ 6 := degree
  have Hgood : w.valuation L (2*ι B)=1 := by
    have hh := p.valuation_liesOver L w (2*B)
    rw [good,one_pow,map_mul,map_ofNat] at hh
    exact hh.symm
  obtain ⟨γ,hγ⟩ := up w Hgood
  have hratio := p.valuation_liesOver L w y
  rw [hγ] at hratio
  have hlog := congrArg WithZero.log hratio
  change WithZero.log (_^e) = WithZero.log (γ^7) at hlog
  simp only [WithZero.log_pow,nsmul_eq_mul] at hlog
  interval_cases e <;> norm_num at hlog <;> omega

end Valuations

section Signed
variable {k T : Type*} [Field k] [Field T] [NumberField T] [Algebra k T]
variable {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover d)]
local notation "ι" => algebraMap k T

/-- A single representative works simultaneously at all the good primes. -/
theorem representative (β : T) (hβ : β^2 = ι d) (j : T →+* T)
    (fix : ∀ t : k, j (ι t) = ι t) (neg : j β = -β) (P : ClassGroup (Cover d)) :
    ∃ x : Tˣ, signedCharacter β hβ P = QuotientGroup.mk' (seventhPowers T) x ∧
      j (x : T) = (x : T)⁻¹ ∧
      ∀ p : HeightOneSpectrum (𝓞 T), p.valuation T (2*β)=1 →
        (7:ℤ) ∣ WithZero.log (p.valuation T (x : T)) := by
  classical
  have dn : d ≠ 0 := by
    intro zero
    have r : IsRoot (branchPoly d) 0 := by simp [IsRoot, branchPoly, zero]
    have e := degree_eq_one_of_irreducible_of_root (Fact.out : Irreducible (branchPoly d)) r
    have n : (branchPoly d).natDegree = 1 := natDegree_eq_of_degree_eq_some e
    rw [branchPoly, natDegree_X_pow_sub_C] at n
    contradiction
  obtain ⟨u,v,mon,hd,_,cn,cv,rfl⟩ := FortyOneMumford.representative P
  let U := u.map ι
  let L := U.SplittingField
  let : NumberField L := NumberField.of_module_finite T L
  let : IsGalois T L := { to_normal := Normal.of_isSplittingField U }
  let b := algebraMap T L
  let i := b.comp ι
  let : Algebra k L := i.toAlgebra
  have hs : (u.map i).Splits := by
    have h : (U.map b).Splits := SplittingField.splits U
    simpa only [U, Polynomial.map_map] using h
  obtain ⟨p,np,hp,ep⟩ := norm_polynomial L dn u v mon cv hs
  let q : k[X]⁰ := ⟨p, mem_nonZeroDivisors_of_ne_zero np⟩
  let s := (u.map i).roots
  let f := fun a : L => (v.map i).eval a
  have ev (z : T) : b (evalRoot z p) =
      (-1:L)^s.card * (s.map (fun a => f a - b z)).prod := by
    change b (p.eval₂ ι z) = _
    rw [hom_eval₂, ← eval_map]
    change (p.map (algebraMap k L)).eval (b z) = _
    rw [ep, ordinate_eval]
    rfl
  have b2 : (b β)^2 = i d := by rw [← map_pow, hβ]; rfl
  have points : ∀ a ∈ s, a ≠ 0 ∧ a^7 = (f a)^2 - (b β)^2 := by
    intro a ha
    rw [b2]
    exact root_condition L u v mon cv cn ha
  have free : ¬ branchPoly d ∣ p := by
    intro bad
    have zero := (branch_kernel β hβ p).mpr bad
    have plus : (s.map (fun a => f a - b β)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro z
      obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp z
      obtain ⟨nz, ae⟩ := points a ha
      exact pow_ne_zero 7 nz (by rw [ae, sub_eq_zero.mp he, sub_self])
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) plus)
      ((ev β).symm.trans (by rw [zero, map_zero]))
  let t := signedSymbol β hβ q
  have ratio : (t:T) = evalRoot β p / evalRoot (-β) p := signed_unramified β hβ q free
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [signedCharacter, ElevenKummerHom.descendIdealHom_mk0]
    change QuotientGroup.mk' (seventhPowers T) (signedSymbol β hβ (normGenerator (graphIdeal d u v))) = _
    rw [signed_generator_eq β hβ (graphIdeal d u v) q hp]
  · have j_eval (z : T) : j (evalRoot z p) = evalRoot (j z) p := by
      change j (p.eval₂ ι z) = p.eval₂ ι (j z)
      rw [hom_eval₂, show j.comp ι = ι from RingHom.ext fix]
    rw [ratio, map_div₀, j_eval, j_eval, map_neg, neg, neg_neg, inv_div]
  · have degree : Module.finrank T L ≤ 6 :=
      splitting_degree U (by simpa [U] using hd)
    apply order_descends degree β (t:T)
    intro w good
    have split : b (t:T) = (s.map (fun a => f a - b β)).prod /
        (s.map (fun a => f a + b β)).prod := by
      rw [ratio, map_div₀, ev, ev,
        mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
      simp only [map_neg, sub_neg_eq_add]
    change ∃ γ, w.valuation L (b (t:T)) = γ^7
    rw [split]
    exact divisor_valuation (w.valuation L) s f (b β) points good

end Signed

#print axioms divisor_valuation
#print axioms representative

end
end Proofs.Beal.FortyOneGoodPrime
