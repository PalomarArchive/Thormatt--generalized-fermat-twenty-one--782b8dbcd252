module

public import Proofs.Beal.VariableGraph
public import Proofs.Beal.VariableFunctionNormTransfer
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Tactic

/-! # Good-prime valuations of the signed character

The degree of a splitting field of a reduced graph is coprime to q.
At least one prime above each base prime has ramification index coprime
to q. The valuation calculation on the split graph therefore descends.
-/

@[expose] public section
namespace Proofs.Beal.VariableGoodPrime

open Polynomial IsDedekindDomain NumberField
open VariableCover VariableMumford VariableGraph
open scoped nonZeroDivisors
noncomputable section

variable {q : ℕ}

section Valuations
variable {K : Type*} [Field K]

/-- It suffices for the valuation of 2B to be a q-th power. This handles
the dyadic primes even when B is not integral. -/
theorem point_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {x y B : K} (h : y^2=x^q+B^2) (hx : x≠0)
    (good : ∃ γ, V (2*B)=γ^q) : ∃ γ, V ((y-B)/(y+B))=γ^q := by
  obtain ⟨a,ha⟩ := good
  have hp : (y-B)*(y+B)=x^q := by linear_combination h
  have hn : (y-B)*(y+B)≠0 := hp ▸ pow_ne_zero q hx
  have hden : V (y+B)≠0 := V.ne_zero_iff.mpr (right_ne_zero_of_mul hn)
  have hnum : V (y-B)≠0 := V.ne_zero_iff.mpr (left_ne_zero_of_mul hn)
  have hm : V (y-B)*V (y+B)=(V x)^q := by rw [←map_mul,hp,map_pow]
  have hd : V ((y+B)-(y-B))=a^q := by convert ha using 2; ring
  rw [map_div₀]
  rcases lt_trichotomy (V (y-B)) (V (y+B)) with lt|eq|gt
  · have hh : V (y+B)=a^q := (V.map_sub_eq_of_lt_left lt).symm.trans hd
    refine ⟨V x / (a*a), ?_⟩
    rw [div_pow, mul_pow, ← hm, ← hh, mul_div_mul_right _ _ hden]
  · exact ⟨1, by rw [eq, div_self hden, one_pow]⟩
  · have hh : V (y-B)=a^q := (V.map_sub_eq_of_lt_right gt).symm.trans hd
    refine ⟨a*a / V x, ?_⟩
    rw [div_pow, mul_pow, ← hm, ← hh, mul_div_mul_left _ _ hnum]

/-- Allow repeated abscissas and repeated ordinate factors. -/
theorem divisor_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (s : Multiset K) (f : K → K) (B : K)
    (points : ∀ a ∈ s, a ≠ 0 ∧ a^q = (f a)^2 - B^2) (good : ∃ γ, V (2*B)=γ^q) :
    ∃ γ : Γ, V ((s.map (fun r => f r-B)).prod / (s.map (fun r => f r+B)).prod) = γ^q := by
  rw [← Multiset.prod_map_div]
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | cons r s ih =>
    obtain ⟨nz, h⟩ := points r (by simp)
    obtain ⟨b,hb⟩ := ih (fun t ht => points t (Multiset.mem_cons_of_mem ht))
    obtain ⟨a,ha⟩ := point_valuation V (y := f r) (B := B) (x := r)
      (by linear_combination -h) nz good
    exact ⟨a*b, by simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ha, hb, mul_pow]⟩

variable [Fact q.Prime]

private theorem order_descends {L : Type*} [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (degree : (Module.finrank K L).Coprime q) (B y : K)
    (up : ∀ w : HeightOneSpectrum (𝓞 L), (∃ γ, w.valuation L (2*algebraMap K L B)=γ^q) →
      ∃ γ, w.valuation L (algebraMap K L y) = γ^q)
    (p : HeightOneSpectrum (𝓞 K)) (good : ∃ γ, p.valuation K (2*B)=γ^q) :
    (q:ℤ) ∣ WithZero.log (p.valuation K y) := by
  classical
  let ι := algebraMap K L
  let G := L ≃ₐ[K] L
  have : IsGaloisGroup G (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  let : Fintype (p.asIdeal.primesOver (𝓞 L)) := Fintype.ofFinite _
  have prime : q.Prime := Fact.out
  obtain ⟨P,he⟩ : ∃ P : p.asIdeal.primesOver (𝓞 L), ¬ q ∣ P.val.ramificationIdx (𝓞 K) := by
    by_contra! bad
    apply prime.coprime_iff_not_dvd.mp degree.symm
    rw [← IsGalois.card_aut_eq_finrank,
      ← p.asIdeal.sum_ramification_inertia_eq_card (𝓞 L) (G := G)]
    exact Finset.dvd_sum fun P _ => dvd_mul_of_dvd_left (bad P) _
  let w : HeightOneSpectrum (𝓞 L) := ⟨P.val, P.property.1,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P.val⟩
  let : w.asIdeal.LiesOver p.asIdeal := P.property.2
  let e := P.val.ramificationIdx (𝓞 K)
  have cop : IsCoprime (q : ℤ) (e : ℤ) := (prime.coprime_iff_not_dvd.mpr he).isCoprime
  have Hgood : ∃ γ, w.valuation L (2*ι B)=γ^q := by
    obtain ⟨a,ha⟩ := good
    have hh := p.valuation_liesOver L w (2*B)
    rw [ha, pow_right_comm, map_mul, map_ofNat] at hh
    exact ⟨_,hh.symm⟩
  obtain ⟨γ,hγ⟩ := up w Hgood
  have hratio := p.valuation_liesOver L w y
  rw [hγ] at hratio
  have hlog := congrArg WithZero.log hratio
  change WithZero.log (_^e) = WithZero.log (γ^q) at hlog
  simp only [WithZero.log_pow,nsmul_eq_mul] at hlog
  apply cop.dvd_of_dvd_mul_left
  rw [hlog]
  exact dvd_mul_right _ _

end Valuations

section Signed
variable [Fact q.Prime] [Fact (Odd q)]
variable {k T : Type*} [Field k] [Field T] [NumberField T] [Algebra k T]
variable {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover q d)]
local notation "ι" => algebraMap k T

/-- A single representative works simultaneously at all the good primes. -/
theorem representative (β : T) (hβ : β^2 = ι d) (j : T →+* T)
    (fix : ∀ t : k, j (ι t) = ι t) (neg : j β = -β) (P : ClassGroup (Cover q d)) :
    ∃ x : Tˣ, signedCharacter q β hβ P = QuotientGroup.mk' (powers q T) x ∧
      j (x : T) = (x : T)⁻¹ ∧
      ∀ p : HeightOneSpectrum (𝓞 T), (∃ γ, p.valuation T (2*β)=γ^q) →
        (q:ℤ) ∣ WithZero.log (p.valuation T (x : T)) := by
  classical
  have dn : d ≠ 0 := by
    intro zero
    have r : IsRoot (branchPoly d) 0 := by simp [IsRoot, branchPoly, zero]
    have e := degree_eq_one_of_irreducible_of_root (Fact.out : Irreducible (branchPoly d)) r
    have n : (branchPoly d).natDegree = 1 := natDegree_eq_of_degree_eq_some e
    rw [branchPoly, natDegree_X_pow_sub_C] at n
    contradiction
  obtain ⟨u,v,mon,hd,_,cn,cv,rfl⟩ := VariableMumford.representative P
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
  let aux : k[X]⁰ := ⟨p, mem_nonZeroDivisors_of_ne_zero np⟩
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
  have points : ∀ a ∈ s, a ≠ 0 ∧ a^q = (f a)^2 - (b β)^2 := by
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
      exact pow_ne_zero q nz (by rw [ae, sub_eq_zero.mp he, sub_self])
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) plus)
      ((ev β).symm.trans (by rw [zero, map_zero]))
  let t := signedSymbol β hβ aux
  have ratio : (t:T) = evalRoot β p / evalRoot (-β) p := signed_unramified β hβ aux free
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [signedCharacter, ElevenKummerHom.descendIdealHom_mk0]
    change QuotientGroup.mk' (powers q T) (signedSymbol β hβ (normGenerator (graphIdeal q d u v))) = _
    rw [signed_generator_eq β hβ (graphIdeal q d u v) aux hp]
  · have j_eval (z : T) : j (evalRoot z p) = evalRoot (j z) p := by
      change j (p.eval₂ ι z) = p.eval₂ ι (j z)
      rw [hom_eval₂, show j.comp ι = ι from RingHom.ext fix]
    rw [ratio, map_div₀, j_eval, j_eval, map_neg, neg, neg_neg, inv_div]
  · have degree : (Module.finrank T L).Coprime q :=
      VariableFunctionNormTransfer.genus_coprime U (natDegree_map_le.trans hd)
    apply order_descends degree β (t:T)
    intro w good
    have split : b (t:T) = (s.map (fun a => f a - b β)).prod /
        (s.map (fun a => f a + b β)).prod := by
      rw [ratio, map_div₀, ev, ev,
        mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
      simp only [map_neg, sub_neg_eq_add]
    change ∃ γ, w.valuation L (b (t:T)) = γ^q
    rw [split]
    exact divisor_valuation (w.valuation L) s f (b β) points good

end Signed

#print axioms divisor_valuation
#print axioms representative

end
end Proofs.Beal.VariableGoodPrime
