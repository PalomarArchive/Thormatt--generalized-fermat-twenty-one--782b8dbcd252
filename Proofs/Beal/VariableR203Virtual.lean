module

public import Proofs.Beal.VariableDetection
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-! # A generator and a unit represent every virtual class

Assume a prime occurs only once in the class number. One element with
a nonprincipal root ideal accounts for every nonprincipal virtual class.
The argument works over any number field, without a reciprocity map.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Virtual
open NumberField FractionalIdeal IsDedekindDomain
open VariableQuotient (FI principal_count ideal_root)
open VariableExclusion (Admissible)
open scoped nonZeroDivisors

variable {q : ℕ} [hq : Fact q.Prime]

theorem on_line {G : Type*} [CommGroup G] [Finite G] (size : ¬q^2 ∣ Nat.card G)
    {a b : G} (ha : a^q=1) (ne : a ≠ 1) (hb : b^q=1) :
    ∃ k : ℕ, k < q ∧ a^k = b := by
  let H := Subgroup.zpowers a
  have ord := orderOf_eq_prime ha ne
  have card : Nat.card H = q := (Nat.card_zpowers a).trans ord
  have cop : q.Coprime (Nat.card (G ⧸ H)) := by
    rw [hq.out.coprime_iff_not_dvd]
    intro hd
    apply size
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H,card,sq]
    exact mul_dvd_mul hd dvd_rfl
  have mem : b ∈ H := by
    rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff, ← Nat.dvd_one, ← cop]
    apply Nat.dvd_gcd _ (orderOf_dvd_natCard _)
    apply orderOf_dvd_of_pow_eq_one
    change (QuotientGroup.mk' H b)^q = 1
    rw [←map_pow,hb,map_one]
  obtain ⟨k,h⟩ := (Submonoid.mem_powers_iff b a).mp
    ((isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.mpr mem)
  refine ⟨k%q,Nat.mod_lt _ hq.out.pos,?_⟩
  rw [←ord,pow_mod_orderOf,h]

variable {E : Type*} [Field E] [NumberField E]

theorem fractional {A : 𝓞 E} (nz : A ≠ 0) {I : Ideal (𝓞 E)}
    (root : Ideal.span {A} = I^q) (bad : ¬ I.IsPrincipal) :
    ∃ J : (FI E)ˣ, (J:FI E)^q = spanSingleton (𝓞 E)⁰ (A:E) ∧
      ClassGroup.mk E J ≠ 1 := by
  have ne : I ≠ 0 := by
    intro h
    rw [h,zero_pow hq.out.ne_zero] at root
    exact nz (Ideal.span_singleton_eq_bot.mp root)
  let v : (Ideal (𝓞 E))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero ne⟩
  refine ⟨FractionalIdeal.mk0 E v,?_,?_⟩
  · rw [coe_mk0, ← coeIdeal_pow]
    change (↑(I^q) : FI E) = _
    rw [← root,coeIdeal_span_singleton]
  · rw [ClassGroup.mk_mk0]
    exact fun h => bad ((ClassGroup.mk0_eq_one_iff v.property).mp h)

theorem represent (size : ¬ q^2 ∣ classNumber E) {A : E}
    {J : (FI E)ˣ} (base : (J:FI E)^q = spanSingleton (𝓞 E)⁰ A)
    (bad : ClassGroup.mk E J ≠ 1) {x : E}
    {I : (FI E)ˣ} (root : (I:FI E)^q = spanSingleton (𝓞 E)⁰ x) :
    ∃ k : ℕ, k < q ∧ ∃ (u : (𝓞 E)ˣ) (y : E), x = (u:E) * (A^k * y^q) := by
  have killed {w : E} (U : (FI E)ˣ)
      (hw : (U:FI E)^q = spanSingleton (𝓞 E)⁰ w) : (ClassGroup.mk E U)^q = 1 := by
    rw [← map_pow,ClassGroup.mk_eq_one_iff]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨w,hw⟩
  have small : ¬q^2 ∣ Nat.card (ClassGroup (𝓞 E)) := by
    rw [Nat.card_eq_fintype_card]
    exact size
  obtain ⟨k,hk,e⟩ := on_line small (killed J base) bad (killed I root)
  have trivial : ClassGroup.mk E (I / J^k) = 1 := by
    rw [map_div,map_pow,e,div_self']
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at trivial
  obtain ⟨y,hy⟩ := trivial
  have id : (I:FI E) = (J:FI E)^k * spanSingleton (𝓞 E)⁰ y := by
    rw [←hy]
    change (I:FI E) = ((J^k * (I / J^k) : (FI E)ˣ) : FI E)
    rw [mul_div_cancel]
  rw [id,mul_pow,pow_right_comm,base,←map_pow,←map_pow,←map_mul] at root
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp root
  exact ⟨k,hk,u,y,hu.symm⟩

theorem decompose (size : ¬ q^2 ∣ classNumber E) {A : 𝓞 E} (nz : A ≠ 0)
    {I : Ideal (𝓞 E)} (base : Ideal.span {A} = I^q) (bad : ¬ I.IsPrincipal)
    {j : E ≃+* E} {x : Eˣ} (good : Admissible q j x) :
    ∃ k : ℕ, k < q ∧ ∃ (u : (𝓞 E)ˣ) (y : E), (x:E) = (u:E) * ((A:E)^k * y^q) := by
  obtain ⟨J,hJ,b⟩ := fractional nz base bad
  have nx := spanSingleton_ne_zero_iff (S:=(𝓞 E)⁰) |>.mpr x.ne_zero
  obtain ⟨K,hK,_⟩ := ideal_root hq.out.ne_zero nx (fun P => by
    rw [principal_count P x.ne_zero]
    exact dvd_neg.mpr (good.2 P))
  have ne : K ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.out.ne_zero] at hK
    exact nx hK.symm
  exact represent size hJ b (I:=Units.mk0 K ne) hK

#print axioms on_line
#print axioms fractional
#print axioms represent
#print axioms decompose
end Proofs.Beal.VariableR203Virtual
