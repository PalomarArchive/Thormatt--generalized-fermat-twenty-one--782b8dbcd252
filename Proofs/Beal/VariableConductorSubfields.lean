module

public import Proofs.Beal.VariableTwoSubfields
import all Proofs.Beal.VariableTwoSubfields
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Class bounds from three quadratic fixed fields

For commuting involutions σ and τ, project an arbitrary σ-inverted
class using 1+τ and 1−τ. The two projections are fixed by τ and στ.
Their fixed fields control the order of the original class, even when
it has no prescribed exponent. For the full class number use also the
subfield fixed by σ.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorSubfields
open NumberField VariableClassAction
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

variable {q : ℕ}

section General
variable {B : Type*} [Field B] [NumberField B] (σ τ : Gal(B/ℚ))

abbrev Fixed := IntermediateField.fixedField (Subgroup.zpowers σ)

def bound : ℕ := 4 * classNumber (Fixed τ) * classNumber (Fixed (σ*τ))

theorem bound_coprime (ho : Odd q) (ht : q.Coprime (classNumber (Fixed τ)))
    (hst : q.Coprime (classNumber (Fixed (σ*τ)))) :
    q.Coprime (bound σ τ) :=
  ((ho.coprime_two_right.pow_right 2).mul_right ht).mul_right hst

theorem fixed_degree (sq : σ^2=1) (ne : σ ≠ 1) : Module.finrank (Fixed σ) B = 2 := by
  rw [Fixed,IntermediateField.finrank_fixedField_eq_card,Nat.card_zpowers]
  exact orderOf_eq_prime sq ne

/-- For a fixed class, its square is the extension of a norm class. -/
theorem fixed_power (hs : σ^2=1) (x : ClassGroup (𝓞 B))
    (fix : action B σ.toRingEquiv x = x) : x^(2 * classNumber (Fixed σ)) = 1 := by
  let H := Subgroup.zpowers σ
  let _ : IsGalois (Fixed σ) B := IsGalois.of_fixed_field B H
  have invariant (δ : B ≃ₐ[Fixed σ] B) : action B δ.toRingEquiv x = x := by
    let g := (IntermediateField.subgroupEquivAlgEquiv H).symm δ
    have eq : (g:Gal(B/ℚ)).toRingEquiv = δ.toRingEquiv := by
      apply RingEquiv.ext
      intro y
      exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H δ) y
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr g.property
    rw [←eq,←hn]
    exact VariableTwoSubfields.fixed_power ℚ B σ x fix n
  obtain ⟨y,hy⟩ := FortyOneNorm.fixed_power (Fixed σ) B x fun δ => by
    rw [←ExceptionalUnramifiedCharacter.action_eq]
    exact invariant δ
  have dvd : Module.finrank (Fixed σ) B ∣ 2 := by
    rw [Fixed,IntermediateField.finrank_fixedField_eq_card,Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hs
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply dvd_trans _ (mul_dvd_mul dvd (dvd_refl (classNumber (Fixed σ))))
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul,←hy,←map_pow,classNumber,pow_card_eq_one,map_one]

private theorem twice (hs : σ^2=1) (x : ClassGroup (𝓞 B)) :
    action B σ.toRingEquiv (action B σ.toRingEquiv x) = x := by
  have eq : σ.toRingEquiv * σ.toRingEquiv = 1 :=
    congrArg AlgEquiv.toRingEquiv ((sq σ).symm.trans hs)
  exact (descend_mul B σ.toRingEquiv σ.toRingEquiv x).symm.trans
    (by rw [eq,descend_one])

/-- The order bound for σ-inverted classes uses just the two other
fixed fields. The class need not be killed by q. -/
theorem inverted_power (hs : σ^2=1) (ht : τ^2=1) (comm : Commute σ τ)
    (x : ClassGroup (𝓞 B)) (inv : action B σ.toRingEquiv x = x⁻¹) :
    x ^ bound σ τ = 1 := by
  let t := action B τ.toRingEquiv
  let a := t x * x
  let b := x / t x
  have he : t (t x) = x := twice τ ht x
  have fa : action B τ.toRingEquiv a = a := by
    change t (t x * x) = _
    rw [map_mul,he,mul_comm]
  have fb : action B (σ*τ).toRingEquiv b = b := by
    have e : action B σ.toRingEquiv (t x) = (t x)⁻¹ := by
      have h : σ.toRingEquiv * τ.toRingEquiv = τ.toRingEquiv * σ.toRingEquiv :=
        congrArg AlgEquiv.toRingEquiv comm.eq
      change descend B σ.toRingEquiv (descend B τ.toRingEquiv x) = _
      rw [←descend_mul,h,descend_mul]
      exact (congrArg t inv).trans (map_inv t x)
    have T : t b = t x / x := by rw [show b = x / t x from rfl,map_div,he]
    change descend B (σ.toRingEquiv*τ.toRingEquiv) b = b
    rw [descend_mul]
    change action B σ.toRingEquiv (t b) = _
    rw [T,map_div,e,inv,inv_div_inv]
  have pa := fixed_power τ ht a fa
  have pb := fixed_power (σ*τ) (by rw [comm.mul_pow,hs,ht,one_mul]) b fb
  have product : a*b = x^2 := by
    dsimp only [a,b]
    rw [mul_comm (t x),mul_assoc,mul_div_cancel,sq]
  rw [bound,show 4*classNumber (Fixed τ)*classNumber (Fixed (σ*τ)) =
    2*(2*classNumber (Fixed τ)*classNumber (Fixed (σ*τ))) by ring,pow_mul,←product,mul_pow]
  rw [pow_mul,pa,one_pow,one_mul]
  rw [show 2*classNumber (Fixed τ)*classNumber (Fixed (σ*τ)) =
    2*classNumber (Fixed (σ*τ))*classNumber (Fixed τ) by ring,pow_mul,pb,one_pow]

theorem inverted_trivial (ho : Odd q) (hs : σ^2=1) (ht : τ^2=1) (comm : Commute σ τ)
    (hτ : q.Coprime (classNumber (Fixed τ))) (hστ : q.Coprime (classNumber (Fixed (σ*τ))))
    (x : ClassGroup (𝓞 B)) (kill : x^q=1) (inv : action B σ.toRingEquiv x = x⁻¹) :
    x = 1 := by
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←bound_coprime σ τ ho hτ hστ]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill)
    (orderOf_dvd_of_pow_eq_one (inverted_power σ τ hs ht comm x inv))

/-- The three quadratic subfields control the odd part of the full
class number. Independence is only needed to ensure all three are proper. -/
theorem class_number [hq : Fact q.Prime] (ho : Odd q) (hs : σ^2=1) (ht : τ^2=1)
    (comm : Commute σ τ) (hσ : q.Coprime (classNumber (Fixed σ)))
    (hτ : q.Coprime (classNumber (Fixed τ))) (hστ : q.Coprime (classNumber (Fixed (σ*τ)))) :
    q.Coprime (classNumber B) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  intro dvd
  have card : q ∣ Nat.card (ClassGroup (𝓞 B)) := by rw [Nat.card_eq_fintype_card]; exact dvd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q card
  have killed : x^q=1 := hx ▸ pow_orderOf_eq_one x
  have inv : action B σ.toRingEquiv x = x⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    have bound' := fixed_power σ hs (action B σ.toRingEquiv x*x)
      (by rw [map_mul,twice σ hs,mul_comm])
    rw [←orderOf_eq_one_iff,←Nat.dvd_one,←ho.coprime_two_right.mul_right hσ]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by rw [mul_pow,←map_pow,killed,map_one,one_mul]))
      (orderOf_dvd_of_pow_eq_one bound')
  rw [inverted_trivial σ τ ho hs ht comm hτ hστ x killed inv,orderOf_one] at hx
  exact hq.out.ne_one hx.symm

end General

#print axioms fixed_power
#print axioms inverted_power
#print axioms inverted_trivial
#print axioms class_number

end
end Proofs.Beal.VariableConductorSubfields
