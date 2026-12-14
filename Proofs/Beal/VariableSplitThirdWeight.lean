module

public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # Tame action on the third division character

The automorphism sends ρ to ρ². Since 30 ≡ 1 modulo 29, telescoping
through 15 double rotations converts the double step back to the ordinary
one. Twice through the filtration multiplies the top exponent by 15².
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdWeight
open VariableSplitThirdChain

variable {J H : Type*} [CommGroup J] [Group H]
    {ρ : J →* J} {χ : J →* H} {T₁ T₂ T₃ : J}

theorem commute (ρ : J →* J) (y : J) :
    D (ρ.comp ρ) (D ρ y) = D ρ (D (ρ.comp ρ) y) := by
  simp only [D_apply,MonoidHom.comp_apply,map_div]
  rw [div_div_div_comm]

theorem telescope (per : ∀ x, ρ^[29] x = x) {y z : J}
    (e : D (ρ.comp ρ) y = z) (fix : ρ z = z) : D ρ y = z^15 := by
  change y / ρ (ρ y) = z at e
  have two : ρ (ρ y) = y / z := by rw [←e,div_div_cancel]
  have aux (n : ℕ) : ρ^[2*n] y = y/z^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih]
      change ρ (ρ (y / z^n)) = _
      rw [map_div,map_div,map_pow,fix,map_pow,fix,two,div_div,pow_succ']
  have h := aux 15
  rw [show 2*15=29+1 by decide,Function.iterate_succ_apply,per] at h
  rw [D_apply,h,div_div_cancel]

theorem twice (per : ∀ x, ρ^[29] x = x) {y z : J}
    (e : D (ρ.comp ρ) (D (ρ.comp ρ) y) = z) (fix : ρ z = z) :
    D ρ (D ρ y) = (z^15)^15 := by
  have h := telescope per e fix
  rw [←commute] at h
  exact telescope per h (by rw [map_pow,fix])

theorem value (h : Chain 29 ρ χ T₁ T₂ T₃) (per : ∀ x, ρ^[29] x = x)
    (δ : J →* J) (hr : ∀ x, δ (ρ x) = ρ (ρ (δ x))) (ht : δ T₁ = T₁)
    (x : J) (hx : x ∈ torsion ρ) : χ (δ x) = χ x ^ 22 := by
  obtain ⟨a,e⟩ := h.first (D ρ (D ρ x)) hx
  have conj (y : J) : δ (D ρ y) = D (ρ.comp ρ) (δ y) := by
    rw [D_apply,map_div,hr]; rfl
  have top := congrArg δ e
  rw [conj,conj,map_zpow,ht] at top
  have u := twice per top (by rw [map_zpow,h.fixed])
  have kill : (T₁^a)^29 = 1 := by
    rw [←zpow_natCast,←zpow_mul,mul_comm a,zpow_mul,zpow_natCast,h.kill,one_zpow]
  rw [←map_pow]
  apply h.equal
  rw [map_pow,map_pow,u,e,←pow_mul,show 15*15 = 29*7+22 by decide,pow_add,pow_mul,
    kill,one_pow,one_mul]

theorem weight (h : Chain 29 ρ χ T₁ T₂ T₃) (per : ∀ x, ρ^[29] x = x)
    (δ : J →* J) (hr : ∀ x, δ (ρ x) = ρ (ρ (δ x))) (ht : δ T₁ = T₁)
    (x : J) (hx : x ∈ torsion ρ) : χ (δ x)^4 = χ x := by
  obtain ⟨a,e⟩ := h.value x hx
  have ex : χ x ^ 29 = 1 := by
    rw [e,←zpow_natCast,←zpow_mul,mul_comm a,zpow_mul,zpow_natCast,
      ←h.order,pow_orderOf_eq_one,one_zpow]
  rw [value h per δ hr ht x hx,←pow_mul,show 22*4 = 29*3+1 by decide,pow_succ,pow_mul,
    ex,one_pow,one_mul]

#print axioms weight
#print axioms value
end Proofs.Beal.VariableSplitThirdWeight
