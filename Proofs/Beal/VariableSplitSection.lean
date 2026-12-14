module

public import Proofs.Beal.VariableSplitComplement
import Mathlib.Tactic

/-! # A section of the full cyclotomic Galois group

Fix a lift g of δ. Every base automorphism σ has a unique lift commuting
with g. Starting with any lift t, put f = g t (t g)⁻¹. Then f fixes the
base, f^29 = 1 and g f g⁻¹ = f^9. Replacing t by f^18 t makes it commute
with g. Uniqueness makes the choice multiplicative.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSection
open NumberField Polynomial VariableSplitKummer VariableSplitCentered VariableSplitComplement
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 7800

section Lift
variable {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]

def Extends (σ : Gal(E/ℚ)) (t : Gal(L/ℚ)) : Prop :=
  ∀ x : E, t (algebraMap E L x) = algebraMap E L (σ x)

variable {σ σ' : Gal(E/ℚ)} {s t : Gal(L/ℚ)}

theorem Extends.mul (hs : Extends σ s) (ht : Extends σ' t) : Extends (σ*σ') (s*t) :=
  fun x => by rw [AlgEquiv.mul_apply,ht x,hs,AlgEquiv.mul_apply]

theorem Extends.inverse (hs : Extends σ s) : Extends σ⁻¹ s⁻¹ := by
  intro x
  apply s.injective
  rw [hs]
  exact (s.apply_symm_apply _).trans (congrArg (algebraMap E L) (σ.apply_symm_apply x).symm)

theorem Extends.ratio (hs : Extends σ s) (ht : Extends σ t) : Extends (1 : Gal(E/ℚ)) (s*t⁻¹) :=
  mul_inv_cancel σ ▸ hs.mul ht.inverse

theorem Extends.pow (hs : Extends (1 : Gal(E/ℚ)) s) (n : ℕ) : Extends (1 : Gal(E/ℚ)) (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => rfl
  | succ n ih =>
    rw [pow_succ]
    simpa only [mul_one] using ih.mul hs

end Lift

private theorem correct {G : Type*} [Group G] {g t f : G}
    (h : g * f * g⁻¹ = f^9) (hp : f^29=1) (he : g*t = f*(t*g)) :
    Commute g (f^18*t) := by
  have hc : g*f^18=(f^9)^18*g := by
    rw [←mul_inv_eq_iff_eq_mul,←conj_pow,h]
  show g * (f^18*t) = (f^18*t)*g
  rw [←mul_assoc,hc,mul_assoc,he,←mul_assoc,←pow_mul,←pow_succ,
    pow_eq_pow_of_modEq (by decide : 9*18+1 ≡ 18 [MOD 29]) hp,mul_assoc]

private theorem only_one {G : Type*} [Group G] {g f : G}
    (h : g*f*g⁻¹=f^9) (hp : f^29=1) (hc : Commute g f) : f = 1 := by
  rw [hc.eq,mul_inv_cancel_right] at h
  have h₈ : f^8=1 := mul_right_cancel (show f^8*f=1*f by rw [←pow_succ,←h,one_mul])
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 8 29)
    (orderOf_dvd_of_pow_eq_one h₈) (orderOf_dvd_of_pow_eq_one hp))

variable {E : Type*} [Field E] [NumberField E] [IsCyclotomicExtension {203} ℚ E]
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))]
variable {g : Gal(L/ℚ)} (hg : Lifts E g)

include hZ hξ hg in
theorem relative {f : Gal(L/ℚ)} (hf : Extends (1:Gal(E/ℚ)) f) :
    g*f*g⁻¹=f^9 ∧ f^29=1 := by
  let _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  let τ : Gal(L/E) := { f.toRingEquiv with commutes' := hf }
  let i : Gal(L/E) →* Gal(L/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have hi : i τ = f := AlgEquiv.ext fun _ => rfl
  have hτ : τ^29=1 := by rw [←(exceptional hZ hξ).card L]; exact pow_card_eq_one'
  rw [←hi,←map_pow,←map_pow,hτ,map_one,mul_inv_eq_iff_eq_mul]
  exact ⟨AlgEquiv.ext (nine hZ hξ L hg τ),rfl⟩

include hZ hξ hg in
theorem unique (σ : Gal(E/ℚ)) : ∃! t : Gal(L/ℚ), Extends σ t ∧ Commute g t := by
  obtain ⟨t,ht⟩ := VariableSplitLiftAction.lift hZ hξ L σ
  have ha : Extends σ t := ht
  have hd : Extends (δ E) g := hg
  let f := g*t*(t*g)⁻¹
  have hf : Extends (1:Gal(E/ℚ)) f := by
    have := IsCyclotomicExtension.isMulCommutative {203} ℚ E
    exact (hd.mul ha).ratio (by rw [mul_comm' (δ E) σ]; exact ha.mul hd)
  obtain ⟨hc,hp⟩ := relative hZ hξ L hg hf
  have H := correct hc hp (show g*t = f*(t*g) by unfold f; rw [mul_assoc,inv_mul_cancel,mul_one])
  have H' : Extends σ (f^18*t) := by simpa only [one_mul] using (hf.pow 18).mul ha
  refine ⟨_,⟨H',H⟩,?_⟩
  rintro s ⟨hs,cs⟩
  obtain ⟨h₁,h₂⟩ := relative hZ hξ L hg (hs.ratio H')
  exact mul_inv_eq_one.mp (only_one h₁ h₂ (cs.mul_right H.inv_right))

include hZ hξ hg in
theorem section_exists :
    ∃ s : Gal(E/ℚ) →* Gal(L/ℚ), Function.Injective s ∧ s (δ E) = g ∧
      ∀ σ, Extends σ (s σ) ∧ Commute g (s σ) := by
  let t (σ : Gal(E/ℚ)) := (unique hZ hξ L hg σ).choose
  have ht (σ : Gal(E/ℚ)) : Extends σ (t σ) ∧ Commute g (t σ) :=
    (unique hZ hξ L hg σ).choose_spec.1
  let s := MonoidHom.mk' t (fun σ τ => (unique hZ hξ L hg (σ*τ)).unique (ht _)
    ⟨(ht σ).1.mul (ht τ).1,(ht σ).2.mul_right (ht τ).2⟩)
  refine ⟨s,?_, (unique hZ hξ L hg (δ E)).unique (ht _) ⟨hg,Commute.refl _⟩,ht⟩
  intro σ τ eq
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E L).injective
  change t σ = t τ at eq
  rw [←(ht σ).1 x,eq,(ht τ).1 x]

#print axioms relative
#print axioms unique
#print axioms section_exists
end
end Proofs.Beal.VariableSplitSection
