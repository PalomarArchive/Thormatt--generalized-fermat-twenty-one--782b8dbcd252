module

public import Proofs.Beal.VariableR301LiftWeights
import Mathlib.Tactic

/-! # A common complement through any lift of the tame generator -/

@[expose] public section
namespace Proofs.Beal.VariableR301Section
open NumberField Polynomial VariableOrbitUnits
open VariableR301Centered (Z ξ hZ hξ t T Good)
open VariableR301Eigen (eigen)
open VariableSplitSection (Extends)
open scoped VariableR301GlobalField
open VariableR301LiftAction
open VariableR301GlobalField (tameGal signGal)
open VariableR301UnitAction (two)
open VariableR301LiftWeights (multiplier conjugate)
open VariableR301UnitAction (Δ b s b_s)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

/-- Multiplication by the inverse of one minus the tame conjugation multiplier. -/
private def adjust (m : ℕ) : ℕ := if m=7 then 15 else 10

private theorem balance {m : ℕ} (hm : Good m) :
    multiplier m * adjust m + 1 ≡ adjust m [MOD 43] := by
  rcases hm with rfl|rfl <;> decide

private theorem correct {G : Type*} [Group G] {g t f : G} {e k : ℕ}
    (h : g*f*g⁻¹ = f^e) (hp : f^43=1) (he : g*t = f*(t*g))
    (eq : e*k+1 ≡ k [MOD 43]) : Commute g (f^k*t) := by
  have hc : g*f^k = (f^e)^k*g := by rw [←mul_inv_eq_iff_eq_mul,←conj_pow,h]
  show g * (f^k*t) = (f^k*t)*g
  rw [←mul_assoc,hc,mul_assoc,he,←mul_assoc,←pow_mul,←pow_succ,
    pow_eq_pow_of_modEq eq hp,mul_assoc]

private theorem only_one {G : Type*} [Group G] {g f : G} {e k : ℕ}
    (h : g*f*g⁻¹ = f^e) (hp : f^43=1) (hc : Commute g f)
    (eq : e*k+1 ≡ k [MOD 43]) : f = 1 := by
  rw [hc.eq,mul_inv_cancel_right] at h
  have a := pow_eq_pow_of_modEq eq hp
  rw [pow_succ,pow_mul,←h] at a
  exact mul_left_cancel (a.trans (mul_one _).symm)

theorem cube : two^3=1 := by
  apply (IsCyclotomicExtension.Rat.galEquivZMod 301 (E 301)).injective
  rw [map_pow,map_one,VariableR301UnitAction.two,MulEquiv.apply_symm_apply]
  decide


local notation "Base" => E 301

variable {m : ℕ} (hm : Good m)
variable (L : Type*) [Field L] [NumberField L] [Algebra Base L] [IsSplittingField Base L (poly m)]
variable {S : Gal(L/ℚ)} (hS : Extends tameGal S)

include hm hS

theorem relative {f : Gal(L/ℚ)} (hf : Extends (1:Gal(Base/ℚ)) f) :
    S*f*S⁻¹=f^(multiplier m) ∧ f^43=1 := by
  let _ : IsScalarTower ℚ Base L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  let τ : Gal(L/Base) := { f.toRingEquiv with commutes' := hf }
  let i : Gal(L/Base) →* Gal(L/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have hi : i τ = f := AlgEquiv.ext fun _ => rfl
  have hτ : τ^43=1 := by rw [←card hm L]; exact pow_card_eq_one'
  rw [←hi,←map_pow,←map_pow,hτ,map_one,mul_inv_eq_iff_eq_mul]
  exact ⟨AlgEquiv.ext (conjugate hm L hS τ),rfl⟩

theorem unique (σ : Gal(Base/ℚ)) : ∃! t : Gal(L/ℚ), Extends σ t ∧ Commute S t := by
  obtain ⟨t,ht⟩ := lift hm L σ
  let f := S*t*(t*S)⁻¹
  have hf : Extends (1:Gal(Base/ℚ)) f := by
    have := IsCyclotomicExtension.isMulCommutative {301} ℚ Base
    exact (hS.mul ht).ratio (by rw [mul_comm' tameGal σ]; exact ht.mul hS)
  obtain ⟨hc,hp⟩ := relative hm L hS hf
  have H := correct hc hp (show S*t = f*(t*S) by unfold f; rw [mul_assoc,inv_mul_cancel,mul_one])
    (balance hm)
  have H' : Extends σ (f^(adjust m)*t) := by
    simpa only [one_mul] using (hf.pow (adjust m)).mul ht
  refine ⟨_,⟨H',H⟩,?_⟩
  rintro s ⟨hs,cs⟩
  obtain ⟨h₁,h₂⟩ := relative hm L hS (hs.ratio H')
  exact mul_inv_eq_one.mp (only_one h₁ h₂ (cs.mul_right H.inv_right) (balance hm))

theorem section_exists :
    ∃ ρ : Gal(Base/ℚ) →* Gal(L/ℚ), Function.Injective ρ ∧ ρ tameGal = S ∧
      ∀ σ, Extends σ (ρ σ) ∧ Commute S (ρ σ) := by
  let t (σ : Gal(Base/ℚ)) := (unique hm L hS σ).choose
  have ht (σ : Gal(Base/ℚ)) : Extends σ (t σ) ∧ Commute S (t σ) :=
    (unique hm L hS σ).choose_spec.1
  let ρ := MonoidHom.mk' t (fun σ τ => (unique hm L hS (σ*τ)).unique (ht _)
    ⟨(ht σ).1.mul (ht τ).1,(ht σ).2.mul_right (ht τ).2⟩)
  refine ⟨ρ,?_, (unique hm L hS tameGal).unique (ht _) ⟨hS,Commute.refl _⟩,ht⟩
  intro σ τ eq
  apply AlgEquiv.ext
  intro x
  apply (algebraMap Base L).injective
  change t σ = t τ at eq
  rw [←(ht σ).1 x,eq,(ht τ).1 x]

theorem system :
    ∃ (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)), u s = S ∧
      (∀ d, Extends (b d) (u d)) ∧ Extends two R ∧
      (∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv) ∧ R^3 = 1 := by
  obtain ⟨ρ,_,eq,hρ⟩ := section_exists hm L hS
  refine ⟨ρ.comp b,ρ two,?_,fun d => (hρ _).1,(hρ _).1,?_,?_⟩
  · rw [MonoidHom.comp_apply,b_s,eq]
  · intro d x
    have := IsCyclotomicExtension.isMulCommutative {301} ℚ Base
    have e : ρ (b d)*ρ two = ρ two*ρ (b d) := by
      rw [←map_mul,←map_mul,mul_comm' (b d) two]
    exact congrArg (fun g : Gal(L/ℚ) => g x) e
  · rw [←map_pow,cube,map_one]

#print axioms relative
#print axioms unique
#print axioms section_exists
#print axioms system

end
end Proofs.Beal.VariableR301Section
