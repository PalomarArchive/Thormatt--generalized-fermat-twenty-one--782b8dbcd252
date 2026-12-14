module

public import Proofs.Beal.VariableSplitConjugation
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic

/-! # The lifted order-28 action

On the base take δ given by the exponent 176, which is 1 modulo 7
and 2 modulo 29. Every lift g conjugates the relative group by the
ninth power. The only fixed relative automorphism is the identity,
so g^28=1. Thus every lift generates a complement above ⟨δ⟩.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitComplement
open NumberField Polynomial VariableSplitKummer VariableSplitCentered VariableSplitEigen
open IsCyclotomicExtension.Rat
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

def step : (ZMod 203)ˣ := ⟨176,15,by decide,by decide⟩

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {203} ℚ E]

def δ : Gal(E/ℚ) := (galEquivZMod 203 E).symm step

theorem delta_order : orderOf (δ E) = 28 := by
  rw [δ, MulEquiv.orderOf_eq]
  apply orderOf_eq_of_pow_and_pow_div_prime
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact (by decide : (176 : ZMod 203)^28=1)
  · intro p hp hd
    have h : p = 2 ∨ p = 7 := by
      rcases hp.dvd_mul.mp (show p ∣ 2^2*7 from hd) with h|h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    intro eq
    have he := congrArg Units.val eq
    rw [Units.val_pow_eq_pow_val,Units.val_one] at he
    rcases h with rfl|rfl
    · exact (by decide : (176:ZMod 203)^(28/2 : ℕ) ≠ 1) he
    · exact (by decide : (176:ZMod 203)^(28/7 : ℕ) ≠ 1) he

theorem delta_pow {x : E} (hx : x^203=1) : δ E x = x^176 := by
  rw [galEquivZMod_apply_of_pow_eq 203 E _ hx, δ, MulEquiv.apply_symm_apply]
  rfl

theorem delta_seven {x : E} (hx : x^7=1) : δ E x = x := by
  rw [delta_pow E (by rw [show 203=7*29 by decide,pow_mul,hx,one_pow]),
    show 176=7*25+1 by decide,pow_succ,pow_mul,hx,one_pow,one_mul]

theorem delta_twentynine {x : E} (hx : x^29=1) : δ E x = x^2 := by
  rw [delta_pow E (by rw [show 203=29*7 by decide,pow_mul,hx,one_pow]),
    show 176=29*6+2 by decide,pow_add,pow_mul,hx,one_pow,one_mul]

variable {E} {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))]

def Lifts (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {203} ℚ E]
    {K : Type*} [Field K] [NumberField K] [Algebra E K] (g : Gal(K/ℚ)) : Prop :=
  ∀ x : E, g (algebraMap E K x) = algebraMap E K (δ E x)

include hZ hξ in
theorem lift_exists : ∃ g : Gal(L/ℚ), Lifts E g :=
  VariableSplitLiftAction.lift hZ hξ L (δ E)

include hZ hξ in
theorem nine {g : Gal(L/ℚ)} (hg : Lifts E g) (τ : Gal(L/E)) (x : L) :
    g (τ x) = (τ^9) (g x) := by
  have hr := delta_seven E hZ.pow_eq_one
  have hb := delta_twentynine E hξ.pow_eq_one
  have e := VariableSplitConjugation.commute hZ hξ L (δ E) 0 1 (by simpa using hr) hb g hg τ x
  rwa [show multiplier 0 1 = 9 by decide] at e

include hZ hξ in
omit [NumberField L] in
theorem trivial {τ : Gal(L/E)} (e : τ^9 = τ) : τ = 1 := by
  have h₈ : τ^8 = 1 := mul_right_cancel (show τ^8 * τ = 1 * τ by
    rw [←pow_succ,e,one_mul])
  have h₂₉ : τ^29 = 1 := by rw [←(exceptional hZ hξ).card L]; exact pow_card_eq_one'
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 8 29)
    (orderOf_dvd_of_pow_eq_one h₈) (orderOf_dvd_of_pow_eq_one h₂₉))

private theorem on_base {g : Gal(L/ℚ)} (hg : Lifts E g) (n : ℕ) (x : E) :
    (g^n) (algebraMap E L x) = algebraMap E L ((δ E^n) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,hg _]

include hZ hξ in
private theorem central {g t : Gal(L/ℚ)} (hg : Lifts E g)
    (fix : ∀ x : E, t (algebraMap E L x) = algebraMap E L x) (c : Commute g t) : t = 1 := by
  let τ : Gal(L/E) := { t.toRingEquiv with commutes' := fix }
  have eq : τ^9 = τ := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [← nine hZ hξ L hg τ y]
    exact DFunLike.congr_fun c.eq y
  have ht := trivial hZ hξ L eq
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun ht x)

include hZ hξ in
theorem order {g : Gal(L/ℚ)} (hg : Lifts E g) : orderOf g = 28 := by
  have fix (x : E) : (g^28) (algebraMap E L x) = algebraMap E L x := by
    rw [on_base L hg, ←delta_order E, pow_orderOf_eq_one,AlgEquiv.one_apply]
  have h28 := central hZ hξ L hg fix (Commute.self_pow g 28)
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h28)
  rw [←delta_order E,orderOf_dvd_iff_pow_eq_one]
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E L).injective
  rw [←on_base L hg,pow_orderOf_eq_one,AlgEquiv.one_apply,AlgEquiv.one_apply]

#print axioms delta_order
#print axioms lift_exists
#print axioms nine
#print axioms trivial
#print axioms order
end
end Proofs.Beal.VariableSplitComplement
