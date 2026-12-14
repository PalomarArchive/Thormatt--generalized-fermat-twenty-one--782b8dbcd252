module

public import Proofs.Beal.VariableSplitSymbolFiveChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! # Swapping the arguments without prescribing the lifted roots

Only the exchange of X and Y and the action on ξ are prescribed. A
particular compatible choice gives the required sign, and independence
of the five roots transfers it to the given field automorphism.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFiveSwap
open VariableSplitSymbolCochain VariableSplitSymbolSwap VariableSplitSymbolFiveChange
open VariableSplitSymbolReciprocal VariableSplitSymbolInversion
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {q r : ℕ} [Fact q.Prime] {L : Type*} [Field L] {Γ : Type*}
    [Group Γ] [MulSemiringAction Γ L] {ξ : L}

private theorem flipped {u v t γ : L} (d : Data q Γ ξ (u/v) (t/v) γ) (hr : q = 2*r+1)
    (nz : v ≠ 0) :
    Data q Γ ξ (v/u) (-t/u)
      (D q ξ (u/v) / (γ * D q ξ 1) / (u/v)^r) := by
  have h := reciprocal_data d (inverted d) hr
  rw [inv_div,neg_div,div_div_div_cancel_right₀ nz,←neg_div] at h
  exact h

/-- A compatible reference tuple over the exchanged arguments. -/
def switched (d : Five q Γ ξ) (hr : q = 2*r+1) : Five q Γ ξ where
  x := d.y
  y := d.x
  a := d.b
  b := d.a
  t := -d.t
  γX := d.γY
  γY := d.γX
  γR := D q ξ (d.y/d.x) / (d.γR * D q ξ 1) / (d.y/d.x)^r
  γS := D q ξ ((d.y*d.a)/(d.x*d.b)) / (d.γS * D q ξ 1) / ((d.y*d.a)/(d.x*d.b))^r
  γZ := D q ξ (d.a/d.b) / (d.γZ * D q ξ 1) / (d.a/d.b)^r
  X := d.Y
  Y := d.X
  R := by exact flipped d.R hr d.X.a
  S := by exact flipped d.S hr (mul_ne_zero d.X.a d.Y.b)
  Z := by exact flipped d.Z hr d.Y.b

variable [NeZero (2 : ZMod q)]

private theorem opposite {u v t γ γ' : L} (odd : Odd q) (d : Data q Γ ξ (u/v) (t/v) γ)
    (e : Data q Γ ξ (v/u) (-t/u) γ') (nz : v ≠ 0) (g : Γ) :
    C e g = -C d g := by
  have h {a b : L} (s : Data q Γ ξ a b γ') (ha : a = (u/v)⁻¹)
      (hb : b = -(t/v)/(u/v)) : C s g = -C d g := by
    subst a b
    exact reciprocal d s odd g
  exact h e (inv_div _ _).symm (by rw [neg_div,neg_div,div_div_div_cancel_right₀ nz])

theorem switched_sign (d : Five q Γ ξ) (hr : q = 2*r+1) (g : Γ) :
    (switched d hr).χ g = -d.χ g := by
  have odd : Odd q := ⟨r,hr⟩
  let e := switched d hr
  have ha := opposite odd d.R e.R d.X.a g
  have hb := opposite odd d.S e.S (mul_ne_zero d.X.a d.Y.b) g
  have hc := opposite odd d.Z e.Z d.Y.b g
  change C e.R g = -C d.R g at ha
  change C e.S g = -C d.S g at hb
  change C e.Z g = -C d.Z g at hc
  have hx : C e.X g = C d.Y g := rfl
  have hy : C e.Y g = C d.X g := rfl
  rw [Five.χ,Five.χ,hx,hy,ha,hb,hc]
  abel

section Swap
variable (d : Five q Γ ξ) (odd : Odd q) {σ : L ≃+* L} (pull : Pull Γ σ)
  (hξ : σ ξ = ξ) (hx : σ (d.x^q) = d.y^q) (hy : σ (d.y^q) = d.x^q)

include odd pull hξ hx hy

theorem sign {g g' : Γ} (he : ∀ z : L, g • σ z = σ (g' • z)) : d.χ g' = -d.χ g := by
  obtain ⟨r,hr⟩ := odd
  have e : (moved d σ pull).x^q = (switched d hr).x^q := (map_pow σ d.x q).symm.trans hx
  have f : (moved d σ pull).y^q = (switched d hr).y^q := (map_pow σ d.y q).symm.trans hy
  exact (move_character σ pull d he).symm.trans
    ((change_of_eq _ _ hξ e f g).trans (switched_sign d hr g))

/-- A fixed Kummer representative suffices, without a restriction on any
lifted root. -/
theorem constant {z : L} (nz : z ≠ 0) (fixed : σ (z^q) = z^q)
    (rep : ∀ g : Γ, g • z = ξ^(d.χ g).val * z) (g : Γ) : d.χ g = 0 := by
  obtain ⟨g',he⟩ := pull g
  have h : (σ z/z)^q = 1 := by rw [div_pow,←map_pow,fixed,div_self (pow_ne_zero q nz)]
  obtain ⟨i,_,hi⟩ := d.X.prim.eq_pow_of_pow_eq_one h
  have eq := (div_eq_iff nz).mp hi.symm
  have action := he z
  rw [eq,smul_mul',smul_pow',d.X.fix,rep,rep,map_mul,map_pow,hξ,eq,mul_left_comm] at action
  have same : d.χ g = d.χ g' := unique d.X.prim
    (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i (d.X.prim.ne_zero (NeZero.ne q))) nz) action)
  rw [sign d odd pull hξ hx hy he] at same
  apply mul_left_cancel₀ (NeZero.ne (2 : ZMod q))
  rw [mul_zero,two_mul,←eq_neg_iff_add_eq_zero]
  exact same

end Swap

variable {K : Type*} [Field K] [Algebra K L] [IsAlgClosure K L]

/-- Extend an automorphism of the base to the algebraic closure.
Conjugation by the extension preserves the absolute Galois group. -/
theorem extends_base (s : K ≃+* K) :
    ∃ σ : L ≃+* L, Pull Gal(L/K) σ ∧
      ∀ x : K, σ (algebraMap K L x) = algebraMap K L (s x) := by
  let σ := IsAlgClosure.equivOfEquiv L L s
  have he (x : K) : σ (algebraMap K L x) = algebraMap K L (s x) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L s x
  refine ⟨σ,?_,he⟩
  intro g
  let t := (σ.trans g.toRingEquiv).trans σ.symm
  have ht (x : K) : t (algebraMap K L x) = algebraMap K L x := by
    change σ.symm (g (σ (algebraMap K L x))) = _
    rw [he,g.commutes,←he,σ.symm_apply_apply]
  refine ⟨{t with commutes' := ht},?_⟩
  intro z
  exact (σ.apply_symm_apply (g (σ z))).symm

/-- Formulation entirely in terms of the base automorphism and Kummer
data in its algebraic closure. No choice of a lift is required. -/
theorem constant_base {ζ X Y H : K} (d : Five q Gal(L/K) (algebraMap K L ζ))
    (odd : Odd q) (x : d.x^q = algebraMap K L X) (y : d.y^q = algebraMap K L Y)
    (s : K ≃+* K) (fix : s ζ = ζ) (sx : s X = Y) (sy : s Y = X) (sh : s H = H)
    {z : L} (nz : z ≠ 0) (hz : z^q = algebraMap K L H)
    (rep : ∀ g : Gal(L/K), g z = (algebraMap K L ζ)^(d.χ g).val * z) (g : Gal(L/K)) :
    d.χ g = 0 := by
  obtain ⟨σ,hs,he⟩ := extends_base (L:=L) s
  exact constant d odd hs (by rw [he,fix]) (by rw [x,y,he,sx]) (by rw [x,y,he,sy])
    nz (by rw [hz,he,sh]) rep g

#print axioms constant_base
#print axioms switched_sign
#print axioms sign
#print axioms constant
end
end Proofs.Beal.VariableSplitSymbolFiveSwap
