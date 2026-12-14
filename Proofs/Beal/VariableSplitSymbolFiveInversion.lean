module

public import Proofs.Beal.VariableSplitSymbolFiveSwap
import Mathlib.Tactic

/-! # Inversion of the generator on the generic five-term character

No root choices are imposed on a lift of the base automorphism. If σ
inverts ξ and fixes the two arguments, then σ sends a Kummer root z
for the signed cochain to a root for the opposite character. Thus
z·σz is invariant. The ratio z/σz gives twice the original character,
which also allows a direct combination of inversion with the swap.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFiveInversion
open VariableSplitSymbolCochain VariableSplitSymbolSwap VariableSplitSymbolFiveChange
open VariableSplitSymbolInversion VariableSplitCocycle
open VariableSplitSymbolFiveSwap (extends_base constant_base)
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] {Γ : Type*}
    [Group Γ] [MulSemiringAction Γ L] {ξ : L}

def reversed (d : Five q Γ ξ) : Five q Γ ξ⁻¹ where
  x := d.x
  y := d.y
  a := d.a
  b := d.b
  t := d.t
  γX := D q ξ d.x / (d.γX * D q ξ 1)
  γY := D q ξ d.y / (d.γY * D q ξ 1)
  γR := D q ξ (d.y/d.x) / (d.γR * D q ξ 1)
  γS := D q ξ ((d.y*d.a)/(d.x*d.b)) / (d.γS * D q ξ 1)
  γZ := D q ξ (d.a/d.b) / (d.γZ * D q ξ 1)
  X := inverted d.X
  Y := inverted d.Y
  R := inverted d.R
  S := inverted d.S
  Z := inverted d.Z

private theorem unchanged {a b γ γ' : L} (d : Data q Γ ξ a b γ)
    (e : Data q Γ ξ⁻¹ a b γ') (g : Γ) : C e g = C d g := by
  rw [C,C,alternating,alternating,invert_c d e,invert_m d e,invert_n d e,neg_mul_neg]

theorem reversed_character (d : Five q Γ ξ) (g : Γ) : (reversed d).χ g = d.χ g := by
  let e := reversed d
  have hx : C e.X g = C d.X g := unchanged d.X e.X g
  have hy : C e.Y g = C d.Y g := unchanged d.Y e.Y g
  have hr : C e.R g = C d.R g := unchanged d.R e.R g
  have hs : C e.S g = C d.S g := unchanged d.S e.S g
  have hz : C e.Z g = C d.Z g := unchanged d.Z e.Z g
  rw [Five.χ,Five.χ,hx,hy,hr,hs,hz]

section Inversion

variable (d : Five q Γ ξ) {σ : L ≃+* L} (pull : Pull Γ σ)
  (hξ : σ ξ = ξ⁻¹) (hx : σ (d.x^q) = d.x^q) (hy : σ (d.y^q) = d.y^q)
include pull hξ hx hy

theorem invariant {g g' : Γ} (he : ∀ z : L, g • σ z = σ (g' • z)) :
    d.χ g' = d.χ g := by
  have e : (moved d σ pull).x^q = (reversed d).x^q := (map_pow σ d.x q).symm.trans hx
  have f : (moved d σ pull).y^q = (reversed d).y^q := (map_pow σ d.y q).symm.trans hy
  exact (move_character σ pull d he).symm.trans
    ((change_of_eq _ _ hξ e f g).trans (reversed_character d g))

variable {z : L} (rep : ∀ g : Γ, g • z = ξ^(d.χ g).val * z)
include rep

theorem opposite (g : Γ) : g • σ z = (ξ^(d.χ g).val)⁻¹ * σ z := by
  obtain ⟨g',he⟩ := pull g
  rw [he,rep,map_mul,map_pow,hξ,inv_pow,invariant d pull hξ hx hy he]

theorem fixed_product (g : Γ) : g • (z * σ z) = z * σ z := by
  rw [smul_mul',rep,opposite d pull hξ hx hy rep,mul_mul_mul_comm,
    mul_inv_cancel₀ (pow_ne_zero _ (d.X.prim.ne_zero (NeZero.ne q))),one_mul]

theorem ratio_rep {r : ℕ} (hr : q = 2*r+1) (g : Γ) :
    g • ((z/σ z)^(r+1)) = ξ^(d.χ g).val * (z/σ z)^(r+1) := by
  let f := MulSemiringAction.toRingHom Γ L g
  have h : g • (z/σ z) = (g • z)/(g • σ z) := map_div₀ f _ _
  have e : (ξ^(d.χ g).val)^q = 1 := by rw [pow_right_comm,d.X.prim.pow_eq_one,one_pow]
  rw [smul_pow',h,rep,opposite d pull hξ hx hy rep,←div_mul_div_comm,div_inv_eq_mul,←sq,
    mul_pow,←pow_mul,show 2*(r+1) = q+1 by omega,pow_succ,e,one_mul]

end Inversion

variable {K : Type*} [Field K] [Algebra K L] [IsAlgClosure K L]
variable {ζ X Y H : K} (d : Five q Gal(L/K) (algebraMap K L ζ))
  (x : d.x^q = algebraMap K L X) (y : d.y^q = algebraMap K L Y)
  (i : K ≃+* K) (inv : i ζ = ζ⁻¹) (ix : i X = X) (iy : i Y = Y)
  {z : L} (nz : z ≠ 0) (hz : z^q = algebraMap K L H)
  (rep : ∀ g : Gal(L/K), g z = (algebraMap K L ζ)^(d.χ g).val * z)
include x y inv ix iy hz rep

/-- The product of the Kummer element and its conjugate is a q-th power
in the base field, including for an infinite Galois extension. -/
theorem product_base [IsGalois K L] : ∃ a : K, H * i H = a^q := by
  obtain ⟨σ,hs,he⟩ := extends_base (L:=L) i
  have fixed (g : Gal(L/K)) : g (z * σ z) = z * σ z :=
    fixed_product d hs (by rw [he,inv,map_inv₀]) (by rw [x,he,ix]) (by rw [y,he,iy]) rep g
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  refine ⟨a,(algebraMap K L).injective ?_⟩
  rw [map_mul,map_pow,ha,mul_pow,←map_pow σ,hz,he]

include nz
variable [NeZero (2 : ZMod q)]

/-- Direct combination with the swap. A fixed ratio is enough. -/
theorem fixed_ratio (odd : Odd q) (s : K ≃+* K) (fix : s ζ = ζ)
    (sx : s X = Y) (sy : s Y = X) (hs : s (H/i H) = H/i H) (g : Gal(L/K)) :
    d.χ g = 0 := by
  obtain ⟨r,hr⟩ := odd
  obtain ⟨σ,pu,he⟩ := extends_base (L:=L) i
  have w : ((z/σ z)^(r+1))^q = algebraMap K L ((H/i H)^(r+1)) := by
    rw [pow_right_comm,div_pow,←map_pow σ,hz,he,map_pow,map_div₀]
  have ne := pow_ne_zero (r+1) (div_ne_zero nz ((map_ne_zero_iff σ σ.injective).mpr nz))
  apply constant_base d ⟨r,hr⟩ x y s fix sx sy (by rw [map_pow,hs]) ne w _ g
  exact ratio_rep d pu (by rw [he,inv,map_inv₀]) (by rw [x,he,ix]) (by rw [y,he,iy]) rep hr

/-- For a normalized element H = h·P, it suffices that inversion fixes P
and the swap fixes both h and its conjugate. -/
theorem supported (odd : Odd q) (s : K ≃+* K) (fix : s ζ = ζ)
    (sx : s X = Y) (sy : s Y = X) {h P : K} (fac : H = h*P)
    (ip : i P = P) (sh : s h = h) (sih : s (i h) = i h) (g : Gal(L/K)) :
    d.χ g = 0 := by
  have np : P ≠ 0 := by
    intro e
    exact pow_ne_zero q nz (hz.trans (by rw [fac,e,mul_zero,map_zero]))
  refine fixed_ratio d x y i inv ix iy nz hz rep odd s fix sx sy ?_ g
  rw [fac,map_mul i,ip,mul_div_mul_right _ _ np,map_div₀,sh,sih]

/-- The support condition need only hold in the quotient by q-th powers. -/
theorem supported_mod (odd : Odd q) (s : K ≃+* K) (fix : s ζ = ζ)
    (sx : s X = Y) (sy : s Y = X) {h P w : K} (fac : H = h*P*w^q)
    (ip : i P = P) (sh : s h = h) (sih : s (i h) = i h) (g : Gal(L/K)) :
    d.χ g = 0 := by
  have nw : w ≠ 0 := by
    intro e
    exact pow_ne_zero q nz (hz.trans (by rw [fac,e,zero_pow (NeZero.ne q),mul_zero,map_zero]))
  have ne : algebraMap K L w ≠ 0 := fun e => nw ((algebraMap K L).map_eq_zero_iff.mp e)
  have pw : (z/algebraMap K L w)^q = algebraMap K L (h*P) := by
    rw [div_pow,hz,fac,map_mul,map_pow,mul_div_cancel_right₀ _ (pow_ne_zero q ne)]
  have e (t : Gal(L/K)) : t (z/algebraMap K L w) =
      (algebraMap K L ζ)^(d.χ t).val * (z/algebraMap K L w) := by
    rw [map_div₀,t.commutes,rep,mul_div_assoc]
  exact supported d x y i inv ix iy (div_ne_zero nz ne) pw e odd s fix sx sy rfl ip sh sih g

#print axioms supported_mod
#print axioms invariant
#print axioms ratio_rep
#print axioms product_base
#print axioms fixed_ratio
#print axioms supported
end
end Proofs.Beal.VariableSplitSymbolFiveInversion
