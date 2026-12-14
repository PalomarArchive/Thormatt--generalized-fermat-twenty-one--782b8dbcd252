module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A norm symbol computed by carries

We use a quotient of all two-variable functions by coboundaries. We only
need equality in this quotient, so there is no need to compute a Brauer group.
The two arguments of the symbol are a character of the automorphism group
and a scalar unit. The last lemma computes the symbol on a linear norm.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneSymbol
open Polynomial
noncomputable section
set_option maxHeartbeats 600000

variable {F M : Type*} [Field F] [Field M] [Algebra F M]
variable {p : ℕ} [NeZero p]
local notation "G" => Gal(M/F)
local notation "ι" => algebraMap F M

def boundary : (G → Mˣ) →* (G × G → Mˣ) where
  toFun f s := f s.1 * Units.map s.1.toMonoidHom (f s.2) / f (s.1*s.2)
  map_one' := by ext; simp
  map_mul' f g := by
    funext s
    simp only [Pi.mul_apply, map_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ac_rfl

abbrev Target (F M : Type*) [Field F] [Field M] [Algebra F M] :=
  (Gal(M/F) × Gal(M/F) → Mˣ) ⧸ (boundary (F := F) (M := M)).range

def carry (a b : ZMod p) := (a.val + b.val) / p

theorem digits (a b : ZMod p) :
    (a+b).val + p * carry a b = a.val + b.val := by
  rw [ZMod.val_add,carry,Nat.mod_add_div]

def cochain (k : G → ZMod p) : Fˣ →* (G × G → Mˣ) where
  toFun b s := Units.map (ι).toMonoidHom b ^ carry (k s.1) (k s.2)
  map_one' := by ext; simp
  map_mul' b c := by funext s; simp only [map_mul,mul_pow,Pi.mul_apply]

def symbol (k : G → ZMod p) : Fˣ →* Target F M :=
  (QuotientGroup.mk' boundary.range).comp (cochain k)

omit [NeZero p] in
theorem vanishes (k : G → ZMod p) (b : Fˣ) :
    symbol k b = 1 ↔ ∃ f : G → M, (∀ σ, f σ ≠ 0) ∧ ∀ σ τ,
      f σ * σ (f τ) = ι (b : F) ^ carry (k σ) (k τ) * f (σ*τ) := by
  change (QuotientGroup.mk' boundary.range) (cochain k b) = 1 ↔ _
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,MonoidHom.mem_range]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun σ => f σ,fun σ => (f σ).ne_zero,fun σ τ => ?_⟩
    have he := congrArg (fun u : Mˣ => (u : M)) (congrFun hf (σ,τ))
    change ↑(f σ * Units.map σ.toMonoidHom (f τ) / f (σ*τ) : Mˣ) =
      (↑(Units.map (ι).toMonoidHom b ^ carry (k σ) (k τ) : Mˣ) : M) at he
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_mul] at he
    exact (div_eq_iff (f (σ*τ)).ne_zero).mp he
  · rintro ⟨f,hn,hf⟩
    refine ⟨fun σ => Units.mk0 (f σ) (hn σ),?_⟩
    funext ⟨σ,τ⟩
    apply Units.ext
    simp only [boundary,cochain,MonoidHom.coe_mk,OneHom.coe_mk,Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val,Units.val_mul]
    exact (div_eq_iff (hn (σ*τ))).mpr (hf σ τ)

theorem symbol_power (k : G → ZMod p) (hk : ∀ σ τ, k (σ*τ) = k σ + k τ) (b : Fˣ) :
    symbol k (b^p) = 1 := by
  refine (vanishes ..).mpr ⟨fun σ => ι (b : F) ^ (k σ).val,fun σ =>
    pow_ne_zero _ ((map_ne_zero ι).mpr b.ne_zero),?_⟩
  intro σ τ
  simp only [map_pow,AlgEquiv.commutes,Units.val_pow_eq_pow_val,hk]
  rw [← pow_mul,← pow_add,← pow_add,Nat.add_comm (p * _), digits]

private lemma carry_balance (a b c d : ZMod p) :
    carry a c + carry b d + carry (a+c) (b+d) =
      carry (a+b) (c+d) + carry a b + carry c d := by
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos p)
  simp only [Nat.mul_add]
  have := digits a c
  have := digits b d
  have := digits (a+c) (b+d)
  have := digits (a+b) (c+d)
  have := digits a b
  have := digits c d
  rw [show a+c+(b+d) = a+b+(c+d) by abel] at *
  omega

theorem symbol_add (k l : G → ZMod p)
    (hk : ∀ σ τ, k (σ*τ) = k σ + k τ) (hl : ∀ σ τ, l (σ*τ) = l σ + l τ) (b : Fˣ) :
    symbol (k+l) b = symbol k b * symbol l b := by
  let u := Units.map (ι).toMonoidHom b
  let f (σ : G) := u ^ carry (k σ) (l σ)
  have fix (σ : G) : Units.map σ.toMonoidHom u = u :=
    Units.ext (σ.commutes (b : F))
  have h : cochain k b * cochain l b = cochain (k+l) b * boundary f := by
    funext ⟨σ,τ⟩
    change u ^ carry (k σ) (k τ) * u ^ carry (l σ) (l τ) =
      u ^ carry (k σ + l σ) (k τ + l τ) * (f σ * Units.map σ.toMonoidHom (f τ) / f (σ*τ))
    simp only [f,map_pow,fix,hk,hl]
    rw [← mul_div_assoc,eq_div_iff_mul_eq',← pow_add,← pow_add]
    rw [← pow_add,← pow_add,carry_balance,Nat.add_assoc]
  have trivial : QuotientGroup.mk' boundary.range (boundary f) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨f,rfl⟩
  simp only [symbol,MonoidHom.comp_apply,← map_mul,h]
  rw [map_mul,trivial]
  exact (mul_one (M := Target F M) _).symm

/-- Action of the Galois group on a chosen radical. -/
def Acts (ζ : F) (α : M) (k : G → ZMod p) :=
  ∀ σ : G, σ α = ι ζ ^ (k σ).val * α

variable {ζ : F} {α β : M} {k l : Gal(M/F) → ZMod p}

theorem exists_action (hz : IsPrimitiveRoot ζ p) {a : Fˣ} (ha : α^p = ι (a : F)) :
    ∃ k : G → ZMod p, Acts ζ α k := by
  have n : α ≠ 0 := fun e => (map_ne_zero ι).mpr a.ne_zero (by
    rw [← ha,e,zero_pow (NeZero.ne p)])
  have ex (σ : G) : ∃ i : ZMod p, σ α = ι ζ ^ i.val * α := by
    have h : (σ α / α)^p = 1 := by
      rw [div_pow,← map_pow,ha,AlgEquiv.commutes,div_self ((map_ne_zero ι).mpr a.ne_zero)]
    obtain ⟨i,hi,he⟩ := (hz.map_of_injective (ι).injective).eq_pow_of_pow_eq_one h
    exact ⟨i, by rw [ZMod.val_natCast_of_lt hi]; exact (div_eq_iff n).mp he.symm⟩
  exact Classical.axiomOfChoice ex

private theorem power_add (hz : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    ι ζ ^ (a+b).val = ι ζ ^ a.val * ι ζ ^ b.val := by
  rw [← pow_add,← digits,pow_add,pow_mul,(hz.map_of_injective (ι).injective).pow_eq_one,
    one_pow,mul_one]

theorem Acts.add (h : Acts ζ α k) (hz : IsPrimitiveRoot ζ p) (hn : α ≠ 0) :
    ∀ σ τ, k (σ*τ) = k σ + k τ := by
  intro σ τ
  apply ZMod.val_injective
  apply (hz.map_of_injective (ι).injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  apply mul_right_cancel₀ hn
  rw [← h _,AlgEquiv.mul_apply,h τ,map_mul,map_pow,AlgEquiv.commutes,h σ,power_add hz]
  ring

theorem Acts.mul (h : Acts ζ α k) (g : Acts ζ β l) (hz : IsPrimitiveRoot ζ p) :
    Acts ζ (α*β) (k+l) := by
  intro σ
  rw [map_mul,h σ,g σ,Pi.add_apply,power_add hz]
  ring

theorem Acts.zero_of_power (h : Acts ζ α k) (hz : IsPrimitiveRoot ζ p) (w : Fˣ)
    (ha : α^p = ι (w : F)^p) : k = 0 := by
  have n := (map_ne_zero ι).mpr w.ne_zero
  obtain ⟨i,_,e⟩ := (hz.map_of_injective (ι).injective).eq_pow_of_pow_eq_one
    (ξ := α / ι (w : F)) (by rw [div_pow,ha,div_self (pow_ne_zero _ n)])
  have eq := (div_eq_iff n).mp e.symm
  have na : α ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (pow_ne_zero _ ((hz.map_of_injective (ι).injective).ne_zero (NeZero.ne p))) n
  funext σ
  apply ZMod.val_injective
  apply (hz.map_of_injective (ι).injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  apply mul_right_cancel₀ na
  rw [← h _,Pi.zero_apply,ZMod.val_zero,pow_zero,one_mul,eq,map_mul,map_pow,
    AlgEquiv.commutes,AlgEquiv.commutes]

omit [NeZero p] in
theorem symbol_zero (b : Fˣ) : symbol (0 : G → ZMod p) b = 1 := by
  apply (vanishes ..).mpr
  refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
  simp [carry]

/-- Linear norm relation. The partial products form the cochain trivializing
the symbol. Taking w = 1 yields the Steinberg relation. -/
theorem linear_norm (hz : IsPrimitiveRoot ζ p) (act : Acts ζ α k) (hn : α ≠ 0)
    (w : F) (b : Fˣ) (hb : ι (b : F) = ι w ^ p - α^p) : symbol k b = 1 := by
  let term (i : ℕ) := ι w - ι ζ ^ i * α
  let P (n : ℕ) := ∏ i ∈ Finset.range n, term i
  have full : P p = ι (b : F) := by
    have e := congrArg (Polynomial.eval (ι w))
      (X_pow_sub_C_eq_prod (hz.map_of_injective (ι).injective) (NeZero.pos p)
        (show α^p = α^p from rfl))
    rw [hb]
    simpa only [P,term,eval_sub,eval_pow,eval_X,eval_C,eval_prod] using e.symm
  have nonzero (i : ℕ) : term i ≠ 0 := by
    intro h
    have hw := sub_eq_zero.mp h
    apply (map_ne_zero ι).mpr b.ne_zero
    rw [hb,hw,mul_pow,pow_right_comm,(hz.map_of_injective (ι).injective).pow_eq_one,
      one_pow,one_mul,sub_self]
  have more (n : ℕ) : P (p+n) = ι (b : F) * P n := by
    rw [← full]
    simp only [P,Finset.prod_range_add,term,pow_add,
      (hz.map_of_injective (ι).injective).pow_eq_one,one_mul]
  have blocks (m n : ℕ) : P (n + p*m) = ι (b : F)^m * P n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,show n+(p*m+p) = p+(n+p*m) by omega,more,ih,pow_succ',mul_assoc]
  refine (vanishes ..).mpr ⟨fun σ => P (k σ).val,fun _ =>
    Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i),?_⟩
  intro σ τ
  dsimp only
  rw [act.add hz hn,← blocks,digits]
  simp only [P,Finset.prod_range_add,map_prod]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i _
  simp only [term,map_sub,AlgEquiv.commutes,map_mul,map_pow,act σ,pow_add]
  ring

#print axioms symbol_power
#print axioms symbol_add
#print axioms linear_norm

end
end Proofs.Beal.FortyOneSymbol
