module

public import Proofs.Beal.VariableOrbitUnits
import Mathlib.Tactic

/-! # Index of a corrected cyclotomic orbit at conductor 301

The group of real embeddings is noncyclic. We index it here by C₃ × C₄₂
and use a single dual vector over F₄₃. The 126 real factors lose one
direction, replaced by the unit of order 301. The arithmetic certificate
and independent checker are in `attempts/beal/rescue/reverse301/orbit/`.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Orbit
open Polynomial VariableOrbitMatrix VariableOrbitBasis VariableOrbitUnits
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

def F : ℤ[X] := (1-X)*(1+X^7+X^14)^2*(1+X^43+X^86)

theorem eval_F {R : Type*} [CommRing R] (x : R) :
    aeval x F = (1-x)*(1+x^7+x^14)^2*(1+x^43+x^86) := by simp [F]

private theorem conductor {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k ≠ 301 := by
  intro eq
  have h7 : 7 ∣ p := (by decide : Nat.Prime 7).dvd_of_dvd_pow
    (eq ▸ (by decide : 7 ∣ 301))
  have h43 : 43 ∣ p := (by decide : Nat.Prime 43).dvd_of_dvd_pow
    (eq ▸ (by decide : 43 ∣ 301))
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7
  omega

private theorem first {x : O 301} (hx : IsPrimitiveRoot x 301) : IsUnit (1-x) := by
  apply isUnit_iff_dvd_one.mpr
  have root := (isRoot_cyclotomic_iff_charZero (by decide : 0 < 301)).mpr hx
  simpa only [eval_one_cyclotomic_not_prime_pow conductor,root.eq_zero,sub_zero]
    using sub_dvd_eval_sub (1 : O 301) x (cyclotomic 301 (O 301))

private theorem three {x : O 301} {d : ℕ} (hn : x ≠ 1) (hd : (x^3)^d=x) :
    IsUnit (1+x+x^2) := by
  refine isUnit_iff_dvd_one.mpr ⟨∑ i ∈ Finset.range d, (x^3)^i, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [mul_one,←mul_assoc,show (x-1)*(1+x+x^2) = x^3-1 by ring,mul_geom_sum,hd]

theorem valid : Valid 301 F := by
  intro a
  let x := gen 301 ^ (a:ZMod 301).val
  have hx : IsPrimitiveRoot x 301 :=
    (primitive 301).pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have h₇ : ((x^7)^3)^29 = x^7 := by
    rw [←pow_mul,←pow_mul,show 7*(3*29)=301*2+7 by decide,pow_add,pow_mul,
      hx.pow_eq_one,one_pow,one_mul]
  have h₄₃ : ((x^43)^3)^5 = x^43 := by
    rw [←pow_mul,←pow_mul,show 43*(3*5)=301*2+43 by decide,pow_add,pow_mul,
      hx.pow_eq_one,one_pow,one_mul]
  rw [eval_F,show x^14=(x^7)^2 from pow_mul x 7 2,show x^86=(x^43)^2 from pow_mul x 43 2]
  exact ((first hx).mul ((three (mt (hx.pow_eq_one_iff_dvd 7).mp (by decide)) h₇).pow 2)).mul
    (three (mt (hx.pow_eq_one_iff_dvd 43).mp (by decide)) h₄₃)

abbrev H := ZMod 3 × ZMod 42
abbrev P := ZMod 12041

private instance : Fact (Nat.Prime 12041) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def u : G 301 := ⟨44,130,by decide,by decide⟩
def v : G 301 := ⟨218,29,by decide,by decide⟩
def place (i : H) := u^i.1.val * v^i.2.val

theorem place_add (i j : H) : place (i+j) = place i * place j := by
  have p : u^3 = 1 := by decide +kernel
  have q : v^42 = 1 := by decide +kernel
  simp only [place,Prod.fst_add,Prod.snd_add,ZMod.val_add,←pow_eq_pow_mod _ p,
    ←pow_eq_pow_mod _ q,pow_add]
  ac_rfl

theorem prim : IsPrimitiveRoot (13 : P) 301 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 301) (by decide +kernel) ?_
  intro k hk hlt
  have chk : ∀ i : Fin 301, 0 < i.val → (13 : P)^i.val ≠ 1 := by decide +kernel
  exact chk ⟨k,hlt⟩ hk

private def μ : P := 13^7

private theorem root : IsPrimitiveRoot μ 43 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide +kernel) (by decide +kernel))

private theorem tor : IsPrimitiveRoot
    (((13:P)^(1:ZMod 301).val/13^(-1:ZMod 301).val)^280) 43 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide +kernel) (by decide +kernel))

private def digit (x : ℕ) (i : H) : ZMod 43 :=
  ((x / 43^(42*i.1.val+i.2.val) % 43 : ℕ) : ZMod 43)

private def row := digit
  15760679377482009651653016616474906244354977428233878614422158732502604765551137164158350959928976819233955168816890759058744581697624324813757484171538565621429714381770264390831501368867567980293964110118

private def dual := digit
  73035043045693510666963298558788723683981538050377798267004992991131391606401700803890536595536560291073075231465063895584141745010701646362360569904674582419839185419938083093381417830263519045853879829

private def value (x : P) := (1-x)*(1+x^7+x^14)^2*(1+x^43+x^86)

private theorem atRow (i : H) :
    realValue F (13:P) (place i : ZMod 301)^280 = μ^(row i).val := by
  rw [realValue,eval_F,eval_F]
  exact (show ∀ j : H, (value (13^(place j:ZMod 301).val) *
    value (13^(-(place j:ZMod 301)).val))^280 = μ^(row j).val by decide +kernel) i

private theorem convolution : Dual row dual 14 := by
  constructor
  decide +kernel

theorem independent : Independent 43 (family valid place) :=
  VariableOrbitUnits.independent valid prim (by decide) (by decide : 43*280=12041-1)
    root tor convolution place_add atRow

theorem size : Fintype.card H = Nat.totient 301 / 2 := by
  rw [Fintype.card_prod,ZMod.card,ZMod.card]
  decide +kernel

theorem index : ¬43 ∣ (orbitUnits valid).index :=
  VariableOrbitUnits.index valid (by decide) size independent

theorem finite_index : (orbitUnits valid).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (fun h => index (h ▸ dvd_zero _))

#print axioms valid
#print axioms independent
#print axioms index
end
end Proofs.Beal.VariableR301Orbit
