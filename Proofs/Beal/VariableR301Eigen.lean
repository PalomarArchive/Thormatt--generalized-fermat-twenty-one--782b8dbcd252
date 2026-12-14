module

public import Proofs.Beal.VariableR301Centered
import Mathlib.Tactic

/-! # Character action on the two centered power classes

The character on the seventh roots takes 3 to 7 modulo 43. The character
on the 43rd roots has weight m. Reindexing the least-residue product
produces the explicit power needed to compare reductions as well.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Eigen
open VariableR301Centered VariableOrbitUnits VariableOrbitLocalKernel
open VariableLocalization (powerMap)
open VariableKernel (classes_exponent)
open scoped VariableR301Local
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def theta (r : ℕ) := #[0,1,6,7,36,37,42][r%7]!

def eigen (m : ℕ) (r : Fin 6) (b : Fin 42) : ℕ :=
  (theta (r.val+1)*(b.val+1)^m)%43

private def rotate {n : ℕ} (r i : Fin n) : Fin n :=
  ⟨(r.val+1)*(i.val+1)%(n+1)-1, by
    have h : (r.val+1)*(i.val+1)%(n+1) < n+1 := Nat.mod_lt _ (Nat.succ_pos n)
    have := r.isLt
    omega⟩

private theorem rot {n : ℕ} [Fact (n+1).Prime] (r i : Fin n) :
    (r.val+1)*(i.val+1) ≡ (rotate r i).val+1 [MOD n+1] := by
  have hp : (n+1).Prime := Fact.out
  have ne : ¬(n+1) ∣ (r.val+1)*(i.val+1) := fun h =>
    (hp.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  change _ ≡ (r.val+1)*(i.val+1)%(n+1)-1+1 [MOD n+1]
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ne))]
  exact (Nat.mod_modEq ..).symm

private def perm {n : ℕ} [Fact (n+1).Prime] (r : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (rotate r) (Finite.injective_iff_bijective.mp (by
    intro i j e
    have hc := (Fact.out : (n+1).Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega : 0<r.val+1) (by omega))
    have he := Nat.ModEq.cancel_left_of_coprime hc ((rot r i).trans (by rw [e]; exact (rot r j).symm))
    exact Fin.ext (Nat.add_right_cancel (he.eq_of_lt_of_lt (by omega) (by omega)))))

private theorem first : ∀ r i : Fin 6, theta (r.val+1)*coeff ((rotate r i).val+1)
    ≡ coeff (i.val+1) [MOD 43] := by decide +kernel

private theorem second {m : ℕ} (hm : Good m) : ∀ b a : Fin 42,
    (b.val+1)^m * ((rotate b a).val+1)^(42-m) ≡ (a.val+1)^(42-m) [MOD 43] := by
  rcases hm with rfl|rfl <;> decide +kernel

private theorem relation {m : ℕ} (hm : Good m)
    (r : Fin 6) (b : Fin 42) (i : Fin 6) (a : Fin 42) :
    eigen m r b * weight m ((rotate r i).val+1) ((rotate b a).val+1) ≡
      weight m (i.val+1) (a.val+1) [MOD 43] := by
  unfold eigen weight
  refine ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).trans ?_
  rw [mul_mul_mul_comm]
  exact ((first r i).mul (second hm b a)).trans (Nat.mod_modEq ..).symm

local instance : Fact ((6:ℕ)+1).Prime := ⟨by decide⟩
local instance : Fact ((42:ℕ)+1).Prime := ⟨by decide⟩

variable {m : ℕ}

theorem reindex (hm : Good m) {R : Type*} [CommRing R] {x y : R} (hx : x^7=1) (hy : y^43=1)
    (r : Fin 6) (b : Fin 42) :
    ∃ d : R, word m x y ^ eigen m r b = word m (x^(r.val+1)) (y^(b.val+1)) * d^43 := by
  let k (i : Fin 6) (a : Fin 42) :=
    eigen m r b * weight m ((rotate r i).val+1) ((rotate b a).val+1)
  refine ⟨∏ i : Fin 6, ∏ a : Fin 42,
    (1 - (x^(r.val+1))^(i.val+1) * (y^(b.val+1))^(a.val+1))^(k i a / 43), ?_⟩
  simp only [word,product,←Finset.prod_pow,←Finset.prod_mul_distrib]
  symm
  apply Fintype.prod_equiv (perm r)
  intro i
  apply Fintype.prod_equiv (perm b)
  intro a
  have e : k i a % 43 = weight m (i.val+1) (a.val+1) :=
    Eq.trans (relation hm r b i a) (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_mul,show perm r i=rotate r i from rfl,
    show perm b a=rotate b a from rfl,pow_eq_pow_of_modEq (rot r i) hx,
    pow_eq_pow_of_modEq (rot b a) hy,←e,mul_comm (k i a / 43),Nat.mod_add_div,
    mul_comm _ (eigen m r b)]

theorem action (hm : Good m) (σ : E 301 ≃+* E 301) (r : Fin 6) (b : Fin 42)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1)) :
    powerMap 43 σ.toRingHom (T m) = T m ^ eigen m r b := by
  obtain ⟨d,hd⟩ := reindex hm hz.pow_eq_one hw.pow_eq_one r b
  let f := (NumberField.RingOfIntegers.mapRingEquiv σ).toRingHom
  have hs : f z = z^(r.val+1) := NumberField.RingOfIntegers.ext hr
  have ht : f w = w^(b.val+1) := NumberField.RingOfIntegers.ext hb
  have eq : f (word m z w) = word m (z^(r.val+1)) (w^(b.val+1)) := by
    rw [map_word,hs,ht]
  rw [←eq] at hd
  have wd : IsUnit (word m z w) := product_unit (weight m)
  have du : IsUnit d := by
    have he := wd.pow (eigen m r b)
    rw [hd] at he
    exact (isUnit_pow_iff (by decide : 43≠0)).mp (isUnit_of_mul_isUnit_right he)
  let u := (product_unit (weight m)).unit
  have e : u^(eigen m r b) = act σ u * du.unit^43 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec]
    exact hd
  rw [←word_class]
  change cls 43 301 (act σ u) = cls 43 301 u ^ _
  rw [←map_pow,e,map_mul,map_pow,classes_exponent,mul_one (cls 43 301 (act σ u))]

theorem weight (hm : Good m) {σ : E 301 ≃+* E 301}
    (hs : σ (generator 301) = generator 301 ^ 218) :
    powerMap 43 σ.toRingHom (T m) = T m ^ ((3:ZMod 43)^m).val := by
  have a : σ Z = Z^((0:Fin 6).val+1) := by
    rw [Z,map_pow,hs,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) (generator_primitive 301).pow_eq_one
  have b : σ ξ = ξ^((2:Fin 42).val+1) := by
    rw [ξ,map_pow,hs,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) (generator_primitive 301).pow_eq_one
  rw [action hm σ 0 2 a b]
  rcases hm with rfl|rfl <;> rfl

theorem inverted (hm : Good m) {j : E 301 ≃+* E 301}
    (hj : j (generator 301) = generator 301 ^ 216) :
    powerMap 43 j.toRingHom (T m) = (T m)⁻¹ := by
  have a : j Z = Z^((5:Fin 6).val+1) := by
    rw [Z,map_pow,hj,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) (generator_primitive 301).pow_eq_one
  have b : j ξ = ξ^((0:Fin 42).val+1) := by
    rw [ξ,map_pow,hj,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) (generator_primitive 301).pow_eq_one
  rw [action hm j 5 0 a b,show eigen m 5 0=42 by rcases hm with rfl|rfl <;> decide]
  exact eq_inv_of_mul_eq_one_left ((pow_succ (T m) 42).symm.trans (classes_exponent _))

#print axioms reindex
#print axioms action
#print axioms weight
#print axioms inverted
end
end Proofs.Beal.VariableR301Eigen
