module

public import Proofs.Beal.VariableSplitKummer
import Mathlib.Tactic

/-! # The character of the exceptional Kummer class

If σ raises Z to r and ξ to b, reindexing by (i,a) ↦ (ri,ba)
shows that σ acts on the unit class by (r/7) b^19 modulo 29.
The corresponding multiplier on the Kummer group is (r/7) b^10.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitEigen
open NumberField VariableSplitCentered VariableSplitGlobalUnit
open VariableSplitInvisible (weight)
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

def sign (i : ℕ) : ℕ := if i=1 ∨ i=2 ∨ i=4 then 1 else 28

def eigen (r : Fin 6) (b : Fin 28) : ℕ := (sign (r.val+1)*(b.val+1)^19)%29

def multiplier (r : Fin 6) (b : Fin 28) : ℕ := (sign (r.val+1)*(b.val+1)^10)%29

theorem pair : ∀ (r : Fin 6) (b : Fin 28),
    eigen r b * multiplier r b ≡ b.val+1 [MOD 29] := by decide +kernel

private def rotate {n : ℕ} (r i : Fin n) : Fin n :=
  ⟨(r.val+1)*(i.val+1)%(n+1)-1, by
    have h : (r.val+1)*(i.val+1)%(n+1)<n+1 := Nat.mod_lt _ (Nat.succ_pos n)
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

private theorem first : ∀ r i : Fin 6, sign (r.val+1)*sign ((rotate r i).val+1)
    ≡ sign (i.val+1) [MOD 29] := by decide +kernel

private theorem second : ∀ b a : Fin 28, (b.val+1)^19*((rotate b a).val+1)^9
    ≡ (a.val+1)^9 [MOD 29] := by decide +kernel

private theorem relation (r : Fin 6) (b : Fin 28) (i : Fin 6) (a : Fin 28) :
    eigen r b * weight ((rotate r i).val+1) ((rotate b a).val+1) ≡
      weight (i.val+1) (a.val+1) [MOD 29] := by
  change (_%29)*(_%29) ≡ (sign (i.val+1)*(a.val+1)^9)%29 [MOD 29]
  refine ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).trans ?_
  rw [mul_mul_mul_comm]
  exact ((first r i).mul (second b a)).trans (Nat.mod_modEq ..).symm

local instance : Fact ((6:ℕ)+1).Prime := ⟨by decide⟩
local instance : Fact ((28:ℕ)+1).Prime := ⟨by decide⟩

theorem reindex {R : Type*} [CommRing R] {Z ξ : R} (hZ : Z^7=1) (hξ : ξ^29=1)
    (r : Fin 6) (b : Fin 28) :
    ∃ d : R, word Z ξ ^ eigen r b = word (Z^(r.val+1)) (ξ^(b.val+1)) * d^29 := by
  let k (i : Fin 6) (a : Fin 28) :=
    eigen r b * weight ((rotate r i).val+1) ((rotate b a).val+1)
  refine ⟨∏ i : Fin 6, ∏ a : Fin 28,
    (1 - (Z^(r.val+1))^(i.val+1) * (ξ^(b.val+1))^(a.val+1))^(k i a / 29), ?_⟩
  simp only [word, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  symm
  apply Fintype.prod_equiv (perm r)
  intro i
  apply Fintype.prod_equiv (perm b)
  intro a
  have e : k i a % 29 = weight (i.val+1) (a.val+1) :=
    Eq.trans (relation r b i a) (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_mul,show perm r i=rotate r i from rfl,
    show perm b a=rotate b a from rfl,pow_eq_pow_of_modEq (rot r i) hZ,
    pow_eq_pow_of_modEq (rot b a) hξ,←e,mul_comm (k i a / 29), Nat.mod_add_div,
    mul_comm _ (eigen r b)]

variable {E : Type*} [Field E] [NumberField E] {Z ξ : E}
variable (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)

abbrev value : E := algebraMap (𝓞 E) E (centered hZ hξ : 𝓞 E)

theorem value_unit : IsUnit (value hZ hξ) :=
  (centered hZ hξ).isUnit.map _

theorem action (σ : Gal(E/ℚ)) (r : Fin 6) (b : Fin 28)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1)) :
    ∃ d : E, σ (value hZ hξ) = (value hZ hξ)^(eigen r b) * d^29 := by
  let v := value hZ hξ
  let D := algebraMap (𝓞 E) E (correction hZ.toInteger hξ.toInteger)
  have T : word Z ξ = v * D^29 := by
    have hh := congrArg (algebraMap (𝓞 E) E) (word_eq hZ hξ)
    rw [map_word,map_mul,map_pow] at hh
    exact hh
  obtain ⟨d,hd⟩ := reindex hZ.pow_eq_one hξ.pow_eq_one r b
  have S : σ (word Z ξ) = word (Z^(r.val+1)) (ξ^(b.val+1)) :=
    (map_word σ.toRingHom Z ξ).trans (congrArg₂ word hr hb)
  rw [←S,T,map_mul,map_pow,mul_pow,pow_right_comm D,mul_assoc,←mul_pow] at hd
  have nz : v ≠ 0 := (value_unit hZ hξ).ne_zero
  have hn : D ≠ 0 := ((correction_unit hZ hξ).map (algebraMap (𝓞 E) E)).ne_zero
  have he : (σ D*d)^29 ≠ 0 :=
    right_ne_zero_of_mul (hd ▸ mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ (pow_ne_zero _ hn)))
  refine ⟨D^(eigen r b)/(σ D*d), ?_⟩
  rw [div_pow, ←mul_div_assoc,hd,mul_div_cancel_right₀ _ he]

#print axioms pair
#print axioms reindex
#print axioms action
end
end Proofs.Beal.VariableSplitEigen
