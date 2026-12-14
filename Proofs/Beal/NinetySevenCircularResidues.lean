module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # A split-prime certificate for the real circular units of conductor 485 -/

@[expose] public section
namespace Proofs.Beal.NinetySevenCircularResidues
open Finset
abbrev H := ZMod 96 × ZMod 2
abbrev F := ZMod 5
abbrev P := ZMod 50441
abbrev Conductor := ZMod 485
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

instance : Fact (Nat.Prime 50441) := ⟨by norm_num⟩

def place (h : H) : Conductor := 296^h.1.val * 22^h.2.val
def index (h : H) : ℕ := h.1.val + 96*h.2.val
def digit (n : ℕ) (h : H) : F := (n / 5^(index h) % 5 : ℕ)
def table := digit 59793389323199461037219276580611004168450427772089784158422132605240770997641202205492151002812297869314573759066302150904737971720615
private def weight := digit 25579872067778193465503885909280418788157472986114998823834750935558720989698068172178192287532929566452737641614728974853721160538153

theorem orbit_arithmetic : (416 : Conductor)^16 = 96 ∧ (416 : Conductor)^32 = 1 ∧
    (5 : ZMod 32)^8 = 1 ∧ (∀ k : Fin 8, 0 < k.val → (5 : ZMod 32)^k.val ≠ 1) := by
  decide +kernel

/-- Reduction of the real cyclotomic unit (1−ζᵃ)(1−ζ⁻ᵃ) at the chosen root. -/
def realUnit (a : Conductor) : P := (1-8500^a.val)*(1-8500^(-a).val)
def mu : P := 8500^97

theorem root_order : IsPrimitiveRoot (8500:P) 485 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0<485) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 485, 0 < i.val → (8500 : P) ^ i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

theorem complete_places : ∀ a : Conductor, a.val.Coprime 485 →
    ∃ s : H, place s=a ∨ place s= -a := by decide +kernel

private theorem place_product : ∀ s h : H,
    place (s+h)=place s*place h ∨ place (s+h)= -(place s*place h) := by decide +kernel

private theorem residue_table : ∀ h : H, mu^(table h).val=(realUnit (place h))^10088 := by
  decide +kernel

theorem entry (s h : H) : mu^(table (s+h)).val=(realUnit (place s*place h))^10088 := by
  rw [residue_table]
  rcases place_product s h with eq|eq
  · rw [eq]
  · rw [eq,realUnit,neg_neg,mul_comm]
    rfl

private theorem dual : ∀ h : H, ∑ k : H, weight k * table (h+k) =
    (if h=0 then 1 else 0) - 3 := by decide +kernel

/-- Every relation between the 192 columns has constant coefficients.
Omitting any one column leaves 191 independent real-unit residue vectors. -/
theorem relation {x : H → F} (zero : ∀ s : H, ∑ h : H, x h * table (h+s)=0)
    (i : H) : x i=3 * ∑ h : H, x h := by
  have test : ∑ h : H, x h * ((if h=i then 1 else 0)-3)=0 := by
    calc
      _ = ∑ h : H, x h * ∑ k : H, weight k * table ((h-i)+k) := by
        apply sum_congr rfl
        intro h _
        simp only [dual, sub_eq_zero]
      _ = ∑ k : H, weight k * ∑ h : H, x h * table (h+(k-i)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro h _
        rw [show h-i+k=h+(k-i) by abel]
        ring
      _ = 0 := by simp [zero]
  simp only [mul_sub,sum_sub_distrib, mul_ite, mul_one, mul_zero] at test
  simpa only [sum_ite_eq', mem_univ, ite_true, ←sum_mul, sub_eq_zero, mul_comm] using test

theorem independent_after_omission {x : H → F} (omitIndex : H) (absent : x omitIndex=0)
    (zero : ∀ s : H, ∑ h : H, x h * table (h+s)=0) : x=0 := by
  funext h
  exact (relation zero h).trans ((relation zero omitIndex).symm.trans absent)

/-- If the product of the 191 chosen real-unit values is a nonzero fifth power at
every split specialization, its exponents modulo five are all zero. -/
theorem detect_fifth_powers {x : H → F} (omitted : H) (absent : x omitted = 0)
    (fifths : ∀ s : H, ∃ y : Pˣ,
      ∏ h : H, realUnit (place s * place h) ^ (x h).val = (y : P)^5) : x = 0 := by
  apply independent_after_omission omitted absent
  intro s
  obtain ⟨y, hy⟩ := fifths s
  let N := ∑ h : H, (table (h+s)).val * (x h).val
  have exp : mu^N = 1 := by
    calc
      mu^N = ∏ h : H, mu^((table (h+s)).val * (x h).val) :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = (∏ h : H, realUnit (place s * place h) ^ (x h).val)^10088 := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro h _
        rw [pow_mul, add_comm h s, entry, pow_right_comm]
      _ = 1 := by
        rw [hy, ← pow_mul]
        exact ZMod.pow_card_sub_one_eq_one y.ne_zero
  have primitive : IsPrimitiveRoot mu 5 :=
    root_order.pow_of_dvd (p := 97) (by decide) (by decide)
  have cast : (N : F) = 0 := (ZMod.natCast_eq_zero_iff N 5).mpr
    ((primitive.pow_eq_one_iff_dvd N).mp exp)
  simpa only [N, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm] using cast

end Proofs.Beal.NinetySevenCircularResidues
