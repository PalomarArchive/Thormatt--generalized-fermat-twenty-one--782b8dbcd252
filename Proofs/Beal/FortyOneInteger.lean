module

public import Proofs.Beal.FortyOneDescent
public import Proofs.Beal.FortyOneUnits
public import Proofs.Beal.FortyOneMatrix
import Proofs.Beal.SeventeenQuarticTransfer
import Mathlib.Tactic

/-! # The conductor-41 descent under one class-number hypothesis

The nineteen circular units pass the digit test unconditionally. Extension of
ideals to the full cyclotomic field preserves order-seven classes because the
relative norm of an extended ideal is its square.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneInteger

open NumberField FortyOneRealFactor FortyOneDescent
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

/-- The explicit digit matrix detects every real unit modulo seventh powers. -/
theorem unit_detection : UnitDetection :=
  FortyOneUnits.unit_detection_of_embed
    (FortyOneMatrix.detect primitive
      (fun i => FortyOneUnits.embed (FortyOneUnits.circular i : O))
      FortyOneUnits.circular_embed)

private theorem trivial (classes : ¬ 7 ∣ classNumber C41)
    (x : ClassGroup (𝓞 C41)) (hx : x ^ 7 = 1) : x = 1 := by
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr classes
  rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) orderOf_dvd_card

theorem minus_classes (classes : ¬ 7 ∣ classNumber C41) :
    FortyOneQuotient.NoInvertedSevenClasses C41 :=
  fun _ hx _ => trivial classes _ hx

/-- An order-seven class in the real subfield would have order dividing two. -/
theorem real_classes (classes : ¬ 7 ∣ classNumber C41) :
    Nat.Coprime 7 (classNumber K) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
  intro h
  have hd : 7 ∣ Nat.card (ClassGroup O) := by rw [Nat.card_eq_fintype_card]; exact h
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 7 hd
  have hp : x ^ 7 = 1 := hx ▸ pow_orderOf_eq_one x
  have he := trivial classes (ClassGroup.extendedHom O (𝓞 C41) x)
    (by rw [← map_pow, hp, map_one])
  have hr := SeventeenQuarticTransfer.principal_power (S := 𝓞 C41) x he
  rw [← IsFractionRing.finrank_eq O K (𝓞 C41) C41,
    Algebra.IsQuadraticExtension.finrank_eq_two K C41] at hr
  have ho := orderOf_dvd_of_pow_eq_one hr
  rw [hx] at ho
  exact (by decide : ¬ (7 : ℕ) ∣ 2) ho

/-- The three alternatives for a primitive signed solution use just the
prime-to-seven class-number assumption on the full cyclotomic field. -/
theorem descent (classes : ¬ 7 ∣ classNumber C41)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ 41 + b ^ 41 = c ^ 7) (hn : a * b * c ≠ 0) :
    IsCoprime a b ∧ ∃ (u : ℤ) (y : O), u ≠ 0 ∧ y ≠ 0 ∧
      (Axis a b u y ∨ Unramified a b u y ∨ Ramified a b u y) :=
  FortyOneDescent.descent (minus_classes classes) (real_classes classes)
    unit_detection hg he hn

#print axioms unit_detection
#print axioms minus_classes
#print axioms real_classes
#print axioms descent

end
end Proofs.Beal.FortyOneInteger
