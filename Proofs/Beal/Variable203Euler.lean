module

public import Proofs.Beal.Variable203Field
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Euler factors of the degree-24 subfield at conductor 203

In the tower E/K/ℚ the upper step has degree 7, coprime to 24.
The inertia degree and ramification index of the full field give those
of the lower field on dividing each by its gcd with 7. This works at
both ramified primes as well as at unramified primes.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Euler
open NumberField Ideal
open Variable203Field (K E)
open scoped Classical Variable203Field
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

abbrev O := 𝓞 K
abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver O
scoped instance overFintype (p : ℕ) : Fintype (primesAbove p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

def degree (p : ℕ) : ℕ :=
  if p = 7 then 1 else if p = 29 then 1 else orderOf ((p : ZMod 203)^7)

def ramification (p : ℕ) : ℕ := if p = 7 then 6 else if p = 29 then 4 else 1

private def strip (n : ℕ) := n / Nat.gcd n 7

private theorem strip_mul {x y m : ℕ} (hx : x ∣ 24) (hy : y ∣ 7) (e : x*y=m) :
    x = strip m := by
  rw [←e,strip]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hy with rfl|rfl
  · have h := Nat.Coprime.of_dvd_left hx (by decide : Nat.Coprime 24 7)
    rw [mul_one,h.gcd_eq_one,Nat.div_one]
  · rw [Nat.gcd_eq_right (dvd_mul_left _ _),Nat.mul_div_cancel _ (by decide)]

private theorem tower (p : ℕ) [Fact p.Prime] :
    (span {(p:ℤ)}).inertiaDegIn O = strip ((span {(p:ℤ)}).inertiaDegIn (𝓞 E)) ∧
    (span {(p:ℤ)}).ramificationIdxIn O = strip ((span {(p:ℤ)}).ramificationIdxIn (𝓞 E)) := by
  obtain ⟨P,_,_⟩ := exists_maximal_ideal_liesOver_of_isIntegral (span {(p:ℤ)}) (S:=O)
  have hK := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(K/ℚ)
  have hE := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 E) Gal(E/K)
  rw [IsGalois.card_aut_eq_finrank,Variable203Field.degree] at hK
  rw [IsGalois.card_aut_eq_finrank,Variable203Field.degq] at hE
  constructor
  · exact strip_mul (by rw [←hK]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      (by rw [←hE]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      (inertiaDegIn_mul_inertiaDegIn _ P Gal(K/ℚ) (𝓞 E) Gal(E/ℚ) Gal(E/K))
  · exact strip_mul (by rw [←hK]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (by rw [←hE]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (ramificationIdxIn_mul_ramificationIdxIn P Gal(K/ℚ) (𝓞 E) Gal(E/ℚ) Gal(E/K))

theorem splitting (p : ℕ) [hp : Fact p.Prime] :
    (span {(p:ℤ)}).inertiaDegIn O = degree p ∧
    (span {(p:ℤ)}).ramificationIdxIn O = ramification p := by
  rw [(tower p).1,(tower p).2]
  by_cases h7 : p=7
  · subst p
    have ord : orderOf (7:ZMod 29) = 7 := orderOf_eq_prime (by decide) (by decide)
    rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 203 E (p:=7) (m:=29) (k:=0)
          (by decide) (by decide),
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 203 E (p:=7) (m:=29) (k:=0)
          (by decide) (by decide),Nat.cast_ofNat,ord]
    decide
  by_cases h29 : p=29
  · subst p
    rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 203 E (p:=29) (m:=7) (k:=0)
          (by decide) (by decide),
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 203 E (p:=29) (m:=7) (k:=0)
          (by decide) (by decide),show ((29:ℕ):ZMod 7)=1 by decide,orderOf_one]
    decide
  have cop : ¬p ∣ 203 := by
    intro e
    rcases hp.out.dvd_mul.mp (show p ∣ 7*29 from e) with he|he
    · exact h7 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp he)
    · exact h29 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp he)
  rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p E (m:=203) cop,
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p E (m:=203) cop,
    degree,ramification,ite_eq_right h7,ite_eq_right h29,ite_eq_right h7,ite_eq_right h29,
    orderOf_pow' _ (by decide : (7:ℕ) ≠ 0)]
  exact ⟨rfl,by decide⟩

theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove p).ncard = 24 / (ramification p * degree p) := by
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank,Variable203Field.degree,(splitting p).1,(splitting p).2] at h
  exact Nat.eq_div_of_mul_eq_right (fun zero => by simp [zero] at h) ((mul_comm ..).trans h)

theorem ramified_counts : (primesAbove 7).ncard = 4 ∧ (primesAbove 29).ncard = 6 := by
  rw [prime_count,prime_count]
  decide

theorem prime_norm (p : ℕ) [Fact p.Prime] (P : primesAbove p) :
    Ideal.absNorm P.1 = p ^ degree p := by
  have := P.2.1
  have := P.2.2
  rw [←Ideal.pow_inertiaDeg p P.1,
    ←Ideal.inertiaDegIn_eq_inertiaDeg (span {(p:ℤ)}) P.1 Gal(K/ℚ),(splitting p).1]

theorem degree_pos {p : ℕ} [Fact p.Prime] : 0 < degree p := by
  rw [←(splitting p).1,Nat.pos_iff_ne_zero]
  exact Ideal.inertiaDegIn_ne_zero Gal(K/ℚ)

#print axioms splitting
#print axioms prime_count
#print axioms ramified_counts
#print axioms prime_norm
#print axioms degree_pos

end
end Proofs.Beal.Variable203Euler
