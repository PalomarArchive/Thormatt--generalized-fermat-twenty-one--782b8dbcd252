module

public import Proofs.Beal.Variable1379Field
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Euler factors of the degree-24 subfield at conductor 1379

In the tower E/K/ℚ the upper step has degree 49, coprime to 24.
The inertia degree and ramification index of the full field give those
of the lower field on dividing each by its gcd with 49. This works at
both ramified primes as well as at unramified primes.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Euler
open NumberField Ideal
open Variable1379Field (K E)
open scoped Classical Variable1379Field
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

abbrev O := 𝓞 K
abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver O
scoped instance overFintype (p : ℕ) : Fintype (primesAbove p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

def degree (p : ℕ) : ℕ :=
  if p = 7 then 2 else if p = 197 then 1 else orderOf ((p : ZMod 1379)^49)

def ramification (p : ℕ) : ℕ := if p = 7 then 6 else if p = 197 then 4 else 1

private def strip (n : ℕ) := n / Nat.gcd n 49

private theorem strip_mul {x y m : ℕ} (hx : x ∣ 24) (hy : y ∣ 49) (e : x*y=m) :
    x = strip m := by
  rw [←e,strip]
  have cop := Nat.Coprime.of_dvd_right hx (by decide : Nat.Coprime 49 24)
  have d : Nat.gcd (x*y) 49 = y :=
    Nat.dvd_antisymm ((Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _) cop).dvd_of_dvd_mul_left
      (Nat.gcd_dvd_left _ _)) (Nat.dvd_gcd (dvd_mul_left _ _) hy)
  rw [d,Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos hy (by decide))]

private theorem tower (p : ℕ) [Fact p.Prime] :
    (span {(p:ℤ)}).inertiaDegIn O = strip ((span {(p:ℤ)}).inertiaDegIn (𝓞 E)) ∧
    (span {(p:ℤ)}).ramificationIdxIn O = strip ((span {(p:ℤ)}).ramificationIdxIn (𝓞 E)) := by
  obtain ⟨P,_,_⟩ := exists_maximal_ideal_liesOver_of_isIntegral (span {(p:ℤ)}) (S:=O)
  have hK := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(K/ℚ)
  have hE := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 E) Gal(E/K)
  rw [IsGalois.card_aut_eq_finrank,Variable1379Field.degree] at hK
  rw [IsGalois.card_aut_eq_finrank,Variable1379Field.degq] at hE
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
    have ord : orderOf (7:ZMod 197) = 98 := by
      refine (orderOf_eq_iff (by decide : 0<98)).mpr ⟨by decide, ?_⟩
      intro n hn pos
      have test : ∀ k : Fin 98, 0 < k.val → (7:ZMod 197)^k.val ≠ 1 := by decide +kernel
      exact test ⟨n,hn⟩ pos
    rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 1379 E (p:=7) (m:=197) (k:=0)
          (by decide) (by decide),
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 1379 E (p:=7) (m:=197) (k:=0)
          (by decide) (by decide),Nat.cast_ofNat,ord]
    decide
  by_cases h197 : p=197
  · subst p
    rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 1379 E (p:=197) (m:=7) (k:=0)
          (by decide) (by decide),
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 1379 E (p:=197) (m:=7) (k:=0)
          (by decide) (by decide),show ((197:ℕ):ZMod 7)=1 by decide,orderOf_one]
    decide
  have cop : ¬p ∣ 1379 := by
    intro e
    rcases hp.out.dvd_mul.mp (show p ∣ 7*197 from e) with he|he
    · exact h7 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp he)
    · exact h197 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp he)
  rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p E (m:=1379) cop,
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p E (m:=1379) cop,
    degree,ramification,ite_eq_right h7,ite_eq_right h197,ite_eq_right h7,ite_eq_right h197,
    orderOf_pow' _ (by decide : (49:ℕ) ≠ 0)]
  exact ⟨rfl,by decide⟩

theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove p).ncard = 24 / (ramification p * degree p) := by
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank,Variable1379Field.degree,(splitting p).1,(splitting p).2] at h
  exact Nat.eq_div_of_mul_eq_right (fun zero => by simp [zero] at h) ((mul_comm ..).trans h)

theorem ramified_counts : (primesAbove 7).ncard = 2 ∧ (primesAbove 197).ncard = 6 := by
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
end Proofs.Beal.Variable1379Euler
