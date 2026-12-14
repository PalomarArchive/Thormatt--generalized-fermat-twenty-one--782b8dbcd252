module

public import Proofs.Beal.Variable755Field
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Euler factors of the degree-24 subfield at conductor 755

In the tower E/K/ℚ the upper step has degree 25, coprime to 24.
The inertia degree and ramification index of the full field give those
of the lower field on dividing each by its gcd with 25. This works at
both ramified primes as well as at unramified primes.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Euler
open NumberField Ideal
open Variable755Field (K E)
open scoped Classical Variable755Field
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

abbrev O := 𝓞 K
abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver O
scoped instance overFintype (p : ℕ) : Fintype (primesAbove p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

def degree (p : ℕ) : ℕ :=
  if p = 5 then 3 else if p = 151 then 1 else orderOf ((p : ZMod 755)^25)

def ramification (p : ℕ) : ℕ := if p = 5 then 4 else if p = 151 then 6 else 1

private def strip (n : ℕ) := n / Nat.gcd n 25

private theorem strip_mul {x y m : ℕ} (hx : x ∣ 24) (hy : y ∣ 25) (e : x*y=m) :
    x = strip m := by
  rw [←e,strip]
  have cop := Nat.Coprime.of_dvd_right hx (by decide : Nat.Coprime 25 24)
  have d : Nat.gcd (x*y) 25 = y :=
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
  rw [IsGalois.card_aut_eq_finrank,Variable755Field.degree] at hK
  rw [IsGalois.card_aut_eq_finrank,Variable755Field.degq] at hE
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
  by_cases h5 : p=5
  · subst p
    have ord : orderOf (5:ZMod 151) = 75 := by
      refine (orderOf_eq_iff (by decide : 0<75)).mpr ⟨by decide, ?_⟩
      intro n hn pos
      have test : ∀ k : Fin 75, 0 < k.val → (5:ZMod 151)^k.val ≠ 1 := by decide +kernel
      exact test ⟨n,hn⟩ pos
    rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 755 E (p:=5) (m:=151) (k:=0)
          (by decide) (by decide),
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 755 E (p:=5) (m:=151) (k:=0)
          (by decide) (by decide),Nat.cast_ofNat,ord]
    decide
  by_cases h151 : p=151
  · subst p
    rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 755 E (p:=151) (m:=5) (k:=0)
          (by decide) (by decide),
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 755 E (p:=151) (m:=5) (k:=0)
          (by decide) (by decide),show ((151:ℕ):ZMod 5)=1 by decide,orderOf_one]
    decide
  have cop : ¬p ∣ 755 := by
    intro e
    rcases hp.out.dvd_mul.mp (show p ∣ 5*151 from e) with he|he
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp he)
    · exact h151 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp he)
  rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p E (m:=755) cop,
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p E (m:=755) cop,
    degree,ramification,ite_eq_right h5,ite_eq_right h151,ite_eq_right h5,ite_eq_right h151,
    orderOf_pow' _ (by decide : (25:ℕ) ≠ 0)]
  exact ⟨rfl,by decide⟩

theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove p).ncard = 24 / (ramification p * degree p) := by
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank,Variable755Field.degree,(splitting p).1,(splitting p).2] at h
  exact Nat.eq_div_of_mul_eq_right (fun zero => by simp [zero] at h) ((mul_comm ..).trans h)

theorem ramified_counts : (primesAbove 5).ncard = 2 ∧ (primesAbove 151).ncard = 4 := by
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
end Proofs.Beal.Variable755Euler
