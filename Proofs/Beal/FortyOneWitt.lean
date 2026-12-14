module

public import Proofs.Beal.FortyOneDigit
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller

/-! # The unramified ring of length two for the signature (41, 41, 7)

The primitive residue root is lifted by its Teichmüller representative.
The quotient by 49 has the reduction and annihilator required by the
signed character calculation.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneWitt

noncomputable section
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 41) := ⟨by decide⟩

abbrev K := GaloisField 7 40
abbrev W := WittVector 7 K
abbrev modulus : Ideal W := Ideal.span {(49 : W)}
abbrev R := W ⧸ modulus
abbrev reduce : W →+* R := Ideal.Quotient.mk modulus
abbrev residue : W →+* K := WittVector.constantCoeff

theorem residue_zero (x : W) : residue x = 0 ↔ (7 : W) ∣ x := by
  rw [← Ideal.mem_span_singleton]
  exact (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).symm

def π : R →+* K := Ideal.Quotient.lift modulus residue (by
  intro x hx
  exact (residue_zero x).mpr ((show (7:W) ∣ 49 from ⟨7, by norm_num⟩).trans
    (Ideal.mem_span_singleton.mp hx)))

@[simp] theorem π_reduce (x : W) : π (reduce x) = residue x := rfl

theorem π_surjective : Function.Surjective π := by
  intro x
  exact ⟨reduce (WittVector.teichmuller 7 x), rfl⟩

theorem π_zero (x : R) : π x = 0 ↔ (7 : R) ∣ x := by
  constructor
  · obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro h
    have hd := (residue_zero y).mp h
    simpa only [map_ofNat] using map_dvd reduce hd
  · rintro ⟨y,rfl⟩
    rw [map_mul, map_ofNat, show (7:K) = 0 from CharP.cast_eq_zero K 7, zero_mul]

private theorem cancel_seven {x : W} (h : (49:W) ∣ 7*x) : (7:W) ∣ x := by
  have nz : (7:W) ≠ 0 := (WittVector.irreducible 7).ne_zero
  rw [show (49:W) = 7*7 by norm_num] at h
  exact (mul_dvd_mul_iff_left nz).mp h

theorem annihilator (x : R) (h : 7*x = 0) : π x = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply (residue_zero y).mpr
  apply cancel_seven
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_ofNat]
  exact h

instance : CharP R 49 := by
  have h49 : ((49:ℕ):R) = 0 := by
    rw [← map_natCast reduce]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have h7 : ¬ ringChar R ∣ 7 := by
    intro h
    have he : (7:R) = 0 := (ringChar.spec R 7).mpr h
    have he' := annihilator 1 (by rw [he, zero_mul])
    exact one_ne_zero ((map_one π).symm.trans he')
  have hchar : ringChar R = 49 := by
    obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7) (m:=2)).mp
      (ringChar.dvd h49)
    rw [h] at h7 ⊢
    interval_cases i <;> first | decide | exact (h7 (by decide)).elim
  rw [← hchar]
  infer_instance

theorem reduction : FortyOneDigit.Reduction π where
  ker y h := (π_zero _).mp (by rw [map_sub, map_one, h, sub_self])
  annihilator := annihilator

theorem isUnit_iff (r : R) : IsUnit r ↔ π r ≠ 0 := by
  refine ⟨fun h => (h.map π).ne_zero, ?_⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective r
  intro h
  exact (WittVector.isUnit_of_coeff_zero_ne_zero x h).map reduce

theorem has_residue_root : ∃ x : K, IsPrimitiveRoot x 41 := by
  have divides : 41 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, GaloisField.card 7 40 (by decide)]
    decide +kernel
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=Kˣ) 41 divides
  exact ⟨u, IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩

def w : R := reduce (WittVector.teichmuller 7 has_residue_root.choose)

theorem residue_primitive : IsPrimitiveRoot (π w) 41 := has_residue_root.choose_spec

theorem primitive : IsPrimitiveRoot w 41 := by
  refine ⟨?_, ?_⟩
  · unfold w
    rw [← map_pow, ← map_pow, has_residue_root.choose_spec.pow_eq_one, map_one, map_one]
  · intro n hn
    exact residue_primitive.dvd_of_pow_eq_one n (by rw [← map_pow, hn, map_one])

#print axioms reduction
#print axioms π_surjective
#print axioms isUnit_iff
#print axioms residue_primitive
#print axioms primitive

end
end Proofs.Beal.FortyOneWitt
