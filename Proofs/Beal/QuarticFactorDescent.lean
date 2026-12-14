module

public import Proofs.Beal.RelativeClassNorm
public import Proofs.Beal.VariableRealFactor
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-! # A norm test for the particular factor of a generalized Fermat solution -/

@[expose] public section
namespace Proofs.Beal.QuarticFactorDescent

open NumberField VariableRealFactor
open scoped nonZeroDivisors
noncomputable section

private theorem ideal_eq_of_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} {k : ℕ} (hk : k ≠ 0) (h : I ^ k = J ^ k) : I = J := by
  have divis : ∀ (A B : Ideal R), A ^ k = B ^ k → A ∣ B := fun A B eq =>
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hk).mp (dvd_of_eq eq)
  exact le_antisymm (Ideal.dvd_iff_le.mp (divis J I h.symm)) (Ideal.dvd_iff_le.mp (divis I J h))

/-- A field-valued fifth root times an integral unit suffices to principalize the ideal root. -/
theorem principal_of_word {M : Type*} [Field M] [NumberField M] (J : Ideal (𝓞 M))
    {v : 𝓞 M} (hJ : J ^ 5 = Ideal.span {v}) (u : (𝓞 M)ˣ) (y : M)
    (word : (v : M) = ((u : 𝓞 M) : M) * y ^ 5) : J.IsPrincipal := by
  have clear : y ^ 5 = (((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) * v : 𝓞 M) := by
    change y ^ 5 = (((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) : M) * (v : M)
    rw [word, ← mul_assoc, ← map_mul (algebraMap (𝓞 M) M)]
    simp
  let w : 𝓞 M := ⟨y, IsIntegral.of_pow (by decide : 0 < 5) (clear ▸ ( _ : 𝓞 M).isIntegral_coe)⟩
  have ev : v = (u : 𝓞 M) * w ^ 5 := by
    apply Subtype.ext
    exact word
  refine ⟨w, ideal_eq_of_pow (k := 5) (by decide) ?_⟩
  rw [hJ, Ideal.span_singleton_pow, ev, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.top_mul]

variable {K M : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field M] [NumberField M] [Algebra M (F K)]

/-- The relative element norm from the maximal real field to the smaller field. -/
abbrev N (M : Type*) [Field M] [NumberField M] [Algebra M (F K)] :=
  Algebra.intNorm (𝓞 M) (O K)

theorem conductor_scale {p n : ℕ} [Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
    (degree : Module.finrank M (F K) = n) (size : p - 1 = 8 * n) (hn : n ≠ 0) :
    Associated ((N (K := K) M (delta hz)) ^ 4) (p : 𝓞 M) := by
  have hp : N (K := K) M (p : O K) = (p : 𝓞 M) ^ n := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [Algebra.algebraMap_intNorm (L := F K), map_natCast, Algebra.norm_natCast, map_pow,
      map_natCast, degree]
  have h := (ramification_scale hz).map (N (K := K) M)
  rw [map_pow, map_pow, hp, size] at h
  have lifted : Associated (((N (K := K) M (delta hz)) ^ 4) ^ (2*n))
      ((p : 𝓞 M) ^ (2*n)) := by
    simpa only [← pow_mul, show 4*(2*n)=8*n by omega, Nat.mul_comm n 2] using h
  have same := Ideal.span_singleton_eq_span_singleton.mpr lifted
  apply Ideal.span_singleton_eq_span_singleton.mp
  apply ideal_eq_of_pow (k := 2*n) (Nat.mul_ne_zero (by decide) hn)
  simpa only [Ideal.span_singleton_pow] using same

omit [NumberField M] in
private theorem adjust_word {p n s e : ℕ} (hd : 8*n=5*s+1) {D v : 𝓞 M}
    (scale : Associated (D^4) (p : 𝓞 M)) (u : (𝓞 M)ˣ) (x : M)
    (eqn : (v : M) = (p : M)^(2*e*n) * ((u : 𝓞 M) : M) * x^5) :
    ∃ (unit : (𝓞 M)ˣ) (y : M), (v : M) = (D : M)^e * (((unit : 𝓞 M) : M)*y^5) := by
  obtain ⟨a, ha⟩ := scale
  have hp : (p : M) = (D : M)^4 * ((a : 𝓞 M) : M) := by exact_mod_cast ha.symm
  have ex : 4*(2*e*n)=e+(s*e)*5 := by
    calc
      4*(2*e*n) = (8*n)*e := by ring
      _ = _ := by rw [hd]; ring
  refine ⟨a^(2*e*n)*u, (D : M)^(s*e)*x, ?_⟩
  rw [eqn, hp, mul_pow, ← pow_mul, ex, pow_add]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow]
  rw [← pow_mul]
  ring

/-- The exceptional-prime descent only needs a fifth-power word, up to a unit,
for the norm of this particular normalized quadratic factor. -/
theorem representation_of_quartic_norm {p n s : ℕ} [Fact p.Prime]
    {z : K} (hz : IsPrimitiveRoot z p) (hpo : Odd p)
    (degree : Module.finrank M (F K) = n) (size : p-1 = 8*n)
    (hd : 8*n = 5*s+1) (cop : Nat.Coprime 5 n)
    (lower : classNumber M = 5) (upper : ¬ 25 ∣ classNumber (F K))
    {a b c : ℤ} {e : ℕ} (hab : IsCoprime a b) (he : a^p+b^p = c^5)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b)
    (word : ∃ (u : (𝓞 M)ˣ) (x : M),
      (N M (quadratic hz a b) : M) = (p : M)^(2*e*n) * ((u : 𝓞 M) : M) * x^5) :
    ∃ (ε : (O K)ˣ) (w : O K), quadratic hz a b = delta hz ^ e * ((ε : O K)*w^5) := by
  obtain ⟨u,x,hw⟩ := word
  obtain ⟨unit,y,hword⟩ := adjust_word hd (conductor_scale hz degree size (by omega)) u x hw
  obtain ⟨G,I,hG,hI⟩ := power_ideal hz hpo hab he cases ram
  let v := Algebra.intNorm (O K) (𝓞 K) G
  let J := Ideal.relNorm (O K) I
  have factor : quadratic hz a b = delta hz ^ e * v := by
    rw [quadratic_norm, hG, map_mul, map_pow]
    rfl
  have root : J ^ 5 = Ideal.span {v} := by
    simpa only [map_pow, Ideal.relNorm_singleton] using congrArg (Ideal.relNorm (O K)) hI
  have d0 : (N M (delta hz) : M) ≠ 0 := by
    exact_mod_cast Algebra.intNorm_ne_zero.mpr (delta_ne_zero hz)
  have value : (N M v : M) = ((unit : 𝓞 M) : M) * y^5 := by
    rw [factor, map_mul, map_pow] at hword
    exact mul_left_cancel₀ (pow_ne_zero e d0) hword
  have normPrincipal : (Ideal.relNorm (𝓞 M) J).IsPrincipal := by
    apply principal_of_word _ _ unit y value
    simpa only [map_pow, Ideal.relNorm_singleton] using congrArg (Ideal.relNorm (𝓞 M)) root
  have principal : J.IsPrincipal := by
    by_cases h : J = 0
    · exact ⟨0, by simp [h]⟩
    · exact RelativeClassNorm.isPrincipal_of_norm M (F K) (by decide : Nat.Prime 5)
        lower upper (degree ▸ cop) ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩
        (root ▸ ⟨v,rfl⟩) normPrincipal
  obtain ⟨w,hw⟩ := principal
  rw [hw, Ideal.span_singleton_pow] at root
  obtain ⟨ε,hε⟩ := Ideal.span_singleton_eq_span_singleton.mp root
  exact ⟨ε,w,by rw [factor, ← hε, mul_comm (w^5)]⟩

/-- Direct form for conductors 857 and 977. The tested word is the field norm
of the normalized factor, including its ramified denominator. -/
theorem exceptional_representation {p : ℕ} [hp : Fact p.Prime] {z : K}
    (hz : IsPrimitiveRoot z p)
    (signature : (p = 857 ∧ Module.finrank M (F K) = 107) ∨
      (p = 977 ∧ Module.finrank M (F K) = 122))
    (lower : classNumber M = 5) (upper : ¬ 25 ∣ classNumber (F K))
    {a b c : ℤ} {e : ℕ} (hab : IsCoprime a b) (he : a^p+b^p = c^5)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b)
    (word : ∃ (u : (𝓞 M)ˣ) (x : M),
      Algebra.norm M ((quadratic hz a b : F K) / (p : F K)^(2*e)) = ((u : 𝓞 M) : M)*x^5) :
    ∃ (ε : (O K)ˣ) (w : O K), quadratic hz a b = delta hz ^ e * ((ε : O K)*w^5) := by
  let n := Module.finrank M (F K)
  obtain ⟨u,x,hx⟩ := word
  have nz : (p : F K) ^ (2*e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have restore := congrArg (Algebra.norm M) (div_mul_cancel₀ (quadratic hz a b : F K) nz)
  rw [map_mul, hx, map_pow, Algebra.norm_natCast, ← pow_mul] at restore
  have num : (N M (quadratic hz a b) : M) = (p:M)^(2*e*n) * ((u : 𝓞 M) : M)*x^5 := by
    rw [show (N M (quadratic hz a b) : M) =
        Algebra.norm M (quadratic hz a b : F K) from Algebra.algebraMap_intNorm _]
    dsimp [n]
    rw [Nat.mul_comm (2*e), ← restore]
    ring
  have facts : Odd p ∧ p-1 = 8*n ∧ (∃ s, 8*n = 5*s+1) ∧ Nat.Coprime 5 n := by
    rcases signature with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · dsimp [n]; rw [h]; exact ⟨by decide, by decide, ⟨171, rfl⟩, by decide⟩
    · dsimp [n]; rw [h]; exact ⟨by decide, by decide, ⟨195, rfl⟩, by decide⟩
  obtain ⟨hpo,size,⟨s,hs⟩,cop⟩ := facts
  exact representation_of_quartic_norm hz hpo rfl size hs cop lower upper hab he cases ram ⟨u,x,num⟩

end
end Proofs.Beal.QuarticFactorDescent
