module

public import Proofs.Beal.VariableConductorMinkowski
import Mathlib.Tactic

/-! # Transport of sixth powers and equality of norms over one rational prime -/

@[expose] public section
namespace Proofs.Beal.VariableConductorOrbit
open NumberField Ideal VariableConductorMinkowski
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
variable {p : ℕ} {P Q : Ideal (𝓞 F)}

theorem lies (hp : p.Prime) (hP : P.IsMaximal) (hd : p ∣ P.absNorm) :
    P.LiesOver (span {(p:ℤ)}) := by
  obtain ⟨R,hR,e,hr⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp P hd
  have eq := hP.eq_of_le hR.ne_top (Ideal.le_of_dvd hr)
  exact ⟨by rw [eq,e]⟩

variable [IsGalois ℚ F]

theorem compare (hp : p.Prime) (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (hd : p ∣ P.absNorm) (he : Q.under ℤ = span {(p:ℤ)}) :
    Q.absNorm = P.absNorm ∧ (Good Q → Good P) := by
  let _ : P.LiesOver (span {(p:ℤ)}) := lies hp hP hd
  let _ : Q.LiesOver (span {(p:ℤ)}) := ⟨he.symm⟩
  have := (isPrime_of_prime (prime_span_singleton_iff.mpr
    (Nat.prime_iff_prime_int.mp hp))).isMaximal (by simp [hp.ne_zero])
  constructor
  · rw [←natAbs_pow_inertiaDeg (p:ℤ) P,←natAbs_pow_inertiaDeg (p:ℤ) Q,
      inertiaDeg_eq_of_isGaloisGroup (span {(p:ℤ)}) Q P (F ≃ₐ[ℚ] F)]
  obtain ⟨σ,rfl⟩ := exists_smul_eq_of_isGaloisGroup (span {(p:ℤ)}) Q P (F ≃ₐ[ℚ] F)
  intro good
  let f := MulSemiringAction.toRingHom (F ≃ₐ[ℚ] F) (𝓞 F) σ
  change Submodule.IsPrincipal ((Q.map f)^6)
  rw [←Ideal.map_pow]
  exact (show Submodule.IsPrincipal (Q^6) from good).map_ringHom f

theorem factor (hp : p.Prime) (hP : P.IsMaximal) (hd : p ∣ P.absNorm)
    {I : Ideal (𝓞 F)} (hi : p ∣ I.absNorm) :
    ∃ A B : Ideal (𝓞 F), I=A*B ∧ A.absNorm=P.absNorm ∧ (Good A → Good P) := by
  obtain ⟨Q,hQ,e,b,hb⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp I hi
  have hc := compare hp hP hQ hd e
  exact ⟨Q,b,hb,hc⟩

#print axioms lies
#print axioms compare
#print axioms factor
end
end Proofs.Beal.VariableConductorOrbit
