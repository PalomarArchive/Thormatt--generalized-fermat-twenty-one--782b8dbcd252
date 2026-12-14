module

public import Proofs.Beal.VariableSplitInertiaSeven
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # Descending a virtual class from an unramified extension of conductor 203

Away from 7, orders divisible by 29 descend because all ramification
indices are one. The quotient by the image under the involution has
order zero at every prime over 7. Raising to 15 realizes division by
two in the exponent of the power class.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitVirtualBase
open IsDedekindDomain NumberField VariableR203OrbitUnits VariableSplitInertiaSeven
open VariableExclusion (powerClass Admissible)
open VariableLocalization (powerMap)
noncomputable section
set_option maxHeartbeats 1000000

/-- Orders divisible by 29 outside the primes over 7. -/
def Away {F : Type*} [Field F] [NumberField F] (x : Fˣ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (7:𝓞 F) ∉ v.asIdeal →
    (29:ℤ) ∣ WithZero.log (v.valuation F (x:F))

theorem Away.of_powerClass {F : Type*} [Field F] [NumberField F] {x w : Fˣ}
    (hw : Away w) (h : powerClass 29 x = powerClass 29 w) : Away x := by
  rw [←div_eq_one,← _root_.map_div (powerClass 29) x w,VariableDetection.trivial_iff] at h
  obtain ⟨z,hz⟩ := h
  intro v hv
  have hd : (29:ℤ) ∣ WithZero.log (v.valuation F ((x/w:Fˣ):F)) := by
    rw [hz,map_pow,WithZero.log_pow,nsmul_eq_mul]
    exact dvd_mul_right _ _
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((v.valuation F).ne_zero_iff.mpr x.ne_zero)
    ((v.valuation F).ne_zero_iff.mpr w.ne_zero)] at hd
  simpa only [sub_add_cancel] using dvd_add hd (hw v hv)

theorem descend {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (unram : ∀ P : Ideal (𝓞 L), P.IsPrime → P.ramificationIdx (𝓞 K) = 1)
    {y : Kˣ} {w : Lˣ} (hw : Away w)
    (res : powerMap 29 (algebraMap K L) (powerClass 29 y) = powerClass 29 w) : Away y := by
  have up : Away (Units.map (algebraMap K L).toMonoidHom y) := hw.of_powerClass res
  intro v hv
  let : v.asIdeal.IsPrime := v.isPrime
  obtain ⟨⟨P,hP,hOver⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  let u : HeightOneSpectrum (𝓞 L) := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let : u.asIdeal.LiesOver v.asIdeal := hOver
  have hu : (7:𝓞 L) ∉ u.asIdeal := by
    rw [Ideal.mem_of_liesOver u.asIdeal v.asIdeal,map_ofNat] at hv
    exact hv
  have eq := v.valuation_liesOver L u (y:K)
  rw [unram u.asIdeal u.isPrime,pow_one] at eq
  rw [eq]
  exact up u hu

theorem relative {j : E ≃+* E} (hj : j generator = generator^146)
    {y : Eˣ} (hy : Away y) (n : ℕ) :
    Admissible 29 j ((y / Units.map j.toMonoidHom y)^n) := by
  have coe : (((y / Units.map j.toMonoidHom y)^n : Eˣ):E) = ((y:E)/j (y:E))^n := by
    rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
    rfl
  constructor
  · rw [coe,map_pow,map_div₀,involutive hj,←inv_pow,inv_div]
  · intro v
    have ny : j (y:E) ≠ 0 := (map_ne_zero_iff j j.injective).mpr y.ne_zero
    rw [coe,map_pow,WithZero.log_pow,nsmul_eq_mul]
    apply dvd_mul_of_dvd_right
    rw [map_div₀,WithZero.log_div ((v.valuation E).ne_zero_iff.mpr y.ne_zero)
      ((v.valuation E).ne_zero_iff.mpr ny)]
    by_cases hv : (7:O) ∈ v.asIdeal
    · rw [valuation hj v hv,sub_self]
      exact dvd_zero _
    obtain ⟨u,h7,eq⟩ := transport j v
    rw [eq]
    exact dvd_sub (hy v hv) (hy u (mt h7.mp hv))

theorem admissible {j : E ≃+* E} (hj : j generator = generator^146)
    {L : Type*} [Field L] [NumberField L] [Algebra E L]
    (unram : ∀ P : Ideal (𝓞 L), P.IsPrime → P.ramificationIdx O = 1)
    {y : Eˣ} {w : Lˣ} (hw : Away w)
    (res : powerMap 29 (algebraMap E L) (powerClass 29 y) = powerClass 29 w) :
    Admissible 29 j ((y / Units.map j.toMonoidHom y)^15) :=
  relative hj (descend unram hw res) 15

#print axioms Away.of_powerClass
#print axioms descend
#print axioms relative
#print axioms admissible
end
end Proofs.Beal.VariableSplitVirtualBase
