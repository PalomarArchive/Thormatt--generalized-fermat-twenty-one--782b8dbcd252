module

public import Proofs.Beal.VariableR203Invisible
public import Proofs.Beal.VariableR203Ramification
import Mathlib.Tactic

/-! # A single congruence from all unramified local power tests

The Frobenius on every characteristic-29 quotient of the ring of
integers at conductor 203 is idempotent. A 29th root in an extension
with unchanged value group therefore forces the original element to
agree with its own 29th power modulo 29. No choice of compatible
residue field generators or approximation of local roots is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Reduction
open NumberField IsDedekindDomain VariableR203OrbitUnits VariableR203Invisible
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
set_option maxHeartbeats 1200000

theorem frobenius_fixed {R : Type*} [CommRing R] [CharP R 29] (φ : O →+* R) (w : O) :
    (φ w ^ 29)^29 = φ w ^ 29 := by
  have eq : ((frobenius R 29).comp ((frobenius R 29).comp φ)).toIntAlgHom =
      ((frobenius R 29).comp φ).toIntAlgHom := by
    apply generator_primitive.integralPowerBasis.algHom_ext
    rw [generator_primitive.integralPowerBasis_gen]
    change (φ gen ^ 29)^29 = φ gen ^ 29
    rw [←pow_mul]
    exact pow_eq_pow_of_modEq (by decide : 29*29 ≡ 29 [MOD 203])
      (show φ gen ^ 203 = 1 by rw [←map_pow,primitive.pow_eq_one,map_one])
  exact DFunLike.congr_fun eq w

theorem jump {R : Type*} [CommRing R] (φ : O →+* R) (w : O) {y : R}
    (hy : φ w = y^29) :
    (29:R) ∣ (y-φ w)^841 ∧ (29:R) ∣ (y-φ w)^29 - (φ w - φ w^29) := by
  let I : Ideal R := Ideal.span {(29:R)}
  rw [←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,
    ←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem]
  let f := Ideal.Quotient.mk I
  change f _ = 0 ∧ f _ = 0
  rcases subsingleton_or_nontrivial (R ⧸ I) with h|h
  · exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  have zero : (29 : R ⧸ I) = 0 := by
    rw [←map_ofNat f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let : CharP (R ⧸ I) 29 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 29)).mpr (by exact_mod_cast zero)
  have id : f (y-φ w)^29 = f (φ w - φ w^29) := by
    rw [map_sub,sub_pow_char,←map_pow f y,←hy,map_sub,map_pow]
  constructor
  · rw [map_pow,show 841=29*29 by decide,pow_mul,id,map_sub,map_pow,sub_pow_char]
    exact sub_eq_zero.mpr (frobenius_fixed (f.comp φ) w).symm
  · rw [map_sub,map_pow,id,sub_self]

abbrev Γ := WithZero (Multiplicative ℤ)

theorem discrete {g : Γ} (h : g^841 ≤ WithZero.exp (-28:ℤ)) :
    g^29 ≤ WithZero.exp (-28:ℤ) := by
  by_cases hz : g = 0
  · rw [hz,zero_pow (by decide : 29 ≠ 0)]
    exact zero_le
  rw [←WithZero.exp_log hz,←WithZero.exp_nsmul,WithZero.exp_le_exp,nsmul_eq_mul] at h ⊢
  omega

variable {K : Type*} [Field K]

private theorem bound (ν : Valuation K Γ) {x : ν.valuationSubring}
    (h : (29:ν.valuationSubring) ∣ x) : ν (x:K) ≤ ν (29:K) := by
  obtain ⟨z,rfl⟩ := h
  change ν ((29:K) * (z:K)) ≤ _
  rw [map_mul]
  exact mul_le_of_le_one_right zero_le z.property

theorem local_bound (ν : Valuation K Γ) (f : E →+* K)
    (vals : ∀ w : O, ν (f (w:E)) ≤ 1) (e : ν 29 = WithZero.exp (-28:ℤ))
    (w : O) {y : K} (hy : f (w:E) = y^29) :
    ν (f ((w-w^29:O):E)) ≤ ν 29 := by
  let φ : O →+* ν.valuationSubring :=
    (f.comp (algebraMap O E)).codRestrict ν.valuationSubring vals
  have hv : ν y ≤ 1 := by
    rw [←pow_le_one_iff_of_nonneg zero_le (by decide : 29 ≠ 0),←map_pow,←hy]
    exact vals w
  let t : ν.valuationSubring := ⟨y,hv⟩
  obtain ⟨deep,err⟩ := jump φ w (y:=t) (Subtype.ext hy)
  have first := bound ν deep
  change ν (((t-φ w:ν.valuationSubring):K)^841) ≤ _ at first
  rw [map_pow,e] at first
  have h : ν (((t-φ w)^29:ν.valuationSubring):K) ≤ ν 29 := by
    change ν (((t-φ w:ν.valuationSubring):K)^29) ≤ _
    rw [map_pow,e]
    exact discrete first
  have r := ν.map_sub_le h (bound ν err)
  let z : K := ↑((t-φ w)^29:ν.valuationSubring)
  change ν (z-(z-((φ w-φ w^29:ν.valuationSubring):K))) ≤ _ at r
  rw [sub_sub_cancel] at r
  change ν ((φ (w-w^29):ν.valuationSubring):K) ≤ _
  rw [map_sub,map_pow]
  exact r

/-- Killing a class in some extension preserving the normalized valuation. -/
def LocallyTrivial (c : PowerClasses 29 E) : Prop :=
  ∀ v : HeightOneSpectrum O, (29:O) ∈ v.asIdeal →
    ∃ (L : Type) (_ : Field L) (f : E →+* L) (ν : Valuation L Γ),
      (∀ x, ν (f x) = v.valuation E x) ∧ powerMap 29 f c = 1

theorem divides (w : O) (small : ∀ v : HeightOneSpectrum O, (29:O) ∈ v.asIdeal →
    v.intValuation w ≤ v.intValuation 29) : (29:O) ∣ w := by
  have nz : (29:E) ≠ 0 := by norm_num
  have h : (w:E) / 29 ∈ (algebraMap O E).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    rw [map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le (v.valuation E |>.ne_zero_iff |>.mpr nz).symm)]
    change v.valuation E (algebraMap O E w) ≤ _
    rw [←map_ofNat (algebraMap O E) 29,v.valuation_of_algebraMap,v.valuation_of_algebraMap]
    by_cases hv : (29:O) ∈ v.asIdeal
    · exact small v hv
    · rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hv]
      exact v.intValuation_le_one _
  obtain ⟨t,ht⟩ := h
  refine ⟨t,RingOfIntegers.ext ?_⟩
  change (w:E) = algebraMap O E (29*t)
  rw [map_mul,map_ofNat,ht,mul_div_cancel₀ _ nz]

theorem invisible {c : PowerClasses 29 E} (h : LocallyTrivial c) : Invisible c := by
  intro k w a ha rep
  refine ⟨w,divides _ ?_⟩
  intro v hv
  obtain ⟨L,field,f,ν,eq,kill⟩ := h v hv
  have root : powerClass 29 (Units.map f.toMonoidHom a) = 1 := by
    change powerMap 29 f (powerClass 29 a) = _
    rw [rep,map_pow,kill,one_pow]
  obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff 29 _).mp root
  change f (a:E) = _ at hy
  rw [ha] at hy
  have ram : ν 29 = WithZero.exp (-28:ℤ) := by
    rw [←map_ofNat f 29,eq,←map_ofNat (algebraMap O E) 29,v.valuation_of_algebraMap]
    exact VariableR203Ramification.value v hv
  have hb := local_bound ν f (fun b => by rw [eq]; exact v.valuation_le_one (K:=E) b) ram w hy
  rw [eq,←map_ofNat f 29,eq,←map_ofNat (algebraMap O E) 29] at hb
  exact (v.valuation_of_algebraMap (K:=E) _).symm.trans_le
    (hb.trans_eq (v.valuation_of_algebraMap (K:=E) _))

#print axioms divides
#print axioms invisible
#print axioms frobenius_fixed
#print axioms jump
#print axioms local_bound
end
end Proofs.Beal.VariableR203Reduction
