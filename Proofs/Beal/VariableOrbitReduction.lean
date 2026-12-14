module

public import Proofs.Beal.VariableOrbitInvisible
public import Proofs.Beal.VariableOrbitRamification
import Mathlib.Tactic

/-! # One global power congruence from all exponent places

At level N=pq with p dividing q−1 the Frobenius is idempotent on
the reduction of the integers. A qth root in a valued extension with
unchanged value group then gives a congruence modulo q itself.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReduction
open NumberField IsDedekindDomain VariableOrbitUnits VariableOrbitInvisible
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

variable {N p q : ℕ} [NeZero N] [hq : Fact q.Prime]

section Jump
variable (hN : N=p*q) (split : p ∣ q-1)
include hN split

theorem frobenius_fixed {R : Type*} [CommRing R] [CharP R q] (φ : O N →+* R) (w : O N) :
    (φ w ^ q)^q = φ w ^ q := by
  have e : q ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hq.out.one_le).mpr split).symm
  have ee : q*q ≡ q [MOD N] := by rw [hN]; simpa using e.mul_right' q
  have eq : ((frobenius R q).comp ((frobenius R q).comp φ)).toIntAlgHom =
      ((frobenius R q).comp φ).toIntAlgHom := by
    apply (generator_primitive N).integralPowerBasis.algHom_ext
    rw [(generator_primitive N).integralPowerBasis_gen]
    change (φ (gen N) ^ q)^q = φ (gen N) ^ q
    rw [←pow_mul]
    exact pow_eq_pow_of_modEq ee
      (show φ (gen N) ^ N = 1 by rw [←map_pow,(primitive N).pow_eq_one,map_one])
  exact DFunLike.congr_fun eq w

theorem jump {R : Type*} [CommRing R] (φ : O N →+* R) (w : O N) {y : R}
    (hy : φ w = y^q) :
    (q:R) ∣ (y-φ w)^(q*q) ∧ (q:R) ∣ (y-φ w)^q - (φ w - φ w^q) := by
  let I : Ideal R := Ideal.span {(q:R)}
  rw [←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,
    ←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem]
  let f := Ideal.Quotient.mk I
  change f _ = 0 ∧ f _ = 0
  rcases subsingleton_or_nontrivial (R ⧸ I) with h|h
  · exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  have zero : (q : R ⧸ I) = 0 := by
    rw [←map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let : CharP (R ⧸ I) q := (CharP.charP_iff_prime_eq_zero hq.out).mpr zero
  have id : f (y-φ w)^q = f (φ w - φ w^q) := by
    rw [map_sub,sub_pow_char,←map_pow f y,←hy,map_sub,map_pow]
  constructor
  · rw [map_pow,pow_mul,id,map_sub,map_pow,sub_pow_char]
    exact sub_eq_zero.mpr (frobenius_fixed hN split (f.comp φ) w).symm
  · rw [map_sub,map_pow,id,sub_self]

end Jump

theorem discrete {g : Γ} (h : g^(q*q) ≤ WithZero.exp (1-(q:ℤ))) :
    g^q ≤ WithZero.exp (1-(q:ℤ)) := by
  by_cases hz : g = 0
  · rw [hz,zero_pow hq.out.ne_zero]
    exact zero_le
  rw [←WithZero.exp_log hz,←WithZero.exp_nsmul,WithZero.exp_le_exp,nsmul_eq_mul] at h ⊢
  have := hq.out.one_lt
  have neg : WithZero.log g ≤ -1 := by
    by_contra! ge
    have : 0 ≤ ((q*q:ℕ):ℤ) * WithZero.log g := mul_nonneg (by positivity) (by omega)
    omega
  have down := mul_le_mul_of_nonneg_left neg (Nat.cast_nonneg (α:=ℤ) q)
  linarith only [down]

variable {K : Type*} [Field K]

omit [Fact q.Prime] in
private theorem bound (ν : Valuation K Γ) {x : ν.valuationSubring}
    (h : (q:ν.valuationSubring) ∣ x) : ν (x:K) ≤ ν (q:K) := by
  obtain ⟨z,rfl⟩ := h
  change ν ((q:K) * (z:K)) ≤ _
  rw [map_mul]
  exact mul_le_of_le_one_right zero_le z.property

theorem local_bound (hN : N=p*q) (split : p ∣ q-1) (ν : Valuation K Γ) (f : E N →+* K)
    (vals : ∀ w : O N, ν (f (w:E N)) ≤ 1) (e : ν (q:K) = WithZero.exp (1-(q:ℤ)))
    (w : O N) {y : K} (hy : f (w:E N) = y^q) :
    ν (f ((w-w^q:O N):E N)) ≤ ν (q:K) := by
  let φ : O N →+* ν.valuationSubring :=
    (f.comp (algebraMap (O N) (E N))).codRestrict ν.valuationSubring vals
  have hv : ν y ≤ 1 := by
    rw [←pow_le_one_iff_of_nonneg zero_le hq.out.ne_zero,←map_pow,←hy]
    exact vals w
  let t : ν.valuationSubring := ⟨y,hv⟩
  obtain ⟨deep,err⟩ := jump hN split φ w (y:=t) (Subtype.ext hy)
  have first := bound ν deep
  change ν (((t-φ w:ν.valuationSubring):K)^(q*q)) ≤ _ at first
  rw [map_pow,e] at first
  have h : ν (((t-φ w)^q:ν.valuationSubring):K) ≤ ν (q:K) := by
    change ν (((t-φ w:ν.valuationSubring):K)^q) ≤ _
    rw [map_pow,e]
    exact discrete first
  have r := ν.map_sub_le h (bound ν err)
  let z : K := ↑((t-φ w)^q:ν.valuationSubring)
  change ν (z-(z-((φ w-φ w^q:ν.valuationSubring):K))) ≤ _ at r
  rw [sub_sub_cancel] at r
  change ν ((φ (w-w^q):ν.valuationSubring):K) ≤ _
  rw [map_sub,map_pow]
  exact r

theorem divides (w : O N) (small : ∀ v : HeightOneSpectrum (O N), (q:O N) ∈ v.asIdeal →
    v.intValuation w ≤ v.intValuation q) : (q:O N) ∣ w := by
  have nz : (q:E N) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  have h : (w:E N) / q ∈ (algebraMap (O N) (E N)).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    rw [map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le (v.valuation (E N) |>.ne_zero_iff |>.mpr nz).symm)]
    change v.valuation (E N) (algebraMap (O N) (E N) w) ≤ _
    rw [←map_natCast (algebraMap (O N) (E N)) q,v.valuation_of_algebraMap,v.valuation_of_algebraMap]
    by_cases hv : (q:O N) ∈ v.asIdeal
    · exact small v hv
    · rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hv]
      exact v.intValuation_le_one _
  obtain ⟨t,ht⟩ := h
  refine ⟨t,RingOfIntegers.ext ?_⟩
  change (w:E N) = algebraMap (O N) (E N) (q*t)
  rw [map_mul,map_natCast,ht,mul_div_cancel₀ _ nz]

theorem invisible (hN : N=p*q) (split : p ∣ q-1)
    {c : PowerClasses q (E N)} (h : LocallyTrivial q c) : Invisible q c := by
  have hn : ¬ q ∣ p := fun he =>
    Nat.not_dvd_of_pos_of_lt (by have := hq.out.one_lt;omega)
      (Nat.sub_lt hq.out.pos Nat.one_pos) (he.trans split)
  intro k w a ha rep
  refine ⟨w,divides _ ?_⟩
  intro v hv
  obtain ⟨L,field,f,ν,eq,kill⟩ := h v hv
  have root : powerClass q (Units.map f.toMonoidHom a) = 1 := by
    change powerMap q f (powerClass q a) = _
    rw [rep,map_pow,kill,one_pow]
  obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff q _).mp root
  change f (a:E N) = _ at hy
  rw [ha] at hy
  have ram : ν (q:L) = WithZero.exp (1-(q:ℤ)) := by
    rw [←map_natCast f q,eq,←map_natCast (algebraMap (O N) (E N)) q,v.valuation_of_algebraMap]
    exact VariableOrbitRamification.value hN hn v hv
  have hb := local_bound hN split ν f
    (fun b => by rw [eq]; exact v.valuation_le_one (K:=E N) b) ram w hy
  rw [eq,←map_natCast f q,eq,←map_natCast (algebraMap (O N) (E N)) q] at hb
  exact (v.valuation_of_algebraMap (K:=E N) _).symm.trans_le
    (hb.trans_eq (v.valuation_of_algebraMap (K:=E N) _))

#print axioms divides
#print axioms invisible
#print axioms frobenius_fixed
#print axioms jump
#print axioms local_bound
end
end Proofs.Beal.VariableOrbitReduction
