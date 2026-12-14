module

public import Proofs.Beal.VariableR203Kernel
public import Proofs.Beal.VariableR203LocalLine
import Mathlib.Tactic

/-! # Exact simultaneous kernel of the inverted virtual group at 29

Every power of the centered unit has an admissible representative.
The 29 distinct classes on this line die in every completion over
29. Conversely even allowing a different valued extension at each
prime, with the same normalized value group, gives no further classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitExactKernel
open NumberField IsDedekindDomain VariableR203OrbitUnits
open VariableR203Kernel VariableR203Reduction
open VariableCover VariableDetection VariableLocalization
open VariableExclusion (powerClass Admissible)
noncomputable section
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000

variable {j : E ≃+* E} (hj : j generator = generator^146)

include hj in
private theorem involutive : Function.Involutive j := by
  have h : (j.trans j).toRingHom.toRatAlgHom = AlgHom.id ℚ E := by
    apply (generator_primitive.powerBasis ℚ).algHom_ext
    rw [generator_primitive.powerBasis_gen ℚ]
    change j (j generator) = generator
    rw [hj,map_pow,hj,←pow_mul,pow_eq_pow_mod _ generator_primitive.pow_eq_one]
    exact pow_one _
  exact fun a => DFunLike.congr_fun h a

include hj in
theorem admissible (k : ℕ) :
    ∃ x : Eˣ, Admissible 29 j x ∧ powerClass 29 x = line^k := by
  let u := t^(15*k)
  refine ⟨relative j u,⟨?_,?_⟩,?_⟩
  · rw [relative_val,map_div₀,involutive hj,inv_div]
  · intro v
    let r := VariableR203LocalKernel.rel j u
    have h : (relative j u:E) = algebraMap O E (r:O) := rfl
    let : v.asIdeal.IsPrime := v.isPrime
    rw [h,v.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff.mpr
      (Ideal.notMem_of_isUnit v.asIdeal r.isUnit),WithZero.log_one]
    exact dvd_zero _
  · change relativeClass 29 j (t^(15*k)) = _
    rw [map_pow,relative_line hj,pow_mul,←pow_mul line 2 15,
      pow_eq_pow_of_modEq (by decide : 2*15 ≡ 1 [MOD 29]) (VariableKernel.classes_exponent line),
      pow_one]

theorem completed (v : HeightOneSpectrum O) (h : (29:O) ∈ v.asIdeal) (k : ℕ) :
    powerMap 29 (algebraMap E (v.adicCompletion E)) (line^k) = 1 := by
  have r : powerMap 29 (algebraMap E (v.adicCompletion E)) line = 1 := by
    change powerClass 29 (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom
      (asUnit E t)) = 1
    exact (trivial_iff 29 _).mpr (VariableR203LocalLine.root v h hz hξ)
  rw [map_pow,r,one_pow]

theorem local_powers (k : ℕ) : LocallyTrivial (line^k) := by
  intro v hv
  exact ⟨v.adicCompletion E,inferInstance,algebraMap E _,Valued.v,
    VariableR203LocalLine.compatible v,completed v hv k⟩

theorem distinct : Function.Injective (fun k : Fin 29 => line^k.val) := by
  intro a b h
  have e := (pow_eq_pow_iff_modEq (x:=line) (n:=a.val) (m:=b.val)).mp h
  rw [orderOf_eq_prime (VariableKernel.classes_exponent line) nontrivial] at e
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt e a.isLt b.isLt)

include hj in
theorem exact_kernel (c : PowerClasses 29 E) :
    ((∃ x : Eˣ, Admissible 29 j x ∧ powerClass 29 x = c) ∧ LocallyTrivial c) ↔
      ∃! k : Fin 29, c = line^k.val := by
  constructor
  · rintro ⟨⟨x,g,rfl⟩,h⟩
    obtain ⟨k,hk,e⟩ := obstruction hj g h
    exact ⟨⟨k,hk⟩,e,fun l hl => distinct (hl.symm.trans e)⟩
  · rintro ⟨k,rfl,_⟩
    exact ⟨admissible hj k.val,local_powers k.val⟩

include hj in
theorem cardinality :
    Nat.card {c : PowerClasses 29 E //
      (∃ x : Eˣ, Admissible 29 j x ∧ powerClass 29 x = c) ∧ LocallyTrivial c} = 29 := by
  let g : Fin 29 → {c : PowerClasses 29 E //
      (∃ x : Eˣ, Admissible 29 j x ∧ powerClass 29 x = c) ∧ LocallyTrivial c} :=
    fun k => ⟨line^k.val,admissible hj _,local_powers _⟩
  have b : Function.Bijective g := by
    refine ⟨fun _ _ h => distinct (congrArg Subtype.val h),?_⟩
    intro y
    obtain ⟨k,hk,_⟩ := (exact_kernel hj _).mp y.property
    exact ⟨k,Subtype.ext hk.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective g b).symm).trans (Nat.card_fin 29)

#print axioms admissible
#print axioms completed
#print axioms distinct
#print axioms exact_kernel
#print axioms cardinality
end
end Proofs.Beal.VariableSplitExactKernel
