module

public import Proofs.Beal.FortyOneInteger
public import Proofs.Beal.FortyOneQuadraticBound
public import Proofs.Beal.FortyOneClassBound
public import Proofs.Beal.FortyOneNorm
import all Proofs.Beal.FortyOneClassBound
import Proofs.Beal.SeventeenQuarticTransfer
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.Tactic

/-! # Descent of the class bound to the prime conductor

If the class number at 287 is not divisible by 49, the seven-torsion at
conductor 41 is at most cyclic of order seven. The squares in the Galois
group then act trivially. Their fixed field is quadratic, where the
Minkowski argument excludes such a class.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneTransfer

open NumberField Polynomial FortyOneRealFactor
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 41) := ⟨by decide⟩

abbrev A := ClassGroup (𝓞 C41)
abbrev G := C41 ≃ₐ[ℚ] C41

private def act (σ : G) : A ≃* A :=
  ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)

private theorem act_one (x : A) : act 1 x = x := by
  exact ClassGroup.map_id x

private theorem act_comp (σ τ : G) (x : A) :
    act (σ*τ) x = act σ (act τ x) := by
  exact (ClassGroup.map_map (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv τ.toRingEquiv).injective
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective x).symm

private theorem act_pow {σ : G} {x : A} {n : ℕ} (h : x^n = act σ x) (m : ℕ) :
    act (σ^m) x = x^(n^m) := by
  induction m with
  | zero => simp [act_one]
  | succ m ih => rw [pow_succ,act_comp,← h,map_pow,ih,← pow_mul,pow_succ]

def seven : (ZMod 41)ˣ := ⟨7,6,by decide,by decide⟩
def generator : G := (IsCyclotomicExtension.Rat.galEquivZMod 41 C41).symm seven
def H := Subgroup.zpowers (generator^2)
def quadraticField := IntermediateField.fixedField H

private theorem period : generator^40=1 := by
  rw [generator, ← map_pow, show seven^40=1 by decide, map_one]

theorem relative_degree : Module.finrank quadraticField C41 = 20 := by
  rw [quadraticField, IntermediateField.finrank_fixedField_eq_card, H, Nat.card_zpowers,
    generator, ← map_pow, (IsCyclotomicExtension.Rat.galEquivZMod 41 C41).symm.orderOf_eq]
  apply (orderOf_eq_iff (by decide : 0 < 20)).mpr
  exact ⟨by decide, fun m hm hp => by interval_cases m <;> decide⟩

theorem quadratic_degree : Module.finrank ℚ quadraticField = 2 := by
  have h := Module.finrank_mul_finrank ℚ quadraticField C41
  rw [relative_degree, IsCyclotomicExtension.Rat.finrank 41 C41,
    show Nat.totient 41=40 by decide] at h
  omega

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {287} ℚ E]

private def embed : C41 →ₐ[ℚ] E := by
  let : IsSplittingField ℚ C41 (X^41-1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one 41 ℚ C41
  let : IsCyclotomicExtension ({287} ∪ {41}) ℚ E :=
    IsCyclotomicExtension.of_union_of_dvd (S := {287}) ℚ E ⟨287,rfl,by decide,by decide⟩
  exact IsSplittingField.lift C41 (X^41-1) (IsCyclotomicExtension.splits_X_pow_sub_one
    (S := {287} ∪ {41}) ℚ E (by simp))

private theorem cyclic (small : ¬49 ∣ classNumber E) {x y : A}
    (hx : orderOf x = 7) (hy : y^7 = 1) : ∃ n : ℕ, x^n=y := by
  let : Algebra C41 E := (embed E).toRingHom.toAlgebra
  have degree : Module.finrank (𝓞 C41) (𝓞 E) = 6 := by
    rw [← IsFractionRing.finrank_eq (𝓞 C41) C41 (𝓞 E) E]
    have h := Module.finrank_mul_finrank ℚ C41 E
    rw [IsCyclotomicExtension.Rat.finrank 287 E, IsCyclotomicExtension.Rat.finrank 41 C41,
      show Nat.totient 287=240 by decide, show Nat.totient 41=40 by decide] at h
    omega
  let f := ClassGroup.extendedHom (𝓞 C41) (𝓞 E)
  have inj {v : A} (hv : v^7=1) (hf : f v=1) : v=1 := by
    have hp := SeventeenQuarticTransfer.principal_power (S := 𝓞 E) v hf
    rw [degree] at hp
    rwa [show (7:ℕ) = 6+1 by decide,pow_succ,hp,one_mul] at hv
  have hx7 : x^7 = 1 := hx ▸ pow_orderOf_eq_one x
  have fx : orderOf (f x) = 7 := by
    apply orderOf_eq_prime (by rw [← map_pow,hx7,map_one])
    intro he
    rw [inj hx7 he,orderOf_one] at hx
    contradiction
  have hc : ¬49 ∣ Nat.card (ClassGroup (𝓞 E)) := by rw [Nat.card_eq_fintype_card]; exact small
  obtain ⟨n,hn⟩ := FortyOneClassBound.seventh_is_power hc fx (y:=f y) (by rw [←map_pow,hy,map_one])
  exact ⟨n,div_eq_one.mp (inj (v:=x^n/y) (by rw [div_pow,pow_right_comm,hx7,hy,one_pow,div_self'])
    (by rw [_root_.map_div,map_pow,hn,div_self']))⟩

private theorem square_fixed (small : ¬49 ∣ classNumber E) {x : A} (hx : orderOf x=7) :
    act (generator^2) x=x := by
  have hx7 : x^7 = 1 := hx ▸ pow_orderOf_eq_one x
  obtain ⟨n,hn⟩ := cyclic E small hx (y:=act generator x) (by rw [←map_pow,hx7,map_one])
  have cop : n.Coprime 7 := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
    rintro ⟨k,rfl⟩
    rw [pow_mul,hx7,one_pow] at hn
    have ex := (act generator).injective (hn.symm.trans (map_one _).symm)
    rw [ex, orderOf_one] at hx
    contradiction
  have h₆ : act (generator^6) x=x := by
    rw [act_pow hn, pow_eq_pow_of_modEq (show n^6 ≡ 1 [MOD 7] from Nat.ModEq.pow_totient cop) hx7,
      pow_one]
  have h (m : ℕ) : act ((generator^6)^m) x=x := by
    induction m with
    | zero => rw [pow_zero,act_one]
    | succ m ih => rw [pow_succ,act_comp,h₆,ih]
  have hh := h 7
  rwa [← pow_mul, show (6:ℕ)*7=40+2 by decide,pow_add,period,one_mul] at hh

private theorem fixed (small : ¬49 ∣ classNumber E) {x : A} (hx : orderOf x = 7)
    (σ : C41 ≃ₐ[quadraticField] C41) :
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) x = x := by
  let g := (IntermediateField.subgroupEquivAlgEquiv H).symm σ
  have hg : (g:G).toRingEquiv = σ.toRingEquiv := by
    apply RingEquiv.ext
    intro y
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H σ) y
  rw [← hg]
  change act (g:G) x=x
  obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr g.property
  rw [← hk]
  change act ((generator^2)^k) x=x
  clear hk
  induction k with
  | zero => rw [pow_zero,act_one]
  | succ k ih => rw [pow_succ,act_comp,square_fixed E small hx,ih]

/-- This single bound gives both class inputs to the integer reduction. -/
theorem prime_class_bound (small : ¬49 ∣ classNumber E) : ¬7 ∣ classNumber C41 := by
  let : IsGalois ℚ C41 := IsCyclotomicExtension.isGalois {41} ℚ C41
  let : IsGalois quadraticField C41 := IsGalois.tower_top_intermediateField quadraticField
  intro hd
  have hc : 7 ∣ Nat.card A := by rw [Nat.card_eq_fintype_card]; exact hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 7 hc
  have hx7 : x^7 = 1 := hx ▸ pow_orderOf_eq_one x
  have he := FortyOneNorm.fixed_eq_one quadraticField C41
    (FortyOneQuadraticBound.class_bound quadraticField quadratic_degree)
    (by rw [relative_degree]; decide) x hx7 (fixed E small hx)
  rw [he,orderOf_one] at hx
  contradiction

#print axioms quadratic_degree
#print axioms prime_class_bound

end
end Proofs.Beal.FortyOneTransfer
