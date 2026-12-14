module

public import Proofs.Beal.FortyOneReduction
public import Proofs.Beal.FortyOneNegativeUnits
public import Proofs.Beal.FortyOneLocalization
import Mathlib.Tactic

/-! # Detection of signed values at conductor 287

For an element inverted by j whose finite valuations are divisible by
seven, the ideal root is inverted as well. This gives a unit modulo
seventh powers. Projection by 1 − j, followed by division by two modulo
seven, then gives a quotient of conjugate units to which the local
unit test applies.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneDetection

open NumberField IsDedekindDomain FractionalIdeal
open FortyOneClassBound (j jO FI j_z j_xi)
open FortyOneIntegral (Ambient)
open FortyOneCover (SeventhClasses seventhPowers)
open FortyOneLocalization (seventhMap)
open scoped nonZeroDivisors
noncomputable section

variable {E : Type*} [Field E] [NumberField E] [IsCyclotomicExtension {287} ℚ E]

-- The ideal factorization argument also used for the conductor-41 quotient.
omit [IsCyclotomicExtension {287} ℚ E] in
private theorem principal_count (P : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    count E P (spanSingleton (𝓞 E)⁰ x) = -WithZero.log (P.valuation E x) := by
  have integral {a : 𝓞 E} (ha : a ≠ 0) :
      count E P (spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E a)) =
        -WithZero.log (P.valuation E (algebraMap (𝓞 E) E a)) := by
    rw [← coeIdeal_span_singleton, count_coeIdeal E P (by simpa using ha),
      P.valuation_of_algebraMap, P.intValuation_if_neg ha, WithZero.log_exp, neg_neg]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have hne := div_ne_zero_iff.mp hx
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := fun h => hne.1 (h ▸ map_zero _)
  rw [map_div₀, map_div₀, WithZero.log_div ((P.valuation E).ne_zero_iff.mpr hne.1)
    ((P.valuation E).ne_zero_iff.mpr hne.2), div_eq_mul_inv, count_mul E P
    (spanSingleton_ne_zero_iff.mpr hne.1) (inv_ne_zero (spanSingleton_ne_zero_iff.mpr hne.2)),
    count_inv, integral ha, integral hb']
  abel

omit [IsCyclotomicExtension {287} ℚ E] in
private theorem ideal_root {n : ℕ} (hn : n ≠ 0) {I : FI E} (hI : I ≠ 0)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), (n:ℤ) ∣ count E P I) :
    ∃! J : FI E, J^n = I := by
  classical
  let e (P : HeightOneSpectrum (𝓞 E)) := count E P I / n
  let f (P : HeightOneSpectrum (𝓞 E)) := (P.asIdeal : FI E)^e P
  have finite : (Function.mulSupport f).Finite := by
    have hh := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
    apply hh.subset
    intro P hp hc
    exact hp (by simp [f,e,hc])
  refine ⟨∏ᶠ P, f P, ?_, ?_⟩
  · change (∏ᶠ P, f P)^n = I
    rw [finprod_pow finite, ← finprod_heightOneSpectrum_factorization' E hI]
    apply finprod_congr
    intro P
    change ((P.asIdeal : FI E)^e P)^n = _
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg _ (Int.ediv_mul_cancel (h P))
  · intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp [hn] at hJ; exact hI hJ.symm
    rw [← finprod_heightOneSpectrum_factorization' E hJ0]
    apply finprod_congr
    intro P
    have H := congrArg (count E P) hJ
    rw [count_pow] at H
    change (P.asIdeal : FI E)^count E P J = (P.asIdeal : FI E)^(count E P I / n)
    rw [← H, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

private theorem induced_on_field (x : E) :
    IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (jO E) x = j E x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

variable {x : Eˣ}

/-- The seventh root of the principal ideal is principal by the class
bound on the subspace inverted by j. -/
theorem unit_representative (hj : j E (x:E) = (x:E)⁻¹)
    (orders : ∀ P : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (P.valuation E (x:E))) :
    ∃ (u : (𝓞 E)ˣ) (y : E), (x:E) = (u:E)*y^7 := by
  have nz := spanSingleton_ne_zero_iff (S:=(𝓞 E)⁰) |>.mpr x.ne_zero
  obtain ⟨I,hI,_⟩ := ideal_root (by decide : 7 ≠ 0) nz (fun P => by
    rw [principal_count P x.ne_zero]
    exact dvd_neg.mpr (orders P))
  have hi : I ≠ 0 := by rintro rfl; simp at hI; exact nz hI.symm
  let U := Units.mk0 I hi
  have killed : (ClassGroup.mk E U)^7 = 1 := by
    rw [← map_pow, ClassGroup.mk_eq_one_iff]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨(x:E),hI⟩
  let σ := FractionalIdeal.ringEquivOfRingEquiv E E (jO E)
  have hprod : (I * σ I)^7 = 1 := by
    rw [mul_pow, ← map_pow, hI]
    dsimp only [σ]
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, induced_on_field, hj,
      ← map_mul, mul_inv_cancel₀ x.ne_zero, map_one]
  obtain ⟨_,_,unique⟩ := ideal_root (by decide : 7 ≠ 0) (I:=(1:FI E)) one_ne_zero
    (by intro P; simp [count_one])
  have inv : σ I = I⁻¹ := eq_inv_of_mul_eq_one_right
    ((unique _ hprod).trans (unique 1 (one_pow 7)).symm)
  have principal := FortyOneReduction.no_inverted_classes E U killed inv
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at principal
  obtain ⟨y,hy⟩ := principal
  change I = _ at hy
  rw [hy, ← map_pow] at hI
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp hI
  exact ⟨u,y,hu.symm⟩

/-- In the negative part every such unit representative can be replaced
by the quotient of a unit by its image under j. -/
theorem relative_representative (hj : j E (x:E) = (x:E)⁻¹)
    (orders : ∀ P : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (P.valuation E (x:E))) :
    ∃ (u : (𝓞 E)ˣ) (y : E), (x:E) = ((u:E)/j E (u:E))*y^7 := by
  obtain ⟨u,y,eq⟩ := unit_representative hj orders
  have sqr : (x:E)^2 = ((u:E)/j E (u:E))*(y/j E y)^7 := by
    rw [show (x:E)^2 = (x:E)/j E (x:E) by rw [hj,div_inv_eq_mul,sq], eq,
      map_mul,map_pow,mul_div_mul_comm,div_pow]
  refine ⟨u^4,(y/j E y)^4/(x:E),?_⟩
  rw [Units.val_pow_eq_pow_val, map_pow, map_pow, ← div_pow, div_pow _ (x:E) 7,
    pow_right_comm _ 4 7, ← mul_div_assoc, ← mul_pow, ← sqr, ← pow_mul]
  exact (mul_div_cancel_right₀ (x:E) (pow_ne_zero 7 x.ne_zero)).symm.trans
    (by rw [← pow_succ'])

variable {z ξ : E}

/-- A local seventh root of a signed value with the above valuations
implies a seventh root in the number field. -/
theorem detect (hz : IsPrimitiveRoot z 41) (hξ : IsPrimitiveRoot ξ 7)
    (ι : E →+* Ambient) (iz : ι z = FortyOneIntegral.z) (ix : ι ξ = FortyOneIntegral.xi)
    (hj : j E (x:E) = (x:E)⁻¹)
    (orders : ∀ P : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (P.valuation E (x:E)))
    (hl : ∃ y, ι (x:E) = y^7) : ∃ w : E, (x:E) = w^7 := by
  obtain ⟨u,t,eq⟩ := relative_representative hj orders
  have nt : t ≠ 0 := by rintro rfl; simp at eq
  obtain ⟨y,hy⟩ := hl
  have loc : ι ((u:E)/j E (u:E)) = (y / ι t)^7 := by
    rw [div_pow, ← hy, eq, map_mul, map_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero_iff ι ι.injective).mpr nt))]
  obtain ⟨w,hw⟩ := FortyOneNegativeUnits.unit_principle hz hξ (j E) (j_z E hz.pow_eq_one)
    (j_xi E hξ.pow_eq_one) ι iz ix u ⟨_,loc⟩
  exact ⟨w*t, by rw [eq,hw,mul_pow]⟩

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {287}) ⟨287, rfl, by decide⟩

/-- Complex conjugation changes both roots of unity to their inverses.
The involution j fixes the seventh roots. -/
abbrev cc (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {287} ℚ E] :=
  IsCMField.complexConj E

theorem cc_root {n : ℕ} (hn : n ≠ 0) {w : E} (hw : w^n = 1) : cc E w = w⁻¹ := by
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
  apply (Complex.inv_eq_conj _).symm
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hw, map_one]) hn

theorem cc_z (hz : IsPrimitiveRoot z 41) : cc E z = z⁻¹ :=
  cc_root (by decide : 41 ≠ 0) hz.pow_eq_one

theorem cc_xi (hξ : IsPrimitiveRoot ξ 7) : cc E ξ = ξ⁻¹ :=
  cc_root (by decide : 7 ≠ 0) hξ.pow_eq_one

theorem cc_j (a : E) : cc E (j E a) = j E (cc E a) := by
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  exact (IsCMField.complexEmbedding_complexConj E (φ.comp (j E).toRingHom) a).symm

private theorem torsion (e : (𝓞 E)ˣ) : ((e:E)/cc E (e:E))^574 = 1 := by
  let τ := IsCMField.unitsMulComplexConjInv E e
  have ht : τ^574 = 1 := by
    have h := pow_card_eq_one' (x := τ)
    have ho : Units.torsionOrder E = 574 := by
      rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 287)]
      decide
    change Nat.card (Units.torsion E) = 574 at ho
    simpa only [ho] using h
  let f : Units.torsion E →* E :=
    ((algebraMap (𝓞 E) E).toMonoidHom.comp (Units.coeHom (𝓞 E))).comp (Units.torsion E).subtype
  have hτ : f τ = (e:𝓞 E)/cc E (e:𝓞 E) := by
    change ((e * (IsCMField.unitsComplexConj E e)⁻¹ : (𝓞 E)ˣ) : E) = _
    rw [Units.val_mul, map_mul]
    rw [div_eq_mul_inv]
    congr 1
    exact map_units_inv (algebraMap (𝓞 E) E) (IsCMField.unitsComplexConj E e)
  rw [← hτ, ← map_pow, ht, map_one]

-- The torsion quotient has order dividing 574. Raising it to the 82nd
-- power gives a seventh root of unity, hence something fixed by j.
private theorem relative_conjugate (e : (𝓞 E)ˣ) :
    ∃ y : E, ((e:E)/j E (e:E)) / cc E ((e:E)/j E (e:E)) = y^7 := by
  let a := (e:E) / cc E (e:E)
  have na : a ≠ 0 := div_ne_zero (Units.coe_ne_zero e)
    ((map_ne_zero_iff (cc E) (cc E).injective).mpr (Units.coe_ne_zero e))
  have fixed := j_xi E (ξ:=a^82) (by rw [← pow_mul]; exact torsion e)
  have ord : (a / j E a)^82 = 1 := by
    rw [div_pow, ← map_pow, fixed, div_self (pow_ne_zero 82 na)]
  refine ⟨(a / j E a)^47, ?_⟩
  rw [← pow_mul, show 47*7=82*4+1 by decide, pow_succ, pow_mul, ord, one_pow, one_mul,
    map_div₀, cc_j, div_div_div_comm]
  dsimp only [a]
  rw [map_div₀]

/-- Complex conjugation fixes each signed value modulo seventh powers. -/
theorem conjugate_fixed (hj : j E (x:E) = (x:E)⁻¹)
    (orders : ∀ P : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (P.valuation E (x:E))) :
    ∃ y : E, (x:E) / cc E (x:E) = y^7 := by
  obtain ⟨u,y,eq⟩ := relative_representative hj orders
  obtain ⟨w,hw⟩ := relative_conjugate u
  exact ⟨w*(y/cc E y), by rw [eq,map_mul,map_pow,mul_div_mul_comm,hw,mul_pow,div_pow]⟩

section Classes

theorem trivial_iff {T : Type*} [Field T] (u : Tˣ) :
    QuotientGroup.mk' (seventhPowers T) u = 1 ↔ ∃ y : T, (u:T) = y^7 := by
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,Units.val_pow_eq_pow_val y 7⟩
  · rintro ⟨y,hy⟩
    have ny : y ≠ 0 := by rintro rfl; simp at hy
    refine ⟨Units.mk0 y ny,Units.ext ?_⟩
    exact (Units.val_pow_eq_pow_val (Units.mk0 y ny) 7).trans hy.symm

theorem detect_class (hz : IsPrimitiveRoot z 41) (hξ : IsPrimitiveRoot ξ 7)
    (ι : E →+* Ambient) (iz : ι z = FortyOneIntegral.z) (ix : ι ξ = FortyOneIntegral.xi)
    (hj : j E (x:E) = (x:E)⁻¹)
    (orders : ∀ P : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (P.valuation E (x:E)))
    (hl : seventhMap ι (QuotientGroup.mk' (seventhPowers E) x) = 1) :
    QuotientGroup.mk' (seventhPowers E) x = 1 :=
  (trivial_iff x).mpr (detect hz hξ ι iz ix hj orders
    ((trivial_iff (Units.map ι.toMonoidHom x)).mp hl))

theorem conjugate_fixed_class (hj : j E (x:E) = (x:E)⁻¹)
    (orders : ∀ P : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (P.valuation E (x:E))) :
    seventhMap (cc E).toRingHom (QuotientGroup.mk' (seventhPowers E) x) =
      QuotientGroup.mk' (seventhPowers E) x := by
  let y := Units.map (cc E).toRingHom.toMonoidHom x
  have trivial := (trivial_iff (x/y)).mpr (by
    rw [Units.val_div_eq_div_val]
    exact conjugate_fixed hj orders)
  rw [map_div, div_eq_one] at trivial
  exact trivial.symm

end Classes

#print axioms unit_representative
#print axioms detect
#print axioms conjugate_fixed
#print axioms detect_class
#print axioms conjugate_fixed_class

end
end Proofs.Beal.FortyOneDetection
