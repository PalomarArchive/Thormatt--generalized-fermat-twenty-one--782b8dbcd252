module

public import Proofs.Beal.VariableExclusion
public import Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Detection of relative virtual units

The class test only concerns fractional ideals killed in the class
group by q and inverted by j. Projection of a unit by 1 − j then gives
the relevant representative. Over the cyclotomic field of conductor
p q, j fixes the q-th roots of unity. Thus the relative images of
torsion units vanish, and complex conjugation fixes the relative image.
-/

@[expose] public section
namespace Proofs.Beal.VariableDetection
open NumberField IsDedekindDomain FractionalIdeal VariableCover VariableLocalization
open VariableQuotient (FI principal_count ideal_root)
open VariableExclusion (powerClass Admissible)
open scoped nonZeroDivisors
noncomputable section

variable {p q : ℕ} {E : Type*} [Field E] [NumberField E]

/-- The relative class test for the involution fixing the q-th roots. -/
def NoInvertedClasses (q : ℕ) (j : E ≃+* E) : Prop :=
  ∀ I : (FI E)ˣ, (ClassGroup.mk E I)^q = 1 →
    FractionalIdeal.ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv j)
      (I:FI E) = (I:FI E)⁻¹ → ClassGroup.mk E I = 1

theorem NoInvertedClasses.of_coprime (j : E ≃+* E) (hc : q.Coprime (classNumber E)) :
    NoInvertedClasses q j := by
  intro I hx _
  rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← hc]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) orderOf_dvd_card

def asUnit (E : Type*) [Field E] [NumberField E] : (𝓞 E)ˣ →* Eˣ :=
  Units.map (algebraMap (𝓞 E) E).toMonoidHom

def relative (j : E ≃+* E) : (𝓞 E)ˣ →* Eˣ :=
  asUnit E / (Units.map j.toMonoidHom).comp (asUnit E)

def relativeClass (q : ℕ) (j : E ≃+* E) : (𝓞 E)ˣ →* PowerClasses q E :=
  (powerClass q).comp (relative j)

theorem relative_val (j : E ≃+* E) (u : (𝓞 E)ˣ) :
    (relative j u : E) = (u:E) / j (u:E) := by
  rw [relative, MonoidHom.div_apply, Units.val_div_eq_div_val]
  rfl

variable (j : E ≃+* E) [NeZero q]

private theorem induced_on_field (x : E) :
    IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (RingOfIntegers.mapRingEquiv j) x =
      j x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem unit_representative (test : NoInvertedClasses q j) (x : Eˣ) (good : Admissible q j x) :
    ∃ (u : (𝓞 E)ˣ) (y : E), (x:E) = (u:E)*y^q := by
  have nz := spanSingleton_ne_zero_iff (S:=(𝓞 E)⁰) |>.mpr x.ne_zero
  obtain ⟨I,hI,_⟩ := ideal_root (NeZero.ne q) nz (fun P => by
    rw [principal_count P x.ne_zero]
    exact dvd_neg.mpr (good.2 P))
  have hi : I ≠ 0 := by rintro rfl; simp [NeZero.ne q] at hI; exact nz hI.symm
  let U := Units.mk0 I hi
  have killed : (ClassGroup.mk E U)^q = 1 := by
    rw [← map_pow, ClassGroup.mk_eq_one_iff]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨(x:E),hI⟩
  let σ := FractionalIdeal.ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv j)
  have hprod : (I * σ I)^q = 1 := by
    rw [mul_pow, ← map_pow, hI]
    dsimp only [σ]
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, induced_on_field, good.1,
      ← map_mul, mul_inv_cancel₀ x.ne_zero, map_one]
  obtain ⟨_,_,unique⟩ := ideal_root (NeZero.ne q) (I:=(1:FI E)) one_ne_zero
    (by intro P; simp [count_one])
  have inv : σ I = I⁻¹ := eq_inv_of_mul_eq_one_right
    ((unique _ hprod).trans (unique 1 (one_pow q)).symm)
  have principal := test U killed inv
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at principal
  obtain ⟨y,hy⟩ := principal
  change I = _ at hy
  rw [hy, ← map_pow] at hI
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp hI
  exact ⟨u,y,hu.symm⟩

omit [NumberField E] in
theorem trivial_iff {T : Type*} [Field T] (q : ℕ) [NeZero q] (u : Tˣ) :
    powerClass q u = 1 ↔ ∃ y : T, (u:T) = y^q := by
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,Units.val_pow_eq_pow_val y q⟩
  · rintro ⟨y,hy⟩
    have ny : y ≠ 0 := by rintro rfl; simp [NeZero.ne q] at hy
    refine ⟨Units.mk0 y ny,Units.ext ?_⟩
    exact (Units.val_pow_eq_pow_val (Units.mk0 y ny) q).trans hy.symm

variable [Fact (Odd q)]

/-- Projection by 1 − j followed by the inverse of two modulo q. -/
theorem relative_representative (test : NoInvertedClasses q j) (x : Eˣ)
    (good : Admissible q j x) : ∃ u : (𝓞 E)ˣ, powerClass q x = relativeClass q j u := by
  obtain ⟨u,y,eq⟩ := unit_representative j test x good
  have sqr : (x:E)^2 = ((u:E)/j (u:E))*(y/j y)^q := by
    rw [show (x:E)^2 = (x:E)/j (x:E) by rw [good.1,div_inv_eq_mul,sq], eq,
      map_mul,map_pow,mul_div_mul_comm,div_pow]
  have projected : powerClass q x ^ 2 = relativeClass q j u := by
    change _ = powerClass q (relative j u)
    rw [← map_pow]
    apply div_eq_one.mp
    apply (_root_.map_div (powerClass q) (x^2) (relative j u)).symm.trans
    apply (trivial_iff q _).mpr
    refine ⟨y/j y, ?_⟩
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, relative_val, sqr,
      mul_div_cancel_left₀ _ (by rw [← relative_val]; exact (relative j u).ne_zero)]
  have deg : 2 * (q/2+1) = q+1 := by
    obtain ⟨n,hn⟩ := (Fact.out : Odd q)
    omega
  refine ⟨u^(q/2+1), ?_⟩
  rw [map_pow, ← projected, ← pow_mul, deg, pow_succ, VariableKernel.classes_exponent]
  exact (one_mul (powerClass q x)).symm

theorem detect_class {U : Type*} [Field U] (test : NoInvertedClasses q j) (f : E →+* U)
    (units : ∀ u, powerMap q f (relativeClass q j u) = 1 → relativeClass q j u = 1)
    (x : Eˣ) (good : Admissible q j x) :
    powerMap q f (powerClass q x) = 1 → powerClass q x = 1 := by
  obtain ⟨u,hu⟩ := relative_representative j test x good
  rw [hu]
  exact units u

theorem detect_family {ι : Type*} {U : ι → Type*} [∀ a, Field (U a)]
    (test : NoInvertedClasses q j) (f : ∀ a, E →+* U a)
    (units : ∀ u, (∀ a, powerMap q (f a) (relativeClass q j u) = 1) → relativeClass q j u = 1)
    (x : Eˣ) (good : Admissible q j x) :
    (∀ a, powerMap q (f a) (powerClass q x) = 1) → powerClass q x = 1 := by
  obtain ⟨u,hu⟩ := relative_representative j test x good
  rw [hu]
  exact units u

section Cyclotomic
variable [NeZero p] [IsCyclotomicExtension {p*q} ℚ E]
  {ξ : E} (hξ : IsPrimitiveRoot ξ q) (fix : j ξ = ξ)
  (odd : Odd p) (cop : q.Coprime p)

include hξ fix odd cop

/-- The q-part of the torsion is fixed by j. Thus relative torsion has
order prime to q. -/
theorem relative_torsion (u : Units.torsion E) : relativeClass q j (u : (𝓞 E)ˣ) = 1 := by
  have torsion : (u.val:E)^((2*p)*q) = 1 := by
    have h := Units.pow_torsionOrder_eq_one E u.property
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p*q),
      ite_eq_right (Nat.not_even_iff_odd.mpr (odd.mul (Fact.out : Odd q))), ← mul_assoc] at h
    have eq := congrArg (fun v : (𝓞 E)ˣ => (v:E)) h
    simpa only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] using eq
  have fixed : j ((u.val:E)^(2*p)) = (u.val:E)^(2*p) := by
    obtain ⟨n,_,hn⟩ := hξ.eq_pow_of_pow_eq_one
      (show ((u.val:E)^(2*p))^q = 1 by rw [← pow_mul, torsion])
    rw [← hn, map_pow, fix]
  have ht : (relative j u.val)^(2*p) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, relative_val, div_pow, ← map_pow j, fixed,
      div_self (pow_ne_zero _ (Units.coe_ne_zero u.val)), Units.val_one]
  have gcd : q.Coprime (2*p) := Nat.coprime_mul_iff_right.mpr
    ⟨(Fact.out : Odd q).coprime_two_right, cop⟩
  rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← gcd]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (VariableKernel.classes_exponent _))
    (orderOf_dvd_of_pow_eq_one (by
      change powerClass q (relative j u.val) ^ (2*p) = 1
      rw [← map_pow, ht, map_one]))

variable [IsCMField E]
local notation "cc" => IsCMField.complexConj E

theorem relative_conjugate (u : (𝓞 E)ˣ) :
    powerMap q (cc).toRingHom (relativeClass q j u) = relativeClass q j u := by
  have commute (a : E) : cc (j a) = j (cc a) := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [IsCMField.complexEmbedding_complexConj]
    exact (IsCMField.complexEmbedding_complexConj E (φ.comp j.toRingHom) a).symm
  have eq : Units.map (cc).toRingHom.toMonoidHom (relative j u) =
      relative j (IsCMField.unitsComplexConj E u) := by
    apply Units.ext
    change cc (relative j u : E) = _
    rw [relative_val, relative_val, map_div₀, commute]
    rfl
  have h := relative_torsion j hξ fix odd cop (IsCMField.unitsMulComplexConjInv E u)
  change relativeClass q j (u * (IsCMField.unitsComplexConj E u)⁻¹) = 1 at h
  rw [map_mul, map_inv, ← div_eq_mul_inv, div_eq_one] at h
  change powerClass q (Units.map (cc).toRingHom.toMonoidHom (relative j u)) = _
  rw [eq]
  exact h.symm

theorem conjugate_fixed_class (test : NoInvertedClasses q j) (x : Eˣ)
    (good : Admissible q j x) :
    powerMap q (cc).toRingHom (powerClass q x) = powerClass q x := by
  obtain ⟨u,hu⟩ := relative_representative j test x good
  rw [hu, relative_conjugate j hξ fix odd cop]

theorem inverted {U : Type*} [Field U] (test : NoInvertedClasses q j)
    (f : E →+* U) (H : U →+* U) (compat : ∀ x, H (f x) = f (cc (j x)))
    (x : Eˣ) (good : Admissible q j x) :
    powerMap q H (powerMap q f (powerClass q x)) = (powerMap q f (powerClass q x))⁻¹ :=
  VariableExclusion.inverse_of_conjugate_fixed j (cc).toRingHom f H compat x good.1
    (conjugate_fixed_class j hξ fix odd cop test x good)

end Cyclotomic

#print axioms unit_representative
#print axioms relative_representative
#print axioms detect_class
#print axioms detect_family
#print axioms relative_torsion
#print axioms conjugate_fixed_class
#print axioms inverted

end
end Proofs.Beal.VariableDetection
