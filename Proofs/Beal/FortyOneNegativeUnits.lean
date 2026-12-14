module

public import Proofs.Beal.FortyOneIntegral
public import Proofs.Beal.FortyOneOrbitUnits
import Mathlib.Tactic

/-! # Localization of the negative unit classes at conductor 287

Transport the corrected orbit to a cyclotomic field with chosen roots z
and ξ. Taking the quotient by the involution inverting z cancels the
correction and leaves sixty ratios modulo seventh powers. Their images
are independent in the field obtained by adjoining ξ to the unramified
Witt fraction field.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneNegativeUnits

open NumberField Finset
open FortyOneOrbitUnits (Conductor H place U O generator generator_primitive realFactor
  basisUnit basisWord torsionGen representatives)
open FortyOneIntegral (Ambient)
noncomputable section
set_option maxRecDepth 6000

private abbrev Index := Fin 20 → Fin 3 → ℕ
variable {E : Type*} [Field E]

private def ratio (z ξ : E) (a : Fin 20) (b : Fin 3) :=
  (1-z^(a.val+1)*ξ^(b.val+1)) / (1-(z^(a.val+1))⁻¹*ξ^(b.val+1))

private def word (z ξ : E) (e : Index) :=
  ∏ a, ∏ b, ratio z ξ a b ^ e a b

private theorem word_add (z ξ : E) (e f : Index) :
    word z ξ (e+f) = word z ξ e * word z ξ f := by
  simp only [word, Pi.add_apply, pow_add, prod_mul_distrib]

private def generated (z ξ : E) : Submonoid E where
  carrier := {x | ∃ w : E, ∃ e : Index, x = w^7 * word z ξ e}
  one_mem' := ⟨1,0, by simp [word]⟩
  mul_mem' := by
    rintro _ _ ⟨v,e,rfl⟩ ⟨w,f,rfl⟩
    exact ⟨v*w,e+f, by rw [word_add, mul_pow, mul_mul_mul_comm]⟩

private theorem seventh (z ξ x : E) : x^7 ∈ generated z ξ := ⟨x,0,by simp [word]⟩

private theorem inverse {z ξ x : E} (hx : x ∈ generated z ξ) : x⁻¹ ∈ generated z ξ := by
  have eq : x⁻¹ = x^6 * (x⁻¹)^7 := by
    by_cases h : x = 0
    · simp [h]
    field_simp
  rw [eq]
  exact (generated z ξ).mul_mem ((generated z ξ).pow_mem hx 6) (seventh _ _ _)

private theorem single (z ξ : E) (a : Fin 20) (b : Fin 3) : ratio z ξ a b ∈ generated z ξ := by
  refine ⟨1, fun i k => if i=a then (if k=b then 1 else 0) else 0, ?_⟩
  simp [word, apply_ite]

private theorem normalize {z ξ x : E} (hx : x ∈ generated z ξ) :
    ∃ w : E, ∃ e : Fin 20 → Fin 3 → ZMod 7, x = w^7 * word z ξ (fun a b => (e a b).val) := by
  obtain ⟨v,f,rfl⟩ := hx
  let g : Index := fun a b => f a b / 7
  let e : Fin 20 → Fin 3 → ZMod 7 := fun a b => f a b
  have split : f = (fun a b => g a b * 7 : Index) + (fun a b => (e a b).val : Index) := by
    funext a b
    simp only [g,e,Pi.add_apply,ZMod.val_natCast]
    omega
  have powers : word z ξ (fun a b => g a b * 7) = (word z ξ g)^7 := by
    simp only [word, pow_mul, prod_pow]
  refine ⟨v * word z ξ g, e, ?_⟩
  conv_lhs => rw [split, word_add, powers]
  rw [mul_pow, mul_assoc]

private theorem denominator (a : Fin 20) (b : Fin 3) :
    1 - (FortyOneIntegral.z^(a.val+1))⁻¹ * FortyOneIntegral.xi^(b.val+1) ≠ 0 := by
  open FortyOneIntegral in
    intro h
    have eq := congrArg (fun x : Ambient => x^7) (sub_eq_zero.mp h)
    simp only [one_pow, mul_pow, pow_right_comm xi _ 7, xi_primitive.pow_eq_one, mul_one,
      inv_pow, ← pow_mul] at eq
    have div := z_primitive.dvd_of_pow_eq_one _ (inv_eq_one.mp eq.symm)
    omega

private theorem word_detect {z ξ : E} (ι : E →+* Ambient)
    (iz : ι z = FortyOneIntegral.z) (ix : ι ξ = FortyOneIntegral.xi)
    (e : Fin 20 → Fin 3 → ZMod 7) {y : Ambient}
    (h : ι (word z ξ (fun a b => (e a b).val)) = y^7) : e = 0 := by
  simp only [word, ratio, map_prod, map_pow, map_div₀, map_sub, map_one, map_mul, map_inv₀, iz, ix,
    div_pow, prod_div_distrib] at h
  apply FortyOneIntegral.independent e (y:=y)
  apply (div_eq_iff ?_).mp h
  exact prod_ne_zero_iff.mpr fun a _ => prod_ne_zero_iff.mpr fun b _ =>
    pow_ne_zero _ (denominator a b)

private theorem local_test {z ξ x : E} (ι : E →+* Ambient)
    (iz : ι z = FortyOneIntegral.z) (ix : ι ξ = FortyOneIntegral.xi)
    (hx : x ∈ generated z ξ) (h : ∃ y, ι x = y^7) : ∃ w : E, x = w^7 := by
  obtain ⟨w,e,rfl⟩ := normalize hx
  obtain ⟨y,h⟩ := h
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  rw [map_mul, map_pow] at h
  have eq : e = 0 := by
    apply word_detect ι iz ix e (y:=y / ι w)
    rw [div_pow, eq_div_iff (pow_ne_zero _ ((map_ne_zero ι).mpr hw)), mul_comm]
    exact h
  exact ⟨w, by simp [eq, word]⟩

theorem product_primitive {z ξ : E} (hz : IsPrimitiveRoot z 41) (hx : IsPrimitiveRoot ξ 7) :
    IsPrimitiveRoot (z * ξ) 287 := by
  have cop : (orderOf z).Coprime (orderOf ξ) := by
    rw [←hz.eq_orderOf, ←hx.eq_orderOf]
    decide
  have order := (Commute.all z ξ).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [←hz.eq_orderOf, ←hx.eq_orderOf] at order
  simpa only [order] using IsPrimitiveRoot.orderOf (z * ξ)

private def param (a : Fin 20) (b : Fin 3) : Conductor :=
  (a.val+1 : ℕ) * (42:Conductor) + (b.val+1 : ℕ) * (246:Conductor)

private theorem covers : ∀ h : H, ∃ a : Fin 20, ∃ b : Fin 3,
    let k := param a b
    place h = k ∨ place h = -k ∨ place h = 204*k ∨ place h = -(204*k) := by
  decide +kernel

private def root (z ξ : E) (k : Conductor) := (z*ξ)^k.val
private def W (x : E) := (1-x)*(1+x^41) * ((1-x⁻¹)*(1+(x⁻¹)^41))

private theorem one_plus {x : E} (h : x^7 = 1) [CharZero E] : 1+x ≠ 0 := by
  intro eq
  rw [show x = -1 by linear_combination eq] at h
  norm_num at h

/-- The correction is fixed when the 41-component is inverted.
The remaining root of unity is a seventh power since 7 · 29 ≡ −2 mod 41. -/
private theorem cancel_correction [CharZero E] {s t : E} (hs : s^41 = 1) (ht : t^7 = 1) :
    W (s*t) / W (s⁻¹*t) = ((1-s*t)/(1-s⁻¹*t))^2 * (s^29)^7 := by
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  have tn : t ≠ 0 := by rintro rfl; simp at ht
  have ht' : (t^41)^7 = 1 := by rw [pow_right_comm, ht, one_pow]
  have corr : (1+t^41)*(1+(t^41)⁻¹) ≠ 0 :=
    mul_ne_zero (one_plus ht') (one_plus (by rw [inv_pow, ht', inv_one]))
  have expand (r : E) (hr : r^41 = 1) :
      W (r*t) = ((1-r*t)*(1-(r*t)⁻¹)) * ((1+t^41)*(1+(t^41)⁻¹)) := by
    rw [W, inv_pow, mul_pow, hr, one_mul]
    ring
  have identity (x : E) (hx : x ≠ 0) : (1-x)*(1-x⁻¹) = -(1-x)^2 / x := by
    field_simp
    ring
  have cancel : (s^29)^7 = (s^2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_mul, ←pow_add, show 29*7+2=41*5 by decide, pow_mul, hs, one_pow]
  rw [expand _ hs, expand _ (by rw [inv_pow, hs, inv_one]), mul_div_mul_right _ _ corr,
    identity _ (mul_ne_zero sn tn), identity _ (mul_ne_zero (inv_ne_zero sn) tn),
    div_div_div_comm, neg_div_neg_eq, ← div_pow, mul_div_mul_right _ _ tn, div_inv_eq_mul,
    ← pow_two, cancel, div_eq_mul_inv]

section Orbit
variable {z ξ : E} (hz : IsPrimitiveRoot z 41) (hx : IsPrimitiveRoot ξ 7)

include hz hx in
private theorem root_add (a b : Conductor) :
    root z ξ (a+b) = root z ξ a * root z ξ b := by
  simp only [root, ZMod.val_add, ← pow_eq_pow_mod _ (product_primitive hz hx).pow_eq_one, pow_add]

include hz hx in
private theorem root_neg (a : Conductor) : root z ξ (-a) = (root z ξ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←root_add hz hx, neg_add_cancel]
  simp [root]

include hz hx in
private theorem root_mul (n : ℕ) (a : Conductor) :
    root z ξ ((n:Conductor)*a) = root z ξ a ^ n := by
  induction n with
  | zero => simp [root]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, root_add hz hx, ih, pow_succ]

include hz hx in
private theorem root_param (a : Fin 20) (b : Fin 3) :
    root z ξ (param a b) = z^(a.val+1) * ξ^(b.val+1) := by
  have first : root z ξ 42 = z := by
    change (z*ξ)^42=z
    rw [mul_pow, show 42=41+1 by decide, pow_succ, hz.pow_eq_one,
      show 41+1=7*6 by decide, pow_mul, hx.pow_eq_one, one_pow, one_mul, mul_one]
  have second : root z ξ 246 = ξ := by
    change (z*ξ)^246=ξ
    rw [mul_pow, show 246=41*6 by decide, pow_mul, hz.pow_eq_one,
      show 41*6=7*35+1 by decide, pow_succ ξ, pow_mul, hx.pow_eq_one, one_pow, one_pow, one_mul, one_mul]
  rw [param, root_add hz hx, root_mul hz hx, root_mul hz hx, first, second]

include hz hx in
private theorem root_j (a : Conductor) :
    root z ξ (204*a) = (z⁻¹*ξ)^a.val := by
  have eq : (z*ξ)^204 = z⁻¹ * ξ := by
    have first : z^204 = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ, show 204+1=41*5 by decide, pow_mul, hz.pow_eq_one, one_pow]
    rw [mul_pow, first, show 204=7*29+1 by decide, pow_succ, pow_mul, hx.pow_eq_one,
      one_pow, one_mul]
  rw [show (204:Conductor)=(204:ℕ) by rfl, root_mul hz hx]
  rw [root, pow_right_comm, eq]

private def covered (z ξ : E) (a : Conductor) : Prop :=
  W (root z ξ a) / W (root z ξ (204*a)) ∈ generated z ξ

include hz hx in
private theorem covered_param [CharZero E] (a : Fin 20) (b : Fin 3) :
    covered z ξ (param a b) := by
  have conj : root z ξ (204 * param a b) = (z^(a.val+1))⁻¹ * ξ^(b.val+1) := by
    rw [root_j hz hx, ← show root z⁻¹ ξ (param a b) = (z⁻¹*ξ)^(param a b).val from rfl,
      root_param hz.inv hx, inv_pow]
  have hs : (z^(a.val+1))^41 = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
  have ht : (ξ^(b.val+1))^7 = 1 := by rw [pow_right_comm, hx.pow_eq_one, one_pow]
  rw [covered, conj, root_param hz hx, cancel_correction hs ht]
  exact (generated z ξ).mul_mem ((generated z ξ).pow_mem (single z ξ a b) 2) (seventh _ _ _)

include hz hx in
private theorem covered_neg {a : Conductor} (h : covered z ξ a) : covered z ξ (-a) := by
  have neg (x : E) : W x⁻¹ = W x := by rw [W, W, inv_inv, mul_comm]
  rwa [covered, mul_neg, root_neg hz hx, root_neg hz hx, neg, neg]

private theorem covered_j {a : Conductor} (h : covered z ξ a) : covered z ξ (204*a) := by
  have jj : (204:Conductor)*(204*a) = a := by
    rw [←mul_assoc, show (204:Conductor)*204 = 1 by decide, one_mul]
  rw [covered, jj, ←inv_div]
  exact inverse h

include hz hx in
private theorem orbit_covered [CharZero E] (i : H) : covered z ξ (place i) := by
  obtain ⟨a,b,h⟩ := covers i
  have ok := covered_param hz hx a b
  rcases h with h|h|h|h
  · exact h ▸ ok
  · exact h ▸ covered_neg hz hx ok
  · exact h ▸ covered_j ok
  · exact h ▸ covered_neg hz hx (covered_j ok)

end Orbit

private abbrev Model := FortyOneOrbitUnits.E
private local instance : IsCyclotomicExtension {287} ℚ Model :=
  CyclotomicField.isCyclotomicExtension 287 ℚ

variable [NumberField E]

private theorem model_equiv [IsCyclotomicExtension {287} ℚ E] {w : E}
    (hw : IsPrimitiveRoot w 287) :
    ∃ f : Model ≃ₐ[ℚ] E, f generator = w := by
  let p := generator_primitive.powerBasis ℚ
  let q := hw.powerBasis ℚ
  have eq : minpoly ℚ p.gen = minpoly ℚ q.gen := by
    have irr := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 287)
    simp only [p, q, IsPrimitiveRoot.powerBasis_gen]
    exact (generator_primitive.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
      (hw.minpoly_eq_cyclotomic_of_irreducible irr)
  exact ⟨p.equivOfMinpoly q eq, p.equivOfMinpoly_gen q eq⟩

private def embed (f : Model ≃ₐ[ℚ] E) : U →* E :=
  f.toRingHom.toMonoidHom.comp ((algebraMap O Model).toMonoidHom.comp (Units.coeHom O))

private def relative (j : E ≃ₐ[ℚ] E) : E →* E where
  toFun x := x / j x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, mul_div_mul_comm]

section Transport
variable {z ξ : E} (hz : IsPrimitiveRoot z 41) (hx : IsPrimitiveRoot ξ 7)
variable (f : FortyOneOrbitUnits.E ≃ₐ[ℚ] E) (hf : f generator = z*ξ)
variable (j : E ≃ₐ[ℚ] E) (jz : j z = z⁻¹) (jx : j ξ = ξ)

include hz hx hf in
private theorem embed_real (i : H) : embed f (realFactor i) = W (root z ξ (place i)) := by
  change f (algebraMap O Model (realFactor i : O)) = _
  simp only [realFactor, Units.val_mul, FortyOneOrbitUnits.factor_val, map_mul, map_sub,
    map_one, map_add, map_pow]
  rw [show algebraMap O Model FortyOneOrbitUnits.gen = generator from rfl, hf]
  rw [W, ←root_neg hz hx]
  rfl

include hz hx hf jz jx in
private theorem real_generated (i : H) :
    relative j (embed f (realFactor i)) ∈ generated z ξ := by
  have jroot : j (root z ξ (place i)) = root z ξ (204 * place i) := by
    rw [root_j hz hx, root, map_pow, map_mul, jz, jx]
  have jw : j (W (root z ξ (place i))) = W (root z ξ (204 * place i)) := by
    simp only [W, map_mul, map_sub, map_add, map_inv₀, map_one, map_pow, jroot]
  rw [embed_real hz hx f hf i]
  change W _ / j (W _) ∈ _
  rw [jw]
  exact orbit_covered hz hx i

include hz hx hf jz jx in
private theorem torsion_generated :
    relative j (embed f torsionGen) ∈ generated z ξ := by
  have val : embed f torsionGen = z*ξ := by
    change f (algebraMap O Model (torsionGen : O)) = _
    rw [torsionGen, IsUnit.unit_spec]
    exact hf
  rw [val]
  change (z*ξ) / j (z*ξ) ∈ _
  rw [map_mul, jz, jx, mul_div_mul_right _ _ (hx.ne_zero (by decide)), div_inv_eq_mul, ←pow_two]
  have power : z^2 = (z^12)^7 := by
    rw [←pow_mul, show 12*7=41*2+2 by decide, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  rw [power]
  exact seventh _ _ _

include hz hx hf jz jx in
private theorem all_generated (u : U) : relative j (embed f u) ∈ generated z ξ := by
  obtain ⟨x,w,eq⟩ := representatives u
  rw [eq, map_mul, map_mul, map_pow, map_pow]
  apply (generated z ξ).mul_mem _ (seventh _ _ _)
  rw [basisWord, map_prod, map_prod]
  apply (generated z ξ).prod_mem
  intro i _
  rw [map_pow, map_pow]
  apply (generated z ξ).pow_mem
  rw [basisUnit]
  split
  · exact torsion_generated hz hx f hf j jz jx
  · exact real_generated hz hx f hf j jz jx i

end Transport

/-- A quotient of a global unit by its j-conjugate which becomes a seventh
power in the local field is already a seventh power in the number field. -/
theorem unit_principle [IsCyclotomicExtension {287} ℚ E] {z ξ : E}
    (hz : IsPrimitiveRoot z 41) (hx : IsPrimitiveRoot ξ 7)
    (j : E ≃ₐ[ℚ] E) (jz : j z = z⁻¹) (jx : j ξ = ξ)
    (ι : E →+* Ambient) (iz : ι z = FortyOneIntegral.z) (ix : ι ξ = FortyOneIntegral.xi)
    (u : (𝓞 E)ˣ) (h : ∃ y, ι ((u : E) / j (u : E)) = y^7) :
    ∃ w : E, (u : E) / j (u : E) = w^7 := by
  obtain ⟨f,hf⟩ := model_equiv (product_primitive hz hx)
  let v : U := Units.map
    (RingOfIntegers.mapRingEquiv f.toRingEquiv).symm.toRingHom.toMonoidHom u
  have eq : embed f v = (u : E) := f.apply_symm_apply _
  have gen := all_generated hz hx f hf j jz jx v
  rw [eq] at gen
  exact local_test ι iz ix gen h

#print axioms product_primitive
#print axioms unit_principle

end
end Proofs.Beal.FortyOneNegativeUnits
