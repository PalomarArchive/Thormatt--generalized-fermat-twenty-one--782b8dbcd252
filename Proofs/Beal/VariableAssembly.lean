module

public import Proofs.Beal.VariableFields
public import Proofs.Beal.VariableAmbient
public import Proofs.Beal.VariableFamily
import Mathlib.Tactic

/-! # Specializing the cyclotomic tower at q

The embedding maps the p-th root to the Teichmüller lift and the q-th
root to the tame generator. On the p-field of the real descent we take
the q-th power of the first root. The integral power basis then shows
that the real integers land in the fixed Witt ring.
-/

@[expose] public section
namespace Proofs.Beal.VariableAssembly

open NumberField VariableWitt VariableAmbient VariableDescent VariableDetection
open VariableLocalization VariableRealFactor VariableSubstitution VariableCusp
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L} {j : L →+* L}
variable (h : q < p) (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹)

/-- The embedding of the full cyclotomic field in the local field. -/
def f : E →+* T q L :=
  VariableFields.mapPair E h (VariableFields.z_primitive E h) (VariableFields.xi_primitive E h)
    (Z_primitive q hw) (ξ_primitive q L)

theorem f_z : f E h hw (VariableFields.z E h) = Z q w :=
  VariableFields.mapPair_p E h _ _ _ _

theorem f_xi : f E h hw (VariableFields.xi E h) = ξ q L :=
  VariableFields.mapPair_q E h _ _ _ _

include hneg in
theorem J_f (x : E) : J q j (f E h hw x) = f E h hw (VariableFields.j E h x) := by
  let z := VariableFields.z E h
  let t := VariableFields.xi E h
  have hz := VariableFields.z_primitive E h
  have ht := VariableFields.xi_primitive E h
  have ht' := VariableFields.product_primitive E h hz ht
  have he : ((J q j).comp (f E h hw)).toRatAlgHom =
      ((f E h hw).comp (VariableFields.j E h).toRingHom).toRatAlgHom := by
    apply (ht'.powerBasis ℚ).algHom_ext
    rw [ht'.powerBasis_gen ℚ]
    change J q j (f E h hw (z*t)) = f E h hw (VariableFields.j E h (z*t))
    dsimp only [z,t]
    rw [map_mul,map_mul,map_mul,VariableFields.j_z E h hz.pow_eq_one,
      VariableFields.j_xi E h ht.pow_eq_one,map_mul,map_inv₀,f_z,f_xi,
      J_Z q j (hw.ne_zero hp.out.ne_zero) hneg,J_ξ]
  exact DFunLike.congr_fun he x

def baseMap : VariableFields.k E h →+* k q j :=
  ((f E h hw).comp (algebraMap (VariableFields.k E h) E)).codRestrict (base q j) (by
    intro a
    rw [mem_base,RingHom.comp_apply,J_f E h hw hneg,VariableFields.fixed])

theorem baseMap_apply (a : VariableFields.k E h) :
    algebraMap (k q j) (T q L) (baseMap E h hw hneg a) =
      f E h hw (algebraMap (VariableFields.k E h) E a) := rfl

section Setup

variable [IsCMField E]

theorem H_f (x : E) :
    H q L (f E h hw x) = f E h hw (IsCMField.complexConj E (VariableFields.j E h x)) := by
  apply VariableFields.compatibility E h (VariableFields.z_primitive E h)
    (VariableFields.xi_primitive E h)
  · rw [f_z,H_Z]
  · rw [f_xi,H_ξ]

/-- The relative unit test in the chosen embedding. -/
def LocalUnits : Prop :=
  ∀ u, powerMap q (f E h hw) (relativeClass q (VariableFields.j E h) u) = 1 →
    relativeClass q (VariableFields.j E h) u = 1

def setup (ho : Odd q) (minus : NoInvertedClasses q (VariableFields.j E h))
    (units : LocalUnits E h hw) : Setup p q (VariableFields.k E h) E (k q j) (T q L) :=
  VariableFields.setup E h ho (baseMap E h hw hneg) (f E h hw) rfl
    (H q L) (H_f E h hw) minus units

end Setup

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p)

/-- The root used for the trace parameter is ζ^q. -/
theorem root : IsPrimitiveRoot ((VariableFields.z E h)^q) p :=
  (VariableFields.z_primitive E h).pow_of_coprime q
    ((Nat.coprime_primes hq.out hp.out).mpr h.ne)

def real : F B →+* VariableFields.k E h := VariableFields.realMap E h hv (root E h)

def embed : B →+* E := VariableFields.embed E hv (root E h)

theorem real_compat (a : F B) :
    algebraMap (VariableFields.k E h) E (real E h hv a) =
      embed E h hv (algebraMap (F B) B a) := rfl

omit [IsCMField B] in
theorem f_embed : f E h hw (embed E h hv v) = (Z q w)^q := by
  rw [embed,VariableFields.embed_root,map_pow,f_z]

private theorem mapped {X Y S : Type*} [CommRing X] [CommRing Y] [CommRing S]
    (φ : X →+* S) (ψ : Y →+* S) {x : X} {y : Y} (e : φ x = ψ y) (P : Polynomial ℤ) :
    φ (Polynomial.aeval x P) = ψ (Polynomial.aeval y P) := by
  change φ.toIntAlgHom (Polynomial.aeval x P) = ψ.toIntAlgHom (Polynomial.aeval y P)
  have he : φ.toIntAlgHom x = ψ.toIntAlgHom y := e
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, he]

omit [IsCMField B] in
theorem integers (a : 𝓞 B) :
    ∃ x : W q L, incl q L x = f E h hw (embed E h hv (a : B)) := by
  obtain ⟨P,hP⟩ := hv.integralPowerBasis.exists_eq_aeval' a
  rw [hv.integralPowerBasis_gen] at hP
  let φ := ((f E h hw).comp ((embed E h hv).comp (algebraMap (𝓞 B) B)))
  let ψ := incl q L
  have he : ψ ((liftRoot q w)^q) = φ hv.toInteger := by
    change incl q L ((liftRoot q w)^q) = f E h hw (embed E h hv v)
    rw [map_pow,f_embed]
    rfl
  refine ⟨Polynomial.aeval ((liftRoot q w)^q) P,?_⟩
  change ψ (Polynomial.aeval _ P) = φ a
  rw [hP]
  exact mapped ψ φ he P

/-- All real integers specialize to the fixed Witt ring. -/
theorem real_integers (a : O B) :
    ∃ r : R q j, ι q j r = baseMap E h hw hneg (real E h hv (a : F B)) := by
  let b := algebraMap (O B) (𝓞 B) a
  obtain ⟨x,hx⟩ := integers E h hw hv b
  have he : incl q L x =
      algebraMap (k q j) (T q L) (baseMap E h hw hneg (real E h hv (a : F B))) := hx
  have hf : integerFrob q j x = x := by
    apply incl_injective q L
    rw [← J_incl,he,VariableAmbient.fixed]
  obtain ⟨r,hr⟩ := lift_range q j x hf
  refine ⟨r,?_⟩
  apply (algebraMap (k q j) (T q L)).injective
  rw [square,hr,he]

def localReal : O B →+* R q j where
  toFun a := (real_integers E h hw hneg hv a).choose
  map_zero' := by
    apply ι_injective q j
    rw [(real_integers E h hw hneg hv 0).choose_spec]
    simp
  map_one' := by
    apply ι_injective q j
    rw [(real_integers E h hw hneg hv 1).choose_spec]
    simp
  map_add' a b := by
    apply ι_injective q j
    rw [map_add,(real_integers E h hw hneg hv _).choose_spec,
      (real_integers E h hw hneg hv _).choose_spec,(real_integers E h hw hneg hv _).choose_spec]
    simp
  map_mul' a b := by
    apply ι_injective q j
    rw [map_mul,(real_integers E h hw hneg hv _).choose_spec,
      (real_integers E h hw hneg hv _).choose_spec,(real_integers E h hw hneg hv _).choose_spec]
    simp

theorem integral (a : O B) :
    baseMap E h hw hneg (real E h hv (a : F B)) = ι q j (localReal E h hw hneg hv a) :=
  (real_integers E h hw hneg hv a).choose_spec.symm

theorem delta_image : incl q L (lift q j (localReal E h hw hneg hv (delta hv))) =
    2 - ((Z q w)^q + ((Z q w)^q)⁻¹) := by
  rw [← square,← integral,baseMap_apply,real_compat]
  change f E h hw (embed E h hv (algebraMap (F B) B (D hv))) = _
  rw [map_D,map_sub,map_ofNat,map_add,map_inv₀,map_sub,map_ofNat,map_add,map_inv₀,f_embed]

/-- Reduction of the integral branch parameter. -/
theorem delta_residue :
    (π q j (localReal E h hw hneg hv (delta hv)) : L) = 2 - (w^q+(w^q)⁻¹) := by
  let d := localReal E h hw hneg hv (delta hv)
  have hz := Z_primitive q hw
  have ht := hz.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr h.ne)
  have hi : ((Z q w)^q)⁻¹ = ((Z q w)^q)^(p-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',Nat.sub_add_cancel hp.out.one_le,ht.pow_eq_one]
  have hd : lift q j d = 2-((liftRoot q w)^q+((liftRoot q w)^q)^(p-1)) := by
    apply incl_injective q L
    rw [show incl q L (lift q j d) = _ from delta_image E h hw hneg hv,
      map_sub,map_ofNat,map_add,map_pow,map_pow,map_pow,hi]
    rfl
  have hr := congrArg (ρ q L) hd
  rw [compat,map_sub,map_ofNat,map_add,map_pow,map_pow,map_pow,residue_liftRoot] at hr
  have hi' : (w^q)⁻¹ = (w^q)^(p-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',Nat.sub_add_cancel hp.out.one_le,
      (hw.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr h.ne)).pow_eq_one]
  rw [hi']
  exact hr

variable [IsCMField E]

def place (ho : Odd q) (minus : NoInvertedClasses q (VariableFields.j E h))
    (units : LocalUnits E h hw) :
    Place hv (setup E h hw hneg ho minus units) (R q j) (W q L) (U q L) where
  embed := embed E h hv
  real := real E h hv
  comm := real_compat E h hv
  conj := VariableFields.embed_conj E h hv (root E h)
  ι := ι q j
  inject := ι_injective q j
  localReal := localReal E h hw hneg hv
  integral := integral E h hw hneg hv
  cop := VariableAmbient.degree_coprime q L
  fix := H_incl q

variable (ho : Odd q) (minus : NoInvertedClasses q (VariableFields.j E h))
    (units : LocalUnits E h hw)

/-- The signed value in the local field at each of the three scales. -/
theorem sign (br : Branch) :
    f E h hw ((place E h hw hneg hv ho minus units).beta br) =
      br.scale p q (2-((Z q w)^q+((Z q w)^q)⁻¹)) * ((1+(Z q w)^q)/(1-(Z q w)^q)) := by
  have he : f E h hw (embed E h hv (algebraMap (F B) B (D hv))) =
      2 - ((Z q w)^q + ((Z q w)^q)⁻¹) := by
    rw [map_D,map_sub,map_ofNat,map_add,map_inv₀,map_sub,map_ofNat,map_add,map_inv₀,f_embed]
  change f E h hw (algebraMap (VariableFields.k E h) E
      (real E h hv (br.scale p q (D hv))) * ((1+embed E h hv v)/(1-embed E h hv v))) = _
  rw [real_compat,map_mul,map_div₀,map_add,map_sub,map_one,f_embed]
  cases br <;> simp only [Branch.scale,map_div₀,map_pow,map_mul,map_ofNat,map_natCast,he]

#print axioms J_f
#print axioms H_f
#print axioms setup
#print axioms f_embed
#print axioms real_integers
#print axioms integral
#print axioms delta_residue
#print axioms place
#print axioms sign

end
end Proofs.Beal.VariableAssembly
