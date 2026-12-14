module

public import Proofs.Beal.Variable1379Units
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! # Infinite places of the tame field of conductor 1379

Real exponent classes are parametrized by powers of 380. The other
two coordinates are the Sylow action and complex conjugation.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Places

open NumberField Variable1379Field Variable1379Orbit Variable1379Norm Variable1379Units
open IsCyclotomicExtension.Rat
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

abbrev Labels := H × ZMod 49 × ZMod 2
def encode : Labels →+ Additive G where
  toFun t := Additive.ofMul (place t.1 * step^t.2.1.val * (-1:G)^t.2.2.val)
  map_zero' := by rfl
  map_add' t u := by
    have step_add (a b : ZMod 49) : step^(a+b).val = step^a.val * step^b.val := by
      rw [ZMod.val_add, ←pow_eq_pow_mod _ (by decide : step^49 = 1),pow_add]
    have sign_add (a b : ZMod 2) : (-1:G)^(a+b).val = (-1)^a.val * (-1)^b.val := by
      rw [ZMod.val_add, ←pow_eq_pow_mod _ (by decide : (-1:G)^2 = 1),pow_add]
    simp only [Prod.fst_add, Prod.snd_add, place_add, step_add, sign_add]
    apply Additive.toMul.injective
    simp only [toMul_ofMul, toMul_add]
    ac_rfl

theorem encode_bijective : Function.Bijective encode := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    exact (show ∀ t : Labels, encode t = 0 → t = 0 by decide +kernel)
  · rw [Fintype.card_additive, ZMod.card_units_eq_totient]
    simp [Labels,H,show Nat.totient 1379 = 1176 by decide]

def labelEquiv : Labels ≃ G :=
  (Equiv.ofBijective encode encode_bijective).trans Additive.toMul

theorem label_eq (t : Labels) :
    labelEquiv t = place t.1 * step^t.2.1.val * (-1:G)^t.2.2.val := rfl

def exponent_class (g : G) : H := (labelEquiv.symm g).1

theorem class_mul (g b : G) :
    exponent_class (g*b) = exponent_class g + exponent_class b := by
  obtain ⟨t,rfl⟩ := labelEquiv.surjective g
  obtain ⟨u,rfl⟩ := labelEquiv.surjective b
  have he : labelEquiv t * labelEquiv u = labelEquiv (t+u) :=
    congrArg Additive.toMul (encode.map_add t u).symm
  simp only [exponent_class,he,Equiv.symm_apply_apply, Prod.fst_add]

theorem class_one : exponent_class 1 = 0 := by
  have he : labelEquiv 0 = 1 := rfl
  rw [←he, exponent_class, Equiv.symm_apply_apply]
  rfl

theorem class_step : exponent_class step = 0 := by
  have he : labelEquiv (0,1,0) = step := by rw [label_eq]; decide
  rw [←he, exponent_class, Equiv.symm_apply_apply]

theorem class_sign : exponent_class (-1) = 0 := by
  have he : labelEquiv (0,0,1) = -1 := by rw [label_eq]; decide
  rw [←he, exponent_class, Equiv.symm_apply_apply]

theorem rep_class (x : H) : exponent_class (place x) = x := by
  have he : labelEquiv (x,0,0) = place x := by
    change place x * step^0 * (-1:G)^0 = _
    rw [pow_zero, pow_zero, mul_one, mul_one]
  rw [←he, exponent_class, Equiv.symm_apply_apply]

theorem represent (g : G) :
    ∃ i : ZMod 49, ∃ b : ZMod 2, g = place (exponent_class g) * step^i.val * (-1:G)^b.val := by
  obtain ⟨t,rfl⟩ := labelEquiv.surjective g
  exact ⟨t.2.1,t.2.2,by rw [exponent_class,Equiv.symm_apply_apply]; rfl⟩

def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / 1379)
theorem root_primitive : IsPrimitiveRoot root 1379 := Complex.isPrimitiveRoot_exp 1379 (by decide)
def phase (a : ZMod 1379) : ℂ := root^a.val

theorem phase_conjugate (a : ZMod 1379) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  have add (a b : ZMod 1379) : phase (a+b) = phase a * phase b := by
    rw [phase,ZMod.val_add,←pow_eq_pow_mod _ root_primitive.pow_eq_one,pow_add]
    rfl
  have inv : phase (-a) = (phase a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←add,neg_add_cancel]
    simp [phase]
  rw [inv,Complex.inv_eq_conj]
  simp [phase,norm_pow,Complex.norm_eq_one_of_pow_eq_one root_primitive.pow_eq_one (by decide)]

def baseEmb : E →ₐ[ℚ] ℂ :=
  (prim.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
    ⟨root,(mem_primitiveRoots (by decide : 0<1379)).mpr root_primitive⟩

theorem base_root : baseEmb ζ = root := by
  let e := prim.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (by decide))
  exact congrArg Subtype.val (e.apply_symm_apply _)

abbrev aut := (galEquivZMod 1379 E).symm
def upper (a : G) : E →ₐ[ℚ] ℂ := baseEmb.comp (aut a).toAlgHom
def embedding (a : G) : K →+* ℂ := (upper a).toRingHom.comp (algebraMap K E)

theorem emb_root (a : G) : upper a ζ = phase a := by
  change baseEmb (aut a ζ) = _
  rw [galEquivZMod_apply_of_pow_eq 1379 E (aut a) prim.pow_eq_one,aut,
    MulEquiv.apply_symm_apply,map_pow,base_root]
  rfl

theorem emb_neg (a : G) (x : K) :
    embedding ((-1)*a) x = (starRingEnd ℂ) (embedding a x) := by
  have eq : upper ((-1)*a) = ((starRingEnd ℂ).comp (upper a).toRingHom).toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change upper _ ζ = (starRingEnd ℂ) (upper a ζ)
    rw [emb_root, emb_root, Units.val_mul]
    change phase ((-1:ZMod 1379)*_) = _
    rw [neg_one_mul,phase_conjugate]
  exact DFunLike.congr_fun eq (algebraMap K E x)

theorem emb_step (a : G) (i : ℕ) (x : K) : embedding (a*step^i) x = embedding a x := by
  change baseEmb (aut (a*step^i) (x:E)) = baseEmb (aut a (x:E))
  rw [map_mul, map_pow, AlgEquiv.mul_apply]
  have fix : (aut step ^ i) (x:E) = (x:E) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply,ih]
      exact (mem_base _).mp x.property
  rw [fix]

private theorem class_of_same {a b : G} (same : ∀ x : K, embedding a x = embedding b x) :
    exponent_class a = exponent_class b := by
  have fix : aut (b⁻¹*a) ∈ base.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [map_mul,map_inv,AlgEquiv.mul_apply]
    apply (aut b).injective
    rw [←AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    exact baseEmb.injective (same ⟨x,hx⟩)
  rw [base, IntermediateField.fixingSubgroup_fixedField] at fix
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr fix
  have eq : step^n = b⁻¹*a := aut.injective ((map_pow aut _ _).trans hn)
  have trivial : exponent_class (step^n) = 0 := by
    clear eq hn
    induction n with
    | zero => rw [pow_zero,class_one]
    | succ n ih => rw [pow_succ,class_mul,class_step,ih,add_zero]
  rw [eq,class_mul] at trivial
  exact add_left_cancel (trivial.trans (by rw [←class_mul,inv_mul_cancel,class_one]))

def arch (x : H) : InfinitePlace K := InfinitePlace.mk (embedding (place (-x)))

theorem arch_injective : Function.Injective arch := by
  intro a b eq
  have rel := InfinitePlace.mk_eq_iff.mp eq
  apply neg_injective
  rw [←rep_class (-a),←rep_class (-b)]
  rcases rel with same | conj
  · exact class_of_same (fun x => RingHom.congr_fun same x)
  · have he := class_of_same (a:=(-1)*place (-a)) (b:=place (-b))
      (fun x => (emb_neg _ _).trans (RingHom.congr_fun conj x))
    rwa [class_mul,class_sign,zero_add] at he

def placeEquiv : H ≃ InfinitePlace K := Equiv.ofBijective arch
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨arch_injective,by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, real_places, complex_places]
    exact ZMod.card 12⟩)

def unitAt (b : H) : U := factor (place b)
def logAt (x : H) : ℝ := 2 * Real.log ‖value root (place x)‖

theorem emb_unit (a b : G) : embedding a (factor b : K) = value root (a*b) := by
  change (upper a).toRingHom (algebraMap K E (factor b : K)) = _
  rw [factor_val, map_value]
  change value (upper a ζ) b = _
  rw [emb_root]
  exact value_pow root_primitive.pow_eq_one a b

theorem norm_invariant {a b : G} (eq : exponent_class a = exponent_class b) :
    ‖value root a‖ = ‖value root b‖ := by
  have reduce (g : G) : ‖value root g‖ = ‖embedding (place (exponent_class g)) (factor 1 : K)‖ := by
    have e : embedding g (factor 1 : K) = value root g := by rw [emb_unit,mul_one]
    obtain ⟨i,t,ht⟩ := represent g
    rw [←e]
    conv_lhs => arg 1; arg 1; rw [ht]
    have ht' : t=0 ∨ t=1 := (by decide : ∀ t : ZMod 2, t=0 ∨ t=1) t
    rcases ht' with rfl | rfl
    · rw [ZMod.val_zero,pow_zero,mul_one,emb_step]
    · rw [ZMod.val_one,pow_one,mul_comm _ (-1:G),emb_neg,Complex.norm_conj,emb_step]
  rw [reduce a,reduce b,eq]

theorem place_mult (v : InfinitePlace K) : v.mult = 2 :=
  (inferInstance : IsTotallyComplex K).isComplex v |>.mult_eq_two

theorem weighted_log (a b : H) :
    (placeEquiv a).mult * Real.log (placeEquiv a (unitAt b : K)) = logAt (b-a) := by
  rw [place_mult]
  change (2:ℝ) * Real.log ‖embedding (place (-a)) (factor (place b) : K)‖ = _
  rw [emb_unit,logAt,←place_add,sub_eq_add_neg,add_comm (-a)]

#print axioms labelEquiv
#print axioms placeEquiv
#print axioms weighted_log
end
end Proofs.Beal.Variable1379Places
