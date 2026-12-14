module

public import Proofs.Beal.VariableOrbit
public import Proofs.Beal.VariableConductorGenerator
import all Proofs.Beal.VariableOrbit
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Tactic

/-! # Unit norms to the degree-six subfield of the 151st cyclotomic field

The norms of 1+ζ and 1+ζ² at ζ ↦ 3, 9 modulo 1511 are independent
modulo fifth powers. The base has unit rank two and torsion of order
prime to five. Applying the resulting decomposition twice accounts for
the relative degree 25.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Sextic
open NumberField Polynomial VariableOrbit IsCyclotomicExtension.Rat
open NumberField.InfinitePlace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

local instance : Fact (Nat.Prime 151) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 1511) := ⟨by norm_num⟩

section Norms
variable {L F : Type*} [Field L] [Field F] [NumberField L] [NumberField F]
variable [IsCyclotomicExtension {151} ℚ F] {z : F} (hz : IsPrimitiveRoot z 151)

include hz in
omit [NumberField F] [IsCyclotomicExtension {151} ℚ F] in
private theorem circular : ∃ v : (𝓞 F)ˣ, (v:F) = 1+z := by
  obtain ⟨v,hv⟩ := associated_sub_one_of_isPrimitiveRoot 151 hz
    (hz.pow_of_coprime 2 (by decide))
  refine ⟨v,?_⟩
  have e : (z-1)*(v:F)=z^2-1 := congrArg (fun u : 𝓞 F => (u:F)) hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.ne_one (by decide)))
  rw [e]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem place {r : ZMod 1511} (root : IsPrimitiveRoot r 151) :
    ∃ f : 𝓞 F →+* ZMod 1511, f hz.toInteger = r := by
  let f : 𝓞 F →ₐ[ℤ] ZMod 1511 := hz.integralPowerBasis.lift r (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 F) F) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [← show cyclotomic 151 ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz (by decide),
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact root.isRoot_cyclotomic (by decide))
  refine ⟨f.toRingHom,?_⟩
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

private def part {R : Type*} [CommRing R] (x : R) :=
  ∏ i : Fin 25, (1 + x ^ (148^i.val%151))

private theorem residue₂ : part (9:ZMod 1511) = 1312 := by decide +kernel
private theorem residue₃ : part (81:ZMod 1511) = 1391 := by decide +kernel

variable [Algebra L F] [FiniteDimensional L F] [IsGalois L F]

include hz in
omit [IsCyclotomicExtension {151} ℚ F] [FiniteDimensional L F] in
private theorem rank (deg : Module.finrank L F = 25) (six : Module.finrank ℚ L = 6) :
    NumberField.Units.rank L = 2 := by
  have cf := nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide) hz)
  have nl : nrRealPlaces L = 0 := by
    apply nrRealPlaces_eq_zero_iff.mpr
    constructor
    intro v
    obtain ⟨w,rfl⟩ := comap_surjective (K:=F) v
    rw [←not_isReal_iff_isComplex]
    intro hv
    have h := even_finrank_of_not_isUnramified
      ((not_isUnramified_iff (k:=L) (w:=w)).mpr ⟨cf.isComplex w,hv⟩)
    rw [deg] at h
    exact (by decide : ¬Even 25) h
  have sig := card_add_two_mul_card_eq_rank L
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,nl]
  omega

omit [IsCyclotomicExtension {151} ℚ F] [IsGalois L F] in
private theorem norm_val (x : (𝓞 F)ˣ) : (unitNorm L x : L) = Algebra.norm L (x:F) :=
  Algebra.algebraMap_intNorm (L := F) (x:𝓞 F)

variable (deg : Module.finrank L F = 25) (g : Gal(F/L))
    (hg : ∀ δ, δ ∈ Subgroup.zpowers g) (gz : g z = z^148)

include hz deg hg gz in
omit [IsCyclotomicExtension {151} ℚ F] in
private theorem norm_circular (x : (𝓞 F)ˣ) (hx : (x:F) = 1+z) :
    (liftUnit F (unitNorm L x) : 𝓞 F) = part hz.toInteger := by
  classical
  have card : Nat.card Gal(F/L) = 25 := (IsGalois.card_aut_eq_finrank L F).trans deg
  have ord : orderOf g = 25 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans card
  let e := fun i : Fin 25 => g^i.val
  have inj : Function.Injective e := fun i j h => Fin.ext (pow_injOn_Iio_orderOf
    (by rw [ord]; exact i.isLt) (by rw [ord]; exact j.isLt) h)
  have bij : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card e).mpr
    exact ⟨inj,by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,card]⟩
  have action (a : ℕ) : (g^a) z = z^(148^a) := by
    induction a with
    | zero => rw [pow_zero,pow_zero,pow_one]; rfl
    | succ a ha =>
      rw [pow_succ]
      change (g^a) (g z) = _
      rw [gz,map_pow,ha,←pow_mul,pow_succ]
  apply RingOfIntegers.coe_injective
  change algebraMap (𝓞 F) F (algebraMap (𝓞 L) (𝓞 F) (unitNorm L x)) = _
  rw [←IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 L) L F]
  rw [norm_val,hx,Algebra.norm_eq_prod_automorphisms,part,map_prod]
  symm
  refine Fintype.prod_equiv (Equiv.ofBijective e bij) _ _ ?_
  intro i
  change algebraMap (𝓞 F) F (1+hz.toInteger^(148^i.val%151)) = (g^i.val) (1+z)
  rw [map_add,map_one,map_pow,map_add,map_one,action,pow_eq_pow_mod (148^i.val) hz.pow_eq_one]
  rfl

omit [FiniteDimensional L F] [IsGalois L F] in
private theorem kernel (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {151} ℚ F] [Algebra L F]
    (u : (𝓞 L)ˣ) (hu : coord 5 u = 0) : ∃ w : (𝓞 L)ˣ, u = w^5 := by
  obtain ⟨t,v,hv⟩ := coord_kernel _ hu
  have tor : liftUnit F t.val ∈ NumberField.Units.torsion F := by
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨NumberField.Units.torsionOrder L,NumberField.Units.torsionOrder_pos L,
      by rw [←map_pow,NumberField.Units.pow_torsionOrder_eq_one L t.property,map_one]⟩
  have e := NumberField.Units.pow_torsionOrder_eq_one F tor
  rw [torsionOrder_eq (n:=151),show (if Even 151 then 151 else 2*151)=302 by decide] at e
  have pow : t.val^302 = 1 := by
    apply Units.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 F)
    rw [Units.val_pow_eq_pow_val,Units.val_one,map_pow,map_one]
    change (liftUnit F t.val : 𝓞 F)^302 = 1
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val e
  refine ⟨t.val^121*v,?_⟩
  rw [mul_pow,←pow_mul,show 121*5=302*2+1 from rfl,pow_succ,pow_mul,pow,one_pow,one_mul,hv]

private theorem separate :
    ∀ i j : Fin 5, ((1312:ZMod 1511)^302)^i.val = (1312^302)^j.val → i = j := by
  decide +kernel

omit [IsCyclotomicExtension {151} ℚ F] [IsGalois L F] [FiniteDimensional L F] in
private def symbol (f : 𝓞 F →+* ZMod 1511) : (𝓞 L)ˣ →* ZMod 1511 where
  toFun u := f (liftUnit F u : 𝓞 F)^302
  map_one' := by rw [map_one,Units.val_one,map_one,one_pow]
  map_mul' u v := by rw [map_mul,Units.val_mul,map_mul,mul_pow]

omit [IsGalois L F] [FiniteDimensional L F] in
private theorem symbol_eq (u v : (𝓞 L)ˣ) (c : coord 5 u = coord 5 v)
    (f : 𝓞 F →+* ZMod 1511) : symbol f u = symbol f v := by
  obtain ⟨w,hw⟩ := kernel F (u/v) (by rw [coord_div,c,sub_self])
  have eq : symbol f w ^ 5 = 1 := by
    change (f (liftUnit F w : 𝓞 F)^302)^5 = 1
    rw [←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one ((liftUnit F w).isUnit.map f).ne_zero
  rw [div_eq_iff_eq_mul.mp hw,map_mul,map_pow,eq,one_mul]

include hz deg hg gz in
omit [IsCyclotomicExtension {151} ℚ F] in
private theorem symbol_norm (x : (𝓞 F)ˣ) (hx : (x:F) = 1+z)
    (f : 𝓞 F →+* ZMod 1511) :
    symbol f (unitNorm L x) = part (f hz.toInteger) ^ 302 := by
  change f (liftUnit F (unitNorm L x) : 𝓞 F)^302 = _
  rw [norm_circular hz deg g hg gz x hx]
  simp only [part,map_prod,map_add,map_one,map_pow]

include hz deg hg gz in
private theorem spans (six : Module.finrank ℚ L = 6) (u : (𝓞 L)ˣ) :
    ∃ (v : (𝓞 F)ˣ) (w : (𝓞 L)ˣ), u = unitNorm L v * w^5 := by
  have hz' := hz.pow_of_coprime 2 (by decide)
  obtain ⟨x,hx⟩ := circular hz
  obtain ⟨y,hy⟩ := circular hz'
  obtain ⟨f,hf⟩ := place hz (r:=3) (IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime (by decide) (by decide)))
  obtain ⟨e,he⟩ := place hz (r:=9) (IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime (by decide) (by decide)))
  let N := unitNorm L (E:=F)
  let X := N x
  let Y := N y
  have gz' : g (z^2) = (z^2)^148 := by rw [map_pow,gz,pow_right_comm]
  have hzi : hz'.toInteger = hz.toInteger^2 := by apply RingOfIntegers.coe_injective; rfl
  have ex : symbol e X = (1312:ZMod 1511)^302 := by
    rw [show X = unitNorm L x from rfl,symbol_norm hz deg g hg gz x hx,he,residue₂]
  have ey : symbol e Y = 1 := by
    rw [show Y = unitNorm L y from rfl,symbol_norm hz' deg g hg gz' y hy,hzi,map_pow,
      he,show (9:ZMod 1511)^2 = 81 by decide,residue₃]
    decide +kernel
  have fy : symbol f Y = (1312:ZMod 1511)^302 := by
    rw [show Y = unitNorm L y from rfl,symbol_norm hz' deg g hg gz' y hy,hzi,map_pow,
      hf,show (3:ZMod 1511)^2 = 9 by decide,residue₂]
  let W := fun a : Fin 5 × Fin 5 => X^a.1.val * Y^a.2.val
  let φ := fun a => coord 5 (W a)
  have inj : Function.Injective φ := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have ee := symbol_eq _ _ h e
    have ff := symbol_eq _ _ h f
    simp only [W,map_mul,map_pow,ex,ey,one_pow,mul_one] at ee
    have eq := separate i k ee
    subst k
    simp only [W,map_mul,map_pow,fy] at ff
    have ne : symbol f X ≠ 0 := pow_ne_zero _ ((liftUnit F X).isUnit.map f).ne_zero
    have eq := separate j l (mul_left_cancel₀ (pow_ne_zero _ ne) ff)
    rw [eq]
  have bij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨inj,by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      rank hz deg six,pow_two]⟩
  obtain ⟨a,ha⟩ := bij.surjective (coord 5 u)
  obtain ⟨w,hw⟩ := kernel F (u / W a) (by rw [coord_div,show coord 5 (W a) = coord 5 u from ha,sub_self])
  refine ⟨x^a.1.val * y^a.2.val,w,?_⟩
  rw [map_mul,map_pow,map_pow,mul_comm]
  exact div_eq_iff_eq_mul.mp hw

include hz deg hg gz in
theorem norms (six : Module.finrank ℚ L = 6) (u : (𝓞 L)ˣ) :
    ∃ v : (𝓞 F)ˣ, Algebra.norm L (v:F) = (u:L) := by
  obtain ⟨x,w,hx⟩ := spans hz deg g hg gz six u
  obtain ⟨y,v,hy⟩ := spans hz deg g hg gz six w
  refine ⟨x * (y^5 * liftUnit F v),?_⟩
  rw [←norm_val,hx,hy,mul_pow,←pow_mul,map_mul,map_mul,map_pow,norm_lift,deg]

#print axioms norms


end Norms
end
end Proofs.Beal.Variable755Sextic
