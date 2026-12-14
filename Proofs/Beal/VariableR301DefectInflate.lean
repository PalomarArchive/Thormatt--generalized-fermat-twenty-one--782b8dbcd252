module

public import Proofs.Beal.VariableOrbitWittGal
public import Proofs.Beal.VariableR301PlaceWitt
public import Proofs.Beal.VariableR301LiftWeights
import Mathlib.Tactic

/-! # Descent of local triviality through the Witt coefficient extension

A class killed by a field inclusion has the cyclotomic weight whenever
a commuting endomorphism has the base field as its fixed field. For the
chosen completion the endomorphism is coefficient Frobenius, and the
cyclotomic weight 3 is distinct from both defect weights 41 and 25.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectInflate
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableR301Centered (Good)
open VariableR301LiftWeights (weight)
open scoped VariableR301GlobalField VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

section Kernel
variable {A B : Type*} [Field A] [Field B] {q : ℕ} [NeZero q]
  (g : A →+* B) (s : A →+* A) (ν ρ : B →+* B)

theorem cyclotomic (ext : ∀ z, g (s z)=ν (g z))
    (fix : ∀ z, ρ (g z)=g z) (comm : Function.Commute ν ρ)
    (desc : ∀ z, ρ z=z → ∃ y, g y=z)
    {a : A} (prim : IsPrimitiveRoot a q) {b : ℕ} (pow : s a=a^b)
    {x : PowerClasses q A} (zero : powerMap q g x=1) : powerMap q s x=x^b := by
  obtain ⟨v,rfl⟩ : ∃ v : Aˣ, powerClass q v = x := QuotientGroup.mk'_surjective _ x
  obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff q (Units.map g.toMonoidHom v)).mp zero
  change g (v:A)=y^q at hy
  have nz : y ≠ 0 := by
    intro h
    exact (_root_.map_ne_zero g).mpr v.ne_zero (by rw [hy,h,zero_pow (NeZero.ne q)])
  have p : (ρ y/y)^q=1 := by
    rw [div_pow,←map_pow,←hy,fix,div_self ((_root_.map_ne_zero g).mpr v.ne_zero)]
  obtain ⟨n,_,e⟩ := (prim.map_of_injective g.injective).eq_pow_of_pow_eq_one p
  have eq : ν (ρ y/y) = (ρ y/y)^b := by
    rw [←e,map_pow,←ext,pow,map_pow,pow_right_comm]
  have inv : ρ (ν y/y^b) = ν y/y^b := by
    rw [map_div₀,←comm y,map_pow,div_eq_div_iff (pow_ne_zero _ ((_root_.map_ne_zero ρ).mpr nz))
      (pow_ne_zero _ nz)]
    rw [map_div₀,div_pow,div_eq_div_iff ((_root_.map_ne_zero ν).mpr nz) (pow_ne_zero _ nz),
      mul_comm _ (ν y)] at eq
    exact eq
  obtain ⟨w,hw⟩ := desc _ inv
  apply div_eq_one.mp
  change powerClass q (Units.map s.toMonoidHom v) / powerClass q v ^ b = 1
  rw [←map_pow,←_root_.map_div (powerClass q) (Units.map s.toMonoidHom v) (v^b),
    VariableDetection.trivial_iff]
  refine ⟨w,g.injective ?_⟩
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
  change g (s (v:A)/(v:A)^b)=g (w^q)
  rw [map_div₀,ext,map_pow,hy,map_pow,map_pow,hw,div_pow,pow_right_comm y]

private theorem trivial {C : Type*} [CommGroup C] {x : C} {a b q : ℕ}
    (hx : x^q=1) (cop : (a-b).Coprime q) (le : b≤a) (eq : x^a=x^b) : x=1 := by
  have h : x^(a-b)=1 := by
    apply mul_right_cancel (b:=x^b)
    rw [←pow_add,Nat.sub_add_cancel le,one_mul,eq]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one hx))

end Kernel

open VariableR301PlacePrime VariableR301PlaceAction VariableR301PlaceEquiv
open VariableR301PlaceWitt VariableAmbient
open VariableR301WittPlaces (tame)
open VariableOrbitWittGal (fixed descend)
open VariableR301PlaceUniformizer (prim)

variable (M : Type) [Field M] [Finite M] [CharP M 43]

theorem kernel {x : PowerClasses 43 K} (zero : powerMap 43 (g M) x=1) :
    powerMap 43 σ.toRingHom x=x^3 := by
  let φ := frobenius M 43
  refine cyclotomic (g M) σ.toRingHom (tame M).toRingHom (VariableOrbitWittInclude.ext 43 φ)
    (VariableR301PlaceWitt.compat M) (fun y => VariableOrbitWittGal.fixed 43 (i M) (equiv y)) ?_ ?_ prim ?_ zero
  · exact fun y => (VariableOrbitWittInclude.natural 43 φ 3 (by decide) y).symm
  · intro z h
    obtain ⟨u,hu⟩ := descend 43 (i M) z h
    refine ⟨down u,?_⟩
    change VariableOrbitWittInclude.ext 43 (i M) (equiv (down u)) = z
    rw [equiv_down,hu]
  · change σ (ι _) = _
    rw [action]
    exact (congrArg ι VariableR301GlobalField.tame_ξ).trans (map_pow _ _ _)

theorem inflate {m : ℕ} (hm : Good m) {x : PowerClasses 43 K}
    (eig : powerMap 43 σ.toRingHom x = x^weight m)
    (zero : powerMap 43 (g M) x=1) : x=1 := by
  exact trivial (C:=PowerClasses 43 K) (VariableKernel.classes_exponent x)
    (by rcases hm with rfl|rfl <;> decide : (weight m-3).Coprime 43)
    (by rcases hm with rfl|rfl <;> decide) (eig.symm.trans (kernel M zero))

#print axioms cyclotomic
#print axioms kernel
#print axioms inflate

end
end Proofs.Beal.VariableR301DefectInflate
