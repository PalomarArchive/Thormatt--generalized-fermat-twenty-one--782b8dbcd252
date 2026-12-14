module

public import Proofs.Beal.VariableSplitDefectLocal
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! # Inflation of the local obstruction

If the tame lift commutes with a descending group on the larger
local field, the Kummer kernel has weight one. Thus a weight-18
class that becomes trivial upstairs was already trivial downstairs.
The descent hypothesis also permits a single Frobenius.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectInflate
open Polynomial NumberField VariableCover VariableLocalization VariableSplitInflation
  VariableSplitUnitAction VariableSplitDefectSupport VariableR203OrbitUnits VariableSplitUnitFinal
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 525000
set_option maxRecDepth 7000

variable {K M : Type*} [Field K] [Field M] (g : K →+* M) (σ : K ≃+* K) (ν : M ≃+* M)

def Descends (g : K →+* M) (ν : M ≃+* M) : Prop :=
  ∀ z : M, (∀ ρ : M ≃+* M, (∀ y, ρ (g y)=g y) → Function.Commute ν ρ → ρ z=z) →
    ∃ y : K, g y=z

theorem galois [Algebra K M] [IsGalois K M]
    (comm : ∀ ρ : Gal(M/K), Function.Commute ν ρ.toRingEquiv) :
    Descends (algebraMap K M) ν := by
  intro z hz
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  exact fun ρ => hz ρ.toRingEquiv ρ.commutes (comm ρ)

variable (ext : ∀ y, g (σ y)=ν (g y)) (desc : Descends g ν)
  {a : K} (prim : IsPrimitiveRoot a 29) (sq : σ a=a^2)

include ext desc prim sq in
theorem kill {x : PowerClasses 29 K} (zero : powerMap 29 g x = 1) :
    act σ x=x^2 := by
  obtain ⟨v,rfl⟩ := onto x
  obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff 29 (Units.map g.toMonoidHom v)).mp zero
  change g (v:K)=y^29 at hy
  have nz : y ≠ 0 := by
    intro h
    exact (_root_.map_ne_zero g).mpr v.ne_zero (by rw [hy,h];norm_num)
  have inv : ∀ ρ : M ≃+* M, (∀ z, ρ (g z)=g z) → Function.Commute ν ρ →
      ρ (ν y/y^2) = ν y/y^2 := by
    intro ρ fix comm
    have p : (ρ y/y)^29=1 := by rw [div_pow,←map_pow,←hy,fix,div_self ((_root_.map_ne_zero g).mpr v.ne_zero)]
    obtain ⟨n,_,e⟩ := (prim.map_of_injective g.injective).eq_pow_of_pow_eq_one p
    have eq : ν (ρ y/y) = (ρ y/y)^2 := by
      rw [←e,map_pow,←ext,sq,map_pow,pow_right_comm]
    rw [map_div₀,←comm y,map_pow,div_eq_div_iff (pow_ne_zero _ ((map_ne_zero_iff _ ρ.injective).mpr nz))
      (pow_ne_zero _ nz)]
    rw [map_div₀,div_pow,div_eq_div_iff ((map_ne_zero_iff _ ν.injective).mpr nz) (pow_ne_zero _ nz),
      mul_comm _ (ν y)] at eq
    exact eq
  obtain ⟨w,hw⟩ := desc _ inv
  apply div_eq_one.mp
  rw [component,←map_pow,←_root_.map_div (powerClass 29) (Units.map σ.toMonoidHom v) (v^2),VariableDetection.trivial_iff]
  refine ⟨w,g.injective ?_⟩
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
  change g (σ (v:K)/(v:K)^2)=g (w^29)
  rw [map_div₀,ext,map_pow,hy,map_pow,map_pow,hw,div_pow,pow_right_comm y]

private theorem eleven {C : Type*} [CommGroup C] (x : C) (h : x^13=x^2) : x^11=1 := by
  apply mul_right_cancel (b:=x^2)
  rw [←pow_add,one_mul]
  exact h

include ext desc prim sq in
theorem injective {x : PowerClasses 29 K} (eig : act σ x=x^13)
    (zero : powerMap 29 g x=1) : x=1 := by
  have h := kill g σ ν ext desc prim sq zero
  have p := eleven x (eig.symm.trans h)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 11 29)
    (orderOf_dvd_of_pow_eq_one p) (orderOf_dvd_of_pow_eq_one (VariableKernel.classes_exponent x)))

variable {L : Type} [Field L] [NumberField L] [Algebra E L] {u : Δ →* Gal(L/ℚ)}
  {R : Gal(L/ℚ)} {τ : Gal(L/E)} {f : L →+* K}

include ext desc prim sq in
theorem transfer (compat : ∀ y, f (u s y) = σ (f y))
    (comm : Function.Commute (u s).toRingEquiv R.toRingEquiv)
    (block : Blocked u R τ f) : Blocked u R τ (g.comp f) := by
  have lift (x : PowerClasses 29 L)
      (eig : act (u s).toRingEquiv x = x^13) (zero : powerMap 29 (g.comp f) x = 1) :
      powerMap 29 f x = 1 := by
    apply injective g σ ν ext desc prim sq
    · rw [←change_base (u s).toRingEquiv f σ compat,eig,map_pow]
    · have e : powerMap 29 g (powerMap 29 f x)=powerMap 29 (g.comp f) x := by
        obtain ⟨w,rfl⟩ := onto x
        rfl
      exact e.trans zero
  intro br w hw neg eig same one fourth
  exact block br w hw neg eig same (lift _ eig one) (lift _ (by
    rw [VariableSplitInflation.commute _ _ comm,eig,map_pow]) fourth)

#print axioms galois
#print axioms kill
#print axioms transfer
end
end Proofs.Beal.VariableSplitDefectInflate
