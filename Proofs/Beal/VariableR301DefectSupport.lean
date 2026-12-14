module

public import Proofs.Beal.VariableR301Admissible
public import Proofs.Beal.VariableSplitInertiaSeven
import Mathlib.Tactic

/-! # Support of the defect class at conductor 301

The condition at primes away from seven is stable under multiplication,
integer powers, and transport by all automorphisms of the extension.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectSupport
open NumberField VariableCover VariableLocalization VariableOrbitSevenVirtual
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

variable {L : Type*} [Field L]

abbrev act (A : L ≃+* L) := powerMap 43 A.toRingHom

theorem onto (x : PowerClasses 43 L) : ∃ y : Lˣ, powerClass 43 y=x :=
  QuotientGroup.mk'_surjective _ x

theorem commute {A B : L ≃+* L} (h : Function.Commute A B) :
    Function.Commute (act A) (act B) := by
  intro x
  obtain ⟨y,rfl⟩ := onto x
  exact congrArg (powerClass 43) (Units.ext (h (y:L)))

theorem iterate (A : L ≃+* L) (n : ℕ) (y : Lˣ) :
    ((act A)^[n] (powerClass 43 y)) =
      powerClass 43 ((Units.map A.toMonoidHom)^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

theorem relative {τ A : L ≃+* L} {n : ℕ}
    (h : ∀ x, τ (A x)=A (τ^[n] x)) (x : PowerClasses 43 L) :
    act τ (act A x) = act A ((act τ)^[n] x) := by
  obtain ⟨y,rfl⟩ := onto x
  rw [iterate]
  apply congrArg (powerClass 43)
  apply Units.ext
  change τ (A (y:L)) = A _
  rw [h]
  congr 1
  exact (Function.Semiconj.iterate_right
    (show Function.Semiconj (fun z : Lˣ => (z:L)) (Units.map τ.toMonoidHom) τ
      from fun _ => rfl) n y).symm

theorem natural {K : Type*} [Field K] {f : L →+* K} {σ : K ≃+* K} {A : L ≃+* L}
    (h : ∀ y, f (A y) = σ (f y)) (x : PowerClasses 43 L) :
    powerMap 43 f (act A x) = act σ (powerMap 43 f x) := by
  obtain ⟨y,rfl⟩ := onto x
  exact congrArg (powerClass 43) (Units.ext (h (y:L)))

variable [NumberField L]

def Supported (x : PowerClasses 43 L) : Prop :=
  ∃ w : Lˣ, powerClass 43 w = x ∧ Away 7 43 w

theorem one : Supported (1 : PowerClasses 43 L) := by
  refine ⟨1,map_one _,?_⟩
  intro v _
  simp

theorem mul (x y : PowerClasses 43 L) (hx : Supported x) (hy : Supported y) :
    Supported (x*y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  refine ⟨a*b,map_mul _ _ _,?_⟩
  intro v h
  rw [Units.val_mul,map_mul,WithZero.log_mul
    ((v.valuation L).ne_zero_iff.mpr a.ne_zero)
    ((v.valuation L).ne_zero_iff.mpr b.ne_zero)]
  exact dvd_add (ha v h) (hb v h)

theorem integer (x : PowerClasses 43 L) (n : ℤ) (hx : Supported x) : Supported (x^n) := by
  obtain ⟨a,rfl,ha⟩ := hx
  refine ⟨a^n,by rw [map_zpow],?_⟩
  intro v h
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,WithZero.log_zpow,zsmul_eq_mul]
  exact dvd_mul_of_dvd_right (ha v h) _

theorem power (x : PowerClasses 43 L) (n : ℕ) (hx : Supported x) : Supported (x^n) := by
  rw [←zpow_natCast]
  exact integer x _ hx

theorem rotate (A : L ≃+* L) (x : PowerClasses 43 L) (hx : Supported x) :
    Supported (act A x) := by
  obtain ⟨a,rfl,ha⟩ := hx
  refine ⟨Units.map A.toMonoidHom a,rfl,?_⟩
  intro v h
  obtain ⟨w,seven,e⟩ := VariableSplitInertiaSeven.transport A v
  change (43:ℤ) ∣ WithZero.log (v.valuation L (A (a:L)))
  rw [e]
  exact ha w (fun hw => h (seven.mp hw))

#print axioms relative
#print axioms natural
#print axioms mul
#print axioms power
#print axioms rotate

end
end Proofs.Beal.VariableR301DefectSupport
