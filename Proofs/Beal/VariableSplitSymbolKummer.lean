module

public import Proofs.Beal.VariableSplitCocycle
public import Proofs.Beal.VariableR203Principal
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Tactic

/-! # Realizing the restricted cochain as a Kummer class

The character is on a finite Galois group. Hilbert 90 produces the
root in the extension. Invariance of its 29th power produces the
element of the base field. An invariant quotient of roots proves
equality in power classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolKummer
open VariableSplitCocycle VariableCover
open VariableExclusion (powerClass)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1000000

variable {L M : Type*} [Field L] [Field M] [Algebra L M]
variable {ξ : M} {x y : Lˣ} {d e : Gal(M/L) → ZMod 29}

def Represents (ξ : M) (d : Gal(M/L) → ZMod 29) (x : Lˣ) : Prop :=
  ∃ a : M, algebraMap L M (x:L) = a^29 ∧
    ∀ g : Gal(M/L), g a = ξ^(d g).val * a

theorem add_pow (hξ : IsPrimitiveRoot ξ 29) (a b : ZMod 29) :
    ξ^(a+b).val = ξ^a.val * ξ^b.val := by
  rw [ZMod.val_add,←pow_eq_pow_mod _ hξ.pow_eq_one,pow_add]

theorem scale_pow (hξ : IsPrimitiveRoot ξ 29) (a : ZMod 29) (n : ℕ) :
    ξ^((n:ZMod 29)*a).val = (ξ^a.val)^n := by
  rw [←pow_mul]
  apply pow_eq_pow_of_modEq _ hξ.pow_eq_one
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    mul_comm]

theorem Represents.mul (hξ : IsPrimitiveRoot ξ 29) (u : Represents ξ d x)
    (v : Represents ξ e y) : Represents ξ (fun g => d g + e g) (x*y) := by
  obtain ⟨a,ha,ga⟩ := u
  obtain ⟨b,hb,gb⟩ := v
  refine ⟨a*b,by rw [Units.val_mul,map_mul,ha,hb,mul_pow],?_⟩
  intro g
  rw [map_mul,ga,gb,add_pow hξ]
  ring

theorem Represents.pow (hξ : IsPrimitiveRoot ξ 29) (u : Represents ξ d x) (n : ℕ) :
    Represents ξ (fun g => (n:ZMod 29)*d g) (x^n) := by
  obtain ⟨a,ha,ga⟩ := u
  refine ⟨a^n,by rw [Units.val_pow_eq_pow_val,map_pow,ha,pow_right_comm],?_⟩
  intro g
  rw [map_pow,ga,mul_pow,scale_pow hξ]

variable [FiniteDimensional L M] [IsGalois L M]

theorem realize (hξ : IsPrimitiveRoot ξ 29) (fix : ∀ g : Gal(M/L), g ξ = ξ)
    (hd : Law d) : ∃ x : Lˣ, Represents ξ d x := by
  let χ : Gal(M/L) → Mˣ := fun g =>
    Units.mk0 (ξ^(d g).val) (pow_ne_zero _ (hξ.ne_zero (by decide)))
  have coc : groupCohomology.IsMulCocycle₁ χ := by
    intro g t
    apply Units.ext
    rw [Units.val_mul,AlgEquiv.smul_units_def]
    change ξ^(d (g*t)).val = g (ξ^(d t).val)*ξ^(d g).val
    rw [hd,add_pow hξ,map_pow,fix,mul_comm]
  obtain ⟨a,ha⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units χ coc
  have root (g : Gal(M/L)) : g (a:M) = ξ^(d g).val * (a:M) := by
    have h := congrArg Units.val (ha g)
    rw [Units.val_div_eq_div_val,AlgEquiv.smul_units_def,div_eq_iff a.ne_zero] at h
    exact h
  have invariant (g : Gal(M/L)) : g ((a:M)^29) = (a:M)^29 := by
    rw [map_pow,root,mul_pow,pow_right_comm ξ,hξ.pow_eq_one,one_pow,one_mul]
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr invariant)
  have nz : b ≠ 0 := by
    intro h
    rw [h,map_zero] at hb
    exact pow_ne_zero _ a.ne_zero hb.symm
  exact ⟨Units.mk0 b nz,(a:M),hb,root⟩

theorem Represents.eq (hξ : IsPrimitiveRoot ξ 29) (u : Represents ξ d x)
    (v : Represents ξ d y) : powerClass 29 x = powerClass 29 y := by
  obtain ⟨a,ha,ga⟩ := u
  obtain ⟨b,hb,gb⟩ := v
  have invariant (g : Gal(M/L)) : g (a/b) = a/b := by
    rw [map_div₀,ga,gb,mul_div_mul_left _ _ (pow_ne_zero _ (hξ.ne_zero (by decide)))]
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr invariant)
  rw [VariableR203Principal.eq_class]
  refine ⟨z,?_⟩
  apply (algebraMap L M).injective
  rw [map_mul,map_pow,hz,div_pow,←hb,←ha,mul_div_cancel₀ _
    ((map_ne_zero_iff _ (algebraMap L M).injective).mpr y.ne_zero)]

#print axioms Represents.mul
#print axioms Represents.pow
#print axioms realize
#print axioms Represents.eq
end
end Proofs.Beal.VariableSplitSymbolKummer
