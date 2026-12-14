module

public import Proofs.Beal.VariableOrbitRegulator
public import Proofs.Beal.VariableOrbitDistribution
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic

/-! # The product of corrected even character logarithms -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitEven
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Finset VariableOrbitUnits VariableOrbitPlaces VariableOrbitRegulator
open SeventeenRegulatorCofactor (characterSum)
open VariableOrbitDistribution (correctedLog)
open DirichletCharacter ZMod Complex
open scoped Classical
local instance realAddCommGroup (N : ℕ) : AddCommGroup (H N) := Additive.addCommGroup
variable {N : ℕ} (hN : 2<N)
local notation "Character" => DirichletCharacter ℂ N

private theorem class_one : exponent_class (1:G N) = 0 := map_one (QuotientGroup.mk' (S N))
include hN in
private theorem class_neg (g : (G N)) : exponent_class ((-1)*g) = exponent_class g :=
  (class_eq hN _ _).mpr (.inr rfl)

/-- A quotient character pulled back to all units and extended by zero. -/
def fullCharacter (φ : AddChar (H N) ℂ) : Character :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    { toFun := fun g : (G N) => φ (exponent_class g)
      map_one' := by rw [class_one,φ.map_zero_eq_one]
      map_mul' := fun g h => by rw [class_mul,φ.map_add_eq_mul] })

theorem full_on_unit (φ : AddChar (H N) ℂ) (g : (G N)) :
    fullCharacter φ (g : ZMod N) = φ (exponent_class g) := MulChar.ofUnitHom_coe _ _

include hN in
theorem full_even (φ : AddChar (H N) ℂ) : (fullCharacter φ).Even := by
  change fullCharacter φ ((-1:(G N)) : ZMod N) = 1
  rw [full_on_unit,show exponent_class (-1:G N) = 0 by
    simpa only [mul_one,class_one] using class_neg hN (1:(G N)),φ.map_zero_eq_one]

private theorem full_zero : fullCharacter (0:AddChar (H N) ℂ) = 1 := by
  apply MulChar.ext
  intro g
  rw [full_on_unit]
  simp

theorem full_injective : Function.Injective (fullCharacter (N:=N)) := by
  intro φ ψ eq
  ext x
  have h := congrArg (fun χ : Character => χ (representative x : ZMod N)) eq
  simpa only [full_on_unit,rep_class] using h

include hN in
private theorem same_value {χ : Character} (he : χ.Even) {g h : (G N)}
    (eq : exponent_class g = exponent_class h) : χ (g : ZMod N) = χ (h : ZMod N) := by
  rcases (class_eq hN _ _).mp eq with rfl | rfl
  · rfl
  · change χ ((-1 : ZMod N) * (h : ZMod N)) = _
    rw [map_mul,show χ (-1)=1 from he,one_mul]

include hN in
theorem full_surjective_even {χ : Character} (he : χ.Even) :
    ∃ φ, fullCharacter φ = χ := by
  let φ : AddChar (H N) ℂ :=
    { toFun := fun x => χ (representative x : ZMod N)
      map_zero_eq_one' := (same_value hN he ((rep_class 0).trans class_one.symm)).trans (map_one χ)
      map_add_eq_mul' := fun x y => by
        have eq : exponent_class (representative (x+y)) =
            exponent_class (representative x * representative y) := by simp [rep_class,class_mul]
        exact (same_value hN he eq).trans (map_mul χ _ _) }
  refine ⟨φ, MulChar.ext (fun g => ?_)⟩
  rw [full_on_unit]
  exact same_value hN he (rep_class (exponent_class g))

variable [NeZero N] {F : Polynomial ℤ} (hF : Valid N F)

private theorem units_sum (χ : Character) :
    correctedLog F χ = ∑ g : (G N), χ (g:ZMod N) * (Real.log ‖correctedPhase F (g : ZMod N)‖ : ℂ) := by
  rw [correctedLog]
  simp_rw [phase_std]
  symm
  apply Fintype.sum_of_injective (fun g : (G N) => (g : ZMod N)) Units.val_injective
  · intro a outside
    have non : ¬ IsUnit a := fun h => outside ⟨h.unit,h.unit_spec⟩
    rw [χ.map_nonunit non,zero_mul]
  · intro g
    rfl

include hN
private theorem fibre (x : (H N)) :
    univ.filter (fun g : (G N) => exponent_class g = x) =
      {representative x,(-1)*representative x} := by
  ext g
  simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,rep_class] using
    (class_eq hN g (representative x))

/-- The factor two in the place logarithm exactly accounts for the two signs. -/
theorem full_log (φ : AddChar (H N) ℂ) :
    correctedLog F (fullCharacter φ) = characterSum (fun x => (logAt F x : ℂ)) φ := by
  rw [units_sum]
  simp_rw [full_on_unit]
  rw [←sum_fiberwise univ exponent_class]
  apply sum_congr rfl
  intro x _
  rw [fibre hN]
  have diff : representative x ≠ (-1)*representative x := by
    intro eq
    have h : (1:(G N)) * representative x = (-1) * representative x := (one_mul _).trans eq
    have _ : Fact (2<N) := ⟨hN⟩
    exact ZMod.neg_one_ne_one (congrArg (fun z : G N => (z:ZMod N)) (mul_right_cancel h).symm)
  rw [sum_insert (by simpa using diff),sum_singleton,class_neg hN,rep_class,
    norm_invariant hN (class_neg hN (representative x))]
  simp only [logAt, ofReal_mul,ofReal_ofNat]
  ring

/-- The actual product of all nontrivial even character logarithms has exactly
the magnitude used in the analytic residue calculation. -/
theorem even_product :
    (∏ χ ∈ univ.filter (fun χ : Character => χ ≠ 1 ∧ χ.Even), ‖correctedLog F χ‖) =
      ((Nat.totient N / 2 : ℕ):ℝ) * NumberField.Units.regulator (E N) * (orbitUnits hF).index := by
  rw [←VariableOrbitRegulator.regulator hN hF,norm_prod]
  symm
  apply prod_bij (fun φ _ => fullCharacter φ)
  · intro φ h
    exact mem_filter.mpr ⟨mem_univ _,fun eq => (mem_erase.mp h).1 (full_injective (eq.trans full_zero.symm)),
      full_even hN φ⟩
  · intro _ _ _ _ eq
    exact full_injective eq
  · intro χ h
    obtain ⟨_,hn,he⟩ := mem_filter.mp h
    obtain ⟨φ,rfl⟩ := full_surjective_even hN he
    exact ⟨φ,mem_erase.mpr ⟨fun eq => hn (eq ▸ full_zero),mem_univ _⟩,rfl⟩
  · intro φ _
    rw [full_log hN]

#print axioms full_log
#print axioms even_product

end
end Proofs.Beal.VariableOrbitEven
