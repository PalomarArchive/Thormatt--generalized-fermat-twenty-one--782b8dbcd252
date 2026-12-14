module

public import Proofs.Beal.VariableOrbitPlaces
public import Proofs.Beal.VariableOrbitCofactor
import Mathlib.Tactic

/-! # The primitive-root orbit regulator without a cyclicity hypothesis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRegulator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Polynomial Finset
open VariableOrbitUnits VariableOrbitPlaces
open SeventeenRegulatorCofactor (characterSum)
open scoped Classical

local instance realAddCommGroup (N : ℕ) : AddCommGroup (H N) := Additive.addCommGroup

variable {N : ℕ} [NeZero N] {F : ℤ[X]} (hN : 2<N) (hF : Valid N F)

def unitAt (b : H N) : U N := factor hF (representative b)

def correctedPhase (F : ℤ[X]) (a : ZMod N) : ℂ := aeval (phase a) F

def logAt (F : ℤ[X]) (x : H N) : ℝ :=
  2 * Real.log ‖correctedPhase F (representative x : ZMod N)‖

theorem emb_unit (a b : G N) :
    embedding a (factor hF b : E N) = correctedPhase F ((a*b:G N) : ZMod N) := by
  let f := (embedding a).toRingHom.comp (algebraMap (O N) (E N))
  change f (factor hF b : O N) = _
  rw [map_factor,correctedPhase,Units.val_mul,phase_mul]
  have e : f (gen N) = phase (a:ZMod N) := emb_root a
  rw [e]

include hN in
theorem norm_invariant {a b : G N} (eq : exponent_class a = exponent_class b) :
    ‖correctedPhase F (a:ZMod N)‖ = ‖correctedPhase F (b:ZMod N)‖ := by
  rcases (class_eq hN a b).mp eq with rfl | rfl
  · rfl
  · change ‖correctedPhase F ((-1:ZMod N)*(b:ZMod N))‖ = _
    rw [neg_one_mul,correctedPhase,correctedPhase,phase,phase,
      VariableOrbitUnits.inverse (root_primitive N).pow_eq_one]
    exact symmetry F (by rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one
      (root_primitive N).pow_eq_one (NeZero.ne N),one_pow])

theorem weighted_log (a b : H N) :
    (placeEquiv hN a).mult * Real.log (placeEquiv hN a (unitAt hF b : E N)) =
      logAt F (b-a) := by
  rw [((IsCyclotomicExtension.Rat.isTotallyComplex (E N) hN).isComplex
    (placeEquiv hN a)).mult_eq_two]
  change (2:ℝ) * Real.log ‖embedding (representative (-a)) (factor hF (representative b) : E N)‖ = _
  rw [emb_unit,logAt]
  congr 2
  apply norm_invariant hN
  rw [class_mul,rep_class,rep_class,rep_class]
  abel

include hN in
theorem generated : VariableOrbitCofactor.generated (unitAt hF) = orbitUnits hF := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨x,rfl⟩
    exact factor_mem hF _
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨g,rfl⟩
    let D := VariableOrbitCofactor.generated (unitAt hF)
    let x := exponent_class g
    have base : unitAt hF x ∈ D := (le_sup_left : _ ≤ D) (Subgroup.subset_closure ⟨x,rfl⟩)
    have e : exponent_class g=exponent_class (representative x) := (rep_class x).symm
    rcases (class_eq hN _ _).mp e with eq|eq
    · rw [eq]
      exact base
    · rw [eq,neg_one_mul]
      have v := D.mul_mem ((le_sup_right : NumberField.Units.torsion (E N) ≤ D)
        (opposite hF (representative x))) base
      unfold unitAt at v
      rwa [div_mul_cancel] at v

include hN in
theorem regulator :
    ‖∏ χ ∈ univ.erase (0 : AddChar (H N) ℂ), characterSum (fun b => (logAt F b : ℂ)) χ‖ =
      ((Nat.totient N / 2 : ℕ):ℝ) * NumberField.Units.regulator (E N) * (orbitUnits hF).index := by
  have eq := VariableOrbitCofactor.orbit_regulator (placeEquiv hN) (unitAt hF) (logAt F)
    (weighted_log hN hF)
  rw [card hN,generated hN] at eq
  exact eq

#print axioms weighted_log
#print axioms generated
#print axioms regulator

end
end Proofs.Beal.VariableOrbitRegulator
