module

public import Proofs.Beal.VariableSplitProjection
public import Proofs.Beal.VariableSplitVirtualBase
public import Proofs.Beal.VariableSplitLiftWeights
public import Proofs.Beal.VariableSplitUnramified
import Mathlib.Tactic

/-! # Uniqueness after the first exceptional lift at conductor 203

On the Kummer extension cut out by the centered unit, two virtual
classes away from 7 of sign minus and weight 18 with the same
cyclic difference coincide. The equation need not itself be virtual
at 7. No ramification or class-group hypothesis is left to check.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitNextClass
open NumberField Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitKummer VariableSplitCentered VariableSplitComplement
open VariableSplitInflation VariableSplitVirtualBase VariableSplitLiftWeights
open VariableCover VariableExclusion
noncomputable section
set_option maxHeartbeats 520000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxRecDepth 9000
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L : Type} [Field L] [NumberField L]

theorem raised (S : Gal(L/ℚ)) {c : PowerClasses 29 L}
    (wt : act S.toRingEquiv c = c^13) (n : ℕ) :
    act (S^n).toRingEquiv c = c^(13^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,pow_one]
    obtain ⟨x,rfl⟩ := onto c
    rfl
  | succ n ih =>
    have eq : act (S^(n+1)).toRingEquiv c =
        act S.toRingEquiv (act (S^n).toRingEquiv c) := by
      rw [pow_succ']
      obtain ⟨x,rfl⟩ := onto c
      rfl
    rw [eq,ih,map_pow,wt,←pow_mul,pow_succ']

theorem even (S : Gal(L/ℚ)) {c : PowerClasses 29 L}
    (wt : act S.toRingEquiv c = c^13) : act (S^14).toRingEquiv c = c := by
  rw [raised S wt,pow_eq_pow_of_modEq (by decide : 13^14 ≡ 1 [MOD 29])
    (VariableKernel.classes_exponent c),pow_one]

theorem away_div {w v : Lˣ} (hw : Away w) (hv : Away v) : Away (w/v) := by
  intro P p
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((P.valuation L).ne_zero_iff.mpr w.ne_zero) ((P.valuation L).ne_zero_iff.mpr v.ne_zero)]
  exact dvd_sub (hw P p) (hv P p)

variable [Algebra E L] [IsSplittingField E L (radical 29 (centered hz hξ : O))]

omit [NumberField L] in
theorem generates {τ : Gal(L/E)} (ne : τ ≠ 1) : ∀ g, g ∈ Subgroup.zpowers τ := by
  have : Fact (Nat.card Gal(L/E)).Prime := ⟨by
    rw [←show 29 = Nat.card Gal(L/E) from ((exceptional hz hξ).card L).symm]
    decide⟩
  have ht := (Subgroup.zpowers τ).eq_bot_or_eq_top_of_prime_card
  have top : Subgroup.zpowers τ = ⊤ := ht.resolve_left fun e =>
    ne (Subgroup.mem_bot.mp (e ▸ Subgroup.mem_zpowers τ))
  exact fun g => top.symm ▸ Subgroup.mem_top g

variable {τ : Gal(L/E)} (ne : τ ≠ 1) {S J : Gal(L/ℚ)} (hS : Lifts E S)
    (hJ : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))

include ne hS hJ in
theorem no_fixed {w : Lˣ} (hw : Away w)
    (fixed : act τ.toRingEquiv (powerClass 29 w) = powerClass 29 w)
    (neg : act J.toRingEquiv (powerClass 29 w) = (powerClass 29 w)⁻¹)
    (wt : act S.toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13) :
    powerClass 29 w = 1 := by
  have gal := VariableSplitKummer.extension hz hξ L
  let : IsGalois E L := gal.1
  let : IsCyclic Gal(L/E) := gal.2.1
  have apply_eq (A : Gal(L/ℚ)) (x : L) : A.toRingEquiv x = A x := rfl
  have central : ∀ g : Gal(L/E), ∀ x : L, (S^14).toRingEquiv (g x) =
      g ((S^14).toRingEquiv x) := by
    simp only [apply_eq]
    exact hc hS
  have lift : ∀ x, (S^14).toRingEquiv (algebraMap E L x) = algebraMap E L (h x) := by
    simp only [apply_eq]
    exact ex hS
  have inv : (S^14).toRingEquiv (algebraMap E L (generator^7)) =
      (algebraMap E L (generator^7))⁻¹ := by
    rw [apply_eq]; exact hi hS
  obtain ⟨y,r,u,wt'⟩ := VariableSplitProjection.descend
    (h:=h) (j:=j) (s:=σ) (H:=(S^14).toRingEquiv) (S:=S.toRingEquiv) (J:=J.toRingEquiv)
    (generates ne) lift central (prim L) inv hS hJ
    VariableSplitLiftWeights.involutive commute_σ commute_j fixed (even S wt) neg wt
  have unram : ∀ P : Ideal (𝓞 L), P.IsPrime → P.ramificationIdx O = 1 :=
    fun P _ => VariableSplitUnramified.exceptional_unramified hz hξ L P
  have good := VariableSplitVirtualBase.admissible hj unram hw r
  have absent := VariableR203Weights.missing hj hσ good (Or.inr (Or.inr rfl)) wt'
  rw [←u,VariableSplitProjection.project,absent,map_one]

/- The last three conditions below use sign minus, eigenvalue
2^18 mod 29 and the same right hand side of the difference equation. -/
include ne hS hJ in
theorem unique {w v : Lˣ} (hw : Away w) (hv : Away v)
    (nw : act J.toRingEquiv (powerClass 29 w) = (powerClass 29 w)⁻¹)
    (nv : act J.toRingEquiv (powerClass 29 v) = (powerClass 29 v)⁻¹)
    (tw : act S.toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13)
    (tv : act S.toRingEquiv (powerClass 29 v) = powerClass 29 v ^ 13)
    (same : act τ.toRingEquiv (powerClass 29 w) / powerClass 29 w =
      act τ.toRingEquiv (powerClass 29 v) / powerClass 29 v) :
    powerClass 29 w = powerClass 29 v := by
  apply div_eq_one.mp
  rw [←_root_.map_div (powerClass 29) w v]
  apply no_fixed ne hS hJ (away_div hw hv)
  · rw [_root_.map_div (powerClass 29) w v,_root_.map_div (act τ.toRingEquiv)]
    apply div_eq_one.mp
    rw [div_div_div_comm,same,div_self']
  · rw [_root_.map_div (powerClass 29) w v,_root_.map_div (act J.toRingEquiv),nw,nv,inv_div,inv_div_inv (powerClass 29 w) (powerClass 29 v)]
  · rw [_root_.map_div (powerClass 29) w v,_root_.map_div (act S.toRingEquiv),tw,tv,div_pow]

#print axioms even
#print axioms generates
#print axioms no_fixed
#print axioms unique
end
end Proofs.Beal.VariableSplitNextClass
