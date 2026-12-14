module

public import Proofs.Beal.VariableSplitLocal
public import Proofs.Beal.VariableAwayDisk
public import Proofs.Beal.VariableAwayFields
public import Proofs.Beal.VariableUnramified
public import Proofs.Beal.VariableLocalization
import Mathlib.Tactic

/-! # Split disks under unramified extension

The entire disk can be formed over the Witt ring of the residue field.
Its first digit commutes with extending the field, since the defining
identity determines that digit before reduction. A multiplier satisfying
a^(q-1)=1 already lies in the prime field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitWitt
open VariableWitt VariableAmbient VariableCusp VariableCharacter VariableLocalization
open VariableWittDisk (gamma gamma_value value)
open VariableAwayDisk (power_primitive digit_exists gamma_nonzero)
open VariableCover
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K L : Type*} [Field K] [Field L] [Finite K] [CharP K q] [Finite L] [CharP L q]
    {w : K}

omit [Finite K] [CharP K q] [Finite L] in
theorem scalar (i : K →+* L) {a : L} (ha : a^(q-1)=1) :
    ∃ b : K, i b = a ∧ b^(q-1)=1 := by
  have eq : a^q = a := by
    calc
      _ = a^(q-1+1) := by rw [Nat.sub_add_cancel hq.out.one_le]
      _ = a := by rw [pow_succ,ha,one_mul]
  have hs := (Subfield.mem_bot_iff_pow_eq_self L q).mpr eq
  obtain ⟨b,hb⟩ := RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield L) ≤ i.fieldRange) hs)
  exact ⟨b,hb,i.injective (by rw [map_pow,hb,ha,map_one])⟩

omit [Finite K] [Finite L] in
theorem target (i : K →+* L) (br : Branch) (g : ℕ) (δ x : K) (j : ℕ) :
    i (br.target g δ x j) = br.target g (i δ) (i x) j := by
  cases br <;> simp only [Branch.target,axisTarget,infinityTarget,map_div₀,map_pow,map_sub,
    apply_ite i,map_one,map_zero]

variable (h : VariableAwayFields.Range p q) (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p)

abbrev origin (p q : ℕ) [Fact q.Prime] (br : Branch) (w : K) : W q K :=
  -(gamma p q br w)^2
abbrev constant (p q : ℕ) [Fact q.Prime] (br : Branch) (w : K) : W q K :=
  gamma p q br (w^q)^2

def disk : VariableSplitLocal.Disk q (ρ q K) (origin p q br w) (constant p q br w) where
  onto := onto q K
  kernel := kernel q K
  γ := gamma p q br w
  β := gamma p q br (w^q)
  E := (digit_exists h.ne h.odd odd hw br).choose
  nonzero := gamma_nonzero h.ne h.odd odd hw br
  origin := rfl
  square := rfl
  digit := (digit_exists h.ne h.odd odd hw br).choose_spec

theorem residue_gamma : ρ q K (disk h br odd hw).γ = value p q br w := by
  change ρ q K (gamma p q br w) = _
  rw [gamma_value odd hw br, residue_liftRoot]

/-- Residue criterion at one place, before enlarging the residue field. -/
def TestAt : Prop :=
  VariableSplitSamples.Test q (ρ q K (disk h br odd hw).γ) (ρ q K (disk h br odd hw).E)
    (br.target (q/2) (2 - (w^q+(w^q)⁻¹)) (ρ q K (origin p q br w)))

/-- Nontriviality of the signed branch digit. -/
def Shift : Prop := shift q (ρ q K (disk h br odd hw).E) ≠ 0

include hw odd in
omit [Finite K] in
theorem map_gamma (i : K →+* L) :
    WittVector.map i (gamma p q br w) = gamma p q br (i w) := by
  apply incl_injective q L
  have e := gamma_value odd hw br ((incl q L).comp (WittVector.map i))
  change incl q L (WittVector.map i (gamma p q br w)) =
    value p q br (incl q L (WittVector.map i (liftRoot q w))) at e
  rw [liftRoot,WittVector.map_teichmuller] at e
  rw [e,gamma_value odd (hw.map_of_injective i.injective) br]; rfl

include hw odd in
omit [Finite K] in
theorem map_origin (i : K →+* L) :
    i (ρ q K (origin p q br w)) = ρ q L (origin p q br (i w)) := by
  change ρ q L (WittVector.map i (origin p q br w)) = _
  rw [origin,map_neg,map_pow,map_gamma br odd hw]

theorem map_digit (i : K →+* L) :
    WittVector.map i (disk h br odd hw).E = (disk h br odd (hw.map_of_injective i.injective)).E := by
  let D := disk h br odd (hw.map_of_injective i.injective)
  have hd := congrArg (WittVector.map i) (disk h br odd hw).digit
  have gm : WittVector.map i (disk h br odd hw).γ = D.γ := map_gamma br odd hw i
  have bm : WittVector.map i (disk h br odd hw).β = D.β := by
    change WittVector.map i (gamma p q br (w^q)) = gamma p q br ((i w)^q)
    rw [map_gamma br odd (power_primitive h.ne hw),map_pow]
  rw [bm,D.digit,map_mul,map_pow,gm,map_add,map_one,map_mul,map_natCast] at hd
  have nz : D.γ ≠ 0 := fun e => D.nonzero (by rw [e,map_zero])
  have ht := add_left_cancel (mul_left_cancel₀ (pow_ne_zero _ nz) hd)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero) ht.symm

theorem map_residue (i : K →+* L) :
    i (ρ q K (disk h br odd hw).E) = ρ q L (disk h br odd (hw.map_of_injective i.injective)).E := by
  rw [←map_digit h br odd hw i]
  rfl

theorem Shift.map (hs : Shift h br odd hw) (i : K →+* L) :
    Shift h br odd (hw.map_of_injective i.injective) := by
  unfold Shift at *
  rw [← map_residue h br odd hw i]
  simpa only [shift,map_sub,map_sum,map_inv₀,map_natCast] using (map_ne_zero i).mpr hs

omit hp in
theorem detect (odd : Odd q) (a : L) (hd : Reads q (ρ q L) (incl q L) 1 a) : a = 0 :=
  hd.detect (kernel q L) odd (degree_coprime q L)

theorem fixed {a : L} {P : PowerClasses q (T q L)} (hd : Reads q (ρ q L) (incl q L) P a) :
    powerMap q (H q L) P = P := by
  apply hd.fixed
  intro z hz
  obtain ⟨w,hw⟩ := hz
  change QuotientGroup.mk' (powers q (T q L)) (Units.map (H q L).toMonoidHom z) = _
  apply congrArg (QuotientGroup.mk' (powers q (T q L)))
  apply Units.ext
  change H q L (z:T q L) = (z:T q L)
  rw [←hw,H_incl]

#print axioms scalar
#print axioms target
#print axioms map_digit
#print axioms Shift.map
#print axioms detect
#print axioms fixed
end
end Proofs.Beal.VariableSplitWitt
