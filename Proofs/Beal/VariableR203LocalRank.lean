module

public import Proofs.Beal.VariableR203OrbitUnits
import Mathlib.Tactic

/-! # Cyclic rank test at the 29-adic places of conductor 203

A single dual vector and all its translates recover a first-order recurrence
on the differences of coefficients separated by 42 places. The test is the
difference between the two lowest coefficients of a logarithmic derivative.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203LocalRank
open VariableR203OrbitUnits
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def diff (k : ℕ) : F :=
  (if k%29=0 then 1 else 0) - (if k%29=1 then 1 else 0)

def term (a : ℕ) : F :=
  -(a:F) * (1-7^a)⁻¹ *
    ∑ i ∈ Finset.range 29, (7:F)^(a*(i+1)) * (diff (a*(i+1)+1) - diff (a*(i+1)))

def pair (i : H) : F :=
  term (place i).val + term (-place i).val

def test (i : H) : F := pair i - pair (i+42)

private def row (i : H) : F :=
  ((507588734644172419038513148348504719702617993292243629960446958817659276924719428162453039036491046070658719508591952791970
    /29^i.val%29 : ℕ) : F)

private def dual (i : H) : F :=
  ((779986310411093966965908462888941322072182497804036098216200
    /29^i.val%29 : ℕ) : F)

private theorem row_spec : ∀ i, test i = row i := by decide +kernel

private theorem dual_spec : ∀ d : H,
    ∑ j, row (d+j) * dual j =
      ((if d=0 then 1 else 0)-(if d=42 then 1 else 0)) -
      3*((if d=1 then 1 else 0)-(if d=43 then 1 else 0)) := by decide +kernel

private theorem shifted (i k : H) :
    ∑ j, row (i+j) * dual (j+k) =
      ((if i=k then 1 else 0)-(if i=k+42 then 1 else 0)) -
      3*((if i=k+1 then 1 else 0)-(if i=k+1+42 then 1 else 0)) := by
  have eq := dual_spec (i-k)
  simp only [add_zero,sub_eq_iff_eq_add',show (43:H)=(1:H)+42 by decide,
    ←add_assoc] at eq
  rw [←eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem kernel (e : H → F) (h : ∀ j, ∑ i, e i * test (i+j) = 0)
    (hz : e 0 = e 42) : ∀ i, e i = e (i+42) := by
  simp_rw [row_spec] at h
  have recu (k : H) : e k - e (k+42) - 3*(e (k+1)-e (k+1+42)) = 0 := by
    calc
      _ = ∑ i, e i * (((if i=k then 1 else 0)-(if i=k+42 then 1 else 0)) -
            3*((if i=k+1 then 1 else 0)-(if i=k+1+42 then 1 else 0))) := by
        simp [mul_sub, Finset.sum_sub_distrib]; ring
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  have all (n : ℕ) : e n = e (n+42) := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have r := recu n
      rw [ih,sub_self,zero_sub,neg_eq_zero,mul_eq_zero] at r
      rw [Nat.cast_succ]
      exact sub_eq_zero.mp (r.resolve_left (by decide))
  intro i
  simpa only [ZMod.natCast_zmod_val] using all i.val

#print axioms row_spec
#print axioms dual_spec
#print axioms kernel
end
end Proofs.Beal.VariableR203LocalRank
