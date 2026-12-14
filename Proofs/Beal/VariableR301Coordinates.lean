module

public import Proofs.Beal.VariableOrbitRectangle
public import Proofs.Beal.VariableR301Products
import Mathlib.Tactic

/-! # Two independent logarithm coordinates for the characters modulo 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301Coordinates
open VariableOrbitCoordinates
open VariableR301Products (log7 log43 discrete_logs)
open VariableOrbitZeta (Character)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

private theorem recover {p : ℕ} [NeZero p] (hp : p.Prime) (log : ℕ → ℕ)
    (period : ∀ a, log (a%p)=log a)
    (tab : ∀ a : Fin p, a ≠ 0 → 3^(log a.val)%p=a.val)
    (a : ℕ) (ha : a.Coprime p) : (3:ZMod p)^log a=a := by
  let j : Fin p := ⟨a%p,Nat.mod_lt _ hp.pos⟩
  have hj : j ≠ 0 := fun h => (hp.coprime_iff_not_dvd.mp ha.symm)
    (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h))
  have h : 3^(log (a%p))%p=a%p := tab j hj
  rw [period] at h
  rw [←show ((3^log a:ℕ):ZMod p) = (3:ZMod p)^log a by simp]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr h

private theorem neutral {p : ℕ} (hp : p.Prime) (log : ℕ → ℕ)
    (period : ∀ a, log (a%p)=log a) (h : log 1=0)
    (a : ℕ) (ha : (a:ZMod p)=1) : log a=0 := by
  have red : a%p=1 := Eq.trans ((ZMod.natCast_eq_natCast_iff ..).mp
    (ha.trans Nat.cast_one.symm)) (Nat.mod_eq_of_lt hp.one_lt)
  rw [←period,red,h]

private theorem period7 (a : ℕ) : log7 (a%7)=log7 a := by simp [log7]
private theorem period43 (a : ℕ) : log43 (a%43)=log43 a := by simp [log43]

def small : Axis 301 7 43 42 where
  g := ⟨87,173,by decide,by decide⟩
  log := log7
  s := 7
  period := by decide
  order := by decide +kernel
  other := by decide
  recover := by
    change ∀ a : ℕ, a.Coprime 7 → ((87:ZMod 301).val:ZMod 7)^log7 a=a
    rw [show ((87:ZMod 301).val:ZMod 7)=3 by decide]
    exact recover (by decide) log7 period7 discrete_logs.1
  neutral := by exact neutral (by decide) log7 period7 (by decide)
  minus := by decide

def large : Axis 301 43 7 42 where
  g := ⟨218,29,by decide,by decide⟩
  log := log43
  s := 1
  period := by decide
  order := by decide +kernel
  other := by decide
  recover := by
    change ∀ a : ℕ, a.Coprime 43 → ((218:ZMod 301).val:ZMod 43)^log43 a=a
    rw [show ((218:ZMod 301).val:ZMod 43)=3 by decide]
    exact recover (by decide) log43 period43 discrete_logs.2
  neutral := by exact neutral (by decide) log43 period43 (by decide)
  minus := by decide

def table : Table 301 7 43 42 :=
  ⟨by decide,by decide,by decide,by decide,by decide,small,large⟩

def root := Complex.exp (2 * Real.pi * Complex.I / 42)

theorem root_order : IsPrimitiveRoot root 42 := by
  simpa [root] using Complex.isPrimitiveRoot_exp 42 (by decide)

theorem exponent_eq (i j a : ℕ) :
    exponent table i j a = VariableR301Products.exponent i j a := by
  change (7*i*log7 a + 1*j*log43 a)%42 = _
  rw [one_mul]
  rfl

theorem primitive (χ : Character 301) {a : ℕ} (ha : a.Coprime χ.conductor) :
    χ.primitiveCharacter (a:ZMod χ.conductor) =
      root^VariableR301Products.exponent (parameter table root_order χ).1.val
        (parameter table root_order χ).2.val a := by
  rw [VariableOrbitConductor.primitive_value table root_order χ ha,exponent_eq]

#print axioms table
#print axioms root_order
#print axioms primitive

end
end Proofs.Beal.VariableR301Coordinates
