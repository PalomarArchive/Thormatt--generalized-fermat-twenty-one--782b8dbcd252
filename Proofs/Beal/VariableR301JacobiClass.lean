module

public import Proofs.Beal.VariableR301JacobiVirtual
public import Proofs.Beal.VariableR301JacobiLocal
public import Proofs.Beal.VariableOrbitJacobiClass
import Mathlib.Tactic

/-! # The two Jacobi products have nonprincipal root ideals -/

@[expose] public section
namespace Proofs.Beal.VariableR301JacobiClass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableOrbitLocalMap VariableOrbitJacobiLog
open VariableOrbitJacobi (starO)
open VariableR301Jacobi VariableR301JacobiLocal
open TrivSqZeroExt

variable (k : ℕ) (hk : k=6 ∨ k=8)
include hk

theorem anti_local : f (A k) * f (starO 301 (A k)) = 1 := by
  have h : (3011:D 43)=1 := by
    change (↑(3011:ℕ) : D 43) = 1
    apply TrivSqZeroExt.ext
    · rw [VariableOrbitJacobiClass.cast 3011 1 (by decide),map_one,fst_one]
    · rw [snd_natCast,snd_one]
  rw [←map_mul,anti k hk,map_pow,map_pow,map_ofNat,h,one_pow,one_pow]

theorem scope : ∃ l : B 43, Log (f (A k)) l ∧ (2:ℕ) • ((2:ℕ) • ell 43 2 3 l) ≠ 0 := by
  obtain ⟨l,hl,e⟩ := detect k hk
  refine ⟨l,hl,?_⟩
  rw [e]
  split <;> decide

theorem local_nonunit (u : U 301) (x : O 301) :
    ¬(43:O 301) ∣ A k - (u:O 301)*x^43 :=
  VariableOrbitJacobiClass.local_nonunit f f_gen (anti_local k hk) (ell 43 2 3)
    torsion_zero (scope k hk) u x

theorem nonprincipal {I : Ideal (O 301)} (h : Ideal.span {A k} = I^43) : ¬I.IsPrincipal :=
  VariableOrbitJacobiClass.nonprincipal f f_gen (anti_local k hk) (ell 43 2 3)
    torsion_zero (scope k hk) h

theorem witness : ∃ I : Ideal (O 301), Ideal.span {A k} = I^43 ∧ ¬I.IsPrincipal := by
  obtain ⟨I,hI⟩ := VariableR301JacobiVirtual.ideal_power k hk
  exact ⟨I,hI,nonprincipal k hk hI⟩

#print axioms witness
#print axioms local_nonunit

end
end Proofs.Beal.VariableR301JacobiClass
