module

public import Proofs.Beal.VariableSplitPlaceAtoms
public import Proofs.Beal.VariableSplitUnitFormalIntegral
import Mathlib.Tactic

/-! # Signed ratios in the local field and the Laurent field -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlacePairs
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceAtoms
open VariableSplitSymbolJetSymbol VariableSplitSymbolJetPolynomial VariableSplitSymbolJetPlace
open VariableSplitUnitAction VariableSplitUnitClosed VariableSplitUnitObstruction
open VariableSplitFiltrationTop VariableSplitSingleBoundary
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def A (i j m : ℕ) : K := (1-M i 1)/(1+M (i+j) (m+1))

theorem prod (i j m : ℕ) : M i 1 * M j m = M (i+j) (m+1) := by
  simp only [M,pow_add,pow_one,mul_mul_mul_comm]
  ring

theorem complement (i j m : ℕ) : 1-A i j m = M i 1*(1+M j m)/(1+M (i+j) (m+1)) := by
  have n := (plus (i+j) (m+1)).unit.ne
  rw [A,one_sub_div n,←prod]
  ring

theorem left (i j m : ℕ) (h : ¬7 ∣ i) :
    Models data ((minus i h).entry / (plus (i+j) (m+1)).entry) (A i j m) :=
  (minus i h).models.div (plus _ _).models

theorem right (i j m : ℕ) :
    Models data ((monomial i 1).entry * (plus j m).entry / (plus (i+j) (m+1)).entry)
      (1-A i j m) := by
  rw [complement]
  exact ((monomial _ _).models.mul (plus _ _).models).div (plus _ _).models

theorem pair (i j m : ℕ) (h : ¬7 ∣ i) :
    ((minus i h).entry / (plus (i+j) (m+1)).entry).val +
    ((monomial i 1).entry * (plus j m).entry / (plus (i+j) (m+1)).entry).val = 1 := by
  have n := (plus (i+j) (m+1)).entry.nz
  rw [Entry.val_div,Entry.val_div,Entry.val_mul,←add_div,div_eq_one_iff_eq n,
    Model.value,Model.value,Model.value,Model.value,←map_mul,←map_add]
  apply congrArg form
  rw [bin,mon,bin,bin,pow_add,pow_succ,Polynomial.C_mul,Polynomial.C_neg]
  ring

theorem translate (n : Index) (e : ℕ) (d : Δ)
    (hd : e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex) :
    let r := rows.get n
    arg ι (d,n) = A (e*r.1) (e*r.2.1) r.2.2.1 := by
  have h : b d z = z^e ∧ b d ξ = ξ := by
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp
    · rw [b_z,ite_eq_right (by decide),b_ξ]
      refine ⟨?_,pow_one _⟩
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,VariableR203Kernel.hz.pow_eq_one]
  dsimp only [arg,VariableSplitUnitObstruction.A,VariableSplitUnitTarget.A,A,M]
  rw [map_div₀ (b d),map_sub (b d),map_one,map_mul (b d),map_pow (b d) z,map_add (b d),
    map_one,map_mul (b d),map_pow (b d) z,map_pow (b d) ξ,h.1,h.2,
    ←pow_mul z e,←pow_mul z e,mul_add]
  rw [map_div₀ ι,map_sub ι,map_one,map_mul ι,map_pow ι z,map_add ι,map_one,
    map_mul ι,map_pow ι z,map_pow ι ξ,pow_one]

#print axioms left
#print axioms right
#print axioms pair
#print axioms translate

end
end Proofs.Beal.VariableSplitPlacePairs
