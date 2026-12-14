module

public import Proofs.Beal.VariableSplitSymbolJetResidue
public import Proofs.Beal.VariableSplitSymbolTorsionLift
import Mathlib.Tactic

/-! # First and second residues of integral rational coefficients -/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLReduction
open VariableSplitSymbolJets VariableSplitSymbolJetResidue
open VariableSplitSymbolTorsionLift (up up_red up_injective)
noncomputable section
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

def res (hx : At p 0 x) : ZMod p :=
  VariableSplitSymbolTorsionLift.red (red hx)

theorem res_sub (hx : At p 0 x) (hy : At p 0 y) :
    res (hx.sub hy) = res hx - res hy := by
  rw [res,red_sub,map_sub];rfl

theorem res_add (hx : At p 0 x) (hy : At p 0 y) :
    res (hx.add hy) = res hx + res hy := by
  rw [res,red_add,map_add];rfl

theorem res_mul (hx : At p 0 x) (hy : At p 0 y) :
    res (hx.mul hy) = res hx * res hy := by
  rw [res,red_mul,map_mul];rfl

theorem res_int (n : ℤ) : res (At.int (p:=p) n)=n := by
  rw [res,red_int,map_intCast]

theorem red_nat (n : ℕ) : red (At.nat (p:=p) n)=n := by
  simpa using red_int (p:=p) n

theorem res_nat (n : ℕ) : res (At.nat (p:=p) n)=n := by
  rw [res,red_nat,map_natCast]

theorem up_res (hx : At p 0 x) :
    up (res hx)=red ((At.nat p).mul hx) := by
  rw [res,up_red,red_mul (At.nat p) hx,red_nat]

theorem res_zero (hx : At p 0 x) : res hx=0 ↔ At p 1 x := by
  rw [←up_injective.eq_iff,up_res,show up (0 : ZMod p)=0 by simp [up],red_zero]
  refine ⟨?_,fun q => At.prime.mul q⟩
  intro h nx
  have hp : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have t := h (mul_ne_zero hp nx)
  rw [padicValRat.mul hp nx,padicValRat.self (Fact.out : p.Prime).one_lt] at t
  omega

theorem res_eq (hx : At p 0 x) (hy : At p 0 y) :
    res hx=res hy ↔ At p 1 (x-y) := by
  rw [←sub_eq_zero,←res_sub,res_zero]

theorem res_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (h : ∀ i∈s, At p 0 (f i)) (e : ∀ i, ∀ hi : i∈s, res (h i hi)=g i) :
    res (At.sum s f h) = ∑ i∈s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z : At p 1 (∑ i∈(∅ : Finset ι), f i) := by rw [Finset.sum_empty];exact At.zero
    rw [Finset.sum_empty (f:=g),res_zero]
    exact z
  | insert i s hi ih =>
    have a := h i (Finset.mem_insert_self ..)
    have b := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi (f:=g),←e i (Finset.mem_insert_self ..),←ih b
      (fun j hj => e j (Finset.mem_insert_of_mem hj)),←res_add,res_eq,
      Finset.sum_insert hi,sub_self]
    exact At.zero

#print axioms res_zero
#print axioms res_sum
end
end Proofs.Beal.VariableSplitFiltrationLReduction
