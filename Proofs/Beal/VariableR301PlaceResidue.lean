module

public import Proofs.Beal.VariableR301PlacePrime
import Mathlib.Tactic

/-! # The completed residue field at the specified prime -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceResidue
open VariableR301PlacePrime VariableR301PlaceOrder WithZero
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

variable {x y : K}

theorem approx (hx : V x ≤ 1) : ∃ a : O, V (x - incl a) < 1 := by
  have dense : DenseRange ι := place.denseRange_algebraMap E
  have near : {u : K | V (u-x) < 1} ∈ 𝓝 x := by
    refine Valued.mem_nhds.mpr ⟨1,?_⟩
    intro y hy
    exact V.restrict_lt_one_iff.mp hy
  obtain ⟨_,hy,t,rfl⟩ := mem_closure_iff_nhds.mp (dense x) _ near
  change V (ι t-x) < 1 at hy
  have int : place.valuation E t ≤ 1 := by
    rw [←v_field,←sub_add_cancel (ι t) x]
    exact V.map_add_le hy.le hx
  obtain ⟨a,ha⟩ := place.exists_valuation_sub_lt_of_integer int 1
  refine ⟨a,?_⟩
  rw [V.map_sub_swap,←sub_add_sub_cancel _ (ι t) _]
  apply V.map_add_lt _ hy
  rw [incl,RingHom.comp_apply,←map_sub,v_field]
  exact ha

def r (x : K) : F := if h : V x ≤ 1 then red (approx h).choose else 0

theorem represents (hx : V x ≤ 1) : ∃ a : O, V (x-incl a) < 1 ∧ r x = red a :=
  ⟨_,(approx hx).choose_spec,by rw [r,dite_eq_left hx]⟩

theorem eq_red {a : O} (h : V (x-incl a) < 1) : r x = red a := by
  have hx : V x ≤ 1 := by
    rw [←sub_add_cancel x (incl a)]
    exact V.map_add_le h.le (v_bound a)
  obtain ⟨b,hb,e⟩ := represents hx
  rw [e,← sub_eq_zero,←map_sub,←v_small,map_sub,←sub_sub_sub_cancel_left _ _ x]
  exact V.map_sub_lt h hb

theorem from_O (a : O) : r (incl a) = red a := eq_red (by simp)
theorem nat (n : ℕ) : r n = n := by simpa using from_O n
theorem one : r 1 = 1 := by simpa using from_O 1
theorem zero : r 0 = 0 := by simpa using from_O 0

theorem sub (hx : V x ≤ 1) (hy : V y ≤ 1) : r (x-y) = r x - r y := by
  obtain ⟨a,ha,ea⟩ := represents hx
  obtain ⟨b,hb,eb⟩ := represents hy
  rw [ea,eb,←map_sub]
  apply eq_red
  rw [map_sub incl,sub_sub_sub_comm]
  exact V.map_sub_lt ha hb

theorem mul (hx : V x ≤ 1) (hy : V y ≤ 1) : r (x*y) = r x*r y := by
  obtain ⟨a,ha,ea⟩ := represents hx
  obtain ⟨b,hb,eb⟩ := represents hy
  rw [ea,eb,←map_mul]
  apply eq_red
  rw [map_mul,show x*y-incl a*incl b=(x-incl a)*y+incl a*(y-incl b) by ring]
  apply V.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans_lt ha
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (v_bound a)).trans_lt hb

theorem ker (hx : V x ≤ 1) : r x = 0 ↔ V x < 1 := by
  obtain ⟨a,ha,e⟩ := represents hx
  rw [e,←v_small]
  constructor
  · intro h
    rw [←sub_add_cancel x (incl a)]
    exact V.map_add_lt ha h
  · intro h
    rw [←sub_sub_cancel x (incl a)]
    exact V.map_sub_lt h ha

theorem unit (hx : V x ≤ 1) (hr : r x ≠ 0) : V x = 1 :=
  le_antisymm hx (not_lt.mp (mt (ker hx).mpr hr))

#print axioms approx
#print axioms mul
#print axioms ker

end
end Proofs.Beal.VariableR301PlaceResidue
