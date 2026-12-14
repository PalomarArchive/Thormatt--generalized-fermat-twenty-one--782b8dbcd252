module

public import Proofs.Beal.VariableSplitPlaceResidue
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Tactic

/-! # Contraction by the 29th power on the principal units -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTame
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceResidue VariableSplitPlaceOrder
open WithZero Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {x y : K} {a b : F}

structure Rep (x : K) (a : F) : Prop where
  int : V x ≤ 1
  eq : r x = a

namespace Rep

theorem one : Rep 1 1 := ⟨by simp, VariableSplitPlaceResidue.one⟩
theorem zero : Rep 0 0 := ⟨by simp, VariableSplitPlaceResidue.zero⟩
theorem of_O (x : O) : Rep (incl x) (red x) := ⟨v_bound x, from_O x⟩

theorem unit (h : Rep x a) (ha : a ≠ 0) : V x = 1 :=
  VariableSplitPlaceResidue.unit h.int (h.eq ▸ ha)

theorem ne (h : Rep x a) (ha : a ≠ 0) : x ≠ 0 := by
  intro e
  simpa [e] using h.unit ha

theorem mul (h : Rep x a) (g : Rep y b) : Rep (x*y) (a*b) :=
  ⟨by rw [map_mul]; exact (mul_le_of_le_one_right zero_le g.int).trans h.int,
   by rw [VariableSplitPlaceResidue.mul h.int g.int,h.eq,g.eq]⟩

theorem sub (h : Rep x a) (g : Rep y b) : Rep (x-y) (a-b) :=
  ⟨V.map_sub_le h.int g.int,by rw [VariableSplitPlaceResidue.sub h.int g.int,h.eq,g.eq]⟩

theorem neg (h : Rep x a) : Rep (-x) (-a) := by simpa using zero.sub h
theorem add (h : Rep x a) (g : Rep y b) : Rep (x+y) (a+b) := by simpa using h.sub g.neg

theorem inv (h : Rep x a) (ha : a ≠ 0) : Rep x⁻¹ a⁻¹ := by
  have u : V x⁻¹ ≤ 1 := by rw [map_inv₀,h.unit ha,inv_one]
  refine ⟨u,?_⟩
  apply mul_right_cancel₀ ha
  rw [inv_mul_cancel₀ ha,← h.eq,← VariableSplitPlaceResidue.mul u h.int,
    inv_mul_cancel₀ (h.ne ha),VariableSplitPlaceResidue.one]

theorem pow (h : Rep x a) (n : ℕ) : Rep (x^n) (a^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} {g : ι → F}
    (h : ∀ i, Rep (f i) (g i)) : Rep (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha]; exact (h a).add ih

theorem prod {ι : Type*} {s : Finset ι} {f : ι → K} {g : ι → F}
    (h : ∀ i, Rep (f i) (g i)) : Rep (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih => rw [prod_insert ha,prod_insert ha]; exact (h a).mul ih

theorem close (h : Rep x a) (g : Rep y a) : V (x-y) < 1 :=
  (ker (h.sub g).int).mp ((h.sub g).eq.trans (sub_self a))

theorem near (h : Rep x a) (g : V (y-x) < 1) : Rep y a := by
  have hy : V y ≤ 1 := by rw [←sub_add_cancel y x]; exact V.map_add_le g.le h.int
  exact ⟨hy,sub_eq_zero.mp (by rw [←h.eq,←VariableSplitPlaceResidue.sub hy h.int]
                               exact (ker (V.map_sub_le hy h.int)).mpr g)⟩

theorem bound (h : Rep x a) (g : Rep y a) : V (x-y) ≤ V (χ-1) := by
  rw [←depth_le,←formula,←formula,at_ξ,small]
  exact h.close g

theorem geom (h : Rep x 1) (g : Rep y 1) (n : ℕ) :
    Rep (∑ i ∈ range n, x^i * y^(n-1-i)) n := by
  simpa using sum (s:=range n) (fun i => (h.pow i).mul (g.pow (n-1-i)))

theorem contract (h : Rep x 1) (g : Rep y 1) :
    V (x^29-y^29) ≤ V (χ-1) * V (x-y) := by
  have e : Rep (∑ i ∈ range 29, x^i * y^(29-1-i)) 0 := by
    simpa only [ZMod.natCast_self] using h.geom g 29
  rw [←geom_sum₂_mul,map_mul]
  exact mul_le_mul_left (by simpa using e.bound zero) _

theorem unique (h : Rep x 1) (g : Rep y 1) (e : x^28 = y^28) : x = y := by
  have b := h.geom g 28
  have z := geom_sum₂_mul x y 28
  rw [e,sub_self] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (b.ne (by decide)))

end Rep

theorem root (h : Rep x 1) : ∃! t : K, Rep t 1 ∧ t^28 = x := by
  let u : ℕ → K := Nat.rec 1 (fun _ y => x⁻¹ * y^29)
  have step (n : ℕ) : u (n+1) = x⁻¹ * (u n)^29 := rfl
  have hu (n : ℕ) : Rep (u n) 1 := by
    induction n with
    | zero => exact Rep.one
    | succ n ih =>
      rw [step]
      simpa only [inv_one,one_pow,mul_one] using (h.inv one_ne_zero).mul (ih.pow 29)
  have gap (N m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) :
      V (u m - u n) ≤ V ((χ-1)^N) := by
    induction N generalizing m n with
    | zero => simpa using ((hu m).close (hu n)).le
    | succ N ih =>
      cases m with
      | zero => omega
      | succ m =>
        cases n with
        | zero => omega
        | succ n =>
          rw [step,step,← mul_sub,map_mul,map_inv₀,h.unit one_ne_zero,inv_one,one_mul,
            pow_succ' (χ-1),map_mul]
          exact ((hu m).contract (hu n)).trans (mul_le_mul_right (ih m n (by omega) (by omega)) _)
  have smallπ : V (χ-1) < 1 := (small _).mp at_ξ.ge
  have smallPow := (Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff.mp
    (Valued.tendsto_zero_pow_of_v_lt_one smallπ)
  have cauchy : CauchySeq u := by
    apply (Valued.hasBasis_uniformity K ℤᵐ⁰).cauchySeq_iff.mpr
    intro i _
    obtain ⟨N,hN⟩ := eventually_atTop.mp (smallPow i trivial)
    refine ⟨N,?_⟩
    intro m hm n hn
    change V.restrict (u n-u m) < i.val
    apply lt_of_le_of_lt _ (hN N le_rfl)
    exact V.restrict_le_iff.mpr (gap N n m hn hm)
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete cauchy
  have mem : Rep t 1 := by
    have near : {y : K | V (y-t)<1} ∈ 𝓝 t := by
      refine Valued.mem_nhds.mpr ⟨1,?_⟩
      intro y hy
      exact V.restrict_lt_one_iff.mp hy
    obtain ⟨n,hn⟩ := (ht.eventually near).exists
    apply (hu n).near
    rw [V.map_sub_swap]
    exact hn
  have fixed : t = x⁻¹ * t^29 := by
    have ht' : Tendsto (fun n => x⁻¹*(u n)^29) atTop (𝓝 t) :=
      ht.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique ht' (tendsto_const_nhds.mul (ht.pow 29))
  have pow : t^28 = x := by
    rw [pow_succ,←mul_assoc] at fixed
    have e := mul_right_cancel₀ (mem.ne one_ne_zero) ((one_mul t).trans fixed)
    have f := congrArg (x * ·) e
    rw [mul_one,mul_inv_cancel_left₀ (h.ne one_ne_zero)] at f
    exact f.symm
  exact ⟨t,⟨mem,pow⟩,fun _ h' => h'.1.unique mem (h'.2.trans pow.symm)⟩

#print axioms root
#print axioms Rep.contract
#print axioms Rep.unique

end
end Proofs.Beal.VariableSplitPlaceTame
