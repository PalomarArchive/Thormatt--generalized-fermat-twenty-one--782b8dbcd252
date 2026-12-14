module

public import Proofs.Beal.VariableSplitSymbolCochain
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.Tactic

/-! # Inertia for a cyclic cochain

When A and 1-A are local units, all factors in the cyclic product for A
are local units. Away from the residue characteristics dividing q, the
same holds for the nonconstant factors of the normalizing product.
An inertia element acting on a local unit through μ_q must fix it.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolSupport
open NumberField IsDedekindDomain VariableSplitSymbolCochain VariableSplitSymbolProduct Finset
noncomputable section
set_option maxHeartbeats 650000

variable {M : Type*} [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))

theorem unit_pow {x : M} {n : ℕ} (hn : n ≠ 0) (h : v.valuation M (x^n) = 1) :
    v.valuation M x = 1 := by
  rw [map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).mp h

theorem unit_diff {z : M} {n : ℕ} (hn : n ≠ 0) (hp : (n : 𝓞 M) ∉ v.asIdeal)
    (hz : z^n = 1) (hne : z ≠ 1) :
    v.valuation M (1-z) = 1 := by
  have hu := unit_pow v hn (by rw [hz,map_one] : v.valuation M (z^n) = 1)
  refine (v.valuation M).map_sub_le (map_one _).le hu.le |>.eq_or_lt.resolve_right ?_
  intro small
  have hs (i : ℕ) : v.valuation M (1-z^i) < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,show 1-z^i*z = (1-z^i)*z + (1-z) by ring]
      exact (v.valuation M).map_add_lt (by rw [map_mul,hu,mul_one]; exact ih) small
  have hsum : v.valuation M (∑ i ∈ range n, (1-z^i)) < 1 :=
    (v.valuation M).map_sum_lt one_ne_zero (fun i _ => hs i)
  have hzero : ∑ i ∈ range n, z^i = 0 := by
    apply (mul_eq_zero.mp (show (z-1) * (∑ i ∈ range n, z^i) = 0 by
      rw [mul_geom_sum,hz,sub_self])).resolve_left
    exact sub_ne_zero.mpr hne
  have hu' := (v.valuation_eq_one_iff_notMem (K:=M)).mpr hp
  simp only [map_natCast] at hu'
  simp [sum_sub_distrib,hzero,hu'] at hsum

/-- Extend the inertia congruence to units of the local ring. -/
theorem inertia_lt {K : Type*} [Field K] [Algebra K M] {g : Gal(M/K)}
    (hg : g ∈ v.asIdeal.inertia Gal(M/K)) {x : M} (hx : v.valuation M x = 1) :
    v.valuation M (x-g x) < 1 := by
  obtain ⟨a,⟨b,hb⟩,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have small (r : 𝓞 M) : v.valuation M (g r-r) < 1 :=
    (v.valuation_lt_one_iff_mem _).mpr (Ideal.mem_inertia.mp hg r)
  have hub : v.valuation M (b : M) = 1 :=
    (v.valuation_eq_one_iff_notMem (K:=M)).mpr hb
  have hgb : v.valuation M (g b) = 1 := by
    refine Eq.trans ((v.valuation M).map_eq_of_sub_lt ?_) hub
    rw [hub]
    exact small b
  change x*(b:M) = (a:M) at he
  have he' := congrArg g he
  rw [map_mul] at he'
  have e : (x-g x)*g b = x*(g b-b) - (g a-a) := by rw [←he',←he]; ring
  rw [←mul_one (v.valuation M _),←hgb,←map_mul,e,hgb]
  exact (v.valuation M).map_sub_lt (by rw [map_mul,hx,one_mul]; exact small b) (small a)

variable {q : ℕ} [NeZero q] {ξ α β γ : M}

theorem inertia_zero {K : Type*} [Field K] [Algebra K M] {g : Gal(M/K)}
    (hg : g ∈ v.asIdeal.inertia Gal(M/K)) (hp : (q : 𝓞 M) ∉ v.asIdeal)
    (prim : IsPrimitiveRoot ξ q) {x : M} (hx : v.valuation M x = 1)
    {k : ZMod q} (act : g • x = ξ^k.val * x) : k = 0 := by
  apply VariableSplitSymbolCochain.unique prim
  rw [ZMod.val_zero,pow_zero]
  by_contra hn
  have hq : (ξ^k.val)^q = 1 := by rw [pow_right_comm,prim.pow_eq_one,one_pow]
  have hu := unit_diff v (NeZero.ne q) hp hq hn
  have h := inertia_lt v hg hx
  change g x = _ at act
  rw [act,←one_sub_mul,map_mul,hu,hx,one_mul] at h
  exact lt_irrefl _ h

theorem unit_G (prim : IsPrimitiveRoot ξ q) (ha : v.valuation M (α^q) = 1)
    (hb : v.valuation M (1-α^q) = 1) : v.valuation M (G q ξ α) = 1 := by
  have hξ := unit_pow v (NeZero.ne q)
    (by rw [prim.pow_eq_one,map_one] : v.valuation M (ξ^q) = 1)
  have hα := unit_pow v (NeZero.ne q) ha
  let f := fun i : ℕ => v.valuation M (1-ξ^i*α)
  have fle (i : ℕ) : f i ≤ 1 :=
    (v.valuation M).map_sub_le (map_one _).le (by rw [map_mul,map_pow,hξ,hα,one_pow,mul_one])
  have pf : ∏ i ∈ range q, f i = 1 := by
    unfold f
    rw [←map_prod,←P,cycle prim,hb]
  rw [G,map_prod]
  refine prod_eq_one fun i hi => ?_
  have e : f i = 1 := by
    apply le_antisymm (fle i)
    rw [←mul_prod_erase _ _ hi] at pf
    exact pf.symm.le.trans (mul_le_of_le_one_right'
      (prod_le_one fun j _ => fle j))
  rw [map_pow]
  change f i ^ i = 1
  rw [e,one_pow]

theorem unit_G_one (prim : IsPrimitiveRoot ξ q) (hp : (q : 𝓞 M) ∉ v.asIdeal) :
    v.valuation M (G q ξ 1) = 1 := by
  rw [G,map_prod]
  refine prod_eq_one fun i hi => ?_
  by_cases h : i = 0
  · simp [h]
  have e : ξ^i ≠ 1 := by
    intro he
    exact h (prim.pow_inj (mem_range.mp hi) (NeZero.pos q) (by rw [he,pow_zero]))
  have hq : (ξ^i)^q = 1 := by rw [pow_right_comm,prim.pow_eq_one,one_pow]
  rw [mul_one,map_pow,unit_diff v (NeZero.ne q) hp hq e,one_pow]

theorem zero {K : Type*} [Field K] [Algebra K M]
    (d : Data q Gal(M/K) ξ α β γ) (hp : (q : 𝓞 M) ∉ v.asIdeal)
    (ha : v.valuation M (α^q) = 1) (hb : v.valuation M (β^q) = 1)
    {g : Gal(M/K)} (hg : g ∈ v.asIdeal.inertia Gal(M/K)) :
    d.m g = 0 ∧ d.n g = 0 ∧ d.c g = 0 := by
  have hm := inertia_zero v hg hp d.prim (unit_pow v (NeZero.ne q) ha) (d.m_spec g)
  have hn := inertia_zero v hg hp d.prim (unit_pow v (NeZero.ne q) hb) (d.n_spec g)
  have hu : v.valuation M (γ^q) = 1 := by
    rw [d.pair] at hb
    rw [d.root,map_div₀,unit_G v d.prim ha hb,unit_G_one v d.prim hp,div_one]
  refine ⟨hm,hn,inertia_zero v hg hp d.prim (unit_pow v (NeZero.ne q) hu) ?_⟩
  simpa [hm,normalized,P] using d.c_action g

#print axioms unit_diff
#print axioms zero

end
end Proofs.Beal.VariableSplitSymbolSupport
