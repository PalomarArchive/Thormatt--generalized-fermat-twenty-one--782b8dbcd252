module

public import Proofs.Beal.VariableOrbitBasis
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A single dual vector for a finite orbit of arbitrary shape

A nontrivial power residue of the torsion generator is detected separately.
On the real factors, a dual convolution recovers every coefficient up to a
constant. The group indexing the translates need only be finite abelian.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMatrix
open NumberField VariableOrbitBasis
noncomputable section
set_option maxHeartbeats 650000

variable {q : ℕ} [Fact q.Prime] {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

local notation "F" => ZMod q

structure Dual (row dual : H → F) (c : F) : Prop where
  convolution : ∀ d : H, ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - c

variable {row dual : H → ZMod q} {c : ZMod q}

theorem Dual.shifted (h : Dual row dual c) (i k : H) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - c := by
  have eq := h.convolution (i-k)
  simp only [sub_eq_zero] at eq
  rw [←eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j)*dual (j+k) = row (i-k+(j+k))*dual (j+k)
  rw [show i-k+(j+k)=i+j by abel]

theorem Dual.constant (h : Dual row dual c) (e : H → F)
    (vanish : ∀ j, ∑ i, e i * row (i+j) = 0) : ∀ i, e i = e 0 := by
  have recover (k : H) : e k=(∑ i, e i)*c := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i*((if i=k then 1 else 0)-c) := by
        simp [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
      _ = ∑ i, e i*(∑ j, row (i+j)*dual (j+k)) := by simp_rw [h.shifted]
      _ = ∑ j, (∑ i, e i*row (i+j))*dual (j+k) := by
        simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [vanish]
  exact fun i => (recover i).trans (recover 0).symm

variable {K : Type*} [Field K] [NumberField K] {M : Type*} [CommMonoid M]
local notation "U" => (𝓞 K)ˣ

omit [AddCommGroup H] [Fintype H] in
theorem to_sum {μ : M} (hμ : IsPrimitiveRoot μ q) (e : H → F) (l : Finset H) :
    μ^((∑ i ∈ l, e i).val) = ∏ i ∈ l, μ^(e i).val := by
  induction l using Finset.induction_on with
  | empty => simp
  | insert i l hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,ZMod.val_add,
      ←pow_eq_pow_mod _ hμ.pow_eq_one,pow_add,ih]

omit [NumberField K] in
theorem Dual.relation (h : Dual row dual c)
    {μ : M} (hμ : IsPrimitiveRoot μ q) {a : H → U} (f : H → U →* M)
    (zero : ∀ j w, f j (w^q)=1) (atRow : ∀ i j, f j (a i) = μ^(row (i+j)).val)
    {x : H → F} {w : U} (eq : word a x = w^q) : ∀ i, x i = x 0 := by
  apply h.constant
  intro j
  apply ZMod.val_injective
  apply hμ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [to_sum hμ,ZMod.val_zero,pow_zero,←zero j w,←eq,word,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,atRow,ZMod.val_mul,←pow_eq_pow_mod _ hμ.pow_eq_one,
    mul_comm, pow_mul]

def basis (t : U) (a : H → U) (i : H) : U := if i=0 then t else a i

omit [NumberField K] in
theorem split (t : U) (a : H → U) (x : H → F) :
    word (basis t a) x = t^(x 0).val * word a (fun i => if i=0 then 0 else x i) := by
  calc
    _ = ∏ i, (if i=0 then t^(x 0).val else 1) * (a i)^(if i=0 then (0:F) else x i).val := by
      apply Finset.prod_congr rfl
      intro h _
      by_cases e : h=0 <;> simp [basis,e]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_ite_eq',Finset.mem_univ,
        ite_true,word]

omit [NumberField K] in
theorem Dual.independent (h : Dual row dual c)
    {μ : M} (hμ : IsPrimitiveRoot μ q) {a : H → U} (f : H → U →* M)
    (zero : ∀ j w, f j (w^q)=1) (atRow : ∀ i j, f j (a i) = μ^(row (i+j)).val)
    {t : U} (g : U →* M) (gz : ∀ w, g (w^q)=1) (ga : ∀ i, g (a i)=1)
    (gt : IsPrimitiveRoot (g t) q) : Independent q (basis t a) := by
  intro x w hw
  rw [split] at hw
  have test := congrArg g hw
  simp only [map_mul,word,map_prod,map_pow,ga,one_pow,Finset.prod_const_one,mul_one] at test
  rw [←map_pow g w q,gz] at test
  have z : x 0=0 := by
    apply ZMod.val_injective
    exact gt.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by simpa using test)
  rw [z,ZMod.val_zero,pow_zero,one_mul] at hw
  have e := h.relation hμ f zero atRow hw
  funext i
  by_cases hi : i=0
  · exact hi ▸ z
  · simpa using (show x i = 0 by simpa [hi] using e i)

#print axioms Dual.relation
#print axioms Dual.independent
end
end Proofs.Beal.VariableOrbitMatrix
