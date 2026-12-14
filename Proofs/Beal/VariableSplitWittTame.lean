module

public import Proofs.Beal.VariableSplitWittInclude
import Mathlib.Tactic

/-! # The tame lift and its compatibility with every coefficient map -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittTame
open Polynomial VariableWitt VariableAmbient
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K 29] [CharP L 29]

def power (L : Type*) [Field L] [Finite L] [CharP L 29] (n : ℕ) (hn : n.Coprime 29) :
    T 29 L →+* T 29 L :=
  AdjoinRoot.lift (AdjoinRoot.of (phi 29 L)) ((ξ 29 L)^n) (by
    rw [eval₂_eq_eval_map]
    simp only [phi,map_cyclotomic]
    exact ((ξ_primitive 29 L).pow_of_coprime n hn).isRoot_cyclotomic (by decide))

theorem power_base (n : ℕ) (hn : n.Coprime 29) (x : U 29 L) :
    power L n hn (AdjoinRoot.of (phi 29 L) x) = AdjoinRoot.of (phi 29 L) x :=
  AdjoinRoot.lift_of _

theorem power_root (n : ℕ) (hn : n.Coprime 29) :
    power L n hn (ξ 29 L) = (ξ 29 L)^n := AdjoinRoot.lift_root _

theorem cancel (a b : ℕ) (ha : a.Coprime 29) (hb : b.Coprime 29) (p : a*b=30)
    (x : T 29 L) : power L a ha (power L b hb x) = x := by
  have h : (power L a ha).comp (power L b hb) = RingHom.id (T 29 L) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      simp only [RingHom.comp_apply,power_base,RingHom.id_apply]
    · change power L a ha (power L b hb (ξ 29 L)) = ξ 29 L
      rw [power_root,map_pow,power_root,←pow_mul,p,pow_succ,(ξ_primitive 29 L).pow_eq_one,one_mul]
  exact DFunLike.congr_fun h x

def tame (L : Type*) [Field L] [Finite L] [CharP L 29] : T 29 L ≃+* T 29 L :=
  { power L 2 (by decide) with
    invFun := power L 15 (by decide)
    left_inv := cancel 15 2 (by decide) (by decide) rfl
    right_inv := cancel 2 15 (by decide) (by decide) rfl }

theorem base (x : U 29 L) : tame L (AdjoinRoot.of (phi 29 L) x) = AdjoinRoot.of (phi 29 L) x :=
  power_base 2 (by decide) _

theorem root (L : Type*) [Field L] [Finite L] [CharP L 29] :
    tame L (ξ 29 L) = (ξ 29 L)^2 := power_root 2 (by decide)

theorem fixed (x : W 29 L) : tame L (incl 29 L x) = incl 29 L x := base _

theorem natural (i : K →+* L) (y : T 29 K) :
    VariableSplitWittInclude.ext i (tame K y) = tame L (VariableSplitWittInclude.ext i y) := by
  let f := VariableSplitWittInclude.ext i
  have e : f.comp (tame K).toRingHom = (tame L).toRingHom.comp f := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      change f (tame K (AdjoinRoot.of (phi 29 K) x)) = tame L (f (AdjoinRoot.of (phi 29 K) x))
      rw [base,show f _ = _ from VariableSplitWittInclude.base i x,base]
    · change f (tame K (ξ 29 K)) = tame L (f (ξ 29 K))
      rw [root,map_pow,show f _ = _ from VariableSplitWittInclude.root i,root]
  exact DFunLike.congr_fun e y

#print axioms tame
#print axioms root
#print axioms natural

end
end Proofs.Beal.VariableSplitWittTame
