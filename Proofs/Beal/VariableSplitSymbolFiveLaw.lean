module

public import Proofs.Beal.VariableSplitSymbolFiveChange
import Mathlib.Tactic

/-! # The compatible five-term cochain is additive

The five elementary defects are alternating determinants. The first
two pairs and the numerator of the third determine every entry.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFiveLaw
open VariableSplitSymbolCochain VariableSplitSymbolSwap VariableSplitSymbolFiveChange
open VariableSplitCocycle
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {ξ : L}

theorem cancels (d : Five q Γ ξ) (g t : Γ) :
    wedge d.X.m d.X.n g t - wedge d.Y.m d.Y.n g t + wedge d.R.m d.R.n g t -
      wedge d.S.m d.S.n g t + wedge d.Z.m d.Z.n g t = 0 := by
  obtain ⟨r,s,u,v,w⟩ := coordinates d g
  obtain ⟨r',s',u',v',w'⟩ := coordinates d t
  simp only [wedge,r,s,u,v,w,r',s',u',v',w']
  ring

variable [NeZero (2 : ZMod q)]

theorem defect {x y z : L} (d : Data q Γ ξ x y z) :
    Defect (C d) d.m d.n := single d.m_mul d.n_mul d.c_mul

theorem law (d : Five q Γ ξ) : Law d.χ := by
  intro g t
  unfold Five.χ
  linear_combination defect d.X g t - defect d.Y g t + defect d.R g t -
    defect d.S g t + defect d.Z g t + cancels d g t / 2

omit [NeZero (2 : ZMod q)] in
theorem same {x y z : L} (d : Data q Γ ξ x y z) (g t : Γ)
    (hx : g • x = t • x) (hy : g • y = t • y) (hz : g • z = t • z) :
    C d g = C d t := by
  have u : d.m g = d.m t := unique d.prim
    (mul_right_cancel₀ d.a ((d.m_spec g).symm.trans (hx.trans (d.m_spec t))))
  have v : d.n g = d.n t := unique d.prim
    (mul_right_cancel₀ d.b ((d.n_spec g).symm.trans (hy.trans (d.n_spec t))))
  have w : d.c g = d.c t := by
    apply unique d.prim
    apply mul_right_cancel₀ (VariableSplitSymbolProduct.normalized_ne d.prim d.pair d.b
      (d.m t).val)
    rw [←d.c_spec t,←hz,d.c_spec,u]
  rw [C,alternating,alternating,u,v,w]

#print axioms cancels
#print axioms law
#print axioms same
end
end Proofs.Beal.VariableSplitSymbolFiveLaw
