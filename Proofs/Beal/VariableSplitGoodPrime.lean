module

public import Proofs.Beal.VariableSplitGoodGraph
import all Proofs.Beal.VariableGoodPrime
import Mathlib.Tactic

/-! # Descent of normalized branch orders on the split cover

The splitting field of the abscissas of a reduced graph has degree
coprime to q. In this field the ordinate polynomial is a product of
linear factors with multiplicities. The local branch calculation
therefore gives the result even on the original field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGoodPrime
open Polynomial IsDedekindDomain NumberField VariableCover VariableMumford
  VariableGraph VariableSplitSymbol VariableSplitCoverAction VariableLocalization
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 250000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {K : Type*} [Field K] [NumberField K] {β d : K} [IsDedekindDomain (Cover q d)]

theorem representative (hβ : β^2=d) (ne : β ≠ 0) (P : ClassGroup (Cover q d)) :
    ∃ x : Kˣ, VariableSplitSigned.signedCharacter q hβ ne P =
      QuotientGroup.mk' (powers q K) x ∧ ∀ p : HeightOneSpectrum (𝓞 K),
      (∃ γ, p.valuation K (2*β)=γ^q) → (q:ℤ) ∣ WithZero.log (p.valuation K (x:K)) := by
  classical
  obtain ⟨u,v,mon,hd,_,cv,rfl⟩ := VariableSplitGoodGraph.reduced P
  let L := u.SplittingField
  let : NumberField L := NumberField.of_module_finite K L
  let : IsGalois K L := { to_normal := Normal.of_isSplittingField u }
  let i := algebraMap K L
  obtain ⟨p,np,hp,ep⟩ := norm_polynomial L (show d ≠ 0 by rw [←hβ]; exact pow_ne_zero _ ne)
    u v mon cv (SplittingField.splits u)
  let a : K[X]⁰ := ⟨p,mem_nonZeroDivisors_of_ne_zero np⟩
  refine ⟨ratio ne a,?_,?_⟩
  · rw [VariableSplitSigned.signedCharacter, ElevenKummerHom.descendIdealHom_mk0]
    change QuotientGroup.mk' (powers q K) (ratio ne (normGenerator (graphIdeal q d u v))) = _
    rw [VariableSplitSigned.generator_eq ne (graphIdeal q d u v) a hp]
  · have degree : (Module.finrank K L).Coprime q :=
      VariableFunctionNormTransfer.genus_coprime u hd
    apply VariableGoodPrime.order_descends degree β (ratio ne a:K)
    intro w good
    have nb : i β ≠ 0 := (_root_.map_ne_zero i).mpr ne
    have eq : i (ratio ne a:K) = (ratio nb (mappedPolynomial i a):L) :=
      congrArg Units.val (ratio_map i ne nb rfl a).symm
    change ∃ γ, w.valuation L (i (ratio ne a:K))=γ^q
    rw [eq]
    refine VariableSplitGoodGraph.ordinate nb (w.valuation L) good (u.map i).roots (v.map i) ?_ _ ep
    intro r hr
    have hs : u.map i ∣ branchPolynomial q (-(i d))-(v.map i)^2 := by
      simpa only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow, branchPolynomial,
        Polynomial.map_X, map_C, map_neg, Polynomial.map_neg] using map_dvd (mapRingHom i) cv
    have h := eval_eq_zero_of_dvd_of_eval_eq_zero hs
      (show (u.map i).eval r = 0 from (mem_roots (mon.map i).ne_zero).mp hr)
    simp only [branchPolynomial,eval_sub,eval_pow,eval_X,eval_C] at h
    rw [←map_pow,hβ]
    linear_combination h

#print axioms representative
end
end Proofs.Beal.VariableSplitGoodPrime
