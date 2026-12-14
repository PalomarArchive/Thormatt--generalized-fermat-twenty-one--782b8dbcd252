module

public import Proofs.Beal.VariableSplitThirdClasses
public import Proofs.Beal.VariableSplitSigned
public import Proofs.Beal.VariableSplitGraphNorm
public import Proofs.Beal.VariableSplitThirdNonpower
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # The signed character of the third twisted graph -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphCharacter
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableCover VariableMumford VariableSplitSymbol VariableSplitGraphScale VariableSplitGraphRotation VariableSplitThirdClasses VariableSplitGraphDoubled
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

open scoped nonZeroDivisors
local instance : Fact (Odd 29) := ⟨by decide⟩
variable [CharZero k] {β d c w : k} [IsDedekindDomain (Cover 29 d)]

theorem detect (hβ : β^2=d) (hb : β ≠ 0) {u v p : k[X]}
    (hp : p≠0)
    (eq : Ideal.relNorm k[X] (graph 29 d u v) = Ideal.span {p})
    {a b : k} (ha : a≠0) (hb' : b≠0) (ea : p.eval β = β^14*a) (eb : p.eval (-β) = β^14*b)
    (tr : VariableSplitSigned.signedCharacter 29 hβ hb
      (ClassGroup.mk0 (graphIdeal 29 d u v)) = 1) : ∃ z : k, z^29 = a/b := by
  let r : k[X]⁰ := ⟨p,mem_nonZeroDivisors_of_ne_zero hp⟩
  rw [VariableSplitSigned.signedCharacter,ElevenKummerHom.descendIdealHom_mk0] at tr
  change QuotientGroup.mk' (powers 29 k)
    (ratio hb (normGenerator (graphIdeal 29 d u v)))=1 at tr
  rw [VariableSplitSigned.generator_eq hb _ r eq] at tr
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff _).mp tr
  change z^29=ratio hb r at hz
  have n := pow_ne_zero 14 hb
  have ax : (r:k[X]).eval β ≠ 0 := ea.symm ▸ mul_ne_zero n ha
  have bx : (r:k[X]).eval (-β) ≠ 0 := eb.symm ▸ mul_ne_zero n hb'
  refine ⟨z,?_⟩
  rw [←Units.val_pow_eq_pow_val,hz,unramified hb r ax bx]
  change p.eval β/p.eval (-β) = a/b
  rw [ea,eb,mul_div_mul_left _ _ n]

theorem at_third (hb : β ≠ 0) (hc : c^29=(2*β)^2)
    (w : k) :
    Q₃ d β c w = ClassGroup.mk0 (graphIdeal 29 d (scaleRoots (poly w u₃) c)
      (C β * S c⁻¹ (poly w v₃))) := by
  have nc := scaled_nonzero hb hc
  rw [Q₃,point,cl]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact (congrArg (fun q => graph 29 d q (C β * S c⁻¹ (poly w v₃)))
    (normalized nc (poly w u₃))).trans (adjust (pow_ne_zero _ nc) _ _) |>.symm

theorem power (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2)
    (hw : IsPrimitiveRoot w 29) (na : VariableSplitThirdNonpower.N w ≠ 0)
    (nb : VariableSplitThirdNonpower.D w ≠ 0)
    (tr : VariableSplitSigned.signedCharacter 29 hβ hb (Q₃ d β c w) = 1) :
    ∃ z : k, z^29 = VariableSplitThirdNonpower.N w / VariableSplitThirdNonpower.D w := by
  let u := poly w u₃
  let v := poly w v₃
  have nc := scaled_nonzero hb hc
  have dd : d ≠ 0 := hβ ▸ pow_ne_zero 2 hb
  have e : scaleRoots u c ∣ branchPolynomial 29 (-d)-(C β*S c⁻¹ v)^2 := by
    rw [normalized nc]
    have j := curve hβ hb hc (VariableSplitThirdRelations.third hw).curve
    have a : IsUnit (C (c^u.natDegree)) := (isUnit_iff_ne_zero.mpr (pow_ne_zero _ nc)).map C
    exact (mul_dvd_mul a.dvd (dvd_refl (S c⁻¹ u))).trans (by rw [one_mul];exact j)
  obtain ⟨p,np,hp,ep⟩ := VariableGraph.norm_polynomial (AlgebraicClosure k) dd
    (scaleRoots u c) (C β*S c⁻¹ v) ((monic_scaleRoots_iff c).mpr (monic₃ w))
    e (IsAlgClosed.splits _)
  have dv : v.natDegree ≤ 13 :=
    (VariableSplitThirdPair.degree w v₃).trans (by decide)
  obtain ⟨a,b⟩ := VariableSplitGraphNorm.values (AlgebraicClosure k)
    (monic₃ w) (degree₃ w) dv nc ep
  rw [at_third hb hc w] at tr
  exact detect hβ hb np hp na nb a b tr

#print axioms power
#print axioms detect
#print axioms at_third

end
end Proofs.Beal.VariableSplitGraphCharacter
