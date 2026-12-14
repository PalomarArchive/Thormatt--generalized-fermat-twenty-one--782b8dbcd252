module

public import Proofs.Beal.VariableSplitSymbolProduct
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! # Power roots with prescribed constant terms on a formal disk

Use two independent formal variables and the fraction field of the
power series ring. A fraction is regular at the origin with value x
when it comes from a power series with constant coefficient x.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolDisk
open VariableSplitSymbolProduct
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

abbrev I := Fin 2
abbrev R (L : Type*) := MvPowerSeries I L
abbrev F (L : Type*) [Field L] := FractionRing (R L)

variable {L : Type*} [Field L]
abbrev inc (L : Type*) [Field L] : R L →+* F L := algebraMap (R L) (F L)
abbrev cc (L : Type*) [Field L] : R L →+* L := MvPowerSeries.constantCoeff
abbrev const (L : Type*) [Field L] : L →+* F L := (inc L).comp MvPowerSeries.C

section Lift
open MvPowerSeries

private abbrev origin (L : Type*) [Field L] := Ideal.span (Set.range X : Set (R L))

private theorem zero_of_mem {p : R L} (h : p ∈ origin L) : cc L p = 0 := by
  have le : origin L ≤ RingHom.ker (cc L) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact constantCoeff_X i
  exact le h

private theorem mem_of_zero {p : R L} (h : cc L p = 0) : p ∈ origin L := by
  classical
  have e : Ideal.map (toAdicCompletionAlgEquiv I L).toRingEquiv (origin L) =
      (MvPolynomial.idealOfVars I L).map (algebraMap ..) := by
    unfold origin
    simp_rw [Ideal.map_span,←Set.range_comp]
    congr 2
    ext1
    simp [AdicCompletion.algebraMap_apply,←MvPolynomial.coe_X,toAdicCompletion_coe]
  rw [←Ideal.apply_mem_of_equiv_iff (f := (toAdicCompletionAlgEquiv I L).toRingEquiv),
    e,←AdicCompletion.ker_evalOneₐ_eq_map (MvPolynomial.idealOfVars I L) (MvPolynomial.fg_idealOfVars I L)]
  change AdicCompletion.evalOneₐ _ (toAdicCompletion I L p) = 0
  rw [toAdicCompletion,AdicCompletion.evalOneₐ_liftAlgHom]
  case hf =>
    intro _ _ h
    exact AlgHom.ext fun _ => by
      simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using
        truncTotal_sub_truncTotal_mem_pow_idealOfVars h (le_refl _) _
  have z : truncTotalAlgHom I L 1 p = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro i hi
    rw [coeff_truncTotal _ hi]
    have : i = 0 := (Finsupp.degree_eq_zero_iff i).mp (by omega)
    rw [this,coeff_zero_eq_constantCoeff_apply]
    exact h
  rw [z,map_zero]

theorem lift [CharZero L] {q : ℕ} [NeZero q] {x : L} (nx : x ≠ 0) {p : R L}
    (e : cc L p = x^q) : ∃ y : R L, y^q = p ∧ cc L y = x := by
  let f := Polynomial.X^q - Polynomial.C p
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (NeZero.ne q)
  have he : f.eval (C x) ∈ origin L := by
    apply mem_of_zero
    simp only [f,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      map_sub,map_pow,e,cc,constantCoeff_C,sub_self]
  have hu : IsUnit (f.derivative.eval (C x)) := by
    rw [isUnit_iff_constantCoeff]
    simp only [f,Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_C,
      sub_zero,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_natCast,
      map_mul,map_natCast,map_pow,constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q))
      (pow_ne_zero _ nx))
  obtain ⟨y,hy,h⟩ := HenselianRing.is_henselian f hm (C x) he
    (hu.map (Ideal.Quotient.mk (origin L)))
  refine ⟨y,?_,?_⟩
  · simpa only [Polynomial.IsRoot,f,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,sub_eq_zero] using hy
  · simpa only [cc,map_sub,constantCoeff_C,sub_eq_zero] using zero_of_mem h

end Lift

def Reads (a : F L) (x : L) : Prop := ∃ u : R L, inc L u = a ∧ cc L u = x

namespace Reads
variable {a b : F L} {x y : L}

theorem unique (h : Reads a x) (k : Reads a y) : x = y := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact congrArg _ ((IsFractionRing.injective (R L) (F L)) (hu.trans hv.symm))

theorem const_read (x : L) : Reads (const L x) x :=
  ⟨MvPowerSeries.C x,rfl,MvPowerSeries.constantCoeff_C x⟩

theorem one : Reads (1:F L) (1:L) := ⟨1,map_one _,map_one _⟩

theorem nz (h : Reads a x) (nx : x ≠ 0) : a ≠ 0 :=
  fun e => nx (h.unique ⟨0,(map_zero _).trans e.symm,map_zero _⟩)

theorem mul (h : Reads a x) (k : Reads b y) : Reads (a*b) (x*y) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u*v,map_mul _ _ _,map_mul _ _ _⟩

theorem sub (h : Reads a x) (k : Reads b y) : Reads (a-b) (x-y) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u-v,map_sub _ _ _,map_sub _ _ _⟩

theorem pow (h : Reads a x) (n : ℕ) : Reads (a^n) (x^n) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨u^n,map_pow _ _ _,map_pow _ _ _⟩

theorem inv (h : Reads a x) (nx : x ≠ 0) : Reads a⁻¹ x⁻¹ := by
  have n := h.nz nx
  obtain ⟨u,rfl,rfl⟩ := h
  refine ⟨u⁻¹,?_,MvPowerSeries.constantCoeff_inv u⟩
  rw [←mul_eq_one_iff_eq_inv₀ n,←map_mul,MvPowerSeries.inv_mul_cancel _ nx,map_one]

theorem div (h : Reads a x) (k : Reads b y) (ny : y ≠ 0) : Reads (a/b) (x/y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv ny)

theorem prod {ι : Type*} (s : Finset ι) {f : ι → F L} {g : ι → L}
    (h : ∀ i ∈ s, Reads (f i) (g i)) : Reads (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (L:=L))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weighted (h : Reads a x) (k : Reads b y) (q : ℕ) :
    Reads (G q a b) (G q x y) :=
  prod _ (fun i _ => (one.sub ((h.pow i).mul k)).pow i)

theorem prefix_value (h : Reads a x) (k : Reads b y) (i : ℕ) :
    Reads (P a b i) (P x y i) :=
  prod _ (fun j _ => one.sub ((h.pow j).mul k))

theorem normalized_value (h : Reads a x) (k : Reads b y) {c : F L} {z : L}
    (r : Reads c z) (nz : z ≠ 0) (i : ℕ) :
    Reads (normalized a b c i) (normalized x y z i) :=
  (h.prefix_value k i).div (r.pow i) (pow_ne_zero i nz)

theorem root [CharZero L] {q : ℕ} [NeZero q] (h : Reads a (x^q)) (nx : x ≠ 0) :
    ∃ b : F L, b^q = a ∧ Reads b x := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨y,hy,e⟩ := lift nx hu
  exact ⟨inc L y,by rw [←map_pow,hy],y,rfl,e⟩

end Reads
#print axioms lift
#print axioms Reads.root
#print axioms Reads.normalized_value
end
end Proofs.Beal.VariableSplitSymbolDisk
