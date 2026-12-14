module

public import Proofs.Beal.VariableSplitSymbolParameters
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! # Order of a polynomial translated to a generic point of a prime divisor

In characteristic zero a nonconstant polynomial has a nonzero partial
derivative. Its total degree drops, so at the generic point the linear
part of the translated polynomial is nonzero. This gives order one.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolDiskOrder
open VariableSplitSymbolDisk VariableSplitSymbolParameters
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {k L : Type*} [Field k] [Field L] {p : MvPolynomial I k}

private theorem degree_drop (p : MvPolynomial I k) (i : I) (n : 0 < p.totalDegree) :
    (pderiv i p).totalDegree < p.totalDegree := by
  apply Nat.lt_of_le_pred n
  apply Finset.sup_le
  intro d hd
  rw [mem_support_iff,coeff_pderiv] at hd
  have h : d + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have hh : Finsupp.degree (d + Finsupp.single i 1) ≤ p.totalDegree := le_totalDegree h
  rw [map_add,Finsupp.degree_single] at hh
  change Finsupp.degree d ≤ _
  rw [Nat.pred_eq_sub_one]
  omega

private theorem some_partial [CharZero k] (hp : Irreducible p) :
    ∃ i : I, ¬p ∣ pderiv i p := by
  have nc (a : k) : p ≠ C a := by
    intro e
    have na : a ≠ 0 := fun h => hp.ne_zero (by rw [e,h,map_zero])
    exact hp.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr na).map C)
  have n : 0 < p.totalDegree := by
    by_contra! h
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    exact nc _ eq
  by_contra! h
  have dz (i : I) : pderiv i p = 0 := by
    by_contra nz
    exact (degree_drop p i n).not_ge (totalDegree_le_of_dvd_of_isDomain (h i) nz)
  apply nc (p.coeff 0)
  ext d
  by_cases hd : d = 0
  · simp [hd]
  have hi : ∃ i, d i ≠ 0 := by
    by_contra! z
    exact hd (Finsupp.ext z)
  obtain ⟨i,hi⟩ := hi
  have le : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hn := coeff_pderiv (i:=i) p (d - Finsupp.single i 1)
  simp only [dz,tsub_add_cancel_of_le le] at hn
  change (0:k) = _ at hn
  rw [coeff_C,ite_eq_right (Ne.symm hd)]
  exact (mul_eq_zero.mp hn.symm).resolve_right (by rw [←Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

variable (ι : k →+* L) (u : I → L)

def translate : MvPolynomial I k →+* R L :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((shift u).comp (MvPolynomial.map ι))

theorem emb_poly (p : MvPolynomial I k) :
    emb ι u (algebraMap (MvPolynomial I k) (K k) p) = inc L (translate ι u p) :=
  IsFractionRing.lift_algebraMap (poly_inj ι u) p

theorem translate_inj : Function.Injective (translate ι u) :=
  fun _ _ h => poly_inj ι u (congrArg (inc L) h)

theorem point (p : MvPolynomial I k) :
    cc L (translate ι u p) = eval₂Hom ι u p := by
  have h : (cc L).comp (translate ι u) = eval₂Hom ι u := by
    apply ringHom_ext
    · intro a
      simp [translate,shift,cc]
    · intro i
      simp [translate,shift,cc]
  exact DFunLike.congr_fun h p

private theorem shift_partial (p : MvPolynomial I L) (i : I) :
    pderiv i (shift u p) = shift u (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p r hp hr => rw [map_add,map_add,hp,hr,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
    by_cases h : j = i <;> simp [shift,h]

private theorem linear_term (p : MvPolynomial I k) (i : I) :
    MvPowerSeries.coeff (Finsupp.single i 1) (translate ι u p) =
      eval₂Hom ι u (pderiv i p) := by
  rw [←point]
  change (shift u (MvPolynomial.map ι p)).coeff (Finsupp.single i 1) =
    (shift u (MvPolynomial.map ι (pderiv i p))).coeff 0
  rw [←pderiv_map,←shift_partial,coeff_pderiv]
  simp

theorem order_one [CharZero k] (hp : Irreducible p)
    (ker : ∀ a : MvPolynomial I k, eval₂Hom ι u a = 0 ↔ p ∣ a) :
    (translate ι u p).order = 1 := by
  obtain ⟨i,hi⟩ := some_partial hp
  have hn : MvPowerSeries.coeff (Finsupp.single i 1) (translate ι u p) ≠ 0 := by
    rw [linear_term,ne_eq,ker]
    exact hi
  change (translate ι u p).order = ((1 : ℕ) : ℕ∞)
  refine MvPowerSeries.order_eq_nat.mpr ⟨⟨_,hn,Finsupp.degree_single i 1⟩,?_⟩
  intro d hd
  have h := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw [h,MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (point ι u p).trans ((ker p).mpr (dvd_refl p))

theorem order_zero (ker : ∀ a : MvPolynomial I k, eval₂Hom ι u a = 0 ↔ p ∣ a)
    {a : MvPolynomial I k} (h : ¬p ∣ a) : (translate ι u a).order = 0 := by
  by_contra e
  have hz := MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp e
  exact h ((ker a).mp ((point ι u a).symm.trans hz))

#print axioms order_one
#print axioms order_zero
#print axioms emb_poly
end
end Proofs.Beal.VariableSplitSymbolDiskOrder
