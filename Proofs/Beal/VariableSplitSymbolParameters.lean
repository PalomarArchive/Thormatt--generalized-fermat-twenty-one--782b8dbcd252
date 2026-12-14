module

public import Proofs.Beal.VariableSplitSymbolDisk
public import Mathlib.Algebra.Ring.Action.Field
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-! # Translated parameters inside the fraction field of a formal disk

Translation is invertible on the polynomial ring, so these two
parameters are always independent. Coefficientwise field automorphisms
fixing their constant coefficients and k fix the whole generic field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolParameters
open VariableSplitSymbolDisk
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

abbrev K (k : Type*) [Field k] := FractionRing (MvPolynomial I k)

abbrev ground (k : Type*) [Field k] : k →+* K k :=
  (algebraMap (MvPolynomial I k) (K k)).comp MvPolynomial.C

def coord (k : Type*) [Field k] (i : I) : K k :=
  algebraMap (MvPolynomial I k) (K k) (MvPolynomial.X i)

variable {k L : Type*} [Field k] [Field L] (ι : k →+* L) (u : I → L)

def shift : MvPolynomial I L →+* MvPolynomial I L :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (u i) + MvPolynomial.X i)

private theorem shift_inj : Function.Injective (shift u) := by
  have h : (shift (-u)).comp (shift u) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,shift,MvPolynomial.eval₂Hom_C,RingHom.id_apply]
    · intro i
      simp only [RingHom.comp_apply,shift,MvPolynomial.eval₂Hom_X',map_add,
        MvPolynomial.eval₂Hom_C,RingHom.id_apply,Pi.neg_apply,map_neg,add_neg_cancel_left]
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (shift (-u)) (shift u) from fun p => DFunLike.congr_fun h p)

def poly : MvPolynomial I k →+* F L :=
  (inc L).comp (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((shift u).comp (MvPolynomial.map ι)))

theorem poly_inj : Function.Injective (poly ι u) :=
  (IsFractionRing.injective (R L) (F L)).comp
    ((MvPolynomial.coe_injective I L).comp
      ((shift_inj u).comp (MvPolynomial.map_injective ι ι.injective)))

private theorem poly_C (a : k) : poly ι u (MvPolynomial.C a) = const L (ι a) := by
  simp only [poly,shift,const,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_C]

private theorem poly_X (i : I) : poly ι u (MvPolynomial.X i) =
    inc L (MvPowerSeries.C (u i) + MvPowerSeries.X i) := by
  simp only [poly,shift,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X',
    map_add,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_C,MvPolynomial.coe_X]

def emb : K k →+* F L := IsFractionRing.lift (poly_inj ι u)

theorem emb_ground (a : k) : emb ι u (ground k a) = const L (ι a) := by
  rw [emb,ground,RingHom.comp_apply,IsFractionRing.lift_algebraMap,poly_C]

theorem emb_coord (i : I) : emb ι u (coord k i) =
    inc L (MvPowerSeries.C (u i) + MvPowerSeries.X i) := by
  rw [emb,coord,IsFractionRing.lift_algebraMap,poly_X]

theorem read_coord (i : I) : Reads (emb ι u (coord k i)) (u i) := by
  refine ⟨_,(emb_coord ι u i).symm,?_⟩
  rw [cc,map_add,MvPowerSeries.constantCoeff_C,MvPowerSeries.constantCoeff_X,add_zero]

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] (g : Γ)

def coeff (L : Type*) [Field L] [MulSemiringAction Γ L] (g : Γ) : R L ≃+* R L where
  __ := MvPowerSeries.map (MulSemiringAction.toRingHom Γ L g)
  invFun := MvPowerSeries.map (MulSemiringAction.toRingHom Γ L g⁻¹)
  left_inv p := by
    apply MvPowerSeries.ext
    intro n
    exact inv_smul_smul g (MvPowerSeries.coeff n p)
  right_inv p := by
    apply MvPowerSeries.ext
    intro n
    exact smul_inv_smul g (MvPowerSeries.coeff n p)

def act (L : Type*) [Field L] [MulSemiringAction Γ L] (g : Γ) : F L ≃+* F L :=
  IsFractionRing.ringEquivOfRingEquiv (coeff L g)

private theorem act_inc (p : R L) : act L g (inc L p) =
    inc L (MvPowerSeries.map (MulSemiringAction.toRingHom Γ L g) p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := F L) (L := F L) (coeff L g) p

theorem act_read {a : F L} {x : L} (r : Reads a x) :
    Reads (act L g a) (g • x) := by
  obtain ⟨p,rfl,rfl⟩ := r
  exact ⟨_,(act_inc g p).symm,MvPowerSeries.constantCoeff_map _ _⟩

theorem act_fixed (hk : ∀ a : k, g • ι a = ι a) (hu : ∀ i : I, g • u i = u i)
    (v : K k) : act L g (emb ι u v) = emb ι u v := by
  let f := MulSemiringAction.toRingHom Γ L g
  have h : (act L g).toRingHom.comp (poly ι u) = poly ι u := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change act L g _ = _
      rw [poly_C,const,RingHom.comp_apply,act_inc,MvPowerSeries.map_C]
      exact congrArg _ (congrArg MvPowerSeries.C (show f (ι a) = ι a from hk a))
    · intro i
      change act L g _ = _
      rw [poly_X,act_inc,map_add,MvPowerSeries.map_C,MvPowerSeries.map_X]
      rw [show (MulSemiringAction.toRingHom Γ L g) (u i) = u i from hu i]
  have e (p : MvPolynomial I k) : act L g (poly ι u p) = poly ι u p :=
    DFunLike.congr_fun h p
  obtain ⟨p,r,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial I k) v
  rw [emb,map_div₀,map_div₀,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap,e,e]

#print axioms emb_ground
#print axioms read_coord
#print axioms act_read
#print axioms act_fixed
end
end Proofs.Beal.VariableSplitSymbolParameters
