module

public import Proofs.Beal.VariableSplitThirdData
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # Transferring graph coprimality from the residue of a cyclotomic integer -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphCoprime
open Polynomial VariableSplitThirdPair VariableSplitThirdData
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
abbrev F := ZMod 59

theorem primitive : IsPrimitiveRoot (4:F) 29 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide +kernel) (by decide))

variable {w : k}

theorem transfer [CharZero k] (hw : IsPrimitiveRoot w 29) (p : ℤ[X])
    (h : aeval w p=0) : aeval (4:F) p=0 := by
  have hv := minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by decide)) h
  rw [←cyclotomic_eq_minpoly hw (by decide)] at hv
  apply aeval_eq_zero_of_dvd_aeval_eq_zero hv
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  exact primitive.isRoot_cyclotomic (by decide)

def Model (w : k) (u : k[X]) (r : F[X]) : Prop :=
  u.natDegree = r.natDegree ∧ ∃ p : ℤ[X][X],
    p.map (aeval w).toRingHom = u ∧ p.map (aeval (4:F)).toRingHom = r

variable {u v : k[X]} {r t : F[X]}

theorem Model.coprime [CharZero k] (hw : IsPrimitiveRoot w 29)
    (p : Model w u r) (q : Model w v t) (e : IsCoprime r t) : IsCoprime u v := by
  obtain ⟨d,a,ha,ha'⟩ := p
  obtain ⟨f,b,hb,hb'⟩ := q
  by_contra bad
  have nz : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    have nr : r=0 := by
      rw [←ha']
      ext n
      rw [coeff_zero,coeff_map]
      apply transfer hw
      change (aeval w).toRingHom (a.coeff n) = 0
      simpa only [coeff_map,coeff_zero] using congrArg (fun l : k[X] => l.coeff n) (ha.trans h.1)
    have nt : t=0 := by
      rw [←hb']
      ext n
      rw [coeff_zero,coeff_map]
      apply transfer hw
      change (aeval w).toRingHom (b.coeff n) = 0
      simpa only [coeff_map,coeff_zero] using congrArg (fun l : k[X] => l.coeff n) (hb.trans h.2)
    obtain ⟨i,j,hh⟩ := e
    simp [nr,nt] at hh
  have x := resultant_eq_zero_iff.mpr ⟨nz,bad⟩
  apply resultant_ne_zero _ _ e
  rw [←d,←f,←ha',←hb',resultant_map_map]
  apply transfer hw
  change (aeval w).toRingHom _ = 0
  rw [←resultant_map_map,ha,hb,x]

theorem Model.var (w : k) : Model w X X :=
  ⟨by simp,X,by rw [map_X],by rw [map_X]⟩

theorem table_degree (s : Rows) (n : ℕ) (h : s.length=n+1)
    (e : s[n]?.getD []=[1]) {R : Type*} [Field R] (a : R) : (poly a s).natDegree=n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero ((VariableSplitThirdPair.degree _ _).trans (by omega))
    rw [poly_coeff,e]
    simp [line]

theorem Model.table (s : Rows) (n : ℕ) (h : s.length=n+1)
    (e : s[n]?.getD []=[1]) : Model w (poly w s) (poly 4 s) := by
  refine ⟨(table_degree s n h e w).trans (table_degree s n h e (4:F)).symm,poly X s,?_,?_⟩ <;> rw [poly_map] <;> simp

def rotated {R : Type*} [CommRing R] (z : R) (a : R[X]) : R[X] :=
  C (z^14)*rescale (z^28) a

theorem rot_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) (a : R[X]) :
    (rotated z a).map f = rotated (f z) (a.map f) := by
  simp only [rotated,rescale,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,map_pow,map_C,map_X]

theorem turn_degree {R : Type*} [Field R] {x : R} (h : IsPrimitiveRoot x 29) (v : R[X]) :
      (rotated x v).natDegree=v.natDegree := by
    have e := h.ne_zero (by decide)
    rw [rotated,natDegree_C_mul (pow_ne_zero _ e),rescale,natDegree_comp,
      natDegree_C_mul (pow_ne_zero _ e),natDegree_X,mul_one]

theorem Model.turn (hw : IsPrimitiveRoot w 29) (p : Model w u r) :
    Model w (C (w^14)*rescale w⁻¹ u) (rotated 4 r) := by
  have i : w⁻¹=w^28 := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,hw.pow_eq_one]
  rw [i]
  obtain ⟨d,a,ha,ha'⟩ := p
  refine ⟨(turn_degree hw u).trans (d.trans (turn_degree primitive r).symm),rotated X a,?_,?_⟩
  · rw [rot_map,ha]
    simp [rotated]
  · rw [rot_map,ha']
    simp

#print axioms transfer
#print axioms Model.coprime
#print axioms Model.turn

end
end Proofs.Beal.VariableSplitGraphCoprime
