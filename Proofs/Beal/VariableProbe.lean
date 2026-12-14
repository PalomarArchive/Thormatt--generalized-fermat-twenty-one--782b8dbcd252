module

public import Proofs.Beal.VariableRatio
public import Proofs.Beal.VariableSigned
import Mathlib.Tactic

/-! # Digits on unramified representatives

A class in the ambient field has a digit when it can be represented
by an integral element 1+q a. Tracking this relation through products
and integral powers suffices for signed samples. We do not have to
extend a character to arbitrary ramified units.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableCover VariableCharacter
variable {T : Type*} [Field T] {ι : R →+* T}
variable {U V : PowerClasses q T} {a b : K}

def Reads (q : ℕ) (π : R →+* K) (ι : R →+* T) (U : PowerClasses q T) (a : K) : Prop :=
  ∃ (w : R) (z : Tˣ), (z:T) = ι (1+q*w) ∧ QuotientGroup.mk' (powers q T) z = U ∧ -π w = a

theorem Reads.one : Reads q π ι 1 0 := ⟨0,1,by simp, map_one _, by simp⟩

theorem Reads.fixed {τ : PowerClasses q T →* PowerClasses q T}
    (h : Reads q π ι U a)
    (hτ : ∀ z : Tˣ, (z:T) ∈ Set.range ι →
      τ (QuotientGroup.mk' (powers q T) z) = QuotientGroup.mk' (powers q T) z) : τ U = U := by
  obtain ⟨w,z,hz,rfl,_⟩ := h
  exact hτ z ⟨_,hz.symm⟩

variable [CharP K q]

theorem Reads.mul (h : Reads q π ι U a) (k : Reads q π ι V b) :
    Reads q π ι (U*V) (a+b) := by
  obtain ⟨w,z,hz,rfl,rfl⟩ := h
  obtain ⟨v,y,hy,rfl,rfl⟩ := k
  refine ⟨w+v+q*w*v,z*y,?_,map_mul _ _ _,?_⟩
  · rw [Units.val_mul,hz,hy,← map_mul]
    congr 1
    ring
  · simp only [map_add,map_mul,map_natCast,CharP.cast_eq_zero K q,zero_mul,add_zero,neg_add]

theorem Reads.pow (h : Reads q π ι U a) (n : ℕ) : Reads q π ι (U^n) (n • a) := by
  induction n with
  | zero => simpa using (Reads.one (q:=q) (π:=π) (ι:=ι))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

theorem Reads.inv [NeZero q] (h : Reads q π ι U a) : Reads q π ι U⁻¹ (-a) := by
  have exp : U^q = 1 := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (powers q T) U
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
  have e : U^(q-1) = U⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos q),exp]
  have l : (q-1) • a = -a := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul,Nat.sub_add_cancel (NeZero.pos q),nsmul_eq_mul,CharP.cast_eq_zero K q,zero_mul]
  simpa only [e,l] using h.pow (q-1)

theorem Reads.div [NeZero q] (h : Reads q π ι U a) (k : Reads q π ι V b) :
    Reads q π ι (U/V) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul k.inv

theorem Reads.zpow [NeZero q] (h : Reads q π ι U a) (n : ℤ) : Reads q π ι (U^n) (n • a) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa [zpow_negSucc,neg_mul,← neg_add_rev] using (h.pow (n+1)).inv

theorem Reads.prod {I : Type*} (s : Finset I) {f : I → PowerClasses q T} {k : I → K}
    (h : ∀ i ∈ s, Reads q π ι (f i) (k i)) :
    Reads q π ι (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact Reads.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Reads.ratio [IsDomain R] [CharZero R] [Fact q.Prime]
    [IsAdicComplete (Ideal.span {(q:R)}) R]
    (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    {u S v E : R} (hu : π u ≠ 1) (hu' : π u ≠ -1) (hs : π S=1)
    (hv : v=u^q*(1+q*E)) (curve : S^2-v^2=(1-u^2)^q)
    (z : Tˣ) (hz : (z:T)=ι (S-v)/ι (S+v)) :
    Reads q π ι (QuotientGroup.mk' (powers q T) z) (signedDigit q (π E) (π u)) := by
  have a := unit_of_residue surj ker (v:=1-u) (by rw [map_sub,map_one]; exact sub_ne_zero.mpr hu.symm)
  have b := unit_of_residue surj ker (v:=1+u) (by
    rw [map_add,map_one,add_comm]
    exact fun e => hu' (eq_neg_of_add_eq_zero_left e))
  obtain ⟨w,hw,hw',digit⟩ := ratio_digit hg ker u S v E a hs hv curve
  have c := unit_of_residue surj ker (v:=1+q*w) (by
    rw [map_add,map_one,map_mul,map_natCast,CharP.cast_eq_zero K q,zero_mul,add_zero]; exact one_ne_zero)
  let A := (a.map ι).unit
  let B := (b.map ι).unit
  let U := (c.map ι).unit
  have hU : (U:T) = ι (1+q*w) := rfl
  have hA : (A:T) = ι (1-u) := rfl
  have hB : (B:T) = ι (1+u) := rfl
  have h1 : ι (S-v)=(A:T)^q*U := by rw [hw,map_mul,map_pow,hA,hU]
  have h2 : (B:T)^q=ι (S+v)*U := by rw [hB,←map_pow,hw',map_mul,hU]
  have rel : z=(A/B)^q*U^2 := by
    apply Units.ext
    rw [hz,h1,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val,div_pow,h2]
    have hn := (B.isUnit.pow q).ne_zero
    rw [h2] at hn
    have nj := left_ne_zero_of_mul hn
    have nu := U.ne_zero
    field_simp
  have kill : QuotientGroup.mk' (powers q T) ((A/B)^q)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨A/B,rfl⟩
  rw [rel,map_mul,kill]
  refine ⟨2*w+q*w^2,U^2,?_,(_root_.one_mul (QuotientGroup.mk' (powers q T) (U^2))).symm,?_⟩
  · rw [Units.val_pow_eq_pow_val,hU,← map_pow]
    congr 1
    ring
  · simp only [map_add,map_mul,map_ofNat,map_natCast,CharP.cast_eq_zero K q,zero_mul,add_zero]
    linear_combination digit

#print axioms Reads.mul
#print axioms Reads.zpow
#print axioms Reads.ratio
end
end Proofs.Beal.VariableCusp
