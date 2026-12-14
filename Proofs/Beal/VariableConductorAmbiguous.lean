module

public import Proofs.Beal.VariableClassAction
public import Proofs.Beal.VariableDetection
import all Proofs.Beal.VariableDetection
import all Proofs.Beal.VariableFreeAction
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic

/-! # Inverted ideal classes in cyclic extensions of prime degree

A nontrivial inverted q-torsion subgroup contains a nontrivial fixed
class. For a fixed class X, first project a fractional ideal by 1−j,
giving a representative of X². A unit norm hypothesis on the inverted
part and Hilbert 90 then produce a stable representative of X².
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorAmbiguous
open NumberField VariableClassAction FractionalIdeal Finset
open VariableQuotient (FI)
open VariableDetection (NoInvertedClasses asUnit)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {q : ℕ}

section Fixed
open VariableFreeAction Function

/-- A cyclic q-action detects nontrivial inverted q-torsion on its
fixed subgroup. The action can have order one. -/
theorem of_fixed [hq : Fact q.Prime] {G : Type*} [CommGroup G] [Finite G]
    (τ j : MulAut G) (period : τ^q = 1) (comm : τ*j = j*τ)
    (test : ∀ x : G, x^q=1 → j x=x⁻¹ → τ x=x → x=1)
    (x : G) (killed : x^q=1) (inv : j x=x⁻¹) : x=1 := by
  classical
  by_contra ne
  let H := inverted q 0 j
  have spec (y : G) : y ∈ H ↔ y^q=1 ∧ j y=y⁻¹ := by
    change (y^q=1 ∧ (j^(2^0:ℕ)) y=y⁻¹) ↔ _
    rw [pow_zero,pow_one]
  have dvd : q ∣ Nat.card H := by
    rw [←orderOf_eq_prime killed ne]
    exact H.orderOf_dvd_natCard ((spec x).mpr ⟨killed,inv⟩)
  let _ := Fintype.ofFinite G
  let S := (univ.filter fun y => y ∈ H).erase 1
  have card : S.card = Nat.card H - 1 := by
    rw [Nat.card_eq_fintype_card]
    unfold S
    rw [card_erase_of_mem (by simp)]
    simp [Fintype.card_subtype]
  have sub : q ∣ S.card := by
    apply cycles τ τ.injective q hq.out.pos
    · intro y hy
      obtain ⟨ny,hy⟩ := mem_erase.mp hy
      obtain ⟨ky,iy⟩ := (spec _).mp (mem_filter.mp hy).2
      apply mem_erase.mpr
      refine ⟨fun he => ny (τ.injective (he.trans (map_one τ).symm)),
        mem_filter.mpr ⟨mem_univ _, (spec _).mpr ⟨by rw [←map_pow,ky,map_one],?_⟩⟩⟩
      change (j*τ) y = _
      rw [←comm]
      change τ (j y) = _
      rw [iy,map_inv]
    · intro y hy
      obtain ⟨ny,hy⟩ := mem_erase.mp hy
      obtain ⟨ky,iy⟩ := (spec _).mp (mem_filter.mp hy).2
      apply minimalPeriod_eq_prime
      · change τ^[q] y = y
        rw [iteration,period]
        rfl
      · exact fun e => ny (test _ ky iy e)
  rw [card] at sub
  have pos : 0 < Nat.card H := Nat.card_pos
  exact hq.out.not_dvd_one (by simpa only [Nat.sub_sub_self pos] using Nat.dvd_sub dvd sub)

end Fixed

variable (K E : Type*) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- Only inverted base units that already occur as field norms need
to be norms of integral units. -/
def UnitNorms (j : E ≃+* E) : Prop :=
  ∀ u : (𝓞 K)ˣ, j (algebraMap K E (u:K)) = (algebraMap K E (u:K))⁻¹ →
    (∃ b : Eˣ, Algebra.norm K (b:E) = (u:K)) →
    ∃ v : (𝓞 E)ˣ, Algebra.norm K (v:E) = (u:K)

variable {K E}

private theorem principal_map (σ : E ≃+* E) (a : Eˣ) :
    ideal E σ (toPrincipalIdeal (𝓞 E) E a) =
      toPrincipalIdeal (𝓞 E) E (Units.map σ.toMonoidHom a) := by
  apply Units.ext
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ)
    (toPrincipalIdeal (𝓞 E) E a : FI E) = _
  rw [coe_toPrincipalIdeal,coe_toPrincipalIdeal,ringEquivOfRingEquiv_spanSingleton,
    VariableDetection.induced_on_field]
  rfl

private theorem principal_class (a : Eˣ) :
    ClassGroup.mk E (toPrincipalIdeal (𝓞 E) E a) = 1 := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  exact ⟨(a:E),coe_toPrincipalIdeal a⟩

private theorem generator {I : (FI E)ˣ} (h : ClassGroup.mk E I = 1) :
    ∃ a : Eˣ, toPrincipalIdeal (𝓞 E) E a = I := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at h
  obtain ⟨x,hx⟩ := h
  exact (mem_principal_ideals_iff.mpr ⟨x,hx.symm⟩)

private theorem integral_unit (a : Eˣ) :
    toPrincipalIdeal (𝓞 E) E a = 1 ↔ ∃ v : (𝓞 E)ˣ, (v:E) = (a:E) := by
  rw [toPrincipalIdeal_eq_iff,Units.val_one,←map_one (spanSingleton (𝓞 E)⁰ (P:=E)),eq_comm,spanSingleton_eq_spanSingleton]
  simp only [Units.smul_def,Algebra.smul_def,mul_one]

omit [FiniteDimensional K E] [IsGalois K E] in
private theorem unit_down {x : K} (v : (𝓞 E)ˣ) (hv : (v:E) = algebraMap K E x) :
    ∃ u : (𝓞 K)ˣ, (u:K) = x := by
  have int (y : K) (w : (𝓞 E)ˣ) (he : (w:E) = algebraMap K E y) :
      IsIntegral ℤ y := by
    rw [← isIntegral_algebraMap_iff (B:=E),← he]
    exact (w:𝓞 E).property
  have hvi : (↑(v⁻¹) : E) = algebraMap K E x⁻¹ := by
    rw [map_inv₀,←hv]
    exact map_units_inv (algebraMap (𝓞 E) E) v
  have ne : x ≠ 0 := fun h => (asUnit E v).ne_zero (by
    change (v:E) = 0
    rw [hv,h,map_zero])
  refine ⟨Units.mkOfMulEqOne ⟨x,int x v hv⟩ ⟨x⁻¹,int _ _ hvi⟩ ?_,rfl⟩
  exact RingOfIntegers.ext (mul_inv_cancel₀ ne)

variable (τ : E ≃ₐ[K] E)

omit [NumberField K] in
private theorem norm_product {I : (FI E)ˣ} {b : Eˣ}
    (ratio : ideal E τ.toRingEquiv I = toPrincipalIdeal (𝓞 E) E b * I) :
    ∃ v : (𝓞 E)ˣ, (v:E) = algebraMap K E (Algebra.norm K (b:E)) := by
  let U := fun σ : E ≃ₐ[K] E => Units.map σ.toRingEquiv.toMonoidHom b
  let J := fun σ : E ≃ₐ[K] E => ideal E σ.toRingEquiv I
  have move (σ : E ≃ₐ[K] E) :
      J (σ*τ) = toPrincipalIdeal (𝓞 E) E (U σ) * J σ := by
    change ideal E (σ.toRingEquiv*τ.toRingEquiv) I = _
    rw [ideal_mul,ratio,map_mul,principal_map]
  have same : ∏ σ, J (σ*τ) = ∏ σ, J σ :=
    Fintype.prod_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  simp only [move,prod_mul_distrib,← map_prod] at same
  have trivial : toPrincipalIdeal (𝓞 E) E (∏ σ, U σ) = 1 := mul_right_cancel
    (same.trans (one_mul _).symm)
  obtain ⟨v,hv⟩ := (integral_unit _).mp trivial
  refine ⟨v,hv.trans ?_⟩
  change Units.coeHom E (∏ σ, U σ) = _
  rw [map_prod,Algebra.norm_eq_prod_automorphisms]
  rfl

variable (gen : ∀ σ, σ ∈ Subgroup.zpowers τ)

include gen in
omit [NumberField K] [NumberField E] in
/-- Cyclic Hilbert 90 with independent universe levels for both fields. -/
theorem hilbert90 {x : E} (norm : Algebra.norm K x = 1) :
    ∃ y : Eˣ, (y:E) / τ (y:E) = x := by
  classical
  let n := orderOf τ
  let e := fun i : Fin n => τ^i.val
  have inj : Function.Injective e := fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h)
  have bij : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card e).mpr
    exact ⟨inj,by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,
      ←orderOf_eq_card_of_forall_mem_zpowers gen]⟩
  let U (i : ℕ) := ∏ k ∈ range i, (τ^k) x
  have last : U n = 1 := by
    unfold U
    rw [←Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ σ : E ≃ₐ[K] E, σ x :=
        Fintype.prod_equiv (Equiv.ofBijective e bij) _ _ (fun _ => rfl)
      _ = 1 := by rw [←Algebra.norm_eq_prod_automorphisms,norm,map_one]
  let V (z : E) (i : ℕ) := U i * (τ^i) z
  have nonzero : ∃ z, ∑ i ∈ range n, V z i ≠ 0 := by
    by_contra! h
    have li : LinearIndependent E (fun i : Fin n => (e i : E → E)) :=
      LinearIndependent.comp (linearIndependent_monoidHom E E)
        (fun i : Fin n => (e i : E →* E))
        (fun _ _ eq => inj (AlgEquiv.ext (fun a => DFunLike.congr_fun eq a)))
    have all := Fintype.linearIndependent_iff.mp li (fun i => U i.val) (by
      funext z
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      change ∑ i : Fin n, V z i.val = 0
      rw [Fin.sum_univ_eq_sum_range (V z),h z])
    have h0 : U 0 = 0 := all ⟨0,orderOf_pos τ⟩
    simp [U] at h0
  obtain ⟨z,hz⟩ := nonzero
  refine ⟨Units.mk0 _ hz,?_⟩
  change (∑ i ∈ range n, V z i) / τ (∑ i ∈ range n, V z i) = x
  rw [div_eq_iff ((map_ne_zero τ).mpr hz),map_sum,mul_sum]
  have step (i : ℕ) : x * τ (V z i) = V z (i+1) := by
    dsimp only [V,U]
    rw [map_mul,map_prod,prod_range_succ']
    simp only [pow_succ',AlgEquiv.mul_apply,pow_zero,AlgEquiv.one_apply]
    ring
  simp only [step]
  have wrap : V z n = V z 0 := by
    dsimp only [V]
    rw [last,show τ^n=1 from pow_orderOf_eq_one τ]
    simp [U]
  have h := sum_range_succ (V z) n
  rw [sum_range_succ',wrap] at h
  exact (add_right_cancel h).symm

include gen in
/-- Lift an ideal ratio to an element of norm one by removing an
integral unit. Hilbert 90 then produces a stable representative. -/
theorem make_stable {I : (FI E)ˣ} {b : Eˣ}
    (ratio : ideal E τ.toRingEquiv I = toPrincipalIdeal (𝓞 E) E b * I)
    (norms : ∀ u : (𝓞 K)ˣ, Algebra.norm K (b:E) = (u:K) →
      ∃ v : (𝓞 E)ˣ, Algebra.norm K (v:E) = (u:K)) :
    ∃ J : (FI E)ˣ, ideal E τ.toRingEquiv J = J ∧ ClassGroup.mk E J = ClassGroup.mk E I := by
  obtain ⟨w,hw⟩ := norm_product τ ratio
  obtain ⟨u,hu⟩ := unit_down w hw
  obtain ⟨v,hv⟩ := norms u hu.symm
  have nz : Algebra.norm K (v:E) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (asUnit E v).ne_zero
  have norm : Algebra.norm K ((b:E)/(v:E)) = 1 := by
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,←hu,←hv,mul_inv_cancel₀ nz]
  obtain ⟨y,hy⟩ := hilbert90 τ gen norm
  let z := Units.map τ.toRingEquiv.toMonoidHom y
  have eq : y / z = b / asUnit E v := Units.ext (by
    rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val]
    exact hy)
  have pr := congrArg (toPrincipalIdeal (𝓞 E) E) eq
  rw [map_div,map_div,(integral_unit (asUnit E v)).mpr ⟨v,rfl⟩,_root_.div_one,div_eq_iff_eq_mul] at pr
  refine ⟨toPrincipalIdeal (𝓞 E) E y * I,?_,?_⟩
  · rw [map_mul,ratio,principal_map,pr,mul_assoc,mul_left_comm]
  · rw [map_mul,principal_class,one_mul]

omit [NumberField K] [FiniteDimensional K E] [IsGalois K E] in
private theorem fixed_ratio {I : (FI E)ˣ}
    (fixed : action E τ.toRingEquiv (ClassGroup.mk E I) = ClassGroup.mk E I) :
    ∃ a : Eˣ, ideal E τ.toRingEquiv I = toPrincipalIdeal (𝓞 E) E a * I := by
  obtain ⟨a,ha⟩ := generator (I:=ideal E τ.toRingEquiv I / I) (by
    rw [map_div,← action_mk,fixed,div_self'])
  exact ⟨a,div_eq_iff_eq_mul.mp ha.symm⟩

omit [NumberField K] [FiniteDimensional K E] [IsGalois K E] in
private theorem action_period (period : τ^q=1) : (action E τ.toRingEquiv)^q=1 := by
  have eq (n : ℕ) : τ.toRingEquiv^n = (τ^n).toRingEquiv := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,pow_succ,ih]; rfl
  rw [← map_pow,eq,period]
  exact map_one (action E)

include gen in
/-- Ordinary version for the full class number, without a second involution. -/
theorem class_number_coprime [hq : Fact q.Prime] (period : τ^q=1)
    (norms : ∀ u : (𝓞 K)ˣ, (∃ b : Eˣ, Algebra.norm K (b:E) = (u:K)) →
      ∃ v : (𝓞 E)ˣ, Algebra.norm K (v:E) = (u:K))
    (stable : ∀ I : (FI E)ˣ, ideal E τ.toRingEquiv I = I →
      (ClassGroup.mk E I)^q = 1 → ClassGroup.mk E I = 1) :
    q.Coprime (classNumber E) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  intro dvd
  have card : q ∣ Nat.card (ClassGroup (𝓞 E)) := by rw [Nat.card_eq_fintype_card]; exact dvd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q card
  have ne : x ≠ 1 := by intro he; rw [he,orderOf_one] at hx; exact hq.out.ne_one hx.symm
  apply ne
  apply of_fixed (action E τ.toRingEquiv) (MulEquiv.inv _) (action_period τ period)
    (MulEquiv.ext fun z => map_inv (action E τ.toRingEquiv) z) _ x (hx ▸ pow_orderOf_eq_one x) rfl
  intro y kill _ fix
  obtain ⟨I,rfl⟩ := onto E y
  obtain ⟨a,ha⟩ := fixed_ratio τ fix
  obtain ⟨J,hJ,eq⟩ := make_stable τ gen ha fun u hu => norms u ⟨a,hu⟩
  exact eq.symm.trans (stable J hJ (by rw [eq,kill]))

include gen in
/-- If the base units are signs and the degree is odd, both signs
are already norms of the corresponding units upstairs. -/
theorem class_number_coprime_of_signs [hq : Fact q.Prime] (period : τ^q=1)
    (odd : Odd (Module.finrank K E))
    (signs : ∀ u : (𝓞 K)ˣ, (u:K)=1 ∨ (u:K) = -1)
    (stable : ∀ I : (FI E)ˣ, ideal E τ.toRingEquiv I = I →
      (ClassGroup.mk E I)^q = 1 → ClassGroup.mk E I = 1) :
    q.Coprime (classNumber E) := by
  refine class_number_coprime τ gen period ?_ stable
  intro u _
  rcases signs u with h|h
  · exact ⟨1,by rw [h,Units.val_one,map_one,map_one]⟩
  · refine ⟨-1,?_⟩
    have eq : ((-1:(𝓞 E)ˣ):E) = algebraMap K E (-1) := by simp
    rw [eq,Algebra.norm_algebraMap,odd.neg_pow,one_pow,h]

/-- For an odd degree cyclic extension of the rational field it suffices
to handle invariant fractional ideals. -/
theorem class_number_coprime_rat [hq : Fact q.Prime] [IsGalois ℚ E]
    (σ : E ≃ₐ[ℚ] E) (generator : ∀ a, a ∈ Subgroup.zpowers σ)
    (period : σ^q=1) (odd : Odd (Module.finrank ℚ E))
    (stable : ∀ I : (FI E)ˣ, ideal E σ.toRingEquiv I = I →
      (ClassGroup.mk E I)^q = 1 → ClassGroup.mk E I = 1) :
    q.Coprime (classNumber E) :=
  class_number_coprime_of_signs σ generator period odd
    (fun u => Rat.RingOfIntegers.isUnit_iff.mp u.isUnit) stable

variable (j : E ≃+* E) (comm : τ.toRingEquiv*j = j*τ.toRingEquiv)

include gen comm in
omit [NumberField K] [NumberField E] in
private theorem norm_inverse {x : E} (inv : j x = x⁻¹) :
    j (algebraMap K E (Algebra.norm K x)) = (algebraMap K E (Algebra.norm K x))⁻¹ := by
  rw [Algebra.norm_eq_prod_automorphisms,map_prod,←prod_inv_distrib]
  apply prod_congr rfl
  intro σ hs
  clear hs
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (gen σ)
  change j ((τ^n) x) = ((τ^n) x)⁻¹
  induction n with
  | zero => simpa using inv
  | succ n ih =>
    have he (a : E) : j (τ a) = τ (j a) := DFunLike.congr_fun comm.symm a
    rw [pow_succ',AlgEquiv.mul_apply,he,ih,map_inv₀]

include gen comm in
/-- An inverted ambiguous class has a stable representative after squaring. -/
theorem stable_square (hj : j^2=1) (norms : UnitNorms K E j) {x : ClassGroup (𝓞 E)}
    (inv : action E j x=x⁻¹) (fixed : action E τ.toRingEquiv x=x) :
    ∃ J : (FI E)ˣ, ideal E τ.toRingEquiv J = J ∧ ClassGroup.mk E J = x^2 := by
  obtain ⟨I,rfl⟩ := onto E x
  obtain ⟨a,ha⟩ := fixed_ratio τ fixed
  let J := I / ideal E j I
  let b := a / Units.map j.toMonoidHom a
  have eq : ClassGroup.mk E J = (ClassGroup.mk E I)^2 := by
    dsimp only [J]
    rw [map_div,← action_mk,inv,div_inv_eq_mul,sq]
  have ratio : ideal E τ.toRingEquiv J = toPrincipalIdeal (𝓞 E) E b * J := by
    dsimp only [J,b]
    rw [map_div,←ideal_mul,comm,ideal_mul,ha,map_mul,principal_map,map_div,
      div_mul_div_comm]
  have invb : j (b:E) = (b:E)⁻¹ := by
    have jj (z : E) : j (j z) = z := by
      change (j*j) z = z
      rw [←sq,hj]
      rfl
    dsimp only [b]
    rw [Units.val_div_eq_div_val]
    change j ((a:E) / j (a:E)) = ((a:E) / j (a:E))⁻¹
    rw [map_div₀,jj,inv_div]
  obtain ⟨J',hJ',eq'⟩ := make_stable τ gen ratio fun u hu => norms u
    (by rw [←hu]; exact norm_inverse τ gen j comm invb) ⟨b,hu⟩
  exact ⟨J',hJ',eq'.trans eq⟩

include gen in
/-- Relative descent for the j-inverted q-classes. -/
theorem no_inverted [hq : Fact q.Prime] (ho : Odd q) (period : τ^q=1)
    (comm : τ.toRingEquiv*j=j*τ.toRingEquiv) (hj : j^2=1)
    (norms : UnitNorms K E j)
    (stable : ∀ I : (FI E)ˣ, ideal E τ.toRingEquiv I = I →
      (ClassGroup.mk E I)^q = 1 → action E j (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹ →
      ClassGroup.mk E I = 1) : NoInvertedClasses q j := by
  intro I killed inv
  have act : action E τ.toRingEquiv * action E j = action E j * action E τ.toRingEquiv := by
    rw [←map_mul,comm,map_mul]
  refine of_fixed (action E τ.toRingEquiv) (action E j) (action_period τ period)
    act ?_ _ killed (action_inverted E j I inv)
  intro x kill inverted fix
  obtain ⟨J,hJ,eq⟩ := stable_square τ gen j comm hj norms inverted fix
  have square : x^2=1 := eq.symm.trans (stable J hJ
    (by rw [eq,pow_right_comm,kill,one_pow])
    (by rw [eq,map_pow,inverted,inv_pow]))
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←ho.coprime_two_right]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one square)

#print axioms of_fixed
#print axioms hilbert90
#print axioms make_stable
#print axioms class_number_coprime
#print axioms class_number_coprime_of_signs
#print axioms class_number_coprime_rat
#print axioms stable_square
#print axioms no_inverted
end
end Proofs.Beal.VariableConductorAmbiguous
