module

public import Proofs.Beal.NinetySevenGlobalCharacter
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic

/-! # Fifth roots of the global conductor-485 character ideals -/

@[expose] public section
namespace Proofs.Beal.NinetySevenCharacterIdeal
open NumberField IsDedekindDomain FractionalIdeal Polynomial SeventeenKummerEvaluation
open NinetySevenGlobalCharacter NinetySevenRotation NinetySevenSaturation
open scoped nonZeroDivisors
noncomputable section
set_option maxRecDepth 4000

abbrev E := upper
abbrev O := 𝓞 upper
abbrev FI := FractionalIdeal O⁰ E
abbrev jO := RingOfIntegers.mapRingEquiv j.toRingEquiv
private abbrev gen : O := generator_primitive.toInteger

private theorem j_gen : jO gen=gen^96 := Subtype.ext j_generator
private theorem gen_order : gen^485=1 := Subtype.ext generator_primitive.pow_eq_one

private theorem ringHom_ext {S : Type*} [CommRing S] {f g : O →+* S}
    (hg : f gen = g gen) : f=g := by
  have h := generator_primitive.integralPowerBasis.algHom_ext (f:=f.toIntAlgHom) (g:=g.toIntAlgHom)
    (by simpa using hg)
  exact congrArg AlgHom.toRingHom h

/-- At 2 the induced residue map is 24th power of Frobenius. -/
theorem reduction_two (p : HeightOneSpectrum O) (h2 : (2:O) ∈ p.asIdeal) (x : O) :
    Ideal.Quotient.mk p.asIdeal (jO x) = (Ideal.Quotient.mk p.asIdeal x)^(2^24) := by
  let R := O ⧸ p.asIdeal
  let red : O →+* R := Ideal.Quotient.mk p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : CharP R 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
    (by change (2:R) = 0; rw [← map_ofNat red 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2)
  have hh : red.comp jO.toRingHom = (iterateFrobenius R 2 24).comp red := by
    apply ringHom_ext
    change red (jO gen) = (red gen)^(2^24)
    rw [j_gen,map_pow, show 2^24=485*34592+96 by decide, pow_add, pow_mul,
      ←map_pow red gen 485, gen_order, map_one, one_pow, one_mul]
  exact DFunLike.congr_fun hh x

/-- At 97 the induced residue map is the identity. -/
theorem reduction_ninetyseven (p : HeightOneSpectrum O) (h97 : (97:O) ∈ p.asIdeal) (x : O) :
    Ideal.Quotient.mk p.asIdeal (jO x) = Ideal.Quotient.mk p.asIdeal x := by
  let R := O ⧸ p.asIdeal
  let red : O →+* R := Ideal.Quotient.mk p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : Fact (Nat.Prime 97) := ⟨by decide⟩
  let : CharP R 97 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 97)).mpr
    (by change (97:R) = 0; rw [← map_ofNat red 97]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h97)
  have hz : (red gen)^5=1 := by
    apply frobenius_inj R 97
    change ((red gen)^5)^97 = (1:R)^97
    rw [←pow_mul,show 5*97=485 by decide,←map_pow,gen_order,map_one,one_pow]
  have hh : red.comp jO.toRingHom = red := by
    apply ringHom_ext
    change red (jO gen)=red gen
    rw [j_gen,map_pow]
    change (red gen)^(5*19+1)=red gen
    rw [pow_add,pow_mul,hz,one_pow,one_mul,pow_one]
  exact DFunLike.congr_fun hh x

/-- Each prime over 2 or 97 is preserved individually. -/
theorem exceptional_ideal (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (97:O) ∈ p.asIdeal) : p.asIdeal.map jO = p.asIdeal := by
  let : p.asIdeal.IsPrime := p.isPrime
  have stays (x : O) : jO x ∈ p.asIdeal ↔ x ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
    rcases hp with h | h
    · rw [reduction_two p h,pow_eq_zero_iff (by decide : 2^24 ≠ 0)]
    · rw [reduction_ninetyseven p h]
  ext y
  obtain ⟨x,rfl⟩ := jO.surjective y
  exact Ideal.apply_mem_of_equiv_iff.trans (stays x).symm

/-- The normalized valuation in the fraction field is preserved at each
exceptional prime, including on fractions with poles. -/
theorem exceptional_valuation (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (97:O) ∈ p.asIdeal) (x : E) :
    p.valuation E (j x) = p.valuation E x := by
  have stable := exceptional_ideal p hp
  have layers (a : O) (m : ℕ) : jO a ∈ p.asIdeal^m ↔ a ∈ p.asIdeal^m := by
    have hm : (p.asIdeal^m).map jO = p.asIdeal^m := by rw [Ideal.map_pow,stable]
    simpa only [hm] using Ideal.apply_mem_of_equiv_iff (I:=p.asIdeal^m) (f:=jO) (x:=a)
  have integral (a : O) : p.intValuation (jO a) = p.intValuation a := by
    by_cases ha : a=0
    · simp [ha]
    have hja : jO a ≠ 0 := fun h => ha (jO.injective (h.trans (map_zero jO).symm))
    have le (m : ℕ) := (p.intValuation_le_pow_iff_mem (jO a) m).trans
      ((layers a m).trans (p.intValuation_le_pow_iff_mem a m).symm)
    apply le_antisymm
    · rw [p.intValuation_eq_exp_neg_multiplicity ha]
      apply (le _).mpr
      rw [p.intValuation_eq_exp_neg_multiplicity ha]
    · rw [p.intValuation_eq_exp_neg_multiplicity hja]
      apply (le _).mp
      rw [p.intValuation_eq_exp_neg_multiplicity hja]
  have val (a : O) : p.valuation E (j (algebraMap O E a)) = p.valuation E (algebraMap O E a) := by
    change p.valuation E (algebraMap O E (jO a)) = _
    simpa only [p.valuation_of_algebraMap] using integral a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,map_div₀,val,val]

private theorem cyclotomic_difference {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z 97) (h97 : V 97=1) :
    V z=1 ∧ V (1-z)=1 := by
  have hv : V z=1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 97≠0)).mp
    (by rw [←map_pow,hz.pow_eq_one,map_one])
  refine ⟨hv,le_antisymm (V.map_sub_le (by simp) hv.le) ?_⟩
  have sum : (97:K) = ∑ i ∈ Finset.range 97,
      (1-z)*(∑ j ∈ Finset.range i, z^j) := by
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib,hz.geom_sum_eq_zero (by decide),sub_zero]
    simp
  rw [←h97,sum]
  apply V.map_sum_le
  intro i _
  rw [map_mul]
  apply mul_le_of_le_one_right zero_le
  exact V.map_sum_le (fun j _ => by simp [hv])

/-- The three actual values of B on the exponent-97 curves. Every 2B is
a valuation unit away from 2 and 97, also in extension fields. -/
private theorem three_good_constants {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z 97) (h2 : V 2=1) (h97 : V 97=1) :
    let δ := 2-(z+z⁻¹)
    let r := (1+z)/(1-z)
    V (2*(16*97^4*r))=1 ∧ V (2*(δ^3*r/2))=1 ∧ V (2*(97*r/2))=1 := by
  obtain ⟨hv,hm⟩ := cyclotomic_difference V hz h97
  have hp := (cyclotomic_difference V (hz.pow_of_coprime 2 (by decide)) h97).2
  rw [show 1-z^2=(1-z)*(1+z) by ring,map_mul,hm,one_mul] at hp
  have hz0 := hz.ne_zero (by decide : 97≠0)
  have hd : V (2-(z+z⁻¹))=1 := by
    rw [show 2-(z+z⁻¹) = -(1-z)^2/z by field_simp; ring]
    simp [hv,hm]
  have h16 : V 16=1 := by rw [show (16:K)=2^4 by norm_num,map_pow,h2,one_pow]
  simp only [map_div₀,map_mul,map_pow,h2,h97,h16,hd,hp,hm,one_div,inv_one,one_mul,one_pow,and_self]


private theorem good_branch (b : Branch) (P : HeightOneSpectrum O)
    (h2 : P.valuation E 2=1) (h97 : P.valuation E 97=1) :
    P.valuation E (2*globalBeta b)=1 := by
  have hz : IsPrimitiveRoot globalZ 97 :=
    IsPrimitiveRoot.of_map_of_injective (f:=upper.val) z_primitive upper.val.injective
  obtain ⟨ram,even,odd⟩ := three_good_constants (P.valuation E) hz h2 h97
  have delta_eq : algebraMap basisField upper globalDelta=2-(globalZ+globalZ⁻¹) := by
    apply upper.val.injective
    rfl
  cases b with
  | evenBase =>
    change P.valuation E (2*(algebraMap basisField upper (globalDelta^3/2)*_))=1
    rw [map_div₀,map_pow,map_ofNat,delta_eq]
    convert even using 2
    ring
  | oddRamified =>
    change P.valuation E (2*(algebraMap basisField upper (16*97^4)*_))=1
    simpa only [map_mul,map_pow,map_ofNat] using ram
  | oddUnramified =>
    change P.valuation E (2*(algebraMap basisField upper (97/2)*_))=1
    rw [map_div₀,map_ofNat,map_ofNat]
    convert odd using 2
    ring

/-- The signed evaluation has valuation divisible by five at every prime of
the actual number field, including all primes over 2 and 97. -/
theorem orders {b : Branch} {p : Global b} (r : Representative b p) (P : HeightOneSpectrum O) :
    (5:ℤ) ∣ WithZero.log (P.valuation E (r.signed:E)) := by
  by_cases bad : (2:O) ∈ P.asIdeal ∨ (97:O) ∈ P.asIdeal
  · have fixed := exceptional_valuation P bad (r.signed:E)
    rw [representative_inverted r,map_inv₀] at fixed
    have equal := congrArg WithZero.log fixed
    rw [WithZero.log_inv] at equal
    omega
  · push Not at bad
    exact order_at_good_prime r P (good_branch b P
      (by simpa only [map_ofNat] using (P.valuation_eq_one_iff_notMem (K:=E)).mpr bad.1)
      (by simpa only [map_ofNat] using (P.valuation_eq_one_iff_notMem (K:=E)).mpr bad.2))

/-- Multiplicative valuations record the negative of the ideal exponent. -/
private theorem principal_count (p : HeightOneSpectrum O) {x : E} (hx : x ≠ 0) :
    count E p (spanSingleton O⁰ x) = -WithZero.log (p.valuation E x) := by
  have integral {a : O} (ha : a ≠ 0) :
      count E p (spanSingleton O⁰ (algebraMap O E a)) =
        -WithZero.log (p.valuation E (algebraMap O E a)) := by
    rw [← coeIdeal_span_singleton, count_coeIdeal E p (by simpa using ha),
      p.valuation_of_algebraMap,p.intValuation_if_neg ha,WithZero.log_exp,neg_neg]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective O x
  have hne := div_ne_zero_iff.mp hx
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := fun h => hne.1 (h ▸ map_zero _)
  rw [map_div₀,map_div₀,WithZero.log_div ((p.valuation E).ne_zero_iff.mpr hne.1)
    ((p.valuation E).ne_zero_iff.mpr hne.2),div_eq_mul_inv,count_mul E p
    (spanSingleton_ne_zero_iff.mpr hne.1) (inv_ne_zero (spanSingleton_ne_zero_iff.mpr hne.2)),
    count_inv,integral ha,integral hb']
  abel

/-- An ideal with all exponents divisible by five has a unique fifth root,
even when some exponents are negative. -/
private theorem ideal_fifth_root {I : FI} (hI : I ≠ 0)
    (h : ∀ p : HeightOneSpectrum O, (5:ℤ) ∣ count E p I) :
    ∃! J : FI, J^5=I := by
  classical
  let e (p : HeightOneSpectrum O) := count E p I / 5
  let f (p : HeightOneSpectrum O) := (p.asIdeal : FI) ^ e p
  have finite : (Function.mulSupport f).Finite := by
    have hh := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
    apply hh.subset
    intro p hp hc
    exact hp (by simp [f,e,hc])
  refine ⟨∏ᶠ p, f p,?_,?_⟩
  · change (∏ᶠ p, f p)^5 = I
    rw [finprod_pow finite,← finprod_heightOneSpectrum_factorization' E hI]
    apply finprod_congr
    intro p
    change ((p.asIdeal : FI)^e p)^5 = _
    rw [← zpow_natCast,← zpow_mul]
    exact congrArg _ (Int.ediv_mul_cancel (h p))
  · intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ; exact hI hJ.symm
    rw [← finprod_heightOneSpectrum_factorization' E hJ0]
    apply finprod_congr
    intro p
    have H := congrArg (count E p) hJ
    rw [count_pow] at H
    change (p.asIdeal : FI)^count E p J = (p.asIdeal : FI)^(count E p I/5)
    rw [← H]
    congr 1
    omega

/-- The root class has order dividing five. It vanishes exactly when the
original field element is a unit times a fifth power. -/
theorem root_class {x : E} {I : FIˣ} (hI : (I : FI)^5=spanSingleton O⁰ x) :
    (ClassGroup.mk E I)^5=1 ∧
    (ClassGroup.mk E I=1 ↔ ∃ (ε : Oˣ) (y : E), x = (ε : O) • y^5) := by
  have hp : (ClassGroup.mk E I)^5=1 := by
    rw [← map_pow,ClassGroup.mk_eq_one_iff]
    apply (FractionalIdeal.isPrincipal_iff _).mpr
    exact ⟨x,hI⟩
  refine ⟨hp,?_⟩
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  constructor
  · rintro ⟨y,hy⟩
    rw [hy,← map_pow] at hI
    obtain ⟨ε,hε⟩ := spanSingleton_eq_spanSingleton.mp hI
    exact ⟨ε,y,hε.symm⟩
  · rintro ⟨ε,y,hy⟩
    have he : spanSingleton O⁰ (y^5)=spanSingleton O⁰ x :=
      spanSingleton_eq_spanSingleton.mpr ⟨ε,hy.symm⟩
    have hroot : (spanSingleton O⁰ y)^5=spanSingleton O⁰ x := (map_pow (spanSingleton O⁰) y 5).symm.trans he
    have hnon : spanSingleton O⁰ x ≠ 0 := hI ▸ pow_ne_zero _ I.ne_zero
    have hd (p : HeightOneSpectrum O) : (5:ℤ) ∣ count E p (spanSingleton O⁰ x) := by
      rw [← hI,count_pow]
      exact dvd_mul_right _ _
    obtain ⟨_,_,unique⟩ := ideal_fifth_root hnon hd
    exact ⟨y,(unique I hI).trans (unique _ hroot).symm⟩

private theorem induced_on_field (x : E) :
    IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) jO x = j x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- The actual ideal root is carried to its inverse. Thus only the negative
part of the five-torsion in the class group can obstruct descent to a unit. -/
theorem root_anti_invariant {x : E} (hx : j x = x⁻¹) {I : FI} (hI : I^5=spanSingleton O⁰ x) :
    FractionalIdeal.ringEquivOfRingEquiv E E jO I = I⁻¹ := by
  by_cases hzero : I=0
  · simp [hzero]
  let σ := FractionalIdeal.ringEquivOfRingEquiv E E jO
  have hprod : (I * σ I)^5=1 := by
    rw [mul_pow,← map_pow,hI]
    dsimp only [σ]
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,induced_on_field,hx,←map_mul,
      mul_inv_cancel₀ (fun H => hzero (by simpa [H] using hI)),map_one]
  obtain ⟨_,_,unique⟩ := ideal_fifth_root (I:=(1:FI)) one_ne_zero
    (by intro p; simp [count_one])
  apply eq_inv_of_mul_eq_one_right
  exact (unique _ hprod).trans (unique 1 (one_pow 5)).symm


/-- The unique ideal fifth root of the signed representative is inverted by j.
Its ideal class is killed by five, and its principality is exactly the
remaining obstruction to making the representative a unit up to a fifth power. -/
theorem character_ideal {b : Branch} (p : Global b) :
    ∃ (r : Representative b p) (I : FIˣ),
      (I:FI)^5 = spanSingleton O⁰ (r.signed:E) ∧
      FractionalIdeal.ringEquivOfRingEquiv E E jO (I:FI) = (I:FI)⁻¹ ∧
      (ClassGroup.mk E I)^5=1 ∧
      (ClassGroup.mk E I=1 ↔ ∃ (ε : Oˣ) (y : E), (r.signed:E)=(ε:O) • y^5) := by
  obtain ⟨r⟩ := representative b p
  have nz := spanSingleton_ne_zero_iff (S:=O⁰) |>.mpr r.signed.ne_zero
  obtain ⟨I,fifth,_⟩ := ideal_fifth_root nz (fun P => by
    rw [principal_count P r.signed.ne_zero]
    exact dvd_neg.mpr (orders r P))
  have ni : I≠0 := by rintro rfl; simp at fifth; exact nz fifth.symm
  let U := Units.mk0 I ni
  exact ⟨r,U,fifth,root_anti_invariant (representative_inverted r) fifth,root_class (I:=U) fifth⟩

/-- An arithmetic condition on the ideal fifth roots actually used by the descent. -/
def NoInvertedFiveClasses : Prop :=
  ∀ I : FIˣ, (ClassGroup.mk E I)^5=1 →
    FractionalIdeal.ringEquivOfRingEquiv E E jO (I:FI)=(I:FI)⁻¹ → ClassGroup.mk E I=1

def unitValue (ε : Oˣ) : GlobalValues :=
  Additive.ofMul (QuotientGroup.mk' (SeventeenCurveDescent.fifthPowers E)
    (Units.map (algebraMap O E).toMonoidHom ε))

def jValue : GlobalValues →+ GlobalValues :=
  (SeventeenCurveLocalization.fifthMap j.toRingHom).toAdditive

theorem inverted (b : Branch) (p : Global b) : jValue (globalCharacter b p)= -globalCharacter b p := by
  obtain ⟨r⟩ := representative b p
  apply Additive.toMul.injective
  change SeventeenCurveLocalization.fifthMap j.toRingHom (globalCharacter b p).toMul =
    (globalCharacter b p).toMul⁻¹
  rw [r.character_eq, ←map_inv]
  apply congrArg (QuotientGroup.mk' (SeventeenCurveDescent.fifthPowers E))
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  exact representative_inverted r

theorem unit_representative (classes : NoInvertedFiveClasses) (b : Branch) (p : Global b) :
    ∃ ε : Oˣ, globalCharacter b p=unitValue ε ∧ jValue (unitValue ε)= -unitValue ε := by
  obtain ⟨r,I,_,invI,killed,criterion⟩ := character_ideal p
  obtain ⟨ε,y,eq⟩ := criterion.mp (classes I killed invI)
  have ny : y≠0 := by rintro rfl; simp at eq
  let w := Units.mk0 y ny
  let u := Units.map (algebraMap O E).toMonoidHom ε
  have form : r.signed=u*w^5 := by
    apply Units.ext
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    exact eq
  let q := QuotientGroup.mk' (SeventeenCurveDescent.fifthPowers E)
  have identity : q (w^5)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩
  have same : globalCharacter b p=unitValue ε := by
    apply Additive.toMul.injective
    change (globalCharacter b p).toMul=q u
    rw [r.character_eq,form,map_mul]
    change q u * q (w^5) = q u
    rw [identity]
    exact _root_.mul_one (q u)
  exact ⟨ε,same,same ▸ inverted b p⟩

/-- Only ideal classes and global units now enter the arithmetic hypotheses. -/
theorem obstruction (classes : NoInvertedFiveClasses)
    (span : ∀ ε : Oˣ, jValue (unitValue ε)= -unitValue ε → unitValue ε∈unitSpace)
    (b : Branch) (m : ℕ) (q : CurveGroup b) (divided : (5^m:ℕ) • q∈Set.range (loc b))
    (fixed : conjugateValue (character b q)=character b q) : character b q=0 := by
  apply NinetySevenUnitDetection.obstruction b _ m q divided fixed
  intro p
  obtain ⟨ε,same,inv⟩ := unit_representative classes b p
  exact same ▸ span ε inv

end
end Proofs.Beal.NinetySevenCharacterIdeal
