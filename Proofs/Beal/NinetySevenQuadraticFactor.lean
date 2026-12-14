module

public import Proofs.Beal.NinetySevenRationalDescent
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-! # The separated real quadratic factor at exponent 97 -/

@[expose] public section
namespace Proofs.Beal.NinetySevenQuadraticFactor
open NumberField
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section Algebra
variable {R : Type*} [CommRing R]

def homogeneous : List ℤ → R → R → R
  | [], _, _ => 0
  | c::cs, A, B => (c:R)*B^cs.length + A*homogeneous cs A B

private def slope : List ℤ → R → R → R
  | [], _, _ => 0
  | _::cs, A, B => homogeneous cs A B + A*slope cs A B

/-- The linear term after shifting a homogeneous polynomial in its first variable. -/
private theorem expansion (cs : List ℤ) (A B L : R) :
    ∃ w, homogeneous cs (A+L) B =
      homogeneous cs A B + L*slope cs A B + L^2*w := by
  induction cs with
  | nil => exact ⟨0,by simp [homogeneous,slope]⟩
  | cons c cs ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨(A+L)*w + slope cs A B, ?_⟩
    simp only [homogeneous,slope,hw]
    ring

/-- Coefficients of the homogeneous norm form in ascending powers of its first argument. -/
def coeffs : List ℤ :=
  [1, 24, -300, -2300, 14950, 65780, -296010,
   -888030, 3108105, 6906900, -20030010, -34597290, 86493225, 119759850,
   -265182525, -300540195, 601080390, 565722720, -1037158320, -818809200, 1391975640,
   927983760, -1476337800, -834451800, 1251677700, 600805296, -854992152, -348330136,
   472733756, 163011640, -211915132, -61523748, 76904685, 18643560, -22481940,
   -4496388, 5245786, 850668, -962598, -123410, 135751, 13244,
   -14190, -990, 1035, 46, -47, -1, 1]

def normForm (A B : R) : R := homogeneous coeffs A B

/-- The trace polynomial of a primitive 97th root of unity. -/
def traceRelation (t : R) : R := t^48 + t^47 - 47*t^46 - 46*t^45 + 1035*t^44 + 990*t^43 - 14190*t^42
      - 13244*t^41 + 135751*t^40 + 123410*t^39 - 962598*t^38 - 850668*t^37 + 5245786*t^36
      + 4496388*t^35 - 22481940*t^34 - 18643560*t^33 + 76904685*t^32 + 61523748*t^31 - 211915132*t^30
      - 163011640*t^29 + 472733756*t^28 + 348330136*t^27 - 854992152*t^26 - 600805296*t^25
      + 1251677700*t^24 + 834451800*t^23 - 1476337800*t^22 - 927983760*t^21 + 1391975640*t^20
      + 818809200*t^19 - 1037158320*t^18 - 565722720*t^17 + 601080390*t^16 + 300540195*t^15
      - 265182525*t^14 - 119759850*t^13 + 86493225*t^12 + 34597290*t^11 - 20030010*t^10 - 6906900*t^9
      + 3108105*t^8 + 888030*t^7 - 296010*t^6 - 65780*t^5 + 14950*t^4 + 2300*t^3 - 300*t^2 - 24*t + 1

def traceDerivative (t : R) : R := 48*t^47 + 47*t^46 - 2162*t^45 - 2070*t^44 + 45540*t^43 + 42570*t^42
      - 595980*t^41 - 543004*t^40 + 5430040*t^39 + 4812990*t^38 - 36578724*t^37 - 31474716*t^36
      + 188848296*t^35 + 157373580*t^34 - 764385960*t^33 - 615237480*t^32 + 2460949920*t^31
      + 1907236188*t^30 - 6357453960*t^29 - 4727337560*t^28 + 13236545168*t^27 + 9404913672*t^26
      - 22229795952*t^25 - 15020132400*t^24 + 30040264800*t^23 + 19192391400*t^22 - 32479431600*t^21
      - 19487658960*t^20 + 27839512800*t^19 + 15557374800*t^18 - 18668849760*t^17 - 9617286240*t^16
      + 9617286240*t^15 + 4508102925*t^14 - 3712555350*t^13 - 1556878050*t^12 + 1037918700*t^11
      + 380570190*t^10 - 200300100*t^9 - 62162100*t^8 + 24864840*t^7 + 6216210*t^6 - 1776060*t^5
      - 328900*t^4 + 59800*t^3 + 6900*t^2 - 600*t - 24

/-- Evaluating (F(t)−97)/(t−2) expresses 97 as a multiple of 2−t. -/
def complement (t : R) : R := t^47 + 3*t^46 - 41*t^45 - 128*t^44 + 779*t^43 + 2548*t^42 - 9094*t^41
      - 31432*t^40 + 72887*t^39 + 269184*t^38 - 424230*t^37 - 1699128*t^36 + 1847530*t^35
      + 8191448*t^34 - 6099044*t^33 - 30841648*t^32 + 15221389*t^31 + 91966526*t^30 - 27982080*t^29
      - 218975800*t^28 + 34782156*t^27 + 417894448*t^26 - 19203256*t^25 - 639211808*t^24
      - 26745916*t^23 + 780959968*t^22 + 85582136*t^21 - 756819488*t^20 - 121663336*t^19
      + 575482528*t^18 + 113806736*t^17 - 338109248*t^16 - 75138106*t^15 + 150263983*t^14
      + 35345441*t^13 - 49068968*t^12 - 11644711*t^11 + 11307868*t^10 + 2585726*t^9 - 1735448*t^8
      - 362791*t^7 + 162448*t^6 + 28886*t^5 - 8008*t^4 - 1066*t^3 + 168*t^2 + 36*t + 48

theorem complement_spec {t : R} (ht : traceRelation t=0) : (2-t)*complement t=97 := by
  unfold traceRelation at ht
  unfold complement
  linear_combination -ht

theorem derivative_dvd {t : R} (ht : traceRelation t=0) : traceDerivative t ∣ 97 := by
  refine ⟨2*t^47 + t^46 - 93*t^45 - 45*t^44 + 2024*t^43 + 946*t^42 - 27391*t^41 - 12341*t^40
      + 258300*t^39 + 111930*t^38 - 1802606*t^37 - 749398*t^36 + 9650784*t^35 + 3838380*t^34
      - 40549743*t^33 - 15380937*t^32 + 135667752*t^31 + 48903492*t^30 - 364631300*t^29
      - 124403620*t^28 + 790803552*t^27 + 254186856*t^26 - 1385189988*t^25 - 417225900*t^24
      + 1955001360*t^23 + 548354040*t^22 - 2210784840*t^21 - 573166440*t^20 + 1984992000*t^19
      + 471435600*t^18 - 1396627965*t^17 - 300540195*t^16 + 756197910*t^15 + 145422675*t^14
      - 307383615*t^13 - 51895935*t^12 + 90668760*t^11 + 13123110*t^10 - 18500625*t^9 - 2220075*t^8
      + 2433860*t^7 + 230230*t^6 - 184690*t^5 - 12650*t^4 + 6624*t^3 + 276*t^2 - 71*t - 1,?_⟩
  unfold traceDerivative
  unfold traceRelation at ht
  linear_combination -(96*t^46 + 46*t^45 - 4275*t^44 - 1980*t^43 + 88924*t^42 + 39732*t^41
      - 1147713*t^40 - 493640*t^39 + 10297560*t^38 + 4253340*t^37 - 68195218*t^36 - 26978328*t^35
      + 345454200*t^34 + 130504920*t^33 - 1368903393*t^32 - 492189984*t^31 + 4303507296*t^30
      + 1467104760*t^29 - 10823114940*t^28 - 3483301360*t^27 + 21860069616*t^26 + 6608858256*t^25
      - 35464201500*t^24 - 10013421600*t^23 + 46061739360*t^22 + 12063788880*t^21 - 47572814520*t^20
      - 11463328800*t^19 + 38657719200*t^18 + 8485840800*t^17 - 24343755795*t^16 - 4808643120*t^15
      + 11633814000*t^14 + 2035917450*t^13 - 4099778865*t^12 - 622751220*t^11 + 1023602580*t^10
      + 131231100*t^9 - 170945775*t^8 - 17760600*t^7 + 17497480*t^6 + 1381380*t^5 - 948750*t^4
      - 50600*t^3 + 20424*t^2 + 552*t - 73)*ht

private theorem homogeneous_value (t B : R) :
    homogeneous coeffs (-t*B) B = traceRelation t * B^48 := by
  simp [coeffs,homogeneous,traceRelation]
  ring

private theorem homogeneous_slope (t B : R) :
    slope coeffs (-t*B) B = -traceDerivative t * B^47 := by
  simp [coeffs,homogeneous,slope,traceDerivative]
  ring

theorem separate {t : R} (ht : traceRelation t=0) (A B : R) :
    ∃ H, normForm A B = (A+t*B)*(-traceDerivative t*B^47+(A+t*B)*H) := by
  obtain ⟨H,hH⟩ := expansion coeffs (-t*B) B (A+t*B)
  rw [show -t*B+(A+t*B)=A by ring,homogeneous_value,homogeneous_slope,ht,zero_mul,zero_add] at hH
  exact ⟨H, by unfold normForm; linear_combination hH⟩

theorem factor_sum (a b : R) : (a+b)*normForm (a^2+b^2) (a*b) = a^97+b^97 := by
  simp [normForm,coeffs,homogeneous]
  ring

/-- The chosen quadratic factor is coprime to the full complementary factor. -/
theorem separated_factor {t a b c : R} (ht : traceRelation t = 0)
    (hab : IsCoprime a b) (hs : IsCoprime (a+b) 97) (hc : IsCoprime c 97)
    (he : a^97+b^97 = c^5) :
    ∃ D : R, (a^2+b^2+t*(a*b))*D = c^5 ∧ IsCoprime (a^2+b^2+t*(a*b)) D := by
  let L := a^2+b^2+t*(a*b)
  obtain ⟨H,hH⟩ := separate ht (a^2+b^2) (a*b)
  let D := -traceDerivative t*(a*b)^47 + L*H
  have prod : L*((a+b)*D) = c^5 := by
    rw [← he, ← factor_sum, hH]
    change L*((a+b)*D) = (a+b)*(L*D)
    ring
  have la : IsCoprime L (a*b) := by
    apply IsCoprime.mul_right
    · convert hab.symm.pow_left (m := 2) |>.add_mul_left_left (a+t*b) using 1
      unfold L
      ring
    · convert hab.pow_left (m := 2) |>.add_mul_left_left (b+t*a) using 1
      unfold L
      ring
  have sprod : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa [add_comm] using hab.mul_add_left_left 1)
  have ls : IsCoprime L (a+b) := by
    have h := ((hs.of_isCoprime_of_dvd_right (show t-2 ∣ 97 from ⟨-complement t,by linear_combination (complement_spec ht).symm⟩)).mul_right sprod).add_mul_left_right (a+b)
    convert h.symm using 1
    unfold L
    ring
  have hp := hc.pow_left (m := 5) |>.of_isCoprime_of_dvd_left (show L ∣ c^5 from ⟨_,prod.symm⟩)
  have ld := (hp.of_isCoprime_of_dvd_right (derivative_dvd ht)).neg_right
  exact ⟨_, prod, ls.mul_right ((ld.mul_right (la.pow_right (n := 47))).add_mul_left_right H)⟩

end Algebra

private theorem sum_coprime_product {R : Type*} [CommRing R] {a b : R}
    (hab : IsCoprime a b) : IsCoprime (a+b) (a*b) :=
  IsCoprime.mul_right (by simpa using hab.symm.mul_add_left_left 1)
    (by simpa [add_comm] using hab.mul_add_left_left 1)

/-- Extract the normalized factor using only coprimality and the derivative
identity. This avoids dividing in a residue ring at the ramified prime. -/
private theorem normalized_factor {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {t a b k v : R} (ht : traceRelation t=0) (hab : IsCoprime a b)
    (hv : v ≠ 0) (hs : a+b=97*k) (hq : normForm (a^2+b^2) (a*b)=97*v^5) :
    ∃ E : R, let G := -a*b+97*complement t*k^2
             G*E=v^5 ∧ IsCoprime G E := by
  let G := -a*b+97*complement t*k^2
  let L := a^2+b^2+t*(a*b)
  have hδ := complement_spec ht
  have hL : L = (2-t)*G := by
    dsimp [L,G]
    linear_combination (a+b+97*k)*hs - 97*k^2*hδ
  have hpab := (sum_coprime_product hab).of_isCoprime_of_dvd_left (show (97:R) ∣ a+b from ⟨k,hs⟩)
  have gp : IsCoprime G 97 := by
    convert (hpab.symm.neg_left.add_mul_left_left (complement t*k^2)) using 1
    dsimp [G]
    ring
  have lab : IsCoprime L (a*b) := by
    apply IsCoprime.mul_right
    · convert hab.symm.pow_left (m := 2) |>.add_mul_left_left (a+t*b) using 1
      dsimp [L]; ring
    · convert hab.pow_left (m := 2) |>.add_mul_left_left (b+t*a) using 1
      dsimp [L]; ring
  have gab := lab.of_isCoprime_of_dvd_left (show G ∣ L from ⟨2-t,by rw [hL,mul_comm]⟩)
  obtain ⟨H,hH⟩ := separate ht (a^2+b^2) (a*b)
  let D := -traceDerivative t*(a*b)^47+L*H
  have hLD : L*D=97*v^5 := hH.symm.trans hq
  have hGD : G*((2-t)*D)=97*v^5 := by rw [← hLD,hL]; ring
  have gn : G ≠ 0 := by
    intro hz
    have hvz : (97:R)*v^5=0 := by rw [← hGD,hz,zero_mul]
    exact (mul_ne_zero (by norm_num : (97:R) ≠ 0) (pow_ne_zero 5 hv)) hvz
  obtain ⟨E,hE⟩ := gp.dvd_of_dvd_mul_left (show G ∣ 97*v^5 from ⟨_,hGD.symm⟩)
  have hcancel : (2-t)*D=97*E := by
    apply mul_left_cancel₀ gn
    rw [hGD,hE]
    ring
  have gl : IsCoprime G D := by
    have hp := (gp.of_isCoprime_of_dvd_right (derivative_dvd ht)).neg_right
    convert (hp.mul_right (gab.pow_right (n := 47))).add_mul_left_right ((2-t)*H) using 1
    dsimp [D]; rw [hL]; ring
  exact ⟨E,hE.symm,((gp.of_isCoprime_of_dvd_right ⟨_,hδ.symm⟩).mul_right gl).of_isCoprime_of_dvd_right
    (show E ∣ (2-t)*D from ⟨97,by rw [hcancel,mul_comm]⟩)⟩

abbrev C97 := CyclotomicField 97 ℚ
abbrev K := ↥(maximalRealSubfield C97)

private instance : NeZero ((97 : ℕ) : ℚ) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
instance : IsCyclotomicExtension {97} ℚ C97 := CyclotomicField.isCyclotomicExtension 97 ℚ
instance : IsCMField C97 := IsCyclotomicExtension.Rat.isCMField C97 (S := {97}) ⟨97, rfl, by decide⟩

theorem degree_real : Module.finrank ℚ K = 48 := by
  have h := Module.finrank_mul_finrank ℚ K C97
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K C97, IsCyclotomicExtension.Rat.finrank 97 C97,
    Nat.totient_prime (by decide)] at h
  omega

noncomputable abbrev zeta := IsCyclotomicExtension.zeta 97 ℚ C97
theorem primitive : IsPrimitiveRoot zeta 97 := IsCyclotomicExtension.zeta_spec 97 ℚ C97

noncomputable def realTrace : K :=
  ⟨zeta + zeta⁻¹, by
    intro φ
    have h : (φ zeta)^97 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
    have hc : star (φ zeta) = (φ zeta)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by decide))).symm
    rw [map_add, map_inv₀, star_add, star_inv₀, hc, inv_inv, add_comm]⟩

noncomputable def integralTrace : 𝓞 K :=
  ⟨realTrace, isIntegral_algebraMap_iff (B := C97) |>.mp
    (show IsIntegral ℤ (zeta + zeta⁻¹) from
      (primitive.isIntegral (by decide)).add (primitive.inv.isIntegral (by decide)))⟩

theorem root_relation {F : Type*} [Field F] {z : F} (h : IsPrimitiveRoot z 97) :
    traceRelation (z+z⁻¹) = 0 := by
  have hn := h.ne_zero (by decide)
  have id : (z-1)*z^48*traceRelation (z+z⁻¹) = z^97-1 := by
    unfold traceRelation
    field_simp
    ring
  rw [h.pow_eq_one, sub_self] at id
  exact (mul_eq_zero.mp id).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (h.ne_one (by decide))) (pow_ne_zero _ hn))

theorem trace_is_root : traceRelation integralTrace = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact root_relation primitive



abbrev O := 𝓞 K

def quadratic (a b : ℤ) : O := (a:O)^2+(b:O)^2+integralTrace*(a*b)

/-- For a coprime product which is a fifth power, the ideal of the first factor
is a fifth power without any class-number hypothesis. -/
theorem ideal_fifth {x y z : O} (cop : IsCoprime x y) (prod : x*y=z^5) :
    ∃ I : Ideal O, I^5 = Ideal.span {x} := by
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff x y).mpr cop)
  have hp : Ideal.span {x} * Ideal.span {y} = (Ideal.span {z})^5 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,prod]
  obtain ⟨I,hi⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) hp
  exact ⟨I,associated_iff_eq.mp hi⟩

/-- This last step requires only absence of 5-torsion in the class number. -/
theorem unit_of_ideal_fifth (classes : Nat.Coprime 5 (classNumber K)) {x : O}
    {I : Ideal O} (hi : I^5 = Ideal.span {x}) : ∃ (ε : Oˣ) (w : O), x=(ε:O)*w^5 := by
  have powPrincipal : (I^5).IsPrincipal := hi ▸ ⟨x,rfl⟩
  have principal := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime classes powPrincipal
  obtain ⟨w,hw⟩ := principal
  rw [hw,Ideal.span_singleton_pow] at hi
  obtain ⟨ε,he⟩ := Ideal.span_singleton_eq_span_singleton.mp hi
  exact ⟨ε,w,by simpa only [mul_comm] using he.symm⟩

/-- The exact algebraic integer used when 97 divides the sum of the bases. -/
def normalized (a b k : ℤ) : O :=
  -(a:O)*b + 97*complement integralTrace*(k:O)^2

theorem unramified_split {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^97+b^97=c^5) (hs : ¬(97:ℤ) ∣ a+b) :
    ∃ D : O, quadratic a b * D = (c:O)^5 ∧ IsCoprime (quadratic a b) D := by
  have prime : Prime (97:ℤ) := by norm_num
  have hc : IsCoprime c (97:ℤ) := by
    apply IsCoprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    let : Fact (Nat.Prime 97) := ⟨by decide⟩
    have eqn := congrArg (fun n : ℤ => (n:ZMod 97)) he
    push_cast at eqn
    rw [ZMod.pow_card,ZMod.pow_card,(ZMod.intCast_zmod_eq_zero_iff_dvd c 97).mpr h] at eqn
    apply hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 97).mp
    simpa using eqn
  let f := Int.castRingHom O
  exact separated_factor (a:=f a) (b:=f b) (c:=f c) trace_is_root
    ((NinetySevenRationalDescent.integer_factors hg he).1.map f)
    (by simpa [map_ofNat] using (prime.coprime_iff_not_dvd.mpr hs).symm.map f)
    (by simpa [map_ofNat] using hc.map f) (by simpa using congrArg f he)

theorem ramified_split {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^97+b^97=c^5) (hs : (97:ℤ) ∣ a+b) (hc : c≠0) :
    ∃ k u v : ℤ, a+b=97*k ∧ a+b=97^4*u^5 ∧ c=97*u*v ∧
      quadratic a b=(2-integralTrace)*normalized a b k ∧
      ∃ D : O, normalized a b k*D=(v:O)^5 ∧ IsCoprime (normalized a b k) D := by
  obtain ⟨hab,branch⟩ := NinetySevenRationalDescent.integer_factors hg he
  rw [ite_eq_left hs] at branch
  obtain ⟨u,v,hu,hv,hcuv,_⟩ := branch
  obtain ⟨k,hk⟩ := hs
  have vne : v≠0 := by rintro rfl; simp [hc] at hcuv
  have sn : (a:O)+b ≠ 0 := by
    have hn : a+b ≠ 0 := by
      intro h
      have eqn := (NinetySevenRationalDescent.factor_sum (by decide : Odd 97) a b).trans he
      rw [h,zero_mul] at eqn
      exact (pow_ne_zero 5 hc) eqn.symm
    exact_mod_cast hn
  let f := Int.castRingHom O
  have hk' : (a:O)+b=97*(k:O) := by exact_mod_cast hk
  have product := (factor_sum (a:O) (b:O)).trans (show (a:O)^97+(b:O)^97=(c:O)^5 by exact_mod_cast he)
  have integerProduct := (NinetySevenRationalDescent.factor_sum (by decide : Odd 97) a b).trans he
  rw [hv] at integerProduct
  have prod' : ((a:O)+b)*(97*(v:O)^5)=(c:O)^5 := by exact_mod_cast integerProduct
  have hq := mul_left_cancel₀ sn (product.trans prod'.symm)
  obtain ⟨D,hD⟩ := normalized_factor (a:=f a) (b:=f b) (k:=f k) (v:=f v)
    trace_is_root (hab.map f) (by change (v:O)≠0; exact_mod_cast vne) hk' hq
  refine ⟨k,u,v,hk,hu,hcuv,?_,D,hD⟩
  unfold quadratic normalized
  linear_combination ((a:O)+b+97*(k:O))*hk' - 97*(k:O)^2*(complement_spec trace_is_root)

/-- The primitive integer equation forces the selected quadratic or normalized
quadratic to be a unit times a fifth power if the real class number is prime to five. -/
theorem quadratic_descent (classes : Nat.Coprime 5 (classNumber K)) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c=1) (he : a^97+b^97=c^5) (hc : c≠0) :
    ∃ (ε : Oˣ) (w : O), quadratic a b =
      (if (97:ℤ) ∣ a+b then 2-integralTrace else 1) * (ε:O) * w^5 := by
  split_ifs with hs
  · obtain ⟨k,_,_,_,_,_,hQ,D,hD,cop⟩ := ramified_split hg he hs hc
    obtain ⟨I,hi⟩ := ideal_fifth cop hD
    obtain ⟨ε,w,hw⟩ := unit_of_ideal_fifth classes hi
    exact ⟨ε,w,by rw [hQ,hw,mul_assoc]⟩
  · obtain ⟨D,hD,cop⟩ := unramified_split hg he hs
    obtain ⟨I,hi⟩ := ideal_fifth cop hD
    obtain ⟨ε,w,hw⟩ := unit_of_ideal_fifth classes hi
    exact ⟨ε,w,by rw [one_mul,hw]⟩

end
end Proofs.Beal.NinetySevenQuadraticFactor
