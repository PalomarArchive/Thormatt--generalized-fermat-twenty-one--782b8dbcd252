module

public import Proofs.Beal.VariableSplitSymbolDiskPower
public import Proofs.Beal.VariableSplitSymbolDiskOrder
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-! # A disk test for the multiplicity of a polynomial factor

At each irreducible divisor away from X, Y, 1−X, 1−Y and X−Y, take
the algebraic closure of the residue function field. Translation to
this point gives the divisor order one, and all coprime factors order
zero. Orders of powers give a divisibility test over the base field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolDiskSupport
open VariableSplitSymbolDisk VariableSplitSymbolDiskOrder VariableSplitSymbolParameters
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

universe v
variable {k : Type v} [Field k] {q : ℕ} {L : Type*} [Field L]

def Good (u : I → L) : Prop :=
  u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ 1-u 0 ≠ 0 ∧ 1-u 1 ≠ 0 ∧ u 0-u 1 ≠ 0

def Power (q : ℕ) (H : K k) : Prop :=
  ∀ (L : Type v) [Field L] [CharZero L] [IsAlgClosed L] (ι : k →+* L) (u : I → L),
    Good u → ∃ w : F L, emb ι u H = w^q

def Basic (a : MvPolynomial I k) : Prop :=
  a = X 0 ∨ a = X 1 ∨ a = 1-X 0 ∨ a = 1-X 1 ∨ a = X 0-X 1

abbrev incl (k : Type*) [Field k] := algebraMap (MvPolynomial I k) (K k)

private theorem order_pow (a : R L) (q : ℕ) :
    (a^q).order = (q : ℕ∞) * a.order := by
  induction q with
  | zero =>
    have e : MvPowerSeries.order (1 : R L) = 0 := by
      by_contra h
      exact one_ne_zero ((map_one (cc L)).symm.trans
        (MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h))
    rw [pow_zero,e,Nat.cast_zero,zero_mul]
  | succ q ih =>
    rw [pow_succ,MvPowerSeries.order_mul,ih,Nat.cast_succ,add_mul,one_mul]

private theorem order_dvd {a : R L} {n : ℕ} (h : a.order = n)
    (power : ∃ w : F L, inc L a = w^q) : q ∣ n := by
  obtain ⟨w,hw⟩ := power
  obtain ⟨u,v,hv,rfl⟩ := IsFractionRing.div_surjective (R L) w
  have nv : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have niv : inc L v ≠ 0 :=
    (map_ne_zero_iff (inc L) (IsFractionRing.injective _ _)).mpr nv
  change inc L a = (inc L u / inc L v)^q at hw
  rw [div_pow,eq_div_iff (pow_ne_zero q niv),←map_pow,←map_mul,←map_pow] at hw
  have e := congrArg MvPowerSeries.order (IsFractionRing.injective (R L) (F L) hw)
  rw [MvPowerSeries.order_mul,h,order_pow u] at e
  have f := congrArg ENat.toNat e
  have ne : (v^q).order ≠ ⊤ :=
    mt MvPowerSeries.order_eq_top_iff.mp (pow_ne_zero q nv)
  rw [ENat.toNat_add (ENat.natCast_ne_top _) ne,ENat.toNat_natCast,ENat.toNat_mul,
    ENat.toNat_natCast,order_pow,ENat.toNat_mul,ENat.toNat_natCast] at f
  exact (Nat.dvd_add_iff_left (dvd_mul_right q v.order.toNat)).mpr
    (f.symm ▸ dvd_mul_right q u.order.toNat)

variable [CharZero k] {p a : MvPolynomial I k}

private theorem at_point {L : Type v} [Field L] (hp : Irreducible p) (na : a ≠ 0)
    (pw : Power q (incl k a)) (ι : k →+* L) (u : I → L)
    [CharZero L] [IsAlgClosed L]
    (ker : ∀ b : MvPolynomial I k, eval₂Hom ι u b = 0 ↔ p ∣ b)
    (good : Good u) : q ∣ multiplicity p a := by
  obtain ⟨c,hc,hn⟩ := (hp.prime.finiteMultiplicity_iff_ne_zero.mpr na).exists_eq_pow_mul_and_not_dvd
  have h : (translate ι u a).order = ↑(multiplicity p a) := by
    conv_lhs => rw [hc,map_mul,map_pow,MvPowerSeries.order_mul,order_zero ι u ker hn,
      order_pow,order_one ι u hp ker,mul_one,add_zero]
  apply order_dvd h
  rw [←emb_poly]
  exact pw L ι u good

omit [CharZero k] in
private theorem good_of_ker (ι : k →+* L) (u : I → L)
    (ker : ∀ b : MvPolynomial I k, eval₂Hom ι u b = 0 ↔ p ∣ b)
    (away : ∀ b : MvPolynomial I k, Basic b → ¬p ∣ b) : Good u := by
  have n (b : MvPolynomial I k) (h : Basic b) : eval₂Hom ι u b ≠ 0 :=
    fun eq => away b h ((ker b).mp eq)
  exact ⟨by simpa using n (X 0) (Or.inl rfl),
    by simpa using n (X 1) (Or.inr (Or.inl rfl)),
    by simpa using n (1-X 0) (Or.inr (Or.inr (Or.inl rfl))),
    by simpa using n (1-X 1) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    by simpa using n (X 0-X 1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

/-- Every irreducible factor outside the five indicated polynomials has
multiplicity divisible by q. -/
theorem multiplicity_dvd (hp : Irreducible p) (na : a ≠ 0)
    (pw : Power q (incl k a))
    (away : ∀ b : MvPolynomial I k, Basic b → ¬p ∣ b) : q ∣ multiplicity p a := by
  let J := Ideal.span ({p} : Set (MvPolynomial I k))
  have : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  let D := (MvPolynomial I k) ⧸ J
  let M := AlgebraicClosure (FractionRing D)
  let j := (algebraMap (FractionRing D) M).comp (algebraMap D (FractionRing D))
  have hj : Function.Injective j := (algebraMap (FractionRing D) M).injective.comp
    (IsFractionRing.injective D (FractionRing D))
  let f := j.comp (Ideal.Quotient.mk J)
  let ι := f.comp MvPolynomial.C
  let u : I → M := fun i => f (X i)
  have e : eval₂Hom ι u = f := ringHom_ext (fun x => eval₂Hom_C ι u x)
    (fun i => eval₂Hom_X' ι u i)
  have ker (b : MvPolynomial I k) : eval₂Hom ι u b = 0 ↔ p ∣ b := by
    rw [e]
    change j (Ideal.Quotient.mk J b) = 0 ↔ _
    rw [←map_zero j,hj.eq_iff,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have : CharZero M := charZero_of_injective_ringHom ι.injective
  exact at_point hp na pw ι u ker (good_of_ker ι u ker away)

#print axioms multiplicity_dvd
end
end Proofs.Beal.VariableSplitSymbolDiskSupport
