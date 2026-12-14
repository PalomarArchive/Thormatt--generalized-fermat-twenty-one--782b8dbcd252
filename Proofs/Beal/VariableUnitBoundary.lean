module

public import Proofs.Beal.VariableRealUnit
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Unit detection forces coprimality with the conductor degree

If q divides p−1, the real ramification identity expresses p² as a unit
times a q-th power. Unit detection would make p² a q-th power in the
cyclotomic field. Such a root would be fixed by every automorphism since
there is no primitive q-th root of unity there. Its rational p-adic
valuation rules it out.
-/

@[expose] public section
namespace Proofs.Beal.VariableUnitBoundary

open NumberField VariableRealFactor VariableRealUnit
noncomputable section
set_option maxHeartbeats 700000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- An odd prime power root of the conductor square cannot lie in the
cyclotomic field when the two primes are distinct. -/
theorem no_root (h : q ≠ p) (hl : 2 < q) (y : K) : y^q ≠ (p:K)^2 := by
  intro he
  have h₂ : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hl
  have hn : ¬ q ∣ p := hq.out.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hq.out hp.out).mpr h)
  have nz : (p:K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hy : y ≠ 0 := by
    intro e
    exact nz (he.symm.trans (by rw [e,zero_pow hq.out.ne_zero]))
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have fixed (σ : Gal(K/ℚ)) : σ y = y := by
    by_contra ne
    have period : (σ y / y)^q = 1 := by
      rw [div_pow,←map_pow,he,map_pow,map_natCast,div_self nz]
    have prim : IsPrimitiveRoot (σ y / y) q := IsPrimitiveRoot.iff_orderOf.mpr
      (orderOf_eq_prime period (fun eq => ne ((div_eq_one_iff_eq hy).mp eq)))
    have hd := Units.dvd_torsionOrder_of_isPrimitiveRoot prim
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p)] at hd
    split_ifs at hd
    · exact hn hd
    · exact h₂ ((hq.out.dvd_mul.mp hd).resolve_right hn)
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) y).mpr fixed
  have eq : r^q = (p:ℚ)^2 := by
    apply (algebraMap ℚ K).injective
    rw [map_pow,hr,map_pow,map_natCast,he]
  have val := congrArg (padicValRat p) eq
  rw [padicValRat.pow,padicValRat.pow,padicValRat.self hp.out.one_lt,mul_one] at val
  have dvd : (q:ℤ) ∣ ((2:ℕ):ℤ) := ⟨_,val.symm⟩
  exact h₂ (by exact_mod_cast dvd)

variable [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)

include hz in
/-- The conductor degree condition follows from unit detection alone. -/
theorem coprime (h : q ≠ p) (hl : 2 < q) (detect : UnitDetection q K) : q.Coprime (p-1) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  rintro ⟨m,hm⟩
  have hr : ¬ (q:ℤ) ∣ (p:ℤ)^2 := by
    intro d
    have hd := (Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow d
    exact h ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp (by exact_mod_cast hd))
  obtain ⟨ε,hε⟩ := ramification_scale hz
  rw [hm,Nat.mul_comm q m,pow_mul,mul_comm] at hε
  obtain ⟨u,hu⟩ := detect ε ((delta hz)^m) ((p:ℤ)^2) hr (by
    rw [hε,Int.cast_pow,Int.cast_natCast,sub_self]
    exact dvd_zero _)
  have pow : ((u:O K)*(delta hz)^m)^q = (p:O K)^2 := by
    rw [mul_pow,←Units.val_pow_eq_pow_val,←hu,hε]
  apply no_root h hl (algebraMap (O K) K ((u:O K)*(delta hz)^m))
  rw [←map_pow,pow,map_pow,map_natCast]

#print axioms no_root
#print axioms coprime

end
end Proofs.Beal.VariableUnitBoundary
