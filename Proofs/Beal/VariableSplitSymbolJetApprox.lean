module

public import Proofs.Beal.VariableSplitSymbolJetPolynomial
public import Proofs.Beal.VariableSplitFiltrationStep
import Mathlib.Tactic

/-! # Simultaneous Laurent approximations at a local place

Lift scaled inputs to polynomials whose coefficients all lie between
0 and p−1. A difference of two such polynomials has unit first nonzero
coefficient. Removing its initial power of X therefore gives the
unit part, to the prescribed relative precision.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetApprox
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
open VariableSplitSymbolJetPolynomial VariableSplitSymbolJetSymbol
open VariableSplitSymbolJetBound VariableSplitSymbolJetLog
open Polynomial
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

variable {p h m N n d : ℕ} {K : Type*} [Field K] {P : Place K p} {x y : K}
  {F G : ℤ[X]}

def Digits (p : ℕ) (F : ℤ[X]) := ∀ k : ℕ, ∃ i : ℕ, i < p ∧ F.coeff k = i

def Precise (P : Place K p) (h d n : ℕ) (x : K) : Prop :=
  ∃ k : ℕ, P.v (P.π^d*x) = k ∧ k+2*h ≤ n

theorem precise (P : Place K p) (h : ℕ) (s : Finset K) (nz : ∀ z ∈ s, z ≠ 0) :
    ∃ d n : ℕ, ∀ z ∈ s, Precise P h d n z := by
  let k := fun z => (P.v z).untopD 0
  let d := ∑ z ∈ s, (k z).natAbs
  refine ⟨d,d+d+2*h,?_⟩
  intro z hz
  have hv : (k z : WithTop ℤ) = P.v z := by
    unfold k
    obtain ⟨t,r⟩ := WithTop.ne_top_iff_exists.mp (P.v.ne_top_iff.mpr (nz z hz))
    rw [←r]
    simp
  have hl : (k z).natAbs ≤ d := Finset.single_le_sum (f:=fun t => (k t).natAbs)
    (fun _ _ => Nat.zero_le _) hz
  refine ⟨(d+k z).toNat,?_,by omega⟩
  rw [P.v.map_mul,P.v.map_pow,P.uniform,←hv]
  simp only [nsmul_one]
  norm_cast
  omega

theorem Precise.ok (u : Precise P h d n x) : 0 ≤ P.v (P.π^d*x) := by
  obtain ⟨k,e,_⟩ := u
  rw [e]
  positivity

theorem Precise.sub (u : Precise P h d n (x-y))
    (hf : Near P (P.π^d*x-ev P F) n) (hg : Near P (P.π^d*y-ev P G) n) :
    ∃ k : ℕ, P.v (P.π^d*(x-y)) = k ∧ k+2*h ≤ n ∧
      Near P (P.π^d*(x-y)-ev P (F-G)) n := by
  obtain ⟨k,e,l⟩ := u
  refine ⟨k,e,l,?_⟩
  rw [map_sub,mul_sub,sub_sub_sub_comm]
  exact hf.sub hg

structure Approx (P : Place K p) (h d : ℕ) (x : K) (F : ℤ[X]) where
  k : ℕ
  unit : ℤ[X]
  eq : F = X^k*unit
  val : UnitAt P (ev P unit)
  near : Near P (x/P.π^((k:ℤ)-d)-ev P unit) (2*h)

namespace Approx
def entry (j : Window p h m N) (a : Approx P h d x F) : Entry p h N :=
  ⟨(a.k:ℤ)-d, series a.unit, log h (series a.unit), (unit_of_ev j a.val).logs j⟩

theorem value (j : Window p h m N) (a : Approx P h d x F) :
    (a.entry j).val = form F / (inc PowerSeries.X)^d := by
  change (inc PowerSeries.X)^((a.k:ℤ)-d) * form a.unit = _
  conv_rhs => rw [a.eq,map_mul,map_pow,form_X]
  rw [zpow_sub₀ t_ne,zpow_natCast,zpow_natCast,div_mul_eq_mul_div]
end Approx

variable [Fact p.Prime]

theorem digits_X (d : ℕ) : Digits p (X^d) := by
  intro k
  rw [coeff_X_pow]
  split
  · exact ⟨1,(Fact.out : p.Prime).one_lt,by simp⟩
  · exact ⟨0,(Fact.out : p.Prime).pos,by simp⟩

theorem digit_polynomial (P : Place K p) (n : ℕ) (ok : 0 ≤ P.v x) :
    ∃ F : ℤ[X], Digits p F ∧ Near P (x-ev P F) n := by
  induction n generalizing x with
  | zero =>
    refine ⟨0,fun _ => ⟨0,(Fact.out : p.Prime).pos,by simp⟩,?_⟩
    simpa [Near] using ok
  | succ n ih =>
    let z := (P.r x).val
    have he : Near P (x-(z:K)) 1 :=
      (equal_res ok (VariableSplitFiltrationPower.nat_int P _)).mp
        (by rw [res_nat];exact (ZMod.natCast_zmod_val _).symm)
    obtain ⟨y,hy,eq⟩ := VariableSplitFiltrationPower.factor he
    rw [pow_one] at eq
    obtain ⟨F,dF,hF⟩ := ih hy
    refine ⟨X*F+C (z:ℤ),?_,?_⟩
    · intro k
      cases k with
      | zero => exact ⟨z,(P.r x).val_lt,by simp⟩
      | succ k => simpa [coeff_X_mul] using dF k
    · rw [map_add,map_mul,ev_X,ev_C,Int.cast_natCast,
        show x-(P.π*ev P F+z)=(y-ev P F)*P.π by linear_combination eq]
      exact hF.mul (by simpa using P.power 1)

private theorem nonzero (a : Digits p F) (b : Digits p G) (i : ℕ)
    (ne : (F-G).coeff i ≠ 0) : ((F-G).coeff i : ZMod p) ≠ 0 := by
  obtain ⟨u,hu,eu⟩ := a i
  obtain ⟨v,hv,ev⟩ := b i
  rw [coeff_sub,eu,ev,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_ne_zero]
  intro e
  have l := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hu,ZMod.val_natCast_of_lt hv] at l
  exact ne (by rw [coeff_sub,eu,ev,l,sub_self])

theorem difference (pos : 0<h) (pr : Precise P h d n x)
    (a : Digits p F) (b : Digits p G) (e : Near P (P.π^d*x-ev P (F-G)) n) :
    Nonempty (Approx P h d x (F-G)) := by
  obtain ⟨k,eq,hle⟩ := pr
  have v : P.v (ev P (F-G)) = k := by
    have lt : P.v (P.π^d*x) < P.v (-(P.π^d*x-ev P (F-G))) := by
      rw [eq,P.v.map_neg]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) e
    have l := P.v.map_add_eq_of_lt_left lt
    rwa [show P.π^d*x+ -(P.π^d*x-ev P (F-G)) = ev P (F-G) by ring,eq] at l
  have nz : F-G ≠ 0 := by
    intro z
    rw [z,map_zero,P.v.map_zero] at v
    exact (WithTop.natCast_ne_top _ v.symm)
  let i := (F-G).natTrailingDegree
  have hd : X^i ∣ F-G := X_pow_dvd_iff.mpr fun _ l => coeff_eq_zero_of_lt_natTrailingDegree l
  obtain ⟨U,u⟩ := hd
  have r := nonzero a b i (mt trailingCoeff_eq_zero.mp nz)
  have er : (F-G).coeff i = U.coeff 0 := by
    rw [u]
    simpa using coeff_X_pow_mul U i 0
  rw [er,←res_ev P] at r
  have uv : UnitAt P (ev P U) := by
    have nn := ev_ok P U
    have lt : P.v (ev P U) < 1 := lt_of_not_ge (mt (P.ker nn).mpr r)
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt lt)
    rw [UnitAt,←ht]
    rw [←ht] at nn lt
    norm_cast at nn lt ⊢
    omega
  have ei : i = k := by
    rw [u,map_mul,map_pow,ev_X,P.v.map_mul,P.v.map_pow,P.uniform,
      show P.v (ev P U) = 0 from uv,add_zero,nsmul_one] at v
    exact Nat.cast_injective (R:=WithTop ℤ) v
  refine ⟨⟨i,U,u,uv,?_⟩⟩
  have hl := e.lower (show i+2*h ≤ n by omega)
  have np := P.uniform_ne
  rw [u,map_mul,map_pow,ev_X,
    show P.π^d*x-P.π^i*ev P U = P.π^i*(x/P.π^((i:ℤ)-d)-ev P U) by
      rw [zpow_sub₀ np,zpow_natCast,zpow_natCast,div_div_eq_mul_div,mul_sub,
        mul_div_cancel₀ _ (pow_ne_zero _ np),mul_comm x]] at hl
  rw [Near,Nat.cast_add,P.v.map_mul,P.v.map_pow,P.uniform,nsmul_one,
    WithTop.add_le_add_iff_left (WithTop.natCast_ne_top _)] at hl
  exact hl

#print axioms precise
#print axioms digit_polynomial
#print axioms difference
end
end Proofs.Beal.VariableSplitSymbolJetApprox
