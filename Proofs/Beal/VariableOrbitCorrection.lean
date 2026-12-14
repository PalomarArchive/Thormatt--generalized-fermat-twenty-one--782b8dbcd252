module

public import Proofs.Beal.VariableOrbitDistribution
public import Proofs.Beal.VariableOrbitParity
import Mathlib.Tactic

/-! # Two geometric corrections for a product of distinct primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCorrection
open Finset DirichletCharacter ZMod Polynomial SeventeenLogDistribution
open VariableOrbitZeta (Character)
open VariableOrbitDistribution VariableOrbitParity
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {N p q m n b c e f : ℕ} [NeZero N] {F : ℤ[X]}

/-- The conductor-`p` factor has multiplicity `e` and inverse multiplier `b`.
The conductor-`q` factor uses `f` and `c`, respectively. -/
def extra (p q e f b c : ℕ) (χ : Character N) : ℂ :=
  if χ.conductor=p then
    1 - χ.primitiveCharacter (q:ZMod χ.conductor) +
      (e:ℂ) * (q-1:ℂ) * (χ.primitiveCharacter (b:ZMod χ.conductor)-1)
  else if χ.conductor=q then
    1 - χ.primitiveCharacter (p:ZMod χ.conductor) +
      (f:ℂ) * (p-1:ℂ) * (χ.primitiveCharacter (c:ZMod χ.conductor)-1)
  else 1

private theorem geom_ne (hp : p.Prime) (hb : (m:ZMod p)*b=1)
    {z : ℂ} (hz : z^p=1) : geom m z ≠ 0 := by
  have red : m*b%p=1 := by
    have eq := (ZMod.natCast_eq_natCast_iff (m*b) 1 p).mp (by rw [Nat.cast_mul,hb,Nat.cast_one])
    exact Eq.trans eq (Nat.mod_eq_of_lt hp.one_lt)
  intro h
  have hm : z^m=1 := by
    have e := geometric m z
    rw [h,mul_zero] at e
    exact (sub_eq_zero.mp e).symm
  have eq : z=1 := by
    calc
      _ = z^(m*b%p) := by rw [red,pow_one]
      _ = z^(m*b) := (pow_eq_pow_mod _ hz).symm
      _ = 1 := by rw [pow_mul,hm,one_pow]
  subst z
  simp [geom] at h
  simp [h] at red

private theorem split_log (hN : N=p*q) (hp : p.Prime) (hq : q.Prime)
    (hb : (m:ZMod p)*b=1) (hc : (n:ZMod q)*c=1)
    (hF : ∀ z : ℂ, aeval z F = (1-z)*geom n (z^p)^f*geom m (z^q)^e)
    (χ : Character N) :
    correctedLog F χ = logSum χ + f * correction p n χ + e * correction q m χ := by
  rw [correctedLog,logSum,correction,correction,mul_sum,mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j=0
  · have ne : N≠1 := by rw [hN]; exact Nat.ne_of_gt (one_lt_mul_of_lt_of_le hp.one_lt hq.one_le)
    simp [hj,χ.map_zero' ne]
  have h : 1 - stdAddChar j ≠ 0 := fun u =>
    hj (injective_stdAddChar ((sub_eq_zero.mp u).symm.trans stdAddChar.map_zero_eq_one.symm))
  have full : stdAddChar j ^ N = 1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have hq' := pow_ne_zero f (geom_ne hq hc (z:=stdAddChar j ^ p) (by rw [←pow_mul,←hN,full]))
  have hp' := pow_ne_zero e (geom_ne hp hb (z:=stdAddChar j ^ q)
    (by rw [←pow_mul,mul_comm q p,←hN,full]))
  rw [hF,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero h hq')) (norm_ne_zero_iff.mpr hp'),
    norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr hq'),
    norm_pow,norm_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

omit [NeZero N] in
theorem divisors (hN : N=p*q) (hp : p.Prime) (hq : q.Prime)
    {d : ℕ} (hd : d ∣ N) : d=1 ∨ d=p ∨ d=q ∨ d=N := by
  rw [hN] at hd ⊢
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl|rfl <;> simp

private theorem ordinary_at (hN : N=p*q) (hp : p.Prime) (hq : q.Prime)
    [NeZero p] (h : p ∣ N) (ψ : Character p) :
    logSum (changeLevel h ψ) = (1-ψ (q:ZMod p))*logSum ψ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  subst N
  exact change_level hp.ne_one hq ψ

private theorem ordinary (hN : N=p*q) (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    {d : ℕ} [NeZero d] (div : d ∣ N) (hn : d≠1) (ψ : Character d) :
    logSum (changeLevel div ψ) =
      (if d=p then 1-ψ (q:ZMod d) else if d=q then 1-ψ (p:ZMod d) else 1)*logSum ψ := by
  rcases divisors hN hp hq div with h|rfl|rfl|h
  · exact (hn h).elim
  · rw [ite_eq_left rfl]
    exact ordinary_at hN hp hq div ψ
  · rw [ite_eq_right neq.symm,ite_eq_left rfl]
    exact ordinary_at (hN.trans (mul_comm _ _)) hq hp div ψ
  · subst d
    have a : p*q ≠ p := fun h => hq.ne_one (mul_left_cancel₀ hp.ne_zero (h.trans (mul_one p).symm))
    have b : p*q ≠ q := fun h => hp.ne_one (mul_right_cancel₀ hq.ne_zero (h.trans (one_mul q).symm))
    rw [ite_eq_right (hN ▸ a : N≠p),ite_eq_right (hN ▸ b : N≠q),one_mul,changeLevel_self]

private theorem single_at (hN : N=p*q) (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    (hb : (m:ZMod p)*b=1) [NeZero p] (h : p ∣ N) (ψ : Character p) :
    correction q m (changeLevel h ψ) = ((q:ℂ)-1)*(ψ (b:ZMod p)-1)*logSum ψ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  subst N
  rw [induced ((Nat.coprime_primes hq hp).mpr neq.symm) hq,shifted hp.ne_one hb,←mul_assoc]

private theorem single (hN : N=p*q) (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    (hb : (m:ZMod p)*b=1) (χ : Character N) (hne : χ.conductor≠1) :
    correction q m χ =
      (if χ.conductor=p then ((q:ℂ)-1)*(χ.primitiveCharacter (b:ZMod χ.conductor)-1) else 0) *
        primitiveLog χ := by
  split
  next he =>
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    subst p
    have eq := single_at hN hp hq neq hb χ.conductor_dvd_level χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    exact eq
  next he =>
    rw [zero_mul]
    by_contra bad
    exact he (((Nat.dvd_prime hp).mp (supported hN χ bad)).resolve_left hne)

variable (hN : N=p*q) (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
  (hb : (m:ZMod p)*b=1) (hc : (n:ZMod q)*c=1)
  (hF : ∀ z : ℂ, aeval z F = (1-z)*geom n (z^p)^f*geom m (z^q)^e)
include hN hp hq neq hb hc hF

theorem full_eq (χ : Character N) (hn : χ ≠ 1) :
    correctedLog F χ = extra p q e f b c χ * primitiveLog χ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 : χ.conductor≠1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have baseEq := ordinary hN hp hq neq χ.conductor_dvd_level h1 χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at baseEq
  rw [split_log hN hp hq hb hc hF,baseEq,single (hN.trans (mul_comm _ _)) hq hp neq.symm hc χ h1,
    single hN hp hq neq hb χ h1,extra,primitiveLog]
  split_ifs <;> first | omega | ring

theorem full_product :
    (∏ χ ∈ evenChars N, ‖correctedLog F χ‖) =
      (∏ χ ∈ evenChars N, ‖extra p q e f b c χ‖) * ∏ χ ∈ evenChars N, ‖primitiveLog χ‖ := by
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq hN hp hq neq hb hc hF χ (mem_filter.mp h).2.1,norm_mul]

#print axioms full_eq
#print axioms full_product

end
end Proofs.Beal.VariableOrbitCorrection
