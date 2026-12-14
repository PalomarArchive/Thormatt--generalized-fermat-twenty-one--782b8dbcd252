module

public import Proofs.Beal.VariableSplitSymbolInversion
import Mathlib.Tactic

/-! # A fixed root of the normalizing product

Reversing the cyclic factors gives the square of G(1) up to an
explicit sign. The second moment of the exponents vanishes modulo p
for every prime greater than three. The root construction is fixed by
any action fixing ξ.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationNormalize
open Finset VariableSplitSymbolProduct VariableSplitSymbolCochain
  VariableSplitSymbolInversion
noncomputable section
set_option maxHeartbeats 1100000

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] {ξ : L}

def squares (n : ℕ) := ∑ i ∈ range n, i*i

theorem sum_squares (n : ℕ) : 6*squares n+3*n^2=2*n^3+n := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    rw [show squares (n+1)=squares n+n*n from sum_range_succ (fun i => i*i) _]
    nlinarith

theorem divides (hp : 3<p) : p∣squares p := by
  have q := (Fact.out : p.Prime)
  have d : ¬p∣6 := by
    rw [show 6=2*3 by decide]
    exact fun h => (q.dvd_mul.mp h).elim
      (fun e => (Nat.le_of_dvd (by decide) e).not_gt (by omega))
      (fun e => (Nat.le_of_dvd (by decide) e).not_gt hp)
  have e : (6:ZMod p)≠0 := fun h => d ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h))
  have h := congrArg (fun n : ℕ => (n:ZMod p)) (sum_squares p)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_self] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  exact (mul_eq_zero.mp (show (6:ZMod p)*(squares p:ZMod p)=0 by simpa using h)).resolve_left e

def signed (p : ℕ) (ξ : L) := (-1:L)^(∑ i ∈ range p, i)*D p ξ 1

theorem reverse (prim : IsPrimitiveRoot ξ p) (hp : 3<p) :
    G p ξ 1 = (-1:L)^(∑ i ∈ range p, i)*G p ξ⁻¹ 1 := by
  have pow : ξ^squares p=1 := by
    obtain ⟨k,h⟩ := divides hp
    rw [h,pow_mul,prim.pow_eq_one,one_pow]
  conv_rhs => rw [←one_mul ((-1:L)^_*G p ξ⁻¹ 1)]
  conv_rhs => lhs;rw [←pow]
  unfold G squares
  rw [←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [pow_mul,←mul_pow,←mul_pow,inv_pow]
  congr 1
  have z := pow_ne_zero i (prim.ne_zero (NeZero.ne p))
  field_simp
  ring

theorem square (prim : IsPrimitiveRoot ξ p) (hp : 3<p) :
    signed p ξ ^ p=G p ξ 1 ^ 2 := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [signed,mul_pow,pow_right_comm,odd.neg_pow,one_pow,←reverse_G prim,sq]
  conv_rhs => lhs;rw [reverse prim hp]
  rw [mul_assoc]

def normalization (p : ℕ) (ξ : L) := signed p ξ^((p+1)/2)/G p ξ 1

theorem power (prim : IsPrimitiveRoot ξ p) (hp : 3<p) :
    normalization p ξ ^ p=G p ξ 1 := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [normalization,div_pow,pow_right_comm,square prim hp,←pow_mul,
    show 2*((p+1)/2)=p+1 by obtain ⟨r,e⟩ := odd;omega,pow_succ',
    mul_div_cancel_right₀ _ (pow_ne_zero _ (G_one_ne prim))]

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {g : Γ}

omit [Fact p.Prime] in
theorem fixed (h : g • ξ=ξ) : g • normalization p ξ=normalization p ξ := by
  let φ := MulSemiringAction.toRingHom Γ L g
  have q : φ ξ=ξ := h
  change φ _ = _
  simp only [normalization,signed,D,map_div₀,map_pow,map_mul,map_neg,map_one,
    map_prod,map_sub,map_G,q]

#print axioms power
#print axioms fixed
end
end Proofs.Beal.VariableSplitFiltrationNormalize
