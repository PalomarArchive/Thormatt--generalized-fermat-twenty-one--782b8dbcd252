module

public import Proofs.Beal.VariableOrbitCorrection
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Rectangular coordinates for the characters at a product of two primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCoordinates
open DirichletCharacter ZMod
open VariableOrbitZeta (Character)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

/-- Local logarithms with a generator lifted to be one at the other prime.
The stride `s` expresses the local roots as powers of a common root of order `m`. -/
structure Axis (N p q m : ℕ) [NeZero N] where
  g : (ZMod N)ˣ
  log : ℕ → ℕ
  s : ℕ
  period : m=s*(p-1)
  order : g^(p-1)=1
  other : ((g:ZMod N).val:ZMod q)=1
  recover : ∀ a : ℕ, a.Coprime p → ((g:ZMod N).val:ZMod p)^log a=a
  neutral : ∀ a : ℕ, (a:ZMod p)=1 → log a=0
  minus : m=(s*log (-1:ZMod N).val)*2

structure Table (N p q m : ℕ) [NeZero N] where
  hp : p.Prime
  hq : q.Prime
  neq : p≠q
  hN : N=p*q
  hm : 0<m
  left : Axis N p q m
  right : Axis N q p m

abbrev Parameter (p q : ℕ) := Fin (p-1) × Fin (q-1)

variable {N p q m : ℕ} [NeZero N] (T : Table N p q m)

def level (p q i j : ℕ) : ℕ := (if i=0 then 1 else p)*(if j=0 then 1 else q)

def exponent (i j a : ℕ) : ℕ :=
  (T.left.s*i*T.left.log a + T.right.s*j*T.right.log a)%m

def lift (a : ℕ) : (ZMod N)ˣ := T.left.g^T.left.log a * T.right.g^T.right.log a

include T in
theorem cop : p.Coprime q := (Nat.coprime_primes T.hp T.hq).mpr T.neq
include T in
theorem dvd_left : p ∣ N := T.hN.symm ▸ dvd_mul_right p q
include T in
theorem dvd_right : q ∣ N := T.hN.symm ▸ dvd_mul_left q p

private theorem reduction (A : Axis N p q m) (B : Axis N q p m) (h : p ∣ N)
    {a : ℕ} (ha : a.Coprime p) :
    (((A.g^A.log a * B.g^B.log a : (ZMod N)ˣ):ZMod N).val:ZMod p)=a := by
  rw [←ZMod.cast_eq_val,←ZMod.castHom_apply (h:=h),Units.val_mul,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_mul,map_pow,map_pow,
    ZMod.castHom_apply,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.cast_eq_val,
    A.recover a ha,B.other,one_pow,mul_one]

theorem lift_left {a : ℕ} (ha : a.Coprime p) : ((lift T a:ZMod N).val:ZMod p)=a :=
  reduction T.left T.right (dvd_left T) ha

theorem lift_right {a : ℕ} (ha : a.Coprime q) : ((lift T a:ZMod N).val:ZMod q)=a := by
  rw [lift,mul_comm]
  exact reduction T.right T.left (dvd_right T) ha

theorem lift_eq {a : ℕ} (ha : a.Coprime N) : (lift T a:ZMod N)=a := by
  rw [←natCast_zmod_val (lift T a:ZMod N)]
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (cop T)).mp
    ⟨(ZMod.natCast_eq_natCast_iff ..).mp (lift_left T (ha.of_dvd_right (dvd_left T))),
     (ZMod.natCast_eq_natCast_iff ..).mp (lift_right T (ha.of_dvd_right (dvd_right T)))⟩
  exact T.hN.symm ▸ h

theorem decompose (χ : Character N) (u : (ZMod N)ˣ) :
    χ u = (χ T.left.g)^T.left.log (u:ZMod N).val * (χ T.right.g)^T.right.log (u:ZMod N).val := by
  have eq := (lift_eq T (ZMod.val_coe_unit_coprime u)).trans (natCast_zmod_val (u:ZMod N))
  calc
    _ = χ (lift T (u:ZMod N).val) := congrArg χ eq.symm
    _ = _ := by rw [lift,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
      map_mul,map_pow,map_pow]

variable {x : ℂ} (hx : IsPrimitiveRoot x m)

private theorem coordinate (A : Axis N p q m) (hm : 0<m) (χ : Character N)
    (root : IsPrimitiveRoot x m) : ∃ i : Fin (p-1), (x^A.s)^i.val = χ A.g := by
  have h : (χ A.g)^(p-1) = 1 := by
    rw [←map_pow,←Units.val_pow_eq_pow_val,A.order,Units.val_one,map_one]
  have : NeZero (p-1) := ⟨fun e => hm.ne' (by rw [A.period,e,mul_zero])⟩
  obtain ⟨i,hi,eq⟩ := (root.pow hm A.period).eq_pow_of_pow_eq_one h
  exact ⟨⟨i,hi⟩,eq⟩

include hx in
theorem exists_coordinates (χ : Character N) :
    ∃ k : Parameter p q, (x^T.left.s)^k.1.val=χ T.left.g ∧ (x^T.right.s)^k.2.val=χ T.right.g := by
  obtain ⟨i,hi⟩ := coordinate T.left T.hm χ hx
  obtain ⟨j,hj⟩ := coordinate T.right T.hm χ hx
  exact ⟨(i,j),hi,hj⟩

def coordinates (χ : Character N) : Parameter p q := (exists_coordinates T hx χ).choose

private theorem spec (χ : Character N) :
    (x^T.left.s)^(coordinates T hx χ).1.val=χ T.left.g ∧
    (x^T.right.s)^(coordinates T hx χ).2.val=χ T.right.g :=
  (exists_coordinates T hx χ).choose_spec

theorem injective : Function.Injective (coordinates T hx) := by
  intro χ ψ h
  have a := (spec T hx χ).1
  have b := (spec T hx χ).2
  rw [h,(spec T hx ψ).1] at a
  rw [h,(spec T hx ψ).2] at b
  exact MulChar.ext fun u => by rw [decompose T χ u,decompose T ψ u,a,b]

/-- Each character corresponds to a unique pair of exponents of local roots. -/
def parameter : Character N ≃ Parameter p q := Equiv.ofBijective (coordinates T hx)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective T hx,by
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,T.hN,
      Nat.totient_mul (cop T),Nat.totient_prime T.hp,Nat.totient_prime T.hq,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]⟩)

theorem generator_values (χ : Character N) :
    (x^T.left.s)^(parameter T hx χ).1.val=χ T.left.g ∧
    (x^T.right.s)^(parameter T hx χ).2.val=χ T.right.g := spec T hx χ

#print axioms injective
#print axioms generator_values

end
end Proofs.Beal.VariableOrbitCoordinates
