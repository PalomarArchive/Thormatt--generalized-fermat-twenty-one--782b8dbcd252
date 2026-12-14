module

public import Proofs.Beal.VariableSplitLiftWeights
public import Proofs.Beal.VariableR203Kernel
import Mathlib.Tactic

/-! # The order-56 action on the unit symbols at conductor 203

The first coordinate inverts the seventh roots, and the second acts by
the full group of nonzero residues modulo 29 on the other roots. The
additional fourth-power action on seventh roots has exponent 88.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitAction
open NumberField IsCyclotomicExtension.Rat VariableR203OrbitUnits VariableR203Kernel
open VariableSplitComplement VariableSplitLiftWeights
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

abbrev Δ := Multiplicative (ZMod 2) × (ZMod 29)ˣ
abbrev z := generator ^ 29
abbrev ξ := generator ^ 7

def sign7 (d : Multiplicative (ZMod 2)) : ZMod 7 :=
  if d.toAdd = 0 then 1 else -1

theorem sign_mul : ∀ d e, sign7 (d*e) = sign7 d * sign7 e := by decide

def crt : ZMod 203 ≃+* ZMod 7 × ZMod 29 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 7 29)

def residue : Δ →* ZMod 203 where
  toFun d := crt.symm (sign7 d.1,d.2.val)
  map_one' := map_one crt.symm
  map_mul' d e := by
    rw [←map_mul]
    exact congrArg crt.symm (Prod.ext (sign_mul _ _) rfl)

def b : Δ →* Gal(E/ℚ) :=
  (galEquivZMod 203 E).symm.toMonoidHom.comp residue.toHomUnits

theorem spec (d : Δ) :
    ((residue d).val : ZMod 7) = sign7 d.1 ∧ ((residue d).val : ZMod 29) = d.2.val := by
  have h : crt (((residue d).val : ℕ) : ZMod 203) = (sign7 d.1,d.2.val) := by
    rw [ZMod.natCast_zmod_val]
    exact crt.apply_symm_apply _
  rw [map_natCast] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem b_pow (d : Δ) {x : E} (hx : x^203 = 1) : b d x = x^(residue d).val := by
  rw [galEquivZMod_apply_of_pow_eq 203 E (b d) hx]
  change x^((galEquivZMod 203 E) ((galEquivZMod 203 E).symm (residue.toHomUnits d))).val.val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem b_z (d : Δ) : b d z = if d.1.toAdd = 0 then z else z⁻¹ := by
  rw [b_pow d (by change z^(7*29) = 1; rw [pow_mul,hz.pow_eq_one,one_pow] : z^203=1)]
  split_ifs with h
  · have e : (residue d).val ≡ 1 [MOD 7] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,(spec d).1,sign7,ite_eq_left h]
    rw [pow_eq_pow_of_modEq e hz.pow_eq_one,pow_one]
  · apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ]
    have e : 7 ∣ (residue d).val+1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,(spec d).1,sign7,ite_eq_right h,
        neg_add_cancel]
    obtain ⟨m,hm⟩ := e
    rw [hm,pow_mul,hz.pow_eq_one,one_pow]

theorem b_ξ (d : Δ) : b d ξ = ξ^d.2.val.val := by
  have e : (residue d).val ≡ d.2.val.val [MOD 29] := by
    rw [←ZMod.natCast_eq_natCast_iff,(spec d).2,ZMod.natCast_zmod_val]
  rw [b_pow d (by change ξ^(29*7) = 1; rw [pow_mul,hξ.pow_eq_one,one_pow] : ξ^203=1),
    pow_eq_pow_of_modEq e hξ.pow_eq_one]

def s : Δ := (1,⟨2,15,by decide,by decide⟩)
def jIndex : Δ := (Multiplicative.ofAdd 1,1)

theorem b_s : b s = δ E := by
  apply congrArg (galEquivZMod 203 E).symm
  apply Units.ext
  apply crt.injective
  change crt (crt.symm _) = crt (176 : ZMod 203)
  rw [RingEquiv.apply_symm_apply,←Nat.cast_ofNat (n:=176),map_natCast]
  decide

theorem b_j : b jIndex = jGal := by
  apply congrArg (galEquivZMod 203 E).symm
  apply Units.ext
  apply crt.injective
  change crt (crt.symm _) = crt (146 : ZMod 203)
  rw [RingEquiv.apply_symm_apply,←Nat.cast_ofNat (n:=146),map_natCast]
  decide

theorem card : Nat.card Δ = 56 := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  change Fintype.card (ZMod 2) * Nat.totient 29 = _
  rw [ZMod.card,Nat.totient_prime (by decide : Nat.Prime 29)]

theorem cop : Nat.Coprime 29 (Nat.card Δ) := by rw [card]; decide

def four : Gal(E/ℚ) := (galEquivZMod 203 E).symm ⟨88,30,by decide,by decide⟩

theorem four_pow {x : E} (hx : x^203 = 1) : four x = x^88 := by
  rw [galEquivZMod_apply_of_pow_eq 203 E _ hx,four,MulEquiv.apply_symm_apply]
  rfl

theorem four_z : four z = z^4 := by
  rw [four_pow (by change z^(7*29) = 1; rw [pow_mul,hz.pow_eq_one,one_pow] : z^203=1)]
  exact pow_eq_pow_of_modEq (by decide) hz.pow_eq_one

theorem four_ξ : four ξ = ξ := by
  rw [four_pow (by change ξ^(29*7) = 1; rw [pow_mul,hξ.pow_eq_one,one_pow] : ξ^203=1),
    pow_eq_pow_of_modEq (show 88 ≡ 1 [MOD 29] by decide) hξ.pow_eq_one,pow_one]

#print axioms b_z
#print axioms b_ξ
#print axioms b_s
#print axioms b_j
#print axioms cop
#print axioms four_z
#print axioms four_ξ

end
end Proofs.Beal.VariableSplitUnitAction
