module

public import Proofs.Beal.VariableSplitDefectBlocked
public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # A second local division puts the first signed value on the branch line

After extending scalars, compare the global preimage with a local
preimage that is itself divisible. Their quotient is fixed by rotation,
and the signed character is trivial on the divisible part.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectLocal
open VariableCover VariableLocalization VariableSplitTorsion VariableSplitStable
  VariableSplitThirdChain VariableSplitDefectBlocked
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 465000
set_option maxRecDepth 7100
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

section Abstract
variable {K : Type*} [Field K] [CharZero K] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {b d : K} [IsDedekindDomain (Cover q d)] (hb : b^2=d) (ne : b ≠ 0)
  (r : K) (hr : IsPrimitiveRoot r q)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "ρ" => rotateClass (d:=d) r (IsPrimitiveRoot.pow_eq_one hr)

theorem compare (w : Kˣ) (hw : (w:K)=((2*b)⁻¹)^2) (Q Y : ClassGroup (Cover q d))
    (e : D ρ Q = D ρ (D ρ Y)) :
    ∃ m : ℤ, χ Q = (QuotientGroup.mk' (powers q K) w)^m := by
  have stable : ρ (Q/D ρ Y) = Q/D ρ Y := by
    apply Eq.symm
    apply div_eq_one.mp
    change D ρ (Q/D ρ Y)=1
    rw [_root_.map_div,e,div_self']
  obtain ⟨m,hm⟩ := fixed_power r hr hb ne _ stable
  have c := congrArg χ hm
  have hY : χ (D ρ Y)=1 := by
    rw [D_apply,_root_.map_div,invariant r hr hb ne,div_self']
  rw [_root_.map_div,hY,div_one,map_zpow,VariableSplitBranchDefect.value hb ne w hw] at c
  exact ⟨m,c⟩

end Abstract

variable {L K : Type*} [Field L] [Field K] {d b : L} {e : K}
  [IsDedekindDomain (Cover 29 d)] [IsDedekindDomain (Cover 29 e)]

def DoubleAt (f : L →+* K) (fe : f d=e) (r : L) (hr : IsPrimitiveRoot r 29)
    (P : ClassGroup (Cover 29 d)) : Prop :=
  ∃ Y : ClassGroup (Cover 29 e),
    let ρ := rotateClass (d:=e) (f r) (hr.map_of_injective f.injective).pow_eq_one
    classMap 29 f fe P = D ρ (D ρ Y)

variable [CharZero L] [CharZero K]

theorem line (f : L →+* K) (fe : f d=e) (hb : b^2=d) (ne : b ≠ 0)
    (r : L) (hr : IsPrimitiveRoot r 29) (v : Lˣ) (hv : (v:L)=((2*b)⁻¹)^2)
    (Q P : ClassGroup (Cover 29 d)) (pre : Q/rotateClass r hr.pow_eq_one Q=P)
    (twice : DoubleAt f fe r hr P) :
    OnLine f (VariableSplitSigned.signedCharacter 29 hb ne Q) (powerClass 29 v) := by
  obtain ⟨Y,hY⟩ := twice
  dsimp only at hY
  rw [←pre,_root_.map_div,rotate_commutes 29 f fe r hr.pow_eq_one (f r)
    (hr.map_of_injective f.injective).pow_eq_one rfl] at hY
  have h : (f b)^2=e := by rw [←map_pow,hb,fe]
  have nz : f b≠0 := (map_ne_zero f).mpr ne
  have val : (Units.map f.toMonoidHom v:K)=((2*f b)⁻¹)^2 := by
    change f (v:L)=_
    rw [hv,map_pow,map_inv₀,map_mul,map_ofNat]
  have eq := compare h nz (f r) (hr.map_of_injective f.injective) _ val (classMap 29 f fe Q) Y hY
  rw [VariableSplitCoverAction.signed_character_map 29 f fe ne nz rfl hb h Q] at eq
  exact eq

#print axioms compare
#print axioms line
end
end Proofs.Beal.VariableSplitDefectLocal
