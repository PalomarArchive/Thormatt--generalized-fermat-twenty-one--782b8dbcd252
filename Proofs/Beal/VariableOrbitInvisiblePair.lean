module

public import Proofs.Beal.VariableOrbitResidueLines
public import Proofs.Beal.VariableOrbitPrincipalPair
import Mathlib.Tactic

/-! # Two local inequalities force every invisible virtual class to be a unit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitInvisiblePair
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitUnits VariableDetection VariableLocalization VariableCover
open VariableExclusion (Admissible powerClass)
open VariableOrbitLocalFamily VariableOrbitResidueLines VariableOrbitInvisible
variable {N q : ℕ} [NeZero N] [hq : Fact q.Prime]

def Regular (q : ℕ) {N : ℕ} [NeZero N] (r : O N) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : O N →+* R), (q:R)=0 → IsUnit (φ r)

omit hq in
theorem Regular.of_pair {a b : O N} {ℓ m : ℕ}
    (anti : a*b=(ℓ:O N)^m) (h : q∣ℓ-1) (pos : 0<ℓ) : Regular q a := by
  intro R _ φ hz
  have he : (ℓ:R)=1 := by
    obtain ⟨r,hr⟩ := h
    calc
      _ = (↑(q*r+1:ℕ):R) := by rw [←hr,Nat.sub_add_cancel pos]
      _ = _ := by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hz,zero_mul,zero_add]
  apply IsUnit.of_mul_eq_one (φ b)
  rw [←map_mul,anti,map_pow,map_natCast,he,one_pow]

private theorem act {a : (E N)ˣ} (σ : E N ≃+* E N) {d : ℕ}
    (eig : ∃ t : E N, σ (a:E N) = (a:E N)^d*t^q) :
    powerMap q σ.toRingHom (powerClass q a) = powerClass q a ^ d := by
  change powerClass q (Units.map σ.toMonoidHom a) = _
  rw [←map_pow,VariableR203Principal.eq_class,Units.val_pow_eq_pow_val]
  exact eig

theorem remove {a b x : (E N)ˣ} {A B : O N} (ha : (a:E N)=(A:E N)) (hb : (b:E N)=(B:E N))
    (ra : Regular q A) (rb : Regular q B)
    (ta : ∀ (u : U N) (t : O N), ¬(q:O N) ∣ A-(u:O N)*t^q)
    (tb : ∀ (u : U N) (t : O N), ¬(q:O N) ∣ B-(u:O N)*t^q)
    (σ : E N ≃+* E N) {d e : ℕ}
    (ea : ∃ t : E N, σ (A:E N)=(A:E N)^d*t^q)
    (eb : ∃ t : E N, σ (B:E N)=(B:E N)^e*t^q) (diff : ¬d ≡ e [MOD q])
    (inv : Invisible q (powerClass q x)) {k l : ℕ} (hk : k<q) (hl : l<q) (u : U N)
    (eq : powerClass q x = powerClass q (asUnit (E N) u) *
      (powerClass q a ^ k * powerClass q b ^ l)) :
    powerClass q x = powerClass q (asUnit (E N) u) := by
  let w := (u:O N)*(A^k*B^l)
  let y := asUnit (E N) u * (a^k*b^l)
  have hy : (y:E N) = (w:E N) := by
    rw [show y = asUnit (E N) u * (a^k*b^l) from rfl,
      Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,ha,hb]
    change _ = algebraMap (O N) (E N) ((u:O N)*(A^k*B^l))
    rw [map_mul,map_mul,map_pow,map_pow]
    rfl
  have hxy : powerClass q y = powerClass q x ^ 1 := by
    rw [pow_one,eq]
    simp only [y,map_mul,map_pow]
  obtain ⟨t,ht⟩ := inv 1 w y hy hxy
  have hw : Residue q w := by
    apply Residue.congruence ht
    intro R _ φ h
    simp only [w,map_mul,map_pow]
    exact (u.isUnit.map φ).mul (((ra φ h).pow k).mul ((rb φ h).pow l))
  have rel : Hidden q (powerClass q a ^ k * powerClass q b ^ l) := by
    refine ⟨w,y,u⁻¹,hy,hw,?_⟩
    rw [←map_pow,←map_pow,←map_mul]
    apply congrArg (powerClass q)
    unfold y
    rw [_root_.map_inv (asUnit (E N)),mul_comm (asUnit (E N) u) _,mul_assoc,mul_inv_cancel,mul_one]
  have aσ := act (a:=a) σ (d:=d) (q:=q) (by rw [ha]; exact ea)
  have bσ := act (a:=b) σ (d:=e) (q:=q) (by rw [hb]; exact eb)
  have sep := separate σ (a:=powerClass q a ^ k) (b:=powerClass q b ^ l)
    (by rw [map_pow,aσ,pow_right_comm]) (by rw [map_pow,bσ,pow_right_comm]) diff rel
  have zl := zero (obstruction ha ta) hk sep.1
  have zr := zero (obstruction hb tb) hl sep.2
  rwa [zl,zr,pow_zero,pow_zero,one_mul,mul_one] at eq

#print axioms remove
#print axioms Regular.of_pair

end
end Proofs.Beal.VariableOrbitInvisiblePair
