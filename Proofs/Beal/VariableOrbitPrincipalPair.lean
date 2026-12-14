module

public import Proofs.Beal.VariableOrbitVirtualPair
import Mathlib.Tactic

/-! # Decomposing virtual classes modulo units in two eigendirections -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPrincipalPair
open NumberField IsDedekindDomain FractionalIdeal
open VariableCover VariableDetection VariableOrbitVirtualPair
open VariableExclusion (powerClass Admissible)
open VariableQuotient (FI principal_count ideal_root)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime] {E : Type*} [Field E] [NumberField E]

instance spaceCommGroup (q : ℕ) (E : Type*) [Field E] [NumberField E] : CommGroup (Space q E) where
  __ := (inferInstance : Group (Space q E))
  mul_comm x y := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (image q E) x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (image q E) y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (powers q E) u
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (powers q E) v
    change residue q a * residue q b = residue q b * residue q a
    rw [←map_mul,mul_comm,map_mul]

omit hq in
private theorem trivial_power {a : Eˣ} {K : (FI E)ˣ}
    (hK : (K:FI E)^q=spanSingleton (𝓞 E)⁰ (a:E)) :
    (ClassGroup.mk E K)^q=1 := by
  rw [←map_pow,ClassGroup.mk_eq_one_iff]
  exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨a,hK⟩

/-- Equal ideal classes yield the same power class modulo units. -/
private theorem descend {x y : Eˣ} {K M : (FI E)ˣ}
    (hx : (K:FI E)^q=spanSingleton (𝓞 E)⁰ (x:E))
    (hy : (M:FI E)^q=spanSingleton (𝓞 E)⁰ (y:E))
    (eq : ClassGroup.mk E K=ClassGroup.mk E M) : residue q x = residue q y := by
  have trivial : ClassGroup.mk E (K/M)=1 := by rw [map_div,eq,div_self']
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at trivial
  obtain ⟨z,hz⟩ := trivial
  have id : (K:FI E)=(M:FI E)*spanSingleton (𝓞 E)⁰ z := by
    rw [←hz]
    change (K:FI E)=((M*(K/M):(FI E)ˣ):FI E)
    rw [mul_div_cancel]
  rw [id,mul_pow,hy,←map_pow,←map_mul] at hx
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp hx
  apply eq_residue.mpr
  refine ⟨u,?_⟩
  rw [←map_mul,VariableR203Principal.eq_class]
  exact ⟨z,by rw [Units.val_mul,mul_assoc]; exact hu.symm⟩

private theorem root {j : E ≃+* E} {x : Eˣ} (good : Admissible q j x) :
    ∃ K : (FI E)ˣ, (K:FI E)^q=spanSingleton (𝓞 E)⁰ (x:E) := by
  have nx := spanSingleton_ne_zero_iff (S:=(𝓞 E)⁰) |>.mpr x.ne_zero
  obtain ⟨K,hK,_⟩ := ideal_root hq.out.ne_zero nx (fun P => by
    rw [principal_count P x.ne_zero]
    exact dvd_neg.mpr (good.2 P))
  have ne : K ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.out.ne_zero] at hK
    exact nx hK.symm
  exact ⟨Units.mk0 K ne,hK⟩

theorem represent (size : ¬ q^3 ∣ classNumber E) {a b x : Eˣ} {K M L : (FI E)ˣ}
    (ha : (K:FI E)^q=spanSingleton (𝓞 E)⁰ (a:E))
    (hb : (M:FI E)^q=spanSingleton (𝓞 E)⁰ (b:E))
    (hx : (L:FI E)^q=spanSingleton (𝓞 E)⁰ (x:E))
    (bad : ClassGroup.mk E K≠1)
    (ind : residue q b ∉ Subgroup.zpowers (residue q a)) :
    ∃ k l : ℕ, k<q ∧ l<q ∧ residue q x=residue q a ^ k * residue q b ^ l := by
  have small : ¬q^3 ∣ Nat.card (ClassGroup (𝓞 E)) := by
    rw [Nat.card_eq_fintype_card]
    exact size
  have indep : ClassGroup.mk E M ∉ Subgroup.zpowers (ClassGroup.mk E K) := by
    intro mem
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      ((isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr mem)
    apply ind
    have e : ((K^k:(FI E)ˣ):FI E)^q=spanSingleton (𝓞 E)⁰ (↑(a^k):E) := by
      rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,pow_right_comm,ha,map_pow]
    rw [descend hb e (by rw [map_pow,hk]),map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨k,l,hk,hl,eq⟩ :=
    on_plane small (trivial_power ha) bad (trivial_power hb) indep (trivial_power hx)
  refine ⟨k,l,hk,hl,?_⟩
  rw [←map_pow,←map_pow,←map_mul]
  apply descend hx (M:=K^k*M^l)
  · simp only [Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,map_mul,map_pow]
    rw [pow_right_comm (K:FI E),pow_right_comm (M:FI E),ha,hb]
  · rw [map_mul,map_pow,map_pow,eq]

variable (size : ¬ q^3 ∣ classNumber E)
  {A : 𝓞 E} (nA : A≠0) {I : Ideal (𝓞 E)}
  (baseA : Ideal.span {A}=I^q) (badA : ¬I.IsPrincipal)
  {B : 𝓞 E} (nB : B≠0) {J : Ideal (𝓞 E)}
  (baseB : Ideal.span {B}=J^q) (badB : ¬J.IsPrincipal)
  (σ : E ≃+* E) {d e : ℕ}
  (eigA : ∃ (u : (𝓞 E)ˣ) (t:E), σ (A:E)=(u:E)*((A:E)^d*t^q))
  (eigB : ∃ (u : (𝓞 E)ˣ) (t:E), σ (B:E)=(u:E)*((B:E)^e*t^q))
  (distinct : ¬ d ≡ e [MOD q])

include size nA baseA badA nB baseB badB eigA eigB distinct in
theorem decompose_class {a b : Eˣ} (ha : (a:E)=(A:E)) (hb : (b:E)=(B:E))
    {j : E ≃+* E} {x : Eˣ} (good : Admissible q j x) :
    ∃ k l : ℕ, k<q ∧ l<q ∧ ∃ u : (𝓞 E)ˣ,
      powerClass q x = powerClass q (asUnit E u) * (powerClass q a ^ k * powerClass q b ^ l) := by
  obtain ⟨K,hK,bad⟩ := VariableR203Virtual.fractional nA baseA badA
  obtain ⟨M,hM,_⟩ := VariableR203Virtual.fractional nB baseB badB
  obtain ⟨L,hL⟩ := root good
  have ind := independent (q:=q) (G:=Space q E) (a:=residue q a) (b:=residue q b)
    (action q σ) (killed a) (killed b) (nonzero nB baseB badB hb)
    (eigen σ ha eigA) (eigen σ hb eigB) distinct
  rw [←ha] at hK
  rw [←hb] at hM
  obtain ⟨k,l,hk,hl,eq⟩ := represent size hK hM hL bad ind
  rw [←map_pow,←map_pow,←map_mul] at eq
  refine ⟨k,l,hk,hl,?_⟩
  rw [←map_pow,←map_pow,←map_mul (powerClass q) (a^k)]
  exact eq_residue.mp eq

#print axioms represent
#print axioms decompose_class

end
end Proofs.Beal.VariableOrbitPrincipalPair
