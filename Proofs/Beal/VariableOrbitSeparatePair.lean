module

public import Proofs.Beal.VariableOrbitPrincipalPair
import Mathlib.Tactic

/-! # Separating a virtual eigenclass from two nonprincipal directions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSeparatePair
open NumberField IsDedekindDomain VariableCover VariableDetection VariableLocalization
open VariableOrbitVirtualPair VariableOrbitPrincipalPair
open VariableExclusion (powerClass Admissible)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]

section Abstract
variable {G : Type*} [CommGroup G]

private theorem coefficient_zero {a : G} (qa : a^q=1) (na : a≠1)
    {b d k : ℕ} (hk : k<q) (ne : ¬ d ≡ b [MOD q]) (eq : (a^d)^k=(a^k)^b) : k=0 := by
  rw [←pow_mul,←pow_mul,mul_comm k b] at eq
  have r := pow_eq_pow_iff_modEq.mp eq
  rw [orderOf_eq_prime qa na] at r
  by_contra z
  exact ne (Nat.ModEq.cancel_right_of_coprime
    (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) hk)) r)

/-- Project the eigenvalue equation modulo the first line to eliminate
the second coefficient, then read off the first coefficient directly. -/
theorem third {a c x : G} (σ : G →* G) {d e b : ℕ}
    (qa : a^q=1) (na : a≠1) (qc : c^q=1) (nc : c≠1)
    (ha : σ a=a^d) (hc : σ c=c^e) (distinct : ¬ d ≡ e [MOD q])
    {k l : ℕ} (hk : k<q) (hl : l<q) (comb : x=a^k*c^l)
    (wt : σ x=x^b) (left : ¬d ≡ b [MOD q]) (right : ¬e ≡ b [MOD q]) : x=1 := by
  let π := QuotientGroup.mk' (Subgroup.zpowers a)
  have zero : π a=1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have ne : π c≠1 := fun h => independent σ qa qc nc ha hc distinct
    ((QuotientGroup.eq_one_iff _).mp h)
  rw [comb,map_mul,map_pow,map_pow,ha,hc,mul_pow] at wt
  have proj := congrArg π wt
  simp only [map_mul,map_pow,zero,one_pow,one_mul] at proj
  have vl := coefficient_zero (show π c ^ q = 1 by rw [←map_pow,qc,map_one]) ne hl right proj
  rw [vl,pow_zero,pow_zero,one_pow,mul_one,mul_one] at wt
  have vk := coefficient_zero qa na hk left wt
  rw [comb,vk,vl,pow_zero,pow_zero,one_mul]

end Abstract

variable {E : Type*} [Field E] [NumberField E]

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
theorem separate {j : E ≃+* E} {x : Eˣ} (good : Admissible q j x) {b : ℕ}
    (wt : powerMap q σ.toRingHom (powerClass q x)=powerClass q x ^ b)
    (left : ¬ d ≡ b [MOD q]) (right : ¬ e ≡ b [MOD q]) :
    ∃ u : (𝓞 E)ˣ, powerClass q x=powerClass q (asUnit E u) := by
  let a := Units.mk0 (A:E) (show (A:E) ≠ 0 by exact_mod_cast nA)
  let c := Units.mk0 (B:E) (show (B:E) ≠ 0 by exact_mod_cast nB)
  obtain ⟨k,l,hk,hl,u,eq⟩ := decompose_class size nA baseA badA nB baseB badB
    σ eigA eigB distinct (a:=a) (b:=c) rfl rfl good
  have comb : residue q x = residue q a ^ k * residue q c ^ l := by
    rw [←map_pow,←map_pow,←map_mul,eq_residue]
    exact ⟨u,by rw [map_mul,map_pow,map_pow]; exact eq⟩
  have act : action q σ (residue q x)=residue q x ^ b := by
    change QuotientGroup.mk' (image q E) (powerMap q σ.toRingHom (powerClass q x)) = _
    rw [wt,map_pow]
    rfl
  exact zero_residue.mp (third (G:=Space q E) (action q σ)
    (killed a) (nonzero nA baseA badA (a:=a) rfl)
    (killed c) (nonzero nB baseB badB (a:=c) rfl)
    (eigen σ (A:=A) rfl eigA) (eigen σ (A:=B) rfl eigB) distinct hk hl comb act left right)

include size nA baseA badA nB baseB badB in
theorem separate_exact {d e : ℕ}
    (exactA : ∃ t : E, σ (A:E)=(A:E)^d*t^q)
    (exactB : ∃ t : E, σ (B:E)=(B:E)^e*t^q)
    (diff : ¬ d ≡ e [MOD q]) {j : E ≃+* E} {x : Eˣ} (good : Admissible q j x) {b : ℕ}
    (wt : powerMap q σ.toRingHom (powerClass q x)=powerClass q x ^ b)
    (left : ¬ d ≡ b [MOD q]) (right : ¬ e ≡ b [MOD q]) :
    ∃ u : (𝓞 E)ˣ, powerClass q x=powerClass q (asUnit E u) := by
  obtain ⟨t,ht⟩ := exactA
  obtain ⟨s,hs⟩ := exactB
  exact separate size nA baseA badA nB baseB badB σ
    ⟨1,t,by simpa using ht⟩ ⟨1,s,by simpa using hs⟩ diff good wt left right

#print axioms third
#print axioms separate
#print axioms separate_exact

end
end Proofs.Beal.VariableOrbitSeparatePair
