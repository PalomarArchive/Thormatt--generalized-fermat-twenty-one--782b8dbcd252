module

public import Proofs.Beal.VariableOrbitInvisible
public import Proofs.Beal.VariableR203Principal
import Mathlib.Tactic

/-! # Integral power reductions modulo global units, stable under Galois action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLocalFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableDetection VariableCover VariableLocalization
open VariableExclusion (powerClass)
variable {K : Type} [Field K] [NumberField K] {q : ℕ}

def Residue (q : ℕ) (w : 𝓞 K) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : 𝓞 K →+* R), (q:R)=0 →
    IsUnit (φ w) ∧ ∃ t : R, φ w = t^q

omit [NumberField K] in
theorem Residue.mul {v w : 𝓞 K} (hv : Residue q v) (hw : Residue q w) :
    Residue q (v*w) := by
  intro R _ φ h
  obtain ⟨hv,a,ha⟩ := hv φ h
  obtain ⟨hw,b,hb⟩ := hw φ h
  rw [map_mul]
  exact ⟨hv.mul hw,a*b,by rw [ha,hb,mul_pow]⟩

omit [NumberField K] in
theorem Residue.congruence {w t : 𝓞 K} (div : (q:𝓞 K) ∣ w-t^q)
    (inv : ∀ {R : Type} [CommRing R] (φ : 𝓞 K →+* R), (q:R)=0 → IsUnit (φ w)) :
    Residue q w := by
  intro R _ φ h
  refine ⟨inv φ h,φ t,?_⟩
  obtain ⟨a,ha⟩ := div
  have e := congrArg φ ha
  rwa [map_sub,map_pow,map_mul,map_natCast,h,zero_mul,sub_eq_zero] at e

def Hidden (q : ℕ) (x : PowerClasses q K) : Prop :=
  ∃ (w : 𝓞 K) (a : Kˣ) (u : (𝓞 K)ˣ), (a:K) = (w:K) ∧ Residue q w ∧
    x = powerClass q (a * asUnit K u)

theorem unit (q : ℕ) (u : (𝓞 K)ˣ) : Hidden q (powerClass q (asUnit K u)) := by
  refine ⟨1,1,u,by simp,?_,by rw [one_mul]⟩
  intro R _ φ _
  exact ⟨by simp,1,by simp⟩

theorem Hidden.mul {x y : PowerClasses q K} (hx : Hidden q x) (hy : Hidden q y) :
    Hidden q (x*y) := by
  obtain ⟨v,a,u,ha,hv,rfl⟩ := hx
  obtain ⟨w,b,t,hb,hw,rfl⟩ := hy
  refine ⟨v*w,a*b,u*t,?_,hv.mul hw,?_⟩
  · rw [Units.val_mul,ha,hb]
    rfl
  · rw [←map_mul,_root_.map_mul (asUnit K),mul_mul_mul_comm]

theorem Hidden.pow {x : PowerClasses q K} (hx : Hidden q x) (k : ℕ) : Hidden q (x^k) := by
  induction k with
  | zero => simpa using unit q (1:(𝓞 K)ˣ)
  | succ k ih => rw [pow_succ]; exact ih.mul hx

theorem Hidden.map {x : PowerClasses q K} (hx : Hidden q x) (σ : K ≃+* K) :
    Hidden q (powerMap q σ.toRingHom x) := by
  obtain ⟨w,a,u,ha,hw,rfl⟩ := hx
  let s := RingOfIntegers.mapRingEquiv σ
  refine ⟨s w,Units.map σ.toMonoidHom a,Units.map s.toMonoidHom u,
    congrArg σ ha,?_,?_⟩
  · intro R _ φ h
    exact hw (φ.comp s.toRingHom) h
  · change powerClass q (Units.map σ.toMonoidHom (a * asUnit K u)) = _
    rw [_root_.map_mul (Units.map σ.toMonoidHom)]
    rfl

variable [hq : Fact q.Prime]

def subgroup (q : ℕ) [h : Fact q.Prime] (K : Type) [Field K] [NumberField K] :
    Subgroup (PowerClasses q K) where
  carrier := {x | Hidden q x}
  one_mem' := by simpa using unit q (1:(𝓞 K)ˣ)
  mul_mem' := fun x y => Hidden.mul x y
  inv_mem' := by
    intro x hx
    have e : x^(q-1)=x⁻¹ := by
      rw [←mul_eq_one_iff_eq_inv,←pow_succ,Nat.sub_add_cancel h.out.pos,
        VariableKernel.classes_exponent]
    rw [←e]
    exact Hidden.pow hx _

omit [NumberField K] in
/-- A single representative with invertible reduction suffices. Any
integral representative of its class then reduces to a power, including
representatives with zero divisors in the reduction ring. -/
theorem Residue.transfer {w c : 𝓞 K} (hw : Residue q w)
    {z : K} (eq : (c:K) = (w:K)*z^q) : ∃ t : 𝓞 K, (q:𝓞 K) ∣ c-t^q := by
  have e : ((w:K)*z)^q = ((w^(q-1)*c:𝓞 K):K) := by
    change ((w:K)*z)^q = algebraMap (𝓞 K) K (w^(q-1)*c)
    rw [map_mul,map_pow]
    change _ = (w:K)^(q-1)*(c:K)
    rw [eq,mul_pow,←mul_assoc,←pow_succ,Nat.sub_add_cancel hq.out.pos]
  let d : 𝓞 K := ⟨(w:K)*z,IsIntegral.of_pow hq.out.pos
    (e.symm ▸ (w^(q-1)*c:𝓞 K).isIntegral_coe)⟩
  have hd : d^q = w^(q-1)*c := RingOfIntegers.ext (by
    change algebraMap (𝓞 K) K (d^q) = _
    rw [map_pow]; exact e)
  let I : Ideal (𝓞 K) := Ideal.span {(q:𝓞 K)}
  let φ := Ideal.Quotient.mk I
  have hz : (q:𝓞 K ⧸ I) = 0 := by
    rw [←map_natCast φ,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨hu,a,ha⟩ := hw φ hz
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (φ d*a*b)
  have he : φ c = (φ t)^q := by
    rw [show φ t = φ d*a*b from ht,mul_pow,mul_pow,←ha,←map_pow,hd,map_mul,map_pow,
      mul_right_comm _ (φ c),←pow_succ,Nat.sub_add_cancel hq.out.pos,
      mul_right_comm _ (φ c),←mul_pow,hb,one_pow,one_mul]
  refine ⟨t,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem (I:=I) |>.mp ?_)⟩
  change φ (c-t^q) = 0
  rw [map_sub,map_pow,he,sub_self]

theorem obstruction {r : 𝓞 K} {b : Kˣ} (hb : (b:K) = (r:K))
    (bad : ∀ (u : (𝓞 K)ˣ) (t : 𝓞 K), ¬(q:𝓞 K) ∣ r - (u:𝓞 K)*t^q) :
    ¬ Hidden q (powerClass q b) := by
  rintro ⟨w,a,u,ha,hw,h⟩
  obtain ⟨z,hz⟩ := VariableR203Principal.eq_class.mp h
  let c := (↑(u⁻¹):(𝓞 K))*r
  have eq : (c:K) = (w:K)*z^q := by
    change (↑(asUnit K u⁻¹):K) * (r:K) = _
    rw [←hb,hz,Units.val_mul,ha]
    change (↑(asUnit K u⁻¹):K) * ((w:K)*↑(asUnit K u)*z^q) = _
    rw [_root_.map_inv (asUnit K),←mul_assoc,←mul_assoc,mul_right_comm _ (w:K) (↑(asUnit K u):K),
      ←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  obtain ⟨t,ht⟩ := hw.transfer eq
  apply bad u t
  have h := dvd_mul_of_dvd_right ht (u:𝓞 K)
  rwa [mul_sub,show (u:𝓞 K)*c=r by unfold c; rw [←mul_assoc,Units.mul_inv,one_mul]] at h

#print axioms obstruction
#print axioms subgroup
#print axioms Hidden.map

end
end Proofs.Beal.VariableOrbitLocalFamily
