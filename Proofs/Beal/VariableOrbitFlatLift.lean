module

public import Proofs.Beal.VariableOrbitLocalMap
import Mathlib.Tactic

/-! # From flatness to divisibility by the residue characteristic

For N = pq, put Z = g^q and w = g^p. Assume q splits completely
at the p-th roots. A flat unit equal to one modulo w−1 is already one
modulo (w−1)^(q−1). The proof interpolates the p−1 reductions by
unnormalized projectors in the quotient of the full integer ring.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFlatLift
open VariableOrbitUnits VariableOrbitLocalMap Polynomial NumberField
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

variable {N p q : ℕ} [NeZero N] [Fact q.Prime]
  {R : Type*} [CommRing R]

theorem poly (u : O N) : ∃ P : ℤ[X], u=aeval (gen N) P := by
  obtain ⟨P,hP⟩ := (generator_primitive N).integralPowerBasis.exists_eq_aeval' u
  rw [IsPrimitiveRoot.integralPowerBasis_gen] at hP
  exact ⟨P,hP⟩

theorem by_generator (φ ψ : O N →+* R) (v : R)
    (h : φ (gen N)*v=ψ (gen N)*v) (u : O N) : φ u*v=ψ u*v := by
  obtain ⟨P,rfl⟩ := poly u
  have eq (f : O N →+* R) : f (aeval (gen N) P)=aeval (f (gen N)) P :=
    (aeval_algHom_apply f.toIntAlgHom (gen N) P).symm
  rw [eq,eq]
  have d : (φ (gen N)-ψ (gen N)) ∣ aeval (φ (gen N)) P - aeval (ψ (gen N)) P := by
    rw [←eval_map_algebraMap,←eval_map_algebraMap]
    exact sub_dvd_eval_sub _ _ _
  obtain ⟨w,hw⟩ := d
  apply sub_eq_zero.mp
  rw [←sub_mul,hw,mul_right_comm,sub_mul,h,sub_self,zero_mul]

omit [Fact q.Prime] in
private theorem nil {a : R} (h : (a-1)^(q-1)=0) (k : ℕ) : (a^k-1)^(q-1)=0 :=
  zero_dvd_iff.mp (h ▸ pow_dvd_pow_of_dvd (sub_one_dvd_pow_sub_one a k) (q-1))

private theorem collapse (hN : N=p*q) (hpq : ¬q ∣ p) {α : ZMod q}
    (hα : IsPrimitiveRoot α p) {u : O N} (flat : Flat q u)
    (near : gen N ^ p - 1 ∣ u-1) :
    reduce hN hpq hα 1 u = 1 := by
  have one : (1:ZMod N).val=1 := by
    have h : 0<p := Nat.pos_of_ne_zero (fun e => hpq (by rw [e];exact dvd_zero _))
    have hq := (Fact.out : q.Prime).one_lt
    have hn : 1<N := by rw [hN]; exact hq.trans_le (Nat.le_mul_of_pos_left q h)
    simpa using ZMod.val_natCast_of_lt hn
  let f := reduce hN hpq hα 1
  have hz : (f (gen N)^p-1)^(q-1)=0 := by
    dsimp only [f]
    rw [reduce_gen,Units.val_one,one,pow_one,x,mul_pow,←map_pow,hα.pow_eq_one,map_one,one_mul]
    exact nil (T_nil q) p
  have hd := map_dvd f near
  rw [map_sub,map_pow,map_one,map_sub,map_one] at hd
  have h : (f u-1)^(q-1)=0 := zero_dvd_iff.mp (hz ▸ pow_dvd_pow_of_dvd hd (q-1))
  obtain ⟨c,hc⟩ := flat f.toRingHom
  have he : f u = AdjoinRoot.of (cyclotomic q (ZMod q)) c := hc
  have inj : Function.Injective (AdjoinRoot.of (cyclotomic q (ZMod q))) := by
    apply AdjoinRoot.of.injective_of_degree_ne_zero
    rw [degree_eq_natDegree (cyclotomic_ne_zero q _),natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (Fact.out : q.Prime).pos).ne'
  have hc' : (c-1)^(q-1)=0 := by
    apply inj
    rw [map_pow,map_sub,map_one,map_zero,←he]
    exact h
  exact he.trans (by rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc'),map_one])

variable {I : Type*} [Fintype I]

private def proj (p : ℕ) (f : ZMod q →+* R) (a : ZMod q) (z : R) :=
  ∑ k : Fin p, (z * (f a)^(p-1))^k.val

private theorem sum_proj {z : R} (f : ZMod q →+* R) (α : I → ZMod q)
    (hz : ∑ k : Fin p, z^k.val = 0)
    (hs : ∀ k : Fin p, ∑ i, (α i^(p-1))^k.val = (if k.val=0 then (p:ZMod q) else 0) - 1) :
    ∑ i, proj p f (α i) z = (p:R) := by
  have e (k : Fin p) : ∑ i, (z * f (α i)^(p-1))^k.val =
      z^k.val * (if k.val=0 then (p:R) else 0) - z^k.val := by
    simp only [mul_pow,←Finset.mul_sum,←map_pow,←map_sum,hs,map_sub,apply_ite f,
      map_zero,map_natCast,map_one,mul_sub,mul_one]
  rw [show (∑ i, proj p f (α i) z) = ∑ k : Fin p, ∑ i, (z*f (α i)^(p-1))^k.val from
    Finset.sum_comm]
  simp_rw [e]
  rw [Finset.sum_sub_distrib,hz,sub_zero]
  by_cases h : p=0
  · subst p; simp
  let _ : NeZero p := ⟨h⟩
  simp [mul_ite]

private theorem proj_action (f : ZMod q →+* R) {α : ZMod q} (hα : IsPrimitiveRoot α p)
    {z : R} (hz : z^p=1) (hp : 0<p) :
    z * proj p f α z = f α * proj p f α z := by
  let t := f α
  have ht : t^p=1 := by rw [show t=f α from rfl,←map_pow,hα.pow_eq_one,map_one]
  let u := z*t^(p-1)
  have hu : u^p=1 := by unfold u; rw [mul_pow,hz,pow_right_comm t,ht,one_pow,one_mul]
  have h : (u-1)*proj p f α z = 0 := by
    change (u-1)*(∑ k : Fin p, u^k.val)=0
    rw [Fin.sum_univ_eq_sum_range,mul_geom_sum,hu,sub_self]
  have e : z=t*u := by unfold u; rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel hp,ht,mul_one]
  change z*_ = t*_
  calc
    _ = (t*u)*proj p f α z := congrArg (· * proj p f α z) e
    _ = _ := by linear_combination t*h

theorem interpolate (hN : N=p*q) (hpq : ¬q ∣ p) (hp : 1<p)
    (b : ℕ) (hb : q+p*b ≡ 1 [MOD N])
    (α : I → ZMod q) (ha : ∀ i, IsPrimitiveRoot (α i) p)
    (hs : ∀ k : Fin p, ∑ i, (α i^(p-1))^k.val = (if k.val=0 then (p:ZMod q) else 0) - 1)
    (φ : O N →+* R) (f : ZMod q →+* R)
    (hn : (φ (gen N ^ p)-1)^(q-1)=0)
    {u : O N} (flat : Flat q u) (near : gen N ^ p - 1 ∣ u-1) :
    φ u=1 := by
  let z := φ (gen N ^ q)
  let w := φ (gen N ^ p)
  have zprim : IsPrimitiveRoot (gen N^q) p := (primitive N).pow (NeZero.pos _) (by rw [hN,mul_comm])
  have hz : z^p=1 := by unfold z; rw [←map_pow,zprim.pow_eq_one,map_one]
  have hsum : ∑ k : Fin p, z^k.val=0 := by
    simp only [z,←map_pow,←map_sum,Fin.sum_univ_eq_sum_range,
      zprim.geom_sum_eq_zero hp,map_zero]
  have hφ : φ (gen N)=z*w^b := by
    unfold z w
    rw [←map_pow,←map_mul,←pow_mul,←pow_add,pow_eq_pow_of_modEq hb (primitive N).pow_eq_one,pow_one]
  have root : eval₂ f (w^b) (cyclotomic q (ZMod q))=0 := by
    rw [VariableOrbitLocalMap.cyclo,eval₂_pow,eval₂_sub,eval₂_X,eval₂_one]
    exact nil hn b
  let L : B q →+* R := AdjoinRoot.lift f (w^b) root
  have lt : L (T q) = w^b := AdjoinRoot.lift_root ..
  have la (a : ZMod q) : L (algebraMap (ZMod q) (B q) a) = f a := AdjoinRoot.lift_of ..
  have unit : IsUnit (p:R) := by
    have e : IsUnit (p:ZMod q) := isUnit_iff_ne_zero.mpr
      (fun h => hpq ((ZMod.natCast_eq_zero_iff p q).mp h))
    simpa only [map_natCast] using e.map f
  apply unit.mul_left_inj.mp
  rw [←sum_proj f α hsum hs,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let ψ := L.comp (reduce hN hpq (ha i) 1).toRingHom
  have he : ψ u=1 := by
    change L (reduce hN hpq (ha i) 1 u)=1
    rw [collapse _ _ _ flat near,map_one]
  rw [←he]
  apply by_generator
  change φ (gen N)*_ = L (reduce hN hpq (ha i) 1 (gen N))*_
  have one : (1:ZMod N).val=1 := by
    have hn' : 1<N := by rw [hN];exact hp.trans_le (Nat.le_mul_of_pos_right p (Fact.out : q.Prime).pos)
    simpa using ZMod.val_natCast_of_lt hn'
  rw [hφ,reduce_gen,Units.val_one,one,pow_one,x,map_mul,la,lt,mul_right_comm z,
    proj_action f (ha i) hz (by omega),mul_right_comm (f (α i))]

theorem first (hN : N=p*q) (hpq : ¬q ∣ p) (hp : 1<p)
    (b : ℕ) (hb : q+p*b ≡ 1 [MOD N])
    (α : I → ZMod q) (ha : ∀ i, IsPrimitiveRoot (α i) p)
    (hs : ∀ k : Fin p, ∑ i, (α i^(p-1))^k.val = (if k.val=0 then (p:ZMod q) else 0) - 1)
    (ram : (gen N ^ p - 1)^(q-1) ∣ (q:O N))
    {u : O N} (flat : Flat q u) (near : gen N ^ p - 1 ∣ u-1) :
    (gen N ^ p - 1)^(q-1) ∣ u-1 := by
  let J := Ideal.span ({(gen N^p-1)^(q-1)} : Set (O N))
  let φ := Ideal.Quotient.mk J
  have test (a : O N) : φ a = 0 ↔ (gen N^p-1)^(q-1) ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hq : ((q:ℕ):O N ⧸ J) = 0 := by rw [←map_natCast φ]; exact (test _).mpr ram
  have hn : (φ (gen N ^ p)-1)^(q-1)=0 := by
    rw [←map_one φ,←map_sub,←map_pow,test]
  rw [←test,map_sub,map_one,sub_eq_zero]
  exact interpolate hN hpq hp b hb α ha hs φ (ZMod.castHom (ringChar.dvd hq) _) hn flat near

#print axioms interpolate
#print axioms first
end
end Proofs.Beal.VariableOrbitFlatLift
