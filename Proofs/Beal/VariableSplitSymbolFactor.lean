module

public import Proofs.Beal.VariableSplitSymbolDiskSupport
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! # Supported Kummer representatives in two variables

Clear the denominator by multiplying by a q-th power. Remove a basic
linear factor or a q-th power of a prime at each step. All good disks
continue to see a q-th power, so this reduces the numerator to a unit.
Only factors fixed by coefficient automorphisms remain beside that
constant and a q-th power.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFactor
open VariableSplitSymbolDisk VariableSplitSymbolDiskOrder VariableSplitSymbolParameters
open VariableSplitSymbolDiskSupport VariableSplitSymbolSwap
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

universe v
variable {k : Type v} [Field k] {q : ℕ} {a b p : MvPolynomial I k}
  {H : K k} (i : K k ≃+* K k) (ix : i (coord k 0) = coord k 0)
  (iy : i (coord k 1) = coord k 1)

private theorem basic_value {L : Type*} [Field L] (ι : k →+* L) (u : I → L)
    (good : Good u) (h : Basic b) : eval₂Hom ι u b ≠ 0 := by
  rcases good with ⟨x,y,a,b',t⟩
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [x,y,a,b',t]

private theorem basic_power [NeZero q] (h : Basic b) : Power q (incl k b) := by
  intro L _ _ _ ι u good
  have n := basic_value ι u good h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (eval₂Hom ι u b) (NeZero.pos q)
  have nx : x ≠ 0 := fun e => n (by rw [←hx,e,zero_pow (NeZero.ne q)])
  obtain ⟨w,hw,_⟩ := lift nx ((point ι u b).trans hx.symm)
  exact ⟨inc L w,by rw [←map_pow,hw]; exact emb_poly ι u b⟩

private theorem basic_degree (h : Basic b) : b.totalDegree ≤ 1 := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact (totalDegree_X _).le
  · exact (totalDegree_X _).le
  all_goals exact (totalDegree_sub _ _).trans (by simp)

private theorem unit_of_degree (na : a ≠ 0) (h : a.totalDegree = 0) :
    IsUnit a := by
  have e := totalDegree_eq_zero_iff_eq_C.mp h
  have n : a.coeff 0 ≠ 0 := fun z => na (e.trans (by rw [z,map_zero]))
  exact isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr n,e⟩

private theorem basic_dvd [CharZero k] (hp : Irreducible p) (hd : p ∣ b)
    (h : Basic b) : b ∣ p := by
  have nb : b ≠ 0 := by
    let u : I → k := fun j => if j = 0 then 2 else 3
    have good : Good u := by norm_num [Good,u]
    exact fun e => basic_value (RingHom.id k) u good h (by rw [e,map_zero])
  have deg := basic_degree h
  obtain ⟨c,rfl⟩ := hd
  have nc := right_ne_zero_of_mul nb
  rw [totalDegree_mul_of_isDomain hp.ne_zero nc] at deg
  have np : p.totalDegree ≠ 0 := fun z => hp.not_isUnit (unit_of_degree hp.ne_zero z)
  have hc := unit_of_degree nc (by omega)
  exact (mul_dvd_mul_left p hc.dvd).trans (by rw [mul_one])

include ix iy in
private theorem basic_fixed (h : Basic b) : i (incl k b) = incl k b := by
  change i (incl k (X 0)) = incl k (X 0) at ix
  change i (incl k (X 1)) = incl k (X 1) at iy
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [map_sub,map_one,ix,iy]

private theorem power_div {x y : K k} (h : Power q x) (k' : Power q y) :
    Power q (x/y) := by
  intro L _ _ _ ι u good
  obtain ⟨v,hv⟩ := h L ι u good
  obtain ⟨w,hw⟩ := k' L ι u good
  exact ⟨v/w,by rw [map_div₀,hv,hw,div_pow]⟩

private theorem power_pow (x : K k) : Power q (x^q) := by
  intro L _ _ _ ι u _
  exact ⟨_,map_pow _ _ _⟩

private theorem extract [CharZero k] (na : a ≠ 0) (nu : ¬IsUnit a)
    (pw : Power q (incl k a)) :
    ∃ b, b ∣ a ∧ ¬IsUnit b ∧ (Basic b ∨ ∃ p, b = p^q) := by
  obtain ⟨p,hp,hpa⟩ := WfDvdMonoid.exists_irreducible_factor nu na
  by_cases hb : ∃ b : MvPolynomial I k, Basic b ∧ p ∣ b
  · obtain ⟨b,h,hd⟩ := hb
    exact ⟨b,(basic_dvd hp hd h).trans hpa,
      fun u => hp.not_isUnit (isUnit_of_dvd_unit hd u),Or.inl h⟩
  push Not at hb
  have hm := multiplicity_dvd hp na pw hb
  have pos := multiplicity_pos_of_dvd hpa (hp.prime.finiteMultiplicity_iff_ne_zero.mpr na)
  have hq := Nat.le_of_dvd pos hm
  have nq : q ≠ 0 := fun h => (Nat.ne_of_gt pos) (by simpa [h] using hm)
  exact ⟨p^q,(pow_dvd_pow p hq).trans (pow_multiplicity_dvd p a),
    mt (isUnit_pow_iff nq).mp hp.not_isUnit,Or.inr ⟨p,rfl⟩⟩

include ix iy in
private theorem polynomial [CharZero k] [NeZero q] (a : MvPolynomial I k) (na : a ≠ 0)
    (pw : Power q (incl k a)) :
    ∃ (h : k) (P w : K k), incl k a = ground k h * P * w^q ∧ i P = P := by
  induction a using (wellFounded_dvdNotUnit (α:=MvPolynomial I k)).induction with
  | h a ih =>
    by_cases hu : IsUnit a
    · obtain ⟨h,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
      exact ⟨h,1,1,by rw [one_pow,mul_one,mul_one]; rfl,map_one _⟩
    obtain ⟨b,⟨c,rfl⟩,nu,hb⟩ := extract na hu pw
    have n := right_ne_zero_of_mul na
    have np : incl k b ≠ 0 := (map_ne_zero_iff (incl k)
      (IsFractionRing.injective _ _)).mpr (left_ne_zero_of_mul na)
    have pb : Power q (incl k b) := by
      rcases hb with h|⟨p,rfl⟩
      · exact basic_power h
      · rw [map_pow]
        exact power_pow _
    have pc := power_div pw pb
    rw [map_mul,mul_div_cancel_left₀ _ np] at pc
    obtain ⟨h,P,w,fac,ip⟩ := ih c ⟨n,b,nu,mul_comm b c⟩ n pc
    rcases hb with h'|⟨p,rfl⟩
    · refine ⟨h,incl k b * P,w,?_,by rw [map_mul,basic_fixed i ix iy h',ip]⟩
      rw [map_mul,fac]
      ac_rfl
    · refine ⟨h,P,incl k p * w,?_,ip⟩
      rw [map_mul,fac,map_pow,mul_pow]
      ac_rfl

include ix iy in
theorem supported [CharZero k] [NeZero q] (n : H ≠ 0) (pw : Power q H) :
    ∃ (h : k) (P w : K k), H = ground k h * P * w^q ∧ i P = P := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (MvPolynomial I k) H
  have nb : incl k b ≠ 0 := (map_ne_zero_iff (incl k)
    (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
  have eq : incl k (a * b^(q-1)) = H * (incl k b)^q := by
    rw [map_mul,map_pow,←e]
    change _ = incl k a / incl k b * (incl k b)^q
    conv_rhs => rhs; rw [show q = 1+(q-1) by have := NeZero.pos q; omega,pow_add,pow_one]
    rw [←mul_assoc,div_mul_cancel₀ _ nb]
  have na : a * b^(q-1) ≠ 0 := by
    intro z
    exact mul_ne_zero n (pow_ne_zero q nb) (eq.symm.trans (by rw [z,map_zero]))
  have pa : Power q (incl k (a * b^(q-1))) := by
    rw [eq]
    intro L _ _ _ ι u good
    obtain ⟨v,hv⟩ := pw L ι u good
    exact ⟨v*emb ι u (incl k b),by rw [map_mul,map_pow,hv,mul_pow]⟩
  obtain ⟨h,P,w,fac,ip⟩ := polynomial i ix iy _ na pa
  refine ⟨h,P,w/incl k b,?_,ip⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero q nb),←eq,fac]

variable [CharZero k] [Fact q.Prime] {Ω : Type*} [Field Ω]
  [Algebra (K k) Ω] [IsAlgClosure (K k) Ω] {ζ : k}

theorem factor (d : Five q Gal(Ω/K k) (algebraMap (K k) Ω (ground k ζ)))
    (dx : d.x^q = algebraMap (K k) Ω (coord k 0))
    (dy : d.y^q = algebraMap (K k) Ω (coord k 1))
    {z : Ω} (nz : z ≠ 0) (hz : z^q = algebraMap (K k) Ω H)
    (rep : ∀ g : Gal(Ω/K k), g z = (algebraMap (K k) Ω (ground k ζ))^(d.χ g).val * z)
    (i : K k ≃+* K k) (ix : i (coord k 0) = coord k 0) (iy : i (coord k 1) = coord k 1) :
    ∃ (h : k) (P w : K k), H = ground k h * P * w^q ∧ i P = P := by
  apply supported i ix iy (fun e => pow_ne_zero q nz (hz.trans (by rw [e,map_zero])))
  intro L _ _ _ ι u good
  obtain ⟨x,y,a,b,t⟩ := good
  exact VariableSplitSymbolDiskPower.power d dx dy hz rep ι u x y a b t

#print axioms supported
#print axioms factor
end
end Proofs.Beal.VariableSplitSymbolFactor
