module

public import Proofs.Beal.VariableSplitTameSign
public import Proofs.Beal.VariableDetection
public import Proofs.Beal.VariableExceptional
public import Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # Virtuality away from the branch prime and at the exceptional primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSevenVirtual
open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableSplitTameSign (Virtual)
open VariableExclusion (powerClass)
open VariableExceptional (Scale)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} {E : Type*} [Field E] [NumberField E]

/-- The valuation divisibility condition away from primes over `p`. -/
def Away (p q : ℕ) (y : Eˣ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 E), (p:𝓞 E) ∉ v.asIdeal →
    (q:ℤ) ∣ WithZero.log (v.valuation E (y:E))

variable [NeZero q]

theorem transfer {x y : Eˣ} (eq : powerClass q x=powerClass q y)
    (v : HeightOneSpectrum (𝓞 E)) (hy : (q:ℤ) ∣ WithZero.log (v.valuation E (y:E))) :
    (q:ℤ) ∣ WithZero.log (v.valuation E (x:E)) := by
  rw [←div_eq_one,←_root_.map_div (powerClass q) x y,VariableDetection.trivial_iff] at eq
  obtain ⟨z,hz⟩ := eq
  have hd : (q:ℤ) ∣ WithZero.log (v.valuation E ((x/y:Eˣ):E)) := by
    rw [hz,map_pow,WithZero.log_pow,nsmul_eq_mul]
    exact dvd_mul_right _ _
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((v.valuation E).ne_zero_iff.mpr x.ne_zero)
    ((v.valuation E).ne_zero_iff.mpr y.ne_zero)] at hd
  simpa only [sub_add_cancel] using dvd_add hd hy

/-- The same valuation bound holds for every representative of the class. -/
theorem orders_of_virtual {z : E} {x : PowerClasses q E} (h : Virtual q z x)
    {y : Eˣ} (eq : powerClass q y=x) (v : HeightOneSpectrum (𝓞 E))
    (hv : ∃ γ, v.valuation E z=γ^q) :
    (q:ℤ) ∣ WithZero.log (v.valuation E (y:E)) := by
  obtain ⟨w,e,hw⟩ := h
  exact transfer (eq.trans e) v (hw v hv)

/-- A class pulled back from an unramified extension inherits divisibility
away from the same prime. -/
theorem descend {L : Type*} [Field L] [NumberField L] [Algebra E L]
    (unram : ∀ P : Ideal (𝓞 L), P.IsPrime → P.ramificationIdx (𝓞 E)=1)
    {y : Eˣ} {w : Lˣ} (hw : Away p q w)
    (res : powerMap q (algebraMap E L) (powerClass q y)=powerClass q w) : Away p q y := by
  intro v hv
  let : v.asIdeal.IsPrime := v.isPrime
  obtain ⟨⟨P,hP,hOver⟩⟩ := v.asIdeal.nonempty_primesOver (S:=𝓞 L)
  let u : HeightOneSpectrum (𝓞 L) := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let : u.asIdeal.LiesOver v.asIdeal := hOver
  have hu : (p:𝓞 L) ∉ u.asIdeal := by
    rw [Ideal.mem_of_liesOver u.asIdeal v.asIdeal,map_natCast] at hv
    exact hv
  have eq := v.valuation_liesOver L u (y:E)
  rw [unram u.asIdeal u.isPrime,pow_one] at eq
  rw [eq]
  exact transfer (x:=Units.map (algebraMap E L).toMonoidHom y) res u (hw u hu)

def beta (p q : ℕ) (w : E) (br : Branch) : E :=
  br.scale p q (2-(w+w⁻¹)) * ((1+w)/(1-w))

omit [NumberField E] in
theorem scale (p q : ℕ) (w : E) (br : Branch) :
    Scale p q w (br.scale p q (2-(w+w⁻¹))) := by
  cases br with
  | axis => exact .inl ⟨(q-1)/2+1,rfl⟩
  | unramified => exact .inr (.inl ⟨VariableRealUnit.scale p q,rfl⟩)
  | ramified => exact .inr (.inr ⟨q-1,rfl⟩)

omit [NumberField E] in
theorem map_beta {L : Type*} [Field L] (i : E →+* L) (p q : ℕ) (w : E) (br : Branch) :
    i (beta p q w br) = beta p q (i w) br := by
  cases br <;> simp only [beta,Branch.scale,map_mul,map_pow,map_ofNat,map_natCast,
    map_div₀,map_sub,map_add,map_one,map_inv₀]

variable [Fact p.Prime]

theorem away (odd : Odd p) {w : E} (hw : IsPrimitiveRoot w p) (br : Branch)
    {x : PowerClasses q E} (virt : Virtual q (2*beta p q w br) x)
    {y : Eˣ} (eq : powerClass q y=x) : Away p q y := by
  intro v hv
  apply orders_of_virtual virt eq
  exact VariableExceptional.good_beta odd hw (scale p q w br) rfl v
    (by simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K:=E)).mpr hv)

variable [IsCyclotomicExtension {p*q} ℚ E]

/-- Exact inversion forces order zero at the exceptional primes, so
the virtuality hypothesis suffices for the full valuation condition. -/
theorem orders {w ξ : E} (odd : Odd p) (hw : IsPrimitiveRoot w p) (hξ : IsPrimitiveRoot ξ q)
    (j : E ≃+* E) (fix : j ξ=ξ) (br : Branch) {x : PowerClasses q E}
    (virt : Virtual q (2*beta p q w br) x) {y : Eˣ} (eq : powerClass q y=x)
    (inv : j (y:E)=(y:E)⁻¹) :
    ∀ v : HeightOneSpectrum (𝓞 E), (q:ℤ) ∣ WithZero.log (v.valuation E (y:E)) :=
  VariableExceptional.orders j hξ fix odd hw (scale p q w br) rfl y inv (orders_of_virtual virt eq)

#print axioms transfer
#print axioms descend
#print axioms away
#print axioms orders

end
end Proofs.Beal.VariableOrbitSevenVirtual
