module

public import Proofs.Beal.VariableR301WittPlaces
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Tactic

/-! # A prime of conductor 301 with seventh root reducing to four -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlacePrime
open VariableOrbitLocalMap VariableR301Admissible
open IsDedekindDomain NumberField WithZero
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

abbrev F := ZMod 43

def point : B 43 →+* F :=
  AdjoinRoot.lift (RingHom.id F) 1 (by simp [cyclo])

def before : O →ₐ[ℤ] B 43 :=
  reduce (show 301 = 7*43 from rfl) (by decide) (VariableR301WittPlaces.four F) 1

def red : O →+* F := point.comp before.toRingHom

theorem red_gen : red gen = 4 := by
  change point (before gen) = _
  unfold before
  rw [reduce_gen,show ((1 : (ZMod 301)ˣ):ZMod 301).val = 1 from rfl,pow_one,
    x,map_mul,map_ofNat,map_ofNat,show point (T 43) = 1 from AdjoinRoot.lift_root ..,mul_one]

theorem red_z : red hz.toInteger = 4 := by
  have e : hz.toInteger = gen^43 := RingOfIntegers.coe_injective (by
    rw [map_pow]; rfl)
  rw [e,map_pow,red_gen]
  decide

theorem red_ξ : red hξ.toInteger = 1 := by
  have e : hξ.toInteger = gen^7 := RingOfIntegers.coe_injective (by
    rw [map_pow]; rfl)
  rw [e,map_pow,red_gen]
  decide

theorem ker_43 : (43:O) ∈ RingHom.ker red := by
  rw [RingHom.mem_ker,map_ofNat]
  decide

def place : HeightOneSpectrum O := ⟨RingHom.ker red, RingHom.ker_isPrime _, fun h =>
  (by norm_num : (43:O) ≠ 0) (Ideal.mem_bot.mp (h ▸ ker_43))⟩

theorem above : (43:O) ∈ place.asIdeal := ker_43

abbrev K := place.adicCompletion E
def ι : E →+* K := algebraMap E K
def incl : O →+* K := ι.comp (algebraMap O E)
abbrev χ : K := ι ξ
abbrev w : K := ι z
abbrev V : Valuation K ℤᵐ⁰ := Valued.v

theorem v_field (x : E) : V (ι x) = place.valuation E x :=
  place.valuedAdicCompletion_eq_valuation' x

theorem v_incl (x : O) : V (incl x) = place.intValuation x := by
  rw [incl,RingHom.comp_apply,v_field,place.valuation_of_algebraMap]

theorem v_bound (x : O) : V (incl x) ≤ 1 := (v_incl x).trans_le (place.intValuation_le_one x)

theorem v_small (x : O) : V (incl x) < 1 ↔ red x = 0 := by
  rw [v_incl,place.intValuation_lt_one_iff_mem]
  exact RingHom.mem_ker

theorem v_43 : V 43 = WithZero.exp (-42:ℤ) := by
  rw [← show incl 43 = 43 from map_ofNat _ _,v_incl]
  simpa using VariableOrbitRamification.value (show 301=7*43 from rfl) (by decide) place above

theorem incl_ξ : incl hξ.toInteger = χ := rfl

#print axioms red_z
#print axioms red_ξ
#print axioms v_43


end
end Proofs.Beal.VariableR301PlacePrime

namespace Proofs.Beal.VariableR301PlaceOrder
open VariableR301PlacePrime WithZero VariableR301Admissible
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

def depth (x : ℤᵐ⁰) : WithTop ℤ := if x=0 then ⊤ else ↑(-log x)

theorem depth_exp (a : ℤ) : depth (exp a) = ↑(-a) := by simp [depth]

theorem depth_le {x y : ℤᵐ⁰} : depth x ≤ depth y ↔ y ≤ x := by
  by_cases hx : x=0
  · subst x
    by_cases hy : y=0 <;> simp [depth,hy]
  by_cases hy : y=0
  · simp [depth,hy]
  simp only [depth,ite_eq_right hx,ite_eq_right hy,WithTop.coe_le_coe,neg_le_neg_iff,log_le_log hy hx]

def ord : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => depth (V x)) (by simp [depth]) (by simp [depth]) (by
    intro x y
    rw [min_le_iff,depth_le,depth_le,← le_max_iff]
    exact V.map_add x y) (by
    intro x y
    rw [map_mul]
    by_cases hx : V x=0
    · simp [depth,hx]
    by_cases hy : V y=0
    · simp [depth,hy]
    simp [depth,hx,hy,log_mul hx hy,add_comm])

theorem formula (x : K) : ord x = depth (V x) := rfl

theorem integral (x : K) : 0 ≤ ord x ↔ V x ≤ 1 := by
  rw [←ord.map_one,formula,formula,depth_le,map_one]

theorem small (x : K) : 1 ≤ ord x ↔ V x < 1 := by
  rw [formula]
  by_cases h : V x=0
  · simp [depth,h]
  rw [←exp_log h,depth_exp,exp_lt_one_iff,←WithTop.coe_one,WithTop.coe_le_coe]
  omega

theorem unit (x : K) : ord x = 0 ↔ V x = 1 := by
  rw [←ord.map_one,le_antisymm_iff,formula,formula,depth_le,depth_le,map_one]
  exact le_antisymm_iff.symm.trans eq_comm

theorem at_43 : ord 43 = 42 := by rw [formula,v_43,depth_exp]; norm_num

theorem small_incl (x : O) : 1 ≤ ord (incl x) ↔ red x = 0 := by rw [small,v_small]

theorem eq_ξ : V (χ-1) = exp (-1:ℤ) := by
  have h : Associated ((hξ.toInteger-1)^42) (43:O) := by
    simpa only [Nat.cast_ofNat] using
      IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 43 hξ
  have le {a b : O} (e : a ∣ b) : V (incl b) ≤ V (incl a) := by
    obtain ⟨c,rfl⟩ := e
    rw [map_mul,map_mul]
    exact mul_le_of_le_one_right zero_le (v_bound c)
  have e := le_antisymm (le h.symm.dvd) (le h.dvd)
  rw [map_pow,map_sub,map_one,show incl hξ.toInteger = χ from rfl,
    map_ofNat,map_pow,v_43] at e
  have eq : V (χ-1) = exp (-1:ℤ) := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : (42:ℕ) ≠ 0)).mp
    rw [e,←exp_nsmul]
    norm_num
  exact eq

theorem at_ξ : ord (χ - 1) = 1 := by
  rw [formula,eq_ξ,depth_exp]
  norm_num

#print axioms at_ξ
#print axioms at_43
#print axioms small

end
end Proofs.Beal.VariableR301PlaceOrder

namespace Proofs.Beal.VariableR301PlacePrime
open WithZero

theorem small_ξ : V (χ-1) = exp (-1:ℤ) := VariableR301PlaceOrder.eq_ξ

end Proofs.Beal.VariableR301PlacePrime
