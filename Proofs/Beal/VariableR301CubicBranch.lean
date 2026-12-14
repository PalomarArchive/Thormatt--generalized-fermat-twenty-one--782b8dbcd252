module

public import Proofs.Beal.VariableOrbitCubicTrace
import Mathlib.Tactic

/-! # A common cubic projection of the three branch generators -/

@[expose] public section
namespace Proofs.Beal.VariableR301CubicBranch
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCubicTrace
variable {G : Type*} [CommGroup G] (R : G →* G) (tor : ∀ x : G, x^43=1)
variable {h : G} (cycle : R (R (R h))=h)

def target (h : G) := h * R h ^ 36 * R (R h) ^ 6

include tor

theorem projection (x : G) : mix R 36 x = target R x := by
  rw [apply_mix,mul_pow,←pow_mul,pow_eq_pow_of_modEq (by decide : 36*36 ≡ 6 [MOD 43])
    (tor (R (R x))),target,mul_assoc]

theorem fixed {x : G} (hx : R x=x) : mix R 36 x = 1 := by
  rw [projection R tor,target,hx,hx,←pow_succ',←pow_add,show 36+1+6=43 by decide,tor]

include cycle

theorem eigen : R (target R h) = target R h ^ 6 := by
  rw [target,map_mul,map_mul,map_pow,map_pow,cycle,mul_pow,mul_pow,←pow_mul,←pow_mul,
    pow_eq_pow_of_modEq (by decide : 36*6 ≡ 1 [MOD 43]) (tor (R h)),pow_one,show 6*6=36 by decide]
  ac_rfl

theorem shift : mix R 36 (R h) = target R h ^ 6 := by
  rw [←commute R R (fun _ => rfl) 36 h,projection R tor,eigen R tor cycle]

theorem axis : mix R 36 ((h / R h)^2) ^ 30 = target R h := by
  rw [map_pow,map_div,shift R tor cycle,projection R tor,←pow_mul,div_pow,←pow_mul,
    pow_eq_pow_of_modEq (by decide : 6*(2*30) ≡ 2*30-1 [MOD 43]) (tor _)]
  exact div_eq_iff_eq_mul.mpr (pow_succ' _ 59)

theorem infinity {c : G} (hc : R c=c) :
    mix R 36 ((h^2/R h)^2*c)^16 = target R h := by
  rw [map_mul,fixed R tor hc,mul_one,map_pow,map_div,map_pow,shift R tor cycle,
    projection R tor,←pow_mul,div_pow,←pow_mul,←pow_mul,
    pow_eq_pow_of_modEq (by decide : 6*(2*16) ≡ 2*(2*16)-1 [MOD 43]) (tor _)]
  exact div_eq_iff_eq_mul.mpr (pow_succ' _ 63)

theorem branch {y : G} (br : y=(h/R h)^2 ∨ ∃ c, R c=c ∧ y=(h^2/R h)^2*c) :
    ∃ n : ℕ, mix R 36 y ^ n = target R h := by
  rcases br with rfl|⟨c,hc,rfl⟩
  · exact ⟨30,axis R tor cycle⟩
  · exact ⟨16,infinity R tor cycle hc⟩

#print axioms eigen
#print axioms branch

end
end Proofs.Beal.VariableR301CubicBranch
