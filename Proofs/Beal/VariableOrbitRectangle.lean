module

public import Proofs.Beal.VariableOrbitConductor
public import Proofs.Beal.VariableOrbitProducts
import Mathlib.Tactic

/-! # Character products on two finite index ranges -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRectangle
open Finset DirichletCharacter VariableOrbitCoordinates VariableOrbitConductor VariableOrbitParity
open VariableOrbitZeta (Character)
open VariableOrbitProducts (numerator)
open SeventeenParityValues (firstBernoulli)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {N p q m : ℕ} [NeZero N] (T : Table N p q m) {x : ℂ} (hx : IsPrimitiveRoot x m)

private theorem as_range (χ : Character N) :
    firstBernoulli χ = (∑ a ∈ range N, (a:ℂ)*χ (a:ZMod N)) / N := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    rw [firstBernoulli,←Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    change (j.val:ℂ)*χ j = (j.val:ℂ)*χ ((j.val:ℕ):ZMod (N+1))
    rw [ZMod.natCast_zmod_val]

def bernoulli (x : ℂ) (i j : ℕ) : ℂ :=
  numerator (level p q i j) (exponent T i j) x / (level p q i j:ℂ)

theorem bernoulli_value (χ : Character N) :
    primitiveBernoulli χ = bernoulli T x (parameter T hx χ).1.val (parameter T hx χ).2.val := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  change firstBernoulli χ.primitiveCharacter = _
  rw [as_range,bernoulli,numerator,←conductor_eq T hx χ]
  congr 1
  apply sum_congr rfl
  intro a _
  split
  next cop => rw [primitive_value T hx χ cop]
  next hn =>
    rw [χ.primitiveCharacter.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime ..).mp h)),mul_zero]

/-- Conductor one has factor one and is harmless in the even product. -/
def corrected (x : ℂ) (e f b c i j : ℕ) : ℂ :=
  if level p q i j=p then
    1-x^exponent T i j q + (e:ℂ)*(q-1:ℂ)*(x^exponent T i j b-1)
  else if level p q i j=q then
    1-x^exponent T i j p + (f:ℂ)*(p-1:ℂ)*(x^exponent T i j c-1)
  else 1

variable {b c : ℕ} (e f : ℕ) (hb : b.Coprime p) (hc : c.Coprime q)

include hb hc in
theorem corrected_value (χ : Character N) :
    VariableOrbitCorrection.extra p q e f b c χ =
      corrected T x e f b c (parameter T hx χ).1.val (parameter T hx χ).2.val := by
  rw [VariableOrbitCorrection.extra,corrected,←conductor_eq T hx χ]
  split
  next he =>
    rw [primitive_value T hx χ (show q.Coprime χ.conductor by rw [he]; exact (cop T).symm),
      primitive_value T hx χ (show b.Coprime χ.conductor by rw [he]; exact hb)]
  split
  next he =>
    rw [primitive_value T hx χ (show p.Coprime χ.conductor by rw [he]; exact cop T),
      primitive_value T hx χ (show c.Coprime χ.conductor by rw [he]; exact hc)]
  rfl

include hx in
theorem odd :
    (∏ χ ∈ oddChars N, ‖primitiveBernoulli χ‖) =
      ∏ i : Fin (p-1), ∏ j : Fin (q-1),
        if (i.val+j.val)%2=1 then ‖bernoulli T x i.val j.val‖ else 1 := by
  rw [oddChars,prod_filter,←Fintype.prod_prod_type']
  apply Fintype.prod_equiv (parameter T hx)
  intro χ
  simp only [odd_iff T hx,bernoulli_value T hx]

include hx hb hc in
theorem even :
    (∏ χ ∈ evenChars N, ‖VariableOrbitCorrection.extra p q e f b c χ‖) =
      ∏ i : Fin (p-1), ∏ j : Fin (q-1),
        if (i.val+j.val)%2=0 then ‖corrected T x e f b c i.val j.val‖ else 1 := by
  rw [evenChars,prod_filter,←Fintype.prod_prod_type']
  apply Fintype.prod_equiv (parameter T hx)
  intro χ
  rw [←corrected_value T hx e f hb hc χ]
  by_cases h : χ=1
  · have eq : χ.conductor=1 := eq_one_iff_conductor_eq_one.mp h
    have one : VariableOrbitCorrection.extra p q e f b c χ = 1 := by
      rw [VariableOrbitCorrection.extra,ite_eq_right (show χ.conductor ≠ p from eq ▸ T.hp.ne_one.symm),
        ite_eq_right (show χ.conductor ≠ q from eq ▸ T.hq.ne_one.symm)]
    simp [one]
  simp [h,even_iff T hx]

#print axioms bernoulli_value
#print axioms corrected_value
#print axioms odd
#print axioms even

end
end Proofs.Beal.VariableOrbitRectangle
