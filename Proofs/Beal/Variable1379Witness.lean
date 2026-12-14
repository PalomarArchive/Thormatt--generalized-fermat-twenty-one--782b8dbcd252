module

public import Proofs.Beal.Variable1379Quadratic
import Mathlib.Tactic

/-! # A coprime factorization of 29⁷ in the fixed field

The certificate uses the basis 1,w,…,w⁵,u,uw,…,uw⁵. Explicit polynomial
multipliers of the two defining equations give the product and Bézout
identities over an arbitrary commutative ring.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Witness
open NumberField Variable1379Field Variable1379Quadratic
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

section Coordinates
variable {R S : Type*} [CommRing R] [CommRing S]

def value (s t : R) : R :=
  (-12 + 18*t - 8*t^2 - 90*t^3 - 118*t^4 - 86*t^5) +
    s*(-2 - 2*t + 11*t^3 + 14*t^4 + 11*t^5)

theorem map_value (f : R →+* S) (s t : R) : f (value s t) = value (f s) (f t) := by
  simp only [value,map_sub,map_add,map_neg,map_mul,map_pow,map_ofNat]

private def U (s t : R) : R :=
  (-460789676 + 9838807*t + 327576307*t^2 + 605758154*t^3 + 624836787*t^4 + 376153831*t^5) +
    s*(-59523660 - 12291297*t + 59758799*t^2 + 93215022*t^3 + 104091871*t^4 + 49875045*t^5)

private def X (s t : R) : R :=
  (-2515797401 - 4907204485*t - 4205261470*t^2 - 2198207800*t^3 + 1075892124*t^4 + 1575539811*t^5) +
    s*(-428246513 - 774384614*t - 692445000*t^2 - 392976404*t^3 + 168516966*t^4 + 118856016*t^5)

private def Y (s t : R) : R :=
  (513 + 833*t + 998*t^2 + 722*t^3 + 422*t^4 + 120*t^5) +
    s*(-62 - 106*t - 127*t^2 - 87*t^3 - 61*t^4 - 4*t^5)

variable {s t : R} (hs : s^2 = s + 49) (ht : t^6 + t^5 + t^4 + t^3 + t^2 + t + 1 = 0)
include hs ht

private theorem prod : value s t * U s t = 29^7 := by
  unfold value U
  linear_combination
    (119047320 + 143629914*t - 94935004*t^2 - 960707902*t^3 - 1363149293*t^4 - 477425461*t^5 + 1627034071*t^6 + 3107367678*t^7 + 3031276931*t^8 + 1843261211*t^9 + 548625495*t^10) * hs +
    ((-5887081517 + 4512667451*t - 3344900880*t^2 - 2335736190*t^3 - 5466580211*t^4) +
    s*(1754910592 - 1633309256*t - 1353526222*t^2 - 1251600480*t^3 + 397063766*t^4)) * ht

private theorem bezout : X s t * value s t + Y s t * U s t = 1 := by
  unfold value U X Y
  linear_combination
    (4546959946 + 9476830628*t + 8090995992*t^2 - 7914079754*t^3 - 33288332768*t^4 - 53919187869*t^5 - 52985164082*t^6 - 32580153060*t^7 - 11717679878*t^8 + 58925621*t^9 + 1107915996*t^10) * hs +
    ((16605502377 + 82570806880*t - 4083394457*t^2 - 5765653589*t^3 - 36070080222*t^4) +
    s*(12750835236 + 5501232779*t + 4040894021*t^2 + 829763429*t^3 + 12697626617*t^4)) * ht

end Coordinates

def α : 𝓞 K := value u w

theorem alpha : ∃ U : 𝓞 K, α * U = 29^7 ∧ IsCoprime α U :=
  ⟨U u w, prod quadratic seventh, X u w, Y u w, bezout quadratic seventh⟩

theorem fixed_a : J (algebraMap K E (α:K)) = algebraMap K E (α:K) := by
  change J.toRingHom (algebraMap K E (algebraMap (𝓞 K) K (value u w))) =
    algebraMap K E (algebraMap (𝓞 K) K (value u w))
  simp only [map_value]
  exact congrArg₂ value fixed_u fixed_w

#print axioms alpha
#print axioms fixed_a

end
end Proofs.Beal.Variable1379Witness
