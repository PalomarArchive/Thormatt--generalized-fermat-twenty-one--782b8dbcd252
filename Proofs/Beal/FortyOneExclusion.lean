module

public import Proofs.Beal.FortyOneKernel
public import Proofs.Beal.FortyOneDetection
public import Proofs.Beal.FortyOneGoodPrime
public import Proofs.Beal.FortyOneExceptional
import Mathlib.Tactic

/-! # Local exclusion for all three conductor-287 curves

The signed character detects global division after localization. Iterating
division and using local injectivity proves saturation. The involution
inverting the seventh root of unity then forces every fixed character of
such a division point to be trivial.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneExclusion

open FortyOneFields FortyOneCover FortyOneLocalization FortyOneSaturation
open FortyOneDetection (cc)
open FortyOneIntegral (Ambient)
open NumberField IsDedekindDomain
noncomputable section
set_option maxHeartbeats 900000

/-- On conductor 287 the two involutions multiply to complex conjugation. -/
theorem conjugation (x : E) : h x = cc E (j x) := by
  have he : embedding.comp h.toRingHom =
      embedding.comp ((cc E).toRingHom.comp j.toRingHom) := by
    apply embedding_ext
    · change embedding (h z) = embedding (cc E (j z))
      rw [h_z,j_z,map_inv₀,FortyOneDetection.cc_z z_primitive,inv_inv]
    · change embedding (h xi) = embedding (cc E (j xi))
      rw [h_xi,j_xi,FortyOneDetection.cc_xi xi_primitive]
  exact embedding.injective (DFunLike.congr_fun he x)

private theorem local_inverse (x : Eˣ) (inv : j (x:E) = (x:E)⁻¹)
    (orders : ∀ p : HeightOneSpectrum (𝓞 E), (7:ℤ) ∣ WithZero.log (p.valuation E (x:E))) :
    let v := seventhMap embedding (QuotientGroup.mk' (seventhPowers E) x)
    seventhMap H v = v⁻¹ := by
  let c := QuotientGroup.mk' (seventhPowers E) x
  have fixed : seventhMap (cc E).toRingHom c = c :=
    FortyOneDetection.conjugate_fixed_class inv orders
  calc
    seventhMap H (seventhMap embedding c) =
        (seventhMap embedding (seventhMap (cc E).toRingHom c))⁻¹ := by
      change QuotientGroup.mk' (seventhPowers Ambient)
        (Units.map H.toMonoidHom (Units.map embedding.toMonoidHom x)) =
        (QuotientGroup.mk' (seventhPowers Ambient)
          (Units.map embedding.toMonoidHom (Units.map (cc E).toRingHom.toMonoidHom x)))⁻¹
      rw [← map_inv]
      apply congrArg _
      apply Units.ext
      rw [Units.val_inv_eq_inv_val]
      change H (embedding (x:E)) = (embedding (cc E (x:E)))⁻¹
      rw [← h_embeds,conjugation,inv,map_inv₀,map_inv₀]
    _ = _ := by rw [fixed]

/-- The scale belongs to one of the three rows of the integer reduction. -/
def Scale (w s : E) : Prop :=
  s = (2-(w+w⁻¹))^4/2 ∨ s = 41^3/2 ∨ s = 64*41^6

section Global

variable {k : Type*} [Field k] [Algebra k E] {d : k}
  [IsDedekindDomain (Cover d)] [Fact (Irreducible (branchPoly d))]
  {w s β : E} (hw : IsPrimitiveRoot w 41) (hs : Scale w s)
  (hb : β = s * ((1+w)/(1-w))) (hβ : β^2 = algebraMap k E d)
  (fix : ∀ a : k, j (algebraMap k E a) = algebraMap k E a) (neg : j β = -β)

include hw hs hb fix neg in
theorem global_constraints (P : ClassGroup (Cover d)) :
    let v := signedCharacter β hβ P
    (seventhMap embedding v = 1 → v = 1) ∧
      seventhMap H (seventhMap embedding v) = (seventhMap embedding v)⁻¹ := by
  obtain ⟨x,hx,inverted,good⟩ :=
    FortyOneGoodPrime.representative β hβ j.toRingHom fix neg P
  have orders := FortyOneExceptional.orders hw hs hb x inverted good
  dsimp only
  rw [hx]
  exact ⟨FortyOneDetection.detect_class z_primitive xi_primitive embedding embedding_z
    embedding_xi inverted orders,local_inverse x inverted orders⟩

variable {l : Type*} [Field l] [Algebra l Ambient] {e : l}
  [IsDedekindDomain (Cover e)] [Fact (Irreducible (branchPoly e))]
  (i : k →+* l) (hi : i d = e)
  (square : embedding.comp (algebraMap k E) = (algebraMap l Ambient).comp i)
  {b : Ambient} (hb' : b^2 = algebraMap l Ambient e) (sign : embedding β = b)

include hw hs hb hβ fix neg square sign in
theorem character_constraints (P : ClassGroup (Cover d)) :
    let v := signedCharacter b hb' (classMap i hi P)
    (v = 1 → signedCharacter β hβ P = 1) ∧ seventhMap H v = v⁻¹ := by
  dsimp only
  rw [signed_character_map i hi embedding square β hβ b hb' sign]
  exact global_constraints hw hs hb hβ fix neg P

variable [FiniteDimensional k E] (cop : (Module.finrank k E).Coprime 7)
  (r : k) (hr : IsPrimitiveRoot r 7)

include hw hs hb hβ fix neg square sign cop hr in
/-- A fixed value at any depth of local seventh-power division is trivial. -/
theorem exclusion (m : ℕ) (Q : ClassGroup (Cover e))
    (power : Q^(7^m : ℕ) ∈ Set.range (classMap i hi))
    (fixed : seventhMap H (signedCharacter b hb' Q) = signedCharacter b hb' Q) :
    signedCharacter b hb' Q = 1 := by
  have constraints := character_constraints hw hs hb hβ fix neg i hi square hb' sign
  obtain ⟨P,rfl⟩ := saturated i hi r hr β hβ b hb' (fun P => (constraints P).1)
    (FortyOneKernel.divide r hr β hβ cop) m Q power
  let v := signedCharacter b hb' (classMap i hi P)
  have e2 : v^2 = 1 := by
    rw [sq]
    exact mul_eq_one_iff_eq_inv.mpr (fixed.symm.trans (constraints P).2)
  calc
    v = (v^2)^3*v := by rw [e2,one_pow]; exact (one_mul _).symm
    _ = v^7 := by rw [← pow_mul,← pow_succ]
    _ = 1 := classes_exponent _

end Global

#print axioms global_constraints
#print axioms character_constraints
#print axioms exclusion

end
end Proofs.Beal.FortyOneExclusion
