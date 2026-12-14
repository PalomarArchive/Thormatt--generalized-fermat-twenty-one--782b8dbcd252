module

public import Proofs.Beal.VariableOrbitUnits
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Cyclotomic places and real exponent classes for any conductor above two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaces
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitUnits
open scoped Classical

abbrev H (N : ℕ) := Additive ((ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ))
scoped instance realFintype (N : ℕ) : Fintype (H N) := Fintype.ofFinite _

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem two (hN : 2<N) : orderOf (-1 : G N) = 2 := by
  let _ : Fact (2<N) := ⟨hN⟩
  apply orderOf_eq_prime
  · simp
  · intro e
    exact ZMod.neg_one_ne_one (congrArg (fun u : G N => (u:ZMod N)) e)

theorem card (hN : 2<N) : Fintype.card (H N) = Nat.totient N / 2 := by
  let S := Subgroup.zpowers (-1 : (ZMod N)ˣ)
  have sc : Nat.card S = 2 := (Nat.card_zpowers _).trans (two hN)
  have gc : Nat.card (ZMod N)ˣ = Nat.totient N := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have mul := S.card_mul_index
  rw [sc,gc,Subgroup.index_eq_card] at mul
  rw [←Nat.card_eq_fintype_card]
  change Nat.card ((ZMod N)ˣ ⧸ S) = Nat.totient N / 2
  omega

abbrev S (N : ℕ) := Subgroup.zpowers (-1 : G N)
def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
theorem root_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N (NeZero.ne _)

def phase (a : ZMod N) : ℂ := root N^a.val
private theorem root_mod (n : ℕ) : root N^(n%N) = root N^n := by
  simpa only [← (root_primitive N).eq_orderOf] using pow_mod_orderOf (root N) n

private theorem phase_add (a b : ZMod N) : phase (a+b) = phase a * phase b := by
  rw [phase,ZMod.val_add,root_mod,pow_add]
  rfl

theorem phase_mul (a b : ZMod N) : phase (a*b) = phase a ^ b.val := by
  rw [phase,ZMod.val_mul,root_mod,pow_mul]
  rfl

theorem phase_conjugate (a : ZMod N) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  have inv : phase (-a) = (phase a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←phase_add,neg_add_cancel]
    simp [phase]
  rw [inv,Complex.inv_eq_conj]
  simp [phase,norm_pow,Complex.norm_eq_one_of_pow_eq_one (root_primitive N).pow_eq_one (NeZero.ne N)]

def exponent_class (g : (G N)) : (H N) := Additive.ofMul (QuotientGroup.mk' (S N) g)

def representative (x : (H N)) : (G N) := (QuotientGroup.mk'_surjective (S N) x.toMul).choose

omit [NeZero N] in
theorem rep_class (x : (H N)) : exponent_class (representative x) = x :=
  congrArg Additive.ofMul (QuotientGroup.mk'_surjective (S N) x.toMul).choose_spec

omit [NeZero N] in
theorem class_mul (g h : (G N)) : exponent_class (g*h) = exponent_class g + exponent_class h :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' (S N)) g h)

omit [NeZero N] in
theorem class_eq (hN : 2<N) (g h : (G N)) :
    exponent_class g = exponent_class h ↔ g=h ∨ g=(-1)*h := by
  change (g : (G N) ⧸ (S N)) = h ↔ _
  rw [QuotientGroup.eq_iff_div_mem,mem_zpowers_iff_mem_range_orderOf]
  have neg := two hN
  rw [neg]
  simp only [Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨n,hn,he⟩
    interval_cases n <;> simp_all [eq_comm,div_eq_iff_eq_mul]
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨1,by decide,by rw [pow_one,eq_comm,div_eq_iff_eq_mul]⟩

def embedding (g : (G N)) : (E N) →ₐ[ℚ] ℂ :=
  ((generator_primitive N).embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm
    ⟨phase g,(mem_primitiveRoots (NeZero.pos N)).mpr
      ((root_primitive N).pow_of_coprime _ (ZMod.val_coe_unit_coprime _))⟩

theorem emb_root (g : (G N)) : embedding g (generator N) = phase (g:ZMod N) := by
  let e := (generator_primitive N).embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The exponent class is taken with a minus sign to put the logarithmic
matrix in the difference convention f(b−a). -/
def place (x : (H N)) : InfinitePlace (E N) := InfinitePlace.mk (embedding (representative (-x))).toRingHom

private theorem phase_inj : Function.Injective (phase (N:=N)) := by
  intro a b h
  apply ZMod.val_injective
  exact (root_primitive N).pow_inj a.val_lt b.val_lt h

theorem place_injective (hN : 2<N) : Function.Injective (place (N:=N)) := by
  intro a b h
  have rel := InfinitePlace.mk_eq_iff.mp h
  have eq : exponent_class (representative (-a)) = exponent_class (representative (-b)) := by
    apply (class_eq hN _ _).mpr
    rcases rel with same | conj
    · left
      apply Units.ext
      apply phase_inj
      simpa only [RingHom.congr_fun,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,emb_root] using
        RingHom.congr_fun same (generator N)
    · right
      have hh := RingHom.congr_fun conj (generator N)
      change (starRingEnd ℂ) (embedding (representative (-a)) (generator N)) = embedding (representative (-b)) (generator N) at hh
      rw [emb_root,emb_root,←phase_conjugate] at hh
      have ee := phase_inj hh
      apply Units.ext
      change _ = (-1:ZMod N) * _
      rw [neg_one_mul,←ee,neg_neg]
  rw [rep_class,rep_class] at eq
  exact neg_injective eq

/-- All archimedean places, labelled by exponents modulo sign. -/
def placeEquiv (hN : 2<N) : (H N) ≃ InfinitePlace (E N) := Equiv.ofBijective place
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨place_injective hN,by
    rw [card hN,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (E N) hN,
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two N (E N)]
    simp⟩)

open ZMod Complex
theorem phase_std (a : ZMod N) : stdAddChar a = phase a := by
  calc
    stdAddChar a = stdAddChar ((a.val:ℕ) : ZMod N) := congrArg _ (natCast_zmod_val a).symm
    _ = exp (2 * Real.pi * I * (a.val:ℂ) / N) := by
      simpa only [Int.cast_natCast] using (stdAddChar_coe (N:=N) (a.val:ℤ))
    _ = phase a := by rw [phase,root,← exp_nat_mul]; congr 1; ring

#print axioms card
#print axioms placeEquiv
#print axioms phase_std

end
end Proofs.Beal.VariableOrbitPlaces
