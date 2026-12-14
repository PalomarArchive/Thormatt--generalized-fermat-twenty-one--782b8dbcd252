module

public import Proofs.Beal.VariableDetection
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-! # Detecting relative classes with a rank-sized system of units

Adjoin the fundamental units of the fixed subfield K to the test units.
In the Dirichlet coordinates of E modulo q, independence of the relative
images separates the second block. The norm to K then separates the first
block because the extension degree is prime to q. Counting gives spanning.

In conductor p q the second block has (p−1)(q−1)/4 entries. One can use
the units 1−z^a ξ^b, with one representative of each pair of signs in
each index. Only the relative classes need to pass the local test.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbit
open NumberField Polynomial VariableCover VariableLocalization VariableDetection
noncomputable section

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]
  {q : ℕ} {I : Type*} [Fintype I]

def word (u : I → (𝓞 E)ˣ) (a : I → ZMod q) : (𝓞 E)ˣ :=
  ∏ i, u i ^ (a i).val

private abbrev Coord (q : ℕ) (K : Type*) [Field K] [NumberField K] :=
  Fin (Units.rank K) → ZMod q

private def expn (u : (𝓞 K)ˣ) := (Units.exist_unique_eq_mul_prod K u).exists.choose

private theorem expn_spec (u : (𝓞 K)ˣ) :
    u = (expn u).1 * ∏ i, Units.fundSystem K i ^ (expn u).2 i :=
  (Units.exist_unique_eq_mul_prod K u).exists.choose_spec

private def coord (q : ℕ) (u : (𝓞 K)ˣ) : Coord q K := fun i => ((expn u).2 i : ZMod q)

private theorem coord_formula {u t : (𝓞 K)ˣ} (ht : t ∈ Units.torsion K)
    {a : Fin (Units.rank K) → ℤ} (h : u = t * ∏ i, Units.fundSystem K i ^ a i)
    (i : Fin (Units.rank K)) : coord q u i = a i := by
  have eq : expn u = (⟨t,ht⟩,a) :=
    (Units.exist_unique_eq_mul_prod K u).unique (expn_spec u) h
  simp only [coord, eq]

private theorem coord_div (q : ℕ) (u v : (𝓞 K)ˣ) :
    coord q (u/v) = coord q u - coord q v := by
  funext i
  have eq : u/v = ((expn u).1.val / (expn v).1.val) *
      ∏ i, Units.fundSystem K i ^ ((expn u).2 i - (expn v).2 i) := by
    conv_lhs => rw [expn_spec u, expn_spec v]
    rw [mul_div_mul_comm]
    simp only [zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [coord_formula ((Units.torsion K).div_mem (expn u).1.property (expn v).1.property) eq]
  simp only [coord, Int.cast_sub, Pi.sub_apply]

private theorem coord_pow (q : ℕ) (u : (𝓞 K)ˣ) (n : ℕ) :
    coord q (u^n) = n • coord q u := by
  funext i
  have eq : u^n = (expn u).1.val ^ n *
      ∏ i, Units.fundSystem K i ^ ((expn u).2 i * n) := by
    conv_lhs => rw [expn_spec u, mul_pow, ← Finset.prod_pow]
    simp only [zpow_mul, zpow_natCast]
  rw [coord_formula ((Units.torsion K).pow_mem (expn u).1.property n) eq, Pi.smul_apply]
  simp only [coord, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm]

private theorem coord_fund [NeZero q] (a : Coord q K) :
    coord q (word (Units.fundSystem K) a) = a := by
  funext i
  rw [coord_formula (t := 1) (one_mem _) (a := fun j => (a j).val)
    (by simp only [word, one_mul, zpow_natCast]), Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem coord_kernel (u : (𝓞 K)ˣ) (h : coord q u = 0) :
    ∃ (t : Units.torsion K) (v : (𝓞 K)ˣ), u = (t : (𝓞 K)ˣ) * v^q := by
  obtain ⟨⟨t,a⟩,hu,_⟩ := Units.exist_unique_eq_mul_prod K u
  have hd (i) : (q:ℤ) ∣ a i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (coord_formula t.property (a := a) hu i).symm.trans (congrFun h i)
  refine ⟨t, ∏ i, Units.fundSystem K i ^ (a i / q), ?_⟩
  rw [hu, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hd i)]

section Extension
variable [Algebra K E] [FiniteDimensional K E]

private def liftUnit (E : Type*) [Field E] [NumberField E] [Algebra K E] :
    (𝓞 K)ˣ →* (𝓞 E)ˣ := Units.map (algebraMap (𝓞 K) (𝓞 E)).toMonoidHom

private def unitNorm (K : Type*) [Field K] [NumberField K] [Algebra K E]
    [FiniteDimensional K E] : (𝓞 E)ˣ →* (𝓞 K)ˣ := Units.map (Algebra.intNorm (𝓞 K) (𝓞 E))

private theorem norm_lift (u : (𝓞 K)ˣ) :
    unitNorm K (liftUnit E u) = u^Module.finrank K E := by
  apply Units.ext
  apply RingOfIntegers.coe_injective
  rw [Units.val_pow_eq_pow_val]
  change algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 E)
    (algebraMap (𝓞 K) (𝓞 E) u)) = algebraMap (𝓞 K) K _
  rw [Algebra.algebraMap_intNorm (L := E), ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) K E, Algebra.norm_algebraMap, map_pow]

private theorem norm_torsion (t : Units.torsion E) :
    unitNorm K t.val ∈ Units.torsion K := by
  rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  exact ⟨Units.torsionOrder E, Units.torsionOrder_pos E,
    by rw [← map_pow, Units.pow_torsionOrder_eq_one E t.property, map_one]⟩

private theorem coord_norm_zero (u : (𝓞 E)ˣ) (h : coord q u = 0) :
    coord q (unitNorm K u) = 0 := by
  obtain ⟨t,v,hv⟩ := coord_kernel u h
  rw [hv, map_mul, map_pow]
  obtain ⟨⟨s,a⟩,ha,_⟩ := Units.exist_unique_eq_mul_prod K (unitNorm K v)
  change unitNorm K v = s.val * ∏ i, Units.fundSystem K i ^ a i at ha
  have formula : unitNorm K t.val * unitNorm K v ^ q =
      (unitNorm K t.val * s.val^q) * ∏ i, Units.fundSystem K i ^ (a i * q) := by
    rw [ha, mul_pow, ← mul_assoc, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [zpow_mul, zpow_natCast]
  funext i
  rw [coord_formula ((Units.torsion K).mul_mem (norm_torsion t)
    ((Units.torsion K).pow_mem s.property q)) formula]
  simp

omit [NumberField K] [FiniteDimensional K E] in
private theorem relative_lift (q : ℕ) (j : E ≃+* E)
    (fix : ∀ x : K, j (algebraMap K E x) = algebraMap K E x) (u : (𝓞 K)ˣ) :
    relativeClass q j (liftUnit E u) = 1 := by
  have h : relative j (liftUnit E u) = 1 := by
    apply Units.ext
    rw [relative_val, Units.val_one]
    change algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) u) / j
      (algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) u)) = 1
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K E, fix]
    exact div_self ((_root_.map_ne_zero _).mpr (Units.coe_ne_zero u))
  rw [relativeClass, MonoidHom.comp_apply, h, map_one]

omit [Algebra K E] [FiniteDimensional K E] in
private theorem relative_eq (j : E ≃+* E)
    (tors : ∀ t : Units.torsion E, relativeClass q j t.val = 1)
    {u v : (𝓞 E)ˣ} (h : coord q u = coord q v) :
    relativeClass q j u = relativeClass q j v := by
  obtain ⟨t,w,hw⟩ := coord_kernel (u/v) (by rw [coord_div, h, sub_self] : coord q (u/v) = 0)
  apply div_eq_one.mp
  rw [← _root_.map_div (relativeClass q j), hw, map_mul, tors, map_pow,
    VariableKernel.classes_exponent]
  exact one_mul (1 : PowerClasses q E)

variable [NeZero q] (j : E ≃+* E) (fix : ∀ x : K, j (algebraMap K E x) = algebraMap K E x)
    (cop : (Module.finrank K E).Coprime q)
    (tors : ∀ t : Units.torsion E, relativeClass q j t.val = 1)
    (u : I → (𝓞 E)ˣ) (size : Units.rank K + Fintype.card I = Units.rank E)

include fix cop tors size

/-- An independent relative system fills the relative image, regardless of
the torsion subgroup or the choice of fundamental units in the fixed field. -/
theorem span (ind : Function.Injective (fun a : I → ZMod q => relativeClass q j (word u a)))
    (x : (𝓞 E)ˣ) : ∃ a : I → ZMod q, relativeClass q j x = relativeClass q j (word u a) := by
  classical
  let W := fun (a : Coord q K) => word (Units.fundSystem K) a
  let combine (a : Coord q K × (I → ZMod q)) := liftUnit E (W a.1) * word u a.2
  have rel (a) : relativeClass q j (combine a) = relativeClass q j (word u a.2) := by
    unfold combine
    rw [map_mul, relative_lift q j fix]
    exact one_mul (relativeClass q j (word u a.2))
  have inj : Function.Injective (fun a => coord q (combine a)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hd := relative_eq j tors h
    rw [rel,rel] at hd
    obtain rfl : b = d := ind hd
    have he : coord q (liftUnit E (W a / W c)) = 0 := by
      have hdiv : coord q (combine (a,b) / combine (c,b)) = 0 := by
        rw [coord_div,sub_eq_zero]; exact h
      simpa only [combine, mul_div_mul_right_eq_div, _root_.map_div] using hdiv
    have zero := coord_norm_zero (K := K) _ he
    rw [norm_lift, coord_pow, coord_div, coord_fund, coord_fund] at zero
    have deg : IsUnit ((Module.finrank K E : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime ..).mpr cop
    have ac : a = c := by
      apply sub_eq_zero.mp
      funext i
      have hi := congrFun zero i
      rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
      exact deg.mul_right_inj.mp (hi.trans (mul_zero _).symm)
    rw [ac]
  have size' : Fintype.card (Coord q K × (I → ZMod q)) = Fintype.card (Coord q E) := by
    simp [Coord, ← pow_add, size]
  have surj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,size'⟩).surjective
  obtain ⟨a,ha⟩ := surj (coord q x)
  exact ⟨a.2,(relative_eq j tors ha).symm.trans (rel a)⟩

/-- A local test may take values in any type. Only injectivity on words
is used. -/
theorem detect {D : Type*} (φ : PowerClasses q E → D)
    (ind : Function.Injective (fun a : I → ZMod q => φ (relativeClass q j (word u a))))
    (x : (𝓞 E)ˣ) (hx : φ (relativeClass q j x) = φ 1) : relativeClass q j x = 1 := by
  have h : Function.Injective (fun a : I → ZMod q => relativeClass q j (word u a)) :=
    fun _ _ he => ind (congrArg φ he)
  obtain ⟨a,ha⟩ := span j fix cop tors u size h x
  obtain ⟨b,hb⟩ := span j fix cop tors u size h 1
  rw [map_one] at hb
  have eq : a = b := ind ((congrArg φ ha.symm).trans (hx.trans (congrArg φ hb)))
  exact ha.trans (eq ▸ hb.symm)

end Extension

/-- Vanishing of the kernel is enough for the finite test on words. -/
theorem word_injective [NeZero q] (u : I → (𝓞 E)ˣ) (j : E ≃+* E)
    {D : Type*} [CommGroup D] (φ : PowerClasses q E →* D)
    (test : ∀ a : I → ZMod q, φ (relativeClass q j (word u a)) = 1 → a = 0) :
    Function.Injective (fun a : I → ZMod q => φ (relativeClass q j (word u a))) := by
  have add (a b : I → ZMod q) : relativeClass q j (word u (a+b)) =
      relativeClass q j (word u a) * relativeClass q j (word u b) := by
    simp only [word, map_prod, map_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (VariableKernel.classes_exponent _),
      pow_add]
  intro a b h
  apply sub_eq_zero.mp
  apply test
  apply mul_right_cancel (b := φ (relativeClass q j (word u b)))
  rw [one_mul, ← map_mul, ← add, sub_add_cancel]
  exact h

/-- The test may use a rectangular matrix of observations across places. -/
theorem matrix_kernel {R : Type*} [Fintype R] [DecidableEq I]
    (M : Matrix R I (ZMod q)) (L : Matrix I R (ZMod q)) (left : L*M = 1)
    (a : I → ZMod q) (h : ∀ r, ∑ i, M r i * a i = 0) : a = 0 := by
  have ha : M.mulVec a = 0 := funext h
  have hz := congrArg L.mulVec ha
  rwa [Matrix.mulVec_mulVec, left, Matrix.one_mulVec, Matrix.mulVec_zero] at hz

abbrev Grid (p q : ℕ) := Fin (p/2) × Fin (q/2)

section Conductor
variable {p : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem relative_rank [Algebra K E] [FiniteDimensional K E]
    [IsCyclotomicExtension {p*q} ℚ E] {r : K} (hr : IsPrimitiveRoot r q)
    (oddp : Odd p) (oddq : Odd q) (cop : q.Coprime p) (deg : Module.finrank K E = 2) :
    Units.rank K + Fintype.card (Grid p q) = Units.rank E := by
  have hq2 : 2 < q := by
    have := hq.out.two_le
    obtain ⟨n,hn⟩ := oddq
    omega
  have nrK := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hq2 hr
  have nrE := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hq2
    (hr.map_of_injective (algebraMap K E).injective)
  have sigK := InfinitePlace.card_add_two_mul_card_eq_rank K
  have sigE := InfinitePlace.card_add_two_mul_card_eq_rank E
  have tower := Module.finrank_mul_finrank ℚ K E
  have fin : Module.finrank ℚ E = 4 * (p/2 * (q/2)) := by
    rw [IsCyclotomicExtension.Rat.finrank (p*q) E, Nat.totient_mul cop.symm,
      Nat.totient_prime hp.out, Nat.totient_prime hq.out]
    have eh (n : ℕ) (hn : Odd n) : n-1 = 2*(n/2) := by obtain ⟨a,ha⟩ := hn; omega
    rw [eh p oddp, eh q oddq]
    ring
  have pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [Units.rank, Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrK, nrE, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  rw [deg] at tower
  omega

omit [NumberField E] hp hq in
theorem primitive_product {z ξ : E} (hz : IsPrimitiveRoot z p)
    (hξ : IsPrimitiveRoot ξ q) (cop : q.Coprime p) : IsPrimitiveRoot (z*ξ) (p*q) := by
  have h : (orderOf z).Coprime (orderOf ξ) := by
    rw [← hz.eq_orderOf, ← hξ.eq_orderOf]
    exact cop.symm
  have ord := (Commute.all z ξ).orderOf_mul_eq_mul_orderOf_of_coprime h
  rw [← hz.eq_orderOf, ← hξ.eq_orderOf] at ord
  simpa only [ord] using IsPrimitiveRoot.orderOf (z*ξ)

theorem first_unit {w : E} (hw : IsPrimitiveRoot w (p*q)) (cop : q.Coprime p) :
    IsUnit (1-hw.toInteger) := by
  have conductor {a : ℕ} (ha : a.Prime) (n : ℕ) : a^n ≠ p*q := by
    intro e
    have p1 : p ∣ a := hp.out.dvd_of_dvd_pow (e ▸ dvd_mul_right p q)
    have q1 : q ∣ a := hq.out.dvd_of_dvd_pow (e ▸ dvd_mul_left q p)
    apply hq.out.coprime_iff_not_dvd.mp cop
    exact ((Nat.prime_dvd_prime_iff_eq hp.out ha).mp p1).symm ▸ q1
  apply isUnit_iff_dvd_one.mpr
  have root := (isRoot_cyclotomic_iff_charZero (NeZero.pos (p*q))).mpr hw.toInteger_isPrimitiveRoot
  simpa only [eval_one_cyclotomic_not_prime_pow conductor, root.eq_zero, sub_zero]
    using sub_dvd_eval_sub (1 : 𝓞 E) hw.toInteger (cyclotomic (p*q) (𝓞 E))

theorem exponent_coprime {n : ℕ} (hn : n.Prime) (i : Fin (n/2)) :
    (i.val+1).Coprime n :=
  (hn.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (Nat.succ_pos i.val) h; omega)).symm

variable {z ξ : E} (hz : IsPrimitiveRoot z p) (hξ : IsPrimitiveRoot ξ q) (cop : q.Coprime p)

/-- Primitive mixed-conductor factors indexed by half of each prime orbit. -/
def factor (i : Grid p q) : (𝓞 E)ˣ :=
  (first_unit (primitive_product
    (hz.pow_of_coprime (i.1.val+1) (exponent_coprime hp.out i.1))
    (hξ.pow_of_coprime (i.2.val+1) (exponent_coprime hq.out i.2)) cop) cop).unit

theorem factor_val (i : Grid p q) :
    (factor hz hξ cop i : E) = 1-z^(i.1.val+1)*ξ^(i.2.val+1) := rfl

theorem ratio_val (j : E ≃+* E) (jz : j z = z⁻¹) (fix : j ξ = ξ) (i : Grid p q) :
    (relative j (factor hz hξ cop i) : E) =
      (1-z^(i.1.val+1)*ξ^(i.2.val+1))/(1-z⁻¹^(i.1.val+1)*ξ^(i.2.val+1)) := by
  rw [relative_val, factor_val, map_sub, map_one, map_mul, map_pow, map_pow, jz, fix]

variable [Algebra K E] [FiniteDimensional K E] [IsCyclotomicExtension {p*q} ℚ E]
  [Fact (Odd q)] {r : K} (hr : IsPrimitiveRoot r q) (odd : Odd p)
  (deg : Module.finrank K E = 2) (j : E ≃+* E) (jξ : j ξ = ξ)
  (fix : ∀ x : K, j (algebraMap K E x) = algebraMap K E x)

include hr odd deg jξ fix

/-- A full set of relative factors is detected by testing just its
prime-field coefficient words. -/
theorem unit_detection {U : Type*} [Field U] (f : E →+* U)
    (test : ∀ a : Grid p q → ZMod q,
      powerMap q f (relativeClass q j (word (factor hz hξ cop) a)) = 1 → a = 0)
    (x : (𝓞 E)ˣ) (hx : powerMap q f (relativeClass q j x) = 1) :
    relativeClass q j x = 1 := by
  have hinj := word_injective (q := q) (D := PowerClasses q U)
    (factor hz hξ cop) j (powerMap q f) test
  refine detect j fix (by rw [deg]; exact (Fact.out : Odd q).coprime_two_left)
    (relative_torsion j hξ jξ odd cop) (factor hz hξ cop)
    (relative_rank hr odd Fact.out cop deg) (powerMap q f)
    hinj x ?_
  rw [map_one,hx]

/-- Joint detection needs independence only across the family. -/
theorem family_detection {ι : Type*} {U : ι → Type*} [∀ i, Field (U i)]
    (f : ∀ i, E →+* U i)
    (test : ∀ a : Grid p q → ZMod q, (∀ i,
      powerMap q (f i) (relativeClass q j (word (factor hz hξ cop) a)) = 1) → a = 0)
    (x : (𝓞 E)ˣ) (hx : ∀ i, powerMap q (f i) (relativeClass q j x) = 1) :
    relativeClass q j x = 1 := by
  let φ : PowerClasses q E →* (∀ i, PowerClasses q (U i)) := {
    toFun := fun v i => powerMap q (f i) v
    map_one' := funext fun i => map_one (powerMap q (f i))
    map_mul' := fun v w => funext fun i => map_mul (powerMap q (f i)) v w }
  have hinj := word_injective (q := q) (D := ∀ i, PowerClasses q (U i))
    (factor hz hξ cop) j φ (fun a h => test a (fun i => congrFun h i))
  refine detect j fix (by rw [deg]; exact (Fact.out : Odd q).coprime_two_left)
    (relative_torsion j hξ jξ odd cop) (factor hz hξ cop)
    (relative_rank hr odd Fact.out cop deg) φ
    hinj x ?_
  · rw [map_one]
    exact funext hx

end Conductor

#print axioms span
#print axioms detect
#print axioms word_injective
#print axioms matrix_kernel
#print axioms relative_rank
#print axioms ratio_val
#print axioms unit_detection
#print axioms family_detection

end
end Proofs.Beal.VariableOrbit
