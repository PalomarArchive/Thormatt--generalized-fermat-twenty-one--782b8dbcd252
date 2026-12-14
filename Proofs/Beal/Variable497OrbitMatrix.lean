module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 497

At 23857 the 71st-power character takes its values in the group generated
by 9^7. The logarithms of the 210 corrected units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients. The kernel consists exactly of the constant vectors.
The literal generator is in `attempts/beal/rescue/497/units/search.py`.
-/

@[expose] public section
namespace Proofs.Beal.Variable497OrbitMatrix

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500
private instance : Fact (Nat.Prime 23857) := ⟨by norm_num⟩

def exponent (i : ZMod 210) : ℕ := ((262 : ZMod 497)^i.val).val

/-- Evaluate the corrected real unit at the split root 9. -/
def residue (i : ZMod 210) : ZMod 23857 :=
  let x := (9 : ZMod 23857) ^ exponent i
  (1-x)*(1+x^71+x^142)*((1-x⁻¹)*(1+(x⁻¹)^71+(x⁻¹)^142))

def mu : ZMod 23857 := (9 : ZMod 23857)^7

-- Encoding the inverse map on powers of μ via their distinct residues modulo 631.
def decode (x : ZMod 23857) : ZMod 71 :=
  ((107417089023370481980254848688269825155246489283237439176475050709696339987491561765646376301871110957152001738411213146852862172763655944363703182286590958952009289636467834029141689411593511072691378124027590319534870948663088638256137762562633018736015161111197893358992577647003962860243974028836025231740502798055646720411892050078806160684988837114547934501979601097989864237828333737513994968929068794717886595238204228031962187494462840740305283179563673531916475832798129493665337950804513620257019789412731050074341969441928760322631042901140053416109403017187967371492389686071370756377666193655221895243592901188510375940913784448136360792473760024091679269900711410671790594714647309568255804690782821760036777639141888851922967832869324790936662964839309501323417703696866719160080826620128874169052163513271499227371415174341615938606369417170631606533516419741864669310119803990373029393760111367431164540022522986198271939414044875177023944991575534876784202696251382318703588346607289434900008752592028190190347701597766726315278401381621830109484592218005725749278101235
      / 71^(x.val % 631) % 71 : ℕ) : ZMod 71)

/-- Discrete logarithm of the 336th power, on nonzero residues. -/
def log71 (x : ZMod 23857) : ZMod 71 := decode (x^336)

theorem log_spec {x : ZMod 23857} (hx : x ≠ 0) :
    ((9 : ZMod 23857)^7)^(log71 x).val = x^336 := by
  have root : IsPrimitiveRoot mu 71 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^336)^71 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^336)).val = _
  rw [← h]
  exact (show ∀ k : Fin 71, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 23857} (hx : x ≠ 0) (hy : y ≠ 0) :
    log71 (x*y) = log71 x + log71 y := by
  have root : IsPrimitiveRoot mu 71 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  apply ZMod.val_injective 71
  apply root.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.val_add,←pow_eq_pow_mod _ root.pow_eq_one,pow_add]
  unfold mu
  rw [log_spec (mul_ne_zero hx hy),log_spec hx,log_spec hy,mul_pow]

theorem log_pow {x : ZMod 23857} (hx : x ≠ 0) (n : ℕ) :
    log71 (x^n) = (n : ZMod 71) * log71 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 23857) (hf : ∀ i, f i ≠ 0) :
    log71 (∏ i, f i) = ∑ i, log71 (f i) := by
  classical
  suffices ∀ s : Finset ι, log71 (∏ i ∈ s, f i) = ∑ i ∈ s, log71 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-seventy-one digits indexed from the least significant digit.
private def row (i : ZMod 210) : ZMod 71 :=
  ((41857958174688405884878791953846444345168902346303544523746383115966449313448821503858654380332316910565761668943656568730488013908149767147295100017683715608150018360475385622217140526570770697307295042496005169700073966431185089706415698677596302654539911396605204516203574298730229867825836866954877153184346267959499767133649330395319359224427920264053297944905958291190994350344102472
      / 71^i.val % 71 : ℕ) : ZMod 71)

private def dual (i : ZMod 210) : ZMod 71 :=
  ((655451074159293970650235307492918249633782266894839817370885423243121002474544070703089827565795401403096195847667168303011120014838099590111170615075778789721770485575585046460441150426104566919303902307451299106571204225794464303019899464904953099737244042357725771377109591508688346834859356468329895287558974686310097064382244655760678718087821043987709692723248706593967641236205714
      / 71^i.val % 71 : ℕ) : ZMod 71)

private theorem row_spec : ∀ i, log71 (residue i) = row i := by decide +kernel

-- Separate the 44,100 products to limit the size of each kernel reduction.
private abbrev dualEq (d : ZMod 210) : Prop :=
  ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 47

private abbrev block (k : ℕ) : Prop :=
  ∀ j : Fin 21, dualEq ((k*21 + j.val : ℕ) : ZMod 210)

private theorem block0 : block 0 := by decide +kernel
private theorem block1 : block 1 := by decide +kernel
private theorem block2 : block 2 := by decide +kernel
private theorem block3 : block 3 := by decide +kernel
private theorem block4 : block 4 := by decide +kernel
private theorem block5 : block 5 := by decide +kernel
private theorem block6 : block 6 := by decide +kernel
private theorem block7 : block 7 := by decide +kernel
private theorem block8 : block 8 := by decide +kernel
private theorem block9 : block 9 := by decide +kernel

private theorem dual_spec (d : ZMod 210) :
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 47 := by
  have all (i : Fin 10) : block i.val := by
    fin_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9

  have lt := d.val_lt
  have eq := all ⟨d.val / 21, by omega⟩ ⟨d.val % 21, by omega⟩
  change dualEq ((d.val / 21 * 21 + d.val % 21 : ℕ) : ZMod 210) at eq
  rw [show d.val / 21 * 21 + d.val % 21 = d.val by omega, ZMod.natCast_zmod_val] at eq
  exact eq

private theorem shifted (i k : ZMod 210) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 47 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 210 logarithms have at least rank 209. -/
theorem constant_of_kernel (e : ZMod 210 → ZMod 71)
    (h : ∀ j, ∑ i, e i * log71 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 210) : e k = (∑ i, e i) * 47 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 47) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 210 → ZMod 71) :
    (∀ j, ∑ i, e i * log71 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
  refine ⟨constant_of_kernel e, ?_⟩
  intro h j
  have hz : ∑ i, row i = 0 := by decide +kernel
  calc
    _ = ∑ i, e 0 * row (i+j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i, row_spec]
    _ = e 0 * ∑ i, row i := by
      rw [← Finset.mul_sum]
      exact congrArg (e 0 * ·) (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun _ => rfl))
    _ = 0 := by rw [hz, mul_zero]

#print axioms log_spec
#print axioms log_prod
#print axioms constant_of_kernel
#print axioms kernel_iff

end Proofs.Beal.Variable497OrbitMatrix
