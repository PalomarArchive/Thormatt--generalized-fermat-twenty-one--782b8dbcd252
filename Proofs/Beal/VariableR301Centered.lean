module

public import Proofs.Beal.VariableR301Local
public import Proofs.Beal.VariableOrbit
import Mathlib.Tactic

/-! # The two centered representatives of conductor 301

Center the whole exponent, including the conductor-seven character.
Replacing it by its least residue contributes an explicit 43rd power
of an integral unit. The auxiliary and local tests use the least residues.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Centered
open NumberField VariableOrbitUnits VariableOrbitLocalKernel
open scoped VariableR301Local
noncomputable section
set_option maxHeartbeats 1000000

def Good (m : ℕ) : Prop := m=7 ∨ m=9

theorem seven : Good 7 := Or.inl rfl
theorem nine : Good 9 := Or.inr rfl

def coeff (i : ℕ) : ℕ := #[0,1,36,37,6,7,42][i%7]!
def weight (m i a : ℕ) : ℕ := (coeff i*a^(42-m))%43

def exponent (m : ℕ) (side : Bool) (i a : ℕ) :=
  let w := weight m i a
  if side then (if w ≤ 21 then w else 0) else (if w ≤ 21 then 0 else 43-w)

def carry (m i a : ℕ) : ℕ := if weight m i a ≤ 21 then 0 else 1

theorem balance (m i a : ℕ) :
    weight m i a + exponent m false i a =
      exponent m true i a + carry m i a * 43 := by
  have lt : weight m i a < 43 := Nat.mod_lt _ (by decide)
  by_cases h : weight m i a ≤ 21 <;> simp [exponent,carry,h]
  omega

variable {R : Type*} [CommRing R]

def product (f : ℕ → ℕ → ℕ) (x y : R) :=
  ∏ i : Fin 6, ∏ a : Fin 42, (1-x^(i.val+1)*y^(a.val+1))^f (i.val+1) (a.val+1)

def word (m : ℕ) (x y : R) := product (weight m) x y

theorem map_product {S : Type*} [CommRing S] (g : R →+* S) (f : ℕ → ℕ → ℕ) (x y : R) :
    g (product f x y) = product f (g x) (g y) := by
  simp only [product,map_prod,map_pow,map_one,map_sub,map_mul]

theorem map_word {S : Type*} [CommRing S] (g : R →+* S) (m : ℕ) (x y : R) :
    g (word m x y) = word m (g x) (g y) := map_product ..

theorem identity (m : ℕ) (x y : R) :
    word m x y * product (exponent m false) x y =
      product (exponent m true) x y * product (carry m) x y ^ 43 := by
  simp only [word,product,←Finset.prod_pow,←Finset.prod_mul_distrib,←pow_mul,←pow_add,balance]

abbrev Z := generator 301 ^ 43
abbrev ξ := generator 301 ^ 7
abbrev z := gen 301 ^ 43
abbrev w := gen 301 ^ 7

theorem hZ : IsPrimitiveRoot Z 7 := (generator_primitive 301).pow (by decide) (by decide)
theorem hξ : IsPrimitiveRoot ξ 43 := (generator_primitive 301).pow (by decide) (by decide)
theorem hz : IsPrimitiveRoot z 7 := (primitive 301).pow (by decide) (by decide)
theorem hw : IsPrimitiveRoot w 43 := (primitive 301).pow (by decide) (by decide)

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem factor (i : Fin 6) (a : Fin 42) :
    IsUnit (1-z^(i.val+1)*w^(a.val+1)) := by
  have hi : (i.val+1).Coprime 7 := (show ∀ n : Fin 6, (n.val+1).Coprime 7 by decide) i
  have ha : (a.val+1).Coprime 43 := (show ∀ n : Fin 42, (n.val+1).Coprime 43 by decide) a
  have h := VariableOrbit.primitive_product (hZ.pow_of_coprime _ hi)
    (hξ.pow_of_coprime _ ha) (by decide)
  rw [←show h.toInteger = z^(i.val+1)*w^(a.val+1) from RingOfIntegers.ext rfl]
  exact VariableOrbit.first_unit h (by decide)

theorem product_unit (f : ℕ → ℕ → ℕ) : IsUnit (product f z w) :=
  IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_univ_iff.mpr fun a => (factor i a).pow _

def t (m : ℕ) : U 301 :=
  (product_unit (exponent m true)).unit / (product_unit (exponent m false)).unit

def T (m : ℕ) := cls 43 301 (t m)

theorem clear (m : ℕ) :
    (t m:O 301) * product (exponent m false) z w = product (exponent m true) z w :=
  congrArg Units.val (div_mul_cancel (product_unit (exponent m true)).unit
    (product_unit (exponent m false)).unit)

theorem word_eq (m : ℕ) :
    word m z w = (t m:O 301) * product (carry m) z w ^ 43 := by
  apply (product_unit (exponent m false)).mul_left_inj.mp
  rw [identity,mul_right_comm (t m:O 301),clear]

theorem word_class (m : ℕ) : cls 43 301 (product_unit (weight m)).unit = T m := by
  have e : (product_unit (weight m)).unit = t m * (product_unit (carry m)).unit ^ 43 :=
    Units.ext (word_eq m)
  rw [e,map_mul,map_pow,VariableKernel.classes_exponent]
  exact mul_one (T m)

#print axioms word_eq
#print axioms word_class
end
end Proofs.Beal.VariableR301Centered
