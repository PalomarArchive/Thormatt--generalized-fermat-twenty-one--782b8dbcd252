module

public import Proofs.Beal.VariableConductorBranches
public import Proofs.Beal.VariableLocalRank
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Two finite examples with q exactly dividing p−1

The two retained matrices detect actual local powers. All odd derivative
layers admit left inverses. The prescribed twists k=1 and k=3 give
equal-slope obstructions at the auxiliary primes 331 and 2069.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorExamples
open NumberField VariableRealFactor VariableConductorMatrix VariableConductorBranches
open VariableRamifiedSieve (Checks)
open VariableSeventeen (digits inverses matrix)
open VariableLocalRank (Layer packed)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 23) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 331) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 2069) := ⟨by decide⟩

variable {K : Type*} [Field K] [NumberField K] {z : K} {a b c u : ℤ}

def real11 : Certificate 11 5 where
  d := digits 3 1 103945
  inv := inverses 12392
  dual := matrix 90705442538
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem detection11 [IsCyclotomicExtension {11} ℚ K] : Detection 5 K :=
  unit_detection (by decide) (by decide) real11

theorem layers11 (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 5) :
    Nonempty (Layer 11 5 m) := by
  have : m = 1 ∨ m = 3 := by
    obtain ⟨i,hi⟩ := hm
    omega
  rcases this with rfl|rfl
  · apply packed 11 5 1 43232580 136313
      148116079743010687 <;> decide +kernel
  · apply packed 11 5 3 6017550 136313
      290525032777341499 <;> decide +kernel

theorem scale11 : (11:ZMod (5^2))^(2*1)*4^(5-1) = 1 := by decide +kernel

theorem checks11 : Checks 11 5 2 331 true ![123,159,200] := by decide +kernel

theorem equal11 [IsCMField K] [IsCyclotomicExtension {11} ℚ K] (hz : IsPrimitiveRoot z 11)
    (classes : NormClasses 5 K) (hab : IsCoprime a b) (he : a^11+b^11=c^5)
    (ram : ¬ (11:ℤ) ∣ a+b) (hs : a+b=u^5) (ha : (5:ℤ) ∣ a-b) : False := by
  apply rule_out_equal hz (q:=5) (k:=1) (ℓ:=331) (s:=![123,159,200])
    (by decide) (by decide) (by decide) classes detection11 _ checks11 hab he _ hs
  · exact ha
  · exact scale11
  · exact ram

#print axioms real11
#print axioms detection11
#print axioms layers11
#print axioms scale11
#print axioms checks11
#print axioms equal11

def real23 : Certificate 23 11 where
  d := digits 43 19 16817150476954685120947046593820737243
  inv := inverses 38434179409905
  dual := matrix 114442959024331877273970116194450486813197067183899967305563981869471699567220009990362875331629631094147
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem detection23 [IsCyclotomicExtension {23} ℚ K] : Detection 11 K :=
  unit_detection (by decide) (by decide) real23

theorem layers23 (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 11) :
    Nonempty (Layer 23 11 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by
    obtain ⟨i,hi⟩ := hm
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · apply packed 23 11 1 877522194385316247187860 883986126427816
      916146904672013700588137755904632657902850160220610745618425578536200838977023148873134582957841212546641098117971251806218532 <;> decide +kernel
  · apply packed 23 11 3 67614413128298105908608 883986126427816
      29594986952477111300051183584507732229919519741524277557979606851482398133222502964356198146269051566979493008606300248982422 <;> decide +kernel
  · apply packed 23 11 5 73491208892946134820288 883986126427816
      473645949645111516913134376723696852216481706517475027961761816746013243565522777855046347358957556780344002801860179039960336 <;> decide +kernel
  · apply packed 23 11 7 68431528440218701172448 883986126427816
      638930105465490830649843237237429213194659379128632559300353610418164356505629362878581996573691838794310437324634224754398191 <;> decide +kernel
  · apply packed 23 11 9 68909785380635111149248 883986126427816
      123966063300330029080660433389519893623203544409688844678699507008908666583066148803061784477168992545744992494007406914636914 <;> decide +kernel

theorem scale23 : (23:ZMod (11^2))^(2*3)*4^(11-1) = 1 := by decide +kernel

theorem checks23 : Checks 23 11 4 2069 true ![80,191,313] := by decide +kernel

theorem equal23 [IsCMField K] [IsCyclotomicExtension {23} ℚ K] (hz : IsPrimitiveRoot z 23)
    (classes : NormClasses 11 K) (hab : IsCoprime a b) (he : a^23+b^23=c^11)
    (ram : ¬ (23:ℤ) ∣ a+b) (hs : a+b=u^11) (ha : (11:ℤ) ∣ a-b) : False := by
  apply rule_out_equal hz (q:=11) (k:=3) (ℓ:=2069) (s:=![80,191,313])
    (by decide) (by decide) (by decide) classes detection23 _ checks23 hab he _ hs
  · exact ha
  · exact scale23
  · exact ram

#print axioms real23
#print axioms detection23
#print axioms layers23
#print axioms scale23
#print axioms checks23
#print axioms equal23

end
end Proofs.Beal.VariableConductorExamples
