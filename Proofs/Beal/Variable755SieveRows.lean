module

public import Proofs.Beal.Variable755Words
public import Proofs.Beal.Variable755Sieve
import Mathlib.Tactic

/-! # Symbols of the circular units at ten conjugate traces

Each row records the discrete logarithms to base 534 of the 302nd
powers of the 74 circular units. The digits are packed in radix five.
The certificate checks the defining ratio for every unit separately.
-/

@[expose] public section
namespace Proofs.Beal.Variable755SieveRows
open VariableUnits Variable755KernelData Variable755Sieve

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def root (l : I) : L := 3^(l.val+1)

def digits (l : I) : Word 151 5 := unpack (![
    1205728142213289042901194952508284335299776151758008,
    2836381899556713855675362771831600614917617478315122,
    4307108107621112277967811120284094635470886634711906,
    3752907506049607186826216207044354576115791615014012,
    4939064160774790396052274603069075037889908230238339,
    4418326422441586721996791731968248643177707087641015,
    464426285812623011626246601689277711840623277975431,
    3194726210781076849332533399530919697592306452799703,
    4571005295775310376415924294117586653335911465713643,
    1802263614291040866133377290547674288277645518876914] l)

theorem traces : ∀ l : I, root l ^ 151 = 1 ∧ root l ≠ 1 ∧
    2-(root l + root l ^ 150) = D l ∧ D l ≠ 0 := by decide +kernel

theorem ratios : ∀ l : I, ∀ d : J 151,
    (2 - (root l ^ (d.val+2) + (root l^150)^(d.val+2)))^302 =
      D l^302 * (534:L)^(digits l d).val := by decide +kernel

private theorem sums : ∀ l : I,
    (∑ d, digits l d) = 4 ∧ (∑ d, digits l d * K1 d) = C₁ l ∧
    (∑ d, digits l d * K2 d) = C₂ l ∧ (∑ d, digits l d * Jord d) = C₃ l := by
  simp only [←List.sum_ofFn]
  decide +kernel

private theorem dot (k i j t : V) (l : I) :
    (∑ d, digits l d * comb k i j t d) = 4*k+C₁ l*i+C₂ l*j+C₃ l*t := by
  obtain ⟨h0,h1,h2,h3⟩ := sums l
  simp only [comb,mul_add,Finset.sum_add_distrib]
  rw [←h0,←h1,←h2,←h3]
  simp only [Finset.sum_mul]
  simp only [mul_comm i,mul_comm j,mul_comm t,mul_assoc]

theorem symbol (k i j t : V) (l : I) (s : J 151 → L)
    (hs : ∀ d, s d ^ 302 = (534:L)^(digits l d).val) :
    (∏ d, s d ^ (comb k i j t d).val)^302 = sym k i j t l := by
  have hs' (d : J 151) :
      (s d ^ (comb k i j t d).val)^302 = (534:L)^((digits l d).val*(comb k i j t d).val) := by
    rw [pow_right_comm,hs,pow_mul]
  rw [←Finset.prod_pow]
  simp only [hs',Finset.prod_pow_eq_pow_sum]
  have e : ((∑ d, (digits l d).val*(comb k i j t d).val : ℕ) : V) =
      4*k+C₁ l*i+C₂ l*j+C₃ l*t := by
    simp only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,dot]
  rw [sym,←e,ZMod.val_natCast,←pow_eq_pow_mod _ (by decide : (534:L)^5 = 1)]

#print axioms ratios
#print axioms symbol

end Proofs.Beal.Variable755SieveRows
