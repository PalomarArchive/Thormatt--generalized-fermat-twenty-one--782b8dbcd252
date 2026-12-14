module

public import Proofs.Beal.Variable1379Words
public import Proofs.Beal.Variable1379Sieve
import Mathlib.Tactic

/-! # Symbols of the circular units at eight conjugate traces

Each row records the discrete logarithms to base 3025 of the 3940th
powers of the 97 circular units. The digits are packed in radix seven.
The certificate checks the defining ratio for every unit separately.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379SieveRows
open VariableUnits Variable1379KernelData Variable1379Sieve

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4000
set_option maxRecDepth 12000

def root (l : I) : L := 191^(![1,6,14,19,33,77,2,3] l : ℕ)

def digits (l : I) : Word 197 7 := unpack (![
    211018427439932159528765583061898582310011060312075813300865245767057320410481096,
    7102193769008480977947598735241454554482927373645177274820269017624884187536507071,
    2431381654423761037207086761878171870875822662099723237443178834249748183785805065,
    4297877271353892839677209015898515455119186736151388938939722646087066468852783237,
    2537834389267333238399708114496459996210132992147651369924278164689872831460790530,
    6085227519288659323974926224904535007503259109447926014771514647974514223485981537,
    9175507232955544459563211884385574023525929721157358637021842356903715409358139717,
    4026037578680746897520452516527907005006445289541536430932339485146014633474547398] l)

theorem traces : ∀ l : I, root l ^ 197 = 1 ∧ root l ≠ 1 ∧
    2-(root l + root l ^ 196) = D l ∧ D l ≠ 0 := by decide +kernel

theorem ratios : ∀ l : I, ∀ d : J 197,
    (2 - (root l ^ (d.val+2) + (root l^196)^(d.val+2)))^3940 =
      D l^3940 * (3025:L)^(digits l d).val := by decide +kernel

private theorem sums : ∀ l : I,
    (∑ d, digits l d) = 5 ∧ (∑ d, digits l d * K1 d) = C₁ l ∧
    (∑ d, digits l d * Jord d) = C₂ l := by
  simp only [←List.sum_ofFn]
  decide +kernel

private theorem dot (k i t : V) (l : I) :
    (∑ d, digits l d * comb k i t d) = 5*k+C₁ l*i+C₂ l*t := by
  obtain ⟨h0,h1,h2⟩ := sums l
  simp only [comb,mul_add,Finset.sum_add_distrib]
  rw [←h0,←h1,←h2]
  simp only [Finset.sum_mul]
  simp only [mul_comm i,mul_comm t,mul_assoc]

theorem symbol (k i t : V) (l : I) (s : J 197 → L)
    (hs : ∀ d, s d ^ 3940 = (3025:L)^(digits l d).val) :
    (∏ d, s d ^ (comb k i t d).val)^3940 = sym k i t l := by
  have hs' (d : J 197) :
      (s d ^ (comb k i t d).val)^3940 = (3025:L)^((digits l d).val*(comb k i t d).val) := by
    rw [pow_right_comm,hs,pow_mul]
  rw [←Finset.prod_pow]
  simp only [hs',Finset.prod_pow_eq_pow_sum]
  have e : ((∑ d, (digits l d).val*(comb k i t d).val : ℕ) : V) =
      5*k+C₁ l*i+C₂ l*t := by
    simp only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,dot]
  rw [sym,←e,ZMod.val_natCast,←pow_eq_pow_mod _ (by decide : (3025:L)^7 = 1)]

#print axioms ratios
#print axioms symbol

end Proofs.Beal.Variable1379SieveRows
