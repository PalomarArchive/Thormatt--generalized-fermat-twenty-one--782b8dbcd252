module

public import Proofs.Beal.VariableSplitSymbolJetLift
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! # A projected symbol on Laurent lifts

Each nonzero Laurent expression carries its integer exponent and a
logarithmic jet of its unit part. For two pairs adding to one, agreement
of the exponent and agreement modulo the disk relation in each entry
give equality of the projected symbols modulo p².
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetSymbol
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolVariation
open VariableSplitSymbolJetProject VariableSplitSymbolJetLog VariableSplitSymbolJetLift
open PowerSeries
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

abbrev L := FractionRing S
abbrev inc : S →+* L := algebraMap S L

theorem inj : Function.Injective inc := IsFractionRing.injective S L

theorem t_ne : inc X ≠ 0 := (map_ne_zero_iff inc inj).mpr X_ne_zero

structure Entry (p h N : ℕ) where
  v : ℤ
  a : S
  f : S
  logs : Logs p h N a f

variable {p h m N : ℕ}

namespace Entry
def val (x : Entry p h N) : L := (inc X)^x.v * inc x.a

def Same (x y : Entry p h N) : Prop := y.v = x.v ∧ Relative p h N (y.a-x.a)

theorem nz (x : Entry p h N) : x.val ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ t_ne) ((map_ne_zero_iff inc inj).mpr x.logs.nz)

variable [Fact p.Prime]

instance : Mul (Entry p h N) :=
  ⟨fun x y => ⟨x.v+y.v,x.a*y.a,x.f+y.f,x.logs.mul y.logs⟩⟩

instance : Div (Entry p h N) :=
  ⟨fun x y => ⟨x.v-y.v,x.a*y.a⁻¹,x.f+ -y.f,x.logs.mul y.logs.inv⟩⟩

theorem val_mul (x y : Entry p h N) : (x*y).val = x.val*y.val := by
  change (inc X)^(x.v+y.v) * inc (x.a*y.a) = _
  rw [zpow_add₀ t_ne,map_mul,mul_mul_mul_comm,val,val]

theorem val_div (x y : Entry p h N) : (x/y).val = x.val/y.val := by
  have inv : inc (y.a⁻¹) = (inc y.a)⁻¹ := by
    rw [←mul_eq_one_iff_eq_inv₀ ((map_ne_zero_iff inc inj).mpr y.logs.nz),
      ←map_mul,PowerSeries.inv_mul_cancel _ y.logs.ne,map_one]
  change (inc X)^(x.v-y.v) * inc (x.a*y.a⁻¹) = _
  rw [zpow_sub₀ t_ne,map_mul,inv,←div_eq_mul_inv,div_mul_div_comm,val,val]
end Entry

def symbol (m : ℕ) (x y : Entry p h N) : ℚ := digit p h m x.v y.v x.f y.f

theorem integral_symbol (j : Window p h m N) (x y : Entry p h N) :
    At p 0 (symbol m x y) := by
  have : Fact p.Prime := ⟨j.prime⟩
  exact digit_integral j _ _ x.logs.derivative y.logs.derivative
    ((x.logs.zero j).mono (by decide)) ((y.logs.zero j).mono (by decide))

private theorem D_X (n : ℕ) : D (X^n) = (X:S)^n*n := by
  induction n with
  | zero => rw [pow_zero,D,derivative_one,Nat.cast_zero,mul_zero,mul_zero]
  | succ n ih =>
    rw [pow_succ,D_mul,ih,D,derivative_X,Nat.cast_succ]
    ring

private theorem D_unit (x : Entry p h N) {j n : ℕ} (e : (j : ℤ) = x.v+n) :
    D (X^j*x.a) = X^j*x.a*(D x.f+(x.v:S)+(n:S)) := by
  have ee : (j:S) = (x.v:S) + n := by rw [←Int.cast_natCast (R:=S) j,e,Int.cast_add,Int.cast_natCast]
  rw [D_mul,D_X,ee,←x.logs.deriv]
  ring

private theorem clear (x y : Entry p h N) (sum : x.val+y.val=1)
    {j k n : ℕ} (ex : (j:ℤ) = x.v+n) (ey : (k:ℤ) = y.v+n) :
    X^j*x.a + X^k*y.a = (X:S)^n := by
  apply inj
  rw [map_add,map_mul,map_mul,map_pow,map_pow,map_pow,
    ←zpow_natCast (inc X) j,←zpow_natCast (inc X) k,ex,ey,zpow_add₀ t_ne,
    zpow_add₀ t_ne,zpow_natCast,mul_right_comm,mul_right_comm _ ((inc X)^n),
    ←add_mul]
  change (x.val+y.val)*(inc X)^n = _
  rw [sum,one_mul]

private theorem compat (x y x' y' : Entry p h N)
    (a : x.val+y.val=1) (b : x'.val+y'.val=1) (ex : x'.v=x.v) (ey : y'.v=y.v)
    {F G : S} (fx : x'.a = x.a*(1+F)) (fy : y'.a = y.a*(1+G)) :
    Compatible x.v y.v x.f y.f F G := by
  let n := (-x.v).toNat + (-y.v).toNat
  let j := (x.v+n).toNat
  let k := (y.v+n).toNat
  have ej : (j:ℤ) = x.v+n := by unfold j n; omega
  have ek : (k:ℤ) = y.v+n := by unfold k n; omega
  have u := clear x y a ej ek
  have v := clear x' y' b (ex ▸ ej : (j:ℤ) = x'.v+n) (ey ▸ ek : (k:ℤ) = y'.v+n)
  rw [fx,fy] at v
  have z : X^j*x.a*F + X^k*y.a*G = 0 := by linear_combination v-u
  apply compatibility (mul_ne_zero (pow_ne_zero k X_ne_zero) y.logs.nz) (A:=X^j*x.a) _ z
  · have dv := congrArg D z
    rw [D_add,D_mul,D_mul (X^k*y.a),D_unit x ej,D_unit y ek,show D 0 = 0 by rw [D,map_zero,mul_zero]] at dv
    linear_combination dv - (n:S)*z
  · have du := congrArg D u
    rw [D_add,D_unit x ej,D_unit y ek,D_X] at du
    linear_combination du - (n:S)*u

/-- Lifts of each entry can be changed independently as long as both
pairs add to one and the unit parts satisfy the finite jet relation. -/
theorem same (j : Window p h m N) {x y x' y' : Entry p h N}
    (a : x.val+y.val=1) (b : x'.val+y'.val=1) (ex : x.Same x') (ey : y.Same y') :
    At p 2 (symbol m x' y' - symbol m x y) := by
  obtain ⟨F,fx,rx,cx⟩ := changes j x.logs x'.logs ex.2
  obtain ⟨G,fy,ry,cy⟩ := changes j y.logs y'.logs ey.2
  rw [symbol,symbol,ex.1,ey.1]
  exact invariant j cx cy (compat x y x' y' a b ex.1 ey.1 fx fy) rx ry

#print axioms Entry.val_mul
#print axioms Entry.val_div
#print axioms integral_symbol
#print axioms same
end
end Proofs.Beal.VariableSplitSymbolJetSymbol
