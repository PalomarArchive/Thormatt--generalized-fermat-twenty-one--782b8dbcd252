module

public import Proofs.Beal.VariableSplitShort
import Mathlib.Tactic

/-! # Evaluation of the mixed factors by a table of 42 residues

At the chosen place the cube of the root is the rational residue 8.
Each mixed factor is a sum of 196 scalar multiples of entries of one
row of the table. Only five of its six rows are needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Fast
open VariableR1379Pair VariableR1379Specialize VariableR1379Bernoulli VariableR1379Parity
open VariableSplitShort (inner mixed_short)
open Polynomial Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1024

def table (u b : ℕ) : Pair :=
  #[(0,0), (58,0), (116,0), (174,0), (35,0), (93,0), (151,0),
    (85,168), (85,168), (85,169), (84,169), (83,170), (84,169), (85,169),
    (0,0), (0,0), (1,1), (2,196), (0,0), (195,1), (196,196),
    (195,0), (195,0), (0,0), (2,0), (0,0), (2,0), (0,0),
    (0,0), (0,0), (2,196), (1,1), (0,0), (196,196), (195,1),
    (56,29), (56,29), (57,28), (56,28), (56,27), (56,28), (57,28)][7*u+b]!

private def innerSum (u b : ℕ) : ℕ → Pair
  | 0 => (0,0)
  | k+1 =>
    let a := b+197*k
    let prev := innerSum u b k
    if 7 ∣ a then prev else
      add prev (scale (395*a/1379) (VariableR1379Pair.pow root ((98*u*log7 a)%588)))

private theorem inner_eval (u b n : ℕ) :
    ev (innerSum u b n) = ∑ k ∈ range n, let a := b+197*k
      if 7 ∣ a then 0 else ((395*a/1379 : ℕ) : A) * ev root ^ ((98*u*log7 a)%588) := by
  induction n with
  | zero => rw [innerSum,ev_zero,range_zero,sum_empty]
  | succ k ih =>
    rw [innerSum,sum_range_succ]
    by_cases h : 7 ∣ b+197*k
    · simp only [h,ite_true,add_zero,ih]
    · simp only [h,ite_false,ev_add,ev_scale,ev_pow,ih]

theorem table_spec (u : Fin 6) (b : ℕ) :
    ev (table u.val (b%7)) = inner u.val (b%7) := by
  have ht : ∀ j : Fin 6, ∀ r : Fin 7, table j.val r.val = innerSum j.val r.val 7 := by
    decide +kernel
  have he : table u.val (b%7) = innerSum u.val (b%7) 7 := ht u ⟨b%7,by omega⟩
  rw [he,inner_eval]
  rfl

def power (v b : ℕ) := (8^((v*log197 b)%196))%197

private theorem rational (v b : ℕ) :
    (power v b : A) = ev root ^ ((3*v*log197 b)%588) := by
  have mod_eq : (3*v*log197 b)%588 = 3*((v*log197 b)%196) := by
    rw [mul_assoc,show 588 = 3*196 by decide,Nat.mul_mod_mul_left]
  have cube : ev root ^ 3 = (8:A) := by
    rw [←ev_pow]
    apply QuadraticAlgebra.ext <;> decide +kernel
  have hz : ((197:ℕ):A) = 0 := by apply QuadraticAlgebra.ext <;> decide
  have cut (m : ℕ) : ((m%197:ℕ) : A) = (m:A) := by
    have he := congrArg (Nat.cast : ℕ → A) (Nat.mod_add_div m 197)
    rwa [Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero] at he
  rw [mod_eq,pow_mul,cube,power,cut,Nat.cast_pow,Nat.cast_ofNat]

def shortSum (p : Parameter) : ℕ → Pair
  | 0 => (0,0)
  | b+1 =>
    let prev := shortSum p b
    if b = 0 then prev else
      add prev (scale (power p.2.val b) (table p.1.val (b%7)))

theorem short_eval (p : Parameter) (n : ℕ) :
    ev (shortSum p n) = ∑ b ∈ range n, if b=0 then 0 else
      inner p.1.val (b%7) * ev root ^ ((3*p.2.val*log197 b)%588) := by
  induction n with
  | zero => rw [shortSum,ev_zero,range_zero,sum_empty]
  | succ b ih =>
    rw [shortSum,sum_range_succ]
    by_cases h : b = 0
    · rw [ite_eq_left h,ite_eq_left h,ih,add_zero]
    · rw [ite_eq_right h,ite_eq_right h,ev_add,ih,ev_scale,table_spec,rational,mul_comm (ev root ^ _)]

def partialSum (i : Index) : ℕ → Pair
  | 0 => (0,0)
  | a+1 =>
    let p := pair i
    let prev := partialSum i a
    if a.Coprime (level p) then
      add prev (scale (weight i a) (VariableR1379Pair.pow root (exponent p a)))
    else prev

def term (i : Index) : Pair :=
  mul (VariableR1379Pair.pow root (offset i))
    (if level (pair i) = 1379 then shortSum (pair i) 197
     else partialSum i (level (pair i)))

private theorem ev_sum (i : Index) (n : ℕ) :
    ev (partialSum i n) =
      ∑ a ∈ range n, if a.Coprime (level (pair i)) then (weight i a:A) * ev root ^ exponent (pair i) a else 0 := by
  induction n with
  | zero => rw [partialSum,ev_zero,range_zero,sum_empty]
  | succ n ih =>
    rw [partialSum,sum_range_succ]
    by_cases h : n.Coprime (level (pair i))
    · rw [ite_eq_left h,ite_eq_left h,ev_add,ih,ev_scale,ev_pow]
    · rw [ite_eq_right h,ite_eq_right h,ih,add_zero]

theorem term_spec (i : Index) : ev (term i) = aeval (ev root) (factor i) := by
  rw [term,ev_mul,ev_pow]
  split
  · rename_i h
    rw [short_eval,mixed_short i h]
  · rw [ev_sum,evaluate]

def product : List Index → Pair
  | [] => (1,0)
  | i :: tail => mul (term i) (product tail)

def block (j : Fin 84) : List Index :=
  (List.finRange 7).map fun i => ⟨7*j.val+i.val,by omega⟩

def row (j : Fin 6) : List Index :=
  (List.finRange 98).map fun i => ⟨98*j.val+i.val,by omega⟩

private theorem ev_product (l : List Index) :
    ev (product l) = (l.map fun i => aeval (ev root) (factor i)).prod := by
  induction l with
  | nil => rw [product,ev_one,List.map_nil,List.prod_nil]
  | cons i l ih => rw [product,ev_mul,ih,List.map_cons,List.prod_cons,term_spec]


private theorem product_append (l r : List Index) :
    ev (product (l ++ r)) = ev (product l) * ev (product r) := by
  simp only [ev_product,List.map_append,List.prod_append]

private theorem block0 : product (block 0) = (105,0) := by decide +kernel
private theorem block1 : product (block 1) = (100,0) := by decide +kernel
private theorem block2 : product (block 2) = (189,0) := by decide +kernel
private theorem block3 : product (block 3) = (90,0) := by decide +kernel
private theorem block4 : product (block 4) = (61,0) := by decide +kernel
private theorem block5 : product (block 5) = (100,0) := by decide +kernel
private theorem block6 : product (block 6) = (60,0) := by decide +kernel
private theorem block7 : product (block 7) = (117,0) := by decide +kernel
private theorem block8 : product (block 8) = (38,0) := by decide +kernel
private theorem block9 : product (block 9) = (153,0) := by decide +kernel
private theorem block10 : product (block 10) = (174,0) := by decide +kernel
private theorem block11 : product (block 11) = (38,0) := by decide +kernel
private theorem block12 : product (block 12) = (189,0) := by decide +kernel
private theorem block13 : product (block 13) = (195,0) := by decide +kernel
private theorem block14 : product (block 14) = (51,26) := by decide +kernel
private theorem block15 : product (block 15) = (93,12) := by decide +kernel
private theorem block16 : product (block 16) = (173,53) := by decide +kernel
private theorem block17 : product (block 17) = (117,85) := by decide +kernel
private theorem block18 : product (block 18) = (121,14) := by decide +kernel
private theorem block19 : product (block 19) = (104,71) := by decide +kernel
private theorem block20 : product (block 20) = (117,67) := by decide +kernel
private theorem block21 : product (block 21) = (154,127) := by decide +kernel
private theorem block22 : product (block 22) = (154,24) := by decide +kernel
private theorem block23 : product (block 23) = (107,192) := by decide +kernel
private theorem block24 : product (block 24) = (11,0) := by decide +kernel
private theorem block25 : product (block 25) = (180,101) := by decide +kernel
private theorem block26 : product (block 26) = (13,32) := by decide +kernel
private theorem block27 : product (block 27) = (179,79) := by decide +kernel
private theorem block28 : product (block 28) = (139,195) := by decide +kernel
private theorem block29 : product (block 29) = (37,127) := by decide +kernel
private theorem block30 : product (block 30) = (132,118) := by decide +kernel
private theorem block31 : product (block 31) = (167,136) := by decide +kernel
private theorem block32 : product (block 32) = (109,129) := by decide +kernel
private theorem block33 : product (block 33) = (23,103) := by decide +kernel
private theorem block34 : product (block 34) = (132,155) := by decide +kernel
private theorem block35 : product (block 35) = (161,161) := by decide +kernel
private theorem block36 : product (block 36) = (57,52) := by decide +kernel
private theorem block37 : product (block 37) = (107,180) := by decide +kernel
private theorem block38 : product (block 38) = (22,87) := by decide +kernel
private theorem block39 : product (block 39) = (134,24) := by decide +kernel
private theorem block40 : product (block 40) = (59,6) := by decide +kernel
private theorem block41 : product (block 41) = (82,137) := by decide +kernel
private theorem block42 : product (block 42) = (178,0) := by decide +kernel
private theorem block43 : product (block 43) = (129,0) := by decide +kernel
private theorem block44 : product (block 44) = (104,0) := by decide +kernel
private theorem block45 : product (block 45) = (191,0) := by decide +kernel
private theorem block46 : product (block 46) = (14,0) := by decide +kernel
private theorem block47 : product (block 47) = (22,0) := by decide +kernel
private theorem block48 : product (block 48) = (87,0) := by decide +kernel
private theorem block49 : product (block 49) = (147,0) := by decide +kernel
private theorem block50 : product (block 50) = (56,0) := by decide +kernel
private theorem block51 : product (block 51) = (135,0) := by decide +kernel
private theorem block52 : product (block 52) = (113,0) := by decide +kernel
private theorem block53 : product (block 53) = (110,0) := by decide +kernel
private theorem block54 : product (block 54) = (40,0) := by decide +kernel
private theorem block55 : product (block 55) = (72,0) := by decide +kernel
private theorem block56 : product (block 56) = (137,2) := by decide +kernel
private theorem block57 : product (block 57) = (164,70) := by decide +kernel
private theorem block58 : product (block 58) = (53,79) := by decide +kernel
private theorem block59 : product (block 59) = (106,61) := by decide +kernel
private theorem block60 : product (block 60) = (41,68) := by decide +kernel
private theorem block61 : product (block 61) = (126,94) := by decide +kernel
private theorem block62 : product (block 62) = (90,42) := by decide +kernel
private theorem block63 : product (block 63) = (125,36) := by decide +kernel
private theorem block64 : product (block 64) = (109,145) := by decide +kernel
private theorem block65 : product (block 65) = (90,17) := by decide +kernel
private theorem block66 : product (block 66) = (109,110) := by decide +kernel
private theorem block67 : product (block 67) = (158,173) := by decide +kernel
private theorem block68 : product (block 68) = (65,191) := by decide +kernel
private theorem block69 : product (block 69) = (22,60) := by decide +kernel
private theorem block70 : product (block 70) = (77,171) := by decide +kernel
private theorem block71 : product (block 71) = (105,185) := by decide +kernel
private theorem block72 : product (block 72) = (29,144) := by decide +kernel
private theorem block73 : product (block 73) = (5,112) := by decide +kernel
private theorem block74 : product (block 74) = (135,183) := by decide +kernel
private theorem block75 : product (block 75) = (175,126) := by decide +kernel
private theorem block76 : product (block 76) = (184,130) := by decide +kernel
private theorem block77 : product (block 77) = (84,70) := by decide +kernel
private theorem block78 : product (block 78) = (178,173) := by decide +kernel
private theorem block79 : product (block 79) = (102,5) := by decide +kernel
private theorem block80 : product (block 80) = (11,0) := by decide +kernel
private theorem block81 : product (block 81) = (84,96) := by decide +kernel
private theorem block82 : product (block 82) = (45,165) := by decide +kernel
private theorem block83 : product (block 83) = (61,118) := by decide +kernel

private theorem row0 : ev (product (row 0)) = ev (103,0) := by
  have he : row 0 = block 0 ++ block 1 ++ block 2 ++ block 3 ++ block 4 ++ block 5 ++ block 6 ++ block 7 ++ block 8 ++ block 9 ++ block 10 ++ block 11 ++ block 12 ++ block 13 := by decide +kernel
  rw [he]
  simp only [product_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13]
  simp only [←ev_mul]
  apply congrArg ev
  decide +kernel

private theorem row1 : ev (product (row 1)) = ev (26,191) := by
  have he : row 1 = block 14 ++ block 15 ++ block 16 ++ block 17 ++ block 18 ++ block 19 ++ block 20 ++ block 21 ++ block 22 ++ block 23 ++ block 24 ++ block 25 ++ block 26 ++ block 27 := by decide +kernel
  rw [he]
  simp only [product_append,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27]
  simp only [←ev_mul]
  apply congrArg ev
  decide +kernel

private theorem row2 : ev (product (row 2)) = ev (142,132) := by
  have he : row 2 = block 28 ++ block 29 ++ block 30 ++ block 31 ++ block 32 ++ block 33 ++ block 34 ++ block 35 ++ block 36 ++ block 37 ++ block 38 ++ block 39 ++ block 40 ++ block 41 := by decide +kernel
  rw [he]
  simp only [product_append,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41]
  simp only [←ev_mul]
  apply congrArg ev
  decide +kernel

private theorem row3 : ev (product (row 3)) = ev (127,0) := by
  have he : row 3 = block 42 ++ block 43 ++ block 44 ++ block 45 ++ block 46 ++ block 47 ++ block 48 ++ block 49 ++ block 50 ++ block 51 ++ block 52 ++ block 53 ++ block 54 ++ block 55 := by decide +kernel
  rw [he]
  simp only [product_append,block42,block43,block44,block45,block46,block47,block48,block49,block50,block51,block52,block53,block54,block55]
  simp only [←ev_mul]
  apply congrArg ev
  decide +kernel

private theorem row4 : ev (product (row 4)) = ev (77,65) := by
  have he : row 4 = block 56 ++ block 57 ++ block 58 ++ block 59 ++ block 60 ++ block 61 ++ block 62 ++ block 63 ++ block 64 ++ block 65 ++ block 66 ++ block 67 ++ block 68 ++ block 69 := by decide +kernel
  rw [he]
  simp only [product_append,block56,block57,block58,block59,block60,block61,block62,block63,block64,block65,block66,block67,block68,block69]
  simp only [←ev_mul]
  apply congrArg ev
  decide +kernel

private theorem row5 : ev (product (row 5)) = ev (20,6) := by
  have he : row 5 = block 70 ++ block 71 ++ block 72 ++ block 73 ++ block 74 ++ block 75 ++ block 76 ++ block 77 ++ block 78 ++ block 79 ++ block 80 ++ block 81 ++ block 82 ++ block 83 := by decide +kernel
  rw [he]
  simp only [product_append,block70,block71,block72,block73,block74,block75,block76,block77,block78,block79,block80,block81,block82,block83]
  simp only [←ev_mul]
  apply congrArg ev
  decide +kernel

theorem total : aeval (ev root) num = (70:A) := by
  have he : List.finRange 588 = row 0 ++ row 1 ++ row 2 ++ row 3 ++ row 4 ++ row 5 :=
    by decide +kernel
  rw [num,map_prod,← List.toFinset_finRange,List.prod_toFinset _ (List.nodup_finRange _), he]
  simp only [List.map_append, List.prod_append,←ev_product,row0,row1,row2,row3,row4,row5]
  simp only [← ev_mul]
  apply QuadraticAlgebra.ext <;> decide +kernel

theorem nonzero : aeval (ev root) num ^ 2 ≠ 0 := by
  rw [total]
  intro h
  have h' := congrArg QuadraticAlgebra.re h
  exact (by decide +kernel : QuadraticAlgebra.re ((70:A)^2) ≠ QuadraticAlgebra.re (0:A)) h'

#print axioms total
#print axioms nonzero
#print axioms table_spec
#print axioms term_spec
end Proofs.Beal.VariableR1379Fast
