module

public import Proofs.Beal.VariableOrbitCyclic
public import Proofs.Beal.VariableR301Centered
import Mathlib.Tactic

/-! # A single split-root calculation for each weight

Modulo 43 the full least-residue word at the seventh root 4 equals −1,
already modulo Y^43−1. The exponent of each factor is at most 42 and
its coefficient mass at most 43. After each multiplication reduction
in characteristic 43 keeps the packed vector below 43² in mass.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Cyclic
open VariableR301Centered VariableOrbitCyclic
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
set_option exponentiation.threshold 2000

private def B := 2^248

def block (m : ℕ) (i : Fin 6) (a : Fin 42) : Block :=
  ([(1,0),((43-4^(i.val+1)%43:ℕ),a.val+1)], weight m (i.val+1) (a.val+1))

private theorem check₇ : Check B 43 43 (table (block 7)) 42 := by decide +kernel
private theorem check₉ : Check B 43 43 (table (block 9)) 42 := by decide +kernel

variable {R : Type*} [CommRing R] (f : ZMod 43 →+* R)

private theorem translate (m : ℕ) (i : Fin 6) (a : Fin 42) (y : R) :
    eval y (block m i a) =
      (1-f 4^(i.val+1)*y^(a.val+1))^weight m (i.val+1) (a.val+1) := by
  have chk : ∀ j : Fin 6, ((43-4^(j.val+1)%43 : ℕ) : ZMod 43) = -(4^(j.val+1)) :=
    by decide +kernel
  have e := congrArg f (chk i)
  rw [map_natCast,map_neg,map_pow] at e
  simp only [eval,block,VariableOrbitProducts.value,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Int.cast_one,pow_zero,one_mul,Int.cast_natCast,add_zero,
    e,neg_mul,sub_eq_add_neg]

theorem vanish {m : ℕ} (hm : Good m) {y : R} (hy : y^43=1) :
    word m (f 4) y = f 42 := by
  have check : Check B 43 43 (table (block m)) 42 := by
    rcases hm with rfl|rfl
    · exact check₇
    · exact check₉
  have hq : ((43:ℕ):R)=0 := by rw [←map_natCast f,ZMod.natCast_self,map_zero]
  have eq := rectangle hq (by decide) (by decide) hy (block m) check
  simp_rw [translate f] at eq
  simpa only [word,product,Int.cast_ofNat,map_ofNat] using eq

#print axioms vanish
end Proofs.Beal.VariableR301Cyclic
