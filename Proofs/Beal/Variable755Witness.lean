module

public import Proofs.Beal.Variable755Cubic
import Mathlib.Tactic

/-! # Two coprime factorizations of 2861⁵ in the tame integer ring

The arithmetic verifier works in the twelve coordinates
(1,u,v) times (1,w,w²,w³). Its correctness follows from the three
cubic identities and the fifth cyclotomic equation. The certificates
give both a complement and a Bézout identity for each factor.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Witness
open NumberField Variable755Field Variable755Cubic
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

abbrev T := ℤ × ℤ × ℤ
abbrev Q := T × T × T × T

section Coordinates
variable {R S : Type*} [CommRing R] [CommRing S]

def val (x y : R) (a : T) : R := a.1 + a.2.1*x + a.2.2*y

def eval (x y t : R) (a : Q) : R :=
  val x y a.1 + val x y a.2.1*t + val x y a.2.2.1*t^2 + val x y a.2.2.2*t^3

theorem map_eval (f : R →+* S) (x y t : R) (a : Q) :
    f (eval x y t a) = eval (f x) (f y) (f t) a := by
  simp only [eval,val,map_add,map_mul,map_pow,map_intCast]

structure Relations (x y t : R) : Prop where
  xx : x^2 = 33 + x - 3*y
  xy : x*y = -19 - 5*x - 2*y
  yy : y^2 = 36 + 3*x + 4*y
  cyc : t^4 + t^3 + t^2 + t + 1 = 0

private def mulT (a b : T) : T :=
  let s := a.2.1*b.2.2+a.2.2*b.2.1
  (a.1*b.1+33*a.2.1*b.2.1-19*s+36*a.2.2*b.2.2,
   a.1*b.2.1+a.2.1*b.1+a.2.1*b.2.1-5*s+3*a.2.2*b.2.2,
   a.1*b.2.2+a.2.2*b.1-3*a.2.1*b.2.1-2*s+4*a.2.2*b.2.2)

private def mulQ (a b : Q) : Q :=
  let t := mulT a.2.1 b.2.2.2 + mulT a.2.2.1 b.2.2.1 + mulT a.2.2.2 b.2.1
  (mulT a.1 b.1 + mulT a.2.2.1 b.2.2.2 + mulT a.2.2.2 b.2.2.1 - t,
   mulT a.1 b.2.1 + mulT a.2.1 b.1 + mulT a.2.2.2 b.2.2.2 - t,
   mulT a.1 b.2.2.1 + mulT a.2.1 b.2.1 + mulT a.2.2.1 b.1 - t,
   mulT a.1 b.2.2.2 + mulT a.2.1 b.2.2.1 + mulT a.2.2.1 b.2.1 + mulT a.2.2.2 b.1 - t)

variable {x y t : R}

theorem Relations.rotate (h : Relations x y t) : Relations y (-1-x-y) t := by
  refine ⟨?_,?_,?_,h.cyc⟩
  · linear_combination h.yy
  · linear_combination -h.xy - h.yy
  · linear_combination h.xx + 2*h.xy + h.yy

private theorem add (a b : T) : val x y (a+b) = val x y a + val x y b := by
  simp only [val,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

private theorem sub (a b : T) : val x y (a-b) = val x y a - val x y b := by
  simp only [val,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  ring

private theorem mul (h : Relations x y t) (a b : T) :
    val x y (mulT a b) = val x y a * val x y b := by
  simp only [val,mulT,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(a.2.1:R)*b.2.1*h.xx -
    ((a.2.1:R)*b.2.2+(a.2.2:R)*b.2.1)*h.xy - (a.2.2:R)*b.2.2*h.yy

private theorem eval_mul (h : Relations x y t) (a b : Q) :
    eval x y t (mulQ a b) = eval x y t a * eval x y t b := by
  have ht : t^5=1 := by linear_combination (t-1)*h.cyc
  simp only [eval,mulQ,add,sub,mul h]
  linear_combination
    -(val x y a.2.2.1 * val x y b.2.2.2 + val x y a.2.2.2 * val x y b.2.2.1 +
      t * val x y a.2.2.2 * val x y b.2.2.2)*ht -
    (val x y a.2.1 * val x y b.2.2.2 + val x y a.2.2.1 * val x y b.2.2.1 +
      val x y a.2.2.2 * val x y b.2.1)*h.cyc

private theorem eval_add (a b : Q) :
    eval x y t (a+b) = eval x y t a + eval x y t b := by
  simp only [eval,Prod.fst_add,Prod.snd_add,add]
  ring

def A : Q := ((-8,13,5),(-29,12,7),(8,3,-1),(6,3,0))

private def U : Q := (
  (-28242889033920489,-1633361226181391,-7011310053030755),
  (-3402704734717785,-600293986736158,-605007149430022),
  (-12112382251286627,-915612113792246,-2604276983185237),
  (-25648317179022531,-1740152396763089,-6367227050277638))

private def X : Q := (
  (-87590537547806022,-5513527205276321,-21201415472783498),
  (-16425856567776707,-510723553347296,-6459573545591830),
  (-28633821294904528,-1380882873880265,-7006228970064167),
  (-107457674348354794,-7225232926183090,-25712377328924916))

private def Y : Q := ((161,22,-10),(38,3,0),(36,18,4),(121,0,-16))

private theorem certificate (h : Relations x y t) :
    ∃ b : R, eval x y t A * b = 2861^5 ∧ IsCoprime (eval x y t A) b := by
  refine ⟨eval x y t U,?_,eval x y t X,eval x y t Y,?_⟩
  · rw [←eval_mul h,show mulQ A U = ((2861^5,0,0),0,0,0) by decide +kernel]
    norm_num [eval,val]
  · rw [←eval_mul h,←eval_mul h,←eval_add,
      show mulQ X A + mulQ Y U = ((1,0,0),0,0,0) by decide +kernel]
    norm_num [eval,val]

end Coordinates

def α : 𝓞 K := eval u v w A
def β : 𝓞 K := eval v (-1-u-v) w A

theorem relations : Relations u v w :=
  ⟨products.1,products.2.1,products.2.2,fifth⟩

theorem alpha : ∃ U : 𝓞 K, α*U = 2861^5 ∧ IsCoprime α U := certificate relations

theorem beta : ∃ U : 𝓞 K, β*U = 2861^5 ∧ IsCoprime β U := certificate relations.rotate

theorem fixed_a : J (algebraMap K E (α:K)) = algebraMap K E (α:K) := by
  change J.toRingHom (algebraMap K E (algebraMap (𝓞 K) K α)) =
    algebraMap K E (algebraMap (𝓞 K) K α)
  simp only [α,map_eval,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom, fixed_u,fixed_v,fixed_w]

theorem fixed_b : J (algebraMap K E (β:K)) = algebraMap K E (β:K) := by
  change J.toRingHom (algebraMap K E (algebraMap (𝓞 K) K β)) =
    algebraMap K E (algebraMap (𝓞 K) K β)
  simp only [β,map_eval,map_sub,map_neg,map_one,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,fixed_u,fixed_v,fixed_w]

#print axioms alpha
#print axioms beta
#print axioms fixed_a
#print axioms fixed_b
end
end Proofs.Beal.Variable755Witness
