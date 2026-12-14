module

public import Proofs.Beal.Variable1379Field
import Mathlib.Tactic

/-! # A quadratic period of conductor 197

Include zero among the squares modulo 197. The convolution of this set
with itself has multiplicities 49 + 1[square] + 49·1[zero]. Thus its
period u satisfies u² = u + 49. Packing the 9801 exponents in radix
16384 preserves every multiplicity.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Quadratic
open NumberField Variable1379Field
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

def H := (List.range 99).map (fun i => i*i%197)
def permute (a : ℕ) (xs : List ℕ) := xs.map (fun i => a*i%197)

def period {F : Type*} [CommRing F] (z : F) (xs : List ℕ) :=
  (xs.map (z^·)).sum

theorem map_period {F L : Type*} [CommRing F] [CommRing L] (f : F →+* L) (z : F)
    (xs : List ℕ) : f (period z xs) = period (f z) xs := by
  simp [period,map_list_sum,Function.comp_def]

private def pack (xs : List ℕ) : ℕ := (xs.map ((16384:ℕ)^·)).sum

private def same (a b : List ℕ) : Bool :=
  decide (a.length < 16384) && decide (b.length < 16384) && pack a == pack b

private def cross (a b : List ℕ) := a.flatMap (fun i => b.map (fun j => (i+j)%197))

private def copies (n : ℕ) (xs : List ℕ) := (List.replicate n xs).flatten

private theorem hh : same (cross H H)
    (H ++ copies 49 [0] ++ copies 49 (List.range 197)) := by decide +kernel

section Period
variable {F : Type*} [CommRing F] {z : F} {a b : List ℕ}

private def lower : List ℕ → List ℕ
  | [] => []
  | 0::xs => lower xs
  | (n+1)::xs => n::lower xs

private theorem step (xs : List ℕ) (z : F) :
    (lower xs).length ≤ xs.length ∧
    pack xs = xs.count 0 + 16384*pack (lower xs) ∧
    period z xs = ↑(xs.count 0) + z*period z (lower xs) := by
  induction xs with
  | nil => simp [lower,period,pack]
  | cons n xs ih =>
    obtain ⟨h,e,g⟩ := ih
    have count : (n::xs).count 0 = xs.count 0 + if n=0 then 1 else 0 := by
      simp [List.count_cons]
    rw [count,show pack (n::xs) = 16384^n + pack xs from rfl,
      show period z (n::xs) = z^n + period z xs from rfl,e,g]
    cases n with
    | zero =>
      rw [lower]
      refine ⟨by simp; omega,?_,?_⟩ <;> simp <;> ring
    | succ n =>
      rw [lower,show pack (n::lower xs) = 16384^n + pack (lower xs) from rfl,
        show period z (n::lower xs) = z^n + period z (lower xs) from rfl]
      refine ⟨by simpa using h,?_,?_⟩ <;> simp [pow_succ] <;> ring

private theorem equivalent (e : same a b) (z : F) : period z a = period z b := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  suffices aux : ∀ n : ℕ, ∀ a b : List ℕ, a.length < 16384 → b.length < 16384 →
      pack a = n → pack b = n → period z a = period z b from
    aux _ a b e.1.1 e.1.2 e.2 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb ea eb
    by_cases h : n=0
    · have nil (x : List ℕ) (hx : pack x = n) : x = [] := by
        cases x with
        | nil => rfl
        | cons m xs =>
          have ht : 0 < pack (m::xs) := Nat.add_pos_left (pow_pos (by decide : (0:ℕ)<16384) m) _
          omega
      rw [nil a ea,nil b eb]
    obtain ⟨la,pa,qa⟩ := step a z
    obtain ⟨lb,pb,qb⟩ := step b z
    have ca := List.count_le_length (a:=0) (l:=a)
    have cb := List.count_le_length (a:=0) (l:=b)
    rw [qa,qb,show a.count 0=b.count 0 by omega]
    rw [ih (pack (lower a)) (by omega) (lower a) (lower b) (by omega) (by omega) rfl (by omega)]

private theorem cat (x y : List ℕ) : period z (x++y) = period z x + period z y := by
  simp [period]

private theorem many (n : ℕ) (xs : List ℕ) : period z (copies n xs) = n * period z xs := by
  induction n with
  | zero => simp [period,copies]
  | succ n ih =>
    rw [copies,List.replicate_succ,List.flatten_cons,cat]
    change period z xs + period z (copies n xs) = _
    rw [ih,Nat.cast_succ,add_mul,one_mul,add_comm]

private theorem cross_val (hz : z^197=1) (a b : List ℕ) :
    period z (cross a b) = period z a * period z b := by
  have line (i : ℕ) :
      period z (b.map (fun j => (i+j)%197)) = z^i * period z b := by
    induction b with
    | nil => simp [period]
    | cons j b ih =>
      simp only [period,List.map_cons,List.sum_cons,
        ←pow_eq_pow_mod (i+j) hz,pow_add,mul_add] at ih ⊢
      rw [ih]
  induction a with
  | nil => simp [cross,period]
  | cons i a ih =>
    rw [cross,List.flatMap_cons,cat,line]
    change _ + period z (cross a b) = _
    rw [ih,show period z (i::a) = z^i + period z a from rfl,add_mul]

private theorem total [IsDomain F] (hz : IsPrimitiveRoot z 197) :
    period z (List.range 197) = 0 := by
  have eq (n : ℕ) : period z (List.range n) = ∑ i ∈ Finset.range n, z^i := by
    induction n with
    | zero => simp [period]
    | succ n ih => rw [List.range_succ,cat,ih,Finset.sum_range_succ]; simp [period]
  exact (eq _).trans (hz.geom_sum_eq_zero (by decide))

private theorem table [IsDomain F] (hz : IsPrimitiveRoot z 197) :
    period z H ^ 2 = period z H + 49 := by
  have h₁ := equivalent hh z
  have o : period z [0] = 1 := by simp [period]
  simp only [cat,many,cross_val hz.pow_eq_one,total hz,o,Nat.cast_ofNat] at h₁
  linear_combination h₁

private theorem move {n : ℕ} (hz : z^197=1) (e : same (permute n a) a) :
    period (z^n) a = period z a := by
  rw [←equivalent e z]
  simp only [period,permute,List.map_map,Function.comp_def,←pow_mul,
    ←pow_eq_pow_mod _ hz]

end Period

abbrev z := VariableAwayFields.z E h

theorem zroot : IsPrimitiveRoot z 197 := VariableAwayFields.z_primitive E h

def down (a : 𝓞 E) (ha : σ (a:E) = a) : 𝓞 K :=
  let x : K := ⟨a,(mem_base _).mpr ha⟩
  ⟨x,by change IsIntegral ℤ x; rw [←isIntegral_algebraMap_iff (B:=E)]; exact a.property⟩

private theorem fixed (xs : List ℕ) (ok : same (permute 1198 xs) xs) :
    σ (period zroot.toInteger xs : 𝓞 E) = (period zroot.toInteger xs : 𝓞 E) := by
  change σ (algebraMap (𝓞 E) E (period zroot.toInteger xs)) =
    algebraMap (𝓞 E) E (period zroot.toInteger xs)
  rw [map_period]
  change σ (period z xs) = period z xs
  have hz : z^1379=1 := by change z^(197*7)=1; rw [pow_mul,zroot.pow_eq_one,one_pow]
  change σ.toRingHom (period z xs) = period z xs
  rw [map_period]
  change period (σ z) xs = _
  rw [σ_pow hz]
  exact move zroot.pow_eq_one ok

theorem stable_u : σ (period zroot.toInteger H : 𝓞 E) = (period zroot.toInteger H : 𝓞 E) :=
  fixed H (by decide +kernel)

def u : 𝓞 K := down _ stable_u
def w : 𝓞 K := smallPrimitive.toInteger

theorem up_u : algebraMap K E (u:K) = period z H := map_period (algebraMap (𝓞 E) E) zroot.toInteger H
theorem up_w : algebraMap K E (w:K) = ζ^197 := rfl

theorem integral_u : algebraMap (𝓞 K) (𝓞 E) u = period (prim.toInteger^7) H := rfl
theorem integral_w : algebraMap (𝓞 K) (𝓞 E) w = prim.toInteger^197 := rfl

private theorem jfixed (xs : List ℕ) (ok : same (permute 196 xs) xs) :
    J (period z xs) = period z xs := by
  change J.toRingHom (period z xs) = _
  rw [map_period]
  change period (J z) xs = _
  have eq : J z = z^196 := by
    rw [VariableAwayFields.j_z E h zroot.pow_eq_one]
    symm
    exact eq_inv_of_mul_eq_one_left (by rw [←pow_succ]; exact zroot.pow_eq_one)
  rw [eq]
  exact move zroot.pow_eq_one ok

theorem fixed_u : J (algebraMap K E (u:K)) = algebraMap K E (u:K) := by
  rw [up_u]
  exact jfixed H (by decide +kernel)

theorem fixed_w : J (algebraMap K E (w:K)) = algebraMap K E (w:K) :=
  VariableAwayFields.j_xi E h (VariableAwayFields.xi_primitive E h).pow_eq_one

theorem quadratic : u^2 = u + 49 := by
  apply RingOfIntegers.coe_injective
  apply (algebraMap K E).injective
  simp only [map_pow,map_add,map_ofNat,up_u]
  exact table zroot

theorem seventh : w^6 + w^5 + w^4 + w^3 + w^2 + w + 1 = 0 := by
  have he := smallPrimitive.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at he
  unfold w
  linear_combination he

#print axioms quadratic
#print axioms fixed_u
#print axioms seventh
end
end Proofs.Beal.Variable1379Quadratic
