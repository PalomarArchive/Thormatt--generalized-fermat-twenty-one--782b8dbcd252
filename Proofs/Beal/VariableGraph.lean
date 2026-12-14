module

public import Proofs.Beal.VariableMumford
public import Proofs.Beal.VariableLocalization
import Mathlib.Tactic

/-! # The signed character of a graph after splitting its abscissas

The norm generator is normalized to be monic over the ground field.
After base change it is the product of the linear ordinate factors, with
all multiplicities. The leading signs cancel between the two evaluations.
-/

@[expose] public section
namespace Proofs.Beal.VariableGraph

open Polynomial VariableCover VariableMumford VariableLocalization
open scoped nonZeroDivisors
noncomputable section
variable {k : Type*} [Field k] {d : k} {N : ℕ}
local notation "ι" => algebraMap k[X] (Curve N d)

private theorem graph_mul (p q v : k[X]) (cv : p*q∣branchPolynomial N (-d)-v^2)
    (cop : IsCoprime p q ∨ IsCoprime p v) (two : (2:k)≠0) :
    mumfordIdeal N (-d) p v*mumfordIdeal N (-d) q v=mumfordIdeal N (-d) (p*q) v := by
  let I := mumfordIdeal N (-d) p v
  let J := mumfordIdeal N (-d) q v
  let H := mumfordIdeal N (-d) (p*q) v
  let D := VariableCover.ordinate N (-d)-ι v
  have pI : ι p∈I := Ideal.subset_span (Set.mem_insert _ _)
  have qJ : ι q∈J := Ideal.subset_span (Set.mem_insert _ _)
  have dI : D∈I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have dJ : D∈J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have dH : D∈H := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have pqH : ι (p*q)∈H := Ideal.subset_span (Set.mem_insert _ _)
  have pq : ι (p*q)∈I*J := by rw [map_mul]; exact Ideal.mul_mem_mul pI qJ
  apply le_antisymm
  · rw [mumfordIdeal,mumfordIdeal,Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro w (rfl|rfl|rfl|rfl)
    · exact map_mul ι p q ▸ pqH
    · exact H.mul_mem_left _ dH
    · exact H.mul_mem_right _ dH
    · exact H.mul_mem_left _ dH
  · apply Ideal.span_le.mpr
    rintro w (rfl|rfl)
    · exact pq
    have pd : ι p*D∈I*J := Ideal.mul_mem_mul pI dJ
    have scale {r s : k[X]} (one : r*p+s*q=1) : D=ι r*(ι p*D)+ι s*(D*ι q) := by
      have eq : ι r*ι p+ι s*ι q=1 := by simpa only [map_add,map_mul,map_one] using congrArg ι one
      linear_combination -D*eq
    rcases cop with ⟨r,s,one⟩|⟨r,s,one⟩
    · rw [show VariableCover.ordinate N (-d)-ι v=D from rfl,scale one]
      exact (I*J).add_mem ((I*J).mul_mem_left _ pd) ((I*J).mul_mem_left _ (Ideal.mul_mem_mul dI qJ))
    · obtain ⟨w,hw⟩ := cv
      have eq : D*(VariableCover.ordinate N (-d)+ι v)=ι (p*q)*ι w := by
        rw [show D=VariableCover.ordinate N (-d)-ι v from rfl,ordinate_sub_mul_add,hw,map_mul]
      have vd : ι (C (2:k))*(ι v*D)∈I*J := by
        have e : ι (C (2:k))*(ι v*D)=ι (p*q)*ι w-D*D := by
          simp only [map_ofNat]
          dsimp [D] at eq ⊢
          linear_combination eq
        rw [e]
        exact (I*J).sub_mem ((I*J).mul_mem_right _ pq) (Ideal.mul_mem_mul dI dJ)
      have hv : ι v*D∈I*J := by
        have e : ι (C (2:k)⁻¹)*ι (C (2:k))=1 := by rw [←map_mul,←map_mul,inv_mul_cancel₀ two,map_one,map_one]
        have m := (I*J).mul_mem_left (ι (C (2:k)⁻¹)) vd
        rwa [←mul_assoc,e,one_mul] at m
      have e : ι r*ι p+ι s*ι v=1 := by simpa only [map_add,map_mul,map_one] using congrArg ι one
      have m := (I*J).add_mem ((I*J).mul_mem_left (ι r) pd) ((I*J).mul_mem_left (ι s) hv)
      change D∈I*J
      convert m using 1
      linear_combination -D*e

theorem graph_map {l : Type*} [Field l] (i : k →+* l) {e : l} (h : i d=e) (u v : k[X]) :
    (graph N d u v).map (coverMap N i h) = graph N e (u.map i) (v.map i) := by
  rw [graph_span, graph_span, map_graph_span]

theorem graph_linear (a : k) (v : k[X]) (cv : a^N=(v.eval a)^2-d) :
    graph N d (X-C a) v=pointIdeal a (v.eval a) cv := by
  have cong := mumfordIdeal_congr (N:=N) (c:= -d) (v':=C (v.eval a)) (X_sub_C_dvd_sub_C_eval (p:=v) (a:=a))
  rw [graph,cong,←graph,graph_span,point_generators,map_sub]
  rw [show atX N d X=x N d from eval₂_X ..,show atX N d (C a)=constMap N d a from eval₂_C ..,
    show atX N d (C (v.eval a))=constMap N d (v.eval a) from eval₂_C ..]

def rootPoly (s : Multiset k) : k[X] := (s.map fun r => X-C r).prod
def ordinatePoly (s : Multiset k) (v : k[X]) : k[X] := (s.map fun r => X-C (v.eval r)).prod

private theorem graph_coprime (a : k) (q v : k[X]) (sm : Squarefree (branchPolynomial N (-d)))
    (cv : (X-C a)*q∣branchPolynomial N (-d)-v^2) : IsCoprime (X-C a) q ∨ IsCoprime (X-C a) v := by
  let P := X-C a
  have irr : Irreducible P := irreducible_X_sub_C a
  by_contra! both
  have pq : P∣q := (irr.isCoprime_or_dvd q).resolve_left both.1
  have pv : P∣v := (irr.isCoprime_or_dvd v).resolve_left both.2
  have sq : P*P∣branchPolynomial N (-d) := by
    have e := dvd_add ((mul_dvd_mul_left P pq).trans cv) (show P*P∣v^2 by rw [sq]; exact mul_dvd_mul pv pv)
    rwa [sub_add_cancel] at e
  exact irr.not_isUnit (sm P sq)

variable [NeZero N]

private theorem branchPolynomial_squarefree [CharZero k] {c : k} (hc : c ≠ 0) :
    Squarefree (branchPolynomial N c) :=
  (separable_X_pow_sub_C c (by exact_mod_cast (NeZero.ne N) : (N : k) ≠ 0) hc).squarefree


variable [IsDedekindDomain (Cover N d)]

/-- The norm on the ordinate line counts each abscissa with its multiplicity,
including collisions of ordinates and tangent divisors. -/
theorem split_norm [CharZero k] (dn : d≠0) (s : Multiset k) (v : k[X])
    (cv : rootPoly s ∣ branchPolynomial N (-d)-v^2) :
    Ideal.relNorm k[X] (graph N d (rootPoly s) v)=Ideal.span {ordinatePoly s v} := by
  induction s using Multiset.induction_on with
  | empty => simp [rootPoly,ordinatePoly,graph_span,Ideal.span_insert]
  | cons a s ih =>
    have c := cv
    simp only [rootPoly,Multiset.map_cons,Multiset.prod_cons] at c
    change (X-C a)*rootPoly s∣_ at c
    have first := (dvd_mul_right (X-C a) (rootPoly s)).trans c
    have tail := (dvd_mul_left (rootPoly s) (X-C a)).trans c
    have ev := eval_eq_zero_of_dvd_of_eval_eq_zero first (show Polynomial.eval a (X-C a)=0 from by simp)
    simp only [branchPolynomial,eval_sub,eval_pow,eval_X,eval_C] at ev
    have eq : a^N=(v.eval a)^2-d := by linear_combination ev
    have fact := graph_mul (X-C a) (rootPoly s) v c
      (graph_coprime a _ _ (branchPolynomial_squarefree (neg_ne_zero.mpr dn)) c) two_ne_zero
    have fact' := congrArg (Ideal.map (fromCurve N d)) fact
    rw [Ideal.map_mul] at fact'
    change graph N d (X-C a) v*graph N d (rootPoly s) v=graph N d ((X-C a)*rootPoly s) v at fact'
    rw [show rootPoly (a ::ₘ s)=(X-C a)*rootPoly s by simp [rootPoly]]
    rw [←fact',map_mul,graph_linear a v eq,pointNorm,ih tail,Ideal.span_singleton_mul_span_singleton]
    simp [ordinatePoly]

theorem ordinate_eval (s : Multiset k) (v : k[X]) (b : k) :
    (ordinatePoly s v).eval b=(-1:k)^s.card*(s.map fun a => v.eval a-b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [ordinatePoly]
  | cons r s ih =>
    rw [show ordinatePoly (r ::ₘ s) v=(X-C (v.eval r))*ordinatePoly s v by simp [ordinatePoly]]
    simp only [eval_mul,eval_sub,eval_X,eval_C,ih,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ]
    ring

variable (l : Type*) [Field l] [Algebra k l]
local notation "i" => algebraMap k l

omit [IsDedekindDomain (Cover N d)] [NeZero N] in
private theorem map_condition {u v : k[X]} (cv : u ∣ branchPolynomial N (-d)-v^2) :
    u.map i ∣ branchPolynomial N (-(i d)) - (v.map i)^2 := by
  simpa only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow, branchPolynomial,
    Polynomial.map_X, map_C, map_neg, Polynomial.map_neg] using map_dvd (mapRingHom i) cv

/-- The monic generator downstairs realizes the exact ordinate polynomial
over every splitting field. -/
theorem norm_polynomial [CharZero l] (dn : d ≠ 0) (u v : k[X]) (mon : u.Monic)
    (cv : u ∣ branchPolynomial N (-d)-v^2) (hs : (u.map i).Splits) :
    ∃ p : k[X], p ≠ 0 ∧ Ideal.relNorm k[X] (graph N d u v) = Ideal.span {p} ∧
      p.map i = ordinatePoly (u.map i).roots (v.map i) := by
  classical
  let p := normGenerator (graphIdeal N d u v)
  have nz : (p : k[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero p
  have span : Ideal.relNorm k[X] (graph N d u v) = Ideal.span {normalize (p : k[X])} := by
    rw [← show Ideal.span {(p : k[X])} = Ideal.relNorm k[X] (graph N d u v) from
      span_generator (graphIdeal N d u v)]
    exact Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize _)
  have hm := monic_normalize nz
  refine ⟨normalize (p : k[X]), hm.ne_zero, span, ?_⟩
  have hi : i d ≠ 0 := (map_ne_zero i).mpr dn
  let : IsDedekindDomain (Cover N (i d)) := cover_dedekind N hi
  have rootEq : rootPoly (u.map i).roots = u.map i :=
    (hs.eq_prod_roots_of_monic (mon.map i)).symm
  have norm := split_norm hi (u.map i).roots (v.map i) (by rw [rootEq]; exact map_condition l cv)
  rw [rootEq] at norm
  have eq := congrArg (Ideal.map (mapRingHom i)) span
  rw [ideal_norm_commutes N i (rfl : i d=i d), graph_map, norm, Ideal.map_span,
    Set.image_singleton] at eq
  have ord : (ordinatePoly (u.map i).roots (v.map i)).Monic :=
    monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  exact eq_of_monic_of_associated (hm.map i) ord
    (Ideal.span_singleton_eq_span_singleton.mp eq.symm)

omit [IsDedekindDomain (Cover N d)] [NeZero N] in
theorem root_condition (u v : k[X]) (mon : u.Monic)
    (cv : u ∣ branchPolynomial N (-d)-v^2) (cn : u.eval 0 ≠ 0)
    {a : l} (ha : a ∈ (u.map i).roots) :
    a ≠ 0 ∧ a^N = (v.map i).eval a ^ 2 - i d := by
  have root : (u.map i).eval a = 0 := (mem_roots (mon.map i).ne_zero).mp ha
  constructor
  · rintro rfl
    rw [← map_zero i, eval_map_apply] at root
    exact cn ((i).injective root)
  · have h := eval_eq_zero_of_dvd_of_eval_eq_zero (map_condition l cv) root
    simp only [branchPolynomial, eval_sub, eval_pow, eval_X, eval_C] at h
    linear_combination h

variable {T : Type*} [Field T] [Algebra k T] [Algebra T l] [IsScalarTower k T l]
variable [Fact (Irreducible (branchPoly d))]
local notation "j" => algebraMap T l

/-- A trivial signed class gives a q-th power of the product of the
ratios at all geometric points of the graph. -/
theorem signed_power [Fact (Odd N)] [CharZero l] (β : T) (hβ : β^2 = algebraMap k T d)
    (dn : d ≠ 0) (u v : k[X]) (mon : u.Monic)
    (cv : u ∣ branchPolynomial N (-d)-v^2) (cn : u.eval 0 ≠ 0)
    (hs : (u.map i).Splits)
    (trivial : signedCharacter N β hβ (ClassGroup.mk0 (graphIdeal N d u v)) = 1) :
    ∃ w : l, w^N =
      ((u.map i).roots.map (fun a => (v.map i).eval a - j β)).prod /
      ((u.map i).roots.map (fun a => (v.map i).eval a + j β)).prod := by
  obtain ⟨p,np,hp,ep⟩ := norm_polynomial l dn u v mon cv hs
  let q : k[X]⁰ := ⟨p, mem_nonZeroDivisors_of_ne_zero np⟩
  rw [signedCharacter, ElevenKummerHom.descendIdealHom_mk0] at trivial
  change QuotientGroup.mk' (powers N T) (signedSymbol β hβ (normGenerator (graphIdeal N d u v))) = 1 at trivial
  rw [signed_generator_eq β hβ (graphIdeal N d u v) q hp] at trivial
  obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff _).mp trivial
  change t^N = signedSymbol β hβ q at ht
  have ev (b : T) : j (evalRoot b p) =
      (-1:l)^(u.map i).roots.card * ((u.map i).roots.map (fun a => (v.map i).eval a - j b)).prod := by
    change j (p.eval₂ (algebraMap k T) b) = _
    rw [hom_eval₂, ← IsScalarTower.algebraMap_eq, ← eval_map, ep, ordinate_eval]
  have b2 : (j β)^2 = i d := by rw [← map_pow, hβ, ← IsScalarTower.algebraMap_apply]
  have plus : ((u.map i).roots.map (fun a => (v.map i).eval a - j β)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro z
    obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp z
    obtain ⟨nz, ae⟩ := root_condition l u v mon cv cn ha
    exact pow_ne_zero N nz (by rw [ae, sub_eq_zero.mp he, b2, sub_self])
  have free : ¬ branchPoly d ∣ p := by
    intro hd
    have zero := (branch_kernel β hβ p).mpr hd
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) plus)
      ((ev β).symm.trans (by rw [zero, map_zero]))
  refine ⟨j (t : T), ?_⟩
  rw [← map_pow, ← Units.val_pow_eq_pow_val, ht, signed_unramified β hβ q free, map_div₀]
  change j (evalRoot β p) / j (evalRoot (-β) p) = _
  rw [ev, ev, mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  simp only [map_neg, sub_neg_eq_add]

#print axioms split_norm
#print axioms norm_polynomial
#print axioms signed_power

end
end Proofs.Beal.VariableGraph
