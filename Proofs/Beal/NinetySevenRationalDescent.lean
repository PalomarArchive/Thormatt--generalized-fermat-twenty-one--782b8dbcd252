module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! # Rational factors of the signed exponent-97 equation -/

@[expose] public section
namespace Proofs.Beal.NinetySevenRationalDescent

/-- The integral complementary factor, defined even when the sum of the bases vanishes. -/
def cofactor (p : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range p, a^i * (-b)^(p-1-i)

theorem factor_sum {p : ℕ} (ho : Odd p) (a b : ℤ) :
    (a+b) * cofactor p a b = a^p + b^p := by
  rw [mul_comm]
  simpa [cofactor,ho.neg_pow] using geom_sum₂_mul a (-b) p

private theorem coprime_bases {p q : ℕ} (hp : p ≠ 0)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) : IsCoprime a b := by
  have hd : (Int.gcd a b : ℤ) ∣ c^q := by
    rw [← he]
    exact dvd_add ((Int.gcd_dvd_left a b).trans (dvd_pow_self _ hp))
      ((Int.gcd_dvd_right a b).trans (dvd_pow_self _ hp))
  have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_right.isUnit_of_dvd hd
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
      (show (Int.gcd a b : ℤ) ∣ ((1 : ℕ) : ℤ) from isUnit_iff_dvd_one.mp hu)))

private theorem cofactor_dvd {p : ℕ} {a b d : ℤ} (hs : d ∣ a+b) :
    d ∣ cofactor p a b ↔ d ∣ (p:ℤ)*a^(p-1) :=
  dvd_geom_sum₂_iff_of_dvd_sub' (by simpa using hs : d ∣ a - -b)

/-- Away from the exponent both rational factors are coprime signed fifth powers. -/
theorem unramified {p : ℕ} (odd : Odd p) {a b c : ℤ}
    (hab : IsCoprime a b) (hs : IsCoprime (a+b) (p:ℤ)) (he : a^p+b^p=c^5) :
    ∃ u v : ℤ, a+b=u^5 ∧ cofactor p a b=v^5 ∧ c=u*v ∧ IsCoprime u v := by
  have ha : IsCoprime (a+b) a := by simpa using hab.symm.mul_add_left_left 1
  have cop : IsCoprime (a+b) (cofactor p a b) := by
    apply isRelPrime_iff_isCoprime.mp
    intro d h₁ h₂
    exact (hs.mul_right ha.pow_right).isUnit_of_dvd' h₁ ((cofactor_dvd h₁).mp h₂)
  have prod := (factor_sum odd a b).trans he
  obtain ⟨⟨u,hu⟩,v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd cop (by decide : Odd 5) prod
  refine ⟨u,v,hu,hv,?_,?_⟩
  · apply (show Odd 5 by decide).pow_injective
    change c^5=(u*v)^5
    rw [mul_pow,←hu,←hv,prod]
  · rw [hu,hv] at cop
    exact (cop.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 5≠0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 5≠0))

/-- When the odd prime exponent divides the sum, it occurs once in the cofactor.
All the remaining factors are separated as signed fifth powers. -/
theorem ramified {p : ℕ} (prime : p.Prime) (odd : Odd p) {a b c : ℤ}
    (hab : IsCoprime a b) (hs : (p:ℤ) ∣ a+b) (he : a^p+b^p=c^5) :
    ∃ u v : ℤ, a+b=(p:ℤ)^4*u^5 ∧ cofactor p a b=(p:ℤ)*v^5 ∧
      c=(p:ℤ)*u*v ∧ IsCoprime ((p:ℤ)*(a+b)) v := by
  have hp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp prime
  have ha : IsCoprime (a+b) a := by simpa using hab.symm.mul_add_left_left 1
  have pa := ha.of_isCoprime_of_dvd_left hs
  have hsub : (p:ℤ) ∣ a - -b := by simpa using hs
  have mult : emultiplicity (p:ℤ) (cofactor p a b) = 1 :=
    emultiplicity_geom_sum₂_eq_one hp odd hsub (hp.coprime_iff_not_dvd.mp pa)
  obtain ⟨V,hV⟩ := (show (p:ℤ) ∣ cofactor p a b from dvd_geom_sum₂_self hsub)
  have copP : IsCoprime (p:ℤ) V := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨k,hk⟩
    apply not_pow_dvd_of_emultiplicity_lt (show emultiplicity (p:ℤ) (cofactor p a b) < (2:ℕ) by rw [mult]; decide)
    exact ⟨k,by rw [hV,hk]; ring⟩
  have copS : IsCoprime (a+b) V := by
    apply isRelPrime_iff_isCoprime.mp
    intro d hd hdiv
    have dq := (cofactor_dvd (p:=p) hd).mp (hdiv.trans (hV ▸ dvd_mul_left V (p:ℤ)))
    have da := (ha.of_isCoprime_of_dvd_left hd).pow_right (n:=p-1)
    exact copP.isUnit_of_dvd' (da.dvd_of_dvd_mul_right dq) hdiv
  have cop := copP.mul_left copS
  have prod : ((p:ℤ)*(a+b))*V=c^5 := by
    rw [← he, ←factor_sum odd, hV]
    ring
  obtain ⟨⟨z,hz⟩,v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd cop (by decide : Odd 5) prod
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow (show (p:ℤ) ∣ z^5 from ⟨a+b,hz.symm⟩)
  have sum : a+b=(p:ℤ)^4*u^5 := by
    apply mul_left_cancel₀ hp.ne_zero
    rw [hz,hu,mul_pow]
    ring
  refine ⟨u,v,sum,by rw [hV,hv],?_,cop.of_isCoprime_of_dvd_right (hv ▸ dvd_pow_self _ (by decide : 5≠0))⟩
  apply (show Odd 5 by decide).pow_injective
  change c^5=((p:ℤ)*u*v)^5
  rw [←prod,hz,hu,hv,mul_pow ((p:ℤ)*u) v]

/-- The two rational factorizations follow directly from the primitive integer equation. -/
theorem integer_factors {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^97+b^97=c^5) :
    IsCoprime a b ∧
    (if (97:ℤ) ∣ a+b then
      ∃ u v : ℤ, a+b=97^4*u^5 ∧ cofactor 97 a b=97*v^5 ∧ c=97*u*v ∧ IsCoprime (97*(a+b)) v
     else
      ∃ u v : ℤ, a+b=u^5 ∧ cofactor 97 a b=v^5 ∧ c=u*v ∧ IsCoprime u v) := by
  have hab := coprime_bases (by decide : 97≠0) hg he
  refine ⟨hab,?_⟩
  split_ifs with hs
  · exact ramified (p:=97) (by decide) (by decide) hab hs he
  · exact unramified (p:=97) (by decide) hab ((show Prime (97:ℤ) by norm_num).coprime_iff_not_dvd.mpr hs).symm he

set_option maxRecDepth 12000

private abbrev F := ZMod 2521
private abbrev G := ZMod 3491
private instance : Fact (Nat.Prime 2521) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3491) := ⟨by decide⟩

private def residueF (x : F) : Prop := x=0 ∨ x^504=1
private def residueG (x : G) : Prop := x=0 ∨ x^698=1

private instance (x : F) : Decidable (residueF x) := by unfold residueF; infer_instance
private instance (x : G) : Decidable (residueG x) := by unfold residueG; infer_instance

private theorem fifthF (x : F) : residueF (x^5) := by
  by_cases h : x=0
  · exact .inl (by simp [h])
  · exact .inr (by rw [←pow_mul]; exact ZMod.pow_card_sub_one_eq_one h)

private theorem fifthG (x : G) : residueG (x^5) := by
  by_cases h : x=0
  · exact .inl (by simp [h])
  · exact .inr (by rw [←pow_mul]; exact ZMod.pow_card_sub_one_eq_one h)

private theorem sum_residue {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1) (he : a^97+b^97=c^5) :
    residueF ((a:F)+b) := by
  have branch := (integer_factors hg he).2
  split_ifs at branch with h
  · obtain ⟨u,_,eqn,_⟩ := branch
    have eqn' : (a:F)+b=97^4*(u:F)^5 := by simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] using congrArg (fun x : ℤ => (x:F)) eqn
    rw [eqn']
    rcases fifthF (u:F) with hz|ho
    · exact .inl (by rw [hz,mul_zero])
    · exact .inr (by rw [mul_pow,ho,mul_one]; decide +kernel)
  · obtain ⟨u,_,eqn,_⟩ := branch
    have eqn' : (a:F)+b=(u:F)^5 := by simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] using congrArg (fun x : ℤ => (x:F)) eqn
    rw [eqn']
    exact fifthF _

/-- At 2521 the two rational congruences exclude the equal-base slope in both branches. -/
theorem different_at_2521 {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^97+b^97=c^5) : ¬ (2521:ℤ) ∣ a-b := by
  intro hd
  have eq : (a:F)=b := sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2521).mpr hd)
  have cop := (integer_factors hg he).1.map (Int.castRingHom F)
  have nz : (a:F)≠0 := by
    rintro h
    obtain ⟨x,y,xy⟩ := cop
    change x*(a:F)+y*(b:F)=1 at xy
    rw [←eq,h] at xy
    norm_num at xy
  have rhs : (a:F)^97+(b:F)^97=(c:F)^5 := by simpa only [Int.cast_add,Int.cast_pow] using congrArg (fun x : ℤ => (x:F)) he
  have s := sum_residue hg he
  have t := fifthF (c:F)
  rw [←rhs,←eq] at t
  rw [←eq] at s
  have test : ∀ x : F, x≠0 → residueF (x+x) → ¬residueF (x^97+x^97) := by decide +kernel
  exact test _ nz s t

private theorem no_axis {a b c u : G} (cop : IsCoprime a b)
    (eqn : a^97+b^97=c^5) (sum : a+b=97^4*u^5) : a≠0 := by
  rintro rfl
  simp only [zero_pow (by decide : 97≠0),zero_add] at sum eqn
  have hn : b≠0 := by rintro rfl; simp at cop
  have eq : b/97^4 = u^5 := by apply (div_eq_iff (by decide : (97:G)^4 ≠ 0)).mpr; rw [sum,mul_comm]
  have hb := fifthG c
  rw [←eqn] at hb
  have hu := fifthG u
  rw [←eq] at hu
  exact (show ∀ x : G, x≠0 → residueG (x^97) → ¬residueG (x/97^4) by decide +kernel) b hn hb hu

/-- In the ramified branch neither base can vanish modulo 3491. -/
theorem no_axis_at_3491 {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^97+b^97=c^5) (hs : (97:ℤ) ∣ a+b) : ¬ (3491:ℤ) ∣ a*b := by
  obtain ⟨cop,branch⟩ := integer_factors hg he
  rw [ite_eq_left hs] at branch
  obtain ⟨u,_,sum,_⟩ := branch
  have eq' : (a:G)^97+(b:G)^97=(c:G)^5 := by simpa only [Int.cast_add,Int.cast_pow] using congrArg (fun x : ℤ => (x:G)) he
  have sum' : (a:G)+(b:G)=97^4*(u:G)^5 := by simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] using congrArg (fun x : ℤ => (x:G)) sum
  have cop' := cop.map (Int.castRingHom G)
  have ha := no_axis (a:=(a:G)) (b:=(b:G)) cop' eq' sum'
  have hb := no_axis (a:=(b:G)) (b:=(a:G)) cop'.symm (by rw [add_comm]; exact eq') (by rw [add_comm]; exact sum')
  exact fun h => (mul_ne_zero ha hb) (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3491).mpr h)

end Proofs.Beal.NinetySevenRationalDescent
