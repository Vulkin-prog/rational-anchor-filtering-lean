module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An integer proof of the rational coverage certificate

Instead of applying Minkowski to a sheared hexagon, place lattice rows
inside two closed strips. The residues of their points must collide.
Working with D rows yields a primitive denominator strictly below D.
The estimate also works for clipped, possibly empty rows.
-/

open Finset
namespace RationalAnchors

private def gap (m j : ℕ) := (m - j) + (j - m)

private theorem sum_gap (D : ℕ) :
    ∑ j ∈ range D, gap (D / 2) j = D / 2 * (D - D / 2) := by
  let m := D / 2
  let n := D - m
  have split : m + n = D := by unfold n m; omega
  have hn : n = m ∨ n = m + 1 := by unfold n m; omega
  change ∑ j ∈ range D, gap m j = m * n
  rw [← split, sum_range_add]
  have left : ∑ j ∈ range m, gap m j = (∑ j ∈ range m, j) + m := by
    rw [← sum_range_reflect (gap m) m]
    calc
      _ = ∑ j ∈ range m, (j + 1) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        unfold gap
        omega
      _ = _ := by simp [sum_add_distrib]
  have right : ∑ j ∈ range n, gap m (m+j) = ∑ j ∈ range n, j := by
    apply sum_congr rfl
    intro j _
    unfold gap
    omega
  rw [left, right]
  have aux : (∑ j ∈ range m, j) * 2 + m = m * m := by
    rw [sum_range_id_mul_two]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  rcases hn with h | h
  · rw [h]; omega
  · rw [h, sum_range_succ, Nat.mul_add, Nat.mul_one]; omega

private abbrev Point := (_j : ℕ) × ℕ
private def grid (D H B : ℕ) : Finset Point :=
  (range D).sigma fun j => range (B + 1 - H * gap (D / 2) j)

private def numeral (D H : ℕ) (u : Point) : ℕ := H * (D / 2 - u.1) + u.2

private theorem grid_large (D H B p : ℕ)
    (h : p + H * (D / 2 * (D - D / 2)) < D * (B + 1)) :
    p < #(grid D H B) := by
  have hc : D * (B + 1) ≤ #(grid D H B) + H * (D / 2 * (D - D / 2)) := by
    unfold grid
    rw [card_sigma, ← sum_gap, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _j ∈ range D, (B + 1) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        rw [card_range]
        omega
  omega

private theorem grid_bounds {D H B : ℕ} {u : Point} (hu : u ∈ grid D H B) :
    u.1 < D ∧ numeral D H u ≤ B ∧
    H * (D/2) ≤ numeral D H u + H * u.1 ∧
    numeral D H u + H * u.1 ≤ H * (D/2) + B := by
  simp only [grid, mem_sigma, mem_range, gap] at hu
  unfold numeral
  have eq : H * (D / 2 - u.1) + H * u.1 = H * (D/2) + H * (u.1 - D / 2) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    omega
  rw [Nat.mul_add] at hu
  omega

private def residue (D H p : ℕ) (x : ℤ) (u : Point) : ℕ :=
  (((numeral D H u : ℤ) - (u.1 : ℤ) * x) % (p : ℤ)).toNat

private theorem collision {D H B p : ℕ} (hp : 0 < (p : ℤ)) (hB : B < p)
    (h : p + H * (D / 2 * (D - D / 2)) < D * (B + 1)) (x : ℤ) :
    ∃ u ∈ grid D H B, ∃ v ∈ grid D H B, v.1 < u.1 ∧
      (numeral D H u : ℤ) - (u.1 : ℤ) * x ≡
      (numeral D H v : ℤ) - (v.1 : ℤ) * x [ZMOD p] := by
  have hm : Set.MapsTo (residue D H p x) (↑(grid D H B)) (↑(range p)) := by
    intro u _
    apply mem_range.mpr
    unfold residue
    have := Int.emod_lt_of_pos ((numeral D H u : ℤ) - (u.1 : ℤ)*x) hp
    omega
  have hc : #(range p) < #(grid D H B) := by rw [card_range]; exact grid_large D H B p h
  obtain ⟨u, hu, v, hv, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have he' : (numeral D H u : ℤ) - (u.1 : ℤ)*x ≡
      (numeral D H v : ℤ) - (v.1 : ℤ)*x [ZMOD p] := by
    unfold residue at he
    unfold Int.ModEq
    have := Int.emod_nonneg ((numeral D H u : ℤ) - (u.1 : ℤ)*x) hp.ne'
    have := Int.emod_nonneg ((numeral D H v : ℤ) - (v.1 : ℤ)*x) hp.ne'
    omega
  rcases lt_trichotomy v.1 u.1 with hlt | heq | hgt
  · exact ⟨u,hu,v,hv,hlt,he'⟩
  · exfalso
    have hnum : (numeral D H u : ℤ) ≡ (numeral D H v : ℤ) [ZMOD p] := by
      rw [heq] at he'
      simpa using he'.add_right ((u.1 : ℤ)*x)
    have huB := (grid_bounds hu).2.1
    have hvB := (grid_bounds hv).2.1
    unfold Int.ModEq at hnum
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hnum
    apply hne
    obtain ⟨i,a⟩ := u
    obtain ⟨j,b⟩ := v
    simp only [numeral] at hnum heq
    subst j
    have : a = b := by omega
    subst b
    rfl
  · exact ⟨v,hv,u,hu,hgt,he'.symm⟩

private theorem primitive_reduction {p B D H : ℕ} (hp : p.Prime) (hD : D ≤ p)
    {x a d : ℤ} (hd : 0 < d) (hdD : d < D) (hc : a ≡ d*x [ZMOD p])
    (hl : -(B:ℤ) ≤ a) (hr : a + H*d ≤ (B:ℤ)) :
    ∃ b e : ℤ, 0 < e ∧ e < D ∧ Int.gcd b e = 1 ∧ b ≡ e*x [ZMOD p] ∧
      -(B:ℤ) ≤ b ∧ b + H*e ≤ (B:ℤ) := by
  obtain ⟨g,b,e,hg,hbe,hbg,heg⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hd.ne')
  have hg1 : (1:ℤ) ≤ g := by omega
  have he : 0 < e := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show (0:ℤ) ≤ g by omega)
    omega
  have hed : e ≤ d := by nlinarith
  have hgd : (g:ℤ) ≤ d := by nlinarith
  have hpg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg (by omega))
  have hcop : Int.gcd p g = 1 := by rw [Int.gcd_natCast_natCast]; exact hpg
  have heq : b*g ≡ (e*x)*g [ZMOD p] := by
    rw [← hbg, show (e*x)*(g:ℤ) = d*x by rw [heg]; ring]
    exact hc
  have hmod := heq.cancel_right_div_gcd (show (0:ℤ) < p by omega)
  rw [hcop, Nat.cast_one, Int.ediv_one] at hmod
  refine ⟨b,e,he,by omega,hbe,hmod,?_,?_⟩
  · by_contra! h
    have hneg : b < 0 := by omega
    nlinarith
  · have hprod : (b + H*e) * (g:ℤ) ≤ (B:ℤ) := by
      rw [add_mul, ← hbg, mul_assoc, ← heg]
      exact hr
    by_contra! h
    have hpos : 0 < b + H*e := by omega
    nlinarith

public section

/-- A nonzero residue product prevents a zero numerator at every position
of an ordinary window. Here `x` may be any integer in the indicated range. -/
theorem numerator_ne_zero {p : ℕ} (hp : p.Prime) {x a d j : ℤ}
    (hd : 0 < d) (hdp : d < p) (hc : a ≡ d*x [ZMOD p])
    (hx : 0 < x+j) (hxp : x+j < p) : a+j*d ≠ 0 := by
  intro hzero
  have he : d * (x+j) ≡ 0 [ZMOD p] := by
    rw [mul_add, mul_comm d j, ← hzero]
    exact hc.symm.add_right _
  have hn : (p:ℤ) ∣ (d.toNat : ℤ) * ((x+j).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hx.le]
    exact Int.modEq_zero_iff_dvd.mp he
  rw [← Nat.cast_mul, Int.natCast_dvd_natCast] at hn
  rcases hp.dvd_mul.mp hn with h | h
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h

/-- A discrete sufficient condition. With D rows it yields d < D.
The signed numerator increases with step d, so bounding the two endpoints
bounds every row entry. The argument needs no area or shape condition. -/
theorem discrete_cover {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D ≤ p)
    (hcount : p + H * (D / 2 * (D - D / 2)) < D * (B + 1))
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d < D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 := by
  obtain ⟨u,hu,v,hv,hlt,heq⟩ := collision (by exact_mod_cast hp.pos) hB hcount x
  obtain ⟨huD,huB,hul,hur⟩ := grid_bounds hu
  obtain ⟨hvD,hvB,hvl,hvr⟩ := grid_bounds hv
  let a := (numeral D H u : ℤ) - numeral D H v
  let d := (u.1 : ℤ) - v.1
  have hd : 0 < d := by unfold d; omega
  have hdD : d < D := by unfold d; omega
  have hc : a ≡ d*x [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    convert heq.dvd using 1
    unfold a d
    ring
  have hl : -(B:ℤ) ≤ a := by unfold a; omega
  have hr : a + H*d ≤ (B:ℤ) := by
    unfold a d
    rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul]
    omega
  obtain ⟨b,e,he,heD,hg,hm,hbl,hbr⟩ :=
    primitive_reduction (B:=B) (H:=H) hp hD hd hdD hc hl hr
  refine ⟨b,e,by omega,heD,hg,hm,?_⟩
  intro j hj hjH
  exact ⟨abs_le.mpr ⟨by linarith [mul_nonneg hj he.le],
    by linarith [mul_le_mul_of_nonneg_right hjH he.le]⟩,
    numerator_ne_zero hp he (by omega) hm (by omega) (by omega)⟩

/-- The area inequality implies the discrete certificate. -/
theorem count_of_area {p H B D : ℕ}
    (ha : 4*p + H*D^2 < 4*B*D) :
    p + H * (D / 2 * (D - D / 2)) < D * (B + 1) := by
  have h : 4*(D/2 * (D - D/2)) ≤ D^2 := by
    have hsub : D / 2 + (D - D / 2) = D := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) hsub,
      two_mul_le_add_sq (D/2) (D-D/2)]
  nlinarith [Nat.mul_le_mul_left H h]

/-- Theorem 3.1, with H = Q−1. Neither HD ≤ 2B nor H ≥ 2 is required
by the discrete argument. The denominator also satisfies d < D. -/
theorem integer_coverage {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (ha : 4*p + H*D^2 < 4*B*D)
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d < D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 :=
  discrete_cover hp hB hD.le (count_of_area ha) x hx hxp

end
end RationalAnchors
