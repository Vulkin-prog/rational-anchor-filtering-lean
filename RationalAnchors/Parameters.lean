module

public import RationalAnchors.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! # The published and discrete choices of radius -/

namespace RationalAnchors
public section

/-- D+1 rows suffice when denominators up to D are allowed. -/
theorem inclusive_cover {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hcount : p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B + 1))
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d ≤ D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 := by
  obtain ⟨a,d,hd,hu,hg,hc,hw⟩ := discrete_cover hp hB hD hcount x hx hxp
  exact ⟨a,d,hd,by omega,hg,hc,hw⟩

/-- Exact strict integer rounding in the original area test, including equality. -/
theorem area_radius_iff {p H B D : ℕ} (hd : 0 < D) :
    4*p + H*D^2 < 4*B*D ↔ (4*p + H*D^2) / (4*D) + 1 ≤ B := by
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul (by omega)]
  rw [show 4*B*D = B*(4*D) by ring]

/-- The extra shape condition follows on the lower branch of the area test. -/
theorem lower_branch {p H B D : ℕ} (hd : 0 < D) (hs : H*D^2 ≤ 4*p)
    (ha : 4*p + H*D^2 < 4*B*D) : H*D < 2*B := by
  exact lt_of_mul_lt_mul_right (show (H*D)*D < (2*B)*D by nlinarith) hd.le

/-- The least radius for this row count, with neither a real square root nor
a strict-inequality rounding ambiguity. R denotes the number of rows. -/
theorem discrete_radius_iff {p H B R : ℕ} (hr : 0 < R) :
    p + H * (R / 2 * (R - R / 2)) < R * (B + 1) ↔
    (p + H * (R / 2 * (R - R / 2))) / R ≤ B := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.mul_comm R]

/-- The published example admits radius 25 for every five-window.
Radius 24 already fails at x = 38, even without the gcd constraint. -/
theorem radius_101 :
    (∀ x : ℤ, 1 ≤ x → x + 4 < 101 →
      ∃ a d : ℤ, 1 ≤ d ∧ d ≤ 4 ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD 101] ∧
        ∀ j : ℤ, 0 ≤ j → j ≤ 4 → |a+j*d| ≤ 25 ∧ a+j*d ≠ 0) ∧
    (∀ a d : ℤ, 1 ≤ d → d ≤ 4 → a ≡ d*38 [ZMOD 101] →
      25 ≤ max |a| |a+4*d|) := by
  constructor
  · intro x hx hxp
    exact inclusive_cover (p:=101) (H:=4) (B:=25) (D:=4) (by norm_num)
      (by decide) (by decide) (by decide) x hx hxp
  · intro a d hd hd' hmod
    by_contra! h
    obtain ⟨ha,hb⟩ := max_lt_iff.mp h
    rw [abs_lt] at ha hb
    unfold Int.ModEq at hmod
    interval_cases d <;> omega

end
end RationalAnchors
