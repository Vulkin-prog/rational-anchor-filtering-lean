module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Binary64: a local nearest-rounding specification

All finite binary64 values and the exact real inputs needed by the oracle
are rational. We ask for nearest rounding only on a compact normal range.
Both choices at a midpoint are allowed. The unit roundoff bound is proved
from the spacing of a binade.
-/

namespace RationalAnchors
@[expose] public section

/-- On the required input range, zero is exact and the returned value is
at least as close as every candidate k·2^e in the indicated grid. All these
candidates are representable in binary64, including k = 2^53. -/
def Nearest64 (rn : ℚ → ℚ) : Prop :=
  rn 0 = 0 ∧ ∀ x : ℚ, 1/2^36 ≤ x → x ≤ 2^68 →
    ∀ e k : ℤ, -100 ≤ e → e ≤ 68 → 0 ≤ k → k ≤ 2^53 →
      |rn x - x| ≤ |(k:ℚ)*2^e - x|

/-- A nearest binary64 operation has relative error at most 2⁻⁵³ here. -/
theorem Nearest64.error {rn : ℚ → ℚ} (h : Nearest64 rn)
    (x : ℚ) (hx : 1/2^36 ≤ x) (hx' : x ≤ 2^68) :
    |rn x - x| ≤ x / 2^53 := by
  obtain ⟨n,hl,hr⟩ := exists_mem_Ico_zpow (show 0 < x by linarith) (show (1:ℚ) < 2 by norm_num)
  have hlo : -36 < n+1 := by
    apply (zpow_lt_zpow_iff_right₀ (show (1:ℚ) < 2 by norm_num)).mp
    exact lt_of_le_of_lt (by norm_num; norm_num at hx; exact hx) hr
  have hhi : n ≤ 68 := by
    apply (zpow_le_zpow_iff_right₀ (show (1:ℚ) < 2 by norm_num)).mp
    exact hl.trans (by norm_num; norm_num at hx'; exact hx')
  let u := (2:ℚ)^(n-52)
  have hu : 0 < u := by unfold u; exact zpow_pos (by norm_num) _
  have heu : u * 2^52 = (2:ℚ)^n := by
    unfold u
    rw [zpow_sub₀ (by norm_num)]
    norm_num
  have hru : (2:ℚ)^(n+1) = u*2^53 := by
    rw [zpow_add₀ (by norm_num), ← heu]
    norm_num; ring
  rw [hru] at hr
  rw [← heu] at hl
  have hxl : 2^52 ≤ x/u := (le_div_iff₀ hu).mpr (by rwa [mul_comm])
  have hxr : x/u < 2^53 := (div_lt_iff₀ hu).mpr (by rwa [mul_comm])
  let k := round (x/u)
  have hk : |x/u - (k:ℚ)| ≤ 1/2 := abs_sub_round _
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
  have hkl : 0 ≤ k := by
    exact_mod_cast (show (0:ℚ) ≤ k by linarith)
  have hku : k ≤ 2^53 := by
    have hkr : (k:ℚ) < 2^53+1 := by linarith
    have : k < 2^53+1 := by exact_mod_cast hkr
    omega
  refine (h.2 x hx hx' (n-52) k (by omega) (by omega) hkl hku).trans ?_
  change |(k:ℚ)*u-x| ≤ x/2^53
  rw [abs_sub_comm, show x - (k:ℚ)*u = (x/u - (k:ℚ))*u by
    rw [sub_mul,div_mul_cancel₀ _ hu.ne'], abs_mul, abs_of_pos hu]
  linarith [mul_le_mul_of_nonneg_right hk hu.le]

/-- Every input integer below 2^33 is exactly representable. -/
theorem Nearest64.exact_operand {rn : ℚ → ℚ} (h : Nearest64 rn)
    {k : ℤ} (hk : 0 ≤ k) (hk' : k < 2^33) : rn k = k := by
  by_cases hz : k = 0
  · simpa [hz] using h.1
  have h1 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h2 : (k:ℚ) < 2^33 := by exact_mod_cast hk'
  have he := h.2 k (by linarith) (by linarith) 0 k (by decide) (by decide) hk (by omega)
  simpa [sub_eq_zero] using he

/-- The order of operations matches the precomputed-reciprocal oracle. -/
noncomputable def estimate (rn : ℚ → ℚ) (a b p : ℤ) : ℚ :=
  rn (rn ((a:ℚ)*b) * rn (1 / (p:ℚ)))

end

private theorem close_product {rn : ℚ → ℚ} (h : Nearest64 rn)
    {x y : ℚ} (hx : 1 ≤ x) (hx' : x ≤ 2^66)
    (hy : 1/2^33 ≤ y) (hy' : y ≤ 1) (hz : x*y < 2^33) :
    0 < rn (rn x * rn y) ∧ |rn (rn x * rn y) - x*y| < 1 / 2^18 := by
  have ex := h.error x (by linarith) (by linarith)
  have ey := h.error y (by linarith) (by linarith)
  obtain ⟨ex₁,ex₂⟩ := abs_le.mp ex
  obtain ⟨ey₁,ey₂⟩ := abs_le.mp ey
  have hl := mul_le_mul (show x-x/2^53 ≤ rn x by linarith)
    (show y-y/2^53 ≤ rn y by linarith) (by linarith) (by linarith)
  have hu := mul_le_mul (show rn x ≤ x+x/2^53 by linarith)
    (show rn y ≤ y+y/2^53 by linarith) (by linarith) (by linarith)
  have hxy : 1/2^33 ≤ x*y := by nlinarith
  have hlow : 1/2^36 ≤ rn x * rn y := by linarith
  have hhigh : rn x * rn y ≤ 2^68 := by linarith
  obtain ⟨ez₁,ez₂⟩ := abs_le.mp (h.error _ hlow hhigh)
  rw [abs_lt]
  exact ⟨by linarith, by linarith, by linarith⟩

public section

/-- Three nearest roundings give an absolute error strictly below 2⁻¹⁸.
The proof also establishes normal-range bounds on positive intermediates. -/
theorem estimate_error {rn : ℚ → ℚ} (h : Nearest64 rn)
    {a b p : ℤ} (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbp : b < p) (hp : p < 2^33) :
    0 ≤ estimate rn a b p ∧ |estimate rn a b p - (a:ℚ)*b/p| < 1/2^18 := by
  by_cases hz : a = 0 ∨ b = 0
  · rcases hz with h0 | h0 <;> simp [h0,estimate,h.1]
  have ha1 : (1:ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hb1 : (1:ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hap' : (a:ℚ) < p := by exact_mod_cast hap
  have hbp' : (b:ℚ) < p := by exact_mod_cast hbp
  have hp' : (p:ℚ) < 2^33 := by exact_mod_cast hp
  have hpos : (0:ℚ) < p := by linarith
  have hx : (1:ℚ) ≤ (a:ℚ)*b := by nlinarith
  have hu : (a:ℚ)*b < (2:ℚ)^33 * p := by
    exact mul_lt_mul_of_pos_right (hap'.trans hp') (by linarith : 0 < (b:ℚ)) |>.trans
      (mul_lt_mul_of_pos_left hbp' (by norm_num))
  have hr := close_product (x:=(a:ℚ)*b) (y:=1/(p:ℚ)) h hx
    (by linarith) ((le_div_iff₀ hpos).mpr (by linarith))
    ((div_le_iff₀ hpos).mpr (by linarith))
    (by rw [← mul_div_assoc, mul_one]; exact (div_lt_iff₀ hpos).mpr hu)
  unfold estimate
  rw [← mul_one_div ((a:ℚ)*b) p]
  exact ⟨hr.1.le,hr.2⟩

end
end RationalAnchors
