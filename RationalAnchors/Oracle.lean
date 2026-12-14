module

public import RationalAnchors.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The dense oracle, including unsigned wraparound and signed recovery -/

namespace RationalAnchors
@[expose] public section

/-- Interpret the low word as a two's-complement integer. -/
def signed64 (u : ℤ) := if u < 2^63 then u else u - 2^64

/-- Take the low halves of both products before the unsigned subtraction. -/
def lowDifference (T q p : ℤ) := (T % 2^64 - (q*p) % 2^64) % 2^64

/-- First add p if negative, then subtract p if still at least p. -/
def correct (p r : ℤ) :=
  let s := if r < 0 then r + p else r
  if p ≤ s then s - p else s

/-- The actual order of floating and integer operations. -/
noncomputable def oracle (rn : ℚ → ℚ) (a b p : ℤ) : ℤ :=
  correct p (signed64 (lowDifference (a*b) ⌊estimate rn a b p⌋ p))

theorem signed64_low {r : ℤ} (hl : -(2^63) ≤ r) (hu : r < 2^63) :
    signed64 (r % 2^64) = r := by
  unfold signed64
  split <;> omega

theorem correct_eq_mod {p r : ℤ} (_hp : 0 < p) (hl : -p ≤ r) (hu : r < 2*p) :
    correct p r = r % p := by
  unfold correct
  by_cases hn : r < 0
  · rw [ite_eq_left hn]
    simp only [show ¬ p ≤ r+p by omega, ↓reduceIte]
    conv => rhs; rw [← Int.add_emod_right r p, Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [ite_eq_right hn]
    by_cases h : p ≤ r
    · simp only [h,↓reduceIte]
      conv => rhs; rw [← Int.sub_emod_right r p, Int.emod_eq_of_lt (by omega) (by omega)]
    · simp only [h,↓reduceIte]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

/-- This bridge allows both full products to wrap around. -/
theorem low_and_correct {p T q : ℤ} (hp : 0 < p) (hp' : p < 2^33)
    (hl : -p ≤ T-q*p) (hu : T-q*p < 2*p) :
    correct p (signed64 (lowDifference T q p)) = T % p := by
  rw [lowDifference, ← Int.sub_emod, signed64_low (by omega) (by omega),
    correct_eq_mod hp hl hu, Int.sub_mul_emod_self_right]

/-- An estimate within one is enough. Its floor has a small exact signed
remainder, without needing to form a full-width integer product. -/
theorem small_remainder {T p : ℤ} (hp : 0 < p) {z : ℚ}
    (h : |z-(T:ℚ)/p| < 1) : -p ≤ T-⌊z⌋*p ∧ T-⌊z⌋*p < 2*p := by
  have hp' : (0:ℚ) < p := by exact_mod_cast hp
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have h₁ := (lt_div_iff₀ hp').mp
    (show (⌊z⌋:ℚ)-1 < (T:ℚ)/p by linarith [Int.floor_le z])
  have h₂ := (div_lt_iff₀ hp').mp
    (show (T:ℚ)/p < (⌊z⌋:ℚ)+2 by linarith [Int.lt_floor_add_one z])
  constructor
  · exact_mod_cast (show -(p:ℚ) ≤ (T:ℚ)-(⌊z⌋:ℚ)*p by linarith)
  · exact_mod_cast (show (T:ℚ)-(⌊z⌋:ℚ)*p < 2*(p:ℚ) by linarith)

/-- Lemma 8.1. The precomputed-reciprocal quotient fits the unsigned cast,
the signed low difference recovers the small remainder, and the two
conditional corrections return the least nonnegative residue. -/
theorem corrected_reciprocal {rn : ℚ → ℚ} (h : Nearest64 rn)
    {a b p : ℤ} (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbp : b < p) (hp : p < 2^33) :
    0 ≤ ⌊estimate rn a b p⌋ ∧ ⌊estimate rn a b p⌋ < 2^64 ∧
    -p ≤ a*b-⌊estimate rn a b p⌋*p ∧ a*b-⌊estimate rn a b p⌋*p < 2*p ∧
    oracle rn a b p = a*b % p := by
  obtain ⟨hz,herr⟩ := estimate_error h ha hap hb hbp hp
  have hp0 : 0 < p := by omega
  have hsmall : |estimate rn a b p - (↑(a*b) : ℚ)/p| < 1 := by
    rw [Int.cast_mul]
    exact herr.trans (by norm_num)
  obtain ⟨hl,hu⟩ := small_remainder hp0 hsmall
  have hq : ⌊estimate rn a b p⌋ ≤ p := by
    by_contra! hgt
    have := mul_le_mul_of_nonneg_right (show p+1 ≤ ⌊estimate rn a b p⌋ by omega) hp0.le
    have hab : a*b < p*p := by nlinarith
    nlinarith
  exact ⟨Int.floor_nonneg.mpr hz,by omega,hl,hu,low_and_correct hp0 hp hl hu⟩

end
end RationalAnchors
