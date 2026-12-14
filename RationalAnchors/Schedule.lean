module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic selection on signed rows

The Euclidean quotient is essential for negative numerators. Complementary
phases give a single orbit under reflection. No primality is needed.
-/

namespace RationalAnchors

@[expose] public section

/-- Quotient residue in one of the two bands of the denominator row. -/
def phase (t φ d c : ℤ) := if 2*c < d then φ else t-2-φ

/-- The order-t anchor ending at b passes the phase test in a q-window.
For denominators 1 and 2 every primitive anchor is kept. -/
def Selected (q t φ d b : ℤ) : Prop :=
  d ≤ 2 ∨ b/d ≡ phase t φ d (b % d) [ZMOD q-t+1]

/-- Right endpoint of the reversed and negated t-anchor. -/
def flip (t d b : ℤ) := (t-1)*d - b

/-- Choose the orientation with nonnegative centre. -/
def folded (t d b : ℤ) := max b (flip t d b)

theorem flip_involutive (t d b : ℤ) : flip t d (flip t d b) = b := by
  unfold flip; omega

theorem flip_gcd (t d b : ℤ) : Int.gcd (flip t d b) d = Int.gcd b d := by
  rw [flip, sub_eq_neg_add, Int.gcd_add_mul_right_left, Int.neg_gcd]

theorem residue_branches {b d : ℤ} (hd : 2 < d) (hg : Int.gcd b d = 1) :
    0 < b % d ∧ b % d < d ∧ 2 * (b % d) ≠ d := by
  have hc := Int.emod_nonneg b (show d ≠ 0 by omega)
  have hc' := Int.emod_lt_of_pos b (show 0 < d by omega)
  have he : Int.gcd (b%d) d = 1 := (Int.gcd_emod b d).trans hg
  refine ⟨?_,hc',?_⟩
  · by_contra! h
    rw [show b%d = 0 by omega, Int.gcd_zero_left] at he
    omega
  · intro h
    have hu := Int.gcd_eq_one_iff.mp he (b%d) (dvd_refl _)
      (show b%d ∣ d from ⟨2, by omega⟩)
    have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hu (by omega)
    omega

/-- Reflection sends (n,c) to (t−2−n,d−c), including negative b. -/
theorem flip_coordinates (t : ℤ) {b d : ℤ} (hd : 2 < d) (hg : Int.gcd b d = 1) :
    flip t d b / d = t-2-b/d ∧ flip t d b % d = d-b%d := by
  obtain ⟨h0,h1,_⟩ := residue_branches hd hg
  have eq : flip t d b = d - b % d + (t - 2 - b / d)*d := by
    unfold flip
    linarith [Int.emod_add_mul_ediv b d]
  have hr : (d - b%d) % d = d - b%d := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv : (d - b%d) / d = 0 := by
    have he := Int.emod_add_mul_ediv (d-b%d) d
    rw [hr] at he
    exact (mul_eq_zero.mp (show d * ((d-b%d)/d) = 0 by omega)).resolve_left (by omega)
  rw [eq, Int.add_mul_ediv_right _ _ (by omega), hdiv, zero_add,
    Int.add_mul_emod_self_right, hr]
  exact ⟨rfl,rfl⟩

/-- The schedule commutes with folding for every phase and every primitive pair. -/
theorem selected_flip (q t φ : ℤ) {b d : ℤ} (hg : Int.gcd b d = 1) :
    Selected q t φ d (flip t d b) ↔ Selected q t φ d b := by
  by_cases hd : d ≤ 2
  · simp [Selected,hd]
  obtain ⟨_,_,hne⟩ := residue_branches (by omega : 2 < d) hg
  obtain ⟨hquot,hrem⟩ := flip_coordinates t (by omega) hg
  unfold Selected
  rw [hquot,hrem]
  have he : phase t φ d (d-b%d) = t-2-phase t φ d (b%d) := by
    unfold phase
    split_ifs <;> omega
  rw [he]
  refine or_congr_right  ⟨fun h => ?_, fun h => h.sub_left _⟩
  simpa using h.sub_left (t-2)

/-- Periodic selection in any s consecutive positions along the row. -/
theorem hit (q t φ : ℤ) {d : ℤ} (hd : 0 < d) (hqt : t ≤ q) (b : ℤ) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ q-t ∧ Selected q t φ d (b+i*d) := by
  let s := q-t+1
  let z := phase t φ d (b%d)
  let i := (z-b/d) % s
  have hs : 0 < s := by unfold s; omega
  have hi := Int.emod_nonneg (z-b/d) hs.ne'
  have hi' := Int.emod_lt_of_pos (z-b/d) hs
  refine ⟨i,hi,by unfold i s at *; omega, Or.inr ?_⟩
  rw [Int.add_mul_ediv_right _ _ hd.ne', Int.add_mul_emod_self_right]
  simpa [z,s] using (Int.mod_modEq (z-b/d) s).add_left (b/d)

/-- Exactly one selected endpoint when d > 2. -/
theorem unique_hit (q t φ : ℤ) {d : ℤ} (hd : 2 < d) (hqt : t ≤ q) (b : ℤ) :
    ∃! i : ℤ, 0 ≤ i ∧ i ≤ q-t ∧ Selected q t φ d (b+i*d) := by
  obtain ⟨i,hi,hi',hsi⟩ := hit q t φ (by omega : 0 < d) hqt b
  refine ⟨i,⟨hi,hi',hsi⟩,?_⟩
  rintro j ⟨hj,hj',hsj⟩
  have u := hsi.resolve_left (by omega)
  have v := hsj.resolve_left (by omega)
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_right] at u v
  have he := Int.ModEq.add_left_cancel' _ (v.trans u.symm)
  unfold Int.ModEq at he
  rwa [Int.emod_eq_of_lt hj (by omega), Int.emod_eq_of_lt hi (by omega)] at he

/-- A selected primitive endpoint in the signed table has an enumerated
orientation. All its entries stay within the signed table. -/
theorem fold_selected {q t φ d b B : ℤ} (hd : 0 < d)
    (hg : Int.gcd b d = 1) (hs : Selected q t φ d b)
    (hl : -B ≤ b - (t-1)*d) (hr : b ≤ B) :
    (t-1)*d ≤ 2 * folded t d b ∧ folded t d b ≤ B ∧
    Int.gcd (folded t d b) d = 1 ∧ Selected q t φ d (folded t d b) ∧
    ∀ j : ℤ, 0 ≤ j → j < t → |folded t d b - j*d| ≤ B := by
  have hb : (t-1)*d ≤ 2 * folded t d b ∧ folded t d b ≤ B := by
    unfold folded flip; omega
  have hc : Int.gcd (folded t d b) d = 1 ∧ Selected q t φ d (folded t d b) := by
    unfold folded
    rcases le_total b (flip t d b) with h | h
    · rw [max_eq_right h, flip_gcd, selected_flip q t φ hg]
      exact ⟨hg,hs⟩
    · rw [max_eq_left h]; exact ⟨hg,hs⟩
  refine ⟨hb.1,hb.2,hc.1,hc.2,?_⟩
  intro j hj hjt
  have hle := mul_le_mul_of_nonneg_right (show j ≤ t-1 by omega) hd.le
  have h0 := mul_nonneg hj hd.le
  rw [abs_le]
  omega

end
end RationalAnchors
