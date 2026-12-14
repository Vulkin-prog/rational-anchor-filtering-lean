module

public import RationalAnchors.Parameters
public import RationalAnchors.Schedule
public import RationalAnchors.Runs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a cover at fixed length to a scheduled anchor at a varying threshold

The order of choices matters. A cover of a fixed window supplies d first.
Only then is the epoch containing d used to read q, t and the phase.
-/

namespace RationalAnchors

@[expose] public section

/-- Admissible primitive endpoint after folding, with no zero among the
t signed entries. The period is the one belonging to denominator d. -/
def Eligible (B D q t φ d b : ℤ) : Prop :=
  1 ≤ d ∧ d ≤ D ∧ (t-1)*d ≤ 2*b ∧ b ≤ B ∧ Int.gcd b d = 1 ∧
  Selected q t φ d b ∧ ∀ j : ℤ, 0 ≤ j → j < t → |b-j*d| ≤ B ∧ b-j*d ≠ 0

/-- Ordinary completion begins at x with first numerator -b.
In particular a cyclic interval crossing zero is inadmissible. -/
def Aligned (p t d b x : ℤ) : Prop :=
  1 ≤ x ∧ x+t ≤ p ∧ -b ≡ d*x [ZMOD p]

/-- Every length in the epoch fits the fixed cover and the run at issue. -/
def Sizes (D Q M : ℤ) (q t : ℤ → ℤ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ D → 3 ≤ t d ∧ t d ≤ q d ∧ q d ≤ Q ∧ q d ≤ M

end

private theorem orientation {p l M b d t i : ℤ} (hl : 1 ≤ l) (hu : l+M ≤ p)
    (hi : 0 ≤ i) (hit : i+t ≤ M)
    (hc : b ≡ d*(l+i+t-1) [ZMOD p]) :
    ∃ x, Aligned p t d (folded t d b) x ∧
      ((l ≤ x ∧ x+t ≤ l+M) ∨ (partner p l M ≤ x ∧ x+t ≤ partner p l M+M)) := by
  unfold folded
  rcases le_total b (flip t d b) with h | h
  · rw [max_eq_right h]
    refine ⟨l+i,⟨by omega,by omega,?_⟩,Or.inl ⟨by omega,by omega⟩⟩
    rw [flip, neg_sub]
    convert hc.sub_right ((t-1)*d) using 1
    ring
  · rw [max_eq_left h]
    refine ⟨p+1-(l+i)-t,⟨by omega,by omega,?_⟩,Or.inr ?_⟩
    · have hp0 : d*p ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      convert hc.neg.add hp0.symm using 1
      · ring
      · ring
    · unfold partner; omega

private theorem folded_nonzero {t d b : ℤ} (hn : ∀ j : ℤ, 0 ≤ j → j < t → b-j*d ≠ 0)
    (j : ℤ) (hj : 0 ≤ j) (hjt : j < t) : folded t d b - j*d ≠ 0 := by
  unfold folded
  rcases le_total b (flip t d b) with h | h
  · rw [max_eq_right h, flip]
    have := hn (t-1-j) (by omega) (by omega)
    rw [show (t-1)*d - b - j*d = -(b-(t-1-j)*d) by ring]
    exact neg_ne_zero.mpr this
  · rw [max_eq_left h]; exact hn j hj hjt

public section

/-- Varying-epoch hitting lemma. The cover at u can start strictly before l
when a short run meets the right edge. Neither q nor t is fixed before d. -/
theorem scheduled_anchor {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hQ : H+1 < p)
    (hcert : 4*p + H*D^2 < 4*B*D ∨
      p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B+1))
    {l M : ℤ} (hl : 1 ≤ l) (hu : l+M ≤ p)
    {q t : ℤ → ℤ} (φ : ℤ → ℤ) (hs : Sizes D ((H:ℤ)+1) M q t) :
    ∃ d b x, Eligible B D (q d) (t d) (φ d) d b ∧ Aligned p (t d) d b x ∧
      ((l ≤ x ∧ x+t d ≤ l+M) ∨
       (partner p l M ≤ x ∧ x+t d ≤ partner p l M + M)) := by
  let u := min l ((p:ℤ)-H-1)
  have hu1 : 1 ≤ u := by unfold u; omega
  have hup : u + H < (p:ℤ) := by unfold u; omega
  have hcov : ∃ a d : ℤ, 1 ≤ d ∧ d ≤ D ∧ Int.gcd a d = 1 ∧ a ≡ d*u [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 := by
    rcases hcert with ha | ha
    · obtain ⟨a,d,hd,hd',hg,hc,hw⟩ := integer_coverage hp hB hD ha u hu1 hup
      exact ⟨a,d,hd,hd'.le,hg,hc,hw⟩
    · exact inclusive_cover hp hB hD ha u hu1 hup
  obtain ⟨a,d,hd,hd',hg,hc,hw⟩ := hcov
  obtain ⟨ht,htq,hqH,hqM⟩ := hs d hd hd'
  have hroom : l-u + q d ≤ (H:ℤ)+1 := by unfold u; omega
  have hul : u ≤ l := min_le_left _ _
  let b₀ := a+(l-u+t d-1)*d
  obtain ⟨i,hi,hi',hsel⟩ := hit (q d) (t d) (φ d) (show 0 < d by omega) htq b₀
  let b := b₀ + i*d
  have hb : b = a+(l-u+i+t d-1)*d := by unfold b b₀; ring
  have hprim : Int.gcd b d = 1 := by rw [hb, Int.gcd_add_mul_right_left, hg]
  have hmod : b ≡ d*(l+i+t d-1) [ZMOD p] := by
    rw [hb]
    convert hc.add_right ((l-u+i+t d-1)*d) using 1
    ring
  have hleft : -(B:ℤ) ≤ b-(t d-1)*d := by
    rw [hb, show a+(l-u+i+t d-1)*d-(t d-1)*d = a+(l-u+i)*d by ring]
    exact (abs_le.mp (hw _ (by omega) (by omega)).1).1
  have hright : b ≤ (B:ℤ) := by
    rw [hb]; exact (abs_le.mp (hw _ (by omega) (by omega)).1).2
  have hn : ∀ j : ℤ, 0 ≤ j → j < t d → b-j*d ≠ 0 := by
    intro j hj hjt
    rw [hb, show a+(l-u+i+t d-1)*d-j*d = a+(l-u+i+t d-1-j)*d by ring]
    exact (hw _ (by omega) (by omega)).2
  obtain ⟨hf,hf',hfg,hfs,hfw⟩ := fold_selected (by omega) hprim hsel hleft hright
  obtain ⟨x,hx,hx'⟩ := orientation hl hu hi (by omega) hmod
  exact ⟨d,folded (t d) d b,x,⟨hd,hd',hf,hf',hfg,hfs,
    fun j hj hj' => ⟨hfw j hj hj',folded_nonzero hn j hj hj'⟩⟩,hx,hx'⟩

end
end RationalAnchors
