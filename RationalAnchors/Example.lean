module

public import RationalAnchors.Characters
public import RationalAnchors.Filters
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# An exact execution and the small example

The witness for the success contract uses an ordinary conservative filter.
The finite calculation uses natural-number reduction in the kernel.
-/

namespace RationalAnchors

@[expose] public section

/-- Selection hits a primitive row in a folded orientation. b is the
first possible right endpoint in the q-window, before folding. -/
theorem symmetric_schedule (q t φ : ℤ) {d b : ℤ} (hd : 0 < d) (ht : t ≤ q)
    (hg : Int.gcd b d = 1) :
    (Selected q t φ d (flip t d b) ↔ Selected q t φ d b) ∧
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ q-t ∧ Selected q t φ d (b+i*d) ∧
      Selected q t φ d (folded t d (b+i*d)) ∧ (t-1)*d ≤ 2*folded t d (b+i*d) ∧
      Int.gcd (folded t d (b+i*d)) d = 1 := by
  obtain ⟨i,hi,hu,hs⟩ := hit q t φ hd ht b
  have hg' : Int.gcd (b+i*d) d = 1 := by rwa [Int.gcd_add_mul_right_left]
  refine ⟨selected_flip _ _ _ hg,i,hi,hu,hs,?_⟩
  unfold folded
  rcases le_total (b+i*d) (flip t d (b+i*d)) with h | h
  · rw [max_eq_right h,flip_gcd,selected_flip q t φ hg']
    exact ⟨hs, by unfold flip at *; omega, hg'⟩
  · rw [max_eq_left h]
    exact ⟨hs, by unfold flip at *; omega, hg'⟩

/-- A concrete reference implementation in sets. Generate the scheduled
pairs and keep an aligned start exactly when the balanced cuts do not
fire, then report complete runs through surviving anchors. -/
theorem reference_execution {α : Type} {p B D Q : ℤ} {c : ℤ → α} {q t s : ℤ → ℤ}
    (φ : ℤ → ℤ) (hs : Snapshots p D Q c q t s)
    (bad : ℤ → ℤ → Prop) (hb : ∀ x, Honest c x (bad x)) :
    let gen := fun d b => Eligible B D (q d) (t d) (φ d) d b
    let keep := fun d b => gen d b ∧ ∃ x, Aligned p (t d) d b x ∧
      ¬ Cut (bad x) x (t d) ((s d-t d+1)/2) (s d-t d+1-(s d-t d+1)/2)
    let out := fun l n => Complete p c l n ∧ ∃ d b x, keep d b ∧
      Aligned p (t d) d b x ∧ l ≤ x ∧ x+t d ≤ l+n
    Successful p B D c q t s φ gen keep out := by
  dsimp only
  refine ⟨fun _ _ h => h, ?_, ?_, fun _ _ h => h.1.1⟩
  · intro d b x he ha hf
    have := (hs d he.1 he.2.1).1
    exact ⟨he,x,ha,balanced_safe (by omega) hf (hb x)⟩
  · intro d b x hk ha hr
    obtain ⟨l,n,hc,hl,hu⟩ := completion_exists hr
    exact ⟨l,n,⟨hc,d,b,x,hk,ha,hl,hu⟩,hc,hl,hu⟩

end

private def small (x : ℕ) := x^50 % 101

private theorem eq_small (x : ℕ) :
    powerLabel 101 50 x = ((small x : ℕ) : ZMod 101) := by
  simp [small, powerLabel, ZMod.natCast_mod]

private theorem scan :
    ∀ x : Fin 95, 0 < x.val →
      (∀ j : Fin 7, small (x.val+j.val) = small x.val) →
        x.val = 19 ∨ x.val = 76 := by
  decide +kernel

private theorem label_test (x y : ℕ) :
    powerLabel 101 50 x = powerLabel 101 50 y ↔ small x = small y := by
  rw [eq_small,eq_small, ZMod.natCast_eq_natCast_iff]
  simp [Nat.ModEq, small]

private theorem run19 : Run 101 (powerLabel 101 50) 19 7 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro i hi hu
  have h : ∀ j : Fin 7, small (19+j.val) = small 19 := by decide +kernel
  let j : Fin 7 := ⟨(i-19).toNat, by omega⟩
  have he := (label_test _ _).mpr (h j)
  rwa [show ((19+j.val:ℕ) : ℤ) = i by dsimp [j]; omega] at he

private theorem mismatch26 : powerLabel 101 50 26 ≠ powerLabel 101 50 19 :=
  mt (label_test 26 19).mp (by decide +kernel)

public section

/-- The example in Section 3, including maximality and the least witness,
by a kernel-checked scan of all possible starts of a seven-term run. -/
theorem literal_profile :
    Best 101 (powerLabel 101 50) 7 19 ∧ PrefixCheck 101 (powerLabel 101 50) 1 ∧
    threshold 101 2 7 1 = 8 ∧ Eligible 25 4 5 3 1 4 17 ∧ Aligned 101 3 4 17 21 ∧
    Complete 101 (powerLabel 101 50) 19 7 ∧ partner 101 19 7 = 76 := by
  have hcomp : Complete 101 (powerLabel 101 50) 19 7 :=
    ⟨run19, Or.inr (mt (label_test 18 19).mp (by decide +kernel)), Or.inr mismatch26⟩
  refine ⟨⟨run19,?_⟩,⟨⟨by decide,by decide,by decide,?_⟩,
    Or.inr (mt (label_test 2 1).mp (by decide +kernel))⟩, by decide,?_,by unfold Aligned; decide,hcomp,rfl⟩
  · intro l n hr
    by_cases hn : n < 7
    · omega
    have hl := hr.1
    have hu := hr.2.2.1
    have he : l = 19 ∨ l = 76 := by
      let x : Fin 95 := ⟨l.toNat,by omega⟩
      have hh := scan x (by dsimp [x]; omega) (by
        intro j
        have hj := j.isLt
        apply (label_test _ _).mp
        rw [Nat.cast_add, show (x.val : ℤ) = l by dsimp [x]; omega]
        exact hr.2.2.2 _ (by omega) (by omega))
      dsimp [x] at hh
      omega
    rcases he with rfl | rfl
    · have h := hcomp.contains hr (x:=19) (by omega) (by omega) (by omega) (by omega)
      omega
    · have hr' := hr.reflect (power_mirror 101 50)
      unfold partner at hr'
      have h := hcomp.contains hr' (x:=25) (by omega) (by omega) (by omega) (by omega)
      omega
  · intro i hi hu
    rw [show i = 1 by omega]
  · refine ⟨by decide,by decide,by decide,by decide,by decide,by unfold Selected; decide,?_⟩
    intro j hj hj'
    rw [abs_le]
    omega

end
end RationalAnchors
