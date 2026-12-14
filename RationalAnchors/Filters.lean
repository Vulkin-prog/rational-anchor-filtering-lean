module

public import RationalAnchors.Success
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! # Conservative rejection, nested thresholds and two-profile routing -/
namespace RationalAnchors
variable {α β : Type}

@[expose] public section

/-- A flagged position really has a colour different from that of the anchor.
Unflagged positions may be unknown. -/
def Honest (c : ℤ → α) (x : ℤ) (bad : ℤ → Prop) : Prop :=
  ∀ y, bad y → c y ≠ c x

/-- A left and a right mismatch have been found inside the budgets. -/
def Cut (bad : ℤ → Prop) (x t U V : ℤ) : Prop :=
  ∃ i j, 1 ≤ i ∧ i ≤ U ∧ 1 ≤ j ∧ j ≤ V ∧ bad (x-i) ∧ bad (x+t-1+j)

/-- The all-placements test checks each possible number of positions u to
the left. It needs one placement with no observed contradiction. -/
def AllPlacements (bad : ℤ → Prop) (x t s : ℤ) : Prop :=
  ∃ u : ℤ, 0 ≤ u ∧ u ≤ s-t ∧ ∀ y, x-u ≤ y → y < x-u+s → ¬ bad y

/-- The conservative fallback for an excess greater than 32. -/
def Screen4 (bad : ℤ → Prop) (x t s : ℤ) : Prop :=
  32 < s-t ∨ AllPlacements bad x t s

/-- Unknown entries cannot invalidate a real placement. -/
theorem placement_survives {p s t x : ℤ} {c : ℤ → α} {bad : ℤ → Prop}
    (ht : 1 ≤ t) (h : Feasible p c s t x) (hb : Honest c x bad) :
    AllPlacements bad x t s := by
  obtain ⟨z,hr,hz,hz'⟩ := h
  have he := hr.2.2.2 x hz (by omega)
  refine ⟨x-z,by omega,by omega,?_⟩
  intro y hy hy' hbad
  exact hb y hbad ((hr.2.2.2 _ (by omega) (by omega)).trans he.symm)

/-- The stronger mathematical test implies survival of every admissible
two-cut test. This implication need not reverse. -/
theorem placement_prevents_cut {bad : ℤ → Prop} {x s t U V : ℤ}
    (ht : 1 ≤ t) (h : AllPlacements bad x t s) (hbudget : U+V ≤ s-t+1) :
    ¬ Cut bad x t U V := by
  obtain ⟨u,hu,hu',hfree⟩ := h
  rintro ⟨i,j,hi,hi',hj,hj',hl,hr⟩
  by_cases h : i ≤ u
  · exact hfree _ (by omega) (by omega) hl
  · exact hfree _ (by omega) (by omega) hr

/-- Mode 1 uses balanced budgets when s > t. -/
theorem balanced_safe {p s t x : ℤ} {c : ℤ → α} {bad : ℤ → Prop}
    (ht : 1 ≤ t) (h : Feasible p c s t x) (hb : Honest c x bad) :
    ¬ Cut bad x t ((s-t+1)/2) (s-t+1-(s-t+1)/2) :=
  placement_prevents_cut ht (placement_survives ht h hb) (by omega)

/-- Concrete separation. For t = 3 and s = 7 the two budgets are 2 and 3.
Known mismatches at distances 3 and 1 exclude every length-seven placement
but evade the balanced left budget. -/
theorem filters_differ :
    let bad := fun y : ℤ => y = -3 ∨ y = 3
    ¬ Cut bad 0 3 2 3 ∧ ¬ Screen4 bad 0 3 7 := by
  simp only [Cut,Screen4,AllPlacements]
  constructor
  · rintro ⟨i,j,hi,hi',hj,hj',hl,_⟩; omega
  · rintro (h | ⟨u,hu,hu',hk⟩)
    · omega
    by_cases h : 3 ≤ u
    · exact hk (-3) (by omega) (by omega) (Or.inl rfl)
    · exact hk 3 (by omega) (by omega) (Or.inr rfl)

/-- Projecting the fine colour to any coarser one preserves a full run. -/
theorem Run.project {c : ℤ → α} {p l n : ℤ} (h : Run p c l n) (π : α → β) :
    Run p (π ∘ c) l n :=
  ⟨h.1,h.2.1,h.2.2.1,fun i hl hr => congrArg π (h.2.2.2 i hl hr)⟩

/-- If the coarse path accepts an anchor, a fine run through it lies
wholly inside the completed coarse run. Scanning the latter suffices. -/
theorem fine_inside_coarse {p l n u m x : ℤ} {c : ℤ → α} (π : α → β)
    (hc : Complete p (π ∘ c) u m) (hf : Run p c l n)
    (hx : u ≤ x) (hx' : x < u+m) (hl : l ≤ x) (hl' : x < l+n) :
    u ≤ l ∧ l+n ≤ u+m := hc.contains (hf.project π) hx hx' hl hl'

/-- Queue the whole coarse obligation, or the remaining fine-only bit.
A single union preserves both obligations, including their overlap. -/
theorem split_masks (coarse fine : Prop) :
    (coarse ∨ (fine ∧ ¬coarse) ↔ coarse ∨ fine) ∧
    ¬ (coarse ∧ (fine ∧ ¬coarse)) := by
  by_cases h : coarse <;> simp [h]

/-- A concrete order-six storage code with a low parity bit. -/
def code6 (c : ℕ) := c % 2 + 2 * (c % 3)

/-- Equality of codes exactly captures congruence modulo six. -/
theorem code6_spec (a b : ℕ) :
    code6 a < 6 ∧ code6 a / 2 = a % 3 ∧ code6 a % 2 = a % 2 ∧
    (code6 a = code6 b ↔ a%6 = b%6) := by
  unfold code6; omega

theorem code6_surjective (z : ℕ) (hz : z < 6) : ∃ c < 6, code6 c = z := by
  have h : code6 (code6 z) = z := by interval_cases z <;> decide
  exact ⟨code6 z,(code6_spec z z).1,h⟩

/-- Fine equality implies coarse equality, including orders 2|4, 3|6 and 4|8. -/
theorem refine_mod {r s : ℕ} (h : r ∣ s) {a b : ℕ} (hf : a%s = b%s) :
    a%r = b%r := by rw [← Nat.mod_mod_of_dvd a h,hf,Nat.mod_mod_of_dvd _ h]

/-- A coarse-only pattern can be lost by intersecting the two masks. -/
theorem coarse_only : (0:ℕ)%3 = 3%3 ∧ (0:ℕ)%6 ≠ 3%6 := by decide

end
end RationalAnchors
