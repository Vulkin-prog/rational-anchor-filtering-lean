module

public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith

/-!
# Ordinary runs, reflection and canonical ties

Intervals are half open. The ordinary domain is [1,p), so its reflection
sends [l,l+n) to [p+1-l-n,p+1-l). A complete run meets an actual colour
change or the domain boundary at each end.
-/

namespace RationalAnchors
variable {α : Type}

@[expose] public section

/-- A nonempty monochromatic interval [l,l+n) in [1,p). -/
def Run (p : ℤ) (c : ℤ → α) (l n : ℤ) : Prop :=
  1 ≤ l ∧ 0 < n ∧ l+n ≤ p ∧ ∀ y, l ≤ y → y < l+n → c y = c l

/-- A maximal ordinary run, with both boundary tests included. -/
def Complete (p : ℤ) (c : ℤ → α) (l n : ℤ) : Prop :=
  Run p c l n ∧ (l = 1 ∨ c (l-1) ≠ c l) ∧ (l+n = p ∨ c (l+n) ≠ c l)

/-- Reflection preserves colour equality on the ordinary domain. -/
def Mirror (p : ℤ) (c : ℤ → α) : Prop :=
  ∀ i j, 1 ≤ i → i < p → 1 ≤ j → j < p → c i = c j → c (p-i) = c (p-j)

/-- Left endpoint of the reflected interval. -/
def partner (p l n : ℤ) := p+1-l-n

/-- Least start in a reflection orbit. -/
def canon (p l n : ℤ) := min l (partner p l n)

/-- Maximum length with least start among all ties. -/
def Best (p : ℤ) (c : ℤ → α) (M w : ℤ) : Prop :=
  Run p c w M ∧ ∀ l n, Run p c l n → n ≤ M ∧ (n = M → w ≤ l)

/-- The prefix and its first mismatch, or the end of the sequence. -/
def PrefixCheck (p : ℤ) (c : ℤ → α) (L : ℤ) : Prop :=
  Run p c 1 L ∧ (1+L = p ∨ c (1+L) ≠ c 1)

/-- Combined Rabung threshold, with exactly the two cases of equation (2). -/
def threshold (p r M L : ℤ) :=
  max (M+1) (if r ∣ (p-1)/2 then 2*L+2 else L+2)

variable {p l n x y t M w : ℤ} {c : ℤ → α}

theorem Run.restrict (h : Run p c l n) (hl : l ≤ x) (ht : 0 < t)
    (hu : x+t ≤ l+n) : Run p c x t := by
  obtain ⟨hl',_,hu',hc⟩ := h
  exact ⟨by omega, ht, by omega, fun z hz hz' =>
    (hc z (by omega) (by omega)).trans (hc x hl (by omega)).symm⟩

theorem Run.reflect (h : Run p c l n) (hm : Mirror p c) :
    Run p c (partner p l n) n := by
  obtain ⟨hl,hn,hu,hc⟩ := h
  unfold partner
  refine ⟨by omega,hn,by omega,?_⟩
  intro z hz hz'
  have he := hm (p-z) (l+n-1) (by omega) (by omega) (by omega) (by omega)
    ((hc _ (by omega) (by omega)).trans (hc _ (by omega) (by omega)).symm)
  rwa [show p-(p-z) = z by omega, show p-(l+n-1) = p+1-l-n by omega] at he

theorem Run.canonical (h : Run p c l n) (hm : Mirror p c) : Run p c (canon p l n) n := by
  unfold canon
  rcases le_total l (partner p l n) with hle | hle
  · rw [min_eq_left hle]; exact h
  · rw [min_eq_right hle]; exact h.reflect hm

theorem canon_partner (p l n : ℤ) : canon p (partner p l n) n = canon p l n := by
  unfold canon partner; omega

theorem Best.canonical (h : Best p c M w) (hm : Mirror p c) : canon p w M = w :=
  min_eq_left ((h.2 _ _ (h.1.reflect hm)).2 rfl)

theorem exists_best (p : ℤ) (hp : 2 ≤ p) (c : ℤ → α) : ∃ M w, Best p c M w := by
  have one : Run p c 1 1 := by
    refine ⟨le_rfl,by omega,by omega,?_⟩
    intro z h h'; rw [show z = 1 by omega]
  obtain ⟨m,hm,hu⟩ := Int.exists_greatest_of_bdd (P:=fun k => ∃ j, Run p c j k)
    ⟨p,by rintro k ⟨j,hj,hk,hjk,_⟩; omega⟩ ⟨1,1,one⟩
  obtain ⟨u,hc,hmin⟩ := Int.exists_least_of_bdd (P:=fun i => Run p c i m)
    ⟨1,fun _ h => h.1⟩ hm
  refine ⟨m,u,hc,fun i k h => ⟨hu k ⟨i,h⟩,?_⟩⟩
  rintro rfl
  exact hmin i h

theorem exists_prefix (p : ℤ) (hp : 2 ≤ p) (c : ℤ → α) : ∃ L, PrefixCheck p c L := by
  have one : Run p c 1 1 := by
    refine ⟨le_rfl,by omega,by omega,?_⟩
    intro z h h'; rw [show z = 1 by omega]
  obtain ⟨m,hm,hu⟩ := Int.exists_greatest_of_bdd (P:=Run p c 1)
    ⟨p,by rintro k ⟨_,_,hk,_⟩; omega⟩ ⟨1,one⟩
  refine ⟨m,hm,?_⟩
  obtain ⟨_,hn,hp',hc⟩ := hm
  by_cases he : 1+m = p
  · exact Or.inl he
  right
  intro h
  have hm' : Run p c 1 (m+1) := by
    refine ⟨le_rfl,by omega,by omega,?_⟩
    intro j hj hj'
    rcases lt_or_ge j (1+m) with hlt | hge
    · exact hc j hj hlt
    · rwa [show j = 1+m by omega]
  have := hu _ hm'
  omega

theorem PrefixCheck.longest {L : ℤ} (h : PrefixCheck p c L) (hr : Run p c 1 n) : n ≤ L := by
  obtain ⟨⟨_,hL,_,_⟩,hL'⟩ := h
  obtain ⟨_,_,hn,hc⟩ := hr
  by_contra! h
  rcases hL' with he | he
  · omega
  · exact he (hc _ (by omega) (by omega))

theorem PrefixCheck.unique {L L' : ℤ} (h : PrefixCheck p c L) (h' : PrefixCheck p c L') :
    L = L' := le_antisymm (h'.longest h.1) (h.longest h'.1)

/-- Extending an anchor to two true boundaries recovers any overlapping
run in full. This step uses both tests and never wraps through zero. -/
theorem Complete.contains (h : Complete p c l n) (hr : Run p c w M)
    (hx : l ≤ x) (hx' : x < l+n) (hw : w ≤ x) (hw' : x < w+M) :
    l ≤ w ∧ w+M ≤ l+n := by
  obtain ⟨⟨hl,hn,hp,hc⟩,hleft,hright⟩ := h
  obtain ⟨hw1,_,hwp,hc'⟩ := hr
  have he : c w = c l := (hc' x hw hw').symm.trans (hc x hx hx')
  constructor
  · by_contra! he'
    rcases hleft with h' | h'
    · omega
    exact h' ((hc' _ (by omega) (by omega)).trans he)
  · by_contra! he'
    rcases hright with h' | h'
    · omega
    exact h' ((hc' _ (by omega) (by omega)).trans he)

/-- A run of length at least q containing the anchor admits a q-placement
containing it, even when the anchor lies at a boundary. -/
theorem placement {q : ℤ} (hr : Run p c l n) (hx : l ≤ x) (hx' : x+t ≤ l+n)
    (ht : 0 < t) (htq : t ≤ q) (hqn : q ≤ n) :
    ∃ z, Run p c z q ∧ z ≤ x ∧ x+t ≤ z+q := by
  exact ⟨min x (l+n-q),hr.restrict (by omega) (by omega) (by omega),by omega,by omega⟩

/-- Lemma 4.2. The two mismatches are compared with the anchor colour.
The budget conclusion is kept separate from the sharp length bound. -/
theorem bilateral_rejection {i j U V q : ℤ} (hr : Run p c l n)
    (hx : l ≤ x) (hx' : x+t ≤ l+n) (ht : 1 ≤ t) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hleft : c (x-i) ≠ c x) (hright : c (x+t-1+j) ≠ c x) :
    n ≤ t+i+j-2 ∧ (i ≤ U → j ≤ V → U+V ≤ q-t+1 → n < q) := by
  have hcx := hr.2.2.2 x hx (by omega)
  have hl : x-i < l := by
    by_contra! h
    exact hleft ((hr.2.2.2 _ h (by omega)).trans hcx.symm)
  have hu : l+n ≤ x+t-1+j := by
    by_contra! h
    exact hright ((hr.2.2.2 _ (by omega) h).trans hcx.symm)
  omega

end
end RationalAnchors
