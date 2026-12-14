module

public import RationalAnchors.Runs
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Indexing, word sizes and the anchor length policy -/
namespace RationalAnchors
@[expose] public section

/-- Mode 13, with the half-length fallback used by the retained workers. -/
def proposal (q : ℕ) :=
  let h := (q+1)/2
  let v := q - 2^(Nat.log 2 (q-h+1)) + 1
  min q (max 3 (if h ≤ v ∧ v ≤ h+2 then v else h))

theorem proposal_bounds {q : ℕ} (h : 3 ≤ q) :
    3 ≤ proposal q ∧ proposal q ≤ q := by
  simp only [proposal]
  omega

theorem proposal_fallback : proposal 12 = 6 ∧ proposal 13 = 7 := by decide

/-- The two update rules for any monotone change in the geometric threshold. -/
theorem epoch_invariant {t q q' : ℕ} (h : 3 ≤ t) (h' : t ≤ q) (hu : q ≤ q') :
    3 ≤ t ∧ t ≤ q' ∧ 3 ≤ max t (proposal q') ∧ max t (proposal q') ≤ q' := by
  have := proposal_bounds (by omega : 3 ≤ q')
  omega

/-- Position in a row of C chunks of 32 lanes at a given round. -/
def rank (C a b k : ℕ) := 32*a + b + 32*C*k

/-- Successive quotient/remainder operations decode every legal triple. -/
theorem decode_rank {C a b : ℕ} (ha : a < C) (hb : b < 32) (k : ℕ) :
    rank C a b k / 32 % C = a ∧ rank C a b k % 32 = b ∧
    rank C a b k / 32 / C = k := by
  have hc : C ≠ 0 := by omega
  have hr : rank C a b k = b + 32*(a+C*k) := by unfold rank; ring
  rw [hr, Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hb,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  exact ⟨rfl,rfl,rfl⟩

/-- The inverse exists for every rank. Together with decode_rank this is a
bijection, and imposing an upper bound on rank preserves uniqueness. -/
theorem rank_surjective {C : ℕ} (hc : 0 < C) (i : ℕ) :
    i/32%C < C ∧ i%32 < 32 ∧ rank C (i/32%C) (i%32) (i/32/C) = i := by
  refine ⟨Nat.mod_lt _ hc,Nat.mod_lt _ (by decide),?_⟩
  unfold rank
  linarith [Nat.mod_add_div i 32, Nat.mod_add_div (i/32) C]

/-- Word packing is maximised by greatest length then least witness. -/
def packed (n w : ℕ) := n*2^32 + (2^32-1-w)

theorem packed_lt {l n w v : ℕ} (hw : w < 2^32) (hv : v < 2^32) :
    packed l w < packed n v ↔ l < n ∨ (l = n ∧ v < w) := by
  unfold packed; omega

theorem packed_fits {n w : ℕ} (hn : n < 2^32) : packed n w < 2^64 := by
  unfold packed; omega

theorem witness_fits {α : Type} {p l n : ℤ} {c : ℤ → α} (hp : p < 2^33)
    (hodd : p % 2 = 1) (h : Run p c l n) : 1 ≤ canon p l n ∧ canon p l n ≤ (p-1)/2 ∧ canon p l n < 2^32 := by
  obtain ⟨hl,hn,hu,_⟩ := h
  unfold canon partner
  omega

theorem threshold_fits {p r M L : ℤ} (hM : M < 2^32) (hL : L ≤ M) :
    threshold p r M L ≤ 2^33 ∧ threshold p r M L < 2^64 := by
  unfold threshold; split <;> omega

/-- The guards in the wider implementation bound all certificate products.
The shape check keeps the unsigned subtraction nonnegative. -/
theorem certificate_words {H B D p : ℕ} (hh : H ≤ 255) (hb : B ≤ 2^20)
    (hd : D ≤ 2^20) (hp : p < 2^33) (hs : H*D ≤ 2*B) :
    H*D < 2^28 ∧ H*D^2 < 2^48 ∧ 4*B*D ≤ 2^42 ∧ 4*p < 2^35 ∧
    H*D^2 ≤ 4*B*D ∧ 4*p+H*D^2 < 2^64 ∧ p*D+B < 2^54 := by
  have h₁ := Nat.mul_le_mul hh hd
  have h₂ := Nat.mul_le_mul h₁ hd
  have h₃ := Nat.mul_le_mul hb hd
  have h₄ := Nat.mul_le_mul hp.le hd
  have h₅ := Nat.mul_le_mul_right D hs
  rw [Nat.mul_assoc 2 B D] at h₅
  simp only [pow_two, ← Nat.mul_assoc H D D, Nat.mul_assoc 4 B D]
  omega

theorem offsets {q d B : ℕ} (hq : q ≤ 256) (hd : d ≤ 2^20) (hb : B ≤ 2^20) :
    B + (q+31)*d < 2^29 ∧ d < 2^30 ∧ 2^21 * 16 = (32:ℕ)*2^20 := by
  have := Nat.mul_le_mul (show q+31 ≤ 287 by omega) hd
  omega

end
end RationalAnchors
