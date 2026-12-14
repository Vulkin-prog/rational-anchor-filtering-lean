module

public import RationalAnchors.Runs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-residue labels

The label x ↦ x^((p-1)/r) takes values in the field itself. Replacing
these values by their exponents in any primitive order-r image basis
preserves equality, and sends the value at 1 to exponent zero.
-/
namespace RationalAnchors
open Polynomial Finset
@[expose] public section

/-- Field-valued power label for an arbitrary exponent k. -/
def powerLabel (p k : ℕ) (x : ℤ) := (x : ZMod p) ^ k

theorem power_mirror (p k : ℕ) : Mirror p (powerLabel p k) := by
  intro i j _ _ _ _ h
  unfold powerLabel at *
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub]
  rw [neg_pow, h, ← neg_pow]

theorem power_one (p k : ℕ) : powerLabel p k 1 = 1 := by simp [powerLabel]

/-- A common nonzero denominator preserves and reflects colour equality.
Signed numerators are allowed. -/
theorem signed_lookup {p : ℕ} [Fact p.Prime] {a b d x y : ℤ} (k : ℕ)
    (hd : 0 < d) (hdp : d < p) (ha : a ≡ d*x [ZMOD p]) (hb : b ≡ d*y [ZMOD p]) :
    powerLabel p k a = powerLabel p k b ↔ powerLabel p k x = powerLabel p k y := by
  have hn : (d : ZMod p) ≠ 0 := by
    intro he
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp he
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
    omega
  unfold powerLabel
  rw [(ZMod.intCast_eq_intCast_iff ..).mpr ha, (ZMod.intCast_eq_intCast_iff ..).mpr hb,
    Int.cast_mul, Int.cast_mul, mul_pow, mul_pow, mul_right_inj' (pow_ne_zero k hn)]

/-- Exponents in a full generator give exactly the same partition
as the power labels. The right-hand side uses ordinary natural congruence. -/
theorem character_equiv {p r : ℕ} [Fact p.Prime] (hr : r ∣ p-1)
    {g : (ZMod p)ˣ} (hg : orderOf g = p-1) (i j : ℕ) :
    ((g : ZMod p) ^ i) ^ ((p-1)/r) = ((g : ZMod p) ^ j) ^ ((p-1)/r) ↔
      i ≡ j [MOD r] := by
  have hp := (Fact.out : p.Prime).two_le
  have ho : orderOf (g ^ ((p-1)/r)) = r := by
    rw [← hg]
    exact orderOf_pow_orderOf_div (by omega) (by rwa [hg])
  rw [← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    Units.val_inj, pow_eq_pow_iff_modEq, ho]

/-- Reflection translates a discrete logarithm by half the group order. -/
theorem reflection_shift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : orderOf g = p-1) (i : ℕ) :
    (g : ZMod p) ^ (i + (p-1)/2) = - ((g : ZMod p) ^ i) := by
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hp2 := (Fact.out : p.Prime).two_le
  have h : IsPrimitiveRoot ((g : ZMod p) ^ ((p-1)/2)) 2 := by
    rw [IsPrimitiveRoot.iff_orderOf, ← Units.val_pow_eq_pow_val, orderOf_units, ← hg]
    exact orderOf_pow_orderOf_div (by omega) ⟨m, by omega⟩
  rw [pow_add,h.eq_neg_one_of_two_right, mul_neg_one]

/-- Testing only prime divisors of the small image order is sufficient. -/
theorem root_test {p m : ℕ} [Fact p.Prime] (hm : m ∣ p-1)
    {a : ZMod p} (ha : a ≠ 0)
    (ht : ∀ q : ℕ, q.Prime → q ∣ m → (a ^ ((p-1)/m)) ^ (m/q) ≠ 1) :
    IsPrimitiveRoot (a ^ ((p-1)/m)) m := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime _ ht
  rw [← pow_mul,Nat.div_mul_cancel hm]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- The order sought by the search exists and is attained by a trial value. -/
theorem root_exists {p m : ℕ} [Fact p.Prime] (hm : m ∣ p-1) :
    ∃ a : (ZMod p)ˣ, IsPrimitiveRoot ((a : ZMod p) ^ ((p-1)/m)) m := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at ha
  have hp := (Fact.out : p.Prime).two_le
  refine ⟨a,?_⟩
  rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf,
    ← ha]
  exact orderOf_pow_orderOf_div (by omega) (by rwa [ha])

/-- Every nonzero table entry lies in the cyclic list of length m. -/
theorem root_table {p m : ℕ} [Fact p.Prime] [NeZero m] (hm : m ∣ p-1)
    {z a : ZMod p} (hz : IsPrimitiveRoot z m) (ha : a ≠ 0) :
    ∃ i < m, z ^ i = a ^ ((p-1)/m) := by
  apply hz.eq_pow_of_pow_eq_one
  rw [← pow_mul,Nat.div_mul_cancel hm]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- Different bases of the same image differ by a unit power. -/
theorem relabel {p m : ℕ} [Fact p.Prime] [NeZero m] {z w : ZMod p}
    (hz : IsPrimitiveRoot z m) (hw : IsPrimitiveRoot w m) :
    ∃ u < m, u.Coprime m ∧ z ^ u = w := hz.isPrimitiveRoot_iff.mp hw

/-- Integer representatives in the ordinary domain are distinct in the field. -/
theorem cast_inj {p : ℕ} {a b : ℤ} (ha : 1 ≤ a) (hap : a < p)
    (hb : 1 ≤ b) (hbp : b < p) (he : (a : ZMod p) = b) : a = b := by
  have hm := ((ZMod.intCast_eq_intCast_iff a b p).mp he).eq
  rwa [Int.emod_eq_of_lt (by omega) hap,Int.emod_eq_of_lt (by omega) hbp] at hm

/-- All points of one run are distinct roots of X^k−c. -/
theorem power_run_bound {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {l n : ℤ} (h : Run p (powerLabel p k) l n) : n ≤ k := by
  obtain ⟨hl,hn,hu,hc⟩ := h
  let f : ℕ → ZMod p := fun i => ((l+(i:ℤ) : ℤ) : ZMod p)
  let A := nthRootsFinset k (powerLabel p k l)
  have hmap : Set.MapsTo f (↑(range n.toNat)) (↑A) := by
    intro i hi
    have := mem_range.mp hi
    apply (mem_nthRootsFinset hk _).mpr
    exact hc (l+i) (by omega) (by omega)
  have hinj : Set.InjOn f (↑(range n.toNat)) := by
    intro i hi j hj he
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    have : l+(i:ℤ) = l+(j:ℤ) := cast_inj (p:=p) (by omega) (by omega) (by omega) (by omega) he
    omega
  have hb : A.card ≤ k := by
    rw [show A = _ from nthRootsFinset_def k (powerLabel p k l)]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots k _)
  have hm := (card_le_card_of_injOn f hmap hinj).trans hb
  rw [card_range] at hm
  omega

/-- The widest arithmetic domain still leaves 32 bits for the length. -/
theorem length_fits {p r : ℕ} [Fact p.Prime] (hp : p < 2^33) (hr : 2 ≤ r)
    (hd : r ∣ p-1) {l n : ℤ} (h : Run p (powerLabel p ((p-1)/r)) l n) :
    n < 2^32 := by
  have hp2 := (Fact.out : p.Prime).two_le
  have he := Nat.div_mul_cancel hd
  have hk := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  have hb := power_run_bound hk h
  have := Nat.mul_le_mul_left ((p-1)/r) hr
  omega

end
end RationalAnchors
