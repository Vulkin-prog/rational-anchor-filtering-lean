module

public import RationalAnchors.Example
public import RationalAnchors.Oracle
public import RationalAnchors.Montgomery
public import RationalAnchors.Words
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cardinalities, cost bounds and witnesses for the specifications
-/

namespace RationalAnchors
open Finset Polynomial
public section

/-- At every represented nonzero colour, the fibre has k elements.
Multiplication by a representative embeds the kth roots of unity. -/
theorem fibre_size {p k : ℕ} [Fact p.Prime] (hd : k ∣ p-1)
    {a : ZMod p} (ha : a ≠ 0) : (nthRootsFinset k (a^k)).card = k := by
  have hp := (Fact.out : p.Prime).two_le
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨g,hg⟩ := root_exists hd
  refine le_antisymm ?_ ?_
  · rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots k _)
  · have hc := hg.card_nthRootsFinset
    apply hc.ge.trans
    apply card_le_card_of_injOn (fun x => a*x)
    · intro x hx
      rw [mem_coe,mem_nthRootsFinset hk] at hx ⊢
      rw [mul_pow,hx,mul_one]
    · exact (mul_right_injective₀ ha).injOn

/-- The neutral colour is exactly the subgroup of rth powers. -/
theorem kernel_powers {p r : ℕ} [Fact p.Prime] (hd : r ∣ p-1)
    {x : ZMod p} (hx : x ≠ 0) :
    x ^ ((p-1)/r) = 1 ↔ ∃ y : ZMod p, y^r = x := by
  have hp := (Fact.out : p.Prime).two_le
  have hr : 0 < r := Nat.pos_of_dvd_of_pos hd (by omega)
  have hk := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr
  constructor
  · have : NeZero ((p-1)/r) := ⟨hk.ne'⟩
    obtain ⟨a,ha⟩ := root_exists (Nat.div_dvd_of_dvd hd)
    rw [Nat.div_div_self hd (by omega)] at ha
    intro he
    obtain ⟨i,_,hi⟩ := ha.eq_pow_of_pow_eq_one he
    exact ⟨(a:ZMod p)^i, by rwa [← pow_mul, mul_comm, pow_mul]⟩
  · rintro ⟨y,rfl⟩
    have hy : y ≠ 0 := by
      intro he
      simp [he,zero_pow hr.ne'] at hx
    rw [← pow_mul,Nat.mul_div_cancel' hd]
    exact ZMod.pow_card_sub_one_eq_one hy

/-- Any wheel modulus dividing the denominator preserves primitive pairs.
This includes the wheel gcd(d,6). -/
theorem wheel {b d w : ℤ} (hg : Int.gcd b d = 1) (hw : w ∣ d) :
    Int.gcd b w = 1 := by
  apply Nat.dvd_one.mp
  rw [← hg]
  exact Int.dvd_gcd (Int.gcd_dvd_left b w) ((Int.gcd_dvd_right b w).trans hw)

/-- A finite collection of distinct scheduled pairs fits inside B·D.
For words, take one distinct representative pair per nonempty word. -/
theorem rectangle_bound {q t φ : ℤ → ℤ} {B D : ℕ} {S : Finset (ℤ × ℤ)}
    (ht : ∀ d : ℤ, 1 ≤ d → d ≤ D → 3 ≤ t d)
    (hs : ∀ a ∈ S, Eligible B D (q a.1) (t a.1) (φ a.1) a.1 a.2) :
    S.card ≤ B*D := by
  have hsub : S ⊆ Icc (1:ℤ) D ×ˢ Icc (1:ℤ) B := by
    rintro ⟨d,b⟩ h
    obtain ⟨hd,hd',hl,hu,_⟩ := hs (d,b) h
    have hm : 1 ≤ (t d - 1)*d := by
      have := ht d hd hd'
      exact one_le_mul_of_one_le_of_one_le (by omega) hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd,hd'⟩,mem_Icc.mpr ⟨by dsimp at *; omega,hu⟩⟩
  simpa [card_product, Int.card_Icc, Nat.mul_comm] using card_le_card hsub

/-- Exact algebra behind the unrounded volume comparison. The equations
for D and B encode the two positive square roots without taking a root. -/
theorem volume_proxy {B D H p n : ℚ} (hn : 0 < n) (hD : H * D^2 * n^2 = 4*p)
    (hB : 4*B*D = 4*p + H*D^2) :
    B*D = p*(1+1/n^2) := by
  field_simp
  nlinarith [congrArg (fun x : ℚ => x*n^2) hB]

private theorem grid_min (L U N : ℤ) (hl : L ≤ 0) (hu : 0 ≤ U) (hnn : 0 ≤ N) :
    ∃ rn : ℚ → ℚ, (rn 0 = 0 ∧ ∀ x : ℚ, 1/2^36 ≤ x → x ≤ 2^68 →
      ∀ e k : ℤ, L ≤ e → e ≤ U → 0 ≤ k → k ≤ N → |rn x - x| ≤ |(k:ℚ)*2^e - x|) ∧ ∀ x : ℚ,
      ∃ e k : ℤ, L ≤ e ∧ e ≤ U ∧ 0 ≤ k ∧ k ≤ N ∧ rn x = k*2^e := by
  let S := Icc L U ×ˢ Icc (0:ℤ) N
  let val : ℤ × ℤ → ℚ := fun a => (a.2:ℚ)*2^a.1
  have hn : (0,0) ∈ S := by
    unfold S
    rw [mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨hl,hu⟩,le_rfl,hnn⟩
  have hex (x : ℚ) := S.exists_min_image (fun a => |val a-x|) ⟨(0,0),hn⟩
  choose f hf hmin using hex
  refine ⟨fun x => val (f x), ⟨?_,?_⟩,?_⟩
  · have h := hmin 0 (0,0) hn
    rw [show val (0,0) = 0 by simp [val], sub_zero, sub_zero, abs_zero] at h
    exact abs_nonpos_iff.mp h
  · intro x _ _ e k he he' hk hk'
    exact hmin x (e,k) (mem_product.mpr ⟨mem_Icc.mpr ⟨he,he'⟩,mem_Icc.mpr ⟨hk,hk'⟩⟩)
  · intro x
    obtain ⟨he,hk⟩ := mem_product.mp (hf x)
    exact ⟨(f x).1,(f x).2,(mem_Icc.mp he).1,(mem_Icc.mp he).2,
      (mem_Icc.mp hk).1,(mem_Icc.mp hk).2,rfl⟩

/-- Nearest rounding is satisfiable even if one requires the result to
belong to the finite grid used for comparison. No tie policy is needed. -/
theorem rounding_exists :
    ∃ rn : ℚ → ℚ, Nearest64 rn ∧ ∀ x : ℚ,
      ∃ e k : ℤ, -100 ≤ e ∧ e ≤ 68 ∧ 0 ≤ k ∧ k ≤ 2^53 ∧ rn x = k*2^e := by
  exact grid_min (-100) 68 (2^53) (by decide) (by decide) (by decide)

/-- For the literal example the exactness theorem has a nonempty instance.
The reports include each maximal run through a surviving scheduled anchor.
There is no axiom asserting that every maximum is reported. -/
theorem example_execution :
    let c := powerLabel 101 50
    let q := fun _ : ℤ => (5:ℤ)
    let t := fun _ : ℤ => (3:ℤ)
    let s := fun _ : ℤ => (7:ℤ)
    let φ := fun _ : ℤ => (1:ℤ)
    Snapshots 101 4 5 c q t s ∧
    ∃ gen keep out, Successful 101 25 4 c q t s φ gen keep out ∧ Reduction 101 out 7 19 := by
  obtain ⟨hbest,_,_,_,_,_,_⟩ := literal_profile
  have hs : Snapshots 101 4 5 (powerLabel 101 50) (fun _ => 5) (fun _ => 3) (fun _ => 7) :=
    fun _ _ _ => ⟨by norm_num,by norm_num,by norm_num,by norm_num,19,7,hbest.1,by norm_num⟩
  have h := reference_execution (B:=25) (fun _ => 1) hs
    (fun x y => powerLabel 101 50 y ≠ powerLabel 101 50 x) (fun _ _ h => h)
  dsimp only at h ⊢
  refine ⟨hs, _, _, _, h, ?_, ?_⟩
  · have hem := every_maximum (p:=101) (H:=4) (D:=4) (B:=25) (by decide) (by decide)
      (by decide) (by decide) (by decide) (power_mirror _ _) hs h hbest.1
      (fun i n h => (hbest.2 i n h).1)
    rcases hem with he | he
    · exact ⟨19,he,by decide +revert⟩
    · exact ⟨76,he,by decide +revert⟩
  · intro l n ho
    exact hbest.2 _ _ ((h.2.2.2 _ _ ho).canonical (power_mirror _ _))

end
end RationalAnchors
