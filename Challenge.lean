module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Round
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Rational anchors for exact power-residue scans

This independent statement file uses Mathlib only. Each advertised
statement has its complete proof in Solution and the research library.
-/

namespace RationalAnchors
@[expose] public section
variable {α : Type}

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

/-- Admissible primitive endpoint after folding, with no zero among the
t signed entries. The period is the one belonging to denominator d. -/
def Eligible (B D q t φ d b : ℤ) : Prop :=
  1 ≤ d ∧ d ≤ D ∧ (t-1)*d ≤ 2*b ∧ b ≤ B ∧ Int.gcd b d = 1 ∧
  Selected q t φ d b ∧ ∀ j : ℤ, 0 ≤ j → j < t → |b-j*d| ≤ B ∧ b-j*d ≠ 0

/-- Ordinary completion begins at x with first numerator -b.
In particular a cyclic interval crossing zero is inadmissible. -/
def Aligned (p t d b x : ℤ) : Prop :=
  1 ≤ x ∧ x+t ≤ p ∧ -b ≡ d*x [ZMOD p]

/-- A q-window containing the anchor that is entirely monochromatic. -/
def Feasible (p : ℤ) (c : ℤ → α) (q t x : ℤ) : Prop :=
  ∃ z, Run p c z q ∧ z ≤ x ∧ x+t ≤ z+q

/-- The geometric threshold q may be lower than the per-profile screening
threshold s, which is bounded by the length of a previously verified run. Denominators in the same epoch can share the same data. -/
def Snapshots (p D Q : ℤ) (c : ℤ → α) (q t s : ℤ → ℤ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ D → 3 ≤ t d ∧ t d ≤ q d ∧ q d ≤ Q ∧ q d ≤ s d ∧
    ∃ l n, Run p c l n ∧ s d ≤ n

/-- Operational assumptions for a single profile. Generation covers the
scheduled domain, filters preserve real placements, completion reaches both
boundaries, and only real runs enter the reduction. The last condition also
allows pilot runs that are shorter than a maximal run. -/
def Successful (p B D : ℤ) (c : ℤ → α) (q t s φ : ℤ → ℤ)
    (generated retained reported : ℤ → ℤ → Prop) : Prop :=
  (∀ d b, Eligible B D (q d) (t d) (φ d) d b → generated d b) ∧
  (∀ d b x, generated d b → Aligned p (t d) d b x →
    Feasible p c (s d) (t d) x → retained d b) ∧
  (∀ d b x, retained d b → Aligned p (t d) d b x → Run p c x (t d) →
    ∃ l n, reported l n ∧ Complete p c l n ∧ l ≤ x ∧ x+t d ≤ l+n) ∧
  (∀ l n, reported l n → Run p c l n)

/-- Lexicographic maximisation with least canonical start as tie-breaker.
The stored witness may be either orientation of an emitted run before folding. -/
def Reduction (p : ℤ) (reported : ℤ → ℤ → Prop) (N W : ℤ) : Prop :=
  (∃ l, reported l N ∧ W = canon p l N) ∧
  (∀ l n, reported l n → n ≤ N ∧ (n = N → W ≤ canon p l n))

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

/-- On the required input range, zero is exact and the returned value is
at least as close as every candidate k·2^e in the indicated grid. All these
candidates are representable in binary64, including k = 2^53. -/
def Nearest64 (rn : ℚ → ℚ) : Prop :=
  rn 0 = 0 ∧ ∀ x : ℚ, 1/2^36 ≤ x → x ≤ 2^68 →
    ∀ e k : ℤ, -100 ≤ e → e ≤ 68 → 0 ≤ k → k ≤ 2^53 →
      |rn x - x| ≤ |(k:ℚ)*2^e - x|

/-- The order of operations matches the precomputed-reciprocal oracle. -/
noncomputable def estimate (rn : ℚ → ℚ) (a b p : ℤ) : ℚ :=
  rn (rn ((a:ℚ)*b) * rn (1 / (p:ℚ)))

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

/-- Field-valued power label for an arbitrary exponent k. -/
def powerLabel (p k : ℕ) (x : ℤ) := (x : ZMod p) ^ k

/-- Theorem 3.1, with H = Q−1. Neither HD ≤ 2B nor H ≥ 2 is required
by the discrete argument. The denominator also satisfies d < D. -/
theorem Results.integer_coverage {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (ha : 4*p + H*D^2 < 4*B*D)
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d < D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 := by sorry

/-- D+1 rows suffice when denominators up to D are allowed. -/
theorem Results.inclusive_cover {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hcount : p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B + 1))
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d ≤ D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 := by sorry

/-- The published example admits radius 25 for every five-window.
Radius 24 already fails at x = 38, even without the gcd constraint. -/
theorem Results.radius_101 :
    (∀ x : ℤ, 1 ≤ x → x + 4 < 101 →
      ∃ a d : ℤ, 1 ≤ d ∧ d ≤ 4 ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD 101] ∧
        ∀ j : ℤ, 0 ≤ j → j ≤ 4 → |a+j*d| ≤ 25 ∧ a+j*d ≠ 0) ∧
    (∀ a d : ℤ, 1 ≤ d → d ≤ 4 → a ≡ d*38 [ZMOD 101] →
      25 ≤ max |a| |a+4*d|) := by sorry

/-- Selection hits a primitive row in a folded orientation. b is the
first possible right endpoint in the q-window, before folding. -/
theorem Results.symmetric_schedule (q t φ : ℤ) {d b : ℤ} (hd : 0 < d) (ht : t ≤ q)
    (hg : Int.gcd b d = 1) :
    (Selected q t φ d (flip t d b) ↔ Selected q t φ d b) ∧
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ q-t ∧ Selected q t φ d (b+i*d) ∧
      Selected q t φ d (folded t d (b+i*d)) ∧ (t-1)*d ≤ 2*folded t d (b+i*d) ∧
      Int.gcd (folded t d (b+i*d)) d = 1 := by sorry

/-- Lemma 4.2. Two mismatches bound the length of every run containing the anchor. -/
theorem Results.bilateral_rejection {p l n x t : ℤ} {c : ℤ → α} {i j U V q : ℤ} (hr : Run p c l n)
    (hx : l ≤ x) (hx' : x+t ≤ l+n) (ht : 1 ≤ t) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hleft : c (x-i) ≠ c x) (hright : c (x+t-1+j) ≠ c x) :
    n ≤ t+i+j-2 ∧ (i ≤ U → j ≤ V → U+V ≤ q-t+1 → n < q) := by sorry

/-- Mode 1 uses balanced budgets when s > t. -/
theorem Results.balanced_safe {p s t x : ℤ} {c : ℤ → α} {bad : ℤ → Prop}
    (ht : 1 ≤ t) (h : Feasible p c s t x) (hb : Honest c x bad) :
    ¬ Cut bad x t ((s-t+1)/2) (s-t+1-(s-t+1)/2) := by sorry

/-- Concrete separation. For t = 3 and s = 7 the two budgets are 2 and 3.
Known mismatches at distances 3 and 1 exclude every length-seven placement
but evade the balanced left budget. -/
theorem Results.filters_differ :
    let bad := fun y : ℤ => y = -3 ∨ y = 3
    ¬ Cut bad 0 3 2 3 ∧ ¬ Screen4 bad 0 3 7 := by sorry

/-- Theorem 4.3. The four outputs are forced by the local success conditions,
the reduction rule and a direct prefix check. M,w and L are the mathematical
answers. N,W,P and K are the reported answers. The proof is profilewise. -/
theorem Results.exact_success {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hQ : H+1 < p)
    (hcert : 4*p + H*D^2 < 4*B*D ∨
      p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B+1))
    {c : ℤ → α} (hm : Mirror p c)
    {q t s φ : ℤ → ℤ} {generated retained reported : ℤ → ℤ → Prop}
    (hs : Snapshots p D ((H:ℤ)+1) c q t s)
    (hok : Successful p B D c q t s φ generated retained reported)
    {M w L N W P K r : ℤ}
    (hbest : Best p c M w) (hL : PrefixCheck p c L)
    (hred : Reduction p reported N W) (hP : PrefixCheck p c P)
    (hK : K = threshold p r N P) :
    N = M ∧ W = w ∧ P = L ∧ K = threshold p r M L := by sorry

/-- Start with a successful computation, without taking any mathematical
answer as input. The output reduction exists, has the globally least
witness, and every competing reduction or prefix agrees. -/
theorem Results.exact_profile {p H B D r : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hQ : H+1 < p)
    (hcert : 4*p + H*D^2 < 4*B*D ∨
      p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B+1))
    {q t s φ : ℤ → ℤ} {generated retained reported : ℤ → ℤ → Prop}
    (hs : Snapshots p D ((H:ℤ)+1) (powerLabel p ((p-1)/r)) q t s)
    (hok : Successful p B D (powerLabel p ((p-1)/r)) q t s φ generated retained reported) :
    let c := powerLabel p ((p-1)/r)
    ∃ M w L K, Best p c M w ∧ PrefixCheck p c L ∧ Reduction p reported M w ∧
      K = threshold p r M L ∧
      ∀ N W P, Reduction p reported N W → PrefixCheck p c P →
        N = M ∧ W = w ∧ P = L ∧ threshold p r N P = K := by sorry

/-- Lemma 8.1. The precomputed-reciprocal quotient fits the unsigned cast,
the signed low difference recovers the small remainder, and the two
conditional corrections return the least nonnegative residue. -/
theorem Results.corrected_reciprocal {rn : ℚ → ℚ} (h : Nearest64 rn)
    {a b p : ℤ} (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbp : b < p) (hp : p < 2^33) :
    0 ≤ ⌊estimate rn a b p⌋ ∧ ⌊estimate rn a b p⌋ < 2^64 ∧
    -p ≤ a*b-⌊estimate rn a b p⌋*p ∧ a*b-⌊estimate rn a b p⌋*p < 2*p ∧
    oracle rn a b p = a*b % p := by sorry

/-- The example in Section 3, including maximality and the least witness,
by a kernel-checked scan of all possible starts of a seven-term run. -/
theorem Results.literal_profile :
    Best 101 (powerLabel 101 50) 7 19 ∧ PrefixCheck 101 (powerLabel 101 50) 1 ∧
    threshold 101 2 7 1 = 8 ∧ Eligible 25 4 5 3 1 4 17 ∧ Aligned 101 3 4 17 21 ∧
    Complete 101 (powerLabel 101 50) 19 7 ∧ partner 101 19 7 = 76 := by sorry

end
end RationalAnchors
