module

public import RationalAnchors

/-! # Proofs of the advertised statements -/

namespace RationalAnchors
@[expose] public section
variable {α : Type}

/-- Theorem 3.1, with H = Q−1. Neither HD ≤ 2B nor H ≥ 2 is required
by the discrete argument. The denominator also satisfies d < D. -/
theorem Results.integer_coverage {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (ha : 4*p + H*D^2 < 4*B*D)
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d < D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 :=
  RationalAnchors.integer_coverage hp hB hD ha x hx hxp

/-- D+1 rows suffice when denominators up to D are allowed. -/
theorem Results.inclusive_cover {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hcount : p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B + 1))
    (x : ℤ) (hx : 1 ≤ x) (hxp : x + H < (p : ℤ)) :
    ∃ a d : ℤ, 1 ≤ d ∧ d ≤ D ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD p] ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ H → |a+j*d| ≤ (B:ℤ) ∧ a+j*d ≠ 0 :=
  RationalAnchors.inclusive_cover hp hB hD hcount x hx hxp

/-- The published example admits radius 25 for every five-window.
Radius 24 already fails at x = 38, even without the gcd constraint. -/
theorem Results.radius_101 :
    (∀ x : ℤ, 1 ≤ x → x + 4 < 101 →
      ∃ a d : ℤ, 1 ≤ d ∧ d ≤ 4 ∧ Int.gcd a d = 1 ∧ a ≡ d*x [ZMOD 101] ∧
        ∀ j : ℤ, 0 ≤ j → j ≤ 4 → |a+j*d| ≤ 25 ∧ a+j*d ≠ 0) ∧
    (∀ a d : ℤ, 1 ≤ d → d ≤ 4 → a ≡ d*38 [ZMOD 101] →
      25 ≤ max |a| |a+4*d|) :=
  RationalAnchors.radius_101

/-- Selection hits a primitive row in a folded orientation. b is the
first possible right endpoint in the q-window, before folding. -/
theorem Results.symmetric_schedule (q t φ : ℤ) {d b : ℤ} (hd : 0 < d) (ht : t ≤ q)
    (hg : Int.gcd b d = 1) :
    (Selected q t φ d (flip t d b) ↔ Selected q t φ d b) ∧
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ q-t ∧ Selected q t φ d (b+i*d) ∧
      Selected q t φ d (folded t d (b+i*d)) ∧ (t-1)*d ≤ 2*folded t d (b+i*d) ∧
      Int.gcd (folded t d (b+i*d)) d = 1 :=
  RationalAnchors.symmetric_schedule q t φ hd ht hg

/-- Lemma 4.2. Two mismatches bound the length of every run containing the anchor. -/
theorem Results.bilateral_rejection {p l n x t : ℤ} {c : ℤ → α} {i j U V q : ℤ} (hr : Run p c l n)
    (hx : l ≤ x) (hx' : x+t ≤ l+n) (ht : 1 ≤ t) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hleft : c (x-i) ≠ c x) (hright : c (x+t-1+j) ≠ c x) :
    n ≤ t+i+j-2 ∧ (i ≤ U → j ≤ V → U+V ≤ q-t+1 → n < q) :=
  RationalAnchors.bilateral_rejection hr hx hx' ht hi hj hleft hright

/-- Mode 1 uses balanced budgets when s > t. -/
theorem Results.balanced_safe {p s t x : ℤ} {c : ℤ → α} {bad : ℤ → Prop}
    (ht : 1 ≤ t) (h : Feasible p c s t x) (hb : Honest c x bad) :
    ¬ Cut bad x t ((s-t+1)/2) (s-t+1-(s-t+1)/2) :=
  RationalAnchors.balanced_safe ht h hb

/-- Concrete separation. For t = 3 and s = 7 the two budgets are 2 and 3.
Known mismatches at distances 3 and 1 exclude every length-seven placement
but evade the balanced left budget. -/
theorem Results.filters_differ :
    let bad := fun y : ℤ => y = -3 ∨ y = 3
    ¬ Cut bad 0 3 2 3 ∧ ¬ Screen4 bad 0 3 7 :=
  RationalAnchors.filters_differ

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
    N = M ∧ W = w ∧ P = L ∧ K = threshold p r M L :=
  RationalAnchors.exact_success hp hB hD hQ hcert hm hs hok hbest hL hred hP hK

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
        N = M ∧ W = w ∧ P = L ∧ threshold p r N P = K :=
  RationalAnchors.exact_profile hp hB hD hQ hcert hs hok

/-- Lemma 8.1. The precomputed-reciprocal quotient fits the unsigned cast,
the signed low difference recovers the small remainder, and the two
conditional corrections return the least nonnegative residue. -/
theorem Results.corrected_reciprocal {rn : ℚ → ℚ} (h : Nearest64 rn)
    {a b p : ℤ} (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbp : b < p) (hp : p < 2^33) :
    0 ≤ ⌊estimate rn a b p⌋ ∧ ⌊estimate rn a b p⌋ < 2^64 ∧
    -p ≤ a*b-⌊estimate rn a b p⌋*p ∧ a*b-⌊estimate rn a b p⌋*p < 2*p ∧
    oracle rn a b p = a*b % p :=
  RationalAnchors.corrected_reciprocal h ha hap hb hbp hp

/-- The example in Section 3, including maximality and the least witness,
by a kernel-checked scan of all possible starts of a seven-term run. -/
theorem Results.literal_profile :
    Best 101 (powerLabel 101 50) 7 19 ∧ PrefixCheck 101 (powerLabel 101 50) 1 ∧
    threshold 101 2 7 1 = 8 ∧ Eligible 25 4 5 3 1 4 17 ∧ Aligned 101 3 4 17 21 ∧
    Complete 101 (powerLabel 101 50) 19 7 ∧ partner 101 19 7 = 76 :=
  RationalAnchors.literal_profile

end
end RationalAnchors
