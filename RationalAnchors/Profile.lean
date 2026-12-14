module

public import RationalAnchors.Bridge
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.IntervalCases

/-! # The common character table and the output with no supplied answer -/

namespace RationalAnchors

public section

/-- All subsets of the supported orders fit the small image table. -/
theorem orders_fit {p : ℕ} (S : Finset ℕ)
    (h : ∀ r ∈ S, 2 ≤ r ∧ r ≤ 9 ∧ r ∣ p-1) :
    S.lcm id ∣ p-1 ∧ S.lcm id ≤ 2520 := by
  refine ⟨Finset.lcm_dvd fun r hr => (h r hr).2.2, Nat.le_of_dvd (by decide) ?_⟩
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨hl,hu,_⟩ := h r hr
  interval_cases r <;> decide

/-- Projection from an m-entry table to its order-r quotient. -/
theorem common_image {p m r : ℕ} (hr : r ∣ m) (hm : m ∣ p-1) (x : ZMod p) :
    (x ^ ((p-1)/m)) ^ (m/r) = x ^ ((p-1)/r) := by
  rw [← pow_mul, ← Nat.mul_div_assoc _ hr, Nat.div_mul_cancel hm]

/-- Start with a successful computation, without taking any mathematical
answer as input. The output reduction exists, has the globally least
witness, and every competing reduction or prefix agrees. -/
theorem exact_profile {p H B D r : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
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
        N = M ∧ W = w ∧ P = L ∧ threshold p r N P = K := by
  let c := powerLabel p ((p-1)/r)
  have hp2 := hp.two_le
  have hm : Mirror p c := power_mirror _ _
  obtain ⟨M,w,hbest⟩ := exists_best p (by omega) c
  obtain ⟨L,hL⟩ := exists_prefix p (by omega) c
  refine ⟨M,w,L,threshold p r M L,hbest,hL,?_,rfl,?_⟩
  · have hem := every_maximum hp hB hD hQ hcert hm hs hok hbest.1
      (fun i n h => (hbest.2 i n h).1)
    constructor
    · rcases hem with he | he
      · exact ⟨_,he,(hbest.canonical hm).symm⟩
      · exact ⟨_,he,by rw [canon_partner,hbest.canonical hm]⟩
    · intro l n ho
      exact hbest.2 _ _ ((hok.2.2.2 l n ho).canonical hm)
  · intro N W P hred hP
    exact exact_success hp hB hD hQ hcert hm hs hok hbest hL hred hP rfl

end
end RationalAnchors
