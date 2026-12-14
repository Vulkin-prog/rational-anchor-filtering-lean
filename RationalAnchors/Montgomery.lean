module

public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The wide Montgomery path

These statements concern integer word semantics. Low words are remainders
modulo R and high words are Euclidean quotients by R.
-/

namespace RationalAnchors
@[expose] public section

/-- Newton inversion in a word of radix R, starting from 1. -/
def inverseStep (p R : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 =>
    let x := inverseStep p R n
    (x*(2-p*x)) % R

/-- Low-word multiplier used by Montgomery reduction. -/
def montFactor (T R ni : ℤ) := (T%R*ni)%R

/-- The two high halves and the carry from cancellation of the low halves. -/
def montHigh (T p R ni : ℤ) :=
  T/R + (montFactor T R ni * p)/R + if T%R = 0 then 0 else 1

/-- A single conditional subtraction after the high-word addition. -/
def montReduce (T p R ni : ℤ) :=
  let u := montHigh T p R ni
  if p ≤ u then u-p else u

end

private theorem inv_step_mod {p x m : ℤ} (h : p*x ≡ 1 [ZMOD m]) :
    p*(x*(2-p*x)) ≡ 1 [ZMOD m^2] := by
  apply Int.modEq_iff_dvd.mpr
  rw [show 1 - p*(x*(2-p*x)) = (1-p*x)^2 by ring]
  exact pow_dvd_pow_of_dvd h.dvd 2

private theorem inv_mod {p R : ℤ} (hp : p ≡ 1 [ZMOD 2]) (n : ℕ)
    (hR : (2:ℤ)^(2^n : ℕ) ∣ R) :
    p*inverseStep p R n ≡ 1 [ZMOD (2:ℤ)^(2^n : ℕ)] := by
  induction n with
  | zero => simpa [inverseStep] using hp
  | succ n ih =>
    rw [pow_succ, pow_mul] at hR ⊢
    have hdiv := (show (2:ℤ)^(2^n : ℕ) ∣ ((2:ℤ)^(2^n : ℕ))^2 by
      rw [pow_two]; exact dvd_mul_right _ _).trans hR
    rw [inverseStep]
    exact ((Int.mod_modEq _ R).mul_left p |>.of_dvd hR).trans (inv_step_mod (ih hdiv))

private theorem low_sum {T U R : ℤ} (hR : 0 < R) (h : T+U ≡ 0 [ZMOD R]) :
    T%R + U%R = (if T%R = 0 then 0 else 1) * R := by
  have ht := Int.emod_nonneg T hR.ne'
  have hu := Int.emod_nonneg U hR.ne'
  have ht' := Int.emod_lt_of_pos T hR
  have hu' := Int.emod_lt_of_pos U hR
  have hz : (T%R + U%R)%R = 0 := by
    rw [← Int.add_emod, h.eq, Int.zero_emod]
  by_cases hs : T%R + U%R < R
  · rw [Int.emod_eq_of_lt (by omega) hs] at hz
    simp [show T%R = 0 by omega,show U%R = 0 by omega]
  · have he : T%R + U%R - R = 0 := by
      rw [← Int.emod_eq_of_lt (show 0 ≤ T%R + U%R - R by omega) (show T%R + U%R - R < R by omega),
        Int.sub_emod_right, hz]
    rw [ite_eq_right (by omega : ¬T%R = 0), one_mul]; omega

public section

/-- Six Newton steps suffice for any odd modulus at radix 2^64. -/
theorem inverse_64 {p : ℤ} (hp : p ≡ 1 [ZMOD 2]) :
    p*((-inverseStep p (2^64) 6) % 2^64) ≡ -1 [ZMOD 2^64] := by
  have hi : p*inverseStep p (2^64) 6 ≡ 1 [ZMOD 2^64] := inv_mod hp 6 (dvd_refl _)
  apply ((Int.mod_modEq _ _).mul_left p).trans
  rw [mul_neg]; exact hi.neg

/-- Cancellation and the exact reconstruction from just the two high halves. -/
theorem mont_identity {p R ni : ℤ} (hR : 0 < R) (hni : p*ni ≡ -1 [ZMOD R]) (T : ℤ) :
    montHigh T p R ni * R = T + montFactor T R ni * p := by
  have hm : montFactor T R ni ≡ T * ni [ZMOD R] :=
    (Int.mod_modEq _ _).trans ((Int.mod_modEq T R).mul_right ni)
  have he : T + montFactor T R ni * p ≡ 0 [ZMOD R] := by
    apply ((hm.mul_right p).add_left T).trans
    rw [show T*ni*p = T*(p*ni) by ring]
    simpa using (hni.mul_left T).add_left T
  have hlow := low_sum hR he
  unfold montHigh
  rw [add_mul, ← hlow]
  linarith [Int.emod_add_mul_ediv T R, Int.emod_add_mul_ediv (montFactor T R ni * p) R]

/-- The reduced result represents T/R modulo p. This proof includes the carry,
the bound on the unreduced high word and the range after correction. -/
theorem montgomery {p R ni a b : ℤ} (hpR : p < R) (hni : p*ni ≡ -1 [ZMOD R])
    (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbp : b < p) :
    0 ≤ montHigh (a*b) p R ni ∧ montHigh (a*b) p R ni < 2*p ∧
    0 ≤ montReduce (a*b) p R ni ∧ montReduce (a*b) p R ni < p ∧
    montReduce (a*b) p R ni * R ≡ a*b [ZMOD p] := by
  have hp : 0 < p := by omega
  have hR : 0 < R := by omega
  have he := mont_identity hR hni (a*b)
  have hm : 0 ≤ montFactor (a*b) R ni := Int.emod_nonneg _ hR.ne'
  have hm' : montFactor (a*b) R ni < R := Int.emod_lt_of_pos _ hR
  have hab : a*b < p*R := by nlinarith
  have hlo : 0 ≤ montHigh (a*b) p R ni := by
    by_contra! h
    linarith [mul_nonneg ha hb, mul_nonneg hm hp.le, mul_neg_of_neg_of_pos h hR]
  have hhi : montHigh (a*b) p R ni < 2*p := by
    exact lt_of_mul_lt_mul_right (show montHigh (a*b) p R ni * R < 2*p*R by
      linarith [mul_lt_mul_of_pos_right hm' hp]) hR.le
  have hc : montHigh (a*b) p R ni * R ≡ a*b [ZMOD p] := by
    rw [he, Int.ModEq, Int.add_mul_emod_self_right]
  refine ⟨hlo,hhi,?_⟩
  simp only [montReduce]
  split
  · refine ⟨by omega,by omega,?_⟩
    rw [sub_mul, Int.ModEq, Int.sub_mul_emod_self_left]
    exact hc.eq
  · exact ⟨hlo,by omega,hc⟩

end
end RationalAnchors
