module

public import RationalAnchors.Geometry

/-!
# Exactness on success

An execution is represented by predicates for generated, retained and
reported candidates. The hypotheses constrain these sets locally. In
particular, no hypothesis says that any maximum or tie has been found.
The proof also applies to the improved integer cover.
-/

namespace RationalAnchors
variable {α : Type}

@[expose] public section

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

end

private theorem recover {p B D M l d b x : ℤ} {c : ℤ → α}
    {q t s φ : ℤ → ℤ} {generated retained reported : ℤ → ℤ → Prop}
    (hs : Successful p B D c q t s φ generated retained reported)
    (hmax : ∀ i n, Run p c i n → n ≤ M)
    (hr : Run p c l M) (he : Eligible B D (q d) (t d) (φ d) d b)
    (ha : Aligned p (t d) d b x) (ht : 3 ≤ t d) (htq : t d ≤ s d) (hq : s d ≤ M)
    (hx : l ≤ x) (hx' : x+t d ≤ l+M) : reported l M := by
  obtain ⟨hg,hk,hc,_⟩ := hs
  have keep := hk d b x (hg d b he) ha (placement hr hx hx' (by omega) htq hq)
  obtain ⟨i,n,ho,hfull,hi,hi'⟩ := hc d b x keep ha (hr.restrict hx (by omega) hx')
  obtain ⟨hleft,hright⟩ := hfull.contains hr hi (by omega) hx (by omega)
  have := hmax i n hfull.1
  rwa [show i = l by omega, show n = M by omega] at ho

public section

/-- Every maximum run is reported in at least one orientation, even if a
later epoch raises its threshold after the assigned denominator has passed. -/
theorem every_maximum {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
    (hQ : H+1 < p)
    (hcert : 4*p + H*D^2 < 4*B*D ∨
      p + H * ((D+1) / 2 * (D+1 - (D+1) / 2)) < (D+1) * (B+1))
    {c : ℤ → α} (hm : Mirror p c)
    {q t s φ : ℤ → ℤ} {generated retained reported : ℤ → ℤ → Prop}
    (hs : Snapshots p D ((H:ℤ)+1) c q t s)
    (hok : Successful p B D c q t s φ generated retained reported)
    {l M : ℤ} (hr : Run p c l M) (hmax : ∀ i n, Run p c i n → n ≤ M) :
    reported l M ∨ reported (partner p l M) M := by
  have hsizes : Sizes D ((H:ℤ)+1) M q t := by
    intro d hd hd'
    obtain ⟨ht,htq,hqH,hqs,i,n,hi,hsn⟩ := hs d hd hd'
    exact ⟨ht,htq,hqH,hqs.trans (hsn.trans (hmax _ _ hi))⟩
  obtain ⟨d,b,x,he,ha,hx⟩ := scheduled_anchor hp hB hD hQ hcert hr.1 hr.2.2.1 φ hsizes
  obtain ⟨ht,htq,_,hqs,i,n,hi,hsn⟩ := hs d he.1 he.2.1
  have hts := htq.trans hqs
  have hsm := hsn.trans (hmax _ _ hi)
  rcases hx with ⟨hx,hx'⟩ | ⟨hx,hx'⟩
  · exact Or.inl (recover hok hmax hr he ha ht hts hsm hx hx')
  · exact Or.inr (recover hok hmax (hr.reflect hm) he ha ht hts hsm hx hx')

/-- Theorem 4.3. The four outputs are forced by the local success conditions,
the reduction rule and a direct prefix check. M,w and L are the mathematical
answers. N,W,P and K are the reported answers. The proof is profilewise. -/
theorem exact_success {p H B D : ℕ} (hp : p.Prime) (hB : B < p) (hD : D < p)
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
    N = M ∧ W = w ∧ P = L ∧ K = threshold p r M L := by
  have hem := every_maximum hp hB hD hQ hcert hm hs hok hbest.1
    (fun i n h => (hbest.2 i n h).1)
  have hw : M ≤ N ∧ (M = N → W ≤ w) := by
    rcases hem with he | he
    · simpa only [hbest.canonical hm] using hred.2 _ _ he
    · simpa only [canon_partner, hbest.canonical hm] using hred.2 _ _ he
  obtain ⟨l,hl,rfl⟩ := hred.1
  have hcan := (hok.2.2.2 _ _ hl).canonical hm
  obtain ⟨hN,hW⟩ := hbest.2 _ _ hcan
  have hNM := le_antisymm hN hw.1
  have hPL := hP.unique hL
  exact ⟨hNM, le_antisymm (hw.2 hNM.symm) (hW hNM), hPL, by rwa [hNM,hPL] at hK⟩

/-- A completion exists for every real anchor. This ensures that the local
completion requirement is satisfiable even at the ends of the domain. -/
theorem completion_exists {p x t : ℤ} {c : ℤ → α} (h : Run p c x t) :
    ∃ l n, Complete p c l n ∧ l ≤ x ∧ x+t ≤ l+n := by
  obtain ⟨n,⟨l,hr,hl,hu⟩,hmax⟩ :=
    Int.exists_greatest_of_bdd (P:=fun n => ∃ l, Run p c l n ∧ l ≤ x ∧ x+t ≤ l+n)
      ⟨p,by rintro n ⟨l,⟨hl,_,hp,_⟩,_⟩; omega⟩ ⟨t,x,h,le_rfl,le_rfl⟩
  refine ⟨l,n,⟨hr,?_,?_⟩,hl,hu⟩
  · obtain ⟨hl',hn,hp,hc⟩ := hr
    by_cases he : l = 1
    · exact Or.inl he
    right
    intro heq
    have hr' : Run p c (l-1) (n+1) := by
      refine ⟨by omega,by omega,by omega,?_⟩
      intro i hi hi'
      by_cases he' : i = l-1
      · rw [he']
      exact (hc i (by omega) (by omega)).trans heq.symm
    have := hmax (n+1) ⟨l-1,hr',by omega,by omega⟩
    omega
  · obtain ⟨hl',hn,hp,hc⟩ := hr
    by_cases he : l+n = p
    · exact Or.inl he
    right
    intro heq
    have hr' : Run p c l (n+1) := by
      refine ⟨hl',by omega,by omega,?_⟩
      intro i hi hi'
      by_cases he' : i = l+n
      · rwa [he']
      exact hc i hi (by omega)
    have := hmax (n+1) ⟨l,hr',hl,by omega⟩
    omega

end
end RationalAnchors
