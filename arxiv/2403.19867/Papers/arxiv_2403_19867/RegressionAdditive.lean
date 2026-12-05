module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19867.Concentration
public import Papers.arxiv_2403_19867.Defs
public import Papers.arxiv_2403_19867.Regression
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Pass Additive Regression Algorithm (`alg:regression-additive`, `thm:main-regression` (2))

This module formalizes Algorithm 2 (`alg:regression-additive`) and the proof of
Theorem `thm:main-regression` (2) from Section 2 of "Constructing Decision Trees from Data Streams"
(`arXiv:2403.19867`, `main.tex` lines 181–182, 467–572):

- Pass-1 candidate split construction (`findNextSplit`, `buildCandidateSplitsLoop`,
  `buildCandidateSplits`) and its deterministic invariants under `SamplingRangeGood`
  (`buildCandidateSplits_of_good`).
- Pass-2 exact bucket-moment sums (`bucketCount`, `bucketSum`, `bucketSqSum`) and prefix/suffix
  partitioning identities (`sum_leftIdx_eq_sum_buckets`, `sum_rightIdx_eq_sum_buckets`).
- Deterministic accuracy guarantee (`regressionAdditive_of_good`) and high-probability
  Theorem `thm:main-regression` (2) (`regressionAdditive_highProb`).
-/

public section

namespace Papers.arxiv_2403_19867

open Finset Cslib.Probability.PMF
open scoped unitInterval BigOperators

/-- Find the smallest `j' ∈ [j, N]` such that `est j j' > thresh`, or `none` if none exists
(`main.tex:479`). -/
noncomputable def findNextSplit (N : ℕ) (est : ℕ → ℕ → ℝ) (thresh : ℝ) (j : ℕ) : Option ℕ :=
  let hits := (Finset.Icc j N).filter fun j' => thresh < est j j'
  if hne : hits.Nonempty then some (hits.min' hne) else none

private theorem findNextSplit_eq_some {N : ℕ} {est : ℕ → ℕ → ℝ} {thresh : ℝ} {j j' : ℕ}
    (h : findNextSplit N est thresh j = some j') :
    j ≤ j' ∧ j' ≤ N ∧ thresh < est j j' ∧ ∀ k, j ≤ k → k < j' → est j k ≤ thresh := by
  unfold findNextSplit at h
  dsimp only at h
  split_ifs at h with hne
  injection h with hEq
  subst hEq
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  have hbounds := Finset.mem_Icc.mp hmem.1
  refine ⟨hbounds.1, hbounds.2, hmem.2, fun k hjk hkj' => ?_⟩
  by_contra hgt
  push Not at hgt
  have hk_mem : k ∈ (Finset.Icc j N).filter fun j'' => thresh < est j j'' :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjk, (hkj'.trans_le hbounds.2).le⟩, hgt⟩
  have hmin := Finset.min'_le _ k hk_mem
  omega

private theorem findNextSplit_eq_none {N : ℕ} {est : ℕ → ℕ → ℝ} {thresh : ℝ} {j : ℕ}
    (h : findNextSplit N est thresh j = none) :
    ∀ k, j ≤ k → k ≤ N → est j k ≤ thresh := by
  unfold findNextSplit at h
  dsimp only at h
  split_ifs at h with hne
  intro k hjk hkN
  by_contra hgt
  push Not at hgt
  exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjk, hkN⟩, hgt⟩⟩

/-- Pass-1 while-loop of Algorithm 2 (`main.tex:475–492`), returning the strictly increasing list
of candidate split points after `cur` (up to `N`), together with the witness intervals whose
estimated counts exceeded `thresh`. -/
noncomputable def buildCandidateSplitsLoop (N : ℕ) (est : ℕ → ℕ → ℝ) (thresh : ℝ) :
    ℕ → ℕ → List ℕ × List (ℕ × ℕ)
  | 0, cur => if cur < N then ([N], []) else ([], [])
  | fuel + 1, cur =>
    if cur ≥ N then ([], [])
    else
      let j := cur + 1
      match findNextSplit N est thresh j with
      | none => ([N], [])
      | some j' =>
        let (rest, intervals) := buildCandidateSplitsLoop N est thresh fuel j'
        if 2 * thresh ≤ est j j' then
          if j' = j then (j' :: rest, (j, j') :: intervals)
          else ((j' - 1) :: j' :: rest, (j, j') :: intervals)
        else
          (j' :: rest, (j, j') :: intervals)

/-- Full candidate split list `0 :: S_pos` constructed at the end of Pass 1 of Algorithm 2
(`main.tex:475–492`). -/
noncomputable def buildCandidateSplits (N : ℕ) (est : ℕ → ℕ → ℝ) (thresh : ℝ) : List ℕ :=
  0 :: (buildCandidateSplitsLoop N est thresh N 0).1

/-- Properties of consecutive pairs in `buildCandidateSplitsLoop`: every interval in `intervals`
lies in `[cur + 1, N]` and is strictly ordered; every adjacent pair `(a, b)` in `cur :: splits`
either has `b = a + 1` or `est (a + 1) b < 2 * thresh`; and `splits` ends at `N` (when
`cur ≤ N` and `N - cur ≤ fuel`). -/
private def AdjChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ AdjChain R (b :: l)

private theorem adjChain_getElem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, AdjChain R l → ∀ k (hk : k + 1 < l.length), R l[k] l[k + 1]
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | _ :: _ :: _, ⟨hab, htl⟩, 0, _ => hab
  | _ :: b :: rest, ⟨_, htl⟩, k + 1, hk =>
    adjChain_getElem (l := b :: rest) htl k (by simp at hk ⊢; omega)

private theorem buildCandidateSplitsLoop_spec (N : ℕ) (est : ℕ → ℕ → ℝ) {thresh : ℝ}
    (hthresh : 0 < thresh) :
    ∀ fuel cur, cur ≤ N → N - cur ≤ fuel →
      let res := buildCandidateSplitsLoop N est thresh fuel cur
      let pts := cur :: res.1
      AdjChain (· < ·) pts ∧
      (∀ p ∈ pts, p ≤ N) ∧
      pts.getLast? = some N ∧
      AdjChain (fun a b => b = a + 1 ∨ est (a + 1) b < 2 * thresh) pts ∧
      (∀ iv ∈ res.2, cur + 1 ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ N ∧ thresh < est iv.1 iv.2) ∧
      AdjChain (fun iv₁ iv₂ => iv₁.2 < iv₂.1) res.2 ∧
      res.1.length ≤ 2 * res.2.length + 1
  | 0, cur, hcurN, hfuel => by
    have hEq : cur = N := by omega
    subst hEq
    simp [buildCandidateSplitsLoop, AdjChain]
  | fuel + 1, cur, hcurN, hfuel => by
    by_cases hge : cur ≥ N
    · have hEq : cur = N := by omega
      subst hEq
      simp [buildCandidateSplitsLoop, AdjChain]
    · set j := cur + 1
      cases hfind : findNextSplit N est thresh j with
      | none =>
        have hstep : buildCandidateSplitsLoop N est thresh (fuel + 1) cur = ([N], []) := by
          unfold buildCandidateSplitsLoop
          rw [ite_eq_right hge]
          dsimp only
          change (match findNextSplit N est thresh j with | none => _ | some _ => _) = _
          rw [hfind]
        rw [hstep]
        have hnone := findNextSplit_eq_none hfind
        have hlt : cur < N := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨hlt, trivial⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hcurN
          · simp only [List.mem_singleton] at hp'; omega
        · simp
        · exact ⟨Or.inr (lt_of_le_of_lt (hnone N (by omega) le_rfl) (by linarith)), trivial⟩
        · intro _ h; cases h
        · trivial
        · simp
      | some j' =>
        obtain ⟨hjj', hj'N, hgt, hmin⟩ := findNextSplit_eq_some hfind
        have hfuel' : N - j' ≤ fuel := by omega
        have ih := buildCandidateSplitsLoop_spec N est hthresh fuel j' hj'N hfuel'
        set rest := (buildCandidateSplitsLoop N est thresh fuel j').1
        set ivs := (buildCandidateSplitsLoop N est thresh fuel j').2
        obtain ⟨hinc, hleN, hlast, hgap, hivs_bnd, hivs_chain, hlen⟩ := ih
        change rest.length ≤ 2 * ivs.length + 1 at hlen
        have hivs_chain' : AdjChain (fun iv₁ iv₂ => iv₁.2 < iv₂.1) ((j, j') :: ivs) := by
          change AdjChain (fun iv₁ iv₂ => iv₁.2 < iv₂.1) ivs at hivs_chain
          have hivs_bnd2 : ∀ iv ∈ ivs,
              j' + 1 ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ N ∧ thresh < est iv.1 iv.2 := hivs_bnd
          cases hivs : ivs with
          | nil => trivial
          | cons iv0 tl =>
            rw [hivs] at hivs_chain hivs_bnd2
            refine ⟨?_, hivs_chain⟩
            have h0 := hivs_bnd2 iv0 (List.mem_cons_self ..)
            omega
        have hivs_bnd' : ∀ iv ∈ (j, j') :: ivs,
            cur + 1 ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ N ∧ thresh < est iv.1 iv.2 := by
          intro iv hiv
          rcases List.mem_cons.mp hiv with rfl | hmem
          · exact ⟨le_rfl, hjj', hj'N, hgt⟩
          · have hb := hivs_bnd iv hmem
            exact ⟨by omega, hb.2.1, hb.2.2.1, hb.2.2.2⟩
        have hstep : buildCandidateSplitsLoop N est thresh (fuel + 1) cur =
            if 2 * thresh ≤ est j j' then
              if j' = j then (j' :: rest, (j, j') :: ivs)
              else ((j' - 1) :: j' :: rest, (j, j') :: ivs)
            else (j' :: rest, (j, j') :: ivs) := by
          unfold buildCandidateSplitsLoop
          rw [ite_eq_right hge]
          dsimp only
          change (match findNextSplit N est thresh j with | none => _ | some _ => _) = _
          rw [hfind]
        dsimp only
        rw [hstep]
        split_ifs with hbig hj'eq
        · refine ⟨⟨by omega, hinc⟩, ?_, ?_, ?_, hivs_bnd', hivs_chain',
            by simp only [List.length_cons]; omega⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hcurN
            · exact hleN p hp'
          · simpa only [List.getLast?_cons_cons] using hlast
          · exact ⟨Or.inl (by omega), hgap⟩
        · have hj'gt : j < j' := by omega
          have hprev_lt : est j (j' - 1) < 2 * thresh :=
            lt_of_le_of_lt (hmin (j' - 1) (by omega) (by omega)) (by linarith)
          refine ⟨⟨by omega, ⟨by omega, hinc⟩⟩, ?_, ?_, ?_, hivs_bnd', hivs_chain',
            by simp only [List.length_cons]; omega⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact hcurN
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · omega
              · exact hleN p hp2
          · simpa only [List.getLast?_cons_cons] using hlast
          · exact ⟨Or.inr hprev_lt, ⟨Or.inl (by omega), hgap⟩⟩
        · have hlt2 : est j j' < 2 * thresh := lt_of_not_ge hbig
          refine ⟨⟨by omega, hinc⟩, ?_, ?_, ?_, hivs_bnd', hivs_chain',
            by simp only [List.length_cons]; omega⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hcurN
            · exact hleN p hp'
          · simpa only [List.getLast?_cons_cons] using hlast
          · exact ⟨Or.inr hlt2, hgap⟩

/-- Disjoint intervals `[iv.1, iv.2]` in a strictly separated list have total true observation
count at most `m`. -/
private theorem sum_rangeCount_disjoint_le {m : ℕ} (x : Fin m → ℕ) :
    ∀ (ivs : List (ℕ × ℕ)),
      (∀ iv ∈ ivs, iv.1 ≤ iv.2) →
      AdjChain (fun a b => a.2 < b.1) ivs →
      (ivs.map fun iv => rangeCount x iv.1 iv.2).sum ≤ m := by
  suffices hgen : ∀ (ivs : List (ℕ × ℕ)) (lo : ℕ),
      (∀ iv ∈ ivs, lo ≤ iv.1 ∧ iv.1 ≤ iv.2) →
      AdjChain (fun a b => a.2 < b.1) ivs →
      (ivs.map fun iv => rangeCount x iv.1 iv.2).sum ≤ #{i : Fin m | lo ≤ x i} by
    intro ivs hle hch
    have h1 := hgen ivs 0 (fun iv hiv => ⟨Nat.zero_le _, hle iv hiv⟩) hch
    exact h1.trans (by simp)
  intro ivs
  induction ivs with
  | nil =>
    intro lo _ _
    simp
  | cons iv tl ih =>
    intro lo hlo hch
    have hiv := hlo iv (List.mem_cons_self ..)
    have htl_lo : ∀ iv' ∈ tl, iv.2 + 1 ≤ iv'.1 ∧ iv'.1 ≤ iv'.2 := by
      cases htl : tl with
      | nil => intro _ h; cases h
      | cons iv2 rest =>
        rw [htl] at hch hlo
        have h12 : iv.2 < iv2.1 := hch.1
        have hch_tl := hch.2
        have hmono : ∀ a ∈ iv2 :: rest, iv2.1 ≤ a.1 := by
          have hrec : ∀ (l : List (ℕ × ℕ)) (start : ℕ × ℕ),
              (∀ b ∈ start :: l, b.1 ≤ b.2) →
              AdjChain (fun a b => a.2 < b.1) (start :: l) →
              ∀ b ∈ start :: l, start.1 ≤ b.1 := by
            intro l
            induction l with
            | nil =>
              intro start _ _ b hb
              simp only [List.mem_singleton] at hb
              subst hb; exact le_rfl
            | cons c cs ihc =>
              intro start hvalid hchain b hb
              rcases List.mem_cons.mp hb with rfl | hmem
              · exact le_rfl
              · have hsc : start.2 < c.1 := hchain.1
                have hs12 : start.1 ≤ start.2 := hvalid start (List.mem_cons_self ..)
                have hcb := ihc c (fun z hz => hvalid z (List.mem_cons_of_mem _ hz))
                  hchain.2 b hmem
                omega
          exact hrec rest iv2 (fun z hz => (hlo z (List.mem_cons_of_mem _ hz)).2) hch_tl
        intro iv' hiv'
        have hge := hmono iv' hiv'
        have hval := (hlo iv' (List.mem_cons_of_mem _ hiv')).2
        omega
    have hch_tl : AdjChain (fun a b => a.2 < b.1) tl := by
      cases htl : tl with
      | nil => trivial
      | cons iv2 rest =>
        rw [htl] at hch
        exact hch.2
    have hih := ih (iv.2 + 1) htl_lo hch_tl
    simp only [List.map_cons, List.sum_cons]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin m => iv.1 ≤ x i ∧ x i ≤ iv.2)
        (Finset.univ.filter fun i : Fin m => iv.2 + 1 ≤ x i) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hsub : (Finset.univ.filter fun i : Fin m => iv.1 ≤ x i ∧ x i ≤ iv.2) ∪
        (Finset.univ.filter fun i : Fin m => iv.2 + 1 ≤ x i) ⊆
        Finset.univ.filter fun i : Fin m => lo ≤ x i := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with h | h <;> omega
    have hcard_le : rangeCount x iv.1 iv.2 + #{i : Fin m | iv.2 + 1 ≤ x i} ≤
        #{i : Fin m | lo ≤ x i} := by
      rw [rangeCount_eq_card, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    omega

/-- Given any strictly increasing list `pts` starting at `0` and ending at `N`, any `jStar ∈ [1, N]`
either belongs to `pts` or falls strictly inside some consecutive pair `(a, b)` of `pts`. -/
private theorem exists_mem_or_bracket :
    ∀ (pts : List ℕ) (jStar : ℕ),
      (hne : pts ≠ []) →
      AdjChain (· < ·) pts →
      pts.head hne < jStar →
      jStar ≤ pts.getLast hne →
      (jStar ∈ pts) ∨
        ∃ k : ℕ, ∃ hk : k + 1 < pts.length, pts[k] < jStar ∧ jStar < pts[k + 1]
  | [], _, hne, _, _, _ => absurd rfl hne
  | [a], jStar, _, _, hhead, hlast => by
    simp only [List.head_cons, List.getLast_singleton] at hhead hlast
    omega
  | a :: b :: rest, jStar, _, hch, hhead, hlast => by
    simp only [List.head_cons] at hhead
    rcases lt_trichotomy jStar b with hlt | rfl | hgt
    · exact Or.inr ⟨0, by simp, hhead, hlt⟩
    · exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_self ..))
    · have hch' := hch.2
      have hlast' : jStar ≤ (b :: rest).getLast (List.cons_ne_nil b rest) := by
        simpa only [List.getLast_cons (List.cons_ne_nil b rest)] using hlast
      rcases exists_mem_or_bracket (b :: rest) jStar (List.cons_ne_nil b rest) hch' hgt hlast' with
        hmem | ⟨k, hk, h1, h2⟩
      · exact Or.inl (List.mem_cons_of_mem a hmem)
      · exact Or.inr ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, h1, h2⟩

/-- Candidate-split approximation theorem for Pass 1 of Algorithm 2 (`main.tex:514–544`):
under `SamplingRangeGood N x (ε * m) p ω`, `buildCandidateSplits` produces a list `0 :: posSplits`
of length at most `⌊16 / ε⌋₊ + 3` such that for every `jStar ∈ [1, N]`, some `j_c ∈ posSplits`
satisfies `1 ≤ j_c ≤ N`, `jStar ≤ j_c`, and `iocCount x jStar j_c < 4 * ε * m`. -/
theorem buildCandidateSplits_of_good {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (x : Fin m → ℕ) {ε p : ℝ} (hε : 0 < ε) {ω : Fin m → Bool}
    (hgood : SamplingRangeGood N x (ε * (m : ℝ)) p ω) :
    let est := fun a b => (sampledRangeCount x a b ω : ℝ) / p
    let posSplits := (buildCandidateSplitsLoop N est (ε * (m : ℝ)) N 0).1
    posSplits.length ≤ ⌊16 / ε⌋₊ + 2 ∧
    (∀ j ∈ posSplits, 1 ≤ j ∧ j ≤ N) ∧
    (∀ jStar, 1 ≤ jStar → jStar ≤ N →
      ∃ jc ∈ posSplits, jStar ≤ jc ∧ (iocCount x jStar jc : ℝ) < 4 * ε * (m : ℝ)) := by
  intro est posSplits
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hthresh : 0 < ε * (m : ℝ) := mul_pos hε hmR
  have hspec := buildCandidateSplitsLoop_spec N est hthresh N 0 (Nat.zero_le N) (by omega)
  set ivs := (buildCandidateSplitsLoop N est (ε * (m : ℝ)) N 0).2
  obtain ⟨hinc, hleN, hlast, hgap, hivs_bnd, hivs_chain, hlen⟩ := hspec
  have hivs_len : (ivs.length : ℝ) ≤ 8 / ε := by
    have hsum_le : ((ivs.map fun iv => rangeCount x iv.1 iv.2).sum : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast sum_rangeCount_disjoint_le x ivs (fun iv h => (hivs_bnd iv h).2.1) hivs_chain
    have hsum_gt : ∀ iv ∈ ivs, ε * (m : ℝ) / 8 < (rangeCount x iv.1 iv.2 : ℝ) := by
      intro iv hiv
      obtain ⟨h1, h12, h2N, hgt⟩ := hivs_bnd iv hiv
      by_contra hle
      push Not at hle
      have hup := hgood.upper h1 h12 h2N hle
      linarith
    have hsum_lb : (ivs.length : ℝ) * (ε * (m : ℝ) / 8) ≤
        ((ivs.map fun iv => rangeCount x iv.1 iv.2).sum : ℝ) := by
      have hrec : ∀ (l : List (ℕ × ℕ)),
          (∀ iv ∈ l, ε * (m : ℝ) / 8 ≤ (rangeCount x iv.1 iv.2 : ℝ)) →
          (l.length : ℝ) * (ε * (m : ℝ) / 8) ≤
            ((l.map fun iv => rangeCount x iv.1 iv.2).sum : ℝ) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hall
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have h1 := hall a (List.mem_cons_self ..)
          have h2 := ihl (fun iv hiv => hall iv (List.mem_cons_of_mem a hiv))
          linarith
      exact hrec ivs fun iv hiv => (hsum_gt iv hiv).le
    have hbound : (ivs.length : ℝ) * (ε * (m : ℝ) / 8) ≤ (m : ℝ) := hsum_lb.trans hsum_le
    rw [le_div_iff₀ hε]
    nlinarith
  have hpos_len : posSplits.length ≤ ⌊16 / ε⌋₊ + 2 := by
    have h2 : ((2 * ivs.length : ℕ) : ℝ) ≤ 16 / ε := by
      have : (2 : ℝ) * (ivs.length : ℝ) ≤ 2 * (8 / ε) := by linarith
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this.trans_eq (by ring)
    have h2nat : 2 * ivs.length ≤ ⌊16 / ε⌋₊ := Nat.le_floor h2
    change posSplits.length ≤ 2 * ivs.length + 1 at hlen
    omega
  have hpos_bounds : ∀ j ∈ posSplits, 1 ≤ j ∧ j ≤ N := by
    intro j hj
    have hgt0 : 0 < j := by
      have hrec : ∀ (l : List ℕ) (a : ℕ), AdjChain (· < ·) (a :: l) → ∀ y ∈ l, a < y := by
        intro l
        induction l with
        | nil => intro _ _ _ h; cases h
        | cons b bs ihb =>
          intro a hch y hy
          have hab : a < b := hch.1
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hab
          · exact hab.trans (ihb b hch.2 y hmem)
      exact hrec posSplits 0 hinc j hj
    exact ⟨hgt0, hleN j (List.mem_cons_of_mem 0 hj)⟩
  refine ⟨hpos_len, hpos_bounds, fun jStar hj1 hjN => ?_⟩
  have hlast_eq : (0 :: posSplits).getLast (List.cons_ne_nil 0 posSplits) = N := by
    have h1 := List.getLast?_eq_some_getLast (List.cons_ne_nil 0 posSplits)
    rw [hlast] at h1
    exact Option.some.inj h1.symm
  have hbr := exists_mem_or_bracket (0 :: posSplits) jStar (List.cons_ne_nil 0 posSplits) hinc
    (by simp only [List.head_cons]; omega) (by rwa [hlast_eq])
  rcases hbr with hmem | ⟨k, hk, hlt1, hlt2⟩
  · rcases List.mem_cons.mp hmem with h0 | hpos
    · omega
    · refine ⟨jStar, hpos, le_rfl, ?_⟩
      have hzero : iocCount x jStar jStar = 0 := by
        rw [iocCount_eq_card]
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        omega
      rw [hzero, Nat.cast_zero]
      positivity
  · set a := (0 :: posSplits)[k]
    set b := (0 :: posSplits)[k + 1]
    have hb_mem : b ∈ posSplits := by
      have hmem' : b ∈ 0 :: posSplits := List.getElem_mem hk
      rcases List.mem_cons.mp hmem' with hb0 | hbp
      · omega
      · exact hbp
    have hgap_k : b = a + 1 ∨ est (a + 1) b < 2 * (ε * (m : ℝ)) :=
      adjChain_getElem hgap k hk
    have hneq : b ≠ a + 1 := by omega
    have hest_lt : est (a + 1) b < 2 * (ε * (m : ℝ)) := hgap_k.resolve_left hneq
    have hbN : b ≤ N := (hpos_bounds b hb_mem).2
    have hcnt_lt : (rangeCount x (a + 1) b : ℝ) < 4 * ε * (m : ℝ) := by
      by_contra hge
      push Not at hge
      have hlow := hgood.lower (a := a + 1) (b := b) (by omega) (by omega) hbN (by linarith)
      linarith
    have hioc_le : iocCount x jStar b ≤ rangeCount x (a + 1) b := by
      rw [← iocCount_eq_rangeCount]
      exact iocCount_mono_left x hlt1.le
    refine ⟨b, hb_mem, hlt2.le, lt_of_le_of_lt (Nat.cast_le.mpr hioc_le) hcnt_lt⟩

/-- Pass-2 exact bucket moment sums `(A_l, B_l, C_l)` for interval `(j_l, j_{l+1}]`
(`main.tex:496–497`, `552`). -/
def bucketCount {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) : ℕ :=
  #{i : Fin m | a < x i ∧ x i ≤ b}

/-- Semantic equation for `bucketCount`. -/
theorem bucketCount_eq_card {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    bucketCount x a b = #{i : Fin m | a < x i ∧ x i ≤ b} := by rfl

/-- Linear label sum `B_l` on bucket `(a, b]` (`main.tex:496`). -/
def bucketSum {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (a b : ℕ) : ℝ :=
  ∑ i : Fin m, if a < x i ∧ x i ≤ b then y i else 0

/-- Semantic equation for `bucketSum`. -/
theorem bucketSum_eq_sum {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (a b : ℕ) :
    bucketSum x y a b = ∑ i : Fin m, if a < x i ∧ x i ≤ b then y i else 0 := by rfl

/-- Quadratic label sum `C_l` on bucket `(a, b]` (`main.tex:497`). -/
def bucketSqSum {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (a b : ℕ) : ℝ :=
  ∑ i : Fin m, if a < x i ∧ x i ≤ b then y i ^ 2 else 0

/-- Semantic equation for `bucketSqSum`. -/
theorem bucketSqSum_eq_sum {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (a b : ℕ) :
    bucketSqSum x y a b = ∑ i : Fin m, if a < x i ∧ x i ≤ b then y i ^ 2 else 0 := by rfl

/-- Partitioning any sum over `leftIdx x (pts[t])` across consecutive buckets
`(pts[l], pts[l + 1]]` for `l < t` (`main.tex:558–568`). -/
theorem sum_leftIdx_eq_sum_buckets {N m : ℕ} (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N)
    (f : Fin m → ℝ) {pts : List ℕ} (hne : pts ≠ []) (hhead : pts.head hne = 0)
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1]) {t : ℕ} (ht : t < pts.length) :
    ∑ i ∈ leftIdx x pts[t], f i =
      ∑ l : Fin t, ∑ i : Fin m,
        if pts[l.val]'(lt_trans l.isLt ht) < x i ∧
            x i ≤ pts[l.val + 1]'(Nat.succ_le_of_lt l.isLt |>.trans_lt ht) then f i else 0 := by
  induction t with
  | zero =>
    have h0 : pts[0] = 0 := by
      have : pts.head hne = pts[0] := List.head_eq_getElem hne
      linarith
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hempty : leftIdx x pts[0] = ∅ := by
      ext i
      simp only [mem_leftIdx, h0, Finset.notMem_empty, iff_false, not_le]
      exact (hx i).1
    rw [hempty, Finset.sum_empty]
  | succ t ih =>
    have ht_lt : t < pts.length := Nat.lt_of_succ_lt ht
    have hstep : pts[t] < pts[t + 1] := hinc t ht
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin t, ∑ i_1 : Fin m,
        (if pts[i.castSucc.val]'(lt_trans i.castSucc.isLt ht) < x i_1 ∧
            x i_1 ≤ pts[i.castSucc.val + 1]'(Nat.succ_le_of_lt i.castSucc.isLt |>.trans_lt ht)
          then f i_1 else 0) =
        ∑ i ∈ leftIdx x pts[t], f i := (ih ht_lt).symm
    rw [hprev]
    have hdisj : Disjoint (leftIdx x pts[t])
        (Finset.univ.filter fun i : Fin m => pts[t] < x i ∧ x i ≤ pts[t + 1]) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [mem_leftIdx] at hi1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      omega
    have hunion : leftIdx x pts[t] ∪
        (Finset.univ.filter fun i : Fin m => pts[t] < x i ∧ x i ≤ pts[t + 1]) =
        leftIdx x pts[t + 1] := by
      ext i
      simp only [Finset.mem_union, mem_leftIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_filter]
    rfl

/-- Partitioning any sum over `rightIdx x (pts[t])` across consecutive buckets
`(pts[l], pts[l + 1]]` for `t ≤ l < pts.length - 1` (`main.tex:558–568`). -/
theorem sum_rightIdx_eq_sum_buckets {N m : ℕ} (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N)
    (f : Fin m → ℝ) {pts : List ℕ} (hne : pts ≠ []) (hlast : pts.getLast hne = N)
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1]) {t : ℕ} (ht : t < pts.length) :
    ∑ i ∈ rightIdx x pts[t], f i =
      ∑ l ∈ (Finset.range (pts.length - 1)).filter (t ≤ ·),
        if hl : l + 1 < pts.length then
          ∑ i : Fin m, if pts[l]'(Nat.lt_of_succ_lt hl) < x i ∧ x i ≤ pts[l + 1] then f i else 0
        else 0 := by
  have hlen_pos : 0 < pts.length := List.length_pos_of_ne_nil hne
  have hdec : ∀ d, ∀ t', (htd : t' + d = pts.length - 1) →
      ∑ i ∈ rightIdx x (pts[t']'(by omega)), f i =
        ∑ l ∈ (Finset.range (pts.length - 1)).filter (t' ≤ ·),
          if hl : l + 1 < pts.length then
            ∑ i : Fin m, if pts[l]'(Nat.lt_of_succ_lt hl) < x i ∧ x i ≤ pts[l + 1] then f i else 0
          else 0 := by
    intro d
    induction d with
    | zero =>
      intro t' htd
      have ht'_eq : t' = pts.length - 1 := by omega
      have ht_last : pts[t']'(by omega) = N := by
        simp [ht'_eq, ← hlast, List.getLast_eq_getElem hne]
      have hempty_R : rightIdx x (pts[t']'(by omega)) = ∅ := by
        ext i
        simp only [mem_rightIdx, ht_last, Finset.notMem_empty, iff_false, not_lt]
        exact (hx i).2
      have hempty_F : (Finset.range (pts.length - 1)).filter (t' ≤ ·) = ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hempty_R, hempty_F]
      simp
    | succ d ih =>
      intro t' htd
      have hl : t' + 1 < pts.length := by omega
      have hstep : pts[t'] < pts[t' + 1] := hinc t' hl
      have hfilt : (Finset.range (pts.length - 1)).filter (t' ≤ ·) =
          insert t' ((Finset.range (pts.length - 1)).filter (t' + 1 ≤ ·)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      have hnotmem : t' ∉ (Finset.range (pts.length - 1)).filter (t' + 1 ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le]
        omega
      rw [hfilt, Finset.sum_insert hnotmem, dite_eq_left hl, ← ih (t' + 1) (by omega)]
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin m => pts[t'] < x i ∧ x i ≤ pts[t' + 1])
          (rightIdx x pts[t' + 1]) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [mem_rightIdx] at hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
        omega
      have hunion :
          (Finset.univ.filter fun i : Fin m => pts[t'] < x i ∧ x i ≤ pts[t' + 1]) ∪
            rightIdx x pts[t' + 1] = rightIdx x pts[t'] := by
        ext i
        simp only [Finset.mem_union, mem_rightIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_filter]
  exact hdec (pts.length - 1 - t) t (by omega)

/-- Output split selected by Pass 2 of Algorithm 2 (`main.tex:505`) from a list of positive
candidate splits `posSplits` (minimizing exact `regLoss x y j` over `posSplits`). -/
noncomputable def selectMinRegSplit {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ)
    (posSplits : List ℕ) : ℕ :=
  if hne : posSplits.toFinset.Nonempty then
    Classical.choose (Finset.exists_min_image posSplits.toFinset (regLoss x y) hne)
  else 1

/-- Deterministic correctness of Algorithm 2 on any good sample `ω` (`main.tex:542–550`):
under `SamplingRangeGood N x (ε * m) p ω`, Algorithm 2 returns a split `jOut ∈ [1, N]` with
`regLoss x y jOut ≤ regOpt N x y + 5 * ε * M²` using at most `⌊16 / ε⌋₊ + 2` candidate splits. -/
theorem regressionAdditive_of_good {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (x : Fin m → ℕ) {y : Fin m → ℝ} {M : ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M)
    {ε p : ℝ} (hε : 0 < ε) {ω : Fin m → Bool}
    (hgood : SamplingRangeGood N x (ε * (m : ℝ)) p ω) :
    let est := fun a b => (sampledRangeCount x a b ω : ℝ) / p
    let posSplits := (buildCandidateSplitsLoop N est (ε * (m : ℝ)) N 0).1
    let jOut := selectMinRegSplit x y posSplits
    posSplits.length ≤ ⌊16 / ε⌋₊ + 2 ∧
    1 ≤ jOut ∧ jOut ≤ N ∧
    regLoss x y jOut ≤ regOpt N x y + 5 * ε * M ^ 2 := by
  intro est posSplits jOut
  obtain ⟨hlen, hbounds, happrox⟩ := buildCandidateSplits_of_good hN hm x hε hgood
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_regLoss_eq_regOpt hN x y
  obtain ⟨jc, hjc_mem, hle_jc, hgap⟩ := happrox jStar hj1 hjN
  have hne : posSplits.toFinset.Nonempty := ⟨jc, List.mem_toFinset.mpr hjc_mem⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image posSplits.toFinset (regLoss x y) hne)
  have hjOut_eq :
      jOut = Classical.choose (Finset.exists_min_image posSplits.toFinset (regLoss x y) hne) := by
    simp only [jOut, selectMinRegSplit, dite_eq_left hne]
  have hjOut_mem : jOut ∈ posSplits := List.mem_toFinset.mp (hjOut_eq ▸ hspec.1)
  have hjOut_bnd := hbounds jOut hjOut_mem
  have hle_c : regLoss x y jOut ≤ regLoss x y jc := by
    rw [hjOut_eq]
    exact hspec.2 jc (List.mem_toFinset.mpr hjc_mem)
  have hstab := regLoss_le_add_of_lt hm x hy hle_jc
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h5 : (5 * (iocCount x jStar jc : ℝ) * M ^ 2) / (4 * (m : ℝ)) ≤ 5 * ε * M ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  refine ⟨hlen, hjOut_bnd.1, hjOut_bnd.2, ?_⟩
  linarith

/-- **Theorem `thm:main-regression` (2) (`main.tex:181–182`, `510–572`)**:
With sampling probability `p = min 1 (C log N / (ε' m))` where `ε' = ε / (5 M²)` (`C ≥ 8`, `N ≥ 2`,
`M > 0`, `0 < ε`), the 2-pass Algorithm 2 simultaneously achieves:
1. `regLoss x y jOut ≤ regOpt N x y + ε`,
2. candidate count `|S| ≤ ⌊80 M² / ε⌋₊ + 2 = O(M² / ε)`, and
3. total sample count `≤ 2 * max (C * log N / ε') (3 * log N) = O(M² log N / ε)`
with probability at least `1 - 2 / N`. -/
theorem regressionAdditive_highProb {N m : ℕ} (hN : 2 ≤ N) (hm : 0 < m)
    (x : Fin m → ℕ) {y : Fin m → ℝ} {M ε C : ℝ}
    (hM : 0 < M) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) (hε : 0 < ε) (hC : 8 ≤ C)
    (p : I) (hp_eq : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / ((ε / (5 * M ^ 2)) * (m : ℝ)))) :
    let ε' := ε / (5 * M ^ 2)
    let μ := max (C * Real.log (N : ℝ) / ε') (3 * Real.log (N : ℝ))
    1 - 2 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω |
          let est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
          let posSplits := (buildCandidateSplitsLoop N est (ε' * (m : ℝ)) N 0).1
          let jOut := selectMinRegSplit x y posSplits
          posSplits.length ≤ ⌊16 / ε'⌋₊ + 2 ∧
          1 ≤ jOut ∧ jOut ≤ N ∧
          regLoss x y jOut ≤ regOpt N x y + ε ∧
          (totalSampled ω : ℝ) ≤ 2 * μ}).toReal := by
  intro ε' μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hε' : 0 < ε' := by positivity
  have hT : 0 < ε' * (m : ℝ) := mul_pos hε' hmR
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp_pos : 0 < (p : ℝ) := by
    rw [hp_eq]
    exact lt_min zero_lt_one (by positivity)
  have hgood_prob := sampling_range_estimation_clamped hN x hT hC p hp_eq
  have hμ_ge : (p : ℝ) * (m : ℝ) ≤ μ := by
    have h1 : (p : ℝ) ≤ C * Real.log (N : ℝ) / (ε' * (m : ℝ)) := by
      rw [hp_eq]
      exact min_le_right _ _
    have h2 : (p : ℝ) * (m : ℝ) ≤ C * Real.log (N : ℝ) / ε' := by
      have hmul := mul_le_mul_of_nonneg_right h1 hmR.le
      refine hmul.trans_eq ?_
      field_simp
    exact h2.trans (le_max_left _ _)
  have hcnt_prob := sampling_total_count_bound (by omega) p hμ_ge (le_max_right _ _)
  set Egood : Set (Fin m → Bool) := {ω | SamplingRangeGood N x (ε' * (m : ℝ)) (p : ℝ) ω}
  set Ecnt : Set (Fin m → Bool) := {ω | (totalSampled ω : ℝ) ≤ 2 * μ}
  set Eout : Set (Fin m → Bool) :=
    {ω |
      let est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
      let posSplits := (buildCandidateSplitsLoop N est (ε' * (m : ℝ)) N 0).1
      let jOut := selectMinRegSplit x y posSplits
      posSplits.length ≤ ⌊16 / ε'⌋₊ + 2 ∧
      1 ≤ jOut ∧ jOut ≤ N ∧
      regLoss x y jOut ≤ regOpt N x y + ε ∧
      (totalSampled ω : ℝ) ≤ 2 * μ}
  have hsub : Egood ∩ Ecnt ⊆ Eout := by
    intro ω ⟨h1, h2⟩
    have hdet := regressionAdditive_of_good (by omega) hm x hy hε' h1
    have h5ε : 5 * ε' * M ^ 2 = ε := by
      simp only [ε']
      field_simp
    rw [h5ε] at hdet
    exact ⟨hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2, h2⟩
  have hbad_sub : Eoutᶜ ⊆ Egoodᶜ ∪ {ω | 2 * μ ≤ (totalSampled ω : ℝ)} := by
    intro ω hω
    by_cases hg : ω ∈ Egood
    · refine Or.inr ?_
      by_contra hlt
      have hcnt_mem : (totalSampled ω : ℝ) ≤ 2 * μ := le_of_not_ge hlt
      exact hω (hsub ⟨hg, hcnt_mem⟩)
    · exact Or.inl hg
  have hbad_le : ((bernoulliSamplePMF m p).toOuterMeasure Eoutᶜ).toReal ≤ 2 / (N : ℝ) := by
    have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hbad_sub)
    have h2 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := (bernoulliSamplePMF m p).toOuterMeasure)
        Egoodᶜ {ω | 2 * μ ≤ (totalSampled ω : ℝ)})
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
    have hcomp_g := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Egood
    have htwo : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
    linarith
  have hcomp_o := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Eout
  linarith

end Papers.arxiv_2403_19867
