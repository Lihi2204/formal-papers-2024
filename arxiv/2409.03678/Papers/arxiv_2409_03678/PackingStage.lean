module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v2, https://arxiv.org/abs/2409.03678v2, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03678.PackingOptionA
public import Papers.arxiv_2409_03678.PackingOptionB

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Iterative Cantor-Tree Stage Construction (`arXiv:2409.03678v2`, Section 5)

Constructs the inductive alternating Option (A) / Option (B) line-and-mark tower
`(stageScale, stageLines, stageMarks)` and the limiting compact sets `limitLines` and `limitSet`
from Section 5 of Jonathan M. Fraser, *On variants of the Furstenberg set problem*
(`arXiv:2409.03678v2`), together with separation, nesting, unique-parent, coherent branch, and
limit-point realization estimates.

## Main declarations

- `Papers.arxiv_2409_03678.stageTargetExp`: adaptive Option (B) exponent sequence converging
  to `s_eff` while staying strictly below `1` at every stage.
- `Papers.arxiv_2409_03678.stageScale`, `stageLines`, `stageMarks`, `stageRatDen`,
  `stageAllMarks`, `stageLineNhds`, `stagePointNhds`: inductive stage data.
- `Papers.arxiv_2409_03678.limitLines`, `Papers.arxiv_2409_03678.limitSet`: nested compact
  limit sets `⋂ k, stageLineNhds k` and `⋂ k, stagePointNhds k`.
- `Papers.arxiv_2409_03678.stageParent`, `Papers.arxiv_2409_03678.stageBranch`,
  `Papers.arxiv_2409_03678.branchPointSet`: unique-parent and coherent-branch machinery for
  line intersections and limit-point extraction.

## Source correspondence

- `main.tex`: Section 5 iterative Option (A) / Option (B)
  construction in the proof of Theorem 1.4.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

section TowerDefs

/-- Adaptive stage exponent for Option (B): constant `s_eff` when `s_eff < 1`, and
`1 - 1 / (k + 2)` when `s_eff = 1` so `0 < stageTargetExp s_eff k < 1` at every stage. -/
def stageTargetExp (s_eff : ℝ) (k : ℕ) : ℝ :=
  if s_eff < 1 then s_eff else 1 - 1 / ((k : ℝ) + 2)

/-- Unfolding formula for `stageTargetExp`. -/
theorem stageTargetExp_def (s_eff : ℝ) (k : ℕ) :
    stageTargetExp s_eff k = if s_eff < 1 then s_eff else 1 - 1 / ((k : ℝ) + 2) := by
  unfold stageTargetExp; rfl

/-- `0 < stageTargetExp s_eff k` whenever `0 < s_eff`. -/
theorem stageTargetExp_pos {s_eff : ℝ} (hs0 : 0 < s_eff) (k : ℕ) :
    0 < stageTargetExp s_eff k := by
  rw [stageTargetExp_def]
  split_ifs with h
  · exact hs0
  · have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith

/-- `stageTargetExp s_eff k < 1` whenever `s_eff < 1` or `s_eff = 1`. -/
theorem stageTargetExp_lt_one (s_eff : ℝ) (k : ℕ) :
    stageTargetExp s_eff k < 1 := by
  rw [stageTargetExp_def]
  split_ifs with h
  · exact h
  · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith

/-- `stageTargetExp s_eff k ≤ s_eff` whenever `s_eff ≤ 1`. -/
theorem stageTargetExp_le {s_eff : ℝ} (hs1 : s_eff ≤ 1) (k : ℕ) :
    stageTargetExp s_eff k ≤ s_eff := by
  rw [stageTargetExp_def]
  split_ifs with h
  · exact le_rfl
  · have hge : s_eff = 1 := le_antisymm hs1 (not_lt.mp h)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith

/-- `stageTargetExp s_eff` converges to `s_eff` when `s_eff ≤ 1`. -/
theorem tendsto_stageTargetExp {s_eff : ℝ} (hs1 : s_eff ≤ 1) :
    Tendsto (stageTargetExp s_eff) atTop (𝓝 s_eff) := by
  by_cases h : s_eff < 1
  · have heq : stageTargetExp s_eff = fun _ ↦ s_eff := funext fun k ↦ by
      rw [stageTargetExp_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn
    rw [heq]; exact tendsto_const_nhds
  · have hs_eq : s_eff = 1 := le_antisymm hs1 (not_lt.mp h)
    have heq : stageTargetExp s_eff = fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) := funext fun k ↦ by
      rw [stageTargetExp_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt h
    rw [heq, hs_eq]
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
      dsimp [Function.comp_def]
      push_cast; ring_nf
    simpa using tendsto_const_nhds.sub h0

private def baseOriginLine (d : ℕ) (hd : 2 ≤ d) : AffineGrassmannian d 1 :=
  graphAffineLine d (by omega) 0 0

private def nextScaleExp (d : ℕ) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let α : ℝ := t / (2 * ((d - 1 : ℕ) : ℝ))
  let oneMinusS : ℝ := if 0 < 1 - s_seq k then 1 - s_seq k else 1
  min α (min (s_seq k) (min oneMinusS (1 / ((k : ℝ) + 1))))

private def nextScaleBound (d : ℕ) (k : ℕ) (η_k : ℝ)
    (Lset_k : Finset (AffineGrassmannian d 1))
    (marks_k : AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let Q_k : ℕ := if k = 0 then 1 else optionBRatDen η_k
  let M_k : ℕ := ∑ L' ∈ Lset_k, (marks_k L').card
  let L_k : ℕ := Lset_k.card
  min (1 / 2) (min (η_k / 576) (min (1 / ((L_k : ℝ) + 1))
    (min (1 / (((M_k : ℝ) + 1) * (10 * (Q_k : ℝ) + 1) ^ (d - 1)))
      (min (1 / (2 * (8 * (M_k : ℝ) + 1) ^ (k + 1)))
        (η_k ^ (2 * ((d - 1 : ℕ) : ℝ) * ((k : ℝ) + 2)))))))

private def nextStageScale (d : ℕ) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) (η_k : ℝ)
    (Lset_k : Finset (AffineGrassmannian d 1))
    (marks_k : AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (nextScaleBound d k η_k Lset_k marks_k) ^ (1 / nextScaleExp d t s_seq k)

private def rawParent {d : ℕ} (hd : 2 ≤ d) (t η_k η' : ℝ)
    (Lset_k : Finset (AffineGrassmannian d 1)) (L'' : AffineGrassmannian d 1) :
    AffineGrassmannian d 1 := by
  classical
  exact if h : ∃ L' ∈ Lset_k, L'' ∈ optionALines hd t η_k η' L' then h.choose
    else baseOriginLine d hd

private lemma rawParent_mem {d : ℕ} (hd : 2 ≤ d) (t η_k η' : ℝ)
    {Lset_k : Finset (AffineGrassmannian d 1)} {L'' : AffineGrassmannian d 1}
    (hex : ∃ L' ∈ Lset_k, L'' ∈ optionALines hd t η_k η' L') :
    rawParent hd t η_k η' Lset_k L'' ∈ Lset_k ∧
      L'' ∈ optionALines hd t η_k η' (rawParent hd t η_k η' Lset_k L'') := by
  classical
  simp only [rawParent, hex, ↓reduceDIte]
  exact hex.choose_spec

private def stageStep (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ)
    (prev : ℝ × Finset (AffineGrassmannian d 1) ×
      (AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d)))) :
    ℝ × Finset (AffineGrassmannian d 1) ×
      (AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  let η_k := prev.1
  let Lset_k := prev.2.1
  let marks_k := prev.2.2
  let η' := nextStageScale d t s_seq k η_k Lset_k marks_k
  let pair : Finset (AffineGrassmannian d 1) ×
      (AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d))) :=
    if Even k then
      let Lset' := Lset_k.biUnion (optionALines hd t η_k η')
      let marks' := fun L'' ↦
        if L'' ∈ Lset' then
          let L' := rawParent hd t η_k η' Lset_k L''
          optionAMarks hd t η_k η' L' L'' (marks_k L')
        else ∅
      (Lset', marks')
    else
      let marks' := fun L' ↦
        if L' ∈ Lset_k then optionBMarks (s_seq k) η_k η' L' (marks_k L') else ∅
      (Lset_k, marks')
  exact (η', pair.1, pair.2)

private def stageTriple (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    ℕ → ℝ × Finset (AffineGrassmannian d 1) ×
      (AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d)))
  | 0 => by
      classical
      let L₀ := baseOriginLine d hd
      exact (1, {L₀}, fun L ↦ if L = L₀ then {0} else ∅)
  | k + 1 => stageStep d hd t s_seq k (stageTriple d hd t s_seq k)

private lemma stageTriple_succ (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    stageTriple d hd t s_seq (k + 1) =
      stageStep d hd t s_seq k (stageTriple d hd t s_seq k) := rfl

/-- Scale parameter `η_k` at stage `k` of the inductive construction. -/
def stageScale (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  (stageTriple d hd t s_seq k).1

/-- Finite collection of `η_k`-separated affine lines at stage `k`. -/
def stageLines (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    Finset (AffineGrassmannian d 1) :=
  (stageTriple d hd t s_seq k).2.1

/-- Finite collection of `(12 * η_k)`-separated marked points on `L` at stage `k`. -/
def stageMarks (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ)
    (L : AffineGrassmannian d 1) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (stageTriple d hd t s_seq k).2.2 L

/-- Rational denominator `Q_k` at stage `k`: `1` at `k = 0`, and `optionBRatDen η_k` otherwise. -/
def stageRatDen (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 1 else optionBRatDen (stageScale d hd t s_seq k)

/-- Union of all marked points across all lines of `stageLines` at stage `k`. -/
def stageAllMarks (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (stageLines d hd t s_seq k).biUnion (stageMarks d hd t s_seq k)

/-- Closed `η_k`-neighborhood `mathcal{L}_k` of `stageLines k` in `AffineGrassmannian d 1`. -/
def stageLineNhds (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    Set (AffineGrassmannian d 1) :=
  ⋃ L' ∈ stageLines d hd t s_seq k, Metric.closedBall L' (stageScale d hd t s_seq k)

/-- Closed `(5 * η_k)`-neighborhood `X_k` of `stageAllMarks k` in `ℝ^d`. -/
def stagePointNhds (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x ∈ stageAllMarks d hd t s_seq k, Metric.closedBall x (5 * stageScale d hd t s_seq k)

/-- Limiting line family `mathcal{L} = ⋂ k, stageLineNhds k`. -/
def limitLines (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    Set (AffineGrassmannian d 1) :=
  ⋂ k : ℕ, stageLineNhds d hd t s_seq k

/-- Limiting Furstenberg-type set `X = ⋂ k, stagePointNhds k`. -/
def limitSet (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ k : ℕ, stagePointNhds d hd t s_seq k

/-- Parent line selector mapping each stage-`(k + 1)` line to its stage-`k` ancestor. -/
def stageParent (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ)
    (L'' : AffineGrassmannian d 1) : AffineGrassmannian d 1 :=
  if Even k then
    rawParent hd t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
      (stageLines d hd t s_seq k) L''
  else L''

/-- Value of `stageScale` at stage `0`. -/
@[simp] theorem stageScale_zero (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    stageScale d hd t s_seq 0 = 1 := by
  unfold stageScale stageTriple; rfl

/-- Value of `stageLines` at stage `0`. -/
theorem stageLines_zero (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    stageLines d hd t s_seq 0 = {graphAffineLine d (by omega) 0 0} := by
  unfold stageLines stageTriple baseOriginLine; rfl

/-- Value of `stageMarks` at stage `0` on the initial line. -/
theorem stageMarks_zero_origin (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    stageMarks d hd t s_seq 0 (graphAffineLine d (by omega) 0 0) = {0} := by
  classical
  unfold stageMarks stageTriple baseOriginLine
  simp

private lemma stageScale_succ_eq_nextStageScale {d : ℕ} (hd : 2 ≤ d) (t : ℝ)
    (s_seq : ℕ → ℝ) (k : ℕ) :
    stageScale d hd t s_seq (k + 1) =
      nextStageScale d t s_seq k (stageScale d hd t s_seq k)
        (stageLines d hd t s_seq k) (stageMarks d hd t s_seq k) := by
  unfold stageScale stageLines stageMarks
  rw [stageTriple_succ]; rfl

/-- Membership characterization for `stageLines (k + 1)` when `Even k`. -/
theorem mem_stageLines_succ_even_iff (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) {k : ℕ}
    (hk : Even k) {L'' : AffineGrassmannian d 1} :
    L'' ∈ stageLines d hd t s_seq (k + 1) ↔
      ∃ L' ∈ stageLines d hd t s_seq k,
        L'' ∈ optionALines hd t (stageScale d hd t s_seq k)
          (stageScale d hd t s_seq (k + 1)) L' := by
  classical
  rw [stageScale_succ_eq_nextStageScale hd t s_seq k]
  unfold stageLines stageScale stageMarks
  rw [stageTriple_succ]
  unfold stageStep
  simp only [hk, ↓reduceIte, Finset.mem_biUnion]

/-- Unfolding of `stageLines (k + 1)` when `Odd k`. -/
theorem stageLines_succ_odd (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) {k : ℕ}
    (hk : Odd k) :
    stageLines d hd t s_seq (k + 1) = stageLines d hd t s_seq k := by
  unfold stageLines
  rw [stageTriple_succ]
  unfold stageStep
  simp [Nat.not_even_iff_odd.mpr hk]

/-- Unfolding of `stageMarks (k + 1)` when `Even k`. -/
theorem stageMarks_succ_even (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) {k : ℕ}
    (hk : Even k) {L'' : AffineGrassmannian d 1}
    (hL'' : L'' ∈ stageLines d hd t s_seq (k + 1)) :
    stageMarks d hd t s_seq (k + 1) L'' =
      optionAMarks hd t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
        (stageParent d hd t s_seq k L'') L''
        (stageMarks d hd t s_seq k (stageParent d hd t s_seq k L'')) := by
  classical
  have hL''_ex := (mem_stageLines_succ_even_iff d hd t s_seq hk).mp hL''
  rw [stageScale_succ_eq_nextStageScale hd t s_seq k] at hL''_ex ⊢
  unfold stageLines stageScale stageMarks at hL''_ex
  unfold stageMarks stageParent stageScale stageLines
  rw [stageTriple_succ]
  unfold stageStep
  simp only [hk, ↓reduceIte]
  have hmem : L'' ∈ (stageTriple d hd t s_seq k).2.1.biUnion
      (optionALines hd t (stageTriple d hd t s_seq k).1
        (nextStageScale d t s_seq k (stageTriple d hd t s_seq k).1
          (stageTriple d hd t s_seq k).2.1 (stageTriple d hd t s_seq k).2.2)) :=
    Finset.mem_biUnion.mpr hL''_ex
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn]

/-- Unfolding of `stageMarks (k + 1)` when `Odd k`. -/
theorem stageMarks_succ_odd (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) {k : ℕ}
    (hk : Odd k) {L' : AffineGrassmannian d 1} (hL' : L' ∈ stageLines d hd t s_seq k) :
    stageMarks d hd t s_seq (k + 1) L' =
      optionBMarks (s_seq k) (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1)) L'
        (stageMarks d hd t s_seq k L') := by
  classical
  rw [stageScale_succ_eq_nextStageScale hd t s_seq k]
  unfold stageLines at hL'
  unfold stageMarks stageScale stageLines
  rw [stageTriple_succ]
  unfold stageStep
  have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
  simp only [hne, ↓reduceIte]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hL' hn]

/-- Unfolding of `stageRatDen`. -/
theorem stageRatDen_def (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    stageRatDen d hd t s_seq k =
      if k = 0 then 1 else optionBRatDen (stageScale d hd t s_seq k) := by
  unfold stageRatDen; rfl

/-- Unfolding formula for `stageAllMarks`. -/
theorem stageAllMarks_def (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    stageAllMarks d hd t s_seq k =
      (stageLines d hd t s_seq k).biUnion (stageMarks d hd t s_seq k) := by
  unfold stageAllMarks; rfl

/-- Membership characterization for `stageAllMarks`. -/
@[simp, grind =] theorem mem_stageAllMarks_iff (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stageAllMarks d hd t s_seq k ↔
      ∃ L' ∈ stageLines d hd t s_seq k, x ∈ stageMarks d hd t s_seq k L' := by
  rw [stageAllMarks_def]
  exact Finset.mem_biUnion

/-- Unfolding of `stageLineNhds`. -/
theorem stageLineNhds_def (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    stageLineNhds d hd t s_seq k =
      ⋃ L' ∈ stageLines d hd t s_seq k, Metric.closedBall L' (stageScale d hd t s_seq k) := by
  unfold stageLineNhds; rfl

/-- Unfolding of `stagePointNhds`. -/
theorem stagePointNhds_def (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    stagePointNhds d hd t s_seq k =
      ⋃ x ∈ stageAllMarks d hd t s_seq k,
        Metric.closedBall x (5 * stageScale d hd t s_seq k) := by
  unfold stagePointNhds; rfl

/-- Membership characterization for `limitLines`. -/
@[simp, grind =] theorem mem_limitLines_iff (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    {L : AffineGrassmannian d 1} :
    L ∈ limitLines d hd t s_seq ↔ ∀ k : ℕ, L ∈ stageLineNhds d hd t s_seq k := by
  unfold limitLines; simp only [mem_iInter]

/-- Membership characterization for `limitSet`. -/
@[simp, grind =] theorem mem_limitSet_iff (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ limitSet d hd t s_seq ↔ ∀ k : ℕ, x ∈ stagePointNhds d hd t s_seq k := by
  unfold limitSet; simp only [mem_iInter]

end TowerDefs

section StageInvariants

private lemma isCompact_biUnion_finset_closedBall {X : Type*} [MetricSpace X] [ProperSpace X]
    {ι : Type*} (F : Finset ι) (c : ι → X) (r : ℝ) :
    IsCompact (⋃ i ∈ F, Metric.closedBall (c i) r) :=
  F.isCompact_biUnion fun i _ ↦ isCompact_closedBall (c i) r

private lemma nonempty_iInter_nested_isCompact {X : Type*} [MetricSpace X]
    (S : ℕ → Set X) (hdec : ∀ k, S (k + 1) ⊆ S k) (hne : ∀ k, (S k).Nonempty)
    (hcomp : ∀ k, IsCompact (S k)) :
    (⋂ k, S k).Nonempty ∧ IsCompact (⋂ k, S k) :=
  ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdec hne (hcomp 0)
    fun k ↦ (hcomp k).isClosed,
    (hcomp 0).of_isClosed_subset (isClosed_iInter fun k ↦ (hcomp k).isClosed) (iInter_subset S 0)⟩

private lemma nextStageScale_bounds {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k)
    (k : ℕ) {η_k : ℝ} (hη_pos : 0 < η_k)
    (Lset_k : Finset (AffineGrassmannian d 1))
    (marks_k : AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d))) :
    let η' := nextStageScale d t s_seq k η_k Lset_k marks_k
    let Q_k : ℕ := if k = 0 then 1 else optionBRatDen η_k
    let M_k : ℕ := ∑ L' ∈ Lset_k, (marks_k L').card
    let L_k : ℕ := Lset_k.card
    let oneMinusS : ℝ := if 0 < 1 - s_seq k then 1 - s_seq k else 1
    0 < η' ∧ η' ≤ 1 / 2 ∧
      64 * η' ≤ η_k ∧
      576 * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ η_k ∧
      128 * η' ^ (s_seq k) ≤ η_k ∧
      (L_k : ℝ) ≤ η' ^ (-(1 / ((k : ℝ) + 1))) ∧
      (M_k : ℝ) * (10 * (Q_k : ℝ) + 1) ^ (d - 1) ≤ η' ^ (-(1 / ((k : ℝ) + 1))) ∧
      8 * (M_k : ℝ) ≤ (2 * η' ^ oneMinusS) ^ (-(1 / ((k : ℝ) + 1))) ∧
      η' ≤ η_k ^ (2 * ((d - 1 : ℕ) : ℝ) * ((k : ℝ) + 2)) := by
  intro η' Q_k M_k L_k oneMinusS
  have hd_sub1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by linarith
  have hα_pos : 0 < t / (2 * ((d - 1 : ℕ) : ℝ)) := div_pos ht0 hd_sub1_pos
  have hα_le : t / (2 * ((d - 1 : ℕ) : ℝ)) ≤ 1 := (div_le_one hd_sub1_pos).mpr ht_le
  have h1s_pos : 0 < oneMinusS := by dsimp [oneMinusS]; split_ifs with h <;> linarith
  have hk1_den : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := div_pos zero_lt_one hk1_den
  set p := nextScaleExp d t s_seq k
  have hp_pos : 0 < p := lt_min hα_pos (lt_min (hs_pos k) (lt_min h1s_pos hk1_pos))
  have hp_le : p ≤ 1 := (min_le_left _ _).trans hα_le
  have hp_α : p ≤ t / (2 * ((d - 1 : ℕ) : ℝ)) := min_le_left _ _
  have hp_s : p ≤ s_seq k := (min_le_right _ _).trans (min_le_left _ _)
  have hp_1s : p ≤ oneMinusS :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp_k : p ≤ 1 / ((k : ℝ) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set B := nextScaleBound d k η_k Lset_k marks_k
  have hL_den_pos : (0 : ℝ) < (L_k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L_k]
  have hM_den_pos : (0 : ℝ) < (M_k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_k]
  have hQ_pos : (0 : ℝ) < 10 * (Q_k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Q_k]
  have hMQ_den_pos : (0 : ℝ) < ((M_k : ℝ) + 1) * (10 * (Q_k : ℝ) + 1) ^ (d - 1) :=
    mul_pos hM_den_pos (pow_pos hQ_pos _)
  have h8M_pos : (0 : ℝ) < 8 * (M_k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_k]
  have hM_pow_pos : (0 : ℝ) < 2 * (8 * (M_k : ℝ) + 1) ^ (k + 1) :=
    mul_pos zero_lt_two (pow_pos h8M_pos _)
  have hB_pos : 0 < B :=
    lt_min (by norm_num) (lt_min (div_pos hη_pos (by norm_num))
      (lt_min (div_pos zero_lt_one hL_den_pos) (lt_min (div_pos zero_lt_one hMQ_den_pos)
        (lt_min (div_pos zero_lt_one hM_pow_pos) (Real.rpow_pos_of_pos hη_pos _)))))
  have hB_half : B ≤ 1 / 2 := min_le_left _ _
  have hB_η : B ≤ η_k / 576 := (min_le_right _ _).trans (min_le_left _ _)
  have hB_L : B ≤ 1 / ((L_k : ℝ) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hB_MQ : B ≤ 1 / (((M_k : ℝ) + 1) * (10 * (Q_k : ℝ) + 1) ^ (d - 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hB_M : B ≤ 1 / (2 * (8 * (M_k : ℝ) + 1) ^ (k + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hB_pow : B ≤ η_k ^ (2 * ((d - 1 : ℕ) : ℝ) * ((k : ℝ) + 2)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hη'_pos : 0 < η' := Real.rpow_pos_of_pos hB_pos _
  have hη'_le_B : η' ≤ B := by
    have h1p : 1 ≤ 1 / p := (one_le_div hp_pos).mpr hp_le
    simpa [η', nextStageScale] using Real.rpow_le_rpow_of_exponent_ge hB_pos (by linarith) h1p
  have hη'_half : η' ≤ 1 / 2 := hη'_le_B.trans hB_half
  have hη'_le1 : η' ≤ 1 := by linarith
  have hη'p_eq : η' ^ p = B := by
    dsimp [η', nextStageScale, B, p]
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hrpow_le_B : ∀ {e : ℝ}, p ≤ e → η' ^ e ≤ B := fun {e} hpe ↦
    (Real.rpow_le_rpow_of_exponent_ge hη'_pos hη'_le1 hpe).trans hη'p_eq.le
  refine ⟨hη'_pos, hη'_half, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : η' ≤ η_k / 576 := hη'_le_B.trans hB_η
    linarith
  · exact (mul_le_mul_of_nonneg_left (hrpow_le_B hp_α) (by norm_num)).trans (by linarith)
  · exact (mul_le_mul_of_nonneg_left (hrpow_le_B hp_s) (by norm_num)).trans (by linarith)
  · have h1 : η' ^ (1 / ((k : ℝ) + 1)) ≤ 1 / ((L_k : ℝ) + 1) := (hrpow_le_B hp_k).trans hB_L
    have h2 : (L_k : ℝ) + 1 ≤ η' ^ (-(1 / ((k : ℝ) + 1))) := by
      rw [Real.rpow_neg hη'_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hη'_pos _),
        mul_comm]
      exact (le_div_iff₀ hL_den_pos).mp h1
    linarith
  · have h1 : η' ^ (1 / ((k : ℝ) + 1)) ≤
        1 / (((M_k : ℝ) + 1) * (10 * (Q_k : ℝ) + 1) ^ (d - 1)) := (hrpow_le_B hp_k).trans hB_MQ
    have h2 : ((M_k : ℝ) + 1) * (10 * (Q_k : ℝ) + 1) ^ (d - 1) ≤
        η' ^ (-(1 / ((k : ℝ) + 1))) := by
      rw [Real.rpow_neg hη'_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hη'_pos _),
        mul_comm]
      exact (le_div_iff₀ hMQ_den_pos).mp h1
    have h3 : (M_k : ℝ) * (10 * (Q_k : ℝ) + 1) ^ (d - 1) ≤
        ((M_k : ℝ) + 1) * (10 * (Q_k : ℝ) + 1) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hQ_pos.le _)
    exact h3.trans h2
  · have h1 : η' ^ oneMinusS ≤ 1 / (2 * (8 * (M_k : ℝ) + 1) ^ (k + 1)) :=
      (hrpow_le_B hp_1s).trans hB_M
    have h2 : 2 * η' ^ oneMinusS ≤ ((8 * (M_k : ℝ) + 1) ^ (k + 1))⁻¹ := by
      have heq : 2 * (1 / (2 * (8 * (M_k : ℝ) + 1) ^ (k + 1))) =
          ((8 * (M_k : ℝ) + 1) ^ (k + 1))⁻¹ := by
        field_simp
      exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq heq
    have hbase_pos : 0 < 2 * η' ^ oneMinusS := mul_pos zero_lt_two (Real.rpow_pos_of_pos hη'_pos _)
    have h3 := Real.rpow_le_rpow_of_nonpos hbase_pos h2 (neg_nonpos.mpr hk1_pos.le)
    have hrhs_eq : (((8 * (M_k : ℝ) + 1) ^ (k + 1))⁻¹) ^ (-(1 / ((k : ℝ) + 1))) =
        8 * (M_k : ℝ) + 1 := by
      rw [← Real.rpow_natCast (8 * (M_k : ℝ) + 1) (k + 1), ← Real.rpow_neg h8M_pos.le,
        ← Real.rpow_mul h8M_pos.le]
      have heq : -((k + 1 : ℕ) : ℝ) * -(1 / ((k : ℝ) + 1)) = 1 := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_den.ne']
      rw [heq, Real.rpow_one]
    linarith [hrhs_eq ▸ h3]
  · exact hη'_le_B.trans hB_pow

private def StageInv (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) : Prop :=
  let η_k := stageScale d hd t s_seq k
  let Lset_k := stageLines d hd t s_seq k
  let marks_k := stageMarks d hd t s_seq k
  let Q_k := stageRatDen d hd t s_seq k
  0 < η_k ∧ η_k ≤ 1 ∧ Lset_k.Nonempty ∧
    Metric.IsSeparated (Real.toNNReal η_k : ℝ≥0∞) (Lset_k : Set (AffineGrassmannian d 1)) ∧
    (∀ L' ∈ Lset_k, (marks_k L').Nonempty ∧
      (∀ x ∈ marks_k L', x ∈ L') ∧
      Metric.IsSeparated (Real.toNNReal (12 * η_k) : ℝ≥0∞)
        (marks_k L' : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x ∈ marks_k L', ‖x‖ ≤ 2 - 2 * η_k)) ∧
    (Even k → 1 ≤ Q_k ∧ ∀ L' ∈ Lset_k, ∀ x ∈ marks_k L', ∃ mInt : ℤ,
      |mInt| ≤ 2 * (Q_k : ℤ) ∧
        ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ = (mInt : ℝ) / (Q_k : ℝ))

private lemma stageInv_zero {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) :
    StageInv d hd t s_seq 0 := by
  let L₀ := graphAffineLine d (by omega) 0 0
  have hL0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ L₀ := by
    dsimp [L₀]; rw [graphAffineLine_def]
    simp
  have hL0_base : L₀.basePoint = 0 := by
    have hb := AffineGrassmannian.basePoint_eq_starProjection_of_mem hL0_mem
    exact hb.trans (map_zero _)
  refine ⟨zero_lt_one, le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [stageLines_zero]; exact Finset.singleton_nonempty _
  · rw [stageLines_zero, Finset.coe_singleton]
    intro _ hx _ hy hne
    rw [Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  · intro L' hL'
    rw [stageLines_zero, Finset.mem_singleton] at hL'
    subst hL'
    have hm_eq : stageMarks d hd t s_seq 0 L₀ = {0} := stageMarks_zero_origin d hd t s_seq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm_eq]; exact Finset.singleton_nonempty 0
    · intro x hx
      rw [hm_eq, Finset.mem_singleton] at hx
      subst hx; exact hL0_mem
    · rw [hm_eq, Finset.coe_singleton]
      intro _ hx _ hy hne
      rw [Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hne
    · intro x hx
      rw [hm_eq, Finset.mem_singleton] at hx
      subst hx; simp
  · intro _
    refine ⟨le_rfl, fun L' hL' x hx ↦ ?_⟩
    rw [stageLines_zero, Finset.mem_singleton] at hL'
    subst hL'
    have hm_eq : stageMarks d hd t s_seq 0 L₀ = {0} := stageMarks_zero_origin d hd t s_seq
    rw [hm_eq, Finset.mem_singleton] at hx
    subst hx
    refine ⟨0, by norm_num, ?_⟩
    rw [stageRatDen_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hL0_base]
    simp

private lemma stageInv_all {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) : StageInv d hd t s_seq k := by
  have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    linarith
  induction k with
  | zero => exact stageInv_zero hd t s_seq
  | succ k ih =>
    obtain ⟨hη_pos, hη_le1, hL_ne, hL_sep, hM_inv, hQ_inv⟩ := ih
    let η_k := stageScale d hd t s_seq k
    let η' := stageScale d hd t s_seq (k + 1)
    let Lset_k := stageLines d hd t s_seq k
    let marks_k := stageMarks d hd t s_seq k
    have hη'_eq : η' = nextStageScale d t s_seq k η_k Lset_k marks_k :=
      stageScale_succ_eq_nextStageScale hd t s_seq k
    obtain ⟨hη'_pos, hη'_half, h64, h576, h128, _, _, _, _⟩ := hη'_eq ▸
      nextStageScale_bounds hd ht0 ht_le hs_pos k hη_pos Lset_k marks_k
    have hη'_le1 : η' ≤ 1 := by linarith
    have hL_base : ∀ L' ∈ Lset_k, ‖L'.basePoint‖ ≤ 2 := fun L' hL' ↦ by
      obtain ⟨x, hx⟩ := (hM_inv L' hL').1
      have hxL := (hM_inv L' hL').2.1 x hx
      have hxn := (hM_inv L' hL').2.2.2 x hx
      rw [AffineGrassmannian.basePoint_eq_starProjection_of_mem hxL]
      exact (L'.directionᗮ.norm_starProjection_apply_le x).trans (by linarith)
    by_cases hk_even : Even k
    · have hnext_odd : ¬ Even (k + 1) := fun h ↦ by
        obtain ⟨m, hm⟩ := hk_even
        obtain ⟨n, hn⟩ := h
        omega
      have hALines : ∀ L' ∈ Lset_k, _ := fun L' hL' ↦
        optionALines_spec hd ht0 ht_le hη_pos hη_le1 hη'_pos h576 (hL_base L' hL')
      have hAMarks : ∀ L' ∈ Lset_k, _ := fun L' hL' ↦
        optionAMarks_spec hd ht0 ht_le hη_pos hη_le1 hη'_pos h576 h64
          (hM_inv L' hL').1 (hM_inv L' hL').2.1 (hM_inv L' hL').2.2.1 (hM_inv L' hL').2.2.2
      have hparent_mem : ∀ {L'' : AffineGrassmannian d 1},
          L'' ∈ stageLines d hd t s_seq (k + 1) →
          stageParent d hd t s_seq k L'' ∈ Lset_k ∧
            L'' ∈ optionALines hd t η_k η' (stageParent d hd t s_seq k L'') := by
        intro L'' hL''
        have hL''_ex := (mem_stageLines_succ_even_iff d hd t s_seq hk_even).mp hL''
        unfold stageParent
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk_even hn]
        exact rawParent_mem hd t η_k η' hL''_ex
      refine ⟨hη'_pos, hη'_le1, ?_, ?_, ?_, fun h ↦ absurd h hnext_odd⟩
      · obtain ⟨L₀, hL₀⟩ := hL_ne
        obtain ⟨L'', hL''⟩ := (hALines L₀ hL₀).1
        exact ⟨L'', (mem_stageLines_succ_even_iff d hd t s_seq hk_even).mpr ⟨L₀, hL₀, hL''⟩⟩
      · intro L''₁ h₁ L''₂ h₂ hne
        have hp₁ := hparent_mem (Finset.mem_coe.mp h₁)
        have hp₂ := hparent_mem (Finset.mem_coe.mp h₂)
        set L'₁ := stageParent d hd t s_seq k L''₁
        set L'₂ := stageParent d hd t s_seq k L''₂
        have hL'₁ : L'₁ ∈ Lset_k := hp₁.1
        have hchild₁ : L''₁ ∈ optionALines hd t η_k η' L'₁ := hp₁.2
        have hL'₂ : L'₂ ∈ Lset_k := hp₂.1
        have hchild₂ : L''₂ ∈ optionALines hd t η_k η' L'₂ := hp₂.2
        rcases eq_or_ne L'₁ L'₂ with hpeq | hpne
        · rw [← hpeq] at hchild₂
          exact (hALines L'₁ hL'₁).2.2.1 (Finset.mem_coe.mpr hchild₁)
            (Finset.mem_coe.mpr hchild₂) hne
        · have hs := hL_sep (Finset.mem_coe.mpr hL'₁) (Finset.mem_coe.mpr hL'₂) hpne
          change (Real.toNNReal η_k : ℝ≥0∞) < edist L'₁ L'₂ at hs
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη_pos.le] at hs
          have hsepL' : η_k < dist L'₁ L'₂ :=
            (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hpne)).mp hs
          have hrA_le : optionARadius d t η_k η' ≤ η_k := by
            have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
              rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
            have hpow : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ 1 :=
              Real.rpow_le_one hη'_pos.le hη'_le1 hexp
            simpa [optionARadius_eq] using mul_le_of_le_one_left hη_pos.le hpow
          have hd₁ : dist L''₁ L'₁ ≤ η_k / 8 :=
            ((hALines L'₁ hL'₁).2.1 L''₁ hchild₁).trans (by linarith)
          have hd₂ : dist L''₂ L'₂ ≤ η_k / 8 :=
            ((hALines L'₂ hL'₂).2.1 L''₂ hchild₂).trans (by linarith)
          have htri : dist L'₁ L'₂ ≤ dist L'₁ L''₁ + dist L''₁ L''₂ + dist L''₂ L'₂ :=
            (dist_triangle_left L'₁ L'₂ L''₁).trans (by
              have := dist_triangle L''₁ L''₂ L'₂; linarith [dist_comm L'₁ L''₁])
          have hgt : η' < dist L''₁ L''₂ := by
            rw [dist_comm L'₁ L''₁] at htri
            linarith
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη'_pos.le]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hη'_pos hgt)).mpr hgt
      · intro L'' hL''
        have hp := hparent_mem hL''
        have hspec := (hAMarks (stageParent d hd t s_seq k L'') hp.1).1 L'' hp.2
        rw [stageMarks_succ_even d hd t s_seq hk_even hL'']
        exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
      have hlines_eq : stageLines d hd t s_seq (k + 1) = Lset_k :=
        stageLines_succ_odd d hd t s_seq hk_odd
      have hBMarks : ∀ L' ∈ Lset_k, _ := fun L' hL' ↦
        optionBMarks_spec (hs_pos k) (hs_le k) hη_pos hη_le1 hη'_pos h128
          (hM_inv L' hL').1 (hM_inv L' hL').2.1 (hM_inv L' hL').2.2.1 (hM_inv L' hL').2.2.2
      refine ⟨hη'_pos, hη'_le1, hlines_eq ▸ hL_ne, ?_, ?_, ?_⟩
      · rw [hlines_eq]
        intro L₁ h₁ L₂ h₂ hne
        have hs := hL_sep h₁ h₂ hne
        change (Real.toNNReal η_k : ℝ≥0∞) < edist L₁ L₂ at hs
        have hle_nn : (Real.toNNReal η' : ℝ≥0∞) ≤ Real.toNNReal η_k := by
          rw [ENNReal.coe_le_coe, Real.toNNReal_le_toNNReal_iff hη_pos.le]
          linarith
        exact hle_nn.trans_lt hs
      · intro L' hL'
        have hL'k : L' ∈ Lset_k := hlines_eq ▸ hL'
        have hspec := hBMarks L' hL'k
        rw [stageMarks_succ_odd d hd t s_seq hk_odd hL'k]
        exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.1⟩
      · intro _
        have hQ_eq : stageRatDen d hd t s_seq (k + 1) = optionBRatDen η' := by
          rw [stageRatDen_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
        refine ⟨hQ_eq ▸ optionBRatDen_ge_one η', fun L' hL' x hx ↦ ?_⟩
        have hL'k : L' ∈ Lset_k := hlines_eq ▸ hL'
        rw [stageMarks_succ_odd d hd t s_seq hk_odd hL'k] at hx
        simpa only [hQ_eq] using (hBMarks L' hL'k).2.2.2.2.2.1 x hx

/-- Complete scale bounds linking stage `k` and stage `k + 1`. -/
theorem stageScale_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) :
    let η_k := stageScale d hd t s_seq k
    let η' := stageScale d hd t s_seq (k + 1)
    let Q_k := stageRatDen d hd t s_seq k
    let M_k := ∑ L' ∈ stageLines d hd t s_seq k, (stageMarks d hd t s_seq k L').card
    let L_k := (stageLines d hd t s_seq k).card
    let oneMinusS : ℝ := if 0 < 1 - s_seq k then 1 - s_seq k else 1
    0 < η_k ∧ η_k ≤ 1 ∧ 0 < η' ∧ η' ≤ 1 / 2 ∧
      64 * η' ≤ η_k ∧
      576 * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ η_k ∧
      128 * η' ^ (s_seq k) ≤ η_k ∧
      (L_k : ℝ) ≤ η' ^ (-(1 / ((k : ℝ) + 1))) ∧
      (M_k : ℝ) * (10 * (Q_k : ℝ) + 1) ^ (d - 1) ≤ η' ^ (-(1 / ((k : ℝ) + 1))) ∧
      8 * (M_k : ℝ) ≤ (2 * η' ^ oneMinusS) ^ (-(1 / ((k : ℝ) + 1))) ∧
      η' ≤ η_k ^ (2 * ((d - 1 : ℕ) : ℝ) * ((k : ℝ) + 2)) := by
  obtain ⟨hη_pos, hη_le1, _, _, _, _⟩ := stageInv_all hd ht0 ht_le hs_pos hs_le k
  have hη'_eq := stageScale_succ_eq_nextStageScale hd t s_seq k
  have hspec := nextStageScale_bounds hd ht0 ht_le hs_pos k hη_pos
    (stageLines d hd t s_seq k) (stageMarks d hd t s_seq k)
  have hQ_eq : stageRatDen d hd t s_seq k =
      if k = 0 then 1 else optionBRatDen (stageScale d hd t s_seq k) :=
    stageRatDen_def d hd t s_seq k
  simpa only [← hη'_eq, ← hQ_eq] using
    ⟨hη_pos, hη_le1, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
      hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2⟩

/-- Line-family invariants at stage `k`: nonemptiness, `η_k`-separation, and basepoint bound. -/
theorem stageLines_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) (k : ℕ) :
    (stageLines d hd t s_seq k).Nonempty ∧
      Metric.IsSeparated (Real.toNNReal (stageScale d hd t s_seq k) : ℝ≥0∞)
        (stageLines d hd t s_seq k : Set (AffineGrassmannian d 1)) ∧
      (∀ L' ∈ stageLines d hd t s_seq k, ‖L'.basePoint‖ ≤ 2) := by
  obtain ⟨hη0, _, hL_ne, hL_sep, hM_inv, _⟩ := stageInv_all hd ht0 ht_le hs_pos hs_le k
  refine ⟨hL_ne, hL_sep, fun L' hL' ↦ ?_⟩
  obtain ⟨x, hx⟩ := (hM_inv L' hL').1
  have hxL := (hM_inv L' hL').2.1 x hx
  have hxn := (hM_inv L' hL').2.2.2 x hx
  rw [AffineGrassmannian.basePoint_eq_starProjection_of_mem hxL]
  exact (L'.directionᗮ.norm_starProjection_apply_le x).trans (by linarith)

/-- Mark-set invariants on each stage-`k` line `L'`. -/
theorem stageMarks_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) {L' : AffineGrassmannian d 1} (hL' : L' ∈ stageLines d hd t s_seq k) :
    (stageMarks d hd t s_seq k L').Nonempty ∧
      (∀ x ∈ stageMarks d hd t s_seq k L', x ∈ L') ∧
      Metric.IsSeparated (Real.toNNReal (12 * stageScale d hd t s_seq k) : ℝ≥0∞)
        (stageMarks d hd t s_seq k L' : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x ∈ stageMarks d hd t s_seq k L', ‖x‖ ≤ 2 - 2 * stageScale d hd t s_seq k) :=
  (stageInv_all hd ht0 ht_le hs_pos hs_le k).2.2.2.2.1 L' hL'

/-- Rational coordinate invariants at even stages `k`. -/
theorem stageMarks_rat_even {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk : Even k) :
    1 ≤ stageRatDen d hd t s_seq k ∧
      ∀ L' ∈ stageLines d hd t s_seq k, ∀ x ∈ stageMarks d hd t s_seq k L',
        ∃ mInt : ℤ, |mInt| ≤ 2 * (stageRatDen d hd t s_seq k : ℤ) ∧
          ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ =
            (mInt : ℝ) / (stageRatDen d hd t s_seq k : ℝ) :=
  (stageInv_all hd ht0 ht_le hs_pos hs_le k).2.2.2.2.2 hk

/-- Parent line invariants for `L'' ∈ stageLines (k + 1)`. -/
theorem stageParent_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) {L'' : AffineGrassmannian d 1} (hL'' : L'' ∈ stageLines d hd t s_seq (k + 1)) :
    stageParent d hd t s_seq k L'' ∈ stageLines d hd t s_seq k ∧
      dist L'' (stageParent d hd t s_seq k L'') ≤ stageScale d hd t s_seq k / 8 ∧
      (Even k → L'' ∈ optionALines hd t (stageScale d hd t s_seq k)
        (stageScale d hd t s_seq (k + 1)) (stageParent d hd t s_seq k L'')) ∧
      (Odd k → stageParent d hd t s_seq k L'' = L'') := by
  obtain ⟨hη0, hη1, hη'0, _, _, h576, _, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  obtain ⟨_, _, hL_base⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le k
  have hη'1 : stageScale d hd t s_seq (k + 1) ≤ 1 := by
    exact (stageInv_all hd ht0 ht_le hs_pos hs_le (k + 1)).2.1
  by_cases hk : Even k
  · have hL''_ex := (mem_stageLines_succ_even_iff d hd t s_seq hk).mp hL''
    have hp : stageParent d hd t s_seq k L'' ∈ stageLines d hd t s_seq k ∧
        L'' ∈ optionALines hd t (stageScale d hd t s_seq k)
          (stageScale d hd t s_seq (k + 1)) (stageParent d hd t s_seq k L'') := by
      unfold stageParent
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk hn]
      exact rawParent_mem hd t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
        hL''_ex
    have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 (hL_base _ hp.1)
    have hrA_le : optionARadius d t (stageScale d hd t s_seq k)
        (stageScale d hd t s_seq (k + 1)) ≤ stageScale d hd t s_seq k := by
      have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        linarith
      have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
        rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
      simpa [optionARadius_eq] using mul_le_of_le_one_left hη0.le
        (Real.rpow_le_one hη'0.le hη'1 hexp)
    have hdist : dist L'' (stageParent d hd t s_seq k L'') ≤ stageScale d hd t s_seq k / 8 :=
      (hAL.2.1 L'' hp.2).trans (by linarith)
    exact ⟨hp.1, hdist, fun _ ↦ hp.2, fun hodd ↦ absurd hk (Nat.not_even_iff_odd.mpr hodd)⟩
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    have hp_eq : stageParent d hd t s_seq k L'' = L'' := by
      unfold stageParent; exact ite_eq_right_iff.mpr fun he ↦ absurd he hk
    have hL''k : L'' ∈ stageLines d hd t s_seq k :=
      (stageLines_succ_odd d hd t s_seq hodd) ▸ hL''
    refine ⟨?_, ?_, fun he ↦ absurd he hk, fun _ ↦ hp_eq⟩
    · rw [hp_eq]; exact hL''k
    · rw [hp_eq, dist_self]; linarith

/-- Every stage-`(k + 1)` line neighborhood is nested inside the stage-`k` line neighborhood. -/
theorem stageLineNhds_succ_subset {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) (k : ℕ) :
    stageLineNhds d hd t s_seq (k + 1) ⊆ stageLineNhds d hd t s_seq k := by
  intro L hL
  rw [stageLineNhds_def, mem_iUnion₂] at hL ⊢
  rcases hL with ⟨L'', hL'', hdist⟩
  obtain ⟨hp_mem, hp_dist, _, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le k hL''
  obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  refine ⟨stageParent d hd t s_seq k L'', hp_mem, Metric.mem_closedBall.mpr ?_⟩
  have h1 := Metric.mem_closedBall.mp hdist
  exact (dist_triangle L L'' (stageParent d hd t s_seq k L'')).trans (by linarith)

/-- Every stage-`(k + 1)` point neighborhood is nested inside the stage-`k` point neighborhood. -/
theorem stagePointNhds_succ_subset {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) (k : ℕ) :
    stagePointNhds d hd t s_seq (k + 1) ⊆ stagePointNhds d hd t s_seq k := by
  intro z hz
  rw [stagePointNhds_def, mem_iUnion₂] at hz ⊢
  rcases hz with ⟨y, hy, hzy⟩
  rw [mem_stageAllMarks_iff] at hy
  rcases hy with ⟨L'', hL'', hyL''⟩
  obtain ⟨hη0, hη1, hη'0, _, h64, h576, h128, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  have hη'1 : stageScale d hd t s_seq (k + 1) ≤ 1 :=
    (stageInv_all hd ht0 ht_le hs_pos hs_le (k + 1)).2.1
  have hz_dist : dist z y ≤ 5 * stageScale d hd t s_seq (k + 1) := Metric.mem_closedBall.mp hzy
  have hex_x : ∃ x ∈ stageAllMarks d hd t s_seq k,
      dist y x ≤ stageScale d hd t s_seq k / 3 := by
    by_cases hk : Even k
    · obtain ⟨hp_mem, _, hchild, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le k hL''
      have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hp_mem
      have hAM := optionAMarks_spec hd ht0 ht_le hη0 hη1 hη'0 h576 h64
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
      rw [stageMarks_succ_even d hd t s_seq hk hL''] at hyL''
      obtain ⟨x, hx, hdist_yx⟩ := (hAM.1 L'' (hchild hk)).2.2.2.2.2.1 y hyL''
      have hrA_le : optionARadius d t (stageScale d hd t s_seq k)
          (stageScale d hd t s_seq (k + 1)) ≤ stageScale d hd t s_seq k := by
        have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
          linarith
        have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
          rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
        simpa [optionARadius_eq] using mul_le_of_le_one_left hη0.le
          (Real.rpow_le_one hη'0.le hη'1 hexp)
      exact ⟨x, (mem_stageAllMarks_iff ..).mpr ⟨_, hp_mem, hx⟩, hdist_yx.trans (by linarith)⟩
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      have hL''k : L'' ∈ stageLines d hd t s_seq k :=
        (stageLines_succ_odd d hd t s_seq hodd) ▸ hL''
      have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL''k
      have hBM := optionBMarks_spec (hs_pos k) (hs_le k) hη0 hη1 hη'0 h128
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
      rw [stageMarks_succ_odd d hd t s_seq hodd hL''k] at hyL''
      obtain ⟨x, hx, _, _, hdist_yx⟩ := hBM.2.2.2.1 y hyL''
      exact ⟨x, (mem_stageAllMarks_iff ..).mpr ⟨L'', hL''k, hx⟩, by linarith⟩
  rcases hex_x with ⟨x, hx, hdist_yx⟩
  refine ⟨x, hx, Metric.mem_closedBall.mpr ?_⟩
  exact (dist_triangle z y x).trans (by linarith)

/-- `stageAllMarks k` is nonempty and lies inside `closedBall 0 (2 - 2 * η_k)`. -/
theorem stageAllMarks_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) (k : ℕ) :
    (stageAllMarks d hd t s_seq k).Nonempty ∧
      ∀ x ∈ stageAllMarks d hd t s_seq k, ‖x‖ ≤ 2 - 2 * stageScale d hd t s_seq k := by
  obtain ⟨L', hL'⟩ := (stageLines_spec hd ht0 ht_le hs_pos hs_le k).1
  obtain ⟨x₀, hx₀⟩ := (stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL').1
  refine ⟨⟨x₀, (mem_stageAllMarks_iff ..).mpr ⟨L', hL', hx₀⟩⟩, fun x hx ↦ ?_⟩
  rcases (mem_stageAllMarks_iff ..).mp hx with ⟨L₁, hL₁, hx₁⟩
  exact (stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL₁).2.2.2 x hx₁

/-- `limitLines` is nonempty and compact in `AffineGrassmannian d 1`. -/
theorem limitLines_nonempty_and_isCompact {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) :
    (limitLines d hd t s_seq).Nonempty ∧ IsCompact (limitLines d hd t s_seq) := by
  have hdec : ∀ k, stageLineNhds d hd t s_seq (k + 1) ⊆ stageLineNhds d hd t s_seq k :=
    stageLineNhds_succ_subset hd ht0 ht_le hs_pos hs_le
  have hne : ∀ k, (stageLineNhds d hd t s_seq k).Nonempty := fun k ↦ by
    obtain ⟨L', hL'⟩ := (stageLines_spec hd ht0 ht_le hs_pos hs_le k).1
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le k
    refine ⟨L', ?_⟩
    rw [stageLineNhds_def, mem_iUnion₂]
    exact ⟨L', hL', Metric.mem_closedBall_self hη0.le⟩
  have hcomp : ∀ k, IsCompact (stageLineNhds d hd t s_seq k) := fun k ↦ by
    rw [stageLineNhds_def]
    exact isCompact_biUnion_finset_closedBall _ _ _
  simpa only [limitLines] using
    nonempty_iInter_nested_isCompact (stageLineNhds d hd t s_seq) hdec hne hcomp

/-- `limitSet` is nonempty and compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem limitSet_nonempty_and_isCompact {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) :
    (limitSet d hd t s_seq).Nonempty ∧ IsCompact (limitSet d hd t s_seq) := by
  have hdec : ∀ k, stagePointNhds d hd t s_seq (k + 1) ⊆ stagePointNhds d hd t s_seq k :=
    stagePointNhds_succ_subset hd ht0 ht_le hs_pos hs_le
  have hne : ∀ k, (stagePointNhds d hd t s_seq k).Nonempty := fun k ↦ by
    obtain ⟨x₀, hx₀⟩ := (stageAllMarks_spec hd ht0 ht_le hs_pos hs_le k).1
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le k
    refine ⟨x₀, ?_⟩
    rw [stagePointNhds_def, mem_iUnion₂]
    exact ⟨x₀, hx₀, Metric.mem_closedBall_self (by linarith)⟩
  have hcomp : ∀ k, IsCompact (stagePointNhds d hd t s_seq k) := fun k ↦ by
    rw [stagePointNhds_def]
    exact isCompact_biUnion_finset_closedBall _ _ _
  simpa only [limitSet] using
    nonempty_iInter_nested_isCompact (stagePointNhds d hd t s_seq) hdec hne hcomp

end StageInvariants

end

end Papers.arxiv_2409_03678
