module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Problem Setting, Algorithm Definitions, and Standing Assumptions for `DASA`

Formalizes the distributed asynchronous stochastic approximation setting, the delay-adaptive
aggregation rule `DASA`, and the standing regularity and Markov-mixing assumptions from Sections II
and III of Dal Fabbro et al. (`arXiv:2403.17247v1`).

## Main declarations

* `Papers.«arxiv-2403.17247».dasaQuota`: active agent quorum
  $M = \lceil N / 2 \rceil = (N + 1) / 2$.
* `Papers.«arxiv-2403.17247».dasaThreshold`: staleness threshold
  $\epsilon = \max\{\alpha^{3/2}, \alpha / \sqrt{M}\}$.
* `Papers.«arxiv-2403.17247».dasaOrder`, `Papers.«arxiv-2403.17247».dasaMedianIdx`,
  `Papers.«arxiv-2403.17247».dasaActiveSet`, `Papers.«arxiv-2403.17247».dasaIndicator`:
  staleness ordering, median agent index $i_{\mathrm{med},k}$, least-stale active subset
  $\mathcal{I}_k$, and update indicator $\mathcal{X}_k$.
* `Papers.«arxiv-2403.17247».dasaDirection`, `Papers.«arxiv-2403.17247».dasaIterate`,
  `Papers.«arxiv-2403.17247».avgDelay`: `DASA` update vector $\mathbf{v}_k$, parameter trajectory
  $\boldsymbol{\theta}_k$ (extended to negative indices by $\boldsymbol{\theta}_0$), and
  time-averaged delay $\tau_{\mathrm{avg}}$.
* `Papers.«arxiv-2403.17247».IsStrongMonotoneDrift`,
  `Papers.«arxiv-2403.17247».IsLipschitzNoisyOperator`,
  `Papers.«arxiv-2403.17247».HasOperatorMixingTime`,
  `Papers.«arxiv-2403.17247».IsDasaMarkovObservations`,
  `Papers.«arxiv-2403.17247».jointFiltration`: standing strong monotonicity, Lipschitz and
  linear-growth bounds, Markov-chain independence, and operator mixing conditions.

## Source correspondence

* Problem (1), `\label{eq:SA_problem}`: `Papers.«arxiv-2403.17247».IsStrongMonotoneDrift` (root
  condition $\bar{\mathbf{g}}(\boldsymbol{\theta}^*) = 0$).
* Equations (2)–(4), `\label{eq:updateRule}`, `\label{eq:algo}`, `\label{eq:parameters}`:
  `Papers.«arxiv-2403.17247».dasaQuota`, `Papers.«arxiv-2403.17247».dasaThreshold`,
  `Papers.«arxiv-2403.17247».dasaMedianIdx`, `Papers.«arxiv-2403.17247».dasaActiveSet`,
  `Papers.«arxiv-2403.17247».dasaDirection`, `Papers.«arxiv-2403.17247».dasaIterate`.
* Remark 1 and Remark 2: `Papers.«arxiv-2403.17247».card_dasaActiveSet`,
  `Papers.«arxiv-2403.17247».staleness_le_threshold_of_mem_activeSet`.
* Assumptions 1–3 (`\label{ass:strongconvex}`, `\label{ass:Lipschitz}`, `\label{assump:mixing}`)
  and Definition 1 (`\label{def:mix}`): `Papers.«arxiv-2403.17247».IsStrongMonotoneDrift`,
  `Papers.«arxiv-2403.17247».IsLipschitzNoisyOperator`,
  `Papers.«arxiv-2403.17247».HasOperatorMixingTime`,
  `Papers.«arxiv-2403.17247».IsDasaMarkovObservations`.
* Equation (9): `Papers.«arxiv-2403.17247».dasaIndicator`, `Papers.«arxiv-2403.17247».avgDelay`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2403_17247

/-! ### Active Quorum, Staleness Ordering, and Threshold -/

/-- Active agent quorum $M = \lceil N / 2 \rceil = (N + 1) / 2$ used by `DASA` at each iteration. -/
def dasaQuota (N : ℕ) : ℕ := (N + 1) / 2

lemma dasaQuota_def (N : ℕ) : dasaQuota N = (N + 1) / 2 := by unfold dasaQuota; rfl

lemma dasaQuota_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ dasaQuota N := by
  unfold dasaQuota; omega

lemma dasaQuota_le {N : ℕ} (hN : 1 ≤ N) : dasaQuota N ≤ N := by
  unfold dasaQuota; omega

lemma two_mul_dasaQuota_ge (N : ℕ) : N ≤ 2 * dasaQuota N := by
  unfold dasaQuota; omega

lemma two_mul_ge_dasaQuota {N : ℕ} (hN : 1 ≤ N) : dasaQuota N ≤ 2 * N := by
  unfold dasaQuota; omega

/-- Staleness threshold $\epsilon = \max\{\alpha^{3/2}, \alpha / \sqrt{M}\}$ from
`\label{eq:parameters}`. -/
noncomputable def dasaThreshold (α : ℝ) (N : ℕ) : ℝ :=
  max (α ^ ((3 : ℝ) / 2)) (α / Real.sqrt (dasaQuota N))

lemma dasaThreshold_def (α : ℝ) (N : ℕ) :
    dasaThreshold α N = max (α ^ ((3 : ℝ) / 2)) (α / Real.sqrt (dasaQuota N)) := by
  unfold dasaThreshold; rfl

lemma dasaThreshold_nonneg {α : ℝ} (hα : 0 ≤ α) (N : ℕ) : 0 ≤ dasaThreshold α N := by
  unfold dasaThreshold
  exact le_max_of_le_right (div_nonneg hα (Real.sqrt_nonneg _))

lemma dasaThreshold_sq_le {α : ℝ} (hα₀ : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N) :
    dasaThreshold α N ^ 2 ≤ α ^ 3 + 2 * α ^ 2 / (N : ℝ) := by
  unfold dasaThreshold
  have hM_pos : (0 : ℝ) < dasaQuota N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    have := dasaQuota_pos hN; omega))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hM_ge : (N : ℝ) / 2 ≤ dasaQuota N := by
    have : (N : ℝ) ≤ 2 * (dasaQuota N : ℝ) := by exact_mod_cast two_mul_dasaQuota_ge N
    linarith
  have h1 : (α ^ ((3 : ℝ) / 2)) ^ 2 ≤ α ^ 3 := by
    rw [← Real.rpow_natCast (α ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hα₀]
    norm_num
  have h2 : (α / Real.sqrt (dasaQuota N)) ^ 2 ≤ 2 * α ^ 2 / (N : ℝ) := by
    rw [div_pow, Real.sq_sqrt hM_pos.le, div_le_div_iff₀ hM_pos hN_pos]
    nlinarith [sq_nonneg α]
  have hmax : max (α ^ ((3 : ℝ) / 2)) (α / Real.sqrt (dasaQuota N)) ^ 2 ≤
      max ((α ^ ((3 : ℝ) / 2)) ^ 2) ((α / Real.sqrt (dasaQuota N)) ^ 2) := by
    rcases le_total (α ^ ((3 : ℝ) / 2)) (α / Real.sqrt (dasaQuota N)) with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
  have hα3_nonneg : 0 ≤ α ^ 3 := pow_nonneg hα₀ 3
  have h2_nonneg : 0 ≤ 2 * α ^ 2 / (N : ℝ) := by positivity
  exact le_trans hmax (max_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- Deterministic bijection ordering `Fin N` by non-decreasing values of `d : Fin N → ℝ`,
breaking ties by increasing index in `Fin N`. -/
noncomputable def dasaOrder {N : ℕ} (d : Fin N → ℝ) : Fin N ≃ Fin N :=
  Tuple.sort (fun i : Fin N ↦ toLex (d i, i))

lemma dasaOrder_monotone {N : ℕ} (d : Fin N → ℝ) :
    Monotone (fun r : Fin N ↦ d (dasaOrder d r)) := by
  intro r s hrs
  have h := Tuple.monotone_sort (fun i : Fin N ↦ toLex (d i, i)) hrs
  rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma dasaOrder_lex_monotone {N : ℕ} (d : Fin N → ℝ) :
    Monotone (fun r : Fin N ↦ toLex (d (dasaOrder d r), dasaOrder d r)) := by
  intro r s hrs
  exact Tuple.monotone_sort (fun i : Fin N ↦ toLex (d i, i)) hrs

/-- Median staleness agent index $i_{\mathrm{med}, k}$ attaining the $M$-th smallest staleness
($M = \lceil N / 2 \rceil$). -/
noncomputable def dasaMedianIdx {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ) : Fin N :=
  dasaOrder d ⟨dasaQuota N - 1, by have := dasaQuota_pos hN; have := dasaQuota_le hN; omega⟩

lemma dasaMedianIdx_def {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ) :
    dasaMedianIdx hN d =
      dasaOrder d
        ⟨dasaQuota N - 1, by have := dasaQuota_pos hN; have := dasaQuota_le hN; omega⟩ := by
  unfold dasaMedianIdx; rfl

/-- Set $\mathcal{I}_k$ of the $M = \lceil N / 2 \rceil$ agents with smallest staleness norms. -/
noncomputable def dasaActiveSet (N : ℕ) (d : Fin N → ℝ) : Finset (Fin N) :=
  (Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N)).image (dasaOrder d)

lemma dasaActiveSet_def (N : ℕ) (d : Fin N → ℝ) :
    dasaActiveSet N d =
      (Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N)).image (dasaOrder d) := by
  unfold dasaActiveSet; rfl

lemma card_dasaActiveSet {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ) :
    (dasaActiveSet N d).card = dasaQuota N := by
  unfold dasaActiveSet
  rw [Finset.card_image_of_injective _ (dasaOrder d).injective]
  have hq : dasaQuota N ≤ N := dasaQuota_le hN
  have hmap : Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N) =
      (Finset.range (dasaQuota N)).attach.image
        (fun x ↦ (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hq⟩ : Fin N)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hr ↦ ⟨r.1, hr, rfl⟩, fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hm⟩
  rw [hmap, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    ext
    simpa using congrArg Fin.val hab

lemma dasaMedianIdx_mem_dasaActiveSet {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ) :
    dasaMedianIdx hN d ∈ dasaActiveSet N d := by
  unfold dasaMedianIdx dasaActiveSet
  refine Finset.mem_image.mpr ⟨⟨dasaQuota N - 1, by
    have := dasaQuota_pos hN; have := dasaQuota_le hN; omega⟩, ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := dasaQuota_pos hN
  omega

/-- Remark 2 (`\label{eq:parameters}`): every agent $i \in \mathcal{I}_k$ has staleness at most
that of the median agent $i_{\mathrm{med},k}$. -/
lemma le_median_of_mem_dasaActiveSet {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ) {i : Fin N}
    (hi : i ∈ dasaActiveSet N d) : d i ≤ d (dasaMedianIdx hN d) := by
  unfold dasaActiveSet at hi
  rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  unfold dasaMedianIdx
  refine dasaOrder_monotone d ?_
  simp only [Fin.le_def]
  omega

/-- When the median staleness exceeds $\epsilon$, at least $N - M + 1$ agents (strictly more than
$N / 2$) have staleness strictly exceeding $\epsilon$. -/
lemma card_gt_threshold_of_lt_median {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ) {ε : ℝ}
    (hmed : ε < d (dasaMedianIdx hN d)) :
    N - dasaQuota N + 1 ≤ (Finset.univ.filter (fun i : Fin N ↦ ε < d i)).card := by
  let S := Finset.univ.filter (fun r : Fin N ↦ dasaQuota N - 1 ≤ r.1)
  have hsub : S.image (dasaOrder d) ⊆ Finset.univ.filter (fun i : Fin N ↦ ε < d i) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hle : (⟨dasaQuota N - 1, by
        have := dasaQuota_pos hN; have := dasaQuota_le hN; omega⟩ : Fin N) ≤ r := by
      simp only [Fin.le_def]; exact hr
    exact lt_of_lt_of_le hmed (dasaOrder_monotone d hle)
  have hcard_S : S.card = N - dasaQuota N + 1 := by
    have hcomp : S = Finset.univ \ Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N - 1) := by
      ext r
      simp [S, not_lt]
    rw [hcomp, Finset.card_sdiff]
    have hsub' : Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N - 1) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    rw [Finset.inter_eq_left.mpr hsub', Finset.card_fin]
    have hq_le : dasaQuota N - 1 ≤ N := by have := dasaQuota_le hN; omega
    have hlt_card :
        (Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N - 1)).card = dasaQuota N - 1 := by
      have hmap : Finset.univ.filter (fun r : Fin N ↦ r.1 < dasaQuota N - 1) =
          (Finset.range (dasaQuota N - 1)).attach.image
            (fun x ↦ (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hq_le⟩ : Fin N)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun hr ↦ ⟨r.1, hr, rfl⟩, fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hm⟩
      rw [hmap, Finset.card_image_of_injective]
      · simp
      · intro a b hab; ext; simpa using congrArg Fin.val hab
    rw [hlt_card]
    have := dasaQuota_pos hN; have := dasaQuota_le hN; omega
  calc
    N - dasaQuota N + 1 = (S.image (dasaOrder d)).card := by
      rw [Finset.card_image_of_injective _ (dasaOrder d).injective, hcard_S]
    _ ≤ (Finset.univ.filter (fun i : Fin N ↦ ε < d i)).card := Finset.card_le_card hsub

/-! ### `DASA` Update Rule, Indicator, and Average Delay -/

/-- Update indicator $\mathcal{X}_k \in \{0, 1\}$ from equation (9), equal to $1$ iff the median
staleness does not exceed $\epsilon$. -/
noncomputable def dasaIndicator {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (d : Fin N → ℝ) : ℝ :=
  if d (dasaMedianIdx hN d) ≤ ε then 1 else 0

lemma dasaIndicator_def {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (d : Fin N → ℝ) :
    dasaIndicator hN ε d = if d (dasaMedianIdx hN d) ≤ ε then 1 else 0 := by
  unfold dasaIndicator; rfl

lemma dasaIndicator_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (d : Fin N → ℝ) :
    dasaIndicator hN ε d = 1 ↔ d (dasaMedianIdx hN d) ≤ ε := by
  unfold dasaIndicator
  by_cases h : d (dasaMedianIdx hN d) ≤ ε <;> simp [h]

lemma dasaIndicator_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (d : Fin N → ℝ) :
    dasaIndicator hN ε d = 0 ↔ ε < d (dasaMedianIdx hN d) := by
  unfold dasaIndicator
  by_cases h : d (dasaMedianIdx hN d) ≤ ε
  · simp [h]
  · have hlt : ε < d (dasaMedianIdx hN d) := lt_of_not_ge h
    simp [h, hlt]

/-- Equivalence between `dasaIndicator hN ε d = 1` and at least `dasaQuota N` agents having
staleness at most `ε`. -/
lemma dasaIndicator_eq_one_iff_card_le {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (d : Fin N → ℝ) :
    dasaIndicator hN ε d = 1 ↔
      dasaQuota N ≤ (Finset.univ.filter (fun j : Fin N ↦ d j ≤ ε)).card := by
  rw [dasaIndicator_eq_one_iff]
  constructor
  · intro hmed
    rw [← card_dasaActiveSet hN d]
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans (le_median_of_mem_dasaActiveSet hN d hj) hmed
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hgt := card_gt_threshold_of_lt_median hN d hlt
    have hunion : Finset.univ.filter (fun j : Fin N ↦ d j ≤ ε) ∪
        Finset.univ.filter (fun j : Fin N ↦ ε < d j) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (d j) ε
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ d j ≤ ε))
        (Finset.univ.filter (fun j : Fin N ↦ ε < d j)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      linarith
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    omega

/-- Characterizes membership `i ∈ dasaActiveSet N d` by counting agents strictly preceding `i`
in lexicographic `(d j, j)` order. -/
lemma mem_dasaActiveSet_iff_card_lt {N : ℕ} (d : Fin N → ℝ) (i : Fin N) :
    i ∈ dasaActiveSet N d ↔
      (Finset.univ.filter (fun j : Fin N ↦ d j < d i ∨ (d j = d i ∧ j < i))).card <
        dasaQuota N := by
  unfold dasaActiveSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstrict : ∀ a b : Fin N,
      (toLex (d a, a) < toLex (d b, b)) ↔ (d a < d b ∨ (d a = d b ∧ a < b)) := by
    intro a b
    rw [Prod.Lex.toLex_lt_toLex]
  have hbij : (Finset.univ.filter (fun j : Fin N ↦ d j < d i ∨ (d j = d i ∧ j < i))).card =
      ((dasaOrder d).symm i).1 := by
    have hset : Finset.univ.filter (fun j : Fin N ↦ d j < d i ∨ (d j = d i ∧ j < i)) =
        (Finset.univ.filter (fun r : Fin N ↦ r < (dasaOrder d).symm i)).image (dasaOrder d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        refine ⟨(dasaOrder d).symm j, ?_, (dasaOrder d).apply_symm_apply j⟩
        by_contra hge
        push Not at hge
        have hmono := Tuple.monotone_sort (fun x : Fin N ↦ toLex (d x, x)) hge
        have heq1 : toLex (d (dasaOrder d ((dasaOrder d).symm i)),
            dasaOrder d ((dasaOrder d).symm i)) = toLex (d i, i) := by
          simp only [(dasaOrder d).apply_symm_apply]
        have heq2 : toLex (d (dasaOrder d ((dasaOrder d).symm j)),
            dasaOrder d ((dasaOrder d).symm j)) = toLex (d j, j) := by
          simp only [(dasaOrder d).apply_symm_apply]
        change toLex (d (dasaOrder d ((dasaOrder d).symm i)),
            dasaOrder d ((dasaOrder d).symm i)) ≤
          toLex (d (dasaOrder d ((dasaOrder d).symm j)),
            dasaOrder d ((dasaOrder d).symm j)) at hmono
        rw [heq1, heq2] at hmono
        exact not_lt_of_ge hmono ((hstrict j i).mpr hj)
      · rintro ⟨r, hr, rfl⟩
        rw [← hstrict]
        have hlt_ord : toLex (d (dasaOrder d r), dasaOrder d r) <
            toLex (d (dasaOrder d ((dasaOrder d).symm i)), dasaOrder d ((dasaOrder d).symm i)) := by
          by_contra hge
          push Not at hge
          have hanti : r ≥ (dasaOrder d).symm i := by
            by_contra hrlt
            push Not at hrlt
            have hmono := Tuple.monotone_sort (fun x : Fin N ↦ toLex (d x, x)) (le_of_lt hrlt)
            dsimp [dasaOrder] at hmono
            have heq_lex : toLex (d (dasaOrder d r), dasaOrder d r) =
                toLex (d (dasaOrder d ((dasaOrder d).symm i)),
                  dasaOrder d ((dasaOrder d).symm i)) := le_antisymm hmono hge
            have hinj : dasaOrder d r = dasaOrder d ((dasaOrder d).symm i) :=
              (Prod.mk.inj (by simpa using heq_lex)).2
            exact ne_of_lt hrlt ((dasaOrder d).injective hinj)
          exact not_lt_of_ge hanti hr
        simpa [(dasaOrder d).apply_symm_apply i] using hlt_ord
    rw [hset, Finset.card_image_of_injective _ (dasaOrder d).injective]
    have hrange : Finset.univ.filter (fun r : Fin N ↦ r < (dasaOrder d).symm i) =
        (Finset.range ((dasaOrder d).symm i).1).attach.image
          (fun x ↦ (⟨x.1,
            lt_trans (Finset.mem_range.mp x.2) ((dasaOrder d).symm i).2⟩ : Fin N)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.lt_def]
      exact ⟨fun hr ↦ ⟨r.1, hr, rfl⟩, fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hm⟩
    rw [hrange, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      exact Fin.ext_iff.mp hab
  rw [hbij]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa [(dasaOrder d).symm_apply_apply r] using hr
  · intro hlt
    exact ⟨(dasaOrder d).symm i, hlt, (dasaOrder d).apply_symm_apply i⟩

/-- Staleness vector $i \mapsto \|\boldsymbol{\theta}_{k - \tau_{i,k}} - \boldsymbol{\theta}_k\|$
at iteration $k$. -/
def stalenessVec {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) (i : Fin N) : ℝ :=
  ‖θ ((k : ℤ) - (τ i k : ℤ)) - θ k‖

@[simp]
lemma stalenessVec_apply {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) (i : Fin N) :
    stalenessVec θ τ k i = ‖θ ((k : ℤ) - (τ i k : ℤ)) - θ k‖ := by
  unfold stalenessVec; rfl

/-- Aggregated `DASA` update direction $\mathbf{v}_k$ from `\label{eq:algo}`: averages the
delayed stochastic operators over $\mathcal{I}_k$ when the median staleness is at most
$\epsilon$, and returns $0$ otherwise. -/
noncomputable def dasaDirection {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (k : ℕ) : E :=
  let d := stalenessVec θ τ k
  if d (dasaMedianIdx hN d) ≤ dasaThreshold α N then
    ((dasaQuota N : ℝ)⁻¹) •
      ∑ i ∈ dasaActiveSet N d, g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))
  else
    0

lemma dasaDirection_def {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (k : ℕ) :
    dasaDirection hN g α θ o τ k =
      let d := stalenessVec θ τ k
      if d (dasaMedianIdx hN d) ≤ dasaThreshold α N then
        ((dasaQuota N : ℝ)⁻¹) •
          ∑ i ∈ dasaActiveSet N d, g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))
      else
        0 := by
  unfold dasaDirection; rfl

lemma dasaDirection_of_indicator_eq_one {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (k : ℕ)
    (hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1) :
    dasaDirection hN g α θ o τ k =
      ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
          g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) := by
  rw [dasaIndicator_eq_one_iff] at hact
  unfold dasaDirection
  dsimp only
  split_ifs
  rfl

lemma dasaDirection_of_indicator_eq_zero {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (k : ℕ)
    (hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 0) :
    dasaDirection hN g α θ o τ k = 0 := by
  rw [dasaIndicator_eq_zero_iff] at hact
  unfold dasaDirection
  dsimp only
  split_ifs with h
  · exact False.elim (not_lt_of_ge h hact)
  · rfl

/-- Remark 2: when $\mathcal{X}_k = 1$, every active agent $i \in \mathcal{I}_k$ satisfies
$\|\boldsymbol{\theta}_{t_{i,k}} - \boldsymbol{\theta}_k\| \le \epsilon$. -/
lemma staleness_le_threshold_of_mem_activeSet {E : Type*} [SeminormedAddCommGroup E]
    {N : ℕ} (hN : 1 ≤ N) (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (α : ℝ) (k : ℕ)
    (hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1)
    {i : Fin N} (hi : i ∈ dasaActiveSet N (stalenessVec θ τ k)) :
    stalenessVec θ τ k i ≤ dasaThreshold α N := by
  rw [dasaIndicator_eq_one_iff] at hact
  exact le_trans (le_median_of_mem_dasaActiveSet hN (stalenessVec θ τ k) hi) hact

/-- Prefix trajectory up to step `k : ℕ` (with `θ_j = θ₀` for `j ≤ 0`), defined by structural
recursion on `k` to compute `dasaIterate`. -/
noncomputable def dasaPrefix {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) : ℕ → ℤ → E
  | 0, _ => θ₀
  | k + 1, j =>
    if j ≤ k then
      dasaPrefix hN g α o τ θ₀ k j
    else
      let θk := dasaPrefix hN g α o τ θ₀ k
      θk k + α • dasaDirection hN g α θk o τ k

lemma dasaPrefix_of_nonpos {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (k : ℕ) {j : ℤ} (hj : j ≤ 0) :
    dasaPrefix hN g α o τ θ₀ k j = θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle : j ≤ k := le_trans hj (Nat.cast_nonneg k)
    simp [dasaPrefix, hle, ih]

lemma dasaPrefix_mono {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {k m : ℕ} (hkm : k ≤ m)
    {j : ℤ} (hj : j ≤ k) :
    dasaPrefix hN g α o τ θ₀ m j = dasaPrefix hN g α o τ θ₀ k j := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm' : k ≤ m
    · have hjm : j ≤ m := le_trans hj (by exact_mod_cast hkm')
      simp [dasaPrefix, hjm, ih hkm']
    · have hkm_eq : k = m + 1 := by omega
      subst hkm_eq; rfl

/-- Integer-indexed `DASA` parameter trajectory $\boldsymbol{\theta}_j$ ($j \in \mathbb{Z}$) with
$\boldsymbol{\theta}_j = \boldsymbol{\theta}_0$ for $j \le 0$ (`\label{eq:updateRule}`). -/
noncomputable def dasaIterate {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (j : ℤ) : E :=
  dasaPrefix hN g α o τ θ₀ j.toNat j

lemma dasaIterate_of_nonpos {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {j : ℤ} (hj : j ≤ 0) :
    dasaIterate hN g α o τ θ₀ j = θ₀ :=
  dasaPrefix_of_nonpos hN g α o τ θ₀ j.toNat hj

lemma dasaIterate_zero {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) :
    dasaIterate hN g α o τ θ₀ 0 = θ₀ :=
  dasaIterate_of_nonpos hN g α o τ θ₀ le_rfl

lemma dasaIterate_eq_dasaPrefix {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {k : ℕ} {j : ℤ} (hj : j ≤ k) :
    dasaIterate hN g α o τ θ₀ j = dasaPrefix hN g α o τ θ₀ k j := by
  unfold dasaIterate
  have htoNat : j.toNat ≤ k := by omega
  exact (dasaPrefix_mono hN g α o τ θ₀ (k := j.toNat) (m := k) htoNat (Int.self_le_toNat j)).symm

lemma dasaIterate_succ {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (k : ℕ) :
    dasaIterate hN g α o τ θ₀ (k + 1 : ℕ) =
      dasaIterate hN g α o τ θ₀ k +
        α • dasaDirection hN g α (dasaIterate hN g α o τ θ₀) o τ k := by
  have h1 : dasaIterate hN g α o τ θ₀ (k + 1 : ℕ) =
      dasaPrefix hN g α o τ θ₀ (k + 1) (k + 1 : ℕ) :=
    dasaIterate_eq_dasaPrefix hN g α o τ θ₀ le_rfl
  rw [h1]
  have hnotle : ¬ (((k + 1 : ℕ) : ℤ) ≤ (k : ℤ)) := by omega
  simp only [dasaPrefix, hnotle, ↓reduceIte]
  have hdir : dasaDirection hN g α (dasaPrefix hN g α o τ θ₀ k) o τ k =
      dasaDirection hN g α (dasaIterate hN g α o τ θ₀) o τ k := by
    unfold dasaDirection stalenessVec
    have hpast (i : Fin N) :
        dasaPrefix hN g α o τ θ₀ k ((k : ℤ) - (τ i k : ℤ)) =
          dasaIterate hN g α o τ θ₀ ((k : ℤ) - (τ i k : ℤ)) :=
      (dasaIterate_eq_dasaPrefix hN g α o τ θ₀ (by omega)).symm
    have hcurr : dasaPrefix hN g α o τ θ₀ k k = dasaIterate hN g α o τ θ₀ k :=
      (dasaIterate_eq_dasaPrefix hN g α o τ θ₀ le_rfl).symm
    simp_rw [hpast, hcurr]
  rw [← dasaIterate_eq_dasaPrefix hN g α o τ θ₀ le_rfl, hdir]

/-- Time-averaged uplink delay $\tau_{\mathrm{avg}} = \frac{1}{NT} \sum_{t=1}^T \sum_{i=1}^N
\tau_{i,t}$ from equation (9). -/
noncomputable def avgDelay {N : ℕ} (τ : Fin N → ℕ → ℕ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, (τ i t : ℝ)) / ((N : ℝ) * (T : ℝ))

lemma avgDelay_def {N : ℕ} (τ : Fin N → ℕ → ℕ) (T : ℕ) :
    avgDelay τ T = (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, (τ i t : ℝ)) / ((N : ℝ) * (T : ℝ)) := by
  unfold avgDelay; rfl

lemma avgDelay_nonneg {N : ℕ} (τ : Fin N → ℕ → ℕ) (T : ℕ) : 0 ≤ avgDelay τ T := by
  unfold avgDelay
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! ### Standing Assumptions and Mixing Definition -/

/-- Problem (1) (`\label{eq:SA_problem}`) and Assumption 1 (`\label{ass:strongconvex}`):
$\boldsymbol{\theta}^*$ is a root of $\bar{\mathbf{g}}$ and $\bar{\mathbf{g}}$ is $\mu$-strongly
monotone ($\mu > 0$) with respect to $\boldsymbol{\theta}^*$. -/
def IsStrongMonotoneDrift {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    (gbar : E → E) (θStar : E) (μ : ℝ) : Prop :=
  gbar θStar = 0 ∧ 0 < μ ∧
    ∀ θ : E, ⟪θ - θStar, gbar θ - gbar θStar⟫_ℝ ≤ -μ * ‖θ - θStar‖ ^ 2

lemma IsStrongMonotoneDrift.mk' {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    {gbar : E → E} {θStar : E} {μ : ℝ}
    (hroot : gbar θStar = 0) (hμ : 0 < μ)
    (hmono : ∀ θ : E, ⟪θ - θStar, gbar θ - gbar θStar⟫_ℝ ≤ -μ * ‖θ - θStar‖ ^ 2) :
    IsStrongMonotoneDrift gbar θStar μ :=
  ⟨hroot, hμ, hmono⟩

lemma IsStrongMonotoneDrift.root {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    {gbar : E → E} {θStar : E} {μ : ℝ} (h : IsStrongMonotoneDrift gbar θStar μ) :
    gbar θStar = 0 := h.1

lemma IsStrongMonotoneDrift.mu_pos {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    {gbar : E → E} {θStar : E} {μ : ℝ} (h : IsStrongMonotoneDrift gbar θStar μ) :
    0 < μ := h.2.1

lemma IsStrongMonotoneDrift.mono {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    {gbar : E → E} {θStar : E} {μ : ℝ} (h : IsStrongMonotoneDrift gbar θStar μ) (θ : E) :
    ⟪θ - θStar, gbar θ - gbar θStar⟫_ℝ ≤ -μ * ‖θ - θStar‖ ^ 2 := h.2.2 θ

/-- Assumption 2 (`\label{ass:Lipschitz}`): uniform $L$-Lipschitz continuity in
$\boldsymbol{\theta}$ and linear growth
$\|\mathbf{g}(\boldsymbol{\theta}, o)\| \le L(\|\boldsymbol{\theta}\| + \sigma)$
with $L > 0$ and $\sigma \ge 1$. -/
def IsLipschitzNoisyOperator {E 𝒪 : Type*} [SeminormedAddCommGroup E]
    (g : E → 𝒪 → E) (L σ : ℝ) : Prop :=
  0 < L ∧ 1 ≤ σ ∧
    (∀ θ₁ θ₂ : E, ∀ o : 𝒪, ‖g θ₁ o - g θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖) ∧
    (∀ θ : E, ∀ o : 𝒪, ‖g θ o‖ ≤ L * (‖θ‖ + σ))

lemma IsLipschitzNoisyOperator.mk' {E 𝒪 : Type*} [SeminormedAddCommGroup E]
    {g : E → 𝒪 → E} {L σ : ℝ}
    (hL : 0 < L) (hσ : 1 ≤ σ)
    (hlip : ∀ θ₁ θ₂ : E, ∀ o : 𝒪, ‖g θ₁ o - g θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖)
    (hnorm : ∀ θ : E, ∀ o : 𝒪, ‖g θ o‖ ≤ L * (‖θ‖ + σ)) :
    IsLipschitzNoisyOperator g L σ :=
  ⟨hL, hσ, hlip, hnorm⟩

lemma IsLipschitzNoisyOperator.L_pos {E 𝒪 : Type*} [SeminormedAddCommGroup E]
    {g : E → 𝒪 → E} {L σ : ℝ} (h : IsLipschitzNoisyOperator g L σ) : 0 < L := h.1

lemma IsLipschitzNoisyOperator.sigma_ge_one {E 𝒪 : Type*} [SeminormedAddCommGroup E]
    {g : E → 𝒪 → E} {L σ : ℝ} (h : IsLipschitzNoisyOperator g L σ) : 1 ≤ σ := h.2.1

lemma IsLipschitzNoisyOperator.lip {E 𝒪 : Type*} [SeminormedAddCommGroup E]
    {g : E → 𝒪 → E} {L σ : ℝ} (h : IsLipschitzNoisyOperator g L σ)
    (θ₁ θ₂ : E) (o : 𝒪) : ‖g θ₁ o - g θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖ := h.2.2.1 θ₁ θ₂ o

lemma IsLipschitzNoisyOperator.norm_le {E 𝒪 : Type*} [SeminormedAddCommGroup E]
    {g : E → 𝒪 → E} {L σ : ℝ} (h : IsLipschitzNoisyOperator g L σ)
    (θ : E) (o : 𝒪) : ‖g θ o‖ ≤ L * (‖θ‖ + σ) := h.2.2.2 θ o

lemma IsLipschitzNoisyOperator.drift_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {L : ℝ} {gbar : E → E} {θStar : E} (hroot : gbar θStar = 0)
    (hlip : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖) (θ : E) :
    ‖gbar θ‖ ≤ L * ‖θ - θStar‖ := by
  simpa [hroot] using hlip θ θStar

/-- Definition 1 (`\label{def:mix}`): geometric-mixing time $\tau_{\mathrm{mix}}$ of the agents'
Markov observation chains with respect to the operator $\mathbf{g}$ and stationary expectation
$\bar{\mathbf{g}}$. For every agent $i$, times $t - \bar{t} \ge \tau_{\mathrm{mix}}$, and
$\sigma$-algebra $\mathcal{F}_{i, \bar{t}}$ generated by $o_{i, \bar{t}}$, the conditional
expectation of $\mathbf{g}(\boldsymbol{\theta}, o_{i,t})$ is within
$\alpha^2(\|\boldsymbol{\theta}\| + \sigma)$ of $\bar{\mathbf{g}}(\boldsymbol{\theta})$. -/
def HasOperatorMixingTime {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (g : E → 𝒪 → E) (gbar : E → E)
    {N : ℕ} (o : Fin N → ℤ → Ω → 𝒪) (mObs : Fin N → ℤ → MeasurableSpace Ω)
    (α σ : ℝ) (τMix : ℕ) : Prop :=
  (∀ i t, mObs i t ≤ mΩ) ∧
  (∀ θ i t, Integrable (fun ω ↦ g θ (o i t ω)) P) ∧
  (∀ (θ : E) (i : Fin N) (t tBar : ℤ), 0 ≤ tBar → (τMix : ℤ) ≤ t - tBar →
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | mObs i tBar] ω - gbar θ‖ ≤
      α ^ 2 * (‖θ‖ + σ)) ∧
  (∀ (θ : E) (i : Fin N) (t : ℤ), t < (τMix : ℤ) →
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | mObs i 0] ω - gbar θ‖ ≤
      α ^ 2 * (‖θ‖ + σ))

lemma HasOperatorMixingTime.mk' {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪} {mObs : Fin N → ℤ → MeasurableSpace Ω}
    {α σ : ℝ} {τMix : ℕ}
    (hmeas : ∀ i t, mObs i t ≤ mΩ)
    (hint : ∀ θ i t, Integrable (fun ω ↦ g θ (o i t ω)) P)
    (hmix : ∀ (θ : E) (i : Fin N) (t tBar : ℤ), 0 ≤ tBar → (τMix : ℤ) ≤ t - tBar →
      ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | mObs i tBar] ω - gbar θ‖ ≤
        α ^ 2 * (‖θ‖ + σ))
    (hmix_init : ∀ (θ : E) (i : Fin N) (t : ℤ), t < (τMix : ℤ) →
      ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | mObs i 0] ω - gbar θ‖ ≤
        α ^ 2 * (‖θ‖ + σ)) :
    HasOperatorMixingTime P g gbar o mObs α σ τMix :=
  ⟨hmeas, hint, hmix, hmix_init⟩

lemma HasOperatorMixingTime.meas_le {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪} {mObs : Fin N → ℤ → MeasurableSpace Ω}
    {α σ : ℝ} {τMix : ℕ} (h : HasOperatorMixingTime P g gbar o mObs α σ τMix)
    (i : Fin N) (t : ℤ) : mObs i t ≤ mΩ := h.1 i t

lemma HasOperatorMixingTime.integrable {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪} {mObs : Fin N → ℤ → MeasurableSpace Ω}
    {α σ : ℝ} {τMix : ℕ} (h : HasOperatorMixingTime P g gbar o mObs α σ τMix)
    (θ : E) (i : Fin N) (t : ℤ) : Integrable (fun ω ↦ g θ (o i t ω)) P := h.2.1 θ i t

lemma HasOperatorMixingTime.mixing {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪} {mObs : Fin N → ℤ → MeasurableSpace Ω}
    {α σ : ℝ} {τMix : ℕ} (h : HasOperatorMixingTime P g gbar o mObs α σ τMix)
    (θ : E) (i : Fin N) (t tBar : ℤ) (htBar : 0 ≤ tBar) (ht : (τMix : ℤ) ≤ t - tBar) :
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | mObs i tBar] ω - gbar θ‖ ≤
      α ^ 2 * (‖θ‖ + σ) := h.2.2.1 θ i t tBar htBar ht

lemma HasOperatorMixingTime.mixing_init {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪} {mObs : Fin N → ℤ → MeasurableSpace Ω}
    {α σ : ℝ} {τMix : ℕ} (h : HasOperatorMixingTime P g gbar o mObs α σ τMix)
    (θ : E) (i : Fin N) (t : ℤ) (ht : t < (τMix : ℤ)) :
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | mObs i 0] ω - gbar θ‖ ≤
      α ^ 2 * (‖θ‖ + σ) := h.2.2.2 θ i t ht

/-- Joint history filtration $\mathcal{G}_n = \bigvee_{i=1}^N \mathcal{F}_{i,n}$ generated by all
agents' filtrations up to discrete time $n \in \mathbb{N}$. -/
@[expose] def jointFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Fin N → Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq n := ⨆ i : Fin N, ℱ i n
  mono' _ _ hmn := iSup_mono fun i ↦ (ℱ i).mono hmn
  le' n := iSup_le fun i ↦ (ℱ i).le n

/-- Assumption 3 (`\label{assump:mixing}`) and Definition 1 (`\label{def:mix}`):
each agent $i \in \mathrm{Fin}\,N$ observes a homogeneous Markov chain $\{o_{i,n}\}_{n \ge 0}$
with transition kernel $\kappa_i$ relative to filtration $\mathcal{F}_i$, extended to
$t \le 0$ by $o_{i,t} = o_{i,0}$ (`mainv2.tex:408`), the agents' filtrations are mutually
independent across $i \in \mathrm{Fin}\,N$, and the operator mixing time is at most
$\tau_{\mathrm{mix}}$. -/
def IsDasaMarkovObservations {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (g : E → 𝒪 → E) (gbar : E → E)
    {N : ℕ} (o : Fin N → ℤ → Ω → 𝒪)
    (ℱ : Fin N → Filtration ℕ mΩ) (κ : Fin N → Kernel 𝒪 𝒪)
    [∀ i, IsMarkovKernel (κ i)]
    (α σ : ℝ) (τMix : ℕ) : Prop :=
  (∀ i, TauCeti.Probability.IsMarkovChain (ℱ i) (fun n ω ↦ o i (n : ℤ) ω) (κ i) P) ∧
  (∀ i (t : ℤ) ω, o i t ω = o i (t.toNat : ℤ) ω) ∧
  ProbabilityTheory.iIndep (fun i : Fin N ↦ ⨆ n : ℕ, ℱ i n) P ∧
  HasOperatorMixingTime P g gbar o (fun i t ↦ ℱ i t.toNat) α σ τMix

lemma IsDasaMarkovObservations.mk' {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪}
    {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)] {α σ : ℝ} {τMix : ℕ}
    (hmarkov : ∀ i, TauCeti.Probability.IsMarkovChain (ℱ i) (fun n ω ↦ o i (n : ℤ) ω) (κ i) P)
    (hfreeze : ∀ i (t : ℤ) ω, o i t ω = o i (t.toNat : ℤ) ω)
    (hindep : ProbabilityTheory.iIndep (fun i : Fin N ↦ ⨆ n : ℕ, ℱ i n) P)
    (hmix : HasOperatorMixingTime P g gbar o (fun i t ↦ ℱ i t.toNat) α σ τMix) :
    IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix :=
  ⟨hmarkov, hfreeze, hindep, hmix⟩

lemma IsDasaMarkovObservations.markov {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪}
    {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)] {α σ : ℝ} {τMix : ℕ}
    (h : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix) (i : Fin N) :
    TauCeti.Probability.IsMarkovChain (ℱ i) (fun n ω ↦ o i (n : ℤ) ω) (κ i) P := h.1 i

lemma IsDasaMarkovObservations.nonpos_freeze {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪}
    {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)] {α σ : ℝ} {τMix : ℕ}
    (h : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix) (i : Fin N) (t : ℤ) (ω : Ω) :
    o i t ω = o i (t.toNat : ℤ) ω := h.2.1 i t ω

lemma IsDasaMarkovObservations.indep {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪}
    {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)] {α σ : ℝ} {τMix : ℕ}
    (h : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix) :
    ProbabilityTheory.iIndep (fun i : Fin N ↦ ⨆ n : ℕ, ℱ i n) P := h.2.2.1

lemma IsDasaMarkovObservations.mixing {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {g : E → 𝒪 → E} {gbar : E → E}
    {N : ℕ} {o : Fin N → ℤ → Ω → 𝒪}
    {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)] {α σ : ℝ} {τMix : ℕ}
    (h : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix) :
    HasOperatorMixingTime P g gbar o (fun i t ↦ ℱ i t.toNat) α σ τMix := h.2.2.2

end Papers.arxiv_2403_17247
