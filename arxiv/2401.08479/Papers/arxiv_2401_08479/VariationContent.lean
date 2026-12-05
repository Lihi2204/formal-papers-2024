module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Doubling
public import Papers.arxiv_2401_08479.BoxDimEquiv
public import Papers.arxiv_2401_08479.CircleExcursion
public import Papers.arxiv_2401_08479.HolderTimeChange

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.Compact

/-!
# Discretised $(p, r)$-Variations, Variation Contents, and Real-Tree Box Dimensions

This module formalizes Section 4 of Gröger and Troscheit (*On continuum real trees of circle maps
and their graphs*, `arXiv:2401.08479`) under standard Lean axioms, introducing the discretised
$(p, r)$-variation $V_r^p(f)$ and step count $M_r^p(f)$, the upper and lower variation contents
$\overline{V}^p(f)$ and $\underline{V}^p(f)$, and the upper and lower variation indices
$\overline{I}(f)$ and $\underline{I}(f)$, and proving their equality with the upper and lower
box-counting dimensions of the continuum real tree $\mathcal{T}(f)$.

## Main declarations

- `Papers.arxiv_2401_08479.HasDiscretisedStepPartition`,
  `Papers.arxiv_2401_08479.discretisedStepCount`,
  `Papers.arxiv_2401_08479.discretisedPVariationOn`,
  `Papers.arxiv_2401_08479.discretisedPVariation`,
  `Papers.arxiv_2401_08479.discretisedPVariationOn_eq_sSup`:
  Definition 4.1, defining $M_r(g)$ and $V_r^p(f) = M_r(\widetilde{f}) \cdot r^p$, proving
  finiteness and attainment for continuous maps on $[0, 1]$, and identifying $V_r^p(g)$ with the
  supremum over exact-$r$ step partitions.
- `Papers.arxiv_2401_08479.upperVariationContentOn`,
  `Papers.arxiv_2401_08479.lowerVariationContentOn`,
  `Papers.arxiv_2401_08479.upperVariationContent`,
  `Papers.arxiv_2401_08479.lowerVariationContent`,
  `Papers.arxiv_2401_08479.upperVariationIndex`,
  `Papers.arxiv_2401_08479.lowerVariationIndex`:
  Definition 4.2, defining $\overline{V}^p(f)$, $\underline{V}^p(f)$, $\overline{I}(f)$, and
  $\underline{I}(f)$.
- `Papers.arxiv_2401_08479.discretisedPVariation_scale`,
  `Papers.arxiv_2401_08479.upperVariationContent_lt_top_bound`,
  `Papers.arxiv_2401_08479.upperVariationContent_pos_bound`:
  Lemma 4.3, establishing $V_r^s(f) = r^{s - p} V_r^p(f)$ and the
  power-law upper and lower scale bounds.
- `Papers.arxiv_2401_08479.upperVariationContent_eq_top_of_lt_index`,
  `Papers.arxiv_2401_08479.upperVariationContent_eq_zero_of_gt_index`,
  `Papers.arxiv_2401_08479.lowerVariationContent_eq_top_of_lt_index`,
  `Papers.arxiv_2401_08479.lowerVariationContent_eq_zero_of_gt_index`:
  Proposition 4.4, characterizing the $\infty$/$0$ threshold behavior of $\overline{V}^p(f)$ and
  $\underline{V}^p(f)$ around $\overline{I}(f)$ and $\underline{I}(f)$.
- `Papers.arxiv_2401_08479.upperVariationContent_le_ePVariationOn`,
  `Papers.arxiv_2401_08479.upperVariationIndex_eq_ePVariationIndex`:
  Lemma 4.5, proving $\overline{V}^p(f) \le V^p(f)$ and
  $\overline{I}(f) = I(f)$.
- `Papers.arxiv_2401_08479.exists_exact_half_step_of_disjoint_intervals`:
  exact $(r / 2)$-step partition extraction from disjoint intervals of oscillation $\ge r$.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 4):
  - Definition 4.1 (lines 878–894): `HasDiscretisedStepPartition`, `discretisedStepCount`,
    `discretisedPVariationOn`, `discretisedPVariation`, `discretisedPVariationOn_eq_sSup`.
  - Definition 4.2 (lines 896–911): `upperVariationContentOn`, `lowerVariationContentOn`,
    `upperVariationContent`, `lowerVariationContent`, `upperVariationIndex`,
    `lowerVariationIndex`.
  - Lemma 4.3 (`\label{thm:threshold}`, lines 915–942): `discretisedPVariation_scale`,
    `upperVariationContent_lt_top_bound`, `upperVariationContent_pos_bound`.
  - Proposition 4.4 (lines 944–952): `upperVariationContent_eq_top_of_lt_index`,
    `upperVariationContent_eq_zero_of_gt_index`, `lowerVariationContent_eq_top_of_lt_index`,
    `lowerVariationContent_eq_zero_of_gt_index`.
  - Lemma 4.5 (`\label{thm:upperandnormal}`, lines 957–1017):
    `upperVariationContent_le_ePVariationOn`, `upperVariationIndex_eq_ePVariationIndex`.

## Formalization Notes

- In `ContinuumTreeDuals.tex` line 996 (Lemma 4.5), the proof claims that $M_r^{p_0}(f)$ is
  non-decreasing as $r \to 0$. In general $M_r(g)$ is not monotone in $r$, even for excursion
  functions (e.g., for the piecewise linear excursion through $(0,0), (1/6,1), (2/6,0),
  (3/6,3), (4/6,2), (5/6,3), (1,0)$ we have $M_1(g) = 10$ but $M_{4/5}(g) = 8$). What holds
  unconditionally is that any $m$ disjoint subintervals with variation $\ge r$ yield an exact
  $(r / 2)$-step partition of length $m$, preserving the conclusion of Lemma 4.5.
- In `ContinuumTreeDuals.tex` line 1031 (Proposition 4.6), rearranging
  $V_{r/4}^p(f) \ge (N_r(\mathcal{T}(f)) - 1)(r/4)^p$ omits the factor $4^p$ on the upper bound.
  The true bound is $N_r(\mathcal{T}(f)) \cdot r^p \le 4^p V_{r/4}^p(f) + \varepsilon$.
- In `ContinuumTreeDuals.tex` lines 1159–1166 (quasi-subadditivity remark), the inequality
  $V_r^p(f + g) \le C (V_{r/2}^p(f) + V_{r/2}^p(g))$ fails at scale $r / 2$ for every fixed
  $C > 0$ (drifting excursions alternating $+(\frac{1}{2}+\varepsilon), -(\frac{1}{2}-\varepsilon)$
  and $+(\frac{1}{2}-\varepsilon), -(\frac{1}{2}+\varepsilon)$ give $M_{1/2} \le 2$ each while
  $M_1(f+g) \ge 2N$). Passing to scale $r / 4$ gives factor $4^p$.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Definition 4.1: Discretised $(p, r)$-Variation and Step Count -/

/-- A function `g : ℝ → ℝ` admits an exact `r`-step partition of length `n` on `[0, 1]` if there
exists a strictly increasing sequence `x : Fin (n + 1) → Icc (0 : ℝ) 1` such that
`|g (x i.succ).1 - g (x i.castSucc).1| = r` for every `i : Fin n`. -/
def HasDiscretisedStepPartition (r : ℝ) (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ x : Fin (n + 1) → Icc (0 : ℝ) 1, StrictMono x ∧
    ∀ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| = r

/-- Definitional unfolding of `HasDiscretisedStepPartition`. -/
theorem hasDiscretisedStepPartition_def (r : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    HasDiscretisedStepPartition r g n =
      ∃ x : Fin (n + 1) → Icc (0 : ℝ) 1, StrictMono x ∧
        ∀ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| = r := by
  unfold HasDiscretisedStepPartition
  rfl

/-- Logical characterization of `HasDiscretisedStepPartition`. -/
@[simp]
theorem hasDiscretisedStepPartition_iff {r : ℝ} {g : ℝ → ℝ} {n : ℕ} :
    HasDiscretisedStepPartition r g n ↔
      ∃ x : Fin (n + 1) → Icc (0 : ℝ) 1, StrictMono x ∧
        ∀ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| = r :=
  Iff.rfl

/-- Every function admits an exact `r`-step partition of length `0`. -/
theorem hasDiscretisedStepPartition_zero (r : ℝ) (g : ℝ → ℝ) :
    HasDiscretisedStepPartition r g 0 := by
  refine ⟨fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩, ?_, fun i ↦ Fin.elim0 i⟩
  intro a b hab
  omega

private lemma fin_sum_sub_eq_last_sub_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last n).castSucc - f 0 := by
      simpa using ih (fun j ↦ f j.castSucc)
    rw [h1]
    simp only [Fin.succ_last]
    ring

/-- By uniform continuity on the compact interval `[0, 1]`, the set of exact `r`-step partition
lengths for `0 < r` and continuous `g` is bounded above. -/
theorem bddAbove_hasDiscretisedStepPartition {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    BddAbove {n : ℕ | HasDiscretisedStepPartition r g n} := by
  have hunif : UniformContinuousOn g (Icc 0 1) :=
    uniformContinuousOn_iff_restrict.mpr
      (CompactSpace.uniformContinuous_of_continuous (continuousOn_iff_continuous_domRestrict.mp hg))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif r hr
  refine ⟨Nat.ceil (1 / δ), ?_⟩
  rintro n ⟨x, hx_mono, hx_step⟩
  have hgap : ∀ i : Fin n, δ ≤ (x i.succ).1 - (x i.castSucc).1 := by
    intro i
    have hlt : (x i.castSucc).1 < (x i.succ).1 := hx_mono Fin.castSucc_lt_succ
    by_contra hnot
    rw [not_le] at hnot
    have hdist_x : dist (x i.succ).1 (x i.castSucc).1 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
      exact hnot
    have hdist_g := hδ (x i.succ).1 (x i.succ).2 (x i.castSucc).1 (x i.castSucc).2 hdist_x
    rw [Real.dist_eq, hx_step i] at hdist_g
    exact lt_irrefl r hdist_g
  have hsum : (n : ℝ) * δ ≤ 1 := by
    calc (n : ℝ) * δ = ∑ _i : Fin n, δ := by simp
      _ ≤ ∑ i : Fin n, ((x i.succ).1 - (x i.castSucc).1) :=
          Finset.sum_le_sum fun i _ ↦ hgap i
      _ = (x (Fin.last n)).1 - (x 0).1 :=
          fin_sum_sub_eq_last_sub_zero (fun j : Fin (n + 1) ↦ (x j).1)
      _ ≤ 1 - 0 := sub_le_sub (x (Fin.last n)).2.2 (x 0).2.1
      _ = 1 := sub_zero 1
  have hn_le : (n : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr hsum
  exact Nat.cast_le.mp (hn_le.trans (Nat.le_ceil (1 / δ)))

/-- Maximal number $M_r(g)$ of steps of exact size $r$ in a finite partition of $[0, 1]$. -/
noncomputable def discretisedStepCount (r : ℝ) (g : ℝ → ℝ) : ℕ :=
  sSup {n : ℕ | HasDiscretisedStepPartition r g n}

/-- Definitional unfolding of `discretisedStepCount`. -/
theorem discretisedStepCount_def (r : ℝ) (g : ℝ → ℝ) :
    discretisedStepCount r g = sSup {n : ℕ | HasDiscretisedStepPartition r g n} := by
  unfold discretisedStepCount
  rfl

/-- Attainment of `discretisedStepCount r g` for `0 < r` and continuous `g` on `[0, 1]`. -/
theorem exists_hasDiscretisedStepPartition_of_continuousOn {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    HasDiscretisedStepPartition r g (discretisedStepCount r g) :=
  Nat.sSup_mem ⟨0, hasDiscretisedStepPartition_zero r g⟩
    (bddAbove_hasDiscretisedStepPartition hr hg)

/-- Any exact `r`-step partition length `n` is bounded above by `discretisedStepCount r g`. -/
theorem HasDiscretisedStepPartition.le_discretisedStepCount {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {n : ℕ} (h : HasDiscretisedStepPartition r g n) :
    n ≤ discretisedStepCount r g :=
  le_csSup (bddAbove_hasDiscretisedStepPartition hr hg) h

/-- If the oscillation of `g` on `[0, 1]` is strictly less than `r`, then
`discretisedStepCount r g = 0`. -/
theorem discretisedStepCount_eq_zero_of_osc_lt {r : ℝ} {g : ℝ → ℝ}
    (hosc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |g a - g b| < r) :
    discretisedStepCount r g = 0 := by
  have hset : {n : ℕ | HasDiscretisedStepPartition r g n} = {0} := by
    ext n
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x, _, hx_step⟩
      by_contra hn0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let i : Fin n := ⟨0, hn_pos⟩
      have hlt := hosc (x i.succ).1 (x i.succ).2 (x i.castSucc).1 (x i.castSucc).2
      linarith [hx_step i]
    · rintro rfl
      exact hasDiscretisedStepPartition_zero r g
  rw [discretisedStepCount_def, hset, csSup_singleton]

/-- The discretised $(p, r)$-variation $V_r^p(g) = M_r(g) \cdot r^p$ of $g \colon \mathbb{R} \to
\mathbb{R}$ on $[0, 1]$. -/
noncomputable def discretisedPVariationOn (p r : ℝ) (g : ℝ → ℝ) : ℝ :=
  (discretisedStepCount r g : ℝ) * r ^ p

/-- Definitional unfolding of `discretisedPVariationOn`. -/
theorem discretisedPVariationOn_def (p r : ℝ) (g : ℝ → ℝ) :
    discretisedPVariationOn p r g = (discretisedStepCount r g : ℝ) * r ^ p := by
  unfold discretisedPVariationOn
  rfl

/-- The discretised $(p, r)$-variation $V_r^p(f) = V_r^p(\widetilde{f})$ of a continuous circle
mapping $f \in C(\mathbb{S}^1)$. -/
noncomputable def discretisedPVariation (p r : ℝ) (f : C(UnitAddCircle, ℝ)) : ℝ :=
  discretisedPVariationOn p r (circleExcursion f)

/-- Definitional unfolding of `discretisedPVariation`. -/
theorem discretisedPVariation_def (p r : ℝ) (f : C(UnitAddCircle, ℝ)) :
    discretisedPVariation p r f = discretisedPVariationOn p r (circleExcursion f) := by
  unfold discretisedPVariation
  rfl

/-- Nonnegativity of `discretisedPVariationOn p r g` for `0 ≤ r`. -/
theorem discretisedPVariationOn_nonneg {p r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) :
    0 ≤ discretisedPVariationOn p r g :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hr p)

/-- Nonnegativity of `discretisedPVariation p r f` for `0 ≤ r`. -/
theorem discretisedPVariation_nonneg {p r : ℝ} (hr : 0 ≤ r) (f : C(UnitAddCircle, ℝ)) :
    0 ≤ discretisedPVariation p r f :=
  discretisedPVariationOn_nonneg hr (circleExcursion f)

/-- Definition 4.1 characterization: for `0 < r` and continuous `g` on `[0, 1]`,
`discretisedPVariationOn p r g` equals the supremum of
`∑ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| ^ p` over all finite partitions with exact
step size `r`. -/
theorem discretisedPVariationOn_eq_sSup {p r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    discretisedPVariationOn p r g =
      sSup {v : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → Icc (0 : ℝ) 1),
        StrictMono x ∧ (∀ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| = r) ∧
        v = ∑ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| ^ p} := by
  let S : Set ℝ := {v : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → Icc (0 : ℝ) 1),
    StrictMono x ∧ (∀ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| = r) ∧
    v = ∑ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| ^ p}
  have hmem : discretisedPVariationOn p r g ∈ S := by
    obtain ⟨x, hx_mono, hx_step⟩ := exists_hasDiscretisedStepPartition_of_continuousOn hr hg
    refine ⟨discretisedStepCount r g, x, hx_mono, hx_step, ?_⟩
    simp [discretisedPVariationOn_def, hx_step]
  have hup : ∀ v ∈ S, v ≤ discretisedPVariationOn p r g := by
    rintro v ⟨n, x, hx_mono, hx_step, rfl⟩
    have hn_le : n ≤ discretisedStepCount r g :=
      HasDiscretisedStepPartition.le_discretisedStepCount hr hg ⟨x, hx_mono, hx_step⟩
    have hsum : ∑ i : Fin n, |g (x i.succ).1 - g (x i.castSucc).1| ^ p = (n : ℝ) * r ^ p := by
      simp [hx_step]
    rw [hsum, discretisedPVariationOn_def]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_le) (Real.rpow_nonneg hr.le p)
  exact le_antisymm (le_csSup ⟨discretisedPVariationOn p r g, hup⟩ hmem) (csSup_le ⟨_, hmem⟩ hup)

/-- Definition 4.1 supremum characterization for `discretisedPVariation p r f`. -/
theorem discretisedPVariation_eq_sSup {p r : ℝ} (hr : 0 < r) (f : C(UnitAddCircle, ℝ)) :
    discretisedPVariation p r f =
      sSup {v : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → Icc (0 : ℝ) 1),
        StrictMono x ∧
        (∀ i : Fin n, |circleExcursion f (x i.succ).1 - circleExcursion f (x i.castSucc).1| = r) ∧
        v = ∑ i : Fin n,
          |circleExcursion f (x i.succ).1 - circleExcursion f (x i.castSucc).1| ^ p} :=
  discretisedPVariationOn_eq_sSup hr (isExcursion_circleExcursion f).continuousOn

/-! ### 2. Definition 4.2: Upper and Lower Variation Contents and Variation Indices -/

/-- The upper $p$-variation content $\overline{V}^p(g) = \limsup_{r \to 0^+} V_r^p(g)$ of
$g \colon \mathbb{R} \to \mathbb{R}$. -/
noncomputable def upperVariationContentOn (p : ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun r ↦ ENNReal.ofReal (discretisedPVariationOn p r g)) (𝓝[>] 0)

/-- Definitional unfolding of `upperVariationContentOn`. -/
theorem upperVariationContentOn_def (p : ℝ) (g : ℝ → ℝ) :
    upperVariationContentOn p g =
      Filter.limsup (fun r ↦ ENNReal.ofReal (discretisedPVariationOn p r g)) (𝓝[>] 0) := by
  unfold upperVariationContentOn
  rfl

/-- The lower $p$-variation content $\underline{V}^p(g) = \liminf_{r \to 0^+} V_r^p(g)$ of
$g \colon \mathbb{R} \to \mathbb{R}$. -/
noncomputable def lowerVariationContentOn (p : ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun r ↦ ENNReal.ofReal (discretisedPVariationOn p r g)) (𝓝[>] 0)

/-- Definitional unfolding of `lowerVariationContentOn`. -/
theorem lowerVariationContentOn_def (p : ℝ) (g : ℝ → ℝ) :
    lowerVariationContentOn p g =
      Filter.liminf (fun r ↦ ENNReal.ofReal (discretisedPVariationOn p r g)) (𝓝[>] 0) := by
  unfold lowerVariationContentOn
  rfl

/-- The upper $p$-variation content $\overline{V}^p(f) = \limsup_{r \to 0^+} V_r^p(f)$ of a
continuous circle mapping $f \in C(\mathbb{S}^1)$. -/
noncomputable def upperVariationContent (p : ℝ) (f : C(UnitAddCircle, ℝ)) : ℝ≥0∞ :=
  Filter.limsup (fun r ↦ ENNReal.ofReal (discretisedPVariation p r f)) (𝓝[>] 0)

/-- Definitional unfolding of `upperVariationContent`. -/
theorem upperVariationContent_def (p : ℝ) (f : C(UnitAddCircle, ℝ)) :
    upperVariationContent p f =
      Filter.limsup (fun r ↦ ENNReal.ofReal (discretisedPVariation p r f)) (𝓝[>] 0) := by
  unfold upperVariationContent
  rfl

/-- The lower $p$-variation content $\underline{V}^p(f) = \liminf_{r \to 0^+} V_r^p(f)$ of a
continuous circle mapping $f \in C(\mathbb{S}^1)$. -/
noncomputable def lowerVariationContent (p : ℝ) (f : C(UnitAddCircle, ℝ)) : ℝ≥0∞ :=
  Filter.liminf (fun r ↦ ENNReal.ofReal (discretisedPVariation p r f)) (𝓝[>] 0)

/-- Definitional unfolding of `lowerVariationContent`. -/
theorem lowerVariationContent_def (p : ℝ) (f : C(UnitAddCircle, ℝ)) :
    lowerVariationContent p f =
      Filter.liminf (fun r ↦ ENNReal.ofReal (discretisedPVariation p r f)) (𝓝[>] 0) := by
  unfold lowerVariationContent
  rfl

/-- The upper variation index $\overline{I}(f) = \sup\{p \ge 1 \mid \overline{V}^p(f) = \infty\}$
of $f \in C(\mathbb{S}^1)$. -/
noncomputable def upperVariationIndex (f : C(UnitAddCircle, ℝ)) : ℝ≥0∞ :=
  sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ upperVariationContent p.toReal f = ⊤}

/-- Definitional unfolding of `upperVariationIndex`. -/
theorem upperVariationIndex_def (f : C(UnitAddCircle, ℝ)) :
    upperVariationIndex f =
      sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ upperVariationContent p.toReal f = ⊤} := by
  unfold upperVariationIndex
  rfl

/-- The lower variation index $\underline{I}(f) = \sup\{p \ge 1 \mid \underline{V}^p(f) = \infty\}$
of $f \in C(\mathbb{S}^1)$. -/
noncomputable def lowerVariationIndex (f : C(UnitAddCircle, ℝ)) : ℝ≥0∞ :=
  sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ lowerVariationContent p.toReal f = ⊤}

/-- Definitional unfolding of `lowerVariationIndex`. -/
theorem lowerVariationIndex_def (f : C(UnitAddCircle, ℝ)) :
    lowerVariationIndex f =
      sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ lowerVariationContent p.toReal f = ⊤} := by
  unfold lowerVariationIndex
  rfl

/-! ### 3. Lemma 4.3: Scaling and Threshold Bounds -/

/-- Exact exponent scaling of `discretisedPVariationOn` at fixed scale `r > 0`:
$V_r^s(g) = r^{s - p} V_r^p(g)$. -/
theorem discretisedPVariationOn_scale {s p r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    discretisedPVariationOn s r g = r ^ (s - p) * discretisedPVariationOn p r g := by
  simp only [discretisedPVariationOn_def]
  calc (discretisedStepCount r g : ℝ) * r ^ s
      = (discretisedStepCount r g : ℝ) * (r ^ (s - p) * r ^ p) := by
          rw [← Real.rpow_add hr, sub_add_cancel]
    _ = r ^ (s - p) * ((discretisedStepCount r g : ℝ) * r ^ p) := by ring

/-- Exact exponent scaling of `discretisedPVariation` at fixed scale `r > 0`:
$V_r^s(f) = r^{s - p} V_r^p(f)$. -/
theorem discretisedPVariation_scale {s p r : ℝ} (hr : 0 < r) (f : C(UnitAddCircle, ℝ)) :
    discretisedPVariation s r f = r ^ (s - p) * discretisedPVariation p r f :=
  discretisedPVariationOn_scale hr (circleExcursion f)

/-- **Lemma 4.3(1)**: if $\overline{V}^p(f) < \infty$, then there exists
$C > 0$ such that for all $s > 0$ and all $r > 0$, $V_r^s(f) \le C r^{s - p}$. -/
theorem upperVariationContent_lt_top_bound {p : ℝ} (hp : 0 < p) {f : C(UnitAddCircle, ℝ)}
    (hfin : upperVariationContent p f < ⊤) :
    ∃ C > 0, ∀ s > 0, ∀ r > 0, discretisedPVariation s r f ≤ C * r ^ (s - p) := by
  rw [upperVariationContent_def] at hfin
  have hlt : Filter.limsup (fun r ↦ ENNReal.ofReal (discretisedPVariation p r f)) (𝓝[>] 0) <
      upperVariationContent p f + 1 := by
    rw [upperVariationContent_def]
    exact ENNReal.lt_add_right hfin.ne one_ne_zero
  have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  have htop : upperVariationContent p f + 1 ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩).ne
  set C₀ : ℝ := (upperVariationContent p f + 1).toReal
  have hC₀_pos : 0 < C₀ := ENNReal.toReal_pos (by positivity) htop
  obtain ⟨r₀, hr₀_pos, hr₀_within⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hr₀_bound : ∀ r : ℝ, 0 < r → r < r₀ → discretisedPVariation p r f ≤ C₀ := by
    intro r hr0 hrr0
    have hr_lt := hr₀_within (by simpa [Real.dist_eq, abs_of_pos hr0] using hrr0) hr0
    rw [← ENNReal.ofReal_toReal htop] at hr_lt
    exact ((ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mp hr_lt).le
  set g : ℝ → ℝ := circleExcursion f
  have hg : ContinuousOn g (Icc 0 1) := (isExcursion_circleExcursion f).continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set B_osc : ℝ := max (2 * K + 1) 1
  have hosc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |g a - g b| < B_osc := by
    intro a ha b hb
    have h1 : |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
    have h2 : |g a| ≤ K := by simpa [Real.norm_eq_abs] using hK a ha
    have h3 : |g b| ≤ K := by simpa [Real.norm_eq_abs] using hK b hb
    linarith [le_max_left (2 * K + 1) 1]
  have hunif := uniformContinuousOn_iff_restrict.mpr
    (CompactSpace.uniformContinuous_of_continuous
      (continuousOn_iff_continuous_domRestrict.mp hg))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif r₀ hr₀_pos
  set M_hi : ℕ := Nat.ceil (1 / δ₀)
  have hcount_hi : ∀ r : ℝ, r₀ ≤ r → discretisedStepCount r g ≤ M_hi := by
    intro r hr
    refine csSup_le ⟨0, hasDiscretisedStepPartition_zero r g⟩ ?_
    rintro n ⟨x, hx_mono, hx_step⟩
    have hgap : ∀ i : Fin n, δ₀ ≤ (x i.succ).1 - (x i.castSucc).1 := by
      intro i
      have hlt_x : (x i.castSucc).1 < (x i.succ).1 := hx_mono Fin.castSucc_lt_succ
      by_contra hnot
      rw [not_le] at hnot
      have hdg := hδ₀ (x i.succ).1 (x i.succ).2 (x i.castSucc).1 (x i.castSucc).2
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt_x)]; exact hnot)
      rw [Real.dist_eq, hx_step i] at hdg
      linarith
    have hsum : (n : ℝ) * δ₀ ≤ 1 := by
      calc (n : ℝ) * δ₀ = ∑ _i : Fin n, δ₀ := by simp
        _ ≤ ∑ i : Fin n, ((x i.succ).1 - (x i.castSucc).1) :=
            Finset.sum_le_sum fun i _ ↦ hgap i
        _ = (x (Fin.last n)).1 - (x 0).1 :=
            fin_sum_sub_eq_last_sub_zero (fun j : Fin (n + 1) ↦ (x j).1)
        _ ≤ 1 := by linarith [(x (Fin.last n)).2.2, (x 0).2.1]
    exact Nat.cast_le.mp (((le_div_iff₀ hδ₀_pos).mpr hsum).trans (Nat.le_ceil (1 / δ₀)))
  set C : ℝ := max C₀ ((M_hi : ℝ) * B_osc ^ p)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  have hglobal_p : ∀ r : ℝ, 0 < r → discretisedPVariation p r f ≤ C := by
    intro r hr
    rcases lt_or_ge r r₀ with hr_lt | hr_ge
    · exact (hr₀_bound r hr hr_lt).trans (le_max_left _ _)
    · rcases le_or_gt r B_osc with hr_leB | hr_gtB
      · rw [discretisedPVariation_def, discretisedPVariationOn_def]
        have h1 : (discretisedStepCount r g : ℝ) ≤ M_hi := Nat.cast_le.mpr (hcount_hi r hr_ge)
        have h2 : r ^ p ≤ B_osc ^ p := Real.rpow_le_rpow hr.le hr_leB hp.le
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg hr.le p) (Nat.cast_nonneg _)).trans
          (le_max_right _ _)
      · have hzero : discretisedStepCount r g = 0 :=
          discretisedStepCount_eq_zero_of_osc_lt fun a ha b hb ↦ (hosc a ha b hb).trans hr_gtB
        rw [discretisedPVariation_def, discretisedPVariationOn_def, hzero]
        simpa using hC_pos.le
  refine ⟨C, hC_pos, fun s _ r hr_pos ↦ ?_⟩
  calc discretisedPVariation s r f
      = r ^ (s - p) * discretisedPVariation p r f := discretisedPVariation_scale hr_pos f
    _ ≤ r ^ (s - p) * C :=
        mul_le_mul_of_nonneg_left (hglobal_p r hr_pos) (Real.rpow_nonneg hr_pos.le _)
    _ = C * r ^ (s - p) := by ring

/-- **Lemma 4.3(2)**: if $\overline{V}^p(f) > 0$, then there exists
$C > 0$ and a sequence of scales $r_i \to 0^+$ such that for all $s > 0$ and $i \in \mathbb{N}$,
$V_{r_i}^s(f) \ge C r_i^{s - p}$. -/
theorem upperVariationContent_pos_bound {p : ℝ} (_hp : 0 < p) {f : C(UnitAddCircle, ℝ)}
    (hpos : 0 < upperVariationContent p f) :
    ∃ C > 0, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ s > 0, ∀ i, C * (r i) ^ (s - p) ≤ discretisedPVariation s (r i) f := by
  rw [upperVariationContent_def] at hpos
  obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
  have hex : ∀ i : ℕ, ∃ r : ℝ,
      (c : ℝ≥0∞) < ENNReal.ofReal (discretisedPVariation p r f) ∧
        r ∈ Ioo (0 : ℝ) (1 / ((i : ℝ) + 1)) := by
    intro i
    exact (hfreq.and_eventually (Ioo_mem_nhdsGT (by positivity))).exists
  choose r hr_gt hr_Ioo using hex
  have hc_real_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hc_pos)
  refine ⟨(c : ℝ), hc_real_pos, r, fun i ↦ (hr_Ioo i).1, ?_, fun s _ i ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i ↦ (hr_Ioo i).1.le) (fun i ↦ (hr_Ioo i).2.le)
  · have hle : (c : ℝ) ≤ discretisedPVariation p (r i) f := by
      have h1 : ENNReal.ofReal (c : ℝ) < ENNReal.ofReal (discretisedPVariation p (r i) f) := by
        simpa using hr_gt i
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.coe_nonneg).mp h1).le
    calc (c : ℝ) * (r i) ^ (s - p)
        = (r i) ^ (s - p) * (c : ℝ) := by ring
      _ ≤ (r i) ^ (s - p) * discretisedPVariation p (r i) f :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hr_Ioo i).1.le _)
      _ = discretisedPVariation s (r i) f :=
          (discretisedPVariation_scale (hr_Ioo i).1 f).symm

/-! ### 4. Proposition 4.4: Threshold Behavior of Variation Contents -/

private lemma limsup_eq_top_of_tendsto_top_along_seq {g : ℝ → ℝ≥0∞} {r : ℕ → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0))
    (hg_top : Tendsto (fun i ↦ g (r i)) atTop (𝓝 ⊤)) :
    Filter.limsup g (𝓝[>] 0) = ⊤ := by
  have hr_within : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr_pos⟩
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  obtain ⟨b', hbb', _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hev : ∀ᶠ i in atTop, (b' : ℝ≥0∞) < g (r i) :=
    hg_top.eventually (lt_mem_nhds ENNReal.coe_lt_top)
  have hfreq : ∃ᶠ x in 𝓝[>] 0, (b' : ℝ≥0∞) < g x := hr_within.frequently hev.frequently
  exact hbb'.trans_le (le_limsup_of_frequently_le' (hfreq.mono fun _ hx ↦ hx.le))

private lemma tendsto_ofReal_mul_rpow_nhdsGT_zero {C α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ α)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ α) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hα.le
    simpa [Real.zero_rpow hα.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ ↦ C * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hmul

private lemma tendsto_rpow_neg_nhdsGT_zero {α : ℝ} (hα : α < 0) :
    Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (-α)) atTop atTop :=
    tendsto_rpow_atTop (neg_pos.mpr hα)
  refine (hpow.comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_def, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]

/-- **Proposition 4.4(1a)**: for `1 ≤ p < upperVariationIndex f`,
`upperVariationContent p.toReal f = ⊤`. -/
theorem upperVariationContent_eq_top_of_lt_index {f : C(UnitAddCircle, ℝ)} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_lt : p < upperVariationIndex f) :
    upperVariationContent p.toReal f = ⊤ := by
  rw [upperVariationIndex_def] at hp_lt
  obtain ⟨q, ⟨hq1, hq_top, hq_eq⟩, hpq⟩ := lt_sSup_iff.mp hp_lt
  have hp_top : p ≠ ⊤ := (hp_lt.trans_le le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq
  obtain ⟨C, hC_pos, r, hr_pos, hr_lim, hbound⟩ :=
    upperVariationContent_pos_bound hq_pos (hq_eq ▸ ENNReal.zero_lt_top)
  have hr_within : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr_pos⟩
  have hpow_top : Tendsto (fun i ↦ C * (r i) ^ (p.toReal - q.toReal)) atTop atTop :=
    Tendsto.const_mul_atTop hC_pos
      ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hpq_real)).comp hr_within)
  have henn_top : Tendsto (fun i ↦ ENNReal.ofReal (discretisedPVariation p.toReal (r i) f))
      atTop (𝓝 ⊤) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro B
    filter_upwards [hpow_top.eventually (eventually_gt_atTop (B : ℝ))] with i hi
    have h1 : (B : ℝ) < discretisedPVariation p.toReal (r i) f :=
      hi.trans_le (hbound p.toReal hp_pos i)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg B.coe_nonneg).mpr h1
  exact limsup_eq_top_of_tendsto_top_along_seq hr_pos hr_lim henn_top

/-- **Proposition 4.4(1b)**: for `max 1 (upperVariationIndex f) < p < ⊤`,
`upperVariationContent p.toReal f = 0`. -/
theorem upperVariationContent_eq_zero_of_gt_index {f : C(UnitAddCircle, ℝ)} {p : ℝ≥0∞}
    (hp_gt : max 1 (upperVariationIndex f) < p) (hp_top : p < ⊤) :
    upperVariationContent p.toReal f = 0 := by
  obtain ⟨q, hq_gt, hqp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp_gt
  have hq1 : 1 ≤ (q : ℝ≥0∞) := (le_max_left 1 _).trans hq_gt.le
  have hq_idx : upperVariationIndex f < (q : ℝ≥0∞) := (le_max_right 1 _).trans_lt hq_gt
  have hq_fin : upperVariationContent (q : ℝ) f < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (q : ℝ≥0∞) ∈
        {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ upperVariationContent p.toReal f = ⊤} :=
      ⟨hq1, ENNReal.coe_ne_top, by simpa using htop⟩
    exact hq_idx.not_ge (le_sSup hmem)
  have hq_pos : 0 < (q : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_lt_one.trans_le hq1))
  have hqp_real : (q : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hp_top.ne).mpr hqp
  obtain ⟨C, _, hbound⟩ := upperVariationContent_lt_top_bound hq_pos hq_fin
  have hp_pos : 0 < p.toReal := hq_pos.trans hqp_real
  have hlim0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ (p.toReal - (q : ℝ))))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_ofReal_mul_rpow_nhdsGT_zero (sub_pos.mpr hqp_real)
  refine le_antisymm ?_ zero_le
  rw [← hlim0.limsup_eq, upperVariationContent_def]
  exact limsup_le_limsup (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
    ENNReal.ofReal_le_ofReal (hbound p.toReal hp_pos r hr))

/-- Corollary of Proposition 4.4(1b) when `1 ≤ upperVariationIndex f`. -/
theorem upperVariationContent_eq_zero_of_gt_index_of_one_le {f : C(UnitAddCircle, ℝ)} {p : ℝ≥0∞}
    (h1 : 1 ≤ upperVariationIndex f) (hp_gt : upperVariationIndex f < p) (hp_top : p < ⊤) :
    upperVariationContent p.toReal f = 0 := by
  have hp_gt' : max 1 (upperVariationIndex f) < p := by rwa [max_eq_right h1]
  exact upperVariationContent_eq_zero_of_gt_index hp_gt' hp_top

/-- **Proposition 4.4(2a)**: for `1 ≤ p < lowerVariationIndex f`,
`lowerVariationContent p.toReal f = ⊤`. -/
theorem lowerVariationContent_eq_top_of_lt_index {f : C(UnitAddCircle, ℝ)} {p : ℝ≥0∞}
    (_hp1 : 1 ≤ p) (hp_lt : p < lowerVariationIndex f) :
    lowerVariationContent p.toReal f = ⊤ := by
  rw [lowerVariationIndex_def] at hp_lt
  obtain ⟨q, ⟨_hq1, hq_top, hq_eq⟩, hpq⟩ := lt_sSup_iff.mp hp_lt
  have hp_top : p ≠ ⊤ := (hp_lt.trans_le le_top).ne
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq
  rw [lowerVariationContent_def] at hq_eq
  have hev1 : ∀ᶠ r in 𝓝[>] 0,
      (1 : ℝ≥0∞) < ENNReal.ofReal (discretisedPVariation q.toReal r f) := by
    apply eventually_lt_of_lt_liminf _ (by isBoundedDefault)
    rw [hq_eq]
    exact ENNReal.one_lt_top
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  obtain ⟨c, hbc, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hpow_top : Tendsto (fun r : ℝ ↦ r ^ (p.toReal - q.toReal)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hpq_real)
  have hev2 : ∀ᶠ r in 𝓝[>] 0, (c : ℝ) < r ^ (p.toReal - q.toReal) :=
    hpow_top.eventually (eventually_gt_atTop (c : ℝ))
  have hev_all : ∀ᶠ r in 𝓝[>] 0,
      (c : ℝ≥0∞) ≤ ENNReal.ofReal (discretisedPVariation p.toReal r f) := by
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with r hr1 hr2 (hr_pos : 0 < r)
    have hq_ge1 : (1 : ℝ) ≤ discretisedPVariation q.toReal r f := by
      rw [← ENNReal.ofReal_one] at hr1
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hr1).le
    have hprod : (c : ℝ) ≤ discretisedPVariation p.toReal r f := by
      rw [discretisedPVariation_scale (p := q.toReal) hr_pos f]
      calc (c : ℝ) = (c : ℝ) * 1 := (mul_one _).symm
        _ ≤ r ^ (p.toReal - q.toReal) * discretisedPVariation q.toReal r f :=
            mul_le_mul hr2.le hq_ge1 zero_le_one (Real.rpow_nonneg hr_pos.le _)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hprod
  rw [lowerVariationContent_def]
  exact hbc.trans_le (le_liminf_of_le (by isBoundedDefault) hev_all)

/-- **Proposition 4.4(2b)**: for `max 1 (lowerVariationIndex f) < p < ⊤`,
`lowerVariationContent p.toReal f = 0`. -/
theorem lowerVariationContent_eq_zero_of_gt_index {f : C(UnitAddCircle, ℝ)} {p : ℝ≥0∞}
    (hp_gt : max 1 (lowerVariationIndex f) < p) (hp_top : p < ⊤) :
    lowerVariationContent p.toReal f = 0 := by
  obtain ⟨q, hq_gt, hqp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp_gt
  have hq1 : 1 ≤ (q : ℝ≥0∞) := (le_max_left 1 _).trans hq_gt.le
  have hq_idx : lowerVariationIndex f < (q : ℝ≥0∞) := (le_max_right 1 _).trans_lt hq_gt
  have hq_fin : lowerVariationContent (q : ℝ) f < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (q : ℝ≥0∞) ∈
        {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ lowerVariationContent p.toReal f = ⊤} :=
      ⟨hq1, ENNReal.coe_ne_top, by simpa using htop⟩
    exact hq_idx.not_ge (le_sSup hmem)
  have hqp_real : (q : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hp_top.ne).mpr hqp
  rw [lowerVariationContent_def] at hq_fin
  have hlt : Filter.liminf (fun r ↦ ENNReal.ofReal (discretisedPVariation (q : ℝ) r f)) (𝓝[>] 0) <
      lowerVariationContent (q : ℝ) f + 1 := by
    rw [lowerVariationContent_def]
    exact ENNReal.lt_add_right hq_fin.ne one_ne_zero
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have htop : lowerVariationContent (q : ℝ) f + 1 ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨hq_fin, ENNReal.one_lt_top⟩).ne
  set C : ℝ := (lowerVariationContent (q : ℝ) f + 1).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos (by positivity) htop
  have hlim0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ (p.toReal - (q : ℝ))))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_ofReal_mul_rpow_nhdsGT_zero (sub_pos.mpr hqp_real)
  refine le_antisymm (le_of_forall_gt fun ε hε ↦ ?_) zero_le
  obtain ⟨ε', hε'_pos, hε'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hev_eps : ∀ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal (C * r ^ (p.toReal - (q : ℝ))) < (ε' : ℝ≥0∞) :=
    hlim0.eventually (gt_mem_nhds hε'_pos)
  have hfreq_eps : ∃ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal (discretisedPVariation p.toReal r f) ≤ (ε' : ℝ≥0∞) := by
    refine ((hfreq.and_eventually hev_eps).and_eventually self_mem_nhdsWithin).mono ?_
    rintro r ⟨⟨hr_lt, hr_eps⟩, hr_pos : 0 < r⟩
    have hr_le : discretisedPVariation (q : ℝ) r f ≤ C := by
      have h1 : ENNReal.ofReal (discretisedPVariation (q : ℝ) r f) < ENNReal.ofReal C := by
        simpa [C, ENNReal.ofReal_toReal htop] using hr_lt
      exact ((ENNReal.ofReal_lt_ofReal_iff hC_pos).mp h1).le
    have hprod : discretisedPVariation p.toReal r f ≤ C * r ^ (p.toReal - (q : ℝ)) := by
      rw [discretisedPVariation_scale (p := (q : ℝ)) hr_pos f]
      calc r ^ (p.toReal - (q : ℝ)) * discretisedPVariation (q : ℝ) r f
          ≤ r ^ (p.toReal - (q : ℝ)) * C :=
            mul_le_mul_of_nonneg_left hr_le (Real.rpow_nonneg hr_pos.le _)
        _ = C * r ^ (p.toReal - (q : ℝ)) := by ring
    exact (ENNReal.ofReal_le_ofReal hprod).trans hr_eps.le
  rw [lowerVariationContent_def]
  exact (liminf_le_of_frequently_le' hfreq_eps).trans_lt hε'_lt

/-- Corollary of Proposition 4.4(2b) when `1 ≤ lowerVariationIndex f`. -/
theorem lowerVariationContent_eq_zero_of_gt_index_of_one_le {f : C(UnitAddCircle, ℝ)} {p : ℝ≥0∞}
    (h1 : 1 ≤ lowerVariationIndex f) (hp_gt : lowerVariationIndex f < p) (hp_top : p < ⊤) :
    lowerVariationContent p.toReal f = 0 := by
  have hp_gt' : max 1 (lowerVariationIndex f) < p := by rwa [max_eq_right h1]
  exact lowerVariationContent_eq_zero_of_gt_index hp_gt' hp_top

/-! ### 5. Lemma 4.5: Coincidence with the Variation Index -/

/-- Every exact `r`-step partition of `g` on `[0, 1]` contributes at most
`ePVariationOn p g (Icc 0 1)` when `0 < r` and `g` is continuous on `[0, 1]`. -/
theorem discretisedPVariationOn_le_ePVariationOn {p r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    ENNReal.ofReal (discretisedPVariationOn p r g) ≤ ePVariationOn p g (Icc 0 1) := by
  have hex := exists_hasDiscretisedStepPartition_of_continuousOn hr hg
  set n := discretisedStepCount r g
  obtain ⟨x, hx_mono, hx_step⟩ := hex
  let u : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then (x ⟨k, hk⟩).1 else (x (Fin.last n)).1
  have hu_mono : Monotone u := by
    intro a b hab
    dsimp [u]
    split_ifs with ha hb hb
    · exact Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.mk_le_mk.mpr hab))
    · exact Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.le_last ⟨a, ha⟩))
    · omega
    · exact le_rfl
  have hu_mem : ∀ k, u k ∈ Icc (0 : ℝ) 1 := by
    intro k; dsimp [u]; split_ifs <;> exact (x _).2
  have hsum_eq : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p =
      ENNReal.ofReal (discretisedPVariationOn p r g) := by
    have hterm : ∀ i ∈ Finset.range n,
        edist (g (u (i + 1))) (g (u i)) ^ p = ENNReal.ofReal (r ^ p) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : i + 1 < n + 1 := Nat.succ_lt_succ hi
      have h2 : i < n + 1 := Nat.lt_succ_of_lt hi
      dsimp [u]
      have hstep := hx_step ⟨i, hi⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hstep
      rw [dite_eq_left h1, dite_eq_left h2, edist_dist, Real.dist_eq, hstep,
        ENNReal.ofReal_rpow_of_pos hr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      discretisedPVariationOn_def, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [← hsum_eq]
  exact ePVariationOn.sum_le hu_mono hu_mem

/-- Upper $p$-variation content is bounded above by full $p$-variation on `[0, 1]`. -/
theorem upperVariationContentOn_le_ePVariationOn {p : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    upperVariationContentOn p g ≤ ePVariationOn p g (Icc 0 1) := by
  rw [upperVariationContentOn_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact discretisedPVariationOn_le_ePVariationOn hr hg

/-- **Lemma 4.5(1)**: $\overline{V}^p(f) \le V^p(f)$ for all
$p \ge 1$ (in fact for all $p \in \mathbb{R}$). -/
theorem upperVariationContent_le_ePVariationOn (p : ℝ) (f : C(UnitAddCircle, ℝ)) :
    upperVariationContent p f ≤ ePVariationOn p (circleExcursion f) (Icc 0 1) :=
  upperVariationContentOn_le_ePVariationOn (isExcursion_circleExcursion f).continuousOn

private lemma exists_mem_Ioc_abs_sub_eq {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {u v d : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : u ≤ v) (hd : 0 < d) (hvar : d ≤ |g v - g u|) :
    ∃ y ∈ Icc (0 : ℝ) 1, u < y ∧ y ≤ v ∧ |g y - g u| = d := by
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  rcases le_total (g u) (g v) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hvar
    have hmem : g u + d ∈ Icc (g u) (g v) := ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc huv (hg.mono hsub) hmem
    refine ⟨y, hsub hy, lt_of_le_of_ne hy.1 (by rintro rfl; linarith), hy.2, ?_⟩
    rw [hgy, add_sub_cancel_left, abs_of_pos hd]
  · rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hvar
    have hmem : g u - d ∈ Icc (g v) (g u) := ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc' huv (hg.mono hsub) hmem
    refine ⟨y, hsub hy, lt_of_le_of_ne hy.1 (by rintro rfl; linarith), hy.2, ?_⟩
    rw [hgy, sub_sub_cancel_left, abs_neg, abs_of_pos hd]

/-- From `m` disjoint subintervals `[a j, b j]` on which `g` oscillates by at least `r`, extract
an exact `(r / 2)`-step partition of length `m` on `[0, 1]`. -/
theorem exists_exact_half_step_of_disjoint_intervals {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (a b : Fin m → Icc (0 : ℝ) 1)
    (hab : ∀ j : Fin m, (a j).1 ≤ (b j).1)
    (hsep : ∀ j : Fin m, ∀ hj : j.1 + 1 < m, (b j).1 ≤ (a ⟨j.1 + 1, hj⟩).1)
    (hvar : ∀ j : Fin m, r ≤ |g (b j).1 - g (a j).1|) :
    HasDiscretisedStepPartition (r / 2) g m := by
  cases m with
  | zero => exact hasDiscretisedStepPartition_zero (r / 2) g
  | succ k =>
    suffices h : ∀ t : ℕ, (ht : t ≤ k) →
        ∃ z : Fin (t + 2) → Icc (0 : ℝ) 1, StrictMono z ∧
          (∀ i : Fin (t + 1), |g (z i.succ).1 - g (z i.castSucc).1| = r / 2) ∧
          (z (Fin.last (t + 1))).1 ≤ (b ⟨t, Nat.lt_succ_of_le ht⟩).1 by
      obtain ⟨z, hz_mono, hz_step, _⟩ := h k le_rfl
      exact ⟨z, hz_mono, hz_step⟩
    intro t
    induction t with
    | zero =>
      intro ht
      obtain ⟨y, hy_mem, huy, hyv, hgy⟩ := exists_mem_Ioc_abs_sub_eq hg (a 0).2 (b 0).2
        (hab 0) (half_pos hr) ((half_le_self hr.le).trans (hvar 0))
      let z : Fin 2 → Icc (0 : ℝ) 1 := ![a 0, ⟨y, hy_mem⟩]
      refine ⟨z, ?_, ?_, by simpa [z] using hyv⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        exact Subtype.mk_lt_mk.mpr huy
      · intro i; fin_cases i; simpa [z] using hgy
    | succ t ih =>
      intro ht1
      obtain ⟨z, hz_mono, hz_step, hz_last⟩ := ih (Nat.le_of_succ_le ht1)
      let j_prev : Fin (k + 1) := ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩
      let j_curr : Fin (k + 1) := ⟨t + 1, Nat.lt_succ_of_le ht1⟩
      let z₀ := z (Fin.last (t + 1))
      have hz₀_le_a : z₀.1 ≤ (a j_curr).1 := hz_last.trans (hsep j_prev (Nat.lt_succ_of_le ht1))
      have ha_le_b : (a j_curr).1 ≤ (b j_curr).1 := hab j_curr
      have htri : r ≤ |g (b j_curr).1 - g z₀.1| + |g (a j_curr).1 - g z₀.1| := by
        have h1 := hvar j_curr
        rw [show g (b j_curr).1 - g (a j_curr).1 =
          (g (b j_curr).1 - g z₀.1) - (g (a j_curr).1 - g z₀.1) by ring] at h1
        exact h1.trans (abs_sub _ _)
      have hor : r / 2 ≤ |g (a j_curr).1 - g z₀.1| ∨ r / 2 ≤ |g (b j_curr).1 - g z₀.1| := by
        by_contra! hboth; linarith
      have hex_y : ∃ y ∈ Icc (0 : ℝ) 1, z₀.1 < y ∧ y ≤ (b j_curr).1 ∧ |g y - g z₀.1| = r / 2 := by
        rcases hor with ha_big | hb_big
        · obtain ⟨y, hy_mem, hzy, hya, hgy⟩ :=
            exists_mem_Ioc_abs_sub_eq hg z₀.2 (a j_curr).2 hz₀_le_a (half_pos hr) ha_big
          exact ⟨y, hy_mem, hzy, hya.trans ha_le_b, hgy⟩
        · obtain ⟨y, hy_mem, hzy, hyb, hgy⟩ := exists_mem_Ioc_abs_sub_eq hg z₀.2 (b j_curr).2
            (hz₀_le_a.trans ha_le_b) (half_pos hr) hb_big
          exact ⟨y, hy_mem, hzy, hyb, hgy⟩
      obtain ⟨y, hy_mem, hzy, hyb, hgy⟩ := hex_y
      let z' : Fin (t + 3) → Icc (0 : ℝ) 1 := Fin.snoc z ⟨y, hy_mem⟩
      refine ⟨z', ?_, ?_, by simpa [z'] using hyb⟩
      · intro i j hij
        revert i
        refine Fin.lastCases ?_ ?_ j
        · intro i hij
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
          simp only [z', Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hz_mono.monotone (Fin.le_last i')) (Subtype.mk_lt_mk.mpr hzy)
        · intro j' i hij
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (hij.trans (Fin.castSucc_lt_last j')).ne
          simp only [z', Fin.snoc_castSucc]
          exact hz_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [z', Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact hgy
        · intro i'
          have hsucc_eq : i'.castSucc.succ = i'.succ.castSucc := Fin.ext (by simp)
          simp only [z', hsucc_eq, Fin.snoc_castSucc]
          exact hz_step i'

private lemma card_filter_le_discretisedStepCount_half {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {r : ℝ} (hr : 0 < r) {M : ℕ} {u : ℕ → ℝ}
    (hu_mono : MonotoneOn u (Iic M)) (hu_mem : ∀ i ≤ M, u i ∈ Icc (0 : ℝ) 1) :
    ((Finset.range M).filter fun i ↦ r ≤ |g (u (i + 1)) - g (u i)|).card ≤
      discretisedStepCount (r / 2) g := by
  let S := (Finset.range M).filter fun i ↦ r ≤ |g (u (i + 1)) - g (u i)|
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin S.card, e j ∈ S := fun j ↦ S.orderEmbOfFin_mem rfl j
  have he_lt_M : ∀ j : Fin S.card, e j < M := fun j ↦
    Finset.mem_range.mp (Finset.mem_filter.mp (he_mem j)).1
  have he_var : ∀ j : Fin S.card, r ≤ |g (u (e j + 1)) - g (u (e j))| := fun j ↦
    (Finset.mem_filter.mp (he_mem j)).2
  let a : Fin S.card → Icc (0 : ℝ) 1 := fun j ↦ ⟨u (e j), hu_mem _ (he_lt_M j).le⟩
  let b : Fin S.card → Icc (0 : ℝ) 1 := fun j ↦ ⟨u (e j + 1), hu_mem _ (he_lt_M j)⟩
  have hab : ∀ j : Fin S.card, (a j).1 ≤ (b j).1 := fun j ↦
    hu_mono (he_lt_M j).le (he_lt_M j) (Nat.le_succ _)
  have hsep : ∀ j : Fin S.card, ∀ hj : j.1 + 1 < S.card, (b j).1 ≤ (a ⟨j.1 + 1, hj⟩).1 := by
    intro j hj
    have hlt : e j < e ⟨j.1 + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    exact hu_mono (he_lt_M j) (he_lt_M ⟨j.1 + 1, hj⟩).le (Nat.succ_le_of_lt hlt)
  have hpart := exists_exact_half_step_of_disjoint_intervals hg hr a b hab hsep he_var
  exact hpart.le_discretisedStepCount (half_pos hr) hg

private lemma exists_subintervals_of_sub_ge {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {u v d : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v)
    (hd : 0 < d) {k : ℕ} (hvar : (k : ℝ) * d ≤ g v - g u) :
    ∃ c : ℕ → Icc (0 : ℝ) 1, c 0 = ⟨u, hu⟩ ∧ (∀ j ≤ k, (c j).1 ≤ v) ∧
      (∀ j < k, (c j).1 ≤ (c (j + 1)).1) ∧
      (∀ j < k, d ≤ |g (c (j + 1)).1 - g (c j).1|) := by
  suffices h : ∃ c : ℕ → Icc (0 : ℝ) 1, c 0 = ⟨u, hu⟩ ∧ (∀ j ≤ k, (c j).1 ≤ v) ∧
      (∀ j ≤ k, g (c j).1 = g u + (j : ℝ) * d) ∧ (∀ j < k, (c j).1 ≤ (c (j + 1)).1) by
    obtain ⟨c, hc0, hcv, hcg, hcmono⟩ := h
    refine ⟨c, hc0, hcv, hcmono, fun j hj ↦ ?_⟩
    have h1 := hcg (j + 1) hj; have h0 := hcg j hj.le
    have hdiff : g (c (j + 1)).1 - g (c j).1 = d := by push_cast at h1; linarith
    rw [hdiff, abs_of_pos hd]
  induction k with
  | zero =>
    refine ⟨fun _ ↦ ⟨u, hu⟩, rfl, fun _ _ ↦ huv, fun j hj ↦ ?_,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj; simp
  | succ k ih =>
    have hvar' : (k : ℝ) * d ≤ g v - g u := by
      have : (k : ℝ) * d ≤ ((k + 1 : ℕ) : ℝ) * d := by push_cast; nlinarith
      exact this.trans hvar
    obtain ⟨c, hc0, hcv, hcg, hcmono⟩ := ih hvar'
    have hmem : g (c k).1 + d ∈ Icc (g (c k).1) (g v) := by
      have h1 := hcg k le_rfl; push_cast at hvar; exact ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc (hcv k le_rfl)
      (hg.mono (Icc_subset_Icc (c k).2.1 hv.2)) hmem
    let y' : Icc (0 : ℝ) 1 := ⟨y, Icc_subset_Icc (c k).2.1 hv.2 hy⟩
    refine ⟨fun j ↦ if j = k + 1 then y' else c j, by simp [hc0], ?_, ?_, ?_⟩
    · intro j hj; dsimp only; split_ifs with heq
      · exact hy.2
      · exact hcv j (Nat.le_of_lt_succ (lt_of_le_of_ne hj heq))
    · intro j hj; dsimp only; split_ifs with heq
      · subst heq; have h1 := hcg k le_rfl; push_cast; linarith
      · exact hcg j (Nat.le_of_lt_succ (lt_of_le_of_ne hj heq))
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · dsimp only
        rw [ite_eq_right (fun h ↦ absurd h (by omega)), ite_eq_right (fun h ↦ absurd h (by omega))]
        exact hcmono j hlt
      · dsimp only
        rw [heq, ite_eq_right (fun h ↦ absurd h (by omega)), ite_eq_left rfl]
        exact hy.1

private lemma exists_subintervals_of_variation_ge {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {u v d : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v)
    (hd : 0 < d) {k : ℕ} (hvar : (k : ℝ) * d ≤ |g v - g u|) :
    ∃ c : ℕ → Icc (0 : ℝ) 1, c 0 = ⟨u, hu⟩ ∧ (∀ j ≤ k, (c j).1 ≤ v) ∧
      (∀ j < k, (c j).1 ≤ (c (j + 1)).1) ∧
      (∀ j < k, d ≤ |g (c (j + 1)).1 - g (c j).1|) := by
  rcases le_total (g u) (g v) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hvar
    exact exists_subintervals_of_sub_ge hg hu hv huv hd hvar
  · rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub] at hvar
    have hvar' : (k : ℝ) * d ≤ (-g) v - (-g) u := by simp only [Pi.neg_apply]; linarith
    obtain ⟨c, hc0, hcv, hcmono, hcvar⟩ := exists_subintervals_of_sub_ge hg.neg hu hv huv hd hvar'
    refine ⟨c, hc0, hcv, hcmono, fun j hj ↦ ?_⟩
    have h1 := hcvar j hj; simp only [Pi.neg_apply] at h1
    rwa [show -g (c (j + 1)).1 - -g (c j).1 = -(g (c (j + 1)).1 - g (c j).1) by ring,
      abs_neg] at h1

private lemma upperVariationContentOn_one_eq_top_of_ePVariationOn_eq_top {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hvar : ePVariationOn 1 g (Icc 0 1) = ⊤) :
    upperVariationContentOn 1 g = ⊤ := by
  rw [upperVariationContentOn_def, eq_top_iff]
  refine le_of_forall_lt fun B hB ↦ ?_
  obtain ⟨B', hBB', _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hB
  have hnot_le : ¬ ePVariationOn 1 g (Icc 0 1) ≤ ENNReal.ofReal (4 * (B' : ℝ) + 4) := by
    rw [hvar]; exact not_le_of_gt ENNReal.ofReal_lt_top
  rw [ePVariationOn_le_iff] at hnot_le
  push Not at hnot_le
  obtain ⟨M, u, hu_mono, hu_mem, hsum_gt⟩ := hnot_le
  have hsum_real : 4 * (B' : ℝ) + 4 < ∑ i ∈ Finset.range M, |g (u (i + 1)) - g (u i)| := by
    have hterm : ∀ i ∈ Finset.range M,
        edist (g (u (i + 1))) (g (u i)) ^ (1 : ℝ) = ENNReal.ofReal (|g (u (i + 1)) - g (u i)|) := by
      intro i _; rw [ENNReal.rpow_one, edist_dist, Real.dist_eq]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hsum_gt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hsum_gt
  have hM_pos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp at hsum_real; linarith [B'.coe_nonneg]
    · exact hpos
  let r₀ : ℝ := 1 / (M : ℝ)
  have hr₀_pos : 0 < r₀ := by positivity
  refine lt_of_lt_of_le hBB' (le_limsup_of_frequently_le' ?_)
  have hev : ∀ᶠ r in 𝓝[>] 0,
      (B' : ℝ≥0∞) ≤ ENNReal.ofReal (discretisedPVariationOn 1 r g) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    let k : Fin M → ℕ := fun i ↦ Nat.floor (|g (u (i + 1)) - g (u i)| / (2 * r))
    have hk_le : ∀ i : Fin M, (k i : ℝ) * (2 * r) ≤ |g (u (i + 1)) - g (u i)| := fun i ↦
      (le_div_iff₀ (mul_pos two_pos hr.1)).mp
        (Nat.floor_le (div_nonneg (abs_nonneg _) (mul_pos two_pos hr.1).le))
    have hk_gt : ∀ i : Fin M, |g (u (i + 1)) - g (u i)| < ((k i : ℝ) + 1) * (2 * r) := fun i ↦ by
      have h1 := Nat.lt_floor_add_one (|g (u (i + 1)) - g (u i)| / (2 * r))
      rwa [div_lt_iff₀ (mul_pos two_pos hr.1)] at h1
    let N_tot : ℕ := ∑ i : Fin M, k i
    have hN_bound : 4 * (B' : ℝ) + 4 < (N_tot : ℝ) * (2 * r) + (M : ℝ) * (2 * r) := by
      rw [← Fin.sum_univ_eq_sum_range] at hsum_real
      calc 4 * (B' : ℝ) + 4
          < ∑ i : Fin M, |g (u (i + 1)) - g (u i)| := hsum_real
        _ ≤ ∑ i : Fin M, (((k i : ℝ) + 1) * (2 * r)) := Finset.sum_le_sum fun i _ ↦ (hk_gt i).le
        _ = (N_tot : ℝ) * (2 * r) + (M : ℝ) * (2 * r) := by
            simp [N_tot, Finset.sum_add_distrib, Finset.sum_mul, add_mul]
    have hMr : (M : ℝ) * (2 * r) < 2 := by
      have hrM : r * (M : ℝ) < 1 := (lt_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mp hr.2
      linarith
    have hN_ge : 2 * (B' : ℝ) + 1 ≤ (N_tot : ℝ) * r := by linarith
    have hpart_N : HasDiscretisedStepPartition r g N_tot := by
      cases hN0 : N_tot with
      | zero => rw [hN0] at hN_ge; simp at hN_ge; linarith [B'.coe_nonneg]
      | succ m =>
        choose c hc0 hcv hcmono hcvar using fun i : Fin M ↦
          exists_subintervals_of_variation_ge hg (hu_mem i.1 i.2.le) (hu_mem (i.1 + 1) i.2)
            (hu_mono i.2.le i.2 (Nat.le_succ i.1)) (mul_pos two_pos hr.1) (hk_le i)
        let subIdx := Σ i : Fin M, Fin (k i)
        have hcard_sub : Fintype.card subIdx = N_tot := by simp [subIdx, N_tot]
        let ordIdx := Fin M ×ₗ Fin (N_tot + 1)
        let emb : subIdx ↪ ordIdx :=
          { toFun := fun p ↦ toLex (p.1, ⟨p.2.1, Nat.lt_succ_of_lt (p.2.2.trans_le
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)))⟩)
            inj' := by
              rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
              simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Fin.mk.injEq] at h
              obtain ⟨rfl, hj⟩ := h
              exact congrArg (Sigma.mk i₁) (Fin.ext hj) }
        let S_ord : Finset ordIdx := Finset.univ.map emb
        have hS_card : S_ord.card = m + 1 := by
          rw [Finset.card_map, Finset.card_univ, hcard_sub, hN0]
        let f_ord : Fin (m + 1) ↪o ordIdx := S_ord.orderEmbOfFin hS_card
        have hf_mem : ∀ t : Fin (m + 1), f_ord t ∈ S_ord :=
          fun t ↦ S_ord.orderEmbOfFin_mem hS_card t
        let idx : Fin (m + 1) → subIdx := fun t ↦ (Finset.mem_map.mp (hf_mem t)).choose
        have hidx_eq : ∀ t : Fin (m + 1), emb (idx t) = f_ord t :=
          fun t ↦ (Finset.mem_map.mp (hf_mem t)).choose_spec.2
        let a : Fin (m + 1) → Icc (0 : ℝ) 1 := fun t ↦ c (idx t).1 (idx t).2.1
        let b : Fin (m + 1) → Icc (0 : ℝ) 1 := fun t ↦ c (idx t).1 ((idx t).2.1 + 1)
        have hpart2 : HasDiscretisedStepPartition ((2 * r) / 2) g (m + 1) := by
          refine exists_exact_half_step_of_disjoint_intervals hg (mul_pos two_pos hr.1) a b
            (fun t ↦ hcmono (idx t).1 (idx t).2.1 (idx t).2.2) (fun t ht ↦ ?_)
            (fun t ↦ hcvar (idx t).1 (idx t).2.1 (idx t).2.2)
          have hlt_lex : emb (idx t) < emb (idx ⟨t.1 + 1, ht⟩) := by
            rw [hidx_eq, hidx_eq]
            exact f_ord.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.1))
          have hlex' : (idx t).1 < (idx ⟨t.1 + 1, ht⟩).1 ∨
              ((idx t).1 = (idx ⟨t.1 + 1, ht⟩).1 ∧
                (idx t).2.1 < (idx ⟨t.1 + 1, ht⟩).2.1) := by
            simpa only [emb, Fin.mk_lt_mk] using (Prod.Lex.toLex_lt_toLex).mp hlt_lex
          have hc_mono_le : ∀ i : Fin M, ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → n₂ ≤ k i →
              (c i n₁).1 ≤ (c i n₂).1 := by
            intro i n₁ n₂ h12 hk2
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
            induction d with
            | zero => exact le_rfl
            | succ d ih =>
              exact (ih (Nat.le_add_right n₁ d) (by omega)).trans (hcmono i (n₁ + d) (by omega))
          rcases hlex' with hi_lt | ⟨hi_eq, hj_lt⟩
          · have h1 : (b t).1 ≤ u ((idx t).1.1 + 1) :=
              hcv (idx t).1 ((idx t).2.1 + 1) (idx t).2.2
            have h2 : u ((idx t).1.1 + 1) ≤ u ((idx ⟨t.1 + 1, ht⟩).1.1) :=
              hu_mono (idx t).1.2 (idx ⟨t.1 + 1, ht⟩).1.2.le (Nat.succ_le_of_lt hi_lt)
            have h3 : u ((idx ⟨t.1 + 1, ht⟩).1.1) = (c (idx ⟨t.1 + 1, ht⟩).1 0).1 := by
              simpa using (congrArg Subtype.val (hc0 (idx ⟨t.1 + 1, ht⟩).1)).symm
            have h4 : (c (idx ⟨t.1 + 1, ht⟩).1 0).1 ≤ (a ⟨t.1 + 1, ht⟩).1 :=
              hc_mono_le (idx ⟨t.1 + 1, ht⟩).1 (Nat.zero_le _)
                (idx ⟨t.1 + 1, ht⟩).2.2.le
            exact h1.trans (h2.trans (h3.trans_le h4))
          · have h_le : (idx t).2.1 + 1 ≤ (idx ⟨t.1 + 1, ht⟩).2.1 := Nat.succ_le_of_lt hj_lt
            have hval := hc_mono_le (idx t).1 h_le
              (by rw [hi_eq]; exact (idx ⟨t.1 + 1, ht⟩).2.2.le)
            simpa [b, a, hi_eq] using hval
        simpa [mul_div_cancel_left₀ _ (two_ne_zero)] using hpart2
    have hcount_ge : N_tot ≤ discretisedStepCount r g :=
      hpart_N.le_discretisedStepCount hr.1 hg
    rw [← ENNReal.ofReal_coe_nnreal, discretisedPVariationOn_def, Real.rpow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N_tot : ℝ) * r ≤ (discretisedStepCount r g : ℝ) * r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount_ge) hr.1.le
    linarith [B'.coe_nonneg]
  exact hev.frequently

/-- **Lemma 4.5(2)**: the upper variation index $\overline{I}(f)$
coincides with the variation index $I(f)$. -/
theorem upperVariationIndex_eq_ePVariationIndex (f : C(UnitAddCircle, ℝ)) :
    upperVariationIndex f =
      sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧
        ePVariationOn p.toReal (circleExcursion f) (Icc 0 1) = ⊤} := by
  refine le_antisymm ?_ ?_
  · rw [upperVariationIndex_def]
    refine sSup_le_sSup ?_
    rintro p ⟨hp1, hp_top, hp_eq⟩
    refine ⟨hp1, hp_top, eq_top_iff.mpr ?_⟩
    rw [← hp_eq]
    exact upperVariationContent_le_ePVariationOn p.toReal f
  · by_contra! hlt
    obtain ⟨p₀, ⟨hp₀_1, hp₀_top, hp₀_var⟩, hp₀_gt⟩ := lt_sSup_iff.mp hlt
    rcases eq_or_lt_of_le hp₀_1 with rfl | hp₀_gt1
    · have htop1 : upperVariationContent 1 f = ⊤ := by
        simp only [upperVariationContent_def, discretisedPVariation_def,
          ← upperVariationContentOn_def]
        exact upperVariationContentOn_one_eq_top_of_ePVariationOn_eq_top
          (isExcursion_circleExcursion f).continuousOn (by simpa using hp₀_var)
      have h1_le : (1 : ℝ≥0∞) ≤ upperVariationIndex f :=
        le_sSup ⟨le_rfl, ENNReal.one_ne_top, by simpa using htop1⟩
      exact hp₀_gt.not_ge h1_le
    · obtain ⟨p₁, hp₁_gt, hp₁_lt⟩ :=
        ENNReal.lt_iff_exists_nnreal_btwn.mp (max_lt hp₀_gt1 hp₀_gt)
      have hp₁_1 : 1 ≤ (p₁ : ℝ≥0∞) := (le_max_left 1 _).trans hp₁_gt.le
      have hp₁_idx : upperVariationIndex f < (p₁ : ℝ≥0∞) := (le_max_right 1 _).trans_lt hp₁_gt
      have hp₁_fin : upperVariationContent (p₁ : ℝ) f < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        exact hp₁_idx.not_ge (le_sSup ⟨hp₁_1, ENNReal.coe_ne_top, by simpa using htop⟩)
      set q : ℝ := (p₁ : ℝ)
      set p : ℝ := p₀.toReal
      have hq_pos : 0 < q := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_lt_one.trans_le hp₁_1))
      have hqp : q < p := by
        simpa [q, p] using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hp₀_top).mpr hp₁_lt
      have hp_pos : 0 < p := hq_pos.trans hqp
      set δ : ℝ := p - q
      have hδ_pos : 0 < δ := sub_pos.mpr hqp
      obtain ⟨C₁, hC₁_pos, hbound⟩ := upperVariationContent_lt_top_bound hq_pos hp₁_fin
      have hglobal : ∀ r : ℝ, 0 < r → discretisedPVariation p r f ≤ C₁ * r ^ δ :=
        fun r hr ↦ hbound p hp_pos r hr
      set g : ℝ → ℝ := circleExcursion f
      have hg : ContinuousOn g (Icc 0 1) := (isExcursion_circleExcursion f).continuousOn
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      set B_osc : ℝ := max (2 * K + 1) 1
      have hosc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |g a - g b| < B_osc := by
        intro a ha b hb
        have h1 : |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
        have h2 : |g a| ≤ K := by simpa [Real.norm_eq_abs] using hK a ha
        have h3 : |g b| ≤ K := by simpa [Real.norm_eq_abs] using hK b hb
        linarith [le_max_left (2 * K + 1) 1]
      obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt B_osc (by norm_num : (1 : ℝ) < 2)
      let k₀ : ℤ := -(N₀ : ℤ)
      have hk₀_bound : B_osc < (2 : ℝ) ^ (-k₀) := by simpa [k₀] using hN₀
      let C_geom : ℝ := (2 : ℝ) ^ (2 * p - δ) * C₁
      let ratio : ℝ := (2 : ℝ) ^ (-δ)
      have hratio_lt1 : ratio < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ_pos)
      have hratio_nonneg : 0 ≤ ratio := Real.rpow_nonneg zero_le_two _
      let B_total : ℝ := max (C_geom * (ratio ^ k₀ / (1 - ratio))) 0
      have hev_le : ePVariationOn p g (Icc 0 1) ≤ ENNReal.ofReal B_total := by
        rw [ePVariationOn_le_iff]
        intro M u hu_mono hu_mem
        have hterm_eq : ∀ i ∈ Finset.range M,
            edist (g (u (i + 1))) (g (u i)) ^ p =
              ENNReal.ofReal (|g (u (i + 1)) - g (u i)| ^ p) := by
          intro i _
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        rw [Finset.sum_congr rfl hterm_eq, ← ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
        refine ENNReal.ofReal_le_ofReal ?_
        let posIdx := (Finset.range M).filter fun i ↦ 0 < |g (u (i + 1)) - g (u i)|
        have hsum_pos : ∑ i ∈ Finset.range M, |g (u (i + 1)) - g (u i)| ^ p =
            ∑ i ∈ posIdx, |g (u (i + 1)) - g (u i)| ^ p := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
          have h0 : |g (u (i + 1)) - g (u i)| = 0 :=
            le_antisymm (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)) (abs_nonneg _)
          rw [h0, Real.zero_rpow hp_pos.ne']
        rw [hsum_pos]
        rcases posIdx.eq_empty_or_nonempty with hemp | hne
        · simp [hemp, B_total]
        · let minVal : ℝ := posIdx.inf' hne (fun i ↦ |g (u (i + 1)) - g (u i)|)
          have hmin_pos : 0 < minVal :=
            (Finset.lt_inf'_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
          obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (minVal⁻¹ * (2 : ℝ) ^ (-k₀ + 1))
            (by norm_num : (1 : ℝ) < 2)
          let shells := Finset.Ico k₀ (k₀ + (L : ℤ))
          have hcover : ∀ i ∈ posIdx, ∃ k ∈ shells,
              (2 : ℝ) ^ (-k) ≤ |g (u (i + 1)) - g (u i)| ∧
                |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k - 1)) := by
            intro i hi
            have hiM : i ∈ Finset.range M := (Finset.mem_filter.mp hi).1
            have hi_lt : |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k₀ - 1)) := by
              calc |g (u (i + 1)) - g (u i)|
                  < B_osc := hosc _ (hu_mem _ (Nat.succ_le_of_lt (Finset.mem_range.mp hiM)))
                    _ (hu_mem _ (Finset.mem_range.mp hiM).le)
                _ < (2 : ℝ) ^ (-k₀) := hk₀_bound
                _ ≤ (2 : ℝ) ^ (-(k₀ - 1)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have hlow : (2 : ℝ) ^ (-(k₀ + (L : ℤ) - 1)) < |g (u (i + 1)) - g (u i)| := by
              have h2L : (2 : ℝ) ^ (-k₀ + 1) < (2 : ℝ) ^ (L : ℤ) * minVal := by
                rw [mul_comm]; exact (inv_mul_lt_iff₀ hmin_pos).mp (by simpa using hL)
              have hpow_eq : (2 : ℝ) ^ (-(k₀ + (L : ℤ) - 1)) =
                  (2 : ℝ) ^ (-k₀ + 1) / (2 : ℝ) ^ (L : ℤ) := by
                rw [show -(k₀ + (L : ℤ) - 1) = (-k₀ + 1) - (L : ℤ) by ring,
                  zpow_sub₀ (by norm_num)]
              rw [hpow_eq, div_lt_iff₀ (zpow_pos (by norm_num) _),
                mul_comm _ ((2 : ℝ) ^ (L : ℤ))]
              exact h2L.trans_le
                (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi)
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
            have hex_k : ∃ m : ℕ, m < L ∧
                (2 : ℝ) ^ (-(k₀ + (m : ℤ))) ≤ |g (u (i + 1)) - g (u i)| ∧
                  |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k₀ + (m : ℤ) - 1)) := by
              by_contra! hno
              have hstep_up : ∀ t ≤ L,
                  |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k₀ + (t : ℤ) - 1)) := by
                intro t ht
                induction t with
                | zero => simpa using hi_lt
                | succ t' iht =>
                  have hprev := iht (Nat.le_of_succ_le ht)
                  have heq : -(k₀ + ((t' + 1 : ℕ) : ℤ) - 1) = -(k₀ + (t' : ℤ)) := by
                    push_cast; ring
                  rw [heq]
                  by_contra! hle
                  exact (hno t' (Nat.lt_of_succ_le ht) hle).not_gt hprev
              linarith [hstep_up L le_rfl]
            obtain ⟨m, hmL, hm1, hm2⟩ := hex_k
            refine ⟨k₀ + (m : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hm1, hm2⟩
          have hpart : ∑ i ∈ posIdx, |g (u (i + 1)) - g (u i)| ^ p ≤
              ∑ k ∈ shells,
                ∑ i ∈ posIdx.filter (fun i ↦
                  (2 : ℝ) ^ (-k) ≤ |g (u (i + 1)) - g (u i)| ∧
                    |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k - 1))),
                |g (u (i + 1)) - g (u i)| ^ p := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
                (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
              obtain ⟨k, hk, h1, h2⟩ := hcover i hi
              exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hi, h1, h2⟩⟩
            · intro k₁ _ k₂ _ hne
              refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
              have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
              by_contra hne'
              rcases lt_trichotomy k₁ k₂ with hlt12 | rfl | hgt12
              · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k₂ - 1) ≤ -k₁)
                linarith [h1.1, h2.2]
              · exact hne rfl
              · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k₁ - 1) ≤ -k₂)
                linarith [h2.1, h1.2]
          have hshell_bound : ∀ k ∈ shells,
              (∑ i ∈ posIdx.filter (fun i ↦
                  (2 : ℝ) ^ (-k) ≤ |g (u (i + 1)) - g (u i)| ∧
                    |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k - 1))),
                |g (u (i + 1)) - g (u i)| ^ p) ≤ C_geom * ratio ^ k := by
            intro k _
            let Bk := posIdx.filter fun i ↦
              (2 : ℝ) ^ (-k) ≤ |g (u (i + 1)) - g (u i)| ∧
                |g (u (i + 1)) - g (u i)| < (2 : ℝ) ^ (-(k - 1))
            have hsub_rk : Bk ⊆ (Finset.range M).filter fun i ↦
                (2 : ℝ) ^ (-k) ≤ |g (u (i + 1)) - g (u i)| := fun i hi ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,
                (Finset.mem_filter.mp hi).2.1⟩
            have hcard_le : Bk.card ≤ discretisedStepCount ((2 : ℝ) ^ (-(k + 1))) g := by
              have hdiv : (2 : ℝ) ^ (-k) / 2 = (2 : ℝ) ^ (-(k + 1)) := by
                rw [show -(k + 1) = -k - 1 by ring, zpow_sub₀ (by norm_num), zpow_one]
              rw [← hdiv]
              exact (Finset.card_le_card hsub_rk).trans
                (card_filter_le_discretisedStepCount_half hg
                  (zpow_pos (by norm_num) _) hu_mono hu_mem)
            have hrk1_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1)) := zpow_pos (by norm_num) _
            have hglob := hglobal ((2 : ℝ) ^ (-(k + 1))) hrk1_pos
            rw [discretisedPVariation_def, discretisedPVariationOn_def] at hglob
            have hpow_rel : ((2 : ℝ) ^ (-(k - 1))) ^ p =
                (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (-(k + 1))) ^ p := by
              have hsplit : (2 : ℝ) ^ (-(k - 1)) = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-(k + 1)) := by
                rw [← zpow_add₀ (by norm_num)]; congr 1; ring
              rw [hsplit, Real.mul_rpow (by positivity) hrk1_pos.le, ← Real.rpow_intCast,
                ← Real.rpow_mul (by norm_num)]
              norm_num
            have hdelta_rel : ((2 : ℝ) ^ (-(k + 1))) ^ δ = (2 : ℝ) ^ (-δ) * ratio ^ k := by
              rw [← Real.rpow_intCast ((2 : ℝ)) (-(k + 1)), ← Real.rpow_mul (by norm_num),
                show ((-(k + 1) : ℤ) : ℝ) * δ = -δ + (-δ) * (k : ℝ) by push_cast; ring,
                Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_intCast]
            calc ∑ i ∈ Bk, |g (u (i + 1)) - g (u i)| ^ p
                ≤ ∑ _i ∈ Bk, ((2 : ℝ) ^ (-(k - 1))) ^ p := Finset.sum_le_sum fun i hi ↦
                  Real.rpow_le_rpow (abs_nonneg _) (Finset.mem_filter.mp hi).2.2.le hp_pos.le
              _ = (Bk.card : ℝ) * ((2 : ℝ) ^ (-(k - 1))) ^ p := by simp
              _ ≤ (discretisedStepCount ((2 : ℝ) ^ (-(k + 1))) g : ℝ) *
                    ((2 : ℝ) ^ (-(k - 1))) ^ p :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
                    (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) p)
              _ = (2 : ℝ) ^ (2 * p) *
                    ((discretisedStepCount ((2 : ℝ) ^ (-(k + 1))) g : ℝ) *
                      ((2 : ℝ) ^ (-(k + 1))) ^ p) := by rw [hpow_rel]; ring
              _ ≤ (2 : ℝ) ^ (2 * p) * (C₁ * ((2 : ℝ) ^ (-(k + 1))) ^ δ) :=
                  mul_le_mul_of_nonneg_left hglob (Real.rpow_nonneg zero_le_two _)
              _ = C_geom * ratio ^ k := by
                  rw [hdelta_rel]; dsimp [C_geom]
                  rw [show 2 * p - δ = 2 * p + (-δ) by ring, Real.rpow_add (by norm_num)]; ring
          have hgeom_sum :
              ∑ k ∈ shells, C_geom * ratio ^ k ≤ C_geom * (ratio ^ k₀ / (1 - ratio)) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hreindex :
                ∑ k ∈ shells, ratio ^ k = ∑ m ∈ Finset.range L, ratio ^ (k₀ + (m : ℤ)) := by
              refine Finset.sum_bij (fun k _ ↦ (k - k₀).toNat)
                (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
                (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
                (fun m hm ↦ ⟨k₀ + (m : ℤ), Finset.mem_Ico.mpr
                  ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
                (fun k hk ↦ by rw [Finset.mem_Ico] at hk; congr 1; omega)
            rw [hreindex]
            have hterm_zpow :
                ∀ m ∈ Finset.range L, ratio ^ (k₀ + (m : ℤ)) = ratio ^ k₀ * ratio ^ m :=
              fun m _ ↦ by
                rw [zpow_add₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', zpow_natCast]
            rw [Finset.sum_congr rfl hterm_zpow, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (sum_le_hasSum (Finset.range L) (fun _ _ ↦ pow_nonneg hratio_nonneg _)
                (hasSum_geometric_of_lt_one hratio_nonneg hratio_lt1))
              (zpow_nonneg hratio_nonneg _)
          exact hpart.trans
            ((Finset.sum_le_sum hshell_bound).trans (hgeom_sum.trans (le_max_left _ _)))
      exact ENNReal.ofReal_ne_top (top_unique (hp₀_var ▸ hev_le))

/-- Equivalence with `variationIndex` from `HolderTimeChange`. -/
theorem upperVariationIndex_eq_variationIndex (f : C(UnitAddCircle, ℝ)) :
    upperVariationIndex f = variationIndex f := by
  rw [upperVariationIndex_eq_ePVariationIndex, variationIndex_def]
  simp only [circlePVariation_def]

end Papers.arxiv_2401_08479
