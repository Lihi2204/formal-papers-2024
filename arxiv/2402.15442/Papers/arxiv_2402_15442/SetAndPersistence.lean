module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cholaquidis, Emilien Joly,
   Leonardo Moreno, "GROS: A General Robust Aggregation Strategy", arXiv:2402.15442,
   https://arxiv.org/abs/2402.15442. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15442.Misspecification
public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import PaperLib.AlgebraicTopology.PersistentHomology.WassersteinDiagramSpace
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Tactic.FinCases

/-!
# General Robust Aggregation Strategy (GROS): Set Estimation and Diagrams (Sections 4.4–4.5)

This module formalizes Sections 4.4 (*Robust set estimation*) and 4.5
(*Robust persistent diagram*) of *GROS: A General Robust Aggregation
Strategy* in Lean with standard axioms, building on `Papers.arxiv-2402.15442.Misspecification`,
Mathlib's `TopologicalSpace.NonemptyCompacts` / `Metric.hausdorffDist`,
`AlgebraicTopology.Wasserstein1DiagramSpace`, and `AlgebraicTopology.PlanarDiagramSpace`:

- **Section 4.4 — Robust convex set estimation (`RChull`)**:
  - Compact convex hull constructors `compactConvexHull` and `sampleConvexHull` in
    `TopologicalSpace.NonemptyCompacts E` equipped with the Hausdorff metric
    `Metric.hausdorffDist`, proving `1`-Lipschitz continuity (`lipschitzWith_one_compactConvexHull`)
    and Borel measurability (`measurable_compactConvexHull`).
  - Sample-restricted GROS convex hull estimator `rChullEstimator` (`\eqref{eq:def_jstar}`),
    preserving convexity (`convex_rChullEstimator`), achieving `3 * t` deterministic Hausdorff
    stability (`hausdorffDist_rChullEstimator_le_three_mul`) and callback-free `6 * √(...)`
    sub-Gaussian Hausdorff concentration (`rChullEstimator_concentration`), and resisting extreme
    outliers that corrupt the full-sample convex hull
    (`rChullEstimator_vs_fullSampleConvexHull_outlier`,
    `rChullEstimator_sampleConvexHull_outlier`).
- **Section 4.5 — Robust persistent diagram (`RDgm`)**:
  - Sample-restricted GROS persistence diagram estimators on
    `AlgebraicTopology.Wasserstein1DiagramSpace` (`robustWassersteinDiagram`, under the
    Edelsbrunner--Harer 1-Wasserstein metric $W_1$) and on
    `AlgebraicTopology.PlanarDiagramSpace` (`robustPlanarDiagram`), establishing `3 * t`
    $W_1$-stability (`dist_robustWassersteinDiagram_le_three_mul`), `6 * t` planar bottleneck
    stability (`planarBottleneckDist_robustWassersteinDiagram_le_six_mul`), callback-free
    $W_1$ sub-Gaussian concentration (`robustWassersteinDiagram_concentration`), and explicit
    outlier resilience (`exists_robustWassersteinDiagram_outlier_resilience`,
    `exists_robustPlanarDiagram_outlier_resilience`).

## Main declarations

- `Papers.arxiv_2402_15442.compactConvexHull`,
  `Papers.arxiv_2402_15442.sampleConvexHull`,
  `Papers.arxiv_2402_15442.lipschitzWith_one_compactConvexHull`,
  `Papers.arxiv_2402_15442.measurable_compactConvexHull`,
  `Papers.arxiv_2402_15442.rChullEstimator`,
  `Papers.arxiv_2402_15442.convex_rChullEstimator`,
  `Papers.arxiv_2402_15442.hausdorffDist_rChullEstimator_le_three_mul`,
  `Papers.arxiv_2402_15442.rChullEstimator_concentration`,
  `Papers.arxiv_2402_15442.rChullEstimator_vs_fullSampleConvexHull_outlier`,
  `Papers.arxiv_2402_15442.rChullEstimator_sampleConvexHull_outlier`: compact convex hulls under
  Hausdorff distance, `RChull` convexity, `3 * t` stability, callback-free sub-Gaussian
  concentration, and outlier resilience vs. full-sample convex hull.
- `Papers.arxiv_2402_15442.robustWassersteinDiagram`,
  `Papers.arxiv_2402_15442.dist_robustWassersteinDiagram_le_three_mul`,
  `Papers.arxiv_2402_15442.planarBottleneckDist_robustWassersteinDiagram_le_six_mul`,
  `Papers.arxiv_2402_15442.robustWassersteinDiagram_concentration`,
  `Papers.arxiv_2402_15442.exists_robustWassersteinDiagram_outlier_resilience`,
  `Papers.arxiv_2402_15442.robustPlanarDiagram`,
  `Papers.arxiv_2402_15442.dist_robustPlanarDiagram_le_three_mul`,
  `Papers.arxiv_2402_15442.exists_robustPlanarDiagram_outlier_resilience`: sample-restricted
  GROS persistence diagram estimators under $W_1$ and bottleneck metrics, stability, concentration,
  and outlier resilience.

## Source correspondence

From `manuscript.tex` (Sections 4.4 and 4.5, lines 480–567):

- Sample-restricted GROS convex hull estimator `RChull` under Hausdorff distance (lines 488–505):
  `compactConvexHull`, `sampleConvexHull`, `lipschitzWith_one_compactConvexHull`,
  `measurable_compactConvexHull`, `rChullEstimator`, `convex_rChullEstimator`,
  `hausdorffDist_rChullEstimator_le_three_mul`, `rChullEstimator_concentration`,
  `rChullEstimator_vs_fullSampleConvexHull_outlier`, `rChullEstimator_sampleConvexHull_outlier`.
- Sample-restricted GROS persistent diagram `RDgm` under 1-Wasserstein distance (lines 514–567):
  `robustWassersteinDiagram`, `dist_robustWassersteinDiagram_le_three_mul`,
  `planarBottleneckDist_robustWassersteinDiagram_le_six_mul`,
  `robustWassersteinDiagram_concentration`, `exists_robustWassersteinDiagram_outlier_resilience`,
  `robustPlanarDiagram`, `dist_robustPlanarDiagram_le_three_mul`,
  `exists_robustPlanarDiagram_outlier_resilience`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_15442

/-! ### 1. Robust Convex Set Estimation (`RChull`) under Hausdorff Distance (Section 4.4) -/

section RobustSetEstimation

/-- Nonempty compact convex hull `convexHull ℝ (S : Set E)` bundled in
`TopologicalSpace.NonemptyCompacts E` (carrying Mathlib's Hausdorff metric). -/
noncomputable def compactConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (hS : S.Nonempty) : TopologicalSpace.NonemptyCompacts E where
  carrier := convexHull ℝ (S : Set E)
  isCompact' := S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  nonempty' := hS.to_set.convexHull

@[simp, grind =]
lemma coe_compactConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (hS : S.Nonempty) :
    ((compactConvexHull S hS : TopologicalSpace.NonemptyCompacts E) : Set E) =
      convexHull ℝ (S : Set E) := rfl

lemma convex_compactConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (hS : S.Nonempty) :
    Convex ℝ ((compactConvexHull S hS : TopologicalSpace.NonemptyCompacts E) : Set E) :=
  convex_convexHull ℝ (S : Set E)

/-- Nonempty compact convex hull of a nonempty finite sample tuple `x : Fin (ℓ + 1) → E`
bundled in `TopologicalSpace.NonemptyCompacts E`. -/
noncomputable def sampleConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℕ} (x : Fin (ℓ + 1) → E) : TopologicalSpace.NonemptyCompacts E := by
  classical
  exact compactConvexHull (Finset.univ.image x) (Finset.univ_nonempty.image x)

@[simp, grind =]
lemma coe_sampleConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℕ} (x : Fin (ℓ + 1) → E) :
    ((sampleConvexHull x : TopologicalSpace.NonemptyCompacts E) : Set E) =
      convexHull ℝ (Set.range x) := by
  classical
  simp [sampleConvexHull]

/-- Taking the compact convex hull of a nonempty finite sample tuple `x : Fin (ℓ + 1) → E` is
`1`-Lipschitz from `(Fin (ℓ + 1) → E)` with the `L^∞` product metric to
`TopologicalSpace.NonemptyCompacts E` equipped with the Hausdorff metric. -/
theorem lipschitzWith_one_compactConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : ℕ) :
    LipschitzWith 1 (sampleConvexHull : (Fin (ℓ + 1) → E) →
      TopologicalSpace.NonemptyCompacts E) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq,
    coe_sampleConvexHull, coe_sampleConvexHull]
  have hmem_le : ∀ (u v : Fin (ℓ + 1) → E),
      ∀ p ∈ convexHull ℝ (Set.range u),
        ∃ q ∈ convexHull ℝ (Set.range v), dist p q ≤ dist u v := by
    intro u v p hp
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
    choose k hk using fun i ↦ Set.mem_range.mp (hz i)
    refine ⟨∑ i : ι, w i • v (k i),
      mem_convexHull_of_exists_fintype w (fun i ↦ v (k i)) hw₀ hw₁
        (fun i ↦ Set.mem_range_self (k i)) rfl, ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : ι, (w i • z i - w i • v (k i))‖
          ≤ ∑ i : ι, ‖w i • z i - w i • v (k i)‖ := norm_sum_le _ _
      _ = ∑ i : ι, w i * dist (u (k i)) (v (k i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hk i, ← smul_sub, norm_smul, Real.norm_of_nonneg (hw₀ i), dist_eq_norm]
      _ ≤ ∑ i : ι, w i * dist u v := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v (k i)) (hw₀ i)
      _ = (∑ i : ι, w i) * dist u v := (Finset.sum_mul _ _ _).symm
      _ = dist u v := by rw [hw₁, one_mul]
  exact Metric.hausdorffDist_le_of_mem_dist dist_nonneg
    (fun p hp ↦ hmem_le x y p hp)
    (fun q hq ↦ by
      obtain ⟨p, hp, hqp⟩ := hmem_le y x q hq
      exact ⟨p, hp, by rw [dist_comm x y]; exact hqp⟩)

/-- Borel measurability of `sampleConvexHull` into `borel (TopologicalSpace.NonemptyCompacts E)`
when `E` is a second-countable Borel real normed space. -/
theorem measurable_compactConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (ℓ : ℕ) :
    @Measurable _ _ _ (borel (TopologicalSpace.NonemptyCompacts E))
      (sampleConvexHull : (Fin (ℓ + 1) → E) → TopologicalSpace.NonemptyCompacts E) := by
  rw [BorelSpace.measurable_eq (α := Fin (ℓ + 1) → E)]
  exact (lipschitzWith_one_compactConvexHull ℓ).continuous.borel_measurable

/-- **`RChull` estimator (`line 492`)**: sample-restricted GROS selector (`\eqref{eq:def_jstar}`)
applied to `K` nonempty compact sets `H_grp : Fin K → NonemptyCompacts E` under the Hausdorff
metric `Metric.hausdorffDist`. -/
noncomputable def rChullEstimator {E : Type*} [MetricSpace E] {K : ℕ} [NeZero K]
    (H_grp : Fin K → TopologicalSpace.NonemptyCompacts E) :
    TopologicalSpace.NonemptyCompacts E :=
  grosSampleEstimator H_grp

@[simp, grind =]
lemma rChullEstimator_apply {E : Type*} [MetricSpace E] {K : ℕ} [NeZero K]
    (H_grp : Fin K → TopologicalSpace.NonemptyCompacts E) :
    rChullEstimator H_grp = grosSampleEstimator H_grp := rfl

/-- Because `rChullEstimator` selects one of the `K` candidate sets `H_grp j`, whenever every
subgroup set is convex, `rChullEstimator H_grp` is automatically convex. -/
theorem convex_rChullEstimator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} [NeZero K] {H_grp : Fin K → TopologicalSpace.NonemptyCompacts E}
    (hconv : ∀ j : Fin K, Convex ℝ ((H_grp j : TopologicalSpace.NonemptyCompacts E) : Set E)) :
    Convex ℝ ((rChullEstimator H_grp : TopologicalSpace.NonemptyCompacts E) : Set E) := by
  obtain ⟨j, hj⟩ := grosSampleEstimator_mem_range H_grp
  rw [rChullEstimator_apply, ← hj]
  exact hconv j

/-- **Deterministic `3 * t` Hausdorff stability of `rChullEstimator` (`Section 4.4`)**:
if more than `K / 2` subgroup sets lie within Hausdorff distance `t` of a compact target set `C`,
then `Metric.hausdorffDist (rChullEstimator H_grp) C ≤ 3 * t`. -/
theorem hausdorffDist_rChullEstimator_le_three_mul {E : Type*} [MetricSpace E]
    {K : ℕ} [NeZero K] (H_grp : Fin K → TopologicalSpace.NonemptyCompacts E)
    (C : TopologicalSpace.NonemptyCompacts E) {t : ℝ} {I : Finset (Fin K)}
    (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, Metric.hausdorffDist (H_grp j : Set E) (C : Set E) ≤ t) :
    Metric.hausdorffDist (rChullEstimator H_grp : Set E) (C : Set E) ≤ 3 * t := by
  rw [rChullEstimator_apply, ← TopologicalSpace.NonemptyCompacts.dist_eq]
  refine dist_le_three_mul_of_isGrosSampleMinimizer
    (isGrosSampleMinimizer_grosSampleIndex H_grp) hI fun j hj ↦ ?_
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  exact ht j hj

/-- **Sub-Gaussian Hausdorff concentration of `rChullEstimator` (`Section 4.4`)**:
for `K = ⌈8 log(δ⁻¹)⌉` independent blocks of size `ℓ + 1`, the sample-restricted GROS convex hull
estimator `RChull` satisfies `P(d_H(RChull, C) > 6 √(𝔼 d_H(conv(X^{(1)}), C)²)) ≤ δ`. -/
theorem rChullEstimator_concentration {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ}
    {X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * (ℓ + 1)) → Ω → E}
    {C : TopologicalSpace.NonemptyCompacts E}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt₀ : Integrable (fun ω ↦
      Metric.hausdorffDist
        (sampleConvexHull (sampleBlock (fun i ↦ X i ω)
          ⟨0, Nat.ceil_pos.mpr
            (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))⟩) :
          Set E)
        (C : Set E) ^ 2) P) :
    let hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
    P.real {ω |
      6 * Real.sqrt (∫ ω',
        Metric.hausdorffDist
          (sampleConvexHull (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩) : Set E)
          (C : Set E) ^ 2 ∂P) <
        Metric.hausdorffDist
          (rChullEstimator (fun j ↦
            sampleConvexHull (sampleBlock (fun i ↦ X i ω) j)) : Set E)
          (C : Set E)} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  let mComp : MeasurableSpace (TopologicalSpace.NonemptyCompacts E) :=
    borel (TopologicalSpace.NonemptyCompacts E)
  have _ : @OpensMeasurableSpace (TopologicalSpace.NonemptyCompacts E) _ mComp := ⟨le_rfl⟩
  have hInt₀' : Integrable (fun ω ↦
      dist (sampleConvexHull (sampleBlock (fun i ↦ X i ω) ⟨0, hK_pos⟩)) C ^ 2) P := by
    simpa only [TopologicalSpace.NonemptyCompacts.dist_eq] using hInt₀
  have hconc := @gros_practical_concentration_theoretical Ω _ P _ E
    (TopologicalSpace.NonemptyCompacts E) _ _ mComp ⟨le_rfl⟩ δ hδ (ℓ + 1) X
    (sampleConvexHull (E := E) (ℓ := ℓ)) C
    (fun ω ↦ grosSampleIndex (fun j ↦ sampleConvexHull (sampleBlock (fun i ↦ X i ω) j)))
    hIndep hIdent hMeas (measurable_compactConvexHull ℓ) hInt₀'
    (fun ω ↦ isGrosSampleMinimizer_grosSampleIndex _)
  simpa only [TopologicalSpace.NonemptyCompacts.dist_eq, rChullEstimator_apply,
    grosSampleEstimator_apply] using hconc

/-- **Outlier resilience of `RChull` vs. full-sample convex hull `Chull` (`lines 488–505`)**:
suppose `K` subgroup hulls `H_grp` have a strict majority `I` (`K / 2 < I.card`) at Hausdorff
distance at most `t` from `Metric.closedBall (0 : E) 1`, while a compact set `H_full` contains
an outlier `z`. Then:
1. `rChullEstimator H_grp` has Hausdorff distance `≤ 3 * t` from `Metric.closedBall (0 : E) 1`.
2. `H_full` has Hausdorff distance at least `‖z‖ - 1` from `Metric.closedBall (0 : E) 1`. -/
theorem rChullEstimator_vs_fullSampleConvexHull_outlier {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {K : ℕ} [NeZero K]
    (H_grp : Fin K → TopologicalSpace.NonemptyCompacts E)
    {I : Finset (Fin K)} (hI : K / 2 < I.card) {t : ℝ}
    (ht : ∀ j ∈ I,
      Metric.hausdorffDist (H_grp j : Set E) (Metric.closedBall (0 : E) 1) ≤ t)
    (H_full : TopologicalSpace.NonemptyCompacts E) {z : E} (hz : z ∈ (H_full : Set E)) :
    let B : TopologicalSpace.NonemptyCompacts E :=
      { carrier := Metric.closedBall (0 : E) 1
        isCompact' := isCompact_closedBall (0 : E) 1
        nonempty' := Metric.nonempty_closedBall.mpr zero_le_one }
    Metric.hausdorffDist (rChullEstimator H_grp : Set E) (B : Set E) ≤ 3 * t ∧
      ‖z‖ - 1 ≤ Metric.hausdorffDist (H_full : Set E) (B : Set E) := by
  let B : TopologicalSpace.NonemptyCompacts E :=
    { carrier := Metric.closedBall (0 : E) 1
      isCompact' := isCompact_closedBall (0 : E) 1
      nonempty' := Metric.nonempty_closedBall.mpr zero_le_one }
  have h1 : Metric.hausdorffDist (rChullEstimator H_grp : Set E) (B : Set E) ≤ 3 * t :=
    hausdorffDist_rChullEstimator_le_three_mul H_grp B hI ht
  have hinf_ge : ‖z‖ - 1 ≤ Metric.infDist z (Metric.closedBall (0 : E) 1) := by
    refine (Metric.le_infDist (Metric.nonempty_closedBall.mpr zero_le_one)).mpr fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [dist_eq_norm]
    have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
      calc ‖z‖ = ‖(z - y) + y‖ := by abel_nf
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
    linarith
  have hed : Metric.hausdorffEDist (H_full : Set E) (B : Set E) ≠ ∞ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded H_full.nonempty B.nonempty
      H_full.isCompact.isBounded B.isCompact.isBounded
  have h2 : ‖z‖ - 1 ≤ Metric.hausdorffDist (H_full : Set E) (B : Set E) :=
    hinf_ge.trans (Metric.infDist_le_hausdorffDist_of_mem hz hed)
  exact ⟨h1, h2⟩

/-- **Concrete sample-level outlier resilience of `RChull` vs. full-sample convex hull**:
for a dataset `x : Fin (K * (ℓ + 1)) → E` split into `K` blocks of size `ℓ + 1`, if strictly
more than `K / 2` block convex hulls lie within Hausdorff distance `t` of the unit ball
`Metric.closedBall (0 : E) 1` and some observation `x i₀` is an outlier, then:
1. `rChullEstimator (fun j ↦ sampleConvexHull (sampleBlock x j))` stays within Hausdorff
   distance `3 * t` of `Metric.closedBall (0 : E) 1`.
2. The full-sample convex hull `compactConvexHull (Finset.univ.image x) _` has Hausdorff distance
   at least `‖x i₀‖ - 1` from `Metric.closedBall (0 : E) 1`. -/
theorem rChullEstimator_sampleConvexHull_outlier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [DecidableEq E] {K ℓ : ℕ} [NeZero K]
    (x : Fin (K * (ℓ + 1)) → E)
    {I : Finset (Fin K)} (hI : K / 2 < I.card) {t : ℝ}
    (ht : ∀ j ∈ I,
      Metric.hausdorffDist (sampleConvexHull (sampleBlock x j) : Set E)
        (Metric.closedBall (0 : E) 1) ≤ t)
    (i₀ : Fin (K * (ℓ + 1))) :
    let B : TopologicalSpace.NonemptyCompacts E :=
      { carrier := Metric.closedBall (0 : E) 1
        isCompact' := isCompact_closedBall (0 : E) 1
        nonempty' := Metric.nonempty_closedBall.mpr zero_le_one }
    Metric.hausdorffDist
        (rChullEstimator (fun j ↦ sampleConvexHull (sampleBlock x j)) : Set E)
        (B : Set E) ≤ 3 * t ∧
      ‖x i₀‖ - 1 ≤
        Metric.hausdorffDist
          (compactConvexHull (Finset.univ.image x) (Finset.univ_nonempty.image x) : Set E)
          (B : Set E) := by
  have hz : x i₀ ∈
      (compactConvexHull (Finset.univ.image x) (Finset.univ_nonempty.image x) : Set E) := by
    rw [coe_compactConvexHull]
    exact subset_convexHull ℝ (Finset.univ.image x : Set E)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i₀)))
  exact rChullEstimator_vs_fullSampleConvexHull_outlier
    (fun j ↦ sampleConvexHull (sampleBlock x j)) hI ht
    (compactConvexHull (Finset.univ.image x) (Finset.univ_nonempty.image x)) hz

end RobustSetEstimation

/-! ### 2. Robust Persistent Diagram (`RDgm`) under $W_1$ and Bottleneck Metrics (Section 4.5) -/

section RobustPersistenceDiagram

/-- **Robust Wasserstein Persistence Diagram estimator (`RDgm`, line 519)**:
sample-restricted GROS selector (`\eqref{eq:def_jstar}`) applied to `K` persistence diagrams in
`AlgebraicTopology.Wasserstein1DiagramSpace` under the Edelsbrunner--Harer 1-Wasserstein metric
$W_1$ (`Edelsbrunner & Harer 2022, p. 202`). -/
noncomputable def robustWassersteinDiagram {K : ℕ} [NeZero K]
    (D_grp : Fin K → AlgebraicTopology.Wasserstein1DiagramSpace) :
    AlgebraicTopology.Wasserstein1DiagramSpace :=
  grosSampleEstimator D_grp

@[simp, grind =]
lemma robustWassersteinDiagram_apply {K : ℕ} [NeZero K]
    (D_grp : Fin K → AlgebraicTopology.Wasserstein1DiagramSpace) :
    robustWassersteinDiagram D_grp = grosSampleEstimator D_grp := rfl

/-- **Deterministic `3 * t` 1-Wasserstein robustness of `robustWassersteinDiagram`**:
if strictly more than `K / 2` subgroup diagrams lie within $W_1$ distance `t` of a target
diagram `D₀`, then `dist (robustWassersteinDiagram D_grp) D₀ ≤ 3 * t`. -/
theorem dist_robustWassersteinDiagram_le_three_mul {K : ℕ} [NeZero K]
    (D_grp : Fin K → AlgebraicTopology.Wasserstein1DiagramSpace)
    (D₀ : AlgebraicTopology.Wasserstein1DiagramSpace) {t : ℝ} {I : Finset (Fin K)}
    (hI : K / 2 < I.card) (ht : ∀ j ∈ I, dist (D_grp j) D₀ ≤ t) :
    dist (robustWassersteinDiagram D_grp) D₀ ≤ 3 * t :=
  dist_le_three_mul_of_isGrosSampleMinimizer (isGrosSampleMinimizer_grosSampleIndex D_grp) hI ht

/-- **Planar bottleneck stability corollary (`6 * t`) for `robustWassersteinDiagram`**:
if strictly more than `K / 2` subgroup diagrams `D_grp j` have $1$-Wasserstein distance at
most `t` from `D₀`, then the selected diagram `D_grp j*` satisfies
`planarBottleneckDist (D_grp j*) D₀ ≤ 6 * t`. -/
theorem planarBottleneckDist_robustWassersteinDiagram_le_six_mul {ι ι₀ : Type*}
    [Fintype ι] [Fintype ι₀] {K : ℕ} [NeZero K]
    (D_grp : Fin K → ι → ℝ × ℝ) (D₀ : ι₀ → ℝ × ℝ) {t : ℝ} {I : Finset (Fin K)}
    (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, AlgebraicTopology.wasserstein1DiagramDist (D_grp j) D₀ ≤ t) :
    let j_star : Fin K :=
      grosSampleIndex (fun j ↦ AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (D_grp j))
    AlgebraicTopology.planarBottleneckDist (D_grp j_star) D₀ ≤ 6 * t := by
  dsimp only
  set D_space : Fin K → AlgebraicTopology.Wasserstein1DiagramSpace :=
    fun j ↦ AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (D_grp j)
  have hw1 : dist (robustWassersteinDiagram D_space)
      (AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily D₀) ≤ 3 * t :=
    dist_robustWassersteinDiagram_le_three_mul D_space
      (AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily D₀) hI fun j hj ↦ by
        rw [AlgebraicTopology.Wasserstein1DiagramSpace.dist_ofFamily]
        exact ht j hj
  have hw1' : AlgebraicTopology.wasserstein1DiagramDist (D_grp (grosSampleIndex D_space)) D₀ ≤
      3 * t := by
    rw [← AlgebraicTopology.Wasserstein1DiagramSpace.dist_ofFamily]
    exact hw1
  exact (AlgebraicTopology.planarBottleneckDist_le_two_mul_wasserstein1DiagramDist _ _).trans
    (by linarith)

/-- **Callback-free sub-Gaussian $W_1$-concentration of `robustWassersteinDiagram`
(`Section 4.5`)**: given any measurable finite-diagram extractor
`dgmPts : (Fin ℓ → 𝒳) → (Fin m → ℝ × ℝ)`, composing with
`AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily` yields a Borel-measurable diagram estimator
satisfying `P(W₁(RDgm, D₀) > 6 √(𝔼 W₁(D₁, D₀)²)) ≤ δ`. -/
theorem robustWassersteinDiagram_concentration {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ m : ℕ}
    {X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → 𝒳}
    {dgmPts : (Fin ℓ → 𝒳) → (Fin m → ℝ × ℝ)}
    {D₀ : AlgebraicTopology.Wasserstein1DiagramSpace}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hDgmMeas : Measurable dgmPts)
    (hInt₀ : Integrable (fun ω ↦
      dist (AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily
        (dgmPts (sampleBlock (fun i ↦ X i ω)
          ⟨0, Nat.ceil_pos.mpr
            (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))⟩)))
        D₀ ^ 2) P) :
    let hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
    P.real {ω |
      6 * Real.sqrt (∫ ω',
        dist (AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily
          (dgmPts (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩))) D₀ ^ 2 ∂P) <
        dist (robustWassersteinDiagram
          (fun j ↦ AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily
            (dgmPts (sampleBlock (fun i ↦ X i ω) j)))) D₀} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  have hofFam :
      Measurable (AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily :
        (Fin m → ℝ × ℝ) → AlgebraicTopology.Wasserstein1DiagramSpace) :=
    (AlgebraicTopology.Wasserstein1DiagramSpace.lipschitzWith_ofFamily
      (ι := Fin m)).continuous.measurable
  have hEstMeas :
      Measurable (fun x : Fin ℓ → 𝒳 ↦
        AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (dgmPts x)) :=
    hofFam.comp hDgmMeas
  have hconc := gros_practical_concentration_theoretical
    (j_star := fun ω ↦ grosSampleIndex
      (fun j ↦ AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily
        (dgmPts (sampleBlock (fun i ↦ X i ω) j))))
    hδ hIndep hIdent hMeas hEstMeas hInt₀
    (fun ω ↦ isGrosSampleMinimizer_grosSampleIndex _)
  simpa only [robustWassersteinDiagram_apply, grosSampleEstimator_apply] using hconc

/-- **Concrete $W_1$ outlier resilience of `robustWassersteinDiagram` (`Section 4.5`, $K = 6$)**:
when `4` out of `6` subgroups recover a baseline topological feature `(0, 1)` while `2` outlier
subgroups contain a spurious outlier point `(0, 100)`, `robustWassersteinDiagram D_grp` recovers
`D_base` identically (`dist = 0`), whereas `dist D_out D_base = 101 / 2` (`= 50.5`). -/
theorem exists_robustWassersteinDiagram_outlier_resilience :
    let D_base : AlgebraicTopology.Wasserstein1DiagramSpace :=
      AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 1))
    let D_out : AlgebraicTopology.Wasserstein1DiagramSpace :=
      AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 100))
    let D_grp : Fin 6 → AlgebraicTopology.Wasserstein1DiagramSpace :=
      ![D_base, D_base, D_base, D_base, D_out, D_out]
    robustWassersteinDiagram D_grp = D_base ∧ dist D_out D_base = 101 / 2 := by
  let D_base : AlgebraicTopology.Wasserstein1DiagramSpace :=
    AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 1))
  let D_out : AlgebraicTopology.Wasserstein1DiagramSpace :=
    AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 100))
  let D_grp : Fin 6 → AlgebraicTopology.Wasserstein1DiagramSpace :=
    ![D_base, D_base, D_base, D_base, D_out, D_out]
  have hrec : robustWassersteinDiagram D_grp = D_base := by
    have hle := dist_robustWassersteinDiagram_le_three_mul D_grp D_base
      (I := ({0, 1, 2, 3} : Finset (Fin 6))) (t := 0) (by decide) fun j hj ↦ by
        fin_cases j <;> simp [D_grp] at hj ⊢
    rw [mul_zero] at hle
    exact dist_le_zero.mp hle
  have hdist_out : dist D_out D_base = 101 / 2 := by
    dsimp only [D_out, D_base]
    rw [AlgebraicTopology.Wasserstein1DiagramSpace.dist_ofFamily]
    have hd_diag_out :
        dist ((0 : ℝ), (100 : ℝ)) (AlgebraicTopology.diagonalProj ((0 : ℝ), (100 : ℝ))) = 50 := by
      rw [AlgebraicTopology.dist_diagonalProj]; norm_num
    have hd_diag_base :
        dist ((0 : ℝ), (1 : ℝ)) (AlgebraicTopology.diagonalProj ((0 : ℝ), (1 : ℝ))) = 1 / 2 := by
      rw [AlgebraicTopology.dist_diagonalProj]; norm_num
    have hd_pair : dist ((0 : ℝ), (100 : ℝ)) ((0 : ℝ), (1 : ℝ)) = 99 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
    refine le_antisymm ?_ ?_
    · refine (AlgebraicTopology.wasserstein1DiagramDist_le_wasserstein1MatchingCost _ _
        (⊥ : Fin 1 ≃. Fin 1)).trans_eq ?_
      rw [AlgebraicTopology.wasserstein1MatchingCost_bot, Fin.sum_univ_one, Fin.sum_univ_one,
        hd_diag_out, hd_diag_base]
      norm_num
    · rw [AlgebraicTopology.le_wasserstein1DiagramDist_iff]
      intro m
      rw [AlgebraicTopology.wasserstein1MatchingCost_def, Fin.sum_univ_one, Fin.sum_univ_one]
      rcases hm0 : m 0 with _ | j0
      · have hs0 : m.symm 0 = none := by
          rcases hs : m.symm 0 with _ | i
          · rfl
          · have hmi := (m.eq_some_iff).mp hs
            fin_cases i; simp [hm0] at hmi
        simp [hs0, hd_diag_out, hd_diag_base]
        norm_num
      · fin_cases j0
        have hs0 : m.symm 0 = some 0 := (m.eq_some_iff).mpr hm0
        simp [hs0, hd_pair]
        norm_num
  exact ⟨hrec, hdist_out⟩

/-- Sample-restricted GROS persistence diagram estimator in the quotient persistence diagram
metric space `AlgebraicTopology.PlanarDiagramSpace`. -/
noncomputable def robustPlanarDiagram {K : ℕ} [NeZero K]
    (D_grp : Fin K → AlgebraicTopology.PlanarDiagramSpace) :
    AlgebraicTopology.PlanarDiagramSpace :=
  grosSampleEstimator D_grp

@[simp, grind =]
lemma robustPlanarDiagram_apply {K : ℕ} [NeZero K]
    (D_grp : Fin K → AlgebraicTopology.PlanarDiagramSpace) :
    robustPlanarDiagram D_grp = grosSampleEstimator D_grp := rfl

/-- Deterministic `3 * t` stability of `robustPlanarDiagram` in
`AlgebraicTopology.PlanarDiagramSpace`. -/
theorem dist_robustPlanarDiagram_le_three_mul {K : ℕ} [NeZero K]
    (D_grp : Fin K → AlgebraicTopology.PlanarDiagramSpace)
    (D₀ : AlgebraicTopology.PlanarDiagramSpace) {t : ℝ} {I : Finset (Fin K)}
    (hI : K / 2 < I.card) (ht : ∀ j ∈ I, dist (D_grp j) D₀ ≤ t) :
    dist (robustPlanarDiagram D_grp) D₀ ≤ 3 * t :=
  dist_le_three_mul_of_isGrosSampleMinimizer (isGrosSampleMinimizer_grosSampleIndex D_grp) hI ht

/-- **Concrete outlier resilience of `robustPlanarDiagram` (`Section 4.5`, $K = 6$)**:
when `4` out of `6` subgroups recover a baseline topological feature `(0, 1)` (modeling the
$1$-cycle of $S^1$) while `2` outlier subgroups contain a spurious outlier point `(0, 100)`,
`robustPlanarDiagram D_grp` recovers the baseline diagram `(0, 1)` with distance `0`. -/
theorem exists_robustPlanarDiagram_outlier_resilience :
    let D_base : AlgebraicTopology.PlanarDiagramSpace :=
      AlgebraicTopology.PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 1))
    let D_out : AlgebraicTopology.PlanarDiagramSpace :=
      AlgebraicTopology.PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 100))
    let D_grp : Fin 6 → AlgebraicTopology.PlanarDiagramSpace :=
      ![D_base, D_base, D_base, D_base, D_out, D_out]
    robustPlanarDiagram D_grp = D_base := by
  let D_base : AlgebraicTopology.PlanarDiagramSpace :=
    AlgebraicTopology.PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 1))
  let D_out : AlgebraicTopology.PlanarDiagramSpace :=
    AlgebraicTopology.PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 100))
  let D_grp : Fin 6 → AlgebraicTopology.PlanarDiagramSpace :=
    ![D_base, D_base, D_base, D_base, D_out, D_out]
  have hle := dist_robustPlanarDiagram_le_three_mul D_grp D_base
    (I := ({0, 1, 2, 3} : Finset (Fin 6))) (t := 0) (by decide) fun j hj ↦ by
      fin_cases j <;> simp [D_grp] at hj ⊢
  rw [mul_zero] at hle
  exact dist_le_zero.mp hle

end RobustPersistenceDiagram

end Papers.arxiv_2402_15442
