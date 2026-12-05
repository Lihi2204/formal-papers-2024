module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Fejér Monotonicity, Weak-to-Strong Convergence Criteria, and Relative-Ball Cauchy Geometry

Formalization of the Fejér-monotonicity convergence theory and consecutive-step geometry for
G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho,
*A Refined Proximal Algorithm for Nonconvex Multiobjective Optimization in Hilbert Spaces*,
`arXiv:2403.09922v1` (https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 4.2 (`main.tex` lines 579–638).

This module characterizes `Metric.IsFejerMonotone` via `‖y (k + 1) - u‖ ≤ ‖y k - u‖`, proves norm
boundedness and the three repaired convergence regimes for Fejér-monotone sequences (strong cluster
point in `U`, Opial weak convergence when every weak cluster point lies in `U`, and
finite-dimensional strong convergence from a single weak cluster point in `U`), constructs concrete
`ℓ²(ℕ, ℝ)` counterexamples showing sharpness of these hypotheses and of consecutive-step decay
under weak convergence, and proves telescoping squared-step summability together with the
relative-ball Fejér strong convergence theorem in complete real inner product spaces.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Norm characterization, boundedness, and repaired Fejér convergence**:
  `isFejerMonotone_iff_norm_sub_le`, `norm_sub_le_of_isFejerMonotone`,
  `exists_forall_norm_le_of_isFejerMonotone`,
  `isBounded_range_and_exists_norm_le_of_isFejerMonotone`,
  `tendsto_of_tendsto_subseq_of_isFejerMonotone`,
  `tendsto_of_exists_strictMono_tendsto_of_isFejerMonotone`,
  `tendsto_of_clusterPt_of_isFejerMonotone`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_clusterPt`,
  `tendsto_of_clusterPt_toWeakSpace_of_isFejerMonotone`,
  `tendsto_of_tendsto_subseq_toWeakSpace_of_isFejerMonotone`,
  `tendsto_of_exists_strictMono_tendsto_toWeakSpace_of_isFejerMonotone`.
- **Telescoping consecutive-step vanishing and relative-ball strong convergence**:
  `isFejerMonotone_of_norm_sub_succ_sq_le`, `summable_norm_sub_succ_sq_of_le_sub_sq`,
  `tendsto_norm_sub_succ_zero_of_le_sub_sq`,
  `summable_and_tendsto_norm_sub_succ_zero_of_le_sub_sq`,
  `cauchySeq_of_inter_ball_subset_of_isFejerMonotone`,
  `exists_tendsto_of_inter_ball_subset_of_isFejerMonotone`,
  `exists_tendsto_of_exists_inter_ball_subset_of_isFejerMonotone`,
  `tendsto_of_inter_ball_subset_toWeakSpace_of_isFejerMonotone`,
  `tendsto_of_exists_inter_ball_subset_toWeakSpace_of_isFejerMonotone`.
- **Counterexamples in `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`)**:
  `tendsto_toWeakSpace_single_two`, `isFejerMonotone_singleton_zero_single_two`,
  `not_tendsto_single_two_zero`, `not_tendsto_norm_sub_succ_single_two_zero`,
  `fejerMonotone_single_two_counterexample`, `alternatingSingle`,
  `isFejerMonotone_singleton_zero_alternatingSingle`,
  `tendsto_toWeakSpace_alternatingSingle_two_mul`,
  `clusterPt_toWeakSpace_zero_alternatingSingle`,
  `not_tendsto_toWeakSpace_alternatingSingle_zero`, `not_tendsto_alternatingSingle_zero`,
  `fejerMonotone_alternatingSingle_counterexample`,
  `exists_fejerMonotone_clusterPt_toWeakSpace_not_tendsto`.

## Source correspondence

- `main.tex` lines 579–588 (`\label{fejer}`, Proposition 5):
  `isFejerMonotone_iff_norm_sub_le`, `exists_forall_norm_le_of_isFejerMonotone`,
  `isBounded_range_and_exists_norm_le_of_isFejerMonotone`,
  `tendsto_of_clusterPt_of_isFejerMonotone`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_clusterPt`,
  `tendsto_of_clusterPt_toWeakSpace_of_isFejerMonotone`.
- `main.tex` lines 622–636 (Section 4.2, Steps 1 and 4):
  `summable_norm_sub_succ_sq_of_le_sub_sq`, `tendsto_norm_sub_succ_zero_of_le_sub_sq`,
  `isFejerMonotone_of_norm_sub_succ_sq_le`,
  `exists_tendsto_of_inter_ball_subset_of_isFejerMonotone`,
  `tendsto_of_inter_ball_subset_toWeakSpace_of_isFejerMonotone`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Set Topology
open scoped ENNReal InnerProductSpace

private lemma clusterPt_of_strictMono_tendsto {X : Type*} [TopologicalSpace X]
    {y : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (y ∘ φ) atTop (𝓝 x)) :
    ClusterPt x (map y atTop) := by
  have hcl : ClusterPt x (map (y ∘ φ) atTop) := ClusterPt.of_le_nhds hlim
  rw [← Filter.map_map] at hcl
  exact hcl.mono (map_mono hφ.tendsto_atTop)

section NormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H]

/-- Norm characterization of `Metric.IsFejerMonotone`: `y` is Fejér monotone with respect to `U` if
and only if `‖y (k + 1) - u‖ ≤ ‖y k - u‖` for all `k : ℕ` and `u ∈ U`. -/
theorem isFejerMonotone_iff_norm_sub_le {U : Set H} {y : ℕ → H} :
    Metric.IsFejerMonotone U y ↔ ∀ k, ∀ u ∈ U, ‖y (k + 1) - u‖ ≤ ‖y k - u‖ := by
  simp only [Metric.isFejerMonotone_iff, dist_eq_norm]
  exact ⟨fun h k u hu ↦ h u hu k, fun h u hu k ↦ h k u hu⟩

/-- Multi-step norm non-expansion: if `y` is Fejér monotone to `U`, `u ∈ U`, and `k ≤ m`, then
`‖y m - u‖ ≤ ‖y k - u‖`. -/
theorem norm_sub_le_of_isFejerMonotone {U : Set H} {y : ℕ → H}
    (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U) {k m : ℕ} (hkm : k ≤ m) :
    ‖y m - u‖ ≤ ‖y k - u‖ := by
  simpa only [dist_eq_norm] using hy.dist_le_of_le hu hkm

/-- Uniform norm bound for a sequence `y : ℕ → H` Fejér monotone to a nonempty set `U`. -/
theorem exists_forall_norm_le_of_isFejerMonotone {U : Set H} {y : ℕ → H}
    (hy : Metric.IsFejerMonotone U y) (hU : U.Nonempty) :
    ∃ M : ℝ, ∀ k, ‖y k‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hy.isBounded_range hU)
  exact ⟨M, fun k ↦ hM (y k) (mem_range_self k)⟩

/-- Metric range boundedness and explicit norm bound for `y` Fejér monotone to nonempty `U`. -/
theorem isBounded_range_and_exists_norm_le_of_isFejerMonotone {U : Set H} {y : ℕ → H}
    (hy : Metric.IsFejerMonotone U y) (hU : U.Nonempty) :
    Bornology.IsBounded (range y) ∧ ∃ M : ℝ, ∀ k, ‖y k‖ ≤ M :=
  ⟨hy.isBounded_range hU, exists_forall_norm_le_of_isFejerMonotone hy hU⟩

/-- If `y` is Fejér monotone to `U` and `y ∘ φ` (`StrictMono φ`) converges strongly to `u ∈ U`,
then `y` converges strongly to `u`. -/
theorem tendsto_of_tendsto_subseq_of_isFejerMonotone {U : Set H} {y : ℕ → H}
    (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (y ∘ φ) atTop (𝓝 u)) :
    Tendsto y atTop (𝓝 u) := by
  obtain ⟨l, -, hl⟩ := hy.exists_tendsto_dist hu
  have hl_eq : l = 0 :=
    tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) (tendsto_iff_dist_tendsto_zero.mp hlim)
  exact tendsto_iff_dist_tendsto_zero.mpr (hl_eq ▸ hl)

/-- Existential subsequence form of strong convergence for a Fejér-monotone sequence with a strong
subsequential limit `u ∈ U`. -/
theorem tendsto_of_exists_strictMono_tendsto_of_isFejerMonotone {U : Set H} {y : ℕ → H}
    (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U)
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 u)) :
    Tendsto y atTop (𝓝 u) := by
  obtain ⟨φ, hφ, hlim⟩ := hsub
  exact tendsto_of_tendsto_subseq_of_isFejerMonotone hy hu hφ hlim

/-- If `y` is Fejér monotone to `U` and `u ∈ U` is a strong cluster point of `y`, then `y`
converges strongly to `u`. -/
theorem tendsto_of_clusterPt_of_isFejerMonotone {U : Set H} {y : ℕ → H}
    (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U) (hcl : ClusterPt u (map y atTop)) :
    Tendsto y atTop (𝓝 u) :=
  tendsto_of_exists_strictMono_tendsto_of_isFejerMonotone hy hu (MapClusterPt.tendsto_subseq hcl)

/-- Pointwise descent `‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2` for
every anchor `xStar ∈ E` implies `Metric.IsFejerMonotone E x`. -/
theorem isFejerMonotone_of_norm_sub_succ_sq_le {E : Set H} {x : ℕ → H}
    (hstep : ∀ xStar ∈ E, ∀ k,
      ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :
    Metric.IsFejerMonotone E x := by
  rw [isFejerMonotone_iff_norm_sub_le]
  intro k xStar hxStar
  have hsq : ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 := by
    linarith [hstep xStar hxStar k, sq_nonneg ‖x (k + 1) - x k‖]
  nlinarith [norm_nonneg (x (k + 1) - xStar), norm_nonneg (x k - xStar)]

/-- Telescoping squared-step summability from
`‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2`. -/
theorem summable_norm_sub_succ_sq_of_le_sub_sq {x : ℕ → H} {xStar : H}
    (hstep : ∀ k, ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) :=
  (quasi_fejer_additive (u := fun k ↦ ‖x k - xStar‖ ^ 2)
    (b := fun k ↦ ‖x (k + 1) - x k‖ ^ 2) (ε := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    (fun k ↦ by linarith [hstep k]) summable_zero).1

/-- Telescoping consecutive-step vanishing `‖x (k + 1) - x k‖ → 0` from
`‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2`. -/
theorem tendsto_norm_sub_succ_zero_of_le_sub_sq {x : ℕ → H} {xStar : H}
    (hstep : ∀ k, ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x (k + 1) - x k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp
      (summable_norm_sub_succ_sq_of_le_sub_sq hstep).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Combined squared-step summability and consecutive-step norm vanishing from
`‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2`. -/
theorem summable_and_tendsto_norm_sub_succ_zero_of_le_sub_sq {x : ℕ → H} {xStar : H}
    (hstep : ∀ k, ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  ⟨summable_norm_sub_succ_sq_of_le_sub_sq hstep, tendsto_norm_sub_succ_zero_of_le_sub_sq hstep⟩

end NormedAddCommGroup

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Opial's weak convergence theorem in filter cluster-point form: in a complete real inner product
space `H`, if `U ⊆ H` is nonempty, `y` is Fejér monotone to `U`, and every weak cluster point of
`y` lies in `U`, then `y` converges weakly to a unique point `u ∈ U`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_clusterPt
    [CompleteSpace H] {U : Set H} {y : ℕ → H} (hU : U.Nonempty) (hy : Metric.IsFejerMonotone U y)
    (hcluster : ∀ z : H,
      ClusterPt (toWeakSpace ℝ H z) (map (toWeakSpace ℝ H ∘ y) atTop) → z ∈ U) :
    ∃! u : H, u ∈ U ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H u)) :=
  hy.existsUnique_mem_and_tendsto_toWeakSpace hU fun _ hφ z hlim ↦
    hcluster z (clusterPt_of_strictMono_tendsto hφ hlim)

private lemma continuous_toWeakSpace_symm_of_finiteDimensional [FiniteDimensional ℝ H] :
    Continuous (toWeakSpace ℝ H).symm := by
  let b := stdOrthonormalBasis ℝ H
  have heq : (⇑(toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) =
      fun w ↦ ∑ i, ⟪b i, (toWeakSpace ℝ H).symm w⟫_ℝ • b i := by
    ext w
    exact (b.sum_repr' ((toWeakSpace ℝ H).symm w)).symm
  rw [heq]
  have hcoord (i : Fin (Module.finrank ℝ H)) :
      Continuous (fun w : WeakSpace ℝ H ↦ ⟪b i, (toWeakSpace ℝ H).symm w⟫_ℝ) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (b i))
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ H)),
      Continuous (fun w : WeakSpace ℝ H ↦ ∑ i ∈ s, ⟪b i, (toWeakSpace ℝ H).symm w⟫_ℝ • b i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | cons i s _ ih =>
      simp only [Finset.sum_cons]
      exact ((hcoord i).smul continuous_const).add ih
  exact hsum Finset.univ

/-- In a finite-dimensional real inner product space `H`, if `y` is Fejér monotone to `U` and
`u ∈ U` is a weak cluster point of `y`, then `y` converges strongly to `u`. -/
theorem tendsto_of_clusterPt_toWeakSpace_of_isFejerMonotone [FiniteDimensional ℝ H]
    {U : Set H} {y : ℕ → H} (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U)
    (hcl : ClusterPt (toWeakSpace ℝ H u) (map (toWeakSpace ℝ H ∘ y) atTop)) :
    Tendsto y atTop (𝓝 u) := by
  have hcont : Continuous (toWeakSpace ℝ H).symm :=
    continuous_toWeakSpace_symm_of_finiteDimensional
  have hmap : ClusterPt ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H u))
      (map (toWeakSpace ℝ H).symm (map (toWeakSpace ℝ H ∘ y) atTop)) :=
    hcl.map hcont.continuousAt tendsto_map
  rw [Filter.map_map] at hmap
  exact tendsto_of_clusterPt_of_isFejerMonotone hy hu
    (by simpa only [comp_def, LinearEquiv.symm_apply_apply] using hmap)

/-- Subsequence form of finite-dimensional Fejér convergence from a weak subsequential limit
`u ∈ U`. -/
theorem tendsto_of_tendsto_subseq_toWeakSpace_of_isFejerMonotone [FiniteDimensional ℝ H]
    {U : Set H} {y : ℕ → H} (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (y (φ k))) atTop (𝓝 (toWeakSpace ℝ H u))) :
    Tendsto y atTop (𝓝 u) :=
  tendsto_of_clusterPt_toWeakSpace_of_isFejerMonotone hy hu
    (clusterPt_of_strictMono_tendsto hφ hlim)

/-- Existential subsequence form of finite-dimensional Fejér convergence from a weak subsequential
limit `u ∈ U`. -/
theorem tendsto_of_exists_strictMono_tendsto_toWeakSpace_of_isFejerMonotone [FiniteDimensional ℝ H]
    {U : Set H} {y : ℕ → H} (hy : Metric.IsFejerMonotone U y) {u : H} (hu : u ∈ U)
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y (φ k))) atTop (𝓝 (toWeakSpace ℝ H u))) :
    Tendsto y atTop (𝓝 u) := by
  obtain ⟨φ, hφ, hlim⟩ := hsub
  exact tendsto_of_tendsto_subseq_toWeakSpace_of_isFejerMonotone hy hu hφ hlim

/-- Relative-ball Fejér Cauchy theorem: in a real inner product space `H`, if `Ω` is convex,
`E ⊆ Ω`, every `x k ∈ Ω`, `x` is Fejér monotone to `E`, and `Ω ∩ Metric.ball u r ⊆ E` for some
`u ∈ E` and `r > 0`, then `x` is a norm Cauchy sequence. -/
theorem cauchySeq_of_inter_ball_subset_of_isFejerMonotone
    {Ω E : Set H} {x : ℕ → H} (hΩ : Convex ℝ Ω) (hEΩ : E ⊆ Ω)
    (hxΩ : ∀ k, x k ∈ Ω) (hx : Metric.IsFejerMonotone E x)
    {u : H} (hu : u ∈ E) {r : ℝ} (hr : 0 < r) (hball : Ω ∩ Metric.ball u r ⊆ E) :
    CauchySeq x := by
  set M : ℝ := ‖x 0 - u‖ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg (x 0 - u)]
  have hx_bound (k : ℕ) : ‖x k - u‖ ≤ M := by
    linarith [norm_sub_le_of_isFejerMonotone hx hu (Nat.zero_le k)]
  set t : ℝ := min (1 / 2) (r / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_le_div : t ≤ r / (2 * M) := min_le_right _ _
  have h1t_pos : 0 < 1 - t := by linarith [min_le_left (1 / 2) (r / (2 * M))]
  let z : ℕ → H := fun k ↦ (1 - t) • u + t • x k
  have hz_mem (k : ℕ) : z k ∈ E := by
    have hzΩ : z k ∈ Ω := hΩ (hEΩ hu) (hxΩ k) h1t_pos.le ht_pos.le (sub_add_cancel 1 t)
    have hz_sub : z k - u = t • (x k - u) := by
      simp only [z, sub_smul, one_smul, smul_sub]
      abel
    have hz_dist : dist (z k) u < r := by
      rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul1 : t * ‖x k - u‖ ≤ (r / (2 * M)) * M :=
        mul_le_mul ht_le_div (hx_bound k) (norm_nonneg _) (div_pos hr (by positivity)).le
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hsimp : (r / (2 * M)) * M = r / 2 := by field_simp
      linarith
    exact hball ⟨hzΩ, hz_dist⟩
  have hstep_sq {k m : ℕ} (hkm : k ≤ m) :
      t * ‖x m - x k‖ ^ 2 ≤ (1 - t) * (‖x k - u‖ ^ 2 - ‖x m - u‖ ^ 2) := by
    have hfejer_sq : ‖x m - z k‖ ^ 2 ≤ ‖x k - z k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_isFejerMonotone hx (hz_mem k) hkm) 2
    have hxk_zk : x k - z k = (1 - t) • (x k - u) := by
      simp only [z, smul_sub, sub_smul, one_smul]
      abel
    have hxm_zk : x m - z k = (x m - x k) + (1 - t) • (x k - u) := by rw [← hxk_zk]; abel
    have hrhs : ‖x k - z k‖ ^ 2 = (1 - t) ^ 2 * ‖x k - u‖ ^ 2 := by
      rw [hxk_zk, norm_smul, Real.norm_of_nonneg h1t_pos.le, mul_pow]
    have hlhs : ‖x m - z k‖ ^ 2 =
        ‖x m - x k‖ ^ 2 + 2 * (1 - t) * ⟪x m - x k, x k - u⟫_ℝ + (1 - t) ^ 2 * ‖x k - u‖ ^ 2 := by
      rw [hxm_zk, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg h1t_pos.le]
      ring
    nlinarith [norm_sub_sq_eq_norm_sub_sq_add_two_inner_add (x m) (x k) u]
  obtain ⟨l, -, hl⟩ := hx.exists_tendsto_dist hu
  have hl_sq : CauchySeq (fun k ↦ ‖x k - u‖ ^ 2) :=
    ((by simpa only [dist_eq_norm] using hl : Tendsto (fun k ↦ ‖x k - u‖) atTop (𝓝 l)).pow
      2).cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hl_sq) _
    (div_pos (mul_pos ht_pos (sq_pos_of_pos (half_pos hε))) h1t_pos)
  have hN_ball {m : ℕ} (hm : N ≤ m) : dist (x m) (x N) < ε / 2 := by
    have habs : |‖x N - u‖ ^ 2 - ‖x m - u‖ ^ 2| < t * (ε / 2) ^ 2 / (1 - t) := by
      simpa only [Real.dist_eq] using hN N le_rfl m hm
    have hmul_lt : (1 - t) * (‖x N - u‖ ^ 2 - ‖x m - u‖ ^ 2) < t * (ε / 2) ^ 2 :=
      (lt_div_iff₀' h1t_pos).mp ((le_abs_self _).trans_lt habs)
    have hsq_lt : ‖x m - x N‖ ^ 2 < (ε / 2) ^ 2 :=
      lt_of_mul_lt_mul_left ((hstep_sq hm).trans_lt hmul_lt) ht_pos.le
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x m - x N), half_pos hε]
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  calc dist (x m) (x n)
      ≤ dist (x m) (x N) + dist (x N) (x n) := dist_triangle (x m) (x N) (x n)
    _ = dist (x m) (x N) + dist (x n) (x N) := by rw [dist_comm (x N) (x n)]
    _ < ε / 2 + ε / 2 := add_lt_add (hN_ball hm) (hN_ball hn)
    _ = ε := add_halves ε

/-- Relative-ball Fejér strong convergence theorem: in a complete real inner product space `H`, if
`Ω` is convex, `E ⊆ Ω`, every `x k ∈ Ω`, `x` is Fejér monotone to `E`, and
`Ω ∩ Metric.ball u r ⊆ E` for some `u ∈ E` and `r > 0`, then `x` converges strongly in norm. -/
theorem exists_tendsto_of_inter_ball_subset_of_isFejerMonotone [CompleteSpace H]
    {Ω E : Set H} {x : ℕ → H} (hΩ : Convex ℝ Ω) (hEΩ : E ⊆ Ω)
    (hxΩ : ∀ k, x k ∈ Ω) (hx : Metric.IsFejerMonotone E x)
    {u : H} (hu : u ∈ E) {r : ℝ} (hr : 0 < r) (hball : Ω ∩ Metric.ball u r ⊆ E) :
    ∃ xHat : H, Tendsto x atTop (𝓝 xHat) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_inter_ball_subset_of_isFejerMonotone hΩ hEΩ hxΩ hx hu hr hball)

/-- Existential-anchor form of the relative-ball Fejér strong convergence theorem. -/
theorem exists_tendsto_of_exists_inter_ball_subset_of_isFejerMonotone [CompleteSpace H]
    {Ω E : Set H} {x : ℕ → H} (hΩ : Convex ℝ Ω) (hEΩ : E ⊆ Ω)
    (hxΩ : ∀ k, x k ∈ Ω) (hx : Metric.IsFejerMonotone E x)
    (hball : ∃ u ∈ E, ∃ r > (0 : ℝ), Ω ∩ Metric.ball u r ⊆ E) :
    ∃ xHat : H, Tendsto x atTop (𝓝 xHat) := by
  obtain ⟨u, hu, r, hr, hsub⟩ := hball
  exact exists_tendsto_of_inter_ball_subset_of_isFejerMonotone hΩ hEΩ hxΩ hx hu hr hsub

/-- Weak-to-strong upgrading under the relative-ball Fejér hypothesis: if `x` also converges weakly
to `xWeak`, then `x` converges strongly in norm to `xWeak`. -/
theorem tendsto_of_inter_ball_subset_toWeakSpace_of_isFejerMonotone [CompleteSpace H]
    {Ω E : Set H} {x : ℕ → H} {xWeak : H} (hΩ : Convex ℝ Ω) (hEΩ : E ⊆ Ω)
    (hxΩ : ∀ k, x k ∈ Ω) (hx : Metric.IsFejerMonotone E x)
    {u : H} (hu : u ∈ E) {r : ℝ} (hr : 0 < r) (hball : Ω ∩ Metric.ball u r ⊆ E)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xWeak))) :
    Tendsto x atTop (𝓝 xWeak) := by
  obtain ⟨xHat, hstrong⟩ :=
    exists_tendsto_of_inter_ball_subset_of_isFejerMonotone hΩ hEΩ hxΩ hx hu hr hball
  let f : StrongDual ℝ H := innerSL ℝ (xHat - xWeak)
  have hf_eq : ⟪xHat - xWeak, xHat⟫_ℝ = ⟪xHat - xWeak, xWeak⟫_ℝ :=
    tendsto_nhds_unique ((f.continuous.tendsto xHat).comp hstrong)
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f)
  have hzero : ⟪xHat - xWeak, xHat - xWeak⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero) ▸ hstrong

/-- Existential-anchor form of weak-to-strong convergence under the relative-ball Fejér
hypothesis. -/
theorem tendsto_of_exists_inter_ball_subset_toWeakSpace_of_isFejerMonotone [CompleteSpace H]
    {Ω E : Set H} {x : ℕ → H} {xWeak : H} (hΩ : Convex ℝ Ω) (hEΩ : E ⊆ Ω)
    (hxΩ : ∀ k, x k ∈ Ω) (hx : Metric.IsFejerMonotone E x)
    (hball : ∃ u ∈ E, ∃ r > (0 : ℝ), Ω ∩ Metric.ball u r ⊆ E)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xWeak))) :
    Tendsto x atTop (𝓝 xWeak) := by
  obtain ⟨u, hu, r, hr, hsub⟩ := hball
  exact tendsto_of_inter_ball_subset_toWeakSpace_of_isFejerMonotone hΩ hEΩ hxΩ hx hu hr hsub hweak

end InnerProductSpace

section L2Counterexamples

private lemma norm_single_two_one (k : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ = 1 := by
  simp only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- The standard unit basis sequence `k ↦ lp.single 2 k (1 : ℝ)` in `ℓ²(ℕ, ℝ)` converges weakly to
`0`. -/
theorem tendsto_toWeakSpace_single_two :
    Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 k (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  rw [map_zero]
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm f
  have hsum : Summable (fun k : ℕ ↦ ‖v k‖ ^ (2 : ℝ)) :=
    (lp.memℓp v).summable (by norm_num)
  have hsq : Tendsto (fun k : ℕ ↦ (v k) ^ 2) atTop (𝓝 0) := by
    refine hsum.tendsto_atTop_zero.congr fun k ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hv_abs : Tendsto (fun k : ℕ ↦ |v k|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs (v k)
  have hv_zero : Tendsto (fun k : ℕ ↦ v k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hv_abs)
  refine hv_zero.congr fun k ↦ ?_
  rw [← InnerProductSpace.toDual_symm_apply, lp.inner_single_right]
  simp only [v, RCLike.inner_apply, conj_trivial, one_mul]

/-- The standard unit basis sequence `k ↦ lp.single 2 k (1 : ℝ)` in `ℓ²(ℕ, ℝ)` is Fejér monotone
with respect to `{(0 : lp (fun _ : ℕ ↦ ℝ) 2)}`. -/
theorem isFejerMonotone_singleton_zero_single_two :
    Metric.IsFejerMonotone {(0 : lp (fun _ : ℕ ↦ ℝ) 2)} (fun k ↦ lp.single 2 k (1 : ℝ)) := by
  rw [isFejerMonotone_iff_norm_sub_le]
  rintro k u (rfl : u = 0)
  simp only [sub_zero, norm_single_two_one, le_rfl]

/-- `k ↦ lp.single 2 k (1 : ℝ)` in `ℓ²(ℕ, ℝ)` does not converge strongly in norm to `0`. -/
theorem not_tendsto_single_two_zero :
    ¬ Tendsto (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) atTop (𝓝 0) := by
  intro hlim
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim).congr norm_single_two_one
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hone
  norm_num at heq

/-- Consecutive differences of `k ↦ lp.single 2 k (1 : ℝ)` in `ℓ²(ℕ, ℝ)` do not converge in norm
to `0`, despite weak convergence to `0` and Fejér monotonicity to `{0}`. -/
theorem not_tendsto_norm_sub_succ_single_two_zero :
    ¬ Tendsto (fun k : ℕ ↦
      ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) (1 : ℝ) - lp.single 2 k (1 : ℝ)‖)
      atTop (𝓝 0) := by
  intro hlim
  have hge_one (k : ℕ) :
      1 ≤ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) (1 : ℝ) - lp.single 2 k (1 : ℝ)‖ := by
    let d : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (k + 1) (1 : ℝ) - lp.single 2 k (1 : ℝ)
    have hcoord : ‖d (k + 1)‖ ≤ ‖d‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) d (k + 1)
    have hval : d (k + 1) = 1 := by
      simp only [d, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_eq_same,
        Pi.single_eq_of_ne (Nat.succ_ne_self k), sub_zero]
    rwa [hval, norm_one] at hcoord
  linarith [ge_of_tendsto' hlim hge_one]

/-- Packaged `ℓ²(ℕ, ℝ)` sharpness theorem for `k ↦ lp.single 2 k (1 : ℝ)` with target `U = {0}`:
Fejér monotonicity to `{0}` and weak convergence to `0` imply neither strong convergence to `0` nor
vanishing consecutive step norms. -/
theorem fejerMonotone_single_two_counterexample :
    Metric.IsFejerMonotone {(0 : lp (fun _ : ℕ ↦ ℝ) 2)} (fun k ↦ lp.single 2 k (1 : ℝ)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 k (1 : ℝ)))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      ¬ Tendsto (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k : ℕ ↦
          ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) (1 : ℝ) - lp.single 2 k (1 : ℝ)‖)
        atTop (𝓝 0) :=
  ⟨isFejerMonotone_singleton_zero_single_two, tendsto_toWeakSpace_single_two,
    not_tendsto_single_two_zero, not_tendsto_norm_sub_succ_single_two_zero⟩

/-- Alternating unit basis sequence in `ℓ²(ℕ, ℝ)` equal to `lp.single 2 k 1` at even indices `k`
and `lp.single 2 0 1` at odd indices `k`. -/
noncomputable def alternatingSingle (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  if Even k then lp.single 2 k (1 : ℝ) else lp.single 2 0 (1 : ℝ)

lemma alternatingSingle_def :
    alternatingSingle =
      fun k : ℕ ↦ if Even k then lp.single 2 k (1 : ℝ) else lp.single 2 0 (1 : ℝ) := rfl

lemma alternatingSingle_apply (k : ℕ) :
    alternatingSingle k =
      if Even k then lp.single 2 k (1 : ℝ) else lp.single 2 0 (1 : ℝ) := rfl

lemma alternatingSingle_of_even {k : ℕ} (hk : Even k) :
    alternatingSingle k = lp.single 2 k (1 : ℝ) := by
  simp only [alternatingSingle_apply, hk, ↓reduceIte]

lemma alternatingSingle_of_not_even {k : ℕ} (hk : ¬ Even k) :
    alternatingSingle k = lp.single 2 0 (1 : ℝ) := by
  simp only [alternatingSingle_apply, hk, ↓reduceIte]

@[simp, grind =]
lemma alternatingSingle_two_mul (k : ℕ) :
    alternatingSingle (2 * k) = lp.single 2 (2 * k) (1 : ℝ) :=
  alternatingSingle_of_even (even_two_mul k)

@[simp, grind =]
lemma alternatingSingle_two_mul_add_one (k : ℕ) :
    alternatingSingle (2 * k + 1) = lp.single 2 0 (1 : ℝ) :=
  alternatingSingle_of_not_even (Nat.not_even_bit1 k)

@[simp, grind =]
lemma norm_alternatingSingle (k : ℕ) : ‖alternatingSingle k‖ = 1 := by
  rw [alternatingSingle_apply]
  split_ifs <;> exact norm_single_two_one _

/-- `alternatingSingle` is Fejér monotone with respect to `{(0 : lp (fun _ : ℕ ↦ ℝ) 2)}`. -/
theorem isFejerMonotone_singleton_zero_alternatingSingle :
    Metric.IsFejerMonotone {(0 : lp (fun _ : ℕ ↦ ℝ) 2)} alternatingSingle := by
  rw [isFejerMonotone_iff_norm_sub_le]
  rintro k u (rfl : u = 0)
  simp only [sub_zero, norm_alternatingSingle, le_rfl]

/-- The even-index subsequence `k ↦ alternatingSingle (2 * k)` converges weakly to `0` in
`ℓ²(ℕ, ℝ)`. -/
theorem tendsto_toWeakSpace_alternatingSingle_two_mul :
    Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (alternatingSingle (2 * k)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  simp only [alternatingSingle_two_mul]
  exact tendsto_toWeakSpace_single_two.comp
    (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop

/-- The origin `0` is a weak cluster point of `alternatingSingle` in `ℓ²(ℕ, ℝ)`. -/
theorem clusterPt_toWeakSpace_zero_alternatingSingle :
    ClusterPt (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)
      (map (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∘ alternatingSingle) atTop) :=
  clusterPt_of_strictMono_tendsto (strictMono_mul_left_of_pos (by norm_num : 0 < 2))
    tendsto_toWeakSpace_alternatingSingle_two_mul

/-- `alternatingSingle` does not converge weakly to `0` in `ℓ²(ℕ, ℝ)`. -/
theorem not_tendsto_toWeakSpace_alternatingSingle_zero :
    ¬ Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (alternatingSingle k))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  intro hweak
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ e₀)
  have hodd_mono : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp; omega
  have hodd_lim : Tendsto (fun k ↦ innerSL ℝ e₀ (alternatingSingle (2 * k + 1))) atTop (𝓝 0) := by
    simpa only [comp_def, map_zero] using heval.comp hodd_mono.tendsto_atTop
  have hodd_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hodd_lim.congr fun k ↦ by
      simp only [alternatingSingle_two_mul_add_one, innerSL_apply_apply, e₀, lp.inner_single_left,
        lp.coeFn_single, Pi.single_eq_same, real_inner_self_eq_norm_sq, norm_one, one_pow]
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hodd_one
  norm_num at heq

/-- `alternatingSingle` does not converge strongly in norm to `0` in `ℓ²(ℕ, ℝ)`. -/
theorem not_tendsto_alternatingSingle_zero :
    ¬ Tendsto alternatingSingle atTop (𝓝 0) := by
  intro hstrong
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hstrong).congr norm_alternatingSingle
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hone
  norm_num at heq

/-- Packaged `ℓ²(ℕ, ℝ)` counterexample showing that for `U = {0}`, having a weak cluster point
`0 ∈ U` implies neither weak nor strong convergence to `0`. -/
theorem fejerMonotone_alternatingSingle_counterexample :
    ({(0 : lp (fun _ : ℕ ↦ ℝ) 2)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)).Nonempty ∧
      (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      Metric.IsFejerMonotone {(0 : lp (fun _ : ℕ ↦ ℝ) 2)} alternatingSingle ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (alternatingSingle (2 * k)))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      ClusterPt (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)
        (map (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∘ alternatingSingle) atTop) ∧
      ¬ Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (alternatingSingle k))
          atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      ¬ Tendsto alternatingSingle atTop (𝓝 0) :=
  ⟨singleton_nonempty 0, mem_singleton 0, isFejerMonotone_singleton_zero_alternatingSingle,
    tendsto_toWeakSpace_alternatingSingle_two_mul, clusterPt_toWeakSpace_zero_alternatingSingle,
    not_tendsto_toWeakSpace_alternatingSingle_zero, not_tendsto_alternatingSingle_zero⟩

/-- Existential witness in `ℓ²(ℕ, ℝ)` refuting single-cluster-point Fejér convergence. -/
theorem exists_fejerMonotone_clusterPt_toWeakSpace_not_tendsto :
    ∃ (U : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (y : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (u : lp (fun _ : ℕ ↦ ℝ) 2),
      U.Nonempty ∧ u ∈ U ∧ Metric.IsFejerMonotone U y ∧
        ClusterPt (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) u)
          (map (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∘ y) atTop) ∧
        ¬ Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (y k))
            atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) u)) ∧
        ¬ Tendsto y atTop (𝓝 u) :=
  ⟨{0}, alternatingSingle, 0, singleton_nonempty 0, mem_singleton 0,
    isFejerMonotone_singleton_zero_alternatingSingle, clusterPt_toWeakSpace_zero_alternatingSingle,
    not_tendsto_toWeakSpace_alternatingSingle_zero, not_tendsto_alternatingSingle_zero⟩

end L2Counterexamples

end Papers.arxiv_2403_09922
