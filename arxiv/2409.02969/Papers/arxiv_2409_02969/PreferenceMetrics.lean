module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Zhang, Liang Zhao,
Yingying Yu, Xi Lin, Yifan Chen, Han Zhao, and Qingfu Zhang, "LibMOON: A
Gradient-based MultiObjective OptimizatioN Library in PyTorch",
arXiv:2409.02969 (v1), https://arxiv.org/abs/2409.02969. Original paper
copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2409_02969/README.md.
-/

public import PaperLib.Optimization.Multiobjective.WeightedConstraint
public import Papers.arxiv_2409_02969.SetMetrics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Spread and Preference-Alignment Multi-Objective Performance Metrics in LibMOON

This module formalizes the remaining five evaluation metrics from Section 3.1 ("Supported metrics",
lines 214–216) and Appendix A.3 ("Metrics", Group 1 items 6–7, Group 2
items 1–3, Equations 14–18, and Table 9 `\label{tab:metrics}`, lines 770–816) of
`arXiv:2409.02969v1` (*LibMOON: A Gradient-based MultiObjective OptimizatioN Library in PyTorch*):

1. **Spacing (`nearestOtherDist`, `meanNearestOtherDist`, `spacingMetric`, Group 1 item 6,
   Eq. 14, lines 770–772)**: nearest-neighbor distance $d_i = \min_{j \ne i} \rho(y^{(i)},
   y^{(j)})$,
   mean $\bar{d}$, and spacing variance $\frac{1}{N} \sum_{i=1}^N (d_i - \bar{d})^2$ (note: line 770
   prose and Table 9 say "standard deviation", whereas displayed Eq. 14 prints the variance without
   square root; we formalize Eq. 14 faithfully), with vanishing characterization, variance
   decomposition, and translation invariance.
2. **Span (`coordSpan`, `spanMetric`, Group 1 item 7, Eq. 15, lines 774–776)**: coordinatewise
   range $\max_{k < l} |y_i^{(k)} - y_i^{(l)}|$ and span $\min_i \mathrm{coordSpan}(Y, i)$, with
   max-minus-min identity `coordSpan_eq_sup'_sub_inf'`, translation invariance, and scaling.
3. **Penalty-Based Intersection (`pbiMetricD1`, `pbiMetricD2`, `pbiMetricD2Raw`, `pbiMetric`,
   Group 2 item 1, Eq. 16, lines 781–783)**: projection distance $d_1$, normalized orthogonal
   distance $d_2$, literal Eq. 16 formula $d_2^{\mathrm{raw}}$ (agreeing when $\|\lambda\|_2 = 1$,
   with explicit divergence counterexample `exists_posSimplexSet_ray_pbiMetricD2Raw_ne_zero` on
   $\boldsymbol{\Delta}_2^+$), `EuclideanSpace` bridges, Pythagorean identity
   $d_1^2 + d_2^2 = \|y - z\|_2^2$, ray formulas, and joint shift invariance.
4. **Inner Product (`ipMetric`, Group 2 item 2, Eq. 17, lines 784–787)**:
   $\mathrm{IP}(y, \lambda) = \langle y, \lambda \rangle$, symmetry, linearity, `EuclideanSpace`
   inner-product bridge `ipMetric_eq_inner`, and bridge `ipMetric_eq_weightedObj` to
   `Multiobjective.weightedObj`.
5. **Cross Angle (`crossAngleMetric`, Group 2 item 3, Eq. 18, lines 788–791)**:
   $\vartheta(y, \lambda) = |\arctan(y_2 / y_1) - \arctan(\lambda_2 / \lambda_1)|$, metric
   properties, $\vartheta < \pi$, ratio equality `crossAngleMetric_eq_zero_iff`, guarded determinant
   collinearity `crossAngleMetric_eq_zero_iff_det_eq_zero`, and nonzero ray-scaling invariance.

## Main declarations

- `Papers.arxiv_2409_02969.nearestOtherDist`,
  `Papers.arxiv_2409_02969.meanNearestOtherDist`,
  `Papers.arxiv_2409_02969.spacingMetric`,
  `Papers.arxiv_2409_02969.spacingMetric_eq_zero_iff`,
  `Papers.arxiv_2409_02969.spacingMetric_eq_mean_sq_sub_sq_mean`.
- `Papers.arxiv_2409_02969.coordSpan`, `Papers.arxiv_2409_02969.coordSpan_eq_sup'_sub_inf'`,
  `Papers.arxiv_2409_02969.spanMetric`, `Papers.arxiv_2409_02969.spanMetric_add_const`,
  `Papers.arxiv_2409_02969.spanMetric_smul_nonneg`.
- `Papers.arxiv_2409_02969.pbiMetricD1`, `Papers.arxiv_2409_02969.pbiMetricD2`,
  `Papers.arxiv_2409_02969.pbiMetricD2Raw`, `Papers.arxiv_2409_02969.pbiMetric`,
  `Papers.arxiv_2409_02969.pbiMetricD2Raw_eq_pbiMetricD2_of_unit`,
  `Papers.arxiv_2409_02969.exists_posSimplexSet_ray_pbiMetricD2Raw_ne_zero`,
  `Papers.arxiv_2409_02969.pbiMetricD1_sq_add_pbiMetricD2_sq`,
  `Papers.arxiv_2409_02969.pbiMetric_of_ray`.
- `Papers.arxiv_2409_02969.ipMetric`, `Papers.arxiv_2409_02969.ipMetric_eq_inner`,
  `Papers.arxiv_2409_02969.ipMetric_eq_weightedObj`.
- `Papers.arxiv_2409_02969.crossAngleMetric`, `Papers.arxiv_2409_02969.crossAngleMetric_lt_pi`,
  `Papers.arxiv_2409_02969.crossAngleMetric_eq_zero_iff`,
  `Papers.arxiv_2409_02969.crossAngleMetric_eq_zero_iff_det_eq_zero`,
  `Papers.arxiv_2409_02969.crossAngleMetric_smul_left`,
  `Papers.arxiv_2409_02969.crossAngleMetric_smul_right`.

## Formalization notes

- **Appendix A.3, Group 2, item 1 (`\label{sec:metrics}`, Equation 16, `main.tex:781-783`,
  `arXiv:2409.02969v1`)**: Displayed Equation 16 (`main.tex:782`) prints
  $d_2 = \|y - (d_1 \lambda + z)\|_2$ (`Papers.arxiv_2409_02969.pbiMetricD2Raw`) without the
  $1 / \|\lambda\|_2$ normalization factor present in Appendix A.2 item 6 (`main.tex:670-673`).
  While `pbiMetricD2Raw` agrees with the normalized orthogonal distance
  `Papers.arxiv_2409_02969.pbiMetricD2` whenever $\|\lambda\|_2 = 1$
  (`Papers.arxiv_2409_02969.pbiMetricD2Raw_eq_pbiMetricD2_of_unit`), it diverges on standard
  positive simplex vectors $\lambda \in \boldsymbol{\Delta}_m^+$ with $\|\lambda\|_2 \ne 1$.
  We prove this divergence in
  `Papers.arxiv_2409_02969.exists_posSimplexSet_ray_pbiMetricD2Raw_ne_zero` on
  $\lambda = (1/2, 1/2) \in \boldsymbol{\Delta}_2^+$, $z = (0, 0)$, $y = (1, 1) = z + 2\lambda$,
  and $\mu = 1$, where `pbiMetricD2` vanishes along the preference ray while `pbiMetricD2Raw > 0`,
  `pbiMetricD2Raw ≠ pbiMetricD2`, the Pythagorean identity fails for `pbiMetricD2Raw`, and
  `pbiMetricD1 + mu * pbiMetricD2Raw ≠ pbiMetric mu lam z y`. The repaired PBI metric
  `Papers.arxiv_2409_02969.pbiMetric` uses `pbiMetricD2`, preserving both
  `pbiMetricD1_sq_add_pbiMetricD2_sq` and `pbiMetric_of_ray`.
-/

public section

namespace Papers.arxiv_2409_02969

open Multiobjective

/-! ### Group 1, Item 6: Spacing (`spacingMetric`, Eq. 14, Appendix A.3, lines 770–772) -/

section SpacingMetric

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- Nearest-neighbor distance $d_i = \min_{1 \le j \le N,\, j \ne i} \rho(y^{(i)}, y^{(j)})$ from
solution `i` to all other solutions in `Y` (Eq. 14, line 771; returning `0` when `N ≤ 1`). -/
noncomputable def nearestOtherDist {N : ℕ} (Y : Fin N → E) (i : Fin N) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    (Finset.univ.erase i).inf' h (fun j ↦ dist (Y i) (Y j))
  else 0

/-- Definitional equality for `nearestOtherDist`. -/
theorem nearestOtherDist_def {N : ℕ} (Y : Fin N → E) (i : Fin N) :
    nearestOtherDist Y i =
      if h : (Finset.univ.erase i).Nonempty then
        (Finset.univ.erase i).inf' h (fun j ↦ dist (Y i) (Y j))
      else 0 := by rfl

/-- When `Finset.univ.erase i` is nonempty, `nearestOtherDist Y i` equals the infimum over
`Finset.univ.erase i`. -/
theorem nearestOtherDist_of_nonempty {N : ℕ} (Y : Fin N → E) (i : Fin N)
    (h : (Finset.univ.erase i).Nonempty) :
    nearestOtherDist Y i = (Finset.univ.erase i).inf' h (fun j ↦ dist (Y i) (Y j)) := by
  simp [nearestOtherDist_def, h]

/-- `nearestOtherDist Y i` is always nonnegative. -/
theorem nearestOtherDist_nonneg {N : ℕ} (Y : Fin N → E) (i : Fin N) :
    0 ≤ nearestOtherDist Y i := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · rw [nearestOtherDist_of_nonempty Y i h]
    exact Finset.le_inf' h _ fun j _ ↦ dist_nonneg
  · simp [nearestOtherDist_def, h]

/-- For every `i`, `lminMetric Y ≤ nearestOtherDist Y i` whenever `2 ≤ N`. -/
theorem lminMetric_le_nearestOtherDist {N : ℕ} (hN : 2 ≤ N) (Y : Fin N → E) (i : Fin N) :
    lminMetric Y ≤ nearestOtherDist Y i := by
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := congrArg Finset.card hemp
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Finset.card_empty] at hcard
    omega
  rw [nearestOtherDist_of_nonempty Y i hne, Finset.le_inf'_iff]
  intro j hj
  exact lminMetric_le_dist_of_ne Y (Finset.ne_of_mem_erase hj).symm

/-- Mean nearest-neighbor distance $\bar{d} = \frac{1}{N} \sum_{i=1}^N d_i$ (Eq. 14, line 771). -/
noncomputable def meanNearestOtherDist {N : ℕ} (Y : Fin N → E) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, nearestOtherDist Y i

/-- Definitional equality for `meanNearestOtherDist`. -/
theorem meanNearestOtherDist_def {N : ℕ} (Y : Fin N → E) :
    meanNearestOtherDist Y = (1 / (N : ℝ)) * ∑ i : Fin N, nearestOtherDist Y i := by rfl

/-- Evaluation lemma for `meanNearestOtherDist`. -/
@[simp, grind =]
theorem meanNearestOtherDist_apply {N : ℕ} (Y : Fin N → E) :
    meanNearestOtherDist Y = (1 / (N : ℝ)) * ∑ i : Fin N, nearestOtherDist Y i := by rfl

/-- Spacing metric $\mathrm{spacing}(Y) = \frac{1}{N} \sum_{i=1}^N (d_i - \bar{d})^2$
(Appendix A.3, Group 1, item 6, Eq. 14, lines 770–772). -/
noncomputable def spacingMetric {N : ℕ} (Y : Fin N → E) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (nearestOtherDist Y i - meanNearestOtherDist Y) ^ 2

/-- Definitional equality for `spacingMetric`. -/
theorem spacingMetric_def {N : ℕ} (Y : Fin N → E) :
    spacingMetric Y =
      (1 / (N : ℝ)) * ∑ i : Fin N, (nearestOtherDist Y i - meanNearestOtherDist Y) ^ 2 := by
  rfl

/-- Evaluation lemma for `spacingMetric`. -/
@[simp, grind =]
theorem spacingMetric_apply {N : ℕ} (Y : Fin N → E) :
    spacingMetric Y =
      (1 / (N : ℝ)) * ∑ i : Fin N, (nearestOtherDist Y i - meanNearestOtherDist Y) ^ 2 := by
  rfl

/-- `spacingMetric Y` is always nonnegative. -/
theorem spacingMetric_nonneg {N : ℕ} (Y : Fin N → E) : 0 ≤ spacingMetric Y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `1 ≤ N`, `spacingMetric Y = 0` if and only if all nearest-neighbor distances
`nearestOtherDist Y i` are equal. -/
theorem spacingMetric_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (Y : Fin N → E) :
    spacingMetric Y = 0 ↔ ∀ i j : Fin N, nearestOtherDist Y i = nearestOtherDist Y j := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [spacingMetric_apply, mul_eq_zero, one_div, inv_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i j
    have hi : nearestOtherDist Y i = meanNearestOtherDist Y :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
    have hj : nearestOtherDist Y j = meanNearestOtherDist Y :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))
    exact hi.trans hj.symm
  · intro h i _
    rw [sq_eq_zero_iff, sub_eq_zero, meanNearestOtherDist_apply]
    have hsum : (∑ j : Fin N, nearestOtherDist Y j) = (N : ℝ) * nearestOtherDist Y i := by
      calc
        (∑ j : Fin N, nearestOtherDist Y j) = ∑ _j : Fin N, nearestOtherDist Y i :=
          Finset.sum_congr rfl fun j _ ↦ h j i
        _ = (N : ℝ) * nearestOtherDist Y i := by
          simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    field_simp

/-- Variance decomposition for `spacingMetric`: for `1 ≤ N`,
$$\mathrm{spacing}(Y) = \frac{1}{N} \sum_{i=1}^N d_i^2 - \bar{d}^2.$$ -/
theorem spacingMetric_eq_mean_sq_sub_sq_mean {N : ℕ} (hN : 1 ≤ N) (Y : Fin N → E) :
    spacingMetric Y =
      (1 / (N : ℝ)) * (∑ i : Fin N, nearestOtherDist Y i ^ 2) -
        meanNearestOtherDist Y ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_d :
      (∑ i : Fin N, nearestOtherDist Y i) = (N : ℝ) * meanNearestOtherDist Y := by
    rw [meanNearestOtherDist_apply]
    field_simp
  have hexpand :
      (∑ i : Fin N, (nearestOtherDist Y i - meanNearestOtherDist Y) ^ 2) =
        (∑ i : Fin N, nearestOtherDist Y i ^ 2) -
          2 * meanNearestOtherDist Y * (∑ i : Fin N, nearestOtherDist Y i) +
          (N : ℝ) * meanNearestOtherDist Y ^ 2 := by
    calc
      (∑ i : Fin N, (nearestOtherDist Y i - meanNearestOtherDist Y) ^ 2) =
          ∑ i : Fin N,
            (nearestOtherDist Y i ^ 2 -
              2 * meanNearestOtherDist Y * nearestOtherDist Y i +
              meanNearestOtherDist Y ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, nearestOtherDist Y i ^ 2) -
            2 * meanNearestOtherDist Y * (∑ i : Fin N, nearestOtherDist Y i) +
            (N : ℝ) * meanNearestOtherDist Y ^ 2 := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
  rw [spacingMetric_apply, hexpand, hsum_d]
  field_simp
  ring

end PseudoMetricSpace

section NormedAddCommGroup

variable {F : Type*} [NormedAddCommGroup F]

/-- Translation invariance of `nearestOtherDist`. -/
theorem nearestOtherDist_add_const {N : ℕ} (Y : Fin N → F) (c : F) (i : Fin N) :
    nearestOtherDist (fun k ↦ Y k + c) i = nearestOtherDist Y i := by
  simp only [nearestOtherDist_def, dist_add_right]

/-- Translation invariance of `meanNearestOtherDist`. -/
theorem meanNearestOtherDist_add_const {N : ℕ} (Y : Fin N → F) (c : F) :
    meanNearestOtherDist (fun k ↦ Y k + c) = meanNearestOtherDist Y := by
  simp only [meanNearestOtherDist_apply, nearestOtherDist_add_const]

/-- Translation invariance of `spacingMetric`. -/
theorem spacingMetric_add_const {N : ℕ} (Y : Fin N → F) (c : F) :
    spacingMetric (fun k ↦ Y k + c) = spacingMetric Y := by
  simp only [spacingMetric_apply, nearestOtherDist_add_const, meanNearestOtherDist_add_const]

end NormedAddCommGroup

end SpacingMetric

/-! ### Group 1, Item 7: Span (`spanMetric`, Eq. 15, Appendix A.3, lines 774–776) -/

section SpanMetric

variable {ι : Type*}

/-- Coordinatewise range $\max_{1 \le k < l \le N} |y_i^{(k)} - y_i^{(l)}|$ along objective
coordinate `i : ι` (Eq. 15, line 775; returning `0` when `N < 2`). -/
noncomputable def coordSpan {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι) : ℝ :=
  if h : (offDiagPairs N).Nonempty then
    (offDiagPairs N).sup' h (fun p ↦ |Y p.1 i - Y p.2 i|)
  else 0

/-- Definitional equality for `coordSpan`. -/
theorem coordSpan_def {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι) :
    coordSpan Y i =
      if h : (offDiagPairs N).Nonempty then
        (offDiagPairs N).sup' h (fun p ↦ |Y p.1 i - Y p.2 i|)
      else 0 := by rfl

/-- When `offDiagPairs N` is nonempty, `coordSpan Y i` equals the supremum over `offDiagPairs N`. -/
theorem coordSpan_of_nonempty {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι)
    (h : (offDiagPairs N).Nonempty) :
    coordSpan Y i = (offDiagPairs N).sup' h (fun p ↦ |Y p.1 i - Y p.2 i|) := by
  simp [coordSpan_def, h]

/-- `coordSpan Y i` is always nonnegative. -/
theorem coordSpan_nonneg {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι) : 0 ≤ coordSpan Y i := by
  by_cases h : (offDiagPairs N).Nonempty
  · obtain ⟨p, hp⟩ := h
    rw [coordSpan_of_nonempty Y i ⟨p, hp⟩]
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ |Y q.1 i - Y q.2 i|) hp)
  · simp [coordSpan_def, h]

/-- For every strictly ordered pair `k < l`, `|Y k i - Y l i| ≤ coordSpan Y i`. -/
theorem abs_sub_le_coordSpan_of_lt {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι) {k l : Fin N}
    (hkl : k < l) : |Y k i - Y l i| ≤ coordSpan Y i := by
  have hp : (k, l) ∈ offDiagPairs N := mem_offDiagPairs_iff.mpr hkl
  rw [coordSpan_of_nonempty Y i ⟨(k, l), hp⟩]
  exact Finset.le_sup' (fun q : Fin N × Fin N ↦ |Y q.1 i - Y q.2 i|) hp

/-- For all `k, l : Fin N`, `|Y k i - Y l i| ≤ coordSpan Y i`. -/
theorem abs_sub_le_coordSpan {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι) (k l : Fin N) :
    |Y k i - Y l i| ≤ coordSpan Y i := by
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · exact abs_sub_le_coordSpan_of_lt Y i hlt
  · rw [sub_self, abs_zero]
    exact coordSpan_nonneg Y i
  · rw [abs_sub_comm]
    exact abs_sub_le_coordSpan_of_lt Y i hgt

/-- When `2 ≤ N`, the pairwise coordinate span `coordSpan Y i` coincides with the difference
between the coordinatewise maximum and minimum $\max_k y_i^{(k)} - \min_l y_i^{(l)}$. -/
theorem coordSpan_eq_sup'_sub_inf' {N : ℕ} (hN : 2 ≤ N)
    (hUniv : (Finset.univ : Finset (Fin N)).Nonempty) (Y : Fin N → ι → ℝ) (i : ι) :
    coordSpan Y i =
      Finset.univ.sup' hUniv (fun k ↦ Y k i) -
        Finset.univ.inf' hUniv (fun l ↦ Y l i) := by
  have hne : (offDiagPairs N).Nonempty := offDiagPairs_nonempty_iff.mpr hN
  refine le_antisymm ?_ ?_
  · rw [coordSpan_of_nonempty Y i hne, Finset.sup'_le_iff]
    intro p _
    have h1_le : Y p.1 i ≤ Finset.univ.sup' hUniv (fun k ↦ Y k i) :=
      Finset.le_sup' (fun k ↦ Y k i) (Finset.mem_univ p.1)
    have h_le1 : Finset.univ.inf' hUniv (fun l ↦ Y l i) ≤ Y p.1 i :=
      Finset.inf'_le (fun l ↦ Y l i) (Finset.mem_univ p.1)
    have h2_le : Y p.2 i ≤ Finset.univ.sup' hUniv (fun k ↦ Y k i) :=
      Finset.le_sup' (fun k ↦ Y k i) (Finset.mem_univ p.2)
    have h_le2 : Finset.univ.inf' hUniv (fun l ↦ Y l i) ≤ Y p.2 i :=
      Finset.inf'_le (fun l ↦ Y l i) (Finset.mem_univ p.2)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hUniv (fun k ↦ Y k i)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' hUniv (fun l ↦ Y l i)
    rw [hk, hl]
    exact (le_abs_self (Y k i - Y l i)).trans (abs_sub_le_coordSpan Y i k l)

/-- Translation invariance of `coordSpan`. -/
theorem coordSpan_add_const {N : ℕ} (Y : Fin N → ι → ℝ) (c : ι → ℝ) (i : ι) :
    coordSpan (fun k j ↦ Y k j + c j) i = coordSpan Y i := by
  simp only [coordSpan_def, add_sub_add_right_eq_sub]

/-- Nonnegative scalar homogeneity of `coordSpan`: for `0 ≤ a`,
`coordSpan (fun k j ↦ a * Y k j) i = a * coordSpan Y i`. -/
theorem coordSpan_smul_nonneg {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (Y : Fin N → ι → ℝ) (i : ι) :
    coordSpan (fun k j ↦ a * Y k j) i = a * coordSpan Y i := by
  by_cases h : (offDiagPairs N).Nonempty
  · rw [coordSpan_of_nonempty _ i h, coordSpan_of_nonempty Y i h]
    have hterm :
        ∀ p : Fin N × Fin N, |a * Y p.1 i - a * Y p.2 i| = a * |Y p.1 i - Y p.2 i| := by
      intro p
      rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    simp_rw [hterm]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le h _ fun p hp ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun q : Fin N × Fin N ↦ |Y q.1 i - Y q.2 i|) hp) ha
    · obtain ⟨p, hp, heq⟩ :=
        Finset.exists_mem_eq_sup' h (fun q : Fin N × Fin N ↦ |Y q.1 i - Y q.2 i|)
      rw [heq]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ a * |Y q.1 i - Y q.2 i|) hp
  · simp [coordSpan_def, h]

variable [Fintype ι] [Nonempty ι]

/-- Span metric $\mathrm{Span}(Y) = \min_{1 \le i \le m} \max_{1 \le k < l \le N}
|y_i^{(k)} - y_i^{(l)}|$ (Appendix A.3, Group 1, item 7, Eq. 15, lines 774–776). -/
noncomputable def spanMetric {N : ℕ} (Y : Fin N → ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ coordSpan Y i)

/-- Definitional equality for `spanMetric`. -/
theorem spanMetric_def {N : ℕ} (Y : Fin N → ι → ℝ) :
    spanMetric Y = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ coordSpan Y i) := by rfl

/-- Evaluation lemma for `spanMetric`. -/
@[simp, grind =]
theorem spanMetric_apply {N : ℕ} (Y : Fin N → ι → ℝ) :
    spanMetric Y = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ coordSpan Y i) := by rfl

/-- `spanMetric Y` is always nonnegative. -/
theorem spanMetric_nonneg {N : ℕ} (Y : Fin N → ι → ℝ) : 0 ≤ spanMetric Y :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ coordSpan_nonneg Y i

/-- For every objective coordinate `i : ι`, `spanMetric Y ≤ coordSpan Y i`. -/
theorem spanMetric_le_coordSpan {N : ℕ} (Y : Fin N → ι → ℝ) (i : ι) :
    spanMetric Y ≤ coordSpan Y i :=
  Finset.inf'_le (fun j ↦ coordSpan Y j) (Finset.mem_univ i)

/-- Translation invariance of `spanMetric`. -/
theorem spanMetric_add_const {N : ℕ} (Y : Fin N → ι → ℝ) (c : ι → ℝ) :
    spanMetric (fun k i ↦ Y k i + c i) = spanMetric Y := by
  simp only [spanMetric_apply, coordSpan_add_const]

/-- Nonnegative scalar homogeneity of `spanMetric`: for `0 ≤ a`,
`spanMetric (fun k i ↦ a * Y k i) = a * spanMetric Y`. -/
theorem spanMetric_smul_nonneg {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (Y : Fin N → ι → ℝ) :
    spanMetric (fun k i ↦ a * Y k i) = a * spanMetric Y := by
  simp only [spanMetric_apply, coordSpan_smul_nonneg ha]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀, heq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ coordSpan Y i)
    rw [heq]
    exact Finset.inf'_le (fun i ↦ a * coordSpan Y i) hi₀
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ coordSpan Y j) hi) ha

end SpanMetric

/-! ### Group 2, Item 1: Penalty-Based Intersection (`pbiMetric`, Eq. 16, lines 781–783) -/

section PBIMetric

variable {ι : Type*} [Fintype ι]

/-- Along-preference projection distance
$$d_1 = \frac{\langle y - z, \lambda \rangle}{\|\lambda\|_2}$$
in the Penalty-Based Intersection (PBI) metric (Appendix A.3, Group 2, item 1, Eq. 16,
lines 781–783). -/
noncomputable def pbiMetricD1 (lam z y : ι → ℝ) : ℝ :=
  (∑ i, (y i - z i) * lam i) / Real.sqrt (∑ i, lam i ^ 2)

/-- Definitional equality for `pbiMetricD1`. -/
theorem pbiMetricD1_def (lam z y : ι → ℝ) :
    pbiMetricD1 lam z y = (∑ i, (y i - z i) * lam i) / Real.sqrt (∑ i, lam i ^ 2) := by rfl

/-- Evaluation lemma for `pbiMetricD1`. -/
@[simp, grind =]
theorem pbiMetricD1_apply (lam z y : ι → ℝ) :
    pbiMetricD1 lam z y = (∑ i, (y i - z i) * lam i) / Real.sqrt (∑ i, lam i ^ 2) := by rfl

/-- Scale-normalized orthogonal distance
$$d_2 = \left\|y - \left(d_1 \frac{\lambda}{\|\lambda\|_2} + z\right)\right\|_2$$
from `y` to the preference line through `z` along `lam` in the Penalty-Based Intersection (PBI)
metric (Appendix A.3, Group 2, item 1, Eq. 16, lines 781–783). -/
noncomputable def pbiMetricD2 (lam z y : ι → ℝ) : ℝ :=
  Real.sqrt
    (∑ i, (y i - ((pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) * lam i + z i)) ^ 2)

/-- Definitional equality for `pbiMetricD2`. -/
theorem pbiMetricD2_def (lam z y : ι → ℝ) :
    pbiMetricD2 lam z y =
      Real.sqrt
        (∑ i, (y i - ((pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) * lam i + z i)) ^ 2) := by
  rfl

/-- Evaluation lemma for `pbiMetricD2`. -/
@[simp, grind =]
theorem pbiMetricD2_apply (lam z y : ι → ℝ) :
    pbiMetricD2 lam z y =
      Real.sqrt
        (∑ i, (y i - ((pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) * lam i + z i)) ^ 2) := by
  rfl

/-- `pbiMetricD2 lam z y` is always nonnegative. -/
theorem pbiMetricD2_nonneg (lam z y : ι → ℝ) : 0 ≤ pbiMetricD2 lam z y :=
  Real.sqrt_nonneg _

/-- Literal unnormalized formula $d_2^{\mathrm{raw}} = \|y - (d_1 \lambda + z)\|_2$ as printed in
Eq. 16 (line 782), which coincides with `pbiMetricD2` whenever $\|\lambda\|_2 = 1$. -/
noncomputable def pbiMetricD2Raw (lam z y : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (y i - (pbiMetricD1 lam z y * lam i + z i)) ^ 2)

/-- Definitional equality for `pbiMetricD2Raw`. -/
theorem pbiMetricD2Raw_def (lam z y : ι → ℝ) :
    pbiMetricD2Raw lam z y =
      Real.sqrt (∑ i, (y i - (pbiMetricD1 lam z y * lam i + z i)) ^ 2) := by rfl

/-- Evaluation lemma for `pbiMetricD2Raw`. -/
@[simp, grind =]
theorem pbiMetricD2Raw_apply (lam z y : ι → ℝ) :
    pbiMetricD2Raw lam z y =
      Real.sqrt (∑ i, (y i - (pbiMetricD1 lam z y * lam i + z i)) ^ 2) := by rfl

/-- When the preference vector `lam` has unit Euclidean norm ($\|\lambda\|_2 = 1$), the literal
Eq. 16 formula `pbiMetricD2Raw` coincides with `pbiMetricD2`. -/
theorem pbiMetricD2Raw_eq_pbiMetricD2_of_unit {lam : ι → ℝ}
    (hlam : Real.sqrt (∑ i, lam i ^ 2) = 1) (z y : ι → ℝ) :
    pbiMetricD2Raw lam z y = pbiMetricD2 lam z y := by
  simp only [pbiMetricD2Raw_apply, pbiMetricD2_apply, hlam, div_one]

/-- Penalty-Based Intersection metric $\mathrm{PBI}_\mu(\lambda, z, y) = d_1 + \mu d_2$
(Appendix A.3, Group 2, item 1, Eq. 16, lines 781–783). -/
noncomputable def pbiMetric (mu : ℝ) (lam z y : ι → ℝ) : ℝ :=
  pbiMetricD1 lam z y + mu * pbiMetricD2 lam z y

/-- Definitional equality for `pbiMetric`. -/
theorem pbiMetric_def (mu : ℝ) (lam z y : ι → ℝ) :
    pbiMetric mu lam z y = pbiMetricD1 lam z y + mu * pbiMetricD2 lam z y := by rfl

/-- Evaluation lemma for `pbiMetric`. -/
@[simp, grind =]
theorem pbiMetric_apply (mu : ℝ) (lam z y : ι → ℝ) :
    pbiMetric mu lam z y = pbiMetricD1 lam z y + mu * pbiMetricD2 lam z y := by rfl

/-- Explicit counterexample on the positive simplex $\boldsymbol{\Delta}_2^+$ showing that the
unnormalized Eq. 16 formula `pbiMetricD2Raw` (`main.tex:782`) diverges from `pbiMetricD2` along a
preference ray: for $\lambda = (1/2, 1/2) \in \boldsymbol{\Delta}_2^+$, $z = (0, 0)$,
$y = (1, 1) = z + 2\lambda$, and $\mu = 1$, `pbiMetricD2` vanishes whereas `pbiMetricD2Raw > 0`,
violating both orthogonal vanishing along the preference ray and the Pythagorean identity
$d_1^2 + d_2^2 = \|y - z\|_2^2$. -/
theorem exists_posSimplexSet_ray_pbiMetricD2Raw_ne_zero :
    ∃ (lam z y : Fin 2 → ℝ) (mu : ℝ),
      0 < mu ∧
      lam ∈ posSimplexSet (Fin 2) ∧
      (∃ t : ℝ, 0 < t ∧ y = fun i ↦ z i + t * lam i) ∧
      pbiMetricD2 lam z y = 0 ∧
      0 < pbiMetricD2Raw lam z y ∧
      pbiMetricD2Raw lam z y ≠ pbiMetricD2 lam z y ∧
      pbiMetricD1 lam z y ^ 2 + pbiMetricD2Raw lam z y ^ 2 ≠ ∑ i, (y i - z i) ^ 2 ∧
      pbiMetricD1 lam z y + mu * pbiMetricD2Raw lam z y ≠ pbiMetric mu lam z y := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z : Fin 2 → ℝ := ![0, 0]
  let y : Fin 2 → ℝ := ![1, 1]
  let mu : ℝ := 1
  let s : ℝ := Real.sqrt (1 / 2)
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hs_gt : 1 / 2 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsum_lam : ∑ i, lam i ^ 2 = 1 / 2 := by
    simp only [lam, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdot : ∑ i, (y i - z i) * lam i = 1 := by
    simp only [lam, z, y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hd1 : pbiMetricD1 lam z y = 2 * s := by
    rw [pbiMetricD1_apply, hdot, hsum_lam]
    change 1 / s = 2 * s
    rw [div_eq_iff hs_ne]
    linarith [hs_sq]
  have hd2 : pbiMetricD2 lam z y = 0 := by
    rw [pbiMetricD2_apply, hd1, hsum_lam]
    change Real.sqrt (∑ i, (y i - ((2 * s / s) * lam i + z i)) ^ 2) = 0
    rw [mul_div_cancel_right₀ 2 hs_ne]
    have hzero : (∑ i, (y i - (2 * lam i + z i)) ^ 2) = 0 := by
      simp only [lam, z, y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hzero, Real.sqrt_zero]
  have hsum_raw :
      (∑ i, (y i - (pbiMetricD1 lam z y * lam i + z i)) ^ 2) = (2 * s - 1) ^ 2 := by
    rw [hd1]
    calc
      (∑ i, (y i - ((2 * s) * lam i + z i)) ^ 2)
        = 2 * (1 - s) ^ 2 := by
            simp only [lam, z, y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
      _ = 2 - 4 * s + 2 * s ^ 2 := by ring
      _ = 4 * s ^ 2 - 4 * s + 1 := by rw [hs_sq]; ring
      _ = (2 * s - 1) ^ 2 := by ring
  have hd2_raw : pbiMetricD2Raw lam z y = 2 * s - 1 := by
    rw [pbiMetricD2Raw_apply, hsum_raw, Real.sqrt_sq (by linarith)]
  have hray : ∃ t : ℝ, 0 < t ∧ y = fun i ↦ z i + t * lam i := by
    refine ⟨2, by norm_num, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [lam, z, y]
  have hsum_yz : ∑ i, (y i - z i) ^ 2 = 2 := by
    simp only [y, z, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨lam, z, y, mu, by norm_num, half_half_mem_posSimplexSet, hray, hd2, ?_, ?_, ?_, ?_⟩
  · rw [hd2_raw]
    linarith
  · rw [hd2_raw, hd2]
    linarith
  · intro heq
    rw [hd1, hd2_raw, hsum_yz] at heq
    have hs_eq : s = 3 / 4 := by
      have hpoly : (2 * s) ^ 2 + (2 * s - 1) ^ 2 = 8 * s ^ 2 - 4 * s + 1 := by ring
      rw [hpoly, hs_sq] at heq
      linarith
    have hsq_bad : s ^ 2 = 9 / 16 := by rw [hs_eq]; norm_num
    linarith
  · rw [pbiMetric_apply, hd1, hd2, hd2_raw]
    dsimp [mu]
    linarith

/-- Pythagorean orthogonal decomposition for the PBI distance components: for any preference vector
with $\|\lambda\|_2 \ne 0$,
$$d_1^2 + d_2^2 = \|y - z\|_2^2.$$ -/
theorem pbiMetricD1_sq_add_pbiMetricD2_sq {lam : ι → ℝ}
    (hlam : Real.sqrt (∑ i, lam i ^ 2) ≠ 0) (z y : ι → ℝ) :
    pbiMetricD1 lam z y ^ 2 + pbiMetricD2 lam z y ^ 2 = ∑ i, (y i - z i) ^ 2 := by
  have halg : ∀ (s A B : ℝ), s ≠ 0 → s ^ 2 = B →
      (A / s) ^ 2 + ((∑ i, (y i - z i) ^ 2) - 2 * ((A / s) / s) * A + ((A / s) / s) ^ 2 * B) =
        ∑ i, (y i - z i) ^ 2 := by
    intro s A B hs hsB
    rw [← hsB]
    field_simp
    ring
  have hsum_lam_nonneg : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i)
  have hs_sq : Real.sqrt (∑ i, lam i ^ 2) ^ 2 = ∑ i, lam i ^ 2 := Real.sq_sqrt hsum_lam_nonneg
  have hd2_sq :
      pbiMetricD2 lam z y ^ 2 =
        (∑ i, (y i - z i) ^ 2) -
          2 * (pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) *
            (∑ i, (y i - z i) * lam i) +
          (pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) ^ 2 * (∑ i, lam i ^ 2) := by
    rw [pbiMetricD2_apply, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    calc
      (∑ i, (y i - ((pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) * lam i + z i)) ^ 2) =
          ∑ i, ((y i - z i) ^ 2 -
            2 * (pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) * ((y i - z i) * lam i) +
            (pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) ^ 2 * lam i ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, (y i - z i) ^ 2) -
            2 * (pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) *
              (∑ i, (y i - z i) * lam i) +
            (pbiMetricD1 lam z y / Real.sqrt (∑ j, lam j ^ 2)) ^ 2 * (∑ i, lam i ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hd2_sq, pbiMetricD1_apply]
  exact halg (Real.sqrt (∑ i, lam i ^ 2)) (∑ i, (y i - z i) * lam i) (∑ i, lam i ^ 2) hlam hs_sq

/-- Along the preference ray `y = fun i ↦ z i + t * lam i`, `pbiMetricD1 lam z y` evaluates to
`t * ‖lam‖₂`. -/
theorem pbiMetricD1_of_ray {lam z y : ι → ℝ} {t : ℝ} (hy : y = fun i ↦ z i + t * lam i)
    (hlam : Real.sqrt (∑ i, lam i ^ 2) ≠ 0) :
    pbiMetricD1 lam z y = t * Real.sqrt (∑ i, lam i ^ 2) := by
  subst hy
  have halg : ∀ (s B : ℝ), s ≠ 0 → s ^ 2 = B → (t * B) / s = t * s := by
    intro s B hs hsB
    rw [← hsB]
    field_simp
  have hsum_lam_nonneg : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i)
  have hnum : (∑ i, (z i + t * lam i - z i) * lam i) = t * (∑ i, lam i ^ 2) := by
    calc
      (∑ i, (z i + t * lam i - z i) * lam i) = ∑ i, t * lam i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = t * (∑ i, lam i ^ 2) := by rw [← Finset.mul_sum]
  rw [pbiMetricD1_apply, hnum]
  exact halg (Real.sqrt (∑ i, lam i ^ 2)) (∑ i, lam i ^ 2) hlam (Real.sq_sqrt hsum_lam_nonneg)

/-- Along the preference ray `y = fun i ↦ z i + t * lam i`, the orthogonal distance
`pbiMetricD2 lam z y` vanishes. -/
theorem pbiMetricD2_eq_zero_of_ray {lam z y : ι → ℝ} {t : ℝ} (hy : y = fun i ↦ z i + t * lam i)
    (hlam : Real.sqrt (∑ i, lam i ^ 2) ≠ 0) :
    pbiMetricD2 lam z y = 0 := by
  have hd1 := pbiMetricD1_of_ray hy hlam
  subst hy
  rw [pbiMetricD2_apply, hd1, mul_div_cancel_right₀ t hlam]
  have hzero :
      (∑ i, (z i + t * lam i - (t * lam i + z i)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ring
  rw [hzero, Real.sqrt_zero]

/-- Along the preference ray `y = fun i ↦ z i + t * lam i`, `pbiMetric mu lam z y` evaluates to
`t * ‖lam‖₂`. -/
theorem pbiMetric_of_ray (mu : ℝ) {lam z y : ι → ℝ} {t : ℝ} (hy : y = fun i ↦ z i + t * lam i)
    (hlam : Real.sqrt (∑ i, lam i ^ 2) ≠ 0) :
    pbiMetric mu lam z y = t * Real.sqrt (∑ i, lam i ^ 2) := by
  rw [pbiMetric_apply, pbiMetricD1_of_ray hy hlam, pbiMetricD2_eq_zero_of_ray hy hlam,
    mul_zero, add_zero]

/-- Joint shift invariance of `pbiMetricD1` under translating both `y` and `z`. -/
theorem pbiMetricD1_add_const (lam z y c : ι → ℝ) :
    pbiMetricD1 lam (z + c) (y + c) = pbiMetricD1 lam z y := by
  simp only [pbiMetricD1_apply, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Joint shift invariance of `pbiMetricD2` under translating both `y` and `z`. -/
theorem pbiMetricD2_add_const (lam z y c : ι → ℝ) :
    pbiMetricD2 lam (z + c) (y + c) = pbiMetricD2 lam z y := by
  rw [pbiMetricD2_apply, pbiMetricD2_apply, pbiMetricD1_add_const]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Pi.add_apply]
  ring_nf

/-- Joint shift invariance of `pbiMetric` under translating both `y` and `z`. -/
theorem pbiMetric_add_const (mu : ℝ) (lam z y c : ι → ℝ) :
    pbiMetric mu lam (z + c) (y + c) = pbiMetric mu lam z y := by
  simp only [pbiMetric_apply, pbiMetricD1_add_const, pbiMetricD2_add_const]

/-- Canonical `EuclideanSpace ℝ ι` expression for `pbiMetricD1`. -/
theorem pbiMetricD1_eq_inner_div_norm (lam z y : ι → ℝ) :
    pbiMetricD1 lam z y =
      inner ℝ (WithLp.toLp 2 (y - z)) (WithLp.toLp 2 lam) / ‖WithLp.toLp 2 lam‖ := by
  rw [pbiMetricD1_apply, PiLp.inner_apply, EuclideanSpace.norm_eq]
  simp [Pi.sub_apply, Real.norm_eq_abs, sq_abs, mul_comm]

/-- Canonical `EuclideanSpace ℝ ι` expression for `pbiMetricD2`. -/
theorem pbiMetricD2_eq_norm (lam z y : ι → ℝ) :
    pbiMetricD2 lam z y =
      ‖WithLp.toLp 2 y -
        ((pbiMetricD1 lam z y / ‖WithLp.toLp 2 lam‖) • WithLp.toLp 2 lam +
          WithLp.toLp 2 z)‖ := by
  rw [pbiMetricD2_apply, EuclideanSpace.norm_eq]
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]

end PBIMetric

/-! ### Group 2, Item 2: Inner Product (`ipMetric`, Eq. 17, Appendix A.3, lines 784–787) -/

section InnerProductMetric

variable {ι : Type*} [Fintype ι]

/-- Inner Product metric
$\mathrm{IP}(y, \lambda) = \langle y, \lambda \rangle = \sum_i y_i \lambda_i$
(Appendix A.3, Group 2, item 2, Eq. 17, lines 784–787). -/
def ipMetric (y lam : ι → ℝ) : ℝ :=
  ∑ i, y i * lam i

/-- Definitional equality for `ipMetric`. -/
theorem ipMetric_def (y lam : ι → ℝ) :
    ipMetric y lam = ∑ i, y i * lam i := by rfl

/-- Evaluation lemma for `ipMetric`. -/
@[simp, grind =]
theorem ipMetric_apply (y lam : ι → ℝ) :
    ipMetric y lam = ∑ i, y i * lam i := by rfl

/-- Symmetry of `ipMetric`. -/
theorem ipMetric_comm (y lam : ι → ℝ) :
    ipMetric y lam = ipMetric lam y := by
  simp only [ipMetric_apply, mul_comm]

/-- Left additivity of `ipMetric`. -/
theorem ipMetric_add_left (y₁ y₂ lam : ι → ℝ) :
    ipMetric (y₁ + y₂) lam = ipMetric y₁ lam + ipMetric y₂ lam := by
  simp only [ipMetric_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `ipMetric`. -/
theorem ipMetric_smul_left (c : ℝ) (y lam : ι → ℝ) :
    ipMetric (c • y) lam = c * ipMetric y lam := by
  simp only [ipMetric_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Canonical `EuclideanSpace ℝ ι` inner-product bridge for `ipMetric`. -/
theorem ipMetric_eq_inner (y lam : ι → ℝ) :
    ipMetric y lam = inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 lam) := by
  rw [ipMetric_apply, PiLp.inner_apply]
  simp [mul_comm]

/-- Bridge between `ipMetric` and `Multiobjective.weightedObj`:
`ipMetric (L θ) lam = weightedObj lam L θ`. -/
theorem ipMetric_eq_weightedObj {U : Type*} (lam : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    ipMetric (L θ) lam = weightedObj lam L θ := by
  simp only [ipMetric_apply, weightedObj_apply, mul_comm]

end InnerProductMetric

/-! ### Group 2, Item 3: Cross Angle (`crossAngleMetric`, Eq. 18, Appendix A.3, lines 788–791) -/

section CrossAngleMetric

/-- Cross Angle metric
$\vartheta(y, \lambda) = |\arctan(y_2 / y_1) - \arctan(\lambda_2 / \lambda_1)|$
for bi-objective vectors `y lam : Fin 2 → ℝ` (Appendix A.3, Group 2, item 3, Eq. 18,
lines 788–791). -/
noncomputable def crossAngleMetric (y lam : Fin 2 → ℝ) : ℝ :=
  |Real.arctan (y 1 / y 0) - Real.arctan (lam 1 / lam 0)|

/-- Definitional equality for `crossAngleMetric`. -/
theorem crossAngleMetric_def (y lam : Fin 2 → ℝ) :
    crossAngleMetric y lam = |Real.arctan (y 1 / y 0) - Real.arctan (lam 1 / lam 0)| := by rfl

/-- Evaluation lemma for `crossAngleMetric`. -/
@[simp, grind =]
theorem crossAngleMetric_apply (y lam : Fin 2 → ℝ) :
    crossAngleMetric y lam = |Real.arctan (y 1 / y 0) - Real.arctan (lam 1 / lam 0)| := by rfl

/-- `crossAngleMetric y lam` is always nonnegative. -/
theorem crossAngleMetric_nonneg (y lam : Fin 2 → ℝ) : 0 ≤ crossAngleMetric y lam :=
  abs_nonneg _

/-- The cross angle between a vector and itself is `0`. -/
theorem crossAngleMetric_self (y : Fin 2 → ℝ) : crossAngleMetric y y = 0 := by
  simp [crossAngleMetric_apply]

/-- Symmetry of `crossAngleMetric`. -/
theorem crossAngleMetric_comm (y lam : Fin 2 → ℝ) :
    crossAngleMetric y lam = crossAngleMetric lam y := by
  simp only [crossAngleMetric_apply, abs_sub_comm]

/-- Triangle inequality for `crossAngleMetric`. -/
theorem crossAngleMetric_triangle (y z lam : Fin 2 → ℝ) :
    crossAngleMetric y lam ≤ crossAngleMetric y z + crossAngleMetric z lam :=
  abs_sub_le (Real.arctan (y 1 / y 0)) (Real.arctan (z 1 / z 0)) (Real.arctan (lam 1 / lam 0))

/-- Since `arctan` takes values in `(-π / 2, π / 2)`, `crossAngleMetric y lam < π`. -/
theorem crossAngleMetric_lt_pi (y lam : Fin 2 → ℝ) :
    crossAngleMetric y lam < Real.pi := by
  rw [crossAngleMetric_apply, abs_lt]
  have h1 := Real.neg_pi_div_two_lt_arctan (y 1 / y 0)
  have h2 := Real.arctan_lt_pi_div_two (y 1 / y 0)
  have h3 := Real.neg_pi_div_two_lt_arctan (lam 1 / lam 0)
  have h4 := Real.arctan_lt_pi_div_two (lam 1 / lam 0)
  constructor <;> linarith

/-- `crossAngleMetric y lam = 0` if and only if `y 1 / y 0 = lam 1 / lam 0`. -/
theorem crossAngleMetric_eq_zero_iff (y lam : Fin 2 → ℝ) :
    crossAngleMetric y lam = 0 ↔ y 1 / y 0 = lam 1 / lam 0 := by
  rw [crossAngleMetric_apply, abs_eq_zero, sub_eq_zero, Real.arctan_injective.eq_iff]

/-- Guarded collinearity characterization for `crossAngleMetric`: when `y 0 ≠ 0` and
`lam 0 ≠ 0`, `crossAngleMetric y lam = 0` if and only if the $2 \times 2$ cross-product
determinant `y 1 * lam 0 - lam 1 * y 0` vanishes (`y 1 * lam 0 = lam 1 * y 0`). -/
theorem crossAngleMetric_eq_zero_iff_det_eq_zero {y lam : Fin 2 → ℝ}
    (hy0 : y 0 ≠ 0) (hlam0 : lam 0 ≠ 0) :
    crossAngleMetric y lam = 0 ↔ y 1 * lam 0 = lam 1 * y 0 := by
  rw [crossAngleMetric_eq_zero_iff, div_eq_div_iff hy0 hlam0]

/-- Nonzero left ray-scaling invariance of `crossAngleMetric`. -/
theorem crossAngleMetric_smul_left {c : ℝ} (hc : c ≠ 0) (y lam : Fin 2 → ℝ) :
    crossAngleMetric (c • y) lam = crossAngleMetric y lam := by
  simp only [crossAngleMetric_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- Nonzero right ray-scaling invariance of `crossAngleMetric`. -/
theorem crossAngleMetric_smul_right {c : ℝ} (hc : c ≠ 0) (y lam : Fin 2 → ℝ) :
    crossAngleMetric y (c • lam) = crossAngleMetric y lam := by
  simp only [crossAngleMetric_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- The cross angle between a vector `lam` and any nonzero scalar multiple `c • lam` is `0`. -/
theorem crossAngleMetric_smul_self {c : ℝ} (hc : c ≠ 0) (lam : Fin 2 → ℝ) :
    crossAngleMetric (c • lam) lam = 0 := by
  rw [crossAngleMetric_smul_left hc, crossAngleMetric_self]

end CrossAngleMetric

end Papers.arxiv_2409_02969
