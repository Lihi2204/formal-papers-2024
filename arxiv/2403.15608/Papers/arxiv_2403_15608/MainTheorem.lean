module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Constructions.CylinderPremeasure
public import Papers.arxiv_2403_15608.BoundedOverlap
public import Papers.arxiv_2403_15608.CorePressure

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Banach-Limit Symbolic Measures and Dimension Bounds for $S$-Gap Subfractals

This module completes Section 1 (unnumbered main theorem) and Section 4 of Elizabeth Sattler,
*"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts"*
(`arXiv:2403.15608v1`):

1. **Symbolic cylinder ratios $\nu_n$, Banach-limit premeasure $\nu$, Kolmogorov measure $\xi$,
   and subfractal measure $\mu_h$**:
   `Papers.arxiv_2403_15608.sGapCylinderRatio` formalizes
   $\nu_n([\![\omega]\!]) = (\sum_{\omega\tau \in \mathcal{L}_{n+|\omega|}(X_S)} c_{\omega\tau}^h)
   / (\sum_{\tau \in \mathcal{L}_{n+|\omega|}(X_S)} c_\tau^h)$ at $h = \mathrm{sGapPressureZero}$,
   establishing $[0, 1]$ bounds, vanishing outside $\mathcal{L}(X_S)$, the $K_2 c_\omega^h$ upper
   bound, and one-step binary additivity $\nu_n([\![\omega 0]\!]) + \nu_n([\![\omega 1]\!]) =
   \nu_{n+1}([\![\omega]\!])$. Applying any shift-invariant Banach limit `Lim` to the bounded
   sequence `sGapCylinderRatioBoundedSeq` yields the normalized binary premeasure
   `sGapCylinderWeight`, its Carathéodory--Kolmogorov Borel probability extension
   `sGapSymbolicMeasure` supported on $X_S$, and the pushforward Borel probability measure
   `sGapSubfractalMeasure` supported on $\mathcal{F}_{X_S}$.
2. **Unconditional upper dimension bounds, planar Open Set Condition counterexample, and repaired
   two-sided main theorems**:
   `sGap_subfractal_upper_bounds` and `sGap_subfractal_upper_bounds_pressure_eq_zero` establish
   $\dim_{\mathrm{H}}(\mathcal{F}_{X_S}) \le \underline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S}) \le
   \overline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S}) \le H$ unconditionally for every hyperbolic
   bi-Lipschitz IFS. `shearCounterexample_goldenMean_lt_pressureZero` packages the planar shear IFS
   refutation of the lower bound and stopping-word bounded overlap under the Open Set Condition
   alone on the Golden Mean shift. Full two-sided bounds
   $h \le \dim_{\mathrm{H}}(\mathcal{F}_{X_S}), \underline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S}),
   \overline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S}) \le H$ are proved in both `sGapPressureZero`
   and `sGapPressure = 0` formulations under strong separation
   (`sGap_subfractal_dim_bounds_of_disjoint`), conformal IFSs
   (`sGap_subfractal_dim_bounds_of_isConformalIFS`), and contracting-similarity IFSs satisfying
   Sattler's Open Set Condition (`sGap_subfractal_dim_eq_of_similarity_osc`).
3. **Concrete non-vacuity and intended-domain witnesses**:
   non-soficity `not_primeGapSubshift_isSofic` of `primeGapSubshift`, exact dimension formulas with
   $0 < \dim_{\mathrm{H}}(\mathcal{F}_{X_S}) < 1$ for `cantorIFS` on the Golden Mean shift and on
   `primeGapSubshift`, and a genuinely nonlinear polynomial bi-Lipschitz IFS `nonlinearCantorIFS`
   with $0 < h < H < 1$ strictly on `primeGapSubshift`.

## Main declarations

- `Papers.arxiv_2403_15608.sGapCylinderRatio`,
  `Papers.arxiv_2403_15608.sGapCylinderRatioBoundedSeq`,
  `Papers.arxiv_2403_15608.sGapCylinderWeight`,
  `Papers.arxiv_2403_15608.isNormalizedBinaryPremeasure_sGapCylinderWeight`,
  `Papers.arxiv_2403_15608.sGapSymbolicMeasure`,
  `Papers.arxiv_2403_15608.sGapSymbolicMeasure_sGapSubshift_eq_one`,
  `Papers.arxiv_2403_15608.sGapSubfractalMeasure`,
  `Papers.arxiv_2403_15608.sGapSubfractalMeasure_subfractal_eq_one`.
- `Papers.arxiv_2403_15608.sGap_subfractal_upper_bounds`,
  `Papers.arxiv_2403_15608.sGap_subfractal_upper_bounds_pressure_eq_zero`,
  `Papers.arxiv_2403_15608.shearCounterexample_goldenMean_lt_pressureZero`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_bounds_of_disjoint`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_bounds_of_disjoint_pressure_eq_zero`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_bounds_of_isConformalIFS`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_bounds_of_isConformalIFS_pressure_eq_zero`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_eq_of_similarity_osc`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_eq_of_similarity_osc_pressure_eq_zero`,
  `Papers.arxiv_2403_15608.sGap_subfractal_dim_bounds_of_similarity_osc_pressure_eq_zero`.
- `Papers.arxiv_2403_15608.not_primeGapSubshift_isSofic`,
  `Papers.arxiv_2403_15608.sGapPressureZero_strictMono`,
  `Papers.arxiv_2403_15608.cantorIFS_goldenMean_dim_bounds`,
  `Papers.arxiv_2403_15608.cantorIFS_primeGapSubshift_dim_bounds`,
  `Papers.arxiv_2403_15608.nonlinearCantorIFS`,
  `Papers.arxiv_2403_15608.isBiLipschitzIFS_nonlinearCantorIFS`,
  `Papers.arxiv_2403_15608.nonlinearCantorIFS_primeGapSubshift_dim_bounds`.

## Source correspondence

- `sgapsubshifts.tex`, Section 1 (lines 68--74, unnumbered main theorem) and Section 4
  (lines 357--425): `sGap_subfractal_upper_bounds`,
  `sGap_subfractal_upper_bounds_pressure_eq_zero`,
  `sGap_subfractal_dim_bounds_of_disjoint`,
  `sGap_subfractal_dim_bounds_of_disjoint_pressure_eq_zero`,
  `sGap_subfractal_dim_bounds_of_isConformalIFS`,
  `sGap_subfractal_dim_bounds_of_isConformalIFS_pressure_eq_zero`,
  `sGap_subfractal_dim_eq_of_similarity_osc`,
  `sGap_subfractal_dim_bounds_of_similarity_osc_pressure_eq_zero`.
- `sgapsubshifts.tex`, Section 4 (lines 334--350): `sGapCylinderRatio`,
  `sGapCylinderRatio_le_mul_wordProd`, `sum_sGapCylinderRatio_append_bool`,
  `sGapCylinderRatioBoundedSeq`, `sGapCylinderWeight`,
  `isNormalizedBinaryPremeasure_sGapCylinderWeight`, `sGapSymbolicMeasure`,
  `sGapSymbolicMeasure_sGapSubshift_eq_one`, `sGapSubfractalMeasure`,
  `sGapSubfractalMeasure_subfractal_eq_one`.

## Formalization Notes

- As documented in `BoundedOverlap.lean` and packaged on the Golden Mean shift in
  `shearCounterexample_goldenMean_lt_pressureZero`, the lower bound $h \le
  \dim_{\mathrm{H}}(\mathcal{F}_{X(S)})$ and uniform stopping-word overlap bound asserted in
  `sgapsubshifts.tex` (Section 4, lines 353 and 357--394) do not hold for arbitrary hyperbolic
  bi-Lipschitz IFSs under the Open Set Condition alone; they hold unconditionally under strong
  separation, conformality with the Open Set Condition and cone condition, or similarity
  contractions with the Open Set Condition, while the upper bound $\overline{\dim}_{\mathrm{B}}
  (\mathcal{F}_{X(S)}) \le H$ holds unconditionally without the Open Set Condition.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_15608

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Symbolic Cylinder Ratios $\nu_n$, Banach-Limit Premeasure $\nu$, and Measures -/

section SymbolicAndSubfractalMeasures

/-- Finite-horizon symbolic cylinder ratio
$\nu_n([\![w]\!]) = (\sum_{u \in \mathcal{L}_{n+|w|}(X_S),\, w <+: u} c_u^h) /
(\sum_{u \in \mathcal{L}_{n+|w|}(X_S)} c_u^h)$ at the lower pressure zero
$h = \mathrm{sGapPressureZero}\;S\;c$. -/
def sGapCylinderRatio (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) (n : ℕ) : ℝ :=
  (∑ u ∈ (sGapLangFinset S (n + w.length)).filter (w <+: ·),
    (Dynamics.wordProd c u) ^ (sGapPressureZero S c)) /
    pressureSum (sGapSubshift S) c (n + w.length) (sGapPressureZero S c)

/-- Definitional expansion of `sGapCylinderRatio`. -/
theorem sGapCylinderRatio_def (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) (n : ℕ) :
    sGapCylinderRatio S c w n =
      (∑ u ∈ (sGapLangFinset S (n + w.length)).filter (w <+: ·),
        (Dynamics.wordProd c u) ^ (sGapPressureZero S c)) /
        pressureSum (sGapSubshift S) c (n + w.length) (sGapPressureZero S c) := rfl

/-- Nonnegativity `0 ≤ sGapCylinderRatio S c w n` for nonnegative contraction weights `0 ≤ c i`. -/
theorem sGapCylinderRatio_nonneg {S : Set ℕ} {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    (w : List Bool) (n : ℕ) : 0 ≤ sGapCylinderRatio S c w n := by
  rw [sGapCylinderRatio_def]
  exact div_nonneg
    (Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg hc u) _)
    (pressureSum_nonneg (sGapSubshift S) hc (n + w.length) _)

/-- Upper bound `sGapCylinderRatio S c w n ≤ 1` for nonnegative contraction weights `0 ≤ c i`. -/
theorem sGapCylinderRatio_le_one {S : Set ℕ} {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    (w : List Bool) (n : ℕ) : sGapCylinderRatio S c w n ≤ 1 := by
  rw [sGapCylinderRatio_def]
  rcases eq_or_lt_of_le
      (pressureSum_nonneg (sGapSubshift S) hc (n + w.length) (sGapPressureZero S c))
      with hD0 | hD_pos
  · rw [← hD0, div_zero]; exact zero_le_one
  · refine (div_le_one hD_pos).mpr ?_
    rw [pressureSum_def, ← sGapLangFinset_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
      Real.rpow_nonneg (Dynamics.wordProd_nonneg hc u) _

/-- At the empty word `[]`, `sGapCylinderRatio S c [] n = 1` whenever `S` is nonempty and
`0 < c i`. -/
@[simp] theorem sGapCylinderRatio_nil {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (n : ℕ) :
    sGapCylinderRatio S c [] n = 1 := by
  have hfilt : (sGapLangFinset S (n + ([] : List Bool).length)).filter ([] <+: ·) =
      subshiftLangFinset (sGapSubshift S) n := by
    rw [List.length_nil, Nat.add_zero, sGapLangFinset_def]
    exact Finset.filter_eq_self.mpr fun u _ ↦ List.nil_prefix
  rw [sGapCylinderRatio_def, hfilt, List.length_nil, Nat.add_zero, ← pressureSum_def]
  exact div_self (pressureSum_pos (sGapSubshift_nonempty hS) hc₀ n _).ne'

/-- Whenever `w ∉ prefixLanguage (sGapSubshift S)`, `sGapCylinderRatio S c w n = 0`. -/
theorem sGapCylinderRatio_eq_zero_of_not_mem {S : Set ℕ} (c : Bool → ℝ) {w : List Bool}
    (hw : w ∉ prefixLanguage (sGapSubshift S : Set (ℕ → Bool))) (n : ℕ) :
    sGapCylinderRatio S c w n = 0 := by
  have hempty : (sGapLangFinset S (n + w.length)).filter (w <+: ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u hu hpre ↦
      hw (mem_prefixLanguage_of_isPrefix hpre (mem_sGapLangFinset_iff.mp hu).2)
  rw [sGapCylinderRatio_def, hempty, Finset.sum_empty, zero_div]

/-- Uniform upper bound `sGapCylinderRatio S c w n ≤ K₂ * c_w^h` whenever level-$m$ pressure sums
at $h = \mathrm{sGapPressureZero}\;S\;c$ satisfy `1 ≤ pressureSum ... ≤ K₂`. -/
theorem sGapCylinderRatio_le_mul_wordProd {S : Set ℕ} {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K₂ : ℝ}
    (hK₂ : ∀ m : ℕ, 1 ≤ pressureSum (sGapSubshift S) c m (sGapPressureZero S c) ∧
      pressureSum (sGapSubshift S) c m (sGapPressureZero S c) ≤ K₂)
    (w : List Bool) (n : ℕ) :
    sGapCylinderRatio S c w n ≤ K₂ * (Dynamics.wordProd c w) ^ (sGapPressureZero S c) := by
  classical
  let h : ℝ := sGapPressureZero S c
  let filt := (sGapLangFinset S (n + w.length)).filter (w <+: ·)
  have hinj : Set.InjOn (fun u : List Bool ↦ u.drop w.length) (filt : Set (List Bool)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases (Finset.mem_filter.mp hu₁).2 with ⟨t₁, rfl⟩
    rcases (Finset.mem_filter.mp hu₂).2 with ⟨t₂, rfl⟩
    dsimp only at heq
    rw [List.drop_left, List.drop_left] at heq
    rw [heq]
  have hsub : filt.image (fun u : List Bool ↦ u.drop w.length) ⊆
      subshiftLangFinset (sGapSubshift S) n := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have hu_mem : u ∈ subshiftLangFinset (sGapSubshift S) (w.length + n) := by
      rw [Nat.add_comm, ← sGapLangFinset_def]
      exact (Finset.mem_filter.mp hu).1
    exact drop_mem_subshiftLangFinset hu_mem
  have hnum_le : ∑ u ∈ filt, (Dynamics.wordProd c u) ^ h ≤
      K₂ * (Dynamics.wordProd c w) ^ h := by
    calc
      ∑ u ∈ filt, (Dynamics.wordProd c u) ^ h
          = ∑ u ∈ filt,
              (Dynamics.wordProd c w) ^ h * (Dynamics.wordProd c (u.drop w.length)) ^ h := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rcases (Finset.mem_filter.mp hu).2 with ⟨t, rfl⟩
            rw [List.drop_left, Dynamics.wordProd_append,
              Real.mul_rpow (Dynamics.wordProd_nonneg hc w) (Dynamics.wordProd_nonneg hc t)]
      _ = (Dynamics.wordProd c w) ^ h *
            ∑ v ∈ filt.image (fun u : List Bool ↦ u.drop w.length),
              (Dynamics.wordProd c v) ^ h := by
          rw [← Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Dynamics.wordProd c w) ^ h * pressureSum (sGapSubshift S) c n h := by
          rw [pressureSum_def]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦
              Real.rpow_nonneg (Dynamics.wordProd_nonneg hc v) h)
            (Real.rpow_nonneg (Dynamics.wordProd_nonneg hc w) h)
      _ ≤ (Dynamics.wordProd c w) ^ h * K₂ :=
          mul_le_mul_of_nonneg_left (hK₂ n).2
            (Real.rpow_nonneg (Dynamics.wordProd_nonneg hc w) h)
      _ = K₂ * (Dynamics.wordProd c w) ^ h := mul_comm _ _
  have hD_ge1 : 1 ≤ pressureSum (sGapSubshift S) c (n + w.length) h := (hK₂ (n + w.length)).1
  have hK₂_nn : 0 ≤ K₂ := (zero_le_one.trans (hK₂ 0).1).trans (hK₂ 0).2
  rw [sGapCylinderRatio_def]
  exact (div_le_iff₀ (zero_lt_one.trans_le hD_ge1)).mpr <|
    hnum_le.trans (le_mul_of_one_le_right
      (mul_nonneg hK₂_nn (Real.rpow_nonneg (Dynamics.wordProd_nonneg hc w) h)) hD_ge1)

/-- One-step binary splitting identity
$\nu_n([\![w 0]\!]) + \nu_n([\![w 1]\!]) = \nu_{n + 1}([\![w]\!])$. -/
theorem sum_sGapCylinderRatio_append_bool (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) (n : ℕ) :
    sGapCylinderRatio S c (w ++ [false]) n + sGapCylinderRatio S c (w ++ [true]) n =
      sGapCylinderRatio S c w (n + 1) := by
  have hlen_f : n + (w ++ [false]).length = w.length + 1 + n := by simp; omega
  have hlen_t : n + (w ++ [true]).length = w.length + 1 + n := by simp; omega
  have hlen_w : n + 1 + w.length = w.length + 1 + n := by omega
  rw [sGapCylinderRatio_def, sGapCylinderRatio_def, sGapCylinderRatio_def,
    sGapLangFinset_def, sGapLangFinset_def, sGapLangFinset_def,
    hlen_f, hlen_t, hlen_w, ← add_div,
    ← sum_filter_prefix_subshiftLangFinset_succ (Y := sGapSubshift S) (m := w.length) (k := n) rfl]

/-- The bounded real sequence `n ↦ sGapCylinderRatio S c w n` in `ℕ →ᵇ ℝ` (guarded by `0` if `c`
has a negative entry, and bounded in supremum norm by `1`). -/
def sGapCylinderRatioBoundedSeq (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) : ℕ →ᵇ ℝ := by
  classical
  exact if hc : ∀ i, 0 ≤ c i then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ sGapCylinderRatio S c w n) 1 fun n ↦ by
        rw [Real.norm_of_nonneg (sGapCylinderRatio_nonneg hc w n)]
        exact sGapCylinderRatio_le_one hc w n
  else 0

/-- Definitional expansion of `sGapCylinderRatioBoundedSeq`. -/
theorem sGapCylinderRatioBoundedSeq_def (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) :
    sGapCylinderRatioBoundedSeq S c w = by
      classical
      exact if hc : ∀ i, 0 ≤ c i then
        BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun n ↦ sGapCylinderRatio S c w n) 1 fun n ↦ by
            rw [Real.norm_of_nonneg (sGapCylinderRatio_nonneg hc w n)]
            exact sGapCylinderRatio_le_one hc w n
      else 0 := rfl

/-- Pointwise evaluation of `sGapCylinderRatioBoundedSeq` for nonnegative weights `0 ≤ c i`. -/
@[simp, grind =] theorem sGapCylinderRatioBoundedSeq_apply {S : Set ℕ} {c : Bool → ℝ}
    (hc : ∀ i, 0 ≤ c i) (w : List Bool) (n : ℕ) :
    sGapCylinderRatioBoundedSeq S c w n = sGapCylinderRatio S c w n := by
  classical
  rw [sGapCylinderRatioBoundedSeq_def, dite_eq_left hc]
  rfl

/-- Pointwise nonnegativity `0 ≤ sGapCylinderRatioBoundedSeq S c w` in `ℕ →ᵇ ℝ`. -/
theorem sGapCylinderRatioBoundedSeq_nonneg (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) :
    0 ≤ sGapCylinderRatioBoundedSeq S c w := by
  intro n
  by_cases hc : ∀ i, 0 ≤ c i
  · change 0 ≤ sGapCylinderRatioBoundedSeq S c w n
    rw [sGapCylinderRatioBoundedSeq_apply hc]
    exact sGapCylinderRatio_nonneg hc w n
  · classical
    rw [sGapCylinderRatioBoundedSeq_def, dite_eq_right hc]

/-- Supremum-norm bound `‖sGapCylinderRatioBoundedSeq S c w‖ ≤ 1`. -/
theorem norm_sGapCylinderRatioBoundedSeq_le_one (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) :
    ‖sGapCylinderRatioBoundedSeq S c w‖ ≤ 1 := by
  classical
  rw [sGapCylinderRatioBoundedSeq_def]
  split_ifs with hc
  · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  · rw [norm_zero]; exact zero_le_one

private theorem sum_sGapCylinderRatioBoundedSeq_append_bool (S : Set ℕ) (c : Bool → ℝ)
    (w : List Bool) :
    sGapCylinderRatioBoundedSeq S c (w ++ [false]) +
      sGapCylinderRatioBoundedSeq S c (w ++ [true]) =
      shiftBoundedSeq (sGapCylinderRatioBoundedSeq S c w) := by
  ext n
  by_cases hc : ∀ i, 0 ≤ c i
  · change sGapCylinderRatioBoundedSeq S c (w ++ [false]) n +
        sGapCylinderRatioBoundedSeq S c (w ++ [true]) n =
        shiftBoundedSeq (sGapCylinderRatioBoundedSeq S c w) n
    rw [shiftBoundedSeq_apply, sGapCylinderRatioBoundedSeq_apply hc,
      sGapCylinderRatioBoundedSeq_apply hc, sGapCylinderRatioBoundedSeq_apply hc]
    exact sum_sGapCylinderRatio_append_bool S c w n
  · classical
    simp only [sGapCylinderRatioBoundedSeq_def, dite_eq_right hc, add_zero, shiftBoundedSeq_zero]

/-- Banach-limit symbolic cylinder premeasure weight
$\nu([\![w]\!]) = \mathrm{Lim}_{n \to \infty}\, \nu_n([\![w]\!])$ in `ℝ≥0`. -/
def sGapCylinderWeight (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ) (c : Bool → ℝ)
    (w : List Bool) : ℝ≥0 :=
  Real.toNNReal (Lim (sGapCylinderRatioBoundedSeq S c w))

/-- Definitional expansion of `sGapCylinderWeight`. -/
theorem sGapCylinderWeight_def (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ) (c : Bool → ℝ)
    (w : List Bool) :
    sGapCylinderWeight Lim S c w = Real.toNNReal (Lim (sGapCylinderRatioBoundedSeq S c w)) := rfl

/-- Coercing `sGapCylinderWeight Lim S c w` to `ℝ` recovers
`Lim (sGapCylinderRatioBoundedSeq S c w)`. -/
@[simp] theorem coe_sGapCylinderWeight (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ)
    (c : Bool → ℝ) (w : List Bool) :
    ((sGapCylinderWeight Lim S c w : ℝ≥0) : ℝ) = Lim (sGapCylinderRatioBoundedSeq S c w) := by
  rw [sGapCylinderWeight_def, Real.coe_toNNReal]
  simpa using OrderHomClass.mono Lim (sGapCylinderRatioBoundedSeq_nonneg S c w)

/-- At the empty word `[]`, `sGapCylinderWeight Lim S c [] = 1` whenever `S` is nonempty and
`0 < c i`. -/
@[simp] theorem sGapCylinderWeight_nil (Lim : TauCeti.GeneralizedLimit) {S : Set ℕ}
    (hS : S.Nonempty) {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) :
    sGapCylinderWeight Lim S c [] = 1 := by
  have heq : sGapCylinderRatioBoundedSeq S c [] = 1 := by
    ext n
    change sGapCylinderRatioBoundedSeq S c [] n = 1
    rw [sGapCylinderRatioBoundedSeq_apply (fun i ↦ (hc₀ i).le), sGapCylinderRatio_nil hS hc₀]
  rw [sGapCylinderWeight_def, heq, TauCeti.GeneralizedLimit.map_one, Real.toNNReal_one]

/-- For any shift-invariant Banach limit `Lim`, `sGapCylinderWeight Lim S c` satisfies
`MeasureTheory.IsCylinderPremeasure`. -/
theorem isCylinderPremeasure_sGapCylinderWeight {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) (S : Set ℕ) (c : Bool → ℝ) :
    MeasureTheory.IsCylinderPremeasure (sGapCylinderWeight Lim S c) := by
  refine MeasureTheory.isCylinderPremeasure_iff.mpr fun u ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  apply NNReal.eq
  rw [NNReal.coe_add, coe_sGapCylinderWeight, coe_sGapCylinderWeight, coe_sGapCylinderWeight,
    ← map_add, sum_sGapCylinderRatioBoundedSeq_append_bool, hLim.map_shiftBoundedSeq]

/-- For any shift-invariant Banach limit `Lim`, nonempty gap set `S`, and positive weights
`0 < c i`, `sGapCylinderWeight Lim S c` is a normalized binary cylinder premeasure
(`MeasureTheory.IsNormalizedBinaryPremeasure`). -/
theorem isNormalizedBinaryPremeasure_sGapCylinderWeight {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) :
    MeasureTheory.IsNormalizedBinaryPremeasure (sGapCylinderWeight Lim S c) := by
  refine MeasureTheory.isNormalizedBinaryPremeasure_iff.mpr
    ⟨sGapCylinderWeight_nil Lim hS hc₀, fun u ↦ ?_⟩
  have hpre := MeasureTheory.isCylinderPremeasure_iff.mp
    (isCylinderPremeasure_sGapCylinderWeight hLim S c) u
  rwa [Fintype.sum_bool, add_comm] at hpre

/-- Whenever `w ∉ prefixLanguage (sGapSubshift S)`, `sGapCylinderWeight Lim S c w = 0`. -/
theorem sGapCylinderWeight_eq_zero_of_not_mem (Lim : TauCeti.GeneralizedLimit) {S : Set ℕ}
    (c : Bool → ℝ) {w : List Bool}
    (hw : w ∉ prefixLanguage (sGapSubshift S : Set (ℕ → Bool))) :
    sGapCylinderWeight Lim S c w = 0 := by
  have heq : sGapCylinderRatioBoundedSeq S c w = 0 := by
    ext n
    by_cases hc : ∀ i, 0 ≤ c i
    · change sGapCylinderRatioBoundedSeq S c w n = 0
      rw [sGapCylinderRatioBoundedSeq_apply hc, sGapCylinderRatio_eq_zero_of_not_mem c hw n]
    · classical
      rw [sGapCylinderRatioBoundedSeq_def, dite_eq_right hc]
  rw [sGapCylinderWeight_def, heq, map_zero, Real.toNNReal_zero]

/-- Banach-limit cylinder decay bound `(sGapCylinderWeight Lim S c w : ℝ) ≤ K₂ * c_w^h`. -/
theorem coe_sGapCylinderWeight_le (Lim : TauCeti.GeneralizedLimit) {S : Set ℕ}
    {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i) {K₂ : ℝ}
    (hK₂ : ∀ m : ℕ, 1 ≤ pressureSum (sGapSubshift S) c m (sGapPressureZero S c) ∧
      pressureSum (sGapSubshift S) c m (sGapPressureZero S c) ≤ K₂)
    (w : List Bool) :
    (sGapCylinderWeight Lim S c w : ℝ) ≤
      K₂ * (Dynamics.wordProd c w) ^ (sGapPressureZero S c) := by
  rw [coe_sGapCylinderWeight]
  refine Lim.apply_le_of_eventually_le (Eventually.of_forall fun n ↦ ?_)
  rw [sGapCylinderRatioBoundedSeq_apply hc]
  exact sGapCylinderRatio_le_mul_wordProd hc hK₂ w n

/-- The Carathéodory--Kolmogorov Borel measure $\xi$ on `ℕ → Bool` extending
`sGapCylinderWeight Lim S c` (defaulting to `0` if `sGapCylinderWeight Lim S c` is not a cylinder
premeasure). -/
def sGapSymbolicMeasure (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ) (c : Bool → ℝ) :
    Measure (ℕ → Bool) := by
  classical
  exact if hw : MeasureTheory.IsCylinderPremeasure (sGapCylinderWeight Lim S c) then
    MeasureTheory.cylinderPremeasure (sGapCylinderWeight Lim S c) hw
  else 0

/-- Definitional expansion of `sGapSymbolicMeasure`. -/
theorem sGapSymbolicMeasure_def (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ) (c : Bool → ℝ) :
    sGapSymbolicMeasure Lim S c = by
      classical
      exact if hw : MeasureTheory.IsCylinderPremeasure (sGapCylinderWeight Lim S c) then
        MeasureTheory.cylinderPremeasure (sGapCylinderWeight Lim S c) hw
      else 0 := rfl

/-- For any shift-invariant Banach limit `Lim`, `sGapSymbolicMeasure Lim S c` equals
`MeasureTheory.cylinderPremeasure (sGapCylinderWeight Lim S c) ...`. -/
theorem sGapSymbolicMeasure_eq_cylinderPremeasure {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) (S : Set ℕ) (c : Bool → ℝ) :
    sGapSymbolicMeasure Lim S c =
      MeasureTheory.cylinderPremeasure (sGapCylinderWeight Lim S c)
        (isCylinderPremeasure_sGapCylinderWeight hLim S c) := by
  classical
  rw [sGapSymbolicMeasure_def, dite_eq_left (isCylinderPremeasure_sGapCylinderWeight hLim S c)]

/-- Evaluation of `sGapSymbolicMeasure Lim S c` on any word cylinder `PiNat.wordCylinder w`. -/
theorem sGapSymbolicMeasure_wordCylinder {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) (S : Set ℕ) (c : Bool → ℝ) (w : List Bool) :
    sGapSymbolicMeasure Lim S c (PiNat.wordCylinder w) =
      (sGapCylinderWeight Lim S c w : ℝ≥0∞) := by
  rw [sGapSymbolicMeasure_eq_cylinderPremeasure hLim,
    MeasureTheory.cylinderPremeasure_wordCylinder]

/-- When `Lim` is a Banach limit, `S` is nonempty, and `0 < c i`, `sGapSymbolicMeasure Lim S c` is
a Borel probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_sGapSymbolicMeasure {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) :
    IsProbabilityMeasure (sGapSymbolicMeasure Lim S c) :=
  ⟨by rw [← PiNat.wordCylinder_nil, sGapSymbolicMeasure_wordCylinder hLim,
        sGapCylinderWeight_nil Lim hS hc₀, ENNReal.coe_one]⟩

/-- Cylinder mass upper bound
$\xi([\![w]\!]) \le \mathrm{ENNReal.ofReal}(K_2 c_w^h)$ for `sGapSymbolicMeasure`. -/
theorem sGapSymbolicMeasure_wordCylinder_le {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) {S : Set ℕ} {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K₂ : ℝ}
    (hK₂ : ∀ m : ℕ, 1 ≤ pressureSum (sGapSubshift S) c m (sGapPressureZero S c) ∧
      pressureSum (sGapSubshift S) c m (sGapPressureZero S c) ≤ K₂)
    (w : List Bool) :
    sGapSymbolicMeasure Lim S c (PiNat.wordCylinder w) ≤
      ENNReal.ofReal (K₂ * (Dynamics.wordProd c w) ^ (sGapPressureZero S c)) := by
  rw [sGapSymbolicMeasure_wordCylinder hLim, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (coe_sGapCylinderWeight_le Lim hc hK₂ w)

/-- `sGapSymbolicMeasure Lim S c` assigns measure `0` to the complement `(sGapSubshift S)ᶜ`. -/
theorem sGapSymbolicMeasure_compl_eq_zero {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) (S : Set ℕ) (c : Bool → ℝ) :
    sGapSymbolicMeasure Lim S c ((sGapSubshift S : Set (ℕ → Bool))ᶜ) = 0 := by
  have hcompl_eq : ((sGapSubshift S : Set (ℕ → Bool))ᶜ) =
      ⋃ w ∈ {u : List Bool | u ∉ prefixLanguage (sGapSubshift S : Set (ℕ → Bool))},
        PiNat.wordCylinder w := by
    ext ω
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hnot ↦ ?_, fun ⟨w, hw, hcyl⟩ hmem ↦ ?_⟩
    · by_contra! hall
      refine hnot (mem_of_isClosed_of_forall_prefixWord_mem (sGapSubshift S).isClosed fun m ↦ ?_)
      by_contra hnm
      exact hall (prefixWord ω m) hnm
        (mem_wordCylinder_iff_prefixWord.mpr (by rw [length_prefixWord]))
    · have hpre : prefixWord ω w.length = w := mem_wordCylinder_iff_prefixWord.mp hcyl
      exact hw (hpre ▸ prefixWord_mem_prefixLanguage hmem w.length)
  rw [hcompl_eq]
  refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun w hw ↦ ?_
  rw [sGapSymbolicMeasure_wordCylinder hLim,
    sGapCylinderWeight_eq_zero_of_not_mem Lim c hw, ENNReal.coe_zero]

/-- Full-support identity `sGapSymbolicMeasure Lim S c (sGapSubshift S) = 1` on $X_S$. -/
theorem sGapSymbolicMeasure_sGapSubshift_eq_one {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) :
    sGapSymbolicMeasure Lim S c (sGapSubshift S : Set (ℕ → Bool)) = 1 := by
  have _ : IsProbabilityMeasure (sGapSymbolicMeasure Lim S c) :=
    isProbabilityMeasure_sGapSymbolicMeasure hLim hS hc₀
  exact (prob_compl_eq_zero_iff (sGapSubshift S).isClosed.measurableSet).mp
    (sGapSymbolicMeasure_compl_eq_zero hLim S c)

/-- The canonical subfractal Borel measure $\mu_h = \xi \circ \pi^{-1}$ on $\mathbb{R}^d$, defined
as the pushforward of `sGapSymbolicMeasure Lim S c` along `ifsCodingMap K f`. -/
def sGapSubfractalMeasure {d : ℕ} (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Bool → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (sGapSymbolicMeasure Lim S c).map (ifsCodingMap K f)

/-- Definitional expansion of `sGapSubfractalMeasure`. -/
theorem sGapSubfractalMeasure_def {d : ℕ} (Lim : TauCeti.GeneralizedLimit) (S : Set ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Bool → ℝ) :
    sGapSubfractalMeasure Lim S K f c =
      (sGapSymbolicMeasure Lim S c).map (ifsCodingMap K f) := rfl

/-- Under `IsBiLipschitzIFS K f c cBar`, a Banach limit `Lim`, and nonempty `S`,
`sGapSubfractalMeasure Lim S K f c` is a Borel probability measure on $\mathbb{R}^d$. -/
theorem isProbabilityMeasure_sGapSubfractalMeasure {d : ℕ} {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) {S : Set ℕ} (hS : S.Nonempty)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar) :
    IsProbabilityMeasure (sGapSubfractalMeasure Lim S K f c) := by
  have _ : IsProbabilityMeasure (sGapSymbolicMeasure Lim S c) :=
    isProbabilityMeasure_sGapSymbolicMeasure hLim hS hIFS.c_pos
  rw [sGapSubfractalMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hIFS.measurable_ifsCodingMap.aemeasurable).mpr
    inferInstance

/-- `sGapSubfractalMeasure Lim S K f c` assigns full probability `1` to the subfractal
$\mathcal{F}_{X_S}$. -/
theorem sGapSubfractalMeasure_subfractal_eq_one {d : ℕ} {Lim : TauCeti.GeneralizedLimit}
    (hLim : IsBanachLimit Lim) {S : Set ℕ} (hS : S.Nonempty)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar) :
    sGapSubfractalMeasure Lim S K f c
      (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) = 1 := by
  have _ : IsProbabilityMeasure (sGapSubfractalMeasure Lim S K f c) :=
    isProbabilityMeasure_sGapSubfractalMeasure hLim hS hIFS
  have hmeas : MeasurableSet (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) :=
    (hIFS.isCompact_subfractal (sGapSubshift S).isClosed).isClosed.measurableSet
  refine le_antisymm prob_le_one ?_
  rw [sGapSubfractalMeasure_def, Measure.map_apply hIFS.measurable_ifsCodingMap hmeas]
  calc
    (1 : ℝ≥0∞) = sGapSymbolicMeasure Lim S c (sGapSubshift S : Set (ℕ → Bool)) :=
      (sGapSymbolicMeasure_sGapSubshift_eq_one hLim hS hIFS.c_pos).symm
    _ ≤ sGapSymbolicMeasure Lim S c
          (ifsCodingMap K f ⁻¹' subfractal K f (sGapSubshift S : Set (ℕ → Bool))) := by
      rw [subfractal_def]
      exact measure_mono (Set.subset_preimage_image _ _)

end SymbolicAndSubfractalMeasures

/-! ### 2. Unconditional Upper Bounds, Shear Counterexample, and Repaired Main Theorems -/

section MainDimensionBounds

/-- **Unconditional upper dimension bounds for $S$-gap subfractals**: for any hyperbolic
bi-Lipschitz IFS `IsBiLipschitzIFS K f c cBar` on $\mathbb{R}^d$ and any nonempty gap set `S`, the
Hausdorff, lower box-counting, and upper box-counting dimensions of $\mathcal{F}_{X_S}$ are bounded
above by `ENNReal.ofReal (sGapPressureZero S cBar)` without requiring the Open Set Condition. -/
theorem sGap_subfractal_upper_bounds {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {S : Set ℕ} (hS : S.Nonempty) :
    dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) := by
  have hH_nn : 0 ≤ sGapPressureZero S cBar :=
    sGapPressureZero_nonneg hS hIFS.cBar_pos hIFS.cBar_lt_one
  have hsumm : ∀ t : ℝ, sGapPressureZero S cBar < t →
      Summable fun n : ℕ ↦
        ∑ w ∈ subshiftLangFinset (sGapSubshift S) n, (Dynamics.wordProd cBar w) ^ t := by
    intro t ht
    simp_rw [← pressureSum_def]
    rw [sGapPressureZero_def] at ht
    exact summable_pressureSum_of_pressureZero_lt (sGapSubshift_nonempty hS)
      hIFS.cBar_pos hIFS.cBar_lt_one ht
  exact ⟨dimH_subfractal_le_of_summable hIFS (sGapSubshift S) hH_nn hsumm,
    lowerBoxDim_subfractal_le_of_summable hIFS (sGapSubshift S) hH_nn hsumm,
    upperBoxDim_subfractal_le_of_summable hIFS (sGapSubshift S) hH_nn hsumm⟩

/-- **Unconditional upper dimension bounds (`sGapPressure = 0` form)**: if
`sGapPressure S cBar H = 0` for `IsBiLipschitzIFS K f c cBar` and nonempty `S`, then
$\dim_{\mathrm{H}}(\mathcal{F}_{X_S}), \underline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S}),
\overline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S}) \le \mathrm{ENNReal.ofReal}\;H$. -/
theorem sGap_subfractal_upper_bounds_pressure_eq_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {S : Set ℕ} (hS : S.Nonempty) {H : ℝ} (hPH : sGapPressure S cBar H = 0) :
    dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H := by
  rw [sGapPressure_def] at hPH
  have hH_eq : H = sGapPressureZero S cBar := by
    rw [sGapPressureZero_def]
    exact (eq_pressureZero_iff (sGapSubshift_nonempty hS) hIFS.cBar_pos hIFS.cBar_lt_one).mpr hPH
  rw [hH_eq]
  exact sGap_subfractal_upper_bounds hIFS hS

private theorem unbounded_card_sGapLangFinset_of_nontrivial {S : Set ℕ} (hS : S.Nontrivial) :
    ∀ M : ℕ, ∃ n : ℕ, M < (subshiftLangFinset (sGapSubshift S) n).card := by
  intro M
  let c₀ : Bool → ℝ := fun _ ↦ 1 / 2
  have hc₀_pos : ∀ i, 0 < c₀ i := fun _ ↦ by norm_num [c₀]
  have hc₀_lt : ∀ i, c₀ i < 1 := fun _ ↦ by norm_num [c₀]
  have hh_pos : 0 < pressureZero (sGapSubshift S) c₀ := by
    rw [← sGapPressureZero_def]
    exact (sGapPressureZero_pos_iff_nontrivial hS.nonempty hc₀_pos hc₀_lt).mpr hS
  have hP0_pos : 0 < subshiftPressure (sGapSubshift S) c₀ 0 :=
    (subshiftPressure_pos_iff (sGapSubshift_nonempty hS.nonempty) hc₀_pos hc₀_lt).mpr hh_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log ((M : ℝ) + 1) / subshiftPressure (sGapSubshift S) c₀ 0)
  refine ⟨n, ?_⟩
  have hmul : Real.log ((M : ℝ) + 1) < (n : ℝ) * subshiftPressure (sGapSubshift S) c₀ 0 :=
    (div_lt_iff₀ hP0_pos).mp hn
  have hexp : (M : ℝ) + 1 < Real.exp ((n : ℝ) * subshiftPressure (sGapSubshift S) c₀ 0) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    exact Real.exp_lt_exp.mpr hmul
  have hcard : Real.exp ((n : ℝ) * subshiftPressure (sGapSubshift S) c₀ 0) ≤
      ((subshiftLangFinset (sGapSubshift S) n).card : ℝ) := by
    simpa [pressureSum_apply_zero] using
      exp_mul_subshiftPressure_le_pressureSum (sGapSubshift_nonempty hS.nonempty) hc₀_pos n 0
  have hM_lt : (M : ℝ) < ((subshiftLangFinset (sGapSubshift S) n).card : ℝ) := by linarith
  exact_mod_cast hM_lt

/-- **Comprehensive planar Open Set Condition counterexample on the Golden Mean shift**:
for `shearCounterexampleIFS` on `unitSquare2D` with $c_i = 1/6$, $\bar{c}_i = 3/4$, and the Golden
Mean gap set $S = \{s \in \mathbb{N} : 1 \le s\}$:
1. `IsBiLipschitzIFS unitSquare2D shearCounterexampleIFS (fun _ ↦ 1 / 6) (fun _ ↦ 3 / 4)` holds;
2. `SatisfiesSubfractalOSC unitSquare2D shearCounterexampleIFS` holds with
   `closure openUnitSquare2D = unitSquare2D`;
3. `0 < sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 6)`;
4. the Hausdorff, lower box-counting, and upper box-counting dimensions of the Golden Mean
   subfractal all equal `0`, strictly below
   `ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 6))`;
5. no uniform bound $M \in \mathbb{N}$ exists on the number of distinct diameter-stopping cells
   $f_w([0, 1]^2)$ intersecting $B(0, r)$ across $r \in (0, 1)$. -/
theorem shearCounterexample_goldenMean_lt_pressureZero :
    IsBiLipschitzIFS unitSquare2D shearCounterexampleIFS (fun _ ↦ 1 / 6) (fun _ ↦ 3 / 4) ∧
      (SatisfiesSubfractalOSC unitSquare2D shearCounterexampleIFS ∧
        closure openUnitSquare2D = unitSquare2D) ∧
      0 < sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 6) ∧
      (dimH (subfractal unitSquare2D shearCounterexampleIFS
          (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) = 0 ∧
        Metric.lowerBoxDim (subfractal unitSquare2D shearCounterexampleIFS
          (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) = 0 ∧
        Metric.upperBoxDim (subfractal unitSquare2D shearCounterexampleIFS
          (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) = 0 ∧
        dimH (subfractal unitSquare2D shearCounterexampleIFS
          (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) <
          ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 6)) ∧
        Metric.lowerBoxDim (subfractal unitSquare2D shearCounterexampleIFS
          (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) <
          ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 6)) ∧
        Metric.upperBoxDim (subfractal unitSquare2D shearCounterexampleIFS
          (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) <
          ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 6))) ∧
      ¬ ∃ M : ℕ, ∀ r ∈ Ioo (0 : ℝ) 1,
        ∃ s : Finset (Set (EuclideanSpace ℝ (Fin 2))),
          (∀ w ∈ diamStoppingWords (sGapSubshift {s : ℕ | 1 ≤ s})
              unitSquare2D shearCounterexampleIFS r,
            (Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w ∩ Metric.ball 0 r).Nonempty →
              Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w ∈ s) ∧
          s.card ≤ M := by
  let S₁ : Set ℕ := {s : ℕ | 1 ≤ s}
  have hnt : S₁.Nontrivial :=
    ⟨1, show (1 : ℕ) ≤ 1 from le_rfl, 2, show (1 : ℕ) ≤ 2 by decide, by decide⟩
  have hne : ((sGapSubshift S₁ : Subshift Bool ℕ) : Set (ℕ → Bool)).Nonempty :=
    sGapSubshift_nonempty hnt.nonempty
  have hh_pos : 0 < sGapPressureZero S₁ (fun _ ↦ 1 / 6) :=
    (sGapPressureZero_pos_iff_nontrivial hnt.nonempty (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)).mpr hnt
  have hofReal_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (sGapPressureZero S₁ (fun _ ↦ 1 / 6)) :=
    ENNReal.ofReal_pos.mpr hh_pos
  have hdH : dimH (subfractal unitSquare2D shearCounterexampleIFS
      (sGapSubshift S₁ : Set (ℕ → Bool))) = 0 :=
    dimH_subfractal_shearCounterexampleIFS hne
  have hdLB : Metric.lowerBoxDim (subfractal unitSquare2D shearCounterexampleIFS
      (sGapSubshift S₁ : Set (ℕ → Bool))) = 0 :=
    lowerBoxDim_subfractal_shearCounterexampleIFS hne
  have hdUB : Metric.upperBoxDim (subfractal unitSquare2D shearCounterexampleIFS
      (sGapSubshift S₁ : Set (ℕ → Bool))) = 0 :=
    upperBoxDim_subfractal_shearCounterexampleIFS hne
  refine ⟨isBiLipschitzIFS_shearCounterexampleIFS,
    ⟨satisfiesSubfractalOSC_shearCounterexampleIFS, closure_openUnitSquare2D_eq_unitSquare2D⟩,
    hh_pos, ⟨hdH, hdLB, hdUB, hdH ▸ hofReal_pos, hdLB ▸ hofReal_pos, hdUB ▸ hofReal_pos⟩,
    not_exists_bounded_overlap_shearCounterexampleIFS
      (unbounded_card_sGapLangFinset_of_nontrivial hnt)⟩

private theorem two_sided_dim_bounds_of_dimH_ge {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {S : Set ℕ} (hS : S.Nonempty)
    (hlow : ENNReal.ofReal (sGapPressureZero S c) ≤
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool)))) :
    ENNReal.ofReal (sGapPressureZero S c) ≤
        dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      ENNReal.ofReal (sGapPressureZero S c) ≤
        Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      ENNReal.ofReal (sGapPressureZero S c) ≤
        Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) := by
  obtain ⟨hH_dH, hH_LB, hH_UB⟩ := sGap_subfractal_upper_bounds hIFS hS
  obtain ⟨hdH_LB, hLB_UB⟩ :=
    dimH_le_lowerBoxDim_le_upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool)))
  exact ⟨hlow, hH_dH, hlow.trans hdH_LB, hH_LB, (hlow.trans hdH_LB).trans hLB_UB, hH_UB⟩

private theorem eq_sGapPressureZero_of_sGapPressure_eq_zero {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1)
    {t : ℝ} (hPt : sGapPressure S c t = 0) :
    t = sGapPressureZero S c := by
  rw [sGapPressure_def] at hPt
  rw [sGapPressureZero_def]
  exact (eq_pressureZero_iff (sGapSubshift_nonempty hS) hc₀ hc₁).mpr hPt

/-- **Two-sided $S$-gap subfractal dimension bounds under strong separation**: for any hyperbolic
bi-Lipschitz IFS `IsBiLipschitzIFS K f c cBar` on $\mathbb{R}^d$ with disjoint branch images
`Disjoint (f false '' K) (f true '' K)` and any nonempty gap set `S`, all three fractal dimensions
$\dim_{\mathrm{H}}(\mathcal{F}_{X_S})$, $\underline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S})$, and
$\overline{\dim}_{\mathrm{B}}(\mathcal{F}_{X_S})$ lie in `[sGapPressureZero S c,
sGapPressureZero S cBar]`. -/
theorem sGap_subfractal_dim_bounds_of_disjoint {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hdisj : Disjoint (f false '' K) (f true '' K))
    {S : Set ℕ} (hS : S.Nonempty) :
    ENNReal.ofReal (sGapPressureZero S c) ≤
        dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      ENNReal.ofReal (sGapPressureZero S c) ≤
        Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      ENNReal.ofReal (sGapPressureZero S c) ≤
        Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hIFS.c_le_cBar i).trans_lt (hIFS.cBar_lt_one i)
  obtain ⟨Lim, hLim⟩ := exists_isBanachLimit
  obtain ⟨K₂, hK₂_ge1, hK₂⟩ := exists_sGapPressureSum_pressureZero_bounds hS hIFS.c_pos hc₁
  refine two_sided_dim_bounds_of_dimH_ge hIFS hS ?_
  exact dimH_subfractal_ge_of_disjoint hIFS hdisj
    (sGapPressureZero_nonneg hS hIFS.c_pos hc₁) (zero_lt_one.trans_le hK₂_ge1)
    (sGapSymbolicMeasure_sGapSubshift_eq_one hLim hS hIFS.c_pos)
    (sGapSymbolicMeasure_wordCylinder_le hLim hIFS.c_nonneg hK₂)

/-- **Two-sided $S$-gap subfractal dimension bounds under strong separation (`sGapPressure = 0`
form)**: if `sGapPressure S c h = 0` and `sGapPressure S cBar H = 0` for `IsBiLipschitzIFS K f c
cBar` with `Disjoint (f false '' K) (f true '' K)` and nonempty `S`, then all three dimensions lie
in `[ENNReal.ofReal h, ENNReal.ofReal H]`. -/
theorem sGap_subfractal_dim_bounds_of_disjoint_pressure_eq_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hdisj : Disjoint (f false '' K) (f true '' K))
    {S : Set ℕ} (hS : S.Nonempty) {h H : ℝ}
    (hPh : sGapPressure S c h = 0) (hPH : sGapPressure S cBar H = 0) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      ENNReal.ofReal h ≤ Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      ENNReal.ofReal h ≤ Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hIFS.c_le_cBar i).trans_lt (hIFS.cBar_lt_one i)
  rw [eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.c_pos hc₁ hPh,
    eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.cBar_pos hIFS.cBar_lt_one hPH]
  exact sGap_subfractal_dim_bounds_of_disjoint hIFS hdisj hS

/-- **Two-sided $S$-gap subfractal dimension bounds for conformal IFSs**: on a nontrivial Euclidean
space $\mathbb{R}^d$, for any `IsBiLipschitzIFS K f c cBar` that is also a conformal IFS
`Dynamics.IsConformalIFS f K U` and any nonempty gap set `S`, all three fractal dimensions of
$\mathcal{F}_{X_S}$ lie in `[sGapPressureZero S c, sGapPressureZero S cBar]`. -/
theorem sGap_subfractal_dim_bounds_of_isConformalIFS {d : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hcifs : Dynamics.IsConformalIFS f K U)
    {S : Set ℕ} (hS : S.Nonempty) :
    ENNReal.ofReal (sGapPressureZero S c) ≤
        dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      ENNReal.ofReal (sGapPressureZero S c) ≤
        Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) ∧
      ENNReal.ofReal (sGapPressureZero S c) ≤
        Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero S cBar) := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hIFS.c_le_cBar i).trans_lt (hIFS.cBar_lt_one i)
  obtain ⟨Lim, hLim⟩ := exists_isBanachLimit
  obtain ⟨K₂, hK₂_ge1, hK₂⟩ := exists_sGapPressureSum_pressureZero_bounds hS hIFS.c_pos hc₁
  have _ : IsProbabilityMeasure (sGapSymbolicMeasure Lim S c) :=
    isProbabilityMeasure_sGapSymbolicMeasure hLim hS hIFS.c_pos
  refine two_sided_dim_bounds_of_dimH_ge hIFS hS ?_
  exact dimH_subfractal_ge_of_isConformalIFS hIFS hcifs
    (sGapPressureZero_nonneg hS hIFS.c_pos hc₁) (zero_lt_one.trans_le hK₂_ge1)
    (sGapSymbolicMeasure_sGapSubshift_eq_one hLim hS hIFS.c_pos)
    (sGapSymbolicMeasure_wordCylinder_le hLim hIFS.c_nonneg hK₂)

/-- **Two-sided $S$-gap subfractal dimension bounds for conformal IFSs (`sGapPressure = 0` form)**:
if `sGapPressure S c h = 0` and `sGapPressure S cBar H = 0` for `IsBiLipschitzIFS K f c cBar` and
`Dynamics.IsConformalIFS f K U` with nonempty `S`, then all three dimensions lie in
`[ENNReal.ofReal h, ENNReal.ofReal H]`. -/
theorem sGap_subfractal_dim_bounds_of_isConformalIFS_pressure_eq_zero {d : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hcifs : Dynamics.IsConformalIFS f K U)
    {S : Set ℕ} (hS : S.Nonempty) {h H : ℝ}
    (hPh : sGapPressure S c h = 0) (hPH : sGapPressure S cBar H = 0) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      ENNReal.ofReal h ≤ Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      ENNReal.ofReal h ≤ Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hIFS.c_le_cBar i).trans_lt (hIFS.cBar_lt_one i)
  rw [eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.c_pos hc₁ hPh,
    eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.cBar_pos hIFS.cBar_lt_one hPH]
  exact sGap_subfractal_dim_bounds_of_isConformalIFS hIFS hcifs hS

/-- **Exact dimension equality for contracting-similarity IFSs under Sattler's Open Set Condition**:
for any contracting-similarity IFS `IsBiLipschitzIFS K f c c` on $\mathbb{R}^d$ satisfying
`SatisfiesSubfractalOSC K f` and any nonempty gap set `S`, the Hausdorff, lower box-counting, and
upper box-counting dimensions of $\mathcal{F}_{X_S}$ all equal
`ENNReal.ofReal (sGapPressureZero S c)`. -/
theorem sGap_subfractal_dim_eq_of_similarity_osc {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c c)
    (hOSC : SatisfiesSubfractalOSC K f)
    {S : Set ℕ} (hS : S.Nonempty) :
    dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero S c) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero S c) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero S c) := by
  obtain ⟨Lim, hLim⟩ := exists_isBanachLimit
  obtain ⟨K₂, hK₂_ge1, hK₂⟩ :=
    exists_sGapPressureSum_pressureZero_bounds hS hIFS.c_pos hIFS.cBar_lt_one
  have _ : IsProbabilityMeasure (sGapSymbolicMeasure Lim S c) :=
    isProbabilityMeasure_sGapSymbolicMeasure hLim hS hIFS.c_pos
  have hlow : ENNReal.ofReal (sGapPressureZero S c) ≤
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) :=
    dimH_subfractal_ge_of_similarity_osc hIFS hOSC
      (sGapPressureZero_nonneg hS hIFS.c_pos hIFS.cBar_lt_one) (zero_lt_one.trans_le hK₂_ge1)
      (sGapSymbolicMeasure_sGapSubshift_eq_one hLim hS hIFS.c_pos)
      (sGapSymbolicMeasure_wordCylinder_le hLim hIFS.c_nonneg hK₂)
  obtain ⟨hdH_ge, hdH_le, hLB_ge, hLB_le, hUB_ge, hUB_le⟩ :=
    two_sided_dim_bounds_of_dimH_ge hIFS hS hlow
  exact ⟨le_antisymm hdH_le hdH_ge, le_antisymm hLB_le hLB_ge, le_antisymm hUB_le hUB_ge⟩

/-- **Exact dimension equality for contracting-similarity IFSs under Sattler's Open Set Condition
(`sGapPressure = 0` form)**: if `sGapPressure S c h = 0` for `IsBiLipschitzIFS K f c c` and
`SatisfiesSubfractalOSC K f` with nonempty `S`, then all three fractal dimensions of
$\mathcal{F}_{X_S}$ equal `ENNReal.ofReal h`. -/
theorem sGap_subfractal_dim_eq_of_similarity_osc_pressure_eq_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c c)
    (hOSC : SatisfiesSubfractalOSC K f)
    {S : Set ℕ} (hS : S.Nonempty) {h : ℝ} (hPh : sGapPressure S c h = 0) :
    dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) = ENNReal.ofReal h ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) = ENNReal.ofReal h ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) = ENNReal.ofReal h := by
  rw [eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.c_pos hIFS.cBar_lt_one hPh]
  exact sGap_subfractal_dim_eq_of_similarity_osc hIFS hOSC hS

/-- **Two-sided dimension bounds for contracting-similarity IFSs under Sattler's Open Set Condition
(`sGapPressure = 0` form)**: if `sGapPressure S c h = 0` and `sGapPressure S c H = 0` for
`IsBiLipschitzIFS K f c c` and `SatisfiesSubfractalOSC K f` with nonempty `S`, then all six
inequalities hold (with equality since `h = H`). -/
theorem sGap_subfractal_dim_bounds_of_similarity_osc_pressure_eq_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c c)
    (hOSC : SatisfiesSubfractalOSC K f)
    {S : Set ℕ} (hS : S.Nonempty) {h H : ℝ}
    (hPh : sGapPressure S c h = 0) (hPH : sGapPressure S c H = 0) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      dimH (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      ENNReal.ofReal h ≤ Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H ∧
      ENNReal.ofReal h ≤ Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim (subfractal K f (sGapSubshift S : Set (ℕ → Bool))) ≤ ENNReal.ofReal H := by
  obtain ⟨hdH, hLB, hUB⟩ := sGap_subfractal_dim_eq_of_similarity_osc_pressure_eq_zero hIFS hOSC hS
    hPh
  have hH_eq : H = h :=
    (eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.c_pos hIFS.cBar_lt_one hPH).trans
      (eq_sGapPressureZero_of_sGapPressure_eq_zero hS hIFS.c_pos hIFS.cBar_lt_one hPh).symm
  rw [hH_eq, hdH, hLB, hUB]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

end MainDimensionBounds

/-! ### 3. Concrete Non-Vacuity & Joint Intended-Domain Witnesses -/

section ConcreteWitnesses

private theorem primeSet_infinite : ¬ ({p : ℕ | Nat.Prime p} : Set ℕ).Finite := by
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (b + 1)
  have hle : p ≤ b := hb hp_prime
  omega

private theorem true_replicate_mem_prefixLanguage_primeGapSubshift (k : ℕ) :
    (true :: List.replicate k false) ∈ prefixLanguage (primeGapSubshift : Set (ℕ → Bool)) := by
  rw [primeGapSubshift_def, prefixLanguage_sGapSubshift_eq_decomp primeSet_nontrivial.nonempty]
  refine ⟨[true], mem_sGapPrefixLang_iff.mpr (.inr ⟨0, Nat.not_prime_zero,
      fun hf ↦ (primeSet_infinite hf).elim, rfl⟩),
    [], nil_mem_sGapCoreLang _, List.replicate k false,
    ⟨k, fun hf ↦ (primeSet_infinite hf).elim, rfl⟩, rfl⟩

private theorem sGapBlock_mem_followerSet_primeGapSubshift_iff (k m : ℕ) :
    sGapBlock m ∈ followerSet (primeGapSubshift : Set (ℕ → Bool))
      (true :: List.replicate k false) ↔ Nat.Prime (k + m) := by
  rw [mem_followerSet_iff, primeGapSubshift_def]
  have happ : (true :: List.replicate k false) ++ sGapBlock m =
      true :: (List.replicate (k + m) false ++ [true]) := by
    rw [sGapBlock_def, List.cons_append, ← List.append_assoc, ← List.replicate_add]
  rw [happ]
  refine ⟨fun hmem ↦ ?_, fun hprime ↦ ?_⟩
  · obtain ⟨_, ⟨n, gaps, hgaps, _, rfl⟩, hpre⟩ := mem_prefixLanguage_sGapSubshift_iff.mp hmem
    have hlen : (true :: (List.replicate (k + m) false ++ [true])).length = k + m + 2 := by
      simp
    have hget := (prefixWord_eq_iff.mp hpre).2
    have hn0 : n = 0 := by
      cases n with
      | zero => rfl
      | succ n' =>
        have h0 := hget 0 (by rw [hlen]; omega)
        rw [sGapSeq_succ_head] at h0
        cases h0
    subst hn0
    have htrue_end : sGapSeq 0 gaps (k + m + 1) = true := by
      have h1 := hget (k + m + 1) (by rw [hlen]; omega)
      have h2 : (true :: (List.replicate (k + m) false ++ [true]))[k + m + 1]'(by
          rw [hlen]; omega) = true := by
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
        simp
      exact h1.trans h2
    have hfalse_mid : ∀ j < k + m, sGapSeq 0 gaps (j + 1) = false := fun j hj ↦ by
      have h1 := hget (j + 1) (by rw [hlen]; omega)
      have h2 : (true :: (List.replicate (k + m) false ++ [true]))[j + 1]'(by
          rw [hlen]; omega) = false := by
        rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hj]),
          List.getElem_replicate]
      exact h1.trans h2
    rcases sGapSeq_eq_true_iff.mp htrue_end with ⟨r, hr⟩
    have hr1 : r = 1 := by
      rcases lt_trichotomy r 1 with hr0 | rfl | hr2
      · obtain rfl : r = 0 := by omega
        simp at hr
      · rfl
      · have h0_mem : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hle_sum : gaps 0 ≤ ∑ j ∈ Finset.range r, gaps j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem
        have hfalse_g0 := hfalse_mid (gaps 0) (by omega)
        have htrue_g0 : sGapSeq 0 gaps (gaps 0 + 1) = true :=
          sGapSeq_eq_true_iff.mpr ⟨1, by simp; omega⟩
        rw [htrue_g0] at hfalse_g0
        cases hfalse_g0
    subst hr1
    simp only [zero_add, Finset.sum_range_one] at hr
    have hg0_eq : gaps 0 = k + m := by omega
    rw [← hg0_eq]
    exact hgaps 0
  · rw [prefixLanguage_sGapSubshift_eq_decomp primeSet_nontrivial.nonempty]
    refine ⟨[true], mem_sGapPrefixLang_iff.mpr (.inr ⟨0, Nat.not_prime_zero,
        fun hf ↦ (primeSet_infinite hf).elim, rfl⟩),
      sGapBlock (k + m), sGapBlock_mem_sGapCoreLang hprime,
      [], nil_mem_sGapSuffixLang _, ?_⟩
    simp [sGapBlock_def]

/-- **Non-soficity of the prime-gap subshift**: `primeGapSubshift` is not a sofic subshift. -/
theorem not_primeGapSubshift_isSofic : ¬ primeGapSubshift.IsSofic := by
  rw [Subshift.isSofic_iff_finite_followerSetFamily]
  intro hfin
  let φ : ℕ → Set (List Bool) := fun k ↦
    followerSet (primeGapSubshift : Set (ℕ → Bool)) (true :: List.replicate k false)
  have himg : Set.range φ ⊆ followerSetFamily (primeGapSubshift : Set (ℕ → Bool)) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨true :: List.replicate k false,
      true_replicate_mem_prefixLanguage_primeGapSubshift k, rfl⟩
  have hinj : Injective φ := by
    intro k₁ k₂ heq
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    let d : ℕ := k₂ - k₁
    have hd_pos : 1 ≤ d := by omega
    have hstep : ∀ m : ℕ, Nat.Prime (k₁ + m) ↔ Nat.Prime (k₂ + m) := fun m ↦ by
      rw [← sGapBlock_mem_followerSet_primeGapSubshift_iff,
        ← sGapBlock_mem_followerSet_primeGapSubshift_iff]
      exact Eq.to_iff (congrArg (sGapBlock m ∈ ·) heq)
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes k₁
    have hall_prime : ∀ j : ℕ, Nat.Prime (p + j * d) := by
      intro j
      induction j with
      | zero => simpa using hp_prime
      | succ j ih =>
        have h1 : k₁ + (p - k₁ + j * d) = p + j * d := by omega
        have h2 : k₂ + (p - k₁ + j * d) = p + (j + 1) * d := by
          rw [Nat.add_mul, one_mul]; omega
        exact h2 ▸ (hstep (p - k₁ + j * d)).mp (h1 ▸ ih)
    have hcomp := hall_prime p
    rw [show p + p * d = p * (1 + d) by ring] at hcomp
    rcases hcomp.eq_one_or_self_of_dvd p (dvd_mul_right p (1 + d)) with hp1 | hpd
    · exact absurd hp1 hp_prime.ne_one
    · have hp_pos := hp_prime.pos
      nlinarith
  exact (Set.infinite_range_of_injective hinj) (hfin.subset himg)

/-- **Strict monotonicity of `sGapPressureZero` on nontrivial gap sets**: when `S.Nontrivial` and
`0 < c i < cBar i < 1` for both `i : Bool`, `sGapPressureZero S c < sGapPressureZero S cBar`. -/
theorem sGapPressureZero_strictMono {S : Set ℕ} (hS : S.Nontrivial)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hlt : ∀ i, c i < cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    sGapPressureZero S c < sGapPressureZero S cBar := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hlt i).trans (hcBar₁ i)
  have hcBar₀ : ∀ i, 0 < cBar i := fun i ↦ (hc₀ i).trans (hlt i)
  have hle : sGapPressureZero S c ≤ sGapPressureZero S cBar :=
    sGapPressureZero_mono hS.nonempty hc₀ (fun i ↦ (hlt i).le) hcBar₁
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let h : ℝ := sGapPressureZero S c
  have hh_pos : 0 < h := (sGapPressureZero_pos_iff_nontrivial hS.nonempty hc₀ hc₁).mpr hS
  have hsum_c := tsum_sGapPressureZero_eq_one hS hc₀ hc₁
  have hsum_cBar := tsum_sGapPressureZero_eq_one hS hcBar₀ hcBar₁
  rw [← heq] at hsum_cBar
  rcases hS.nonempty with ⟨s₀, hs₀⟩
  let s₀' : S := ⟨s₀, hs₀⟩
  have hpt_le : ∀ s : S,
      c false ^ ((s.1 : ℝ) * h) * c true ^ h ≤
        cBar false ^ ((s.1 : ℝ) * h) * cBar true ^ h := fun s ↦
    mul_le_mul
      (Real.rpow_le_rpow (hc₀ false).le (hlt false).le
        (mul_nonneg (Nat.cast_nonneg s.1) hh_pos.le))
      (Real.rpow_le_rpow (hc₀ true).le (hlt true).le hh_pos.le)
      (Real.rpow_nonneg (hc₀ true).le h) (Real.rpow_nonneg (hcBar₀ false).le _)
  have hpt_lt : c false ^ ((s₀'.1 : ℝ) * h) * c true ^ h <
      cBar false ^ ((s₀'.1 : ℝ) * h) * cBar true ^ h :=
    mul_lt_mul_of_le_of_lt_of_pos_of_nonneg
      (Real.rpow_le_rpow (hc₀ false).le (hlt false).le
        (mul_nonneg (Nat.cast_nonneg s₀'.1) hh_pos.le))
      (Real.rpow_lt_rpow (hc₀ true).le (hlt true) hh_pos)
      (Real.rpow_pos_of_pos (hc₀ false) _)
      (Real.rpow_nonneg (hcBar₀ true).le h)
  have hstrict := (summable_sGap_block_rpow S hc₀ hc₁ hh_pos).tsum_lt_tsum (i := s₀')
    hpt_le hpt_lt (summable_sGap_block_rpow S hcBar₀ hcBar₁ hh_pos)
  linarith

private theorem sGapPressureZero_lt_one_of_const_lt_half {S : Set ℕ} (hS : S.Nontrivial)
    {r : ℝ} (hr₀ : 0 < r) (hr_half : r < 1 / 2) :
    sGapPressureZero S (fun _ ↦ r) < 1 := by
  have hr₁ : r < 1 := by linarith
  let h : ℝ := sGapPressureZero S (fun _ ↦ r)
  have hh_pos : 0 < h :=
    (sGapPressureZero_pos_iff_nontrivial hS.nonempty (fun _ ↦ hr₀) (fun _ ↦ hr₁)).mpr hS
  have hsum_eq1 : ∑' s : S, r ^ ((s.1 : ℝ) * h) * r ^ h = 1 :=
    tsum_sGapPressureZero_eq_one hS (fun _ ↦ hr₀) (fun _ ↦ hr₁)
  by_contra! hge1
  have hle_nat : (∑' s : S, r ^ ((s.1 : ℝ) * h) * r ^ h) ≤ ∑' n : ℕ, r ^ n * r :=
    (summable_sGap_block_rpow S (c := fun _ ↦ r) (fun _ ↦ hr₀) (fun _ ↦ hr₁)
      hh_pos).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun n _ ↦ mul_nonneg (pow_nonneg hr₀.le n) hr₀.le)
      (fun s ↦ by
        rw [← Real.rpow_natCast r s.1]
        exact mul_le_mul
          (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁.le
            (by nlinarith [Nat.cast_nonneg (α := ℝ) s.1]))
          ((Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁.le hge1).trans_eq (Real.rpow_one r))
          (Real.rpow_nonneg hr₀.le h) (Real.rpow_nonneg hr₀.le _))
      ((summable_geometric_of_lt_one hr₀.le hr₁).mul_right r)
  have hgeom : (∑' n : ℕ, r ^ n * r) = r / (1 - r) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr₀.le hr₁, inv_mul_eq_div]
  have hlt1 : r / (1 - r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- **Middle-thirds Cantor subfractal on the Golden Mean shift**: on `cantorIFS` ($c_i = 1/3$) and
$S = \{s \in \mathbb{N} : 1 \le s\}$, all three fractal dimensions equal
`ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 3))` and lie strictly in `(0, 1)`.
-/
theorem cantorIFS_goldenMean_dim_bounds :
    dimH (subfractal cantorUnitInterval cantorIFS
        (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 3)) ∧
      Metric.lowerBoxDim (subfractal cantorUnitInterval cantorIFS
        (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 3)) ∧
      Metric.upperBoxDim (subfractal cantorUnitInterval cantorIFS
        (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero {s : ℕ | 1 ≤ s} (fun _ ↦ 1 / 3)) ∧
      0 < dimH (subfractal cantorUnitInterval cantorIFS
        (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) ∧
      dimH (subfractal cantorUnitInterval cantorIFS
        (sGapSubshift {s : ℕ | 1 ≤ s} : Set (ℕ → Bool))) < 1 := by
  let S₁ : Set ℕ := {s : ℕ | 1 ≤ s}
  have hnt : S₁.Nontrivial :=
    ⟨1, show (1 : ℕ) ≤ 1 from le_rfl, 2, show (1 : ℕ) ≤ 2 by decide, by decide⟩
  obtain ⟨hdH, hLB, hUB⟩ := sGap_subfractal_dim_eq_of_similarity_osc
    isBiLipschitzIFS_cantorIFS satisfiesSubfractalOSC_cantorIFS hnt.nonempty
  have hh_pos : 0 < sGapPressureZero S₁ (fun _ ↦ 1 / 3) :=
    (sGapPressureZero_pos_iff_nontrivial hnt.nonempty (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)).mpr hnt
  have hh_lt1 : sGapPressureZero S₁ (fun _ ↦ 1 / 3) < 1 :=
    sGapPressureZero_lt_one_of_const_lt_half hnt (by norm_num) (by norm_num)
  refine ⟨hdH, hLB, hUB, ?_, ?_⟩
  · rw [hdH]; exact ENNReal.ofReal_pos.mpr hh_pos
  · rw [hdH, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hh_lt1

/-- **Middle-thirds Cantor subfractal on the non-sofic `primeGapSubshift`**: all three fractal
dimensions of $\mathcal{F}_{X_P}$ equal
`ENNReal.ofReal (sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 3))` and lie strictly in
`(0, 1)`. -/
theorem cantorIFS_primeGapSubshift_dim_bounds :
    ¬ primeGapSubshift.IsSofic ∧
      dimH (subfractal cantorUnitInterval cantorIFS (primeGapSubshift : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 3)) ∧
      Metric.lowerBoxDim
        (subfractal cantorUnitInterval cantorIFS (primeGapSubshift : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 3)) ∧
      Metric.upperBoxDim
        (subfractal cantorUnitInterval cantorIFS (primeGapSubshift : Set (ℕ → Bool))) =
        ENNReal.ofReal (sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 3)) ∧
      0 < dimH (subfractal cantorUnitInterval cantorIFS (primeGapSubshift : Set (ℕ → Bool))) ∧
      dimH (subfractal cantorUnitInterval cantorIFS (primeGapSubshift : Set (ℕ → Bool))) < 1 := by
  rw [primeGapSubshift_def]
  obtain ⟨hdH, hLB, hUB⟩ := sGap_subfractal_dim_eq_of_similarity_osc
    isBiLipschitzIFS_cantorIFS satisfiesSubfractalOSC_cantorIFS primeSet_nontrivial.nonempty
  have hh_pos : 0 < sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 3) :=
    (sGapPressureZero_pos_iff_nontrivial primeSet_nontrivial.nonempty (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)).mpr primeSet_nontrivial
  have hh_lt1 : sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 3) < 1 :=
    sGapPressureZero_lt_one_of_const_lt_half primeSet_nontrivial (by norm_num) (by norm_num)
  refine ⟨not_primeGapSubshift_isSofic, hdH, hLB, hUB, ?_, ?_⟩
  · rw [hdH]; exact ENNReal.ofReal_pos.mpr hh_pos
  · rw [hdH, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hh_lt1

/-- Strictly non-self-similar quadratic bi-Lipschitz IFS on `cantorUnitInterval` ($[0, 1] \subseteq
\mathbb{R}^1$):
$f_{\mathrm{false}}(x) = \frac{1}{5} x_0 + \frac{1}{20} x_0^2$ and
$f_{\mathrm{true}}(x) = \frac{7}{10} + \frac{1}{5} x_0 + \frac{1}{20} x_0^2$. -/
def nonlinearCantorIFS (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  match b with
  | false => WithLp.toLp 2 ![(1 / 5 : ℝ) * x 0 + (1 / 20 : ℝ) * (x 0) ^ 2]
  | true => WithLp.toLp 2 ![(7 / 10 : ℝ) + (1 / 5 : ℝ) * x 0 + (1 / 20 : ℝ) * (x 0) ^ 2]

/-- Definitional expansion of `nonlinearCantorIFS`. -/
theorem nonlinearCantorIFS_def (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    nonlinearCantorIFS b x = match b with
      | false => WithLp.toLp 2 ![(1 / 5 : ℝ) * x 0 + (1 / 20 : ℝ) * (x 0) ^ 2]
      | true => WithLp.toLp 2 ![(7 / 10 : ℝ) + (1 / 5 : ℝ) * x 0 + (1 / 20 : ℝ) * (x 0) ^ 2] :=
  rfl

/-- Evaluation of the `false` branch of `nonlinearCantorIFS`. -/
@[simp, grind =] theorem nonlinearCantorIFS_false (x : EuclideanSpace ℝ (Fin 1)) :
    nonlinearCantorIFS false x =
      WithLp.toLp 2 ![(1 / 5 : ℝ) * x 0 + (1 / 20 : ℝ) * (x 0) ^ 2] := rfl

/-- Evaluation of the `true` branch of `nonlinearCantorIFS`. -/
@[simp, grind =] theorem nonlinearCantorIFS_true (x : EuclideanSpace ℝ (Fin 1)) :
    nonlinearCantorIFS true x =
      WithLp.toLp 2 ![(7 / 10 : ℝ) + (1 / 5 : ℝ) * x 0 + (1 / 20 : ℝ) * (x 0) ^ 2] := rfl

private lemma dist_fin_one_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  have hsq : dist x y ^ 2 = |x 0 - y 0| ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq

/-- `nonlinearCantorIFS` satisfies `IsBiLipschitzIFS` on `cantorUnitInterval` with strictly
distinct lower and upper contraction ratios $c_i = 1/5 < 3/10 = \bar{c}_i$. -/
theorem isBiLipschitzIFS_nonlinearCantorIFS :
    IsBiLipschitzIFS cantorUnitInterval nonlinearCantorIFS
      (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) := by
  refine isBiLipschitzIFS_iff.mpr
    ⟨isBiLipschitzIFS_cantorIFS.isCompact_K, isBiLipschitzIFS_cantorIFS.nonempty_K,
      ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun b x hx y hy ↦ ?_⟩
  · intro b x hx
    rcases mem_cantorUnitInterval_iff.mp hx with ⟨hx0, hx1⟩
    have hsq0 : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
    have hsq1 : (x 0) ^ 2 ≤ 1 := by nlinarith
    cases b
    · simp only [nonlinearCantorIFS_false, mem_cantorUnitInterval_iff, Matrix.cons_val_zero]
      exact ⟨by linarith, by linarith⟩
    · simp only [nonlinearCantorIFS_true, mem_cantorUnitInterval_iff, Matrix.cons_val_zero]
      exact ⟨by linarith, by linarith⟩
  · rcases mem_cantorUnitInterval_iff.mp hx with ⟨hx0, hx1⟩
    rcases mem_cantorUnitInterval_iff.mp hy with ⟨hy0, hy1⟩
    let s : ℝ := 1 / 5 + (1 / 20 : ℝ) * (x 0 + y 0)
    have hs_lo : 1 / 5 ≤ s := by dsimp [s]; linarith
    have hs_hi : s ≤ 3 / 10 := by dsimp [s]; linarith
    have hs_nn : 0 ≤ s := by linarith
    have hdiff : (nonlinearCantorIFS b x) 0 - (nonlinearCantorIFS b y) 0 = s * (x 0 - y 0) := by
      cases b <;> simp only [nonlinearCantorIFS_false, nonlinearCantorIFS_true,
        Matrix.cons_val_zero, s] <;> ring
    rw [dist_fin_one_eq_abs x y,
      dist_fin_one_eq_abs (nonlinearCantorIFS b x) (nonlinearCantorIFS b y),
      hdiff, abs_mul, abs_of_nonneg hs_nn]
    exact ⟨mul_le_mul_of_nonneg_right hs_lo (abs_nonneg _),
      mul_le_mul_of_nonneg_right hs_hi (abs_nonneg _)⟩

/-- The branch images of `nonlinearCantorIFS` on `cantorUnitInterval` ($[0, 1/4]$ and
$[7/10, 19/20]$) are disjoint. -/
theorem disjoint_nonlinearCantorIFS_cantorUnitInterval :
    Disjoint (nonlinearCantorIFS false '' cantorUnitInterval)
      (nonlinearCantorIFS true '' cantorUnitInterval) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rcases mem_cantorUnitInterval_iff.mp hx with ⟨hx0, hx1⟩
  rcases mem_cantorUnitInterval_iff.mp hy with ⟨hy0, _⟩
  have hx_sq1 : (x 0) ^ 2 ≤ 1 := by nlinarith
  have hy_sq0 : 0 ≤ (y 0) ^ 2 := sq_nonneg (y 0)
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxy
  simp only [nonlinearCantorIFS_false, nonlinearCantorIFS_true, Matrix.cons_val_zero] at h0
  linarith

/-- Neither branch of `nonlinearCantorIFS` is a similarity contraction on `cantorUnitInterval`. -/
theorem not_exists_similarity_ratio_nonlinearCantorIFS (b : Bool) :
    ¬ ∃ r : ℝ, ∀ x ∈ cantorUnitInterval, ∀ y ∈ cantorUnitInterval,
      dist (nonlinearCantorIFS b x) (nonlinearCantorIFS b y) = r * dist x y := by
  rintro ⟨r, hr⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx₀ : x₀ ∈ cantorUnitInterval := by simp [x₀]
  have hx₁ : x₁ ∈ cantorUnitInterval := by simp [x₁]; norm_num
  have hx₂ : x₂ ∈ cantorUnitInterval := by simp [x₂]
  have h1 := hr x₁ hx₁ x₀ hx₀
  have h2 := hr x₂ hx₂ x₀ hx₀
  rw [dist_fin_one_eq_abs (nonlinearCantorIFS b x₁) (nonlinearCantorIFS b x₀),
    dist_fin_one_eq_abs x₁ x₀] at h1
  rw [dist_fin_one_eq_abs (nonlinearCantorIFS b x₂) (nonlinearCantorIFS b x₀),
    dist_fin_one_eq_abs x₂ x₀] at h2
  cases b <;> simp only [nonlinearCantorIFS_false, nonlinearCantorIFS_true,
    x₀, x₁, x₂, Matrix.cons_val_zero] at h1 h2 <;> norm_num at h1 h2 <;> linarith

/-- **Joint strictly non-self-similar non-sofic witness on `primeGapSubshift`**:
for the quadratic bi-Lipschitz IFS `nonlinearCantorIFS` ($c_i = 1/5 < 3/10 = \bar{c}_i$) on the
non-sofic prime-gap subshift `primeGapSubshift`:
- `primeGapSubshift` is non-sofic;
- neither branch of `nonlinearCantorIFS` is a similarity on `cantorUnitInterval`;
- the lower and upper pressure zeros satisfy `0 < h ∧ h < H ∧ H < 1` strictly;
- `ENNReal.ofReal h ≤ dimH F ≤ lowerBoxDim F ≤ upperBoxDim F ≤ ENNReal.ofReal H`. -/
theorem nonlinearCantorIFS_primeGapSubshift_dim_bounds :
    ¬ primeGapSubshift.IsSofic ∧
      IsBiLipschitzIFS cantorUnitInterval nonlinearCantorIFS (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) ∧
      Disjoint (nonlinearCantorIFS false '' cantorUnitInterval)
        (nonlinearCantorIFS true '' cantorUnitInterval) ∧
      (∀ b : Bool, ¬ ∃ r : ℝ, ∀ x ∈ cantorUnitInterval, ∀ y ∈ cantorUnitInterval,
        dist (nonlinearCantorIFS b x) (nonlinearCantorIFS b y) = r * dist x y) ∧
      0 < sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 5) ∧
      sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 5) <
        sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 3 / 10) ∧
      sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 3 / 10) < 1 ∧
      ENNReal.ofReal (sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 1 / 5)) ≤
        dimH (subfractal cantorUnitInterval nonlinearCantorIFS
          (primeGapSubshift : Set (ℕ → Bool))) ∧
      dimH (subfractal cantorUnitInterval nonlinearCantorIFS (primeGapSubshift : Set (ℕ → Bool))) ≤
        Metric.lowerBoxDim
          (subfractal cantorUnitInterval nonlinearCantorIFS (primeGapSubshift : Set (ℕ → Bool))) ∧
      Metric.lowerBoxDim
          (subfractal cantorUnitInterval nonlinearCantorIFS (primeGapSubshift : Set (ℕ → Bool))) ≤
        Metric.upperBoxDim
          (subfractal cantorUnitInterval nonlinearCantorIFS (primeGapSubshift : Set (ℕ → Bool))) ∧
      Metric.upperBoxDim
          (subfractal cantorUnitInterval nonlinearCantorIFS (primeGapSubshift : Set (ℕ → Bool))) ≤
        ENNReal.ofReal (sGapPressureZero {p : ℕ | Nat.Prime p} (fun _ ↦ 3 / 10)) := by
  let P : Set ℕ := {p : ℕ | Nat.Prime p}
  have hh_pos : 0 < sGapPressureZero P (fun _ ↦ 1 / 5) :=
    (sGapPressureZero_pos_iff_nontrivial primeSet_nontrivial.nonempty (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)).mpr primeSet_nontrivial
  have hh_lt_H : sGapPressureZero P (fun _ ↦ 1 / 5) < sGapPressureZero P (fun _ ↦ 3 / 10) :=
    sGapPressureZero_strictMono primeSet_nontrivial (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)
  have hH_lt1 : sGapPressureZero P (fun _ ↦ 3 / 10) < 1 :=
    sGapPressureZero_lt_one_of_const_lt_half primeSet_nontrivial (by norm_num) (by norm_num)
  rw [primeGapSubshift_def]
  obtain ⟨hdH_ge, _, _, _, _, hUB_le⟩ :=
    sGap_subfractal_dim_bounds_of_disjoint isBiLipschitzIFS_nonlinearCantorIFS
      disjoint_nonlinearCantorIFS_cantorUnitInterval primeSet_nontrivial.nonempty
  obtain ⟨hdH_LB, hLB_UB⟩ := dimH_le_lowerBoxDim_le_upperBoxDim
    (subfractal cantorUnitInterval nonlinearCantorIFS (sGapSubshift P : Set (ℕ → Bool)))
  exact ⟨not_primeGapSubshift_isSofic, isBiLipschitzIFS_nonlinearCantorIFS,
    disjoint_nonlinearCantorIFS_cantorUnitInterval, not_exists_similarity_ratio_nonlinearCantorIFS,
    hh_pos, hh_lt_H, hH_lt1, hdH_ge, hdH_LB, hLB_UB, hUB_le⟩

end ConcreteWitnesses

end Papers.arxiv_2403_15608
