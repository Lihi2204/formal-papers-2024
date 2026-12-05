module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.EuclideanDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Radial Cutoffs and Infinite-Dimensional Convex Hulls

Analytical and topological tools for smooth time-change and vector-field perturbations on
Euclidean balls and Hausdorff real topological vector spaces:
1. **Smooth radial rapid-decay cutoffs**: given any strictly decreasing positive sequence
   $1 = \beta_0 > \beta_1 > \beta_2 > \dots > 0$, construction of a globally $C^\infty$ radial
   function $\omega : \mathbb{R}^n \to [0, 1]$ vanishing solely at $0$, bounded by $\beta_i$ on
   $B^n(1 / (i + 1))$, and identically equal to $1$ outside $B^n(1)$ so that $1 - \omega$ is
   compactly supported inside the closed unit ball.
2. **Smooth even-power radial cutoffs**: explicit $C^\infty$ one-dimensional and radial functions
   `smoothEvenPow1D` and `smoothEvenPowRadial` interpolating $\tau^{2\ell}$ on $[-1/2, 1/2]$ with
   $1$ on $\mathbb{R} \setminus (-1, 1)$, quadratic upper bounds, compact support of $1 - \alpha$,
   and linear independence of the radial family $\ell \mapsto \alpha_{2(\ell + 1)}$ on punctured
   neighborhoods of the origin when $m \ge 1$.
3. **Convex hulls of linearly independent sequences**: connectedness, infinite linear span
   dimension, and infinite Lebesgue covering dimension ($\dim(\mathrm{conv}(S)) = \top$) in any
   Hausdorff real topological vector space.

## Main declarations

- `exists_contDiff_rapidDecayCutoff`, `exists_contDiff_rapidDecayCutoff_succ`,
  `exists_contDiff_rapidDecayCutoff_geometric`.
- `smoothEvenPow1D`, `contDiff_smoothEvenPow1D`, `smoothEvenPow1D_mem_Icc`,
  `smoothEvenPow1D_eq_pow_of_abs_le_half`, `smoothEvenPow1D_eq_one_of_one_le_abs`,
  `smoothEvenPow1D_eq_zero_iff`, `smoothEvenPow1D_le_four_mul_sq`.
- `smoothEvenPowRadial`, `smoothEvenPowRadial_eq_smoothEvenPow1D`, `contDiff_smoothEvenPowRadial`,
  `smoothEvenPowRadial_mem_Icc`, `smoothEvenPowRadial_eq_zero_iff`,
  `hasCompactSupport_one_sub_smoothEvenPowRadial`, `smoothEvenPowRadial_le_four_mul_norm_sq`,
  `eq_zero_of_sum_smoothEvenPowRadial_eq_zero`, `linearIndependent_smoothEvenPowRadial`.
- `isConnected_convexHull_of_nonempty`,
  `not_finiteDimensional_span_convexHull_of_linearIndependent`,
  `coveringDim_convexHull_eq_top_of_linearIndependent`,
  `isConnected_and_coveringDim_eq_top_convexHull_of_linearIndependent`,
  `isConnected_and_coveringDim_eq_top_convexHull_smoothEvenPowRadial`.

## Source correspondence

- `main.tex` (`arXiv:2408.00285`), `\label{exifunofpr}`
  (lines 507–515): `exists_contDiff_rapidDecayCutoff`, `exists_contDiff_rapidDecayCutoff_succ`,
  `exists_contDiff_rapidDecayCutoff_geometric`.
- `main.tex` (`arXiv:2408.00285`), Section 3, Step 2
  (lines 624–654): `smoothEvenPow1D`, `smoothEvenPowRadial`, and their regularity, support,
  monotonicity, quadratic-bound, and linear-independence API.
- `main.tex` (`arXiv:2408.00285`), Section 3, Step 2
  (lines 671–712): `isConnected_convexHull_of_nonempty`,
  `not_finiteDimensional_span_convexHull_of_linearIndependent`,
  `coveringDim_convexHull_eq_top_of_linearIndependent`,
  `isConnected_and_coveringDim_eq_top_convexHull_of_linearIndependent`,
  `isConnected_and_coveringDim_eq_top_convexHull_smoothEvenPowRadial`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_00285

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### Smooth Radial Rapid-Decay Cutoff -/

section RapidDecayCutoff

private def invSqSeq (k : ℕ) : ℝ :=
  ((k : ℝ) + 1)⁻¹ ^ 2

private lemma invSqSeq_succ_lt (k : ℕ) : invSqSeq (k + 1) < invSqSeq k := by
  rw [invSqSeq, invSqSeq]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (k : ℝ) + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hinv : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ < ((k : ℝ) + 1)⁻¹ := inv_strictAnti₀ hk1 hk2
  exact pow_lt_pow_left₀ hinv (by positivity) (by norm_num)

private lemma invSqSeq_sub_pos (k : ℕ) : 0 < invSqSeq k - invSqSeq (k + 1) :=
  sub_pos.mpr (invSqSeq_succ_lt k)

private def radialShellStep (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - invSqSeq (k + 1)) / (invSqSeq k - invSqSeq (k + 1)))

private lemma contDiff_radialShellStep (n k : ℕ) :
    ContDiff ℝ ∞ (radialShellStep n k) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

private lemma radialShellStep_nonneg (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialShellStep n k x :=
  Real.smoothTransition.nonneg _

private lemma radialShellStep_le_one (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    radialShellStep n k x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma radialShellStep_eq_zero_of_norm_le {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ (((k + 1 : ℕ) : ℝ) + 1)⁻¹) : radialShellStep n k x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (invSqSeq_sub_pos k).le
  rw [sub_nonpos, invSqSeq]
  exact pow_le_pow_left₀ (norm_nonneg x) hx 2

private lemma radialShellStep_pos_of_lt_norm {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ < ‖x‖) : 0 < radialShellStep n k x := by
  apply Real.smoothTransition.pos_of_pos
  apply div_pos _ (invSqSeq_sub_pos k)
  rw [sub_pos, invSqSeq]
  exact pow_lt_pow_left₀ hx (by positivity) (by norm_num)

private lemma radialShellStep_eq_one_of_le_norm {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ((k : ℝ) + 1)⁻¹ ≤ ‖x‖) : radialShellStep n k x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (invSqSeq_sub_pos k)]
  have hsq : invSqSeq k ≤ ‖x‖ ^ 2 := by
    rw [invSqSeq]
    exact pow_le_pow_left₀ (by positivity) hx 2
  linarith

private lemma exists_global_bound_iteratedFDeriv_radialShellStep (n k m : ℕ) :
    ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m (radialShellStep n k) x‖ ≤ R := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcont : Continuous fun x : E ↦ ‖iteratedFDeriv ℝ m (radialShellStep n k) x‖ :=
    ((contDiff_radialShellStep n k).continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image hcont.continuousOn
  refine ⟨max R 1, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : E) 1
  · exact (hR (mem_image_of_mem _ hx)).trans (le_max_left R 1)
  · have hx_gt : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    have hev : radialShellStep n k =ᶠ[𝓝 x] fun _ : E ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt] with y hy
      exact radialShellStep_eq_one_of_le_norm
        ((inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])).trans hy.le)
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hm]
      simp

private def outerRadialCutoff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4) / (3 / 4))

private lemma contDiff_outerRadialCutoff (n : ℕ) :
    ContDiff ℝ ∞ (outerRadialCutoff n) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

private lemma outerRadialCutoff_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ outerRadialCutoff n x :=
  Real.smoothTransition.nonneg _

private lemma outerRadialCutoff_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    outerRadialCutoff n x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma outerRadialCutoff_eq_zero_of_norm_le_half {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1 / 2) : outerRadialCutoff n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  linarith

private lemma outerRadialCutoff_pos_of_half_lt_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : 1 / 2 < ‖x‖) : 0 < outerRadialCutoff n x := by
  apply Real.smoothTransition.pos_of_pos
  apply div_pos _ (by norm_num)
  have hsq : (1 / 2 : ℝ) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx (by norm_num) (by norm_num)
  linarith

private lemma outerRadialCutoff_eq_one_of_one_le_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : 1 ≤ ‖x‖) : outerRadialCutoff n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by norm_num : (0 : ℝ) < 3 / 4)]
  have hsq : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ zero_le_one hx 2
  linarith

private lemma tsupport_one_sub_subset_closedBall {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x, 1 ≤ ‖x‖ → f x = 1) :
    tsupport (fun x ↦ 1 - f x) ⊆ closedBall 0 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hnot
  exact hx (by simp [hf x hx1.le])

/-- Given a strictly decreasing sequence `β : ℕ → ℝ` of positive numbers with `β 0 = 1`, there
exists a globally smooth function `φ : EuclideanSpace ℝ (Fin n) → ℝ` taking values in `[0, 1]`,
vanishing exclusively at the origin, satisfying `|φ x| ≤ β i` on `ball 0 (1 / (i + 1))` for all
`i : ℕ`, and equal to `1` whenever `1 ≤ ‖x‖` (so that `1 - φ` has compact support contained in
`closedBall 0 1`). -/
theorem exists_contDiff_rapidDecayCutoff (n : ℕ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1)
    (hβ_anti : StrictAnti β) (hβ_pos : ∀ i, 0 < β i) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ x, φ x = 0 ↔ x = 0) ∧
      (∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        x ∈ ball 0 (1 / ((i : ℝ) + 1)) → |φ x| ≤ β i) ∧
      (∀ x, 1 ≤ ‖x‖ → φ x = 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ ball 0 1, φ x = 1) ∧
      HasCompactSupport (fun x ↦ 1 - φ x) ∧
      tsupport (fun x ↦ 1 - φ x) ⊆ closedBall 0 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  choose R hR using exists_global_bound_iteratedFDeriv_radialShellStep n
  let B : ℕ → ℝ := fun k ↦ 1 + ∑ m ∈ Finset.range (k + 1), max (R k m) 0
  have hB_one : ∀ k, 1 ≤ B k := fun k ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hB_pos : ∀ k, 0 < B k := fun k ↦ lt_of_lt_of_le zero_lt_one (hB_one k)
  have hR_le_B : ∀ k m, m ≤ k → ∀ x : E,
      ‖iteratedFDeriv ℝ m (radialShellStep n k) x‖ ≤ B k := fun k m hmk x ↦ by
    have hm_mem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)
    have hle : max (R k m) 0 ≤ ∑ j ∈ Finset.range (k + 1), max (R k j) 0 :=
      Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) hm_mem
    linarith [hR k m x, le_max_left (R k m) 0]
  let c : ℕ → ℝ := fun k ↦ min (β (k + 1) / 2 / 2 ^ k) ((1 : ℝ) / 2 / 2 ^ k / B k)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    have h1 : 0 < β (k + 1) := hβ_pos (k + 1)
    have h2 : 0 < B k := hB_pos k
    exact lt_min (by positivity) (by positivity)
  have hc_le_geom : ∀ k, c k ≤ (1 : ℝ) / 2 / 2 ^ k := fun k ↦
    (min_le_right _ _).trans (div_le_self (by positivity) (hB_one k))
  let g : E → ℝ := fun x ↦ ∑' k : ℕ, c k * radialShellStep n k x
  have hg_term_nonneg : ∀ k (x : E), 0 ≤ c k * radialShellStep n k x := fun k x ↦
    mul_nonneg (hc_pos k).le (radialShellStep_nonneg n k x)
  have hg_term_le : ∀ k (x : E), c k * radialShellStep n k x ≤ (1 : ℝ) / 2 / 2 ^ k := fun k x ↦
    (mul_le_of_le_one_right (hc_pos k).le (radialShellStep_le_one n k x)).trans (hc_le_geom k)
  have hg_summable : ∀ x : E, Summable fun k ↦ c k * radialShellStep n k x := fun x ↦
    Summable.of_nonneg_of_le (fun k ↦ hg_term_nonneg k x) (fun k ↦ hg_term_le k x)
      (summable_geometric_two' 1)
  have hg_nonneg : ∀ x : E, 0 ≤ g x := fun x ↦ tsum_nonneg (fun k ↦ hg_term_nonneg k x)
  have hg_le_one : ∀ x : E, g x ≤ 1 := fun x ↦
    (Summable.tsum_le_tsum (fun k ↦ hg_term_le k x) (hg_summable x)
      (summable_geometric_two' 1)).trans_eq (tsum_geometric_two' 1)
  have hg_contDiff : ContDiff ℝ ∞ g := by
    have hterm_smooth : ∀ k, ContDiff ℝ ∞ (fun x : E ↦ c k • radialShellStep n k x) :=
      fun k ↦ (contDiff_radialShellStep n k).const_smul (c k)
    refine contDiff_tsum_of_eventually hterm_smooth (fun _ _ ↦ summable_geometric_two' 1) ?_
    intro m _
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    refine ⟨m, fun k hmk x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ m (c k • radialShellStep n k) x‖ ≤ 1 / 2 / 2 ^ k
    rw [iteratedFDeriv_const_smul_apply
        ((contDiff_radialShellStep n k).contDiffAt.of_le (mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (hc_pos k).le]
    calc
      c k * ‖iteratedFDeriv ℝ m (radialShellStep n k) x‖
        ≤ ((1 : ℝ) / 2 / 2 ^ k / B k) * B k :=
          mul_le_mul (min_le_right _ _) (hR_le_B k m hmk x) (norm_nonneg _) (by positivity)
      _ = (1 : ℝ) / 2 / 2 ^ k := div_mul_cancel₀ _ (hB_pos k).ne'
  have hg_zero : g 0 = 0 := by
    have h0 : ∀ k, radialShellStep n k 0 = 0 := fun k ↦
      radialShellStep_eq_zero_of_norm_le (by rw [norm_zero]; positivity)
    simp [g, h0]
  have hg_pos : ∀ {x : E}, x ≠ 0 → 0 < g x := fun {x} hx ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
    have hk' : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ < ‖x‖ := by
      have hlt : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ < 1 / ((k : ℝ) + 1) := by
        rw [one_div]
        exact inv_strictAnti₀ (by positivity) (by push_cast; linarith)
      exact hlt.trans hk
    exact (hg_summable x).tsum_pos (fun j ↦ hg_term_nonneg j x) k
      (mul_pos (hc_pos k) (radialShellStep_pos_of_lt_norm hk'))
  have hg_decay : ∀ (j : ℕ) (x : E),
      x ∈ ball 0 (1 / (((j + 1 : ℕ) : ℝ) + 1)) → g x ≤ β (j + 1) := by
    intro j x hx
    have hx_norm : ‖x‖ < (((j + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      simpa [mem_ball, dist_zero_right, one_div] using hx
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) (hg_summable x)
      (summable_geometric_two' (β (j + 1)))).trans_eq (tsum_geometric_two' (β (j + 1)))
    rcases lt_or_ge k j with hkj | hjk
    · have hle : (((j + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right hkj.le 1) 1
      rw [radialShellStep_eq_zero_of_norm_le (hx_norm.le.trans hle), mul_zero]
      have hpos : 0 < β (j + 1) := hβ_pos (j + 1)
      positivity
    · have hβ_le : β (k + 1) ≤ β (j + 1) := hβ_anti.antitone (Nat.add_le_add_right hjk 1)
      calc
        c k * radialShellStep n k x ≤ c k :=
          mul_le_of_le_one_right (hc_pos k).le (radialShellStep_le_one n k x)
        _ ≤ β (k + 1) / 2 / 2 ^ k := min_le_left _ _
        _ ≤ β (j + 1) / 2 / 2 ^ k := by gcongr
  let φ : E → ℝ := fun x ↦ (1 - outerRadialCutoff n x) * g x + outerRadialCutoff n x
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    ((contDiff_const.sub (contDiff_outerRadialCutoff n)).mul hg_contDiff).add
      (contDiff_outerRadialCutoff n)
  have hφ_Icc : ∀ x : E, φ x ∈ Icc 0 1 := fun x ↦ by
    have hχ0 := outerRadialCutoff_nonneg n x
    have hχ1 := outerRadialCutoff_le_one n x
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hχ1) (hg_nonneg x)) hχ0, ?_⟩
    calc
      (1 - outerRadialCutoff n x) * g x + outerRadialCutoff n x
        ≤ (1 - outerRadialCutoff n x) * 1 + outerRadialCutoff n x := by
          gcongr; exact hg_le_one x
      _ = 1 := by ring
  have hφ_zero_iff : ∀ x : E, φ x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hx
      rcases le_or_gt ‖x‖ (1 / 2) with hle | hgt
      · have hχ : outerRadialCutoff n x = 0 := outerRadialCutoff_eq_zero_of_norm_le_half hle
        have hpos : 0 < φ x := by simpa [φ, hχ] using hg_pos hx
        exact hpos.ne' h0
      · have hχ_pos : 0 < outerRadialCutoff n x := outerRadialCutoff_pos_of_half_lt_norm hgt
        have hterm : 0 ≤ (1 - outerRadialCutoff n x) * g x :=
          mul_nonneg (sub_nonneg.mpr (outerRadialCutoff_le_one n x)) (hg_nonneg x)
        linarith
    · subst hx
      simp [φ, hg_zero, outerRadialCutoff_eq_zero_of_norm_le_half (x := (0 : E)) (by norm_num)]
  have hφ_decay : ∀ (i : ℕ) (x : E), x ∈ ball 0 (1 / ((i : ℝ) + 1)) → |φ x| ≤ β i := by
    intro i x hx
    rw [abs_of_nonneg (hφ_Icc x).1]
    rcases i with _ | j
    · exact (hφ_Icc x).2.trans_eq hβ₀.symm
    · have hx_half : ‖x‖ ≤ 1 / 2 := by
        have hx_lt : ‖x‖ < 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
          simpa [mem_ball, dist_zero_right] using hx
        have hle : 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) := by
          apply one_div_le_one_div_of_le (by norm_num)
          push_cast; linarith [j.cast_nonneg (α := ℝ)]
        exact hx_lt.le.trans hle
      have hχ : outerRadialCutoff n x = 0 := outerRadialCutoff_eq_zero_of_norm_le_half hx_half
      simpa [φ, hχ] using hg_decay j x hx
  have hφ_one : ∀ x : E, 1 ≤ ‖x‖ → φ x = 1 := fun x hx ↦ by
    simp [φ, outerRadialCutoff_eq_one_of_one_le_norm hx]
  have hφ_annulus : ∀ x ∈ ball (0 : E) 2 \ ball 0 1, φ x = 1 := fun x hx ↦
    hφ_one x (by simpa [mem_ball, dist_zero_right] using hx.2)
  have htsupp : tsupport (fun x ↦ 1 - φ x) ⊆ closedBall 0 1 :=
    tsupport_one_sub_subset_closedBall hφ_one
  exact ⟨φ, hφ_smooth, hφ_Icc, hφ_zero_iff, hφ_decay, hφ_one, hφ_annulus,
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _) htsupp, htsupp⟩

/-- Unshifted-index version of `exists_contDiff_rapidDecayCutoff`: given a strictly decreasing
sequence `β : ℕ → ℝ` of positive numbers with `β 0 < 1` (corresponding to
$1 = \beta_{-1} > \beta_0 > \beta_1 > \dots > 0$), there exists a globally smooth function
`φ : EuclideanSpace ℝ (Fin n) → ℝ` taking values in `[0, 1]`, vanishing exclusively at `0`,
satisfying `|φ x| ≤ β i` on `ball 0 (1 / (i + 2))` for all `i : ℕ`, and equal to `1` outside
`ball 0 1` with `1 - φ` compactly supported in `closedBall 0 1`. -/
theorem exists_contDiff_rapidDecayCutoff_succ (n : ℕ) {β : ℕ → ℝ} (hβ₀ : β 0 < 1)
    (hβ_anti : StrictAnti β) (hβ_pos : ∀ i, 0 < β i) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ x, φ x = 0 ↔ x = 0) ∧
      (∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        x ∈ ball 0 (1 / ((i : ℝ) + 2)) → |φ x| ≤ β i) ∧
      (∀ x, 1 ≤ ‖x‖ → φ x = 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ ball 0 1, φ x = 1) ∧
      HasCompactSupport (fun x ↦ 1 - φ x) ∧
      tsupport (fun x ↦ 1 - φ x) ⊆ closedBall 0 1 := by
  let β' : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | i + 1 => β i
  have hβ'_anti : StrictAnti β' := strictAnti_nat_of_succ_lt fun k ↦ by
    cases k with
    | zero => exact hβ₀
    | succ i => exact hβ_anti (Nat.lt_succ_self i)
  have hβ'_pos : ∀ k, 0 < β' k := fun k ↦ by
    cases k with
    | zero => exact zero_lt_one
    | succ i => exact hβ_pos i
  obtain ⟨φ, hsm, hIcc, h0, hdec, hone, hann, hcs, hts⟩ :=
    exists_contDiff_rapidDecayCutoff n rfl hβ'_anti hβ'_pos
  refine ⟨φ, hsm, hIcc, h0, fun i x hx ↦ ?_, hone, hann, hcs, hts⟩
  have hball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
    convert hx using 2
    push_cast
    ring
  exact hdec (i + 1) x hball

/-- Canonical geometric instantiation of `exists_contDiff_rapidDecayCutoff` on
`EuclideanSpace ℝ (Fin n)` with `β i = (1 / 2) ^ i`, witnessing joint satisfiability of all
hypotheses and conclusions. -/
theorem exists_contDiff_rapidDecayCutoff_geometric (n : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ x, φ x = 0 ↔ x = 0) ∧
      (∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        x ∈ ball 0 (1 / ((i : ℝ) + 1)) → |φ x| ≤ (1 / 2 : ℝ) ^ i) ∧
      HasCompactSupport (fun x ↦ 1 - φ x) := by
  have hanti : StrictAnti (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  obtain ⟨φ, hsm, hIcc, h0, hdec, -, -, hcs, -⟩ :=
    exists_contDiff_rapidDecayCutoff n (pow_zero _) hanti (fun _ ↦ by positivity)
  exact ⟨φ, hsm, hIcc, h0, hdec, hcs⟩

end RapidDecayCutoff

/-! ### Smooth Even-Power Radial Cutoffs -/

section SmoothEvenPowerCutoffs

/-- One-dimensional smooth even-power cutoff $\beta_{2\ell} : \mathbb{R} \to \mathbb{R}$ equal to
$\tau^{2\ell}$ for $|\tau| \le 1 / 2$ and to $1$ for $|\tau| \ge 1$. -/
def smoothEvenPow1D (ℓ : ℕ) (τ : ℝ) : ℝ :=
  τ ^ (2 * ℓ) * (1 - Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4))) +
    Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4))

/-- Definitional formula for `smoothEvenPow1D`. -/
theorem smoothEvenPow1D_def (ℓ : ℕ) (τ : ℝ) :
    smoothEvenPow1D ℓ τ =
      τ ^ (2 * ℓ) * (1 - Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4))) +
        Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4)) :=
  by rfl

/-- For every `ℓ : ℕ`, `smoothEvenPow1D ℓ` is $C^\infty$ on `ℝ`. -/
theorem contDiff_smoothEvenPow1D (ℓ : ℕ) : ContDiff ℝ ∞ (smoothEvenPow1D ℓ) := by
  have htr : ContDiff ℝ ∞ (fun τ : ℝ ↦ Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4))) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  exact ((contDiff_id.pow (2 * ℓ)).mul (contDiff_const.sub htr)).add htr

@[simp, grind =]
theorem smoothEvenPow1D_neg (ℓ : ℕ) (τ : ℝ) :
    smoothEvenPow1D ℓ (-τ) = smoothEvenPow1D ℓ τ := by
  simp [smoothEvenPow1D, pow_mul]

@[simp, grind =]
theorem smoothEvenPow1D_abs (ℓ : ℕ) (τ : ℝ) :
    smoothEvenPow1D ℓ |τ| = smoothEvenPow1D ℓ τ := by
  simp [smoothEvenPow1D, pow_mul]

/-- For every `ℓ : ℕ` and `τ : ℝ`, `smoothEvenPow1D ℓ τ ∈ [0, 1]`. -/
theorem smoothEvenPow1D_mem_Icc (ℓ : ℕ) (τ : ℝ) : smoothEvenPow1D ℓ τ ∈ Icc 0 1 := by
  rw [smoothEvenPow1D]
  set s := Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hpow0 : 0 ≤ τ ^ (2 * ℓ) := by rw [pow_mul]; positivity
  refine ⟨add_nonneg (mul_nonneg hpow0 (sub_nonneg.mpr hs1)) hs0, ?_⟩
  rcases le_or_gt (τ ^ 2) 1 with hle | hgt
  · have hpow1 : τ ^ (2 * ℓ) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg τ) hle
    calc
      τ ^ (2 * ℓ) * (1 - s) + s ≤ 1 * (1 - s) + s := by gcongr
      _ = 1 := by ring
  · have hs_eq : s = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    simp [hs_eq]

/-- Nonnegativity of `smoothEvenPow1D ℓ τ`. -/
theorem smoothEvenPow1D_nonneg (ℓ : ℕ) (τ : ℝ) : 0 ≤ smoothEvenPow1D ℓ τ :=
  (smoothEvenPow1D_mem_Icc ℓ τ).1

/-- Upper bound `smoothEvenPow1D ℓ τ ≤ 1`. -/
theorem smoothEvenPow1D_le_one (ℓ : ℕ) (τ : ℝ) : smoothEvenPow1D ℓ τ ≤ 1 :=
  (smoothEvenPow1D_mem_Icc ℓ τ).2

/-- For `|τ| ≤ 1 / 2`, `smoothEvenPow1D ℓ τ` agrees exactly with `τ ^ (2 * ℓ)`. -/
theorem smoothEvenPow1D_eq_pow_of_abs_le_half {ℓ : ℕ} {τ : ℝ} (hτ : |τ| ≤ 1 / 2) :
    smoothEvenPow1D ℓ τ = τ ^ (2 * ℓ) := by
  have hs : Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4)) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    nlinarith [sq_abs τ, abs_nonneg τ]
  rw [smoothEvenPow1D, hs]
  ring

/-- On `[-1 / 2, 1 / 2]`, `smoothEvenPow1D ℓ τ` equals `τ ^ (2 * ℓ)`. -/
theorem smoothEvenPow1D_eq_pow_of_mem_Icc {ℓ : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2) (1 / 2)) :
    smoothEvenPow1D ℓ τ = τ ^ (2 * ℓ) :=
  smoothEvenPow1D_eq_pow_of_abs_le_half (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)

/-- On `(-1 / 2, 1 / 2)`, `smoothEvenPow1D ℓ τ` equals `τ ^ (2 * ℓ)`. -/
theorem smoothEvenPow1D_eq_pow_of_mem_Ioo {ℓ : ℕ} {τ : ℝ} (hτ : τ ∈ Ioo (-1 / 2) (1 / 2)) :
    smoothEvenPow1D ℓ τ = τ ^ (2 * ℓ) :=
  smoothEvenPow1D_eq_pow_of_mem_Icc ⟨hτ.1.le, hτ.2.le⟩

/-- For `1 ≤ |τ|`, `smoothEvenPow1D ℓ τ = 1`. -/
theorem smoothEvenPow1D_eq_one_of_one_le_abs {ℓ : ℕ} {τ : ℝ} (hτ : 1 ≤ |τ|) :
    smoothEvenPow1D ℓ τ = 1 := by
  have hs : Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by norm_num : (0 : ℝ) < 3 / 4)]
    nlinarith [sq_abs τ, abs_nonneg τ]
  rw [smoothEvenPow1D, hs]
  ring

/-- On `ℝ \ (-1, 1)`, `smoothEvenPow1D ℓ τ = 1`. -/
theorem smoothEvenPow1D_eq_one_of_mem_compl_Ioo {ℓ : ℕ} {τ : ℝ}
    (hτ : τ ∈ univ \ Ioo (-1 : ℝ) 1) : smoothEvenPow1D ℓ τ = 1 := by
  refine smoothEvenPow1D_eq_one_of_one_le_abs ?_
  by_contra hlt
  push Not at hlt
  exact hτ.2 (abs_lt.mp hlt)

@[simp, grind =]
theorem smoothEvenPow1D_one_right (ℓ : ℕ) : smoothEvenPow1D ℓ 1 = 1 :=
  smoothEvenPow1D_eq_one_of_one_le_abs (by norm_num)

@[simp, grind =]
theorem smoothEvenPow1D_succ_zero (k : ℕ) : smoothEvenPow1D (k + 1) 0 = 0 := by
  rw [smoothEvenPow1D_eq_pow_of_abs_le_half (by norm_num)]
  exact zero_pow (by omega)

/-- For `1 ≤ ℓ`, `smoothEvenPow1D ℓ τ = 0` if and only if `τ = 0`. -/
@[grind =]
theorem smoothEvenPow1D_eq_zero_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {τ : ℝ} :
    smoothEvenPow1D ℓ τ = 0 ↔ τ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hτ ↦ ?_⟩
  · by_contra hne
    rcases le_or_gt |τ| (1 / 2) with hle | hgt
    · rw [smoothEvenPow1D_eq_pow_of_abs_le_half hle] at h0
      exact pow_ne_zero (2 * ℓ) hne h0
    · have hs_pos : 0 < Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4)) := by
        apply Real.smoothTransition.pos_of_pos
        apply div_pos _ (by norm_num)
        nlinarith [sq_abs τ, abs_nonneg τ]
      have hterm : 0 ≤ τ ^ (2 * ℓ) * (1 - Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4))) :=
        mul_nonneg (by rw [pow_mul]; positivity)
          (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      rw [smoothEvenPow1D] at h0
      linarith
  · subst hτ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    exact smoothEvenPow1D_succ_zero k

/-- For `1 ≤ ℓ`, `0 < smoothEvenPow1D ℓ τ` if and only if `τ ≠ 0`. -/
theorem smoothEvenPow1D_pos_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {τ : ℝ} :
    0 < smoothEvenPow1D ℓ τ ↔ τ ≠ 0 := by
  rw [ne_eq, ← smoothEvenPow1D_eq_zero_iff hℓ]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (smoothEvenPow1D_nonneg ℓ τ) (Ne.symm h)⟩

/-- `smoothEvenPow1D ℓ τ` is antitone in the exponent parameter `ℓ`. -/
theorem smoothEvenPow1D_anti {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (τ : ℝ) :
    smoothEvenPow1D ℓ₂ τ ≤ smoothEvenPow1D ℓ₁ τ := by
  rcases le_or_gt 1 |τ| with hge | hlt
  · simp [smoothEvenPow1D_eq_one_of_one_le_abs hge]
  · rw [smoothEvenPow1D, smoothEvenPow1D]
    have hsq1 : τ ^ 2 ≤ 1 := by
      have h1 : |τ| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg τ) hlt.le 2
      simpa [sq_abs] using h1
    have hpow : τ ^ (2 * ℓ₂) ≤ τ ^ (2 * ℓ₁) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_of_le_one (sq_nonneg τ) hsq1 hℓ
    have hs1 : 0 ≤ 1 - Real.smoothTransition ((τ ^ 2 - 1 / 4) / (3 / 4)) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    gcongr

/-- For `1 ≤ ℓ`, `smoothEvenPow1D ℓ τ ≤ smoothEvenPow1D 1 τ` for all `τ : ℝ`. -/
theorem smoothEvenPow1D_le_one_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (τ : ℝ) :
    smoothEvenPow1D ℓ τ ≤ smoothEvenPow1D 1 τ :=
  smoothEvenPow1D_anti hℓ τ

/-- Global quadratic upper bound: for `1 ≤ ℓ` and all `τ : ℝ`, `smoothEvenPow1D ℓ τ ≤ 4 * τ ^ 2`. -/
theorem smoothEvenPow1D_le_four_mul_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (τ : ℝ) :
    smoothEvenPow1D ℓ τ ≤ 4 * τ ^ 2 := by
  refine (smoothEvenPow1D_le_one_left hℓ τ).trans ?_
  rcases le_or_gt |τ| (1 / 2) with hle | hgt
  · rw [smoothEvenPow1D_eq_pow_of_abs_le_half hle, Nat.mul_one]
    linarith [sq_nonneg τ]
  · have hsq : (1 : ℝ) < 4 * τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
    exact (smoothEvenPow1D_le_one 1 τ).trans hsq.le

/-- Radial smooth even-power cutoff $\alpha_{2\ell} : \mathbb{R}^m \to \mathbb{R}$ defined via
$\|x\|^2$ so that it is $C^\infty$ across the origin and satisfies
$\alpha_{2\ell}(x) = \beta_{2\ell}(\|x\|)$. -/
def smoothEvenPowRadial (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (‖x‖ ^ 2) ^ ℓ * (1 - Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4) / (3 / 4))) +
    Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4) / (3 / 4))

/-- Definitional formula for `smoothEvenPowRadial`. -/
theorem smoothEvenPowRadial_def (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ x =
      (‖x‖ ^ 2) ^ ℓ * (1 - Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4) / (3 / 4))) +
        Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4) / (3 / 4)) :=
  by rfl

/-- `smoothEvenPowRadial m ℓ x` coincides with `smoothEvenPow1D ℓ ‖x‖`. -/
theorem smoothEvenPowRadial_eq_smoothEvenPow1D (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ x = smoothEvenPow1D ℓ ‖x‖ := by
  rw [smoothEvenPowRadial, smoothEvenPow1D, ← pow_mul]

/-- For every `m, ℓ : ℕ`, `smoothEvenPowRadial m ℓ` is globally $C^\infty$ on
`EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_smoothEvenPowRadial (m ℓ : ℕ) :
    ContDiff ℝ ∞ (smoothEvenPowRadial m ℓ) := by
  have htr : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4) / (3 / 4))) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  exact (((contDiff_norm_sq ℝ).pow ℓ).mul (contDiff_const.sub htr)).add htr

@[simp, grind =]
theorem smoothEvenPowRadial_neg (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ (-x) = smoothEvenPowRadial m ℓ x := by
  simp [smoothEvenPowRadial_eq_smoothEvenPow1D]

/-- For every `m, ℓ : ℕ` and `x`, `smoothEvenPowRadial m ℓ x ∈ [0, 1]`. -/
theorem smoothEvenPowRadial_mem_Icc (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ x ∈ Icc 0 1 := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D]
  exact smoothEvenPow1D_mem_Icc ℓ ‖x‖

/-- Nonnegativity of `smoothEvenPowRadial m ℓ x`. -/
theorem smoothEvenPowRadial_nonneg (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ smoothEvenPowRadial m ℓ x :=
  (smoothEvenPowRadial_mem_Icc m ℓ x).1

/-- Upper bound `smoothEvenPowRadial m ℓ x ≤ 1`. -/
theorem smoothEvenPowRadial_le_one (m ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ x ≤ 1 :=
  (smoothEvenPowRadial_mem_Icc m ℓ x).2

@[simp, grind =]
theorem smoothEvenPowRadial_succ_zero (m k : ℕ) :
    smoothEvenPowRadial m (k + 1) 0 = 0 := by
  simp [smoothEvenPowRadial_eq_smoothEvenPow1D]

/-- For `1 ≤ ℓ`, `smoothEvenPowRadial m ℓ x = 0` if and only if `x = 0`. -/
@[grind =]
theorem smoothEvenPowRadial_eq_zero_iff {m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x : EuclideanSpace ℝ (Fin m)} :
    smoothEvenPowRadial m ℓ x = 0 ↔ x = 0 := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D, smoothEvenPow1D_eq_zero_iff hℓ, norm_eq_zero]

/-- For `1 ≤ ℓ`, `0 < smoothEvenPowRadial m ℓ x` if and only if `x ≠ 0`. -/
theorem smoothEvenPowRadial_pos_iff {m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x : EuclideanSpace ℝ (Fin m)} :
    0 < smoothEvenPowRadial m ℓ x ↔ x ≠ 0 := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D, smoothEvenPow1D_pos_iff hℓ, ne_eq, norm_eq_zero]

/-- Outside the open unit ball (`1 ≤ ‖x‖`), `smoothEvenPowRadial m ℓ x = 1`. -/
theorem smoothEvenPowRadial_eq_one_of_one_le_norm {m ℓ : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : 1 ≤ ‖x‖) : smoothEvenPowRadial m ℓ x = 1 := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D]
  exact smoothEvenPow1D_eq_one_of_one_le_abs (hx.trans (le_abs_self ‖x‖))

/-- On the annulus `ball 0 2 \ ball 0 1`, `smoothEvenPowRadial m ℓ x = 1`. -/
theorem smoothEvenPowRadial_eq_one_of_mem_ball_diff {m ℓ : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 2 \ ball 0 1) :
    smoothEvenPowRadial m ℓ x = 1 :=
  smoothEvenPowRadial_eq_one_of_one_le_norm (by simpa [mem_ball, dist_zero_right] using hx.2)

/-- The topological support of `1 - smoothEvenPowRadial m ℓ` is contained in `closedBall 0 1`. -/
theorem tsupport_one_sub_smoothEvenPowRadial_subset (m ℓ : ℕ) :
    tsupport (fun x : EuclideanSpace ℝ (Fin m) ↦ 1 - smoothEvenPowRadial m ℓ x) ⊆
      closedBall 0 1 :=
  tsupport_one_sub_subset_closedBall fun _ ↦ smoothEvenPowRadial_eq_one_of_one_le_norm

/-- The complementary cutoff `1 - smoothEvenPowRadial m ℓ` has compact support on
`EuclideanSpace ℝ (Fin m)`. -/
theorem hasCompactSupport_one_sub_smoothEvenPowRadial (m ℓ : ℕ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin m) ↦ 1 - smoothEvenPowRadial m ℓ x) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_one_sub_smoothEvenPowRadial_subset m ℓ)

/-- For `‖x‖ ≤ 1 / 2`, `smoothEvenPowRadial m ℓ x = ‖x‖ ^ (2 * ℓ)`. -/
theorem smoothEvenPowRadial_eq_pow_of_norm_le_half {m ℓ : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1 / 2) : smoothEvenPowRadial m ℓ x = ‖x‖ ^ (2 * ℓ) := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D]
  exact smoothEvenPow1D_eq_pow_of_abs_le_half (by rwa [abs_of_nonneg (norm_nonneg x)])

/-- `smoothEvenPowRadial m ℓ x` is antitone in `ℓ`. -/
theorem smoothEvenPowRadial_anti {m ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ₂ x ≤ smoothEvenPowRadial m ℓ₁ x := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D, smoothEvenPowRadial_eq_smoothEvenPow1D]
  exact smoothEvenPow1D_anti hℓ ‖x‖

/-- Global quadratic upper bound: for `1 ≤ ℓ` and all `x`,
`smoothEvenPowRadial m ℓ x ≤ 4 * ‖x‖ ^ 2`. -/
theorem smoothEvenPowRadial_le_four_mul_norm_sq {m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (x : EuclideanSpace ℝ (Fin m)) :
    smoothEvenPowRadial m ℓ x ≤ 4 * ‖x‖ ^ 2 := by
  rw [smoothEvenPowRadial_eq_smoothEvenPow1D]
  exact smoothEvenPow1D_le_four_mul_sq hℓ ‖x‖

/-- If a finite linear combination `∑ k ∈ s, c k * smoothEvenPowRadial m (k + 1) x` vanishes at
arbitrarily small nonzero vectors `x`, then every coefficient `c k` (`k ∈ s`) is zero. -/
theorem eq_zero_of_sum_smoothEvenPowRadial_eq_zero_of_forall_pos {m : ℕ} {s : Finset ℕ}
    {c : ℕ → ℝ}
    (h : ∀ δ > 0, ∃ x : EuclideanSpace ℝ (Fin m),
      0 < ‖x‖ ∧ ‖x‖ < δ ∧ ∑ k ∈ s, c k * smoothEvenPowRadial m (k + 1) x = 0) :
    ∀ k ∈ s, c k = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  let s' := s.filter fun k ↦ c k ≠ 0
  have hs'_ne : s'.Nonempty := by
    obtain ⟨k, hks, hck⟩ := hnot
    exact ⟨k, Finset.mem_filter.mpr ⟨hks, hck⟩⟩
  let k₀ := s'.min' hs'_ne
  have hk₀_mem : k₀ ∈ s' := Finset.min'_mem s' hs'_ne
  have hk₀_s : k₀ ∈ s := (Finset.mem_filter.mp hk₀_mem).1
  have hck₀_ne : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hck₀_pos : 0 < |c k₀| := abs_pos.mpr hck₀_ne
  let M : ℝ := 1 + ∑ k ∈ s, |c k|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  let δ : ℝ := min (1 / 2) (|c k₀| / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨x, hx_pos, hx_lt, hsum⟩ := h δ hδ_pos
  have hx_half : ‖x‖ ≤ 1 / 2 := hx_lt.le.trans (min_le_left _ _)
  let u : ℝ := ‖x‖ ^ 2
  have hu_pos : 0 < u := pow_pos hx_pos 2
  have hu_le_norm : u ≤ ‖x‖ := by
    have hx1 : ‖x‖ ≤ 1 := hx_half.trans (by norm_num)
    nlinarith
  have hu_le_one : u ≤ 1 := hu_le_norm.trans (hx_half.trans (by norm_num))
  have hu_lt : u < |c k₀| / (2 * M) := hu_le_norm.trans_lt (hx_lt.trans_le (min_le_right _ _))
  have hsum_pow : ∑ k ∈ s, c k * u ^ (k + 1) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smoothEvenPowRadial_eq_pow_of_norm_le_half hx_half, pow_mul]
  have hsplit : c k₀ * u ^ (k₀ + 1) = -∑ k ∈ s.erase k₀, c k * u ^ (k + 1) := by
    have h1 := Finset.add_sum_erase s (fun k ↦ c k * u ^ (k + 1)) hk₀_s
    linarith
  have hterm_bound : ∀ k ∈ s.erase k₀, |c k * u ^ (k + 1)| ≤ |c k| * u ^ (k₀ + 2) := by
    intro k hk
    obtain ⟨hk_ne, hk_s⟩ := Finset.mem_erase.mp hk
    by_cases hck : c k = 0
    · simp [hck]
    · have hk₀_le : k₀ ≤ k := Finset.min'_le s' k (Finset.mem_filter.mpr ⟨hk_s, hck⟩)
      have hk_ge : k₀ + 2 ≤ k + 1 := by omega
      rw [abs_mul, abs_of_pos (pow_pos hu_pos _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu_pos.le hu_le_one hk_ge)
        (abs_nonneg _)
  have habs : |c k₀| * u ^ (k₀ + 1) ≤ (∑ k ∈ s, |c k|) * u ^ (k₀ + 2) := by
    calc
      |c k₀| * u ^ (k₀ + 1)
        = |c k₀ * u ^ (k₀ + 1)| := by rw [abs_mul, abs_of_pos (pow_pos hu_pos _)]
      _ = |-∑ k ∈ s.erase k₀, c k * u ^ (k + 1)| := by rw [hsplit]
      _ ≤ ∑ k ∈ s.erase k₀, |c k * u ^ (k + 1)| := by
          rw [abs_neg]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ s.erase k₀, |c k| * u ^ (k₀ + 2) := Finset.sum_le_sum hterm_bound
      _ ≤ ∑ k ∈ s, |c k| * u ^ (k₀ + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k₀ s)
            fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hu_pos.le _)
      _ = (∑ k ∈ s, |c k|) * u ^ (k₀ + 2) := (Finset.sum_mul _ _ _).symm
  have hcancel : |c k₀| ≤ (∑ k ∈ s, |c k|) * u := by
    have hpow_pos : 0 < u ^ (k₀ + 1) := pow_pos hu_pos (k₀ + 1)
    refine le_of_mul_le_mul_right ?_ hpow_pos
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using habs
  have hlt_self : |c k₀| < |c k₀| := by
    calc
      |c k₀| ≤ (∑ k ∈ s, |c k|) * u := hcancel
      _ ≤ M * u := mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
      _ < M * (|c k₀| / (2 * M)) := mul_lt_mul_of_pos_left hu_lt hM_pos
      _ = |c k₀| / 2 := by field_simp [hM_pos.ne']
      _ < |c k₀| := half_lt_self hck₀_pos
  exact hlt_self.false

/-- For `m ≥ 1` (`[NeZero m]`), if a finite linear combination
`∑ k ∈ s, c k * smoothEvenPowRadial m (k + 1) x` vanishes for all `x` in the punctured ball
`0 < ‖x‖ < 1 / 2`, then every coefficient `c k` (`k ∈ s`) is zero. -/
theorem eq_zero_of_sum_smoothEvenPowRadial_eq_zero {m : ℕ} [NeZero m] {s : Finset ℕ}
    {c : ℕ → ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin m), 0 < ‖x‖ → ‖x‖ < 1 / 2 →
      ∑ k ∈ s, c k * smoothEvenPowRadial m (k + 1) x = 0) :
    ∀ k ∈ s, c k = 0 := by
  refine eq_zero_of_sum_smoothEvenPowRadial_eq_zero_of_forall_pos (m := m) fun δ hδ ↦ ?_
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_half : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let x : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (0 : Fin m) r
  have hx_norm : ‖x‖ = r := by
    simp [x, Real.norm_eq_abs, abs_of_pos hr_pos]
  exact ⟨x, hx_norm ▸ hr_pos, hx_norm ▸ hr_lt_δ,
    h x (hx_norm ▸ hr_pos) (hx_norm ▸ hr_lt_half)⟩

/-- For `m ≥ 1` (`[NeZero m]`), the radial cutoff family
`k ↦ smoothEvenPowRadial m (k + 1)` is linearly independent over `ℝ`. -/
theorem linearIndependent_smoothEvenPowRadial (m : ℕ) [NeZero m] :
    LinearIndependent ℝ (fun k : ℕ ↦ smoothEvenPowRadial m (k + 1)) := by
  rw [linearIndependent_iff']
  intro s c hsum
  refine eq_zero_of_sum_smoothEvenPowRadial_eq_zero (m := m) fun x _ _ ↦ ?_
  have hx := congr_fun hsum x
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx

end SmoothEvenPowerCutoffs

/-! ### Connectedness and Infinite Covering Dimension of Convex Hulls -/

section InfiniteDimConvexHull

/-- In any real topological vector space, the convex hull of a nonempty set is connected. -/
theorem isConnected_convexHull_of_nonempty {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {S : Set V}
    (hS : S.Nonempty) : IsConnected (convexHull ℝ S) :=
  (convex_convexHull ℝ S).isConnected hS.convexHull

/-- If a subset `S` of a real vector space `V` contains a linearly independent sequence
`v : ℕ → V`, then `Submodule.span ℝ (convexHull ℝ S)` is not finite-dimensional. -/
theorem not_finiteDimensional_span_convexHull_of_linearIndependent {V : Type*}
    [AddCommGroup V] [Module ℝ V] {S : Set V}
    (h : ∃ v : ℕ → V, LinearIndependent ℝ v ∧ ∀ k, v k ∈ S) :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ (convexHull ℝ S)) := by
  obtain ⟨v, hv_li, hv_mem⟩ := h
  let W := Submodule.span ℝ (convexHull ℝ S)
  let vW : ℕ → W := fun k ↦ ⟨v k, Submodule.subset_span (subset_convexHull ℝ S (hv_mem k))⟩
  have hvW_li : LinearIndependent ℝ vW := LinearIndependent.of_comp W.subtype hv_li
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite vW hvW_li

/-- In any Hausdorff real topological vector space `V`, if `S ⊆ V` contains a linearly
independent sequence `v : ℕ → V`, then `coveringDim ↥(convexHull ℝ S) = ⊤`. -/
theorem coveringDim_convexHull_eq_top_of_linearIndependent {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [T2Space V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {S : Set V} (h : ∃ v : ℕ → V, LinearIndependent ℝ v ∧ ∀ k, v k ∈ S) :
    coveringDim ↥(convexHull ℝ S) = ⊤ := by
  obtain ⟨v, hv_li, hv_mem⟩ := h
  have hle_all : ∀ k : ℕ, (k : WithBot ℕ∞) ≤ coveringDim ↥(convexHull ℝ S) := by
    intro k
    let w : Icc (0 : Fin k → ℝ) 1 → Fin (k + 1) → ℝ := fun t ↦
      Fin.cases (1 - ∑ i : Fin k, t.1 i / ((k : ℝ) + 1)) (fun i ↦ t.1 i / ((k : ℝ) + 1))
    have hw_nonneg : ∀ (t : Icc (0 : Fin k → ℝ) 1) (j : Fin (k + 1)), 0 ≤ w t j := by
      intro t j
      cases j using Fin.cases with
      | zero =>
        simp only [w, Fin.cases_zero, sub_nonneg]
        rw [← Finset.sum_div]
        have hsum_le : ∑ i : Fin k, t.1 i ≤ (k : ℝ) + 1 := by
          calc
            ∑ i : Fin k, t.1 i ≤ ∑ _ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ t.2.2 i
            _ = (k : ℝ) := by simp
            _ ≤ (k : ℝ) + 1 := by linarith
        exact (div_le_one (by positivity)).mpr hsum_le
      | succ i =>
        simp only [w, Fin.cases_succ]
        exact div_nonneg (t.2.1 i) (by positivity)
    have hw_sum : ∀ t : Icc (0 : Fin k → ℝ) 1, ∑ j : Fin (k + 1), w t j = 1 := fun t ↦ by
      rw [Fin.sum_univ_succ]
      simp [w]
    have hmem : ∀ t : Icc (0 : Fin k → ℝ) 1,
        ∑ j : Fin (k + 1), w t j • v j.1 ∈ convexHull ℝ S := fun t ↦
      (convex_convexHull ℝ S).sum_mem (fun j _ ↦ hw_nonneg t j) (hw_sum t)
        fun j _ ↦ subset_convexHull ℝ S (hv_mem j.1)
    let Φ : Icc (0 : Fin k → ℝ) 1 → ↥(convexHull ℝ S) :=
      fun t ↦ ⟨∑ j : Fin (k + 1), w t j • v j.1, hmem t⟩
    have hw_cont : ∀ j : Fin (k + 1), Continuous fun t : Icc (0 : Fin k → ℝ) 1 ↦ w t j := by
      intro j
      cases j using Fin.cases with
      | zero =>
        simp only [w, Fin.cases_zero]
        exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp continuous_subtype_val).div_const _)
      | succ i =>
        simp only [w, Fin.cases_succ]
        exact ((continuous_apply i).comp continuous_subtype_val).div_const _
    have hΦ_cont : Continuous Φ :=
      (continuous_finsetSum _ fun j _ ↦ (hw_cont j).smul continuous_const).subtype_mk _
    have hΦ_inj : Function.Injective Φ := by
      intro t₁ t₂ heq
      have hval : ∑ j : Fin (k + 1), w t₁ j • v j.1 = ∑ j : Fin (k + 1), w t₂ j • v j.1 :=
        congr_arg Subtype.val heq
      have hsub : ∑ j : Fin (k + 1), (w t₁ j - w t₂ j) • v j.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hval, sub_self]
      have hli_fin : LinearIndependent ℝ (fun j : Fin (k + 1) ↦ v j.1) :=
        hv_li.comp Fin.val Fin.val_injective
      have hcoeff := Fintype.linearIndependent_iff.mp hli_fin (fun j ↦ w t₁ j - w t₂ j) hsub
      refine Subtype.ext (funext fun i ↦ ?_)
      have hi := sub_eq_zero.mp (hcoeff i.succ)
      simp only [w, Fin.cases_succ] at hi
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      exact (div_left_inj₀ hk_ne).mp hi
    have heq_pi : Icc (0 : Fin k → ℝ) 1 = univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1 := by
      ext x; simp [Icc, Pi.le_def, forall_and]
    have : CompactSpace (Icc (0 : Fin k → ℝ) 1) :=
      isCompact_iff_compactSpace.mp (heq_pi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hdim := (hΦ_cont.isClosedEmbedding hΦ_inj).coveringDim_le
    rwa [coveringDim_unitCube_pi k] at hdim
  rw [coveringDim_eq_top_iff]
  rintro ⟨n, hn⟩
  have hle_n : coveringDim ↥(convexHull ℝ S) ≤ n := coveringDim_le_iff.mpr hn
  have hcontra : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := (hle_all (n + 1)).trans hle_n
  norm_cast at hcontra
  omega

/-- Combined connectedness and infinite-dimensionality theorem for convex hulls: in any Hausdorff
real topological vector space `V`, if `S ⊆ V` contains a linearly independent sequence `v : ℕ → V`,
then `convexHull ℝ S` is connected, has covering dimension `⊤`, and spans an infinite-dimensional
real subspace. -/
theorem isConnected_and_coveringDim_eq_top_convexHull_of_linearIndependent {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] {S : Set V}
    (h : ∃ v : ℕ → V, LinearIndependent ℝ v ∧ ∀ k, v k ∈ S) :
    IsConnected (convexHull ℝ S) ∧
      coveringDim ↥(convexHull ℝ S) = ⊤ ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (convexHull ℝ S)) := by
  have hne : S.Nonempty := let ⟨v, _, hv⟩ := h; ⟨v 0, hv 0⟩
  exact ⟨isConnected_convexHull_of_nonempty hne,
    coveringDim_convexHull_eq_top_of_linearIndependent h,
    not_finiteDimensional_span_convexHull_of_linearIndependent h⟩

/-- Concrete infinite-dimensional instantiation on `EuclideanSpace ℝ (Fin m) → ℝ` (`[NeZero m]`):
the convex hull of the smooth even-power radial cutoff family
`{smoothEvenPowRadial m (k + 1) | k : ℕ}` is connected, has covering dimension `⊤`, and spans an
infinite-dimensional subspace. -/
theorem isConnected_and_coveringDim_eq_top_convexHull_smoothEvenPowRadial (m : ℕ) [NeZero m] :
    let S : Set (EuclideanSpace ℝ (Fin m) → ℝ) :=
      range fun k : ℕ ↦ smoothEvenPowRadial m (k + 1)
    IsConnected (convexHull ℝ S) ∧
      coveringDim ↥(convexHull ℝ S) = ⊤ ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (convexHull ℝ S)) :=
  isConnected_and_coveringDim_eq_top_convexHull_of_linearIndependent
    ⟨fun k ↦ smoothEvenPowRadial m (k + 1), linearIndependent_smoothEvenPowRadial m,
      fun k ↦ mem_range_self k⟩

end InfiniteDimConvexHull

end Papers.arxiv_2408_00285

end
