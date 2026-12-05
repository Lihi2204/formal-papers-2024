module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.EntropicCompactConcentration

/-!
# Pointwise vs. Uniform Partial Gradient Consistency Counterexample (Remark 4.9)

Counterexample showing that pointwise gradient consistency (`IsGradientConsistentOn` and
`infDist (∇ p_μ(x)) (∂|x|) → 0` for each fixed `x`) does not imply uniform partial gradient
consistency `IsUniformPartialGradConsistentAt` on a nonempty compact convex set `Y`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2401_17852

private lemma realMoreauSmooth_abs_eq_of_bounds {μ x z₀ c : ℝ} (hμ : 0 < μ)
    (hub : |z₀| + (x - z₀) ^ 2 / (2 * μ) ≤ c)
    (hlb : ∀ u : ℝ, c ≤ |u| + (x - u) ^ 2 / (2 * μ)) : realMoreauSmooth abs μ x = c := by
  have hwk := ((convexOn_univ_norm : ConvexOn ℝ Set.univ norm).congr
    fun x _ ↦ Real.norm_eq_abs x).isWeaklyConvexOn (ρ := 0) le_rfl
  set p := TauCeti.proximalMap (fun u : ℝ ↦ ((abs u : ℝ) : EReal)) (Real.toNNReal μ) x
  have heq : realMoreauSmooth abs μ x = |p| + (x - p) ^ 2 / (2 * μ) := by
    simpa [Real.coe_toNNReal μ hμ.le, Real.norm_eq_abs, sq_abs, realMoreauSmooth_apply] using
      NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex hwk continuous_abs
        (Real.toNNReal_pos.2 hμ) (by norm_num) x
  have h0 := NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex
    hwk continuous_abs (Real.toNNReal_pos.2 hμ) (by norm_num) x z₀
  rw [Real.coe_toNNReal μ hμ.le, ← realMoreauSmooth_apply, Real.norm_eq_abs, sq_abs] at h0
  linarith [h0.trans hub, hlb p]

private lemma realMoreauSmooth_abs_eq_sq {μ x : ℝ} (hμ : 0 < μ) (hx : |x| ≤ μ) :
    realMoreauSmooth abs μ x = x ^ 2 / (2 * μ) :=
  realMoreauSmooth_abs_eq_of_bounds (z₀ := 0) hμ (by simp) fun u ↦ by
    have hxp : x * u ≤ μ * |u| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg u))
    linarith [div_nonneg (by nlinarith [sq_nonneg u] : 0 ≤ 2 * μ * |u| - 2 * x * u + u ^ 2)
      (by positivity : 0 ≤ 2 * μ), show (2 * μ * |u| - 2 * x * u + u ^ 2) / (2 * μ) =
      |u| + (x - u) ^ 2 / (2 * μ) - x ^ 2 / (2 * μ) by field_simp [hμ.ne']; ring]

private lemma gradient_eq_of_hasDerivAt {f : ℝ → ℝ} {c x : ℝ} (h : HasDerivAt f c x) :
    gradient f x = c := (hasGradientAt_iff_hasFDerivAt.2 <| h.hasFDerivAt.congr_fderiv
  (by ext; simp [InnerProductSpace.toDual_apply_apply, mul_comm])).gradient

private lemma gradient_realMoreauSmooth_abs_of_abs_lt {μ x : ℝ} (hμ : 0 < μ) (hx : |x| < μ) :
    gradient (realMoreauSmooth abs μ) x = x / μ :=
  gradient_eq_of_hasDerivAt <|
    (((((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 * μ)).congr_deriv
      (by dsimp; field_simp [hμ.ne']; ring)).congr_of_eventuallyEq <| eventually_of_mem
      (Ioo_mem_nhds (abs_lt.1 hx).1 (abs_lt.1 hx).2) fun t ⟨ht1, ht2⟩ ↦ by
        rw [← sq]; exact realMoreauSmooth_abs_eq_sq hμ (abs_le.2 ⟨ht1.le, ht2.le⟩))

private lemma clarkeGradSubdiff_abs_of_pos {x : ℝ} (hx : 0 < x) :
    VariationalAnalysis.clarkeGradSubdiff abs x = {1} := (((hasStrictFDerivAt_id x).congr_fderiv
  (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])).congr_of_eventuallyEq <|
    eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦
      (abs_of_pos ht).symm).clarkeGradSubdiff_eq_singleton

/-- **Pointwise-vs-uniform Remark 4.9 counterexample**: `realMoreauSmooth abs μ` gives global
`IsGradientConsistentOn` and `infDist (∇p_μ(x)) (∂|x|) → 0`, yet fails uniform consistency. -/
theorem not_isUniformPartialGradConsistentAt_abs_moreau :
    let Y : Set ℝ := Set.Icc 0 1
    let p : ℝ → ℝ := fun x ↦ |x|
    let pμ : ℝ → ℝ → ℝ := fun μ x ↦ realMoreauSmooth abs μ x
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ p z.fst
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun μ z ↦ pμ μ z.fst
    IsCompact Y ∧ Y.Nonempty ∧ Convex ℝ Y ∧ IsGradientConsistentOn Set.univ p pμ ∧
      (∀ x : ℝ, Tendsto (fun μ ↦ Metric.infDist (gradient (pμ μ) x)
        (VariationalAnalysis.clarkeGradSubdiff p x)) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ IsUniformPartialGradConsistentAt Y g gμ 0 := by
  dsimp only
  refine ⟨isCompact_Icc, ⟨0, left_mem_Icc.2 zero_le_one⟩, convex_Icc 0 1,
    isGradientConsistentOn_realMoreauSmooth ((convexOn_univ_norm : ConvexOn ℝ Set.univ norm).congr
      fun x _ ↦ Real.norm_eq_abs x), fun x ↦ tendsto_const_nhds.congr' ?_, fun hunif ↦ ?_⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hx)] with μ ⟨hμ_pos, _⟩
      have hg : gradient (realMoreauSmooth abs μ) x = -1 := gradient_eq_of_hasDerivAt <|
        (by simpa using (hasDerivAt_id x).neg.sub_const (μ / 2) :
          HasDerivAt (fun t : ℝ ↦ -t - μ / 2) (-1) x).congr_of_eventuallyEq
          (eventually_of_mem (Iio_mem_nhds (by linarith : x < -μ)) fun t ht ↦
            realMoreauSmooth_abs_eq_of_bounds (z₀ := t + μ) hμ_pos
              (by rw [abs_of_neg (by linarith [mem_Iio.1 ht])]; field_simp [hμ_pos.ne']
                  ring_nf; rfl) fun u ↦ by
                linarith [neg_le_abs u, (by positivity : 0 ≤ (u - (t + μ)) ^ 2 / (2 * μ)),
                  show (u - (t + μ)) ^ 2 / (2 * μ) =
                    -u + (t - u) ^ 2 / (2 * μ) - (-t - μ / 2) by field_simp [hμ_pos.ne']; ring])
      have hcl : VariationalAnalysis.clarkeGradSubdiff abs x = {-1} :=
        ((((hasStrictFDerivAt_id x).neg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp [innerSL_apply_apply])).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hx)
            fun _ ht ↦ (abs_of_neg ht).symm)).clarkeGradSubdiff_eq_singleton
      rw [hg, hcl, Metric.infDist_singleton, dist_self]
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with μ (hμ_pos : 0 < μ)
      rw [gradient_realMoreauSmooth_abs_of_abs_lt hμ_pos (by simpa), zero_div,
        Metric.infDist_zero_of_mem (VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin
          ((isMinOn_univ_iff.2 fun t : ℝ ↦ show |(0 : ℝ)| ≤ |t| by simp).isLocalMin univ_mem))]
    · filter_upwards [Ioo_mem_nhdsGT hx] with μ ⟨hμ_pos, hμ_lt⟩
      have hg : gradient (realMoreauSmooth abs μ) x = 1 := gradient_eq_of_hasDerivAt <|
        (by simpa using (hasDerivAt_id x).sub_const (μ / 2) :
          HasDerivAt (fun t : ℝ ↦ t - μ / 2) 1 x).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds hμ_lt) fun t ht ↦
            realMoreauSmooth_abs_eq_of_bounds (z₀ := t - μ) hμ_pos
              (by rw [abs_of_pos (sub_pos.2 ht)]; field_simp [hμ_pos.ne']; ring_nf; rfl) fun u ↦ by
                linarith [le_abs_self u, (by positivity : 0 ≤ (u - (t - μ)) ^ 2 / (2 * μ)),
                  show (u - (t - μ)) ^ 2 / (2 * μ) =
                    u + (t - u) ^ 2 / (2 * μ) - (t - μ / 2) by field_simp [hμ_pos.ne']; ring])
      rw [hg, clarkeGradSubdiff_abs_of_pos hx, Metric.infDist_singleton, dist_self]
  · obtain ⟨r, hr_pos, δ, hδ_pos, hbd⟩ := hunif (1 / 4) (by norm_num)
    let μ : ℝ := min (δ / 2) r; have hμ_pos : 0 < μ := lt_min (half_pos hδ_pos) hr_pos
    obtain ⟨ξ, hξ_mem, hdist⟩ := hbd (μ / 2) (mem_ball_zero_iff.2 <| by
      rw [Real.norm_of_nonneg (half_pos hμ_pos).le]; exact (half_lt_self hμ_pos).trans_le
        (min_le_right _ _)) μ ⟨hμ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩ 0
      (left_mem_Icc.2 zero_le_one)
    have hξ_eq : ξ = 1 := by
      simpa [mem_partialClarkeGradX_iff, clarkeGradSubdiff_abs_of_pos (half_pos hμ_pos)]
        using hξ_mem
    have hgrad_half : gradient (realMoreauSmooth abs μ) (μ / 2) = 1 / 2 := by
      rw [gradient_realMoreauSmooth_abs_of_abs_lt hμ_pos (by
        rw [abs_of_pos (half_pos hμ_pos)]; exact half_lt_self hμ_pos),
        div_div, mul_comm 2 μ, ← div_div, div_self hμ_pos.ne']
    rw [hξ_eq, show gradient (fun x' ↦ realMoreauSmooth abs μ (WithLp.toLp 2 (x', (0 : ℝ))).fst)
      (μ / 2) = 1 / 2 from hgrad_half, Real.dist_eq] at hdist; norm_num at hdist

end Papers.arxiv_2401_17852
