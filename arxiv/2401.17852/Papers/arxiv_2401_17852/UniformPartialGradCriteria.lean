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

import Papers.arxiv_2401_17852.ClarkeChainRule

/-!
# Uniform Partial Gradient Consistency Criteria (Remark 4.9)

Nonsmooth scalar and vector-valued Remark 4.9 (`smoothing_bilevel.tex:1621-1628`) criteria for
uniform partial gradient consistency of separable compositions `a(x, y) + b(p(x), q(y))` with
locally Lipschitz inner maps `p` and compact constraint sets `Y`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-- **Nonsmooth scalar Remark 4.9 (`smoothing_bilevel.tex:1621-1628`)**: uniform partial gradient
consistency of `a(x, y) + b(p(x), q(y))` for locally Lipschitz `p : E → ℝ` and compact `Y`. -/
theorem add_comp_isUniformPartialGradConsistentAt_of_locallyLipschitz {E F V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {O_X : Set E} (hO_X : IsOpen O_X) {Y : Set F} (hY_comp : IsCompact Y)
    {a : WithLp 2 (E × F) → ℝ} {b : WithLp 2 (ℝ × V) → ℝ} {p : E → ℝ} {pμ : ℝ → E → ℝ}
    {q : F → V} {qμ : ℝ → F → V} {gradAx : E → F → E} {gradB1 : ℝ → V → ℝ}
    {gradB2 : ℝ → V → V} {dpμ : ℝ → E → E}
    (ha_grad : ∀ x ∈ O_X, ∀ y ∈ Y,
      HasGradientAt (fun x' ↦ a (WithLp.toLp 2 (x', y))) (gradAx x y) x)
    (ha_cont : ∀ y ∈ Y, ContinuousOn (fun x' ↦ gradAx x' y) O_X)
    (hb_grad : ∀ u : ℝ, ∀ v : V,
      HasGradientAt b (WithLp.toLp 2 (gradB1 u v, gradB2 u v)) (WithLp.toLp 2 (u, v)))
    (hb1_cont : Continuous (fun w : ℝ × V ↦ gradB1 w.1 w.2))
    (hp_lip : ∀ x ∈ O_X, VariationalAnalysis.IsLocallyLipschitzAt p x)
    (hpμ_grad : ∀ μ > 0, ∀ x ∈ O_X, HasGradientAt (pμ μ) (dpμ μ x) x)
    (hq_cont : ContinuousOn q Y) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hp_lim : ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ x ∈ ball x₀ r, ∀ μ ∈ Ioo 0 δ,
      dist (pμ μ x) (p x) < ε ∧
        ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff p x, dist (dpμ μ x) ζ < ε)
    (hq_lim : ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y, dist (qμ μ y) (q y) < ε) :
    IsUniformPartialGradConsistentAt Y
      (fun z ↦ a z + b (WithLp.toLp 2 (p z.fst, q z.snd)))
      (fun μ z ↦ a z + b (WithLp.toLp 2 (pμ μ z.fst, qμ μ z.snd))) x₀ := by
  intro ε hε; rcases Y.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ hy ↦ False.elim hy⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hO_X x₀ hx₀
  let K : Set E := closedBall x₀ (r₀ / 2)
  have hKO : K ⊆ O_X := (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨C_p, hCp_nn, hCp⟩ := uniform_clarkeGradSubdiff_bound (isCompact_closedBall _ _) hKO hp_lip
  have hp_cont : ContinuousOn p K := fun x hx ↦
    (VariationalAnalysis.IsLocallyLipschitzAt.continuousAt (hp_lip x (hKO hx))).continuousWithinAt
  obtain ⟨C_b, hCb_nn, r_b, hrb_pos, hBox⟩ := gradB1_compact_box_bounds (isCompact_closedBall _ _)
    hY_comp hp_cont hq_cont hb1_cont (by positivity : 0 < ε / (2 * (2 * C_p + 1)))
  obtain ⟨r_p, hr_p_pos, δ_p, hδ_p_pos, hδ_p⟩ := hp_lim
    (min 1 (min r_b (ε / (2 * 2 * (C_b + 1))))) (by positivity)
  obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ := hq_lim (min 1 r_b) (lt_min zero_lt_one hrb_pos)
  refine ⟨min (r₀ / 2) r_p, lt_min (half_pos hr₀_pos) hr_p_pos,
    min δ_q δ_p, lt_min hδ_q_pos hδ_p_pos, fun x hx μ hμ y hy ↦ ?_⟩
  have hxK : x ∈ K := mem_closedBall.2 (hx.trans_le (min_le_left _ _)).le
  have hxO : x ∈ O_X := hKO hxK
  obtain ⟨hp_dist, ζ, hζ_mem, hdp_dist⟩ := hδ_p x
    (ball_subset_ball (min_le_right _ _) hx) μ ⟨hμ.1, hμ.2.trans_le (min_le_right _ _)⟩
  have hq_dist := hδ_q μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩ y hy
  obtain ⟨hb1_bd, hb1_close⟩ := hBox x hxK y hy (pμ μ x) (qμ μ y)
    (hp_dist.trans_le (min_le_left _ _)) (hq_dist.trans_le (min_le_left _ _))
  have hb1_lt := hb1_close (hp_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hq_dist.trans_le (min_le_right _ _))
  have h_strict_b : HasStrictDerivAt (fun u : ℝ ↦ b (WithLp.toLp 2 (u, q y)))
      (gradB1 (p x) (q y)) (p x) := hasStrictDerivAt_iff_hasStrictFDerivAt.2 <|
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall fun u ↦
      (hasDerivAt_b_fst hb_grad u (q y)).hasFDerivAt) (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
        (1 : ℝ →L[ℝ] ℝ)).continuous.comp (hb1_cont.comp
          (continuous_id.prodMk continuous_const))).continuousAt)
  refine ⟨gradAx x y + gradB1 (p x) (q y) • ζ, ?_, ?_⟩
  · rw [mem_partialClarkeGradX_iff]
    have hfn : (fun x' ↦ a (WithLp.toLp 2 (x', y)) + b (WithLp.toLp 2 (p x', q y))) =
        ((fun u : ℝ ↦ b (WithLp.toLp 2 (u, q y))) ∘ p) + fun x' ↦ a (WithLp.toLp 2 (x', y)) :=
      funext fun _ ↦ add_comm _ _
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
        (hasStrictFDerivAt_slice_fst hO_X ha_grad ha_cont hxO hy),
      clarkeGradSubdiff_comp_of_hasStrictDerivAt (hp_lip x hxO) h_strict_b, Set.mem_add]
    exact ⟨gradB1 (p x) (q y) • ζ, Set.smul_mem_smul_set hζ_mem, gradAx x y, rfl, add_comm _ _⟩
  · have hgrad_ap : HasGradientAt (fun x' ↦ a (WithLp.toLp 2 (x', y)) +
        b (WithLp.toLp 2 (pμ μ x', qμ μ y))) (gradAx x y + gradB1 (pμ μ x) (qμ μ y) • dpμ μ x) x :=
      hasGradientAt_iff_hasFDerivAt.2 <| ((ha_grad x hxO y hy).hasFDerivAt.add
        ((hasDerivAt_b_fst hb_grad (pμ μ x) (qμ μ y)).comp_hasFDerivAt x
          (hpμ_grad μ hμ.1 x hxO).hasFDerivAt)).congr_fderiv <| by
        ext; simp [InnerProductSpace.toDual_apply_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hgrad_ap.gradient, dist_eq_norm, add_sub_add_left_eq_sub]
    simpa only [Finset.univ_unique, Finset.sum_singleton] using
      norm_sum_grad_error_lt (ι := Unit) (C_p := C_p)
        (gμ := fun _ ↦ gradB1 (pμ μ x) (qμ μ y)) (g := fun _ ↦ gradB1 (p x) (q y))
        (dμ := fun _ ↦ dpμ μ x) (ζ := fun _ ↦ ζ) hε hCb_nn (fun _ ↦ hCp_nn) (by simp)
        (fun _ ↦ by simpa [Real.norm_eq_abs] using hb1_bd) (fun _ ↦ by
          simpa only [Fintype.card_unique, Nat.cast_one, one_add_one_eq_two] using
            hdp_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (fun _ ↦ by simpa [one_add_one_eq_two, Real.dist_eq] using hb1_lt.le)
        fun _ ↦ hCp x hxK ζ hζ_mem

/-- **Vector-valued Remark 4.9 (`smoothing_bilevel.tex:1621-1628`)**: uniform partial gradient
consistency of `a(x, y) + b(p(x), q(y))` for `p : E → EuclideanSpace ℝ ι` (`hchain_rule`). -/
theorem add_comp_isUniformPartialGradConsistentAt_of_pi_locallyLipschitz {E F V ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
    {O_X : Set E} (hO_X : IsOpen O_X) {Y : Set F} (hY_comp : IsCompact Y)
    {a : WithLp 2 (E × F) → ℝ} {b : WithLp 2 (EuclideanSpace ℝ ι × V) → ℝ}
    {p : E → EuclideanSpace ℝ ι} {pμ : ℝ → E → EuclideanSpace ℝ ι} {q : F → V} {qμ : ℝ → F → V}
    {gradAx : E → F → E} {gradB1 : EuclideanSpace ℝ ι → V → EuclideanSpace ℝ ι}
    {gradB2 : EuclideanSpace ℝ ι → V → V} {dpμ : ℝ → E → ι → E}
    (ha_grad : ∀ x ∈ O_X, ∀ y ∈ Y,
      HasGradientAt (fun x' ↦ a (WithLp.toLp 2 (x', y))) (gradAx x y) x)
    (ha_cont : ∀ y ∈ Y, ContinuousOn (fun x' ↦ gradAx x' y) O_X)
    (hb_grad : ∀ u : EuclideanSpace ℝ ι, ∀ v : V,
      HasGradientAt b (WithLp.toLp 2 (gradB1 u v, gradB2 u v)) (WithLp.toLp 2 (u, v)))
    (hb1_cont : Continuous (fun w : EuclideanSpace ℝ ι × V ↦ gradB1 w.1 w.2))
    (hp_lip : ∀ x ∈ O_X, ∀ i : ι, VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ p x' i) x)
    (hpμ_grad : ∀ μ > 0, ∀ x ∈ O_X, ∀ i : ι, HasGradientAt (fun x' ↦ pμ μ x' i) (dpμ μ x i) x)
    (hq_cont : ContinuousOn q Y) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hchain_rule : ∀ x ∈ O_X, ∀ y ∈ Y, ∀ ζ : ι → E,
      (∀ i, ζ i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ p x' i) x) →
      (∑ i : ι, gradB1 (p x) (q y) i • ζ i) ∈
        partialClarkeGradX (fun z ↦ b (WithLp.toLp 2 (p z.fst, q z.snd))) x y)
    (hp_lim : ∀ i : ι, ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ x ∈ ball x₀ r, ∀ μ ∈ Ioo 0 δ,
      dist (pμ μ x i) (p x i) < ε ∧
        ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ p x' i) x,
          dist (dpμ μ x i) ζ < ε)
    (hq_lim : ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y, dist (qμ μ y) (q y) < ε) :
    IsUniformPartialGradConsistentAt Y
      (fun z ↦ a z + b (WithLp.toLp 2 (p z.fst, q z.snd)))
      (fun μ z ↦ a z + b (WithLp.toLp 2 (pμ μ z.fst, qμ μ z.snd))) x₀ := by
  classical
  intro ε hε; rcases Y.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ hy ↦ False.elim hy⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hO_X x₀ hx₀
  let K : Set E := closedBall x₀ (r₀ / 2)
  have hKO : K ⊆ O_X := (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  choose C_i hCi_nn hCi using fun i : ι ↦
    uniform_clarkeGradSubdiff_bound (isCompact_closedBall _ _) hKO (fun x hx ↦ hp_lip x hx i)
  set C_p : ℝ := ∑ i : ι, C_i i; have hCp_nn : 0 ≤ C_p := Finset.sum_nonneg fun i _ ↦ hCi_nn i
  have hp_cont : ContinuousOn p K :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp_continuousOn <|
      continuousOn_pi.2 fun i x hx ↦ (VariationalAnalysis.IsLocallyLipschitzAt.continuousAt
        (hp_lip x (hKO hx) i)).continuousWithinAt
  let N_ι : ℝ := (Fintype.card ι : ℝ) + 1
  obtain ⟨C_b, hCb_nn, r_b, hrb_pos, hBox⟩ := gradB1_compact_box_bounds (isCompact_closedBall _ _)
    hY_comp hp_cont hq_cont hb1_cont (by positivity : 0 < ε / (2 * (N_ι * C_p + 1)))
  choose r_i hr_i δ_i hδ_i h_i using fun i : ι ↦
    hp_lim i (min (1 / N_ι) (min (r_b / N_ι) (ε / (2 * N_ι * (C_b + 1))))) (by positivity)
  obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ := hq_lim (min 1 r_b) (lt_min zero_lt_one hrb_pos)
  obtain ⟨r_p, hrp_pos, hrp_le⟩ := finset_univ_inf_pos r_i hr_i
  obtain ⟨δ_p, hδp_pos, hδp_le⟩ := finset_univ_inf_pos δ_i hδ_i
  refine ⟨min (r₀ / 2) r_p, lt_min (half_pos hr₀_pos) hrp_pos,
    min δ_q δ_p, lt_min hδ_q_pos hδp_pos, fun x hx μ hμ y hy ↦ ?_⟩
  have hxK : x ∈ K := mem_closedBall.2 (hx.trans_le (min_le_left _ _)).le
  have hxO : x ∈ O_X := hKO hxK
  have hi_mem : ∀ i : ι, _ := fun i ↦ h_i i x
    (ball_subset_ball ((min_le_right _ _).trans (hrp_le i)) hx) μ
    ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (hδp_le i))⟩
  choose ζ hζ_mem hdp_dist using fun i : ι ↦ (hi_mem i).2
  have hq_dist := hδ_q μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩ y hy
  obtain ⟨hb1_bd, hb1_close⟩ := hBox x hxK y hy (pμ μ x) (qμ μ y)
    (pi_dist_lt_of_comp_le zero_lt_one fun i ↦ (hi_mem i).1.le.trans (min_le_left _ _))
    (hq_dist.trans_le (min_le_left _ _))
  have hb1_lt := hb1_close (pi_dist_lt_of_comp_le hrb_pos fun i ↦
    (hi_mem i).1.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hq_dist.trans_le (min_le_right _ _))
  refine ⟨gradAx x y + ∑ i : ι, gradB1 (p x) (q y) i • ζ i, ?_, ?_⟩
  · rw [mem_partialClarkeGradX_iff]
    have hfn : (fun x' ↦ a (WithLp.toLp 2 (x', y)) + b (WithLp.toLp 2 (p x', q y))) =
        (fun x' ↦ b (WithLp.toLp 2 (p x', q y))) + fun x' ↦ a (WithLp.toLp 2 (x', y)) :=
      funext fun _ ↦ add_comm _ _
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
        (hasStrictFDerivAt_slice_fst hO_X ha_grad ha_cont hxO hy), Set.mem_add]
    have hcr : (∑ i : ι, gradB1 (p x) (q y) i • ζ i) ∈
        VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ b (WithLp.toLp 2 (p x', q y))) x := by
      simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using
        mem_partialClarkeGradX_iff.1 (hchain_rule x hxO y hy ζ hζ_mem)
    exact ⟨_, hcr, gradAx x y, rfl, add_comm _ _⟩
  · have hgrad_ap : HasGradientAt
        (fun x' ↦ a (WithLp.toLp 2 (x', y)) + b (WithLp.toLp 2 (pμ μ x', qμ μ y)))
        (gradAx x y + ∑ i : ι, gradB1 (pμ μ x) (qμ μ y) i • dpμ μ x i) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
      let liftU := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι)
        V).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) V)
      have hpath : HasFDerivAt (fun x' : E ↦ WithLp.toLp 2 (pμ μ x', qμ μ y))
          (liftU.comp (e.comp (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (dpμ μ x i)))) x :=
        ((liftU.hasFDerivAt.comp _ (e.hasFDerivAt.comp x (hasFDerivAt_pi.2 fun i ↦
          (hpμ_grad μ hμ.1 x hxO i).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
            simp [InnerProductSpace.toDual_apply_apply])))).add_const
          (WithLp.toLp 2 (0, qμ μ y))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
            WithLp.ofLp_injective 2 (Prod.ext (by ext; simp [liftU, e]) (by simp [liftU])))
      refine ((ha_grad x hxO y hy).hasFDerivAt.add ((hb_grad (pμ μ x)
        (qμ μ y)).hasFDerivAt.comp x hpath)).congr_fderiv <| by
          ext w; simp [liftU, e, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hgrad_ap.gradient, dist_eq_norm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact norm_sum_grad_error_lt hε hCb_nn hCi_nn rfl
      (fun i ↦ (PiLp.norm_apply_le _ i).trans hb1_bd)
      (fun i ↦ (hdp_dist i).le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (fun i ↦ by
        rw [show |gradB1 (pμ μ x) (qμ μ y) i - gradB1 (p x) (q y) i| =
          ‖(gradB1 (pμ μ x) (qμ μ y) - gradB1 (p x) (q y)) i‖ by simp]
        exact (PiLp.norm_apply_le _ i).trans (by rw [← dist_eq_norm]; exact hb1_lt.le))
      fun i ↦ hCi i x hxK (ζ i) (hζ_mem i)

end Papers.arxiv_2401_17852
