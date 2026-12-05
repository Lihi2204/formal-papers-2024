module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
import Papers.arxiv_2409_16564.WellPosedness

/-!
# Admissibility and Monotonicity of Regularizer-Consistent Parameter Selection

Formalizes admissibility of regularizer-consistent parameter selection together with monotonicity
and asymptotic limits of `R(x_λ)` from Section 3.3 (`sec:3.3`) of Chao Wang and Alexandre H.
Thiery's *Normalizing flow regularization for photoacoustic tomography* (`arXiv:2409.16564`,
compiled source `glow_3rd_clean.tex`), proved under standard Lean axioms:

1. **Admissibility of regularizer consistency (`def:admissible`, `the:2`)**:
   coercive lower bound `c * ‖orthProjKerOrth F v‖ ≤ ‖F v‖` on `(ker F)ᗮ`, convergence of
   `orthProjKerOrth F (xChoice η - xStar) → 0` (`the_2_selected_convergence`), admissibility of
   the regularizer-consistency rule (`the_2_admissible`, `the_2_admissible_of_map_ne_zero`,
   `the_2_admissible_of_unique`), and existence and deep-prior optimality of accumulation points
   (`the_2_accumulation_deepPriorSol`).
2. **Monotonicity and asymptotic limits (`the:monotonicity-of-R`)**:
   stepwise monotonicity of `R(x_λ)`, data misfit, and objective values
   (`thm_monotonicity_of_R_step_on`, `thm_monotonicity_of_R_step`,
   `thm_monotonicity_of_R_antitone`), global-minimum limit as `λ → +∞`
   (`thm_monotonicity_of_R_tendsto_atTop`), existence of a minimal-`R` least-squares minimizer
   (`exists_leastSquares_min_R`), subsequential misfit comparison as `λ → 0`
   (`tendsto_tikhonovMapObj_subseq_misfit`), and minimal-`R` least-squares limit as `λ → 0⁺`
   (`thm_monotonicity_of_R_tendsto_nhdsWithin_zero`).

## Main declarations

* `Papers.arxiv_2409_16564.exists_pos_mul_norm_orthProjKerOrth_le`,
  `Papers.arxiv_2409_16564.orthProjKerOrth_eq_id_of_injective`,
  `Papers.arxiv_2409_16564.orthProjKerOrth_eq_id_iff_injective`,
  `Papers.arxiv_2409_16564.isAdmissibleStrategy_iff_of_injective`,
  `Papers.arxiv_2409_16564.the_2_selected_convergence`,
  `Papers.arxiv_2409_16564.the_2_admissible`,
  `Papers.arxiv_2409_16564.the_2_admissible_of_map_ne_zero`,
  `Papers.arxiv_2409_16564.the_2_admissible_of_unique`,
  `Papers.arxiv_2409_16564.the_2_admissible_of_relaxed_range`,
  `Papers.arxiv_2409_16564.the_2_accumulation_deepPriorSol`.
* `Papers.arxiv_2409_16564.thm_monotonicity_of_R_step_on`,
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_step`,
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_antitone`,
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_atTop`,
  `Papers.arxiv_2409_16564.isClosed_leastSquares_minimizers`,
  `Papers.arxiv_2409_16564.nonempty_leastSquares_minimizers`,
  `Papers.arxiv_2409_16564.exists_leastSquares_min_R`,
  `Papers.arxiv_2409_16564.tendsto_tikhonovMapObj_subseq_misfit`,
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_nhdsWithin_zero`,
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_misfit_nhdsWithin_zero`.

## Source correspondence

* `sec:3.3`, `def:admissible`, `eq:3.4`, `eq:choice-lambda`, `eq:admissible`, `the:2`, line 865:
  admissibility of exact and relaxed-range regularizer consistency and deep-prior accumulation
  points.
* `the:monotonicity-of-R`: monotonicity of `R(x_λ)`, data misfit, and objective values, and
  asymptotic regularizer and misfit limits at `λ → +∞` and `λ → 0⁺`.

## Formalization notes

Statements corresponding to `the:2` and `the:monotonicity-of-R`(1) incorporate the repairs
documented in `Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`): `the:2` guards
`F xStar = 0` vacuity, non-uniqueness in admissibility, and coercivity for accumulation points;
objective monotonicity in `the:monotonicity-of-R`(1) requires `0 ≤ R`.
-/

public section

namespace Papers.arxiv_2409_16564

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Real Topology

/-! ### 1. Admissibility of Regularizer Consistency -/

section Admissibility

/-- On a finite-dimensional real inner product space `E`, any continuous linear map
`F : E →L[ℝ] G` bounds the orthogonal-complement projection `orthProjKerOrth F` linearly from
below: there exists `c > 0` such that `c * ‖orthProjKerOrth F v‖ ≤ ‖F v‖` for all `v : E`. -/
theorem exists_pos_mul_norm_orthProjKerOrth_le {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) :
    ∃ c > 0, ∀ v : E, c * ‖orthProjKerOrth F v‖ ≤ ‖F v‖ := by
  let K : Submodule ℝ E := (LinearMap.ker (F : E →ₗ[ℝ] G))ᗮ
  by_cases hK : K = ⊥
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hpMem : orthProjKerOrth F v ∈ K := by
      rw [orthProjKerOrth_def]; exact K.starProjection_apply_mem v
    rw [hK, Submodule.mem_bot] at hpMem
    rw [hpMem, norm_zero, mul_zero]; exact norm_nonneg _
  · obtain ⟨w, hwMem, hwNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    let S : Set K := sphere (0 : K) 1
    let uInit : K := (‖w‖⁻¹ : ℝ) • ⟨w, hwMem⟩
    have huInit : uInit ∈ S := by
      rw [mem_sphere_zero_iff_norm]
      change ‖(‖w‖⁻¹ : ℝ) • (w : E)‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwNe)]
    let g : K → ℝ := fun u ↦ ‖F (u : E)‖
    obtain ⟨u₀, hu₀S, hu₀Min⟩ := (isCompact_sphere (0 : K) 1).exists_isMinOn ⟨uInit, huInit⟩
      (continuous_norm.comp (F.continuous.comp continuous_subtype_val)).continuousOn
    have hu₀Norm : ‖(u₀ : E)‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hu₀S
    have hcPos : 0 < g u₀ := by
      rcases lt_or_eq_of_le (norm_nonneg (F (u₀ : E))) with hpos | hzero
      · exact hpos
      · have hinf : (u₀ : E) ∈ LinearMap.ker (F : E →ₗ[ℝ] G) ⊓ K :=
          ⟨norm_eq_zero.mp hzero.symm, u₀.2⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
        rw [hinf, norm_zero] at hu₀Norm; exact absurd hu₀Norm zero_ne_one
    refine ⟨g u₀, hcPos, fun v ↦ ?_⟩
    let p : E := orthProjKerOrth F v
    by_cases hp0 : p = 0
    · simp [p, hp0, norm_nonneg]
    · have hpK : p ∈ K := by
        change orthProjKerOrth F v ∈ K; rw [orthProjKerOrth_def]
        exact K.starProjection_apply_mem v
      have hpNormPos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have huS : ((‖p‖⁻¹ : ℝ) • ⟨p, hpK⟩ : K) ∈ S := by
        rw [mem_sphere_zero_iff_norm]; change ‖(‖p‖⁻¹ : ℝ) • p‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpNormPos.le),
          inv_mul_cancel₀ hpNormPos.ne']
      have hFp : F p = F v := by
        change F (orthProjKerOrth F v) = F v; rw [orthProjKerOrth_def]
        exact DFunLike.congr_fun F.comp_starProjection_orthogonal_ker v
      have hgu : g ((‖p‖⁻¹ : ℝ) • ⟨p, hpK⟩) = ‖p‖⁻¹ * ‖F v‖ := by
        change ‖F ((‖p‖⁻¹ : ℝ) • p)‖ = ‖p‖⁻¹ * ‖F v‖
        rw [F.map_smul, hFp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpNormPos.le)]
      have hmin : g u₀ ≤ ‖p‖⁻¹ * ‖F v‖ := hgu ▸ hu₀Min huS
      calc g u₀ * ‖orthProjKerOrth F v‖ = g u₀ * ‖p‖ := rfl
        _ ≤ ‖p‖⁻¹ * ‖F v‖ * ‖p‖ := mul_le_mul_of_nonneg_right hmin hpNormPos.le
        _ = ‖F v‖ := by
          rw [mul_comm (‖p‖⁻¹) ‖F v‖, mul_assoc, inv_mul_cancel₀ hpNormPos.ne', mul_one]

/-- If `F : E →L[ℝ] G` is injective, then `orthProjKerOrth F` is the identity operator on `E`. -/
theorem orthProjKerOrth_eq_id_of_injective {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} (hFinj : Function.Injective F) :
    orthProjKerOrth F = ContinuousLinearMap.id ℝ E := by
  ext v
  rw [orthProjKerOrth_def, ContinuousLinearMap.id_apply]
  have horth : (LinearMap.ker (F : E →ₗ[ℝ] G))ᗮ = ⊤ := by
    rw [LinearMap.ker_eq_bot.mpr hFinj, Submodule.bot_orthogonal_eq_top]
  exact Submodule.starProjection_eq_self_iff.mpr (horth ▸ trivial)

/-- Exact characterization (`def:admissible`, `glow_3rd_clean.tex:534`): `orthProjKerOrth F` equals
the identity operator on `E` if and only if `F` is injective. -/
theorem orthProjKerOrth_eq_id_iff_injective {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) :
    orthProjKerOrth F = ContinuousLinearMap.id ℝ E ↔ Function.Injective F := by
  refine ⟨fun hid u v huv ↦ ?_, orthProjKerOrth_eq_id_of_injective⟩
  have hsub : u - v ∈ LinearMap.ker (F : E →ₗ[ℝ] G) := by
    change F (u - v) = 0
    rw [F.map_sub, huv, sub_self]
  have hp : orthProjKerOrth F (u - v) = u - v := by
    rw [hid]
    rfl
  have hmem : u - v ∈ LinearMap.ker (F : E →ₗ[ℝ] G) ⊓ (LinearMap.ker (F : E →ₗ[ℝ] G))ᗮ := by
    refine ⟨hsub, ?_⟩
    rw [← hp, orthProjKerOrth_def]
    exact (LinearMap.ker (F : E →ₗ[ℝ] G))ᗮ.starProjection_apply_mem (u - v)
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- When `F` is injective, `IsAdmissibleStrategy F R xStar lamChoice` reduces to
`‖xLam - xStar‖ < ε` without the orthogonal projection. -/
theorem isAdmissibleStrategy_iff_of_injective {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} (hFinj : Function.Injective F) (R : E → ℝ) (xStar : E)
    (lamChoice : G → ℝ) :
    IsAdmissibleStrategy F R xStar lamChoice ↔
      ∀ ε > 0, ∃ δ > 0, ∀ η : G, ‖η‖ < δ →
        ∀ xLam : E, IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam →
          ‖xLam - xStar‖ < ε := by
  rw [isAdmissibleStrategy_def, orthProjKerOrth_eq_id_of_injective hFinj]
  simp only [ContinuousLinearMap.id_apply]

private lemma misfit_le_two_mul_noise {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E}
    {lam : ℝ} {η : G} {xLam : E}
    (hmin : IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ xLam)
    (hCons : R xLam = R xStar) :
    ‖F xLam - F xStar‖ ≤ 2 * ‖η‖ := by
  have hle : tikhonovMapObj F R lam (F xStar + η) xLam ≤
      tikhonovMapObj F R lam (F xStar + η) xStar := hmin (mem_univ xStar)
  rw [tikhonovMapObj_apply, tikhonovMapObj_apply, hCons, show (F xStar + η) - F xStar = η by abel]
    at hle
  have hmisfit : ‖(F xStar + η) - F xLam‖ ≤ ‖η‖ := by
    nlinarith [norm_nonneg ((F xStar + η) - F xLam), norm_nonneg η]
  calc ‖F xLam - F xStar‖ = ‖(F xLam - (F xStar + η)) + η‖ := by congr 1; abel
    _ ≤ ‖F xLam - (F xStar + η)‖ + ‖η‖ := norm_add_le _ _
    _ = ‖(F xStar + η) - F xLam‖ + ‖η‖ := by rw [norm_sub_rev]
    _ ≤ 2 * ‖η‖ := by linarith

private lemma norm_orthProjKerOrth_sub_le_of_isMinOn {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E} {c : ℝ} (hc : 0 < c)
    (hBound : ∀ v : E, c * ‖orthProjKerOrth F v‖ ≤ ‖F v‖) {lam : ℝ} {η : G} {xLam : E}
    (hmin : IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ xLam)
    (hCons : R xLam = R xStar) :
    ‖orthProjKerOrth F (xLam - xStar)‖ ≤ (2 / c) * ‖η‖ := by
  have hF : ‖F (xLam - xStar)‖ ≤ 2 * ‖η‖ := by
    rw [F.map_sub]; exact misfit_le_two_mul_noise hmin hCons
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [(hBound (xLam - xStar)).trans hF]

/-- Filter convergence of `‖orthProjKerOrth F (xChoice η - xStar)‖ → 0` as `η → 0` for any
regularizer-consistent selector `xChoice`, without requiring `0 < lamChoice η` or continuity of
`R`. -/
theorem the_2_selected_convergence {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E} {lamChoice : G → ℝ} {xChoice : G → E}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hSel : ∀ η : G, ‖η‖ < δ₀ →
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (xChoice η) ∧
        R (xChoice η) = R xStar) :
    Tendsto (fun η ↦ ‖orthProjKerOrth F (xChoice η - xStar)‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨c, hc, hBound⟩ := exists_pos_mul_norm_orthProjKerOrth_le F
  have hnorm : Tendsto (fun η : G ↦ ‖η‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm (E := G)).continuousAt.tendsto (x := (0 : G))
  have hrhs : Tendsto (fun η : G ↦ (2 / c) * ‖η‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 / c)).mul hnorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun η ↦ norm_nonneg _) ?_
  filter_upwards [ball_mem_nhds (0 : G) hδ₀] with η hη
  obtain ⟨hmin, hCons⟩ := hSel η (mem_ball_zero_iff.mp hη)
  exact norm_orthProjKerOrth_sub_le_of_isMinOn hc hBound hmin hCons

/-- Admissibility of the regularizer-consistency strategy: if on a ball `‖η‖ < δ₀` every global
minimizer `xLam` of `tikhonovMapObj F R (lamChoice η) (F xStar + η)` satisfies
`R xLam = R xStar`, then `lamChoice` is an admissible strategy at `xStar`. -/
theorem the_2_admissible {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E} {lamChoice : G → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hCons : ∀ η : G, ‖η‖ < δ₀ → ∀ xLam : E,
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam →
        R xLam = R xStar) :
    IsAdmissibleStrategy F R xStar lamChoice := by
  rw [isAdmissibleStrategy_def]
  obtain ⟨c, hc, hBound⟩ := exists_pos_mul_norm_orthProjKerOrth_le F
  intro ε hε; refine ⟨min δ₀ (c * ε / 2), lt_min hδ₀ (by positivity), fun η hη xLam hmin ↦ ?_⟩
  have hle := norm_orthProjKerOrth_sub_le_of_isMinOn hc hBound hmin
    (hCons η (hη.trans_le (min_le_left _ _)) xLam hmin)
  calc ‖orthProjKerOrth F (xLam - xStar)‖ ≤ (2 / c) * ‖η‖ := hle
    _ < (2 / c) * (c * ε / 2) := mul_lt_mul_of_pos_left (hη.trans_le (min_le_right _ _))
        (by positivity)
    _ = ε := by field_simp [hc.ne']

/-- Admissibility of the regularizer-consistency strategy on the ball `‖η‖ < ‖F xStar‖` when
`F xStar ≠ 0`. -/
theorem the_2_admissible_of_map_ne_zero {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E} (hy : F xStar ≠ 0) {lamChoice : G → ℝ}
    (hCons : ∀ η : G, ‖η‖ < ‖F xStar‖ → ∀ xLam : E,
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam →
        R xLam = R xStar) :
    IsAdmissibleStrategy F R xStar lamChoice :=
  the_2_admissible (norm_pos_iff.mpr hy) hCons

/-- Unique-minimizer corollary of `the_2_admissible`: if on `‖η‖ < δ₀` a regularizer-consistent
minimizer exists and minimizers are unique, then `lamChoice` is admissible. -/
theorem the_2_admissible_of_unique {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E} {lamChoice : G → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hExists : ∀ η : G, ‖η‖ < δ₀ → ∃ xLam : E,
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam ∧
        R xLam = R xStar)
    (hUniq : ∀ η : G, ‖η‖ < δ₀ → ∀ x₁ x₂ : E,
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ x₁ →
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ x₂ → x₁ = x₂) :
    IsAdmissibleStrategy F R xStar lamChoice := by
  refine the_2_admissible hδ₀ fun η hη xLam hmin ↦ ?_
  obtain ⟨x₀, hx₀Min, hx₀Cons⟩ := hExists η hη
  rw [hUniq η hη xLam x₀ hmin hx₀Min, hx₀Cons]

/-- Relaxed-range admissibility (`glow_3rd_clean.tex:865`): if `0 ≤ lamChoice η` with
`lamChoice η → 0` as `η → 0`, and on `‖η‖ < δ₀` every global minimizer `xLam` satisfies the
relaxed range condition `R xLam ∈ Set.Ioo (R xStar - a) (R xStar + a)` for a fixed tolerance
`a > 0`, then `lamChoice` remains an admissible strategy at `xStar`. -/
theorem the_2_admissible_of_relaxed_range {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} {xStar : E} {lamChoice : G → ℝ} {δ₀ a : ℝ}
    (hδ₀ : 0 < δ₀) (ha : 0 < a) (hlamTend : Tendsto lamChoice (𝓝 0) (𝓝 0))
    (hlamNonneg : ∀ η : G, ‖η‖ < δ₀ → 0 ≤ lamChoice η)
    (hRange : ∀ η : G, ‖η‖ < δ₀ → ∀ xLam : E,
      IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam →
        R xLam ∈ Set.Ioo (R xStar - a) (R xStar + a)) :
    IsAdmissibleStrategy F R xStar lamChoice := by
  rw [isAdmissibleStrategy_def]
  obtain ⟨c, hc, hBound⟩ := exists_pos_mul_norm_orthProjKerOrth_le F
  intro ε hε
  let r : ℝ := c * ε / 3
  have hr : 0 < r := by positivity
  obtain ⟨δ₁, hδ₁, hlamSmall⟩ :=
    Metric.tendsto_nhds_nhds.mp hlamTend (r ^ 2 / (2 * a)) (by positivity)
  refine ⟨min δ₀ (min r δ₁), lt_min hδ₀ (lt_min hr hδ₁), fun η hη xLam hmin ↦ ?_⟩
  have hη₀ : ‖η‖ < δ₀ := hη.trans_le (min_le_left _ _)
  have hηr : ‖η‖ < r := hη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη₁ : ‖η‖ < δ₁ := hη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlam0 : 0 ≤ lamChoice η := hlamNonneg η hη₀
  have hlamLt : lamChoice η < r ^ 2 / (2 * a) := by
    have hd := hlamSmall (by simpa [dist_zero_right] using hη₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlam0] at hd
    exact hd
  have hle : tikhonovMapObj F R (lamChoice η) (F xStar + η) xLam ≤
      tikhonovMapObj F R (lamChoice η) (F xStar + η) xStar := hmin (mem_univ xStar)
  rw [tikhonovMapObj_apply, tikhonovMapObj_apply, show (F xStar + η) - F xStar = η by abel] at hle
  have hRdiff : R xStar - R xLam ≤ a := by linarith [(hRange η hη₀ xLam hmin).1]
  have hmis_sq : ‖(F xStar + η) - F xLam‖ ^ 2 < 2 * r ^ 2 := by
    have h1 : ‖(F xStar + η) - F xLam‖ ^ 2 ≤ ‖η‖ ^ 2 + 2 * lamChoice η * (R xStar - R xLam) := by
      linarith
    have h2 : 2 * lamChoice η * (R xStar - R xLam) ≤ 2 * lamChoice η * a :=
      mul_le_mul_of_nonneg_left hRdiff (by positivity)
    have h3 : 2 * lamChoice η * a < r ^ 2 := by
      calc
        2 * lamChoice η * a < 2 * (r ^ 2 / (2 * a)) * a := by nlinarith
        _ = r ^ 2 := by field_simp [ha.ne']
    have h4 : ‖η‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg η]
    linarith
  have hmis_lt : ‖(F xStar + η) - F xLam‖ < (3 / 2 : ℝ) * r := by
    nlinarith [norm_nonneg ((F xStar + η) - F xLam)]
  have hF_lt : ‖F (xLam - xStar)‖ < c * ε := by
    calc
      ‖F (xLam - xStar)‖ = ‖(F xLam - (F xStar + η)) + η‖ := by
        rw [F.map_sub]
        congr 1
        abel
      _ ≤ ‖F xLam - (F xStar + η)‖ + ‖η‖ := norm_add_le _ _
      _ = ‖(F xStar + η) - F xLam‖ + ‖η‖ := by rw [norm_sub_rev]
      _ < (3 / 2 : ℝ) * r + r := add_lt_add hmis_lt hηr
      _ < 3 * r := by linarith
      _ = c * ε := by
        dsimp only [r]
        ring
  have hc_le := (hBound (xLam - xStar)).trans_lt hF_lt
  exact (mul_lt_mul_iff_of_pos_left hc).mp hc_le

/-- Accumulation-point property: under `Continuous R`, `IsCoercive R`, and
`IsDeepPriorSol F R (F xStar) xStar`, any sequence of regularizer-consistent minimizers `(xSeq)`
for vanishing noise `ηSeq → 0` admits a convergent subsequence, and every convergent subsequence
limit of `(xSeq)` is a deep-prior solution to `F x = F xStar`. -/
theorem the_2_accumulation_deepPriorSol {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) {xStar : E}
    (hDeep : IsDeepPriorSol F R (F xStar) xStar) {ηSeq : ℕ → G}
    (hη : Tendsto ηSeq atTop (𝓝 0)) {lamSeq : ℕ → ℝ} {xSeq : ℕ → E}
    (hmin : ∀ k,
      IsMinOn (tikhonovMapObj F R (lamSeq k) (F xStar + ηSeq k)) Set.univ (xSeq k))
    (hCons : ∀ k, R (xSeq k) = R xStar) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : E, Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : E), StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
        IsDeepPriorSol F R (F xStar) xLim := by
  have hK := isCompact_sublevel_of_continuous_isCoercive hR hCoerc (R xStar)
  obtain ⟨xLim₀, _, φ, hφ, hxLim₀⟩ := hK.tendsto_subseq fun k ↦ (hCons k).le
  refine ⟨⟨φ, hφ, xLim₀, hxLim₀⟩, fun ψ xLim hψ hxLim ↦ ?_⟩
  have hnorm : Tendsto (fun n ↦ ‖ηSeq (ψ n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.continuousAt.tendsto (x := (0 : G))).comp (hη.comp hψ.tendsto_atTop)
  have hηψ : Tendsto (fun n ↦ 2 * ‖ηSeq (ψ n)‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hnorm
  have hFnorm := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hηψ
    (fun _ ↦ norm_nonneg _) fun n ↦ misfit_le_two_mul_noise (hmin (ψ n)) (hCons (ψ n))
  have hFeq : F xLim = F xStar := tendsto_nhds_unique
    (F.continuous.continuousAt.tendsto.comp hxLim) (tendsto_iff_norm_sub_tendsto_zero.mpr hFnorm)
  have hReq : R xLim = R xStar := tendsto_nhds_unique
    (hR.continuousAt.tendsto.comp hxLim) (tendsto_const_nhds.congr fun n ↦ (hCons (ψ n)).symm)
  rw [isDeepPriorSol_iff]; refine ⟨hFeq, fun z hz ↦ ?_⟩; rw [hReq]
  exact ((isDeepPriorSol_iff F R (F xStar) xStar).mp hDeep).2 z hz

end Admissibility

/-! ### 2. Monotonicity and Asymptotic Limits of `R(x_λ)` -/

section MonotonicityOfR

/-- Stepwise monotonicity on an arbitrary domain `Ω : Set E`: for `0 < lam₁ < lam₂` and
minimizers `x₁, x₂ ∈ Ω` of `tikhonovMapObj F R lam₁ y` and `tikhonovMapObj F R lam₂ y` on `Ω`,
we have `R x₂ ≤ R x₁`, `‖y - F x₁‖ ^ 2 ≤ ‖y - F x₂‖ ^ 2`, and (when `0 ≤ R x₂`)
`tikhonovMapObj F R lam₁ y x₁ ≤ tikhonovMapObj F R lam₂ y x₂`. -/
theorem thm_monotonicity_of_R_step_on {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ} {y : G}
    {Ω : Set E} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) {x₁ x₂ : E}
    (hx₁Ω : x₁ ∈ Ω) (hx₂Ω : x₂ ∈ Ω)
    (hx₁ : IsMinOn (tikhonovMapObj F R lam₁ y) Ω x₁)
    (hx₂ : IsMinOn (tikhonovMapObj F R lam₂ y) Ω x₂) :
    R x₂ ≤ R x₁ ∧ ‖y - F x₁‖ ^ 2 ≤ ‖y - F x₂‖ ^ 2 ∧
      (0 ≤ R x₂ → tikhonovMapObj F R lam₁ y x₁ ≤ tikhonovMapObj F R lam₂ y x₂) := by
  have h1 : tikhonovMapObj F R lam₁ y x₁ ≤ tikhonovMapObj F R lam₁ y x₂ := hx₁ hx₂Ω
  have h2 : tikhonovMapObj F R lam₂ y x₂ ≤ tikhonovMapObj F R lam₂ y x₁ := hx₂ hx₁Ω
  rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at h1 h2
  have hRle : R x₂ ≤ R x₁ := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hlam)).mp (by linarith)
  refine ⟨hRle, by linarith [mul_le_mul_of_nonneg_left hRle hlam₁.le], fun hR₂ ↦ ?_⟩
  refine (hx₁ hx₂Ω).trans ?_
  rw [tikhonovMapObj_apply, tikhonovMapObj_apply]
  linarith [mul_le_mul_of_nonneg_right hlam.le hR₂]

/-- Global stepwise monotonicity: specialization of `thm_monotonicity_of_R_step_on` to
`Ω = Set.univ`. -/
theorem thm_monotonicity_of_R_step {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ} {y : G}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) {x₁ x₂ : E}
    (hx₁ : IsMinOn (tikhonovMapObj F R lam₁ y) Set.univ x₁)
    (hx₂ : IsMinOn (tikhonovMapObj F R lam₂ y) Set.univ x₂) :
    R x₂ ≤ R x₁ ∧ ‖y - F x₁‖ ^ 2 ≤ ‖y - F x₂‖ ^ 2 ∧
      (0 ≤ R x₂ → tikhonovMapObj F R lam₁ y x₁ ≤ tikhonovMapObj F R lam₂ y x₂) :=
  thm_monotonicity_of_R_step_on hlam₁ hlam (mem_univ x₁) (mem_univ x₂) hx₁ hx₂

/-- Functional monotonicity on `(0, ∞)`: along any selector `xLam : ℝ → E` of global minimizers on
`(0, ∞)`, `lam ↦ R (xLam lam)` is antitone, `lam ↦ ‖y - F (xLam lam)‖ ^ 2` is monotone, and
(when `R ≥ 0`) the objective value is monotone. -/
theorem thm_monotonicity_of_R_antitone {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ} {y : G}
    {xLam : ℝ → E} (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam)) :
    AntitoneOn (fun lam ↦ R (xLam lam)) (Set.Ioi 0) ∧
      MonotoneOn (fun lam ↦ ‖y - F (xLam lam)‖ ^ 2) (Set.Ioi 0) ∧
      ((∀ x : E, 0 ≤ R x) →
        MonotoneOn (fun lam ↦ tikhonovMapObj F R lam y (xLam lam)) (Set.Ioi 0)) :=
  ⟨fun a ha b hb hab ↦ hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (thm_monotonicity_of_R_step ha h (hmin a ha) (hmin b hb)).1,
    fun a ha b hb hab ↦ hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (thm_monotonicity_of_R_step ha h (hmin a ha) (hmin b hb)).2.1,
    fun hRnn a ha b hb hab ↦ hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (thm_monotonicity_of_R_step ha h (hmin a ha) (hmin b hb)).2.2 (hRnn (xLam b))⟩

/-- Asymptotic limit as `λ → +∞`: under `Continuous R` and `IsCoercive R`, there exists a global
minimizer `xBar` of `R` such that `R (xLam lam) → R xBar` as `lam → +∞`. -/
theorem thm_monotonicity_of_R_tendsto_atTop {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) (hCoerc : IsCoercive R) {y : G} {xLam : ℝ → E}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam)) :
    ∃ xBar : E, IsMinOn R Set.univ xBar ∧
      Tendsto (fun lam ↦ R (xLam lam)) atTop (𝓝 (R xBar)) := by
  obtain ⟨xBar, hxBar⟩ := exists_isMinOn_univ_of_continuous_isCoercive hR hCoerc
  refine ⟨xBar, hxBar, ?_⟩
  have hupper : ∀ᶠ lam : ℝ in atTop,
      R (xLam lam) ≤ (1 / (2 * lam)) * ‖y - F xBar‖ ^ 2 + R xBar := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hle : tikhonovMapObj F R lam y (xLam lam) ≤ tikhonovMapObj F R lam y xBar :=
      hmin lam hlam (mem_univ xBar)
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖y - F (xLam lam)‖ ^ 2 := by positivity
    have hdiv : R (xLam lam) ≤ ((1 / 2 : ℝ) * ‖y - F xBar‖ ^ 2 + lam * R xBar) / lam :=
      (le_div_iff₀ hlam).mpr (by linarith)
    rw [show ((1 / 2 : ℝ) * ‖y - F xBar‖ ^ 2 + lam * R xBar) / lam =
        (1 / (2 * lam)) * ‖y - F xBar‖ ^ 2 + R xBar by field_simp [hlam.ne']] at hdiv
    exact hdiv
  have hmul : Tendsto (fun lam : ℝ ↦ 2 * lam) atTop atTop :=
    (tendsto_id (α := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hinv : Tendsto (fun lam : ℝ ↦ (1 : ℝ) / (2 * lam)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmul
  have hrhs : Tendsto (fun lam : ℝ ↦ (1 / (2 * lam)) * ‖y - F xBar‖ ^ 2 + R xBar) atTop
      (𝓝 (R xBar)) := by
    simpa [one_div] using (hinv.mul tendsto_const_nhds).add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun lam ↦ hxBar (mem_univ (xLam lam))) hupper

/-- The set of global least-squares minimizers
`{x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x}` is closed. -/
theorem isClosed_leastSquares_minimizers {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) (y : G) :
    IsClosed {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} := by
  have heq : {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} =
      ⋂ z : E, {x : E | ‖y - F x‖ ^ 2 ≤ ‖y - F z‖ ^ 2} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, isMinOn_univ_iff]
  rw [heq]
  exact isClosed_iInter fun z ↦
    isClosed_le (((continuous_const.sub F.continuous).norm).pow 2) continuous_const

/-- When `E` is finite-dimensional, the linear least-squares problem `min_z ‖y - F z‖ ^ 2` admits
at least one global minimizer. -/
theorem nonempty_leastSquares_minimizers {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) (y : G) :
    {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x}.Nonempty := by
  let S : Submodule ℝ G := LinearMap.range (F : E →ₗ[ℝ] G)
  let K : Set S := {w : S | ‖y - (w : G)‖ ≤ ‖y‖}
  have hKclosed : IsClosed K :=
    isClosed_le ((continuous_const.sub continuous_subtype_val).norm) continuous_const
  have hKbdd : IsBounded K := isBounded_iff_forall_norm_le.mpr ⟨2 * ‖y‖, fun w hw ↦ by
    have hwle : ‖y - (w : G)‖ ≤ ‖y‖ := hw
    calc ‖(w : G)‖ = ‖y - (y - (w : G))‖ := by congr 1; abel
      _ ≤ ‖y‖ + ‖y - (w : G)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y‖ := by linarith⟩
  have h0K : (0 : S) ∈ K := by change ‖y - ((0 : S) : G)‖ ≤ ‖y‖; simp
  obtain ⟨wMin, _, hwMin⟩ := (isCompact_of_isClosed_isBounded hKclosed hKbdd).exists_isMinOn
    ⟨0, h0K⟩ (((continuous_const.sub continuous_subtype_val).norm).pow 2).continuousOn
  obtain ⟨xUnder, hxUnder⟩ : ∃ x : E, F x = (wMin : G) := wMin.2
  refine ⟨xUnder, fun z _ ↦ ?_⟩
  let wz : S := ⟨F z, ⟨z, rfl⟩⟩
  change ‖y - F xUnder‖ ^ 2 ≤ ‖y - F z‖ ^ 2; rw [hxUnder]
  by_cases hwz : wz ∈ K
  · exact hwMin hwz
  · have hlt : ‖y‖ < ‖y - (wz : G)‖ := lt_of_not_ge hwz
    have hsq : ‖y - ((0 : S) : G)‖ ^ 2 < ‖y - (wz : G)‖ ^ 2 := by
      simp only [ZeroMemClass.coe_zero, sub_zero]
      nlinarith [norm_nonneg y, norm_nonneg (y - (wz : G))]
    exact (hwMin h0K).trans hsq.le

/-- Existence of a minimal-`R` global least-squares minimizer `xUnder` when `E` is
finite-dimensional and `R` is continuous and coercive. -/
theorem exists_leastSquares_min_R {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G)
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) (y : G) :
    ∃ xUnder : E, IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xUnder ∧
      IsMinOn R {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} xUnder :=
  exists_isMinOn_of_continuous_isCoercive hR hCoerc
    (isClosed_leastSquares_minimizers F y) (nonempty_leastSquares_minimizers F y)

/-- Subsequential data-misfit bound as `λ → 0`: if `R` is continuous, `lamSeq → 0`,
`xSeq → xLim`, and `(1 / 2) * ‖y - F (xSeq n)‖ ^ 2 + lamSeq n * R (xSeq n) ≤
(1 / 2) * ‖y - F xUnder‖ ^ 2 + lamSeq n * R xUnder` for all `n`, then
`‖y - F xLim‖ ^ 2 ≤ ‖y - F xUnder‖ ^ 2`. -/
theorem tendsto_tikhonovMapObj_subseq_misfit {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) (y : G) {xUnder xLim : E} {lamSeq : ℕ → ℝ} {xSeq : ℕ → E}
    (hlamZero : Tendsto lamSeq atTop (𝓝 0)) (hxLim : Tendsto xSeq atTop (𝓝 xLim))
    (hBound : ∀ n : ℕ, (1 / 2 : ℝ) * ‖y - F (xSeq n)‖ ^ 2 + lamSeq n * R (xSeq n) ≤
      (1 / 2 : ℝ) * ‖y - F xUnder‖ ^ 2 + lamSeq n * R xUnder) :
    ‖y - F xLim‖ ^ 2 ≤ ‖y - F xUnder‖ ^ 2 := by
  have hlhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖y - F (xSeq n)‖ ^ 2 + lamSeq n * R (xSeq n))
      atTop (𝓝 ((1 / 2 : ℝ) * ‖y - F xLim‖ ^ 2)) := by
    have hsub : Tendsto (fun n ↦ y - F (xSeq n)) atTop (𝓝 (y - F xLim)) :=
      tendsto_const_nhds.sub (F.continuous.continuousAt.tendsto.comp hxLim)
    have h1 := tendsto_const_nhds.mul (hsub.norm.pow 2) (a := (1 / 2 : ℝ))
    have h2 : Tendsto (fun n ↦ lamSeq n * R (xSeq n)) atTop (𝓝 0) := by
      simpa using hlamZero.mul (hR.continuousAt.tendsto.comp hxLim)
    simpa using h1.add h2
  have hrhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖y - F xUnder‖ ^ 2 + lamSeq n * R xUnder)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖y - F xUnder‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add (hlamZero.mul tendsto_const_nhds)
  linarith [le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hBound)]

/-- Asymptotic limit as `λ → 0⁺`: under `[FiniteDimensional ℝ E]`, `Continuous R`, and
`IsCoercive R`, there exists a minimal-`R` least-squares minimizer `xUnder` such that
`R (xLam lam) → R xUnder` along `𝓝[>] 0`. -/
theorem thm_monotonicity_of_R_tendsto_nhdsWithin_zero {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) {y : G}
    {xLam : ℝ → E}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam)) :
    ∃ xUnder : E, IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xUnder ∧
      IsMinOn R {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} xUnder ∧
      Tendsto (fun lam ↦ R (xLam lam)) (𝓝[>] 0) (𝓝 (R xUnder)) := by
  obtain ⟨xUnder, hxUnderLS, hxUnderR⟩ := exists_leastSquares_min_R F hR hCoerc y
  have hRle : ∀ lam > 0, R (xLam lam) ≤ R xUnder := fun lam hlam ↦ by
    have hle : tikhonovMapObj F R lam y (xLam lam) ≤ tikhonovMapObj F R lam y xUnder :=
      hmin lam hlam (mem_univ xUnder)
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have hLS : ‖y - F xUnder‖ ^ 2 ≤ ‖y - F (xLam lam)‖ ^ 2 := hxUnderLS (mem_univ (xLam lam))
    exact (mul_le_mul_iff_of_pos_left hlam).mp (by linarith)
  let S : Set ℝ := (fun lam ↦ R (xLam lam)) '' Set.Ioi 0
  have hSne : S.Nonempty := ⟨R (xLam 1), 1, zero_lt_one, rfl⟩
  have hSbdd : BddAbove S := ⟨R xUnder, by rintro _ ⟨lam, hlam, rfl⟩; exact hRle lam hlam⟩
  let L : ℝ := sSup S
  have htendL : Tendsto (fun lam ↦ R (xLam lam)) (𝓝[>] 0) (𝓝 L) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨_, ⟨lam₀, hlam₀Pos, rfl⟩, hrl⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self L hε)
    refine ⟨lam₀, hlam₀Pos, fun lam hlamPos hdist ↦ ?_⟩
    have hlamLt : lam < lam₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hlamPos] at hdist
    have h1 := (thm_monotonicity_of_R_antitone hmin).1 hlamPos hlam₀Pos hlamLt.le
    have h2 : R (xLam lam) ≤ L := le_csSup hSbdd ⟨lam, hlamPos, rfl⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hLe_eq : L = R xUnder := by
    refine le_antisymm (csSup_le hSne (by rintro _ ⟨lam, hlam, rfl⟩; exact hRle lam hlam)) ?_
    let lamSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hlamSeqPos : ∀ k : ℕ, 0 < lamSeq k := fun k ↦ by positivity
    obtain ⟨xLim, _, φ, hφ, hxLim⟩ := (isCompact_sublevel_of_continuous_isCoercive hR hCoerc
      (R xUnder)).tendsto_subseq fun k ↦ hRle (lamSeq k) (hlamSeqPos k)
    have hlamZero : Tendsto (fun n ↦ lamSeq (φ n)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hlamφ : Tendsto (fun n ↦ lamSeq (φ n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlamZero, Filter.Eventually.of_forall fun n ↦ hlamSeqPos (φ n)⟩
    have hReqL : R xLim = L :=
      tendsto_nhds_unique (hR.continuousAt.tendsto.comp hxLim) (htendL.comp hlamφ)
    have hBound : ∀ n : ℕ, (1 / 2 : ℝ) * ‖y - F (xLam (lamSeq (φ n)))‖ ^ 2 +
        lamSeq (φ n) * R (xLam (lamSeq (φ n))) ≤
        (1 / 2 : ℝ) * ‖y - F xUnder‖ ^ 2 + lamSeq (φ n) * R xUnder := fun n ↦ by
      have hle : tikhonovMapObj F R (lamSeq (φ n)) y (xLam (lamSeq (φ n))) ≤
          tikhonovMapObj F R (lamSeq (φ n)) y xUnder :=
        hmin (lamSeq (φ n)) (hlamSeqPos (φ n)) (mem_univ xUnder)
      rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle; exact hle
    rw [← hReqL]
    exact hxUnderR fun z hz ↦
      (tendsto_tikhonovMapObj_subseq_misfit hR y hlamZero hxLim hBound).trans (hxUnderLS hz)
  rw [hLe_eq] at htendL
  exact ⟨xUnder, hxUnderLS, hxUnderR, htendL⟩

/-- Combined `λ → 0⁺` regularizer and data-misfit limit (`the:monotonicity-of-R`(3) proof,
`glow_3rd_clean.tex:633`): as `lam → 0⁺`, `R (xLam lam) → R xUnder` and
`‖y - F (xLam lam)‖ ^ 2 → ‖y - F xUnder‖ ^ 2` where `xUnder` is a minimal-`R` global least-squares
minimizer. -/
theorem thm_monotonicity_of_R_tendsto_misfit_nhdsWithin_zero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) (hCoerc : IsCoercive R) {y : G} {xLam : ℝ → E}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam)) :
    ∃ xUnder : E, IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xUnder ∧
      IsMinOn R {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} xUnder ∧
      Tendsto (fun lam ↦ R (xLam lam)) (𝓝[>] 0) (𝓝 (R xUnder)) ∧
      Tendsto (fun lam ↦ ‖y - F (xLam lam)‖ ^ 2) (𝓝[>] 0) (𝓝 (‖y - F xUnder‖ ^ 2)) := by
  obtain ⟨xUnder, hxUnderLS, hxUnderR, htendR⟩ :=
    thm_monotonicity_of_R_tendsto_nhdsWithin_zero hR hCoerc hmin
  obtain ⟨xBar, hxBar⟩ := exists_isMinOn_univ_of_continuous_isCoercive hR hCoerc
  refine ⟨xUnder, hxUnderLS, hxUnderR, htendR, ?_⟩
  have hlo : ∀ᶠ lam : ℝ in 𝓝[>] 0, ‖y - F xUnder‖ ^ 2 ≤ ‖y - F (xLam lam)‖ ^ 2 :=
    Filter.Eventually.of_forall fun lam ↦ hxUnderLS (mem_univ (xLam lam))
  have hhi : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      ‖y - F (xLam lam)‖ ^ 2 ≤ ‖y - F xUnder‖ ^ 2 + 2 * lam * (R xUnder - R xBar) := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hPos : 0 < lam := hlam
    have hle : tikhonovMapObj F R lam y (xLam lam) ≤ tikhonovMapObj F R lam y xUnder :=
      hmin lam hPos (mem_univ xUnder)
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have hRlb : R xBar ≤ R (xLam lam) := hxBar (mem_univ (xLam lam))
    have hmul : lam * R xBar ≤ lam * R (xLam lam) := mul_le_mul_of_nonneg_left hRlb hPos.le
    linarith
  have hrhs : Tendsto (fun lam : ℝ ↦ ‖y - F xUnder‖ ^ 2 + 2 * lam * (R xUnder - R xBar))
      (𝓝[>] 0) (𝓝 (‖y - F xUnder‖ ^ 2)) := by
    have hid0 : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hid0).mul tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs hlo hhi

end MonotonicityOfR

end Papers.arxiv_2409_16564
