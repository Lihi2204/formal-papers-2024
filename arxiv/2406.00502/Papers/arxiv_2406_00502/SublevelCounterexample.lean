module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2406_00502.ConvexTransport
import Papers.arxiv_2406_00502.SemiFBEuler
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Sublevel Threshold Errata Counterexample for `thm:objKL`

This module constructs a 1D counterexample on $\mathcal{P}_2(\mathbb{R})$ demonstrating that
the unshifted sublevel condition $\mathcal{F}(\mu_0) < r_0$ (printed in `\label{thm:objKL}` of
`arXiv:2406.00502v3`) does not imply convergence when $\mathcal{F}^* < 0$: the shifted
sub-optimality gap condition $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$ is sharp and necessary.

## Main declarations

* `Papers.«arxiv-2406.00502».exists_counterexample_objKL_sublevel_threshold`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Section 4.3): `\label{assump:lojaciewicz}`,
  `\label{thm:objKL}`.

## Formalization notes

* In `\label{thm:objKL}` (`plain.tex`, line 430), the warm-start hypothesis is written as
  $\mathcal{F}(\mu_0) < r_0$ (matching the unshifted interval $r_0 \in (\mathcal{F}^*, +\infty]$ in
  `\label{assump:lojaciewicz}`, line 414), whereas the proof (`plain.tex`, line 1402) requires the
  sub-optimality gap condition $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$. When $\mathcal{F}^* < 0$,
  $\mathcal{F}(\mu_0) < r_0$ does not imply $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$, and
  `exists_counterexample_objKL_sublevel_threshold` exhibits a stationary non-global point satisfying
  both $\mathcal{F}^* < r_0$ and $\mathcal{F}(\mu_0) < r_0$ at which semi FB Euler stalls with
  constant sub-optimality gap $2$.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

private noncomputable def unitBallLaw1D : WSpace 1 :=
  let B : Set (EucSpace 1) := Metric.ball 0 1
  let μ₀ : Measure (EucSpace 1) := ((volume B)⁻¹) • (volume.restrict B)
  have hB_pos : 0 < (volume : Measure (EucSpace 1)) B :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hB_lt : (volume : Measure (EucSpace 1)) B < ∞ := measure_ball_lt_top
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hB_pos.ne' hB_lt.ne
  TauCeti.WassersteinSpace.mk ⟨μ₀, hprob⟩ <| by
    change TauCeti.HasFiniteMoment 2 μ₀
    have hmem : MemLp id 2 μ₀ := by
      refine (memLp_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
      have hae : ∀ᵐ x ∂μ₀, x ∈ B := by
        rw [ae_iff, show {x : EucSpace 1 | x ∉ B} = Bᶜ from rfl]
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl,
          Set.compl_inter_self, measure_empty, mul_zero]
      filter_upwards [hae] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hx.le
    have h0 := (TauCeti.hasFiniteMoment_map_iff_memLp_edist (μ := μ₀)
      measurable_id.aemeasurable 0).2
      ((memLp_congr_eNorm hmem.aestronglyMeasurable
        (measurable_edist_left.comp measurable_id).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hmem)
    rwa [Measure.map_id] at h0

private lemma wMeasure_unitBallLaw1D :
    wMeasure unitBallLaw1D =
      (((volume : Measure (EucSpace 1)) (Metric.ball 0 1))⁻¹) •
        (volume.restrict (Metric.ball 0 1)) := by
  unfold unitBallLaw1D
  exact (wMeasure_mk _ _).trans rfl

private lemma isAbsCont_unitBallLaw1D : IsAbsCont unitBallLaw1D := by
  rw [isAbsCont_iff, wMeasure_unitBallLaw1D]
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    measure_mono_null Set.inter_subset_left hs0, mul_zero]

private lemma integral_inner_unitBallLaw1D (m : EucSpace 1) :
    ∫ x, ⟪x, m⟫ ∂(wMeasure unitBallLaw1D) = 0 := by
  set B : Set (EucSpace 1) := Metric.ball 0 1
  have hneg_mp : MeasurePreserving (LinearIsometryEquiv.neg ℝ : EucSpace 1 ≃ₗᵢ[ℝ] EucSpace 1)
      volume volume := LinearIsometryEquiv.measurePreserving _
  have hneg_B : (fun x : EucSpace 1 ↦ -x) ⁻¹' B = B := by ext x; simp [B, Metric.mem_ball]
  have hmap_eq : (wMeasure unitBallLaw1D).map (fun x ↦ -x) = wMeasure unitBallLaw1D := by
    rw [wMeasure_unitBallLaw1D]
    ext s hs
    rw [Measure.map_apply measurable_neg hs, smul_apply, smul_apply,
      Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
    congr 1
    have hpre : (fun x : EucSpace 1 ↦ -x) ⁻¹' (s ∩ B) = ((fun x ↦ -x) ⁻¹' s) ∩ B := by
      rw [Set.preimage_inter, hneg_B]
    rw [← hpre]
    exact hneg_mp.measure_preimage (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
  have hint : ∫ x, ⟪x, m⟫ ∂(wMeasure unitBallLaw1D) = -∫ x, ⟪x, m⟫ ∂(wMeasure unitBallLaw1D) := by
    conv_lhs => rw [← hmap_eq]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop), ← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [inner_neg_left])
  linarith

private lemma wSecondMoment_unitBallLaw1D_le_one : wSecondMoment unitBallLaw1D ≤ 1 := by
  rw [wSecondMoment_def]
  set B : Set (EucSpace 1) := Metric.ball 0 1
  have hae : ∀ᵐ x ∂(wMeasure unitBallLaw1D), x ∈ B := by
    rw [wMeasure_unitBallLaw1D, ae_iff, show {x : EucSpace 1 | x ∉ B} = Bᶜ from rfl,
      smul_apply, smul_eq_mul, Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl]
    simp
  calc ∫ x, ‖x‖ ^ 2 ∂(wMeasure unitBallLaw1D)
      ≤ ∫ _, (1 : ℝ) ∂(wMeasure unitBallLaw1D) := by
        refine integral_mono_ae (integrable_norm_sq_wMeasure _) (integrable_const 1) ?_
        filter_upwards [hae] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        nlinarith [norm_nonneg x]
    _ = 1 := by simp

private noncomputable def shiftUnitBallLaw (m : EucSpace 1) : WSpace 1 :=
  pushforwardWSpace unitBallLaw1D (fun x ↦ x + m)
    (measurable_id.add measurable_const).aemeasurable
    ((memLp_id_wMeasure unitBallLaw1D).add (memLp_const m))

private lemma wMeasure_shiftUnitBallLaw (m : EucSpace 1) :
    wMeasure (shiftUnitBallLaw m) = (wMeasure unitBallLaw1D).map (fun x ↦ x + m) :=
  wMeasure_pushforwardWSpace unitBallLaw1D (fun x ↦ x + m) _ _

private lemma shiftUnitBallLaw_zero : shiftUnitBallLaw 0 = unitBallLaw1D := by
  apply wMeasure_injective
  rw [wMeasure_shiftUnitBallLaw]
  simp

private lemma isAbsCont_shiftUnitBallLaw (m : EucSpace 1) : IsAbsCont (shiftUnitBallLaw m) := by
  have hquad : HasQuadraticGrowth (fun x : EucSpace 1 ↦ ⟪m, x⟫) :=
    hasQuadraticGrowth_iff.2 ⟨‖m‖ + 1, by positivity, fun x ↦ by
      nlinarith [abs_real_inner_le_norm m x, sq_nonneg (‖x‖ - 1 / 2), norm_nonneg m]⟩
  have hsel : IsMeasurableSelector (fun x : EucSpace 1 ↦ ⟪m, x⟫) (fun _ ↦ m) :=
    isMeasurableSelector_iff.2 ⟨isSubgradSelector_iff.2 fun x ↦ mem_convexSubdiff_iff.2 fun y ↦ by
      rw [inner_sub_right]; linarith, measurable_const⟩
  have heq : shiftUnitBallLaw m = forwardStep (fun _ ↦ m) 1 unitBallLaw1D := by
    apply wMeasure_injective
    rw [wMeasure_shiftUnitBallLaw, wMeasure_forwardStep_eq_map hquad hsel 1]
    simp only [one_smul]
  rw [heq]
  exact isAbsCont_forwardStep hquad hsel zero_le_one isAbsCont_unitBallLaw1D

private lemma wSecondMoment_shiftUnitBallLaw (m : EucSpace 1) :
    wSecondMoment (shiftUnitBallLaw m) = wSecondMoment unitBallLaw1D + ‖m‖ ^ 2 := by
  have hint_map : ∫ x : EucSpace 1, ‖x‖ ^ 2 ∂((wMeasure unitBallLaw1D).map (fun x ↦ x + m)) =
      ∫ x, ‖x + m‖ ^ 2 ∂(wMeasure unitBallLaw1D) :=
    integral_map (measurable_id.add measurable_const).aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable
  rw [wSecondMoment_def, wSecondMoment_def, wMeasure_shiftUnitBallLaw, hint_map]
  have hpt : (fun x : EucSpace 1 ↦ ‖x + m‖ ^ 2) =
      fun x ↦ (‖x‖ ^ 2 + 2 * ⟪x, m⟫) + ‖m‖ ^ 2 := by
    ext x; rw [norm_add_sq_real, add_assoc]
  have hint_in : Integrable (fun x : EucSpace 1 ↦ 2 * ⟪x, m⟫) (wMeasure unitBallLaw1D) := by
    refine ((integrable_norm_sq_wMeasure unitBallLaw1D).add (integrable_const (‖m‖ ^ 2))).mono'
      (by fun_prop) (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have habs : |2 * ⟪x, m⟫| ≤ 2 * (‖x‖ * ‖m‖) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x m) (by norm_num)
    nlinarith [sq_nonneg (‖x‖ - ‖m‖), norm_nonneg x, norm_nonneg m]
  have h1 := integral_add ((integrable_norm_sq_wMeasure unitBallLaw1D).add hint_in)
    (integrable_const (‖m‖ ^ 2))
  have h2 := integral_add (integrable_norm_sq_wMeasure unitBallLaw1D) hint_in
  simp only [Pi.add_apply] at h1 h2
  rw [hpt, h1, h2, integral_const_mul, integral_inner_unitBallLaw1D m, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]

private lemma continuous_shiftUnitBallLaw : Continuous shiftUnitBallLaw := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun m₁ m₂ ↦ ?_).continuous
  simp only [NNReal.coe_one, one_mul]
  let F : EucSpace 1 → EucSpace 1 × EucSpace 1 := fun x ↦ (x + m₁, x + m₂)
  have hF : Measurable F :=
    (measurable_id.add measurable_const).prodMk (measurable_id.add measurable_const)
  have hcoup : TauCeti.IsCoupling ((wMeasure unitBallLaw1D).map F)
      ((shiftUnitBallLaw m₁ : ProbabilityMeasure (EucSpace 1)) : Measure (EucSpace 1))
      ((shiftUnitBallLaw m₂ : ProbabilityMeasure (EucSpace 1)) : Measure (EucSpace 1)) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hF, ← wMeasure_def,
        wMeasure_shiftUnitBallLaw]; rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hF, ← wMeasure_def,
        wMeasure_shiftUnitBallLaw]; rfl
  have hsq : dist (shiftUnitBallLaw m₁) (shiftUnitBallLaw m₂) ^ 2 ≤ dist m₁ m₂ ^ 2 := by
    calc dist (shiftUnitBallLaw m₁) (shiftUnitBallLaw m₂) ^ 2
        ≤ ∫ w, ‖w.1 - w.2‖ ^ 2 ∂((wMeasure unitBallLaw1D).map F) :=
          TauCeti.WassersteinSpace.dist_sq_le_integral hcoup
      _ = ∫ x, ‖(x + m₁) - (x + m₂)‖ ^ 2 ∂(wMeasure unitBallLaw1D) :=
          integral_map hF.aemeasurable (by fun_prop)
      _ = dist m₁ m₂ ^ 2 := by simp [dist_eq_norm]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at hsqrt

private lemma optimalTransportMap_shiftUnitBallLaw_ae {ν : WSpace 1} (hν : IsAbsCont ν)
    (m : EucSpace 1) :
    optimalTransportMap ν (shiftUnitBallLaw m) =ᵐ[wMeasure ν]
      fun x ↦ optimalTransportMap ν unitBallLaw1D x + m := by
  obtain ⟨u₀, hconv, -, hbot, hdiff, hK, -, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := (volume : Measure (EucSpace 1)))
      (isAbsCont_iff.1 hν) (by simpa only [← wMeasure_def] using
        TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν unitBallLaw1D)
  set T₀ : EucSpace 1 → EucSpace 1 := gradient fun x ↦ (u₀ x).toReal
  have hsub₀ : ∀ᵐ x ∂(wMeasure ν),
      T₀ x ∈ TauCeti.subdifferential (innerₗ (EucSpace 1)) u₀ x := by
    filter_upwards [hdiff] with x hx
    exact TauCeti.gradient_toReal_mem_subdifferential hconv hbot hx.1.self_of_nhds hx.2
  have hT₀_ae : T₀ =ᵐ[wMeasure ν] optimalTransportMap ν unitBallLaw1D :=
    hν.optimalTransportMap_ae_eq_of_ae_mem_subdifferential hK.toHasLaw ⟨u₀, hsub₀⟩
  have hTm_law : ProbabilityTheory.HasLaw (fun x ↦ T₀ x + m)
      (wMeasure (shiftUnitBallLaw m)) (wMeasure ν) := by
    refine ⟨((TauCeti.measurable_gradient _).add measurable_const).aemeasurable, ?_⟩
    have hcomp : ((fun x ↦ x + m) ∘ T₀) = fun x ↦ T₀ x + m := rfl
    have hmap2 : ((wMeasure ν).map T₀).map (fun x ↦ x + m) =
        (wMeasure ν).map ((fun x ↦ x + m) ∘ T₀) :=
      Measure.map_map (measurable_id.add measurable_const) (TauCeti.measurable_gradient _)
    rw [wMeasure_shiftUnitBallLaw, ← hK.toHasLaw.map_eq, hmap2, hcomp]
  have hTm_ae : (fun x ↦ T₀ x + m) =ᵐ[wMeasure ν] optimalTransportMap ν (shiftUnitBallLaw m) := by
    refine hν.optimalTransportMap_ae_eq_of_ae_mem_subdifferential hTm_law
      ⟨fun z ↦ u₀ z + ((innerₗ (EucSpace 1) z m + 0 : ℝ) : EReal), ?_⟩
    filter_upwards [hsub₀] with x hx
    exact (TauCeti.mem_subdifferential_add_affine_iff (innerₗ (EucSpace 1)) m 0).2
      (by simpa using hx)
  filter_upwards [hTm_ae.symm, hT₀_ae] with x hx1 hx2
  rw [hx1, hx2]

private lemma gradient_half_norm_sq {d : ℕ} :
    gradient (fun x : EucSpace d ↦ ‖x‖ ^ 2 / 2) = id := by
  ext x : 1
  have hf : HasFDerivAt (fun z : EucSpace d ↦ ‖z‖ ^ 2 / 2)
      (InnerProductSpace.toDual ℝ (EucSpace d) x) x := by
    have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    convert h1 using 1
    · ext z; simp [div_eq_inv_mul]
    · ext v; simp [real_inner_comm x v]; ring
  exact (hasGradientAt_iff_hasFDerivAt.2 hf).gradient

/-- Counterexample showing that the unshifted sublevel hypothesis $\mathcal{F}(\mu_0) < r_0$ (with
$r_0 > \mathcal{F}^*$) in `assump:lojaciewicz` and `thm:objKL` does not imply objective convergence
when $\mathcal{F}^* < 0$: on $\mathcal{P}_2(\mathbb{R})$, there exist $G, H, \mathscr{H},
\varphi^* < 0$, and semi FB Euler iterates $\mu_n \equiv \mu_0 \in
\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ satisfying `MainProblemAssumptions`,
`HasUniformlyBoundedHessian H 1`, `SatisfiesWassersteinLojasiewicz` with $r_0 = 1$, $c = \sqrt{2}$,
$\theta = 0$, $\varphi^* < r_0$, and $\mathcal{F}(\mu_0) < r_0$, while
$\mathcal{F}(\mu_n) - \varphi^* = 2$ for all $n \in \mathbb{N}$. -/
theorem exists_counterexample_objKL_sublevel_threshold :
    ∃ (G H : EucSpace 1 → ℝ) (ℋ : WSpace 1 → EReal) (φ_star : ℝ) (μ ν : ℕ → WSpace 1),
      MainProblemAssumptions G H ℋ 1 ∧
        HasUniformlyBoundedHessian H 1 ∧
        SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star 1 (Real.sqrt 2) 0 ∧
        (φ_star : EReal) < 1 ∧
        dcObjective G H ℋ (μ 0) < 1 ∧
        IsAbsCont (μ 0) ∧
        IsSemiFBEulerSeq G H ℋ (gradient H) (1 / 2) μ ν ∧
        ∀ n : ℕ, (dcObjective G H ℋ (μ n)).toReal - φ_star = 2 := by
  classical
  let G : EucSpace 1 → ℝ := fun _ ↦ -5
  let H : EucSpace 1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let C : Set (WSpace 1) := shiftUnitBallLaw '' Metric.closedBall 0 2
  let ℋ : WSpace 1 → EReal := fun σ ↦ if σ ∈ C then 0 else ⊤
  set V₀ := wSecondMoment unitBallLaw1D
  have hV₀_nn : 0 ≤ V₀ := wSecondMoment_nonneg unitBallLaw1D
  have hV₀_le1 : V₀ ≤ 1 := wSecondMoment_unitBallLaw1D_le_one
  let φ_star : ℝ := -7 - V₀ / 2
  let μ : ℕ → WSpace 1 := fun _ ↦ unitBallLaw1D
  let ν₀ : WSpace 1 := forwardStep (gradient H) (1 / 2) unitBallLaw1D
  let ν : ℕ → WSpace 1 := fun _ ↦ ν₀
  have hC_compact : IsCompact C :=
    (isCompact_closedBall (0 : EucSpace 1) 2).image continuous_shiftUnitBallLaw
  have hC_closed : IsClosed C := hC_compact.isClosed
  have hρ0_mem : unitBallLaw1D ∈ C :=
    ⟨0, Metric.mem_closedBall_self (by norm_num), shiftUnitBallLaw_zero⟩
  have hgradH : gradient H = id := gradient_half_norm_sq
  have hH_hess : HasUniformlyBoundedHessian H 1 := by
    refine hasUniformlyBoundedHessian_iff.2
      ⟨(contDiff_norm_sq (𝕜 := ℝ) (E := EucSpace 1)).div_const 2, zero_le_one, fun x ↦ ?_⟩
    rw [hgradH]
    simp
  have hG_quad : HasQuadraticGrowth G :=
    hasQuadraticGrowth_iff.2 ⟨5, by norm_num, fun x ↦ by
      simp only [G]
      have hsq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      rw [abs_of_neg (by norm_num : (-5 : ℝ) < 0)]
      linarith⟩
  have hℋ_lsc : LowerSemicontinuous ℋ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    by_cases ha0 : a < 0
    · convert isOpen_univ using 1
      ext σ; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, ℋ]
      split_ifs <;> [exact ha0; exact lt_top_iff_ne_top.2 (ne_of_lt (ha0.trans EReal.zero_lt_top))]
    · push Not at ha0
      by_cases hatop : a = ⊤
      · subst hatop; convert isOpen_empty using 1; ext σ; simp
      · convert hC_closed.isOpen_compl using 1
        ext σ; simp only [mem_preimage, mem_Ioi, mem_compl_iff, ℋ]
        split_ifs with hσ
        · simp [not_lt.2 ha0, hσ]
        · simp [hσ, lt_top_iff_ne_top.2 hatop]
  have hℋ_ggc : IsConvexAlongGeneralizedGeodesics ℋ := by
    rw [isConvexAlongGeneralizedGeodesics_def]
    intro σ₁ σ₂ ρ hρ t ht
    by_cases h1 : σ₁ ∈ C
    · by_cases h2 : σ₂ ∈ C
      · obtain ⟨m₁, hm₁, rfl⟩ := h1
        obtain ⟨m₂, hm₂, rfl⟩ := h2
        have hmt : t • m₁ + (1 - t) • m₂ ∈ Metric.closedBall (0 : EucSpace 1) 2 :=
          convex_closedBall 0 2 hm₁ hm₂ ht.1 (sub_nonneg.2 ht.2) (by ring)
        have hae : (fun x ↦ t • optimalTransportMap ρ (shiftUnitBallLaw m₁) x +
            (1 - t) • optimalTransportMap ρ (shiftUnitBallLaw m₂) x) =ᵐ[wMeasure ρ]
            fun x ↦ optimalTransportMap ρ unitBallLaw1D x + (t • m₁ + (1 - t) • m₂) := by
          filter_upwards [optimalTransportMap_shiftUnitBallLaw_ae hρ m₁,
            optimalTransportMap_shiftUnitBallLaw_ae hρ m₂] with x hx1 hx2
          rw [hx1, hx2]
          have h1t : t • optimalTransportMap ρ unitBallLaw1D x +
              (1 - t) • optimalTransportMap ρ unitBallLaw1D x =
              optimalTransportMap ρ unitBallLaw1D x := by
            rw [← add_smul]; ring_nf; exact one_smul _ _
          calc t • (optimalTransportMap ρ unitBallLaw1D x + m₁) +
                (1 - t) • (optimalTransportMap ρ unitBallLaw1D x + m₂)
              = (t • optimalTransportMap ρ unitBallLaw1D x +
                  (1 - t) • optimalTransportMap ρ unitBallLaw1D x) +
                  (t • m₁ + (1 - t) • m₂) := by module
            _ = optimalTransportMap ρ unitBallLaw1D x + (t • m₁ + (1 - t) • m₂) := by rw [h1t]
        have hmem_C : pushforwardWSpace ρ
            (fun x ↦ t • optimalTransportMap ρ (shiftUnitBallLaw m₁) x +
              (1 - t) • optimalTransportMap ρ (shiftUnitBallLaw m₂) x)
            (measurable_smul_optimalTransportMap_add ρ _ _ t).aemeasurable
            (hρ.memLp_smul_optimalTransportMap_add _ _ t) ∈ C := by
          refine ⟨t • m₁ + (1 - t) • m₂, hmt, ?_⟩
          apply wMeasure_injective
          have hcomp : ((fun x ↦ x + (t • m₁ + (1 - t) • m₂)) ∘
              optimalTransportMap ρ unitBallLaw1D) =
              fun x ↦ optimalTransportMap ρ unitBallLaw1D x + (t • m₁ + (1 - t) • m₂) := rfl
          have hmap2 : ((wMeasure ρ).map (optimalTransportMap ρ unitBallLaw1D)).map
              (fun x ↦ x + (t • m₁ + (1 - t) • m₂)) =
              (wMeasure ρ).map ((fun x ↦ x + (t • m₁ + (1 - t) • m₂)) ∘
                optimalTransportMap ρ unitBallLaw1D) :=
            Measure.map_map (measurable_id.add measurable_const)
              (measurable_optimalTransportMap _ _)
          have hgoal_eq : wMeasure (shiftUnitBallLaw (t • m₁ + (1 - t) • m₂)) =
              (wMeasure ρ).map ((fun x ↦ x + (t • m₁ + (1 - t) • m₂)) ∘
                optimalTransportMap ρ unitBallLaw1D) := by
            rw [wMeasure_shiftUnitBallLaw, ← hρ.map_optimalTransportMap unitBallLaw1D, hmap2]
          rw [wMeasure_pushforwardWSpace]
          exact hgoal_eq.symm ▸ (Measure.map_congr hae).symm
        have hc1 : shiftUnitBallLaw m₁ ∈ C := ⟨m₁, hm₁, rfl⟩
        have hc2 : shiftUnitBallLaw m₂ ∈ C := ⟨m₂, hm₂, rfl⟩
        simp [ℋ, hmem_C, hc1, hc2]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · have hpush : pushforwardWSpace ρ
              (fun x ↦ (1 : ℝ) • optimalTransportMap ρ σ₁ x +
                (1 - 1) • optimalTransportMap ρ σ₂ x)
              (measurable_smul_optimalTransportMap_add ρ σ₁ σ₂ 1).aemeasurable
              (hρ.memLp_smul_optimalTransportMap_add σ₁ σ₂ 1) = σ₁ := by
            apply wMeasure_injective; simp [wMeasure_pushforwardWSpace, hρ.map_optimalTransportMap]
          rw [hpush]; simp [ℋ, h1, h2]
        · have htop : ((1 - t : ℝ) : EReal) * ℋ σ₂ = ⊤ := by
            simp only [ℋ, h2, ↓reduceIte]
            exact EReal.coe_mul_top_of_pos (sub_pos.2 ht1)
          have hbot : (t : EReal) * ℋ σ₁ = 0 := by simp [ℋ, h1]
          rw [hbot, htop, zero_add]; exact le_top
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have hpush : pushforwardWSpace ρ
            (fun x ↦ (0 : ℝ) • optimalTransportMap ρ σ₁ x +
              (1 - 0) • optimalTransportMap ρ σ₂ x)
            (measurable_smul_optimalTransportMap_add ρ σ₁ σ₂ 0).aemeasurable
            (hρ.memLp_smul_optimalTransportMap_add σ₁ σ₂ 0) = σ₂ := by
          apply wMeasure_injective; simp [wMeasure_pushforwardWSpace, hρ.map_optimalTransportMap]
        rw [hpush]; simp [ℋ, h1]
      · have htop : (t : EReal) * ℋ σ₁ = ⊤ := by simp [ℋ, h1, EReal.coe_mul_top_of_pos ht0]
        have hnb : ((1 - t : ℝ) : EReal) * ℋ σ₂ ≠ ⊥ := by
          by_cases h2 : σ₂ ∈ C
          · simp [ℋ, h2]
          · simp only [ℋ, h2, ↓reduceIte]
            intro hbot'
            rcases (EReal.mul_eq_bot _ _).1 hbot' with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
            · exact EReal.coe_ne_bot _ h'
            · exact absurd h' (by simp : (⊤ : EReal) ≠ ⊥)
            · exact EReal.coe_ne_top _ h'
            · have hlt : (1 - t : ℝ) < 0 := by
                change ((1 - t : ℝ) : EReal) < ((0 : ℝ) : EReal) at h'
                exact EReal.coe_lt_coe_iff.1 h'
              linarith [ht.2]
        rw [htop, EReal.top_add_of_ne_bot hnb]; exact le_top
  have hconv_H : ConvexOn ℝ Set.univ H := by
    have hconv_sq : ConvexOn ℝ Set.univ (fun x : EucSpace 1 ↦ ‖x‖ ^ 2) := by
      have hsc : StrongConvexOn Set.univ 2 (fun x : EucSpace 1 ↦ ‖x‖ ^ 2) := by
        rw [strongConvexOn_iff_convex]
        convert convexOn_const (0 : ℝ) convex_univ using 2 with x
        ring
      exact hsc.convexOn fun _ ↦ by positivity
    exact (hconv_sq.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun x _ ↦ by simp [H]; ring
  have hMain : MainProblemAssumptions G H ℋ 1 := by
    refine
      { bddBelow_objective := ⟨-8, fun σ ↦ ?_⟩
        convex_G := convexOn_const (-5) convex_univ
        convex_H := hconv_H
        quadGrowth_G := hG_quad
        quadGrowth_H := hH_hess.hasQuadraticGrowth
        proper_reg := isProperFunctional_iff.2 ⟨fun σ ↦ by dsimp [ℋ]; split_ifs <;> simp,
          ⟨unitBallLaw1D, by simp [mem_effDom_iff, ℋ, hρ0_mem]⟩⟩
        lsc_reg := hℋ_lsc
        genGeoConvex_reg := hℋ_ggc
        dom_subset_absCont := fun σ hσ ↦ by
          simp only [mem_effDom_iff, ℋ] at hσ
          split_ifs at hσ with hC
          · obtain ⟨m, -, rfl⟩ := hC; exact isAbsCont_shiftUnitBallLaw m
          · exact absurd rfl hσ.ne
        eta0_pos := zero_lt_one
        jko_nonempty := fun η hη ρ ↦ ?_ }
    · by_cases hσ : σ ∈ C
      · obtain ⟨m, hm, rfl⟩ := hσ
        have hm_norm : ‖m‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hm
        have hintG : Integrable G (wMeasure (shiftUnitBallLaw m)) := integrable_const (-5)
        have hintH : Integrable H (wMeasure (shiftUnitBallLaw m)) :=
          (integrable_norm_sq_wMeasure _).div_const 2
        rw [dcObjective_def,
          potentialFunctional_of_integrable (V := fun x ↦ G x - H x) (hintG.sub hintH),
          integral_sub hintG hintH]
        have hG_int : ∫ x, G x ∂(wMeasure (shiftUnitBallLaw m)) = -5 := by simp [G]
        have hH_int : ∫ x, H x ∂(wMeasure (shiftUnitBallLaw m)) = (V₀ + ‖m‖ ^ 2) / 2 := by
          dsimp only [H]
          rw [integral_div, ← wSecondMoment_def, wSecondMoment_shiftUnitBallLaw]
        have hC' : shiftUnitBallLaw m ∈ C := ⟨m, hm, rfl⟩
        simp only [ℋ, hC', ↓reduceIte, add_zero, hG_int, hH_int, EReal.coe_le_coe_iff]
        nlinarith [norm_nonneg m]
      · have hintGH : Integrable (fun x ↦ G x - H x) (wMeasure σ) :=
          (integrable_const (-5)).sub ((integrable_norm_sq_wMeasure σ).div_const 2)
        rw [dcObjective_def, potentialFunctional_of_integrable hintGH]
        simp [ℋ, hσ]
    · have hcont_pen : ContinuousOn (fun σ : WSpace 1 ↦ dist ρ σ ^ 2 / (2 * η)) C :=
        (((continuous_const.dist continuous_id).pow 2).div_const (2 * η)).continuousOn
      obtain ⟨σ_min, hσ_C, hmin⟩ := hC_compact.exists_isMinOn ⟨unitBallLaw1D, hρ0_mem⟩ hcont_pen
      refine ⟨σ_min, (mem_jko_iff_forall_le hη.1).2 fun σ ↦ ?_⟩
      have hG_val : ∀ τ : WSpace 1, potentialFunctional G τ = ((-5 : ℝ) : EReal) := fun τ ↦ by
        rw [potentialFunctional_of_integrable (integrable_const (-5))]; simp
      rw [hG_val σ_min, hG_val σ]
      by_cases hσ : σ ∈ C
      · simp only [ℋ, hσ_C, hσ, ↓reduceIte, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [isMinOn_iff.1 hmin σ hσ]
      · simp [ℋ, hσ]
  have hdc_shift : ∀ m ∈ Metric.closedBall (0 : EucSpace 1) 2,
      dcObjective G H ℋ (shiftUnitBallLaw m) = ((-5 - V₀ / 2 - ‖m‖ ^ 2 / 2 : ℝ) : EReal) := by
    intro m hm
    have hc : shiftUnitBallLaw m ∈ C := ⟨m, hm, rfl⟩
    rw [hMain.dcObjective_eq]
    have hG_i : ∫ x, G x ∂(wMeasure (shiftUnitBallLaw m)) = -5 := by simp [G]
    have hH_i : ∫ x, H x ∂(wMeasure (shiftUnitBallLaw m)) = (V₀ + ‖m‖ ^ 2) / 2 := by
      dsimp only [H]; rw [integral_div, ← wSecondMoment_def, wSecondMoment_shiftUnitBallLaw]
    simp only [ℋ, hc, ↓reduceIte, add_zero, hG_i, hH_i]
    congr 1; ring
  have hKL : SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star 1 (Real.sqrt 2) 0 := by
    refine satisfiesWassersteinLojasiewicz_iff.2
      ⟨⟨?_, ?_⟩, EReal.coe_pos.2 zero_lt_one, ⟨le_rfl, zero_lt_one⟩, Real.sqrt_pos.2 zero_lt_two,
        fun σ hσ_gap ↦ ?_⟩
    · rintro _ ⟨σ, rfl⟩
      by_cases hσ : σ ∈ C
      · obtain ⟨m, hm, rfl⟩ := hσ
        have hm_le : ‖m‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hm
        rw [hdc_shift m hm, EReal.coe_le_coe_iff]
        dsimp only [φ_star]
        nlinarith [norm_nonneg m]
      · rw [hMain.dcObjective_eq]
        simp only [ℋ, hσ, ↓reduceIte,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot (∫ x, G x ∂wMeasure σ - ∫ x, H x ∂wMeasure σ))]
        exact le_top
    · intro b hb
      let e₁ : EucSpace 1 := EuclideanSpace.single 0 2
      have he₁_norm : ‖e₁‖ = 2 := by simp [e₁, PiLp.norm_single]
      have he₁_mem : e₁ ∈ Metric.closedBall (0 : EucSpace 1) 2 := by
        simp [Metric.mem_closedBall, he₁_norm]
      have hval := hb ⟨shiftUnitBallLaw e₁, rfl⟩
      rw [hdc_shift e₁ he₁_mem, he₁_norm] at hval
      convert hval using 1
      dsimp only [φ_star]; congr 1; ring
    · by_cases hσ : σ ∈ C
      · obtain ⟨m, hm, rfl⟩ := hσ
        have hm_le : ‖m‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hm
        rw [hdc_shift m hm] at hσ_gap ⊢
        rw [← EReal.coe_sub] at hσ_gap
        have hgap_lt1 : (-5 - V₀ / 2 - ‖m‖ ^ 2 / 2) - φ_star < 1 :=
          EReal.coe_lt_coe_iff.1 hσ_gap
        have hgap_eq : (-5 - V₀ / 2 - ‖m‖ ^ 2 / 2) - φ_star = 2 - ‖m‖ ^ 2 / 2 := by
          dsimp only [φ_star]; ring
        simp only [EReal.toReal_coe, hgap_eq]
        rcases eq_or_lt_of_le hm_le with hm_eq2 | hm_lt2
        · rw [hm_eq2]; norm_num
        · have hm_sq_gt2 : 2 < ‖m‖ ^ 2 := by linarith
          have hm_gt_sqrt2 : Real.sqrt 2 < ‖m‖ := by
            have := Real.sqrt_lt_sqrt (by norm_num) hm_sq_gt2
            rwa [Real.sqrt_sq (norm_nonneg m)] at this
          have hm_pos : 0 < ‖m‖ := (Real.sqrt_pos.2 zero_lt_two).trans hm_gt_sqrt2
          have hm_ne0 : m ≠ 0 := norm_ne_zero_iff.1 hm_pos.ne'
          have hpos_gap : 0 < 2 - ‖m‖ ^ 2 / 2 := by nlinarith
          rw [zeroZeroPow_of_pos hpos_gap, Real.rpow_zero, mul_one, frechetSubdiffEDistZero_def]
          refine le_iInf₂ fun ξ hξ ↦ ?_
          set v : EucSpace 1 := ‖m‖⁻¹ • m
          have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hm_ne0
          have hmv : ⟪m, v⟫ = ‖m‖ := by
            simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hm_pos.ne']
          have hinner_bound : ∀ ε > 0,
              ∫ y, ⟪ξ y, v⟫ ∂(wMeasure (shiftUnitBallLaw m)) - ε ≤ -‖m‖ := by
            intro ε hε
            obtain ⟨δ, hδ, hnhds⟩ := Metric.eventually_nhds_iff.1
              ((mem_frechetSubdiff_iff.1 hξ).2.2 ε hε)
            set t := min (δ / 2) ((2 - ‖m‖) / 2)
            have ht_pos : 0 < t := lt_min (half_pos hδ) (by linarith)
            have hmt_norm : ‖m + t • v‖ = ‖m‖ + t := by
              have hcol : m + t • v = (‖m‖ + t) • v := by
                dsimp only [v]
                rw [add_smul, smul_smul, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
              rw [hcol, norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
            have hmt_ball : m + t • v ∈ Metric.closedBall (0 : EucSpace 1) 2 := by
              rw [Metric.mem_closedBall, dist_zero_right, hmt_norm]
              have ht2 : t ≤ (2 - ‖m‖) / 2 := min_le_right _ _
              linarith
            set σ_t := shiftUnitBallLaw (m + t • v)
            let T_t : EucSpace 1 → EucSpace 1 := fun y ↦ y + t • v
            have hT_meas : Measurable T_t := measurable_id.add measurable_const
            have hLaw_t : ProbabilityTheory.HasLaw T_t (wMeasure σ_t)
                (wMeasure (shiftUnitBallLaw m)) := by
              refine ⟨hT_meas.aemeasurable, ?_⟩
              have hcomp : (T_t ∘ fun x ↦ x + m) = fun x ↦ x + (m + t • v) := by
                ext x; dsimp only [Function.comp_apply, T_t]; abel
              have hmap2 : ((wMeasure unitBallLaw1D).map (fun x ↦ x + m)).map T_t =
                  (wMeasure unitBallLaw1D).map (T_t ∘ fun x ↦ x + m) :=
                Measure.map_map hT_meas (measurable_id.add measurable_const)
              rw [wMeasure_shiftUnitBallLaw, wMeasure_shiftUnitBallLaw, hmap2, hcomp]
            set γ_t := TauCeti.graphPlan T_t (wMeasure (shiftUnitBallLaw m))
            have : MeasurableEq (EucSpace 1) := ⟨isClosed_diagonal.measurableSet⟩
            have hγ_coup : TauCeti.IsCoupling γ_t (wMeasure (shiftUnitBallLaw m)) (wMeasure σ_t) :=
              TauCeti.isCoupling_graphPlan hLaw_t
            have hγ_opt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ_t
                (wMeasure (shiftUnitBallLaw m)) (wMeasure σ_t) := by
              refine TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
                (hγ_coup.isOptimalCoupling_of_ae_mem_subdifferential
                  (memLp_id_wMeasure _) (memLp_id_wMeasure _)
                  (u := fun z ↦ ((‖z‖ ^ 2 / 2 + ⟪t • v, z⟫ : ℝ) : EReal)) ?_)
              filter_upwards [TauCeti.ae_snd_eq_graphPlan hT_meas.aemeasurable] with z hz
              rw [hz, TauCeti.mem_subdifferential_coe_iff]
              intro y
              rw [innerₗ_apply_apply]
              have hsq : 0 ≤ ‖y - z.1‖ ^ 2 := sq_nonneg _
              rw [norm_sub_sq_real] at hsq
              dsimp only [T_t]
              rw [inner_add_right, real_inner_smul_right, inner_sub_left y z.1 z.1,
                real_inner_self_eq_norm_sq, inner_sub_left y z.1 v]
              have h1 : ⟪z.1, z.1⟫ = ‖z.1‖ ^ 2 := real_inner_self_eq_norm_sq z.1
              have h2 : ⟪z.1, y⟫ = ⟪y, z.1⟫ := real_inner_comm y z.1
              have h3 : ⟪v, y⟫ = ⟪y, v⟫ := real_inner_comm y v
              have h4 : ⟪v, z.1⟫ = ⟪z.1, v⟫ := real_inner_comm z.1 v
              have h5 : ⟪t • v, z.1⟫ = t * ⟪v, z.1⟫ := real_inner_smul_left v z.1 t
              have h6 : ⟪t • v, y⟫ = t * ⟪v, y⟫ := real_inner_smul_left v y t
              rw [h5, h6, h3, h4]
              linarith
            have hdist_t : dist (shiftUnitBallLaw m) σ_t = t := by
              have hγ_opt' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ_t
                  ((shiftUnitBallLaw m : ProbabilityMeasure (EucSpace 1)) : Measure (EucSpace 1))
                  ((σ_t : ProbabilityMeasure (EucSpace 1)) : Measure (EucSpace 1)) := by
                simpa only [← wMeasure_def] using hγ_opt
              have hsq := TauCeti.WassersteinSpace.dist_sq_eq_integral hγ_opt'
              have hint_g : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ_t =
                  ∫ y, ‖y - T_t y‖ ^ 2 ∂(wMeasure (shiftUnitBallLaw m)) :=
                TauCeti.integral_graphPlan hT_meas.aemeasurable (by fun_prop)
              rw [hint_g] at hsq
              have hpt : (fun y : EucSpace 1 ↦ ‖y - T_t y‖ ^ 2) = fun _ ↦ t ^ 2 := by
                ext y; dsimp only [T_t]
                rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le,
                  hv_norm, mul_one]
              rw [hpt, integral_const, probReal_univ, one_smul] at hsq
              have hrt := congrArg Real.sqrt hsq
              rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq ht_pos.le] at hrt
            have hlt_δ : dist σ_t (shiftUnitBallLaw m) < δ := by
              rw [dist_comm, hdist_t]
              exact (min_le_left _ _).trans_lt (half_lt_self hδ)
            have hsub_ineq := hnhds hlt_δ γ_t hγ_opt
            have hm_in : AEStronglyMeasurable
                (fun z : EucSpace 1 × EucSpace 1 ↦ ⟪ξ z.1, z.2 - z.1⟫) γ_t :=
              ((Lp.aestronglyMeasurable ξ).comp_measurePreserving
                hγ_coup.measurePreserving_fst).inner (by fun_prop)
            have hint_γ : ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ_t =
                t * ∫ y, ⟪ξ y, v⟫ ∂(wMeasure (shiftUnitBallLaw m)) := by
              rw [TauCeti.integral_graphPlan hT_meas.aemeasurable hm_in, ← integral_const_mul]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only [T_t]
              rw [add_sub_cancel_left, real_inner_smul_right]
            rw [hdc_shift m hm, hdc_shift (m + t • v) hmt_ball, hmt_norm, hdist_t, hint_γ,
              ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_ineq
            have hmul_t : t * (∫ y, ⟪ξ y, v⟫ ∂(wMeasure (shiftUnitBallLaw m)) - ε) ≤
                t * (-‖m‖ - t / 2) := by linarith
            have hdiv_t := le_of_mul_le_mul_left hmul_t ht_pos
            linarith
          have hinner_le : ∫ y, ⟪ξ y, v⟫ ∂(wMeasure (shiftUnitBallLaw m)) ≤ -‖m‖ := by
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            linarith [hinner_bound ε hε]
          set cv : Lp (EucSpace 1) 2 (wMeasure (shiftUnitBallLaw m)) :=
            (memLp_const (-v)).toLp (fun _ ↦ -v)
          have hcv_norm : ‖cv‖ = 1 := by
            have hsq : ‖cv‖ ^ 2 = 1 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              have hcongr : ∫ y, ⟪cv y, cv y⟫ ∂(wMeasure (shiftUnitBallLaw m)) =
                  ∫ _, ‖-v‖ ^ 2 ∂(wMeasure (shiftUnitBallLaw m)) := by
                refine integral_congr_ae ?_
                filter_upwards [MemLp.coeFn_toLp (memLp_const (-v))] with y hy
                rw [hy, real_inner_self_eq_norm_sq]
              rw [hcongr, norm_neg, hv_norm, one_pow, integral_const, probReal_univ, one_smul]
            have hrt := congrArg Real.sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg cv), Real.sqrt_one] at hrt
          have hξ_cv : ‖m‖ ≤ ⟪ξ, cv⟫ := by
            rw [L2.inner_def]
            have hcongr : ∫ y, ⟪ξ y, cv y⟫ ∂(wMeasure (shiftUnitBallLaw m)) =
                -∫ y, ⟪ξ y, v⟫ ∂(wMeasure (shiftUnitBallLaw m)) := by
              rw [← integral_neg]
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp (memLp_const (-v))] with y hy
              change ⟪ξ y, cv y⟫ = -⟪ξ y, v⟫
              rw [hy, inner_neg_right]
            rw [hcongr]
            linarith
          have hnorm_ge : Real.sqrt 2 ≤ ‖ξ‖ := by
            calc Real.sqrt 2 ≤ ‖m‖ := hm_gt_sqrt2.le
              _ ≤ ⟪ξ, cv⟫ := hξ_cv
              _ ≤ ‖ξ‖ * ‖cv‖ := real_inner_le_norm ξ cv
              _ = ‖ξ‖ := by rw [hcv_norm, mul_one]
          have hnorm_nnreal : (Real.sqrt 2).toNNReal ≤ ‖ξ‖₊ :=
            Real.toNNReal_le_iff_le_coe.2 hnorm_ge
          calc (ENNReal.ofReal (Real.sqrt 2)) = (Real.sqrt 2).toNNReal := rfl
            _ ≤ (‖ξ‖₊ : ℝ≥0∞) := ENNReal.coe_le_coe.2 hnorm_nnreal
      · rw [hMain.dcObjective_eq] at hσ_gap
        simp only [ℋ, hσ, ↓reduceIte,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot (∫ x, G x ∂wMeasure σ - ∫ x, H x ∂wMeasure σ)),
          EReal.top_sub_coe] at hσ_gap
        exact absurd hσ_gap not_top_lt
  have hseq_fixed : IsSemiFBEulerSeq G H ℋ (gradient H) (1 / 2) μ ν := by
    have hsel_grad : IsMeasurableSelector H (gradient H) := by
      rw [hgradH]
      exact isMeasurableSelector_iff.2 ⟨isSubgradSelector_iff.2 fun x ↦ mem_convexSubdiff_iff.2
        fun y ↦ by
          dsimp only [H, id_eq]
          have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
          rw [norm_sub_sq_real] at hsq
          have h1 : ⟪x, y - x⟫ = ⟪x, y⟫ - ‖x‖ ^ 2 := by
            rw [inner_sub_right, real_inner_self_eq_norm_sq x]
          have h2 : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm x y
          linarith,
        measurable_id⟩
    refine isSemiFBEulerSeq_iff.2 ⟨(isMeasurableSelector_iff.1 hsel_grad).1,
      fun _ ↦ wMeasure_forwardStep_eq_map hH_hess.hasQuadraticGrowth hsel_grad (1 / 2) _,
      fun n ↦ ?_⟩
    rw [(mem_jko_iff_forall_le (by norm_num : (0 : ℝ) < 1 / 2))]
    intro σ
    have hG_val : ∀ τ : WSpace 1, potentialFunctional G τ = ((-5 : ℝ) : EReal) := fun τ ↦ by
      rw [potentialFunctional_of_integrable (integrable_const (-5))]; simp
    rw [hG_val (μ (n + 1)), hG_val σ]
    by_cases hσ : σ ∈ C
    · obtain ⟨m, hm, rfl⟩ := hσ
      have hm_C : shiftUnitBallLaw m ∈ C := ⟨m, hm, rfl⟩
      simp only [μ, ℋ, hρ0_mem, hm_C, ↓reduceIte, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hν₀_map : wMeasure ν₀ = (wMeasure unitBallLaw1D).map (fun x ↦ (3 / 2 : ℝ) • x) := by
        dsimp only [ν₀]
        rw [wMeasure_forwardStep_eq_map hH_hess.hasQuadraticGrowth hsel_grad (1 / 2), hgradH]
        congr 1; ext x i; dsimp only [id_eq]; simp; ring
      have hdist_m : ∀ m' : EucSpace 1,
          dist ν₀ (shiftUnitBallLaw m') ^ 2 = (1 / 4 : ℝ) * V₀ + ‖m'‖ ^ 2 := by
        intro m'
        let T_inv : EucSpace 1 → EucSpace 1 := fun y ↦ (2 / 3 : ℝ) • y + m'
        have hT_meas : Measurable T_inv :=
          (measurable_id.const_smul (2 / 3 : ℝ)).add measurable_const
        have hLaw : ProbabilityTheory.HasLaw T_inv
            (wMeasure (shiftUnitBallLaw m')) (wMeasure ν₀) := by
          refine ⟨hT_meas.aemeasurable, ?_⟩
          have hcomp : (T_inv ∘ fun x ↦ (3 / 2 : ℝ) • x) = fun x ↦ x + m' := by
            ext x i; dsimp only [Function.comp_apply, T_inv]; simp; ring
          have hmap2 : ((wMeasure unitBallLaw1D).map (fun x ↦ (3 / 2 : ℝ) • x)).map T_inv =
              (wMeasure unitBallLaw1D).map (T_inv ∘ fun x ↦ (3 / 2 : ℝ) • x) :=
            Measure.map_map hT_meas (measurable_id.const_smul (3 / 2 : ℝ))
          rw [hν₀_map, wMeasure_shiftUnitBallLaw, hmap2, hcomp]
        set γ' := TauCeti.graphPlan T_inv (wMeasure ν₀)
        have : MeasurableEq (EucSpace 1) := ⟨isClosed_diagonal.measurableSet⟩
        have hγ'_coup : TauCeti.IsCoupling γ' (wMeasure ν₀) (wMeasure (shiftUnitBallLaw m')) :=
          TauCeti.isCoupling_graphPlan hLaw
        have hγ'_opt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ'
            ((ν₀ : ProbabilityMeasure (EucSpace 1)) : Measure (EucSpace 1))
            ((shiftUnitBallLaw m' : ProbabilityMeasure (EucSpace 1)) : Measure (EucSpace 1)) := by
          rw [← wMeasure_def, ← wMeasure_def]
          refine TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
            (hγ'_coup.isOptimalCoupling_of_ae_mem_subdifferential
              (memLp_id_wMeasure _) (memLp_id_wMeasure _)
              (u := fun z ↦ (((1 / 3 : ℝ) * ‖z‖ ^ 2 + ⟪m', z⟫ : ℝ) : EReal)) ?_)
          filter_upwards [TauCeti.ae_snd_eq_graphPlan hT_meas.aemeasurable] with z hz
          rw [hz, TauCeti.mem_subdifferential_coe_iff]
          intro y
          rw [innerₗ_apply_apply]
          have hsq : 0 ≤ ‖y - z.1‖ ^ 2 := sq_nonneg _
          rw [norm_sub_sq_real] at hsq
          dsimp only [T_inv]
          rw [inner_add_right, real_inner_smul_right, inner_sub_left y z.1 z.1,
            real_inner_self_eq_norm_sq, inner_sub_left y z.1 m']
          linarith [real_inner_comm z.1 y, real_inner_comm m' y, real_inner_comm m' z.1]
        have hsq_int := TauCeti.WassersteinSpace.dist_sq_eq_integral hγ'_opt
        have hint_g : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ' = ∫ y, ‖y - T_inv y‖ ^ 2 ∂(wMeasure ν₀) :=
          TauCeti.integral_graphPlan hT_meas.aemeasurable (by fun_prop)
        have hint_map2 : ∫ y, ‖y - T_inv y‖ ^ 2 ∂((wMeasure unitBallLaw1D).map
              (fun x ↦ (3 / 2 : ℝ) • x)) =
            ∫ x, ‖(3 / 2 : ℝ) • x - T_inv ((3 / 2 : ℝ) • x)‖ ^ 2 ∂(wMeasure unitBallLaw1D) :=
          integral_map (measurable_id.const_smul (3 / 2 : ℝ)).aemeasurable
            (((continuous_id.sub
              ((continuous_id.const_smul (2 / 3 : ℝ)).add continuous_const)).norm.pow
              2).aestronglyMeasurable)
        rw [hint_g, hν₀_map, hint_map2] at hsq_int
        rw [hsq_int]
        have hpt : (fun x : EucSpace 1 ↦ ‖(3 / 2 : ℝ) • x - T_inv ((3 / 2 : ℝ) • x)‖ ^ 2) =
            fun x ↦ ((1 / 4 : ℝ) * ‖x‖ ^ 2 - ⟪x, m'⟫) + ‖m'‖ ^ 2 := by
          ext x
          have hsub : (3 / 2 : ℝ) • x - T_inv ((3 / 2 : ℝ) • x) = (1 / 2 : ℝ) • x - m' := by
            ext i; dsimp only [T_inv]; simp; ring
          rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
            mul_pow, real_inner_smul_left]
          ring
        have hint_in : Integrable (fun x : EucSpace 1 ↦ ⟪x, m'⟫) (wMeasure unitBallLaw1D) := by
          refine ((integrable_norm_sq_wMeasure unitBallLaw1D).add
            (integrable_const (‖m'‖ ^ 2))).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
          simp only [Pi.add_apply, Real.norm_eq_abs]
          have habs : |⟪x, m'⟫| ≤ ‖x‖ * ‖m'‖ := abs_real_inner_le_norm x m'
          nlinarith [sq_nonneg (‖x‖ - ‖m'‖), norm_nonneg x, norm_nonneg m']
        have h1 := integral_add
          (((integrable_norm_sq_wMeasure unitBallLaw1D).const_mul (1 / 4)).sub hint_in)
          (integrable_const (‖m'‖ ^ 2))
        have h2 := integral_sub
          ((integrable_norm_sq_wMeasure unitBallLaw1D).const_mul (1 / 4)) hint_in
        simp only [Pi.sub_apply] at h1 h2
        rw [hpt, h1, h2, integral_const_mul, integral_inner_unitBallLaw1D m', sub_zero,
          integral_const, probReal_univ, one_smul, ← wSecondMoment_def]
      have hd0 : dist ν₀ unitBallLaw1D ^ 2 = (1 / 4 : ℝ) * V₀ := by
        rw [← shiftUnitBallLaw_zero, hdist_m 0]; simp
      rw [hd0, hdist_m m]
      nlinarith [sq_nonneg ‖m‖]
    · simp only [μ, ℋ, hρ0_mem, hσ, ↓reduceIte, add_zero]
      rw [add_assoc, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hμ0_eq := shiftUnitBallLaw_zero ▸ hdc_shift 0 (Metric.mem_closedBall_self (by norm_num))
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at hμ0_eq
  refine ⟨G, H, ℋ, φ_star, μ, ν, hMain, hH_hess, hKL, ?_, ?_, isAbsCont_unitBallLaw1D,
    hseq_fixed, fun n ↦ ?_⟩
  · change (φ_star : EReal) < ((1 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; dsimp only [φ_star]; linarith
  · dsimp only [μ]; rw [hμ0_eq]
    change ((-5 - V₀ / 2 : ℝ) : EReal) < ((1 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; linarith
  · dsimp only [μ, φ_star]; rw [hμ0_eq, EReal.toReal_coe]; ring

end Papers.arxiv_2406_00502
