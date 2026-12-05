module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import Papers.arxiv_2401_17334.Asymptotics

import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Semiparametric Efficiency Bound and Optimality of the Sieve MLE (Theorem 2)

Formalizes Theorem 2 (`\label{th:bound}`) of Medovikov, Panchenko, and Prokhorov
(`arXiv:2401.17334v1`) under standard Lean axioms across three complementary efficiency
formulations: Severini–Tripathi parametric submodel supremum, variance and Loewner lower bounds
for regular linear influence functions with exact attainment by the sieve MLE, and Hájek–Le Cam
LAN convolution lower bounds.

## Main declarations

* `Papers.«arxiv-2401.17334».semiparametric_efficiency_bound_submodel_le`,
  `Papers.«arxiv-2401.17334».semiparametric_efficiency_bound_submodel`: one-dimensional submodel
  Fisher information lower bound and supremum identity attaining `‖rieszScoreRep lam‖²`.
* `Papers.«arxiv-2401.17334».semiparametric_efficiency_bound_linear_estimators`,
  `Papers.«arxiv-2401.17334».smle_attains_semiparametric_efficiency_bound`: directional variance and
  Loewner covariance lower bound for unbiased linear influence functions, together with attainment
  by the sieve MLE under Assumptions A1–A4.
* `Papers.«arxiv-2401.17334».hajek_submodel_lower_bound_1d`,
  `Papers.«arxiv-2401.17334».hajek_lower_bound_on_submodel`: Hájek–Le Cam LAN convolution and
  covariance lower bounds along regular 1-dimensional and `p`-dimensional least-favorable
  submodels.

## Source correspondence

* `sieve_v2.tex` (`arXiv:2401.17334v1`, Section 2.2, lines 512–516, Theorem `\label{th:bound}`):
  semiparametric efficiency bound `‖ν*‖² = lam' (E[S_β S_β'])⁻¹ lam` and attainment by `βHat`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

section EfficiencyBound
variable {m p : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
  {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
  {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}

private lemma dotProduct_invInfo_eq_fisherNorm_sq
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (lam : EuclideanSpace ℝ (Fin p)) :
    lam.ofLp ⬝ᵥ (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.mulVec lam.ofLp =
      fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 := by
  rw [fisherNorm_rieszScoreRep_sq hA3 lam, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, dotProduct_comm]; rfl

private lemma coeFn_sum_smul_lp {𝒳 I : Type*} [MeasurableSpace 𝒳] {P₀ : Measure 𝒳} [Fintype I]
    (a : I → ℝ) (ψ : I → Lp ℝ 2 P₀) :
    ((∑ q : I, a q • ψ q : Lp ℝ 2 P₀) : 𝒳 → ℝ) =ᵐ[P₀] fun y ↦ ∑ q : I, a q * ψ q y := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P₀] with y hy; simpa using hy
  | insert q s hqs ih =>
    filter_upwards [Lp.coeFn_add (a q • ψ q) (∑ r ∈ s, a r • ψ r),
      Lp.coeFn_smul (a q) (ψ q), ih] with y ha hs hih
    simp_rw [Finset.sum_insert hqs]; rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hih]

private lemma variance_inner_eq_dotProduct_covMatrix
    {M : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure M] (hM_lp : MemLp id 2 M)
    (lam : EuclideanSpace ℝ (Fin p)) :
    lam.ofLp ⬝ᵥ (TauCeti.covMatrix M).mulVec lam.ofLp =
      Var[fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪lam, z⟫_ℝ; M] := by
  have hm : AEMeasurable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪lam, z⟫_ℝ) M :=
    (continuous_const.inner continuous_id).measurable.aemeasurable
  rw [← covariance_self hm, ← covarianceBilin_apply_eq_cov hM_lp,
    TauCeti.covarianceBilin_eq_covMatrix M hM_lp lam lam,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]; rfl

/-- One-dimensional Severini–Tripathi submodel efficiency inequality: along any tangent direction
`(ν_β, ξ_γ)` with `linearParamFunctional lam ν_β = 1`, the submodel Fisher information is strictly
positive and its reciprocal is bounded above by `‖rieszScoreRep lam‖²`. -/
theorem semiparametric_efficiency_bound_submodel_le (hA3 : AssumptionA3 f β₀ c₀ hf_mem)
    (lam ν_β : EuclideanSpace ℝ (Fin p)) {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)}
    (hξ : ξ_γ ∈ copulaNuisanceSpace f β₀ c₀) (h1 : linearParamFunctional lam ν_β = 1) :
    0 < fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2 ∧
      (fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2)⁻¹ ≤
        fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 := by
  let ν := combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ; let νs := rieszScoreRep f β₀ c₀ hf_mem lam
  have hinner : ⟪ν, νs⟫_ℝ = 1 := by
    rw [← fisherInner_apply f β₀ c₀, fisherInner_combinedScoreLp_rieszScoreRep hA3 lam ν_β hξ, h1]
  have hcs : (1 : ℝ) ≤ ‖ν‖ * ‖νs‖ := by simpa [hinner] using abs_real_inner_le_norm ν νs
  have hν_pos : 0 < fisherNorm f β₀ c₀ ν ^ 2 := by
    rw [fisherNorm_apply]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
      rw [h, norm_zero, zero_mul] at hcs; linarith)
  refine ⟨hν_pos, ?_⟩
  rw [inv_le_iff_one_le_mul₀' hν_pos, fisherNorm_apply, fisherNorm_apply, ← mul_pow]
  nlinarith [hcs, norm_nonneg ν, norm_nonneg νs]

/-- **Theorem 2(a) (`\label{th:bound}`, Severini–Tripathi submodel supremum)**: for `lam ≠ 0`,
`sup { (‖ν‖²)⁻¹ | ξ_γ ∈ copulaNuisanceSpace, linearParamFunctional lam ν_β = 1 } = ‖ν*‖²`. -/
theorem semiparametric_efficiency_bound_submodel (hA3 : AssumptionA3 f β₀ c₀ hf_mem)
    {lam : EuclideanSpace ℝ (Fin p)} (hlam : lam ≠ 0) :
    sSup {v : ℝ | ∃ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)),
        ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ ∧ combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ ≠ 0 ∧
        linearParamFunctional lam ν_β = 1 ∧
        v = (fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2)⁻¹} =
      fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 := by
  let B : ℝ := fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2
  have hB_pos : 0 < B := by
    have hpos := (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3).inv.dotProduct_mulVec_pos
      (fun h ↦ hlam (by ext q; exact congrFun h q))
    rwa [star_trivial, dotProduct_invInfo_eq_fisherNorm_sq hA3 lam] at hpos
  let ν_star := (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam
  let ξ_star := - ∑ q : Fin p, ν_star.ofLp q •
    (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q)
  have hcomb_eq : combinedScoreLp f β₀ c₀ hf_mem (B⁻¹ • ν_star) (B⁻¹ • ξ_star) =
      B⁻¹ • rieszScoreRep f β₀ c₀ hf_mem lam := by
    rw [rieszScoreRep_eq_combinedScoreLp f β₀ c₀ hf_mem lam, combinedScoreLp_apply,
      combinedScoreLp_apply, smul_add, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [ν_star, PiLp.smul_apply, smul_eq_mul, smul_smul]
  have hB_mem : B ∈ {v : ℝ | ∃ (ν_β : EuclideanSpace ℝ (Fin p))
      (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)), ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ ∧
      combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ ≠ 0 ∧ linearParamFunctional lam ν_β = 1 ∧
      v = (fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2)⁻¹} := by
    refine ⟨B⁻¹ • ν_star, B⁻¹ • ξ_star, (copulaNuisanceSpace f β₀ c₀).smul_mem _
      ((copulaNuisanceSpace f β₀ c₀).neg_mem (Submodule.sum_mem _ fun _ _ ↦
        Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))), ?_, ?_, ?_⟩
    · rw [hcomb_eq]; exact smul_ne_zero (inv_ne_zero hB_pos.ne') fun hz ↦ by
        dsimp only [B] at hB_pos
        rw [hz, fisherNorm_apply, norm_zero, zero_pow two_ne_zero] at hB_pos
        exact lt_irrefl 0 hB_pos
    · rw [linearParamFunctional_apply, real_inner_smul_right,
        ← fisherNorm_rieszScoreRep_sq hA3 lam, inv_mul_cancel₀ hB_pos.ne']
    · rw [hcomb_eq, fisherNorm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le),
        mul_pow, ← fisherNorm_apply]; dsimp only [B]; field_simp [hB_pos.ne']
  exact le_antisymm (csSup_le ⟨B, hB_mem⟩ fun v ⟨ν_β, ξ_γ, hξ, _, h1, hv⟩ ↦
      hv ▸ (semiparametric_efficiency_bound_submodel_le hA3 lam ν_β hξ h1).2)
    (le_csSup ⟨B, fun _ ⟨ν_β, ξ_γ, hξ, _, h1, hv⟩ ↦
      hv ▸ (semiparametric_efficiency_bound_submodel_le hA3 lam ν_β hξ h1).2⟩ hB_mem)

/-- **Theorem 2(b) (`\label{th:bound}`, Variance and Loewner bound for linear estimators)**: any
square-integrable, zero-mean, locally unbiased influence function `ψ` has directional variance at
least `‖rieszScoreRep lam‖²` and covariance dominating `(efficientFisherInfo)⁻¹`. -/
theorem semiparametric_efficiency_bound_linear_estimators (hA3 : AssumptionA3 f β₀ c₀ hf_mem)
    [IsProbabilityMeasure (jointMeasure f β₀ c₀)] {ψ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin p)}
    (hψ_mem : MemLp ψ 2 (jointMeasure f β₀ c₀))
    (hψ_mean : ∫ y, ψ y ∂jointMeasure f β₀ c₀ = 0)
    (hψ_unbiased : ∀ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)),
      ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ → ∀ q : Fin p,
      ⟪((EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' hψ_mem).toLp (fun y ↦ (ψ y).ofLp q),
        combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ⟫_ℝ = ν_β.ofLp q) :
    (∀ lam : EuclideanSpace ℝ (Fin p),
      fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 ≤
        Var[fun y ↦ ⟪lam, ψ y⟫_ℝ; jointMeasure f β₀ c₀] ∧
      (Var[fun y ↦ ⟪lam, ψ y⟫_ℝ; jointMeasure f β₀ c₀] =
          fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 ↔
        ((innerSL ℝ lam).comp_memLp' hψ_mem).toLp (fun y ↦ ⟪lam, ψ y⟫_ℝ) =
          rieszScoreRep f β₀ c₀ hf_mem lam)) ∧
    (TauCeti.covMatrix ((jointMeasure f β₀ c₀).map ψ) -
      (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹).PosSemidef := by
  let P₀ := jointMeasure f β₀ c₀
  have hscalar : ∀ lam : EuclideanSpace ℝ (Fin p),
      fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 ≤
        Var[fun y ↦ ⟪lam, ψ y⟫_ℝ; P₀] ∧
      (Var[fun y ↦ ⟪lam, ψ y⟫_ℝ; P₀] =
          fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 ↔
        ((innerSL ℝ lam).comp_memLp' hψ_mem).toLp (fun y ↦ ⟪lam, ψ y⟫_ℝ) =
          rieszScoreRep f β₀ c₀ hf_mem lam) := fun lam ↦ by
    have hlam_mem : MemLp (fun y ↦ ⟪lam, ψ y⟫_ℝ) 2 P₀ := (innerSL ℝ lam).comp_memLp' hψ_mem
    have hcoord_mem : ∀ q : Fin p, MemLp (fun y ↦ (ψ y).ofLp q) 2 P₀ := fun q ↦
      (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' hψ_mem
    let ψ_lam_lp := hlam_mem.toLp (fun y ↦ ⟪lam, ψ y⟫_ℝ)
    let ψ_coord : Fin p → Lp ℝ 2 P₀ := fun q ↦ (hcoord_mem q).toLp (fun y ↦ (ψ y).ofLp q)
    have hψ_lam_eq : ψ_lam_lp = ∑ q : Fin p, lam.ofLp q • ψ_coord q := Lp.ext <| by
      filter_upwards [hlam_mem.coeFn_toLp, coeFn_sum_smul_lp (fun q ↦ lam.ofLp q) ψ_coord,
        ae_all_iff.mpr fun q ↦ (hcoord_mem q).coeFn_toLp] with y hy1 hy2 hy3
      rw [hy1, hy2, PiLp.inner_apply]; exact Finset.sum_congr rfl fun q _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, hy3 q, mul_comm]
    let νs := rieszScoreRep f β₀ c₀ hf_mem lam
    let ν_star := (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam
    let ξ_star := - ∑ q : Fin p, ν_star.ofLp q •
      (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q)
    have hinner_ψ : ⟪ψ_lam_lp, νs⟫_ℝ = ⟪νs, νs⟫_ℝ := by
      rw [hψ_lam_eq, sum_inner]
      have hlhs : ∑ q : Fin p, ⟪lam.ofLp q • ψ_coord q, νs⟫_ℝ = ⟪lam, ν_star⟫_ℝ := by
        simp_rw [real_inner_smul_left, show ∀ q : Fin p, ⟪ψ_coord q, νs⟫_ℝ = ν_star.ofLp q from
          fun q ↦ by
            dsimp only [νs, ψ_coord]; rw [rieszScoreRep_eq_combinedScoreLp f β₀ c₀ hf_mem lam]
            exact hψ_unbiased ν_star ξ_star ((copulaNuisanceSpace f β₀ c₀).neg_mem
              (Submodule.sum_mem _ fun _ _ ↦
                Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))) q,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hlhs, real_inner_self_eq_norm_sq, ← fisherNorm_apply,
        fisherNorm_rieszScoreRep_sq hA3 lam]
    have hpyth : ‖ψ_lam_lp‖ ^ 2 = ‖νs‖ ^ 2 + ‖ψ_lam_lp - νs‖ ^ 2 := by
      have horth : ⟪νs, ψ_lam_lp - νs⟫_ℝ = 0 := by
        rw [inner_sub_right]; linarith [hinner_ψ, real_inner_comm νs ψ_lam_lp]
      have hsum : ‖νs + (ψ_lam_lp - νs)‖ ^ 2 = ‖νs‖ ^ 2 + ‖ψ_lam_lp - νs‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      rwa [add_sub_cancel] at hsum
    have hvar_eq : Var[fun y ↦ ⟪lam, ψ y⟫_ℝ; P₀] = ‖ψ_lam_lp‖ ^ 2 := by
      have hm : ∫ y, ⟪lam, ψ y⟫_ℝ ∂P₀ = 0 := by
        simpa [hψ_mean] using (innerSL ℝ lam).integral_comp_comm (hψ_mem.integrable one_le_two)
      rw [variance_eq_sub hlam_mem, hm, zero_pow two_ne_zero, sub_zero,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hlam_mem.coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only [ψ_lam_lp]; rw [Pi.pow_apply, hy, RCLike.inner_apply, conj_trivial, sq]
    rw [hvar_eq, hpyth, fisherNorm_apply]
    refine ⟨le_add_of_nonneg_right (sq_nonneg _), ⟨fun heq ↦
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))), fun heq ↦ by
        change ψ_lam_lp = νs at heq
        rw [heq, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]⟩⟩
  refine ⟨hscalar, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((TauCeti.isHermitian_covMatrix (P₀.map ψ)).sub
      (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3).inv.isHermitian) fun x ↦ ?_⟩
  let lam : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hquad1 : star x ⬝ᵥ (TauCeti.covMatrix (P₀.map ψ)).mulVec x =
      Var[fun y ↦ ⟪lam, ψ y⟫_ℝ; P₀] := by
    rw [star_trivial]; change lam.ofLp ⬝ᵥ (TauCeti.covMatrix (P₀.map ψ)).mulVec lam.ofLp = _
    rw [variance_inner_eq_dotProduct_covMatrix
      ((memLp_map_measure_iff aestronglyMeasurable_id
        hψ_mem.aestronglyMeasurable.aemeasurable).mpr hψ_mem) lam]
    exact variance_map (continuous_const.inner continuous_id).measurable.aemeasurable
      hψ_mem.aestronglyMeasurable.aemeasurable
  rw [Matrix.sub_mulVec, dotProduct_sub, hquad1, star_trivial]
  change _ - lam.ofLp ⬝ᵥ (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.mulVec lam.ofLp ≥ 0
  rw [dotProduct_invInfo_eq_fisherNorm_sq hA3 lam]; exact sub_nonneg.mpr (hscalar lam).1

/-- **Theorem 2(b) attainment**: under A1–A4 (`m ≥ 1`), `efficientInfluenceFun` is unbiased and
achieves exact equality in the semiparametric variance and covariance matrix bounds, and `βHat`
converges in distribution to that optimal Gaussian law. -/
theorem smle_attains_semiparametric_efficiency_bound [NeZero m] {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {P : ∀ N, Measure (Ω N)}
    {Y : ∀ N, Fin N → Ω N → Fin m → ℝ} {βHat : ∀ N, Ω N → EuclideanSpace ℝ (Fin p)}
    {cHat : ∀ N, Ω N → (Fin m → ℝ) → ℝ} {δ : ℕ → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (hA4 : AssumptionA4 f β₀ c₀ hf_mem P Y βHat cHat δ) :
    let P₀ := jointMeasure f β₀ c₀
    let eif := efficientInfluenceFun f β₀ c₀ hf_mem
    MemLp eif 2 P₀ ∧ (∫ y, eif y ∂P₀ = 0) ∧
      (∀ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 P₀),
        ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ → ∀ q : Fin p,
        ⟪((EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp'
            (memLp_efficientInfluenceFun f β₀ c₀ hf_mem)).toLp (fun y ↦ (eif y).ofLp q),
          combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ⟫_ℝ = ν_β.ofLp q) ∧
      TauCeti.covMatrix (P₀.map eif) = (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ ∧
      (∀ lam : EuclideanSpace ℝ (Fin p),
        Var[fun y ↦ ⟪lam, eif y⟫_ℝ; P₀] =
          fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2) ∧
      (let _ : ∀ n : ℕ, IsProbabilityMeasure (P (n + 1)) := fun n ↦
          isProbabilityMeasure_of_assumptionA4 hA1 hA4 (Nat.succ_pos n);
        TendstoInDistribution (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) • (βHat (n + 1) ω - β₀))
          atTop id (fun n ↦ P (n + 1))
          (multivariateGaussian 0 (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹)) := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  have := isProbabilityMeasure_jointMeasure hf_marg hc₀_cop
  let P₀ := jointMeasure f β₀ c₀; let eif := efficientInfluenceFun f β₀ c₀ hf_mem
  have heif_mem := memLp_efficientInfluenceFun f β₀ c₀ hf_mem
  have hcoord_mem : ∀ q : Fin p, MemLp (fun y ↦ (eif y).ofLp q) 2 P₀ := fun q ↦
    (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' heif_mem
  have hunb : ∀ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 P₀),
      ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ → ∀ q : Fin p,
      ⟪(hcoord_mem q).toLp (fun y ↦ (eif y).ofLp q),
        combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ⟫_ℝ = ν_β.ofLp q := fun ν_β ξ_γ hξ q ↦ by
    let eq : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single q (1 : ℝ)
    have hcoord_lp : (hcoord_mem q).toLp (fun y ↦ (eif y).ofLp q) =
        rieszScoreRep f β₀ c₀ hf_mem eq := Lp.ext <| by
      filter_upwards [(hcoord_mem q).coeFn_toLp,
        inner_efficientInfluenceFun_ae_eq f β₀ c₀ hf_mem eq] with y hy1 hy2
      rw [hy1, ← hy2]; simp [eif, eq, PiLp.inner_apply, PiLp.single_apply, RCLike.inner_apply]
    rw [hcoord_lp, real_inner_comm, ← fisherInner_apply f β₀ c₀,
      fisherInner_combinedScoreLp_rieszScoreRep hA3 eq ν_β hξ, linearParamFunctional_apply,
      PiLp.inner_apply]; simp [eq, RCLike.inner_apply]
  have hvar : ∀ lam : EuclideanSpace ℝ (Fin p),
      Var[fun y ↦ ⟪lam, eif y⟫_ℝ; P₀] =
        fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 := fun lam ↦ by
    refine ((semiparametric_efficiency_bound_linear_estimators hA3 heif_mem
      (integral_efficientInfluenceFun_eq_zero hA1 hA2 hf_mem) hunb).1 lam).2.mpr (Lp.ext ?_)
    filter_upwards [((innerSL ℝ lam).comp_memLp' heif_mem).coeFn_toLp,
      inner_efficientInfluenceFun_ae_eq f β₀ c₀ hf_mem lam] with y hy1 hy2
    exact hy1.trans hy2
  exact ⟨heif_mem, integral_efficientInfluenceFun_eq_zero hA1 hA2 hf_mem, hunb,
    covMatrix_map_efficientInfluenceFun_eq_inv hA1 hA2 hA3, hvar,
    tendstoInDistribution_sqrt_mul_sub hA1 hA2 hA3 hA4
      (HasLaw.id (μ := multivariateGaussian 0 (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹))⟩

/-- **Theorem 2(c), 1D submodel Hájek–Le Cam bound**: on any regular 1-dimensional LAN parametric
submodel tangent to `(ν_β, ξ_γ)` with `linearParamFunctional lam ν_β = 1`, the limiting variance
of any locally regular estimator for `lam' β` is at least `‖combinedScoreLp ν_β ξ_γ‖⁻²`. -/
theorem hajek_submodel_lower_bound_1d {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {Q : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω' n)}
    [∀ n t, IsProbabilityMeasure (Q n t)] {r : ℕ → ℝ}
    {Δ : (n : ℕ) → Ω' n → EuclideanSpace ℝ (Fin 1)}
    {Λ : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Ω' n → ℝ}
    {ν_β : EuclideanSpace ℝ (Fin p)} {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)}
    {β_sub : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin p)}
    {T : (n : ℕ) → Ω' n → EuclideanSpace ℝ (Fin p)} {M : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure M] (hscore_ne : combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ ≠ 0)
    (hLAN : HasLAN atTop Q 0 r Δ Λ
      (Matrix.of fun _ _ : Fin 1 ↦
        fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2))
    (hβ_dir : ∀ h : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun n ↦ r n • (β_sub (0 + (r n)⁻¹ • h) - β_sub 0)) atTop
        (𝓝 ((Matrix.of fun q (_ : Fin 1) ↦ ν_β.ofLp q).toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop Q 0 r β_sub T M) (hM_lp : MemLp id 2 M)
    {lam : EuclideanSpace ℝ (Fin p)} (h1 : linearParamFunctional lam ν_β = 1) :
    (fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2)⁻¹ ≤
      Var[fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪lam, z⟫_ℝ; M] := by
  let info := fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2
  have hinfo_pos : 0 < info := by
    dsimp [info]; rw [fisherNorm_apply]; exact sq_pos_of_pos (norm_pos_iff.mpr hscore_ne)
  let I_sub : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ info
  have hI_sub : I_sub.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; rfl)
    fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      rw [show star x ⬝ᵥ I_sub.mulVec x = info * x 0 ^ 2 by
        simp [I_sub, dotProduct, Matrix.mulVec]; ring]
      exact mul_pos hinfo_pos (sq_pos_of_ne_zero hx0)
  let J : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun q _ ↦ ν_β.ofLp q
  obtain ⟨_, _, _, _, _, hpsd⟩ := hajek_covMatrix_lower_bound hLAN hI_sub hβ_dir hReg hM_lp
  have hquad := hpsd.dotProduct_mulVec_nonneg lam.ofLp
  have hinv_entry : I_sub⁻¹ 0 0 = info⁻¹ := by
    have hm : (I_sub⁻¹ * I_sub) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hI_sub.det_pos.ne')]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      I_sub, Matrix.of_apply, Matrix.one_apply_eq] at hm
    exact eq_inv_of_mul_eq_one_left hm
  have hdot : (∑ q : Fin p, lam.ofLp q * ν_β.ofLp q) = 1 := by
    simpa [linearParamFunctional_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h1
  have hJ_quad : lam.ofLp ⬝ᵥ (J * I_sub⁻¹ * J.transpose).mulVec lam.ofLp = info⁻¹ := by
    calc lam.ofLp ⬝ᵥ (J * I_sub⁻¹ * J.transpose).mulVec lam.ofLp
        = ∑ q : Fin p, ∑ r : Fin p,
            (lam.ofLp q * ν_β.ofLp q) * info⁻¹ * (lam.ofLp r * ν_β.ofLp r) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, J, Matrix.of_apply,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply,
            hinv_entry, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = info⁻¹ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hdot, mul_one, one_mul]
  rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial,
    variance_inner_eq_dotProduct_covMatrix hM_lp lam, hJ_quad] at hquad
  linarith

/-- **Theorem 2(c) (`\label{th:bound}`, Hájek–Le Cam LAN bound on least-favorable submodels)**:
on any `p`-dimensional LAN submodel around `β₀` with Fisher information `efficientFisherInfo`,
every locally regular estimator has limiting law `(N(0, I⁻¹)).conv ν`, covariance dominating `I⁻¹`
in Loewner order, and directional variance at least `‖rieszScoreRep lam‖²`, attaining `N(0, I⁻¹)`
iff `ν = Measure.dirac 0`. -/
theorem hajek_lower_bound_on_submodel {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {Q : (n : ℕ) → EuclideanSpace ℝ (Fin p) → Measure (Ω' n)}
    [∀ n β, IsProbabilityMeasure (Q n β)] (hA3 : AssumptionA3 f β₀ c₀ hf_mem) {r : ℕ → ℝ}
    {Δ : (n : ℕ) → Ω' n → EuclideanSpace ℝ (Fin p)}
    {Λ : (n : ℕ) → EuclideanSpace ℝ (Fin p) → Ω' n → ℝ}
    {T : (n : ℕ) → Ω' n → EuclideanSpace ℝ (Fin p)} {M : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop Q β₀ r Δ Λ (efficientFisherInfo f β₀ c₀ hf_mem))
    (hReg : IsLocallyRegularEstimator atTop Q β₀ r id T M) (hM_lp : MemLp id 2 M) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin p)), IsProbabilityMeasure ν ∧
      M = (multivariateGaussian 0 (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹).conv ν ∧
      (TauCeti.covMatrix M - (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹).PosSemidef ∧
      (∀ lam : EuclideanSpace ℝ (Fin p),
        fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 ≤
          Var[fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪lam, z⟫_ℝ; M]) ∧
      (M = multivariateGaussian 0 (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ ↔
        ν = Measure.dirac 0) := by
  have hid_dir : ∀ h : EuclideanSpace ℝ (Fin p),
      Tendsto (fun n ↦ r n • (id (β₀ + (r n)⁻¹ • h) - id β₀)) atTop
        (𝓝 ((1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin h)) := fun h ↦
    tendsto_const_nhds.congr' (hLAN.eventually_pos.mono fun n hn ↦ by
      simp [add_sub_cancel_left, smul_inv_smul₀ hn.ne'])
  obtain ⟨ν, hν_prob, hconv, _, _, hpsd⟩ := hajek_covMatrix_lower_bound hLAN
    (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3) hid_dir hReg hM_lp
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hconv hpsd
  have hvar : ∀ lam : EuclideanSpace ℝ (Fin p),
      fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 ≤
        Var[fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪lam, z⟫_ℝ; M] := fun lam ↦ by
    have hquad := hpsd.dotProduct_mulVec_nonneg lam.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial,
      variance_inner_eq_dotProduct_covMatrix hM_lp lam,
      dotProduct_invInfo_eq_fisherNorm_sq hA3 lam] at hquad
    linarith
  exact ⟨ν, hν_prob, hconv, hpsd, hvar,
    hajek_efficiency_iff_dirac_zero (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ hconv⟩

end EfficiencyBound
end Papers.arxiv_2401_17334
end
