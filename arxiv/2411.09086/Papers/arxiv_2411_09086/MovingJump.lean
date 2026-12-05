module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Papers.arxiv_2411_09086.WeakStar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Sobolev $H^{-b}$ Weak* Solutions and Moving-Jump Residuals

Sobolev $H^{-b}$ ($b > 1/2$) weak* solutions via the continuous embedding $H^b(\mathbb{R})
\hookrightarrow C_0(\mathbb{R})$, together with the moving-jump Gelfand time-derivative, residual,
and total-variation formulas from Section 2 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized under
standard Lean axioms.

## Main declarations

* `realToComplexEuclidean`, `complexToRealEuclidean`, `sobolevToC0`, `sobolevToC0_ae_eq`,
  `sobolevToRealC0`.
* `vectorMeasureToSobolevDual`, `norm_vectorMeasureToSobolevDual_le`, `IsSobolevWeakStarSolution`,
  `IsBVWeakStarSolution.isSobolevWeakStarSolution`.
* `integral_sub_piecewiseFromLevels_timeVarying`, `hasGelfandTimeDeriv_piecewiseFromLevels`,
  `weakStarResidual_piecewiseFromLevels`.
* `variation_sum_dirac_le`, `variation_sum_dirac_of_injective`,
  `variation_weakStarResidual_piecewiseFromLevels_le`,
  `variation_weakStarResidual_piecewiseFromLevels`.

## Source correspondence

* Sobolev $H^{-b}$ weak* space (`\eqref{Hbspace}`): `sobolevToC0`, `sobolevToRealC0`,
  `vectorMeasureToSobolevDual`, `IsSobolevWeakStarSolution`,
  `IsBVWeakStarSolution.isSobolevWeakStarSolution`.
* Moving-jump residual identities and total variation (`\label{lem:res}`, `\eqref{pwcres}`,
  `\eqref{qfjump}`, `\eqref{pwcR}`): `integral_sub_piecewiseFromLevels_timeVarying`,
  `hasGelfandTimeDeriv_piecewiseFromLevels`, `weakStarResidual_piecewiseFromLevels`,
  `variation_weakStarResidual_piecewiseFromLevels_le`,
  `variation_weakStarResidual_piecewiseFromLevels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty BesselPotentialSpace

/-! ### 1. Sobolev $H^{-b}$ Weak* Solutions and the $b > 1/2$ Bridge -/

section SobolevWeakStar

/-- Coordinatewise real-to-complex embedding
`EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N)`. -/
noncomputable def realToComplexEuclidean (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin N ↦ (v.ofLp i : ℂ))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    1 fun v ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp))

@[simp]
theorem realToComplexEuclidean_apply (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (realToComplexEuclidean N v).ofLp i = (v.ofLp i : ℂ) := by
  rw [realToComplexEuclidean]; rfl

/-- Coordinatewise complex-to-real projection
`EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)`. -/
noncomputable def complexToRealEuclidean (N : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin N ↦ (z.ofLp i).re)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    1 fun z ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)

@[simp]
theorem complexToRealEuclidean_apply (N : ℕ) (z : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (complexToRealEuclidean N z).ofLp i = (z.ofLp i).re := by
  rw [complexToRealEuclidean]; rfl

private lemma exists_c0_rep_of_bessel {N : ℕ} {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N))) :
    ∃ g : C₀(ℝ, EuclideanSpace ℂ (Fin N)),
      ∃ u : Lp (EuclideanSpace ℂ (Fin N)) 2 (volume : Measure ℝ),
        (u : TemperedDistribution ℝ (EuclideanSpace ℂ (Fin N))) = ψ.toDistr ∧
        u =ᵐ[volume] g := by
  obtain ⟨u, hu⟩ :=
    TemperedDistribution.memSobolev_zero_iff.mp (ψ.memSobolev_toDistr.mono (by linarith))
  have hmem : TemperedDistribution.MemSobolev b 2
      (u : TemperedDistribution ℝ (EuclideanSpace ℂ (Fin N))) := hu ▸ ψ.memSobolev_toDistr
  obtain ⟨g, hg⟩ := hmem.exists_zeroAtInftyContinuousMap_ae_eq (by simp; linarith)
  exact ⟨g, u, hu.symm, hg⟩

private lemma c0_rep_unique_of_bessel {N : ℕ} {b : ℝ}
    {ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N))}
    {g₁ g₂ : C₀(ℝ, EuclideanSpace ℂ (Fin N))}
    {u₁ u₂ : Lp (EuclideanSpace ℂ (Fin N)) 2 (volume : Measure ℝ)}
    (hu₁ : (u₁ : TemperedDistribution ℝ (EuclideanSpace ℂ (Fin N))) = ψ.toDistr)
    (hu₂ : (u₂ : TemperedDistribution ℝ (EuclideanSpace ℂ (Fin N))) = ψ.toDistr)
    (hg₁ : u₁ =ᵐ[volume] g₁) (hg₂ : u₂ =ᵐ[volume] g₂) : g₁ = g₂ := by
  have hu_eq : u₁ = u₂ :=
    (LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot) <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, hu₁, hu₂]
  exact ZeroAtInftyContinuousMap.ext <| congrFun <|
    (Continuous.ae_eq_iff_eq (volume : Measure ℝ) g₁.continuous g₂.continuous).mp
      ((hu_eq ▸ hg₁).symm.trans hg₂)

private noncomputable def sobolevToC0Linear {N : ℕ} (b : ℝ) (hb : (1 : ℝ) / 2 < b) :
    H^{b}(ℝ, EuclideanSpace ℂ (Fin N)) →ₗ[ℂ] C₀(ℝ, EuclideanSpace ℂ (Fin N)) where
  toFun ψ := (exists_c0_rep_of_bessel hb ψ).choose
  map_add' ψ₁ ψ₂ := by
    obtain ⟨u₁, hu₁, hg₁⟩ := (exists_c0_rep_of_bessel hb ψ₁).choose_spec
    obtain ⟨u₂, hu₂, hg₂⟩ := (exists_c0_rep_of_bessel hb ψ₂).choose_spec
    obtain ⟨u₁₂, hu₁₂, hg₁₂⟩ := (exists_c0_rep_of_bessel hb (ψ₁ + ψ₂)).choose_spec
    refine c0_rep_unique_of_bessel (ψ := ψ₁ + ψ₂) (u₂ := u₁ + u₂) hu₁₂ ?_ hg₁₂ ?_
    · rw [Lp.toTemperedDistribution_add, hu₁, hu₂]; rfl
    · filter_upwards [Lp.coeFn_add u₁ u₂, hg₁, hg₂] with x hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c ψ := by
    obtain ⟨u, hu, hg⟩ := (exists_c0_rep_of_bessel hb ψ).choose_spec
    obtain ⟨cu, hcu, hcg⟩ := (exists_c0_rep_of_bessel hb (c • ψ)).choose_spec
    refine c0_rep_unique_of_bessel (ψ := c • ψ) (u₂ := c • u) hcu ?_ hcg ?_
    · rw [Lp.toTemperedDistribution_smul, hu]; rfl
    · filter_upwards [Lp.coeFn_smul c u, hg] with x hsm h1
      rw [hsm, Pi.smul_apply, h1]; rfl

private lemma exists_sobolevToC0_bound {N : ℕ} {b : ℝ} (hb : (1 : ℝ) / 2 < b) :
    ∃ C : ℝ, ∀ ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N)), ‖sobolevToC0Linear b hb ψ‖ ≤ C * ‖ψ‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := ℝ) (F := EuclideanSpace ℂ (Fin N)) (s := b) (by simp; linarith)
  refine ⟨C, fun ψ ↦ ?_⟩
  obtain ⟨u, hu, hg⟩ := (exists_c0_rep_of_bessel hb ψ).choose_spec
  have hmem : TemperedDistribution.MemSobolev b 2
      (u : TemperedDistribution ℝ (EuclideanSpace ℂ (Fin N))) := hu ▸ ψ.memSobolev_toDistr
  have hnorm_eq : ‖hmem.toBesselPotentialSpace‖ = ‖ψ‖ := by
    congr 1; exact BesselPotentialSpace.ext (by simp [hu])
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), ‖sobolevToC0Linear b hb ψ x‖ ≤ C * ‖ψ‖ :=
    hg.and (hC hmem) |>.mono fun x ⟨hgx, hbd⟩ ↦ by
      change ‖(exists_c0_rep_of_bessel hb ψ).choose x‖ ≤ C * ‖ψ‖
      rwa [← hgx, ← hnorm_eq]
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (by positivity)]
  intro x
  have hcl : IsClosed {y : ℝ | ‖sobolevToC0Linear b hb ψ y‖ ≤ C * ‖ψ‖} :=
    isClosed_le (sobolevToC0Linear b hb ψ).continuous.norm continuous_const
  have hdn : Dense {y : ℝ | ‖sobolevToC0Linear b hb ψ y‖ ≤ C * ‖ψ‖} := by
    rw [Metric.dense_iff]; intro y r hr
    by_contra hnot
    have hsub : Metric.ball y r ⊆ {z : ℝ | ¬ ‖sobolevToC0Linear b hb ψ z‖ ≤ C * ‖ψ‖} :=
      fun z hz hz' ↦ hnot ⟨z, hz, hz'⟩
    have h0 : volume (Metric.ball y r) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    exact (Metric.measure_ball_pos (volume : Measure ℝ) y hr).ne' h0
  have huniv : {y : ℝ | ‖sobolevToC0Linear b hb ψ y‖ ≤ C * ‖ψ‖} = univ := by
    rw [← hcl.closure_eq, hdn.closure_eq]
  change x ∈ {y : ℝ | ‖sobolevToC0Linear b hb ψ y‖ ≤ C * ‖ψ‖}
  rw [huniv]; exact mem_univ x

/-- **Sobolev embedding `H^{b}(ℝ, ℂ^N) →L[ℂ] C₀(ℝ, ℂ^N)` for every $b > 1/2$**. -/
noncomputable def sobolevToC0 {N : ℕ} (b : ℝ) (hb : (1 : ℝ) / 2 < b) :
    H^{b}(ℝ, EuclideanSpace ℂ (Fin N)) →L[ℂ] C₀(ℝ, EuclideanSpace ℂ (Fin N)) :=
  (sobolevToC0Linear b hb).mkContinuous (exists_sobolevToC0_bound hb).choose
    (exists_sobolevToC0_bound hb).choose_spec

/-- `sobolevToC0 b hb ψ` agrees a.e. with the underlying $L^2$ function of $\psi$. -/
theorem sobolevToC0_ae_eq {N : ℕ} {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N))) :
    ∃ u : Lp (EuclideanSpace ℂ (Fin N)) 2 (volume : Measure ℝ),
      (u : TemperedDistribution ℝ (EuclideanSpace ℂ (Fin N))) = ψ.toDistr ∧
      u =ᵐ[volume] sobolevToC0 b hb ψ :=
  (exists_c0_rep_of_bessel hb ψ).choose_spec

/-- Real part of the continuous $C_0$ representative of
$\psi \in H^{b}(\mathbb{R}, \mathbb{C}^N)$. -/
noncomputable def sobolevToRealC0 {N : ℕ} (b : ℝ) (hb : (1 : ℝ) / 2 < b) :
    H^{b}(ℝ, EuclideanSpace ℂ (Fin N)) →L[ℝ] C₀(ℝ, EuclideanSpace ℝ (Fin N)) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        { toFun := fun x ↦ complexToRealEuclidean N (sobolevToC0 b hb ψ x)
          continuous_toFun := (complexToRealEuclidean N).continuous.comp
            (sobolevToC0 b hb ψ).continuous
          zero_at_infty' := by
            simpa only [Function.comp_def, map_zero] using
              ((complexToRealEuclidean N).continuous.tendsto 0).comp
                (ZeroAtInftyContinuousMapClass.zero_at_infty (sobolevToC0 b hb ψ)) }
      map_add' := fun _ _ ↦ by ext x i; simp
      map_smul' := fun c ψ ↦ by
        ext x i
        have hsm : sobolevToC0 b hb (c • ψ) = (c : ℂ) • sobolevToC0 b hb ψ := by
          rw [show c • ψ = (c : ℂ) • ψ from (Complex.coe_smul c ψ).symm, map_smul]
        change (complexToRealEuclidean N (sobolevToC0 b hb (c • ψ) x)).ofLp i =
          (c • complexToRealEuclidean N (sobolevToC0 b hb ψ x)).ofLp i
        rw [hsm]; simp }
    ‖sobolevToC0 b hb‖ fun ψ ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (by positivity)]
      intro x
      calc ‖complexToRealEuclidean N (sobolevToC0 b hb ψ x)‖
        _ ≤ ‖complexToRealEuclidean N‖ * ‖sobolevToC0 b hb ψ x‖ :=
          (complexToRealEuclidean N).le_opNorm _
        _ ≤ 1 * ‖sobolevToC0 b hb ψ x‖ := by
          gcongr; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
        _ ≤ ‖sobolevToC0 b hb ψ‖ := by
          rw [one_mul]
          exact BoundedContinuousFunction.norm_coe_le_norm (sobolevToC0 b hb ψ).toBCF x
        _ ≤ ‖sobolevToC0 b hb‖ * ‖ψ‖ := (sobolevToC0 b hb).le_opNorm ψ

@[simp]
theorem sobolevToRealC0_apply {N : ℕ} {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N))) (x : ℝ) :
    sobolevToRealC0 b hb ψ x = complexToRealEuclidean N (sobolevToC0 b hb ψ x) := by
  rw [sobolevToRealC0]; rfl

/-- Dual functional in $H^{-b}$ (`StrongDual ℝ H^{b}(ℝ, ℂ^N)`) induced by a finite-variation
vector measure for any $b > 1/2$ (including every Dirac mass). -/
noncomputable def vectorMeasureToSobolevDual {N : ℕ} (b : ℝ) (hb : (1 : ℝ) / 2 < b)
    (μ : VectorMeasure ℝ (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ.variation] :
    StrongDual ℝ H^{b}(ℝ, EuclideanSpace ℂ (Fin N)) :=
  (vectorMeasureToC0Dual μ).comp (sobolevToRealC0 b hb)

@[simp]
theorem vectorMeasureToSobolevDual_apply {N : ℕ} {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (μ : VectorMeasure ℝ (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ.variation]
    (ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N))) :
    vectorMeasureToSobolevDual b hb μ ψ = measurePair μ (sobolevToRealC0 b hb ψ) := by
  rw [vectorMeasureToSobolevDual, ContinuousLinearMap.comp_apply, vectorMeasureToC0Dual_apply]

/-- Operator norm bound in $H^{-b}$ for any finite-variation vector measure ($b > 1/2$). -/
theorem norm_vectorMeasureToSobolevDual_le {N : ℕ} {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (μ : VectorMeasure ℝ (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ.variation] :
    ‖vectorMeasureToSobolevDual b hb μ‖ ≤
      μ.variation.real Set.univ * ‖sobolevToRealC0 (N := N) b hb‖ :=
  ((vectorMeasureToC0Dual μ).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (norm_vectorMeasureToC0Dual_le μ) (norm_nonneg _))

/-- An **$H^{-b}$ weak* solution** for $b > 1/2$ on $I \subseteq \mathbb{R}$. -/
@[expose]
def IsSobolevWeakStarSolution {N : ℕ} (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (b : ℝ) (hb : (1 : ℝ) / 2 < b) (I : Set ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  u 0 = u₀ ∧
  (∃ Vf : ℝ≥0, ∀ t ∈ I, eVariationOn (f ∘ u t) Set.univ ≤ Vf) ∧
  (∀ t ∈ I, Integrable (fun x ↦ q (u t x) - q (u₀ x)) volume) ∧
  ∀ t ∈ I, 0 ≤ t → ∀ ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N)),
    IntervalIntegrable (fun s ↦ fluxDerivPair (f ∘ u s) (sobolevToRealC0 b hb ψ)) volume 0 t ∧
    (∫ x, ⟪q (u t x) - q (u₀ x), sobolevToRealC0 b hb ψ x⟫) +
      ∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) (sobolevToRealC0 b hb ψ) = 0

/-- **Bridge from $BV$-weak* solutions to $H^{-b}$ weak* solutions ($b > 1/2$)**: any $BV$-weak*
solution with integrable spatial increments is an $H^{-b}$ weak* solution for every $b > 1/2$. -/
theorem IsBVWeakStarSolution.isSobolevWeakStarSolution {N : ℕ}
    {q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {I : Set ℝ} {u₀ : ℝ → EuclideanSpace ℝ (Fin N)} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsBVWeakStarSolution q f I u₀ u)
    (hI_conv : ∀ t ∈ I, 0 ≤ t → Icc 0 t ⊆ I)
    (hint : ∀ t ∈ I, Integrable (fun x ↦ q (u t x) - q (u₀ x)) volume)
    {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (hmeas : ∀ t ∈ I, 0 ≤ t → ∀ ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N)),
      AEStronglyMeasurable (fun s ↦ fluxDerivPair (f ∘ u s) (sobolevToRealC0 b hb ψ))
        (volume.restrict (uIoc 0 t))) :
    IsSobolevWeakStarSolution q f b hb I u₀ u := by
  obtain ⟨hu0, ⟨Vf, hVf⟩, _, hweak⟩ := hsol
  refine ⟨hu0, ⟨Vf, hVf⟩, hint, fun t ht ht0 ψ ↦ ?_⟩
  let φ : C₀(ℝ, EuclideanSpace ℝ (Fin N)) := sobolevToRealC0 b hb ψ
  have hvar : ∀ s ∈ I, ∀ hbv : BoundedVariationOn (f ∘ u s) Set.univ,
      hbv.vectorMeasure.variation.real Set.univ ≤ Vf := fun s hs hbv ↦ by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal Vf.coe_nonneg
      (hbv.variation_vectorMeasure_univ_le.trans
        (by simpa [ENNReal.ofReal_coe_nnreal] using hVf s hs))
  have hint_t : IntervalIntegrable (fun s ↦ fluxDerivPair (f ∘ u s) φ) volume 0 t := by
    refine intervalIntegrable_iff.mpr <| (integrableOn_const (by
      rw [uIoc_of_le ht0]; exact measure_Ioc_lt_top.ne) (C := (Vf : ℝ) * ‖φ‖)).mono'
      (hmeas t ht ht0 ψ) ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun s hs ↦ ?_))
    have hsI := hI_conv t ht ht0 ⟨(uIoc_of_le ht0 ▸ hs).1.le, (uIoc_of_le ht0 ▸ hs).2⟩
    have hbv : BoundedVariationOn (f ∘ u s) Set.univ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s hsI)
    rw [fluxDerivPair_of_bv hbv, ← vectorMeasureToC0Dual_apply hbv.vectorMeasure φ]
    exact ((vectorMeasureToC0Dual hbv.vectorMeasure).le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right ((norm_vectorMeasureToC0Dual_le _).trans (hvar s hsI hbv))
        (norm_nonneg _))
  refine ⟨hint_t, ?_⟩
  let cut : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 ((n + 2 : ℝ) - |x|))
  have hcut_cont : ∀ n, Continuous (cut n) := fun n ↦ by dsimp only [cut]; fun_prop
  have hcut_supp : ∀ n, HasCompactSupport (fun x ↦ cut n x • φ x) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(n + 2 : ℝ)) (b := n + 2))
      fun x hx ↦ by
        by_contra hnot; apply hx
        have hgt : (n + 2 : ℝ) < |x| := by
          rcases not_and_or.mp hnot with h1 | h2
          · rw [abs_of_neg (by linarith [not_le.mp h1])]; linarith [not_le.mp h1]
          · rw [abs_of_pos (by linarith [not_le.mp h2])]; linarith [not_le.mp h2]
        have h0 : cut n x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
        simp [h0]
  have hcut_bd : ∀ n x, ‖cut n x • φ x‖ ≤ ‖φ x‖ := fun n x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))
  have hcut_lim : ∀ x, Tendsto (fun n ↦ cut n x • φ x) atTop (𝓝 (φ x)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' <| (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_
    have h1 : 1 ≤ (n + 2 : ℝ) - |x| := by
      have : |x| < (n : ℝ) := hN.trans_le (by exact_mod_cast hn); linarith
    simp [cut, min_eq_left h1]
  have hlim1 : Tendsto (fun n ↦ ∫ x, ⟪q (u t x) - q (u₀ x), cut n x • φ x⟫) atTop
      (𝓝 (∫ x, ⟪q (u t x) - q (u₀ x), φ x⟫)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖q (u t x) - q (u₀ x)‖ * ‖φ‖)
      (fun n ↦ (hint t ht).aestronglyMeasurable.inner
        ((hcut_cont n).smul φ.continuous).aestronglyMeasurable)
      ((hint t ht).norm.mul_const ‖φ‖)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((hcut_bd n x).trans (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x))
          (norm_nonneg _)))
      (Eventually.of_forall fun x ↦
        ((innerSL ℝ (q (u t x) - q (u₀ x))).continuous.tendsto (φ x)).comp (hcut_lim x))
  have hlim2 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) (fun x ↦ cut n x • φ x))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) φ)) := by
    simp_rw [intervalIntegral.integral_of_le ht0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Vf : ℝ) * ‖φ‖)
      (fun n ↦ (hweak t ht ht0 _ ((hcut_cont n).smul φ.continuous)
        (hcut_supp n)).1.1.aestronglyMeasurable)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
        have hsI := hI_conv t ht ht0 ⟨hs.1.le, hs.2⟩
        have hbv : BoundedVariationOn (f ∘ u s) Set.univ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s hsI)
        rw [fluxDerivPair_of_bv hbv, measurePair_def]
        have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := hbv.vectorMeasure)
          (B := innerSL ℝ) (C := ‖φ‖) (Eventually.of_forall fun x ↦
            (hcut_bd n x).trans (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x))
        calc ‖∫ᵛ x, cut n x • φ x ∂[innerSL ℝ; hbv.vectorMeasure]‖
          _ ≤ ‖φ‖ * 1 * Vf := hnorm.trans <| by
              gcongr
              · exact norm_innerSL_le ℝ
              · exact hvar s hsI hbv
          _ = (Vf : ℝ) * ‖φ‖ := by ring))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
        have hsI := hI_conv t ht ht0 ⟨hs.1.le, hs.2⟩
        have hbv : BoundedVariationOn (f ∘ u s) Set.univ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s hsI)
        simp only [fluxDerivPair_of_bv hbv, measurePair_def]
        exact VectorMeasure.tendsto_integral_filter_of_norm_le_const
          (Eventually.of_forall fun n ↦ ((hcut_cont n).smul φ.continuous).aestronglyMeasurable)
          ⟨‖φ‖, Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦
            (hcut_bd n x).trans (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x)⟩
          (Eventually.of_forall hcut_lim)))
  exact tendsto_nhds_unique ((hlim1.add hlim2).congr fun n ↦
    (hweak t ht ht0 _ ((hcut_cont n).smul φ.continuous) (hcut_supp n)).2)
    tendsto_const_nhds

end SobolevWeakStar

/-! ### 2. Moving-Jump Residual Identities and Total Variation -/

section MovingJumpResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma integrable_of_cont_supp {μ : VectorMeasure ℝ E} [IsFiniteMeasure μ.variation]
    {φ : ℝ → E} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) : μ.Integrable φ := by
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  exact MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall hC)

omit [CompleteSpace E] in
private lemma integrable_heaviside_inner {φ : ℝ → E} (hφ : Continuous φ)
    (hcφ : HasCompactSupport φ) (c : ℝ) (v : E) :
    Integrable (fun x ↦ ⟪heavisideMidpoint (x - c) • v, φ x⟫) volume := by
  refine ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul ‖v‖).mono'
    ((((BoundedVariationOn.stronglyMeasurable
      boundedVariationOn_heavisideMidpoint).comp_measurable
      (measurable_id.sub measurable_const)).aestronglyMeasurable.smul_const _).inner
      hφ.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hH : |heavisideMidpoint (x - c)| ≤ 1 := by
    rcases lt_trichotomy (x - c) 0 with h | h | h
    · simp [h]
    · norm_num [h, heavisideMidpoint_zero]
    · simp [h]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hH) (norm_nonneg _))

private lemma integral_heaviside_inner_eq_Ioi {φ : ℝ → E} (hφ : Continuous φ)
    (hcφ : HasCompactSupport φ) (c : ℝ) (v : E) :
    ∫ x, ⟪heavisideMidpoint (x - c) • v, φ x⟫ = ⟪v, ∫ x in Ioi c, φ x⟫ := by
  have hae : (fun x ↦ ⟪heavisideMidpoint (x - c) • v, φ x⟫) =ᵐ[volume]
      (Ioi c).indicator (fun x ↦ ⟪v, φ x⟫) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [heavisideMidpoint_of_neg (sub_neg.mpr h),
        indicator_of_notMem (show x ∉ Ioi c from not_lt.mpr h.le)]
    · simp [heavisideMidpoint_of_pos (sub_pos.mpr h), indicator_of_mem (show x ∈ Ioi c from h)]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, ← innerSL_apply_apply ℝ,
    ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v)
      (hφ.integrable_of_hasCompactSupport hcφ).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (innerSL_apply_apply ℝ v (φ x)).symm)

private lemma hasDerivAt_integral_Ioi_comp {ξ : ℝ → ℝ} {φ : ℝ → E} (hφ : Continuous φ)
    (hcφ : HasCompactSupport φ) {s : ℝ} (hξ : DifferentiableAt ℝ ξ s) :
    HasDerivAt (fun t ↦ ∫ x in Ioi (ξ t), φ x) (-(deriv ξ s • φ (ξ s))) s := by
  have hφ_int : Integrable φ volume := hφ.integrable_of_hasCompactSupport hcφ
  obtain ⟨R, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R (ξ s + 1)
  have hnear : ∀ᶠ t in 𝓝 s, (∫ x in Ioi (ξ t), φ x) = ∫ x in (ξ t)..M, φ x := by
    filter_upwards [hξ.continuousAt.eventually
      (Iio_mem_nhds (by linarith [le_max_right R (ξ s + 1)] : ξ s < M))] with t ht
    rw [intervalIntegral.integral_of_le ht.le]
    have hsp := setIntegral_union (Ioc_disjoint_Ioi_same (a := ξ t) (b := M)) measurableSet_Ioi
      hφ_int.integrableOn hφ_int.integrableOn
    rw [Ioc_union_Ioi_eq_Ioi ht.le] at hsp
    have htail : ∫ x in Ioi M, φ x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hx' ↦ by
        have hxR := (abs_le.mp (by simpa [Real.dist_eq] using hR hx')).2
        linarith [le_max_left R (ξ s + 1), hx.out]
    rw [hsp, htail, add_zero]
  have hleft := intervalIntegral.integral_hasDerivAt_left (hφ.intervalIntegrable (ξ s) M)
    hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  simpa only [smul_neg] using (hleft.scomp s hξ.hasDerivAt).congr_of_eventuallyEq hnear

private lemma moving_step_integral_identity {t_a t_b : ℝ} {ξ : ℝ → ℝ} {j : ℝ → E}
    (hξ_diff : ∀ t ∈ Ioo t_a t_b, DifferentiableAt ℝ ξ t)
    (hξ_cont : ContinuousOn (deriv ξ) (Ioo t_a t_b))
    (hj_diff : ∀ t ∈ Ioo t_a t_b, DifferentiableAt ℝ j t)
    (hj_cont : ContinuousOn (deriv j) (Ioo t_a t_b))
    {φ : ℝ → E} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo t_a t_b) (ht₂ : t₂ ∈ Ioo t_a t_b) (ht12 : t₁ ≤ t₂) :
    ∫ x, ⟪heavisideMidpoint (x - ξ t₂) • j t₂ - heavisideMidpoint (x - ξ t₁) • j t₁, φ x⟫ =
      ∫ s in t₁..t₂, ((∫ x, ⟪heavisideMidpoint (x - ξ s) • deriv j s, φ x⟫) -
        deriv ξ s * ⟪φ (ξ s), j s⟫) := by
  have hsub : Icc t₁ t₂ ⊆ Ioo t_a t_b := fun s hs ↦ ⟨ht₁.1.trans_le hs.1, hs.2.trans_lt ht₂.2⟩
  let g : ℝ → E := fun t ↦ ∫ x in Ioi (ξ t), φ x
  have hF_d : ∀ s ∈ Icc t₁ t₂,
      HasDerivAt (fun t ↦ ⟪j t, g t⟫) (⟪deriv j s, g s⟫ - deriv ξ s * ⟪φ (ξ s), j s⟫) s :=
    fun s hs ↦ by
      have h1 := (hj_diff s (hsub hs)).hasDerivAt.inner ℝ
        (hasDerivAt_integral_Ioi_comp hφ hcφ (hξ_diff s (hsub hs)))
      convert h1 using 1
      rw [inner_neg_right, inner_smul_right, real_inner_comm (j s)]; dsimp only [g]; ring
  have hF_c : ContinuousOn (fun s ↦ ⟪deriv j s, g s⟫ - deriv ξ s * ⟪φ (ξ s), j s⟫)
      (Icc t₁ t₂) :=
    ((hj_cont.mono hsub).inner fun s hs ↦
        (hasDerivAt_integral_Ioi_comp hφ hcφ
          (hξ_diff s (hsub hs))).continuousAt.continuousWithinAt).sub
      ((hξ_cont.mono hsub).mul
        ((hφ.comp_continuousOn fun s hs ↦
          (hξ_diff s (hsub hs)).continuousAt.continuousWithinAt).inner
          fun s hs ↦ (hj_diff s (hsub hs)).continuousAt.continuousWithinAt))
  simp_rw [inner_sub_left]
  rw [integral_sub (integrable_heaviside_inner hφ hcφ _ _) (integrable_heaviside_inner hφ hcφ _ _),
    integral_heaviside_inner_eq_Ioi hφ hcφ, integral_heaviside_inner_eq_Ioi hφ hcφ,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hF_d s (uIcc_of_le ht12 ▸ hs))
      (hF_c.intervalIntegrable_of_Icc ht12)]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [integral_heaviside_inner_eq_Ioi hφ hcφ]

/-- **Time-varying piecewise-constant moving-jump identity**: for $C^1$ levels `uLevel` and
strictly ordered $C^1$ fronts `ξ` on $(t_a, t_b)$, the time increment of $q \circ U$ tested
against $\varphi \in C_c$ equals the integral of the bulk term $B(s)$ plus the moving Dirac sum
$-\sum_i \xi_i'(s)\,[q]_i(s)\,\delta_{\xi_i(s)}$. -/
theorem integral_sub_piecewiseFromLevels_timeVarying {m : ℕ} {t_a t_b : ℝ}
    {q : E → E} (hq : ContDiff ℝ 1 q)
    {uLevel : Fin (m + 1) → ℝ → E} {ξ : Fin m → ℝ → ℝ}
    (hu_diff : ∀ k, ∀ t ∈ Ioo t_a t_b, DifferentiableAt ℝ (uLevel k) t)
    (hu_cont : ∀ k, ContinuousOn (deriv (uLevel k)) (Ioo t_a t_b))
    (hξ_diff : ∀ i, ∀ t ∈ Ioo t_a t_b, DifferentiableAt ℝ (ξ i) t)
    (hξ_cont : ∀ i, ContinuousOn (deriv (ξ i)) (Ioo t_a t_b))
    (hξ_mono : ∀ t ∈ Ioo t_a t_b, StrictMono fun i ↦ ξ i t)
    {φ : ℝ → E} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo t_a t_b) (ht₂ : t₂ ∈ Ioo t_a t_b) (ht12 : t₁ ≤ t₂) :
    ∫ x, ⟪q (piecewiseFromLevels (fun k ↦ uLevel k t₂) (fun i ↦ ξ i t₂) x) -
          q (piecewiseFromLevels (fun k ↦ uLevel k t₁) (fun i ↦ ξ i t₁) x), φ x⟫ =
      ∫ s in t₁..t₂,
        ((∫ x, ⟪deriv (fun t ↦ q (uLevel 0 t)) s +
            ∑ i : Fin m, heavisideMidpoint (x - ξ i s) •
              deriv (fun t ↦ q (uLevel i.succ t) - q (uLevel i.castSucc t)) s, φ x⟫) +
          measurePair (∑ i : Fin m, VectorMeasure.dirac (ξ i s)
            (-deriv (ξ i) s • (q (uLevel i.succ s) - q (uLevel i.castSucc s)))) φ) := by
  have hsub : Icc t₁ t₂ ⊆ Ioo t_a t_b := fun s hs ↦ ⟨ht₁.1.trans_le hs.1, hs.2.trans_lt ht₂.2⟩
  have hqu_d : ∀ k, ∀ t ∈ Ioo t_a t_b, DifferentiableAt ℝ (fun s ↦ q (uLevel k s)) t :=
    fun k t ht ↦ (hq.differentiable one_ne_zero (uLevel k t)).comp t (hu_diff k t ht)
  have hqu_c : ∀ k, ContinuousOn (deriv fun s ↦ q (uLevel k s)) (Ioo t_a t_b) := fun k ↦
    (((hq.continuous_fderiv one_ne_zero).comp_continuousOn fun t ht ↦
      (hu_diff k t ht).continuousAt.continuousWithinAt).clm_apply (hu_cont k)).congr fun t ht ↦
        ((hq.differentiable one_ne_zero (uLevel k t)).hasFDerivAt.comp_hasDerivAt t
          (hu_diff k t ht).hasDerivAt).deriv
  have hφ_int : Integrable φ volume := hφ.integrable_of_hasCompactSupport hcφ
  have hint_const : ∀ v : E, Integrable (fun x ↦ ⟪v, φ x⟫) volume := fun v ↦
    (funext fun x ↦ (innerSL_apply_apply ℝ v (φ x)).symm) ▸ (innerSL ℝ v).integrable_comp hφ_int
  have h1 : ∀ v : E, ∫ x, ⟪v, φ x⟫ = ⟪v, ∫ x, φ x⟫ := fun v ↦ by
    rw [← innerSL_apply_apply ℝ, ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hφ_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (innerSL_apply_apply ℝ v (φ x)).symm)
  have hae : (fun x ↦ ⟪q (piecewiseFromLevels (fun k ↦ uLevel k t₂) (fun i ↦ ξ i t₂) x) -
        q (piecewiseFromLevels (fun k ↦ uLevel k t₁) (fun i ↦ ξ i t₁) x), φ x⟫) =ᵐ[volume]
      fun x ↦ ⟪q (uLevel 0 t₂) - q (uLevel 0 t₁), φ x⟫ +
        ∑ i : Fin m, ⟪heavisideMidpoint (x - ξ i t₂) •
            (q (uLevel i.succ t₂) - q (uLevel i.castSucc t₂)) -
          heavisideMidpoint (x - ξ i t₁) •
            (q (uLevel i.succ t₁) - q (uLevel i.castSucc t₁)), φ x⟫ := by
    filter_upwards [comp_piecewiseFromLevels_ae_eq q (fun k ↦ uLevel k t₂) (hξ_mono t₂ ht₂),
      comp_piecewiseFromLevels_ae_eq q (fun k ↦ uLevel k t₁) (hξ_mono t₁ ht₁)] with x h2 h1'
    rw [h2, h1', piecewiseFromLevels_def, piecewiseFromLevels_def, ← sum_inner, ← inner_add_left]
    congr 1; simp only [Function.comp_apply]; rw [Finset.sum_sub_distrib]; abel
  rw [integral_congr_ae hae, integral_add (hint_const _)
    (integrable_finsetSum Finset.univ fun i _ ↦ by
      simp_rw [inner_sub_left]
      exact (integrable_heaviside_inner hφ hcφ _ _).sub (integrable_heaviside_inner hφ hcφ _ _)),
    integral_finsetSum Finset.univ fun i _ ↦ by
      simp_rw [inner_sub_left]
      exact (integrable_heaviside_inner hφ hcφ _ _).sub (integrable_heaviside_inner hφ hcφ _ _)]
  have h0_ftc : ∫ x, ⟪q (uLevel 0 t₂) - q (uLevel 0 t₁), φ x⟫ =
      ∫ s in t₁..t₂, ∫ x, ⟪deriv (fun t ↦ q (uLevel 0 t)) s, φ x⟫ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ ((hqu_d 0 s (hsub (uIcc_of_le ht12 ▸ hs))).hasDerivAt.inner ℝ
        (hasDerivAt_const s (∫ x, φ x))).congr_deriv (by rw [inner_zero_right, zero_add]))
      ((((hqu_c 0).mono hsub).inner continuousOn_const).intervalIntegrable_of_Icc ht12)
    simp_rw [h1]; rw [inner_sub_left, ← hftc]
  have hjd : ∀ i : Fin m, ∀ t ∈ Ioo t_a t_b,
      DifferentiableAt ℝ (fun t ↦ q (uLevel i.succ t) - q (uLevel i.castSucc t)) t :=
    fun i t ht ↦ (hqu_d i.succ t ht).sub (hqu_d i.castSucc t ht)
  have hjc : ∀ i : Fin m,
      ContinuousOn (deriv fun t ↦ q (uLevel i.succ t) - q (uLevel i.castSucc t)) (Ioo t_a t_b) :=
    fun i ↦ ((hqu_c i.succ).sub (hqu_c i.castSucc)).congr fun t ht ↦
      deriv_sub (hqu_d i.succ t ht) (hqu_d i.castSucc t ht)
  rw [h0_ftc]
  simp_rw [fun i ↦ moving_step_integral_identity (hξ_diff i) (hξ_cont i) (hjd i) (hjc i)
    hφ hcφ ht₁ ht₂ ht12]
  have h0_ii : IntervalIntegrable (fun s ↦ ∫ x, ⟪deriv (fun t ↦ q (uLevel 0 t)) s, φ x⟫)
      volume t₁ t₂ := by
    rw [show (fun s ↦ ∫ x, ⟪deriv (fun t ↦ q (uLevel 0 t)) s, φ x⟫) =
        fun s ↦ ⟪deriv (fun t ↦ q (uLevel 0 t)) s, ∫ x, φ x⟫ from funext fun s ↦ h1 _]
    exact (((hqu_c 0).mono hsub).inner continuousOn_const).intervalIntegrable_of_Icc ht12
  have hi_ii : ∀ i : Fin m, IntervalIntegrable (fun s ↦
      (∫ x, ⟪heavisideMidpoint (x - ξ i s) •
        deriv (fun t ↦ q (uLevel i.succ t) - q (uLevel i.castSucc t)) s, φ x⟫) -
        deriv (ξ i) s * ⟪φ (ξ i s), q (uLevel i.succ s) - q (uLevel i.castSucc s)⟫)
      volume t₁ t₂ := fun i ↦ by
    simp_rw [integral_heaviside_inner_eq_Ioi hφ hcφ]
    exact ((((hjc i).mono hsub).inner fun s hs ↦
      (hasDerivAt_integral_Ioi_comp hφ hcφ
        (hξ_diff i s (hsub hs))).continuousAt.continuousWithinAt).sub
      (((hξ_cont i).mono hsub).mul
        ((hφ.comp_continuousOn fun s hs ↦
          (hξ_diff i s (hsub hs)).continuousAt.continuousWithinAt).inner
          fun s hs ↦
            (hjd i s (hsub hs)).continuousAt.continuousWithinAt))).intervalIntegrable_of_Icc
      ht12
  have hsum_ii : IntervalIntegrable (fun s ↦ ∑ i : Fin m,
      ((∫ x, ⟪heavisideMidpoint (x - ξ i s) •
        deriv (fun t ↦ q (uLevel i.succ t) - q (uLevel i.castSucc t)) s, φ x⟫) -
        deriv (ξ i) s * ⟪φ (ξ i s), q (uLevel i.succ s) - q (uLevel i.castSucc s)⟫))
      volume t₁ t₂ :=
    ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hi_ii i).1,
      integrable_finsetSum Finset.univ fun i _ ↦ (hi_ii i).2⟩
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hi_ii i,
    ← intervalIntegral.integral_add h0_ii hsum_ii]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [measurePair_finset_sum_left Finset.univ _ fun i _ ↦ integrable_of_cont_supp hφ hcφ]
  simp_rw [measurePair_dirac, inner_smul_right, neg_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← add_sub_assoc]
  congr 1
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_heaviside_inner hφ hcφ _ _,
    ← integral_add (hint_const _)
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_heaviside_inner hφ hcφ _ _)]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
    dsimp only; rw [inner_add_left, sum_inner]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma variation_finset_sum_le {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {ι : Type*} (s : Finset ι) (μ : ι → VectorMeasure X F) (A : Set X) :
    (∑ i ∈ s, μ i).variation A ≤ ∑ i ∈ s, (μ i).variation A := by
  have hsum : ∀ t : Finset ι, (∑ i ∈ t, (μ i).variation) A = ∑ i ∈ t, (μ i).variation A := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
        Pi.add_apply, ih]
  exact (VectorMeasure.variation_finsetSum_le s μ A).trans_eq (hsum s)

/-- **Gelfand time derivative of constant-state moving-jump profiles**:
$(q \circ U)'(t) = -\sum_i \xi_i'(t)\,[q]_i\,\delta_{\xi_i(t)}$ on $(t_a, t_b)$. -/
theorem hasGelfandTimeDeriv_piecewiseFromLevels {m : ℕ} {t_a t_b : ℝ}
    (q : E → E) (uLevel : Fin (m + 1) → E) (ξ : Fin m → ℝ → ℝ)
    (hξ_diff : ∀ i, ∀ t ∈ Ioo t_a t_b, DifferentiableAt ℝ (ξ i) t)
    (hξ_cont : ∀ i, ContinuousOn (deriv (ξ i)) (Ioo t_a t_b))
    (hξ_bdd : ∃ C : ℝ≥0, ∀ i, ∀ t ∈ Ioo t_a t_b, ‖deriv (ξ i) t‖ ≤ C)
    (hξ_mono : ∀ t ∈ Ioo t_a t_b, StrictMono fun i ↦ ξ i t) :
    HasGelfandTimeDeriv
      (fun t x ↦ q (piecewiseFromLevels uLevel (fun i ↦ ξ i t) x)) (Ioo t_a t_b)
      (fun t ↦ ∑ i : Fin m, VectorMeasure.dirac (ξ i t)
        (-deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc)))) := by
  constructor
  · obtain ⟨C, hC⟩ := hξ_bdd
    refine ⟨∑ i : Fin m, C * ‖q (uLevel i.succ) - q (uLevel i.castSucc)‖₊, fun t ht ↦ ?_⟩
    calc _ ≤ ∑ i : Fin m, ‖-deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc))‖ₑ :=
          (variation_finset_sum_le _ _ _).trans
            (Finset.sum_le_sum fun i _ ↦ by simp [VectorMeasure.variation_dirac])
      _ ≤ ((∑ i : Fin m, C * ‖q (uLevel i.succ) - q (uLevel i.castSucc)‖₊ : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [eNorm_eq_nnNorm, nnNorm_smul, nnNorm_neg, ENNReal.coe_mul]
          exact mul_le_mul' (ENNReal.coe_le_coe.mpr (by exact_mod_cast hC i t ht)) le_rfl
  · intro φ hφ hcφ t₁ ht₁ t₂ ht₂ ht12
    have hsub : Icc t₁ t₂ ⊆ Ioo t_a t_b := fun s hs ↦ ⟨ht₁.1.trans_le hs.1, hs.2.trans_lt ht₂.2⟩
    have hii : ∀ i : Fin m, IntervalIntegrable
        (fun s ↦ -deriv (ξ i) s * ⟪φ (ξ i s), q (uLevel i.succ) - q (uLevel i.castSucc)⟫)
        volume t₁ t₂ := fun i ↦
      ((((hξ_cont i).mono hsub).neg).mul ((hφ.comp_continuousOn fun s hs ↦
        (hξ_diff i s (hsub hs)).continuousAt.continuousWithinAt).inner
        continuousOn_const)).intervalIntegrable_of_Icc ht12
    have heq_pair : (fun s ↦ measurePair (∑ i : Fin m, VectorMeasure.dirac (ξ i s)
        (-deriv (ξ i) s • (q (uLevel i.succ) - q (uLevel i.castSucc)))) φ) =
        fun s ↦ ∑ i : Fin m, -deriv (ξ i) s *
          ⟪φ (ξ i s), q (uLevel i.succ) - q (uLevel i.castSucc)⟫ := funext fun s ↦ by
      rw [measurePair_finset_sum_left Finset.univ _ fun i _ ↦ integrable_of_cont_supp hφ hcφ]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [measurePair_dirac, inner_smul_right]
    have hsum_ii : IntervalIntegrable
        (fun s ↦ ∑ i : Fin m,
          -deriv (ξ i) s * ⟪φ (ξ i s), q (uLevel i.succ) - q (uLevel i.castSucc)⟫)
        volume t₁ t₂ :=
      ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hii i).1,
        integrable_finsetSum Finset.univ fun i _ ↦ (hii i).2⟩
    refine ⟨heq_pair ▸ hsum_ii, ?_⟩
    have hae : (fun x ↦ ⟪q (piecewiseFromLevels uLevel (fun i ↦ ξ i t₂) x) -
          q (piecewiseFromLevels uLevel (fun i ↦ ξ i t₁) x), φ x⟫) =ᵐ[volume]
        fun x ↦ ∑ i : Fin m, ⟪heavisideMidpoint (x - ξ i t₂) •
            (q (uLevel i.succ) - q (uLevel i.castSucc)) -
          heavisideMidpoint (x - ξ i t₁) • (q (uLevel i.succ) - q (uLevel i.castSucc)), φ x⟫ := by
      filter_upwards [comp_piecewiseFromLevels_ae_eq q uLevel (hξ_mono t₂ ht₂),
        comp_piecewiseFromLevels_ae_eq q uLevel (hξ_mono t₁ ht₁)] with x h2 h1
      rw [h2, h1, piecewiseFromLevels_def, piecewiseFromLevels_def, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, sum_inner]; rfl
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ by
      simp_rw [inner_sub_left]
      exact (integrable_heaviside_inner hφ hcφ _ _).sub (integrable_heaviside_inner hφ hcφ _ _)]
    have hterm : ∀ i : Fin m,
        ∫ x, ⟪heavisideMidpoint (x - ξ i t₂) • (q (uLevel i.succ) - q (uLevel i.castSucc)) -
          heavisideMidpoint (x - ξ i t₁) • (q (uLevel i.succ) - q (uLevel i.castSucc)), φ x⟫ =
        ∫ s in t₁..t₂, -deriv (ξ i) s * ⟪φ (ξ i s), q (uLevel i.succ) - q (uLevel i.castSucc)⟫ :=
      fun i ↦ by
        simpa [deriv_const, neg_mul] using moving_step_integral_identity (hξ_diff i) (hξ_cont i)
          (j := fun _ ↦ q (uLevel i.succ) - q (uLevel i.castSucc))
          (fun _ _ ↦ differentiableAt_const _)
          (by simpa [deriv_const] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : E)) _))
          hφ hcφ ht₁ ht₂ ht12
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hii i, heq_pair]

/-- **Moving-jump residual formula**:
$\mathcal{R}(U)(t) = \sum_{i=1}^m ([f]_i - \xi_i'(t)\,[q]_i)\,\delta_{\xi_i(t)}$. -/
theorem weakStarResidual_piecewiseFromLevels {m : ℕ} (q f : E → E) (uLevel : Fin (m + 1) → E)
    (ξ : Fin m → ℝ → ℝ) {t : ℝ} (hξ_mono : StrictMono fun i ↦ ξ i t) :
    weakStarResidual (boundedVariationOn_comp_piecewiseFromLevels f uLevel hξ_mono)
        (∑ i : Fin m, VectorMeasure.dirac (ξ i t)
          (-deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc)))) =
      ∑ i : Fin m, VectorMeasure.dirac (ξ i t)
        ((f (uLevel i.succ) - f (uLevel i.castSucc)) -
          deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc))) := by
  rw [weakStarResidual_def, vectorMeasure_comp_piecewiseFromLevels f uLevel hξ_mono,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext s hs
  by_cases hmem : ξ i t ∈ s <;>
    simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, hs, hmem,
      sub_eq_add_neg, add_comm]

end MovingJumpResidual

section MovingJumpResidualVariation

variable {E : Type*} [NormedAddCommGroup E]

private lemma vectorMeasure_sum_apply' {X F : Type*} [MeasurableSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {ι : Type*} (s : Finset ι)
    (μ : ι → VectorMeasure X F) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Triangle-inequality upper bound on the total variation of any finite Dirac sum. -/
theorem variation_sum_dirac_le {m : ℕ} (pos : Fin m → ℝ) (mass : Fin m → E) :
    (∑ i : Fin m, VectorMeasure.dirac (pos i) (mass i)).variation Set.univ ≤
      ∑ i : Fin m, ‖mass i‖ₑ :=
  (variation_finset_sum_le _ _ _).trans <|
    Finset.sum_le_sum fun i _ ↦ by simp [VectorMeasure.variation_dirac]

/-- Exact total variation of a finite Dirac sum at pairwise distinct positions. -/
theorem variation_sum_dirac_of_injective {m : ℕ} {pos : Fin m → ℝ} (hpos : Function.Injective pos)
    (mass : Fin m → E) :
    (∑ i : Fin m, VectorMeasure.dirac (pos i) (mass i)).variation Set.univ =
      ∑ i : Fin m, ‖mass i‖ₑ := by
  refine le_antisymm (variation_sum_dirac_le pos mass) ?_
  let μ := ∑ i : Fin m, VectorMeasure.dirac (pos i) (mass i)
  have hsingle : ∀ i : Fin m, μ {pos i} = mass i := fun i ↦ by
    rw [vectorMeasure_sum_apply', Finset.sum_eq_single i]
    · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) rfl
    · intro j _ hji; exact VectorMeasure.dirac_apply_of_notMem fun h ↦ hji (hpos h)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  classical
  let P : Finset (Set ℝ) := Finset.univ.image fun i : Fin m ↦ ({pos i} : Set ℝ)
  have hP_disj : (P : Set (Set ℝ)).PairwiseDisjoint id := fun s hs t ht hst ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact disjoint_singleton.mpr fun hij ↦ hst (congrArg singleton hij)
  calc ∑ i : Fin m, ‖mass i‖ₑ
    _ = ∑ i : Fin m, ‖μ {pos i}‖ₑ := Finset.sum_congr rfl fun i _ ↦ by rw [hsingle i]
    _ = ∑ p ∈ P, ‖μ p‖ₑ :=
        (Finset.sum_image (f := fun p ↦ ‖μ p‖ₑ) fun _ _ _ _ h ↦ hpos (singleton_injective h)).symm
    _ ≤ μ.variation Set.univ :=
        VectorMeasure.le_variation μ MeasurableSet.univ (fun _ _ ↦ subset_univ _) hP_disj

/-- Upper bound on the total variation of the moving-jump residual (without `StrictMono`,
covering composite waves sharing a position). -/
theorem variation_weakStarResidual_piecewiseFromLevels_le [NormedSpace ℝ E] {m : ℕ} (q f : E → E)
    (uLevel : Fin (m + 1) → E) (ξ : Fin m → ℝ → ℝ) (t : ℝ) :
    (∑ i : Fin m, VectorMeasure.dirac (ξ i t)
        ((f (uLevel i.succ) - f (uLevel i.castSucc)) -
          deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc)))).variation Set.univ ≤
      ∑ i : Fin m, ‖(f (uLevel i.succ) - f (uLevel i.castSucc)) -
        deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc))‖ₑ :=
  variation_sum_dirac_le (fun i ↦ ξ i t) _

/-- Exact total variation of the moving-jump residual for strictly ordered fronts. -/
theorem variation_weakStarResidual_piecewiseFromLevels [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (q f : E → E) (uLevel : Fin (m + 1) → E) (ξ : Fin m → ℝ → ℝ) {t : ℝ}
    (hξ_mono : StrictMono fun i ↦ ξ i t) :
    (weakStarResidual (boundedVariationOn_comp_piecewiseFromLevels f uLevel hξ_mono)
        (∑ i : Fin m, VectorMeasure.dirac (ξ i t)
           (-deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc))))).variation Set.univ =
      ∑ i : Fin m, ‖(f (uLevel i.succ) - f (uLevel i.castSucc)) -
        deriv (ξ i) t • (q (uLevel i.succ) - q (uLevel i.castSucc))‖ₑ := by
  rw [weakStarResidual_piecewiseFromLevels q f uLevel ξ hξ_mono]
  exact variation_sum_dirac_of_injective hξ_mono.injective _

end MovingJumpResidualVariation

end Papers.arxiv_2411_09086
