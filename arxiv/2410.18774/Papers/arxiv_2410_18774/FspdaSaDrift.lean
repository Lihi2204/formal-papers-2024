module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaSaDualDrift

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Primal-Dual Cross Inner-Product Drift and Combined `FSPDA-SA` Drift Suite

This module proves Bochner integrability and the sharp one-step conditional expectation recursion
for the primal-dual $\mathbf{K}$-inner product
$\langle \mathbf{x}^{t+1} \mid \mathbf{v}^{t+1}\rangle_{\mathbf{K}}$ under `FSPDA-SA`
(`arXiv:2410.18774`), and re-exports the primal update-error, network-averaged descent,
consensus-error contraction, and weighted dual gradient-tracking drift modules on
`EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms.

## Main declarations

- **Primal-dual cross inner-product integrability and drift recursions**:
  `integrable_fspdaSa_xv_inner_next`, `fspdaSa_xv_inner_tight`, `fspdaSa_xv_inner_verbatim`,
  `fspdaSa_xv_inner`.
- **Re-exported one-step drift suite** (via `FspdaSaPrimalDrift`, `FspdaSaConsensusDrift`,
  `FspdaSaDualDrift`): `fspdaSa_update_err`, `fspdaSa_update_err_prod`,
  `integrable_fspdaSa_globalObj_next`, `fspdaSa_descent`, `fspdaSa_descent_prod`,
  `fspdaSa_consensus_literal_counterexample`, `integrable_fspdaSa_consensus_next`,
  `fspdaSa_consensus`, `integrable_fspdaSa_dual_next`, `fspdaSa_dual_err`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix C:
- Cross Inner-Product Lemma (`\label{lemma:xv_inner}`, lines 1335–1342 and 1574–1640):
  `integrable_fspdaSa_xv_inner_next`, `fspdaSa_xv_inner_tight` (exploiting independence of
  per-agent data noise $\zeta$ and random-graph noise $\xi_a$ so the random-graph cross term
  vanishes in expectation), `fspdaSa_xv_inner_verbatim` (verbatim Lemma C.4 bound), and
  `fspdaSa_xv_inner`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. Pointwise and Bochner-Integral Cross Inner-Product Bounds -/

private theorem norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private theorem norm_add_three_sq_le {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * inner ℝ a b + 2 * inner ℝ a c + 2 * inner ℝ b c := by
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]; ring
  linarith [h1, norm_sub_sq_real a b, norm_sub_sq_real a c, norm_sub_sq_real b c,
    sq_nonneg ‖a - b‖, sq_nonneg ‖a - c‖, sq_nonneg ‖b - c‖]

private theorem weightedNormSq_consensusMat_add_three_le {n d : ℕ}
    (a b c : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (a + b + c) ≤
      3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq a +
        3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq b +
        3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq c := by
  simp_rw [← norm_sq_toEuclideanLin_consensusMat, map_add]
  exact norm_add_three_sq_le _ _ _

/-- Bochner integrability of the post-step primal-dual $\mathbf{K}$-inner product
`(consensusMat n d).weightedInner x_next v_next` over `(Measure.pi P_i).prod P_a`. -/
theorem integrable_fspdaSa_xv_inner_next {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hmask : IsRandomMask mask) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (α β η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      (consensusMat n d).weightedInner
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (dualTrackVec α η gradf A
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
          (fspdaSaDualStep β A x lam (mask ω.2)))) ((Measure.pi P_i).prod P_a) := by
  obtain ⟨hΔg_int, hΔg_sq_int⟩ :=
    integrable_fspdaSa_deltaGrad_and_sq P_i hsmooth hvar hn hA0 α η γ x lam
  let x_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2)
  let v_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ dualTrackVec α η gradf A (x_step ω) (fspdaSaDualStep β A x lam (mask ω.2))
  have hx_int : Integrable x_step ((Measure.pi P_i).prod P_a) := by
    have heq : x_step = fun ω ↦
        (x - η • Aᵀ.toEuclideanLin lam) - α • stackedStocGrad stocGrad x ω.1 -
          γ • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x := by
      ext ω; dsimp only [x_step]; rw [fspdaSaPrimalStep_def]; abel_nf
    rw [heq]
    exact ((integrable_const _).sub
      ((hvar.integrable_stackedStocGrad x).smul α |>.comp_fst P_a)).sub
      (((hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).smul γ).comp_snd
        (Measure.pi P_i))
  have hx_sq_int : Integrable (fun ω ↦ ‖x_step ω‖ ^ 2) ((Measure.pi P_i).prod P_a) := by
    let c₀ := x - η • Aᵀ.toEuclideanLin lam
    refine (((integrable_const (3 * ‖c₀‖ ^ 2)).add
        (((integrable_norm_stackedStocGrad_sq P_i hvar x).const_mul (3 * α ^ 2)).comp_fst
          P_a)).add
        (integrable_const (3 * γ ^ 2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖A.toEuclideanLin x‖ ^ 2))).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hx_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsplit : x_step ω = c₀ + (-(α • stackedStocGrad stocGrad x ω.1)) +
        (-(γ • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x)) := by
      dsimp only [x_step, c₀]; rw [fspdaSaPrimalStep_def]; abel
    rw [hsplit]
    have h3 := norm_add_three_sq_le c₀ (-(α • stackedStocGrad stocGrad x ω.1))
      (-(γ • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x))
    rw [norm_neg, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs] at h3
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg γ,
      norm_toEuclideanLin_transpose_randIncidence_le A (hmask.2 ω.2) x]
  let v₀ := dualTrackVec α η gradf A x lam
  let d_a : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω_a ↦ β • (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x
  let d_g : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ (α / η) • (stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
      (stackedStocGrad stocGrad x ζ) 0))) - stackedGrad gradf (oneTensor n (netAvg x)))
  have hv_eq : ∀ ω : (∀ i, Ξ_i i) × Ξ_a, v_step ω = v₀ + d_a ω.2 + d_g ω.1 := fun ω ↦ by
    dsimp only [v_step, x_step, v₀, d_a, d_g]
    rw [dualTrackVec_step_sub, netAvg_fspdaSaPrimalStep α η γ hA0,
      netAvg_fspdaSaPrimalStep α η γ hA0]; abel
  have hv_int : Integrable v_step ((Measure.pi P_i).prod P_a) := by
    have hv_fun : v_step = fun ω ↦ v₀ + d_a ω.2 + d_g ω.1 := funext hv_eq
    rw [hv_fun]
    exact ((integrable_const v₀).add
      (((hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).smul β).comp_snd
        (Measure.pi P_i))).add ((hΔg_int.smul (α / η)).comp_fst P_a)
  have hdg_sq_int : Integrable (fun ζ ↦ ‖d_g ζ‖ ^ 2) (Measure.pi P_i) := by
    have heq : (fun ζ ↦ ‖d_g ζ‖ ^ 2) = fun ζ ↦ (α / η) ^ 2 *
        ‖stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
          (stackedStocGrad stocGrad x ζ) 0))) -
          stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 := by
      ext ζ; dsimp only [d_g]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]; exact hΔg_sq_int.const_mul _
  have hv_sq_int : Integrable (fun ω ↦ ‖v_step ω‖ ^ 2) ((Measure.pi P_i).prod P_a) := by
    refine ((integrable_const (3 * ‖v₀‖ ^ 2 +
        3 * β ^ 2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖A.toEuclideanLin x‖ ^ 2)).add
      ((hdg_sq_int.const_mul 3).comp_fst P_a)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hv_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hv_eq ω]
    have h3 := norm_add_three_sq_le v₀ (d_a ω.2) (d_g ω.1)
    have hda_le : ‖d_a ω.2‖ ^ 2 ≤
        β ^ 2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 := by
      dsimp only [d_a]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg β,
        norm_toEuclideanLin_transpose_randIncidence_le A (hmask.2 ω.2) x]
    dsimp only [Pi.add_apply]; linarith
  exact integrable_weightedInner_of_norm_sq (consensusMat n d) hx_int hv_int hx_sq_int hv_sq_int

private theorem fspdaSa_xv_inner_pw {n d : ℕ} {E : Type*} [Fintype E]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (hn : 0 < n)
    {α β η γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 ≤ γ) (hγ_lap : γ ≤ ρ_min / ρ_max ^ 2)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (v e_s_val Δg_val : EuclideanSpace ℝ (Fin n × Fin d)) :
    let K := consensusMat n d
    let L_R := Aᵀ * R * A
    let x₁ := (1 - γ • L_R).toEuclideanLin x
    let e_g := α • (stackedGrad gradf (oneTensor n (netAvg x)) - stackedGrad gradf x)
    K.weightedInner (x₁ - η • v + e_g + e_s_val)
      (v + β • L_R.toEuclideanLin x + (α / η) • Δg_val) ≤
      K.weightedInner e_s_val (v + β • L_R.toEuclideanLin x) +
        (((α - η) / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          (K - (γ + η * β) • L_R).weightedInner x v +
          (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2) / (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) +
        (α / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_s_val +
        (5 * α / (2 * η)) * ‖Δg_val‖ ^ 2 := by
  intro K L_R x₁ e_g
  have hK_psd := posSemidef_consensusMat n d
  have hexp : K.weightedInner (x₁ - η • v + e_g + e_s_val)
      (v + β • L_R.toEuclideanLin x + (α / η) • Δg_val) =
      K.weightedInner e_s_val (v + β • L_R.toEuclideanLin x) +
        K.weightedInner x₁ v - η * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        β * K.weightedInner x₁ (L_R.toEuclideanLin x) -
        η * β * K.weightedInner v (L_R.toEuclideanLin x) +
        (α / η) * K.weightedInner x₁ Δg_val -
        α * K.weightedInner v Δg_val +
        K.weightedInner e_g (v + β • L_R.toEuclideanLin x + (α / η) • Δg_val) +
        (α / η) * K.weightedInner e_s_val Δg_val := by
    simp only [Matrix.weightedInner_add_left, matWeightedInner_sub_left,
      Matrix.weightedInner_add_right, Matrix.weightedInner_smul_left, star_trivial,
      Matrix.weightedInner_smul_right, matWeightedNormSq_eq_weightedInner]
    field_simp [hη0.ne']; ring
  rw [hexp]
  have hxv_eq : K.weightedInner x₁ v - η * β * K.weightedInner v (L_R.toEuclideanLin x) =
      (K - (γ + η * β) • L_R).weightedInner x v := by
    dsimp only [x₁, L_R]
    have h1 : K.weightedInner ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) v =
        (K - γ • (Aᵀ * R * A)).weightedInner x v := by
      rw [Matrix.weightedInner_def, Matrix.weightedInner_def, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply,
        show (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).toEuclideanLin = LinearMap.id from
          Matrix.toLpLin_one 2,
        LinearMap.id_apply, inner_sub_left, real_inner_smul_left, inner_toEuclideanLin_left,
        hspec.isSymm_lap.eq, ← toEuclideanLin_mul, hspec.lap_mul_consensusMat,
        map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        inner_sub_right, inner_smul_right]
    have h2 : K.weightedInner v ((Aᵀ * R * A).toEuclideanLin x) =
        (Aᵀ * R * A).weightedInner x v := by
      conv_lhs =>
        rw [Matrix.weightedInner_def, ← toEuclideanLin_mul, hspec.consensusMat_mul_lap,
          ← Matrix.weightedInner_def]
      exact matWeightedInner_comm hspec.isSymm_lap v x
    rw [h1, h2, matWeightedInner_sub_mat, matWeightedInner_smul_mat, matWeightedInner_sub_mat,
      matWeightedInner_smul_mat]
    ring
  have hquad_lap : β * K.weightedInner x₁ (L_R.toEuclideanLin x) ≤
      β * ρ_max * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    have heq_q : K.weightedInner x₁ (L_R.toEuclideanLin x) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - γ • L_R) * L_R)).weightedNormSq x := by
      dsimp only [x₁, L_R]
      rw [Matrix.weightedInner_def, ← toEuclideanLin_mul, hspec.consensusMat_mul_lap,
        inner_toEuclideanLin_left]
      have hsymm_1 : (1 - γ • (Aᵀ * R * A)).IsSymm :=
        Matrix.isSymm_one.sub (hspec.isSymm_lap.smul γ)
      rw [hsymm_1.eq, ← toEuclideanLin_mul, ← matWeightedNormSq_eq_inner]
    rw [heq_q]
    have hle1 := hspec.weightedNormSq_one_sub_smul_lap_mul_lap_le hγ0 x
    have hle2 : (ρ_max - γ * ρ_min ^ 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x ≤
        ρ_max * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      refine mul_le_mul_of_nonneg_right ?_ (matWeightedNormSq_nonneg_of_posSemidef hK_psd x)
      nlinarith [sq_nonneg ρ_min]
    exact (mul_le_mul_of_nonneg_left (hle1.trans hle2) hβ0).trans_eq (by ring)
  have hy_x1 : (α / η) * K.weightedInner x₁ Δg_val ≤
      (α / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        (α / (2 * η)) * ‖Δg_val‖ ^ 2 := by
    have hy := two_mul_weightedInner_le_of_posSemidef hK_psd zero_lt_one x₁ Δg_val
    have hx1_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x₁ ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x :=
      (hspec.weightedNormSq_one_sub_smul_lap_le hγ0 hγ_lap x).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hspec.1])
          (matWeightedNormSq_nonneg_of_posSemidef hK_psd x) |>.trans_eq (one_mul _))
    have hdg_K := weightedNormSq_consensusMat_le_norm_sq n d Δg_val
    have hsum : K.weightedInner x₁ Δg_val ≤
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x + ‖Δg_val‖ ^ 2) / 2 := by
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hα0 hη0.le)).trans_eq (by ring)
  have hy_v : -α * K.weightedInner v Δg_val ≤
      (α / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v + (α / 2) * ‖Δg_val‖ ^ 2 := by
    have hy := two_mul_weightedInner_le_of_posSemidef hK_psd zero_lt_one (-v) Δg_val
    have hneg_in : K.weightedInner (-v) Δg_val = -K.weightedInner v Δg_val := by
      rw [show (-v : EuclideanSpace ℝ (Fin n × Fin d)) = (-1 : ℝ) • v by simp,
        Matrix.weightedInner_smul_left, star_trivial]; ring
    rw [hneg_in, matWeightedNormSq_neg] at hy
    have hdg_K := weightedNormSq_consensusMat_le_norm_sq n d Δg_val
    have hsum : -K.weightedInner v Δg_val ≤
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v + ‖Δg_val‖ ^ 2) / 2 := by
      linarith
    exact (by linarith [mul_le_mul_of_nonneg_left hsum hα0] :
      -α * K.weightedInner v Δg_val ≤
        (α / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v + (α / 2) * ‖Δg_val‖ ^ 2)
  have hy_eg : K.weightedInner e_g (v + β • L_R.toEuclideanLin x + (α / η) • Δg_val) ≤
      (3 * α ^ 2 * L ^ 2 / (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        (η / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        (α ^ 2 / (2 * η)) * ‖Δg_val‖ ^ 2 := by
    have hz : 0 < 3 / η := div_pos (by norm_num) hη0
    have hy := two_mul_weightedInner_le_of_posSemidef hK_psd hz e_g
      (v + β • L_R.toEuclideanLin x + (α / η) • Δg_val)
    have h3v := weightedNormSq_consensusMat_add_three_le v (β • L_R.toEuclideanLin x)
      ((α / η) • Δg_val)
    have heg_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g ≤
        α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      calc (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g
          ≤ ‖e_g‖ ^ 2 := weightedNormSq_consensusMat_le_norm_sq n d e_g
        _ = α ^ 2 * ‖stackedGrad gradf x - stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 := by
            dsimp only [e_g]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
        _ ≤ α ^ 2 * (L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) :=
            mul_le_mul_of_nonneg_left (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn x)
              (sq_nonneg α)
        _ = α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by ring
    have hLR_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (β • L_R.toEuclideanLin x) ≤
        β ^ 2 * ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      rw [ContinuousLinearMap.weightedNormSq_smul]
      calc β ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (L_R.toEuclideanLin x)
          ≤ β ^ 2 * ‖L_R.toEuclideanLin x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d _) (sq_nonneg β)
        _ ≤ β ^ 2 * (ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) :=
            mul_le_mul_of_nonneg_left (hspec.norm_toEuclideanLin_lap_sq_le x) (sq_nonneg β)
        _ = β ^ 2 * ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by ring
    have hdg_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq ((α / η) • Δg_val) ≤
        (α ^ 2 / η ^ 2) * ‖Δg_val‖ ^ 2 := by
      rw [ContinuousLinearMap.weightedNormSq_smul, div_pow]
      exact mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d _) (by positivity)
    have hinv_z : (3 / η)⁻¹ = η / 3 := inv_div 3 η
    rw [hinv_z] at hy
    have hmul_3v := mul_le_mul_of_nonneg_left
      (h3v.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLR_le (by norm_num)))
        (mul_le_mul_of_nonneg_left hdg_le (by norm_num)))) (by positivity : 0 ≤ η / 3)
    have heg_mul := mul_le_mul_of_nonneg_left heg_le hz.le
    have halg1 : (3 / η) *
        (α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) / 2 =
        (3 * α ^ 2 * L ^ 2 / (2 * η)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      field_simp [hη0.ne']
    have halg2 : (η / 3) * (3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        3 * (β ^ 2 * ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) +
        3 * ((α ^ 2 / η ^ 2) * ‖Δg_val‖ ^ 2)) / 2 =
        (η / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          (η * β ^ 2 * ρ_max ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          (α ^ 2 / (2 * η)) * ‖Δg_val‖ ^ 2 := by field_simp [hη0.ne']
    linarith
  have hy_es : (α / η) * K.weightedInner e_s_val Δg_val ≤
      (α / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_s_val +
        (α / (2 * η)) * ‖Δg_val‖ ^ 2 := by
    have hy := two_mul_weightedInner_le_of_posSemidef hK_psd zero_lt_one e_s_val Δg_val
    have hdg_K := weightedNormSq_consensusMat_le_norm_sq n d Δg_val
    have hsum : K.weightedInner e_s_val Δg_val ≤
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_s_val + ‖Δg_val‖ ^ 2) / 2 := by
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hα0 hη0.le)).trans_eq (by ring)
  have hdg_coeff : (α / (2 * η) + α / 2 + α ^ 2 / (2 * η) + α / (2 * η)) * ‖Δg_val‖ ^ 2 ≤
      (5 * α / (2 * η)) * ‖Δg_val‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hη_le : α / 2 ≤ α / η := by
      have h1 : α * η ≤ α * 1 := mul_le_mul_of_nonneg_left hη1 hα0
      have h2 : α ≤ α / η := (le_div_iff₀ hη0).mpr (by linarith)
      linarith
    have hα_sq : α ^ 2 ≤ α := by nlinarith
    have hα_sq_div : α ^ 2 / (2 * η) ≤ α / (2 * η) :=
      div_le_div_of_nonneg_right hα_sq (by positivity)
    linarith [show α / (2 * η) + α / η + α / (2 * η) + α / (2 * η) = 5 * α / (2 * η) by ring]
  have halg_x : (β * ρ_max + α / (2 * η) +
      (3 * α ^ 2 * L ^ 2 / (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2)) =
      (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2) / (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) := by
    field_simp [hη0.ne']; ring
  have halg_x' := congrArg (· * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) halg_x
  have halg_v : -η * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
      (α / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
      (η / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v =
      ((α - η) / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by ring
  linarith

/-- Sharp one-step conditional expectation bound for the primal-dual $\mathbf{K}$-inner product
$\langle \mathbf{x}^{t+1} \mid \mathbf{v}^{t+1}\rangle_{\mathbf{K}}$ under `FSPDA-SA` over
`(Measure.pi P_i).prod P_a`: because the per-agent gradient sample $\zeta$ and the random-topology
sample $\xi_a$ are independent, the mean-zero random-graph fluctuation
$-\gamma \boldsymbol{\delta}_a$ in $\mathbf{x}^{t+1}$ is uncorrelated with
$\mathbf{v}_{\mathrm{det}}(\zeta)$ and negatively correlated with $+\beta \boldsymbol{\delta}_a$ in
$\mathbf{v}^{t+1}$, eliminating the random-graph variance term completely. -/
theorem fspdaSa_xv_inner_tight {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hmask : IsRandomMask mask) (hn : 0 < n)
    {α β η γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 ≤ γ) (hγ_lap : γ ≤ ρ_min / ρ_max ^ 2)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let v := dualTrackVec α η gradf A x lam
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      K.weightedInner
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (dualTrackVec α η gradf A
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
          (fspdaSaDualStep β A x lam (mask ω.2))) ∂((Measure.pi P_i).prod P_a) ≤
    ((α - η) / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
      (K - (γ + η * β) • (Aᵀ * R * A)).weightedInner x v +
      (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
      ((10 * α ^ 3 * L ^ 2 + α ^ 3 * (n : ℝ)) / (2 * η)) * avgVar σ +
      (10 * α ^ 3 * L ^ 2 * (n : ℝ) / η) * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
  intro R K v
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA0 := hspec.netAvg_toEuclideanLin_transpose
  have hK_symm := isSymm_consensusMat n d
  have hK_psd := posSemidef_consensusMat n d
  let L_R := Aᵀ * R * A
  let x₁ := (1 - γ • L_R).toEuclideanLin x
  let e_g := α • (stackedGrad gradf (oneTensor n (netAvg x)) - stackedGrad gradf x)
  let x_det := x₁ - η • v + e_g
  let u_f : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ α • (stackedGrad gradf x - stackedStocGrad stocGrad x ζ)
  let δ_a : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a) - L_R).toEuclideanLin x
  let x_zeta : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) := fun ζ ↦ x_det + u_f ζ
  let Δg : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
      (stackedStocGrad stocGrad x ζ) 0))) - stackedGrad gradf (oneTensor n (netAvg x))
  let v_det : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ v + β • L_R.toEuclideanLin x + (α / η) • Δg ζ
  let x_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2)
  let v_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ dualTrackVec α η gradf A (x_step ω) (fspdaSaDualStep β A x lam (mask ω.2))
  have hx_eq : ∀ ω, x_step ω = x_zeta ω.1 - γ • δ_a ω.2 := fun ω ↦ by
    dsimp only [x_step, x_zeta, x_det, x₁, e_g, u_f, δ_a, L_R]
    rw [fspdaSa_x_next_decomp α hη0.ne' γ gradf A R x lam _ (mask ω.2)]
    have hneg : (Aᵀ * R * A - Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x =
        -(Aᵀ * randIncidence A (mask ω.2) - Aᵀ * R * A).toEuclideanLin x := by
      rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub]
    rw [hneg, smul_neg]; abel
  have hv_eq : ∀ ω, v_step ω = v_det ω.1 + β • δ_a ω.2 := fun ω ↦ by
    dsimp only [v_step, x_step, v_det, δ_a, Δg, L_R, v]
    rw [dualTrackVec_step_sub, netAvg_fspdaSaPrimalStep α η γ hA0,
      netAvg_fspdaSaPrimalStep α η γ hA0, map_sub, LinearMap.sub_apply]
    simp only [smul_sub]
    abel
  obtain ⟨hΔg_int, hΔg_sq_int⟩ :=
    integrable_fspdaSa_deltaGrad_and_sq P_i hsmooth hvar hn hA0 α η γ x lam
  have hδa_int : Integrable δ_a P_a := by
    have heq : δ_a = fun ω_a ↦
        (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x - L_R.toEuclideanLin x := by
      ext ω_a; dsimp only [δ_a]; rw [map_sub, LinearMap.sub_apply]
    rw [heq]
    exact (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).sub (integrable_const _)
  have hδa_zero : ∫ ω_a, δ_a ω_a ∂P_a = 0 := by
    have heq : δ_a = fun ω_a ↦
        (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x - L_R.toEuclideanLin x := by
      ext ω_a; dsimp only [δ_a]; rw [map_sub, LinearMap.sub_apply]
    rw [heq, integral_sub (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x)
      (integrable_const _), hmask.integral_toEuclideanLin_transpose_randIncidence P_a A x,
      integral_const, probReal_univ, one_smul, sub_self]
  have hδa_sq_int : Integrable (fun ω_a ↦ ‖δ_a ω_a‖ ^ 2) P_a := by
    refine (integrable_const (2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
        ‖A.toEuclideanLin x‖ ^ 2 + 2 * ‖L_R.toEuclideanLin x‖ ^ 2)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hδa_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω_a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [δ_a]; rw [map_sub, LinearMap.sub_apply]
    have hsub := norm_add_sq_le_two ((Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x)
      (-L_R.toEuclideanLin x)
    rw [← sub_eq_add_neg, norm_neg] at hsub
    linarith [norm_toEuclideanLin_transpose_randIncidence_le A (hmask.2 ω_a) x]
  have huf_int : Integrable u_f (Measure.pi P_i) :=
    ((integrable_const _).sub (hvar.integrable_stackedStocGrad x)).smul α
  have huf_zero : ∫ ζ, u_f ζ ∂(Measure.pi P_i) = 0 := by
    have heq : u_f = fun ζ ↦ -(α • (stackedStocGrad stocGrad x ζ - stackedGrad gradf x)) := by
      ext ζ; dsimp only [u_f]; rw [← smul_neg, neg_sub]
    rw [heq, integral_neg, integral_smul, hvar.integral_stackedStocGrad_sub_eq_zero x,
      smul_zero, neg_zero]
  have huf_sq_int : Integrable (fun ζ ↦ ‖u_f ζ‖ ^ 2) (Measure.pi P_i) := by
    have heq : (fun ζ ↦ ‖u_f ζ‖ ^ 2) = fun ζ ↦
        α ^ 2 * ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2 := by
      ext ζ; dsimp only [u_f]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
    rw [heq]; exact (hvar.integrable_norm_stackedStocGrad_sub_sq x).const_mul _
  have hK_uf_int : Integrable
      (fun ζ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ)) (Measure.pi P_i) :=
    integrable_weightedNormSq_of_norm_sq K huf_int huf_sq_int
  have hK_uf_le : ∫ ζ, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ)
      ∂(Measure.pi P_i) ≤ α ^ 2 * (n : ℝ) * avgVar σ := by
    calc ∫ ζ, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ) ∂(Measure.pi P_i)
        ≤ ∫ ζ, ‖u_f ζ‖ ^ 2 ∂(Measure.pi P_i) :=
          integral_mono hK_uf_int huf_sq_int fun ζ ↦ weightedNormSq_consensusMat_le_norm_sq n d _
      _ = α ^ 2 * ∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2
            ∂(Measure.pi P_i) := by
          have heq : (fun ζ ↦ ‖u_f ζ‖ ^ 2) = fun ζ ↦
              α ^ 2 * ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2 := by
            ext ζ; dsimp only [u_f]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
          rw [heq, integral_const_mul]
      _ ≤ α ^ 2 * ∑ i : Fin n, σ i ^ 2 :=
          mul_le_mul_of_nonneg_left (hvar.integral_norm_stackedStocGrad_sub_sq_le x) (sq_nonneg α)
      _ = α ^ 2 * (n : ℝ) * avgVar σ := by rw [← mul_avgVar_eq_sum hn σ, mul_assoc]
  have hxzeta_int : Integrable x_zeta (Measure.pi P_i) := (integrable_const x_det).add huf_int
  have hxzeta_sq_int : Integrable (fun ζ ↦ ‖x_zeta ζ‖ ^ 2) (Measure.pi P_i) := by
    refine ((integrable_const (2 * ‖x_det‖ ^ 2)).add (huf_sq_int.const_mul 2)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hxzeta_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_add_sq_le_two x_det (u_f ζ)
  have hβδa_sq_int : Integrable (fun ω_a ↦ ‖β • δ_a ω_a‖ ^ 2) P_a := by
    have heq : (fun ω_a ↦ ‖β • δ_a ω_a‖ ^ 2) = fun ω_a ↦ β ^ 2 * ‖δ_a ω_a‖ ^ 2 := by
      ext ω_a; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]; exact hδa_sq_int.const_mul (β ^ 2)
  have hγδa_sq_int : Integrable (fun ω_a ↦ ‖γ • δ_a ω_a‖ ^ 2) P_a := by
    have heq : (fun ω_a ↦ ‖γ • δ_a ω_a‖ ^ 2) = fun ω_a ↦ γ ^ 2 * ‖δ_a ω_a‖ ^ 2 := by
      ext ω_a; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]; exact hδa_sq_int.const_mul (γ ^ 2)
  have hnoise_right_le : ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      K.weightedInner (x_step ω) (β • δ_a ω.2) ∂((Measure.pi P_i).prod P_a) ≤ 0 := by
    have hsplit : ∀ ω : (∀ i, Ξ_i i) × Ξ_a,
        K.weightedInner (x_step ω) (β • δ_a ω.2) =
          (K.weightedInner x_det (β • δ_a ω.2) + K.weightedInner (u_f ω.1) (β • δ_a ω.2)) -
            γ * β * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (δ_a ω.2) := fun ω ↦ by
      rw [hx_eq ω, matWeightedInner_sub_left]
      change K.weightedInner (x_det + u_f ω.1) (β • δ_a ω.2) -
          K.weightedInner (γ • δ_a ω.2) (β • δ_a ω.2) = _
      rw [Matrix.weightedInner_add_left,
        Matrix.weightedInner_smul_left K γ (δ_a ω.2) (β • δ_a ω.2), star_trivial,
        Matrix.weightedInner_smul_right K β (δ_a ω.2) (δ_a ω.2),
        ← matWeightedNormSq_eq_weightedInner]
      ring
    have ht1_int : Integrable (fun ω_a ↦ K.weightedInner x_det (β • δ_a ω_a)) P_a := by
      have heq : (fun ω_a ↦ K.weightedInner x_det (β • δ_a ω_a)) =
          fun ω_a ↦ β * inner ℝ (K.toEuclideanLin x_det) (δ_a ω_a) := by
        ext ω_a
        rw [Matrix.weightedInner_smul_right, Matrix.weightedInner_def, inner_toEuclideanLin_right,
          hK_symm.eq]
      rw [heq]; exact ((innerSL ℝ (K.toEuclideanLin x_det)).integrable_comp hδa_int).const_mul β
    have ht1_zero : ∫ ω : (∀ i, Ξ_i i) × Ξ_a, K.weightedInner x_det (β • δ_a ω.2)
        ∂((Measure.pi P_i).prod P_a) = 0 := by
      rw [integral_prod_symm _ (ht1_int.comp_snd (Measure.pi P_i))]
      simp only [integral_const, probReal_univ, one_smul]
      have heq : (fun ω_a ↦ K.weightedInner x_det (β • δ_a ω_a)) =
          fun ω_a ↦ β * inner ℝ (K.toEuclideanLin x_det) (δ_a ω_a) := by
        ext ω_a
        rw [Matrix.weightedInner_smul_right, Matrix.weightedInner_def, inner_toEuclideanLin_right,
          hK_symm.eq]
      rw [heq, integral_const_mul]
      have hc := (innerSL ℝ (K.toEuclideanLin x_det)).integral_comp_comm hδa_int
      simp only [innerSL_apply_apply, hδa_zero, map_zero] at hc
      rw [hc, mul_zero]
    have ht2_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        K.weightedInner (u_f ω.1) (β • δ_a ω.2)) ((Measure.pi P_i).prod P_a) :=
      integrable_weightedInner_of_norm_sq K (huf_int.comp_fst P_a)
        ((hδa_int.smul β).comp_snd (Measure.pi P_i)) (huf_sq_int.comp_fst P_a)
        (hβδa_sq_int.comp_snd (Measure.pi P_i))
    have ht2_zero : ∫ ω : (∀ i, Ξ_i i) × Ξ_a, K.weightedInner (u_f ω.1) (β • δ_a ω.2)
        ∂((Measure.pi P_i).prod P_a) = 0 := by
      rw [integral_prod _ ht2_int]
      have h0 : ∀ ζ, ∫ ω_a, K.weightedInner (u_f ζ) (β • δ_a ω_a) ∂P_a = 0 := fun ζ ↦ by
        have heq : (fun ω_a ↦ K.weightedInner (u_f ζ) (β • δ_a ω_a)) =
            fun ω_a ↦ β * inner ℝ (K.toEuclideanLin (u_f ζ)) (δ_a ω_a) := by
          ext ω_a
          rw [Matrix.weightedInner_smul_right, Matrix.weightedInner_def, inner_toEuclideanLin_right,
            hK_symm.eq]
        rw [heq, integral_const_mul]
        have hc := (innerSL ℝ (K.toEuclideanLin (u_f ζ))).integral_comp_comm hδa_int
        simp only [innerSL_apply_apply, hδa_zero, map_zero] at hc
        rw [hc, mul_zero]
      simp [h0]
    have ht12_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        K.weightedInner x_det (β • δ_a ω.2) + K.weightedInner (u_f ω.1) (β • δ_a ω.2))
        ((Measure.pi P_i).prod P_a) :=
      (ht1_int.comp_snd (Measure.pi P_i)).add ht2_int
    have ht3_prod : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        γ * β * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (δ_a ω.2))
        ((Measure.pi P_i).prod P_a) :=
      ((integrable_weightedNormSq_of_norm_sq K hδa_int hδa_sq_int).const_mul
        (γ * β)).comp_snd (Measure.pi P_i)
    have hsplit_fun : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ K.weightedInner (x_step ω) (β • δ_a ω.2)) =
        fun ω ↦ (K.weightedInner x_det (β • δ_a ω.2) + K.weightedInner (u_f ω.1) (β • δ_a ω.2)) -
          γ * β * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (δ_a ω.2) := funext hsplit
    rw [hsplit_fun, integral_sub ht12_int ht3_prod,
      integral_add (ht1_int.comp_snd (Measure.pi P_i)) ht2_int, ht1_zero, ht2_zero, add_zero,
      zero_sub, neg_nonpos]
    exact integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hγ0 hβ0)
      (matWeightedNormSq_nonneg_of_posSemidef hK_psd _)
  have hvdet_int : Integrable v_det (Measure.pi P_i) :=
    (integrable_const (v + β • L_R.toEuclideanLin x)).add (hΔg_int.smul (α / η))
  have hvdet_sq_int : Integrable (fun ζ ↦ ‖v_det ζ‖ ^ 2) (Measure.pi P_i) := by
    refine ((integrable_const (2 * ‖v + β • L_R.toEuclideanLin x‖ ^ 2)).add
        (hΔg_sq_int.const_mul (2 * (α / η) ^ 2))).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hvdet_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 := norm_add_sq_le_two (v + β • L_R.toEuclideanLin x) ((α / η) • Δg ζ)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    dsimp only [v_det, Pi.add_apply]; linarith
  have hx_int : Integrable x_step ((Measure.pi P_i).prod P_a) :=
    ((hxzeta_int.comp_fst P_a).sub ((hδa_int.smul γ).comp_snd (Measure.pi P_i))).congr
      (Filter.Eventually.of_forall fun ω ↦ (hx_eq ω).symm)
  have hx_sq_int : Integrable (fun ω ↦ ‖x_step ω‖ ^ 2) ((Measure.pi P_i).prod P_a) := by
    refine (((hxzeta_sq_int.const_mul 2).comp_fst P_a).add
        ((hγδa_sq_int.const_mul 2).comp_snd (Measure.pi P_i))).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hx_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hx_eq ω]
    have hsub := norm_add_sq_le_two (x_zeta ω.1) (-(γ • δ_a ω.2))
    rwa [← sub_eq_add_neg, norm_neg] at hsub
  have hmain_part_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      K.weightedInner (x_step ω) (v_det ω.1)) ((Measure.pi P_i).prod P_a) :=
    integrable_weightedInner_of_norm_sq K hx_int (hvdet_int.comp_fst P_a) hx_sq_int
      (hvdet_sq_int.comp_fst P_a)
  have hnoise_part_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      K.weightedInner (x_step ω) (β • δ_a ω.2)) ((Measure.pi P_i).prod P_a) :=
    integrable_weightedInner_of_norm_sq K hx_int ((hδa_int.smul β).comp_snd (Measure.pi P_i))
      hx_sq_int (hβδa_sq_int.comp_snd (Measure.pi P_i))
  have hsplit_top : ∫ ω, K.weightedInner (x_step ω) (v_step ω) ∂((Measure.pi P_i).prod P_a) ≤
      ∫ ω, K.weightedInner (x_step ω) (v_det ω.1) ∂((Measure.pi P_i).prod P_a) := by
    have heq : (fun ω ↦ K.weightedInner (x_step ω) (v_step ω)) = fun ω ↦
        K.weightedInner (x_step ω) (v_det ω.1) + K.weightedInner (x_step ω) (β • δ_a ω.2) := by
      ext ω; rw [hv_eq ω, Matrix.weightedInner_add_right]
    rw [heq, integral_add hmain_part_int hnoise_part_int]
    linarith [hnoise_right_le]
  have hzeta_vdet_int : Integrable (fun ζ ↦ K.weightedInner (x_zeta ζ) (v_det ζ))
      (Measure.pi P_i) :=
    integrable_weightedInner_of_norm_sq K hxzeta_int hvdet_int hxzeta_sq_int hvdet_sq_int
  have hδa_vdet_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      K.weightedInner (γ • δ_a ω.2) (v_det ω.1)) ((Measure.pi P_i).prod P_a) :=
    integrable_weightedInner_of_norm_sq K ((hδa_int.smul γ).comp_snd (Measure.pi P_i))
      (hvdet_int.comp_fst P_a) (hγδa_sq_int.comp_snd (Measure.pi P_i))
      (hvdet_sq_int.comp_fst P_a)
  have hδa_vdet_zero : ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      K.weightedInner (γ • δ_a ω.2) (v_det ω.1) ∂((Measure.pi P_i).prod P_a) = 0 := by
    rw [integral_prod _ hδa_vdet_int]
    have h0 : ∀ ζ, ∫ ω_a, K.weightedInner (γ • δ_a ω_a) (v_det ζ) ∂P_a = 0 := fun ζ ↦ by
      have heq : (fun ω_a ↦ K.weightedInner (γ • δ_a ω_a) (v_det ζ)) =
          fun ω_a ↦ γ * inner ℝ (K.toEuclideanLin (v_det ζ)) (δ_a ω_a) := by
        ext ω_a
        rw [Matrix.weightedInner_smul_left, star_trivial, Matrix.weightedInner_def,
          real_inner_comm]
      rw [heq, integral_const_mul]
      have hc := (innerSL ℝ (K.toEuclideanLin (v_det ζ))).integral_comp_comm hδa_int
      simp only [innerSL_apply_apply, hδa_zero, map_zero] at hc
      rw [hc, mul_zero]
    simp [h0]
  have hreduce_zeta : ∫ ω, K.weightedInner (x_step ω) (v_det ω.1) ∂((Measure.pi P_i).prod P_a) =
      ∫ ζ, K.weightedInner (x_zeta ζ) (v_det ζ) ∂(Measure.pi P_i) := by
    have heq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ K.weightedInner (x_step ω) (v_det ω.1)) =
        fun ω ↦ K.weightedInner (x_zeta ω.1) (v_det ω.1) -
          K.weightedInner (γ • δ_a ω.2) (v_det ω.1) := by
      ext ω; rw [hx_eq ω, matWeightedInner_sub_left]
    rw [heq, integral_sub (hzeta_vdet_int.comp_fst P_a) hδa_vdet_int, hδa_vdet_zero, sub_zero,
      integral_prod _ (hzeta_vdet_int.comp_fst P_a)]
    simp
  have huf_v_zero :
      ∫ ζ, K.weightedInner (u_f ζ) (v + β • L_R.toEuclideanLin x) ∂(Measure.pi P_i) = 0 := by
    have heq : (fun ζ ↦ K.weightedInner (u_f ζ) (v + β • L_R.toEuclideanLin x)) =
        fun ζ ↦ inner ℝ (K.toEuclideanLin (v + β • L_R.toEuclideanLin x)) (u_f ζ) := by
      ext ζ; rw [Matrix.weightedInner_def, real_inner_comm]
    rw [heq]
    have hc := (innerSL ℝ (K.toEuclideanLin (v + β • L_R.toEuclideanLin x))).integral_comp_comm
      huf_int
    simpa only [innerSL_apply_apply, huf_zero, map_zero] using hc
  have huf_v_int : Integrable (fun ζ ↦ K.weightedInner (u_f ζ) (v + β • L_R.toEuclideanLin x))
      (Measure.pi P_i) :=
    integrable_weightedInner_of_norm_sq K huf_int (integrable_const _) huf_sq_int
      (integrable_const _)
  let c_det := ((α - η) / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
    (K - (γ + η * β) • L_R).weightedInner x v +
    (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2) / (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x
  have hp1 : Integrable (fun ζ ↦ K.weightedInner (u_f ζ) (v + β • L_R.toEuclideanLin x) + c_det)
      (Measure.pi P_i) := huf_v_int.add (integrable_const c_det)
  have hp2 : Integrable
      (fun ζ ↦ (α / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ))
      (Measure.pi P_i) :=
    hK_uf_int.const_mul (α / (2 * η))
  have hp12 : Integrable (fun ζ ↦
      (K.weightedInner (u_f ζ) (v + β • L_R.toEuclideanLin x) + c_det) +
        (α / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ))
      (Measure.pi P_i) := hp1.add hp2
  have hp3 : Integrable (fun ζ ↦ (5 * α / (2 * η)) * ‖Δg ζ‖ ^ 2) (Measure.pi P_i) :=
    hΔg_sq_int.const_mul (5 * α / (2 * η))
  have hstep2 : ∫ ζ, K.weightedInner (x_zeta ζ) (v_det ζ) ∂(Measure.pi P_i) ≤
      c_det + (α / (2 * η)) *
          ∫ ζ, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ) ∂(Measure.pi P_i) +
        (5 * α / (2 * η)) * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) := by
    calc ∫ ζ, K.weightedInner (x_zeta ζ) (v_det ζ) ∂(Measure.pi P_i)
        ≤ ∫ ζ, (((K.weightedInner (u_f ζ) (v + β • L_R.toEuclideanLin x) + c_det) +
            (α / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ)) +
            (5 * α / (2 * η)) * ‖Δg ζ‖ ^ 2) ∂(Measure.pi P_i) :=
          integral_mono hzeta_vdet_int (hp12.add hp3) fun ζ ↦
            fspdaSa_xv_inner_pw hsmooth hspec hn hα0 hα1 hβ0 hη0 hη1 hγ0 hγ_lap x v (u_f ζ) (Δg ζ)
      _ = c_det + (α / (2 * η)) *
            ∫ ζ, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ) ∂(Measure.pi P_i) +
            (5 * α / (2 * η)) * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) := by
          rw [integral_add hp12 hp3, integral_add hp1 hp2,
            integral_add huf_v_int (integrable_const c_det), huf_v_zero, zero_add,
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have huf_term : (α / (2 * η)) *
      ∫ ζ, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ) ∂(Measure.pi P_i) ≤
      (α ^ 3 * (n : ℝ) / (2 * η)) * avgVar σ := by
    refine (mul_le_mul_of_nonneg_left hK_uf_le (by positivity)).trans_eq ?_
    field_simp [hη0.ne']
  have hupd := fspdaSa_update_err P_i hsmooth hvar hn hA0 α η γ x lam 0
  have hdg_term : (5 * α / (2 * η)) * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      (10 * α ^ 3 * L ^ 2 / (2 * η)) * avgVar σ +
        (10 * α ^ 3 * L ^ 2 * (n : ℝ) / η) * ‖globalGrad gradf (netAvg x)‖ ^ 2 +
        (20 * α ^ 3 * L ^ 4 / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    refine (mul_le_mul_of_nonneg_left hupd (by positivity)).trans_eq ?_
    field_simp [hn_pos.ne', hη0.ne']; ring
  dsimp only [c_det, L_R] at hstep2
  have hc_x : (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2) / (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) +
      (20 * α ^ 3 * L ^ 4 / (2 * η)) =
      β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2 := by
    field_simp [hη0.ne']; ring
  have hc_σ : (α ^ 3 * (n : ℝ) / (2 * η)) + (10 * α ^ 3 * L ^ 2 / (2 * η)) =
      (10 * α ^ 3 * L ^ 2 + α ^ 3 * (n : ℝ)) / (2 * η) := by
    field_simp [hη0.ne']; ring
  have hc_x' := congrArg (· * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) hc_x
  have hc_σ' := congrArg (· * avgVar σ) hc_σ
  linarith

/-- Verbatim Lemma C.4 one-step conditional expectation bound for the
primal-dual $\mathbf{K}$-inner product under `FSPDA-SA` over `(Measure.pi P_i).prod P_a`, retaining
the nonnegative $\alpha \gamma^2 \sigma_A^2 \rho_{\max} / (2\eta)$ term from the source display. -/
theorem fspdaSa_xv_inner_verbatim {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    {α β η γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 ≤ γ) (hγ_lap : γ ≤ ρ_min / ρ_max ^ 2)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      (consensusMat n d).weightedInner
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (dualTrackVec α η gradf A
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
          (fspdaSaDualStep β A x lam (mask ω.2))) ∂((Measure.pi P_i).prod P_a) ≤
    ((α - η) / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
        (dualTrackVec α η gradf A x lam) +
      (consensusMat n d - (γ + η * β) • (Aᵀ * expectedMask P_a mask * A)).weightedInner x
        (dualTrackVec α η gradf A x lam) +
      (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 * ρ_max + 20 * α ^ 3 * L ^ 4) /
        (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
      ((10 * α ^ 3 * L ^ 2 + α ^ 3 * (n : ℝ)) / (2 * η)) * avgVar σ +
      (10 * α ^ 3 * L ^ 2 * (n : ℝ) / η) * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
  refine (fspdaSa_xv_inner_tight P_i P_a hsmooth hspec hvar hvarA.1 hn hα0 hα1 hβ0 hη0 hη1
    hγ0 hγ_lap x lam).trans ?_
  have hρmax_pos : 0 < ρ_max := lt_of_lt_of_le hspec.1 hspec.2.1
  have hσA_nn : 0 ≤ σ_A := hvarA.2.1
  have hnn : 0 ≤ (α * γ ^ 2 * σ_A ^ 2 * ρ_max / (2 * η)) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x :=
    mul_nonneg (by positivity)
      (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x)
  have halg : (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
      η * β ^ 2 * ρ_max ^ 2 / 2) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
      (α * γ ^ 2 * σ_A ^ 2 * ρ_max / (2 * η)) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x =
      (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 * ρ_max + 20 * α ^ 3 * L ^ 4) /
        (2 * η) + η * β ^ 2 * ρ_max ^ 2 / 2) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
    field_simp [hη0.ne']; ring
  linarith

/-- One-step conditional expectation bound for the primal-dual $\mathbf{K}$-inner product
$\langle \mathbf{x}^{t+1} \mid \mathbf{v}^{t+1}\rangle_{\mathbf{K}}$ under `FSPDA-SA` over
`(Measure.pi P_i).prod P_a`, retaining the $\alpha \gamma^2 \sigma_A^2 / (2\eta)$ term consumed by
the Lyapunov assembly in `FspdaSaPotential`. -/
theorem fspdaSa_xv_inner {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    {α β η γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 ≤ γ) (hγ_lap : γ ≤ ρ_min / ρ_max ^ 2)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let v := dualTrackVec α η gradf A x lam
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      K.weightedInner
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (dualTrackVec α η gradf A
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
          (fspdaSaDualStep β A x lam (mask ω.2))) ∂((Measure.pi P_i).prod P_a) ≤
    ((α - η) / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
      (K - (γ + η * β) • (Aᵀ * R * A)).weightedInner x v +
      (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
      ((10 * α ^ 3 * L ^ 2 + α ^ 3 * (n : ℝ)) / (2 * η)) * avgVar σ +
      (10 * α ^ 3 * L ^ 2 * (n : ℝ) / η) * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
  intro R K v
  refine (fspdaSa_xv_inner_tight P_i P_a hsmooth hspec hvar hvarA.1 hn hα0 hα1 hβ0 hη0 hη1
    hγ0 hγ_lap x lam).trans ?_
  have hσA_nn : 0 ≤ σ_A := hvarA.2.1
  have hnn : 0 ≤ (α * γ ^ 2 * σ_A ^ 2 / (2 * η)) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x :=
    mul_nonneg (by positivity)
      (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x)
  have halg : (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
      η * β ^ 2 * ρ_max ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
      (α * γ ^ 2 * σ_A ^ 2 / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x =
      (β * ρ_max + (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    field_simp [hη0.ne']; ring
  linarith

end Papers.arxiv_2410_18774

end
