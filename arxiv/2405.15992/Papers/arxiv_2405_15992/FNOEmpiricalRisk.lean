module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2405_15992.FNOArchitecture
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all Papers.arxiv_2405_15992.FNOArchitecture
import all Papers.arxiv_2405_15992.FNOLayers

/-!
# Empirical Risk, Hilbert Retraction Covering, and Relative Bernstein Bounds (`arXiv:2405.15992v2`)

This module develops the statistical learning theory machinery for Section 3.0.3 and Appendix
E.1–E.3 of Kovachki, Lanthaler, and Mhaskar (`paper.tex`, lines 660–710, 1535–1686, and
1815–2125):

* **Risks & ERM Decoder**: empirical risk `empiricalRisk` ($\widehat{\mathcal{L}}$), population
  risk `populationRisk` ($\mathcal{L}$), and the Weierstrass empirical risk minimizer decoder
  `ermDecoder` taking values in `fnoSigmaPrime` from sample values `(u_j, y_j)` alone.
* **Hilbert Radial Retraction**: `lipschitzWith_one_radialRetraction` proves that
  `TauCeti.radialRetraction r` is `1`-Lipschitz in any real inner product space, yielding
  `retractContinuousMap` to project external cover centers into closed balls cleanly.
* **Approximation & Lipschitz Lemmas**: `lem_coveringW1`, `lem_erm_decomp`,
  `lem_erm_decomp_one_sided`, `lem_LLip_empirical`, `lem_LLip_population`, and `lem_flip`.
* **One-Sided Non-Negative Bernstein & Uniform Estimation Bounds**: `bernstein_nonneg_tail`,
  `bernstein_relative`, `lem_estprob`, and `cor_estprob`.

## Main declarations

* `Papers.«arxiv-2405.15992».empiricalRisk`, `Papers.«arxiv-2405.15992».populationRisk`
* `Papers.«arxiv-2405.15992».ermDecoder`
* `Papers.«arxiv-2405.15992».lipschitzWith_one_radialRetraction`,
  `Papers.«arxiv-2405.15992».retractContinuousMap`
* `Papers.«arxiv-2405.15992».lem_coveringW1`, `Papers.«arxiv-2405.15992».lem_erm_decomp`,
  `Papers.«arxiv-2405.15992».lem_LLip_empirical`, `Papers.«arxiv-2405.15992».lem_LLip_population`,
  `Papers.«arxiv-2405.15992».lem_flip`
* `Papers.«arxiv-2405.15992».bernstein_nonneg_tail`,
  `Papers.«arxiv-2405.15992».bernstein_relative`
* `Papers.«arxiv-2405.15992».lem_estprob`, `Papers.«arxiv-2405.15992».cor_estprob`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`):
  - Section 3.0.3 (lines 677–692): `eq:hL`, `eq:erm`, `eq:cL`.
  - Section 3.0.3 & Appendix E.1–E.3 (lines 1535–1686, 1815–2125): Lemma E.1 (`lem:erm-decomp`),
    Lemma E.2 (`eq:bernstein-relative`), Lemma E.3 (`lem:estprob`), Corollary E.4 (`cor:estprob`),
    Lemma E.7 (`lem:coveringW1`), Lemma E.8 (`lem:LLip`), Lemma E.9 (`lem:flip`), and
    `eq:bernstein`.

## Formalization notes

* Appendix E.3 (`paper.tex`, lines 2129–2159) gives an alternative quadratic-in-`ε` proof attempt
  for `cor:estprob` with constant `37ε`; we deduce the exact stated `cor:estprob` (lines 1674–1686)
  directly from `lem:estprob` by setting `α = 1 / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

/-! ### 1. Empirical Risk, Population Risk, and ERM Decoder -/

section RisksAndERM

variable {d din dout : ℕ} {𝒦 : Set (SpatialL2 d din)}

/-- Empirical mean-squared risk $\widehat{\mathcal{L}}(\Psi; \mathcal{G}) =
\frac{1}{n} \sum_{j=1}^n \|\Psi(u_j) - \mathcal{G}(u_j)\|_{L^2}^2$. -/
def empiricalRisk {n : ℕ} (u : Fin n → 𝒦) (Ψ G : C(𝒦, SpatialL2 d dout)) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, ‖Ψ (u j) - G (u j)‖ ^ 2

theorem empiricalRisk_def {n : ℕ} (u : Fin n → 𝒦) (Ψ G : C(𝒦, SpatialL2 d dout)) :
    empiricalRisk u Ψ G = (1 / (n : ℝ)) * ∑ j : Fin n, ‖Ψ (u j) - G (u j)‖ ^ 2 := by rfl

@[simp]
theorem empiricalRisk_nonneg {n : ℕ} (u : Fin n → 𝒦) (Ψ G : C(𝒦, SpatialL2 d dout)) :
    0 ≤ empiricalRisk u Ψ G := by
  rw [empiricalRisk_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem empiricalRisk_le_dist_sq [CompactSpace 𝒦] {n : ℕ} (u : Fin n → 𝒦)
    (Ψ G : C(𝒦, SpatialL2 d dout)) :
    empiricalRisk u Ψ G ≤ dist Ψ G ^ 2 := by
  rw [empiricalRisk_def]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ j : Fin n, ‖Ψ (u j) - G (u j)‖ ^ 2 ≤ (n : ℝ) * dist Ψ G ^ 2 := by
      calc ∑ j : Fin n, ‖Ψ (u j) - G (u j)‖ ^ 2
          ≤ ∑ _j : Fin n, dist Ψ G ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist (u j)
        _ = (n : ℝ) * dist Ψ G ^ 2 := by simp
    calc (1 / (n : ℝ)) * ∑ j : Fin n, ‖Ψ (u j) - G (u j)‖ ^ 2
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * dist Ψ G ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = dist Ψ G ^ 2 := by field_simp [hn_pos.ne']

/-- Population mean-squared risk $\mathcal{L}(\Psi; \mathcal{G}) =
\mathbb{E}_{u \sim \mu}[\|\Psi(u) - \mathcal{G}(u)\|_{L^2}^2]$. -/
def populationRisk [MeasurableSpace 𝒦] (μ : Measure 𝒦)
    (Ψ G : C(𝒦, SpatialL2 d dout)) : ℝ :=
  ∫ u : 𝒦, ‖Ψ u - G u‖ ^ 2 ∂μ

theorem populationRisk_def [MeasurableSpace 𝒦] (μ : Measure 𝒦)
    (Ψ G : C(𝒦, SpatialL2 d dout)) :
    populationRisk μ Ψ G = ∫ u : 𝒦, ‖Ψ u - G u‖ ^ 2 ∂μ := by rfl

@[simp]
theorem populationRisk_nonneg [MeasurableSpace 𝒦] (μ : Measure 𝒦)
    (Ψ G : C(𝒦, SpatialL2 d dout)) :
    0 ≤ populationRisk μ Ψ G := by
  rw [populationRisk_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem integrable_sq_norm_sub [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsFiniteMeasure μ] (Ψ G : C(𝒦, SpatialL2 d dout)) :
    Integrable (fun u : 𝒦 ↦ ‖Ψ u - G u‖ ^ 2) μ := by
  have hcont : Continuous (fun u : 𝒦 ↦ ‖Ψ u - G u‖ ^ 2) :=
    ((Ψ.continuous.sub G.continuous).norm).pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem populationRisk_le_dist_sq [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsProbabilityMeasure μ] (Ψ G : C(𝒦, SpatialL2 d dout)) :
    populationRisk μ Ψ G ≤ dist Ψ G ^ 2 := by
  rw [populationRisk_def]
  calc ∫ u : 𝒦, ‖Ψ u - G u‖ ^ 2 ∂μ
      ≤ ∫ _u : 𝒦, dist Ψ G ^ 2 ∂μ := by
        refine integral_mono (integrable_sq_norm_sub μ Ψ G) (integrable_const _) fun u ↦ ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist u
    _ = dist Ψ G ^ 2 := by simp

theorem populationRisk_le_nine [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsProbabilityMeasure μ] {Ψ G : C(𝒦, SpatialL2 d dout)}
    (hΨ : ‖Ψ‖ ≤ 2) (hG : ‖G‖ ≤ 1) :
    populationRisk μ Ψ G ≤ 9 := by
  refine (populationRisk_le_dist_sq μ Ψ G).trans ?_
  have hdist : dist Ψ G ≤ 3 := by
    calc dist Ψ G ≤ dist Ψ 0 + dist 0 G := dist_triangle Ψ 0 G
      _ = ‖Ψ‖ + ‖G‖ := by rw [dist_zero_right, dist_zero_left]
      _ ≤ 2 + 1 := add_le_add hΨ hG
      _ = 3 := by norm_num
  exact (pow_le_pow_left₀ dist_nonneg hdist 2).trans (by norm_num)

theorem empiricalRisk_le_nine [CompactSpace 𝒦] {n : ℕ} (u : Fin n → 𝒦)
    {Ψ G : C(𝒦, SpatialL2 d dout)} (hΨ : ‖Ψ‖ ≤ 2) (hG : ‖G‖ ≤ 1) :
    empiricalRisk u Ψ G ≤ 9 := by
  refine (empiricalRisk_le_dist_sq u Ψ G).trans ?_
  have hdist : dist Ψ G ≤ 3 := by
    calc dist Ψ G ≤ dist Ψ 0 + dist 0 G := dist_triangle Ψ 0 G
      _ = ‖Ψ‖ + ‖G‖ := by rw [dist_zero_right, dist_zero_left]
      _ ≤ 2 + 1 := add_le_add hΨ hG
      _ = 3 := by norm_num
  exact (pow_le_pow_left₀ dist_nonneg hdist 2).trans (by norm_num)

private lemma continuous_empiricalRisk_targets [CompactSpace 𝒦] {n : ℕ}
    (u : Fin n → 𝒦) (y : Fin n → SpatialL2 d dout) :
    Continuous (fun Ψ : C(𝒦, SpatialL2 d dout) ↦
      (1 / (n : ℝ)) * ∑ j : Fin n, ‖Ψ (u j) - y j‖ ^ 2) := by
  have heval : ∀ j : Fin n, Continuous (fun Ψ : C(𝒦, SpatialL2 d dout) ↦ Ψ (u j)) := fun j ↦
    Metric.continuous_iff.mpr fun _ ε hε ↦
      ⟨ε, hε, fun {_} h ↦ (ContinuousMap.dist_apply_le_dist (u j)).trans_lt h⟩
  have hterm : ∀ j : Fin n,
      Continuous (fun Ψ : C(𝒦, SpatialL2 d dout) ↦ ‖Ψ (u j) - y j‖ ^ 2) := fun j ↦
    (((heval j).sub continuous_const).norm).pow 2
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun Ψ : C(𝒦, SpatialL2 d dout) ↦ ∑ j ∈ s, ‖Ψ (u j) - y j‖ ^ 2) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact continuous_const.mul (hsum Finset.univ)

/-- Deterministic empirical risk minimization (ERM) decoder
$\mathcal{D}_n : [L^2(D)]^n \to \Sigma_m' \subset \Sigma_m$, returning a minimizer over
`fnoSigmaPrime σ 𝒦 m` of the empirical squared error at sample points `u` and target values `y`. -/
def ermDecoder (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m n : ℕ}
    (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (u : Fin n → 𝒦) (y : Fin n → SpatialL2 d dout) : C(𝒦, SpatialL2 d dout) :=
  have hS_ne : (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout⟩
  have hS_comp : IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigmaPrime hd σ hσ hσ0 m
  (hS_comp.exists_isMinOn hS_ne (continuous_empiricalRisk_targets u y).continuousOn).choose

theorem ermDecoder_mem_fnoSigmaPrime (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m n : ℕ}
    (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (u : Fin n → 𝒦) (y : Fin n → SpatialL2 d dout) :
    ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u y ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m := by
  classical
  have hS_ne : (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout⟩
  have hS_comp : IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigmaPrime hd σ hσ hσ0 m
  exact (hS_comp.exists_isMinOn hS_ne
    (continuous_empiricalRisk_targets u y).continuousOn).choose_spec.1

theorem ermDecoder_mem_fnoSigma (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m n : ℕ}
    (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (u : Fin n → 𝒦) (y : Fin n → SpatialL2 d dout) :
    ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u y ∈ fnoSigma σ hσ hσ0 𝒦 m :=
  (mem_fnoSigmaPrime_iff.mp (ermDecoder_mem_fnoSigmaPrime hd σ hσ hσ0 𝒦 hm hdin hdout u y)).1

theorem ermDecoder_norm_le (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m n : ℕ}
    (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (u : Fin n → 𝒦) (y : Fin n → SpatialL2 d dout) :
    ‖ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u y‖ ≤ 2 :=
  (mem_fnoSigmaPrime_iff.mp (ermDecoder_mem_fnoSigmaPrime hd σ hσ hσ0 𝒦 hm hdin hdout u y)).2

theorem ermDecoder_isMinOn (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m n : ℕ}
    (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (u : Fin n → 𝒦) (y : Fin n → SpatialL2 d dout) {Ψ : C(𝒦, SpatialL2 d dout)}
    (hΨ : Ψ ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m) :
    (1 / (n : ℝ)) * ∑ j : Fin n,
        ‖ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u y (u j) - y j‖ ^ 2 ≤
      (1 / (n : ℝ)) * ∑ j : Fin n, ‖Ψ (u j) - y j‖ ^ 2 := by
  classical
  have hS_ne : (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout⟩
  have hS_comp : IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigmaPrime hd σ hσ hσ0 m
  exact (hS_comp.exists_isMinOn hS_ne
    (continuous_empiricalRisk_targets u y).continuousOn).choose_spec.2 hΨ

theorem empiricalRisk_ermDecoder_le (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m n : ℕ}
    (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (u : Fin n → 𝒦) (G : C(𝒦, SpatialL2 d dout)) {Ψ : C(𝒦, SpatialL2 d dout)}
    (hΨ : Ψ ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m) :
    empiricalRisk u (ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u (fun j ↦ G (u j))) G ≤
      empiricalRisk u Ψ G := by
  simpa only [empiricalRisk_def] using
    ermDecoder_isMinOn hd σ hσ hσ0 𝒦 hm hdin hdout u (fun j ↦ G (u j)) hΨ

end RisksAndERM

/-! ### 2. Hilbert Radial Retraction (`1`-Lipschitz) -/

section HilbertRetraction

private lemma norm_radialRetraction_sub_le_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r : ℝ} (hr : 0 ≤ r) {x y : H} (hyx : ‖y‖ ≤ ‖x‖) :
    ‖TauCeti.radialRetraction r x - TauCeti.radialRetraction r y‖ ≤ ‖x - y‖ := by
  rcases le_total ‖x‖ r with hxr | hrx
  · rw [TauCeti.radialRetraction_of_norm_le hxr,
      TauCeti.radialRetraction_of_norm_le (hyx.trans hxr)]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [TauCeti.radialRetraction_def]
  have hx_pos : 0 < ‖x‖ := hr_pos.trans_le hrx
  have hsq : ‖TauCeti.radialRetraction r x - TauCeti.radialRetraction r y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [TauCeti.radialRetraction_of_le_norm hrx]
    rcases le_total ‖y‖ r with hyr | hry
    · rw [TauCeti.radialRetraction_of_norm_le hyr, norm_sub_sq_real, norm_sub_sq_real,
        norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne',
        real_inner_smul_left]
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * r :=
        (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hyr hx_pos.le)
      have hfac : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hrx)
      have hcross : (1 - r / ‖x‖) * ⟪x, y⟫_ℝ ≤ (‖x‖ - r) * r := by
        calc (1 - r / ‖x‖) * ⟪x, y⟫_ℝ
            ≤ (1 - r / ‖x‖) * (‖x‖ * r) := mul_le_mul_of_nonneg_left hcs hfac
          _ = (‖x‖ - r) * r := by field_simp [hx_pos.ne']
      nlinarith [sq_nonneg (‖x‖ - r)]
    · have hy_pos : 0 < ‖y‖ := hr_pos.trans_le hry
      rw [TauCeti.radialRetraction_of_le_norm hry, norm_sub_sq_real, norm_sub_sq_real,
        norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne',
        div_mul_cancel₀ _ hy_pos.ne', real_inner_smul_left, real_inner_smul_right]
      have hxy_pos : 0 < ‖x‖ * ‖y‖ := mul_pos hx_pos hy_pos
      have hr2 : r ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
      have hfac : 0 ≤ 1 - r ^ 2 / (‖x‖ * ‖y‖) := sub_nonneg.mpr ((div_le_one hxy_pos).mpr hr2)
      have hcross : (1 - r ^ 2 / (‖x‖ * ‖y‖)) * ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ - r ^ 2 := by
        calc (1 - r ^ 2 / (‖x‖ * ‖y‖)) * ⟪x, y⟫_ℝ
            ≤ (1 - r ^ 2 / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm x y) hfac
          _ = ‖x‖ * ‖y‖ - r ^ 2 := by field_simp [hxy_pos.ne']
      have halg : (r / ‖x‖) * ((r / ‖y‖) * ⟪x, y⟫_ℝ) = (r ^ 2 / (‖x‖ * ‖y‖)) * ⟪x, y⟫_ℝ := by
        ring
      rw [halg]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- In any real inner product space, `TauCeti.radialRetraction r` (`0 ≤ r`) is `1`-Lipschitz. -/
theorem lipschitzWith_one_radialRetraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 1 (TauCeti.radialRetraction (E := H) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · exact norm_radialRetraction_sub_le_inner hr hyx
  · simpa only [norm_sub_rev] using norm_radialRetraction_sub_le_inner hr hxy

/-- Pointwise radial retraction of a continuous Hilbert-valued map onto `closedBall 0 r`. -/
@[expose] def retractContinuousMap {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : ℝ) (hr : 0 ≤ r)
    (Ψ : C(α, H)) : C(α, H) where
  toFun u := TauCeti.radialRetraction r (Ψ u)
  continuous_toFun := (lipschitzWith_one_radialRetraction hr).continuous.comp Ψ.continuous

@[simp]
theorem retractContinuousMap_apply {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : ℝ) (hr : 0 ≤ r)
    (Ψ : C(α, H)) (u : α) :
    retractContinuousMap r hr Ψ u = TauCeti.radialRetraction r (Ψ u) := rfl

theorem norm_retractContinuousMap_le {α H : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℝ} (hr : 0 ≤ r) (Ψ : C(α, H)) :
    ‖retractContinuousMap r hr Ψ‖ ≤ r := by
  refine (ContinuousMap.norm_le _ hr).mpr fun u ↦ ?_
  rw [retractContinuousMap_apply, TauCeti.norm_radialRetraction hr]
  exact min_le_right _ _

theorem retractContinuousMap_of_norm_le {α H : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℝ} (hr : 0 ≤ r) {Ψ : C(α, H)}
    (hΨ : ‖Ψ‖ ≤ r) :
    retractContinuousMap r hr Ψ = Ψ := by
  ext1 u
  rw [retractContinuousMap_apply]
  exact TauCeti.radialRetraction_of_norm_le ((ContinuousMap.norm_coe_le_norm Ψ u).trans hΨ)

theorem dist_retractContinuousMap_le {α H : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : ℝ) (hr : 0 ≤ r) (Ψ₁ Ψ₂ : C(α, H)) :
    dist (retractContinuousMap r hr Ψ₁) (retractContinuousMap r hr Ψ₂) ≤ dist Ψ₁ Ψ₂ := by
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦ ?_
  rw [retractContinuousMap_apply, retractContinuousMap_apply]
  have h1 := (lipschitzWith_one_radialRetraction (H := H) hr).dist_le_mul (Ψ₁ u) (Ψ₂ u)
  rw [NNReal.coe_one, one_mul] at h1
  exact h1.trans (ContinuousMap.dist_apply_le_dist u)

end HilbertRetraction

/-! ### 3. Covering, ERM Decomposition, and Risk Lipschitz Lemmas -/

section StructuralLemmas

variable {d din dout : ℕ}

private lemma bestApproxDist_eq {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    (S : Set C(𝒦, SpatialL2 d dout)) (G : C(𝒦, SpatialL2 d dout)) :
    bestApproxDist S G = sInf {r : ℝ | ∃ Ψ ∈ S, r = dist G Ψ} := by
  rfl

/-- Definitional identity splitting `fnoApproxNorm` into the operator sup-norm and approximation
seminorm. -/
theorem fnoApproxNorm_eq {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ} (G : C(𝒦, SpatialL2 d dout)) :
    fnoApproxNorm σ hσ hσ0 𝒦 γ G = ‖G‖ + fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G := by
  rfl

theorem norm_le_of_mem_fnoApproxUnitBall {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ} {G : C(𝒦, SpatialL2 d dout)}
    (hG : G ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ) : ‖G‖ ≤ 1 := by
  have h1 : ‖G‖ + fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 := by
    rw [← fnoApproxNorm_eq]
    exact (mem_fnoApproxUnitBall_iff.mp hG).2
  linarith [fnoApproxSemiNorm_nonneg σ hσ hσ0 𝒦 γ G]

theorem fnoApproxSemiNorm_le_of_mem_fnoApproxUnitBall {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ}
    {hσ0 : σ 0 = 0} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ}
    {G : C(𝒦, SpatialL2 d dout)} (hG : G ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ) :
    fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 := by
  have h1 : ‖G‖ + fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 := by
    rw [← fnoApproxNorm_eq]
    exact (mem_fnoApproxUnitBall_iff.mp hG).2
  linarith [norm_nonneg G]

private lemma bestApproxDist_fnoSigma_zero (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (m : ℕ+) :
    bestApproxDist (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) 0 = 0 := by
  by_cases h : din ≤ (m : ℕ) ∧ dout ≤ (m : ℕ)
  · have h0 := zero_mem_fnoSigma σ hσ hσ0 𝒦 m.2 h.1 h.2
    exact le_antisymm ((bestApproxDist_le_dist h0).trans_eq (dist_self 0))
      (bestApproxDist_nonneg _ _)
  · have hemp : fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m = ∅ := by
      ext Ψ
      simp only [mem_fnoSigma_iff, mem_fnoClass_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨κ, dc, L, _, _, hdc_le, _, _, _, hdin, hdout, _⟩
      omega
    rw [bestApproxDist_eq, hemp]
    simp

theorem zero_mem_fnoApproxUnitBall (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ) :
    (0 : C(𝒦, SpatialL2 d dout)) ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ := by
  rw [mem_fnoApproxUnitBall_iff]
  have hmem : MemFnoApproxSpace (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ 0 := by
    refine ⟨0, le_rfl, fun m ↦ ?_⟩
    rw [bestApproxDist_fnoSigma_zero, zero_mul]
  have hsemi : fnoApproxSemiNorm (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ 0 ≤ 0 := by
    refine fnoApproxSemiNorm_le_of_mem le_rfl fun m ↦ ?_
    rw [bestApproxDist_fnoSigma_zero, zero_mul]
  have hnorm : fnoApproxNorm (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ 0 ≤ 1 := by
    rw [fnoApproxNorm_eq, norm_zero, zero_add]
    exact hsemi.trans zero_le_one
  exact ⟨hmem, hnorm⟩

/-- For any compact nonempty subset `S` of continuous operators on a compact set `𝒦`, the best
approximation distance `bestApproxDist S G` is attained by some `Ψ ∈ S`. -/
theorem bestApproxDist_attained {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    {S : Set C(𝒦, SpatialL2 d dout)} (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (G : C(𝒦, SpatialL2 d dout)) :
    ∃ Ψ ∈ S, dist G Ψ = bestApproxDist S G := by
  obtain ⟨Ψ, hΨ_mem, hΨ_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_const.dist continuous_id).continuousOn
  refine ⟨Ψ, hΨ_mem, le_antisymm ?_ (bestApproxDist_le_dist hΨ_mem)⟩
  rw [bestApproxDist_eq]
  exact le_csInf ⟨dist G hS_ne.some, hS_ne.some, hS_ne.some_mem, rfl⟩
    fun _ ⟨Ψ', hΨ', hr⟩ ↦ hr ▸ hΨ_min hΨ'

/-- Covering bound on the approximation ball: for $\varepsilon > 0$, $\gamma > 0$, and
$m \ge \max(1, d_{\mathrm{in}}, d_{\mathrm{out}}, \varepsilon^{-1/\gamma})$,
$\mathcal{N}^{\mathrm{ext}}(2\varepsilon, \mathcal{U}(\mathcal{A}^\gamma)) \le
\mathcal{N}^{\mathrm{ext}}(\varepsilon, \Sigma_m)$ in $C(\mathcal{K}; L^2)$. -/
theorem lem_coveringW1 (hd : 1 ≤ d) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (hm_eps : ε ^ (-(1 / γ)) ≤ (m : ℝ)) :
    Metric.externalCoveringNumber (Real.toNNReal (2 * ε))
        (fnoApproxUnitBall (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ) ≤
      Metric.externalCoveringNumber (Real.toNNReal ε)
        (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) := by
  by_cases htop : Metric.externalCoveringNumber (Real.toNNReal ε)
      (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) = ⊤
  · rw [htop]; exact le_top
  · have h𝒦 : IsCompact 𝒦 := isCompact_iff_compactSpace.mpr inferInstance
    have hS_comp : IsCompact (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
      isCompact_fnoSigma hd σ hσ hσ0 h𝒦 m
    have hS_ne : (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
      ⟨0, zero_mem_fnoSigma σ hσ hσ0 𝒦 hm hdin hdout⟩
    have hm_rpow : (m : ℝ) ^ (-γ) ≤ ε := by
      have h1 : (m : ℝ) ^ (-γ) ≤ (ε ^ (-(1 / γ))) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε _) hm_eps (by linarith)
      have h2 : (ε ^ (-(1 / γ))) ^ (-γ) = ε := by
        rw [← Real.rpow_mul hε.le, show -(1 / γ) * -γ = 1 by field_simp [hγ.ne'], Real.rpow_one]
      exact h1.trans_eq h2
    simp only [Metric.externalCoveringNumber, le_iInf_iff]
    intro C hC
    have hcov : Metric.IsCover (Real.toNNReal (2 * ε))
        (fnoApproxUnitBall (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ) C := by
      intro G hG
      have hmem : MemFnoApproxSpace σ hσ hσ0 𝒦 γ G := (mem_fnoApproxUnitBall_iff.mp hG).1
      have hsemi_le1 : fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 :=
        fnoApproxSemiNorm_le_of_mem_fnoApproxUnitBall hG
      let mPlus : ℕ+ := ⟨m, hm⟩
      have hdist_le : bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ ε := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hmul := mul_rpow_bestApproxDist_le_fnoApproxSemiNorm hmem mPlus
        have hm_nat : (mPlus : ℕ) = m := rfl
        have hstep : bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤
            fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G * (m : ℝ) ^ (-γ) := by
          calc bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G
              = (m : ℝ) ^ (-γ) *
                  ((mPlus : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 mPlus) G) := by
                rw [hm_nat, ← mul_assoc, ← Real.rpow_add hm_pos, neg_add_cancel,
                  Real.rpow_zero, one_mul]
            _ ≤ (m : ℝ) ^ (-γ) * fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G :=
                mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hm_pos.le _)
            _ = fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G * (m : ℝ) ^ (-γ) := mul_comm _ _
        exact hstep.trans
          ((mul_le_of_le_one_left (Real.rpow_nonneg hm_pos.le _) hsemi_le1).trans hm_rpow)
      obtain ⟨Ψ, hΨ_mem, hΨ_dist⟩ := bestApproxDist_attained hS_comp hS_ne G
      obtain ⟨c, hc_mem, hc_edist⟩ := hC hΨ_mem
      refine ⟨c, hc_mem, ?_⟩
      change edist G c ≤ (Real.toNNReal (2 * ε) : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc_dist : dist Ψ c ≤ ε := by
        have hc' : edist Ψ c ≤ (Real.toNNReal ε : ℝ≥0∞) := hc_edist
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε.le] at hc'
        exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hc'
      calc dist G c ≤ dist G Ψ + dist Ψ c := dist_triangle G Ψ c
        _ ≤ ε + ε := add_le_add (hΨ_dist.symm ▸ hdist_le) hc_dist
        _ = 2 * ε := by ring
    exact hcov.externalCoveringNumber_le_encard

/-- Two-sided supremum error decomposition for any empirical risk minimizer `Ψ_G ∈ Σ_m'`. -/
theorem lem_erm_decomp (hd : 1 ≤ d) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    {m n : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m) (u : Fin n → 𝒦)
    {G Ψ_G : C(𝒦, SpatialL2 d dout)} (hG : G ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)
    (hΨ_G : Ψ_G ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m)
    (hmin : ∀ Ψ ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m, empiricalRisk u Ψ_G G ≤ empiricalRisk u Ψ G) :
    populationRisk μ Ψ_G G ≤ (m : ℝ) ^ (-2 * γ) +
      2 * sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
          |populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2|) ''
        (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)) := by
  have hS_comp : IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigmaPrime hd σ hσ hσ0 m
  have hS_ne : (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout⟩
  let mPlus : ℕ+ := ⟨m, hm⟩
  have hsemi_le1 : fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 :=
    fnoApproxSemiNorm_le_of_mem_fnoApproxUnitBall hG
  have hbest_le : bestApproxDist (fnoSigmaPrime σ hσ hσ0 𝒦 m) G ≤ (m : ℝ) ^ (-γ) := by
    have hinf := sInf_dist_fnoSigmaPrime_le hd hγ (m := mPlus) hdin hdout hG
    exact hinf.trans (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg m) _) hsemi_le1)
  obtain ⟨Ψ', hΨ'_mem, hΨ'_dist⟩ := bestApproxDist_attained hS_comp hS_ne G
  have hΨ'_bd : dist G Ψ' ≤ (m : ℝ) ^ (-γ) := hΨ'_dist.symm ▸ hbest_le
  have hL_Ψ' : populationRisk μ Ψ' G ≤ (m : ℝ) ^ (-2 * γ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsq : dist Ψ' G ^ 2 ≤ (m : ℝ) ^ (-2 * γ) := by
      rw [dist_comm]
      calc dist G Ψ' ^ 2 ≤ ((m : ℝ) ^ (-γ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hΨ'_bd 2
        _ = (m : ℝ) ^ (-2 * γ) := by
            rw [← Real.rpow_natCast ((m : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hm_pos.le]
            congr 1; push_cast; ring
    exact (populationRisk_le_dist_sq μ Ψ' G).trans hsq
  set E := sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
      |populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2|) ''
    (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ))
  have hBdd : BddAbove ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
      |populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2|) ''
      (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)) := by
    refine ⟨9, ?_⟩
    rintro _ ⟨⟨Ψ, G'⟩, ⟨hΨ, hG'⟩, rfl⟩
    have hΨn : ‖Ψ‖ ≤ 2 := (mem_fnoSigmaPrime_iff.mp hΨ).2
    have hG'n : ‖G'‖ ≤ 1 := norm_le_of_mem_fnoApproxUnitBall hG'
    have hL9 := populationRisk_le_nine μ hΨn hG'n
    have hLh9 := empiricalRisk_le_nine u hΨn hG'n
    exact abs_sub_le_iff.mpr ⟨by linarith [empiricalRisk_nonneg u Ψ G'],
      by linarith [populationRisk_nonneg μ Ψ G']⟩
  have hE_ΨG : populationRisk μ Ψ_G G - empiricalRisk u Ψ_G G ≤ E :=
    (le_abs_self _).trans (le_csSup hBdd ⟨(Ψ_G, G), ⟨hΨ_G, hG⟩, rfl⟩)
  have hE_Ψ' : empiricalRisk u Ψ' G - populationRisk μ Ψ' G ≤ E := by
    have h1 : empiricalRisk u Ψ' G - populationRisk μ Ψ' G ≤
        |populationRisk μ Ψ' G - empiricalRisk u Ψ' G| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact h1.trans (le_csSup hBdd ⟨(Ψ', G), ⟨hΨ'_mem, hG⟩, rfl⟩)
  have h_emp := hmin Ψ' hΨ'_mem
  linarith

/-- One-sided version of `lem_erm_decomp`, proved directly from
`empiricalRisk u Ψ' G ≤ m ^ (-2 * γ)`. -/
theorem lem_erm_decomp_one_sided (hd : 1 ≤ d) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    {m n : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m) (u : Fin n → 𝒦)
    {G Ψ_G : C(𝒦, SpatialL2 d dout)} (hG : G ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)
    (hΨ_G : Ψ_G ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m)
    (hmin : ∀ Ψ ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m, empiricalRisk u Ψ_G G ≤ empiricalRisk u Ψ G) :
    populationRisk μ Ψ_G G ≤ (m : ℝ) ^ (-2 * γ) +
      2 * sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
          populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) ''
        (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)) := by
  have hS_comp : IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigmaPrime hd σ hσ hσ0 m
  have hS_ne : (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout⟩
  let mPlus : ℕ+ := ⟨m, hm⟩
  have hsemi_le1 : fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 :=
    fnoApproxSemiNorm_le_of_mem_fnoApproxUnitBall hG
  have hbest_le : bestApproxDist (fnoSigmaPrime σ hσ hσ0 𝒦 m) G ≤ (m : ℝ) ^ (-γ) :=
    (sInf_dist_fnoSigmaPrime_le hd hγ (m := mPlus) hdin hdout hG).trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg m) _) hsemi_le1)
  obtain ⟨Ψ', hΨ'_mem, hΨ'_dist⟩ := bestApproxDist_attained hS_comp hS_ne G
  have hLhat_Ψ' : empiricalRisk u Ψ' G ≤ (m : ℝ) ^ (-2 * γ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsq : dist Ψ' G ^ 2 ≤ (m : ℝ) ^ (-2 * γ) := by
      rw [dist_comm]
      calc dist G Ψ' ^ 2 ≤ ((m : ℝ) ^ (-γ)) ^ 2 := pow_le_pow_left₀ dist_nonneg
            (hΨ'_dist.symm ▸ hbest_le) 2
        _ = (m : ℝ) ^ (-2 * γ) := by
            rw [← Real.rpow_natCast ((m : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hm_pos.le]
            congr 1; push_cast; ring
    exact (empiricalRisk_le_dist_sq u Ψ' G).trans hsq
  set S1 := sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
      populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) ''
    (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ))
  have hBdd : BddAbove ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
      populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) ''
      (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)) := by
    refine ⟨9, ?_⟩
    rintro _ ⟨⟨Ψ, G'⟩, ⟨hΨ, hG'⟩, rfl⟩
    have hΨn : ‖Ψ‖ ≤ 2 := (mem_fnoSigmaPrime_iff.mp hΨ).2
    have hG'n : ‖G'‖ ≤ 1 := norm_le_of_mem_fnoApproxUnitBall hG'
    linarith [populationRisk_le_nine μ hΨn hG'n, empiricalRisk_nonneg u Ψ G']
  have hS1_ge : populationRisk μ Ψ_G G - empiricalRisk u Ψ_G G ≤ S1 :=
    le_csSup hBdd ⟨(Ψ_G, G), ⟨hΨ_G, hG⟩, rfl⟩
  have hS1_nonneg : 0 ≤ S1 := by
    let z : C(𝒦, SpatialL2 d dout) := 0
    have h0_mem : z ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m :=
      zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout
    have h0U : z ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ :=
      zero_mem_fnoApproxUnitBall σ hσ hσ0 𝒦 γ
    have h0_diff : populationRisk μ z z - empiricalRisk u z z = 0 := by
      simp [populationRisk_def, empiricalRisk_def]
    exact h0_diff ▸ le_csSup hBdd ⟨(z, z), ⟨h0_mem, h0U⟩, rfl⟩
  linarith [hmin Ψ' hΨ'_mem]

private lemma abs_sq_norm_sub_le {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    {Ψ Ψ' G G' : C(𝒦, SpatialL2 d dout)}
    (hΨ : ‖Ψ‖ ≤ 2) (hΨ' : ‖Ψ'‖ ≤ 2) (hG : ‖G‖ ≤ 1) (hG' : ‖G'‖ ≤ 1) (u : 𝒦) :
    |‖Ψ u - G u‖ ^ 2 - ‖Ψ' u - G' u‖ ^ 2| ≤ 6 * (dist Ψ Ψ' + dist G G') := by
  have ha : ‖Ψ u - G u‖ ≤ 3 := by
    calc ‖Ψ u - G u‖ ≤ ‖Ψ u‖ + ‖G u‖ := norm_sub_le (Ψ u) (G u)
      _ ≤ ‖Ψ‖ + ‖G‖ := add_le_add (ContinuousMap.norm_coe_le_norm Ψ u)
            (ContinuousMap.norm_coe_le_norm G u)
      _ ≤ 2 + 1 := add_le_add hΨ hG
      _ = 3 := by norm_num
  have hb : ‖Ψ' u - G' u‖ ≤ 3 := by
    calc ‖Ψ' u - G' u‖ ≤ ‖Ψ' u‖ + ‖G' u‖ := norm_sub_le (Ψ' u) (G' u)
      _ ≤ ‖Ψ'‖ + ‖G'‖ := add_le_add (ContinuousMap.norm_coe_le_norm Ψ' u)
            (ContinuousMap.norm_coe_le_norm G' u)
      _ ≤ 2 + 1 := add_le_add hΨ' hG'
      _ = 3 := by norm_num
  have hfac : ‖Ψ u - G u‖ ^ 2 - ‖Ψ' u - G' u‖ ^ 2 =
      (‖Ψ u - G u‖ + ‖Ψ' u - G' u‖) * (‖Ψ u - G u‖ - ‖Ψ' u - G' u‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hdiff : |‖Ψ u - G u‖ - ‖Ψ' u - G' u‖| ≤ dist Ψ Ψ' + dist G G' := by
    calc |‖Ψ u - G u‖ - ‖Ψ' u - G' u‖|
        ≤ ‖(Ψ u - G u) - (Ψ' u - G' u)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(Ψ u - Ψ' u) - (G u - G' u)‖ := by congr 1; abel
      _ ≤ ‖Ψ u - Ψ' u‖ + ‖G u - G' u‖ := norm_sub_le _ _
      _ = dist (Ψ u) (Ψ' u) + dist (G u) (G' u) := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ dist Ψ Ψ' + dist G G' :=
          add_le_add (ContinuousMap.dist_apply_le_dist u) (ContinuousMap.dist_apply_le_dist u)
  exact (mul_le_mul (add_le_add ha hb |>.trans_eq (by norm_num)) hdiff (abs_nonneg _)
    (by norm_num))

/-- Empirical risk is `6`-Lipschitz in `(Ψ, G)` on `{Ψ | ‖Ψ‖ ≤ 2} × {G | ‖G‖ ≤ 1}`. -/
theorem lem_LLip_empirical {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {n : ℕ} (u : Fin n → 𝒦)
    {Ψ Ψ' G G' : C(𝒦, SpatialL2 d dout)}
    (hΨ : ‖Ψ‖ ≤ 2) (hΨ' : ‖Ψ'‖ ≤ 2) (hG : ‖G‖ ≤ 1) (hG' : ‖G'‖ ≤ 1) :
    |empiricalRisk u Ψ G - empiricalRisk u Ψ' G'| ≤ 6 * (dist Ψ Ψ' + dist G G') := by
  rw [empiricalRisk_def, empiricalRisk_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))]
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_sub_distrib,
      Finset.sum_empty, sub_self, abs_zero, mul_zero, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (1 / (n : ℝ)) * |∑ j : Fin n, (‖Ψ (u j) - G (u j)‖ ^ 2 - ‖Ψ' (u j) - G' (u j)‖ ^ 2)|
        ≤ (1 / (n : ℝ)) * ∑ j : Fin n,
            |‖Ψ (u j) - G (u j)‖ ^ 2 - ‖Ψ' (u j) - G' (u j)‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, 6 * (dist Ψ Ψ' + dist G G') :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ abs_sq_norm_sub_le hΨ hΨ' hG hG' (u j)) (by positivity)
      _ = 6 * (dist Ψ Ψ' + dist G G') := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']

/-- Population risk is `6`-Lipschitz in `(Ψ, G)` on `{Ψ | ‖Ψ‖ ≤ 2} × {G | ‖G‖ ≤ 1}`. -/
theorem lem_LLip_population {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦]
    [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    {Ψ Ψ' G G' : C(𝒦, SpatialL2 d dout)}
    (hΨ : ‖Ψ‖ ≤ 2) (hΨ' : ‖Ψ'‖ ≤ 2) (hG : ‖G‖ ≤ 1) (hG' : ‖G'‖ ≤ 1) :
    |populationRisk μ Ψ G - populationRisk μ Ψ' G'| ≤ 6 * (dist Ψ Ψ' + dist G G') := by
  rw [populationRisk_def, populationRisk_def,
    ← integral_sub (integrable_sq_norm_sub μ Ψ G) (integrable_sq_norm_sub μ Ψ' G')]
  calc |∫ u : 𝒦, (‖Ψ u - G u‖ ^ 2 - ‖Ψ' u - G' u‖ ^ 2) ∂μ|
      = ‖∫ u : 𝒦, (‖Ψ u - G u‖ ^ 2 - ‖Ψ' u - G' u‖ ^ 2) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : 𝒦, ‖‖Ψ u - G u‖ ^ 2 - ‖Ψ' u - G' u‖ ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u : 𝒦, 6 * (dist Ψ Ψ' + dist G G') ∂μ := by
        refine integral_mono ((integrable_sq_norm_sub μ Ψ G).sub
          (integrable_sq_norm_sub μ Ψ' G')).norm (integrable_const _) fun u ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_sq_norm_sub_le hΨ hΨ' hG hG' u
    _ = 6 * (dist Ψ Ψ' + dist G G') := by simp

/-- For $s > 0$, $a, a', b' \ge 0$, and $b \in \mathbb{R}$, the truncated ratio
$f(a, b) = \frac{\max(a - b, 0)}{a + s}$ satisfies the $(1/s)$-Lipschitz difference bound. -/
theorem lem_flip {s a a' b b' : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    |max (a - b) 0 / (a + s) - max (a' - b') 0 / (a' + s)| ≤
      (1 / s) * |a - a'| + (1 / s) * |b - b'| := by
  have hb_step : |max (a - b) 0 / (a + s) - max (a - b') 0 / (a + s)| ≤ (1 / s) * |b - b'| := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < a + s)]
    have hmax : |max (a - b) 0 - max (a - b') 0| ≤ |b - b'| := by
      calc |max (a - b) 0 - max (a - b') 0|
          ≤ |(a - b) - (a - b')| := abs_max_sub_max_le_abs (a - b) (a - b') 0
        _ = |b - b'| := by rw [show (a - b) - (a - b') = -(b - b') by ring, abs_neg]
    calc |max (a - b) 0 - max (a - b') 0| / (a + s)
        ≤ |b - b'| / (a + s) := div_le_div_of_nonneg_right hmax (by linarith)
      _ ≤ |b - b'| / s := div_le_div_of_nonneg_left (abs_nonneg _) hs (by linarith)
      _ = (1 / s) * |b - b'| := by rw [one_div_mul_eq_div]
  have ha_step_aux : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y →
      |max (x - b') 0 / (x + s) - max (y - b') 0 / (y + s)| ≤ (1 / s) * |x - y| := by
    intro x y hx hy hxy
    have hxs : 0 < x + s := by linarith
    have hys : 0 < y + s := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    rcases le_total y b' with hyb | hby
    · have hxb : x ≤ b' := hxy.trans hyb
      rw [max_eq_right (sub_nonpos.mpr hxb), max_eq_right (sub_nonpos.mpr hyb)]
      simp only [zero_div, sub_self, abs_zero, one_div, ge_iff_le]
      positivity
    · rcases le_total x b' with hxb | hbx
      · rw [max_eq_right (sub_nonpos.mpr hxb), max_eq_left (sub_nonneg.mpr hby), zero_div,
          zero_sub, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hby) hys.le)]
        calc (y - b') / (y + s) ≤ (y - x) / (y + s) :=
              div_le_div_of_nonneg_right (by linarith) hys.le
          _ ≤ (y - x) / s := div_le_div_of_nonneg_left (by linarith) hs (by linarith)
          _ = (1 / s) * (y - x) := by rw [one_div_mul_eq_div]
      · rw [max_eq_left (sub_nonneg.mpr hbx), max_eq_left (sub_nonneg.mpr hby)]
        have hdiff : (x - b') / (x + s) - (y - b') / (y + s) =
            -((b' + s) * (y - x)) / ((x + s) * (y + s)) := by
          field_simp [hxs.ne', hys.ne']; ring
        rw [hdiff, abs_div, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by linarith)),
          abs_of_pos (mul_pos hxs hys)]
        have hratio : (b' + s) / (x + s) ≤ 1 :=
          (div_le_one hxs).mpr (by linarith)
        calc (b' + s) * (y - x) / ((x + s) * (y + s))
            = ((b' + s) / (x + s)) * ((y - x) / (y + s)) :=
              (div_mul_div_comm (b' + s) (x + s) (y - x) (y + s)).symm
          _ ≤ 1 * ((y - x) / (y + s)) :=
              mul_le_mul_of_nonneg_right hratio (div_nonneg (by linarith) hys.le)
          _ = (y - x) / (y + s) := one_mul _
          _ ≤ (y - x) / s := div_le_div_of_nonneg_left (by linarith) hs (by linarith)
          _ = (1 / s) * (y - x) := by rw [one_div_mul_eq_div]
  have ha_step : |max (a - b') 0 / (a + s) - max (a' - b') 0 / (a' + s)| ≤ (1 / s) * |a - a'| := by
    rcases le_total a a' with haa | haa
    · exact ha_step_aux a a' ha ha' haa
    · rw [abs_sub_comm (max (a - b') 0 / (a + s)), abs_sub_comm a a']
      exact ha_step_aux a' a ha' ha haa
  calc |max (a - b) 0 / (a + s) - max (a' - b') 0 / (a' + s)|
      ≤ |max (a - b) 0 / (a + s) - max (a - b') 0 / (a + s)| +
          |max (a - b') 0 / (a + s) - max (a' - b') 0 / (a' + s)| := abs_sub_le _ _ _
    _ ≤ (1 / s) * |b - b'| + (1 / s) * |a - a'| := add_le_add hb_step ha_step
    _ = (1 / s) * |a - a'| + (1 / s) * |b - b'| := add_comm _ _

end StructuralLemmas

/-! ### 4. One-Sided Non-Negative Bernstein Inequality (`eq:bernstein`, `eq:bernstein-relative`) -/

section Bernstein

/-- Elementary Taylor upper bound for non-negative `t`:
$\exp(-t) \le 1 - t + \frac{1}{2} t^2$ for all $t \ge 0$. -/
theorem exp_neg_le_one_sub_add_sq_half {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hdiff : Differentiable ℝ φ := by fun_prop
  have hderiv : ∀ x : ℝ, 0 ≤ deriv φ x := by
    intro x
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have hdφ : HasDerivAt φ (-1 + x + Real.exp (-x)) x := by
      simpa [φ, sub_neg_eq_add] using (hd1.fun_add hd2).fun_sub hd3
    rw [hdφ.deriv]
    linarith [Real.add_one_le_exp (-x)]
  have hmono : Monotone φ := monotone_of_deriv_nonneg hdiff hderiv
  have h0 : φ 0 ≤ φ t := hmono ht
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφt : 0 ≤ φ t := hφ0 ▸ h0
  dsimp [φ] at hφt
  linarith

/-- Exponential moment bound for a non-negative bounded random variable on a probability space:
for $\lambda \ge 0$ and $0 \le Y \le B$ a.e.,
$\mathbb{E}[\exp(\lambda(\mathbb{E}[Y] - Y))] \le \exp(\lambda^2 \mathbb{E}[Y^2] / 2)$. -/
theorem integral_exp_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y μ)
    {B : ℝ} (hY_bd : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ B) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * ((∫ x, Y x ∂μ) - Y ω)) ∂μ ≤
      Real.exp (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2) := by
  have hY_mem : MemLp Y 2 μ := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable (max B 0) ?_
    filter_upwards [hY_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2.trans (le_max_left B 0)
  have hY_int : Integrable Y μ := hY_mem.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hY_mem.integrable_sq
  have hexp_meas : AEMeasurable (fun ω ↦ Real.exp (-lam * Y ω)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hY_meas
  have hexp_int : Integrable (fun ω ↦ Real.exp (-lam * Y ω)) μ := by
    refine Integrable.of_bound hexp_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hY_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hω.1
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
  have h2 : Integrable (fun ω ↦ lam * Y ω) μ := hY_int.const_mul lam
  have h12 : Integrable (fun ω ↦ 1 - lam * Y ω) μ := h1.sub h2
  have h3 : Integrable (fun ω ↦ lam ^ 2 * Y ω ^ 2 / 2) μ :=
    (hY2_int.const_mul (lam ^ 2)).div_const 2
  have hpoly_int : Integrable (fun ω ↦ 1 - lam * Y ω + lam ^ 2 * Y ω ^ 2 / 2) μ := h12.add h3
  have hpt : ∀ᵐ ω ∂μ, Real.exp (-lam * Y ω) ≤ 1 - lam * Y ω + lam ^ 2 * Y ω ^ 2 / 2 := by
    filter_upwards [hY_bd] with ω hω
    have hly : 0 ≤ lam * Y ω := mul_nonneg hlam hω.1
    calc Real.exp (-lam * Y ω) = Real.exp (-(lam * Y ω)) := by ring_nf
      _ ≤ 1 - lam * Y ω + (lam * Y ω) ^ 2 / 2 := exp_neg_le_one_sub_add_sq_half hly
      _ = 1 - lam * Y ω + lam ^ 2 * Y ω ^ 2 / 2 := by ring
  have hmean_exp : ∫ ω, Real.exp (-lam * Y ω) ∂μ ≤
      Real.exp (-lam * (∫ x, Y x ∂μ) + lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2) := by
    have hmono := integral_mono_ae hexp_int hpoly_int hpt
    have hlin : ∫ ω, (1 - lam * Y ω + lam ^ 2 * Y ω ^ 2 / 2) ∂μ =
        1 - lam * (∫ x, Y x ∂μ) + lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2 := by
      rw [integral_add h12 h3, integral_sub h1 h2, integral_const, smul_eq_mul,
        show μ.real Set.univ = 1 by simp [Measure.real_def], one_mul,
        integral_const_mul, integral_div, integral_const_mul]
    have hexp_1 := Real.add_one_le_exp (-lam * (∫ x, Y x ∂μ) + lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)
    linarith
  have hfun : (fun ω ↦ Real.exp (lam * ((∫ x, Y x ∂μ) - Y ω))) =
      fun ω ↦ Real.exp (lam * (∫ x, Y x ∂μ)) * Real.exp (-lam * Y ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [hfun, integral_const_mul]
  calc Real.exp (lam * (∫ x, Y x ∂μ)) * ∫ ω, Real.exp (-lam * Y ω) ∂μ
      ≤ Real.exp (lam * (∫ x, Y x ∂μ)) *
          Real.exp (-lam * (∫ x, Y x ∂μ) + lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2) :=
        mul_le_mul_of_nonneg_left hmean_exp (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **One-Sided Non-Negative Bernstein Inequality**: for $n \ge 1$ i.i.d. copies of
$0 \le Y \le B$ and $\beta > 0$,
$\mathbb{P}(\mathbb{E}[Y] - \frac{1}{n} \sum_{j=1}^n Y_j \ge \beta) \le
\exp(-n \beta^2 / (2 \mathbb{E}[Y^2]))$ (and equals `0` when $\mathbb{E}[Y^2] = 0$). -/
theorem bernstein_nonneg_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y μ)
    {B : ℝ} (hY_bd : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ B) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : 0 < β) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {u : Fin n → Ω | β ≤ (∫ ω, Y ω ∂μ) - (1 / (n : ℝ)) * ∑ j : Fin n, Y (u j)} ≤
      if ∫ ω, Y ω ^ 2 ∂μ = 0 then 0
      else Real.exp (-(n : ℝ) * β ^ 2 / (2 * ∫ ω, Y ω ^ 2 ∂μ)) := by
  set P : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  have hEY_mem : MemLp Y 2 μ := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable (max B 0) ?_
    filter_upwards [hY_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2.trans (le_max_left B 0)
  have hY_int : Integrable Y μ := hEY_mem.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hEY_mem.integrable_sq
  have hEY2_nonneg : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  split_ifs with hzero
  · have hY2_ae : (fun ω ↦ Y ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hY2_int).mp hzero
    have hY_ae : Y =ᵐ[μ] 0 := by
      filter_upwards [hY2_ae] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hEY_zero : ∫ ω, Y ω ∂μ = 0 := by
      rw [integral_congr_ae hY_ae]; exact integral_zero _ _
    have hall_ae : ∀ᵐ u ∂P, ∀ j : Fin n, Y (u j) = 0 :=
      ae_all_iff.mpr fun j ↦
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) j).quasiMeasurePreserving.ae
          hY_ae
    have hP0 : P {u : Fin n → Ω | β ≤ (∫ ω, Y ω ∂μ) - (1 / (n : ℝ)) * ∑ j : Fin n, Y (u j)} =
        0 := by
      rw [ae_iff] at hall_ae
      refine measure_mono_null (fun u hu ↦ ?_) hall_ae
      intro hnot
      have hsum0 : ∑ j : Fin n, Y (u j) = 0 := Finset.sum_eq_zero fun j _ ↦ hnot j
      have hu' : β ≤ (∫ ω, Y ω ∂μ) - (1 / (n : ℝ)) * ∑ j : Fin n, Y (u j) := hu
      rw [hEY_zero, hsum0] at hu'
      linarith
    rw [Measure.real_def, hP0, ENNReal.toReal_zero]
  · have hEY2_pos : 0 < ∫ ω, Y ω ^ 2 ∂μ := lt_of_le_of_ne hEY2_nonneg (Ne.symm hzero)
    set lam : ℝ := β / ∫ ω, Y ω ^ 2 ∂μ
    have hlam : 0 ≤ lam := (div_pos hβ hEY2_pos).le
    set g : Ω → ℝ := fun ω ↦ Real.exp (lam * ((∫ x, Y x ∂μ) - Y ω))
    have hg_meas : AEMeasurable g μ :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).measurable.comp_aemeasurable hY_meas
    have hEY_le_B : ∫ x, Y x ∂μ ≤ max B 0 := by
      calc ∫ x, Y x ∂μ ≤ ∫ _x, max B 0 ∂μ := by
            refine integral_mono_ae hY_int (integrable_const _) ?_
            filter_upwards [hY_bd] with ω hω
            exact hω.2.trans (le_max_left B 0)
        _ = max B 0 := by simp
    have hprod_meas : AEMeasurable (fun u : Fin n → Ω ↦ ∏ j : Fin n, g (u j)) P := by
      refine Finset.aemeasurable_fun_prod Finset.univ fun j _ ↦ ?_
      exact hg_meas.comp_quasiMeasurePreserving
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) j).quasiMeasurePreserving
    have hprod_ae_bd : ∀ᵐ u ∂P, ‖∏ j : Fin n, g (u j)‖ ≤ (Real.exp (lam * max B 0)) ^ n := by
      have hall_bd : ∀ᵐ u ∂P, ∀ j : Fin n, 0 ≤ Y (u j) ∧ Y (u j) ≤ B :=
        ae_all_iff.mpr fun j ↦
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) j).quasiMeasurePreserving.ae
            hY_bd
      filter_upwards [hall_bd] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)]
      have hprod_le : ∏ j : Fin n, g (u j) ≤ ∏ _j : Fin n, Real.exp (lam * max B 0) := by
        gcongr with j _
        dsimp [g]; rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (by linarith [(hu j).1]) hlam
      simpa using hprod_le
    have hprod_int : Integrable (fun u : Fin n → Ω ↦ ∏ j : Fin n, g (u j)) P :=
      Integrable.of_bound hprod_meas.aestronglyMeasurable ((Real.exp (lam * max B 0)) ^ n)
        hprod_ae_bd
    have hprod_eq : ∫ u : Fin n → Ω, (∏ j : Fin n, g (u j)) ∂P = (∫ ω, g ω ∂μ) ^ n := by
      rw [integral_fintype_prod_eq_prod (fun _ : Fin n ↦ g), Finset.prod_const, Finset.card_fin]
    have hg_mgf : ∫ ω, g ω ∂μ ≤ Real.exp (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2) :=
      integral_exp_sub_le μ hY_meas hY_bd hlam
    have hprod_bound : ∫ u : Fin n → Ω, (∏ j : Fin n, g (u j)) ∂P ≤
        Real.exp ((n : ℝ) * (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)) := by
      rw [hprod_eq]
      calc (∫ ω, g ω ∂μ) ^ n
          ≤ (Real.exp (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)) ^ n :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hg_mgf n
        _ = Real.exp ((n : ℝ) * (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)) := by
            rw [← Real.exp_nat_mul]
    set S : Set (Fin n → Ω) :=
      {u : Fin n → Ω | β ≤ (∫ ω, Y ω ∂μ) - (1 / (n : ℝ)) * ∑ j : Fin n, Y (u j)}
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hS_sub : S ⊆ {u : Fin n → Ω | Real.exp (lam * (n : ℝ) * β) ≤ ∏ j : Fin n, g (u j)} := by
      intro u hu
      have hprod_exp : ∏ j : Fin n, g (u j) =
          Real.exp (lam * (n : ℝ) * ((∫ x, Y x ∂μ) - (1 / (n : ℝ)) * ∑ j : Fin n, Y (u j))) := by
        simp only [g, ← Real.exp_sum]
        congr 1
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [Set.mem_ofPred_eq, hprod_exp, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hu (mul_nonneg hlam hn_pos.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun u ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      hprod_int (Real.exp (lam * (n : ℝ) * β))
    have hmeas_le : P.real S ≤ Real.exp (-(lam * (n : ℝ) * β) +
        (n : ℝ) * (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (measureReal_mono hS_sub (measure_ne_top P _))
        (Real.exp_pos (lam * (n : ℝ) * β)).le
      have h2 := h1.trans (hmarkov.trans hprod_bound)
      calc P.real S
          = Real.exp (-(lam * (n : ℝ) * β)) *
              (Real.exp (lam * (n : ℝ) * β) * P.real S) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(lam * (n : ℝ) * β)) *
              Real.exp ((n : ℝ) * (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (-(lam * (n : ℝ) * β) +
              (n : ℝ) * (lam ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)) := (Real.exp_add _ _).symm
    refine hmeas_le.trans_eq ?_
    congr 1
    dsimp [lam]
    field_simp [hEY2_pos.ne']
    ring

/-- **Relative Bernstein Inequality**: for any `Ψ, G : C(𝒦, SpatialL2 d dout)` with pointwise
bound `∀ u, ‖Ψ u - G u‖ ≤ 3`, $n \ge 1$, and $\rho, \alpha > 0$,
$\mathbb{P}\left(\frac{\mathcal{L}(\Psi; \mathcal{G}) - \widehat{\mathcal{L}}(\Psi; \mathcal{G})}
{\mathcal{L}(\Psi; \mathcal{G}) + \rho} \ge \alpha\right) \le
\exp(-\alpha^2 n \rho / 9)$. -/
theorem bernstein_relative {d din dout : ℕ} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    {Ψ G : C(𝒦, SpatialL2 d dout)} (hbd : ∀ u : 𝒦, ‖Ψ u - G u‖ ≤ 3)
    {n : ℕ} (hn : 1 ≤ n) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {u : Fin n → 𝒦 |
          α ≤ (populationRisk μ Ψ G - empiricalRisk u Ψ G) / (populationRisk μ Ψ G + ρ)} ≤
      Real.exp (-α ^ 2 * (n : ℝ) * ρ / 9) := by
  let Y : 𝒦 → ℝ := fun u ↦ ‖Ψ u - G u‖ ^ 2
  have hY_cont : Continuous Y := ((Ψ.continuous.sub G.continuous).norm).pow 2
  have hY_bd : ∀ᵐ u ∂μ, 0 ≤ Y u ∧ Y u ≤ 9 := Eventually.of_forall fun u ↦
    ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) (hbd u) 2).trans (by norm_num)⟩
  set L : ℝ := populationRisk μ Ψ G
  have hL_nonneg : 0 ≤ L := populationRisk_nonneg μ Ψ G
  have hL_den : 0 < L + ρ := by linarith
  set β : ℝ := α * (L + ρ)
  have hβ_pos : 0 < β := mul_pos hα hL_den
  have htail := bernstein_nonneg_tail μ hY_cont.measurable.aemeasurable hY_bd hn hβ_pos
  have hevent : {u : Fin n → 𝒦 | α ≤ (L - empiricalRisk u Ψ G) / (L + ρ)} =
      {u : Fin n → 𝒦 | β ≤ (∫ v, Y v ∂μ) - (1 / (n : ℝ)) * ∑ j : Fin n, Y (u j)} := by
    ext u
    simp only [Set.mem_ofPred_eq, le_div_iff₀ hL_den]
    dsimp only [Y, L, β]
    rw [populationRisk_def, empiricalRisk_def]
  rw [hevent]
  refine htail.trans ?_
  split_ifs with hzero
  · exact (Real.exp_pos _).le
  · have hY2_pos : 0 < ∫ u, Y u ^ 2 ∂μ :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hzero)
    have hY2_le : ∫ u, Y u ^ 2 ∂μ ≤ 9 * L := by
      have hY_int : Integrable Y μ := integrable_sq_norm_sub μ Ψ G
      have hY2_int : Integrable (fun u ↦ Y u ^ 2) μ :=
        (hY_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ u, Y u ^ 2 ∂μ ≤ ∫ u, 9 * Y u ∂μ := by
            refine integral_mono hY2_int (hY_int.const_mul 9) fun u ↦ ?_
            have hu9 : Y u ≤ 9 := (pow_le_pow_left₀ (norm_nonneg _) (hbd u) 2).trans (by norm_num)
            rw [sq]
            exact mul_le_mul_of_nonneg_right hu9 (sq_nonneg _)
        _ = 9 * L := by rw [integral_const_mul]; rfl
    have hL_pos : 0 < L := by nlinarith
    have hsq_ge : 2 * ρ * L ≤ (L + ρ) ^ 2 := by nlinarith [sq_nonneg (L - ρ)]
    rw [Real.exp_le_exp]
    have h1 : α ^ 2 * (n : ℝ) * ρ / 9 ≤ (n : ℝ) * β ^ 2 / (2 * (9 * L)) := by
      have hmul : α ^ 2 * (n : ℝ) * (2 * ρ * L) ≤ α ^ 2 * (n : ℝ) * (L + ρ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      have hdiv : α ^ 2 * (n : ℝ) * (2 * ρ * L) / (18 * L) ≤
          α ^ 2 * (n : ℝ) * (L + ρ) ^ 2 / (18 * L) :=
        div_le_div_of_nonneg_right hmul (by positivity)
      have hlhs : α ^ 2 * (n : ℝ) * (2 * ρ * L) / (18 * L) = α ^ 2 * (n : ℝ) * ρ / 9 := by
        field_simp [hL_pos.ne']; ring
      have hrhs : α ^ 2 * (n : ℝ) * (L + ρ) ^ 2 / (18 * L) = (n : ℝ) * β ^ 2 / (2 * (9 * L)) := by
        dsimp [β]; ring
      linarith
    have h2 : (n : ℝ) * β ^ 2 / (2 * (9 * L)) ≤ (n : ℝ) * β ^ 2 / (2 * ∫ u, Y u ^ 2 ∂μ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : α ^ 2 * (n : ℝ) * ρ / 9 ≤ (n : ℝ) * β ^ 2 / (2 * ∫ u, Y u ^ 2 ∂μ) := h1.trans h2
    calc -(n : ℝ) * β ^ 2 / (2 * ∫ u, Y u ^ 2 ∂μ)
        = -((n : ℝ) * β ^ 2 / (2 * ∫ u, Y u ^ 2 ∂μ)) := by ring
      _ ≤ -(α ^ 2 * (n : ℝ) * ρ / 9) := neg_le_neg h3
      _ = -α ^ 2 * (n : ℝ) * ρ / 9 := by ring

end Bernstein

/-! ### 5. Uniform Relative Tail Bound and ERM Probability Bound (`lem:estprob`, `cor:estprob`) -/

section UniformEstimation

/-- Uniform relative tail bound over $\Sigma_m' \times \mathcal{U}(\mathcal{A}^\gamma)$: for
$\varepsilon > 0$, $\alpha > 0$,
$m \ge \max(1, d_{\mathrm{in}}, d_{\mathrm{out}}, (2/\varepsilon)^{1/\gamma})$, and $n \ge 1$, if
`externalCoveringNumber ε (fnoSigma ... m) ≤ N`, then
$\mathbb{P}\left[\sup_{(\Psi,\mathcal{G}) \in \Sigma_m' \times \mathcal{U}(\mathcal{A}^\gamma)}
\frac{\mathcal{L}(\Psi;\mathcal{G}) - \widehat{\mathcal{L}}(\Psi;\mathcal{G})}
{\mathcal{L}(\Psi;\mathcal{G}) + 72 \alpha^{-1}\varepsilon} \ge \alpha\right]
\le N^2 \exp(-2\alpha n \varepsilon)$. -/
theorem lem_estprob {d din dout : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    {γ ε α : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 < α)
    {m n : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m) (hn : 1 ≤ n)
    (hm_eps : (2 / ε) ^ (1 / γ) ≤ (m : ℝ))
    {N : ℕ} (hN : Metric.externalCoveringNumber (Real.toNNReal ε)
      (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ≤ (N : ℕ∞)) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {u : Fin n → 𝒦 |
          α ≤ sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
            (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
              (populationRisk μ p.1 p.2 + 72 * α⁻¹ * ε)) ''
            (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ))} ≤
      (N : ℝ) ^ 2 * Real.exp (-2 * α * (n : ℝ) * ε) := by
  classical
  have hcov_S : Metric.externalCoveringNumber (Real.toNNReal ε)
      (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ≤ (N : ℕ∞) :=
    (Metric.externalCoveringNumber_mono_set fun _ h ↦ (mem_fnoSigmaPrime_iff.mp h).1).trans hN
  have hcov_U : Metric.externalCoveringNumber (Real.toNNReal (2 * ε))
      (fnoApproxUnitBall (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ) ≤ (N : ℕ∞) := by
    have hinv_le : ε⁻¹ ≤ 2 / ε := by
      rw [div_eq_mul_inv]
      linarith [inv_pos.mpr hε]
    have hm_1eps : ε ^ (-(1 / γ)) ≤ (m : ℝ) := by
      rw [Real.rpow_neg hε.le, ← Real.inv_rpow hε.le]
      exact (Real.rpow_le_rpow (inv_pos.mpr hε).le hinv_le (by positivity)).trans hm_eps
    exact (lem_coveringW1 hd hσ hσ0 (ε := ε) (m := m) hγ hε hm hdin hdout hm_1eps).trans hN
  have extract_cover : ∀ {A : Set C(𝒦, SpatialL2 d dout)} {r : ℝ}, 0 < r →
      Metric.externalCoveringNumber (Real.toNNReal r) A ≤ (N : ℕ∞) →
      ∃ F : Finset C(𝒦, SpatialL2 d dout), F.card ≤ N ∧
        Metric.IsCover (Real.toNNReal r) A (F : Set C(𝒦, SpatialL2 d dout)) := by
    intro A r _ hr_le
    have hlt : Metric.externalCoveringNumber (Real.toNNReal r) A < ⊤ :=
      hr_le.trans_lt (WithTop.coe_lt_top N)
    obtain ⟨C, hC_cov, _⟩ : ∃ C : Set C(𝒦, SpatialL2 d dout),
        Metric.IsCover (Real.toNNReal r) A C ∧ C.Finite := by
      have hne := hlt.ne
      simp only [Metric.externalCoveringNumber, ne_eq, iInf_eq_top, Set.encard_eq_top_iff,
        not_forall, not_infinite] at hne
      rcases hne with ⟨C, hC1, hC2⟩
      exact ⟨C, hC1, hC2⟩
    let _hne_sub :
        Nonempty {C : Set C(𝒦, SpatialL2 d dout) // Metric.IsCover (Real.toNNReal r) A C} :=
      ⟨⟨C, hC_cov⟩⟩
    obtain ⟨Cmin, hCmin⟩ := ENat.exists_eq_iInf
      (fun S : {S : Set C(𝒦, SpatialL2 d dout) // Metric.IsCover (Real.toNNReal r) A S} ↦
        (S : Set C(𝒦, SpatialL2 d dout)).encard)
    have hCmin_enc : Cmin.1.encard ≤ (N : ℕ∞) := by
      have h_eq : Cmin.1.encard = Metric.externalCoveringNumber (Real.toNNReal r) A := by
        rw [hCmin]; simp_rw [Metric.externalCoveringNumber, iInf_subtype]
      exact h_eq ▸ hr_le
    have hCmin_fin : Cmin.1.Finite :=
      Set.encard_lt_top_iff.mp (hCmin_enc.trans_lt (WithTop.coe_lt_top N))
    refine ⟨hCmin_fin.toFinset, ?_, by simpa using Cmin.2⟩
    have hcard : (hCmin_fin.toFinset.card : ℕ∞) ≤ (N : ℕ∞) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, hCmin_fin.coe_toFinset]
    exact_mod_cast hcard
  obtain ⟨F₁, hF₁_card, hF₁_cov⟩ := extract_cover hε hcov_S
  obtain ⟨F₂, hF₂_card, hF₂_cov⟩ := extract_cover (by positivity : 0 < 2 * ε) hcov_U
  let C₁ : Finset C(𝒦, SpatialL2 d dout) := F₁.image (retractContinuousMap 2 (by norm_num))
  let C₂ : Finset C(𝒦, SpatialL2 d dout) := F₂.image (retractContinuousMap 1 zero_le_one)
  have hC₁_norm : ∀ Ψ ∈ C₁, ‖Ψ‖ ≤ 2 := by
    intro Ψ hΨ; rcases Finset.mem_image.mp hΨ with ⟨Ψ₀, _, rfl⟩
    exact norm_retractContinuousMap_le (by norm_num) Ψ₀
  have hC₂_norm : ∀ G ∈ C₂, ‖G‖ ≤ 1 := by
    intro G hG; rcases Finset.mem_image.mp hG with ⟨G₀, _, rfl⟩
    exact norm_retractContinuousMap_le zero_le_one G₀
  have hC₁_cov : ∀ Ψ ∈ fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m,
      ∃ Ψk ∈ C₁, dist Ψ Ψk ≤ ε := by
    intro Ψ hΨ
    obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_edist⟩ := hF₁_cov hΨ
    refine ⟨retractContinuousMap 2 (by norm_num) Ψ₀,
      Finset.mem_image_of_mem _ hΨ₀_mem, ?_⟩
    have hΨ₀_dist : dist Ψ Ψ₀ ≤ ε := by
      have h' : edist Ψ Ψ₀ ≤ (Real.toNNReal ε : ℝ≥0∞) := hΨ₀_edist
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε.le] at h'
      exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h'
    calc dist Ψ (retractContinuousMap 2 (by norm_num) Ψ₀)
        = dist (retractContinuousMap 2 (by norm_num) Ψ)
            (retractContinuousMap 2 (by norm_num) Ψ₀) := by
          rw [retractContinuousMap_of_norm_le (by norm_num) (mem_fnoSigmaPrime_iff.mp hΨ).2]
      _ ≤ dist Ψ Ψ₀ := dist_retractContinuousMap_le 2 (by norm_num) Ψ Ψ₀
      _ ≤ ε := hΨ₀_dist
  have hC₂_cov : ∀ G ∈ fnoApproxUnitBall (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ,
      ∃ Gℓ ∈ C₂, dist G Gℓ ≤ 2 * ε := by
    intro G hG
    obtain ⟨G₀, hG₀_mem, hG₀_edist⟩ := hF₂_cov hG
    refine ⟨retractContinuousMap 1 zero_le_one G₀,
      Finset.mem_image_of_mem _ hG₀_mem, ?_⟩
    have hG₀_dist : dist G G₀ ≤ 2 * ε := by
      have h' : edist G G₀ ≤ (Real.toNNReal (2 * ε) : ℝ≥0∞) := hG₀_edist
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
    have hG_norm : ‖G‖ ≤ 1 := norm_le_of_mem_fnoApproxUnitBall hG
    calc dist G (retractContinuousMap 1 zero_le_one G₀)
        = dist (retractContinuousMap 1 zero_le_one G)
            (retractContinuousMap 1 zero_le_one G₀) := by
          rw [retractContinuousMap_of_norm_le zero_le_one hG_norm]
      _ ≤ dist G G₀ := dist_retractContinuousMap_le 1 zero_le_one G G₀
      _ ≤ 2 * ε := hG₀_dist
  set s : ℝ := 72 * α⁻¹ * ε
  have hs_pos : 0 < s := by positivity
  set P : Measure (Fin n → 𝒦) := Measure.pi fun _ : Fin n ↦ μ
  set E_sup : Set (Fin n → 𝒦) := {u : Fin n → 𝒦 |
    α ≤ sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
      (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
        (populationRisk μ p.1 p.2 + s)) ''
      (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ))}
  let E_pair : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) → Set (Fin n → 𝒦) :=
    fun p ↦ {u : Fin n → 𝒦 |
      α / 2 ≤ (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
        (populationRisk μ p.1 p.2 + s)}
  have hE_sub : E_sup ⊆ ⋃ p ∈ (C₁ ×ˢ C₂), E_pair p := by
    intro u hu
    have hmax_ge : ∀ δ' : ℝ, 0 < δ' → ∃ p ∈ C₁ ×ˢ C₂,
        α / 2 - δ' ≤ max (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) 0 /
          (populationRisk μ p.1 p.2 + s) := by
      intro δ' hδ'
      have hne_set : ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
          (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
            (populationRisk μ p.1 p.2 + s)) ''
          (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)).Nonempty := by
        have h0S : (0 : C(𝒦, SpatialL2 d dout)) ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m :=
          zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout
        have h0U : (0 : C(𝒦, SpatialL2 d dout)) ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ :=
          zero_mem_fnoApproxUnitBall σ hσ hσ0 𝒦 γ
        exact ⟨_, ⟨(0, 0), ⟨h0S, h0U⟩, rfl⟩⟩
      have hlt_sup : α - δ' < sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
          (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
            (populationRisk μ p.1 p.2 + s)) ''
          (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)) :=
        lt_of_lt_of_le (by linarith) hu
      obtain ⟨_, ⟨⟨Ψ, G⟩, ⟨hΨ, hG⟩, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_set hlt_sup
      obtain ⟨Ψk, hΨk_mem, hΨk_dist⟩ := hC₁_cov Ψ hΨ
      obtain ⟨Gℓ, hGℓ_mem, hGℓ_dist⟩ := hC₂_cov G hG
      have hΨ_norm : ‖Ψ‖ ≤ 2 := (mem_fnoSigmaPrime_iff.mp hΨ).2
      have hG_norm : ‖G‖ ≤ 1 := norm_le_of_mem_fnoApproxUnitBall hG
      have hLip_L := lem_LLip_population μ hΨ_norm (hC₁_norm Ψk hΨk_mem)
        hG_norm (hC₂_norm Gℓ hGℓ_mem)
      have hLip_Lh := lem_LLip_empirical u hΨ_norm (hC₁_norm Ψk hΨk_mem)
        hG_norm (hC₂_norm Gℓ hGℓ_mem)
      have h18_L : |populationRisk μ Ψ G - populationRisk μ Ψk Gℓ| ≤ 18 * ε :=
        hLip_L.trans (by linarith)
      have h18_Lh : |empiricalRisk u Ψ G - empiricalRisk u Ψk Gℓ| ≤ 18 * ε :=
        hLip_Lh.trans (by linarith)
      have hflip := lem_flip (b := empiricalRisk u Ψ G) hs_pos
        (populationRisk_nonneg μ Ψ G) (populationRisk_nonneg μ Ψk Gℓ)
        (empiricalRisk_nonneg u Ψk Gℓ)
      have hf_diff : max (populationRisk μ Ψ G - empiricalRisk u Ψ G) 0 /
            (populationRisk μ Ψ G + s) -
          max (populationRisk μ Ψk Gℓ - empiricalRisk u Ψk Gℓ) 0 /
            (populationRisk μ Ψk Gℓ + s) ≤ α / 2 := by
        have hstep1 : max (populationRisk μ Ψ G - empiricalRisk u Ψ G) 0 /
              (populationRisk μ Ψ G + s) -
            max (populationRisk μ Ψk Gℓ - empiricalRisk u Ψk Gℓ) 0 /
              (populationRisk μ Ψk Gℓ + s) ≤
            (1 / s) * (18 * ε) + (1 / s) * (18 * ε) := by
          refine (le_abs_self _).trans (hflip.trans (add_le_add ?_ ?_))
          · exact mul_le_mul_of_nonneg_left h18_L (by positivity)
          · exact mul_le_mul_of_nonneg_left h18_Lh (by positivity)
        have heq_a : (1 / s) * (18 * ε) + (1 / s) * (18 * ε) = α / 2 := by
          dsimp [s]; field_simp [hα.ne', hε.ne']; ring
        exact hstep1.trans_eq heq_a
      have hle_max : (populationRisk μ Ψ G - empiricalRisk u Ψ G) / (populationRisk μ Ψ G + s) ≤
          max (populationRisk μ Ψ G - empiricalRisk u Ψ G) 0 / (populationRisk μ Ψ G + s) :=
        div_le_div_of_nonneg_right (le_max_left _ _)
          (by linarith [populationRisk_nonneg μ Ψ G])
      refine ⟨(Ψk, Gℓ), Finset.mem_product.mpr ⟨hΨk_mem, hGℓ_mem⟩, ?_⟩
      linarith
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, E_pair, Set.mem_ofPred_eq, not_exists, not_and,
      not_le] at hnot
    have hlt_all : ∀ p ∈ C₁ ×ˢ C₂,
        max (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) 0 /
          (populationRisk μ p.1 p.2 + s) < α / 2 := by
      intro p hp
      have hp_lt := hnot p hp
      rcases le_total (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) 0 with hneg | hpos
      · rw [max_eq_right hneg, zero_div]; positivity
      · rw [max_eq_left hpos]; exact hp_lt
    have hC_ne : (C₁ ×ˢ C₂).Nonempty := by
      obtain ⟨p, hp, _⟩ := hmax_ge 1 zero_lt_one
      exact ⟨p, hp⟩
    obtain ⟨p₀, hp₀, hp₀_max⟩ := (C₁ ×ˢ C₂).exists_max_image
      (fun p ↦ max (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) 0 /
        (populationRisk μ p.1 p.2 + s)) hC_ne
    set M := max (populationRisk μ p₀.1 p₀.2 - empiricalRisk u p₀.1 p₀.2) 0 /
      (populationRisk μ p₀.1 p₀.2 + s)
    have hM_lt : M < α / 2 := hlt_all p₀ hp₀
    obtain ⟨p₁, hp₁, hp₁_ge⟩ := hmax_ge ((α / 2 - M) / 2) (by linarith)
    have := hp₀_max p₁ hp₁
    linarith
  have hpair_bd : ∀ p ∈ C₁ ×ˢ C₂, P.real (E_pair p) ≤ Real.exp (-2 * α * (n : ℝ) * ε) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hbd_u : ∀ v : 𝒦, ‖p.1 v - p.2 v‖ ≤ 3 := fun v ↦ by
      calc ‖p.1 v - p.2 v‖ ≤ ‖p.1 v‖ + ‖p.2 v‖ := norm_sub_le _ _
        _ ≤ ‖p.1‖ + ‖p.2‖ := add_le_add (ContinuousMap.norm_coe_le_norm p.1 v)
              (ContinuousMap.norm_coe_le_norm p.2 v)
        _ ≤ 2 + 1 := add_le_add (hC₁_norm p.1 hp1) (hC₂_norm p.2 hp2)
        _ = 3 := by norm_num
    have hbr := bernstein_relative μ hbd_u hn hs_pos (half_pos hα)
    refine hbr.trans_eq ?_
    congr 1; dsimp [s]; field_simp [hα.ne']; ring
  calc P.real E_sup
      ≤ P.real (⋃ p ∈ C₁ ×ˢ C₂, E_pair p) := measureReal_mono hE_sub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ C₁ ×ˢ C₂, P.real (E_pair p) := measureReal_biUnion_finset_le (C₁ ×ˢ C₂) E_pair
    _ ≤ ∑ _p ∈ C₁ ×ˢ C₂, Real.exp (-2 * α * (n : ℝ) * ε) := Finset.sum_le_sum hpair_bd
    _ = ((C₁ ×ˢ C₂).card : ℝ) * Real.exp (-2 * α * (n : ℝ) * ε) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * Real.exp (-2 * α * (n : ℝ) * ε) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hC₁_le : C₁.card ≤ N := Finset.card_image_le.trans hF₁_card
        have hC₂_le : C₂.card ≤ N := Finset.card_image_le.trans hF₂_card
        have hcard : (C₁ ×ˢ C₂).card ≤ N * N := by
          rw [Finset.card_product]; exact Nat.mul_le_mul hC₁_le hC₂_le
        calc ((C₁ ×ˢ C₂).card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (N : ℝ) ^ 2 := by push_cast; ring

/-- Uniform ERM relative probability bound: setting $\alpha = 1/2$ in `lem_estprob`, when
$n \ge \varepsilon^{-1} \log(\delta^{-1} N^2)$ with $\delta > 0$,
$\mathcal{L}(\Psi; \mathcal{G}) \le 2 \widehat{\mathcal{L}}(\Psi; \mathcal{G}) + 144 \varepsilon$
holds uniformly over $(\Psi, \mathcal{G}) \in \Sigma_m' \times \mathcal{U}(\mathcal{A}^\gamma)$ with
probability at least $1 - \delta$. -/
theorem cor_estprob {d din dout : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    {γ δ ε : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    {m n : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m) (hn : 1 ≤ n)
    (hm_eps : (2 / ε) ^ (1 / γ) ≤ (m : ℝ))
    {N : ℕ} (hN : Metric.externalCoveringNumber (Real.toNNReal ε)
      (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ≤ (N : ℕ∞))
    (hn_log : ε⁻¹ * Real.log (δ⁻¹ * (N : ℝ) ^ 2) ≤ (n : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
        {u : Fin n → 𝒦 |
          ∀ Ψ ∈ fnoSigmaPrime (dout := dout) σ hσ hσ0 𝒦 m,
          ∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
            populationRisk μ Ψ G ≤ 2 * empiricalRisk u Ψ G + 144 * ε} := by
  set P : Measure (Fin n → 𝒦) := Measure.pi fun _ : Fin n ↦ μ
  set G_ev : Set (Fin n → 𝒦) := {u : Fin n → 𝒦 |
    ∀ Ψ ∈ fnoSigmaPrime (dout := dout) σ hσ hσ0 𝒦 m,
    ∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
      populationRisk μ Ψ G ≤ 2 * empiricalRisk u Ψ G + 144 * ε}
  set B_ev : Set (Fin n → 𝒦) := {u : Fin n → 𝒦 |
    (1 / 2 : ℝ) ≤ sSup ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
      (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
        (populationRisk μ p.1 p.2 + 72 * (1 / 2 : ℝ)⁻¹ * ε)) ''
      (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ))}
  have hcompl_sub : G_evᶜ ⊆ B_ev := by
    intro u hu
    simp only [G_ev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hu
    rcases hu with ⟨Ψ, hΨ, G, hG, hlt⟩
    have hL_den : 0 < populationRisk μ Ψ G + 72 * (1 / 2 : ℝ)⁻¹ * ε := by
      have := populationRisk_nonneg μ Ψ G; positivity
    have hgt : (1 / 2 : ℝ) < (populationRisk μ Ψ G - empiricalRisk u Ψ G) /
        (populationRisk μ Ψ G + 72 * (1 / 2 : ℝ)⁻¹ * ε) := by
      rw [lt_div_iff₀ hL_den]
      have h72 : 72 * (1 / 2 : ℝ)⁻¹ * ε = 144 * ε := by norm_num
      rw [h72]; linarith
    have hBdd : BddAbove ((fun p : C(𝒦, SpatialL2 d dout) × C(𝒦, SpatialL2 d dout) ↦
        (populationRisk μ p.1 p.2 - empiricalRisk u p.1 p.2) /
          (populationRisk μ p.1 p.2 + 72 * (1 / 2 : ℝ)⁻¹ * ε)) ''
        (fnoSigmaPrime σ hσ hσ0 𝒦 m ×ˢ fnoApproxUnitBall σ hσ hσ0 𝒦 γ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨⟨Ψ', G'⟩, -, rfl⟩
      have hden : 0 < populationRisk μ Ψ' G' + 72 * (1 / 2 : ℝ)⁻¹ * ε := by
        have := populationRisk_nonneg μ Ψ' G'; positivity
      rw [div_le_one hden]
      linarith [empiricalRisk_nonneg u Ψ' G', show (0 : ℝ) < 72 * (1 / 2 : ℝ)⁻¹ * ε by positivity]
    exact hgt.le.trans (le_csSup hBdd ⟨(Ψ, G), ⟨hΨ, hG⟩, rfl⟩)
  have hN_pos : 1 ≤ N := by
    have hcov_pos : 0 < Metric.externalCoveringNumber (Real.toNNReal ε)
        (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
      Metric.externalCoveringNumber_pos_iff.mpr ⟨0, zero_mem_fnoSigma σ hσ hσ0 𝒦 hm hdin hdout⟩
    exact_mod_cast hcov_pos.trans_le hN
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hB_le : P.real B_ev ≤ δ := by
    have hest := lem_estprob hd hσ hσ0 μ hγ hε (α := 1 / 2) (by norm_num)
      hm hdin hdout hn hm_eps hN
    have hexp_le : (N : ℝ) ^ 2 * Real.exp (-2 * (1 / 2 : ℝ) * (n : ℝ) * ε) ≤ δ := by
      have hlog : Real.log (δ⁻¹ * (N : ℝ) ^ 2) ≤ (n : ℝ) * ε := by
        have hmul := mul_le_mul_of_nonneg_left hn_log hε.le
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hmul
        exact hmul.trans_eq (mul_comm _ _)
      have hexp2 : Real.exp (-(n : ℝ) * ε) ≤ δ * ((N : ℝ) ^ 2)⁻¹ := by
        calc Real.exp (-(n : ℝ) * ε)
            = Real.exp (-((n : ℝ) * ε)) := by ring_nf
          _ ≤ Real.exp (-Real.log (δ⁻¹ * (N : ℝ) ^ 2)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
          _ = (Real.exp (Real.log (δ⁻¹ * (N : ℝ) ^ 2)))⁻¹ := Real.exp_neg _
          _ = (δ⁻¹ * (N : ℝ) ^ 2)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = δ * ((N : ℝ) ^ 2)⁻¹ := by rw [mul_inv, inv_inv]
      calc (N : ℝ) ^ 2 * Real.exp (-2 * (1 / 2 : ℝ) * (n : ℝ) * ε)
          = (N : ℝ) ^ 2 * Real.exp (-(n : ℝ) * ε) := by congr 2; ring
        _ ≤ (N : ℝ) ^ 2 * (δ * ((N : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = δ := by field_simp [hN_posR.ne']
    exact hest.trans hexp_le
  have h1_le : 1 ≤ P.real G_ev + P.real G_evᶜ := by
    have huniv : P.real (G_ev ∪ G_evᶜ) = 1 := by
      rw [Set.union_compl_self]; simp [Measure.real_def]
    linarith [measureReal_union_le (μ := P) G_ev G_evᶜ]
  linarith [measureReal_mono hcompl_sub (measure_ne_top P B_ev)]

end UniformEstimation

section LayerEqHelpers

/-- Definitional unfolding of `spectralConv` for downstream concrete witness evaluations. -/
theorem spectralConv_eq {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ)
    (v : SpatialL2 d dc) :
    spectralConv Phat v = complexExpandReal (spectralConvCoeff Phat v) := by
  rfl

/-- Pointwise activation on a constant scalar spatial $L^2$ function evaluates $\sigma$ at the
constant value. -/
theorem pointwiseAct_constSpatialL2 (d : ℕ) (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (c : ℝ) :
    pointwiseAct σ hσ (constSpatialL2 d c) = constSpatialL2 d (σ c) := by
  rw [constSpatialL2_def, constSpatialL2_def]
  ext1
  have hact := pointwiseAct_coeFn σ hσ
    (MeasureTheory.Lp.const 2 (cubeMeasure d) (WithLp.toLp 2 (fun _ : Fin 1 ↦ c)))
  have hc1 := MeasureTheory.Lp.coeFn_const (p := 2) (cubeMeasure d)
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ c))
  have hc2 := MeasureTheory.Lp.coeFn_const (p := 2) (cubeMeasure d)
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ σ c))
  filter_upwards [hact, hc1, hc2] with x hx h1 h2
  rw [hx, h1, h2]
  ext i
  fin_cases i
  rfl

end LayerEqHelpers

end Papers.arxiv_2405_15992
end
