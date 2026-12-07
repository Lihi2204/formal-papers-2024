module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.FiniteSampleBounds
public import Papers.arxiv_2405_20124.FiniteSampleConcentration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Guarantees for Distributionally Robust Covariance Estimators

Minimal sample size `nMin`, minimal ambiguity radius `epsMin`, their asymptotic scaling rates, and
finite-sample confidence-region guarantees for `besselSampleCov` and `empSecondMoment` across all
seven covariance divergences of Table 1 (`proposition:finite-sample-guarantees`). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via
`Papers.arxiv_2405_20124.FiniteSampleConcentration` and
`Papers.arxiv_2405_20124.FiniteSampleBounds`.

## Main declarations

- `Papers.arxiv_2405_20124.nMin`,
  `Papers.arxiv_2405_20124.nMin_def`,
  `Papers.arxiv_2405_20124.one_le_nMin`,
  `Papers.arxiv_2405_20124.nMin_le`:
  sufficient sample size and its `O(p + log η⁻¹)` scaling rate.
- `Papers.arxiv_2405_20124.epsMin`,
  `Papers.arxiv_2405_20124.epsMin_def`,
  `Papers.arxiv_2405_20124.epsMin_nonneg`,
  `Papers.arxiv_2405_20124.epsMin_le`,
  `Papers.arxiv_2405_20124.rho_le_min_half_one_of_ge_nMin`:
  sufficient ambiguity radius, its `O(p n⁻¹/² (p + log η⁻¹)¹/²)` scaling rate, and the spectral
  tail radius bound.
- `Papers.arxiv_2405_20124.prop_finite_sample_guarantees`,
  `Papers.arxiv_2405_20124.prop_finite_sample_guarantees_secondMoment`:
  finite-sample ambiguity-set coverage guarantees for `besselSampleCov` and `empSecondMoment`.

## Source correspondence

- `main.tex`: Section 2.3.4 and Appendix C (`main.tex:1209-1298`).

## Formalization Notes

- In Appendix C (`main.tex:1254`), the Wasserstein bound uses denominator `(x̂₁,ₙ + x₁)²` and
  linear prefactor `4 p / (9 x₁²)`; see
  `Papers.arxiv_2405_20124.erratum_wasserstein_bures_step_counterexample` and
  `Papers.arxiv_2405_20124.bures_wasserstein_le` in
  `Papers.arxiv_2405_20124.FiniteSampleBounds`. The repaired bound uses `(√x̂₁,ₙ + √x₁)²` and
  prefactor `4 p / (9 x₁)`, preserving Proposition `\label{proposition:finite-sample-guarantees}`.
-/

public section

namespace Papers.arxiv_2405_20124

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

section FiniteSampleGuarantees

/-- Sufficient minimum sample size `nMin σsq lam1 p η` ensuring
`‖Σ̂ₙ - Σ₀‖ ≤ min (lam1 / 2) 1` with probability at least `1 - η / 2`. -/
noncomputable def nMin (σsq lam1 : ℝ) (p : ℕ) (η : ℝ) : ℝ :=
  max 1 (max 1 (4 * tailConst ^ 2 * σsq ^ 2 / (min (lam1 / 2) 1) ^ 2) *
    ((p : ℝ) + Real.log η⁻¹))

theorem nMin_def (σsq lam1 : ℝ) (p : ℕ) (η : ℝ) :
    nMin σsq lam1 p η =
      max 1 (max 1 (4 * tailConst ^ 2 * σsq ^ 2 / (min (lam1 / 2) 1) ^ 2) *
        ((p : ℝ) + Real.log η⁻¹)) := by rfl

theorem one_le_nMin (σsq lam1 : ℝ) (p : ℕ) (η : ℝ) : 1 ≤ nMin σsq lam1 p η := by
  rw [nMin_def]; exact le_max_left _ _

/-- Asymptotic `O(p + log η⁻¹)` bound for `nMin` with constant depending only on `(σsq, lam1)`. -/
theorem nMin_le {σsq lam1 : ℝ} (_hσ : 0 ≤ σsq) (_hlam : 0 < lam1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, 0 < p → ∀ {η : ℝ}, η ∈ Set.Ioo (0 : ℝ) 1 →
      nMin σsq lam1 p η ≤ C * ((p : ℝ) + Real.log η⁻¹) := by
  let C : ℝ := max 1 (4 * tailConst ^ 2 * σsq ^ 2 / (min (lam1 / 2) 1) ^ 2)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {p} hp {η} hη ↦ ?_⟩
  have hlog : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη.1 |>.mpr hη.2)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsum : 1 ≤ (p : ℝ) + Real.log η⁻¹ := by linarith
  have hC1 : 1 ≤ C := le_max_left _ _
  rw [nMin_def]
  exact max_le (by nlinarith) le_rfl

/-- Sufficient ambiguity radius `epsMin k σsq lam1 p n η` for finite-sample coverage. -/
noncomputable def epsMin (k : DivergenceKind) (σsq lam1 : ℝ) (p n : ℕ) (η : ℝ) : ℝ :=
  divBoundCoeff k lam1 p * tailConst * σsq *
    (((p : ℝ) + Real.log η⁻¹) / n + Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))

theorem epsMin_def (k : DivergenceKind) (σsq lam1 : ℝ) (p n : ℕ) (η : ℝ) :
    epsMin k σsq lam1 p n η =
      divBoundCoeff k lam1 p * tailConst * σsq *
        (((p : ℝ) + Real.log η⁻¹) / n + Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by rfl

theorem epsMin_nonneg (k : DivergenceKind) {σsq lam1 : ℝ} (hσ : 0 ≤ σsq) (hlam : 0 ≤ lam1)
    {p n : ℕ} {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ epsMin k σsq lam1 p n η := by
  have hlog : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη.1 |>.mpr hη.2)
  rw [epsMin_def]
  have hd := divBoundCoeff_nonneg k hlam p
  have ht := tailConst_pos.le
  positivity

/-- Asymptotic `O(p n⁻¹/² (p + log η⁻¹)¹/²)` bound for `epsMin` when `n ≥ nMin`, with constant
depending only on `(σsq, lam1)`. -/
theorem epsMin_le {σsq lam1 : ℝ} (hσ : 0 ≤ σsq) (hlam : 0 < lam1) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (k : DivergenceKind) {p n : ℕ}, 0 < p → ∀ {η : ℝ}, η ∈ Set.Ioo (0 : ℝ) 1 →
        nMin σsq lam1 p η ≤ (n : ℝ) →
        epsMin k σsq lam1 p n η ≤
          C' * (p : ℝ) * (n : ℝ)⁻¹ ^ (1 / 2 : ℝ) *
            ((p : ℝ) + Real.log η⁻¹) ^ (1 / 2 : ℝ) := by
  let C' : ℝ := 2 * tailConst * (σsq + 1) * max 1 (2 / lam1)
  have hC' : 0 < C' := by
    have ht := tailConst_pos
    have hm : 0 < max 1 (2 / lam1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨C', hC', fun k {p n} hp {η} hη hn ↦ ?_⟩
  have hlog : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη.1 |>.mpr hη.2)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hn1 : (1 : ℝ) ≤ n := (one_le_nMin σsq lam1 p η).trans hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnum_nn : 0 ≤ (p : ℝ) + Real.log η⁻¹ := by linarith
  have hn_ge_num : (p : ℝ) + Real.log η⁻¹ ≤ (n : ℝ) := by
    rw [nMin_def] at hn
    have h2 : max 1 (4 * tailConst ^ 2 * σsq ^ 2 / (min (lam1 / 2) 1) ^ 2) *
        ((p : ℝ) + Real.log η⁻¹) ≤ (n : ℝ) := (le_max_right _ _).trans hn
    have hmax1 : 1 ≤ max 1 (4 * tailConst ^ 2 * σsq ^ 2 / (min (lam1 / 2) 1) ^ 2) :=
      le_max_left _ _
    exact (le_mul_of_one_le_left hnum_nn hmax1).trans h2
  let u : ℝ := ((p : ℝ) + Real.log η⁻¹) / n
  have hu_nn : 0 ≤ u := div_nonneg hnum_nn hn_pos.le
  have hu_le1 : u ≤ 1 := (div_le_one hn_pos).mpr hn_ge_num
  have hu_le_sqrt : u ≤ Real.sqrt u := by
    have h1 : u ^ 2 ≤ u := by nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hsqrt_eq : Real.sqrt u =
      (n : ℝ)⁻¹ ^ (1 / 2 : ℝ) * ((p : ℝ) + Real.log η⁻¹) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show u = ((p : ℝ) + Real.log η⁻¹) * (n : ℝ)⁻¹ by
        simp [u, div_eq_mul_inv],
      Real.mul_rpow hnum_nn (inv_nonneg.mpr hn_pos.le), mul_comm]
  have hd_le := divBoundCoeff_le k hlam p
  have ht := tailConst_pos.le
  rw [epsMin_def]
  calc divBoundCoeff k lam1 p * tailConst * σsq * (u + Real.sqrt u)
      ≤ ((p : ℝ) * max 1 (2 / lam1)) * tailConst * (σsq + 1) * (2 * Real.sqrt u) := by
        gcongr <;> linarith
    _ = C' * (p : ℝ) * Real.sqrt u := by dsimp only [C']; ring
    _ = C' * (p : ℝ) * (n : ℝ)⁻¹ ^ (1 / 2 : ℝ) *
          ((p : ℝ) + Real.log η⁻¹) ^ (1 / 2 : ℝ) := by
        rw [hsqrt_eq]; ring

/-- For `n ≥ nMin σsq lam1 p η`, the concentration radius `rho(p, n, η)` is at most
`min (lam1 / 2) 1`. -/
theorem rho_le_min_half_one_of_ge_nMin {σsq lam1 : ℝ} (hσ : 0 ≤ σsq) (hlam : 0 < lam1)
    {p n : ℕ} {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hn : nMin σsq lam1 p η ≤ (n : ℝ)) :
    tailConst * σsq * (((p : ℝ) + Real.log η⁻¹) / n +
      Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) ≤ min (lam1 / 2) 1 := by
  let τ : ℝ := min (lam1 / 2) 1
  have hτ : 0 < τ := lt_min (by linarith) zero_lt_one
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [mul_zero, zero_mul]; exact hτ.le
  have hlog : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη.1 |>.mpr hη.2)
  have hnum_nn : 0 ≤ (p : ℝ) + Real.log η⁻¹ := by positivity
  have hn1 : (1 : ℝ) ≤ n := (one_le_nMin σsq lam1 p η).trans hn
  have hn_pos : (0 : ℝ) < n := by linarith
  rw [nMin_def] at hn
  have h2 : max 1 (4 * tailConst ^ 2 * σsq ^ 2 / τ ^ 2) *
      ((p : ℝ) + Real.log η⁻¹) ≤ (n : ℝ) :=
    (le_max_right _ _).trans hn
  have hn_ge_num : (p : ℝ) + Real.log η⁻¹ ≤ (n : ℝ) :=
    (le_mul_of_one_le_left hnum_nn (le_max_left _ _)).trans h2
  have hn_ge_tau : (4 * tailConst ^ 2 * σsq ^ 2 / τ ^ 2) *
      ((p : ℝ) + Real.log η⁻¹) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hnum_nn).trans h2
  let u : ℝ := ((p : ℝ) + Real.log η⁻¹) / n
  have hu_nn : 0 ≤ u := div_nonneg hnum_nn hn_pos.le
  have hu_le1 : u ≤ 1 := (div_le_one hn_pos).mpr hn_ge_num
  have hu_le_sqrt : u ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by nlinarith)
  have hu_le_tau : u ≤ (τ / (2 * tailConst * σsq)) ^ 2 := by
    have ht := tailConst_pos
    rw [div_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hn_ge_tau (sq_nonneg τ)
    have hne : τ ^ 2 ≠ 0 := (pow_pos hτ 2).ne'
    calc ((p : ℝ) + Real.log η⁻¹) * (4 * tailConst ^ 2 * σsq ^ 2)
        = (4 * tailConst ^ 2 * σsq ^ 2 / τ ^ 2 * ((p : ℝ) + Real.log η⁻¹)) * τ ^ 2 := by
          field_simp
      _ ≤ (n : ℝ) * τ ^ 2 := hmul
      _ = τ ^ 2 * (n : ℝ) := mul_comm _ _
  have hsqrt_le : Real.sqrt u ≤ τ / (2 * tailConst * σsq) := by
    have ht := tailConst_pos
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hu_le_tau⟩
  have h2sqrt : u + Real.sqrt u ≤ 2 * (τ / (2 * tailConst * σsq)) := by linarith
  have ht_ne : tailConst ≠ 0 := tailConst_pos.ne'
  calc tailConst * σsq * (u + Real.sqrt u)
      ≤ tailConst * σsq * (2 * (τ / (2 * tailConst * σsq))) :=
        mul_le_mul_of_nonneg_left h2sqrt (mul_nonneg tailConst_pos.le hσ_pos.le)
    _ = τ := by field_simp [ht_ne, hσ_pos.ne']

/-- **Finite-sample performance guarantee (`proposition:finite-sample-guarantees`)** for the
Bessel-corrected sample covariance matrix: for any of the seven divergences `k : DivergenceKind`,
if `n ≥ nMin` and `ε ≥ epsMin`, then
`Sigma0 ∈ UncertaintySet (matrixDiv k) (besselSampleCov X) ε` with probability at least `1 - η`.
-/
theorem prop_finite_sample_guarantees {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (k : DivergenceKind) {p n : ℕ} (hp : 0 < p)
    {Sigma0 : Matrix (Fin p) (Fin p) ℝ} (hSigma0 : Sigma0.PosDef) {σsq : ℝ≥0}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (hX_meas : ∀ j, Measurable (X j))
    (hX_subg : ∀ j, IsSubgaussianVec (X j) σsq P)
    (hSigma0_eq : popSecondMoment X P = Sigma0)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hn : nMin (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p η ≤ (n : ℝ))
    {ε : ℝ} (hε : epsMin k (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p n η ≤ ε) :
    1 - η ≤ P.real {ω | Sigma0 ∈ UncertaintySet (matrixDiv k)
      (besselSampleCov (fun j ↦ X j ω)) ε} := by
  have hlam : 0 < eigAsc hSigma0.1 ⟨0, hp⟩ := eigAsc_posDef_pos hSigma0 ⟨0, hp⟩
  have hn_nat : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := (one_le_nMin (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p η).trans hn
    exact_mod_cast h1
  have htail := lem_operator_norm_tail_const hn_nat h_indep hX_meas hX_subg hη
  rw [hSigma0_eq] at htail
  have hrho_le := rho_le_min_half_one_of_ge_nMin σsq.coe_nonneg hlam hη hn
  have hsub : {ω | Matrix.spectralNorm (besselSampleCov (fun j ↦ X j ω) - Sigma0) ≤
        tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))} ⊆
      {ω | Sigma0 ∈ UncertaintySet (matrixDiv k) (besselSampleCov (fun j ↦ X j ω)) ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mem_uncertaintySet_iff] at hω ⊢
    refine ⟨hSigma0.posSemidef, ?_⟩
    have hnorm_half : Matrix.spectralNorm (besselSampleCov (fun j ↦ X j ω) - Sigma0) ≤
        eigAsc hSigma0.1 ⟨0, hp⟩ / 2 := hω.trans (hrho_le.trans (min_le_left _ _))
    have hnorm_one : Matrix.spectralNorm (besselSampleCov (fun j ↦ X j ω) - Sigma0) ≤ 1 :=
      hω.trans (hrho_le.trans (min_le_right _ _))
    have hdiv := matrixDiv_le_divBoundCoeff_mul_spectralNorm k hp hSigma0
      (isHermitian_besselSampleCov _) hnorm_half hnorm_one
    have hmul : divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p *
        Matrix.spectralNorm (besselSampleCov (fun j ↦ X j ω) - Sigma0) ≤ ε := by
      have hd := divBoundCoeff_nonneg k hlam.le p
      have h1 : divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p *
          Matrix.spectralNorm (besselSampleCov (fun j ↦ X j ω) - Sigma0) ≤
          epsMin k (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p n η := by
        rw [epsMin_def, mul_assoc (divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p) tailConst,
          mul_assoc (divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p)]
        exact mul_le_mul_of_nonneg_left hω hd
      exact h1.trans hε
    exact hdiv.trans (WithTop.coe_le_coe.mpr hmul)
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  linarith [hη.1, htail, hmono]

/-- Finite-sample performance guarantee for the uncentered empirical second-moment matrix
`empSecondMoment X ω`. -/
theorem prop_finite_sample_guarantees_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (k : DivergenceKind) {p n : ℕ} (hp : 0 < p)
    {Sigma0 : Matrix (Fin p) (Fin p) ℝ} (hSigma0 : Sigma0.PosDef) {σsq : ℝ≥0}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (hX_meas : ∀ j, Measurable (X j))
    (hX_subg : ∀ j, IsSubgaussianVec (X j) σsq P)
    (hSigma0_eq : popSecondMoment X P = Sigma0)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hn : nMin (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p η ≤ (n : ℝ))
    {ε : ℝ} (hε : epsMin k (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p n η ≤ ε) :
    1 - η ≤ P.real {ω | Sigma0 ∈ UncertaintySet (matrixDiv k) (empSecondMoment X ω) ε} := by
  have hlam : 0 < eigAsc hSigma0.1 ⟨0, hp⟩ := eigAsc_posDef_pos hSigma0 ⟨0, hp⟩
  have hn_nat : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := (one_le_nMin (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p η).trans hn
    exact_mod_cast h1
  have htail := lem_operator_norm_tail_secondMoment_const hn_nat h_indep hX_meas hX_subg hη
  rw [hSigma0_eq] at htail
  have hrho_le := rho_le_min_half_one_of_ge_nMin σsq.coe_nonneg hlam hη hn
  have hsub : {ω | Matrix.spectralNorm (empSecondMoment X ω - Sigma0) ≤
        tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))} ⊆
      {ω | Sigma0 ∈ UncertaintySet (matrixDiv k) (empSecondMoment X ω) ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mem_uncertaintySet_iff] at hω ⊢
    refine ⟨hSigma0.posSemidef, ?_⟩
    have hHerm : (empSecondMoment X ω).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, empSecondMoment_apply]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hnorm_half : Matrix.spectralNorm (empSecondMoment X ω - Sigma0) ≤
        eigAsc hSigma0.1 ⟨0, hp⟩ / 2 := hω.trans (hrho_le.trans (min_le_left _ _))
    have hnorm_one : Matrix.spectralNorm (empSecondMoment X ω - Sigma0) ≤ 1 :=
      hω.trans (hrho_le.trans (min_le_right _ _))
    have hdiv :=
      matrixDiv_le_divBoundCoeff_mul_spectralNorm k hp hSigma0 hHerm hnorm_half hnorm_one
    have hmul : divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p *
        Matrix.spectralNorm (empSecondMoment X ω - Sigma0) ≤ ε := by
      have hd := divBoundCoeff_nonneg k hlam.le p
      have h1 : divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p *
          Matrix.spectralNorm (empSecondMoment X ω - Sigma0) ≤
          epsMin k (σsq : ℝ) (eigAsc hSigma0.1 ⟨0, hp⟩) p n η := by
        rw [epsMin_def, mul_assoc (divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p) tailConst,
          mul_assoc (divBoundCoeff k (eigAsc hSigma0.1 ⟨0, hp⟩) p)]
        exact mul_le_mul_of_nonneg_left hω hd
      exact h1.trans hε
    exact hdiv.trans (WithTop.coe_le_coe.mpr hmul)
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  linarith [hη.1, htail, hmono]

end FiniteSampleGuarantees

end Papers.arxiv_2405_20124
