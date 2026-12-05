module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian
   perspective", arXiv:2404.05956, https://arxiv.org/abs/2404.05956v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05956.IASConvergence

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Small-Shape L1 Limit, SNR Exchangeability, and Hybrid IAS Compatibility

Formalization of Theorem 4.2 and Section 4.1 of D. Calvetti and E. Somersalo,
"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"
(`arXiv:2404.05956`):

1. **Small-shape limit to `ℓ_1`-regularized Tikhonov (`Theorem 4.2`, `\eqref{ell1}`)**:
   - Uniform approximation of the marginalized gamma penalty `gammaMarginalPenalty ϑ_j η z_j` by
     `√2 |z_j| / √ϑ_j` as `η → 0⁺`, and convergence `ẑ_η → z*` whenever `G_0` admits a unique
     global minimizer `z*`.
2. **SNR-exchangeability sensitivity weighting (`lines 398–401`)**:
   - Substitution `ϑ_j = α · SNR / ‖a^{(j)}‖₂²` reproduces the column-norm sensitivity weights
     `∑ j, ‖a^{(j)}‖₂ |z_j|`.
3. **Hybrid IAS compatibility equations (`Section 4.1`, `\eqref{compatibility}`,
   `\eqref{compatibility2}`)**:
   - Exact formalization of the zero-support baseline variance compatibility and marginal
     generalized-gamma expectation compatibility conditions, together with closed-form compatible
     parameter relations for `r₁ = 1`, `k_ℓ = 1`, and `r₂ ∈ {1/2, -1/2, -1}`.

## Main declarations

- `ellOneTikhonovObj`, `gammaMarginalPenalty_sub_abs_bound`, `continuous_ellOneTikhonovObj`,
  `convexOn_ellOneTikhonovObj`, `tendsto_mapEstimate_ellOne`: Theorem 4.2 `η → 0⁺` convergence
  to the `ℓ_1`-penalized functional.
- `ellOnePenalty_snrExchangeable`: SNR-exchangeability sensitivity-weight identity.
- `HybridCompatible`, `hybridCompatible_invGamma_params`, `hybridCompatible_half_params`,
  `hybridCompatible_negHalf_params`: Section 4.1 hybrid IAS compatibility conditions and exact
  parameter conversions.

## Source correspondence

- `Napoli_2024_Article_4.tex`, Section 4 (`Theorem 4.2`,
  `\eqref{ell1}`, `\eqref{compatibility}`, `\eqref{compatibility2}`, lines 389–428).
-/

@[expose] public section

open Filter MeasureTheory PaperLib Real Set Topology
open scoped Matrix

namespace Papers.arxiv_2404_05956

/-! ### 1. Small-Shape L1 Limit and SNR-Exchangeability Weighting (Theorem 4.2) -/

section TheoremFourTwo

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Limiting `ℓ_1`-regularized Tikhonov functional
`G_0(z) = (1/2) ‖b - A z‖₂² + √2 ∑ j, |z_j| / √ϑ_j` from Theorem 4.2 (`\eqref{ell1}`). -/
noncomputable def ellOneTikhonovObj (A : Matrix m n ℝ) (b : m → ℝ) (ϑ : n → ℝ) (z : n → ℝ) : ℝ :=
  (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) +
    Real.sqrt 2 * ∑ j : n, |z j| / Real.sqrt (ϑ j)

/-- Definitional expansion of `ellOneTikhonovObj`. -/
theorem ellOneTikhonovObj_def (A : Matrix m n ℝ) (b : m → ℝ) (ϑ : n → ℝ) (z : n → ℝ) :
    ellOneTikhonovObj A b ϑ z =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) +
        Real.sqrt 2 * ∑ j : n, |z j| / Real.sqrt (ϑ j) := rfl

/-- Quantitative approximation bound between `gammaMarginalPenalty ϑval η u` and
`√2 |u| / √ϑval` for `0 < η ≤ 1` and `ϑval > 0`. -/
theorem gammaMarginalPenalty_sub_abs_bound {ϑval η u : ℝ} (hϑ : 0 < ϑval) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    |gammaMarginalPenalty ϑval η u - Real.sqrt 2 * (|u| / Real.sqrt ϑval)| ≤
      η * (2 + |Real.log (η / 2)| + 1 + |u| / Real.sqrt (2 * ϑval)) := by
  set lam := η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))
  have hlam_pos : 0 < lam := by
    have : 0 ≤ Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := Real.sqrt_nonneg _
    dsimp only [lam]
    linarith
  have hsqrt_u : Real.sqrt (u ^ 2 / (2 * ϑval)) = |u| / Real.sqrt (2 * ϑval) := by
    rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq_eq_abs]
  have htarget : Real.sqrt 2 * (|u| / Real.sqrt ϑval) = 2 * (|u| / Real.sqrt (2 * ϑval)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr hϑ).ne']
    rw [hsq2]
    ring
  have hsqrt_le : Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) ≤
      η / 2 + |u| / Real.sqrt (2 * ϑval) := by
    rw [← hsqrt_u]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : Real.sqrt (u ^ 2 / (2 * ϑval)) ^ 2 = u ^ 2 / (2 * ϑval) :=
      Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ η * Real.sqrt (u ^ 2 / (2 * ϑval)) := by positivity
    nlinarith
  have hsqrt_ge : |u| / Real.sqrt (2 * ϑval) ≤ Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := by
    rw [← hsqrt_u]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have h2lam_lo : 0 ≤ 2 * lam - Real.sqrt 2 * (|u| / Real.sqrt ϑval) := by
    rw [htarget]
    dsimp only [lam]
    linarith
  have h2lam_hi : 2 * lam - Real.sqrt 2 * (|u| / Real.sqrt ϑval) ≤ 2 * η := by
    rw [htarget]
    dsimp only [lam]
    linarith
  have hlog_lo : Real.log (η / 2) ≤ Real.log lam :=
    Real.log_le_log (by positivity)
      (by dsimp only [lam]; linarith [Real.sqrt_nonneg (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))])
  have hlog_hi : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos hlam_pos
  have habs_log : |Real.log lam| ≤ |Real.log (η / 2)| + (1 + |u| / Real.sqrt (2 * ϑval)) := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (η / 2))]
    · have hlam_ub : lam ≤ 1 + |u| / Real.sqrt (2 * ϑval) := by
        dsimp only [lam]
        linarith
      linarith [abs_nonneg (Real.log (η / 2))]
  have hmain := gammaMarginalPenalty_eq_two_mul_sub (u := u) hϑ hη
  have heq : gammaMarginalPenalty ϑval η u - Real.sqrt 2 * (|u| / Real.sqrt ϑval) =
      (2 * lam - Real.sqrt 2 * (|u| / Real.sqrt ϑval)) - η - η * Real.log lam := by
    dsimp only [lam]
    linarith
  rw [heq, abs_le]
  have hmul_abs :
      |η * Real.log lam| ≤ η * (|Real.log (η / 2)| + (1 + |u| / Real.sqrt (2 * ϑval))) := by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left habs_log hη.le
  obtain ⟨hml, hmr⟩ := abs_le.mp hmul_abs
  constructor <;> nlinarith

/-- Continuity of `ellOneTikhonovObj A b ϑ`. -/
theorem continuous_ellOneTikhonovObj (A : Matrix m n ℝ) (b : m → ℝ) (ϑ : n → ℝ) :
    Continuous (ellOneTikhonovObj A b ϑ) := by
  rw [show ellOneTikhonovObj A b ϑ = fun z ↦
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) +
        Real.sqrt 2 * ∑ j : n, |z j| / Real.sqrt (ϑ j) from funext (ellOneTikhonovObj_def A b ϑ)]
  have hquad : Continuous (fun z : n → ℝ ↦ Matrix.vecL2NormSq (b - A *ᵥ z)) := by
    simp only [Matrix.vecL2NormSq_def, Pi.sub_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hl1 : Continuous (fun z : n → ℝ ↦ ∑ j : n, |z j| / Real.sqrt (ϑ j)) := by
    fun_prop
  exact (continuous_const.mul hquad).add (continuous_const.mul hl1)

/-- Convexity of `ellOneTikhonovObj A b ϑ`. -/
theorem convexOn_ellOneTikhonovObj (A : Matrix m n ℝ) (b : m → ℝ) {ϑ : n → ℝ}
    (hϑ : ∀ j, 0 < ϑ j) :
    ConvexOn ℝ Set.univ (ellOneTikhonovObj A b ϑ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b' ha hb' hab ↦ ?_⟩
  simp only [ellOneTikhonovObj_def, smul_eq_mul]
  have hquad_conv : Matrix.vecL2NormSq (b - A *ᵥ (a • z₁ + b' • z₂)) ≤
      a * Matrix.vecL2NormSq (b - A *ᵥ z₁) + b' * Matrix.vecL2NormSq (b - A *ᵥ z₂) := by
    have hsplit : b - A *ᵥ (a • z₁ + b' • z₂) =
        a • (b - A *ᵥ z₁) + b' • (b - A *ᵥ z₂) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      linear_combination -(b i) * hab
    rw [hsplit]
    simp only [Matrix.vecL2NormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb'_eq : b' = 1 - a := by linarith
    have hsq : a * ((b - A *ᵥ z₁) i) ^ 2 + b' * ((b - A *ᵥ z₂) i) ^ 2 -
        (a * (b - A *ᵥ z₁) i + b' * (b - A *ᵥ z₂) i) ^ 2 =
        a * b' * ((b - A *ᵥ z₁) i - (b - A *ᵥ z₂) i) ^ 2 := by
      rw [hb'_eq]
      ring
    have hnn : 0 ≤ a * b' * ((b - A *ᵥ z₁) i - (b - A *ᵥ z₂) i) ^ 2 := by positivity
    linarith
  have hl1_conv : ∑ j : n, |(a • z₁ + b' • z₂) j| / Real.sqrt (ϑ j) ≤
      a * ∑ j : n, |z₁ j| / Real.sqrt (ϑ j) + b' * ∑ j : n, |z₂ j| / Real.sqrt (ϑ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have habs : |a * z₁ j + b' * z₂ j| ≤ a * |z₁ j| + b' * |z₂ j| := by
      calc |a * z₁ j + b' * z₂ j| ≤ |a * z₁ j| + |b' * z₂ j| := abs_add_le _ _
        _ = a * |z₁ j| + b' * |z₂ j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']
    have hsq_pos : 0 < Real.sqrt (ϑ j) := Real.sqrt_pos.mpr (hϑ j)
    calc |a * z₁ j + b' * z₂ j| / Real.sqrt (ϑ j)
        ≤ (a * |z₁ j| + b' * |z₂ j|) / Real.sqrt (ϑ j) :=
          div_le_div_of_nonneg_right habs hsq_pos.le
      _ = a * (|z₁ j| / Real.sqrt (ϑ j)) + b' * (|z₂ j| / Real.sqrt (ϑ j)) := by ring
  have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- **Theorem 4.2 (Small-Shape Limit `η → 0⁺` to `ℓ_1` Tikhonov Functional)**:
Whenever `G_0(z) = ellOneTikhonovObj A b ϑ z` has a unique global minimizer `z*`, any family
`ẑ_η` of global minimizers of `gammaMarginalObj A b ϑ η` converges to `z*` as `η → 0⁺`. -/
theorem tendsto_mapEstimate_ellOne (A : Matrix m n ℝ) (b : m → ℝ) {ϑ : n → ℝ}
    (hϑ : ∀ j, 0 < ϑ j) {zStar : n → ℝ}
    (hzStar : ∀ z : n → ℝ, z ≠ zStar → ellOneTikhonovObj A b ϑ zStar < ellOneTikhonovObj A b ϑ z)
    {zEst : ℝ → n → ℝ}
    (hzEst : ∀ η : ℝ, 0 < η → IsMinOn (gammaMarginalObj A b ϑ η) Set.univ (zEst η)) :
    Tendsto zEst (𝓝[>] 0) (𝓝 zStar) := by
  by_cases hn : IsEmpty n
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun η ↦ Subsingleton.elim _ _)
  · rw [not_isEmpty_iff] at hn
    obtain ⟨j₀⟩ := hn
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let S : Set (n → ℝ) := Metric.sphere zStar (ε / 2)
    have hS_ne : S.Nonempty := by
      classical
      refine ⟨Function.update zStar j₀ (zStar j₀ + ε / 2), ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp [abs_of_pos hε]
        · simp [hj, le_of_lt (by positivity : 0 < ε / 2)]
      · have hle := norm_le_pi_norm (Function.update zStar j₀ (zStar j₀ + ε / 2) - zStar) j₀
        simp only [Pi.sub_apply, Function.update_self, add_sub_cancel_left, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < ε / 2)] at hle
        exact hle
    have hS_compact : IsCompact S := isCompact_sphere zStar (ε / 2)
    obtain ⟨wMin, hwMin_S, hwMin_min⟩ :=
      hS_compact.exists_isMinOn hS_ne (continuous_ellOneTikhonovObj A b ϑ).continuousOn
    have hwMin_ne : wMin ≠ zStar := by
      intro heq
      rw [Metric.mem_sphere, heq, dist_self] at hwMin_S
      linarith
    set δ := ellOneTikhonovObj A b ϑ wMin - ellOneTikhonovObj A b ϑ zStar
    have hδ_pos : 0 < δ := sub_pos.mpr (hzStar wMin hwMin_ne)
    have houtside : ∀ z : n → ℝ, ε / 2 ≤ dist z zStar →
        ellOneTikhonovObj A b ϑ zStar + δ ≤ ellOneTikhonovObj A b ϑ z := by
      intro z hz_dist
      have hd_pos : 0 < dist z zStar := lt_of_lt_of_le (by positivity) hz_dist
      set t : ℝ := (ε / 2) / dist z zStar
      have ht_pos : 0 < t := div_pos (by positivity) hd_pos
      have ht_le1 : t ≤ 1 := (div_le_one hd_pos).mpr hz_dist
      let w : n → ℝ := (1 - t) • zStar + t • z
      have hw_S : w ∈ S := by
        rw [Metric.mem_sphere]
        have hw_sub : w - zStar = t • (z - zStar) := by
          ext j
          simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
        dsimp only [t]
        exact div_mul_cancel₀ _ hd_pos.ne'
      have hconv := (convexOn_ellOneTikhonovObj A b hϑ).2 (Set.mem_univ zStar) (Set.mem_univ z)
        (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
      rw [smul_eq_mul, smul_eq_mul] at hconv
      have hw_ge : ellOneTikhonovObj A b ϑ wMin ≤ ellOneTikhonovObj A b ϑ w := hwMin_min hw_S
      dsimp only [δ]
      have h1 : t * ellOneTikhonovObj A b ϑ wMin ≤ t * ellOneTikhonovObj A b ϑ w :=
        mul_le_mul_of_nonneg_left hw_ge ht_pos.le
      nlinarith
    have hη_log_le : ∀ η : ℝ, 0 < η → η ≤ 1 → η * |Real.log (η / 2)| ≤ 2 := by
      intro η hη hη1
      have hhalf_pos : 0 < η / 2 := by positivity
      have hhalf_le1 : η / 2 ≤ 1 := by linarith
      have habs : |Real.log (η / 2)| = Real.log ((η / 2)⁻¹) := by
        rw [abs_of_nonpos (Real.log_nonpos hhalf_pos.le hhalf_le1), Real.log_inv]
      have hlog_ub : Real.log ((η / 2)⁻¹) ≤ (η / 2)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hhalf_pos)
      rw [habs]
      calc η * Real.log ((η / 2)⁻¹) ≤ η * ((η / 2)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hlog_ub hη.le
        _ = 2 - η := by field_simp [hη.ne']
        _ ≤ 2 := by linarith
    let M0 : ℝ := ellOneTikhonovObj A b ϑ zStar +
      ∑ j : n, (5 + |zStar j| / Real.sqrt (2 * ϑ j)) +
      ∑ j : n, Real.log 2
    let B : ℝ := ∑ j : n, (|M0| + 1) * Real.sqrt (2 * ϑ j)
    have hB_pos : 0 < B := by
      refine Finset.sum_pos (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀⟩
      have hsq : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
      positivity
    have hzEst_bound : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ j : n, |zEst η j| ≤ B := by
      intro η hη hη1 j
      have hmin_η : gammaMarginalObj A b ϑ η (zEst η) ≤ gammaMarginalObj A b ϑ η zStar :=
        isMinOn_univ_iff.mp (hzEst η hη) zStar
      have hstar_ub : gammaMarginalObj A b ϑ η zStar ≤
          ellOneTikhonovObj A b ϑ zStar + ∑ i : n, (5 + |zStar i| / Real.sqrt (2 * ϑ i)) := by
        rw [gammaMarginalObj_def, ellOneTikhonovObj_def, Finset.mul_sum]
        have hsum_le : ∑ i : n, gammaMarginalPenalty (ϑ i) η (zStar i) ≤
            ∑ i : n, (Real.sqrt 2 * (|zStar i| / Real.sqrt (ϑ i)) +
              (5 + |zStar i| / Real.sqrt (2 * ϑ i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbd := gammaMarginalPenalty_sub_abs_bound (u := zStar i) (hϑ i) hη hη1
          have hηl := hη_log_le η hη hη1
          have hprod : η * (2 + |Real.log (η / 2)| + 1 + |zStar i| / Real.sqrt (2 * ϑ i)) ≤
              5 + |zStar i| / Real.sqrt (2 * ϑ i) := by
            have hmul_z : η * (|zStar i| / Real.sqrt (2 * ϑ i)) ≤
                |zStar i| / Real.sqrt (2 * ϑ i) :=
              mul_le_of_le_one_left (by positivity) hη1
            have hexp : η * (2 + |Real.log (η / 2)| + 1 + |zStar i| / Real.sqrt (2 * ϑ i)) =
                3 * η + η * |Real.log (η / 2)| + η * (|zStar i| / Real.sqrt (2 * ϑ i)) := by ring
            linarith
          linarith [(abs_le.mp hbd).2]
        rw [Finset.sum_add_distrib] at hsum_le
        linarith
      have hc_ub : ∑ i : n, η * (Real.log (2 * η) - 1) ≤ ∑ i : n, Real.log 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlog2 : Real.log (2 * η) - 1 ≤ Real.log 2 := by
          have := Real.log_le_log (by positivity : 0 < 2 * η) (by linarith : 2 * η ≤ 2)
          linarith
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have hcoerc := abs_le_of_gammaMarginalObj A b hϑ hη (zEst η) j
      have hsq_pos : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
      have hM_le : gammaMarginalObj A b ϑ η (zEst η) + ∑ i : n, η * (Real.log (2 * η) - 1) ≤
          |M0| + 1 := by
        dsimp only [M0]
        linarith [le_abs_self M0]
      have hterm_le : (|M0| + 1) * Real.sqrt (2 * ϑ j) ≤ B := by
        change (|M0| + 1) * Real.sqrt (2 * ϑ j) ≤
          ∑ i : n, (|M0| + 1) * Real.sqrt (2 * ϑ i)
        exact Finset.single_le_sum (f := fun i : n ↦ (|M0| + 1) * Real.sqrt (2 * ϑ i))
          (fun i _ ↦ mul_nonneg (by linarith [abs_nonneg M0]) (Real.sqrt_nonneg _))
          (Finset.mem_univ j)
      exact hcoerc.trans ((mul_le_mul_of_nonneg_right hM_le hsq_pos.le).trans hterm_le)
    let K : ℝ := ∑ j : n, (6 + B / Real.sqrt (2 * ϑ j) + |zStar j| / Real.sqrt (2 * ϑ j))
    have hK_pos : 0 < K := by
      refine Finset.sum_pos (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀⟩
      have := div_nonneg hB_pos.le (Real.sqrt_nonneg (2 * ϑ j))
      have := div_nonneg (abs_nonneg (zStar j)) (Real.sqrt_nonneg (2 * ϑ j))
      linarith
    have ht_zero :
        Tendsto (fun η : ℝ ↦ η * K + 2 * (Fintype.card n : ℝ) * (η * |Real.log (η / 2)|))
          (𝓝[>] 0) (𝓝 0) := by
      have h1c : Continuous (fun η : ℝ ↦ η * K) := by fun_prop
      have h1 : Tendsto (fun η : ℝ ↦ η * K) (𝓝[>] 0) (𝓝 0) := by
        simpa [ContinuousWithinAt] using h1c.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
      have h2 : Tendsto (fun η : ℝ ↦ η * |Real.log (η / 2)|) (𝓝[>] 0) (𝓝 0) := by
        have h4c : Continuous (fun η : ℝ ↦ 4 * Real.sqrt (η / 2)) := by fun_prop
        have h4 : Tendsto (fun η : ℝ ↦ 4 * Real.sqrt (η / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa [ContinuousWithinAt] using h4c.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          exact mul_nonneg hη.le (abs_nonneg _)
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with η ⟨hη0, hη2⟩
          have ht_pos : 0 < η / 2 := half_pos hη0
          have ht_lt1 : η / 2 < 1 := by linarith
          have habs : |Real.log (η / 2)| = Real.log ((η / 2)⁻¹) := by
            rw [abs_of_nonpos (Real.log_nonpos ht_pos.le ht_lt1.le), Real.log_inv]
          have hsq : (η / 2)⁻¹ = Real.sqrt ((η / 2)⁻¹) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          have hlog_le : Real.log ((η / 2)⁻¹) ≤ 2 * Real.sqrt ((η / 2)⁻¹) := by
            conv_lhs => rw [hsq]
            rw [Real.log_pow]
            push_cast
            have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (η / 2)⁻¹))
            linarith
          have hprod_sq : (η / 2) * Real.sqrt ((η / 2)⁻¹) = Real.sqrt (η / 2) := by
            rw [Real.sqrt_inv]
            calc (η / 2) * (Real.sqrt (η / 2))⁻¹
                = (Real.sqrt (η / 2) ^ 2) * (Real.sqrt (η / 2))⁻¹ := by
                    rw [Real.sq_sqrt ht_pos.le]
              _ = Real.sqrt (η / 2) := by
                    rw [sq, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne', mul_one]
          rw [habs]
          calc η * Real.log ((η / 2)⁻¹)
              ≤ η * (2 * Real.sqrt ((η / 2)⁻¹)) :=
                mul_le_mul_of_nonneg_left hlog_le hη0.le
            _ = 4 * ((η / 2) * Real.sqrt ((η / 2)⁻¹)) := by ring
            _ = 4 * Real.sqrt (η / 2) := by rw [hprod_sq]
      simpa using h1.add (tendsto_const_nhds.mul h2)
    have hev := (Metric.tendsto_nhdsWithin_nhds.mp ht_zero) (δ / 2) (by positivity)
    obtain ⟨d, hd_pos, hd⟩ := hev
    refine ⟨min 1 d, lt_min zero_lt_one hd_pos, fun η hη_mem hη_dist ↦ ?_⟩
    rw [Set.mem_Ioi] at hη_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_mem] at hη_dist
    have hη1 : η ≤ 1 := (lt_of_lt_of_le hη_dist (min_le_left 1 d)).le
    have hηd : dist η 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_mem]
      exact lt_of_lt_of_le hη_dist (min_le_right 1 d)
    have hsmall := hd hη_mem hηd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have := abs_nonneg (Real.log (η / 2))
      positivity)] at hsmall
    have hsub_cancel : ∀ a b c : ℝ, (a + b) - (a + c) = b - c := fun _ _ _ ↦ by ring
    have hdiff_est : ellOneTikhonovObj A b ϑ (zEst η) - gammaMarginalObj A b ϑ η (zEst η) ≤
        ∑ j : n, η * (2 + |Real.log (η / 2)| + 1 + B / Real.sqrt (2 * ϑ j)) := by
      rw [ellOneTikhonovObj_def, gammaMarginalObj_def, Finset.mul_sum, hsub_cancel,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hbd := gammaMarginalPenalty_sub_abs_bound (u := zEst η j) (hϑ j) hη_mem hη1
      have hle_j : |zEst η j| / Real.sqrt (2 * ϑ j) ≤ B / Real.sqrt (2 * ϑ j) :=
        div_le_div_of_nonneg_right (hzEst_bound η hη_mem hη1 j) (Real.sqrt_nonneg _)
      have hmul_le : η * (2 + |Real.log (η / 2)| + 1 + |zEst η j| / Real.sqrt (2 * ϑ j)) ≤
          η * (2 + |Real.log (η / 2)| + 1 + B / Real.sqrt (2 * ϑ j)) :=
        mul_le_mul_of_nonneg_left (by linarith) hη_mem.le
      linarith [(abs_le.mp hbd).1]
    have hdiff_star : gammaMarginalObj A b ϑ η zStar - ellOneTikhonovObj A b ϑ zStar ≤
        ∑ j : n, η * (2 + |Real.log (η / 2)| + 1 + |zStar j| / Real.sqrt (2 * ϑ j)) := by
      rw [gammaMarginalObj_def, ellOneTikhonovObj_def, Finset.mul_sum, hsub_cancel,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦
        (abs_le.mp (gammaMarginalPenalty_sub_abs_bound (u := zStar j) (hϑ j) hη_mem hη1)).2
    have hsum_eq : (∑ j : n, η * (2 + |Real.log (η / 2)| + 1 + B / Real.sqrt (2 * ϑ j))) +
        (∑ j : n, η * (2 + |Real.log (η / 2)| + 1 + |zStar j| / Real.sqrt (2 * ϑ j))) =
        η * K + 2 * (Fintype.card n : ℝ) * (η * |Real.log (η / 2)|) := by
      rw [← Finset.sum_add_distrib]
      dsimp only [K]
      rw [Finset.mul_sum]
      have hcard : 2 * (Fintype.card n : ℝ) * (η * |Real.log (η / 2)|) =
          ∑ _j : n, 2 * (η * |Real.log (η / 2)|) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hmin_η : gammaMarginalObj A b ϑ η (zEst η) ≤ gammaMarginalObj A b ϑ η zStar :=
      isMinOn_univ_iff.mp (hzEst η hη_mem) zStar
    have hlt_outside : ellOneTikhonovObj A b ϑ (zEst η) < ellOneTikhonovObj A b ϑ zStar + δ := by
      linarith
    have hdist_lt : dist (zEst η) zStar < ε / 2 := by
      by_contra hge
      push Not at hge
      linarith [houtside (zEst η) hge]
    linarith

/-- SNR-exchangeability sensitivity weighting (`lines 398–401`): choosing
`ϑ_j = α · SNR / ‖a^{(j)}‖₂²` transforms the `η → 0⁺` penalty into sensitivity-weighted `ℓ_1`
regularization `√(2 / (α · SNR)) ∑ j, ‖a^{(j)}‖₂ |z_j|`. -/
theorem ellOnePenalty_snrExchangeable (A : Matrix m n ℝ) {α snr : ℝ} (hα : 0 < α)
    (hsnr : 0 < snr) (hcol : ∀ j : n, Matrix.vecL2NormSq (fun i ↦ A i j) ≠ 0) (z : n → ℝ) :
    let ϑ : n → ℝ := fun j ↦ α * snr / Matrix.vecL2NormSq (fun i ↦ A i j)
    Real.sqrt 2 * ∑ j : n, |z j| / Real.sqrt (ϑ j) =
      Real.sqrt (2 / (α * snr)) *
        ∑ j : n, Real.sqrt (Matrix.vecL2NormSq (fun i ↦ A i j)) * |z j| := by
  intro ϑ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol_pos : 0 < Matrix.vecL2NormSq (fun i ↦ A i j) :=
    lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg _) (Ne.symm (hcol j))
  dsimp only [ϑ]
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < α * snr)).ne',
    (Real.sqrt_pos.mpr hcol_pos).ne']

end TheoremFourTwo

/-! ### 2. Hybrid IAS Hyperprior Compatibility Conditions (Section 4.1) -/

section HybridCompatibility

/-- Compatibility conditions (`\eqref{compatibility}`, `\eqref{compatibility2}`, lines 418–425)
matching two generalized gamma hyperprior parameter triples `(r₁, β₁, ϑ₁)` and `(r₂, β₂, ϑ₂)`
for a block of dimension `kReal`:
1. Equal baseline variance at `z_ℓ = 0`;
2. Equal marginal expected variance `E[Θ]`. -/
noncomputable def HybridCompatible (kReal r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) : Prop :=
  ϑ₁ * (β₁ - (kReal + 2) / (2 * r₁)) ^ (1 / r₁) =
      ϑ₂ * (β₂ - (kReal + 2) / (2 * r₂)) ^ (1 / r₂) ∧
    ϑ₁ * Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁ =
      ϑ₂ * Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂

/-- Definitional expansion of `HybridCompatible`. -/
theorem hybridCompatible_def (kReal r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) :
    HybridCompatible kReal r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ =
      (ϑ₁ * (β₁ - (kReal + 2) / (2 * r₁)) ^ (1 / r₁) =
          ϑ₂ * (β₂ - (kReal + 2) / (2 * r₂)) ^ (1 / r₂) ∧
        ϑ₁ * Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁ =
          ϑ₂ * Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂) := rfl

/-- Closed-form hybrid parameter conversion for `r₁ = 1`, `k_ℓ = 1` (`β₁ = η₁ + 3/2`, `η₁ > 0`),
and inverse gamma `r₂ = -1` (`line 427`): `β₂ = (5/3) η₁ + 1`, `ϑ₂ = ϑ₁ η₁ ((5/3) η₁ + 5/2)`. -/
theorem hybridCompatible_invGamma_params {η₁ ϑ₁ : ℝ} (hη₁ : 0 < η₁) :
    let β₁ := η₁ + 3 / 2
    let β₂ := (5 / 3) * η₁ + 1
    let ϑ₂ := ϑ₁ * η₁ * ((5 / 3) * η₁ + 5 / 2)
    HybridCompatible 1 1 β₁ ϑ₁ (-1) β₂ ϑ₂ := by
  intro β₁ β₂ ϑ₂
  have hβ₁_pos : 0 < β₁ := by dsimp only [β₁]; linarith
  have hβ₂_sub1_pos : 0 < β₂ - 1 := by dsimp only [β₂]; linarith
  have hβ₂_add_pos : 0 < β₂ + 3 / 2 := by dsimp only [β₂]; linarith
  have hΓ₁ : Real.Gamma (β₁ + 1) = β₁ * Real.Gamma β₁ := Real.Gamma_add_one hβ₁_pos.ne'
  have hΓ₂ : Real.Gamma β₂ = (β₂ - 1) * Real.Gamma (β₂ - 1) := by
    have h := Real.Gamma_add_one hβ₂_sub1_pos.ne'
    rwa [sub_add_cancel] at h
  rw [hybridCompatible_def]
  refine ⟨?_, ?_⟩
  · have h1 : (β₁ - (1 + 2) / (2 * 1)) ^ ((1 : ℝ) / 1) = η₁ := by
      dsimp only [β₁]
      norm_num
    have h2 : (β₂ - (1 + 2) / (2 * (-1))) ^ ((1 : ℝ) / (-1)) = (β₂ + 3 / 2)⁻¹ := by
      have heq1 : β₂ - (1 + 2) / (2 * (-1 : ℝ)) = β₂ + 3 / 2 := by ring
      have heq2 : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
      rw [heq1, heq2, Real.rpow_neg_one]
    rw [h1, h2]
    dsimp only [ϑ₂, β₂]
    field_simp [hβ₂_add_pos.ne']
    ring
  · have h1 : β₁ + 1 / (1 : ℝ) = β₁ + 1 := by norm_num
    have h2 : β₂ + 1 / (-1 : ℝ) = β₂ - 1 := by ring
    rw [h1, h2, hΓ₁, hΓ₂]
    have hΓβ₁_ne : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁_pos).ne'
    have hΓβ₂_ne : Real.Gamma (β₂ - 1) ≠ 0 := (Real.Gamma_pos_of_pos hβ₂_sub1_pos).ne'
    have hL : ϑ₁ * (β₁ * Real.Gamma β₁) / Real.Gamma β₁ = ϑ₁ * β₁ := by
      rw [← mul_assoc]
      exact mul_div_cancel_right₀ _ hΓβ₁_ne
    have hR : ϑ₂ * Real.Gamma (β₂ - 1) / ((β₂ - 1) * Real.Gamma (β₂ - 1)) = ϑ₂ / (β₂ - 1) :=
      mul_div_mul_right _ _ hΓβ₂_ne
    rw [hL, hR]
    dsimp only [ϑ₂, β₁, β₂]
    field_simp [hβ₂_sub1_pos.ne']
    ring

/-- Closed-form hybrid parameter relation for `r₁ = 1`, `k_ℓ = 1`, and `r₂ = 1 / 2` (`line 427`):
for any `β₂ > 3`, setting `η₁ = 3 (β₂ - 3)² / (2 (7 β₂ - 9))` and `ϑ₂ = ϑ₁ η₁ / (β₂ - 3)²`
satisfies both hybrid compatibility equations. -/
theorem hybridCompatible_half_params {β₂ ϑ₁ : ℝ} (hβ₂ : 3 < β₂) :
    let η₁ := 3 * (β₂ - 3) ^ 2 / (2 * (7 * β₂ - 9))
    let β₁ := η₁ + 3 / 2
    let ϑ₂ := ϑ₁ * η₁ / (β₂ - 3) ^ 2
    HybridCompatible 1 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂ := by
  intro η₁ β₁ ϑ₂
  have hden_pos : 0 < 7 * β₂ - 9 := by linarith
  have hsub_ne : β₂ - 3 ≠ 0 := sub_ne_zero.mpr hβ₂.ne'
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; positivity
  have hβ₁_pos : 0 < β₁ := by dsimp only [β₁]; linarith
  have hβ₂_pos : 0 < β₂ := by linarith
  have hΓ₁ : Real.Gamma (β₁ + 1) = β₁ * Real.Gamma β₁ := Real.Gamma_add_one hβ₁_pos.ne'
  have hΓ₂ : Real.Gamma (β₂ + 2) = (β₂ + 1) * (β₂ * Real.Gamma β₂) := by
    have h1 := Real.Gamma_add_one (show β₂ + 1 ≠ 0 by linarith)
    have h2 := Real.Gamma_add_one hβ₂_pos.ne'
    rw [show β₂ + 1 + 1 = β₂ + 2 by ring] at h1
    rw [h1, h2]
  rw [hybridCompatible_def]
  refine ⟨?_, ?_⟩
  · have h1 : (β₁ - (1 + 2) / (2 * 1)) ^ ((1 : ℝ) / 1) = η₁ := by
      dsimp only [β₁]
      norm_num
    have h2 : (β₂ - (1 + 2) / (2 * (1 / 2 : ℝ))) ^ ((1 : ℝ) / (1 / 2 : ℝ)) = (β₂ - 3) ^ 2 := by
      have heq1 : β₂ - (1 + 2) / (2 * (1 / 2 : ℝ)) = β₂ - 3 := by norm_num
      have heq2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [heq1, heq2, Real.rpow_two]
    rw [h1, h2]
    dsimp only [ϑ₂]
    field_simp [hsub_ne]
  · have h1 : β₁ + 1 / (1 : ℝ) = β₁ + 1 := by norm_num
    have h2 : β₂ + 1 / (1 / 2 : ℝ) = β₂ + 2 := by norm_num
    rw [h1, h2, hΓ₁, hΓ₂]
    have hΓβ₁_ne : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁_pos).ne'
    have hΓβ₂_ne : Real.Gamma β₂ ≠ 0 := (Real.Gamma_pos_of_pos hβ₂_pos).ne'
    have hL : ϑ₁ * (β₁ * Real.Gamma β₁) / Real.Gamma β₁ = ϑ₁ * β₁ := by
      rw [← mul_assoc]
      exact mul_div_cancel_right₀ _ hΓβ₁_ne
    have hR : ϑ₂ * ((β₂ + 1) * (β₂ * Real.Gamma β₂)) / Real.Gamma β₂ =
        ϑ₂ * (β₂ + 1) * β₂ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_div_cancel_right₀ _ hΓβ₂_ne
    rw [hL, hR]
    have hden_ne'' : β₂ * 7 - 9 ≠ 0 := by linarith
    dsimp only [ϑ₂, β₁, η₁]
    field_simp [hsub_ne, hden_ne'']
    ring

/-- Closed-form hybrid parameter relation for `r₁ = 1`, `k_ℓ = 1`, and `r₂ = -1 / 2` (`line 427`):
for any `β₂ > 2`, setting `η₁ = 3 (β₂ - 1)(β₂ - 2) / (2 (9 β₂ + 7))` and `ϑ₂ = ϑ₁ η₁ (β₂ + 3)²`
satisfies both hybrid compatibility equations. -/
theorem hybridCompatible_negHalf_params {β₂ ϑ₁ : ℝ} (hβ₂ : 2 < β₂) :
    let η₁ := 3 * (β₂ - 1) * (β₂ - 2) / (2 * (9 * β₂ + 7))
    let β₁ := η₁ + 3 / 2
    let ϑ₂ := ϑ₁ * η₁ * (β₂ + 3) ^ 2
    HybridCompatible 1 1 β₁ ϑ₁ (-1 / 2) β₂ ϑ₂ := by
  intro η₁ β₁ ϑ₂
  have hden_pos : 0 < 9 * β₂ + 7 := by linarith
  have hsub1_pos : 0 < β₂ - 1 := by linarith
  have hsub2_pos : 0 < β₂ - 2 := by linarith
  have hadd3_ne : β₂ + 3 ≠ 0 := by linarith
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; positivity
  have hβ₁_pos : 0 < β₁ := by dsimp only [β₁]; linarith
  have hΓ₁ : Real.Gamma (β₁ + 1) = β₁ * Real.Gamma β₁ := Real.Gamma_add_one hβ₁_pos.ne'
  have hΓ₂ : Real.Gamma β₂ = (β₂ - 1) * ((β₂ - 2) * Real.Gamma (β₂ - 2)) := by
    have h1 := Real.Gamma_add_one hsub1_pos.ne'
    have h2 := Real.Gamma_add_one hsub2_pos.ne'
    rw [sub_add_cancel] at h1
    rw [show β₂ - 2 + 1 = β₂ - 1 by ring] at h2
    rw [h1, h2]
  rw [hybridCompatible_def]
  refine ⟨?_, ?_⟩
  · have h1 : (β₁ - (1 + 2) / (2 * 1)) ^ ((1 : ℝ) / 1) = η₁ := by
      dsimp only [β₁]
      norm_num
    have h2 : (β₂ - (1 + 2) / (2 * (-1 / 2 : ℝ))) ^ ((1 : ℝ) / (-1 / 2 : ℝ)) =
        ((β₂ + 3) ^ 2)⁻¹ := by
      have heq1 : β₂ - (1 + 2) / (2 * (-1 / 2 : ℝ)) = β₂ + 3 := by ring
      have heq2 : (1 : ℝ) / (-1 / 2 : ℝ) = -2 := by norm_num
      rw [heq1, heq2, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast]
    rw [h1, h2]
    dsimp only [ϑ₂]
    field_simp [hadd3_ne]
  · have h1 : β₁ + 1 / (1 : ℝ) = β₁ + 1 := by norm_num
    have h2 : β₂ + 1 / (-1 / 2 : ℝ) = β₂ - 2 := by ring
    rw [h1, h2, hΓ₁, hΓ₂]
    have hΓβ₁_ne : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁_pos).ne'
    have hΓβ₂_ne : Real.Gamma (β₂ - 2) ≠ 0 := (Real.Gamma_pos_of_pos hsub2_pos).ne'
    have hL : ϑ₁ * (β₁ * Real.Gamma β₁) / Real.Gamma β₁ = ϑ₁ * β₁ := by
      rw [← mul_assoc]
      exact mul_div_cancel_right₀ _ hΓβ₁_ne
    have hR : ϑ₂ * Real.Gamma (β₂ - 2) / ((β₂ - 1) * ((β₂ - 2) * Real.Gamma (β₂ - 2))) =
        ϑ₂ / ((β₂ - 1) * (β₂ - 2)) := by
      rw [← mul_assoc]
      exact mul_div_mul_right _ _ hΓβ₂_ne
    rw [hL, hR]
    dsimp only [ϑ₂, β₁, η₁]
    field_simp [hsub1_pos.ne', hsub2_pos.ne', hden_pos.ne']
    ring

end HybridCompatibility

end Papers.arxiv_2404_05956
