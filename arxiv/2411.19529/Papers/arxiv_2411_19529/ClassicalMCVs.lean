module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, and
   Giuseppe Toscani, "How to measure multidimensional variation?", arXiv:2411.19529,
   https://arxiv.org/abs/2411.19529, 2024. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19529.GiniMCV

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Classical Multivariate Coefficients of Variation: Reyment, Van Valen, and Albert–Zhang

This module formalizes Sections 5.1, 5.2, and 5.3 of Gennaro Auricchio, Paolo Giudici, and
Giuseppe Toscani, *How to measure multidimensional variation?* (`arXiv:2411.19529`,
`lines 969–1280`), establishing the axiomatic failures of Reyment's $\gamma_R$, Van Valen's
$\gamma_{VV}$, and Albert–Zhang's $\gamma_{AZ}$, Van Valen's cloning invariance, and the
counterexamples and repaired convergence theorems for the dimension-stability statements in
Sections 5.2 and 5.3 (`Erratum 5` and `Erratum 6`).

## Main declarations

- **Reyment's MCV (Section 5.1)**:
  `Papers.arxiv_2411_19529.mcvR_not_isScaleInvariant`,
  `Papers.arxiv_2411_19529.mcvR_cloneMeasure_eq`,
  `Papers.arxiv_2411_19529.mcvR_not_isCloning`,
  `Papers.arxiv_2411_19529.risingTideCounterexampleMeasure`,
  `Papers.arxiv_2411_19529.risingTideCounterexampleMeasure_def`,
  `Papers.arxiv_2411_19529.meanVec_risingTideCounterexampleMeasure`,
  `Papers.arxiv_2411_19529.covMatrix_risingTideCounterexampleMeasure`,
  `Papers.arxiv_2411_19529.isRegular_risingTideCounterexampleMeasure`,
  `Papers.arxiv_2411_19529.inner_risingTideCounterexample_nonneg`,
  `Papers.arxiv_2411_19529.mcvR_not_isRisingTide`,
  `Papers.arxiv_2411_19529.mcvR_not_isSUF`,
  `Papers.arxiv_2411_19529.mcvR_not_isDimensionStable`.
- **Van Valen's MCV and Erratum 5 (Section 5.2)**:
  `Papers.arxiv_2411_19529.mcvVV_not_isScaleInvariant`,
  `Papers.arxiv_2411_19529.mcvVV_isCloning`,
  `Papers.arxiv_2411_19529.mcvVV_not_isRisingTide`,
  `Papers.arxiv_2411_19529.mcvVV_not_isSUF`,
  `Papers.arxiv_2411_19529.erratum_mcvVV_not_isDimensionStable`,
  `Papers.arxiv_2411_19529.erratum_mcvVV_printed_limit_ne`,
  `Papers.arxiv_2411_19529.mcvVV_tendsto_of_sum_mean_sq_atTop`.
- **Albert–Zhang's MCV and Erratum 6 (Section 5.3)**:
  `Papers.arxiv_2411_19529.mcvAZ_not_isScaleInvariant`,
  `Papers.arxiv_2411_19529.mcvAZ_not_isRisingTide`,
  `Papers.arxiv_2411_19529.mcvAZ_cloneMeasure_eq`,
  `Papers.arxiv_2411_19529.mcvAZ_not_isCloning`,
  `Papers.arxiv_2411_19529.mcvAZ_not_isSUF`,
  `Papers.arxiv_2411_19529.mcvAZ_not_isDimensionStable`,
  `Papers.arxiv_2411_19529.erratum_sqrt_card_mcvAZ_not_isDimensionStable`,
  `Papers.arxiv_2411_19529.erratum_sqrt_card_mcvR_not_isDimensionStable`,
  `Papers.arxiv_2411_19529.sqrt_card_mcvAZ_tendsto_of_mean_sq_tendsto`,
  `Papers.arxiv_2411_19529.sqrt_card_mcvR_tendsto_of_mean_sq_tendsto`.

## Source correspondence

Corresponds to Sections 5.1–5.3 of `arxiv_MCV.tex`
(`lines 969–1280`):
- Section 5 and Section 5.1 (`lines 976–1080`): `mcvR_not_isScaleInvariant`,
  `mcvR_cloneMeasure_eq`, `mcvR_not_isCloning`, Eq. (24)
  (`risingTideCounterexampleMeasure`, `mcvR_not_isRisingTide`), `mcvR_not_isSUF`,
  `mcvR_not_isDimensionStable`.
- Section 5.2 (`lines 1085–1155`): `mcvVV_not_isScaleInvariant`, `mcvVV_isCloning`,
  `mcvVV_not_isRisingTide`, `mcvVV_not_isSUF`, and Theorem 5 (`lines 1128–1155`:
  `erratum_mcvVV_not_isDimensionStable`, `erratum_mcvVV_printed_limit_ne`,
  `mcvVV_tendsto_of_sum_mean_sq_atTop`).
- Section 5.3 (`lines 1159–1279`): `mcvAZ_not_isScaleInvariant`, Eq. (27)
  (`mcvAZ_not_isRisingTide`), `mcvAZ_cloneMeasure_eq`, `mcvAZ_not_isCloning`, `mcvAZ_not_isSUF`,
  `mcvAZ_not_isDimensionStable`, and Remark (`lines 1244–1279`:
  `erratum_sqrt_card_mcvAZ_not_isDimensionStable`,
  `erratum_sqrt_card_mcvR_not_isDimensionStable`,
  `sqrt_card_mcvAZ_tendsto_of_mean_sq_tendsto`, `sqrt_card_mcvR_tendsto_of_mean_sq_tendsto`).

## Formalization Notes

- **Erratum 5** (`Section 5.2`, `lines 1128–1155`):
  1. Theorem 5 prints the limit $\lim_{n \to \infty} \gamma_{VV}(\mu^{(n)}) = \sqrt{L}$ and writes
     $(L \mp \epsilon)(m_n^{(n)})^2 \le (\sigma_{n,n}^{(n)})^2$ in the proof, whereas
     $\sigma_{n,n}^{(n)} / |m_n^{(n)}| \to L$ squares to $(\sigma_{n,n}^{(n)})^2 / (m_n^{(n)})^2 \to
     L^2$, yielding limit $L$ rather than $\sqrt{L}$ (for constant marginals with $L = 2$,
     $\gamma_{VV}(\mu^{(n)}) \to 2 \neq \sqrt{2}$, formalized in `erratum_mcvVV_printed_limit_ne`).
  2. Even with target $L$, $\gamma_{VV}$ is not unconditionally dimension stable: if
     $\sum_{i=1}^\infty m_i^2 < \infty$, the early coordinates dominate the ratio (for $m_0 = 1$,
     $\sigma_0 = 2$ and $m_k = \sigma_k = 2^{-k}$ for $k \ge 1$, $CV_k \to 1$ while
     $\gamma_{VV}(\mu^{(n)}) \to \sqrt{13}/2 \neq 1$, formalized in
     `erratum_mcvVV_not_isDimensionStable`). Adding $\sum_{i=1}^n m_i^2 \to \infty$ repairs the
     theorem (`mcvVV_tendsto_of_sum_mean_sq_atTop`).
- **Erratum 6** (`Section 5.3`, Remark, `lines 1244–1279`): neither $\sqrt{n}\,\gamma_{AZ}$ nor
  $\sqrt{n}\,\gamma_R$ is unconditionally dimension stable because marginal CVs converging to $L$
  need not prevent marginal means and variances from oscillating (e.g., alternating marginals with
  $(m_k, \sigma_k) \in \{(1, 1), (2, 2)\}$ satisfy $CV_k = 1$ for all $k$, yet
  $\sqrt{n}\,\gamma_{AZ}(\mu^{(n)}) \to \sqrt{34/25} \neq 1$ and
  $\sqrt{n}\,\gamma_R(\mu^{(n)}) \to \sqrt{4/5} \neq 1$, formalized in
  `erratum_sqrt_card_mcvAZ_not_isDimensionStable` and
  `erratum_sqrt_card_mcvR_not_isDimensionStable`). Assuming in addition $(m_n^{(n)})^2 \to M_2 > 0$
  repairs both limits (`sqrt_card_mcvAZ_tendsto_of_mean_sq_tendsto` and
  `sqrt_card_mcvR_tendsto_of_mean_sq_tendsto`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_19529

/-! ### 0. Shared Private Helpers -/

section Helpers

private lemma univCV_proj_eq {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) (i : ι) :
    univCV (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      Real.sqrt (TauCeti.covMatrix μ i i) / |meanVec μ i| := by
  have hcoord : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hint : ∫ x : ℝ, x ∂(μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) = meanVec μ i := by
    rw [show (fun x : ℝ ↦ x) = id from rfl,
      integral_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
        aestronglyMeasurable_id,
      meanVec_apply hμ.integrable i]
    rfl
  have hvar : Var[id; μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)] = TauCeti.covMatrix μ i i := by
    rw [variance_map aemeasurable_id (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable,
      TauCeti.covMatrix_apply, covariance_self hcoord.aemeasurable]
    rfl
  rw [univCV_def, hint, hvar]

private lemma univCV_twoPointMeasure (a b : ℝ) :
    univCV (twoPointMeasure a b) = |a - b| / |a + b| := by
  rw [univCV_def, variance_id_twoPointMeasure, integral_id_twoPointMeasure,
    show (a - b) ^ 2 / 4 = ((a - b) / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_div, abs_div]
  simp [div_div_div_cancel_right₀]

private lemma not_isCloning_of_clone_twoPoint02
    (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hclone : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)), [IsProbabilityMeasure μ] →
      IsRegular μ → γ 2 (cloneMeasure μ) = (Real.sqrt 2)⁻¹ * γ 1 μ)
    (hcoh : IsCoherent γ) : ¬ IsCloning γ := by
  intro hcl
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 0 2).map fin1Equiv.symm
  have hvar : Var[id; twoPointMeasure 0 2] = 1 := by
    rw [variance_id_twoPointMeasure]; norm_num
  have hmean : ∫ x : ℝ, x ∂(twoPointMeasure 0 2) = 1 := by
    rw [integral_id_twoPointMeasure]; norm_num
  have hreg : IsRegular μ := isRegular_map_fin1Equiv_symm (memLp_twoPointMeasure id 2 0 2)
    (by rw [hvar]; norm_num) (by rw [hmean]; norm_num)
  have hmap : μ.map fin1Equiv = twoPointMeasure 0 2 := by
    dsimp only [μ]
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  have hmcv : γ 1 μ = 1 := by
    rw [hcoh μ hreg, hmap, univCV_twoPointMeasure]; norm_num
  have heq := hcl 1 μ hreg
  rw [hclone μ hreg, hmcv, mul_one] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [inv_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private lemma norm_sq_sumFinEquiv_pair {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (x, y))‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [sumFinEquiv_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun a : Fin n ⊕ Fin n ↦
      ‖sumProdEquiv (Fin n) (Fin n) (x, y) a‖ ^ 2), Fintype.sum_sum_type]
  simp only [sumProdEquiv_apply_inl, sumProdEquiv_apply_inr]

private lemma norm_sq_clone_meanVec {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    ‖meanVec (cloneMeasure μ)‖ ^ 2 = 2 * ‖meanVec μ‖ ^ 2 := by
  rw [meanVec_cloneMeasure hμ, norm_sq_sumFinEquiv_pair, two_mul]

private lemma inner_submatrix_finSumFinEquiv {n : ℕ}
    (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    inner ℝ (sumFinEquiv n w)
        ((B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).toEuclideanLin (sumFinEquiv n w)) =
      inner ℝ w (B.toEuclideanLin w) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, sumFinEquiv_apply]
  have hin (i : Fin (n + n)) :
      (∑ j : Fin (n + n), B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) *
          w.ofLp (finSumFinEquiv.symm j)) =
        ∑ b : Fin n ⊕ Fin n, B (finSumFinEquiv.symm i) b * w.ofLp b :=
    Equiv.sum_comp finSumFinEquiv.symm (fun b ↦ B (finSumFinEquiv.symm i) b * w.ofLp b)
  simp_rw [hin]
  exact Equiv.sum_comp finSumFinEquiv.symm
    (fun a ↦ (∑ b : Fin n ⊕ Fin n, B a b * w.ofLp b) * w.ofLp a)

private lemma mcvR_fin2_diag {μ : Measure (EuclideanSpace ℝ (Fin 2))} {v₀ v₁ m₀ m₁ : ℝ}
    (hm : meanVec μ = WithLp.toLp 2 ![m₀, m₁])
    (hcov : TauCeti.covMatrix μ = Matrix.diagonal ![v₀, v₁]) :
    mcvR μ = Real.sqrt (Real.sqrt (v₀ * v₁) / (m₀ ^ 2 + m₁ ^ 2)) := by
  rw [mcvR_def, hcov, hm, Matrix.det_diagonal, Fin.prod_univ_two, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma mcvVV_fin2_diag {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {v₀ v₁ m₀ m₁ : ℝ} (hm : meanVec μ = WithLp.toLp 2 ![m₀, m₁])
    (hcov : TauCeti.covMatrix μ = Matrix.diagonal ![v₀, v₁]) :
    mcvVV μ = Real.sqrt ((v₀ + v₁) / (m₀ ^ 2 + m₁ ^ 2)) := by
  rw [mcvVV_def, hcov, hm, Matrix.trace_diagonal, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp

private lemma mcvAZ_fin2_diag {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {v₀ v₁ m₀ m₁ : ℝ} (hm : meanVec μ = WithLp.toLp 2 ![m₀, m₁])
    (hcov : TauCeti.covMatrix μ = Matrix.diagonal ![v₀, v₁]) :
    mcvAZ μ = Real.sqrt ((v₀ * m₀ ^ 2 + v₁ * m₁ ^ 2) / (m₀ ^ 2 + m₁ ^ 2) ^ 2) := by
  rw [mcvAZ_def, hcov, hm, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  congr 2; ring

private lemma indep_twoPoint_fin2_diag21_spec (a₀ b₀ a₁ b₁ m₀ m₁ v₀ v₁ : ℝ)
    (hm₀ : (a₀ + b₀) / 2 = m₀) (hm₁ : (a₁ + b₁) / 2 = m₁)
    (hv₀ : (a₀ - b₀) ^ 2 / 4 = v₀) (hv₁ : (a₁ - b₁) ^ 2 / 4 = v₁)
    (hv₀_pos : 0 < v₀) (hv₁_pos : 0 < v₁) (hm_ne : m₀ ≠ 0 ∨ m₁ ≠ 0) :
    IsProbabilityMeasure (indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]) ∧
      IsRegular (indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]) ∧
      meanVec (indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]) =
        WithLp.toLp 2 ![m₀, m₁] ∧
      TauCeti.covMatrix (indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]) =
        Matrix.diagonal ![v₀, v₁] ∧
      IsUnit (Matrix.diagonal ![2, (1 : ℝ)]).det ∧
      IsProbabilityMeasure ((indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]).map
        (Matrix.diagonal ![2, (1 : ℝ)]).toEuclideanLin) ∧
      IsRegular ((indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]).map
        (Matrix.diagonal ![2, (1 : ℝ)]).toEuclideanLin) ∧
      meanVec ((indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]).map
        (Matrix.diagonal ![2, (1 : ℝ)]).toEuclideanLin) = WithLp.toLp 2 ![2 * m₀, m₁] ∧
      TauCeti.covMatrix ((indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]).map
        (Matrix.diagonal ![2, (1 : ℝ)]).toEuclideanLin) = Matrix.diagonal ![4 * v₀, v₁] := by
  let νs : Fin 2 → Measure ℝ := ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]
  let μ := indepMeasure νs
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let μA := μ.map A.toEuclideanLin
  have hprob_i (i : Fin 2) : IsProbabilityMeasure (νs i) := by
    fin_cases i <;> dsimp [νs] <;> infer_instance
  have hprob : IsProbabilityMeasure μ := @isProbabilityMeasure_indepMeasure _ _ νs hprob_i
  have hmem (i : Fin 2) : MemLp id 2 (νs i) := by
    fin_cases i <;> exact memLp_twoPointMeasure id 2 _ _
  have hvar (i : Fin 2) : 0 < Var[id; νs i] := by
    fin_cases i <;> dsimp [νs] <;> rw [variance_id_twoPointMeasure]
    · rwa [hv₀]
    · rwa [hv₁]
  have hmean_ex : ∃ i : Fin 2, ∫ x, x ∂(νs i) ≠ 0 := by
    rcases hm_ne with h | h
    · refine ⟨0, ?_⟩; dsimp [νs]; rw [integral_id_twoPointMeasure, hm₀]; exact h
    · refine ⟨1, ?_⟩; dsimp [νs]; rw [integral_id_twoPointMeasure, hm₁]; exact h
  have hreg : IsRegular μ := isRegular_indepMeasure hmem hvar hmean_ex
  have hm_eq : meanVec μ = WithLp.toLp 2 ![m₀, m₁] := by
    ext i; rw [meanVec_indepMeasure (fun k ↦ (hmem k).integrable one_le_two) i]
    fin_cases i
    · dsimp [νs]; rw [integral_id_twoPointMeasure, hm₀]
    · dsimp [νs]; rw [integral_id_twoPointMeasure, hm₁]
  have hcov_eq : TauCeti.covMatrix μ = Matrix.diagonal ![v₀, v₁] := by
    rw [covMatrix_indepMeasure hmem]
    ext i j; fin_cases i <;> fin_cases j <;> simp [νs, variance_id_twoPointMeasure, hv₀, hv₁]
  have hAdet : A.det = 2 := by simp [A, Matrix.det_diagonal]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have hprobA : IsProbabilityMeasure μA :=
    (Measure.isProbabilityMeasure_map_iff
      A.toEuclideanLin.continuous_of_finiteDimensional.aemeasurable).mpr hprob
  have hregA : IsRegular μA := hreg.map_linear hA
  have hmA : meanVec μA = WithLp.toLp 2 ![2 * m₀, m₁] := by
    rw [meanVec_map_linear hreg.integrable A, hm_eq]
    ext i; fin_cases i <;>
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcovA : TauCeti.covMatrix μA = Matrix.diagonal ![4 * v₀, v₁] := by
    rw [covMatrix_map_linear hreg.memLp A, hcov_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]; ring
  exact ⟨hprob, hreg, hm_eq, hcov_eq, hA, hprobA, hregA, hmA, hcovA⟩

private lemma eq_of_isSUF_diag21 (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hcoh : IsCoherent γ) (hsuf : IsSUF γ) (a₀ b₀ a₁ b₁ m₀ m₁ v₀ v₁ : ℝ)
    (hm₀ : (a₀ + b₀) / 2 = m₀) (hm₁ : (a₁ + b₁) / 2 = m₁)
    (hv₀ : (a₀ - b₀) ^ 2 / 4 = v₀) (hv₁ : (a₁ - b₁) ^ 2 / 4 = v₁)
    (hv₀_pos : 0 < v₀) (hv₁_pos : 0 < v₁) (hm₀_ne : m₀ ≠ 0) (hm₁_ne : m₁ ≠ 0) :
    γ 2 ((indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]).map
        (Matrix.diagonal ![2, (1 : ℝ)]).toEuclideanLin) =
      γ 2 (indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]) := by
  let μ := indepMeasure ![twoPointMeasure a₀ b₀, twoPointMeasure a₁ b₁]
  let μA := μ.map (Matrix.diagonal ![2, (1 : ℝ)]).toEuclideanLin
  rcases hsuf 2 with ⟨G, _, hG⟩
  rcases indep_twoPoint_fin2_diag21_spec a₀ b₀ a₁ b₁ m₀ m₁ v₀ v₁ hm₀ hm₁ hv₀ hv₁
      hv₀_pos hv₁_pos (Or.inl hm₀_ne) with
    ⟨hprob, hreg, hm, hcov, _, hprobA, hregA, hmA, hcovA⟩
  have hdiag : ∀ i j : Fin 2, i ≠ j → TauCeti.covMatrix μ i j = 0 := fun i j hij ↦ by
    rw [hcov, Matrix.diagonal_apply_ne _ hij]
  have hdiagA : ∀ i j : Fin 2, i ≠ j → TauCeti.covMatrix μA i j = 0 := fun i j hij ↦ by
    rw [hcovA, Matrix.diagonal_apply_ne _ hij]
  have hm_ne : ∀ i : Fin 2, meanVec μ i ≠ 0 := fun i ↦ by
    rw [hm]; fin_cases i
    · simpa using hm₀_ne
    · simpa using hm₁_ne
  have hmA_ne : ∀ i : Fin 2, meanVec μA i ≠ 0 := fun i ↦ by
    rw [hmA]; fin_cases i
    · simpa using mul_ne_zero two_ne_zero hm₀_ne
    · simpa using hm₁_ne
  have heq1 := hG μ hreg hdiag hm_ne
  have heq2 := hG μA hregA hdiagA hmA_ne
  have hcv : (fun i : Fin 2 ↦
        γ 1 ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm)) =
      fun i : Fin 2 ↦
        γ 1 ((μA.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm) := by
    ext i
    rw [hcoh.proj_fin1Equiv hreg (hm_ne i), hcoh.proj_fin1Equiv hregA (hmA_ne i)]
    rw [univCV_proj_eq hreg i, univCV_proj_eq hregA i, hcov, hcovA, hm, hmA]
    fin_cases i
    · have hsqrt4 : Real.sqrt (4 * v₀) = 2 * Real.sqrt v₀ := by
        rw [show 4 * v₀ = 2 ^ 2 * v₀ by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      dsimp only
      simp [hsqrt4, abs_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    · simp
  rw [← hcv, ← heq1] at heq2
  exact heq2

private lemma indepMeasure_consistent_spec (ν : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] (hmem : ∀ k, MemLp id 2 (ν k))
    (hvar : ∀ k, 0 < Var[id; ν k]) (hm : ∀ k, ∫ x, x ∂(ν k) ≠ 0) :
    let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
      fun n ↦ indepMeasure (fun i : Fin (n + 1) ↦ ν i.1)
    (∀ n, IsRegular (μ n)) ∧
      (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n)) ∧
      (∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) ∧
      (∀ n, meanVec (μ n) (Fin.last n) ≠ 0) ∧
      (∀ n i, meanVec (μ n) i = ∫ x, x ∂(ν i.1)) ∧
      (∀ n, TauCeti.covMatrix (μ n) = Matrix.diagonal (fun i : Fin (n + 1) ↦ Var[id; ν i.1])) ∧
      (∀ n, univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))) = univCV (ν n)) := by
  intro μ
  have hreg (n : ℕ) : IsRegular (μ n) :=
    isRegular_indepMeasure (fun i ↦ hmem i.1) (fun i ↦ hvar i.1) ⟨0, hm 0⟩
  have hindep (n : ℕ) : iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n) :=
    iIndepFun_indepMeasure _
  have hcons (n : ℕ) : (μ (n + 1)).map (projCastSucc n) = μ n := by
    dsimp only [μ]
    rw [indepMeasure_def, indepMeasure_def,
      Measure.map_map (projCastSucc n).continuous.measurable
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).measurable]
    have hcomp : (⇑(projCastSucc n) ∘ WithLp.toLp 2 :
        (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) =
        WithLp.toLp 2 ∘ fun (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) ↦ x i.castSucc := by
      ext x i; rfl
    rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable
      (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable]
    congr 1
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) ↦ x i.castSucc) ⁻¹' Set.univ.pi s =
        Set.univ.pi (Fin.snoc s Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      conv_rhs => rw [Fin.forall_fin_succ']
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hpre, Measure.pi_pi]
    conv_lhs => rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hm_eq (n : ℕ) (i : Fin (n + 1)) : meanVec (μ n) i = ∫ x, x ∂(ν i.1) :=
    meanVec_indepMeasure (fun k ↦ (hmem k.1).integrable one_le_two) i
  have hmean_last (n : ℕ) : meanVec (μ n) (Fin.last n) ≠ 0 := by
    rw [hm_eq n (Fin.last n)]; exact hm n
  have hcov (n : ℕ) :
      TauCeti.covMatrix (μ n) = Matrix.diagonal (fun i : Fin (n + 1) ↦ Var[id; ν i.1]) :=
    covMatrix_indepMeasure (fun i ↦ hmem i.1)
  have hcv (n : ℕ) :
      univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))) = univCV (ν n) := by
    dsimp only [μ]; rw [indepMeasure_map_proj]; rfl
  exact ⟨hreg, hindep, hcons, hmean_last, hm_eq, hcov, hcv⟩

private lemma consistent_indep_specs
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)] (hreg : ∀ n, IsRegular (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) :
    let m : ℕ → ℝ := fun k ↦ meanVec (μ k) (Fin.last k)
    let s2 : ℕ → ℝ := fun k ↦ Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k]
    (∀ k, 0 < s2 k) ∧
      (∀ k, (univCV ((μ k).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)))) ^ 2 =
        s2 k / (m k) ^ 2) ∧
      (∀ n, ‖meanVec (μ n)‖ ^ 2 = ∑ k ∈ Finset.range (n + 1), (m k) ^ 2) ∧
      (∀ n, (TauCeti.covMatrix (μ n)).trace = ∑ k ∈ Finset.range (n + 1), s2 k) ∧
      (∀ n, (TauCeti.covMatrix (μ n)).det = ∏ k ∈ Finset.range (n + 1), s2 k) ∧
      (∀ n, inner ℝ (meanVec (μ n)) ((TauCeti.covMatrix (μ n)).toEuclideanLin (meanVec (μ n))) =
        ∑ k ∈ Finset.range (n + 1), (m k) ^ 2 * s2 k) := by
  intro m s2
  have hs2_pos (k : ℕ) : 0 < s2 k := (hreg k).proj_var_pos (Fin.last k)
  have hcov (n : ℕ) :
      TauCeti.covMatrix (μ n) = Matrix.diagonal (fun j : Fin (n + 1) ↦ s2 j.1) :=
    covMatrix_consistent_indep μ (fun k ↦ (hreg k).memLp) hindep hcons n
  have hcv2 (k : ℕ) :
      (univCV ((μ k).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)))) ^ 2 =
        s2 k / (m k) ^ 2 := by
    rw [univCV_proj_eq (hreg k) (Fin.last k), div_pow, Real.sq_sqrt (hreg k).covPosDef.diag_pos.le,
      sq_abs]
    have hdiag : TauCeti.covMatrix (μ k) (Fin.last k) (Fin.last k) = s2 k := by
      rw [hcov k, Matrix.diagonal_apply_eq]; simp only [Fin.val_last]
    rw [hdiag]
  have hm_norm (n : ℕ) : ‖meanVec (μ n)‖ ^ 2 = ∑ k ∈ Finset.range (n + 1), (m k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (j : Fin (n + 1)) : ‖meanVec (μ n) j‖ ^ 2 = (m j.1) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, consistent_meanVec μ hcons (fun k ↦ (hreg k).integrable) n j]
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (m k) ^ 2) (n + 1)
  have htr (n : ℕ) : (TauCeti.covMatrix (μ n)).trace = ∑ k ∈ Finset.range (n + 1), s2 k := by
    rw [hcov n, Matrix.trace_diagonal]
    exact Fin.sum_univ_eq_sum_range s2 (n + 1)
  have hdet (n : ℕ) : (TauCeti.covMatrix (μ n)).det = ∏ k ∈ Finset.range (n + 1), s2 k := by
    rw [hcov n, Matrix.det_diagonal]
    exact Fin.prod_univ_eq_prod_range s2 (n + 1)
  have hquad (n : ℕ) :
      inner ℝ (meanVec (μ n)) ((TauCeti.covMatrix (μ n)).toEuclideanLin (meanVec (μ n))) =
        ∑ k ∈ Finset.range (n + 1), (m k) ^ 2 * s2 k := by
    rw [hcov n]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
    have hterm (j : Fin (n + 1)) :
        s2 j.1 * meanVec (μ n) j * meanVec (μ n) j = (m j.1) ^ 2 * s2 j.1 := by
      rw [consistent_meanVec μ hcons (fun k ↦ (hreg k).integrable) n j]; ring
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (m k) ^ 2 * s2 k) (n + 1)
  exact ⟨hs2_pos, hcv2, hm_norm, htr, hdet, hquad⟩

private lemma const_twoPoint_consistent_spec (a b : ℝ) (hab : a ≠ b) (hm_ne : a + b ≠ 0) :
    (∀ n, IsRegular (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b))) ∧
      (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i)
        (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b))) ∧
      (∀ n, (indepMeasure (fun _ : Fin (n + 2) ↦ twoPointMeasure a b)).map (projCastSucc n) =
        indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b)) ∧
      (∀ n, meanVec (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b)) (Fin.last n) ≠
        0) ∧
      Tendsto (fun n ↦ univCV
        ((indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b)).map
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 (|a - b| / |a + b|)) ∧
      (∀ n, ‖meanVec (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b))‖ ^ 2 =
        ((n : ℝ) + 1) * ((a + b) / 2) ^ 2) ∧
      (∀ n, (TauCeti.covMatrix (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b))).trace =
        ((n : ℝ) + 1) * ((a - b) ^ 2 / 4)) ∧
      (∀ n, (TauCeti.covMatrix (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b))).det =
        ((a - b) ^ 2 / 4) ^ (n + 1)) ∧
      (∀ n, inner ℝ (meanVec (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b)))
        ((TauCeti.covMatrix (indepMeasure (fun _ : Fin (n + 1) ↦
          twoPointMeasure a b))).toEuclideanLin
          (meanVec (indepMeasure (fun _ : Fin (n + 1) ↦ twoPointMeasure a b)))) =
        ((n : ℝ) + 1) * (((a + b) / 2) ^ 2 * ((a - b) ^ 2 / 4))) := by
  let νs : ℕ → Measure ℝ := fun _ ↦ twoPointMeasure a b
  have hmem (k : ℕ) : MemLp id 2 (νs k) := memLp_twoPointMeasure id 2 a b
  have hvar (k : ℕ) : 0 < Var[id; νs k] := by
    dsimp [νs]; rw [variance_id_twoPointMeasure]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (by norm_num)
  have hm (k : ℕ) : ∫ x : ℝ, x ∂(νs k) ≠ 0 := by
    dsimp [νs]; rw [integral_id_twoPointMeasure]; exact div_ne_zero hm_ne (by norm_num)
  rcases indepMeasure_consistent_spec νs hmem hvar hm with
    ⟨hreg, hindep, hcons, hmean, hm_eq, hcov, hcv⟩
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun n ↦ indepMeasure (fun i : Fin (n + 1) ↦ νs i.1)
  rcases consistent_indep_specs μ hreg hindep hcons with
    ⟨_, _, hm_norm, htr, hdet, hquad⟩
  have hmk (k : ℕ) : meanVec (μ k) (Fin.last k) = (a + b) / 2 := by
    rw [hm_eq k (Fin.last k)]; dsimp [νs]; exact integral_id_twoPointMeasure a b
  have hs2k (k : ℕ) : Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k] =
      (a - b) ^ 2 / 4 := by
    have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k)) 2 (μ k) := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        (hreg k).memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k))
    rw [← covariance_self hcoord.aemeasurable, ← TauCeti.covMatrix_apply, hcov k,
      Matrix.diagonal_apply_eq]
    dsimp [νs]; exact variance_id_twoPointMeasure a b
  have hcv1 : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 (|a - b| / |a + b|)) := by
    have hconst (n : ℕ) : univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))) =
        |a - b| / |a + b| := by
      rw [hcv n]; dsimp [νs]; exact univCV_twoPointMeasure a b
    simp_rw [hconst]; exact tendsto_const_nhds
  refine ⟨hreg, hindep, hcons, hmean, hcv1, ?_, ?_, ?_, ?_⟩
  · intro n; change ‖meanVec (μ n)‖ ^ 2 = _; rw [hm_norm n]; simp_rw [hmk]; simp
  · intro n; change (TauCeti.covMatrix (μ n)).trace = _; rw [htr n]; simp_rw [hs2k]; simp
  · intro n; change (TauCeti.covMatrix (μ n)).det = _; rw [hdet n]; simp_rw [hs2k]; simp [← div_pow]
  · intro n
    change inner ℝ (meanVec (μ n)) ((TauCeti.covMatrix (μ n)).toEuclideanLin (meanVec (μ n))) = _
    rw [hquad n]; simp_rw [hmk, hs2k]; simp

private lemma tendsto_cesaro_alt (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (if Even k then a else b)) atTop (𝓝 ((a + b) / 2)) := by
  let f : ℕ → ℝ := fun k ↦ if Even k then a else b
  have hpair (q : ℕ) : ∑ k ∈ Finset.range (2 * q), f k = (q : ℝ) * (a + b) := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        have hev : Even (2 * q) := ⟨q, by ring⟩
        have hodd : ¬ Even (2 * q + 1) := fun ⟨r, hr⟩ ↦ by omega
        simp [f, hev, hodd]; ring
  have hbound (n : ℕ) :
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f k - (a + b) / 2| ≤
        |a - b| / (2 * ((n : ℝ) + 1)) := by
    set q := (n + 1) / 2
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with hm0 | hm1
    · have hm_eq : n + 1 = 2 * q := by omega
      have hsum : ∑ k ∈ Finset.range (n + 1), f k = (q : ℝ) * (a + b) := by
        rw [hm_eq]; exact hpair q
      have hcast : ((n + 1 : ℕ) : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hm_eq
      have hq_pos : (q : ℝ) ≠ 0 := by
        intro hq0
        have : ((n + 1 : ℕ) : ℝ) = 0 := by rw [hcast, hq0, mul_zero]
        push_cast at this; linarith
      rw [hsum, hcast, show (2 * (q : ℝ))⁻¹ * ((q : ℝ) * (a + b)) - (a + b) / 2 = 0 by
        field_simp [hq_pos]; ring, abs_zero]
      positivity
    · have hm_eq : n + 1 = 2 * q + 1 := by omega
      have hev : Even (2 * q) := ⟨q, by ring⟩
      have hsum : ∑ k ∈ Finset.range (n + 1), f k = (q : ℝ) * (a + b) + a := by
        rw [hm_eq, Finset.sum_range_succ, hpair q]; simp [f, hev]
      have hcast : ((n + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm_eq
      have hcast' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hdiff : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f k - (a + b) / 2 =
          (a - b) / (2 * ((n : ℝ) + 1)) := by
        rw [hsum, ← hcast', hcast]
        have hq_ne : 2 * (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hq_ne]; ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
  have hzero : Tendsto (fun n : ℕ ↦ |a - b| / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp hzero ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
  exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hbound n) hNn

private lemma not_sqrt_div_eq_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    Real.sqrt (p / q) ≠ 1 := by
  intro h
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
  rw [Real.sq_sqrt (div_nonneg hp hq.le), one_pow, div_eq_one_iff_eq hq.ne'] at hsq
  exact hne hsq

private lemma tendsto_sqrt_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinv

end Helpers

/-! ### 1. Reyment's Coefficient of Variation (Section 5.1) -/

section Reyment

/-- Reyment's coefficient of variation `mcvR` is not scale invariant (`arXiv:2411.19529`,
Section 5.1). Witness: independent product of `twoPointMeasure 1 3` under `diag(2, 1)`. -/
theorem mcvR_not_isScaleInvariant : ¬ IsScaleInvariant (fun _ μ ↦ mcvR μ) := by
  intro hscale
  rcases indep_twoPoint_fin2_diag21_spec 1 3 1 3 2 2 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) with
    ⟨_, hreg, hm, hcov, hA, _, _, hmA, hcovA⟩
  let μ := indepMeasure ![twoPointMeasure 1 3, twoPointMeasure 1 3]
  have heq := hscale 2 μ hreg (Matrix.diagonal ![2, 1]) hA; dsimp only at heq
  rw [mcvR_fin2_diag hmA hcovA, mcvR_fin2_diag hm hcov] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show (4 * 1 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
  norm_num at hsq

/-- Cloning behavior of Reyment's coefficient of variation:
`mcvR (cloneMeasure μ) = (√2)⁻¹ * mcvR μ` for every regular probability measure `μ`. -/
theorem mcvR_cloneMeasure_eq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    mcvR (cloneMeasure μ) = (Real.sqrt 2)⁻¹ * mcvR μ := by
  have hn : 0 < n := by simpa only [Fintype.card_fin] using Fintype.card_pos_iff.mpr hμ.nonempty
  have hdet_pos : 0 < (TauCeti.covMatrix μ).det := hμ.covPosDef.det_pos
  have hdet_clone : (TauCeti.covMatrix (cloneMeasure μ)).det = (TauCeti.covMatrix μ).det ^ 2 := by
    rw [covMatrix_cloneMeasure hμ.memLp, Matrix.det_submatrix_equiv_self,
      Matrix.det_fromBlocks_zero₂₁, sq]
  have hrpow : (TauCeti.covMatrix (cloneMeasure μ)).det ^ ((Fintype.card (Fin (n + n)) : ℝ)⁻¹) =
      (TauCeti.covMatrix μ).det ^ ((Fintype.card (Fin n) : ℝ)⁻¹) := by
    rw [hdet_clone, ← Real.rpow_two, ← Real.rpow_mul hdet_pos.le, Fintype.card_fin,
      Fintype.card_fin]
    congr 1; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp [hn_ne]; ring
  rw [mcvR_def, mcvR_def, hrpow, norm_sq_clone_meanVec hμ.integrable,
    show (TauCeti.covMatrix μ).det ^ ((Fintype.card (Fin n) : ℝ)⁻¹) / (2 * ‖meanVec μ‖ ^ 2) =
      (2 : ℝ)⁻¹ * ((TauCeti.covMatrix μ).det ^ ((Fintype.card (Fin n) : ℝ)⁻¹) /
        ‖meanVec μ‖ ^ 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_inv]

/-- Reyment's coefficient of variation `mcvR` fails the cloning property (`arXiv:2411.19529`,
Section 5.1). -/
theorem mcvR_not_isCloning : ¬ IsCloning (fun _ μ ↦ mcvR μ) :=
  not_isCloning_of_clone_twoPoint02 (fun _ μ ↦ mcvR μ)
    (fun _ _ hμ ↦ mcvR_cloneMeasure_eq hμ) mcvR_coherent

/-- Regular probability measure on `EuclideanSpace ℝ (Fin 2)` with mean `(3, 3)` and covariance
`[[1, 1], [1, 2]]` (eq. (24) in `arXiv:2411.19529`, Section 5.1). -/
@[expose, nolint defsWithUnderscore]
def risingTideCounterexampleMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((indepMeasure ![twoPointMeasure (-1) 1, twoPointMeasure (-1) 1]).map
    (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (0 : ℝ) else 1).toEuclideanLin).map
      (fun x ↦ x + WithLp.toLp 2 ![3, 3])

/-- Unfolding lemma for `risingTideCounterexampleMeasure`. -/
theorem risingTideCounterexampleMeasure_def :
    risingTideCounterexampleMeasure =
      ((indepMeasure ![twoPointMeasure (-1) 1, twoPointMeasure (-1) 1]).map
        (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (0 : ℝ) else 1).toEuclideanLin).map
          (fun x ↦ x + WithLp.toLp 2 ![3, 3]) := rfl

private lemma risingTide_mid_spec :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (0 : ℝ) else 1
    let ZB := (indepMeasure ![twoPointMeasure (-1) 1, twoPointMeasure (-1) 1]).map B.toEuclideanLin
    IsProbabilityMeasure ZB ∧ MemLp id 2 ZB ∧ meanVec ZB = 0 ∧
      TauCeti.covMatrix ZB = (Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (2 : ℝ) else 1) ∧
      (TauCeti.covMatrix ZB).PosDef := by
  intro B ZB
  let νs : Fin 2 → Measure ℝ := ![twoPointMeasure (-1) 1, twoPointMeasure (-1) 1]
  let Z := indepMeasure νs
  have hprob_i (i : Fin 2) : IsProbabilityMeasure (νs i) := by
    fin_cases i <;> dsimp [νs] <;> infer_instance
  have hZprob : IsProbabilityMeasure Z := @isProbabilityMeasure_indepMeasure _ _ νs hprob_i
  have hmem (i : Fin 2) : MemLp id 2 (νs i) := by
    fin_cases i <;> exact memLp_twoPointMeasure id 2 _ _
  have hZmem : MemLp id 2 Z := memLp_indepMeasure hmem
  have hZm : meanVec Z = 0 := by
    ext i; rw [meanVec_indepMeasure (fun k ↦ (hmem k).integrable one_le_two) i]
    fin_cases i <;> simp [νs, integral_id_twoPointMeasure]
  have hZcov : TauCeti.covMatrix Z = 1 := by
    rw [covMatrix_indepMeasure hmem]
    ext i j; fin_cases i <;> fin_cases j <;> simp [νs, variance_id_twoPointMeasure] <;> norm_num
  have hBdet : B.det = 1 := by simp [B, Matrix.det_fin_two]
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hBdet]; norm_num)
  have hBBt : B * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Bᵀ =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (2 : ℝ) else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hZBprob : IsProbabilityMeasure ZB :=
    (Measure.isProbabilityMeasure_map_iff
      B.toEuclideanLin.continuous_of_finiteDimensional.aemeasurable).mpr hZprob
  have hZBmem : MemLp id 2 ZB := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      B.toEuclideanLin.toContinuousLinearMap
    change MemLp id 2 (Z.map L)
    rw [memLp_map_measure_iff aestronglyMeasurable_id L.continuous.aemeasurable]
    exact hZmem.continuousLinearMap_comp L
  have hZBm : meanVec ZB = 0 := by
    rw [meanVec_map_linear (hZmem.integrable one_le_two) B, hZm, map_zero]
  have hZBcov :
      TauCeti.covMatrix ZB = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (2 : ℝ) else 1 := by
    rw [covMatrix_map_linear hZmem B, hZcov, hBBt]
  have hZBpos : (TauCeti.covMatrix ZB).PosDef := by
    rw [hZBcov, ← hBBt]; exact posDef_congruence Matrix.PosDef.one hBunit
  exact ⟨hZBprob, hZBmem, hZBm, hZBcov, hZBpos⟩

instance isProbabilityMeasure_risingTideCounterexampleMeasure :
    IsProbabilityMeasure risingTideCounterexampleMeasure := by
  rcases risingTide_mid_spec with ⟨hZBprob, _, _, _, _⟩
  rw [risingTideCounterexampleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hZBprob

/-- Mean vector of `risingTideCounterexampleMeasure` is `(3, 3)`. -/
theorem meanVec_risingTideCounterexampleMeasure :
    meanVec risingTideCounterexampleMeasure = WithLp.toLp 2 ![3, 3] := by
  rcases risingTide_mid_spec with ⟨_, hZBmem, hZBm, _, _⟩
  rw [risingTideCounterexampleMeasure_def, meanVec_map_add_const (hZBmem.integrable one_le_two),
    hZBm, zero_add]

/-- Covariance matrix of `risingTideCounterexampleMeasure` is `[[1, 1], [1, 2]]`. -/
theorem covMatrix_risingTideCounterexampleMeasure :
    TauCeti.covMatrix risingTideCounterexampleMeasure =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (2 : ℝ) else 1 := by
  rcases risingTide_mid_spec with ⟨_, hZBmem, _, hZBcov, _⟩
  rw [risingTideCounterexampleMeasure_def, covMatrix_map_add_const hZBmem, hZBcov]

/-- `risingTideCounterexampleMeasure` is regular. -/
theorem isRegular_risingTideCounterexampleMeasure :
    IsRegular risingTideCounterexampleMeasure := by
  rcases risingTide_mid_spec with ⟨_, hZBmem, _, hZBcov, hZBpos⟩
  have hmem : MemLp id 2 risingTideCounterexampleMeasure := by
    rw [risingTideCounterexampleMeasure_def,
      memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact hZBmem.add (memLp_const _)
  have hcov : (TauCeti.covMatrix risingTideCounterexampleMeasure).PosDef := by
    rwa [covMatrix_risingTideCounterexampleMeasure, ← hZBcov]
  have hm : meanVec risingTideCounterexampleMeasure ≠ 0 := by
    rw [meanVec_risingTideCounterexampleMeasure]
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h00
  exact ⟨hmem, hcov, hm⟩

/-- The shift `c = (1, -2)` satisfies the rising-tide condition `0 ≤ ⟪c, Σ⁻¹ m⟫` for
`risingTideCounterexampleMeasure`. -/
theorem inner_risingTideCounterexample_nonneg :
    0 ≤ inner ℝ (WithLp.toLp 2 ![1, -2])
      ((TauCeti.covMatrix risingTideCounterexampleMeasure)⁻¹.toEuclideanLin
        (meanVec risingTideCounterexampleMeasure)) := by
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else -1
  have hSinv : (TauCeti.covMatrix risingTideCounterexampleMeasure)⁻¹ = Sinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [covMatrix_risingTideCounterexampleMeasure]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hSinv, meanVec_risingTideCounterexampleMeasure]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Sinv, Matrix.of_apply]
  norm_num

/-- Reyment's coefficient of variation `mcvR` fails the rising-tide property (`arXiv:2411.19529`,
Section 5.1). -/
theorem mcvR_not_isRisingTide : ¬ IsRisingTide (fun _ μ ↦ mcvR μ) := by
  intro hrt
  let μ := risingTideCounterexampleMeasure
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hreg := isRegular_risingTideCounterexampleMeasure
  have hle := hrt 2 μ hreg c inner_risingTideCounterexample_nonneg
  dsimp only at hle
  have hdet : (TauCeti.covMatrix μ).det = 1 := by
    rw [covMatrix_risingTideCounterexampleMeasure, Matrix.det_fin_two]; simp; norm_num
  have hLHS : mcvR (μ.map (fun x ↦ x + c)) = Real.sqrt (1 / 17) := by
    rw [mcvR_def, covMatrix_map_add_const hreg.memLp c, hdet,
      meanVec_map_add_const hreg.integrable c, meanVec_risingTideCounterexampleMeasure,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fintype.card_fin]
    simp [c]; norm_num
  have hRHS : mcvR μ = Real.sqrt (1 / 18) := by
    rw [mcvR_def, hdet, meanVec_risingTideCounterexampleMeasure, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fintype.card_fin]
    simp; norm_num
  rw [hLHS, hRHS] at hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Reyment's coefficient of variation `mcvR` fails the SUF property (`arXiv:2411.19529`,
Section 5.1). Witness: `indepMeasure ![twoPointMeasure 0 2, twoPointMeasure 0 2]` vs
`diag(2, 1)`. -/
theorem mcvR_not_isSUF : ¬ IsSUF (fun _ μ ↦ mcvR μ) := by
  intro hsuf
  rcases indep_twoPoint_fin2_diag21_spec 0 2 0 2 1 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) with
    ⟨_, _, hm, hcov, _, _, _, hmA, hcovA⟩
  have heq := eq_of_isSUF_diag21 (fun _ μ ↦ mcvR μ) mcvR_coherent hsuf 0 2 0 2 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [mcvR_fin2_diag hmA hcovA, mcvR_fin2_diag hm hcov] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show (4 * 1 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
  norm_num at hsq

/-- Reyment's coefficient of variation `mcvR` fails dimension stability (`arXiv:2411.19529`,
Section 5.1). Witness: constant marginal `twoPointMeasure 0 2`. -/
theorem mcvR_not_isDimensionStable : ¬ IsDimensionStable (fun _ μ ↦ mcvR μ) := by
  intro hds
  rcases const_twoPoint_consistent_spec 0 2 (by norm_num) (by norm_num) with
    ⟨hreg, hindep, hcons, hmean, hcv1, hnorm, _, hdet, _⟩
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun _ ↦ indepMeasure (fun _ ↦ twoPointMeasure 0 2)
  have hcv1' : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 1) := by
    simpa [show |(0 : ℝ) - 2| / |0 + 2| = 1 by norm_num] using hcv1
  have hlim := hds μ hreg hindep hcons hmean 1 hcv1'
  dsimp only at hlim
  have hmcv_eq (n : ℕ) : mcvR (μ n) = Real.sqrt (1 / ((n : ℝ) + 1)) := by
    rw [mcvR_def, hdet n, hnorm n]; norm_num
  have hzero : Tendsto (fun n : ℕ ↦ mcvR (μ n)) atTop (𝓝 0) := by
    simp_rw [hmcv_eq]; exact tendsto_sqrt_div_nat_add_one
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hlim
  norm_num at h01

end Reyment

/-! ### 2. Van Valen's Coefficient of Variation and Erratum 5 (Section 5.2) -/

section VanValen

/-- Van Valen's coefficient of variation `mcvVV` is not scale invariant (`arXiv:2411.19529`,
Section 5.2). Witness: `indepMeasure ![twoPointMeasure 1 3, twoPointMeasure 0 2]` under
`diag(2, 1)`. -/
theorem mcvVV_not_isScaleInvariant : ¬ IsScaleInvariant (fun _ μ ↦ mcvVV μ) := by
  intro hscale
  rcases indep_twoPoint_fin2_diag21_spec 1 3 0 2 2 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) with
    ⟨_, hreg, hm, hcov, hA, _, _, hmA, hcovA⟩
  let μ := indepMeasure ![twoPointMeasure 1 3, twoPointMeasure 0 2]
  have heq := hscale 2 μ hreg (Matrix.diagonal ![2, 1]) hA
  dsimp only at heq
  rw [mcvVV_fin2_diag hmA hcovA, mcvVV_fin2_diag hm hcov] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- Van Valen's coefficient of variation `mcvVV` satisfies the cloning property (`arXiv:2411.19529`,
Section 5.2). -/
theorem mcvVV_isCloning : IsCloning (fun _ μ ↦ mcvVV μ) := by
  intro n μ _ hμ
  dsimp only
  have htr : (TauCeti.covMatrix (cloneMeasure μ)).trace = 2 * (TauCeti.covMatrix μ).trace := by
    rw [covMatrix_cloneMeasure hμ.memLp, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp finSumFinEquiv.symm
        (fun a : Fin n ⊕ Fin n ↦
          Matrix.fromBlocks (TauCeti.covMatrix μ) 0 0 (TauCeti.covMatrix μ) a a),
      Fintype.sum_sum_type]
    simp [Matrix.trace, two_mul]
  rw [mcvVV_def, mcvVV_def, htr, norm_sq_clone_meanVec hμ.integrable,
    mul_div_mul_left _ _ two_ne_zero]

/-- Van Valen's coefficient of variation `mcvVV` fails the rising-tide property (`arXiv:2411.19529`,
Section 5.2). -/
theorem mcvVV_not_isRisingTide : ¬ IsRisingTide (fun _ μ ↦ mcvVV μ) := by
  intro hrt
  let μ := risingTideCounterexampleMeasure
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hreg := isRegular_risingTideCounterexampleMeasure
  have hle := hrt 2 μ hreg c inner_risingTideCounterexample_nonneg
  dsimp only at hle
  have htr : (TauCeti.covMatrix μ).trace = 3 := by
    rw [covMatrix_risingTideCounterexampleMeasure, Matrix.trace_fin_two]; simp; norm_num
  have hLHS : mcvVV (μ.map (fun x ↦ x + c)) = Real.sqrt (3 / 17) := by
    rw [mcvVV_def, covMatrix_map_add_const hreg.memLp c, htr,
      meanVec_map_add_const hreg.integrable c, meanVec_risingTideCounterexampleMeasure,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [c]; norm_num
  have hRHS : mcvVV μ = Real.sqrt (3 / 18) := by
    rw [mcvVV_def, htr, meanVec_risingTideCounterexampleMeasure, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp; norm_num
  rw [hLHS, hRHS] at hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Van Valen's coefficient of variation `mcvVV` fails the SUF property (`arXiv:2411.19529`,
Section 5.2). Witness: `indepMeasure ![twoPointMeasure 1 3, twoPointMeasure 0 2]` vs
`diag(2, 1)`. -/
theorem mcvVV_not_isSUF : ¬ IsSUF (fun _ μ ↦ mcvVV μ) := by
  intro hsuf
  rcases indep_twoPoint_fin2_diag21_spec 1 3 0 2 2 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) with
    ⟨_, _, hm, hcov, _, _, _, hmA, hcovA⟩
  have heq := eq_of_isSUF_diag21 (fun _ μ ↦ mcvVV μ) mcvVV_coherent hsuf 1 3 0 2 2 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [mcvVV_fin2_diag hmA hcovA, mcvVV_fin2_diag hm hcov] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- **Erratum 5** (`arXiv:2411.19529`, Section 5.2, lines 1128–1155): without divergence of
`∑ m_i²`, Van Valen's coefficient of variation `mcvVV` is not dimension stable. Witness:
`ν 0 = twoPointMeasure (-1) 3` (`m₀ = 1, σ₀ = 2`) and `ν k = twoPointMeasure 0 (2 ^ (-(k - 1)))`
for `k ≥ 1` (`m_k = σ_k = 2 ^ (-k)`), where `CV_k → 1` while `mcvVV (μ n) → √13 / 2 ≠ 1`. -/
theorem erratum_mcvVV_not_isDimensionStable : ¬ IsDimensionStable (fun _ μ ↦ mcvVV μ) := by
  intro hds
  let ν : ℕ → Measure ℝ
    | 0 => twoPointMeasure (-1) 3
    | k + 1 => twoPointMeasure 0 ((1 / 2 : ℝ) ^ k)
  have hprob (k : ℕ) : IsProbabilityMeasure (ν k) := by cases k <;> dsimp [ν] <;> infer_instance
  have hmem (k : ℕ) : MemLp id 2 (ν k) := by cases k <;> exact memLp_twoPointMeasure id 2 _ _
  have hvar_val (k : ℕ) : Var[id; ν (k + 1)] = (1 / 4 : ℝ) ^ (k + 1) := by
    dsimp [ν]; rw [variance_id_twoPointMeasure, zero_sub, neg_sq, ← pow_mul, mul_comm k 2,
      pow_mul, div_eq_mul_inv, one_div]; norm_num [← pow_succ]
  have hm_val (k : ℕ) : (∫ x : ℝ, x ∂(ν (k + 1))) ^ 2 = (1 / 4 : ℝ) ^ (k + 1) := by
    dsimp [ν]; rw [integral_id_twoPointMeasure, zero_add, div_pow, ← pow_mul, mul_comm k 2,
      pow_mul, div_eq_mul_inv, one_div]; norm_num [← pow_succ]
  have hvar (k : ℕ) : 0 < Var[id; ν k] := by
    cases k with
    | zero => dsimp [ν]; rw [variance_id_twoPointMeasure]; norm_num
    | succ k => rw [hvar_val k]; positivity
  have hm (k : ℕ) : ∫ x : ℝ, x ∂(ν k) ≠ 0 := by
    cases k with
    | zero => dsimp [ν]; rw [integral_id_twoPointMeasure]; norm_num
    | succ k => dsimp [ν]; rw [integral_id_twoPointMeasure]; positivity
  rcases indepMeasure_consistent_spec ν hmem hvar hm with
    ⟨hreg, hindep, hcons, hmean, hm_eq, hcov, hcv⟩
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun n ↦ indepMeasure (fun i : Fin (n + 1) ↦ ν i.1)
  have hcv_one (k : ℕ) : univCV (ν (k + 1)) = 1 := by
    dsimp [ν]; rw [univCV_twoPointMeasure]; simp
  have hL : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change (1 : ℝ) = univCV (((indepMeasure fun i : Fin (k + 2) ↦ ν i.1)).map
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (k + 1))))
    rw [hcv (k + 1), hcv_one k]
  have hlim := hds μ hreg hindep hcons hmean 1 hL; dsimp only at hlim
  have hmcv_eq (n : ℕ) : mcvVV (μ n) = Real.sqrt ((4 + ∑ k ∈ Finset.range n,
      (1 / 4 : ℝ) ^ (k + 1)) / (1 + ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1))) := by
    have htr : (TauCeti.covMatrix (μ n)).trace =
        4 + ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) := by
      rw [hcov n, Matrix.trace_diagonal, Fin.sum_univ_eq_sum_range (fun k ↦ Var[id; ν k]) (n + 1),
        Finset.sum_range_succ']
      have hv0 : Var[id; ν 0] = 4 := by dsimp [ν]; rw [variance_id_twoPointMeasure]; norm_num
      simp_rw [hvar_val, hv0]; ring
    have hnorm : ‖meanVec (μ n)‖ ^ 2 = 1 + ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (i : Fin (n + 1)) : ‖meanVec (μ n) i‖ ^ 2 = (∫ x : ℝ, x ∂(ν i.1)) ^ 2 := by
        rw [hm_eq n i, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ (∫ x : ℝ, x ∂(ν k)) ^ 2) (n + 1),
        Finset.sum_range_succ']
      have hm0 : (∫ x : ℝ, x ∂(ν 0)) ^ 2 = 1 := by
        dsimp [ν]; rw [integral_id_twoPointMeasure]; norm_num
      simp_rw [hm_val, hm0]; ring
    rw [mcvVV_def, htr, hnorm]
  have hgeom : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1))
      atTop (𝓝 (1 / 3)) := by
    have hsum' := ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num) :
      HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) (1 - 1 / 4)⁻¹).tendsto_sum_nat).const_mul (1 / 4 : ℝ)
    have hmul : (fun n : ℕ ↦ (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k) =
        fun n ↦ ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) := by
      ext n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, show (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 by norm_num] at hsum'; exact hsum'
  have hratio : Tendsto (fun n : ℕ ↦ mcvVV (μ n)) atTop (𝓝 (Real.sqrt (13 / 4))) := by
    simp_rw [hmcv_eq]
    have hdiv := (tendsto_const_nhds (x := (4 : ℝ)) |>.add hgeom).div
      (tendsto_const_nhds (x := (1 : ℝ)) |>.add hgeom) (by norm_num)
    rw [show ((4 : ℝ) + 1 / 3) / (1 + 1 / 3) = 13 / 4 by norm_num] at hdiv
    simpa only [Function.comp_def, Pi.div_apply] using
      (Real.continuous_sqrt.tendsto (13 / 4)).comp hdiv
  exact not_sqrt_div_eq_one (by norm_num) (by norm_num) (by norm_num)
    (tendsto_nhds_unique hratio hlim)

/-- **Erratum 5** (`arXiv:2411.19529`, Section 5.2, lines 1128–1155): for constant i.i.d.
marginals `twoPointMeasure (-1) 3` (`L = 2`), `mcvVV (μ n)` converges to `2`, whereas the printed
formula `√L` evaluates to `√2 ≠ 2`. -/
theorem erratum_mcvVV_printed_limit_ne :
    let ν : Measure ℝ := twoPointMeasure (-1) 3
    let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
      fun _ ↦ indepMeasure (fun _ ↦ ν)
    (∀ n, IsRegular (μ n)) ∧
      (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n)) ∧
      (∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) ∧
      (∀ n, meanVec (μ n) (Fin.last n) ≠ 0) ∧
      Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 2) ∧
      Tendsto (fun n ↦ mcvVV (μ n)) atTop (𝓝 2) ∧
      (2 : ℝ) ≠ Real.sqrt 2 := by
  intro ν μ
  rcases const_twoPoint_consistent_spec (-1) 3 (by norm_num) (by norm_num) with
    ⟨hreg, hindep, hcons, hmean, hcv, hnorm, htr, _, _⟩
  have hcv2 :
      Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 2) := by
    simpa [show |(-1 : ℝ) - 3| / |-1 + 3| = 2 by norm_num] using hcv
  have hmcv_const : (fun n ↦ mcvVV (μ n)) = fun _ ↦ 2 := by
    ext n
    rw [mcvVV_def, htr n, hnorm n]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show (((n : ℝ) + 1) * ((-1 - 3) ^ 2 / 4)) / (((n : ℝ) + 1) * ((-1 + 3) / 2) ^ 2) = 4 by
        field_simp [hn]; norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hreg, hindep, hcons, hmean, hcv2, ?_, ?_⟩
  · rw [hmcv_const]; exact tendsto_const_nhds
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

private lemma tendsto_sum_div_sum_of_tendsto_div {a w : ℕ → ℝ} (hw : ∀ k, 0 < w k)
    (hw_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), w k) atTop atTop)
    {A : ℝ} (hlim : Tendsto (fun k ↦ a k / w k) atTop (𝓝 A)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), a k) /
      (∑ k ∈ Finset.range (n + 1), w k)) atTop (𝓝 A) := by
  let W : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), w k
  let d : ℕ → ℝ := fun k ↦ a k - A * w k
  have hW_pos (n : ℕ) : 0 < W n :=
    Finset.sum_pos (fun k _ ↦ hw k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε) with ⟨N, hN⟩
  let C : ℝ := ∑ k ∈ Finset.range N, |d k|
  rcases tendsto_atTop_atTop.mp hw_top (2 * (C + 1) / ε) with ⟨N₁, hN₁⟩
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hWn : 2 * (C + 1) / ε ≤ W n := hN₁ n (le_trans (le_max_right _ _) hn)
  have hCW : C / W n < ε / 2 := by
    rw [div_lt_div_iff₀ (hW_pos n) (by norm_num : (0 : ℝ) < 2)]
    have h2 := (div_le_iff₀ hε).mp hWn; linarith
  have hsub : Finset.range N ⊆ Finset.range (n + 1) := Finset.range_mono (Nat.le_succ_of_le hnN)
  have hsdiff : Finset.range (n + 1) \ Finset.range N = Finset.Ico N (n + 1) := by
    ext k; simp [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
  have hsum_d : ∑ k ∈ Finset.range (n + 1), d k = (∑ k ∈ Finset.range (n + 1), a k) - A * W n := by
    simp only [d, W, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsplit_d : ∑ k ∈ Finset.range (n + 1), |d k| = C + ∑ k ∈ Finset.Ico N (n + 1), |d k| := by
    rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
  have hd_tail : ∑ k ∈ Finset.Ico N (n + 1), |d k| ≤ (ε / 2) * W n := by
    calc ∑ k ∈ Finset.Ico N (n + 1), |d k|
      _ ≤ ∑ k ∈ Finset.Ico N (n + 1), (ε / 2) * w k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkd := hN k (Finset.mem_Ico.mp hk).1
          rw [Real.dist_eq] at hkd
          have hdk : d k = (a k / w k - A) * w k := by dsimp [d]; field_simp [(hw k).ne']
          rw [hdk, abs_mul, abs_of_pos (hw k)]
          exact mul_le_mul_of_nonneg_right hkd.le (hw k).le
      _ = (ε / 2) * ∑ k ∈ Finset.Ico N (n + 1), w k := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 2) * W n := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun k _ _ ↦ (hw k).le)
          (half_pos hε).le
  have hdist : dist ((∑ k ∈ Finset.range (n + 1), a k) / W n) A =
      |∑ k ∈ Finset.range (n + 1), d k| / W n := by
    rw [Real.dist_eq, hsum_d, show ((∑ k ∈ Finset.range (n + 1), a k) / W n - A) =
      ((∑ k ∈ Finset.range (n + 1), a k) - A * W n) / W n by field_simp [(hW_pos n).ne'],
      abs_div, abs_of_pos (hW_pos n)]
  rw [hdist]
  calc |∑ k ∈ Finset.range (n + 1), d k| / W n
    _ ≤ (∑ k ∈ Finset.range (n + 1), |d k|) / W n :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hW_pos n).le
    _ = (C + ∑ k ∈ Finset.Ico N (n + 1), |d k|) / W n := by rw [hsplit_d]
    _ ≤ (C + (ε / 2) * W n) / W n :=
        div_le_div_of_nonneg_right (by linarith [hd_tail]) (hW_pos n).le
    _ = C / W n + ε / 2 := by field_simp [(hW_pos n).ne']
    _ < ε / 2 + ε / 2 := by linarith [hCW]
    _ = ε := add_halves ε

/-- **Repaired Theorem 5** (`arXiv:2411.19529`, Section 5.2, lines 1128–1155): under the
dimension-stability hypotheses together with `∑_{i=1}^n m_i² → ∞`, Van Valen's coefficient of
variation `mcvVV (μ n)` converges to `L` (for both `L > 0` and `L = 0`). -/
theorem mcvVV_tendsto_of_sum_mean_sq_atTop
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hreg : ∀ n, IsRegular (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (hmean : ∀ n, meanVec (μ n) (Fin.last n) ≠ 0)
    (hsum : Tendsto (fun n ↦ ∑ i : Fin (n + 1), (meanVec (μ n) i) ^ 2) atTop atTop) (L : ℝ)
    (hL : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 L)) :
    Tendsto (fun n ↦ mcvVV (μ n)) atTop (𝓝 L) := by
  rcases consistent_indep_specs μ hreg hindep hcons with ⟨_, hcv2, hm_norm, htr, _, _⟩
  let m : ℕ → ℝ := fun k ↦ meanVec (μ k) (Fin.last k)
  let s2 : ℕ → ℝ := fun k ↦ Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k]
  have hL_nn : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun _ ↦ univCV_nonneg _)
  have hw_pos (k : ℕ) : 0 < (m k) ^ 2 := sq_pos_of_ne_zero (hmean k)
  have hw_eq (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (m k) ^ 2 =
      ∑ i : Fin (n + 1), (meanVec (μ n) i) ^ 2 := by
    rw [← hm_norm n, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hw_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), (m k) ^ 2) atTop atTop := by
    simp_rw [hw_eq]; exact hsum
  have hlim_sq : Tendsto (fun k ↦ s2 k / (m k) ^ 2) atTop (𝓝 (L ^ 2)) := by
    have h : Tendsto (fun k ↦
        (univCV ((μ k).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)))) ^ 2)
        atTop (𝓝 (L ^ 2)) := hL.pow 2
    simpa only [hcv2] using h
  have hratio := tendsto_sum_div_sum_of_tendsto_div hw_pos hw_top hlim_sq
  have hmcv_eq (n : ℕ) : mcvVV (μ n) =
      Real.sqrt ((∑ k ∈ Finset.range (n + 1), s2 k) / (∑ k ∈ Finset.range (n + 1), (m k) ^ 2)) := by
    rw [mcvVV_def, htr n, hm_norm n]
  simp_rw [hmcv_eq]
  simpa only [Function.comp_def, Real.sqrt_sq hL_nn] using
    (Real.continuous_sqrt.tendsto (L ^ 2)).comp hratio

end VanValen

/-! ### 3. Albert–Zhang's Coefficient of Variation and Erratum 6 (Section 5.3) -/

section AlbertZhang

/-- Albert–Zhang's coefficient of variation `mcvAZ` is not scale invariant (`arXiv:2411.19529`,
Section 5.3). Witness: `indepMeasure ![twoPointMeasure 0 2, twoPointMeasure 0 2]` under
`diag(2, 1)`. -/
theorem mcvAZ_not_isScaleInvariant : ¬ IsScaleInvariant (fun _ μ ↦ mcvAZ μ) := by
  intro hscale
  rcases indep_twoPoint_fin2_diag21_spec 0 2 0 2 1 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) with
    ⟨_, hreg, hm, hcov, hA, _, _, hmA, hcovA⟩
  let μ := indepMeasure ![twoPointMeasure 0 2, twoPointMeasure 0 2]
  have heq := hscale 2 μ hreg (Matrix.diagonal ![2, 1]) hA
  dsimp only at heq
  rw [mcvAZ_fin2_diag hmA hcovA, mcvAZ_fin2_diag hm hcov] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- Albert–Zhang's coefficient of variation `mcvAZ` fails the rising-tide property
(`arXiv:2411.19529`, Section 5.3). Witness:
`indepMeasure ![twoPointMeasure 0 2, twoPointMeasure (-99 / 10) (101 / 10)]` with mean `(1, 0.1)`,
covariance `diag(1, 100)`, and shift `c = (0, 0.9)`. -/
theorem mcvAZ_not_isRisingTide : ¬ IsRisingTide (fun _ μ ↦ mcvAZ μ) := by
  intro hrt
  rcases indep_twoPoint_fin2_diag21_spec 0 2 (-99 / 10) (101 / 10) 1 (1 / 10) 1 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)) with
    ⟨_, hreg, hm, hcov, _, _, _, _, _⟩
  let μ := indepMeasure ![twoPointMeasure 0 2, twoPointMeasure (-99 / 10) (101 / 10)]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 9 / 10]
  have hc : 0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) := by
    have hSinv : (TauCeti.covMatrix μ)⁻¹ = Matrix.diagonal ![1, (100 : ℝ)⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hcov]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hSinv, hm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, c]
    norm_num
  have hle := hrt 2 μ hreg c hc; dsimp only at hle
  have hm_c : meanVec (μ.map (fun x ↦ x + c)) = WithLp.toLp 2 ![1, 1] := by
    rw [meanVec_map_add_const hreg.integrable c, hm]
    ext i; fin_cases i
    · simp [c]
    · simp [c]; norm_num
  have hcov_c : TauCeti.covMatrix (μ.map (fun x ↦ x + c)) = Matrix.diagonal ![1, 100] := by
    rw [covMatrix_map_add_const hreg.memLp c, hcov]
  rw [mcvAZ_fin2_diag hm_c hcov_c, mcvAZ_fin2_diag hm hcov] at hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- Cloning behavior of Albert–Zhang's coefficient of variation:
`mcvAZ (cloneMeasure μ) = (√2)⁻¹ * mcvAZ μ` for every regular probability measure `μ`. -/
theorem mcvAZ_cloneMeasure_eq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    mcvAZ (cloneMeasure μ) = (Real.sqrt 2)⁻¹ * mcvAZ μ := by
  let m := meanVec μ; let S := TauCeti.covMatrix μ; let B := Matrix.fromBlocks S 0 0 S
  let w := sumProdEquiv (Fin n) (Fin n) (m, m)
  have hinner :
      inner ℝ (meanVec (cloneMeasure μ))
          ((TauCeti.covMatrix (cloneMeasure μ)).toEuclideanLin (meanVec (cloneMeasure μ))) =
        2 * inner ℝ m (S.toEuclideanLin m) := by
    rw [meanVec_cloneMeasure hμ.integrable, covMatrix_cloneMeasure hμ.memLp,
      inner_submatrix_finSumFinEquiv B w]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, B, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hL : (∑ i : Fin n, (∑ j : Fin n, S i j * w.ofLp (Sum.inl j)) * w.ofLp (Sum.inl i)) =
        ∑ i : Fin n, (∑ j : Fin n, S i j * m j) * m i := by simp [w, m]
    have hR : (∑ i : Fin n, (∑ j : Fin n, S i j * w.ofLp (Sum.inr j)) * w.ofLp (Sum.inr i)) =
        ∑ i : Fin n, (∑ j : Fin n, S i j * m j) * m i := by simp [w, m]
    rw [hL, hR, two_mul]
  have hnorm4 : ‖meanVec (cloneMeasure μ)‖ ^ 4 = 4 * ‖m‖ ^ 4 := by
    rw [show ‖meanVec (cloneMeasure μ)‖ ^ 4 = (‖meanVec (cloneMeasure μ)‖ ^ 2) ^ 2 by ring,
      norm_sq_clone_meanVec hμ.integrable, show ‖m‖ ^ 4 = (‖m‖ ^ 2) ^ 2 by ring]; ring
  rw [mcvAZ_def, mcvAZ_def, hinner, hnorm4,
    show 2 * inner ℝ m (S.toEuclideanLin m) / (4 * ‖m‖ ^ 4) =
      (2 : ℝ)⁻¹ * (inner ℝ m (S.toEuclideanLin m) / ‖m‖ ^ 4) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_inv]

/-- Albert–Zhang's coefficient of variation `mcvAZ` fails the cloning property (`arXiv:2411.19529`,
Section 5.3). -/
theorem mcvAZ_not_isCloning : ¬ IsCloning (fun _ μ ↦ mcvAZ μ) :=
  not_isCloning_of_clone_twoPoint02 (fun _ μ ↦ mcvAZ μ)
    (fun _ _ hμ ↦ mcvAZ_cloneMeasure_eq hμ) mcvAZ_coherent

/-- Albert–Zhang's coefficient of variation `mcvAZ` fails the SUF property (`arXiv:2411.19529`,
Section 5.3). Witness: `indepMeasure ![twoPointMeasure 0 2, twoPointMeasure 0 2]` vs
`diag(2, 1)`. -/
theorem mcvAZ_not_isSUF : ¬ IsSUF (fun _ μ ↦ mcvAZ μ) := by
  intro hsuf
  rcases indep_twoPoint_fin2_diag21_spec 0 2 0 2 1 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) with
    ⟨_, _, hm, hcov, _, _, _, hmA, hcovA⟩
  have heq := eq_of_isSUF_diag21 (fun _ μ ↦ mcvAZ μ) mcvAZ_coherent hsuf 0 2 0 2 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [mcvAZ_fin2_diag hmA hcovA, mcvAZ_fin2_diag hm hcov] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- Albert–Zhang's coefficient of variation `mcvAZ` fails dimension stability (`arXiv:2411.19529`,
Section 5.3). Witness: constant marginal `twoPointMeasure 0 2`. -/
theorem mcvAZ_not_isDimensionStable : ¬ IsDimensionStable (fun _ μ ↦ mcvAZ μ) := by
  intro hds
  rcases const_twoPoint_consistent_spec 0 2 (by norm_num) (by norm_num) with
    ⟨hreg, hindep, hcons, hmean, hcv1, hnorm, _, _, hquad⟩
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun _ ↦ indepMeasure (fun _ ↦ twoPointMeasure 0 2)
  have hcv1' : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 1) := by
    simpa [show |(0 : ℝ) - 2| / |0 + 2| = 1 by norm_num] using hcv1
  have hlim := hds μ hreg hindep hcons hmean 1 hcv1'
  dsimp only at hlim
  have hmcv_eq (n : ℕ) : mcvAZ (μ n) = Real.sqrt (1 / ((n : ℝ) + 1)) := by
    rw [mcvAZ_def, hquad n, show ‖meanVec (μ n)‖ ^ 4 = (‖meanVec (μ n)‖ ^ 2) ^ 2 by ring,
      hnorm n]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show (((n : ℝ) + 1) * (((0 + 2 : ℝ) / 2) ^ 2 * ((0 - 2) ^ 2 / 4))) /
        ((((n : ℝ) + 1) * ((0 + 2 : ℝ) / 2) ^ 2) ^ 2) = 1 / ((n : ℝ) + 1) by
      field_simp [hn]; norm_num]
  have hzero : Tendsto (fun n : ℕ ↦ mcvAZ (μ n)) atTop (𝓝 0) := by
    simp_rw [hmcv_eq]; exact tendsto_sqrt_div_nat_add_one
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hlim
  norm_num at h01

private lemma alt_twoPoint_consistent_spec :
    (∀ n, IsRegular (indepMeasure (fun i : Fin (n + 1) ↦
      if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4))) ∧
      (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i)
        (indepMeasure (fun i : Fin (n + 1) ↦
          if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4))) ∧
      (∀ n, (indepMeasure (fun i : Fin (n + 2) ↦
          if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)).map (projCastSucc n) =
        indepMeasure (fun i : Fin (n + 1) ↦
          if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)) ∧
      (∀ n, meanVec (indepMeasure (fun i : Fin (n + 1) ↦
          if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)) (Fin.last n) ≠ 0) ∧
      Tendsto (fun n ↦ univCV ((indepMeasure (fun i : Fin (n + 1) ↦
          if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)).map
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 1) ∧
      (∀ n, (meanVec (indepMeasure (fun i : Fin (n + 1) ↦
          if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)) (Fin.last n)) ^ 2 =
        if Even n then 1 else 4) ∧
      (∀ n, Var[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n);
          indepMeasure (fun i : Fin (n + 1) ↦
            if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)] =
        if Even n then 1 else 4) := by
  let ν : ℕ → Measure ℝ := fun k ↦ if Even k then twoPointMeasure 0 2 else twoPointMeasure 0 4
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun n ↦ indepMeasure (fun i : Fin (n + 1) ↦ ν i.1)
  have hprob (k : ℕ) : IsProbabilityMeasure (ν k) := by dsimp [ν]; split_ifs <;> infer_instance
  have hmem (k : ℕ) : MemLp id 2 (ν k) := by
    dsimp [ν]; split_ifs <;> exact memLp_twoPointMeasure id 2 _ _
  have hvar (k : ℕ) : 0 < Var[id; ν k] := by
    dsimp [ν]; split_ifs <;> rw [variance_id_twoPointMeasure] <;> norm_num
  have hm (k : ℕ) : ∫ x : ℝ, x ∂(ν k) ≠ 0 := by
    dsimp [ν]; split_ifs <;> rw [integral_id_twoPointMeasure] <;> norm_num
  rcases indepMeasure_consistent_spec ν hmem hvar hm with
    ⟨hreg, hindep, hcons, hmean, hm_eq, hcov, hcv⟩
  have hcv1 : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 1) := by
    have hconst (n : ℕ) : univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))) = 1 := by
      change univCV (((indepMeasure fun i : Fin (n + 1) ↦ ν i.1)).map
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))) = 1
      rw [hcv n]; dsimp [ν]; split_ifs <;> rw [univCV_twoPointMeasure] <;> norm_num
    simp_rw [hconst]; exact tendsto_const_nhds
  have hm2 (n : ℕ) : (meanVec (μ n) (Fin.last n)) ^ 2 = if Even n then 1 else 4 := by
    change (meanVec (indepMeasure fun i : Fin (n + 1) ↦ ν i.1) (Fin.last n)) ^ 2 = _
    rw [hm_eq n (Fin.last n)]; dsimp [ν]
    split_ifs <;> rw [integral_id_twoPointMeasure] <;> norm_num
  have hs2 (n : ℕ) : Var[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n); μ n] =
      if Even n then 1 else 4 := by
    have hdiag : Var[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n); μ n] =
        TauCeti.covMatrix (μ n) (Fin.last n) (Fin.last n) := by
      have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n)) 2 (μ n) := by
        simpa only [id_eq, EuclideanSpace.coe_proj] using
          (hreg n).memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))
      rw [TauCeti.covMatrix_apply, covariance_self hcoord.aemeasurable]
    rw [hdiag]
    change TauCeti.covMatrix (indepMeasure fun i : Fin (n + 1) ↦ ν i.1)
      (Fin.last n) (Fin.last n) = _
    rw [hcov n, Matrix.diagonal_apply_eq]
    dsimp [ν]; split_ifs <;> rw [variance_id_twoPointMeasure] <;> norm_num
  exact ⟨hreg, hindep, hcons, hmean, hcv1, hm2, hs2⟩

/-- **Erratum 6** (`arXiv:2411.19529`, Section 5.3, Remark, lines 1244–1279):
`√n * mcvAZ` is not unconditionally dimension stable. Witness: alternating marginals
`twoPointMeasure 0 2` and `twoPointMeasure 0 4` have `CV_k = 1` for all `k`, yet
`√(n + 1) * mcvAZ (μ n) → √(34 / 25) ≠ 1`. -/
theorem erratum_sqrt_card_mcvAZ_not_isDimensionStable :
    ¬ IsDimensionStable (fun n μ ↦ Real.sqrt (n : ℝ) * mcvAZ μ) := by
  intro hds
  rcases alt_twoPoint_consistent_spec with ⟨hreg, hindep, hcons, hmean, hcv1, hm2, hs2⟩
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun n ↦ indepMeasure (fun i : Fin (n + 1) ↦
      if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)
  have hlim := hds μ hreg hindep hcons hmean 1 hcv1
  dsimp only at hlim
  rcases consistent_indep_specs μ hreg hindep hcons with ⟨_, _, hm_norm, _, _, hquad⟩
  have hnum_eq (k : ℕ) : (meanVec (μ k) (Fin.last k)) ^ 2 *
      Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k] =
      if Even k then (1 : ℝ) else 16 := by
    dsimp only [μ]; rw [hm2 k, hs2 k]; split_ifs <;> norm_num
  have hmcv_eq (n : ℕ) : Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvAZ (μ n) =
      Real.sqrt ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          if Even k then (1 : ℝ) else 16) /
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), if Even k then (1 : ℝ) else 4) ^ 2) := by
    rw [mcvAZ_def, hquad n, show ‖meanVec (μ n)‖ ^ 4 = (‖meanVec (μ n)‖ ^ 2) ^ 2 by ring,
      hm_norm n]
    simp_rw [hnum_eq]; dsimp only [μ]; simp_rw [hm2]
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hratio : Tendsto (fun n : ℕ ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvAZ (μ n)) atTop
      (𝓝 (Real.sqrt (34 / 25))) := by
    simp_rw [hmcv_eq]
    have hdiv := (tendsto_cesaro_alt (1 : ℝ) 16).div ((tendsto_cesaro_alt (1 : ℝ) 4).pow 2)
      (by norm_num)
    rw [show ((1 + 16 : ℝ) / 2) / ((1 + 4 : ℝ) / 2) ^ 2 = 34 / 25 by norm_num] at hdiv
    simpa only [Function.comp_def, Pi.div_apply] using
      (Real.continuous_sqrt.tendsto (34 / 25)).comp hdiv
  exact not_sqrt_div_eq_one (by norm_num) (by norm_num) (by norm_num)
    (tendsto_nhds_unique hratio hlim)

/-- **Erratum 6** (`arXiv:2411.19529`, Section 5.3, Remark, lines 1244–1279):
`√n * mcvR` is not unconditionally dimension stable. Witness: alternating marginals
`twoPointMeasure 0 2` and `twoPointMeasure 0 4` have `CV_k = 1` for all `k`, yet
`√(n + 1) * mcvR (μ n) → √(4 / 5) ≠ 1`. -/
theorem erratum_sqrt_card_mcvR_not_isDimensionStable :
    ¬ IsDimensionStable (fun n μ ↦ Real.sqrt (n : ℝ) * mcvR μ) := by
  intro hds
  rcases alt_twoPoint_consistent_spec with ⟨hreg, hindep, hcons, hmean, hcv1, hm2, hs2⟩
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun n ↦ indepMeasure (fun i : Fin (n + 1) ↦
      if Even i.1 then twoPointMeasure 0 2 else twoPointMeasure 0 4)
  have hlim := hds μ hreg hindep hcons hmean 1 hcv1
  dsimp only at hlim
  rcases consistent_indep_specs μ hreg hindep hcons with ⟨hs2_pos, _, hm_norm, _, hdet, _⟩
  have hlog_eq (k : ℕ) :
      Real.log (Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k]) =
        if Even k then 0 else Real.log 4 := by
    dsimp only [μ]; rw [hs2 k]; split_ifs <;> simp
  have hmcv_eq (n : ℕ) : Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvR (μ n) =
      Real.sqrt (Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), if Even k then (0 : ℝ) else Real.log 4) /
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), if Even k then (1 : ℝ) else 4)) := by
    have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1),
        Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k] :=
      Finset.prod_pos fun k _ ↦ hs2_pos k
    have hexp : (∏ k ∈ Finset.range (n + 1),
          Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k]) ^
          ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) =
        Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), if Even k then (0 : ℝ) else Real.log 4) := by
      rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun k _ ↦ (hs2_pos k).ne',
        Fintype.card_fin]
      simp_rw [hlog_eq, mul_comm]
    rw [mcvR_def, hdet n, hexp, hm_norm n]
    dsimp only [μ]; simp_rw [hm2]
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hnum_lim : Tendsto (fun n : ℕ ↦ Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), if Even k then (0 : ℝ) else Real.log 4)) atTop (𝓝 2) := by
    have hlog2 : (0 + Real.log 4) / 2 = Real.log 2 := by
      rw [zero_add, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hces := tendsto_cesaro_alt (0 : ℝ) (Real.log 4)
    rw [hlog2] at hces
    simpa only [Function.comp_def, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      (Real.continuous_exp.tendsto (Real.log 2)).comp hces
  have hratio : Tendsto (fun n : ℕ ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvR (μ n)) atTop
      (𝓝 (Real.sqrt (4 / 5))) := by
    simp_rw [hmcv_eq]
    have hdiv := hnum_lim.div (tendsto_cesaro_alt (1 : ℝ) 4) (by norm_num)
    rw [show (2 : ℝ) / ((1 + 4 : ℝ) / 2) = 4 / 5 by norm_num] at hdiv
    simpa only [Function.comp_def, Pi.div_apply] using
      (Real.continuous_sqrt.tendsto (4 / 5)).comp hdiv
  exact not_sqrt_div_eq_one (by norm_num) (by norm_num) (by norm_num)
    (tendsto_nhds_unique hratio hlim)

/-- **Repaired Remark (`√n γ_AZ`)** (`arXiv:2411.19529`, Section 5.3, lines 1244–1261):
assuming in addition `(meanVec (μ n) (Fin.last n))² → M2` with `0 < M2`, `√(n + 1) * mcvAZ (μ n)`
converges to `L` (for both `L > 0` and `L = 0`). -/
theorem sqrt_card_mcvAZ_tendsto_of_mean_sq_tendsto
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hreg : ∀ n, IsRegular (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (hmean : ∀ n, meanVec (μ n) (Fin.last n) ≠ 0)
    {M2 L : ℝ} (hM2_pos : 0 < M2)
    (hM2 : Tendsto (fun n ↦ (meanVec (μ n) (Fin.last n)) ^ 2) atTop (𝓝 M2))
    (hL : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 L)) :
    Tendsto (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvAZ (μ n)) atTop (𝓝 L) := by
  rcases consistent_indep_specs μ hreg hindep hcons with
    ⟨_, hcv2, hm_norm, _, _, hquad⟩
  let m : ℕ → ℝ := fun k ↦ meanVec (μ k) (Fin.last k)
  let s2 : ℕ → ℝ := fun k ↦ Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k]
  have hL_nn : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun _ ↦ univCV_nonneg _)
  have hcv2_lim : Tendsto (fun k ↦ s2 k / (m k) ^ 2) atTop (𝓝 (L ^ 2)) := by
    simpa only [hcv2] using hL.pow 2
  have hterm_eq (k : ℕ) : (m k) ^ 2 * s2 k = ((m k) ^ 2) ^ 2 * (s2 k / (m k) ^ 2) := by
    have hmk : (m k) ^ 2 ≠ 0 := pow_ne_zero 2 (hmean k)
    rw [sq ((m k) ^ 2), mul_assoc, mul_div_cancel₀ _ hmk]
  have hterm_lim : Tendsto (fun k ↦ (m k) ^ 2 * s2 k) atTop (𝓝 (M2 ^ 2 * L ^ 2)) := by
    have h : Tendsto (fun k ↦ ((m k) ^ 2) ^ 2 * (s2 k / (m k) ^ 2)) atTop (𝓝 (M2 ^ 2 * L ^ 2)) :=
      (hM2.pow 2).mul hcv2_lim
    simpa only [← hterm_eq] using h
  have hnum_ces : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (m k) ^ 2 * s2 k) atTop (𝓝 (M2 ^ 2 * L ^ 2)) :=
    (Filter.Tendsto.cesaro hterm_lim).comp (tendsto_add_atTop_nat 1)
  have hden_ces : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (m k) ^ 2) ^ 2) atTop (𝓝 (M2 ^ 2)) :=
    ((Filter.Tendsto.cesaro hM2).comp (tendsto_add_atTop_nat 1)).pow 2
  have hmcv_eq (n : ℕ) : Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvAZ (μ n) =
      Real.sqrt ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (m k) ^ 2 * s2 k) /
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (m k) ^ 2) ^ 2) := by
    rw [mcvAZ_def, hquad n, show ‖meanVec (μ n)‖ ^ 4 = (‖meanVec (μ n)‖ ^ 2) ^ 2 by ring,
      hm_norm n, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    dsimp only [m, s2]; congr 1
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  simp_rw [hmcv_eq]
  have hdiv := hnum_ces.div hden_ces (pow_ne_zero 2 hM2_pos.ne')
  rw [show M2 ^ 2 * L ^ 2 / M2 ^ 2 = L ^ 2 by field_simp [hM2_pos.ne']] at hdiv
  simpa only [Function.comp_def, Pi.div_apply, Real.sqrt_sq hL_nn] using
    (Real.continuous_sqrt.tendsto (L ^ 2)).comp hdiv

/-- **Repaired Remark (`√n γ_R`)** (`arXiv:2411.19529`, Section 5.3, lines 1265–1279):
assuming in addition `(meanVec (μ n) (Fin.last n))² → M2` with `0 < M2`, `√(n + 1) * mcvR (μ n)`
converges to `L` (for both `L > 0` and `L = 0`). -/
theorem sqrt_card_mcvR_tendsto_of_mean_sq_tendsto
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hreg : ∀ n, IsRegular (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (hmean : ∀ n, meanVec (μ n) (Fin.last n) ≠ 0)
    {M2 L : ℝ} (hM2_pos : 0 < M2)
    (hM2 : Tendsto (fun n ↦ (meanVec (μ n) (Fin.last n)) ^ 2) atTop (𝓝 M2))
    (hL : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 L)) :
    Tendsto (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvR (μ n)) atTop (𝓝 L) := by
  rcases consistent_indep_specs μ hreg hindep hcons with
    ⟨hs2_pos, hcv2, hm_norm, _, hdet, _⟩
  let m : ℕ → ℝ := fun k ↦ meanVec (μ k) (Fin.last k)
  let s2 : ℕ → ℝ := fun k ↦ Var[fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x (Fin.last k); μ k]
  have hL_nn : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun _ ↦ univCV_nonneg _)
  have hcv2_lim : Tendsto (fun k ↦ s2 k / (m k) ^ 2) atTop (𝓝 (L ^ 2)) := by
    simpa only [hcv2] using hL.pow 2
  have hs2_eq (k : ℕ) : s2 k = (m k) ^ 2 * (s2 k / (m k) ^ 2) :=
    (mul_div_cancel₀ (s2 k) (pow_ne_zero 2 (hmean k))).symm
  have hs2_lim : Tendsto s2 atTop (𝓝 (M2 * L ^ 2)) := by
    have h : Tendsto (fun k ↦ (m k) ^ 2 * (s2 k / (m k) ^ 2)) atTop (𝓝 (M2 * L ^ 2)) :=
      hM2.mul hcv2_lim
    simpa only [← hs2_eq] using h
  have hden_ces : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (m k) ^ 2) atTop (𝓝 M2) :=
    (Filter.Tendsto.cesaro hM2).comp (tendsto_add_atTop_nat 1)
  have hnum_lim : Tendsto (fun n : ℕ ↦
      (∏ k ∈ Finset.range (n + 1), s2 k) ^ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (M2 * L ^ 2)) := by
    rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
    · have hs2_zero : Tendsto s2 atTop (𝓝 0) := by simpa [mul_zero] using hs2_lim
      have hces_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), s2 k) atTop (𝓝 0) :=
        (Filter.Tendsto.cesaro hs2_zero).comp (tendsto_add_atTop_nat 1)
      have hle_am (n : ℕ) : (∏ k ∈ Finset.range (n + 1), s2 k) ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), s2 k := by
        have hgm := Real.geom_mean_le_arith_mean (Finset.range (n + 1)) (fun _ ↦ (1 : ℝ)) s2
          (fun _ _ ↦ zero_le_one)
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity)
          (fun k _ ↦ (hs2_pos k).le)
        simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at hgm
        simpa [div_eq_inv_mul] using hgm
      have hge_zero (n : ℕ) : 0 ≤ (∏ k ∈ Finset.range (n + 1), s2 k) ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ (hs2_pos k).le) _
      simpa [mul_zero] using
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hces_zero hge_zero hle_am
    · have hML_pos : 0 < M2 * L ^ 2 := mul_pos hM2_pos (sq_pos_of_pos hL_pos)
      have hlog_lim : Tendsto (fun k ↦ Real.log (s2 k)) atTop (𝓝 (Real.log (M2 * L ^ 2))) :=
        (Real.continuousAt_log hML_pos.ne').tendsto.comp hs2_lim
      have hlog_ces : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), Real.log (s2 k)) atTop (𝓝 (Real.log (M2 * L ^ 2))) :=
        (Filter.Tendsto.cesaro hlog_lim).comp (tendsto_add_atTop_nat 1)
      have hexp_eq (n : ℕ) :
          (∏ k ∈ Finset.range (n + 1), s2 k) ^ ((n + 1 : ℕ) : ℝ)⁻¹ =
            Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), Real.log (s2 k)) := by
        have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1), s2 k :=
          Finset.prod_pos fun k _ ↦ hs2_pos k
        rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun k _ ↦ (hs2_pos k).ne', mul_comm]
      simp_rw [hexp_eq]
      simpa only [Function.comp_def, Real.exp_log hML_pos] using
        (Real.continuous_exp.tendsto (Real.log (M2 * L ^ 2))).comp hlog_ces
  have hmcv_eq (n : ℕ) : Real.sqrt ((n + 1 : ℕ) : ℝ) * mcvR (μ n) =
      Real.sqrt ((∏ k ∈ Finset.range (n + 1), s2 k) ^ ((n + 1 : ℕ) : ℝ)⁻¹ /
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (m k) ^ 2)) := by
    rw [mcvR_def, hdet n, hm_norm n, Fintype.card_fin, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    dsimp only [m, s2]; congr 1
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  simp_rw [hmcv_eq]
  have hdiv := hnum_lim.div hden_ces hM2_pos.ne'
  rw [show M2 * L ^ 2 / M2 = L ^ 2 by field_simp [hM2_pos.ne']] at hdiv
  simpa only [Function.comp_def, Pi.div_apply, Real.sqrt_sq hL_nn] using
    (Real.continuous_sqrt.tendsto (L ^ 2)).comp hdiv

end AlbertZhang

end Papers.arxiv_2411_19529
