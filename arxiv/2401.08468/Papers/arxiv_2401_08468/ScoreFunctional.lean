module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08468.Model
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Moments.Determinacy

/-!
# Independence Score Functionals, Empirical Meta-Algorithm, and Local Gaussian Determinacy

Population and empirical characteristic-function independence scores (`\eqref{eq:score}`),
the empirical Meta-algorithm, and local characteristic-function determinacy
of univariate Gaussian distributions (`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.icaJointCharFun`,
  `Papers.arxiv_2401_08468.icaProdMarginalCharFun`,
  `Papers.arxiv_2401_08468.uncorrectedIndependenceScore`,
  `Papers.arxiv_2401_08468.independenceScore`,
  `Papers.arxiv_2401_08468.expectedIndependenceScore`.
- `Papers.arxiv_2401_08468.icaSecondMoment_empiricalMeasureOfFintype`,
  `Papers.arxiv_2401_08468.icaJointCharFun_empiricalMeasureOfFintype`,
  `Papers.arxiv_2401_08468.icaProdMarginalCharFun_empiricalMeasureOfFintype`,
  `Papers.arxiv_2401_08468.empiricalAvgScore`,
  `Papers.arxiv_2401_08468.metaSelect`,
  `Papers.arxiv_2401_08468.metaSelectExact`,
  `Papers.arxiv_2401_08468.expectedIndependenceScore_metaSelectExact_le`,
  `Papers.arxiv_2401_08468.metaSelectAlg`,
  `Papers.arxiv_2401_08468.metaSelectExactAlg`,
  `Papers.arxiv_2401_08468.expectedIndependenceScore_metaSelectExactAlg_le`.
- `Papers.arxiv_2401_08468.eq_gaussianReal_of_charFun_eventuallyEq`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `\eqref{eq:score}`, `\label{remark:average_t}`: `icaJointCharFun`, `icaProdMarginalCharFun`,
    `uncorrectedIndependenceScore`, `independenceScore`, `expectedIndependenceScore`,
    `expectedIndependenceScore_eq_zero_iff_forall`.
  - `\label{alg:meta}` (lines 480–491) & `§A.1.1` (lines 1460–1470):
    `icaSecondMoment_empiricalMeasureOfFintype`, `icaJointCharFun_empiricalMeasureOfFintype`,
    `icaProdMarginalCharFun_empiricalMeasureOfFintype`, `empiricalAvgScore`, `metaSelect`,
    `metaSelectExact`, `expectedIndependenceScore_metaSelectExact_le`, `metaSelectAlg`,
    `metaSelectExactAlg`, `expectedIndependenceScore_metaSelectExactAlg_le`.
  - `§A.1` proof of `\label{theorem:independence_score_correctness}` (Cramér / local Gaussian
    characterization step, lines 1175–1185): `eq_gaussianReal_of_charFun_eventuallyEq`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

section ScoreFunctional

variable {k : ℕ}

/-- Joint characteristic function `t ↦ ∫ y, exp (i (t ⬝ᵥ (F *ᵥ y))) dμ` of `F *ᵥ y` under `μ`. -/
noncomputable def icaJointCharFun (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : ℂ := ∫ y, Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ y))) ∂μ

theorem icaJointCharFun_def (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : icaJointCharFun μ F t = ∫ y, Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ y))) ∂μ :=
  rfl

/-- Product of marginal characteristic functions `∏ j, ∫ y, exp (i t_j (F *ᵥ y)_j) dμ` under `μ`. -/
noncomputable def icaProdMarginalCharFun (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : ℂ := ∏ j : Fin k, ∫ y, Complex.exp (Complex.I * ↑(t j * (F *ᵥ y) j)) ∂μ

theorem icaProdMarginalCharFun_def (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : icaProdMarginalCharFun μ F t =
      ∏ j : Fin k, ∫ y, Complex.exp (Complex.I * ↑(t j * (F *ᵥ y) j)) ∂μ := rfl

/-- Uncorrected score `‖icaJointCharFun μ F t - icaProdMarginalCharFun μ F t‖`. -/
noncomputable def uncorrectedIndependenceScore (μ : Measure (Fin k → ℝ))
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) : ℝ :=
  ‖icaJointCharFun μ F t - icaProdMarginalCharFun μ F t‖

theorem uncorrectedIndependenceScore_def (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) :
    uncorrectedIndependenceScore μ F t = ‖icaJointCharFun μ F t - icaProdMarginalCharFun μ F t‖ :=
  rfl

/-- Second-moment-corrected independence score `Δ(t, F | μ)`, multiplying the joint
characteristic function by `exp (-tᵀ diag(F S Fᵀ) t / 2)` and the product of marginal
characteristic functions by `exp (-tᵀ (F S Fᵀ) t / 2)`, where `S = icaSecondMoment μ id`. -/
noncomputable def independenceScore (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : ℝ :=
  let Λ := F * icaSecondMoment μ id * Fᵀ
  ‖icaJointCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2) -
    icaProdMarginalCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2)‖

theorem independenceScore_def (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : independenceScore μ F t =
      let Λ := F * icaSecondMoment μ id * Fᵀ
      ‖icaJointCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2) -
        icaProdMarginalCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2)‖ := rfl

/-- Gaussian-averaged independence score `∫ w, Δ(w, F | μ) d N(0, I_k)` over standard
multivariate Gaussian test frequencies `w ~ multivariateGaussian 0 1`. -/
noncomputable def expectedIndependenceScore (μ : Measure (Fin k → ℝ))
    (F : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin k), independenceScore μ F w.ofLp ∂(multivariateGaussian 0 1)

theorem expectedIndependenceScore_def (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ) :
    expectedIndependenceScore μ F =
      ∫ w : EuclideanSpace ℝ (Fin k), independenceScore μ F w.ofLp ∂(multivariateGaussian 0 1) :=
  rfl

/-- Pushforward formula for `icaJointCharFun` along an a.e.-measurable random vector `x`. -/
theorem icaJointCharFun_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Fin k → ℝ}
    (hx : AEMeasurable x P) (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    icaJointCharFun (P.map x) F t = ∫ ω, Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ x ω))) ∂P := by
  rw [icaJointCharFun_def]; refine integral_map hx ?_
  simp only [Matrix.mulVec, dotProduct]; exact (by fun_prop : Continuous _).aestronglyMeasurable

/-- Pushforward formula for `icaProdMarginalCharFun` along an a.e.-measurable random vector `x`. -/
theorem icaProdMarginalCharFun_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → Fin k → ℝ} (hx : AEMeasurable x P) (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    icaProdMarginalCharFun (P.map x) F t =
      ∏ j : Fin k, ∫ ω, Complex.exp (Complex.I * ↑(t j * (F *ᵥ x ω) j)) ∂P := by
  rw [icaProdMarginalCharFun_def]; refine Finset.prod_congr rfl fun j _ ↦ integral_map hx ?_
  simp only [Matrix.mulVec, dotProduct]; exact (by fun_prop : Continuous _).aestronglyMeasurable

/-- Pushforward identity `icaSecondMoment (P.map x) id = icaSecondMoment P x` for a.e.-measurable
`x`. -/
theorem icaSecondMoment_map_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Fin k → ℝ}
    (hx : AEMeasurable x P) : icaSecondMoment (P.map x) id = icaSecondMoment P x := by
  ext i j; rw [icaSecondMoment_apply, icaSecondMoment_apply]
  exact integral_map hx
    (by fun_prop : Continuous fun y : Fin k → ℝ ↦ y i * y j).aestronglyMeasurable

/-- Pushforward formula for `independenceScore (P.map x) F t` along an a.e.-measurable `x`. -/
theorem independenceScore_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Fin k → ℝ}
    (hx : AEMeasurable x P) (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    independenceScore (P.map x) F t =
      let Λ := F * icaSecondMoment P x * Fᵀ
      ‖(∫ ω, Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ x ω))) ∂P) *
          Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2) -
        (∏ j : Fin k, ∫ ω, Complex.exp (Complex.I * ↑(t j * (F *ᵥ x ω) j)) ∂P) *
          Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2)‖ := by
  rw [independenceScore_def, icaSecondMoment_map_id hx, icaJointCharFun_map hx,
    icaProdMarginalCharFun_map hx]

@[simp, grind =] theorem icaJointCharFun_zero (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (F : Matrix (Fin k) (Fin k) ℝ) : icaJointCharFun μ F 0 = 1 := by simp [icaJointCharFun_def]

@[simp, grind =] theorem icaProdMarginalCharFun_zero (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (F : Matrix (Fin k) (Fin k) ℝ) : icaProdMarginalCharFun μ F 0 = 1 := by
  simp [icaProdMarginalCharFun_def]

@[simp, grind =] theorem uncorrectedIndependenceScore_zero (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (F : Matrix (Fin k) (Fin k) ℝ) :
    uncorrectedIndependenceScore μ F 0 = 0 := by simp [uncorrectedIndependenceScore_def]

@[simp, grind =] theorem independenceScore_zero (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (F : Matrix (Fin k) (Fin k) ℝ) : independenceScore μ F 0 = 0 := by simp [independenceScore_def]

/-- When `Fin k` is a subsingleton (`k ≤ 1`), `independenceScore μ F t = 0` for every probability
measure `μ`, matrix `F`, and frequency `t`. -/
theorem independenceScore_of_subsingleton (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    [Subsingleton (Fin k)] (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    independenceScore μ F t = 0 := by
  rcases isEmpty_or_nonempty (Fin k) with hEmpty | hNe
  · rw [Subsingleton.elim t 0, independenceScore_zero]
  · obtain ⟨i₀⟩ := hNe; have : Unique (Fin k) := uniqueOfSubsingleton i₀
    rw [independenceScore_def, icaJointCharFun_def, icaProdMarginalCharFun_def, Fintype.prod_unique]
    have hdot : ∀ y : Fin k → ℝ, t ⬝ᵥ (F *ᵥ y) = t default * (F *ᵥ y) default := fun y ↦ by
      rw [dotProduct, Fintype.sum_unique]
    have hdiag : Matrix.diagonal (Matrix.diag (F * icaSecondMoment μ id * Fᵀ)) =
        F * icaSecondMoment μ id * Fᵀ := Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.diagonal_apply_eq,
        Matrix.diag_apply]
    simp_rw [hdot, hdiag, sub_self, norm_zero]

/-- The corrected independence score is everywhere nonnegative. -/
theorem independenceScore_nonneg (μ : Measure (Fin k → ℝ)) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : 0 ≤ independenceScore μ F t := norm_nonneg _

private lemma conj_icaSecondMoment_apply {μ : Measure (Fin k → ℝ)}
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (F : Matrix (Fin k) (Fin k) ℝ)
    (r c : Fin k) : (F * icaSecondMoment μ id * Fᵀ) r c = ∫ y, (F *ᵥ y) r * (F *ᵥ y) c ∂μ := by
  have hint : ∀ a b : Fin k, Integrable (fun y : Fin k → ℝ ↦ y a * y b) μ :=
    fun a b ↦ (hmem a).integrable_mul (hmem b)
  rw [show (fun y : Fin k → ℝ ↦ (F *ᵥ y) r * (F *ᵥ y) c) =
      fun y ↦ ∑ a : Fin k, ∑ b : Fin k, (F r a * F c b) * (y a * y b) by
    ext y; simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring,
    integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _,
    Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum,
    integral_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [icaSecondMoment_apply, Matrix.transpose_apply, integral_const_mul]; simp only [id_eq]; ring

private lemma norm_integral_exp_I_mul_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) : ‖∫ y, Complex.exp (Complex.I * ↑(f y)) ∂μ‖ ≤ 1 := by
  calc ‖∫ y, Complex.exp (Complex.I * ↑(f y)) ∂μ‖
    _ ≤ ∫ y, ‖Complex.exp (Complex.I * ↑(f y))‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂μ := integral_congr_ae (ae_of_all μ fun y ↦ by
        dsimp only; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    _ = 1 := by simp

/-- Upper bound `‖icaJointCharFun μ F t‖ ≤ 1` for every probability measure `μ`. -/
theorem norm_icaJointCharFun_le_one (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) : ‖icaJointCharFun μ F t‖ ≤ 1 :=
  norm_integral_exp_I_mul_le_one μ _

/-- Upper bound `‖icaProdMarginalCharFun μ F t‖ ≤ 1` for every probability measure `μ`. -/
theorem norm_icaProdMarginalCharFun_le_one (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) : ‖icaProdMarginalCharFun μ F t‖ ≤ 1 := by
  rw [icaProdMarginalCharFun_def, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_integral_exp_I_mul_le_one μ _

/-- Quadratic-form nonnegativity of `diag(F S Fᵀ)` and `F S Fᵀ` for any `L²` measure `μ`. -/
theorem icaSecondMoment_quad_nonneg {μ : Measure (Fin k → ℝ)}
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) :
    let Λ := F * icaSecondMoment μ id * Fᵀ
    0 ≤ t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t) ∧ 0 ≤ t ⬝ᵥ (Λ *ᵥ t) := by
  dsimp only
  have hFy_mem : ∀ r : Fin k, MemLp (fun y : Fin k → ℝ ↦ (F *ᵥ y) r) 2 μ := fun r ↦ by
    rw [show (fun y : Fin k → ℝ ↦ (F *ᵥ y) r) = fun y ↦ ∑ j : Fin k, F r j * y j by
      ext y; simp [Matrix.mulVec, dotProduct]]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul (F r j)
  constructor
  · rw [dotProduct]; refine Finset.sum_nonneg fun r _ ↦ ?_
    rw [Matrix.mulVec_diagonal, Matrix.diag_apply, conj_icaSecondMoment_apply hmem F r r]
    have hint_pos := integral_nonneg (μ := μ) fun y ↦ mul_self_nonneg ((F *ᵥ y) r)
    nlinarith [sq_nonneg (t r)]
  · have hint_rc : ∀ r c : Fin k, Integrable (fun y : Fin k → ℝ ↦ (F *ᵥ y) r * (F *ᵥ y) c) μ :=
      fun r c ↦ (hFy_mem r).integrable_mul (hFy_mem c)
    have hquad : t ⬝ᵥ ((F * icaSecondMoment μ id * Fᵀ) *ᵥ t) = ∫ y, (t ⬝ᵥ (F *ᵥ y)) ^ 2 ∂μ := by
      rw [show (fun y : Fin k → ℝ ↦ (t ⬝ᵥ (F *ᵥ y)) ^ 2) =
          fun y ↦ ∑ r : Fin k, ∑ c : Fin k, (t r * t c) * ((F *ᵥ y) r * (F *ᵥ y) c) by
        ext y; simp only [dotProduct, sq]; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring,
        integral_finsetSum Finset.univ fun r _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ (hint_rc r c).const_mul _, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum,
        integral_finsetSum Finset.univ fun c _ ↦ (hint_rc r c).const_mul _]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_const_mul, conj_icaSecondMoment_apply hmem F r c]; ring
    rw [hquad]; exact integral_nonneg fun y ↦ sq_nonneg _

/-- Upper bound `independenceScore μ F t ≤ 2` for every probability measure `μ` with `L²`
coordinates. -/
theorem independenceScore_le_two {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (F : Matrix (Fin k) (Fin k) ℝ)
    (t : Fin k → ℝ) : independenceScore μ F t ≤ 2 := by
  rw [independenceScore_def]
  obtain ⟨hdiag_nonneg, hfull_nonneg⟩ := icaSecondMoment_quad_nonneg hmem F t
  set Λ := F * icaSecondMoment μ id * Fᵀ
  have hexp_le : ∀ {q : ℝ}, 0 ≤ q → ‖Complex.exp (-↑q / 2)‖ ≤ 1 := fun {q} hq ↦ by
    rw [Complex.norm_exp, show (-↑q / 2 : ℂ).re = -q / 2 by simp [neg_div], Real.exp_le_one_iff]
    linarith
  calc ‖icaJointCharFun μ F t *
          Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2) -
        icaProdMarginalCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2)‖
    _ ≤ ‖icaJointCharFun μ F t‖ *
          ‖Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2)‖ +
        ‖icaProdMarginalCharFun μ F t‖ * ‖Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2)‖ := by
      simpa [norm_mul] using norm_sub_le
        (icaJointCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2))
        (icaProdMarginalCharFun μ F t * Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2))
    _ ≤ 1 * 1 + 1 * 1 := add_le_add
      (mul_le_mul (norm_icaJointCharFun_le_one μ F t) (hexp_le hdiag_nonneg)
        (norm_nonneg _) zero_le_one)
      (mul_le_mul (norm_icaProdMarginalCharFun_le_one μ F t) (hexp_le hfull_nonneg)
        (norm_nonneg _) zero_le_one)
    _ = 2 := by norm_num

private lemma continuous_integral_exp_I_mul (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ]
    {L : (Fin k → ℝ) → (Fin k → ℝ) → ℝ} (hL : Continuous L.uncurry) :
    Continuous (fun t : Fin k → ℝ ↦ ∫ y, Complex.exp (Complex.I * ↑(L t y)) ∂μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun t ↦ (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (hL.comp (continuous_const.prodMk continuous_id))))
      ).aestronglyMeasurable)
    (fun _ ↦ ae_of_all μ fun _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    (integrable_const 1) (ae_of_all μ fun y ↦ Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hL.comp (continuous_id.prodMk continuous_const)))))

/-- Continuity of `t ↦ independenceScore μ F t` for any finite measure `μ` on `Fin k → ℝ`. -/
theorem continuous_independenceScore (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ]
    (F : Matrix (Fin k) (Fin k) ℝ) : Continuous (independenceScore μ F) := by
  rw [funext (independenceScore_def μ F)]
  have hcont_joint : Continuous (icaJointCharFun μ F) := by
    rw [funext (icaJointCharFun_def μ F)]
    refine continuous_integral_exp_I_mul μ ?_
    simp only [Function.uncurry_def, Matrix.mulVec, dotProduct]; fun_prop
  have hcont_prod : Continuous (icaProdMarginalCharFun μ F) := by
    rw [funext (icaProdMarginalCharFun_def μ F)]
    refine continuous_finsetProd Finset.univ fun j _ ↦ continuous_integral_exp_I_mul μ ?_
    simp only [Function.uncurry_def, Matrix.mulVec, dotProduct]; fun_prop
  have hcont_quad : ∀ A : Matrix (Fin k) (Fin k) ℝ,
      Continuous (fun t : Fin k → ℝ ↦ Complex.exp (-↑(t ⬝ᵥ (A *ᵥ t)) / 2)) := fun A ↦ by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact ((hcont_joint.mul (hcont_quad _)).sub (hcont_prod.mul (hcont_quad _))).norm

/-- Integrability of `w ↦ independenceScore μ F w.ofLp` with respect to `multivariateGaussian 0 1`
when `μ` is a probability measure with `L²` coordinates. -/
theorem integrable_independenceScore_multivariateGaussian {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ)
    (F : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin k) ↦ independenceScore μ F w.ofLp)
      (multivariateGaussian 0 1) := by
  refine (integrable_const (2 : ℝ)).mono' (((continuous_independenceScore μ F).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).aestronglyMeasurable) ?_
  filter_upwards with w; rw [Real.norm_of_nonneg (independenceScore_nonneg μ F w.ofLp)]
  exact independenceScore_le_two hmem F w.ofLp

/-- The Gaussian-averaged independence score is nonnegative. -/
theorem expectedIndependenceScore_nonneg (μ : Measure (Fin k → ℝ))
    (F : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ expectedIndependenceScore μ F :=
  integral_nonneg fun w ↦ independenceScore_nonneg μ F w.ofLp

/-- Upper bound `expectedIndependenceScore μ F ≤ 2` for every probability measure `μ` with `L²`
coordinates. -/
theorem expectedIndependenceScore_le_two {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (F : Matrix (Fin k) (Fin k) ℝ) :
    expectedIndependenceScore μ F ≤ 2 := by
  rw [expectedIndependenceScore_def]
  calc ∫ w : EuclideanSpace ℝ (Fin k), independenceScore μ F w.ofLp ∂(multivariateGaussian 0 1)
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin k), (2 : ℝ) ∂(multivariateGaussian 0 1) :=
      integral_mono (integrable_independenceScore_multivariateGaussian hmem F) (integrable_const 2)
        fun w ↦ independenceScore_le_two hmem F w.ofLp
    _ = 2 := by simp

private lemma isOpenPosMeasure_multivariateGaussian_zero_one (k : ℕ) :
    (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).isOpenPosMeasure_map
    (WithLp.equiv 2 (Fin k → ℝ)).symm.surjective

/-- For a probability measure `μ` with `L²` coordinates, `expectedIndependenceScore μ F = 0` iff
`independenceScore μ F t = 0` for every `t : Fin k → ℝ`. -/
theorem expectedIndependenceScore_eq_zero_iff_forall {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ)
    (F : Matrix (Fin k) (Fin k) ℝ) :
    expectedIndependenceScore μ F = 0 ↔ ∀ t : Fin k → ℝ, independenceScore μ F t = 0 := by
  refine ⟨fun hzero t ↦ ?_, fun hzero ↦ by simp [expectedIndependenceScore_def, hzero]⟩
  by_contra ht; have := isOpenPosMeasure_multivariateGaussian_zero_one k
  have hpos : 0 < expectedIndependenceScore μ F := by
    rw [expectedIndependenceScore_def]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := WithLp.toLp 2 t)
      ((continuous_independenceScore μ F).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)))
      (integrable_independenceScore_multivariateGaussian hmem F)
      (fun w ↦ independenceScore_nonneg μ F w.ofLp) (by simpa using ht)
  linarith

end ScoreFunctional

section EmpiricalScoreAndMeta

variable {κ : Type*} [Fintype κ] [Nonempty κ] {k m M : ℕ}

/-- Every coordinate `y ↦ y i` belongs to `L²` of `TauCeti.Probability.empiricalMeasureOfFintype X`.
-/
theorem memLp_coord_empiricalMeasureOfFintype (X : κ → Fin k → ℝ) (i : Fin k) :
    MemLp (fun y : Fin k → ℝ ↦ y i) 2
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) := by
  let C : ℝ := ∑ r : κ, |X r i|
  refine MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable C ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  have hsum : ∀ s : Finset κ,
      ∀ᵐ y ∂(∑ r ∈ s, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X r)), ‖y i‖ ≤ C := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hrs ih =>
      rw [Finset.sum_insert hrs, ae_add_measure_iff]
      refine ⟨?_, ih⟩
      rw [ae_iff]
      simpa using Finset.single_le_sum (fun m _ ↦ abs_nonneg (X m i)) (Finset.mem_univ r)
  exact hsum Finset.univ

/-- Sample second-moment identity `(icaSecondMoment (empiricalMeasureOfFintype X) id) a b =
(|κ| : ℝ)⁻¹ * ∑ r, X r a * X r b`. -/
theorem icaSecondMoment_empiricalMeasureOfFintype (X : κ → Fin k → ℝ) (a b : Fin k) :
    icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) id a b =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ r : κ, X r a * X r b := by
  rw [icaSecondMoment_apply]
  simp only [id_eq]
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (by fun_prop : Continuous fun y : Fin k → ℝ ↦ y a * y b).stronglyMeasurable,
    smul_eq_mul]

/-- Explicit sum formula for the empirical joint characteristic function
`icaJointCharFun (empiricalMeasureOfFintype X) F t`. -/
theorem icaJointCharFun_empiricalMeasureOfFintype (X : κ → Fin k → ℝ)
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    icaJointCharFun (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) F t =
      ((Fintype.card κ : ℕ) : ℂ)⁻¹ *
        ∑ r : κ, Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ X r))) := by
  rw [icaJointCharFun_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype (by
      simp only [Matrix.mulVec, dotProduct]
      exact (by fun_prop : Continuous _).stronglyMeasurable),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Explicit product-of-sums formula for the empirical marginal-product characteristic function
`icaProdMarginalCharFun (empiricalMeasureOfFintype X) F t`. -/
theorem icaProdMarginalCharFun_empiricalMeasureOfFintype (X : κ → Fin k → ℝ)
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    icaProdMarginalCharFun
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) F t =
      ∏ j : Fin k, (((Fintype.card κ : ℕ) : ℂ)⁻¹ *
        ∑ r : κ, Complex.exp (Complex.I * ↑(t j * (F *ᵥ X r) j))) := by
  rw [icaProdMarginalCharFun_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (by
      simp only [Matrix.mulVec, dotProduct]
      exact (by fun_prop : Continuous _).stronglyMeasurable),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Empirical Monte Carlo independence score `M⁻¹ * ∑ s, Δ(T s, F | P̂)` over test
frequencies `T : Fin M → Fin k → ℝ`. -/
noncomputable def empiricalAvgScore (X : κ → Fin k → ℝ) (T : Fin M → Fin k → ℝ)
    (F : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ s : Fin M, independenceScore
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) F (T s)

theorem empiricalAvgScore_def (X : κ → Fin k → ℝ) (T : Fin M → Fin k → ℝ)
    (F : Matrix (Fin k) (Fin k) ℝ) :
    empiricalAvgScore X T F = (M : ℝ)⁻¹ * ∑ s : Fin M, independenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) F (T s) := rfl

/-- Candidate mixing matrix selector returning `candB i*` minimizing the Monte Carlo empirical
independence score `j ↦ empiricalAvgScore X T (candB j)⁻¹` over `Fin m` (`1 ≤ m`). -/
noncomputable def metaSelect (hm : 1 ≤ m) (candB : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (X : κ → Fin k → ℝ) (T : Fin M → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  candB (Finset.exists_min_image Finset.univ
    (fun j ↦ empiricalAvgScore X T (candB j)⁻¹) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose

theorem metaSelect_def (hm : 1 ≤ m) (candB : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (X : κ → Fin k → ℝ) (T : Fin M → Fin k → ℝ) :
    metaSelect hm candB X T = candB (Finset.exists_min_image Finset.univ
      (fun j ↦ empiricalAvgScore X T (candB j)⁻¹) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose :=
  rfl

/-- `metaSelect` belongs to the candidate set and achieves the minimum Monte Carlo empirical score
among all candidates `candB j`. -/
theorem empiricalAvgScore_metaSelect_le (hm : 1 ≤ m) (candB : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (X : κ → Fin k → ℝ) (T : Fin M → Fin k → ℝ) :
    (∃ i : Fin m, metaSelect hm candB X T = candB i) ∧
      ∀ j : Fin m, empiricalAvgScore X T (metaSelect hm candB X T)⁻¹ ≤
        empiricalAvgScore X T (candB j)⁻¹ := by
  let hmin := Finset.exists_min_image Finset.univ
    (fun j ↦ empiricalAvgScore X T (candB j)⁻¹) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨⟨hmin.choose, rfl⟩, fun j ↦ hmin.choose_spec.2 j (Finset.mem_univ j)⟩

/-- Exact Gaussian-averaged candidate selector returning `candB i*` minimizing
`j ↦ expectedIndependenceScore (empiricalMeasureOfFintype X) (candB j)⁻¹` (`1 ≤ m`). -/
noncomputable def metaSelectExact (hm : 1 ≤ m) (candB : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (X : κ → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  candB (Finset.exists_min_image Finset.univ (fun j ↦ expectedIndependenceScore
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candB j)⁻¹)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose

theorem metaSelectExact_def (hm : 1 ≤ m) (candB : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (X : κ → Fin k → ℝ) :
    metaSelectExact hm candB X = candB (Finset.exists_min_image Finset.univ
      (fun j ↦ expectedIndependenceScore
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candB j)⁻¹)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose := rfl

/-- Excess-score guarantee for `metaSelectExact`: if every candidate inverse `(candB j)⁻¹` has
empirical-to-population score deviation at most `ε`, then the population score of
`(metaSelectExact hm candB X)⁻¹` is within `2 * ε` of every candidate. -/
theorem expectedIndependenceScore_metaSelectExact_le (hm : 1 ≤ m) (μ : Measure (Fin k → ℝ))
    (candB : Fin m → Matrix (Fin k) (Fin k) ℝ) (X : κ → Fin k → ℝ) {ε : ℝ}
    (hdev : ∀ j : Fin m,
      |expectedIndependenceScore μ (candB j)⁻¹ - expectedIndependenceScore
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candB j)⁻¹| ≤ ε)
    (j : Fin m) :
    expectedIndependenceScore μ (metaSelectExact hm candB X)⁻¹ ≤
      expectedIndependenceScore μ (candB j)⁻¹ + 2 * ε := by
  let hmin := Finset.exists_min_image Finset.univ
    (fun r ↦ expectedIndependenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candB r)⁻¹)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let i := hmin.choose
  have hmeta : metaSelectExact hm candB X = candB i := rfl
  have hopt : expectedIndependenceScore
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candB i)⁻¹ ≤
      expectedIndependenceScore
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candB j)⁻¹ :=
    hmin.choose_spec.2 j (Finset.mem_univ j)
  have hi := (abs_le.mp (hdev i)).2
  have hj := (abs_le.mp (hdev j)).1
  rw [hmeta]
  linarith

/-- Algorithm 1 candidate-algorithm selector: applies each candidate
algorithm `candAlg j` to sample data `X : Fin n → Fin k → ℝ` (`B_j ← L_j(X)`) and returns the
candidate minimizing `j ↦ empiricalAvgScore X T (candAlg j X)⁻¹` (`1 ≤ m`). -/
noncomputable def metaSelectAlg {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) (T : Fin M → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  metaSelect hm (fun j ↦ candAlg j X) X T

theorem metaSelectAlg_def {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) (T : Fin M → Fin k → ℝ) :
    metaSelectAlg hm candAlg X T = candAlg (Finset.exists_min_image Finset.univ
      (fun j ↦ empiricalAvgScore X T (candAlg j X)⁻¹) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose
      X := rfl

@[simp, grind =] theorem metaSelectAlg_eq_metaSelect {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) (T : Fin M → Fin k → ℝ) :
    metaSelectAlg hm candAlg X T = metaSelect hm (fun j ↦ candAlg j X) X T := rfl

/-- `metaSelectAlg` returns one of `candAlg i X` and achieves the minimum Monte Carlo empirical
score among all candidate algorithms `candAlg j`. -/
theorem empiricalAvgScore_metaSelectAlg_le {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) (T : Fin M → Fin k → ℝ) :
    (∃ i : Fin m, metaSelectAlg hm candAlg X T = candAlg i X) ∧
      ∀ j : Fin m, empiricalAvgScore X T (metaSelectAlg hm candAlg X T)⁻¹ ≤
        empiricalAvgScore X T (candAlg j X)⁻¹ :=
  empiricalAvgScore_metaSelect_le hm (fun j ↦ candAlg j X) X T

/-- Exact Gaussian-averaged Algorithm 1 candidate-algorithm selector: applies each candidate
algorithm `candAlg j` to `X : Fin n → Fin k → ℝ` (`B_j ← L_j(X)`) and returns the candidate
minimizing `j ↦ expectedIndependenceScore (empiricalMeasureOfFintype X) (candAlg j X)⁻¹`
(`1 ≤ m`). -/
noncomputable def metaSelectExactAlg {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  metaSelectExact hm (fun j ↦ candAlg j X) X

theorem metaSelectExactAlg_def {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) :
    metaSelectExactAlg hm candAlg X = candAlg (Finset.exists_min_image Finset.univ
      (fun j ↦ expectedIndependenceScore
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ)) (candAlg j X)⁻¹)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose X := rfl

@[simp, grind =] theorem metaSelectExactAlg_eq_metaSelectExact {n : ℕ} [Nonempty (Fin n)]
    (hm : 1 ≤ m) (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) :
    metaSelectExactAlg hm candAlg X = metaSelectExact hm (fun j ↦ candAlg j X) X := rfl

/-- Excess-score guarantee for `metaSelectExactAlg`: if every candidate algorithm output
`(candAlg j X)⁻¹` has empirical-to-population score deviation at most `ε`, then the population
score of `(metaSelectExactAlg hm candAlg X)⁻¹` is within `2 * ε` of every candidate. -/
theorem expectedIndependenceScore_metaSelectExactAlg_le {n : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m)
    (μ : Measure (Fin k → ℝ))
    (candAlg : Fin m → (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (X : Fin n → Fin k → ℝ) {ε : ℝ}
    (hdev : ∀ j : Fin m,
      |expectedIndependenceScore μ (candAlg j X)⁻¹ - expectedIndependenceScore
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (Fin k → ℝ))
        (candAlg j X)⁻¹| ≤ ε)
    (j : Fin m) :
    expectedIndependenceScore μ (metaSelectExactAlg hm candAlg X)⁻¹ ≤
      expectedIndependenceScore μ (candAlg j X)⁻¹ + 2 * ε :=
  expectedIndependenceScore_metaSelectExact_le hm μ (fun r ↦ candAlg r X) X hdev j

end EmpiricalScoreAndMeta

section LocalGaussianCharacterization

private lemma tendsto_centralDiff_sq {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Tendsto (fun δ : ℝ ↦ (2 * G 0 - G δ - G (-δ)) / δ ^ 2) (𝓝[≠] 0) (𝓝 (-iteratedDeriv 2 G 0)) := by
  let H : ℝ → ℝ := fun δ ↦ 2 * G 0 - G δ - G (-δ)
  have hH : ContDiff ℝ (2 : ℕ) H :=
    show ContDiff ℝ 2 H from (contDiff_const.sub hG).sub (hG.comp contDiff_neg)
  have hG_diff : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hG'_diff : Differentiable ℝ (deriv G) := hG.differentiable_deriv_two
  have hderivH : ∀ δ : ℝ, HasDerivAt H (-deriv G δ + deriv G (-δ)) δ := fun δ ↦ by
    have hd2 : HasDerivAt (fun x ↦ G (-x)) (-deriv G (-δ)) δ :=
      ((hG_diff (-δ)).hasDerivAt.scomp δ (hasDerivAt_neg δ)).congr_deriv (by simp)
    exact (((hasDerivAt_const δ (2 * G 0)).sub (hG_diff δ).hasDerivAt).sub hd2).congr_deriv
      (by ring)
  have hH'_eq : deriv H = fun δ ↦ -deriv G δ + deriv G (-δ) := funext fun δ ↦ (hderivH δ).deriv
  have hH0 : H 0 = 0 := by simp [H]; ring
  have hH'0 : deriv H 0 = 0 := by simp [hH'_eq]
  have hH''0 : iteratedDeriv 2 H 0 = -2 * iteratedDeriv 2 G 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, hH'_eq]
    have hd1 : HasDerivAt (fun δ ↦ -deriv G δ) (-deriv (deriv G) 0) 0 := (hG'_diff 0).hasDerivAt.neg
    have hd2 : HasDerivAt (fun δ ↦ deriv G (-δ)) (-deriv (deriv G) 0) 0 :=
      ((hG'_diff (-0)).hasDerivAt.scomp 0 (hasDerivAt_neg 0)).congr_deriv (by simp)
    exact (((hd1.add hd2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).deriv
  have htaylor := taylor_tendsto convex_univ (Set.mem_univ (0 : ℝ)) hH.contDiffOn
  rw [nhdsWithin_univ] at htaylor
  have htaylor_eval : ∀ δ : ℝ, taylorWithinEval H 2 Set.univ 0 δ =
      -δ ^ 2 * iteratedDeriv 2 G 0 := fun δ ↦ by
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, sub_zero, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDeriv_zero, hH0, Nat.factorial_one, pow_one, one_mul, iteratedDeriv_one,
      hH'0, Nat.factorial_two, Nat.cast_ofNat, hH''0, smul_eq_mul]; ring
  have hlim0 : Tendsto (fun δ : ℝ ↦ H δ / δ ^ 2 - (-iteratedDeriv 2 G 0)) (𝓝[≠] 0) (𝓝 0) := by
    refine (htaylor.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hδ
    have hsq : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
    rw [htaylor_eval δ, sub_zero, smul_eq_mul]; field_simp
  simpa [H] using tendsto_sub_nhds_zero_iff.mp hlim0

private lemma re_iteratedDeriv_two_mul_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    (hmem : MemLp id (2 * n : ℕ) μ) (t : ℝ) :
    (-1 : ℝ) ^ n * (iteratedDeriv (2 * n) (charFun μ) t).re =
      ∫ s, s ^ (2 * n) * Real.cos (t * s) ∂μ := by
  have hint_norm : Integrable (fun s : ℝ ↦ ‖s‖ ^ (2 * n)) μ := hmem.integrable_norm_pow'
  have hint_c : Integrable (fun s : ℝ ↦ (s : ℂ) ^ (2 * n) * Complex.exp (↑t * ↑s * I)) μ := by
    refine hint_norm.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all μ fun s ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, show (↑t * ↑s : ℂ) = ↑(t * s) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre : (∫ s : ℝ, (s : ℂ) ^ (2 * n) * Complex.exp (↑t * ↑s * I) ∂μ).re =
      ∫ s : ℝ, ((s : ℂ) ^ (2 * n) * Complex.exp (↑t * ↑s * I)).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [iteratedDeriv_charFun hmem, pow_mul, Complex.I_sq,
    show (-1 : ℂ) ^ n = ↑((-1 : ℝ) ^ n) by push_cast; rfl, Complex.re_ofReal_mul, ← mul_assoc,
    ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul, hre]
  refine integral_congr_ae (ae_of_all μ fun s ↦ ?_); dsimp only
  rw [show (s : ℂ) ^ (2 * n) = ↑(s ^ (2 * n)) by push_cast; rfl,
    show (↑t * ↑s : ℂ) = ↑(t * s) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma memLp_two_mul_of_charFun_eventuallyEq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {m : ℝ} {v : ℝ≥0} (h : charFun μ =ᶠ[𝓝 0] charFun (gaussianReal m v)) (n : ℕ) :
    MemLp id (2 * n : ℕ) μ := by
  induction n with
  | zero => simpa using memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  | succ n ih =>
    let R : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ n * (iteratedDeriv (2 * n) (charFun μ) t).re
    let G : ℝ → ℝ :=
      fun t ↦ (-1 : ℝ) ^ n * (iteratedDeriv (2 * n) (charFun (gaussianReal m v)) t).re
    have hcf_smooth : ContDiff ℝ (⊤ : ℕ∞) (charFun (gaussianReal m v)) :=
      contDiff_charFun' fun k ↦ IsGaussian.memLp_id (gaussianReal m v) k (by simp)
    have hiter_smooth : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv (2 * n) (charFun (gaussianReal m v))) :=
      contDiff_of_differentiable_iteratedDeriv fun k _ ↦ by
        rw [show iteratedDeriv k (iteratedDeriv (2 * n) (charFun (gaussianReal m v))) =
            iteratedDeriv (k + 2 * n) (charFun (gaussianReal m v)) from funext fun x ↦ by
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            Function.iterate_add_apply]]
        exact hcf_smooth.differentiable_iteratedDeriv (k + 2 * n)
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k + 2 * n)))
    have hG_cd : ContDiff ℝ 2 G :=
      (contDiff_const.mul (Complex.reCLM.contDiff.comp hiter_smooth)).of_le (by simp)
    have hRG : R =ᶠ[𝓝 0] G := by filter_upwards [h.iteratedDeriv (2 * n)] with t ht; simp [R, G, ht]
    let δ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
    have hδ_zero : Tendsto δ atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun j ↦ by simp [δ, one_div]
    have hδ_ne : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hδ_zero,
      Eventually.of_forall fun _ ↦ Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))⟩
    have hR_lim : Tendsto (fun j ↦ (2 * R 0 - R (δ j) - R (-δ j)) / (δ j) ^ 2) atTop
        (𝓝 (-iteratedDeriv 2 G 0)) := by
      refine ((tendsto_centralDiff_sq hG_cd).comp hδ_ne).congr' ?_
      have hneg_zero : Tendsto (fun j ↦ -δ j) atTop (𝓝 0) := by simpa using hδ_zero.neg
      filter_upwards [hδ_zero.eventually hRG, hneg_zero.eventually hRG] with j hj1 hj2
      dsimp only [Function.comp_apply]; rw [hRG.self_of_nhds, hj1, hj2]
    have hint_pow : Integrable (fun s : ℝ ↦ s ^ (2 * n)) μ :=
      ih.integrable_norm_pow'.congr (ae_of_all μ fun s ↦ by
        dsimp only [id_eq]; rw [Real.norm_eq_abs, Even.pow_abs ⟨n, two_mul n⟩ s])
    have hint_cos : ∀ t : ℝ, Integrable (fun s : ℝ ↦ s ^ (2 * n) * Real.cos (t * s)) μ :=
      fun t ↦ ih.integrable_norm_pow'.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all μ fun s ↦ by
          dsimp only [id_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Even.pow_nonneg ⟨n, two_mul n⟩ s),
            Real.norm_eq_abs, Even.pow_abs ⟨n, two_mul n⟩ s]
          exact mul_le_of_le_one_right (Even.pow_nonneg ⟨n, two_mul n⟩ s) (Real.abs_cos_le_one _))
    let f : ℕ → ℝ → ℝ := fun j s ↦ s ^ (2 * n) * (2 * (1 - Real.cos (δ j * s)) / (δ j) ^ 2)
    have hf_nonneg : ∀ j s, 0 ≤ f j s := fun j s ↦ mul_nonneg (Even.pow_nonneg ⟨n, two_mul n⟩ s)
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _))
    have hf_int : ∀ j, Integrable (f j) μ := fun j ↦ by
      rw [show f j = fun s ↦ (2 / (δ j) ^ 2) * (s ^ (2 * n) - s ^ (2 * n) * Real.cos (δ j * s)) by
        ext s; simp only [f]; ring]
      exact (hint_pow.sub (hint_cos (δ j))).const_mul _
    have hf_integral : ∀ j, ∫ s, f j s ∂μ = (2 * R 0 - R (δ j) - R (-δ j)) / (δ j) ^ 2 := fun j ↦ by
      have hR0 : R 0 = ∫ s, s ^ (2 * n) ∂μ := by
        simpa [R] using re_iteratedDeriv_two_mul_charFun ih 0
      have hRneg : R (-δ j) = ∫ s, s ^ (2 * n) * Real.cos (δ j * s) ∂μ := by
        rw [show R (-δ j) = (-1 : ℝ) ^ n * (iteratedDeriv (2 * n) (charFun μ) (-δ j)).re from rfl,
          re_iteratedDeriv_two_mul_charFun ih (-δ j)]
        exact integral_congr_ae (ae_of_all μ fun s ↦ by dsimp only; rw [neg_mul, Real.cos_neg])
      have hRpos : R (δ j) = ∫ s, s ^ (2 * n) * Real.cos (δ j * s) ∂μ :=
        re_iteratedDeriv_two_mul_charFun ih (δ j)
      calc ∫ s, f j s ∂μ
        _ = (2 / (δ j) ^ 2) * ∫ s, (s ^ (2 * n) - s ^ (2 * n) * Real.cos (δ j * s)) ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all μ fun s ↦ by dsimp only [f]; ring)
        _ = (2 * R 0 - R (δ j) - R (-δ j)) / (δ j) ^ 2 := by
          rw [integral_sub hint_pow (hint_cos (δ j)), hR0, hRpos, hRneg]; ring
    have hf_ptwise : ∀ s : ℝ, Tendsto (fun j ↦ ENNReal.ofReal (f j s)) atTop
        (𝓝 (ENNReal.ofReal (s ^ (2 * (n + 1))))) := fun s ↦ by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      let Gs : ℝ → ℝ := fun t ↦ Real.cos (t * s); have hGs : ContDiff ℝ 2 Gs := by fun_prop
      have hGs_d1 : deriv Gs = fun t ↦ -Real.sin (t * s) * s := funext fun t ↦ by
        have hd0 := (Real.hasDerivAt_cos (t * s)).scomp t ((hasDerivAt_id t).mul_const s)
        have hd1 : HasDerivAt Gs _ t := hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact (hd1.congr_deriv (by simp; ring)).deriv
      have hGs_d2 : iteratedDeriv 2 Gs 0 = -s ^ 2 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hGs_d1]
        have hd0 := (Real.hasDerivAt_sin (0 * s)).scomp 0 ((hasDerivAt_id 0).mul_const s)
        have hd1 : HasDerivAt (fun t ↦ Real.sin (t * s)) _ 0 :=
          hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact ((hd1.neg.mul_const s).congr_deriv (by simp [sq])).deriv
      have hm := (show Tendsto _ _ (𝓝 (s ^ 2)) by
        simpa [hGs_d2] using (tendsto_centralDiff_sq hGs).comp hδ_ne).const_mul (s ^ (2 * n))
      rw [show s ^ (2 * n) * s ^ 2 = s ^ (2 * (n + 1)) by ring] at hm; refine hm.congr fun j ↦ ?_
      dsimp only [Function.comp_apply, Gs, f]; rw [zero_mul, Real.cos_zero, neg_mul, Real.cos_neg]
      ring
    have hlinf : ∫⁻ s, ENNReal.ofReal (s ^ (2 * (n + 1))) ∂μ < ⊤ := by
      calc ∫⁻ s, ENNReal.ofReal (s ^ (2 * (n + 1))) ∂μ
        _ = ∫⁻ s, liminf (fun j ↦ ENNReal.ofReal (f j s)) atTop ∂μ :=
          lintegral_congr fun s ↦ ((hf_ptwise s).liminf_eq).symm
        _ ≤ liminf (fun j ↦ ∫⁻ s, ENNReal.ofReal (f j s) ∂μ) atTop :=
          lintegral_liminf_le fun j ↦ by fun_prop
        _ = liminf (fun j ↦ ENNReal.ofReal ((2 * R 0 - R (δ j) - R (-δ j)) / (δ j) ^ 2)) atTop := by
          congr 1; ext j
          rw [← ofReal_integral_eq_lintegral_ofReal (hf_int j) (ae_of_all μ (hf_nonneg j)),
            hf_integral j]
        _ = ENNReal.ofReal (-iteratedDeriv 2 G 0) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim).liminf_eq
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id
      (by norm_cast : ((2 * (n + 1) : ℕ) : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _),
      show (fun x : ℝ ↦ ‖id x‖ ^ (((2 * (n + 1) : ℕ) : ℝ≥0∞).toReal)) =
          fun s ↦ s ^ (2 * (n + 1)) from funext fun s ↦ by
        rw [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs,
          Even.pow_abs ⟨n + 1, two_mul (n + 1)⟩ s]]
    exact ⟨(by fun_prop : Continuous _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all μ fun s ↦ Even.pow_nonneg ⟨n + 1, two_mul (n + 1)⟩ s)).mpr hlinf⟩

/-- A finite Borel measure on `ℝ` whose characteristic function agrees with that of
`gaussianReal m v` on a neighborhood of `0` is equal to `gaussianReal m v`. -/
theorem eq_gaussianReal_of_charFun_eventuallyEq {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    {v : ℝ≥0} (h : charFun μ =ᶠ[𝓝 0] charFun (gaussianReal m v)) : μ = gaussianReal m v := by
  let ν := gaussianReal m v
  have hmem_μ : ∀ r : ℕ, MemLp id (r : ℕ) μ := fun r ↦
    (memLp_two_mul_of_charFun_eventuallyEq h r).mono_exponent (by norm_cast; omega)
  have hmem_ν : ∀ r : ℕ, MemLp id (r : ℕ) ν := fun r ↦ IsGaussian.memLp_id ν r (by simp)
  have hmom : ∀ r : ℕ, ∫ s, s ^ r ∂μ = ∫ s, s ^ r ∂ν := fun r ↦ by
    have hd := h.iteratedDeriv_eq r
    rw [iteratedDeriv_charFun_zero (hmem_μ r), iteratedDeriv_charFun_zero (hmem_ν r)] at hd
    exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero r Complex.I_ne_zero) hd)
  let g : ℕ → ℝ → ℝ := fun k s ↦ (s ^ k + (-s) ^ k) / (k.factorial : ℝ)
  have hg_nonneg : ∀ k s, 0 ≤ g k s := fun k s ↦ by
    dsimp only [g]; rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_pow s, ← two_mul]
      exact div_nonneg (mul_nonneg zero_le_two (hk.pow_nonneg s)) (Nat.cast_nonneg _)
    · rw [hk.neg_pow s, add_neg_cancel, zero_div]
  have hg_hasSum : ∀ s : ℝ, HasSum (fun k ↦ g k s) (Real.exp s + Real.exp (-s)) := fun s ↦ by
    have h1 : HasSum (fun k : ℕ ↦ s ^ k / (k.factorial : ℝ)) (Real.exp s) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
    have h2 : HasSum (fun k : ℕ ↦ (-s) ^ k / (k.factorial : ℝ)) (Real.exp (-s)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-s)
    simpa [g, add_div] using h1.add h2
  have hg_int : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ r : ℕ, MemLp id (r : ℕ) ρ) →
      ∀ k : ℕ, Integrable (g k) ρ := fun ρ _ hρ k ↦ by
    have hpow : Integrable (fun s : ℝ ↦ s ^ k) ρ :=
      (hρ k).integrable_norm_pow'.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all ρ fun s ↦ by simp)
    have hneg : Integrable (fun s : ℝ ↦ (-s) ^ k) ρ := by
      rw [show (fun s : ℝ ↦ (-s) ^ k) = fun s ↦ (-1 : ℝ) ^ k * s ^ k from
        funext fun s ↦ by rw [neg_eq_neg_one_mul, mul_pow]]
      exact hpow.const_mul _
    exact (hpow.add hneg).div_const _
  have hg_integral_eq : ∀ k : ℕ, ∫ s, g k s ∂μ = ∫ s, g k s ∂ν := fun k ↦ by
    have hcalc : ∀ (ρ : Measure ℝ),
        ∫ s, g k s ∂ρ = ((1 + (-1 : ℝ) ^ k) / (k.factorial : ℝ)) * ∫ s, s ^ k ∂ρ := fun ρ ↦ by
      rw [show g k = fun s : ℝ ↦ ((1 + (-1 : ℝ) ^ k) / (k.factorial : ℝ)) * s ^ k by
        ext s; dsimp only [g]; rw [neg_eq_neg_one_mul, mul_pow]; ring, integral_const_mul]
    rw [hcalc μ, hcalc ν, hmom k]
  have hν_cosh : Integrable (fun s : ℝ ↦ Real.exp s + Real.exp (-s)) ν :=
    ((integrable_exp_mul_gaussianReal (μ := m) (v := v) 1).add
      (integrable_exp_mul_gaussianReal (-1))).congr (ae_of_all ν fun s ↦ by simp)
  have hμ_cosh_lt : ∫⁻ s, ENNReal.ofReal (Real.exp s + Real.exp (-s)) ∂μ < ⊤ := by
    have htsum_eq : ∀ (ρ : Measure ℝ), ∫⁻ s, ENNReal.ofReal (Real.exp s + Real.exp (-s)) ∂ρ =
        ∑' k : ℕ, ∫⁻ s, ENNReal.ofReal (g k s) ∂ρ := fun ρ ↦ by
      rw [← lintegral_tsum fun k ↦ (by fun_prop : Measurable _).aemeasurable]
      exact lintegral_congr fun s ↦ by
        rw [← (hg_hasSum s).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nonneg k s) (hg_hasSum s).summable]
    have hterm_eq : ∀ k : ℕ,
        ∫⁻ s, ENNReal.ofReal (g k s) ∂μ = ∫⁻ s, ENNReal.ofReal (g k s) ∂ν := fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int μ hmem_μ k) (ae_of_all μ (hg_nonneg k)),
        ← ofReal_integral_eq_lintegral_ofReal (hg_int ν hmem_ν k) (ae_of_all ν (hg_nonneg k)),
        hg_integral_eq k]
    rw [htsum_eq μ]; simp_rw [hterm_eq, ← htsum_eq ν]
    exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all ν fun s ↦ add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mp hν_cosh.2
  have hμ_cosh : Integrable (fun s : ℝ ↦ Real.exp s + Real.exp (-s)) μ :=
    ⟨(by fun_prop : Continuous _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all μ fun s ↦ add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mpr hμ_cosh_lt⟩
  have hexp_abs : ∀ {ρ : Measure ℝ}, Integrable (fun s : ℝ ↦ Real.exp s + Real.exp (-s)) ρ →
      Integrable (fun s : ℝ ↦ Real.exp (1 * |s|)) ρ := fun {ρ} hρ ↦
    hρ.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all ρ fun s ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]; linarith [Real.exp_pos (-s)]
      · rw [abs_of_nonpos hs]; linarith [Real.exp_pos s])
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    ⟨1, one_pos, hexp_abs hμ_cosh⟩ ⟨1, one_pos, hexp_abs hν_cosh⟩ hmom

end LocalGaussianCharacterization

end Papers.arxiv_2401_08468
