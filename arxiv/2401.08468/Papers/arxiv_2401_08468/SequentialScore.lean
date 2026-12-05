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

public import Papers.arxiv_2401_08468.IndependenceScore

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Independence Score Non-Additivity and Sequential Projection Evaluation

Gaussian-noise attenuation and failure of contrast additivity, together with sequential column-wise
pseudo-Euclidean projection evaluation (`§A.3` and Algorithm 3) for noisy Independent Component
Analysis (`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.independenceScore_multivariateGaussian_eq_zero`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.independenceScore_eq_exp_mul_noiseless`,
  `Papers.arxiv_2401_08468.exists_indep_independenceScore_map_add_ne`.
- `Papers.arxiv_2401_08468.IsNoisyICAModel.seqColumnProj_obs_eq`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.seqResidualProj_obs_eq`.
- `Papers.arxiv_2401_08468.seqProjectedSignal`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.iIndepFun_seqProjectedSignal`,
  `Papers.arxiv_2401_08468.independenceScore_iIndepFun_eq_zero`.
- `Papers.arxiv_2401_08468.seqProjectedObs`, `Papers.arxiv_2401_08468.seqProjMatrix`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.seqProjectedObs_eq_signal_add_noise`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.independenceScore_seqProjectedObs_eq_zero`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.expectedIndependenceScore_seqProjectedObs_eq_zero`.
- `Papers.arxiv_2401_08468.seqObsEmpiricalProj`,
  `Papers.arxiv_2401_08468.seqObsEmpiricalScores`,
  `Papers.arxiv_2401_08468.seqObsEmpiricalScoreMean`,
  `Papers.arxiv_2401_08468.seqObsEmpiricalScoreStd`,
  `Papers.arxiv_2401_08468.seqProjectedObs_literal_line2411_counterexample`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `§3.1` line 431 (failure of `\label{assump:third}`(a) additivity for `Δ`):
    `independenceScore_multivariateGaussian_eq_zero`,
    `IsNoisyICAModel.independenceScore_eq_exp_mul_noiseless`,
    `exists_indep_independenceScore_map_add_ne`.
  - `§A.3` Eqs. `\eqref{eq:projectionfirst}`–`\eqref{eq:proj}` (lines 2311–2341):
    `IsNoisyICAModel.seqColumnProj_obs_eq`, `IsNoisyICAModel.seqResidualProj_obs_eq`,
    `seqProjectedSignal`, `IsNoisyICAModel.iIndepFun_seqProjectedSignal`,
    `independenceScore_iIndepFun_eq_zero`, `seqProjectedObs`, `seqProjMatrix`,
    `IsNoisyICAModel.seqProjectedObs_eq_signal_add_noise`,
    `IsNoisyICAModel.independenceScore_seqProjectedObs_eq_zero`,
    `IsNoisyICAModel.expectedIndependenceScore_seqProjectedObs_eq_zero`.
  - `§A.3` Algorithm 3 `\label{alg:independence_column_wise}` (lines 2386–2416):
    `seqObsEmpiricalProj`, `seqObsEmpiricalScores`, `seqObsEmpiricalScoreMean`,
    `seqObsEmpiricalScoreStd`, `seqProjectedObs_literal_line2411_counterexample`.

## Source correspondence notes
- `§A.3` Algorithm 3 (`\label{alg:independence_column_wise}`, lines 2404–2411) writes
  `W(:, j) ← Y_j t` instead of `W(:, a) ← Y_a t` and omits the factor `1/2` in `\exp(-\beta / 2)`
  and `\exp(-\gamma / 2)` from `\eqref{eq:score}`; without `1/2`, the population score fails to
  cancel correlated Gaussian noise `V` (`seqProjectedObs_literal_line2411_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Matrix Topology

private lemma quad_transpose_mulVec {m k : ℕ} (L : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) (s : Fin m → ℝ) :
    (Lᵀ *ᵥ s) ⬝ᵥ (V *ᵥ (Lᵀ *ᵥ s)) = s ⬝ᵥ ((L * V * Lᵀ) *ᵥ s) := by
  nth_rw 1 [Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
private lemma single_dotProduct_mulVec_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m) (c : ℝ) : Pi.single a c ⬝ᵥ (A *ᵥ Pi.single a c) = c ^ 2 * A a a := by
  classical
  rw [single_dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_eq_single a
    (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]), Pi.single_eq_same]; ring
private lemma diag_quad_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ) :
    (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag A) *ᵥ t)) : ℂ) / 2 =
      ∑ j : Fin m, (-↑((t j) ^ 2 * A j j) : ℂ) / 2 := by
  rw [dotProduct]; simp only [Matrix.mulVec_diagonal, Matrix.diag_apply]
  rw [show (∑ x : Fin m, t x * (A x x * t x)) = ∑ j : Fin m, (t j) ^ 2 * A j j from
    Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [Complex.ofReal_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]
private lemma diagonal_diag_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.diagonal (Matrix.diag (A + B)) =
      Matrix.diagonal (Matrix.diag A) + Matrix.diagonal (Matrix.diag B) := by
  ext i j; by_cases hij : i = j <;> simp [hij]
private lemma iIndepFun_icaSecondMoment_diag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y : Ω → Fin m → ℝ} (hind : iIndepFun (fun a ω ↦ Y ω a) P)
    (hmem : ∀ a, MemLp (fun ω ↦ Y ω a) 2 P) (hmean : ∀ a, ∫ ω, Y ω a ∂P = 0) :
    Matrix.diagonal (Matrix.diag (icaSecondMoment P Y)) = icaSecondMoment P Y :=
  Matrix.ext fun a b ↦ by
    by_cases hab : a = b; · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab, icaSecondMoment_apply,
        (hind.indepFun hab).integral_fun_mul_eq_mul_integral
          (hmem a).aestronglyMeasurable (hmem b).aestronglyMeasurable, hmean a, zero_mul]
private lemma iIndepFun_jointCharFun_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y : Ω → Fin m → ℝ} (hmY : Measurable Y)
    (hind : iIndepFun (fun a ω ↦ Y ω a) P) (t : Fin m → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ↑(t ⬝ᵥ Y ω)) ∂P =
      ∏ a : Fin m, ∫ ω, Complex.exp (Complex.I * ↑(t a * Y ω a)) ∂P := by
  rw [show (fun ω ↦ Complex.exp (Complex.I * ↑(t ⬝ᵥ Y ω))) =
      fun ω ↦ ∏ x : Fin m, Complex.exp (Complex.I * ↑(t x * Y ω x)) by
    ext ω; simp only [dotProduct, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]]
  exact hind.integral_fun_prod_comp (fun a ↦ ((measurable_pi_apply a).comp hmY).aemeasurable)
    (fun a ↦ (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (Complex.I * ↑(t a * s))).aestronglyMeasurable)
private lemma icaSecondMoment_linear_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m k : ℕ}
    {g : Ω → Fin k → ℝ} (L : Matrix (Fin m) (Fin k) ℝ)
    (hmem : ∀ i, MemLp (fun ω ↦ g ω i) 2 P) :
    icaSecondMoment P (fun ω ↦ L *ᵥ g ω) = L * icaSecondMoment P g * Lᵀ := by
  have hint : ∀ r c : Fin k, Integrable (fun ω ↦ g ω r * g ω c) P :=
    fun r c ↦ (hmem r).integrable_mul (hmem c)
  ext a b; rw [icaSecondMoment_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mulVec, dotProduct, show (fun ω ↦ (∑ r, L a r * g ω r) * ∑ c, L b c * g ω c) =
      fun ω ↦ ∑ r, ∑ c, (L a r * L b c) * (g ω r * g ω c) by
    ext ω; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦ (hint r c).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ (hint r c).const_mul _, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [integral_const_mul, icaSecondMoment_apply, Matrix.transpose_apply]; ring
private lemma icaSecondMoment_add_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {S N : Ω → Fin m → ℝ} (hind : IndepFun S N P) (hmem_S : ∀ a, MemLp (fun ω ↦ S ω a) 2 P)
    (hmem_N : ∀ a, MemLp (fun ω ↦ N ω a) 2 P) (hmean_S : ∀ a, ∫ ω, S ω a ∂P = 0)
    (hmean_N : ∀ a, ∫ ω, N ω a ∂P = 0) :
    icaSecondMoment P (fun ω ↦ S ω + N ω) = icaSecondMoment P S + icaSecondMoment P N := by
  ext a b; rw [icaSecondMoment_apply, Matrix.add_apply]
  have hcr : ∀ (f₁ f₂ : Ω → ℝ), IndepFun f₁ f₂ P → MemLp f₁ 2 P → MemLp f₂ 2 P →
      ∫ ω, f₁ ω ∂P = 0 → ∫ ω, f₁ ω * f₂ ω ∂P = 0 := fun f₁ f₂ hi h1 h2 hm1 ↦ by
    have := hi.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable
    change ∫ ω, f₁ ω * f₂ ω ∂P = (∫ ω, f₁ ω ∂P) * ∫ ω, f₂ ω ∂P at this; rw [this, hm1, zero_mul]
  have hcr1 := hcr _ _ (hind.comp (measurable_pi_apply a) (measurable_pi_apply b))
    (hmem_S a) (hmem_N b) (hmean_S a)
  have hcr2 := hcr _ _ (hind.symm.comp (measurable_pi_apply a) (measurable_pi_apply b))
    (hmem_N a) (hmem_S b) (hmean_N a)
  dsimp only [Function.comp_apply] at hcr1 hcr2
  have i1 := (hmem_S a).integrable_mul (hmem_S b); have i2 := (hmem_S a).integrable_mul (hmem_N b)
  have i3 := (hmem_N a).integrable_mul (hmem_S b); have i4 := (hmem_N a).integrable_mul (hmem_N b)
  rw [show (fun ω ↦ (S ω + N ω) a * (S ω + N ω) b) =
      fun ω ↦ (S ω a * S ω b + S ω a * N ω b) + (N ω a * S ω b + N ω a * N ω b) by
    ext ω; simp only [Pi.add_apply]; ring,
    integral_add (f := fun ω ↦ S ω a * S ω b + S ω a * N ω b)
      (g := fun ω ↦ N ω a * S ω b + N ω a * N ω b) (i1.add i2) (i3.add i4),
    integral_add (f := fun ω ↦ S ω a * S ω b) (g := fun ω ↦ S ω a * N ω b) i1 i2,
    integral_add (f := fun ω ↦ N ω a * S ω b) (g := fun ω ↦ N ω a * N ω b) i3 i4]
  change (∫ ω, S ω a * S ω b ∂P + ∫ ω, S ω a * N ω b ∂P) +
      (∫ ω, N ω a * S ω b ∂P + ∫ ω, N ω a * N ω b ∂P) = _
  rw [hcr1, hcr2, ← icaSecondMoment_apply, ← icaSecondMoment_apply]; ring
private lemma gaussian_memLp_and_zero {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    (r : Fin k) : MemLp (fun w : EuclideanSpace ℝ (Fin k) ↦ w r) 2 (multivariateGaussian 0 V) ∧
      ∫ w : EuclideanSpace ℝ (Fin k), w r ∂(multivariateGaussian 0 V) = 0 := by
  have hm : AEMeasurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w r) (multivariateGaussian 0 V) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) r).measurable.aemeasurable
  have hmap := (measurePreserving_eval_multivariateGaussian (μ := 0) hV (i := r)).map_eq
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hm).mp
    (by rw [hmap]; exact memLp_id_gaussianReal 2), ?_⟩
  have hi := integral_map hm (μ := multivariateGaussian 0 V)
    (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable
  rw [hmap, integral_id_gaussianReal] at hi; exact hi.symm
private lemma gaussian_icaSecondMoment {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef) :
    icaSecondMoment ((multivariateGaussian 0 V).map (WithLp.ofLp (p := 2) (V := Fin k → ℝ))) id =
      V := by
  have hm := WithLp.measurable_ofLp 2 (Fin k → ℝ); ext i j
  rw [icaSecondMoment_map_id hm.aemeasurable, icaSecondMoment_apply]
  have hsub := covariance_eq_sub (gaussian_memLp_and_zero hV i).1 (gaussian_memLp_and_zero hV j).1
  rw [covariance_eval_multivariateGaussian hV i j, (gaussian_memLp_and_zero hV i).2,
    (gaussian_memLp_and_zero hV j).2] at hsub; simpa using hsub.symm
private lemma gaussian_noise_charFun_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k m : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} (h : IsNoisyICAModel P B z g x V)
    (L : Matrix (Fin m) (Fin k) ℝ) (s : Fin m → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ↑(s ⬝ᵥ (L *ᵥ g ω))) ∂P =
      Complex.exp (-↑(s ⬝ᵥ ((L * V * Lᵀ) *ᵥ s)) / 2) := by
  obtain ⟨-, -, -, hmg, -, -, -, -, hV, -⟩ := isNoisyICAModel_iff.mp h
  simp_rw [show ∀ ω, s ⬝ᵥ (L *ᵥ g ω) = (Lᵀ *ᵥ s) ⬝ᵥ g ω from
    fun _ ↦ by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]]
  have hm_d : Measurable (fun ω ↦ (Lᵀ *ᵥ s) ⬝ᵥ g ω) := by
    simp only [dotProduct]
    have : ∀ i, Measurable (fun ω ↦ g ω i) := fun i ↦ (measurable_pi_apply i).comp hmg; fun_prop
  have hcf := charFun_gaussianReal (μ := 0) (v := ((Lᵀ *ᵥ s) ⬝ᵥ (V *ᵥ (Lᵀ *ᵥ s))).toNNReal) 1
  rw [← h.map_dotProduct_noise (Lᵀ *ᵥ s), charFun_apply_real,
    integral_map hm_d.aemeasurable (by fun_prop)] at hcf
  rw [show (fun ω ↦ Complex.exp (Complex.I * ↑((Lᵀ *ᵥ s) ⬝ᵥ g ω))) =
      fun ω ↦ Complex.exp (↑(1 : ℝ) * ↑((Lᵀ *ᵥ s) ⬝ᵥ g ω) * Complex.I) from
    funext fun _ ↦ by simp [mul_comm], hcf, Real.coe_toNNReal _
      (by simpa using hV.dotProduct_mulVec_nonneg (Lᵀ *ᵥ s)), quad_transpose_mulVec]
  congr 1; push_cast; ring

section NonAdditivity
/-- On any centered multivariate Gaussian `g ~ multivariateGaussian 0 V` (`V.PosSemidef`),
`independenceScore` vanishes identically for every matrix `F` and frequency `t`. -/
theorem independenceScore_multivariateGaussian_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    let μ := (multivariateGaussian 0 V).map (WithLp.ofLp (p := 2) (V := Fin k → ℝ))
    independenceScore μ F t = 0 := by
  classical
  intro μ; have hm := WithLp.measurable_ofLp 2 (Fin k → ℝ)
  have hcf : ∀ v : Fin k → ℝ, ∫ w : EuclideanSpace ℝ (Fin k),
      Complex.exp (Complex.I * ↑(v ⬝ᵥ w.ofLp)) ∂(multivariateGaussian 0 V) =
        Complex.exp (-↑(v ⬝ᵥ (V *ᵥ v)) / 2) := fun v ↦ by
    have h1 := charFun_multivariateGaussian (μ := 0) hV (WithLp.toLp 2 v); rw [charFun_apply] at h1
    convert h1 using 1
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm])
    · simp [neg_div]
  have hj : icaJointCharFun μ F t = Complex.exp (-↑(t ⬝ᵥ ((F * V * Fᵀ) *ᵥ t)) / 2) := by
    rw [icaJointCharFun_map hm.aemeasurable]
    simp_rw [show ∀ w : EuclideanSpace ℝ (Fin k), t ⬝ᵥ (F *ᵥ w.ofLp) = (Fᵀ *ᵥ t) ⬝ᵥ w.ofLp from
      fun _ ↦ by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose],
      hcf (Fᵀ *ᵥ t), quad_transpose_mulVec]
  have hp : icaProdMarginalCharFun μ F t =
      Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag (F * V * Fᵀ)) *ᵥ t)) / 2) := by
    rw [icaProdMarginalCharFun_map hm.aemeasurable]
    have hterm : ∀ j : Fin k, ∫ w : EuclideanSpace ℝ (Fin k),
        Complex.exp (Complex.I * ↑(t j * (F *ᵥ w.ofLp) j)) ∂(multivariateGaussian 0 V) =
          Complex.exp (-↑((t j) ^ 2 * (F * V * Fᵀ) j j) / 2) := fun j ↦ by
      simp_rw [show ∀ w : EuclideanSpace ℝ (Fin k),
          t j * (F *ᵥ w.ofLp) j = (Fᵀ *ᵥ Pi.single j (t j)) ⬝ᵥ w.ofLp from fun _ ↦ by
        rw [show t j * (F *ᵥ _) j = Pi.single j (t j) ⬝ᵥ (F *ᵥ _) from by
            rw [single_dotProduct, mul_comm], Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose],
        hcf, quad_transpose_mulVec, single_dotProduct_mulVec_single]
    simp_rw [hterm, ← Complex.exp_sum]
    exact congrArg Complex.exp (diag_quad_eq_sum (F * V * Fᵀ) t).symm
  rw [independenceScore_def, gaussian_icaSecondMoment hV]; dsimp only
  rw [hj, hp, ← Complex.exp_add, ← Complex.exp_add, norm_eq_zero, sub_eq_zero]; congr 1; ring

/-- Multiplicative Gaussian-noise attenuation of `independenceScore`: under `IsNoisyICAModel`,
adding independent Gaussian noise `g ~ N(0, V)` to the noiseless signal `x₀ = B *ᵥ z` scales
`independenceScore` by `exp (-(tᵀ (F V Fᵀ) t + tᵀ diag(F V Fᵀ) t) / 2)`. -/
theorem IsNoisyICAModel.independenceScore_eq_exp_mul_noiseless {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} (h : IsNoisyICAModel P B z g x V)
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    let Ag := F * V * Fᵀ
    independenceScore (P.map x) F t =
      Real.exp (-(t ⬝ᵥ (Ag *ᵥ t) + t ⬝ᵥ (Matrix.diagonal (Matrix.diag Ag) *ᵥ t)) / 2) *
        independenceScore (P.map (fun ω ↦ B *ᵥ z ω)) F t := by
  classical
  intro Ag; obtain ⟨hP, hB, hmz, -, hind_z, hmem_z, hmean_z, hng, -, -, -, _⟩ :=
    isNoisyICAModel_iff.mp h
  have h0 : IsNoisyICAModel P B z (fun _ ↦ 0) (fun ω ↦ B *ᵥ z ω) 0 :=
    ⟨hP, hB, hmz, measurable_const, hind_z, hmem_z, hmean_z, hng, Matrix.PosSemidef.zero,
      by rw [show (fun _ : Ω ↦ WithLp.toLp 2 (0 : Fin k → ℝ)) = fun _ ↦ 0 from rfl,
          Measure.map_const, measure_univ, one_smul]
         exact Eq.symm (TauCeti.Probability.multivariateGaussian_zero_right 0),
      ProbabilityTheory.indepFun_const_right z (0 : Fin k → ℝ), fun _ ↦ by simp⟩
  obtain ⟨hj, hp⟩ := h.icaJointCharFun_and_prod_obs_eq F t
  obtain ⟨hj₀, hp₀⟩ := h0.icaJointCharFun_and_prod_obs_eq F t
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.diag_zero, Matrix.zero_mulVec,
    dotProduct_zero, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero, mul_one] at hj₀ hp₀
  have hdiag0 : t ⬝ᵥ (Matrix.diagonal (0 : Fin k → ℝ) *ᵥ t) = 0 := by simp
  rw [hdiag0, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero, mul_one] at hp₀
  rw [independenceScore_def, icaSecondMoment_map_id h.measurable_obs.aemeasurable,
    h.secondMoment_eq, independenceScore_def,
    icaSecondMoment_map_id h0.measurable_obs.aemeasurable, h0.secondMoment_eq]
  dsimp only; rw [hj, hp, hj₀, hp₀, add_zero]
  set Az := F * (B * Matrix.diagonal (icaSourceVar P z) * Bᵀ) * Fᵀ
  let c : ℂ := Complex.exp (-↑(t ⬝ᵥ (Ag *ᵥ t) + t ⬝ᵥ (Matrix.diagonal (Matrix.diag Ag) *ᵥ t)) / 2)
  set P₁ : ℂ := ∏ l, charFun (P.map (fun ω ↦ z ω l)) (((F * B)ᵀ *ᵥ t) l)
  set P₂ : ℂ := ∏ j, ∏ l, charFun (P.map (fun ω ↦ z ω l)) (t j * (F * B) j l)
  have h1 : P₁ * Complex.exp (-↑(t ⬝ᵥ (Ag *ᵥ t)) / 2) *
        Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag (Az + Ag)) *ᵥ t)) / 2) =
      c * (P₁ * Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Az) *ᵥ t)) / 2)) := by
    rw [diagonal_diag_add, mul_assoc P₁, ← Complex.exp_add, mul_left_comm c, ← Complex.exp_add]
    congr 2; simp only [Ag, Matrix.add_mulVec, dotProduct_add]; push_cast; ring
  have h2 : P₂ * Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Ag) *ᵥ t)) / 2) *
        Complex.exp (-↑(t ⬝ᵥ ((Az + Ag) *ᵥ t)) / 2) =
      c * (P₂ * Complex.exp (-↑(t ⬝ᵥ (Az *ᵥ t)) / 2)) := by
    rw [mul_assoc P₂, ← Complex.exp_add, mul_left_comm c, ← Complex.exp_add]
    congr 2; simp only [Ag, Matrix.add_mulVec, dotProduct_add]; push_cast; ring
  rw [show F * (B * Matrix.diagonal (icaSourceVar P z) * Bᵀ + V) * Fᵀ = Az + Ag by
    rw [Matrix.mul_add, Matrix.add_mul], show _ - _ = c * _ from by rw [h1, h2, mul_sub],
    norm_mul, Complex.norm_exp]; congr 2; simp [Ag]

/-- `independenceScore` fails contrast additivity on independent random vectors `X ⊥ Y`
(`X` Rademacher signal, `Y` standard Gaussian noise). -/
theorem exists_indep_independenceScore_map_add_ne :
    let P := noisyICAMeasure (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let X : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := noisyICASource
    let Y : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := noisyICANoise
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
    IndepFun X Y P ∧ (∃ t : Fin 2 → ℝ,
      independenceScore (P.map (fun ω ↦ X ω + Y ω)) F t ≠
        independenceScore (P.map X) F t + independenceScore (P.map Y) F t) := by
  intro P X Y F
  have hm1 := isNoisyICAModel_rademacher (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) isUnit_one
    Matrix.PosSemidef.one
  have hm0 := isNoisyICAModel_rademacher (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) isUnit_one
    Matrix.PosSemidef.zero
  obtain ⟨⟨t, ht_ne⟩, -⟩ := rademacher_shear_independenceScore_ne_zero
    (V := (0 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.zero
  refine ⟨hm1.2.2.2.2.2.2.2.2.2.2.1, t, ?_⟩
  have ht_ne0 : t ≠ 0 := fun h0 ↦ ht_ne <| by
    subst h0; have := (Measure.isProbabilityMeasure_map_iff hm0.measurable_obs.aemeasurable).mpr
      hm0.1; exact independenceScore_zero _ F
  have hX_map : P.map X = (noisyICAMeasure (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      0).map (noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [show P = noisyICAMeasure (fun _ ↦ TauCeti.Probability.rademacherMeasure) 1 from rfl,
      noisyICAMeasure_def, show X = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul,
      noisyICAMeasure_def, TauCeti.Probability.multivariateGaussian_zero_right, Measure.prod_dirac,
      Measure.map_map hm0.measurable_obs (by fun_prop),
      show noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ) ∘
          (fun z : Fin 2 → ℝ ↦ (z, (0 : EuclideanSpace ℝ (Fin 2)))) = id from
        funext fun _ ↦ funext fun _ ↦ by simp [noisyICAObs_apply], Measure.map_id]
  have hY_zero : independenceScore (P.map Y) F t = 0 := by
    rw [show P.map Y = (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (WithLp.ofLp (p := 2) (V := Fin 2 → ℝ)) from by
      rw [← hm1.2.2.2.2.2.2.2.2.2.1, show (fun ω ↦ WithLp.toLp 2 (noisyICANoise ω)) =
          WithLp.toLp 2 ∘ Y from rfl, Measure.map_map (WithLp.measurable_ofLp 2 _)
          ((WithLp.measurable_toLp 2 _).comp hm1.2.2.2.1)]; rfl]
    exact independenceScore_multivariateGaussian_eq_zero Matrix.PosSemidef.one F t
  have hatt := hm1.independenceScore_eq_exp_mul_noiseless F t; simp only [Matrix.one_mulVec] at hatt
  rw [show (fun ω ↦ X ω + Y ω) = noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ) by
    ext ω i; simp [X, Y, noisyICAObs_apply], hatt, hY_zero, add_zero]
  have hscoreX_pos : 0 < independenceScore (P.map X) F t :=
    lt_of_le_of_ne (independenceScore_nonneg _ F t) (by rw [hX_map]; exact Ne.symm ht_ne)
  have hFTt_ne : Fᵀ *ᵥ t ≠ 0 := fun hz ↦ ht_ne0 (by
    have hFT_det : IsUnit Fᵀ.det := by rw [Matrix.det_transpose, Matrix.det_fin_two]; simp [F]
    calc t = (Fᵀ)⁻¹ *ᵥ (Fᵀ *ᵥ t) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Fᵀ hFT_det, Matrix.one_mulVec]
      _ = 0 := by rw [hz, Matrix.mulVec_zero])
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hFTt_ne
  have hq1 : 0 < t ⬝ᵥ ((F * 1 * Fᵀ) *ᵥ t) := by
    rw [show t ⬝ᵥ ((F * 1 * Fᵀ) *ᵥ t) = (Fᵀ *ᵥ t) ⬝ᵥ (Fᵀ *ᵥ t) by
      rw [Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose], dotProduct]
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
  have hq2 : 0 ≤ t ⬝ᵥ (Matrix.diagonal (Matrix.diag (F * 1 * Fᵀ)) *ᵥ t) := by
    rw [dotProduct]; refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply]
    refine (mul_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (sq_nonneg (t i))).trans_eq (by ring)
    rw [Matrix.transpose_apply]; exact mul_self_nonneg (F i j)
  exact ne_of_lt (mul_lt_of_lt_one_left hscoreX_pos (Real.exp_lt_one_iff.mpr (by linarith)))
end NonAdditivity
section SequentialScore
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k ℓ : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
/-- Single-column rank-one pseudo-Euclidean projection on `IsNoisyICAModel`: projecting `x ω` along
`u = colNormalizeVec B j` and `v = seqDualVec C u` for `C = B * diagonal d * Bᵀ` (`∀ i, d i ≠ 0`)
isolates `z_j B_j` plus projected Gaussian noise. -/
theorem IsNoisyICAModel.seqColumnProj_obs_eq (h : IsNoisyICAModel P B z g x V)
    {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (j : Fin k) (ω : Ω) :
    let C := B * Matrix.diagonal d * Bᵀ; let u := colNormalizeVec B j
    Matrix.vecMulVec u (seqDualVec C u) *ᵥ x ω =
      z ω j • (fun i ↦ B i j) + Matrix.vecMulVec u (seqDualVec C u) *ᵥ g ω := by
  obtain ⟨-, hB, -, -, -, -, -, -, -, -, -, hx⟩ := isNoisyICAModel_iff.mp h
  dsimp only; rw [hx ω]; exact vecMulVec_colNormalizeVec_seqDualVec_mulVec hB hd j (z ω) (g ω)
/-- Residual pseudo-Euclidean projection on `IsNoisyICAModel` after extracting the first `ℓ`
columns (`ℓ ≤ k`): `(1 - U * Vrows) *ᵥ x ω` isolates `∑_{i ≥ ℓ} z_i B_i` plus projected Gaussian
noise. -/
theorem IsNoisyICAModel.seqResidualProj_obs_eq (h : IsNoisyICAModel P B z g x V)
    (hℓ : ℓ ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (ω : Ω) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i r ↦ colNormalizeVec B (Fin.castLE hℓ r) i
    let Vrows : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun r m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE hℓ r)) m
    (1 - U * Vrows) *ᵥ x ω =
      (∑ i : Fin k with ℓ ≤ i.val, z ω i • (fun m ↦ B m i)) + (1 - U * Vrows) *ᵥ g ω := by
  obtain ⟨-, hB, -, -, -, -, -, -, -, -, -, hx⟩ := isNoisyICAModel_iff.mp h
  dsimp only; rw [hx ω]; exact seqProjResidual_castLE_mulVec hℓ hB hd (z ω) (g ω)
/-- Signal vector of the `min(ℓ + 1, k)` scalar projections along direction `r : Fin k → ℝ` after
extracting the first `ℓ` columns of `B`: coordinate `a < ℓ` is `(z_a B_a) ⬝ᵥ r` and coordinate
`a = ℓ < k` is `(∑_{i ≥ ℓ} z_i B_i) ⬝ᵥ r`. -/
def seqProjectedSignal (hℓ : ℓ ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) (r z : Fin k → ℝ)
    (a : Fin (min (ℓ + 1) k)) : ℝ :=
  if ha : a.val < ℓ then
    z ⟨a.val, lt_of_lt_of_le ha hℓ⟩ * ((fun i ↦ B i ⟨a.val, lt_of_lt_of_le ha hℓ⟩) ⬝ᵥ r)
  else ∑ i : Fin k with ℓ ≤ i.val, z i * ((fun m ↦ B m i) ⬝ᵥ r)
theorem seqProjectedSignal_def (hℓ : ℓ ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) (r z : Fin k → ℝ)
    (a : Fin (min (ℓ + 1) k)) : seqProjectedSignal hℓ B r z a =
      if ha : a.val < ℓ then
        z ⟨a.val, lt_of_lt_of_le ha hℓ⟩ * ((fun i ↦ B i ⟨a.val, lt_of_lt_of_le ha hℓ⟩) ⬝ᵥ r)
      else ∑ i : Fin k with ℓ ≤ i.val, z i * ((fun m ↦ B m i) ⬝ᵥ r) := rfl
/-- Under `IsNoisyICAModel`, the `min(ℓ + 1, k)` coordinates of `seqProjectedSignal` depend on
pairwise disjoint subsets of the independent latent sources `{z_i}` and are therefore mutually
independent. -/
theorem IsNoisyICAModel.iIndepFun_seqProjectedSignal (h : IsNoisyICAModel P B z g x V)
    (hℓ : ℓ ≤ k) (r : Fin k → ℝ) :
    iIndepFun (fun a ω ↦ seqProjectedSignal hℓ B r (z ω) a) P := by
  obtain ⟨hP, -, hmz, -, hind_z, -⟩ := isNoisyICAModel_iff.mp h
  let S : Fin (min (ℓ + 1) k) → Finset (Fin k) := fun a ↦
    if ha : a.val < ℓ then {⟨a.val, lt_of_lt_of_le ha hℓ⟩}
    else Finset.univ.filter (fun i : Fin k ↦ ℓ ≤ i.val)
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun a b hab ↦ by
    change Disjoint (S a) (S b); rw [Finset.disjoint_left]; intro i hia hib
    have ha_lt := lt_of_lt_of_le a.isLt (Nat.min_le_left _ _)
    have hb_lt := lt_of_lt_of_le b.isLt (Nat.min_le_left _ _)
    by_cases ha : a.val < ℓ <;> by_cases hb : b.val < ℓ <;>
      simp only [S, ha, hb, ↓reduceDIte, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hia hib
    · exact hab (Fin.ext (congr_arg (Fin.val (n := k)) (hia.symm.trans hib)))
    · have := congrArg Fin.val hia; simp only at this; omega
    · have := congrArg Fin.val hib; simp only at this; omega
    · exact hab (Fin.ext (by omega))
  let φ : ∀ a : Fin (min (ℓ + 1) k), (S a → ℝ) → ℝ := fun a f ↦
    if ha : a.val < ℓ then
      f ⟨⟨a.val, lt_of_lt_of_le ha hℓ⟩, by simp [S, ha]⟩ *
        ((fun i ↦ B i ⟨a.val, lt_of_lt_of_le ha hℓ⟩) ⬝ᵥ r)
    else ∑ j : S a, f j * ((fun m ↦ B m j.1) ⬝ᵥ r)
  refine ((hind_z.finsets_comp (fun i ↦ ((measurable_pi_apply i).comp hmz).aemeasurable)
    S hdisj).comp φ fun a ↦ by
      dsimp only [φ]; split_ifs
      · exact (measurable_pi_apply _).mul_const _
      · exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul_const _).congr
    fun a ↦ ae_of_all P fun ω ↦ ?_
  dsimp only [Function.comp_apply, φ, seqProjectedSignal]; split_ifs with ha; · rfl
  · rw [Finset.univ_eq_attach, Finset.sum_attach (S a) (fun i ↦ z ω i * ((fun m ↦ B m i) ⬝ᵥ r))]
    simp only [S, ha, ↓reduceDIte]

/-- For any random vector `Y : Ω → Fin m → ℝ` with mutually independent mean-zero `L²` coordinates
(including `seqProjectedSignal` in the noiseless regime), `independenceScore (P.map Y) 1 t = 0` for
every frequency `t : Fin m → ℝ`. -/
theorem independenceScore_iIndepFun_eq_zero {m : ℕ}
    {Y : Ω → Fin m → ℝ} (hmY : Measurable Y) (hind : iIndepFun (fun a ω ↦ Y ω a) P)
    (hmem : ∀ a, MemLp (fun ω ↦ Y ω a) 2 P) (hmean : ∀ a, ∫ ω, Y ω a ∂P = 0)
    (t : Fin m → ℝ) : independenceScore (P.map Y) 1 t = 0 := by
  rw [independenceScore_def, icaSecondMoment_map_id hmY.aemeasurable,
    icaJointCharFun_map hmY.aemeasurable, icaProdMarginalCharFun_map hmY.aemeasurable]
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec,
    iIndepFun_icaSecondMoment_diag hind hmem hmean, iIndepFun_jointCharFun_eq_prod hmY hind t,
    sub_self, norm_zero]

section
variable (U : Matrix (Fin k) (Fin ℓ) ℝ) (Vrows : Matrix (Fin ℓ) (Fin k) ℝ)

/-- Observation-space sequential projection vector of length `min (ℓ + 1) k` along direction `r`
from running column/row estimates `(U, Vrows)`: coordinate `a < ℓ` is `(U(:,a) Vrows(a,:) x) ⬝ᵥ r`
and coordinate `a = ℓ < k` is `((I - U Vrows) x) ⬝ᵥ r`. -/
def seqProjectedObs (r x : Fin k → ℝ) (a : Fin (min (ℓ + 1) k)) : ℝ :=
  if ha : a.val < ℓ then
    ((Matrix.vecMulVec (fun i ↦ U i ⟨a.val, ha⟩) (Vrows ⟨a.val, ha⟩)) *ᵥ x) ⬝ᵥ r
  else ((1 - U * Vrows) *ᵥ x) ⬝ᵥ r
theorem seqProjectedObs_def (r x : Fin k → ℝ) :
    seqProjectedObs U Vrows r x = fun a : Fin (min (ℓ + 1) k) ↦ if ha : a.val < ℓ then
      ((Matrix.vecMulVec (fun i ↦ U i ⟨a.val, ha⟩) (Vrows ⟨a.val, ha⟩)) *ᵥ x) ⬝ᵥ r
    else ((1 - U * Vrows) *ᵥ x) ⬝ᵥ r := rfl
@[simp, grind =] theorem seqProjectedObs_apply (r x : Fin k → ℝ) (a : Fin (min (ℓ + 1) k)) :
    seqProjectedObs U Vrows r x a = if ha : a.val < ℓ then
      ((Matrix.vecMulVec (fun i ↦ U i ⟨a.val, ha⟩) (Vrows ⟨a.val, ha⟩)) *ᵥ x) ⬝ᵥ r
    else ((1 - U * Vrows) *ᵥ x) ⬝ᵥ r := rfl
/-- Linear projection matrix `L : Matrix (Fin (min (ℓ + 1) k)) (Fin k) ℝ` realizing
`seqProjectedObs U Vrows r x = L *ᵥ x`. -/
def seqProjMatrix (r : Fin k → ℝ) : Matrix (Fin (min (ℓ + 1) k)) (Fin k) ℝ := Matrix.of fun a j ↦
  if ha : a.val < ℓ then
    ((Matrix.vecMulVec (fun i ↦ U i ⟨a.val, ha⟩) (Vrows ⟨a.val, ha⟩))ᵀ *ᵥ r) j
  else ((1 - U * Vrows)ᵀ *ᵥ r) j
theorem seqProjMatrix_def (r : Fin k → ℝ) :
    seqProjMatrix U Vrows r = Matrix.of fun a j ↦ if ha : a.val < ℓ then
      ((Matrix.vecMulVec (fun i ↦ U i ⟨a.val, ha⟩) (Vrows ⟨a.val, ha⟩))ᵀ *ᵥ r) j
    else ((1 - U * Vrows)ᵀ *ᵥ r) j := rfl
/-- `seqProjectedObs U Vrows r` is the linear map `x ↦ seqProjMatrix U Vrows r *ᵥ x`. -/
theorem seqProjectedObs_eq_mulVec (r x : Fin k → ℝ) :
    seqProjectedObs U Vrows r x = seqProjMatrix U Vrows r *ᵥ x := by
  ext a; have hrow : ∀ A : Matrix (Fin k) (Fin k) ℝ, (A *ᵥ x) ⬝ᵥ r = (Aᵀ *ᵥ r) ⬝ᵥ x := fun A ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [seqProjectedObs_apply, Matrix.mulVec]; split_ifs with ha <;>
    exact (hrow _).trans (Finset.sum_congr rfl fun j _ ↦ by simp [seqProjMatrix, ha])
/-- Measurability of `ω ↦ seqProjectedObs U Vrows r (y ω)` when `y` is measurable. -/
theorem measurable_seqProjectedObs (r : Fin k → ℝ) {y : Ω → Fin k → ℝ} (hy : Measurable y) :
    Measurable (fun ω ↦ seqProjectedObs U Vrows r (y ω)) := by
  simp_rw [seqProjectedObs_eq_mulVec]; rw [measurable_pi_iff]; intro a
  simp only [Matrix.mulVec, dotProduct]
  have hyj : ∀ j, Measurable (fun ω ↦ y ω j) := fun j ↦ (measurable_pi_apply j).comp hy; fun_prop
/-- Every coordinate of `seqProjectedObs U Vrows r (y ·)` lies in `L²(P)` whenever all
coordinates of `y` lie in `L²(P)`. -/
theorem memLp_seqProjectedObs (r : Fin k → ℝ) {y : Ω → Fin k → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (a : Fin (min (ℓ + 1) k)) :
    MemLp (fun ω ↦ seqProjectedObs U Vrows r (y ω) a) 2 P := by
  simp_rw [seqProjectedObs_eq_mulVec, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul _
/-- Every coordinate of `seqProjectedObs U Vrows r (y ·)` has mean zero whenever all coordinates
of `y` are `L²(P)` and mean zero on a finite measure space. -/
theorem integral_seqProjectedObs [IsFiniteMeasure P] (r : Fin k → ℝ) {y : Ω → Fin k → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (hmean : ∀ i, ∫ ω, y ω i ∂P = 0)
    (a : Fin (min (ℓ + 1) k)) : ∫ ω, seqProjectedObs U Vrows r (y ω) a ∂P = 0 := by
  simp_rw [seqProjectedObs_eq_mulVec, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ((hmem i).integrable one_le_two).const_mul _]
  simp [integral_const_mul, hmean]
end

/-- Under `IsNoisyICAModel`, applying `seqProjectedObs` to `x ω = B *ᵥ z ω + g ω` with the
exact normalized columns `U` and pseudo-Euclidean dual rows `Vrows` splits additively into
`seqProjectedSignal` and projected Gaussian noise `seqProjMatrix U Vrows r *ᵥ g ω`. -/
theorem IsNoisyICAModel.seqProjectedObs_eq_signal_add_noise (h : IsNoisyICAModel P B z g x V)
    (hℓ : ℓ ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (r : Fin k → ℝ) (ω : Ω) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i a ↦ colNormalizeVec B (Fin.castLE hℓ a) i
    let Vrows : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun a m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE hℓ a)) m
    seqProjectedObs U Vrows r (x ω) =
      seqProjectedSignal hℓ B r (z ω) + seqProjectedObs U Vrows r (g ω) ∧
    seqProjectedObs U Vrows r (g ω) = seqProjMatrix U Vrows r *ᵥ g ω := by
  intro C U Vrows; refine ⟨funext fun a ↦ ?_, seqProjectedObs_eq_mulVec U Vrows r (g ω)⟩
  rw [Pi.add_apply, seqProjectedObs_apply, seqProjectedObs_apply, seqProjectedSignal_def]
  split_ifs with ha
  · have hcol := h.seqColumnProj_obs_eq hd ⟨a.val, lt_of_lt_of_le ha hℓ⟩ ω
    change ((Matrix.vecMulVec (colNormalizeVec B ⟨a.val, lt_of_lt_of_le ha hℓ⟩)
      (seqDualVec C (colNormalizeVec B ⟨a.val, lt_of_lt_of_le ha hℓ⟩))) *ᵥ x ω) ⬝ᵥ r = _
    rw [hcol, add_dotProduct, smul_dotProduct, smul_eq_mul]; rfl
  · have hres := h.seqResidualProj_obs_eq hℓ hd ω
    dsimp only at hres; rw [hres, add_dotProduct, sum_dotProduct]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul]

/-- Noisy sequential score cancellation: under `IsNoisyICAModel P B z g x V`, for arbitrary
positive semidefinite Gaussian noise `V.PosSemidef`, the `min(ℓ + 1, k)` coordinates of
`seqProjectedObs U Vrows r (x ω)` share correlated Gaussian noise and are generally dependent, yet
their second-moment-corrected `independenceScore` vanishes identically for every direction
`r : Fin k → ℝ` and every frequency `t : Fin (min (ℓ + 1) k) → ℝ`. -/
theorem IsNoisyICAModel.independenceScore_seqProjectedObs_eq_zero
    (h : IsNoisyICAModel P B z g x V) (hℓ : ℓ ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    (r : Fin k → ℝ) (t : Fin (min (ℓ + 1) k) → ℝ) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i a ↦ colNormalizeVec B (Fin.castLE hℓ a) i
    let Vrows : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun a m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE hℓ a)) m
    independenceScore (P.map (fun ω ↦ seqProjectedObs U Vrows r (x ω))) 1 t = 0 := by
  classical
  intro C U Vrows
  let Ssig : Ω → Fin (min (ℓ + 1) k) → ℝ := fun ω ↦ seqProjectedSignal hℓ B r (z ω)
  let L : Matrix (Fin (min (ℓ + 1) k)) (Fin k) ℝ := seqProjMatrix U Vrows r
  let Nnoise : Ω → Fin (min (ℓ + 1) k) → ℝ := fun ω ↦ seqProjectedObs U Vrows r (g ω)
  let Y : Ω → Fin (min (ℓ + 1) k) → ℝ := fun ω ↦ seqProjectedObs U Vrows r (x ω)
  obtain ⟨hP, -, hmz, hmg, -, hmem_z, hmean_z, -, hV, hmap_g, hind_zg, -⟩ :=
    isNoisyICAModel_iff.mp h
  have hS_fn : Measurable (seqProjectedSignal hℓ B r) := by
    rw [measurable_pi_iff]; intro a; dsimp only [seqProjectedSignal]; split_ifs
    · exact (measurable_pi_apply _).mul_const _
    · exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul_const _
  have hN_fn := measurable_seqProjectedObs (Ω := Fin k → ℝ) U Vrows r measurable_id
  have hm_S := hS_fn.comp hmz; have hm_N := hN_fn.comp hmg
  have hm_Y := measurable_seqProjectedObs U Vrows r h.measurable_obs
  have hind_S := h.iIndepFun_seqProjectedSignal hℓ r; have hind_SN := hind_zg.comp hS_fn hN_fn
  have hmem_S : ∀ a, MemLp (fun ω ↦ Ssig ω a) 2 P := fun a ↦ by
    dsimp only [Ssig, seqProjectedSignal]; split_ifs
    · exact (hmem_z _).mul_const _
    · exact memLp_finsetSum _ fun i _ ↦ (hmem_z i).mul_const _
  have hmean_S : ∀ a, ∫ ω, Ssig ω a ∂P = 0 := fun a ↦ by
    dsimp only [Ssig, seqProjectedSignal]; split_ifs
    · rw [integral_mul_const, hmean_z, zero_mul]
    · rw [integral_finsetSum _ fun i _ ↦ ((hmem_z i).integrable one_le_two).mul_const _]
      simp [integral_mul_const, hmean_z]
  have hm_gLp : Measurable (fun ω ↦ WithLp.toLp 2 (g ω)) := (WithLp.measurable_toLp 2 _).comp hmg
  have hS_g : icaSecondMoment P g = V := by
    rw [← icaSecondMoment_map_id hmg.aemeasurable, show P.map g = (multivariateGaussian 0 V).map
        (WithLp.ofLp (p := 2) (V := Fin k → ℝ)) by
      rw [← hmap_g, Measure.map_map (WithLp.measurable_ofLp 2 _) hm_gLp]; rfl,
      gaussian_icaSecondMoment hV]
  have hmem_g : ∀ i : Fin k, MemLp (fun ω ↦ g ω i) 2 P := fun i ↦
    (memLp_map_measure_iff (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ)
      i).measurable.aestronglyMeasurable hm_gLp.aemeasurable).mp
      (by rw [hmap_g]; exact (gaussian_memLp_and_zero hV i).1)
  have hmean_g : ∀ i : Fin k, ∫ ω, g ω i ∂P = 0 := fun i ↦ by
    have hi := integral_map (μ := P) hm_gLp.aemeasurable
      (f := fun w : EuclideanSpace ℝ (Fin k) ↦ w i)
      (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
    change ∫ w : EuclideanSpace ℝ (Fin k), w i ∂P.map (fun ω ↦ WithLp.toLp 2 (g ω)) =
      ∫ ω, g ω i ∂P at hi; rw [hmap_g] at hi; exact hi.symm.trans (gaussian_memLp_and_zero hV i).2
  have hN_eq : ∀ ω, Nnoise ω = L *ᵥ g ω := fun ω ↦ seqProjectedObs_eq_mulVec U Vrows r (g ω)
  have hY_eq : ∀ ω, Y ω = Ssig ω + Nnoise ω :=
    fun ω ↦ (h.seqProjectedObs_eq_signal_add_noise hℓ hd r ω).1
  set Ag := L * V * Lᵀ
  have hsec_add : icaSecondMoment P Y = icaSecondMoment P Ssig + Ag := by
    rw [show Y = fun ω ↦ Ssig ω + Nnoise ω from funext hY_eq,
      icaSecondMoment_add_of_indep (S := Ssig) (N := Nnoise) hind_SN hmem_S
        (memLp_seqProjectedObs U Vrows r hmem_g) hmean_S
        (integral_seqProjectedObs U Vrows r hmem_g hmean_g),
      show Nnoise = fun ω ↦ L *ᵥ g ω from funext hN_eq, icaSecondMoment_linear_eq L hmem_g, hS_g]
  have hcfN : ∀ s : Fin (min (ℓ + 1) k) → ℝ, ∫ ω, Complex.exp (Complex.I * ↑(s ⬝ᵥ Nnoise ω)) ∂P =
      Complex.exp (-↑(s ⬝ᵥ (Ag *ᵥ s)) / 2) := fun s ↦ by
    simp_rw [hN_eq]; exact gaussian_noise_charFun_eq h L s
  have hj_Y : icaJointCharFun (P.map Y) 1 t =
      (∫ ω, Complex.exp (Complex.I * ↑(t ⬝ᵥ Ssig ω)) ∂P) *
        Complex.exp (-↑(t ⬝ᵥ (Ag *ᵥ t)) / 2) := by
    rw [icaJointCharFun_map hm_Y.aemeasurable]; simp only [Matrix.one_mulVec]
    let f : (Fin (min (ℓ + 1) k) → ℝ) → ℂ := fun w ↦ Complex.exp (Complex.I * ↑(t ⬝ᵥ w))
    have hf : Continuous f := by fun_prop
    have hi := (hind_SN.comp hf.measurable hf.measurable).integral_fun_mul_eq_mul_integral
      (hf.measurable.comp hm_S).aestronglyMeasurable (hf.measurable.comp hm_N).aestronglyMeasurable
    change ∫ ω, f (Ssig ω) * f (Nnoise ω) ∂P = (∫ ω, f (Ssig ω) ∂P) * ∫ ω, f (Nnoise ω) ∂P at hi
    rw [show (fun ω ↦ Complex.exp (Complex.I * ↑(t ⬝ᵥ Y ω))) = fun ω ↦ f (Ssig ω) * f (Nnoise ω) by
      ext ω; simp only [f, hY_eq ω, dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add],
      hi, hcfN t]
  have hp_Y : icaProdMarginalCharFun (P.map Y) 1 t =
      (∏ a : Fin (min (ℓ + 1) k), ∫ ω, Complex.exp (Complex.I * ↑(t a * Ssig ω a)) ∂P) *
        Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Ag) *ᵥ t)) / 2) := by
    rw [icaProdMarginalCharFun_map hm_Y.aemeasurable]; simp only [Matrix.one_mulVec]
    have hterm : ∀ a : Fin (min (ℓ + 1) k), ∫ ω, Complex.exp (Complex.I * ↑(t a * Y ω a)) ∂P =
        (∫ ω, Complex.exp (Complex.I * ↑(t a * Ssig ω a)) ∂P) *
          Complex.exp (-↑((t a) ^ 2 * Ag a a) / 2) := fun a ↦ by
      let gc : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ↑(t a * s))
      have hgc : Continuous gc := by fun_prop
      have hi := ((hind_SN.comp (measurable_pi_apply a) (measurable_pi_apply a)).comp
        hgc.measurable hgc.measurable).integral_fun_mul_eq_mul_integral
        (hgc.measurable.comp ((measurable_pi_apply a).comp hm_S)).aestronglyMeasurable
        (hgc.measurable.comp ((measurable_pi_apply a).comp hm_N)).aestronglyMeasurable
      change ∫ ω, gc (Ssig ω a) * gc (Nnoise ω a) ∂P =
        (∫ ω, gc (Ssig ω a) ∂P) * ∫ ω, gc (Nnoise ω a) ∂P at hi
      rw [show (fun ω ↦ Complex.exp (Complex.I * ↑(t a * Y ω a))) =
          fun ω ↦ gc (Ssig ω a) * gc (Nnoise ω a) by
        ext ω; simp only [gc, hY_eq ω, Pi.add_apply, mul_add, Complex.ofReal_add, Complex.exp_add],
        hi, show (fun ω ↦ gc (Nnoise ω a)) =
          fun ω ↦ Complex.exp (Complex.I * ↑(Pi.single a (t a) ⬝ᵥ Nnoise ω)) from
          funext fun ω ↦ by dsimp only [gc]; rw [single_dotProduct, mul_comm],
        hcfN (Pi.single a (t a)), single_dotProduct_mulVec_single]
    rw [Finset.prod_congr rfl fun a _ ↦ hterm a, Finset.prod_mul_distrib, ← Complex.exp_sum,
      diag_quad_eq_sum Ag t]
  rw [independenceScore_def, icaSecondMoment_map_id hm_Y.aemeasurable, hsec_add]
  dsimp only; simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  rw [hj_Y, hp_Y, show (∫ ω, Complex.exp (Complex.I * ↑(t ⬝ᵥ Ssig ω)) ∂P) =
        ∏ a : Fin (min (ℓ + 1) k), ∫ ω, Complex.exp (Complex.I * ↑(t a * Ssig ω a)) ∂P from
      iIndepFun_jointCharFun_eq_prod hm_S hind_S t, diagonal_diag_add,
    iIndepFun_icaSecondMoment_diag hind_S hmem_S hmean_S, mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, norm_eq_zero, sub_eq_zero]
  congr 2; simp only [Matrix.add_mulVec, dotProduct_add]; push_cast; ring
/-- Under `IsNoisyICAModel`, the Gaussian-averaged sequential independence score vanishes
identically for arbitrary `V.PosSemidef` and every projection direction `r : Fin k → ℝ`. -/
theorem IsNoisyICAModel.expectedIndependenceScore_seqProjectedObs_eq_zero
    (h : IsNoisyICAModel P B z g x V) (hℓ : ℓ ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    (r : Fin k → ℝ) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i a ↦ colNormalizeVec B (Fin.castLE hℓ a) i
    let Vrows : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun a m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE hℓ a)) m
    expectedIndependenceScore (P.map (fun ω ↦ seqProjectedObs U Vrows r (x ω))) 1 = 0 := by
  intro C U Vrows; rw [expectedIndependenceScore_def]
  rw [show (fun w : EuclideanSpace ℝ (Fin (min (ℓ + 1) k)) ↦
      independenceScore (P.map (fun ω ↦ seqProjectedObs U Vrows r (x ω))) 1 w.ofLp) = fun _ ↦ 0 from
    funext fun w ↦ h.independenceScore_seqProjectedObs_eq_zero hℓ hd r w.ofLp, integral_zero]
section EmpiricalAlgorithm3
section
variable {κ : Type*} (U : Matrix (Fin k) (Fin ℓ) ℝ) (Vrows : Matrix (Fin ℓ) (Fin k) ℝ)
/-- Sample-wise sequential projection matrix `W ∈ ℝ^{|κ| × min(ℓ + 1, k)}` on data
`X : κ → Fin k → ℝ` along direction `r : Fin k → ℝ`. -/
def seqObsEmpiricalProj (X : κ → Fin k → ℝ) (r : Fin k → ℝ) : κ → Fin (min (ℓ + 1) k) → ℝ :=
  fun s ↦ seqProjectedObs U Vrows r (X s)
theorem seqObsEmpiricalProj_def (X : κ → Fin k → ℝ) (r : Fin k → ℝ) :
    seqObsEmpiricalProj U Vrows X r = fun s ↦ seqProjectedObs U Vrows r (X s) := rfl
section
variable [Fintype κ] [Nonempty κ] {M : ℕ} (X : κ → Fin k → ℝ) (T : Fin M → Fin k → ℝ)
/-- Vector of `M` Monte Carlo sequential independence scores `j ↦ Δ(W(T j))` at frequency
`(1, ..., 1)` for direction vectors `T : Fin M → Fin k → ℝ`. -/
noncomputable def seqObsEmpiricalScores : Fin M → ℝ := fun j ↦ independenceScore
  (TauCeti.Probability.empiricalMeasureOfFintype (seqObsEmpiricalProj U Vrows X (T j)) :
    Measure (Fin (min (ℓ + 1) k) → ℝ)) 1 (fun _ ↦ 1)
theorem seqObsEmpiricalScores_def : seqObsEmpiricalScores U Vrows X T = fun j ↦ independenceScore
    (TauCeti.Probability.empiricalMeasureOfFintype (seqObsEmpiricalProj U Vrows X (T j)) :
      Measure (Fin (min (ℓ + 1) k) → ℝ)) 1 (fun _ ↦ 1) := rfl
@[simp, grind =] theorem seqObsEmpiricalScores_apply (j : Fin M) :
    seqObsEmpiricalScores U Vrows X T j = independenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype (seqObsEmpiricalProj U Vrows X (T j)) :
        Measure (Fin (min (ℓ + 1) k) → ℝ)) 1 (fun _ ↦ 1) := rfl
/-- Every Monte Carlo sequential empirical score is nonnegative. -/
theorem seqObsEmpiricalScores_nonneg (j : Fin M) : 0 ≤ seqObsEmpiricalScores U Vrows X T j :=
  independenceScore_nonneg _ _ _
/-- Monte Carlo empirical mean of the `M` sequential independence scores. -/
noncomputable def seqObsEmpiricalScoreMean : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, seqObsEmpiricalScores U Vrows X T j
theorem seqObsEmpiricalScoreMean_def : seqObsEmpiricalScoreMean U Vrows X T =
    (M : ℝ)⁻¹ * ∑ j : Fin M, seqObsEmpiricalScores U Vrows X T j := rfl
/-- Monte Carlo empirical standard deviation of the `M` sequential independence scores. -/
noncomputable def seqObsEmpiricalScoreStd : ℝ := √((M : ℝ)⁻¹ * ∑ j : Fin M,
  (seqObsEmpiricalScores U Vrows X T j - seqObsEmpiricalScoreMean U Vrows X T) ^ 2)
theorem seqObsEmpiricalScoreStd_def : seqObsEmpiricalScoreStd U Vrows X T = √((M : ℝ)⁻¹ *
    ∑ j : Fin M, (seqObsEmpiricalScores U Vrows X T j -
      seqObsEmpiricalScoreMean U Vrows X T) ^ 2) := rfl
/-- The empirical mean sequential score is nonnegative. -/
theorem seqObsEmpiricalScoreMean_nonneg : 0 ≤ seqObsEmpiricalScoreMean U Vrows X T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun j _ ↦ seqObsEmpiricalScores_nonneg U Vrows X T j)
/-- The empirical sequential score standard deviation is nonnegative. -/
theorem seqObsEmpiricalScoreStd_nonneg : 0 ≤ seqObsEmpiricalScoreStd U Vrows X T :=
  Real.sqrt_nonneg _
end
end
/-- Counterexample showing that omitting the `1 / 2` factor in the Gaussian correction exponents
`exp (-β)` and `exp (-γ)` causes the population sequential score to be strictly positive on a
genuine `k = 2` noisy Rademacher ICA model with positive-definite correlated Gaussian noise `V`,
whereas the corrected `independenceScore` vanishes identically. -/
theorem seqProjectedObs_literal_line2411_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let P := noisyICAMeasure (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) V
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i a ↦ colNormalizeVec B (Fin.castLE (by decide : 1 ≤ 2) a) i
    let Vrows : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun a m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE (by decide : 1 ≤ 2) a)) m
    let r : Fin 2 → ℝ := ![1, 1]
    let Y : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
      fun ω ↦ seqProjectedObs U Vrows r (noisyICAObs B ω)
    let μY := P.map Y
    let t₁ : Fin 2 → ℝ := fun _ ↦ 1
    let S := icaSecondMoment μY id
    let β : ℝ := ∑ i : Fin 2, S i i
    let γ : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, S i j
    IsNoisyICAModel P B noisyICASource noisyICANoise (noisyICAObs B) V ∧ V.PosDef ∧
      independenceScore μY 1 t₁ = 0 ∧
      ‖icaJointCharFun μY 1 t₁ * Complex.exp (-↑β) -
        icaProdMarginalCharFun μY 1 t₁ * Complex.exp (-↑γ)‖ ≠ 0 := by
  intro V P B d C U Vrows r Y μY t₁ S β γ
  have hV_pd : V.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [V], fun x hx ↦ by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [show x 0 * (V 0 0 * x 0 + V 0 1 * x 1) + x 1 * (V 1 0 * x 0 + V 1 1 * x 1) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by simp [V]; ring]
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption); rw [h0]; positivity
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]⟩
  have hmodel := isNoisyICAModel_rademacher (B := B) isUnit_one hV_pd.posSemidef
  refine ⟨hmodel, hV_pd, hmodel.independenceScore_seqProjectedObs_eq_zero (by decide : 1 ≤ 2)
    (d := d) (fun _ ↦ one_ne_zero) r t₁, ?_⟩
  have hY_id : ∀ ω, Y ω = noisyICAObs B ω := fun ω ↦ by
    have hnorm0 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ B i 0)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [B, Fin.sum_univ_two]
    have hU0 : ∀ i : Fin 2, U i 0 = (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i := fun i ↦ by
      simp only [U, Matrix.of_apply, colNormalizeVec_apply, Fin.castLE_zero, hnorm0, inv_one,
        one_mul]; fin_cases i <;> simp [B]
    have hV0 : Vrows 0 = Pi.single 0 (1 : ℝ) := by
      have hs := seqDualVec_colNormalizeVec_eq (B := B) (d := d) isUnit_one (fun _ ↦ one_ne_zero) 0
      ext j; change seqDualVec C (colNormalizeVec B 0) j = _
      rw [congr_fun hs j, hnorm0, one_smul, Matrix.transpose_one, inv_one, Matrix.one_mulVec]
    have hUV : U * Vrows = Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single 0 (1 : ℝ)) := by
      ext i j; rw [Matrix.mul_apply, Fintype.sum_eq_single (0 : Fin 1)
        (fun x hx ↦ (hx (Fin.eq_zero x)).elim), Matrix.vecMulVec_apply, hU0 i, congr_fun hV0 j]
    ext a; fin_cases a
    · simp only [Y, seqProjectedObs_apply, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte,
        Fin.zero_eta, hV0, r, Matrix.vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hU0]
      simp [noisyICAObs_apply, B]
    · simp only [Y, seqProjectedObs_apply, hUV, r, Matrix.vecMulVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; simp [noisyICAObs_apply, B]
  have hY_obs : μY = P.map (noisyICAObs B) := Measure.map_congr (ae_of_all P hY_id)
  have hS_eq : S = Matrix.diagonal (icaSourceVar P noisyICASource) + V := by
    change icaSecondMoment μY id = _; rw [hY_obs,
      icaSecondMoment_map_id hmodel.measurable_obs.aemeasurable, hmodel.secondMoment_eq]
    dsimp only [B]; rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have hvar : ∀ i : Fin 2, icaSourceVar P noisyICASource i = 1 := fun i ↦ by
    rw [icaSourceVar_apply]
    have hsq := integral_map ((measurable_pi_apply i).comp hmodel.2.2.1).aemeasurable (μ := P)
      (f := fun s : ℝ ↦ s ^ 2) (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).aestronglyMeasurable
    change ∫ y : ℝ, y ^ 2 ∂(P.map (fun ω ↦ noisyICASource ω i)) = _ at hsq
    rw [map_noisyICASource_eval _ V i] at hsq; simpa using hsq.symm
  have hβ_eq : β = 6 := by
    simp only [β, hS_eq, Fin.sum_univ_two, Matrix.add_apply, Matrix.diagonal_apply_eq,
      hvar 0, hvar 1, V, Matrix.of_apply, ↓reduceIte]; norm_num
  have hγ_eq : γ = 8 := by
    simp only [γ, hS_eq, Fin.sum_univ_two, Matrix.add_apply, Matrix.diagonal_apply,
      hvar 0, hvar 1, V, Matrix.of_apply]; norm_num
  have hrad_c : ∀ j : Fin 2, charFun (P.map (fun ω ↦ noisyICASource ω j)) 1 = ↑(Real.cos 1) :=
    fun j ↦ by rw [map_noisyICASource_eval _ V j, TauCeti.Probability.charFun_rademacherMeasure]
  have hjoint_eq : icaJointCharFun μY 1 t₁ = ↑((Real.cos 1) ^ 2 * Real.exp (-3)) := by
    rw [hY_obs, (hmodel.icaJointCharFun_and_prod_obs_eq 1 t₁).1]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Fin.prod_univ_two]
    rw [show t₁ ⬝ᵥ (V *ᵥ t₁) = 6 by
        simp [t₁, V, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num,
      show (Bᵀ *ᵥ t₁) 0 = 1 by simp [B, t₁], show (Bᵀ *ᵥ t₁) 1 = 1 by simp [B, t₁],
      hrad_c 0, hrad_c 1, show (-↑(6 : ℝ) / 2 : ℂ) = ↑(-3 : ℝ) by push_cast; ring,
      ← Complex.ofReal_exp]; push_cast; ring
  have hprod_eq : icaProdMarginalCharFun μY 1 t₁ = ↑((Real.cos 1) ^ 2 * Real.exp (-2)) := by
    rw [hY_obs, (hmodel.icaJointCharFun_and_prod_obs_eq 1 t₁).2]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Fin.prod_univ_two]
    have hc : ∀ i : Fin 2, charFun (P.map (fun ω ↦ noisyICASource ω i)) 0 = 1 := fun i ↦ by
      rw [map_noisyICASource_eval _ V i, charFun_zero, probReal_univ, Complex.ofReal_one]
    rw [show t₁ ⬝ᵥ (Matrix.diagonal (Matrix.diag V) *ᵥ t₁) = 4 by
        simp [t₁, V, dotProduct, Matrix.mulVec_diagonal]; norm_num,
      show t₁ 0 * B 0 0 = 1 by simp [t₁, B], show t₁ 0 * B 0 1 = 0 by simp [t₁, B],
      show t₁ 1 * B 1 0 = 0 by simp [t₁, B], show t₁ 1 * B 1 1 = 1 by simp [t₁, B],
      hrad_c 0, hrad_c 1, hc 0, hc 1, show (-↑(4 : ℝ) / 2 : ℂ) = ↑(-2 : ℝ) by push_cast; ring,
      ← Complex.ofReal_exp]; push_cast; ring
  rw [hjoint_eq, hprod_eq, hβ_eq, hγ_eq]; intro hzero_abs
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hre := congrArg Complex.re (norm_eq_zero.mp hzero_abs)
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re, Complex.zero_re] at hre
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at hre; norm_num at hre
  nlinarith [sq_pos_of_pos hcos_pos, Real.exp_lt_exp.mpr (by norm_num : (-10 : ℝ) < -9)]

end EmpiricalAlgorithm3
end SequentialScore
end Papers.arxiv_2401_08468
