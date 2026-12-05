module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julianne Chung, Scot M. Miller, Malena
   Sabate Landman, Arvind K. Saibaba, "Efficient hyperparameter estimation in Bayesian inverse
   problems using sample average approximation", arXiv:2412.02773,
   https://arxiv.org/abs/2412.02773v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_02773.Lanczos
public import Papers.arxiv_2412_02773.LogQuadratureError
public import Papers.arxiv_2412_02773.MarginalPosterior
public import Papers.arxiv_2412_02773.MaternAndAppendix
public import Papers.arxiv_2412_02773.PreconditionerGradient
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Sample Average Approximation, Concentration, and Algorithm 3 for Marginal MAP Estimation

Formalization of Sections 3.1, 3.2 (including Proposition 1 under the repaired Frobenius norm),
3.4–3.5 (Algorithm 3), and Section 4 of Chung–Miller–Sabaté Landman–Saibaba (`arXiv:2412.02773`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stochastic reformulation and SAA objective (Section 3.1)**: `trace_cfc_log_eq_log_det`,
   unbiasedness `integral_quadForm_cfc_log_eq_log_det` for isotropic, Rademacher, and Gaussian
   probes, stochastic optimization equivalence, `saaMCObjective`, and
   `integral_saaMCObjective_eq`.
2. **Preconditioned estimator and congruence (Section 3.2)**: `log_det_eq_log_det_precond_sub`,
   `saaPrecObjective`, `integral_saaPrecLogDet_eq`, `integral_saaPrecObjective_eq`, and
   exact Rademacher variance `variance_precondLogDet_rademacher` via `Matrix.Norms.Frobenius`.
3. **Repaired positive Proposition 1 (Section 3.2)**: sharp multi-sample Rademacher Hutchinson
   tail bound `measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher_sharp`, diagonal
   exactness `hutchinsonSampleEst_eq_trace_ae_of_offDiagPart_eq_zero`, and high-probability
   error guarantees `proposition1_exact_log_rademacher` and `proposition1_slq_rademacher`.
4. **Algorithm 3 and finite-grid SAA stability (Sections 3.1, 3.4–3.5)**:
   `saaPrecObjectiveLanczos`, `saaObjAndGradAlg3`, deterministic and probabilistic objective error
   bounds, lucky-breakdown coincidence, and finite-grid optimal-value stability via
   `ProbabilityTheory.saaOptimalValue`.
5. **End-to-end Section 4 Matérn inverse problem witness**: concrete non-diagonal `Fin 2` Matérn
   problem jointly satisfying prior/marginal SPD, preconditioner factorization, log-determinant,
   objective/gradient unbiasedness, and SLQ sample-complexity bounds.
-/

public section

namespace Papers.arxiv_2412_02773

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

/-! ### 1. Section 3.1: Trace Log-Determinant, Unbiasedness, and `saaMCObjective` -/

section Section31

private lemma rademacher_pairwise_isotropic_saa {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {w : ι → Ω → ℝ} (hindep : iIndepFun w P)
    (hw : ∀ i, HasLaw (w i) TauCeti.Probability.rademacherMeasure P) :
    (∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P) ∧
      ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0 := by
  have hint1 : ∀ i, Integrable (w i) P := fun i ↦
    (hw i).integrable_comp (TauCeti.Probability.integrable_rademacherMeasure id)
  have hmean0 : ∀ i, ∫ ω, w i ω ∂P = 0 := fun i ↦ by
    rw [(hw i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa only [Function.comp_def, sq] using
        (hw i).integrable_comp (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
    · exact (hindep.indepFun hij).integrable_mul (hint1 i) (hint1 j)
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsq : ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ w i) ω ∂P = 1 := by
        rw [(hw i).integral_comp (by fun_prop),
          TauCeti.Probability.integral_pow_rademacherMeasure 2]; simp
      simpa only [Function.comp_def, sq] using hsq
    · simp only [hij, ↓reduceIte]
      rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral
        (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable, hmean0 i, zero_mul]

private lemma gaussian_pairwise_isotropic_saa {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {w : ι → Ω → ℝ} (hindep : iIndepFun w P)
    (hw : ∀ i, HasLaw (w i) (gaussianReal 0 1) P) :
    (∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P) ∧
      ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : ∀ i, HasSubgaussianMGF (w i) 1 P := fun i ↦
    hasSubgaussianMGF_of_hasLaw_gaussianReal (hw i)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa only [sq] using ((hsub i).memLp 2).integrable_sq
    · exact (hindep.indepFun hij).integrable_mul (hsub i).integrable (hsub j).integrable
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hind1 : iIndepFun (fun _ : Fin 1 ↦ w i) P :=
        hindep.precomp (g := fun _ : Fin 1 ↦ i) fun a b _ ↦ Subsingleton.elim a b
      simpa [hutchinsonEst_def, quadForm_def, sq] using
        integral_hutchinsonEst_eq_trace_gaussian (1 : Matrix (Fin 1) (Fin 1) ℝ) hind1 fun _ ↦ hw i
    · simp only [hij, ↓reduceIte]
      rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral
        (hsub i).integrable.aestronglyMeasurable (hsub j).integrable.aestronglyMeasurable,
        (hsub i).integral_eq_zero, zero_mul]

private lemma integrable_finset_sum_saa {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_saa {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    (∫ ω, ∑ a ∈ s, f a ω ∂P) = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω from
        funext fun _ ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_saa s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma quadForm_eq_double_sum_saa {m : Type*} [Fintype m] (B : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ (B *ᵥ v) = ∑ i : m, ∑ j : m, B i j * (v i * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_quadForm_saa {m Ω : Type*} [Fintype m] [MeasurableSpace Ω]
    {P : Measure Ω} (B : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P) :
    Integrable (fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω)) P := by
  simp_rw [quadForm_eq_double_sum_saa]
  exact integrable_finset_sum_saa Finset.univ fun i _ ↦
    integrable_finset_sum_saa Finset.univ fun j _ ↦ (hint i j).const_mul (B i j)

private lemma integral_quadForm_eq_trace_isotropic_saa {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} (B : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P)
    (hiso : ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω) ∂P = B.trace := by
  simp_rw [quadForm_eq_double_sum_saa]
  rw [integral_finset_sum_saa Finset.univ fun i _ ↦
    integrable_finset_sum_saa Finset.univ fun j _ ↦ (hint i j).const_mul (B i j)]
  have hrow : ∀ i : m, (∫ ω, ∑ j : m, B i j * (w i ω * w j ω) ∂P) = B i i := fun i ↦ by
    rw [integral_finset_sum_saa Finset.univ fun j _ ↦ (hint i j).const_mul (B i j)]
    have hterm : ∀ j : m, ∫ ω, B i j * (w i ω * w j ω) ∂P = if i = j then B i j else 0 :=
      fun j ↦ by rw [integral_const_mul, hiso i j]; split_ifs <;> ring
    simp [hterm]
  simp [hrow, Matrix.trace, Matrix.diag]

/-- Equivalence between quadratic forms `vᵀ B v` and `ProbabilityTheory.quadForm`. -/
theorem dotProduct_mulVec_eq_quadForm {m Ω : Type*} [Fintype m] (B : Matrix m m ℝ)
    (w : m → Ω → ℝ) (ω : Ω) :
    (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω) = quadForm B w ω := by
  rw [quadForm_eq_double_sum_saa, quadForm_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Log-determinant trace identity** (`arXiv.tex:127`, eq. `eq:logdet`): for real symmetric
positive-definite `Ψ`, `tr(log Ψ) = log det Ψ`. -/
theorem trace_cfc_log_eq_log_det {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ : Matrix m m ℝ} (hΨ : Ψ.PosDef) : (cfc Real.log Ψ).trace = Real.log Ψ.det := by
  rw [hΨ.isHermitian.trace_cfc Real.log, hΨ.isHermitian.det_eq_prod_eigenvalues]
  exact (Real.log_prod fun i _ ↦ (hΨ.eigenvalues_pos i).ne').symm

/-- **Unbiasedness of `wᵀ log(Ψ) w` for isotropic probing vectors** (`arXiv.tex:129-130`). -/
theorem integral_quadForm_cfc_log_eq_log_det {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ : Matrix m m ℝ} (hΨ : Ψ.PosDef) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P)
    (hiso : ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, (fun i ↦ w i ω) ⬝ᵥ (cfc Real.log Ψ *ᵥ fun j ↦ w j ω) ∂P = Real.log Ψ.det := by
  rw [integral_quadForm_eq_trace_isotropic_saa _ hint hiso, trace_cfc_log_eq_log_det hΨ]

/-- **Unbiasedness of `wᵀ log(Ψ) w` for Rademacher probing vectors** (`arXiv.tex:130, 137`). -/
theorem integral_quadForm_cfc_log_eq_log_det_rademacher {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ : Matrix m m ℝ} (hΨ : Ψ.PosDef) {w : m → Ω → ℝ}
    (hindep : iIndepFun w P) (hw : ∀ i, HasLaw (w i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, (fun i ↦ w i ω) ⬝ᵥ (cfc Real.log Ψ *ᵥ fun j ↦ w j ω) ∂P = Real.log Ψ.det := by
  simp_rw [dotProduct_mulVec_eq_quadForm, ← hutchinsonEst_def]
  rw [integral_hutchinsonEst_eq_trace_rademacher _ hindep hw, trace_cfc_log_eq_log_det hΨ]

/-- **Unbiasedness of `wᵀ log(Ψ) w` for Gaussian probing vectors** (`arXiv.tex:130, 137`). -/
theorem integral_quadForm_cfc_log_eq_log_det_gaussian {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ : Matrix m m ℝ} (hΨ : Ψ.PosDef) {w : m → Ω → ℝ}
    (hindep : iIndepFun w P) (hw : ∀ i, HasLaw (w i) (gaussianReal 0 1) P) :
    ∫ ω, (fun i ↦ w i ω) ⬝ᵥ (cfc Real.log Ψ *ᵥ fun j ↦ w j ω) ∂P = Real.log Ψ.det := by
  simp_rw [dotProduct_mulVec_eq_quadForm, ← hutchinsonEst_def]
  rw [integral_hutchinsonEst_eq_trace_gaussian _ hindep hw, trace_cfc_log_eq_log_det hΨ]

/-- **Stochastic optimization reformulation** (`arXiv.tex:133`, eq. `eqn:stochopt`). -/
theorem stochastic_optimization_eq_marginalMAPObjective {m n Ω : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [MeasurableSpace Ω] {P : Measure Ω} (πHyp : ℝ) (A : Matrix m n ℝ)
    (μ : n → ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (d : m → ℝ) {w : m → Ω → ℝ} (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P)
    (hiso : ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0) :
    let Ψ := marginalCovariance A Q R;
    -Real.log πHyp + (1 / 2 : ℝ) * ∫ ω, (fun i ↦ w i ω) ⬝ᵥ (cfc Real.log Ψ *ᵥ fun j ↦ w j ω) ∂P +
        (1 / 2 : ℝ) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d) = marginalMAPObjective πHyp A μ Q R d := by
  dsimp only
  rw [integral_quadForm_cfc_log_eq_log_det (posDef_marginalCovariance hQ hR) hint hiso,
    marginalMAPObjective_apply]

/-- Monte Carlo SAA objective `F̂_mc` (`arXiv.tex:139`, eq. `eq:MCobjfun`). -/
noncomputable def saaMCObjective {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {n_mc : ℕ}
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ)
    (w : Fin n_mc → m → ℝ) : ℝ :=
  let Ψ := marginalCovariance A Q R;
  -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log Ψ *ᵥ w t)) +
    (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d)

/-- Unapplied definition of `saaMCObjective`. -/
theorem saaMCObjective_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {n_mc : ℕ}
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) :
    saaMCObjective πHyp A μ Q R d = fun w : Fin n_mc → m → ℝ ↦
      -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (marginalCovariance A Q R) *ᵥ w t)) +
        (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d) := by rfl

/-- Applied unfolding of `saaMCObjective`. -/
@[simp, grind =]
theorem saaMCObjective_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {n_mc : ℕ}
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : m → ℝ) (w : Fin n_mc → m → ℝ) :
    saaMCObjective πHyp A μ Q R d w =
      -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (marginalCovariance A Q R) *ᵥ w t)) +
        (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d) := by rfl

/-- **Unbiasedness of `saaMCObjective`** for isotropic probing vectors (`arXiv.tex:139`). -/
theorem integral_saaMCObjective_eq {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ} (hn : 0 < n_mc)
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (d : m → ℝ) {w : Fin n_mc → m → Ω → ℝ}
    (hint : ∀ t i j, Integrable (fun ω ↦ w t i ω * w t j ω) P)
    (hiso : ∀ t i j, ∫ ω, w t i ω * w t j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, saaMCObjective πHyp A μ Q R d (fun t i ↦ w t i ω) ∂P =
      marginalMAPObjective πHyp A μ Q R d := by
  set Ψ := marginalCovariance A Q R
  have hΨ : Ψ.PosDef := posDef_marginalCovariance hQ hR
  set q : Fin n_mc → Ω → ℝ := fun t ω ↦
    (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log Ψ *ᵥ fun j ↦ w t j ω)
  have hq_int : ∀ t : Fin n_mc, Integrable (q t) P := fun t ↦ integrable_quadForm_saa _ (hint t)
  have hsum_int : Integrable (fun ω ↦ ∑ t : Fin n_mc, q t ω) P :=
    integrable_finset_sum_saa Finset.univ fun t _ ↦ hq_int t
  have hleft_int : Integrable
      (fun ω ↦ -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω) P :=
    (integrable_const _).add (hsum_int.const_mul _)
  simp only [saaMCObjective_apply]
  change (∫ ω, (-Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω) +
      (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d) ∂P) = _
  rw [integral_add hleft_int (integrable_const _),
    integral_add (integrable_const _) (hsum_int.const_mul _),
    integral_const_mul, integral_finset_sum_saa Finset.univ fun t _ ↦ hq_int t]
  have hq_eq : ∀ t : Fin n_mc, ∫ ω, q t ω ∂P = Real.log Ψ.det := fun t ↦
    integral_quadForm_cfc_log_eq_log_det hΨ (hint t) (hiso t)
  simp only [integral_const, probReal_univ, one_smul, hq_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, marginalMAPObjective_apply]
  dsimp only [Ψ]; field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- **Unbiasedness of `saaMCObjective`** for independent Rademacher probing vectors. -/
theorem integral_saaMCObjective_rademacher_eq {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ}
    (hn : 0 < n_mc) (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (d : m → ℝ)
    {w : Fin n_mc → m → Ω → ℝ} (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, saaMCObjective πHyp A μ Q R d (fun t i ↦ w t i ω) ∂P =
      marginalMAPObjective πHyp A μ Q R d :=
  integral_saaMCObjective_eq hn πHyp A μ hQ hR d
    (fun t ↦ (rademacher_pairwise_isotropic_saa (hindep t) (hw t)).1)
    (fun t ↦ (rademacher_pairwise_isotropic_saa (hindep t) (hw t)).2)

/-- **Unbiasedness of `saaMCObjective`** for independent standard Gaussian probing vectors. -/
theorem integral_saaMCObjective_gaussian_eq {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ}
    (hn : 0 < n_mc) (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (d : m → ℝ)
    {w : Fin n_mc → m → Ω → ℝ} (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) (gaussianReal 0 1) P) :
    ∫ ω, saaMCObjective πHyp A μ Q R d (fun t i ↦ w t i ω) ∂P =
      marginalMAPObjective πHyp A μ Q R d :=
  integral_saaMCObjective_eq hn πHyp A μ hQ hR d
    (fun t ↦ (gaussian_pairwise_isotropic_saa (hindep t) (hw t)).1)
    (fun t ↦ (gaussian_pairwise_isotropic_saa (hindep t) (hw t)).2)

end Section31

/-! ### 2. Section 3.2: Congruence and Preconditioned SAA Estimator -/

section Section32

/-- **Congruence log-determinant identity** (`arXiv.tex:152`): for positive-definite `Ψ` and
nonsingular `G`, `log det Ψ = log det(G Ψ Gᵀ) - 2 log |det G|`. -/
theorem log_det_eq_log_det_precond_sub {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det) :
    Real.log Ψ.det = Real.log (G * Ψ * Gᵀ).det - 2 * Real.log |G.det| := by
  have hGabs_sq : 0 < |G.det| ^ 2 :=
    sq_pos_of_ne_zero (abs_ne_zero.mpr (isUnit_iff_ne_zero.mp hG))
  have hdet : (G * Ψ * Gᵀ).det = |G.det| ^ 2 * Ψ.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq_abs]; ring
  rw [hdet, Real.log_mul hGabs_sq.ne' hΨ.det_pos.ne', Real.log_pow]; push_cast; ring

/-- Preconditioned SAA objective `F̂_prec` (`arXiv.tex:158`, eq. `eq:MCobjfun2`). -/
noncomputable def saaPrecObjective {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {n_mc : ℕ} (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R G : Matrix m m ℝ)
    (d : m → ℝ) (w : Fin n_mc → m → ℝ) : ℝ :=
  let Ψ := marginalCovariance A Q R;
  -Real.log πHyp +
    (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ w t)) -
    Real.log |G.det| + (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d)

/-- Unapplied definition of `saaPrecObjective`. -/
theorem saaPrecObjective_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {n_mc : ℕ}
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R G : Matrix m m ℝ)
    (d : m → ℝ) :
    saaPrecObjective πHyp A μ Q R G d = fun w : Fin n_mc → m → ℝ ↦
      -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (G * marginalCovariance A Q R * Gᵀ) *ᵥ w t)) -
        Real.log |G.det| +
        (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d) := by rfl

/-- Applied unfolding of `saaPrecObjective`. -/
@[simp, grind =]
theorem saaPrecObjective_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {n_mc : ℕ}
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R G : Matrix m m ℝ)
    (d : m → ℝ) (w : Fin n_mc → m → ℝ) :
    saaPrecObjective πHyp A μ Q R G d w =
      -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (G * marginalCovariance A Q R * Gᵀ) *ᵥ w t)) -
        Real.log |G.det| +
        (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d) := by rfl

/-- **Unbiasedness of the preconditioned log-determinant estimator** (`arXiv.tex:161`). -/
theorem integral_saaPrecLogDet_eq {m Ω : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace Ω]
    {P : Measure Ω} {n_mc : ℕ} (hn : 0 < n_mc) {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef)
    (hG : IsUnit G.det) {w : Fin n_mc → m → Ω → ℝ}
    (hint : ∀ t i j, Integrable (fun ω ↦ w t i ω * w t j ω) P)
    (hiso : ∀ t i j, ∫ ω, w t i ω * w t j ω ∂P = if i = j then 1 else 0) :
    (∫ ω, (1 / (n_mc : ℝ)) * ∑ t : Fin n_mc,
        (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω) ∂P) -
      2 * Real.log |G.det| = Real.log Ψ.det := by
  have hΨG : (G * Ψ * Gᵀ).PosDef := posDef_precondSymm hΨ hG
  set q : Fin n_mc → Ω → ℝ := fun t ω ↦
    (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω)
  have hq_int : ∀ t : Fin n_mc, Integrable (q t) P := fun t ↦ integrable_quadForm_saa _ (hint t)
  rw [integral_const_mul, integral_finset_sum_saa Finset.univ fun t _ ↦ hq_int t]
  have hq_eq : ∀ t : Fin n_mc, ∫ ω, q t ω ∂P = Real.log (G * Ψ * Gᵀ).det := fun t ↦
    integral_quadForm_cfc_log_eq_log_det hΨG (hint t) (hiso t)
  simp only [hq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul,
    log_det_eq_log_det_precond_sub hΨ hG]

/-- Unbiasedness of the preconditioned log-determinant estimator for Rademacher probes. -/
theorem integral_saaPrecLogDet_rademacher_eq {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {n_mc : ℕ} (hn : 0 < n_mc) {Ψ G : Matrix m m ℝ}
    (hΨ : Ψ.PosDef) (hG : IsUnit G.det) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P) :
    (∫ ω, (1 / (n_mc : ℝ)) * ∑ t : Fin n_mc,
        (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω) ∂P) -
      2 * Real.log |G.det| = Real.log Ψ.det :=
  integral_saaPrecLogDet_eq hn hΨ hG
    (fun t ↦ (rademacher_pairwise_isotropic_saa (hindep t) (hw t)).1)
    (fun t ↦ (rademacher_pairwise_isotropic_saa (hindep t) (hw t)).2)

/-- Unbiasedness of the preconditioned log-determinant estimator for Gaussian probes. -/
theorem integral_saaPrecLogDet_gaussian_eq {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {n_mc : ℕ} (hn : 0 < n_mc) {Ψ G : Matrix m m ℝ}
    (hΨ : Ψ.PosDef) (hG : IsUnit G.det) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) (gaussianReal 0 1) P) :
    (∫ ω, (1 / (n_mc : ℝ)) * ∑ t : Fin n_mc,
        (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω) ∂P) -
      2 * Real.log |G.det| = Real.log Ψ.det :=
  integral_saaPrecLogDet_eq hn hΨ hG
    (fun t ↦ (gaussian_pairwise_isotropic_saa (hindep t) (hw t)).1)
    (fun t ↦ (gaussian_pairwise_isotropic_saa (hindep t) (hw t)).2)

/-- **Unbiasedness of `saaPrecObjective`** for isotropic probing vectors (`arXiv.tex:158-161`). -/
theorem integral_saaPrecObjective_eq {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ} (hn : 0 < n_mc)
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ} {R G : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hG : IsUnit G.det) (d : m → ℝ)
    {w : Fin n_mc → m → Ω → ℝ} (hint : ∀ t i j, Integrable (fun ω ↦ w t i ω * w t j ω) P)
    (hiso : ∀ t i j, ∫ ω, w t i ω * w t j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω) ∂P =
      marginalMAPObjective πHyp A μ Q R d := by
  set Ψ := marginalCovariance A Q R
  have hΨ : Ψ.PosDef := posDef_marginalCovariance hQ hR
  set q : Fin n_mc → Ω → ℝ := fun t ω ↦
    (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω)
  have hsum_int : Integrable (fun ω ↦ ∑ t : Fin n_mc, q t ω) P :=
    integrable_finset_sum_saa Finset.univ fun t _ ↦ integrable_quadForm_saa _ (hint t)
  have h12_int : Integrable
      (fun ω ↦ -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω) P :=
    (integrable_const _).add (hsum_int.const_mul _)
  have h123_int : Integrable
      (fun ω ↦ -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω -
        Real.log |G.det|) P := h12_int.sub (integrable_const _)
  have hsum_eq : (∫ ω, (1 / (n_mc : ℝ)) * ∑ t : Fin n_mc, q t ω ∂P) =
      2 * Real.log |G.det| + Real.log Ψ.det := by
    linarith [integral_saaPrecLogDet_eq hn hΨ hG hint hiso]
  simp only [saaPrecObjective_apply]
  change (∫ ω, (-Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω -
      Real.log |G.det|) + (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d) ∂P) = _
  rw [integral_add h123_int (integrable_const _), integral_sub h12_int (integrable_const _),
    integral_add (integrable_const _) (hsum_int.const_mul _)]
  have hhalf : (∫ ω, (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω ∂P) =
      Real.log |G.det| + (1 / 2) * Real.log Ψ.det := by
    rw [show (fun ω ↦ (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω) =
        fun ω ↦ (1 / 2 : ℝ) * ((1 / (n_mc : ℝ)) * ∑ t : Fin n_mc, q t ω) from
      funext fun _ ↦ by ring, integral_const_mul, hsum_eq]; ring
  rw [hhalf]
  simp only [integral_const, probReal_univ, one_smul, marginalMAPObjective_apply]; ring

/-- Unbiasedness of `saaPrecObjective` for independent Rademacher probing vectors. -/
theorem integral_saaPrecObjective_rademacher_eq {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ}
    (hn : 0 < n_mc) (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ}
    {R G : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hG : IsUnit G.det) (d : m → ℝ)
    {w : Fin n_mc → m → Ω → ℝ} (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω) ∂P =
      marginalMAPObjective πHyp A μ Q R d :=
  integral_saaPrecObjective_eq hn πHyp A μ hQ hR hG d
    (fun t ↦ (rademacher_pairwise_isotropic_saa (hindep t) (hw t)).1)
    (fun t ↦ (rademacher_pairwise_isotropic_saa (hindep t) (hw t)).2)

/-- Unbiasedness of `saaPrecObjective` for independent standard Gaussian probing vectors. -/
theorem integral_saaPrecObjective_gaussian_eq {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ}
    (hn : 0 < n_mc) (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ}
    {R G : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hG : IsUnit G.det) (d : m → ℝ)
    {w : Fin n_mc → m → Ω → ℝ} (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) (gaussianReal 0 1) P) :
    ∫ ω, saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω) ∂P =
      marginalMAPObjective πHyp A μ Q R d :=
  integral_saaPrecObjective_eq hn πHyp A μ hQ hR hG d
    (fun t ↦ (gaussian_pairwise_isotropic_saa (hindep t) (hw t)).1)
    (fun t ↦ (gaussian_pairwise_isotropic_saa (hindep t) (hw t)).2)

private lemma frobenius_norm_sq_eq_sum_sq_saa {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- **Exact Rademacher variance of the preconditioned log-determinant quadratic form**. -/
theorem variance_precondLogDet_rademacher {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} (Ψ G : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hindep : iIndepFun w P) (hw : ∀ i, HasLaw (w i) TauCeti.Probability.rademacherMeasure P) :
    open scoped Matrix.Norms.Frobenius in
    variance (fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w j ω)) P =
      2 * ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ ^ 2 := by
  have hsymm : (cfc Real.log (G * Ψ * Gᵀ)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (cfc_predicate Real.log (G * Ψ * Gᵀ))
  simp_rw [dotProduct_mulVec_eq_quadForm, ← hutchinsonEst_def]
  rw [variance_hutchinsonEst_rademacher hsymm hindep hw, frobenius_norm_sq_eq_sum_sq_saa]

/-- Sum form of `variance_precondLogDet_rademacher`. -/
theorem variance_precondLogDet_rademacher_eq_sum {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} (Ψ G : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hindep : iIndepFun w P) (hw : ∀ i, HasLaw (w i) TauCeti.Probability.rademacherMeasure P) :
    variance (fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w j ω)) P =
      2 * ∑ i : m, ∑ j : m, ((cfc Real.log (G * Ψ * Gᵀ)).offDiagPart i j) ^ 2 := by
  rw [variance_precondLogDet_rademacher Ψ G hindep hw, frobenius_norm_sq_eq_sum_sq_saa]

end Section32

/-! ### 3. Repaired Positive Proposition 1 (Frobenius Norm `‖L‖_F²`) -/

section Proposition1

private lemma iIndepFun_blocks_saa {m n Ω : Type*} [Finite m] [Finite n] [MeasurableSpace Ω]
    {P : Measure Ω} {X : m → n → Ω → ℝ} (hindep : iIndepFun (fun p : m × n ↦ X p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (X q i) P) : iIndepFun (fun q ω i ↦ X q i ω) P := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ AEMeasurable.of_eval fun i ↦ hmeas q i)]
  let e : (m × n → ℝ) ≃ᵐ (m → n → ℝ) :=
    ⟨Equiv.curry m n ℝ, measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (q, i),
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
  have he_map : (Measure.pi fun q : m ↦ Measure.pi fun i : n ↦ P.map (X q i)).map e.symm =
      Measure.pi fun p : m × n ↦ P.map (X p.1 p.2) := by
    have (q : m) (i : n) : IsProbabilityMeasure (P.map (X q i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas q i) .univ, Set.preimage_univ,
        measure_univ]⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun q : m ↦ Set.univ.pi fun i : n ↦ s (q, i) by
        ext f; simp [e, Equiv.curry, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : m × n ↦ P.map (X p.1 p.2) (s p)).symm
  rw [show P.map (fun ω q i ↦ X q i ω) =
      (P.map (fun (ω : Ω) (p : m × n) ↦ X p.1 p.2 ω)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show P.map (fun (ω : Ω) (p : m × n) ↦ X p.1 p.2 ω) = Measure.pi fun p ↦ P.map (X p.1 p.2)
      from hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext q
  exact ((hindep.precomp (g := fun i ↦ (q, i))
    (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun i ↦ hmeas q i).symm

/-- **Sharp two-sided sub-gamma MGF bound for multi-sample Rademacher Hutchinson estimator**
with parameters `(2 * ‖A.offDiagPart‖_F² / n_mc, 2 * ‖A.offDiagPart‖₂ / n_mc)`. -/
theorem hasTwoSidedSubGammaMGF_hutchinsonSampleEst_sub_trace_rademacher_sharp
    {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix n n ℝ) {n_mc : ℕ} (hn : 0 < n_mc) {ε : Fin n_mc → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × n ↦ ε p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonSampleEst A n_mc ε ω - A.trace)
      ((2 * Real.toNNReal (open scoped Matrix.Norms.Frobenius in ‖A.offDiagPart‖ ^ 2)) /
        (n_mc : ℝ≥0))
      ((2 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖₊)) / (n_mc : ℝ≥0)) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsingle : ∀ q : Fin n_mc,
      HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (ε q) ω - A.trace)
        (2 * Real.toNNReal (open scoped Matrix.Norms.Frobenius in ‖A.offDiagPart‖ ^ 2))
        (2 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖₊)) P := fun q ↦ by
    have h0 := by
      open scoped Matrix.Norms.L2Operator in
      exact hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher_sharp
        (hindep.precomp (g := fun i ↦ (q, i)) fun _ _ h ↦ (Prod.mk.inj h).2) (hε q) A
    rw [← frobenius_norm_sq_eq_sum_sq_saa A.offDiagPart] at h0
    simpa only [← hutchinsonEst_def] using h0
  have hind_est : iIndepFun (fun q ω ↦ hutchinsonEst A (ε q) ω - A.trace) P := by
    simp_rw [hutchinsonEst_def, quadForm_def]
    exact (iIndepFun_blocks_saa hindep fun q i ↦ (hε q i).aemeasurable).comp
      (fun _ x ↦ (∑ i : n, ∑ j : n, A i j * x i * x j) - A.trace) (fun _ ↦ by fun_prop)
  have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_est
    (v := fun _ ↦
      2 * Real.toNNReal (open scoped Matrix.Norms.Frobenius in ‖A.offDiagPart‖ ^ 2))
    (c := fun _ ↦ 2 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖₊))
    (s := Finset.univ) (fun q _ ↦ hsingle q)).const_mul ((n_mc : ℝ)⁻¹)
  have hnr : (n_mc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinv : ‖(n_mc : ℝ)⁻¹‖ = (n_mc : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
  rw [show (fun ω ↦ (n_mc : ℝ)⁻¹ * ∑ q : Fin n_mc, (hutchinsonEst A (ε q) ω - A.trace)) =
      fun ω ↦ hutchinsonSampleEst A n_mc ε ω - A.trace from
    funext fun ω ↦ (hutchinsonSampleEst_sub_trace A hn ε ω).symm] at hscaled
  refine hscaled.mono ?_ ?_
  · change ((‖(n_mc : ℝ)⁻¹‖₊ ^ 2 * ∑ _q : Fin n_mc,
        2 * Real.toNNReal (open scoped Matrix.Norms.Frobenius in ‖A.offDiagPart‖ ^ 2) : ℝ≥0) : ℝ) ≤
      (((2 * Real.toNNReal (open scoped Matrix.Norms.Frobenius in ‖A.offDiagPart‖ ^ 2)) /
        (n_mc : ℝ≥0) : ℝ≥0) : ℝ)
    push_cast; rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [hnr])
  · change ((‖(n_mc : ℝ)⁻¹‖₊ * Finset.univ.sup (fun _ : Fin n_mc ↦
        2 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖₊)) : ℝ≥0) : ℝ) ≤
      (((2 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖₊)) /
        (n_mc : ℝ≥0) : ℝ≥0) : ℝ)
    rw [Finset.sup_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩]; push_cast; rw [hinv]
    exact le_of_eq (by field_simp [hnr])

/-- **Sharp Rademacher multi-sample Hutchinson tail bound** (`n_mc > 0`, `t ≥ 0`) with denominator
`4 * ‖A.offDiagPart‖_F ^ 2 + 4 * ‖A.offDiagPart‖_2 * t`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher_sharp
    {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix n n ℝ) {n_mc : ℕ} (hn : 0 < n_mc) {ε : Fin n_mc → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × n ↦ ε p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hutchinsonSampleEst A n_mc ε ω - A.trace|} ≤
      2 * Real.exp (-((n_mc : ℝ) * t ^ 2) /
        (4 * (open scoped Matrix.Norms.Frobenius in ‖A.offDiagPart‖ ^ 2) +
          4 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖) * t)) := by
  refine ((hasTwoSidedSubGammaMGF_hutchinsonSampleEst_sub_trace_rademacher_sharp A hn hindep
    hε).measureReal_abs_ge_le ht).trans_eq ?_
  congr 2; push_cast
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring

/-- **Almost-sure exactness for diagonal matrices**: when `A.offDiagPart = 0` and `0 < n_mc`,
the multi-sample Rademacher Hutchinson estimator equals `A.trace` almost surely. -/
theorem hutchinsonSampleEst_eq_trace_ae_of_offDiagPart_eq_zero
    {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
    {A : Matrix n n ℝ} (hA : A.offDiagPart = 0) {n_mc : ℕ} (hn : 0 < n_mc)
    {ε : Fin n_mc → n → Ω → ℝ}
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, hutchinsonSampleEst A n_mc ε ω = A.trace := by
  filter_upwards [ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε q i).map_eq]
    with ω hω
  have hest : ∀ q : Fin n_mc, hutchinsonEst A (ε q) ω = A.trace := fun q ↦ by
    rw [hutchinsonEst_def, quadForm_eq_diag_add_offDiag, hA, quadForm_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases hω q i with h | h <;> simp [Matrix.diag, h]
  rw [hutchinsonSampleEst_def]
  simp only [hest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

private lemma rademacher_precond_log_tail_half {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_mc : ℕ} (hn : 0 < n_mc) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × m ↦ w p.1 p.2) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P)
    (hsamp : 32 * ε⁻¹ ^ 2 *
        ((open scoped Matrix.Norms.Frobenius in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ ^ 2) +
          (ε / 2) * (open scoped Matrix.Norms.L2Operator in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖)) * Real.log (2 / δ) ≤
      (n_mc : ℝ)) :
    let ΨG := G * Ψ * Gᵀ;
    P.real {ω | ε / 2 ≤ |(1 / (n_mc : ℝ)) *
        (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ fun j ↦ w t j ω)) -
        2 * Real.log |G.det| - Real.log Ψ.det|} ≤ δ := by
  dsimp only
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set ΨG := G * Ψ * Gᵀ; set L := (cfc Real.log ΨG).offDiagPart
  have htrace : (cfc Real.log ΨG).trace = 2 * Real.log |G.det| + Real.log Ψ.det := by
    rw [trace_cfc_log_eq_log_det (posDef_precondSymm hΨ hG),
      log_det_eq_log_det_precond_sub hΨ hG]; ring
  have heq_set : {ω | ε / 2 ≤ |(1 / (n_mc : ℝ)) *
        (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ fun j ↦ w t j ω)) -
        2 * Real.log |G.det| - Real.log Ψ.det|} =
      {ω | ε / 2 ≤ |hutchinsonSampleEst (cfc Real.log ΨG) n_mc w ω -
        (cfc Real.log ΨG).trace|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hutchinsonSampleEst_def, hutchinsonEst_def,
      dotProduct_mulVec_eq_quadForm, one_div, htrace, sub_sub]
  rw [heq_set]
  by_cases hL : L = 0
  · have hae := hutchinsonSampleEst_eq_trace_ae_of_offDiagPart_eq_zero hL hn hw
    have hnull : P.real {ω | ε / 2 ≤ |hutchinsonSampleEst (cfc Real.log ΨG) n_mc w ω -
        (cfc Real.log ΨG).trace|} = 0 := by
      rw [measureReal_def, measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae), ENNReal.toReal_zero]
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro heq; rw [heq, sub_self, abs_zero] at hω; linarith [hε.1]
    rw [hnull]; exact hδ.1.le
  · have hL_norm : 0 < (open scoped Matrix.Norms.L2Operator in ‖L‖) := by
      open scoped Matrix.Norms.L2Operator in exact norm_pos_iff.mpr hL
    have hL_frob_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) := by
      open scoped Matrix.Norms.Frobenius in exact sq_nonneg _
    have hden_pos :
        0 < 4 * (open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
          4 * (open scoped Matrix.Norms.L2Operator in ‖L‖) * (ε / 2) := by
      have := hε.1; positivity
    have hsamp16 :
        16 * ε⁻¹ ^ 2 *
          ((open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
            (ε / 2) * (open scoped Matrix.Norms.L2Operator in ‖L‖)) * Real.log (2 / δ) ≤
        (n_mc : ℝ) := by
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
      have : 0 ≤ ε⁻¹ ^ 2 *
          ((open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
            (ε / 2) * (open scoped Matrix.Norms.L2Operator in ‖L‖)) * Real.log (2 / δ) := by
        have := hε.1; positivity
      linarith
    have hlog_le : Real.log (2 / δ) ≤
        (n_mc : ℝ) * (ε / 2) ^ 2 /
          (4 * (open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
            4 * (open scoped Matrix.Norms.L2Operator in ‖L‖) * (ε / 2)) := by
      rw [le_div_iff₀ hden_pos, show Real.log (2 / δ) *
          (4 * (open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
            4 * (open scoped Matrix.Norms.L2Operator in ‖L‖) * (ε / 2)) =
        (16 * ε⁻¹ ^ 2 * ((open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
            (ε / 2) * (open scoped Matrix.Norms.L2Operator in ‖L‖)) * Real.log (2 / δ)) *
          (ε / 2) ^ 2
        by field_simp [hε.1.ne']; ring]
      exact mul_le_mul_of_nonneg_right hsamp16 (by positivity)
    have h1 : Real.exp (-((n_mc : ℝ) * (ε / 2) ^ 2) /
          (4 * (open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
            4 * (open scoped Matrix.Norms.L2Operator in ‖L‖) * (ε / 2))) ≤ δ / 2 := by
      rw [neg_div, Real.exp_neg, ← inv_div (2 : ℝ) δ]
      exact inv_anti₀ (div_pos two_pos hδ.1)
        ((Real.exp_log (div_pos two_pos hδ.1)).symm.trans_le (Real.exp_le_exp.mpr hlog_le))
    exact (measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher_sharp
      (cfc Real.log ΨG) hn hindep hw (by linarith [hε.1])).trans (by linarith)

private lemma rademacher_prob_ge_of_compl {m Ω : Type*} [Finite m] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n_mc : ℕ} {w : Fin n_mc → m → Ω → ℝ}
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P)
    {S T_bad : Set Ω} {δ : ℝ} (hT : P.real T_bad ≤ δ)
    (hmem : ∀ ω, ω ∉ T_bad → (∀ (t : Fin n_mc) (i : m), w t i ω = 1 ∨ w t i ω = -1) → ω ∈ S) :
    1 - δ ≤ P.real S := by
  set N_rad : Set Ω := {ω | ¬ ∀ (t : Fin n_mc) (i : m), w t i ω = 1 ∨ w t i ω = -1}
  have hall : ∀ᵐ ω ∂P, ∀ (t : Fin n_mc) (i : m), w t i ω = 1 ∨ w t i ω = -1 :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hw t i).map_eq
  have hN_zero : P.real N_rad = 0 := by rw [measureReal_def, ae_iff.mp hall, ENNReal.toReal_zero]
  have hsub : Sᶜ ⊆ T_bad ∪ N_rad := fun ω hω ↦ by
    by_contra hnot
    simp only [N_rad, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hnot
    exact hω (hmem ω hnot.1 hnot.2)
  have hcompl_le : P.real Sᶜ ≤ δ :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith [hT, hN_zero]))
  have hu := measureReal_union_le (μ := P) S Sᶜ
  rw [Set.union_compl_self, probReal_univ] at hu; linarith

private lemma rademacher_norm_sq_le {m : Type*} [Fintype m] {v : m → ℝ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Fintype.card m : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq1 : ∀ i : m, ‖v i‖ ^ 2 = 1 := fun i ↦ by rcases hv i with h | h <;> norm_num [h]
  simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, le_refl]

private lemma abs_avg_lanczosQuad_sub_quadForm_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {ΨG : Matrix m m ℝ} (hΨG : ΨG.PosDef) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {n_mc k : ℕ} (hn : 0 < n_mc) {w : Fin n_mc → m → ℝ}
    (hw : ∀ t, ‖WithLp.toLp 2 (w t)‖ ^ 2 ≤ (Fintype.card m : ℝ))
    (hk : lanczosIterBound (Fintype.card m) ΨG.l2CondNumber ε ≤ (k : ℝ)) :
    |(1 / (n_mc : ℝ)) * (∑ t : Fin n_mc, lanczosQuad ΨG (w t) k Real.log) -
      (1 / (n_mc : ℝ)) * (∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log ΨG *ᵥ w t))| ≤ ε / 2 := by
  have hn_pos : (0 : ℝ) < (n_mc : ℝ) := Nat.cast_pos.mpr hn
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), ← Finset.sum_sub_distrib]
  calc (1 / (n_mc : ℝ)) * |∑ t : Fin n_mc,
          (lanczosQuad ΨG (w t) k Real.log - w t ⬝ᵥ (cfc Real.log ΨG *ᵥ w t))|
      ≤ (1 / (n_mc : ℝ)) * ∑ t : Fin n_mc,
          |lanczosQuad ΨG (w t) k Real.log - w t ⬝ᵥ (cfc Real.log ΨG *ᵥ w t)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (n_mc : ℝ)) * ∑ _t : Fin n_mc, (ε / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
          rw [abs_sub_comm]
          exact (abs_quadForm_log_sub_lanczosQuad_le_half_eps hΨG hε.1 hε.2 (hw t) hk).2)
          (by positivity)
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- **Repaired Proposition 1 (`ε / 2` exact-log concentration, `arXiv.tex:193-205`)**. -/
theorem proposition1_exact_log_rademacher_half {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_mc : ℕ} (hn : 0 < n_mc) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × m ↦ w p.1 p.2) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P)
    (hsamp : 32 * ε⁻¹ ^ 2 *
        ((open scoped Matrix.Norms.Frobenius in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ ^ 2) +
          (ε / 2) * (open scoped Matrix.Norms.L2Operator in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖)) * Real.log (2 / δ) ≤
      (n_mc : ℝ)) :
    let ΨG := G * Ψ * Gᵀ;
    1 - δ ≤ P.real {ω | |(1 / (n_mc : ℝ)) *
        (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ fun j ↦ w t j ω)) -
        2 * Real.log |G.det| - Real.log Ψ.det| ≤ ε / 2} := by
  dsimp only; have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine rademacher_prob_ge_of_compl hw
    (rademacher_precond_log_tail_half hΨ hG hε hδ hn hindep hw hsamp) fun ω hT _ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hT ⊢; exact hT.le

/-- **Repaired Positive Proposition 1 (matrix-logarithm form, `arXiv.tex:193-205`)**. -/
theorem proposition1_exact_log_rademacher {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_mc : ℕ} (hn : 0 < n_mc) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × m ↦ w p.1 p.2) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P)
    (hsamp : 32 * ε⁻¹ ^ 2 *
        ((open scoped Matrix.Norms.Frobenius in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ ^ 2) +
          (ε / 2) * (open scoped Matrix.Norms.L2Operator in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖)) * Real.log (2 / δ) ≤
      (n_mc : ℝ)) :
    let ΨG := G * Ψ * Gᵀ;
    1 - δ ≤ P.real {ω | |(1 / (n_mc : ℝ)) *
        (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ fun j ↦ w t j ω)) -
        2 * Real.log |G.det| - Real.log Ψ.det| ≤ ε} := by
  dsimp only; have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (proposition1_exact_log_rademacher_half hΨ hG hε hδ hn hindep hw hsamp).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hε.1]

/-- **Repaired Positive Proposition 1 (stochastic Lanczos quadrature form, `arXiv.tex:193-205`)**.
-/
theorem proposition1_slq_rademacher {m Ω : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [MeasurableSpace Ω] {P : Measure Ω} {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_mc k : ℕ} (hn : 0 < n_mc) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × m ↦ w p.1 p.2) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P)
    (hsamp : 32 * ε⁻¹ ^ 2 *
        ((open scoped Matrix.Norms.Frobenius in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ ^ 2) +
          (ε / 2) * (open scoped Matrix.Norms.L2Operator in
            ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖)) * Real.log (2 / δ) ≤
      (n_mc : ℝ))
    (hk : lanczosIterBound (Fintype.card m) (G * Ψ * Gᵀ).l2CondNumber ε ≤ (k : ℝ)) :
    let ΨG := G * Ψ * Gᵀ;
    0 < k ∧
      1 - δ ≤ P.real {ω | |(1 / (n_mc : ℝ)) *
          (∑ t : Fin n_mc, lanczosQuad ΨG (fun i ↦ w t i ω) k Real.log) -
          2 * Real.log |G.det| - Real.log Ψ.det| ≤ ε} := by
  dsimp only; have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set ΨG := G * Ψ * Gᵀ; have hΨG : ΨG.PosDef := posDef_precondSymm hΨ hG
  have hk_pos : 0 < k := Nat.cast_pos.mp
    ((lanczosIterBound_pos Fintype.card_pos (Matrix.one_le_l2CondNumber hΨG.isUnit) hε.1
      hε.2).trans_le hk)
  refine ⟨hk_pos, rademacher_prob_ge_of_compl hw
    (rademacher_precond_log_tail_half hΨ hG hε hδ hn hindep hw hsamp) fun ω hT hrad ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, not_le] at hT ⊢
  have havg_err := abs_avg_lanczosQuad_sub_quadForm_le hΨG hε hn
    (fun t ↦ rademacher_norm_sq_le (hrad t)) hk
  have hsplit : (1 / (n_mc : ℝ)) *
        (∑ t : Fin n_mc, lanczosQuad ΨG (fun i ↦ w t i ω) k Real.log) -
        2 * Real.log |G.det| - Real.log Ψ.det =
      ((1 / (n_mc : ℝ)) * (∑ t : Fin n_mc, lanczosQuad ΨG (fun i ↦ w t i ω) k Real.log) -
        (1 / (n_mc : ℝ)) *
          (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ fun j ↦ w t j ω))) +
      ((1 / (n_mc : ℝ)) *
          (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ fun j ↦ w t j ω)) -
        2 * Real.log |G.det| - Real.log Ψ.det) := by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith [havg_err, hT])

end Proposition1

/-! ### 4. Algorithm 3 Objective + Gradient Evaluation and Finite-Grid SAA Stability -/

section Algorithm3AndStability

/-- Rewriting the solved residual quadratic energy `weightedSqNorm Ψ⁻¹ r = z ⬝ᵥ r` when
`Ψ *ᵥ z = r`. -/
theorem weightedSqNorm_inv_eq_dotProduct_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ : Matrix m m ℝ} (hΨ : Ψ.PosDef) {r z : m → ℝ} (hz : Ψ *ᵥ z = r) :
    weightedSqNorm Ψ⁻¹ r = z ⬝ᵥ r := by
  have hinv : Ψ⁻¹ *ᵥ r = z := by
    rw [← hz, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Ψ (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne'), Matrix.one_mulVec]
  rw [weightedSqNorm_apply, hinv, dotProduct_comm]

/-- Preconditioned Lanczos objective approximation (`arXiv.tex:282`, Algorithm 3 line 16). -/
noncomputable def saaPrecObjectiveLanczos {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {n_mc : ℕ} (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R G : Matrix m m ℝ) (d z : m → ℝ) (w : Fin n_mc → m → ℝ) (k : ℕ) : ℝ :=
  let Ψ := marginalCovariance A Q R;
  -Real.log πHyp +
    (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (w t) k Real.log) -
    Real.log |G.det| + (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d))

/-- Unapplied definition of `saaPrecObjectiveLanczos`. -/
theorem saaPrecObjectiveLanczos_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {n_mc : ℕ} (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R G : Matrix m m ℝ) (d z : m → ℝ) :
    saaPrecObjectiveLanczos πHyp A μ Q R G d z = fun (w : Fin n_mc → m → ℝ) (k : ℕ) ↦
      -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, lanczosQuad (G * marginalCovariance A Q R * Gᵀ) (w t) k Real.log) -
        Real.log |G.det| + (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d)) := by rfl

/-- Applied unfolding of `saaPrecObjectiveLanczos`. -/
@[simp, grind =]
theorem saaPrecObjectiveLanczos_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {n_mc : ℕ} (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R G : Matrix m m ℝ) (d z : m → ℝ) (w : Fin n_mc → m → ℝ) (k : ℕ) :
    saaPrecObjectiveLanczos πHyp A μ Q R G d z w k =
      -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, lanczosQuad (G * marginalCovariance A Q R * Gᵀ) (w t) k Real.log) -
        Real.log |G.det| + (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d)) := by rfl

/-- **Algorithm 3 simultaneous objective and gradient evaluator** (`arXiv.tex:267-291`). -/
noncomputable def saaObjAndGradAlg3 {m r₀ K n_mc : ℕ} {n : Type*} [Fintype n]
    (πHyp : ℝ) (πHyp' : Fin K → ℝ) (A : Matrix (Fin m) n ℝ) (μ : n → ℝ) (μ' : Fin K → n → ℝ)
    (Q : Matrix n n ℝ) (Q' : Fin K → Matrix n n ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (R' : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix n (Fin r₀) ℝ) (M : Matrix (Fin r₀) (Fin r₀) ℝ)
    (d z : Fin m → ℝ) (w : Fin n_mc → Fin m → ℝ) (k : ℕ) : ℝ × (Fin K → ℝ) :=
  let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
  let Ψ := marginalCovariance A Q R
  let ldG := -(1 / 2 : ℝ) * Real.log R.det + Real.log (1 - precondDiagPos S.s).det
  ( -Real.log πHyp +
      (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (w t) k Real.log) -
      ldG + (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d)),
    fun i ↦ saaGradEstimator πHyp (πHyp' i) A (μ' i) (A * Q' i * Aᵀ + R' i) z
      (fun t ↦ zetaLanczos Ψ G (w t) k) )

/-- Unapplied definition of `saaObjAndGradAlg3`. -/
theorem saaObjAndGradAlg3_def {m r₀ K n_mc : ℕ} {n : Type*} [Fintype n]
    (πHyp : ℝ) (πHyp' : Fin K → ℝ) (A : Matrix (Fin m) n ℝ) (μ : n → ℝ) (μ' : Fin K → n → ℝ)
    (Q : Matrix n n ℝ) (Q' : Fin K → Matrix n n ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (R' : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix n (Fin r₀) ℝ) (M : Matrix (Fin r₀) (Fin r₀) ℝ) (d z : Fin m → ℝ) :
    saaObjAndGradAlg3 πHyp πHyp' A μ μ' Q Q' R R' U M d z =
      fun (w : Fin n_mc → Fin m → ℝ) (k : ℕ) ↦
        let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
        let Ψ := marginalCovariance A Q R
        let ldG := -(1 / 2 : ℝ) * Real.log R.det + Real.log (1 - precondDiagPos S.s).det
        ( -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
              (∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (w t) k Real.log) -
            ldG + (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d)),
          fun i ↦ saaGradEstimator πHyp (πHyp' i) A (μ' i) (A * Q' i * Aᵀ + R' i) z
            (fun t ↦ zetaLanczos Ψ G (w t) k) ) := by rfl

/-- Applied unfolding of `saaObjAndGradAlg3`. -/
@[simp, grind =]
theorem saaObjAndGradAlg3_apply {m r₀ K n_mc : ℕ} {n : Type*} [Fintype n]
    (πHyp : ℝ) (πHyp' : Fin K → ℝ) (A : Matrix (Fin m) n ℝ) (μ : n → ℝ) (μ' : Fin K → n → ℝ)
    (Q : Matrix n n ℝ) (Q' : Fin K → Matrix n n ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (R' : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix n (Fin r₀) ℝ) (M : Matrix (Fin r₀) (Fin r₀) ℝ)
    (d z : Fin m → ℝ) (w : Fin n_mc → Fin m → ℝ) (k : ℕ) :
    saaObjAndGradAlg3 πHyp πHyp' A μ μ' Q Q' R R' U M d z w k =
      let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
      let Ψ := marginalCovariance A Q R
      let ldG := -(1 / 2 : ℝ) * Real.log R.det + Real.log (1 - precondDiagPos S.s).det
      ( -Real.log πHyp + (1 / (2 * (n_mc : ℝ))) *
            (∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (w t) k Real.log) -
          ldG + (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d)),
        fun i ↦ saaGradEstimator πHyp (πHyp' i) A (μ' i) (A * Q' i * Aᵀ + R' i) z
          (fun t ↦ zetaLanczos Ψ G (w t) k) ) := by rfl

/-- Second component (gradient estimate) of `saaObjAndGradAlg3`. -/
@[grind =]
theorem saaObjAndGradAlg3_snd {m r₀ K n_mc : ℕ} {n : Type*} [Fintype n]
    (πHyp : ℝ) (πHyp' : Fin K → ℝ) (A : Matrix (Fin m) n ℝ) (μ : n → ℝ) (μ' : Fin K → n → ℝ)
    (Q : Matrix n n ℝ) (Q' : Fin K → Matrix n n ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (R' : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix n (Fin r₀) ℝ) (M : Matrix (Fin r₀) (Fin r₀) ℝ)
    (d z : Fin m → ℝ) (w : Fin n_mc → Fin m → ℝ) (k : ℕ) (i : Fin K) :
    (saaObjAndGradAlg3 πHyp πHyp' A μ μ' Q Q' R R' U M d z w k).2 i =
      let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
      saaGradEstimator πHyp (πHyp' i) A (μ' i) (A * Q' i * Aᵀ + R' i) z
        (fun t ↦ zetaLanczos (marginalCovariance A Q R) G (w t) k) := by rfl

/-- Identification of `(saaObjAndGradAlg3 ...).1` with `saaPrecObjectiveLanczos` (`R.PosDef`). -/
theorem saaObjAndGradAlg3_fst_eq {m r₀ K n_mc : ℕ} {n : Type*} [Fintype n]
    (πHyp : ℝ) (πHyp' : Fin K → ℝ) (A : Matrix (Fin m) n ℝ) (μ : n → ℝ) (μ' : Fin K → n → ℝ)
    (Q : Matrix n n ℝ) (Q' : Fin K → Matrix n n ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (R' : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix n (Fin r₀) ℝ) (M : Matrix (Fin r₀) (Fin r₀) ℝ)
    (d z : Fin m → ℝ) (w : Fin n_mc → Fin m → ℝ) (k : ℕ) :
    let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
    (saaObjAndGradAlg3 πHyp πHyp' A μ μ' Q Q' R R' U M d z w k).1 =
      saaPrecObjectiveLanczos πHyp A μ Q R G d z w k := by
  dsimp only
  set S := precondThinSVD A U M R; set G := precondMatrixPos R S.U S.s
  have hS := (isOrderedThinSVD_precondThinSVD A U M R).1
  have hld : -(1 / 2 : ℝ) * Real.log R.det + Real.log (1 - precondDiagPos S.s).det =
      Real.log |G.det| := by
    rw [abs_of_pos (det_precondMatrixPos_pos A U M hR hS), log_det_precondMatrixPos A U M hR hS]
  rw [saaObjAndGradAlg3_apply, saaPrecObjectiveLanczos_apply]; dsimp only; rw [hld]

/-- **Deterministic Lanczos objective quadrature error**: `|F̂_Lanczos - F̂_prec| ≤ ε / 4`. -/
theorem abs_saaPrecObjectiveLanczos_sub_saaPrecObjective_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype n] {n_mc : ℕ} (hn : 0 < n_mc)
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ} {R G : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hG : IsUnit G.det) (d z : m → ℝ)
    (hz : marginalCovariance A Q R *ᵥ z = A *ᵥ μ - d)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {w : Fin n_mc → m → ℝ}
    (hw : ∀ t : Fin n_mc, ‖WithLp.toLp 2 (w t)‖ ^ 2 ≤ (Fintype.card m : ℝ)) {k : ℕ}
    (hk : lanczosIterBound (Fintype.card m) (G * marginalCovariance A Q R * Gᵀ).l2CondNumber ε ≤
      (k : ℝ)) :
    |saaPrecObjectiveLanczos πHyp A μ Q R G d z w k -
        saaPrecObjective πHyp A μ Q R G d w| ≤ ε / 4 := by
  set Ψ := marginalCovariance A Q R
  have hΨ : Ψ.PosDef := posDef_marginalCovariance hQ hR
  have hquad_z := (weightedSqNorm_inv_eq_dotProduct_of_mulVec_eq hΨ hz).symm
  have hdiff : saaPrecObjectiveLanczos πHyp A μ Q R G d z w k -
      saaPrecObjective πHyp A μ Q R G d w = (1 / 2 : ℝ) *
        ((1 / (n_mc : ℝ)) * ∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (w t) k Real.log -
          (1 / (n_mc : ℝ)) * ∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ w t)) := by
    rw [saaPrecObjectiveLanczos_apply, saaPrecObjective_apply]
    set S1 := ∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (w t) k Real.log
    set S2 := ∑ t : Fin n_mc, w t ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ w t)
    change (-Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * S1 - Real.log |G.det| +
        (1 / 2) * (z ⬝ᵥ (A *ᵥ μ - d))) -
      (-Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * S2 - Real.log |G.det| +
        (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d)) = _
    rw [hquad_z]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_avg_lanczosQuad_sub_quadForm_le (posDef_precondSymm hΨ hG) hε hn hw hk]

/-- **Probabilistic error guarantee for `saaPrecObjectiveLanczos`** (`arXiv.tex:193-205, 282`). -/
theorem proposition1_saaPrecObjectiveLanczos {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [MeasurableSpace Ω] {P : Measure Ω}
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ) {Q : Matrix n n ℝ} {R G : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hG : IsUnit G.det)
    (d z : m → ℝ) (hz : marginalCovariance A Q R *ᵥ z = A *ᵥ μ - d)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_mc k : ℕ} (hn : 0 < n_mc) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × m ↦ w p.1 p.2) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P)
    (hsamp : 32 * ε⁻¹ ^ 2 *
        ((open scoped Matrix.Norms.Frobenius in
            ‖(cfc Real.log (G * marginalCovariance A Q R * Gᵀ)).offDiagPart‖ ^ 2) +
          (ε / 2) * (open scoped Matrix.Norms.L2Operator in
            ‖(cfc Real.log (G * marginalCovariance A Q R * Gᵀ)).offDiagPart‖)) *
        Real.log (2 / δ) ≤ (n_mc : ℝ))
    (hk : lanczosIterBound (Fintype.card m) (G * marginalCovariance A Q R * Gᵀ).l2CondNumber ε ≤
      (k : ℝ)) :
    0 < k ∧
      1 - δ ≤ P.real {ω |
        |saaPrecObjectiveLanczos πHyp A μ Q R G d z (fun t i ↦ w t i ω) k -
          marginalMAPObjective πHyp A μ Q R d| ≤ ε / 2} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set Ψ := marginalCovariance A Q R; have hΨ : Ψ.PosDef := posDef_marginalCovariance hQ hR
  have hk_pos : 0 < k := Nat.cast_pos.mp ((lanczosIterBound_pos Fintype.card_pos
    (Matrix.one_le_l2CondNumber (posDef_precondSymm hΨ hG).isUnit) hε.1 hε.2).trans_le hk)
  refine ⟨hk_pos, rademacher_prob_ge_of_compl hw
    (rademacher_precond_log_tail_half hΨ hG hε hδ hn hindep hw hsamp) fun ω hT hrad ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, not_le] at hT ⊢
  have herr1 := abs_saaPrecObjectiveLanczos_sub_saaPrecObjective_le hn πHyp A μ hQ hR hG d z hz
    hε (fun t ↦ rademacher_norm_sq_le (hrad t)) hk
  have herr2 : |saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω) -
      marginalMAPObjective πHyp A μ Q R d| ≤ ε / 4 := by
    have hid : saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω) -
        marginalMAPObjective πHyp A μ Q R d = (1 / 2 : ℝ) * ((1 / (n_mc : ℝ)) *
            (∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ
              (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω)) -
          2 * Real.log |G.det| - Real.log Ψ.det) := by
      rw [saaPrecObjective_apply, marginalMAPObjective_apply]
      set S0 :=
        ∑ t : Fin n_mc, (fun i ↦ w t i ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ fun j ↦ w t j ω)
      change (-Real.log πHyp + (1 / (2 * (n_mc : ℝ))) * S0 - Real.log |G.det| +
          (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d)) -
        (-Real.log πHyp + (1 / 2) * Real.log Ψ.det +
          (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d)) = _; ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hT]
  rw [← sub_add_sub_cancel (saaPrecObjectiveLanczos πHyp A μ Q R G d z (fun t i ↦ w t i ω) k)
    (saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω))
    (marginalMAPObjective πHyp A μ Q R d)]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Lucky-breakdown exactness for `saaPrecObjectiveLanczos`**. -/
theorem saaPrecObjectiveLanczos_eq_saaPrecObjective_of_stopStep_lt {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] {n_mc : ℕ} (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    {Q : Matrix n n ℝ} {R G : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hG : IsUnit G.det)
    (d z : m → ℝ) (hz : marginalCovariance A Q R *ᵥ z = A *ᵥ μ - d)
    {w : Fin n_mc → m → ℝ} {k : ℕ} (hk : 0 < k) (hw : ∀ t : Fin n_mc, w t ≠ 0)
    (hlt : ∀ t : Fin n_mc, lanczosStopStep (G * marginalCovariance A Q R * Gᵀ) (w t) k < k) :
    saaPrecObjectiveLanczos πHyp A μ Q R G d z w k = saaPrecObjective πHyp A μ Q R G d w := by
  have hΨ : (marginalCovariance A Q R).PosDef := posDef_marginalCovariance hQ hR
  have hquad_eq : ∀ t : Fin n_mc,
      lanczosQuad (G * marginalCovariance A Q R * Gᵀ) (w t) k Real.log =
        w t ⬝ᵥ (cfc Real.log (G * marginalCovariance A Q R * Gᵀ) *ᵥ w t) :=
    fun t ↦ (lanczos_cfc_exact_of_stopStep_lt (posDef_precondSymm hΨ hG).isHermitian
      (hw t) hk (hlt t) Real.log).2
  rw [saaPrecObjectiveLanczos_apply, saaPrecObjective_apply]
  simp_rw [hquad_eq, (weightedSqNorm_inv_eq_dotProduct_of_mulVec_eq hΨ hz).symm]

/-- **Lucky-breakdown exactness for Algorithm 3 (`saaObjAndGradAlg3`)**. -/
theorem saaObjAndGradAlg3_eq_exact_of_stopStep_lt {m r₀ K n_mc : ℕ} {n : Type*} [Fintype n]
    (πHyp : ℝ) (πHyp' : Fin K → ℝ) (A : Matrix (Fin m) n ℝ) (μ : n → ℝ) (μ' : Fin K → n → ℝ)
    {Q : Matrix n n ℝ} (Q' : Fin K → Matrix n n ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (R' : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (U : Matrix n (Fin r₀) ℝ) (M : Matrix (Fin r₀) (Fin r₀) ℝ)
    (d z : Fin m → ℝ) (hz : marginalCovariance A Q R *ᵥ z = A *ᵥ μ - d)
    {w : Fin n_mc → Fin m → ℝ} {k : ℕ} (hk : 0 < k) (hw : ∀ t : Fin n_mc, w t ≠ 0)
    (hlt : ∀ t : Fin n_mc,
      let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
      lanczosStopStep (G * marginalCovariance A Q R * Gᵀ) (w t) k < k) :
    let S := precondThinSVD A U M R; let G := precondMatrixPos R S.U S.s
    let Ψ := marginalCovariance A Q R
    (saaObjAndGradAlg3 πHyp πHyp' A μ μ' Q Q' R R' U M d z w k).1 =
        saaPrecObjective πHyp A μ Q R G d w ∧
      ∀ i : Fin K,
        (saaObjAndGradAlg3 πHyp πHyp' A μ μ' Q Q' R R' U M d z w k).2 i =
          saaGradEstimator πHyp (πHyp' i) A (μ' i) (A * Q' i * Aᵀ + R' i) z
            (fun t ↦ zetaExact Ψ G (w t)) := by
  dsimp only
  set S := precondThinSVD A U M R; set G := precondMatrixPos R S.U S.s
  set Ψ := marginalCovariance A Q R
  have hΨ : Ψ.PosDef := posDef_marginalCovariance hQ hR
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr (det_precondMatrixPos_pos A U M hR
    (isOrderedThinSVD_precondThinSVD A U M R).1).ne'
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [saaObjAndGradAlg3_fst_eq πHyp πHyp' A μ μ' Q Q' hR R' U M d z w k]
    exact saaPrecObjectiveLanczos_eq_saaPrecObjective_of_stopStep_lt πHyp A μ hQ hR hG d z hz hk
      hw hlt
  · rw [saaObjAndGradAlg3_snd]; dsimp only
    rw [show (fun t : Fin n_mc ↦ zetaLanczos Ψ G (w t) k) = fun t ↦ zetaExact Ψ G (w t) from
      funext fun t ↦ zetaLanczos_eq_zetaExact_of_stopStep_lt hΨ hG (hw t) hk (hlt t)]

/-- Single-sample preconditioned SAA integrand on `ΘIdx` (`arXiv.tex:141, 158`). -/
noncomputable def saaPrecIntegrand {m n ΘIdx : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (Q : ΘIdx → Matrix n n ℝ) (R G : ΘIdx → Matrix m m ℝ)
    (πHyp : ΘIdx → ℝ) (μ : ΘIdx → n → ℝ) (d : m → ℝ) (θ : ΘIdx) (v : m → ℝ) : ℝ :=
  let Ψ := marginalCovariance A (Q θ) (R θ);
  -Real.log (πHyp θ) + (1 / 2 : ℝ) * (v ⬝ᵥ (cfc Real.log (G θ * Ψ * (G θ)ᵀ) *ᵥ v)) -
    Real.log |(G θ).det| + (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ θ - d)

/-- Unapplied definition of `saaPrecIntegrand`. -/
theorem saaPrecIntegrand_def {m n ΘIdx : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (Q : ΘIdx → Matrix n n ℝ) (R G : ΘIdx → Matrix m m ℝ)
    (πHyp : ΘIdx → ℝ) (μ : ΘIdx → n → ℝ) (d : m → ℝ) (θ : ΘIdx) :
    saaPrecIntegrand A Q R G πHyp μ d θ = fun v : m → ℝ ↦
      let Ψ := marginalCovariance A (Q θ) (R θ);
      -Real.log (πHyp θ) + (1 / 2 : ℝ) * (v ⬝ᵥ (cfc Real.log (G θ * Ψ * (G θ)ᵀ) *ᵥ v)) -
        Real.log |(G θ).det| + (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ θ - d) := by rfl

/-- Applied unfolding of `saaPrecIntegrand`. -/
@[simp, grind =]
theorem saaPrecIntegrand_apply {m n ΘIdx : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (Q : ΘIdx → Matrix n n ℝ) (R G : ΘIdx → Matrix m m ℝ)
    (πHyp : ΘIdx → ℝ) (μ : ΘIdx → n → ℝ) (d : m → ℝ) (θ : ΘIdx) (v : m → ℝ) :
    saaPrecIntegrand A Q R G πHyp μ d θ v =
      let Ψ := marginalCovariance A (Q θ) (R θ);
      -Real.log (πHyp θ) + (1 / 2 : ℝ) * (v ⬝ᵥ (cfc Real.log (G θ * Ψ * (G θ)ᵀ) *ᵥ v)) -
        Real.log |(G θ).det| + (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ θ - d) := by rfl

/-- Identification between `saaIndexedObjective (saaPrecIntegrand ...)` and `saaPrecObjective`. -/
theorem saaIndexedObjective_saaPrecIntegrand_eq {m n ΘIdx : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {n_mc : ℕ} (hn : 0 < n_mc)
    (A : Matrix m n ℝ) (Q : ΘIdx → Matrix n n ℝ) (R G : ΘIdx → Matrix m m ℝ)
    (πHyp : ΘIdx → ℝ) (μ : ΘIdx → n → ℝ) (d : m → ℝ) (w : Fin n_mc → m → ℝ) (θ : ΘIdx) :
    saaIndexedObjective (saaPrecIntegrand A Q R G πHyp μ d) w θ =
      saaPrecObjective (πHyp θ) A (μ θ) (Q θ) (R θ) (G θ) d w := by
  rw [saaIndexedObjective_apply, saaPrecObjective_apply]
  simp only [Fintype.card_fin, saaPrecIntegrand_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- **Finite-grid SAA optimal-value stability (`arXiv.tex:141`)**. -/
theorem measureReal_abs_saaOptimalValue_prec_sub_gt_le {m n ΘIdx Ω : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [MeasurableSpace Ω] {P : Measure Ω}
    {n_mc : ℕ} (hn : 0 < n_mc) {Θ : Finset ΘIdx} (hΘ : Θ.Nonempty)
    (A : Matrix m n ℝ) (Q : ΘIdx → Matrix n n ℝ) (R G : ΘIdx → Matrix m m ℝ)
    (πHyp : ΘIdx → ℝ) (μ : ΘIdx → n → ℝ) (d : m → ℝ)
    (hQ : ∀ θ ∈ Θ, (Q θ).PosSemidef) (hR : ∀ θ ∈ Θ, (R θ).PosDef)
    (hG : ∀ θ ∈ Θ, IsUnit (G θ).det) {w : Fin n_mc → m → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n_mc × m ↦ w p.1 p.2) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P) {σSq : ℝ}
    (hσ : ∀ θ ∈ Θ, (1 / 2 : ℝ) *
        (open scoped Matrix.Norms.Frobenius in
          ‖(cfc Real.log (G θ * marginalCovariance A (Q θ) (R θ) * (G θ)ᵀ)).offDiagPart‖ ^ 2) ≤
      σSq)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |saaOptimalValue Θ hΘ (saaPrecIntegrand A Q R G πHyp μ d)
          (fun t i ↦ w t i ω) -
        Θ.inf' hΘ (fun θ ↦ marginalMAPObjective (πHyp θ) A (μ θ) (Q θ) (R θ) d)|} ≤
      (Θ.card : ℝ) * σSq / ((n_mc : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : Nonempty (Fin n_mc) := ⟨⟨0, hn⟩⟩; obtain ⟨θ₀, hθ₀⟩ := id hΘ
  have hσ_nn : 0 ≤ σSq := by
    have h0 : 0 ≤ (1 / 2 : ℝ) *
        (open scoped Matrix.Norms.Frobenius in
          ‖(cfc Real.log (G θ₀ * marginalCovariance A (Q θ₀) (R θ₀) * (G θ₀)ᵀ)).offDiagPart‖ ^
            2) := by
      open scoped Matrix.Norms.Frobenius in positivity
    exact h0.trans (hσ θ₀ hθ₀)
  set F := saaPrecIntegrand A Q R G πHyp μ d
  set f : ΘIdx → ℝ := fun θ ↦ marginalMAPObjective (πHyp θ) A (μ θ) (Q θ) (R θ) d
  set B : ΘIdx → Matrix m m ℝ := fun θ ↦
    cfc Real.log (G θ * marginalCovariance A (Q θ) (R θ) * (G θ)ᵀ)
  set c : ΘIdx → ℝ := fun θ ↦ -Real.log (πHyp θ) - Real.log |(G θ).det| +
    (1 / 2) * weightedSqNorm (marginalCovariance A (Q θ) (R θ))⁻¹ (A *ᵥ μ θ - d)
  set q : ΘIdx → Fin n_mc → Ω → ℝ := fun θ t ω ↦
    (fun i ↦ w t i ω) ⬝ᵥ (B θ *ᵥ fun j ↦ w t j ω)
  have hF_eq : ∀ θ t ω, F θ (fun i ↦ w t i ω) = c θ + (1 / 2 : ℝ) * q θ t ω := fun θ t ω ↦ by
    dsimp only [F]; rw [saaPrecIntegrand_apply]; dsimp only [c, q, B]; ring
  have hF_meas : ∀ θ : ΘIdx, Measurable (F θ) := fun θ ↦ by
    have hq : Measurable (fun v : m → ℝ ↦ v ⬝ᵥ (B θ *ᵥ v)) := by
      simp_rw [quadForm_eq_double_sum_saa]; fun_prop
    exact (((measurable_const.add (hq.const_mul _)).sub measurable_const).add measurable_const)
  have hL2 : ∀ θ ∈ Θ, ∀ t : Fin n_mc, MemLp (fun ω ↦ F θ (fun i ↦ w t i ω)) 2 P := fun θ _ t ↦ by
    have hae_t : ∀ᵐ ω ∂P, ∀ i : m, w t i ω = 1 ∨ w t i ω = -1 := ae_all_iff.mpr fun i ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hw t i).map_eq
    refine MemLp.of_bound
      ((hF_meas θ).comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ (hw t i).aemeasurable)).aestronglyMeasurable
      (|c θ| + (1 / 2 : ℝ) * ∑ i : m, ∑ j : m, |B θ i j|) (hae_t.mono fun ω hω ↦ ?_)
    have hq_le : |q θ t ω| ≤ ∑ i : m, ∑ j : m, |B θ i j| := by
      dsimp only [q]; rw [quadForm_eq_double_sum_saa]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hwi : |w t i ω| = 1 := by rcases hω i with h | h <;> simp [h]
      have hwj : |w t j ω| = 1 := by rcases hω j with h | h <;> simp [h]
      rw [abs_mul, abs_mul, hwi, hwj, mul_one, mul_one]
    rw [Real.norm_eq_abs, hF_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hblocks := iIndepFun_blocks_saa hindep fun t i ↦ (hw t i).aemeasurable
  have hindep_F : ∀ θ ∈ Θ, Pairwise fun t₁ t₂ : Fin n_mc ↦
      (fun ω ↦ F θ (fun i ↦ w t₁ i ω)) ⟂ᵢ[P] (fun ω ↦ F θ (fun i ↦ w t₂ i ω)) :=
    fun θ _ _ _ hne ↦ (hblocks.comp (fun _ ↦ F θ) (fun _ ↦ hF_meas θ)).indepFun hne
  have hmean : ∀ θ ∈ Θ, ∀ t : Fin n_mc, ∫ ω, F θ (fun i ↦ w t i ω) ∂P = f θ := fun θ hθ t ↦ by
    have hind_t := hindep.precomp (g := fun i ↦ (t, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hΨ_pd : (marginalCovariance A (Q θ) (R θ)).PosDef :=
      posDef_marginalCovariance (hQ θ hθ) (hR θ hθ)
    have hq_int : Integrable (q θ t) P :=
      integrable_quadForm_saa _ (rademacher_pairwise_isotropic_saa hind_t (hw t)).1
    rw [show (fun ω ↦ F θ (fun i ↦ w t i ω)) = fun ω ↦ c θ + (1 / 2 : ℝ) * q θ t ω from
        funext (hF_eq θ t),
      integral_add (integrable_const (c θ)) (hq_int.const_mul _), integral_const_mul,
      integral_quadForm_cfc_log_eq_log_det_rademacher (posDef_precondSymm hΨ_pd (hG θ hθ))
        hind_t (hw t),
      integral_const, probReal_univ, one_smul]
    dsimp only [f, c]; rw [marginalMAPObjective_apply]
    linarith [log_det_eq_log_det_precond_sub hΨ_pd (hG θ hθ)]
  have hvar : ∀ θ ∈ Θ, ∀ t : Fin n_mc, variance (fun ω ↦ F θ (fun i ↦ w t i ω)) P ≤ σSq :=
      fun θ hθ t ↦ by
    have hind_t := hindep.precomp (g := fun i ↦ (t, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hq_meas := (integrable_quadForm_saa (B θ)
      (rademacher_pairwise_isotropic_saa hind_t (hw t)).1).1
    rw [show (fun ω ↦ F θ (fun i ↦ w t i ω)) = fun ω ↦ ((1 / 2 : ℝ) * q θ t ω) + c θ from
        funext fun ω ↦ by rw [hF_eq, add_comm],
      variance_add_const (hq_meas.const_mul _) (c θ), variance_const_mul,
      variance_precondLogDet_rademacher (marginalCovariance A (Q θ) (R θ)) (G θ) hind_t (hw t)]
    linarith [hσ θ hθ]
  simpa only [Fintype.card_fin] using
    measureReal_abs_saaOptimalValue_sub_gt_le hΘ hσ_nn hL2 hindep_F hmean hvar hε

end Algorithm3AndStability

/-! ### 5. End-to-End Section 4 Matérn Joint Non-Vacuity Witness -/

section MaternNonVacuityWitness

/-- **End-to-end Section 4 Matérn joint non-vacuity witness**: on a concrete non-diagonal `Fin 2`
Matérn (`ν = 1 / 2`) inverse problem with non-identity forward operator `A`, positive noise `R`,
rank-1 parametric low-rank preconditioner `G = precondMatrixPos R S.U S.s`, and canonical product
Rademacher measure `P = Measure.pi fun _ ↦ rademacherMeasure` with sample count `n_mc` and Lanczos
iterations `k` exceeding the Proposition 1 thresholds, all structural, unbiasedness, gradient, and
high-probability SLQ / Algorithm 3 guarantees hold simultaneously. -/
theorem exists_finTwo_matern_saa_slq_witness :
    let x_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 fun _ ↦ (i.1 : ℝ)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := maternCovMatrix 1 (1 / 2) 1 x_pts
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S := precondThinSVD A U M R
    let G := precondMatrixPos R S.U S.s
    let Ψ := marginalCovariance A Q R
    let L := (cfc Real.log (G * Ψ * Gᵀ)).offDiagPart
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    let n_mc : ℕ := ⌈32 * ε⁻¹ ^ 2 *
      ((open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
        (ε / 2) * (open scoped Matrix.Norms.L2Operator in ‖L‖)) *
      Real.log (2 / δ)⌉₊ + 1
    let k : ℕ := ⌈lanczosIterBound (Fintype.card (Fin 2)) (G * Ψ * Gᵀ).l2CondNumber ε⌉₊ + 1
    let P : Measure (Fin n_mc × Fin 2 → ℝ) :=
      Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let w : Fin n_mc → Fin 2 → (Fin n_mc × Fin 2 → ℝ) → ℝ := fun t i ω ↦ ω (t, i)
    let πHyp : ℝ := 1
    let πHyp' : ℝ := 0
    let μ : Fin 2 → ℝ := 0
    let μ' : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![1, 2]
    let dΨ : Matrix (Fin 2) (Fin 2) ℝ := A * 1 * Aᵀ + 1
    let z : Fin 2 → ℝ := Ψ⁻¹ *ᵥ (A *ᵥ μ - d)
    Q 0 1 ≠ 0 ∧ A ≠ 1 ∧ Q.PosDef ∧ Ψ.PosDef ∧
      Gᵀ * G = (approxMarginalCov A U M R)⁻¹ ∧
      Real.log G.det = -(1 / 2) * Real.log R.det + Real.log (1 - precondDiagPos S.s).det ∧
      (∫ ω, saaPrecObjective πHyp A μ Q R G d (fun t i ↦ w t i ω) ∂P) =
        marginalMAPObjective πHyp A μ Q R d ∧
      (∫ ω, saaGradEstimator πHyp πHyp' A μ' dΨ z
          (fun t ↦ zetaExact Ψ G (fun i ↦ w t i ω)) ∂P) =
        marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ dΨ d ∧
      (0 < k ∧
        1 - δ ≤ P.real {ω | |(1 / (n_mc : ℝ)) *
            (∑ t : Fin n_mc, lanczosQuad (G * Ψ * Gᵀ) (fun i ↦ w t i ω) k Real.log) -
            2 * Real.log |G.det| - Real.log Ψ.det| ≤ ε}) ∧
      1 - δ ≤ P.real {ω | |saaPrecObjectiveLanczos πHyp A μ Q R G d z
          (fun t i ↦ w t i ω) k - marginalMAPObjective πHyp A μ Q R d| ≤ ε / 2} := by
  dsimp only
  set x_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 fun _ ↦ (i.1 : ℝ)
  set Q : Matrix (Fin 2) (Fin 2) ℝ := maternCovMatrix 1 (1 / 2) 1 x_pts
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set S := precondThinSVD A U (1 : Matrix (Fin 1) (Fin 1) ℝ) R
  set G := precondMatrixPos R S.U S.s
  set Ψ := marginalCovariance A Q R
  set L := (cfc Real.log (G * Ψ * Gᵀ)).offDiagPart
  set n_mc : ℕ := ⌈32 * ((1 / 2 : ℝ)⁻¹) ^ 2 *
    ((open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
      ((1 / 2 : ℝ) / 2) * (open scoped Matrix.Norms.L2Operator in ‖L‖)) *
    Real.log (2 / (1 / 4 : ℝ))⌉₊ + 1
  set k : ℕ :=
    ⌈lanczosIterBound (Fintype.card (Fin 2)) (G * Ψ * Gᵀ).l2CondNumber (1 / 2)⌉₊ + 1
  set P : Measure (Fin n_mc × Fin 2 → ℝ) :=
    Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  set w : Fin n_mc → Fin 2 → (Fin n_mc × Fin 2 → ℝ) → ℝ := fun t i ω ↦ ω (t, i)
  set z : Fin 2 → ℝ := Ψ⁻¹ *ᵥ (A *ᵥ 0 - ![1, 2])
  have hx_inj : Function.Injective x_pts := fun a b h ↦
    Fin.ext (Nat.cast_injective (congr_fun (WithLp.toLp_injective 2 h) 0))
  have hQ_pd : Q.PosDef := maternCovMatrix_posDef one_ne_zero (by norm_num) one_pos hx_inj
  have hR_pd : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hΨ_pd : Ψ.PosDef := posDef_marginalCovariance_of_posDef hQ_pd hR_pd
  have hS := (isOrderedThinSVD_precondThinSVD A U (1 : Matrix (Fin 1) (Fin 1) ℝ) R).1
  have hG_unit : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr (det_precondMatrixPos_pos A U 1 hR_pd hS).ne'
  have hz : Ψ *ᵥ z = A *ᵥ 0 - ![1, 2] := by
    dsimp only [z]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Ψ (isUnit_iff_ne_zero.mpr hΨ_pd.det_pos.ne'), Matrix.one_mulVec]
  have hindep : iIndepFun (fun p : Fin n_mc × Fin 2 ↦ w p.1 p.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P := fun t i ↦
    ⟨(measurable_pi_apply (t, i)).aemeasurable, (measurePreserving_eval _ (t, i)).map_eq⟩
  have hindep_t : ∀ t : Fin n_mc, iIndepFun (w t) P := fun t ↦
    hindep.precomp (g := fun i ↦ (t, i)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hsamp : 32 * ((1 / 2 : ℝ)⁻¹) ^ 2 *
      ((open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) +
        ((1 / 2 : ℝ) / 2) * (open scoped Matrix.Norms.L2Operator in ‖L‖)) *
      Real.log (2 / (1 / 4 : ℝ)) ≤ (n_mc : ℝ) :=
    (Nat.le_ceil _).trans (by push_cast [n_mc]; linarith)
  have hk : lanczosIterBound (Fintype.card (Fin 2)) (G * Ψ * Gᵀ).l2CondNumber (1 / 2) ≤
      (k : ℝ) := (Nat.le_ceil _).trans (by push_cast [k]; linarith)
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  exact ⟨(maternCovMatrix_pos one_ne_zero (by norm_num) one_pos x_pts 0 1).ne',
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [A] at h01,
    hQ_pd, hΨ_pd, precondMatrixPos_transpose_mul_self A U Matrix.PosDef.one.posSemidef hR_pd hS,
    log_det_precondMatrixPos A U 1 hR_pd hS,
    integral_saaPrecObjective_rademacher_eq (Nat.succ_pos _) 1 A 0 hQ_pd.posSemidef hR_pd hG_unit
      ![1, 2] hindep_t hw,
    integral_saaGradEstimator_rademacher_eq (Nat.succ_pos _) 1 0 A 0 ![1, 0] hΨ_pd hG_unit
      (A * 1 * Aᵀ + 1) ![1, 2] z hz hindep_t hw,
    proposition1_slq_rademacher hΨ_pd hG_unit hε hδ (Nat.succ_pos _) hindep hw hsamp hk,
    (proposition1_saaPrecObjectiveLanczos 1 A 0 hQ_pd.posSemidef hR_pd hG_unit ![1, 2] z hz hε hδ
      (Nat.succ_pos _) hindep hw hsamp hk).2⟩

end MaternNonVacuityWitness

end Papers.arxiv_2412_02773
