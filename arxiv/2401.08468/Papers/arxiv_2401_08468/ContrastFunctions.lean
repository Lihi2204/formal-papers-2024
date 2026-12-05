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

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2401_08468.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity.Finset

/-!
# Contrast Functionals, Separable Chain Rules, and Quasi-Orthogonal Hessians

Population contrast functions for noisy Independent Component Analysis (`arXiv:2401.08468`), proved
under standard Lean axioms: coordinate chain rules for gradients and Hessians, characteristic
function (CHF) contrast, cumulant-generating-function (CGF) contrast, quasi-orthogonal Hessian
factorizations, and even-order cumulant contrasts (`2 ≤ m`).

## Main declarations
- `Papers.arxiv_2401_08468.gradVec`, `Papers.arxiv_2401_08468.hessianMat`,
  `Papers.arxiv_2401_08468.gradVec_sum_comp`, `Papers.arxiv_2401_08468.hessianMat_sum_comp`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.gradVec_vecContrast_quasiOrth_inv_eq`.
- `Papers.arxiv_2401_08468.chfScalarFunctional`, `Papers.arxiv_2401_08468.chfContrast`,
  `Papers.arxiv_2401_08468.chfContrast_eq_log_cos_sq_add_sin_sq`,
  `Papers.arxiv_2401_08468.chfContrast_literal_line597_counterexample`.
- `Papers.arxiv_2401_08468.cgfScalarFunctional`, `Papers.arxiv_2401_08468.cgfContrast`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.hessianMat_chfContrast_eq`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.hessianMat_cgfContrast_eq`.
- `Papers.arxiv_2401_08468.evenCumulantFunctional`,
  `Papers.arxiv_2401_08468.evenCumulantDomain`,
  `Papers.arxiv_2401_08468.hasContrastProperties_evenCumulantFunctional`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `§3.3` `\eqref{eq:logchf}` (lines 594–599): `chfScalarFunctional`, `chfContrast`,
    `chfContrast_eq_add_log_norm`, `chfContrast_eq_log_cos_sq_add_sin_sq`.
  - `§3.3` `\eqref{eq:cgf}` (lines 639–641): `cgfScalarFunctional`, `cgfContrast`.
  - `§4.1` Corollary 3.1 (lines 756–762): `evenCumulantFunctional`, `evenCumulantDomain`,
    `scalarContrast_evenCumulantFunctional`, `hasContrastProperties_evenCumulantFunctional`.
  - `§A.1` `\label{theorem:CGF_CHF_quasi_orth}` (lines 1382–1433) & `§A.2` (line 1743):
    `IsNoisyICAModel.gradVec_vecContrast_quasiOrth_inv_eq`,
    `IsNoisyICAModel.hessianMat_chfContrast_eq`,
    `IsNoisyICAModel.exists_hessianMat_chfContrast_eq`,
    `IsNoisyICAModel.hessianMat_cgfContrast_eq`,
    `IsNoisyICAModel.exists_hessianMat_cgfContrast_eq`.

## Source correspondence notes
- `main_neurips.tex` (`arXiv:2401.08468`, line 597, `\eqref{eq:logchf}`): writes
  `log(E[cos(uᵀ x)])² + log(E[sin(uᵀ x)])² + uᵀ S u` instead of
  `log((E[cos(uᵀ x)])² + (E[sin(uᵀ x)])²) + uᵀ S u`. Disproved on a genuine `IsNoisyICAModel`
  by `chfContrast_literal_line597_counterexample` and repaired in
  `chfContrast_eq_log_cos_sq_add_sin_sq`.
-/
@[expose] public section
namespace Papers.arxiv_2401_08468
open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Matrix Topology

/-- Coordinate gradient vector `∇F(u)_i = DF(u)(e_i)` of `F : (Fin k → ℝ) → ℝ` at `u`. -/
noncomputable def gradVec {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ fderiv ℝ F u (Pi.single i 1)
theorem gradVec_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :
    gradVec F u = fun i ↦ fderiv ℝ F u (Pi.single i 1) := rfl
@[simp, grind =] theorem gradVec_apply {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) (i : Fin k) :
    gradVec F u i = fderiv ℝ F u (Pi.single i 1) := rfl
/-- Coordinate Hessian matrix `(∇²F(u))_{ij} = D²F(u)(e_i, e_j)` of `F : (Fin k → ℝ) → ℝ` at `u`. -/
noncomputable def hessianMat {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ F) u (Pi.single i 1) (Pi.single j 1)
theorem hessianMat_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) : hessianMat F u =
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ F) u (Pi.single i 1) (Pi.single j 1) := rfl
@[simp, grind =] theorem hessianMat_apply {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ)
    (i j : Fin k) :
    hessianMat F u i j = fderiv ℝ (fderiv ℝ F) u (Pi.single i 1) (Pi.single j 1) := rfl
private noncomputable def colCoordCLM {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (l : Fin k) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ r : Fin k, B r l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) r
private lemma colCoordCLM_apply {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (l : Fin k)
    (w : Fin k → ℝ) : colCoordCLM B l w = (Bᵀ *ᵥ w) l := by
  simp [colCoordCLM, Matrix.mulVec, dotProduct]
private lemma colCoordCLM_single {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (l i : Fin k) :
    colCoordCLM B l (Pi.single i 1) = B i l := by
  rw [colCoordCLM_apply]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma hasFDerivAt_sum_colCoord {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (h : Fin k → ℝ → ℝ) {u : Fin k → ℝ} (hd : ∀ l, DifferentiableAt ℝ (h l) ((Bᵀ *ᵥ u) l)) :
    HasFDerivAt (fun w ↦ ∑ l : Fin k, h l ((Bᵀ *ᵥ w) l))
      (∑ l : Fin k, deriv (h l) ((Bᵀ *ᵥ u) l) • colCoordCLM B l) u := by
  rw [show (fun w ↦ ∑ l : Fin k, h l ((Bᵀ *ᵥ w) l)) =
      fun w ↦ ∑ l ∈ Finset.univ, h l (colCoordCLM B l w) by ext w; simp_rw [colCoordCLM_apply]]
  refine HasFDerivAt.fun_sum fun l _ ↦ ?_
  have hd' : HasDerivAt (h l) (deriv (h l) (colCoordCLM B l u)) (colCoordCLM B l u) := by
    rw [colCoordCLM_apply]; exact (hd l).hasDerivAt
  simpa [Function.comp_def, colCoordCLM_apply] using
    hd'.comp_hasFDerivAt u (colCoordCLM B l).hasFDerivAt

/-- Local chain rule for `gradVec` of `w ↦ ∑ l, h l ((Bᵀ *ᵥ w) l)` near `u`. -/
theorem gradVec_eq_of_eventuallyEq_sum_comp {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} {h : Fin k → ℝ → ℝ} {u : Fin k → ℝ}
    (hF : F =ᶠ[𝓝 u] fun w ↦ ∑ l : Fin k, h l ((Bᵀ *ᵥ w) l))
    (hd : ∀ l, DifferentiableAt ℝ (h l) ((Bᵀ *ᵥ u) l)) :
    gradVec F u = B *ᵥ fun l ↦ deriv (h l) ((Bᵀ *ᵥ u) l) := by
  ext i; rw [gradVec_apply, hF.fderiv_eq, (hasFDerivAt_sum_colCoord B h hd).fderiv]
  simp [colCoordCLM_single, Matrix.mulVec, dotProduct, mul_comm]

/-- Global chain rule for `gradVec` of `w ↦ ∑ l, h l ((Bᵀ *ᵥ w) l)`. -/
theorem gradVec_sum_comp {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (h : Fin k → ℝ → ℝ)
    {u : Fin k → ℝ} (hd : ∀ l, DifferentiableAt ℝ (h l) ((Bᵀ *ᵥ u) l)) :
    gradVec (fun w ↦ ∑ l : Fin k, h l ((Bᵀ *ᵥ w) l)) u = B *ᵥ fun l ↦ deriv (h l) ((Bᵀ *ᵥ u) l) :=
  gradVec_eq_of_eventuallyEq_sum_comp EventuallyEq.rfl hd

/-- Local chain rule for `hessianMat` of `w ↦ ∑ l, h l ((Bᵀ *ᵥ w) l)` near `u`. -/
theorem hessianMat_eq_of_eventuallyEq_sum_comp {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} {h : Fin k → ℝ → ℝ} {u : Fin k → ℝ}
    (hF : F =ᶠ[𝓝 u] fun w ↦ ∑ l : Fin k, h l ((Bᵀ *ᵥ w) l))
    (hc : ∀ l, ContDiffAt ℝ 2 (h l) ((Bᵀ *ᵥ u) l)) :
    hessianMat F u = B * Matrix.diagonal (fun l ↦ iteratedDeriv 2 (h l) ((Bᵀ *ᵥ u) l)) * Bᵀ := by
  have hev_c : ∀ l : Fin k, ∀ᶠ w in 𝓝 u, ContDiffAt ℝ 2 (h l) ((Bᵀ *ᵥ w) l) := fun l ↦
    (by simp_rw [← colCoordCLM_apply]; exact
      (colCoordCLM B l).continuous.continuousAt : ContinuousAt (fun w ↦ (Bᵀ *ᵥ w) l) u).eventually
        ((hc l).eventually (by simp))
  have hev_fd : fderiv ℝ F =ᶠ[𝓝 u]
      fun w ↦ ∑ l : Fin k, deriv (h l) ((Bᵀ *ᵥ w) l) • colCoordCLM B l := by
    filter_upwards [hF.eventually_nhds, Filter.eventually_all.mpr hev_c] with w hw hcw
    rw [Filter.EventuallyEq.fderiv_eq hw]
    exact (hasFDerivAt_sum_colCoord B h fun l ↦ (hcw l).differentiableAt (by simp)).fderiv
  have hfd2 : HasFDerivAt (fun w ↦ ∑ l ∈ Finset.univ, deriv (h l) ((Bᵀ *ᵥ w) l) • colCoordCLM B l)
      (∑ l ∈ Finset.univ, ((iteratedDeriv 2 (h l) ((Bᵀ *ᵥ u) l)) • colCoordCLM B l).smulRight
        (colCoordCLM B l)) u := by
    refine HasFDerivAt.fun_sum fun l _ ↦ ?_
    have hd2 : HasDerivAt (deriv (h l)) (iteratedDeriv 2 (h l) (colCoordCLM B l u))
        (colCoordCLM B l u) := by
      rw [colCoordCLM_apply, iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hc l).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    exact (by simpa [Function.comp_def, colCoordCLM_apply] using
      hd2.comp_hasFDerivAt u (colCoordCLM B l).hasFDerivAt : HasFDerivAt
        (fun w ↦ deriv (h l) ((Bᵀ *ᵥ w) l)) _ u).smul_const (colCoordCLM B l)
  ext i j; rw [hessianMat_apply, hev_fd.fderiv_eq, hfd2.fderiv, Matrix.mul_apply]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, colCoordCLM_single,
    smul_eq_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Global chain rule for `hessianMat` of `w ↦ ∑ l, h l ((Bᵀ *ᵥ w) l)`. -/
theorem hessianMat_sum_comp {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (h : Fin k → ℝ → ℝ)
    {u : Fin k → ℝ} (hc : ∀ l, ContDiffAt ℝ 2 (h l) ((Bᵀ *ᵥ u) l)) :
    hessianMat (fun w ↦ ∑ l : Fin k, h l ((Bᵀ *ᵥ w) l)) u =
      B * Matrix.diagonal (fun l ↦ iteratedDeriv 2 (h l) ((Bᵀ *ᵥ u) l)) * Bᵀ :=
  hessianMat_eq_of_eventuallyEq_sum_comp EventuallyEq.rfl hc

section ModelContrastDerivatives
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
  {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}

/-- Gradient of `vecContrast Φ P x` under `IsNoisyICAModel` and `HasContrastProperties`. -/
theorem IsNoisyICAModel.gradVec_vecContrast_eq (h : IsNoisyICAModel P B z g x V)
    (hΦ : HasContrastProperties Φ 𝓜) (hz𝓜 : ∀ l, P.map (fun ω ↦ z ω l) ∈ 𝓜) {u : Fin k → ℝ}
    (hd : ∀ l, DifferentiableAt ℝ (scalarContrast Φ (P.map (fun ω ↦ z ω l))) ((Bᵀ *ᵥ u) l)) :
    gradVec (vecContrast Φ P x) u =
      B *ᵥ fun l ↦ deriv (scalarContrast Φ (P.map (fun ω ↦ z ω l))) ((Bᵀ *ᵥ u) l) :=
  gradVec_eq_of_eventuallyEq_sum_comp
    (Filter.Eventually.of_forall fun w ↦ h.vecContrast_eq_sum_scalarContrast hΦ hz𝓜 w) hd

/-- Quasi-orthogonal Hessian `B * diagonal d_u * Bᵀ` of `vecContrast Φ P x`. -/
theorem IsNoisyICAModel.hessianMat_vecContrast_eq (h : IsNoisyICAModel P B z g x V)
    (hΦ : HasContrastProperties Φ 𝓜) (hz𝓜 : ∀ l, P.map (fun ω ↦ z ω l) ∈ 𝓜) {u : Fin k → ℝ}
    (hc : ∀ l, ContDiffAt ℝ 2 (scalarContrast Φ (P.map (fun ω ↦ z ω l))) ((Bᵀ *ᵥ u) l)) :
    hessianMat (vecContrast Φ P x) u = B * Matrix.diagonal
      (fun l ↦ iteratedDeriv 2 (scalarContrast Φ (P.map (fun ω ↦ z ω l))) ((Bᵀ *ᵥ u) l)) * Bᵀ :=
  hessianMat_eq_of_eventuallyEq_sum_comp
    (Filter.Eventually.of_forall fun w ↦ h.vecContrast_eq_sum_scalarContrast hΦ hz𝓜 w) hc

/-- Pseudo-Euclidean contrast gradient identity `∇f(C⁻¹ u | P) = B q(B⁻¹ u)` for
`C = B diag(d) Bᵀ`. -/
theorem IsNoisyICAModel.gradVec_vecContrast_quasiOrth_inv_eq (h : IsNoisyICAModel P B z g x V)
    (hΦ : HasContrastProperties Φ 𝓜) (hz𝓜 : ∀ l, P.map (fun ω ↦ z ω l) ∈ 𝓜)
    {d : Fin k → ℝ} (hd_ne : ∀ i, d i ≠ 0) {u : Fin k → ℝ}
    (hd : ∀ l, DifferentiableAt ℝ (scalarContrast Φ (P.map (fun ω ↦ z ω l)))
      ((B⁻¹ *ᵥ u) l / d l)) :
    gradVec (vecContrast Φ P x) ((B * Matrix.diagonal d * Bᵀ)⁻¹ *ᵥ u) =
      B *ᵥ fun l ↦ deriv (scalarContrast Φ (P.map (fun ω ↦ z ω l))) ((B⁻¹ *ᵥ u) l / d l) := by
  have hcoord : ∀ l : Fin k,
      (Bᵀ *ᵥ ((B * Matrix.diagonal d * Bᵀ)⁻¹ *ᵥ u)) l = (B⁻¹ *ᵥ u) l / d l := fun l ↦ by
    rw [Matrix.mulVec_mulVec, transpose_mul_mul_diagonal_mul_transpose_inv h.2.1 hd_ne,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, div_eq_inv_mul]
  rw [h.gradVec_vecContrast_eq hΦ hz𝓜 fun l ↦ by rw [hcoord l]; exact hd l]; simp_rw [hcoord]
end ModelContrastDerivatives
private lemma isProb_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
private lemma measurable_dotProduct_obs {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {x : Ω → Fin k → ℝ} (hx : Measurable x) (u : Fin k → ℝ) :
    Measurable (fun ω ↦ u ⬝ᵥ x ω) := by
  simp only [dotProduct]
  have hxi : ∀ i, Measurable (fun ω ↦ x ω i) := fun i ↦ (measurable_pi_apply i).comp hx
  fun_prop
private lemma integral_dotProduct_sq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    {x : Ω → Fin k → ℝ} (hx_L2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (u : Fin k → ℝ) :
    ∫ ω, (u ⬝ᵥ x ω) ^ 2 ∂P = u ⬝ᵥ (icaSecondMoment P x *ᵥ u) := by
  have hij : ∀ i j : Fin k, Integrable (fun ω ↦ x ω i * x ω j) P :=
    fun i j ↦ (hx_L2 i).integrable_mul (hx_L2 j)
  rw [show (fun ω ↦ (u ⬝ᵥ x ω) ^ 2) =
      fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, (u i * u j) * (x ω i * x ω j) by
    ext ω; simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, icaSecondMoment_apply]; ring
private lemma quadForm_mul_diagonal_mul_transpose {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (a u : Fin k → ℝ) :
    u ⬝ᵥ ((B * Matrix.diagonal a * Bᵀ) *ᵥ u) = ∑ l : Fin k, ((Bᵀ *ᵥ u) l) ^ 2 * a l := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ s, s ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simpa [Pi.pow_apply, integral_id_gaussianReal] using hvar
private lemma iteratedDeriv_two_quad (c t : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ u ^ 2 * c) t = 2 * c := by
  have hd1 : deriv (fun u : ℝ ↦ u ^ 2 * c) = fun u ↦ u * (2 * c) := by
    ext u; rw [((hasDerivAt_pow 2 u).mul_const c).deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, ((hasDerivAt_id' t).mul_const (2 * c)).deriv]
  ring
private lemma integral_cexp_I_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) :
    ∫ ω, Complex.exp (Complex.I * ↑(f ω)) ∂P =
      ↑(∫ ω, Real.cos (f ω) ∂P) + ↑(∫ ω, Real.sin (f ω) ∂P) * Complex.I := by
  have hint : Integrable (fun ω ↦ Complex.exp (Complex.I * ↑(f ω))) P :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun ω ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    RCLike.I_to_complex] using (integral_re_add_im hint).symm
private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
private lemma integrableExpSet_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    integrableExpSet id (P.map X) = integrableExpSet X P := by
  ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  exact integrable_map_measure (by fun_prop) hX

/-- Univariate CHF contrast functional `Φ_CHF(μ) = log(‖charFun μ 1‖²) + ∫ s² dμ`. -/
noncomputable def chfScalarFunctional (μ : Measure ℝ) : ℝ :=
  Real.log (‖charFun μ 1‖ ^ 2) + ∫ s, s ^ 2 ∂μ
theorem chfScalarFunctional_def (μ : Measure ℝ) :
    chfScalarFunctional μ = Real.log (‖charFun μ 1‖ ^ 2) + ∫ s, s ^ 2 ∂μ := rfl
@[simp, grind =] theorem scalarContrast_chfScalarFunctional (μ : Measure ℝ) (u : ℝ) :
    scalarContrast chfScalarFunctional μ u =
      Real.log (‖charFun μ u‖ ^ 2) + u ^ 2 * ∫ s, s ^ 2 ∂μ := by
  rw [scalarContrast_def, chfScalarFunctional_def, charFun_map_mul, mul_one,
    integral_map (by fun_prop) (by fun_prop)]; simp_rw [mul_pow, integral_const_mul]

/-- Multivariate CHF contrast `log(‖E[exp(i uᵀ x)]‖²) + uᵀ S u`. -/
noncomputable def chfContrast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) : ℝ :=
  Real.log (‖∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P‖ ^ 2) + u ⬝ᵥ (icaSecondMoment P x *ᵥ u)
theorem chfContrast_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) : chfContrast P x u =
    Real.log (‖∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P‖ ^ 2) +
      u ⬝ᵥ (icaSecondMoment P x *ᵥ u) := rfl

/-- Sum-of-logarithms decomposition `log ‖E[e^{i uᵀ x}]‖ + log ‖E[e^{-i uᵀ x}]‖ + uᵀ S u`. -/
theorem chfContrast_eq_add_log_norm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) :
    chfContrast P x u = Real.log ‖∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P‖ +
      Real.log ‖∫ ω, Complex.exp (-Complex.I * ↑(u ⬝ᵥ x ω)) ∂P‖ +
      u ⬝ᵥ (icaSecondMoment P x *ᵥ u) := by
  have hconj : (∫ ω, Complex.exp (-Complex.I * ↑(u ⬝ᵥ x ω)) ∂P) =
      starRingEnd ℂ (∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P) := by
    rw [← integral_conj]; congr 1 with ω; rw [← Complex.exp_conj]; simp
  rw [chfContrast_def, hconj, RingHomIsometric.norm_map, Real.log_pow, Nat.cast_ofNat, two_mul]

/-- Consistency between `vecContrast chfScalarFunctional` and `chfContrast` for `L²` vectors. -/
theorem vecContrast_chfScalarFunctional_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} {x : Ω → Fin k → ℝ} (hx_meas : Measurable x)
    (hx_L2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (u : Fin k → ℝ) :
    vecContrast chfScalarFunctional P x u = chfContrast P x u := by
  have hux := measurable_dotProduct_obs hx_meas u
  rw [vecContrast_def, chfScalarFunctional_def, chfContrast_def, charFun_apply_real,
    integral_map hux.aemeasurable (by fun_prop), integral_map hux.aemeasurable (by fun_prop),
    integral_dotProduct_sq_eq P hx_L2 u,
    show (∫ ω, Complex.exp (↑(1 : ℝ) * ↑(u ⬝ᵥ x ω) * Complex.I) ∂P) =
      ∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P from
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])]

/-- Trigonometric identity `chfContrast P x u = log((∫ cos)² + (∫ sin)²) + uᵀ S u`. -/
theorem chfContrast_eq_log_cos_sq_add_sin_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {k : ℕ} {x : Ω → Fin k → ℝ} (hx : Measurable x) (u : Fin k → ℝ) :
    chfContrast P x u =
      Real.log ((∫ ω, Real.cos (u ⬝ᵥ x ω) ∂P) ^ 2 + (∫ ω, Real.sin (u ⬝ᵥ x ω) ∂P) ^ 2) +
        u ⬝ᵥ (icaSecondMoment P x *ᵥ u) := by
  rw [chfContrast_def, integral_cexp_I_eq P (measurable_dotProduct_obs hx u),
    norm_sq_eq_re_sq_add_im_sq]; simp

private noncomputable def asymTwoPointMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (2 : ℝ) +
    ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (-1 : ℝ)
private lemma isProbabilityMeasure_asymTwoPointMeasure :
    IsProbabilityMeasure asymTwoPointMeasure := ⟨by
  simp only [asymTwoPointMeasure, add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num⟩
private lemma integral_asymTwoPointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ s, f s ∂asymTwoPointMeasure = (1 / 3 : ℝ) • f 2 + (2 / 3 : ℝ) • f (-1) := by
  rw [asymTwoPointMeasure, integral_add_measure
      ((integrable_dirac (a := (2 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
private lemma asymTwoPointMeasure_ne_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    asymTwoPointMeasure ≠ gaussianReal μ v := by
  intro heq; by_cases hv : v = 0
  · subst hv
    have hm1 : ∫ s : ℝ, s ∂asymTwoPointMeasure = 0 := by
      rw [integral_asymTwoPointMeasure (fun s ↦ s)]; norm_num
    have hm2 : ∫ s : ℝ, s ^ 2 ∂asymTwoPointMeasure = 2 := by
      rw [integral_asymTwoPointMeasure (fun s ↦ s ^ 2)]; norm_num
    rw [heq, gaussianReal_zero_var, integral_dirac] at hm1 hm2; rw [hm1] at hm2; norm_num at hm2
  · have hsing : (asymTwoPointMeasure {(2 : ℝ)}).toReal = 1 / 3 := by
      simp only [asymTwoPointMeasure, add_apply, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton (2 : ℝ)),
        Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({(2 : ℝ)} : Set ℝ)),
        Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact ENNReal.toReal_ofReal (by positivity)
    have := nullSingletonClass_gaussianReal (μ := μ) hv
    rw [heq, measure_singleton] at hsing; norm_num at hsing

/-- Disproof of the outer-sum trigonometric identity for the CHF contrast on a genuine `k = 2`
noisy ICA model (`V = 1`) where both `(∫ cos)² > 0` and `(∫ sin)² > 0`. -/
theorem chfContrast_literal_line597_counterexample :
    ∃ (P : Measure ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2))) (B V : Matrix (Fin 2) (Fin 2) ℝ)
      (z g x : ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2)) → Fin 2 → ℝ) (u : Fin 2 → ℝ),
      IsNoisyICAModel P B z g x V ∧ V.PosDef ∧
      0 < (∫ ω, Real.cos (u ⬝ᵥ x ω) ∂P) ^ 2 ∧ 0 < (∫ ω, Real.sin (u ⬝ᵥ x ω) ∂P) ^ 2 ∧
      Real.log ((∫ ω, Real.cos (u ⬝ᵥ x ω) ∂P) ^ 2) +
        Real.log ((∫ ω, Real.sin (u ⬝ᵥ x ω) ∂P) ^ 2) +
        u ⬝ᵥ (icaSecondMoment P x *ᵥ u) ≠ chfContrast P x u := by
  have : IsProbabilityMeasure asymTwoPointMeasure := isProbabilityMeasure_asymTwoPointMeasure
  let ν : Fin 2 → Measure ℝ := fun _ ↦ asymTwoPointMeasure
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P := noisyICAMeasure ν I₂; let u : Fin 2 → ℝ := ![Real.pi / 6, 0]
  have hmem : ∀ i : Fin 2, MemLp id 2 (ν i) := fun _ ↦
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr <|
      ((integrable_dirac (a := (2 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
        ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (a := (-1 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
        ENNReal.ofReal_ne_top)
  have hmean : ∀ i : Fin 2, ∫ s, s ∂(ν i) = 0 := fun _ ↦ by
    change ∫ s, s ∂asymTwoPointMeasure = 0; rw [integral_asymTwoPointMeasure (fun s ↦ s)]; norm_num
  have hmodel : IsNoisyICAModel P I₂ noisyICASource noisyICANoise (noisyICAObs I₂) I₂ :=
    isNoisyICAModel_noisyICAMeasure ν isUnit_one Matrix.PosDef.one.posSemidef hmem hmean
      fun _ ↦ asymTwoPointMeasure_ne_gaussianReal
  have := hmodel.1
  let c₀ : ℝ := (1 + 2 * √3) / 6; let s₀ : ℝ := (√3 - 2) / 6
  let r : ℝ := Real.exp (-(Real.pi / 6) ^ 2 / 2)
  have hcf := hmodel.charFun_obs_eq u
  have hm0 : AEMeasurable (fun ω ↦ noisyICASource ω 0) P :=
    ((measurable_pi_apply (0 : Fin 2)).comp hmodel.2.2.1).aemeasurable
  have hprod : (∏ j : Fin 2, ∫ ω, Complex.exp (Complex.I * ↑((I₂ᵀ *ᵥ u) j * noisyICASource ω j)) ∂P)
      = (c₀ : ℂ) + (s₀ : ℂ) * Complex.I := by
    rw [show I₂ᵀ *ᵥ u = u by simp [I₂], Fin.prod_univ_two,
      show (∫ ω, Complex.exp (Complex.I * ↑(u 1 * noisyICASource ω 1)) ∂P) = 1 by simp [u],
      mul_one, ← integral_map hm0 (f := fun s : ℝ ↦ Complex.exp (Complex.I * ↑(u 0 * s)))
        (by fun_prop),
      show P.map (fun ω ↦ noisyICASource ω 0) = asymTwoPointMeasure from
        map_noisyICASource_eval ν I₂ 0]
    simp only [u, Matrix.cons_val_zero]; rw [integral_asymTwoPointMeasure]
    simp only [Complex.real_smul]
    rw [show Complex.I * ↑(Real.pi / 6 * (2 : ℝ)) = ↑(Real.pi / 3) * Complex.I by push_cast; ring,
      show Complex.I * ↑(Real.pi / 6 * (-1 : ℝ)) = ↑(-(Real.pi / 6)) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Real.cos_neg, Real.cos_pi_div_six, Real.sin_neg, Real.sin_pi_div_six]
    simp only [c₀, s₀]; push_cast; ring
  have hexp_r : Complex.exp (-↑(u ⬝ᵥ I₂ *ᵥ u) / 2) = (r : ℂ) := by
    rw [show u ⬝ᵥ I₂ *ᵥ u = (Real.pi / 6) ^ 2 by simp [u, I₂, Fin.sum_univ_two, dotProduct, sq]]
    dsimp only [r]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [integral_cexp_I_eq P (measurable_dotProduct_obs hmodel.measurable_obs u), hprod, hexp_r]
    at hcf
  have hcos_eq : (∫ ω, Real.cos (u ⬝ᵥ noisyICAObs I₂ ω) ∂P) = c₀ * r := by
    simpa [add_mul, mul_assoc, mul_comm Complex.I] using congrArg Complex.re hcf
  have hsin_eq : (∫ ω, Real.sin (u ⬝ᵥ noisyICAObs I₂ ω) ∂P) = s₀ * r := by
    simpa [add_mul, mul_assoc, mul_comm Complex.I] using congrArg Complex.im hcf
  have hsqrt3_lt_two : √3 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs₀_neg : s₀ < 0 := by simp only [s₀]; linarith
  have hs₀_gt : -1 < s₀ := by
    have := Real.sqrt_pos_of_pos (by positivity : (0 : ℝ) < 3); simp only [s₀]; linarith
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg (Real.pi / 6); linarith)
  have hA_pos : 0 < (∫ ω, Real.cos (u ⬝ᵥ noisyICAObs I₂ ω) ∂P) ^ 2 := by rw [hcos_eq]; positivity
  have hB_pos : 0 < (∫ ω, Real.sin (u ⬝ᵥ noisyICAObs I₂ ω) ∂P) ^ 2 := by
    rw [hsin_eq]; exact sq_pos_of_ne_zero (mul_ne_zero hs₀_neg.ne (Real.exp_pos _).ne')
  refine ⟨P, I₂, I₂, noisyICASource, noisyICANoise, noisyICAObs I₂, u, hmodel, Matrix.PosDef.one,
    hA_pos, hB_pos, ?_⟩
  rw [chfContrast_eq_log_cos_sq_add_sin_sq P hmodel.measurable_obs u]
  set A := (∫ ω, Real.cos (u ⬝ᵥ noisyICAObs I₂ ω) ∂P) ^ 2
  set Bs := (∫ ω, Real.sin (u ⬝ᵥ noisyICAObs I₂ ω) ∂P) ^ 2
  let t : ℝ := -s₀ * r
  have ht0 : 0 < t := mul_pos (by linarith) (Real.exp_pos _)
  have ht1 : t < 1 := by
    simp only [t]; linarith [mul_nonneg (by linarith : 0 ≤ -s₀) (by linarith : 0 ≤ 1 - r)]
  have hBs_lt_one : Bs < 1 := by
    rw [show Bs = t ^ 2 by simp only [Bs, hsin_eq, t]; ring]
    linarith [mul_pos (by linarith : 0 < 1 - t) (by linarith : 0 < 1 + t)]
  have hlog_lt : Real.log A + Real.log Bs < Real.log (A + Bs) := by
    rw [← Real.log_mul hA_pos.ne' hB_pos.ne']
    exact Real.log_lt_log (mul_pos hA_pos hB_pos)
      (by linarith [mul_pos hA_pos (by linarith : 0 < 1 - Bs)])
  linarith

/-- `scalarContrast chfScalarFunctional` vanishes identically on centered Gaussians. -/
theorem scalarContrast_chfScalarFunctional_gaussianReal (v : ℝ≥0) (u : ℝ) :
    scalarContrast chfScalarFunctional (gaussianReal 0 v) u = 0 := by
  rw [scalarContrast_chfScalarFunctional, charFun_gaussianReal, integral_sq_gaussianReal_zero]
  have hexp : Complex.exp (↑u * ↑(0 : ℝ) * Complex.I - ↑v * ↑u ^ 2 / 2) =
      Complex.exp (Complex.ofReal (-((v : ℝ) * u ^ 2 / 2))) := by congr 1; push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal, ← Real.exp_nat_mul, Real.log_exp]; ring
/-- Evenness of `scalarContrast chfScalarFunctional μ`: it maps `-u` to its value at `u`. -/
theorem scalarContrast_chfScalarFunctional_neg (μ : Measure ℝ) (u : ℝ) :
    scalarContrast chfScalarFunctional μ (-u) = scalarContrast chfScalarFunctional μ u := by
  rw [scalarContrast_chfScalarFunctional, scalarContrast_chfScalarFunctional, charFun_neg,
    RingHomIsometric.norm_map, neg_sq]
@[simp, grind =] theorem chfContrast_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) : chfContrast P x (-u) = chfContrast P x u := by
  have hconj : (∫ ω, Complex.exp (Complex.I * ↑((-u) ⬝ᵥ x ω)) ∂P) =
      starRingEnd ℂ (∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P) := by
    rw [← integral_conj]; congr 1 with ω; rw [← Complex.exp_conj]; simp [neg_dotProduct]
  rw [chfContrast_def, chfContrast_def, hconj, RingHomIsometric.norm_map, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg]
private lemma contDiffAt_scalarContrast_chfScalarFunctional {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hmem : MemLp id 2 μ) {u : ℝ} (hu : charFun μ u ≠ 0) :
    ContDiffAt ℝ 2 (scalarContrast chfScalarFunctional μ) u := by
  have hcf : ContDiff ℝ 2 (charFun μ) := contDiff_charFun hmem
  have hN : ContDiff ℝ 2 (fun t : ℝ ↦ ‖charFun μ t‖ ^ 2) := by
    simp_rw [norm_sq_eq_re_sq_add_im_sq]
    exact ((Complex.reCLM.contDiff.comp hcf).pow 2).add ((Complex.imCLM.contDiff.comp hcf).pow 2)
  rw [funext (scalarContrast_chfScalarFunctional μ)]
  exact (hN.contDiffAt.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))).add (by fun_prop)
/-- For any probability measure `μ`, `scalarContrast chfScalarFunctional μ 0 = 0`. -/
theorem scalarContrast_chfScalarFunctional_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : scalarContrast chfScalarFunctional μ 0 = 0 := by
  simp [scalarContrast_chfScalarFunctional]

/-- First and second derivatives of `scalarContrast chfScalarFunctional μ` vanish at `0`. -/
theorem deriv_and_iteratedDeriv_two_chfScalarFunctional_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmem : MemLp id 2 μ) (hmean : ∫ s, s ∂μ = 0) :
    deriv (scalarContrast chfScalarFunctional μ) 0 = 0 ∧
      iteratedDeriv 2 (scalarContrast chfScalarFunctional μ) 0 = 0 := by
  let r : ℝ → ℝ := fun u ↦ (charFun μ u).re; let q : ℝ → ℝ := fun u ↦ (charFun μ u).im
  let N : ℝ → ℝ := fun u ↦ r u ^ 2 + q u ^ 2; let c : ℝ := ∫ s, s ^ 2 ∂μ
  have hcf : ContDiff ℝ 2 (charFun μ) := contDiff_charFun hmem
  have hr_cd : ContDiff ℝ 2 r := Complex.reCLM.contDiff.comp hcf
  have hq_cd : ContDiff ℝ 2 q := Complex.imCLM.contDiff.comp hcf
  have hN_cd : ContDiff ℝ 2 N := (hr_cd.pow 2).add (hq_cd.pow 2)
  have hN0 : N 0 = 1 := by simp [N, r, q]
  have hd_cf0 : deriv (charFun μ) 0 = 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_charFun_zero (hmem.mono_exponent (by norm_num))]
    simp [hmean]
  have hd2_cf0 : iteratedDeriv 2 (charFun μ) 0 = -↑c := by
    rw [iteratedDeriv_charFun_zero hmem]; simp [c]
  have hdr_eq : deriv r = Complex.reCLM ∘ deriv (charFun μ) := funext fun u ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      (hcf.differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hdq_eq : deriv q = Complex.imCLM ∘ deriv (charFun μ) := funext fun u ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
      (hcf.differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hdr0 : deriv r 0 = 0 := by simp [hdr_eq, hd_cf0]
  have hdq0 : deriv q 0 = 0 := by simp [hdq_eq, hd_cf0]
  have hcf' := ((hcf.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by simp : (1 : WithTop ℕ∞) ≠ 0)).hasDerivAt (x := 0)
  have hd2r0 : deriv (deriv r) 0 = -c := by
    rw [hdr_eq, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcf').deriv, ← iteratedDeriv_one,
      ← iteratedDeriv_succ', hd2_cf0]; simp
  have hd2q0 : deriv (deriv q) 0 = 0 := by
    rw [hdq_eq, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcf').deriv, ← iteratedDeriv_one,
      ← iteratedDeriv_succ', hd2_cf0]; simp
  have hdN : deriv N = fun u ↦ 2 * r u * deriv r u + 2 * q u * deriv q u := funext fun u ↦ by
    rw [((((hr_cd.differentiable (by simp)).differentiableAt.hasDerivAt (x := u)).fun_pow 2).fun_add
      (((hq_cd.differentiable (by simp)).differentiableAt.hasDerivAt (x := u)).fun_pow 2)).deriv]
    ring
  have hdN0 : deriv N 0 = 0 := by simp [hdN, hdr0, hdq0]
  have hd2N0 : deriv (deriv N) 0 = -2 * c := by
    have hr1 := (hr_cd.differentiable (by simp)).differentiableAt.hasDerivAt (x := 0)
    have hq1 := (hq_cd.differentiable (by simp)).differentiableAt.hasDerivAt (x := 0)
    have hr2 := ((hr_cd.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp : (1 : WithTop ℕ∞) ≠ 0)).hasDerivAt (x := 0)
    have hq2 := ((hq_cd.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp : (1 : WithTop ℕ∞) ≠ 0)).hasDerivAt (x := 0)
    rw [hdN, (((hr1.const_mul 2).fun_mul hr2).fun_add ((hq1.const_mul 2).fun_mul hq2)).deriv]
    simp [r, q, hdr0, hdq0, hd2r0, hd2q0]
  have hd_log_ev : deriv (fun u ↦ Real.log (N u)) =ᶠ[𝓝 0] fun u ↦ deriv N u / N u :=
    (hN_cd.continuous.continuousAt.eventually_ne (by rw [hN0]; exact one_ne_zero)).mono fun _ hu ↦
      (((hN_cd.differentiable (by simp)).differentiableAt).hasDerivAt.log hu).deriv
  have hd2_log0 : iteratedDeriv 2 (fun u ↦ Real.log (N u)) 0 = -2 * c := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_log_ev.deriv_eq]
    have hN' := ((hN_cd.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp : (1 : WithTop ℕ∞) ≠ 0)).hasDerivAt (x := 0)
    rw [(hN'.fun_div (hN_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      (by rw [hN0]; exact one_ne_zero)).deriv, hd2N0, hN0, hdN0]; ring
  have hsc_eq : scalarContrast chfScalarFunctional μ = fun u ↦ Real.log (N u) + u ^ 2 * c := by
    ext u; rw [scalarContrast_chfScalarFunctional, norm_sq_eq_re_sq_add_im_sq]
  have hlog_cd : ContDiffAt ℝ 2 (fun u ↦ Real.log (N u)) 0 :=
    hN_cd.contDiffAt.log (by rw [hN0]; exact one_ne_zero)
  rw [hsc_eq]; refine ⟨?_, ?_⟩
  · rw [((hlog_cd.differentiableAt (by simp)).hasDerivAt.fun_add
      ((hasDerivAt_pow 2 0).mul_const c)).deriv, hd_log_ev.self_of_nhds]; simp [hdN0, hN0]
  · rw [iteratedDeriv_fun_add hlog_cd (by fun_prop), hd2_log0, iteratedDeriv_two_quad c 0]; ring

/-- Univariate CGF contrast functional `Φ_CGF(μ) = cgf id μ 1 - (1 / 2) * ∫ s² dμ`. -/
noncomputable def cgfScalarFunctional (μ : Measure ℝ) : ℝ := cgf id μ 1 - (1 / 2) * ∫ s, s ^ 2 ∂μ
theorem cgfScalarFunctional_def (μ : Measure ℝ) :
    cgfScalarFunctional μ = cgf id μ 1 - (1 / 2) * ∫ s, s ^ 2 ∂μ := rfl
@[simp, grind =] theorem scalarContrast_cgfScalarFunctional (μ : Measure ℝ) (u : ℝ) :
    scalarContrast cgfScalarFunctional μ u = cgf id μ u - (1 / 2) * u ^ 2 * ∫ s, s ^ 2 ∂μ := by
  have hmgf : mgf id (μ.map (fun s ↦ u * s)) 1 = mgf id μ u := by
    rw [mgf_id_map (by fun_prop : Measurable fun s : ℝ ↦ u * s).aemeasurable,
      show (fun s : ℝ ↦ u * s) = fun s ↦ u * id s from rfl, mgf_const_mul, mul_one]
  rw [scalarContrast_def, cgfScalarFunctional_def, cgf, cgf, hmgf,
    integral_map (by fun_prop) (by fun_prop)]; simp_rw [mul_pow, integral_const_mul]; ring

/-- Multivariate CGF contrast `cgf (fun ω ↦ u ⬝ᵥ x ω) P 1 - (1 / 2) * uᵀ S u`. -/
noncomputable def cgfContrast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) : ℝ :=
  cgf (fun ω ↦ u ⬝ᵥ x ω) P 1 - (1 / 2) * (u ⬝ᵥ (icaSecondMoment P x *ᵥ u))
theorem cgfContrast_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) :
    cgfContrast P x u = cgf (fun ω ↦ u ⬝ᵥ x ω) P 1 - (1 / 2) * (u ⬝ᵥ (icaSecondMoment P x *ᵥ u)) :=
  rfl

/-- Consistency between `vecContrast cgfScalarFunctional` and `cgfContrast` for `L²` vectors. -/
theorem vecContrast_cgfScalarFunctional_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} {x : Ω → Fin k → ℝ} (hx_meas : Measurable x)
    (hx_L2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (u : Fin k → ℝ) :
    vecContrast cgfScalarFunctional P x u = cgfContrast P x u := by
  have hux := measurable_dotProduct_obs hx_meas u
  rw [vecContrast_def, cgfScalarFunctional_def, cgfContrast_def, cgf, cgf,
    mgf_id_map hux.aemeasurable, integral_map hux.aemeasurable (by fun_prop),
    integral_dotProduct_sq_eq P hx_L2 u]

/-- `scalarContrast cgfScalarFunctional` vanishes identically on centered Gaussians. -/
theorem scalarContrast_cgfScalarFunctional_gaussianReal (v : ℝ≥0) (u : ℝ) :
    scalarContrast cgfScalarFunctional (gaussianReal 0 v) u = 0 := by
  rw [scalarContrast_cgfScalarFunctional, cgf_gaussianReal HasLaw.id u,
    integral_sq_gaussianReal_zero]; ring
/-- For any probability measure `μ`, `scalarContrast cgfScalarFunctional μ 0 = 0`. -/
theorem scalarContrast_cgfScalarFunctional_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : scalarContrast cgfScalarFunctional μ 0 = 0 := by
  simp [scalarContrast_cgfScalarFunctional]

/-- First and second derivatives of `scalarContrast cgfScalarFunctional μ` vanish at `0`. -/
theorem deriv_and_iteratedDeriv_two_cgfScalarFunctional_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : 0 ∈ interior (integrableExpSet id μ)) (hmean : ∫ s, s ∂μ = 0) :
    deriv (scalarContrast cgfScalarFunctional μ) 0 = 0 ∧
      iteratedDeriv 2 (scalarContrast cgfScalarFunctional μ) 0 = 0 := by
  let c : ℝ := ∫ s, s ^ 2 ∂μ
  have hsc_eq : scalarContrast cgfScalarFunctional μ = fun u ↦ cgf id μ u - u ^ 2 * (c / 2) := by
    ext u; rw [scalarContrast_cgfScalarFunctional]; ring
  have hcgf_cd : ContDiffAt ℝ 2 (cgf id μ) 0 := contDiffAt_cgf_of_mem_interior h0
  have hd_cgf0 : deriv (cgf id μ) 0 = 0 := by rw [deriv_cgf_zero h0]; simp [hmean]
  have hd2_cgf0 : iteratedDeriv 2 (cgf id μ) 0 = c := by
    rw [← cumulant_def, cumulant_two_eq_variance h0,
      variance_eq_sub (memLp_of_mem_interior_integrableExpSet h0 2)]
    simp [c, Pi.pow_apply, hmean]
  rw [hsc_eq]; refine ⟨?_, ?_⟩
  · rw [((hcgf_cd.differentiableAt (by simp)).hasDerivAt.fun_sub
      ((hasDerivAt_pow 2 0).mul_const (c / 2))).deriv, hd_cgf0]; ring
  · rw [iteratedDeriv_fun_sub hcgf_cd (by fun_prop), hd2_cgf0, iteratedDeriv_two_quad (c / 2) 0]
    ring

section NoisyICACHFCGFAndTheoremA1
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}

/-- Under `IsNoisyICAModel`, `vecContrast chfScalarFunctional P x u` equals `chfContrast P x u`. -/
theorem IsNoisyICAModel.vecContrast_chfScalarFunctional_eq (h : IsNoisyICAModel P B z g x V)
    (u : Fin k → ℝ) : vecContrast chfScalarFunctional P x u = chfContrast P x u :=
  Papers.arxiv_2401_08468.vecContrast_chfScalarFunctional_eq P h.measurable_obs h.memLp_obs u
/-- Under `IsNoisyICAModel`, `chfContrast P x u` equals `log((∫ cos)² + (∫ sin)²) + uᵀ S u`. -/
theorem IsNoisyICAModel.chfContrast_eq_log_cos_sq_add_sin_sq (h : IsNoisyICAModel P B z g x V)
    (u : Fin k → ℝ) : chfContrast P x u =
      Real.log ((∫ ω, Real.cos (u ⬝ᵥ x ω) ∂P) ^ 2 + (∫ ω, Real.sin (u ⬝ᵥ x ω) ∂P) ^ 2) +
        u ⬝ᵥ (icaSecondMoment P x *ᵥ u) := by
  have := h.1
  exact Papers.arxiv_2401_08468.chfContrast_eq_log_cos_sq_add_sin_sq P h.measurable_obs u
/-- Under `IsNoisyICAModel`, `vecContrast cgfScalarFunctional P x u` equals `cgfContrast P x u`. -/
theorem IsNoisyICAModel.vecContrast_cgfScalarFunctional_eq (h : IsNoisyICAModel P B z g x V)
    (u : Fin k → ℝ) : vecContrast cgfScalarFunctional P x u = cgfContrast P x u :=
  Papers.arxiv_2401_08468.vecContrast_cgfScalarFunctional_eq P h.measurable_obs h.memLp_obs u

/-- Noisy-ICA additive separation of `chfContrast` when marginal source characteristic functions
are nonzero at `(Bᵀ *ᵥ u) l`. -/
theorem IsNoisyICAModel.chfContrast_eq_sum_scalarContrast (h : IsNoisyICAModel P B z g x V)
    {u : Fin k → ℝ} (hu : ∀ l, charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l) ≠ 0) :
    chfContrast P x u =
      ∑ l : Fin k, scalarContrast chfScalarFunctional (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l) := by
  have hzm : ∀ l : Fin k, Measurable (fun ω ↦ z ω l) := fun l ↦ (measurable_pi_apply l).comp h.2.2.1
  have hcf_l : ∀ l : Fin k, (∫ ω, Complex.exp (Complex.I * ↑((Bᵀ *ᵥ u) l * z ω l)) ∂P) =
      charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l) := fun l ↦ by
    rw [charFun_apply_real, integral_map (hzm l).aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by push_cast; rw [mul_comm])
  have hvar_l : ∀ l : Fin k, ∫ s, s ^ 2 ∂(P.map (fun ω ↦ z ω l)) = icaSourceVar P z l := fun l ↦ by
    rw [integral_map (hzm l).aemeasurable (by fun_prop), icaSourceVar_apply]
  have hnorm_sq : ‖∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P‖ ^ 2 =
      (∏ l : Fin k, ‖charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l)‖ ^ 2) *
        Real.exp (-(u ⬝ᵥ V *ᵥ u)) := by
    rw [h.charFun_obs_eq u, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]; simp_rw [hcf_l]
    congr 1; rw [show (-↑(u ⬝ᵥ V *ᵥ u) / 2 : ℂ) = Complex.ofReal (-(u ⬝ᵥ V *ᵥ u) / 2) by
      push_cast; ring, Complex.norm_exp_ofReal, ← Real.exp_nat_mul]; congr 1; ring
  have hprod_ne : (∏ l : Fin k, ‖charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l)‖ ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu l))
  rw [chfContrast_def, hnorm_sq, Real.log_mul hprod_ne (Real.exp_pos _).ne', Real.log_exp,
    Real.log_prod fun l _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu l)), h.secondMoment_eq,
    Matrix.add_mulVec, dotProduct_add, quadForm_mul_diagonal_mul_transpose]
  simp_rw [scalarContrast_chfScalarFunctional, hvar_l, Finset.sum_add_distrib]; linarith

/-- Noisy-ICA additive separation of `cgfContrast` on `integrableExpSet`. -/
theorem IsNoisyICAModel.cgfContrast_eq_sum_scalarContrast (h : IsNoisyICAModel P B z g x V)
    {u : Fin k → ℝ} (hu : ∀ l, (Bᵀ *ᵥ u) l ∈ integrableExpSet (fun ω ↦ z ω l) P) :
    cgfContrast P x u =
      ∑ l : Fin k, scalarContrast cgfScalarFunctional (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l) := by
  have hP := h.1; have hG_law := h.map_dotProduct_noise u; have hS_eq := h.secondMoment_eq
  rcases h with ⟨_, _, hmz, hmg, hind_z, _, _, _, hV, _, hind_zg, hx⟩
  let α : Fin k → ℝ := Bᵀ *ᵥ u; let Y : Fin k → Ω → ℝ := fun l ω ↦ α l * z ω l
  have hzm : ∀ l : Fin k, Measurable (fun ω ↦ z ω l) := fun l ↦ (measurable_pi_apply l).comp hmz
  have hind_Y : iIndepFun Y P := hind_z.comp (fun l s ↦ α l * s) fun l ↦ measurable_const_mul (α l)
  have hY_m : ∀ l : Fin k, Measurable (Y l) := fun l ↦ (hzm l).const_mul (α l)
  have hY_int : ∀ l : Fin k, Integrable (fun ω ↦ Real.exp (1 * Y l ω)) P := fun l ↦ by
    simpa [Y, α, one_mul, integrableExpSet] using hu l
  have hsum_int : Integrable (fun ω ↦ Real.exp (1 * (∑ l ∈ Finset.univ, Y l) ω)) P :=
    hind_Y.integrable_exp_mul_sum hY_m fun l _ ↦ hY_int l
  have hcgf_sum : cgf (∑ l ∈ Finset.univ, Y l) P 1 =
      ∑ l : Fin k, cgf id (P.map (fun ω ↦ z ω l)) (α l) := by
    rw [hind_Y.cgf_sum₀ (fun l ↦ (hY_m l).aemeasurable) fun l _ ↦ hY_int l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [cgf, cgf, mgf_id_map (hzm l).aemeasurable, show Y l = fun ω ↦ α l * z ω l from rfl,
      mgf_const_mul, mul_one]
  have hG_hasLaw : HasLaw (fun ω ↦ u ⬝ᵥ g ω) (gaussianReal 0 (u ⬝ᵥ V *ᵥ u).toNNReal) P :=
    ⟨(measurable_dotProduct_obs hmg u).aemeasurable, hG_law⟩
  have hG_map_int : Integrable (fun s : ℝ ↦ Real.exp (1 * s)) (P.map (fun ω ↦ u ⬝ᵥ g ω)) := by
    rw [hG_law]; exact integrable_exp_mul_gaussianReal 1
  have hG_int : Integrable (fun ω ↦ Real.exp (1 * (u ⬝ᵥ g ω))) P :=
    (integrable_map_measure hG_map_int.aestronglyMeasurable hG_hasLaw.aemeasurable).mp hG_map_int
  have hcgf_G : cgf (fun ω ↦ u ⬝ᵥ g ω) P 1 = (1 / 2) * (u ⬝ᵥ V *ᵥ u) := by
    rw [cgf_gaussianReal hG_hasLaw 1,
      Real.coe_toNNReal _ (by simpa using hV.dotProduct_mulVec_nonneg u)]; ring
  have hind_sg : IndepFun (∑ l ∈ Finset.univ, Y l) (fun ω ↦ u ⬝ᵥ g ω) P := by
    rw [show (∑ l ∈ Finset.univ, Y l) = (fun y : Fin k → ℝ ↦ ∑ l, α l * y l) ∘ z by ext ω; simp [Y]]
    exact hind_zg.comp (by fun_prop : Measurable fun y : Fin k → ℝ ↦ ∑ l, α l * y l)
      (measurable_dotProduct_obs measurable_id u)
  have hobs_dot : (fun ω ↦ u ⬝ᵥ x ω) = ((∑ l ∈ Finset.univ, Y l) + fun ω ↦ u ⬝ᵥ g ω) := by
    ext ω; simp only [Pi.add_apply, Finset.sum_apply, Y, α, hx ω, dotProduct_add,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
  have hvar_l : ∀ l : Fin k, ∫ s, s ^ 2 ∂(P.map (fun ω ↦ z ω l)) = icaSourceVar P z l := fun l ↦ by
    rw [integral_map (hzm l).aemeasurable (by fun_prop), icaSourceVar_apply]
  rw [cgfContrast_def, hobs_dot, hind_sg.cgf_add hsum_int hG_int, hcgf_sum, hcgf_G,
    hS_eq, Matrix.add_mulVec, dotProduct_add, quadForm_mul_diagonal_mul_transpose]
  simp_rw [scalarContrast_cgfScalarFunctional, hvar_l, Finset.sum_sub_distrib, α]
  have hsum_half : (∑ l : Fin k, (1 / 2) * (Bᵀ *ᵥ u) l ^ 2 * icaSourceVar P z l) =
      (1 / 2) * ∑ l : Fin k, (Bᵀ *ᵥ u) l ^ 2 * icaSourceVar P z l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Explicit quasi-orthogonal Hessian factorization of `chfContrast P x` at `u` when every
marginal source characteristic function is nonzero at `(Bᵀ *ᵥ u) l`. -/
theorem IsNoisyICAModel.hessianMat_chfContrast_eq (h : IsNoisyICAModel P B z g x V)
    {u : Fin k → ℝ} (hu : ∀ l, charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l) ≠ 0) :
    hessianMat (chfContrast P x) u = B * Matrix.diagonal
      (fun l ↦ iteratedDeriv 2 (scalarContrast chfScalarFunctional (P.map (fun ω ↦ z ω l)))
        ((Bᵀ *ᵥ u) l)) * Bᵀ := by
  have hP := h.1
  have hzm : ∀ l : Fin k, Measurable (fun ω ↦ z ω l) := fun l ↦ (measurable_pi_apply l).comp h.2.2.1
  have hprob_l : ∀ l : Fin k, IsProbabilityMeasure (P.map (fun ω ↦ z ω l)) :=
    fun l ↦ isProb_map (hzm l).aemeasurable
  have hmem_l : ∀ l : Fin k, MemLp id 2 (P.map (fun ω ↦ z ω l)) := fun l ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hzm l).aemeasurable).mpr (h.2.2.2.2.2.1 l)
  have hev_nz : ∀ᶠ w in 𝓝 u, ∀ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ w) l) ≠ 0 := by
    refine Filter.eventually_all.mpr fun l ↦ ?_
    have := hprob_l l
    have hcont : Continuous (fun w : Fin k → ℝ ↦
        charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ w) l)) := by
      simp_rw [← colCoordCLM_apply]; exact continuous_charFun.comp (colCoordCLM B l).continuous
    exact hcont.continuousAt.eventually_ne (hu l)
  exact hessianMat_eq_of_eventuallyEq_sum_comp
    (hev_nz.mono fun _ hw ↦ h.chfContrast_eq_sum_scalarContrast hw) fun l ↦ by
      have := hprob_l l; exact contDiffAt_scalarContrast_chfScalarFunctional (hmem_l l) (hu l)

/-- Existential quasi-orthogonal Hessian factorization `∇² chfContrast(u) = B diag(d_u) Bᵀ` when
marginal source characteristic functions do not vanish at `(Bᵀ *ᵥ u) l`. -/
theorem IsNoisyICAModel.exists_hessianMat_chfContrast_eq (h : IsNoisyICAModel P B z g x V)
    {u : Fin k → ℝ} (hu : ∀ l, charFun (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ u) l) ≠ 0) :
    ∃ d_u : Fin k → ℝ, hessianMat (chfContrast P x) u = B * Matrix.diagonal d_u * Bᵀ :=
  ⟨_, h.hessianMat_chfContrast_eq hu⟩
/-- Explicit quasi-orthogonal Hessian factorization of `cgfContrast P x` at `u` when
`(Bᵀ *ᵥ u) l ∈ interior (integrableExpSet id (P.map (z · l)))`. -/
theorem IsNoisyICAModel.hessianMat_cgfContrast_eq (h : IsNoisyICAModel P B z g x V) {u : Fin k → ℝ}
    (hu : ∀ l, (Bᵀ *ᵥ u) l ∈ interior (integrableExpSet id (P.map (fun ω ↦ z ω l)))) :
    hessianMat (cgfContrast P x) u = B * Matrix.diagonal
      (fun l ↦ iteratedDeriv 2 (cgf id (P.map (fun ω ↦ z ω l))) ((Bᵀ *ᵥ u) l) -
        icaSourceVar P z l) * Bᵀ := by
  have hzm : ∀ l : Fin k, Measurable (fun ω ↦ z ω l) := fun l ↦ (measurable_pi_apply l).comp h.2.2.1
  have hev_mem : ∀ᶠ w in 𝓝 u, ∀ l : Fin k,
      (Bᵀ *ᵥ w) l ∈ interior (integrableExpSet id (P.map (fun ω ↦ z ω l))) :=
    Filter.eventually_all.mpr fun l ↦ (by simp_rw [← colCoordCLM_apply]; exact
      (colCoordCLM B l).continuous.continuousAt : ContinuousAt (fun w ↦ (Bᵀ *ᵥ w) l) u).eventually
        (isOpen_interior.eventually_mem (hu l))
  have hev_eq : cgfContrast P x =ᶠ[𝓝 u] fun w ↦
      ∑ l : Fin k, scalarContrast cgfScalarFunctional (P.map (fun ω ↦ z ω l)) ((Bᵀ *ᵥ w) l) :=
    hev_mem.mono fun _ hw ↦ h.cgfContrast_eq_sum_scalarContrast fun l ↦ by
      rw [← integrableExpSet_id_map (hzm l).aemeasurable]; exact interior_subset (hw l)
  have hc : ∀ l : Fin k, ContDiffAt ℝ 2
      (scalarContrast cgfScalarFunctional (P.map (fun ω ↦ z ω l))) ((Bᵀ *ᵥ u) l) := fun l ↦ by
    rw [funext (scalarContrast_cgfScalarFunctional _)]
    exact (contDiffAt_cgf_of_mem_interior (hu l)).sub (by fun_prop)
  rw [hessianMat_eq_of_eventuallyEq_sum_comp hev_eq hc]; congr 3; ext l
  let c : ℝ := ∫ s, s ^ 2 ∂(P.map (fun ω ↦ z ω l))
  have hfn : scalarContrast cgfScalarFunctional (P.map (fun ω ↦ z ω l)) =
      fun t ↦ cgf id (P.map (fun ω ↦ z ω l)) t - t ^ 2 * (c / 2) := by
    ext t; rw [scalarContrast_cgfScalarFunctional]; ring
  rw [hfn, iteratedDeriv_fun_sub (contDiffAt_cgf_of_mem_interior (hu l)) (by fun_prop),
    iteratedDeriv_two_quad (c / 2), show c = icaSourceVar P z l by
      simp only [c]; rw [integral_map (hzm l).aemeasurable (by fun_prop), icaSourceVar_apply]]; ring
/-- Existential quasi-orthogonal Hessian factorization `∇² cgfContrast(u) = B diag(d_u) Bᵀ` when
`(Bᵀ *ᵥ u) l ∈ interior (integrableExpSet id (P.map (z · l)))`. -/
theorem IsNoisyICAModel.exists_hessianMat_cgfContrast_eq (h : IsNoisyICAModel P B z g x V)
    {u : Fin k → ℝ}
    (hu : ∀ l, (Bᵀ *ᵥ u) l ∈ interior (integrableExpSet id (P.map (fun ω ↦ z ω l)))) :
    ∃ d_u : Fin k → ℝ, hessianMat (cgfContrast P x) u = B * Matrix.diagonal d_u * Bᵀ :=
  ⟨_, h.hessianMat_cgfContrast_eq hu⟩
end NoisyICACHFCGFAndTheoremA1
/-- Univariate `2 * m`-th classical cumulant contrast functional `cumulant id (2 * m) μ`. -/
noncomputable def evenCumulantFunctional (m : ℕ) (μ : Measure ℝ) : ℝ := cumulant id (2 * m) μ
theorem evenCumulantFunctional_def (m : ℕ) (μ : Measure ℝ) :
    evenCumulantFunctional m μ = cumulant id (2 * m) μ := rfl
/-- Domain of centered probability laws with MGF defined on a neighborhood of `0`. -/
def evenCumulantDomain (m : ℕ) : Set (Measure ℝ) :=
  {μ : Measure ℝ | IsProbabilityMeasure μ ∧ MemLp id (2 * m : ℕ) μ ∧
    0 ∈ interior (integrableExpSet id μ) ∧ ∫ s, s ∂μ = 0}
theorem evenCumulantDomain_def (m : ℕ) : evenCumulantDomain m =
    {μ : Measure ℝ | IsProbabilityMeasure μ ∧ MemLp id (2 * m : ℕ) μ ∧
      0 ∈ interior (integrableExpSet id μ) ∧ ∫ s, s ∂μ = 0} := rfl
@[simp, grind =] theorem mem_evenCumulantDomain_iff {m : ℕ} {μ : Measure ℝ} :
    μ ∈ evenCumulantDomain m ↔ IsProbabilityMeasure μ ∧ MemLp id (2 * m : ℕ) μ ∧
      0 ∈ interior (integrableExpSet id μ) ∧ ∫ s, s ∂μ = 0 := Iff.rfl
/-- Centered probability laws with `0 ∈ interior (integrableExpSet id μ)` belong to
`evenCumulantDomain m`. -/
theorem mem_evenCumulantDomain_of_zero_mem_interior {m : ℕ} {μ : Measure ℝ}
    [hprob : IsProbabilityMeasure μ] (h0 : 0 ∈ interior (integrableExpSet id μ))
    (hmean : ∫ s, s ∂μ = 0) : μ ∈ evenCumulantDomain m := by
  refine ⟨hprob, ?_, h0, hmean⟩
  simpa using memLp_of_mem_interior_integrableExpSet h0 ((2 * m : ℕ) : ℝ≥0)
/-- Degree-`2m` monomial scaling `scalarContrast (evenCumulantFunctional m) μ u = u^(2m) κ_{2m}`. -/
theorem scalarContrast_evenCumulantFunctional (m : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (integrableExpSet id μ)) (u : ℝ) :
    scalarContrast (evenCumulantFunctional m) μ u = u ^ (2 * m) * cumulant id (2 * m) μ := by
  rw [scalarContrast_def, evenCumulantFunctional_def,
    cumulant_id_map (by fun_prop : Measurable fun s : ℝ ↦ u * s).aemeasurable]
  exact cumulant_const_mul h0 u (2 * m)

/-- Every even cumulant functional of order `2 * m` (`2 ≤ m`) satisfies `HasContrastProperties`. -/
theorem hasContrastProperties_evenCumulantFunctional {m : ℕ} (hm : 2 ≤ m) :
    HasContrastProperties (evenCumulantFunctional m) (evenCumulantDomain m) := by
  refine ⟨⟨fun v ↦ mem_evenCumulantDomain_of_zero_mem_interior (by simp) (by simp), ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro μ ⟨hprob, _, h0, hmean⟩ c
    have : IsProbabilityMeasure (μ.map (fun s ↦ c * s)) := isProb_map (by fun_prop)
    refine mem_evenCumulantDomain_of_zero_mem_interior ?_ ?_
    · rw [integrableExpSet_id_map (by fun_prop)]
      exact zero_mem_interior_integrableExpSet_const_mul h0 c
    · rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul, hmean, mul_zero]
  · intro Ω _ P hP X Y hXY hX hY ⟨_, _, h0X_map, hmeanX_map⟩ ⟨_, _, h0Y_map, hmeanY_map⟩
    have h0X : 0 ∈ interior (integrableExpSet X P) := by rwa [← integrableExpSet_id_map hX]
    have h0Y : 0 ∈ interior (integrableExpSet Y P) := by rwa [← integrableExpSet_id_map hY]
    have hXY_aem : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
    have : IsProbabilityMeasure (P.map (fun ω ↦ X ω + Y ω)) := isProb_map hXY_aem
    have h0XY_map : 0 ∈ interior (integrableExpSet id (P.map (fun ω ↦ X ω + Y ω))) := by
      rw [integrableExpSet_id_map hXY_aem]; exact hXY.zero_mem_interior_integrableExpSet_add h0X h0Y
    have hmeanXY : ∫ s, s ∂(P.map (fun ω ↦ X ω + Y ω)) = 0 := by
      have hmX : ∫ ω, X ω ∂P = 0 := by
        simpa using (integral_map hX (f := fun s : ℝ ↦ s)
          measurable_id.aestronglyMeasurable).symm.trans hmeanX_map
      have hmY : ∫ ω, Y ω ∂P = 0 := by
        simpa using (integral_map hY (f := fun s : ℝ ↦ s)
          measurable_id.aestronglyMeasurable).symm.trans hmeanY_map
      rw [integral_map hXY_aem (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable,
        integral_add (integrable_of_mem_interior_integrableExpSet h0X)
          (integrable_of_mem_interior_integrableExpSet h0Y), hmX, hmY, add_zero]
    refine ⟨mem_evenCumulantDomain_of_zero_mem_interior h0XY_map hmeanXY, fun u ↦ ?_⟩
    have : IsProbabilityMeasure (P.map X) := isProb_map hX
    have : IsProbabilityMeasure (P.map Y) := isProb_map hY
    rw [scalarContrast_evenCumulantFunctional m h0XY_map u,
      scalarContrast_evenCumulantFunctional m h0X_map u,
      scalarContrast_evenCumulantFunctional m h0Y_map u,
      cumulant_id_map hXY_aem, cumulant_id_map hX, cumulant_id_map hY,
      hXY.cumulant_fun_add h0X h0Y (2 * m), mul_add]
  · rintro μ ⟨hprob, _, h0, _⟩
    let κ : ℝ := cumulant id (2 * m) μ
    have hfn : scalarContrast (evenCumulantFunctional m) μ = fun u ↦ κ * u ^ (2 * m) := by
      ext u; rw [scalarContrast_evenCumulantFunctional m h0 u, mul_comm]
    rw [hfn]; refine ⟨by simp [show 2 * m ≠ 0 by omega], ?_, ?_⟩
    · rw [← iteratedDeriv_one, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp [show 1 ≠ 2 * m by omega]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp [show 2 ≠ 2 * m by omega]
  · intro u
    rw [scalarContrast_evenCumulantFunctional m (by simp) u,
      cumulant_id_gaussianReal_of_three_le 0 1 (by omega), mul_zero]
  · rintro μ ⟨hprob, _, h0, _⟩ u
    rw [scalarContrast_evenCumulantFunctional m h0 (-u),
      scalarContrast_evenCumulantFunctional m h0 u, pow_mul, neg_sq, ← pow_mul]

/-- Symmetric Rademacher law belongs to `evenCumulantDomain m` and has fourth cumulant `-2`. -/
theorem rademacherMeasure_mem_evenCumulantDomain (m : ℕ) :
    TauCeti.Probability.rademacherMeasure ∈ evenCumulantDomain m ∧
      evenCumulantFunctional 2 TauCeti.Probability.rademacherMeasure = -2 :=
  ⟨mem_evenCumulantDomain_of_zero_mem_interior zero_mem_interior_integrableExpSet_rademacherMeasure
    TauCeti.Probability.integral_id_rademacherMeasure, cumulant_id_rademacherMeasure_four⟩

end Papers.arxiv_2401_08468
