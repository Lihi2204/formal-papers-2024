module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.ActionFunctional.OnsagerMachlup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2406_15561.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2406_15561.FokkerPlanck

/-!
# Extended Level 2.5 Large Deviations and Girsanov/Radon–Nikodym Collapse

Formalization of §3.2.1–§3.2.2 (`:439–541`) of `arXiv:2406.15561v1`: multidimensional Markov/SID
level-2.5 current and rate integrand, Onsager–Machlup bridge, Girsanov/Radon–Nikodym algebraic
collapse, periodic 1D integration by parts, and sign/factor discrepancy disproofs.

## Main declarations

* `markovCurrent`, `level25Integrand`, `level25Integrand_eq_covNormSq`,
  `level25Integrand_nonneg`, `level25RateExtended`, `level25RateExtended_def`,
  `level25RateExtended_of_div_eq_zero`, `level25RateExtended_of_div_ne_zero`,
  `level25RateExtended_toReal_of_div_eq_zero`, `auxDrift_eq_current_add_logDeriv_iff`:
  probability current, level-2.5 integrand and extended rate functional, and auxiliary drift
  formula.
* `omActionC1_eq_integral`, `omActionC1_oneDim_constDrift`: Onsager–Machlup bridges.
* `radonNikodym_algebraic_step_520`, `radonNikodym_current_step_520`,
  `radonNikodym_current_step_528`, `radonNikodym_pointwise_collapse`,
  `radonNikodym_periodic_ibp_1d`: Girsanov/Radon–Nikodym algebraic collapse and periodic IBP.
* `erratum_omAction_div_coeff`, `erratum_radonNikodym_sign_520`,
  `erratum_radonNikodym_sign_528`: source-discrepancy disproofs for Eqs. (50)–(52).

## Source correspondence & errata

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`):
  §3.2.1–§3.2.2 Eqs. (41)–(52) (`:439–541`).
* Eq. (50) (`:515`): writes `+(1/2) ∇ · F` inside `(1/2)[...]` (coefficient `1/4` vs `1/2`).
* Eqs. (51)–(52) (`:520`, `:528`): reverse sign on `(F - F̃)·D⁻¹(F + F̃)` and the `:528` analogue.
-/

public section

noncomputable section

open MeasureTheory Set Filter PaperLib
open scoped Real Topology InnerProductSpace

namespace Papers.arxiv_2406_15561

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ

private abbrev e1 (θ : ℝ) : Euc(1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)

private lemma e1_apply (θ : ℝ) (i : Fin 1) : e1 θ i = θ := rfl

private lemma e1_zero : e1 0 = 0 := by ext i; simp

private lemma inner_e1_one_inv (a b : ℝ) :
    ⟪e1 a, Matrix.toEuclideanLin (1 : Mat(1))⁻¹ (e1 b)⟫_ℝ = a * b := by
  rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma inv_diagonal_const {d : ℕ} {a : ℝ} (ha : a ≠ 0) :
    (Matrix.diagonal (fun _ : Fin d ↦ a))⁻¹ = Matrix.diagonal (fun _ : Fin d ↦ a⁻¹) :=
  Matrix.inv_eq_right_inv (by simp [Matrix.diagonal_mul_diagonal, ha])

private lemma ci {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable f volume 0 (2 * π) := hf.intervalIntegrable _ _

private lemma ae_Ioo_of_Ioc {a b : ℝ} : ∀ᵐ t ∂volume, t ∈ Ioc a b → t ∈ Ioo a b := by
  rw [ae_iff]
  have hsub : {t | ¬(t ∈ Ioc a b → t ∈ Ioo a b)} ⊆ ({b} : Set ℝ) := fun t ht ↦ by
    simp only [not_imp, mem_Ioc, mem_Ioo, not_and, not_lt] at ht
    exact le_antisymm ht.1.2 (ht.2 ht.1.1)
  exact measure_mono_null hsub (measure_singleton b)

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hfun : (fun t ↦ f (t + T)) = f := funext hf
  have hcomp : deriv (fun t ↦ f (t + T)) θ = deriv f (θ + T) := by
    simpa using deriv_comp_add_const f T θ
  rw [← hcomp, hfun]

/-! ### Section 3.2.1–3.2.2: Multidimensional Markov & SID Level 2.5 -/

/-- Stationary probability current `J_{F,ρ}(x) = ρ(x) F(x) - (1 / 2) D ∇ρ(x)` on `ℝ^d`
(Eq. (43)). -/
@[nolint defsWithUnderscore]
def markovCurrent {d : ℕ} (F : Euc(d) → Euc(d)) (D : Mat(d))
    (ρ : Euc(d) → ℝ) (x : Euc(d)) : Euc(d) :=
  ρ x • F x - (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x)

/-- Function-level unfolding of `markovCurrent`. -/
theorem markovCurrent_def {d : ℕ} (F : Euc(d) → Euc(d)) (D : Mat(d)) (ρ : Euc(d) → ℝ) :
    markovCurrent F D ρ =
      fun x ↦ ρ x • F x - (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x) := by rfl

/-- Pointwise evaluation of `markovCurrent`. -/
@[simp] theorem markovCurrent_apply {d : ℕ} (F : Euc(d) → Euc(d)) (D : Mat(d))
    (ρ : Euc(d) → ℝ) (x : Euc(d)) :
    markovCurrent F D ρ x =
      ρ x • F x - (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x) := by rfl

/-- Extended level-2.5 rate integrand `(1 / 2) ρ(x)⁻¹ ⟪j(x) - J(x), D⁻¹ (j(x) - J(x))⟫`
(Eqs. (42), (53)). -/
@[nolint defsWithUnderscore]
def level25Integrand {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) (j : Euc(d) → Euc(d)) (x : Euc(d)) : ℝ :=
  (1 / 2 : ℝ) * (ρ x)⁻¹ *
    ⟪j x - markovCurrent F D ρ x,
      Matrix.toEuclideanLin D⁻¹ (j x - markovCurrent F D ρ x)⟫_ℝ

/-- Function-level unfolding of `level25Integrand`. -/
theorem level25Integrand_def {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) (j : Euc(d) → Euc(d)) :
    level25Integrand D F ρ j = fun x ↦ (1 / 2 : ℝ) * (ρ x)⁻¹ *
      ⟪j x - markovCurrent F D ρ x,
        Matrix.toEuclideanLin D⁻¹ (j x - markovCurrent F D ρ x)⟫_ℝ := by rfl

/-- Pointwise evaluation of `level25Integrand`. -/
@[simp] theorem level25Integrand_apply {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) (j : Euc(d) → Euc(d)) (x : Euc(d)) :
    level25Integrand D F ρ j x = (1 / 2 : ℝ) * (ρ x)⁻¹ *
      ⟪j x - markovCurrent F D ρ x,
        Matrix.toEuclideanLin D⁻¹ (j x - markovCurrent F D ρ x)⟫_ℝ := by rfl

/-- Bridge from `level25Integrand` to `ProbabilityTheory.covNormSq`. -/
theorem level25Integrand_eq_covNormSq {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) (j : Euc(d) → Euc(d)) (x : Euc(d)) :
    level25Integrand D F ρ j x =
      (1 / 2 : ℝ) * (ρ x)⁻¹ *
        ProbabilityTheory.covNormSq (fun _ ↦ D) x (j x - markovCurrent F D ρ x) := by
  simp only [level25Integrand_apply, ProbabilityTheory.covNormSq_apply,
    ProbabilityTheory.covInner_apply]

/-- Nonnegativity of `level25Integrand` for positive-definite `D` and nonnegative `ρ`. -/
theorem level25Integrand_nonneg {d : ℕ} {D : Mat(d)} (hD : D.PosDef) (F : Euc(d) → Euc(d))
    {ρ : Euc(d) → ℝ} (j : Euc(d) → Euc(d)) (x : Euc(d)) (hρ : 0 ≤ ρ x) :
    0 ≤ level25Integrand D F ρ j x := by
  rw [level25Integrand_eq_covNormSq]
  exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hρ))
    (ProbabilityTheory.covNormSq_nonneg hD _)

/-- Extended level-2.5 large deviation rate functional `I_{2.5}[ρ, j]` on `ℝ^d`
(Eqs. (42), (53), `:452`, `:535`): equals `(1 / 2) ∫ (j - J_{F,ρ}) · (ρ D)⁻¹ (j - J_{F,ρ}) dx`
when `D` is positive definite, `ρ` is differentiable and strictly positive, `j` is differentiable
with `∇ · j = 0`, and the integrand is integrable, and `⊤` otherwise. -/
@[nolint defsWithUnderscore]
def level25RateExtended {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) (j : Euc(d) → Euc(d)) : ENNReal :=
  @ite ENNReal
    (D.PosDef ∧ Differentiable ℝ ρ ∧ (∀ x : Euc(d), 0 < ρ x) ∧
      Differentiable ℝ j ∧ (∀ x : Euc(d), ProbabilityTheory.vecFieldDiv j x = 0) ∧
      Integrable (level25Integrand D F ρ j))
    (Classical.propDecidable _) (ENNReal.ofReal (∫ x : Euc(d), level25Integrand D F ρ j x)) ⊤

/-- Unfolding of `level25RateExtended`. -/
theorem level25RateExtended_def {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) (j : Euc(d) → Euc(d)) :
    level25RateExtended D F ρ j =
      @ite ENNReal
        (D.PosDef ∧ Differentiable ℝ ρ ∧ (∀ x : Euc(d), 0 < ρ x) ∧
          Differentiable ℝ j ∧ (∀ x : Euc(d), ProbabilityTheory.vecFieldDiv j x = 0) ∧
          Integrable (level25Integrand D F ρ j))
        (Classical.propDecidable _)
        (ENNReal.ofReal (∫ x : Euc(d), level25Integrand D F ρ j x)) ⊤ := by rfl

/-- When `D` is positive definite, `ρ` is differentiable and strictly positive, `j` is
differentiable and divergence-free (`∇ · j = 0`), and `level25Integrand D F ρ j` is integrable,
`level25RateExtended` reduces to the finite `ENNReal.ofReal` integral of `level25Integrand`. -/
theorem level25RateExtended_of_div_eq_zero {d : ℕ} {D : Mat(d)} (hD : D.PosDef)
    (F : Euc(d) → Euc(d)) {ρ : Euc(d) → ℝ} (hρ_diff : Differentiable ℝ ρ)
    (hρ_pos : ∀ x : Euc(d), 0 < ρ x) {j : Euc(d) → Euc(d)}
    (hj_diff : Differentiable ℝ j) (hdiv : ∀ x : Euc(d), ProbabilityTheory.vecFieldDiv j x = 0)
    (hint : Integrable (level25Integrand D F ρ j)) :
    level25RateExtended D F ρ j = ENNReal.ofReal (∫ x : Euc(d), level25Integrand D F ρ j x) := by
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
    fun h ↦ absurd ⟨hD, hρ_diff, hρ_pos, hj_diff, hdiv, hint⟩ h

/-- When `j` is not divergence-free, `level25RateExtended` takes the value `⊤`. -/
@[simp] theorem level25RateExtended_of_div_ne_zero {d : ℕ} (D : Mat(d)) (F : Euc(d) → Euc(d))
    (ρ : Euc(d) → ℝ) {j : Euc(d) → Euc(d)}
    (hdiv : ¬ ∀ x : Euc(d), ProbabilityTheory.vecFieldDiv j x = 0) :
    level25RateExtended D F ρ j = ⊤ := by
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
    fun h ↦ absurd h.2.2.2.2.1 hdiv

/-- Finite `.toReal` evaluation of `level25RateExtended` for positive-definite `D`,
differentiable strictly positive `ρ`, integrable `level25Integrand`, and differentiable
divergence-free `j`. -/
theorem level25RateExtended_toReal_of_div_eq_zero {d : ℕ} {D : Mat(d)} (hD : D.PosDef)
    (F : Euc(d) → Euc(d)) {ρ : Euc(d) → ℝ} (hρ_diff : Differentiable ℝ ρ)
    (hρ_pos : ∀ x : Euc(d), 0 < ρ x) {j : Euc(d) → Euc(d)}
    (hj_diff : Differentiable ℝ j) (hint : Integrable (level25Integrand D F ρ j))
    (hdiv : ∀ x : Euc(d), ProbabilityTheory.vecFieldDiv j x = 0) :
    (level25RateExtended D F ρ j).toReal = ∫ x : Euc(d), level25Integrand D F ρ j x := by
  have hnn : 0 ≤ᶠ[ae volume] level25Integrand D F ρ j :=
    Filter.Eventually.of_forall fun x ↦ level25Integrand_nonneg hD F j x (hρ_pos x).le
  rw [level25RateExtended_of_div_eq_zero hD F hρ_diff hρ_pos hj_diff hdiv hint,
    ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]

private lemma gradient_log_comp {d : ℕ} {ρ : Euc(d) → ℝ} {x : Euc(d)}
    (hρ_pos : 0 < ρ x) (hρ_diff : DifferentiableAt ℝ ρ x) :
    gradient (Real.log ∘ ρ) x = (ρ x)⁻¹ • gradient ρ x := by
  have hfd : HasFDerivAt (Real.log ∘ ρ) ((ρ x)⁻¹ • fderiv ℝ ρ x) x := by
    convert (Real.hasDerivAt_log hρ_pos.ne').hasFDerivAt.comp x hρ_diff.hasFDerivAt using 1
    ext v; simp [smul_eq_mul, mul_comm]
  rw [gradient, hfd.fderiv, map_smul]; rfl

/-- Auxiliary Markov drift formula (Eq. (45)): `j(x) = J_{F̃,ρ}(x)` holds if and only if
`F̃(x) = ρ(x)⁻¹ j(x) + (1 / 2) D ∇ ln ρ(x)`. -/
theorem auxDrift_eq_current_add_logDeriv_iff {d : ℕ} (D : Mat(d))
    {ρ : Euc(d) → ℝ} {j auxF : Euc(d) → Euc(d)} {x : Euc(d)}
    (hρ_pos : 0 < ρ x) (hρ_diff : DifferentiableAt ℝ ρ x) :
    j x = markovCurrent auxF D ρ x ↔
      auxF x = (ρ x)⁻¹ • j x +
        (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient (Real.log ∘ ρ) x) := by
  rw [markovCurrent_apply, gradient_log_comp hρ_pos hρ_diff, map_smul, smul_comm (1 / 2 : ℝ)]
  have hne : ρ x ≠ 0 := hρ_pos.ne'
  constructor
  · intro hj
    have h1 : ρ x • auxF x = j x + (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x) := by
      rw [hj]; abel
    calc auxF x = (ρ x)⁻¹ • (ρ x • auxF x) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (ρ x)⁻¹ • (j x + (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x)) := by rw [h1]
      _ = (ρ x)⁻¹ • j x + (ρ x)⁻¹ • ((1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x)) :=
          smul_add _ _ _
  · intro hF
    calc j x = ρ x • ((ρ x)⁻¹ • j x) := by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      _ = ρ x • (auxF x - (ρ x)⁻¹ • ((1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x))) := by
          rw [hF, add_sub_cancel_right]
      _ = ρ x • auxF x - ρ x • ((ρ x)⁻¹ • ((1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x))) :=
          smul_sub _ _ _
      _ = ρ x • auxF x - (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x) := by
          rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Bridge from `ProbabilityTheory.omActionC1` (with `σ = 1` and constant covariance `D`) to
the standard Itô Onsager–Machlup action integral on `[0, T]`. -/
theorem omActionC1_eq_integral {d : ℕ} {T : ℝ} (hT : 0 < T) (D : Mat(d))
    {b : Euc(d) → Euc(d)} (hb : ContDiff ℝ 1 b) {φ : ℝ → Euc(d)}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    ProbabilityTheory.omActionC1 T 1 b (fun _ ↦ D) φ =
      ∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * ⟪deriv φ t - b (φ t),
            Matrix.toEuclideanLin D⁻¹ (deriv φ t - b (φ t))⟫_ℝ +
          (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv b (φ t)) := by
  rw [ProbabilityTheory.omActionC1_apply, ProbabilityTheory.fwActionC1_apply,
    ProbabilityTheory.omDivPenalty_apply, one_pow]
  have hdiv_int : IntervalIntegrable (fun t ↦ ProbabilityTheory.vecFieldDiv b (φ t))
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (((ProbabilityTheory.continuous_vecFieldDiv hb).comp_continuousOn
        hφ.continuousOn).integrableOn_compact isCompact_Icc)
  have hcov_ae :
      ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
        ProbabilityTheory.covNormSq (fun _ ↦ D) (φ t) (derivWithin φ (Icc 0 T) t - b (φ t)) =
          ⟪deriv φ t - b (φ t), Matrix.toEuclideanLin D⁻¹ (deriv φ t - b (φ t))⟫_ℝ := by
    rw [uIoc_of_le hT.le]
    filter_upwards [ae_Ioo_of_Ioc (a := 0) (b := T)] with t ht hIoc
    rw [ProbabilityTheory.covNormSq_apply, ProbabilityTheory.covInner_apply,
      derivWithin_of_mem_nhds (Icc_mem_nhds (ht hIoc).1 (ht hIoc).2)]
  have hkin_cont : ContinuousOn
      (fun t ↦ ProbabilityTheory.covNormSq (fun _ ↦ D) (φ t)
        (derivWithin φ (Icc 0 T) t - b (φ t))) (Icc 0 T) := by
    have hdiff := (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).sub
      (hb.continuous.comp_continuousOn hφ.continuousOn)
    have hL : Continuous (Matrix.toEuclideanLin D⁻¹) :=
      (Matrix.toEuclideanLin D⁻¹).continuous_of_finiteDimensional
    simp_rw [ProbabilityTheory.covNormSq_apply, ProbabilityTheory.covInner_apply]
    exact continuous_inner.comp_continuousOn (hdiff.prodMk (hL.comp_continuousOn hdiff))
  have hkin_int' : IntervalIntegrable
      (fun t ↦ ⟪deriv φ t - b (φ t), Matrix.toEuclideanLin D⁻¹ (deriv φ t - b (φ t))⟫_ℝ)
      volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (hkin_cont.integrableOn_compact isCompact_Icc)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hcov_ae)
  rw [intervalIntegral.integral_congr_ae hcov_ae,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hkin_int'.const_mul _) (hdiv_int.const_mul _)]

/-- 1D Onsager–Machlup bridge for a `C¹` path `φ : ℝ → Euc(1)` with constant drift `b₀` and
diagonal diffusion `D`: `D⁻¹ * omActionC1 T 1 (fun _ ↦ b₀) (fun _ ↦ 1) φ` agrees with
`omActionC1 T 1 (fun _ ↦ b₀) (fun _ ↦ Matrix.diagonal (fun _ ↦ D)) φ` and the 1D integral
`(1 / (2 * D)) * ∫_0^T (φ' - b₀)²`. -/
theorem omActionC1_oneDim_constDrift {T D : ℝ} (hT : 0 < T) (hD : D ≠ 0) (b₀ : Euc(1))
    {φ : ℝ → Euc(1)} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    D⁻¹ * ProbabilityTheory.omActionC1 T 1 (fun _ ↦ b₀) (fun _ ↦ (1 : Mat(1))) φ =
      ProbabilityTheory.omActionC1 T 1 (fun _ ↦ b₀)
        (fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ D)) φ ∧
    ProbabilityTheory.omActionC1 T 1 (fun _ ↦ b₀)
        (fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ D)) φ =
      (1 / (2 * D)) * ∫ t in (0 : ℝ)..T, (deriv (fun s ↦ φ s 0) t - b₀ 0) ^ 2 := by
  let Q : Mat(1) := Matrix.diagonal (fun _ : Fin 1 ↦ D)
  have h1 := omActionC1_eq_integral hT (1 : Mat(1)) (contDiff_const (c := b₀)) hφ
  have h2 := omActionC1_eq_integral hT Q (contDiff_const (c := b₀)) hφ
  have hdiv0 : ∀ x : Euc(1), ProbabilityTheory.vecFieldDiv (fun _ : Euc(1) ↦ b₀) x = 0 :=
    fun x ↦ ProbabilityTheory.vecFieldDiv_const b₀ x
  have hinner1 : ∀ v : Euc(1),
      ⟪v, Matrix.toEuclideanLin (1 : Mat(1))⁻¹ v⟫_ℝ = (v 0) ^ 2 := fun v ↦ by
    rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one, sq]
  have hinnerQ : ∀ v : Euc(1), ⟪v, Matrix.toEuclideanLin Q⁻¹ v⟫_ℝ = D⁻¹ * (v 0) ^ 2 := fun v ↦ by
    rw [show Q⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ D⁻¹) from inv_diagonal_const hD,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_one, Matrix.mulVec_diagonal]
    ring
  have hderiv_ae : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      (deriv φ t 0 - b₀ 0) ^ 2 = (deriv (fun s ↦ φ s 0) t - b₀ 0) ^ 2 := by
    rw [uIoc_of_le hT.le]
    filter_upwards [ae_Ioo_of_Ioc (a := 0) (b := T)] with t ht hIoc
    have hdiff_at : DifferentiableAt ℝ φ t :=
      (hφ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds (ht hIoc).1 (ht hIoc).2)
    have hcomp : HasDerivAt (fun s ↦ φ s 0) (deriv φ t 0) t :=
      (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        hdiff_at.hasDerivAt
    rw [hcomp.deriv]
  simp_rw [hdiv0, mul_zero, add_zero, hinner1, hinnerQ, PiLp.sub_apply] at h1 h2
  have h2' : ProbabilityTheory.omActionC1 T 1 (fun _ ↦ b₀) (fun _ ↦ Q) φ =
      (1 / (2 * D)) * ∫ t in (0 : ℝ)..T, (deriv (fun s ↦ φ s 0) t - b₀ 0) ^ 2 := by
    rw [h2, show (fun t ↦ (1 / 2 : ℝ) * (D⁻¹ * (deriv φ t 0 - b₀ 0) ^ 2)) =
        fun t ↦ (1 / (2 * D)) * (deriv φ t 0 - b₀ 0) ^ 2 from
        funext fun t ↦ by field_simp [hD],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae hderiv_ae]
  have h1' : D⁻¹ * ProbabilityTheory.omActionC1 T 1 (fun _ ↦ b₀) (fun _ ↦ (1 : Mat(1))) φ =
      (1 / (2 * D)) * ∫ t in (0 : ℝ)..T, (deriv (fun s ↦ φ s 0) t - b₀ 0) ^ 2 := by
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae hderiv_ae]
    field_simp [hD]
  exact ⟨h1'.trans h2'.symm, h2'⟩

private lemma covInner_symm {d : ℕ} {D : Mat(d)} (hD : D.IsSymm) (u w : Euc(d)) :
    ⟪u, Matrix.toEuclideanLin D⁻¹ w⟫_ℝ = ⟪w, Matrix.toEuclideanLin D⁻¹ u⟫_ℝ := by
  have h := ProbabilityTheory.covInner_comm (Q := fun _ ↦ D) (x := 0) hD u w
  simpa only [ProbabilityTheory.covInner_apply] using h

private lemma inner_toEuclideanLin_mul_inv {d : ℕ} {D : Mat(d)} (hD : D.PosDef)
    (u w : Euc(d)) :
    ⟪Matrix.toEuclideanLin D u, Matrix.toEuclideanLin D⁻¹ w⟫_ℝ = ⟪u, w⟫_ℝ := by
  have hinv : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hD.isHermitian.eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma vecFieldDiv_smul_vec {d : ℕ} {ρ : Euc(d) → ℝ} {w : Euc(d) → Euc(d)}
    {x : Euc(d)} (hρ : DifferentiableAt ℝ ρ x) (hw : DifferentiableAt ℝ w x) :
    ProbabilityTheory.vecFieldDiv (fun y ↦ ρ y • w y) x =
      ⟪gradient ρ x, w x⟫_ℝ + ρ x * ProbabilityTheory.vecFieldDiv w x := by
  rw [ProbabilityTheory.vecFieldDiv_apply, ProbabilityTheory.vecFieldDiv_apply]
  have hfd : fderiv ℝ (fun y ↦ ρ y • w y) x =
      ρ x • fderiv ℝ w x + (fderiv ℝ ρ x).smulRight (w x) := fderiv_smul hρ hw
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ ρ y • w y) x (EuclideanSpace.single i 1) i =
        gradient ρ x i * w x i + ρ x * fderiv ℝ w x (EuclideanSpace.single i 1) i := fun i ↦ by
    have hgrad_i : gradient ρ x i = fderiv ℝ ρ x (EuclideanSpace.single i 1) := by
      have h1 : ⟪gradient ρ x, EuclideanSpace.single i 1⟫_ℝ = gradient ρ x i := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hfd]; simp [hgrad_i, mul_comm, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Algebraic Girsanov / Radon–Nikodym expansion (`:515 → :520`) for symmetric diffusion matrix
`D`: subtracting the Itô Onsager–Machlup actions of `F` and `F̃` along velocity `v` yields
`-⟪v, D⁻¹ (F̃ - F)⟫ - (1 / 2) [ div(F - F̃) + ⟪F - F̃, D⁻¹ (F + F̃)⟫ ]`. -/
theorem radonNikodym_algebraic_step_520 {d : ℕ} {D : Mat(d)} (hDsymm : D.IsSymm)
    {F Ftilde : Euc(d) → Euc(d)} {x v : Euc(d)}
    (hF : DifferentiableAt ℝ F x) (hFt : DifferentiableAt ℝ Ftilde x) :
    -((1 / 2 : ℝ) * ⟪v - F x, Matrix.toEuclideanLin D⁻¹ (v - F x)⟫_ℝ +
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv F x) +
      ((1 / 2 : ℝ) * ⟪v - Ftilde x, Matrix.toEuclideanLin D⁻¹ (v - Ftilde x)⟫_ℝ +
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv Ftilde x) =
      -⟪v, Matrix.toEuclideanLin D⁻¹ (Ftilde x - F x)⟫_ℝ -
        (1 / 2 : ℝ) * (ProbabilityTheory.vecFieldDiv (fun y ↦ F y - Ftilde y) x +
          ⟪F x - Ftilde x, Matrix.toEuclideanLin D⁻¹ (F x + Ftilde x)⟫_ℝ) := by
  have hdiv : ProbabilityTheory.vecFieldDiv (fun y ↦ F y - Ftilde y) x =
      ProbabilityTheory.vecFieldDiv F x - ProbabilityTheory.vecFieldDiv Ftilde x := by
    rw [show (fun y ↦ F y - Ftilde y) = F + (-Ftilde) from funext fun y ↦ sub_eq_add_neg _ _,
      ProbabilityTheory.vecFieldDiv_add hF hFt.neg, ProbabilityTheory.vecFieldDiv_neg]
    ring
  let L := Matrix.toEuclideanLin D⁻¹
  have hsymm : ∀ a b : Euc(d), ⟪a, L b⟫_ℝ = ⟪b, L a⟫_ℝ := covInner_symm hDsymm
  have h1 : ⟪v - F x, L (v - F x)⟫_ℝ =
      ⟪v, L v⟫_ℝ - 2 * ⟪v, L (F x)⟫_ℝ + ⟪F x, L (F x)⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsymm (F x) v]; ring
  have h2 : ⟪v - Ftilde x, L (v - Ftilde x)⟫_ℝ =
      ⟪v, L v⟫_ℝ - 2 * ⟪v, L (Ftilde x)⟫_ℝ + ⟪Ftilde x, L (Ftilde x)⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsymm (Ftilde x) v]; ring
  have h3 : ⟪v, L (Ftilde x - F x)⟫_ℝ = ⟪v, L (Ftilde x)⟫_ℝ - ⟪v, L (F x)⟫_ℝ := by
    rw [map_sub, inner_sub_right]
  have h4 : ⟪F x - Ftilde x, L (F x + Ftilde x)⟫_ℝ =
      ⟪F x, L (F x)⟫_ℝ - ⟪Ftilde x, L (Ftilde x)⟫_ℝ := by
    simp only [map_add, inner_sub_left, inner_add_right, hsymm (Ftilde x) (F x)]; ring
  change -((1 / 2 : ℝ) * ⟪v - F x, L (v - F x)⟫_ℝ +
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv F x) +
      ((1 / 2 : ℝ) * ⟪v - Ftilde x, L (v - Ftilde x)⟫_ℝ +
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv Ftilde x) =
    -⟪v, L (Ftilde x - F x)⟫_ℝ -
      (1 / 2 : ℝ) * (ProbabilityTheory.vecFieldDiv (fun y ↦ F y - Ftilde y) x +
        ⟪F x - Ftilde x, L (F x + Ftilde x)⟫_ℝ)
  rw [hdiv, h1, h2, h3, h4]; ring

/-- Density-weighted form of `radonNikodym_algebraic_step_520` when `j(x) = ρ(x) • v`. -/
theorem radonNikodym_current_step_520 {d : ℕ} {D : Mat(d)} (hDsymm : D.IsSymm)
    {F Ftilde : Euc(d) → Euc(d)} {ρ : Euc(d) → ℝ} {j : Euc(d) → Euc(d)} {x v : Euc(d)}
    (hj : j x = ρ x • v) (hF : DifferentiableAt ℝ F x) (hFt : DifferentiableAt ℝ Ftilde x) :
    ρ x * (-((1 / 2 : ℝ) * ⟪v - F x, Matrix.toEuclideanLin D⁻¹ (v - F x)⟫_ℝ +
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv F x) +
      ((1 / 2 : ℝ) * ⟪v - Ftilde x, Matrix.toEuclideanLin D⁻¹ (v - Ftilde x)⟫_ℝ +
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv Ftilde x)) =
      -⟪j x, Matrix.toEuclideanLin D⁻¹ (Ftilde x - F x)⟫_ℝ -
        (ρ x / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ F y - Ftilde y) x +
          ⟪F x - Ftilde x, Matrix.toEuclideanLin D⁻¹ (F x + Ftilde x)⟫_ℝ) := by
  rw [radonNikodym_algebraic_step_520 hDsymm hF hFt, hj, real_inner_smul_left]; ring

/-- Substitution step (`:520 → :528`): substituting `j = J_{F̃, ρ}` rewrites the RHS of
`radonNikodym_current_step_520` in terms of `u = ρ⁻¹ • (j - J_{F, ρ})` with a `+` sign on
`⟪u, D⁻¹ (u - 2 • F̃)⟫`. -/
theorem radonNikodym_current_step_528 {d : ℕ} (D : Mat(d))
    {F Ftilde : Euc(d) → Euc(d)} {ρ : Euc(d) → ℝ} {j : Euc(d) → Euc(d)}
    (hρ_pos : ∀ y, 0 < ρ y) (hj : ∀ y, j y = markovCurrent Ftilde D ρ y) (x : Euc(d)) :
    let u : Euc(d) → Euc(d) := fun y ↦ (ρ y)⁻¹ • (j y - markovCurrent F D ρ y);
    -⟪j x, Matrix.toEuclideanLin D⁻¹ (Ftilde x - F x)⟫_ℝ -
        (ρ x / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ F y - Ftilde y) x +
          ⟪F x - Ftilde x, Matrix.toEuclideanLin D⁻¹ (F x + Ftilde x)⟫_ℝ) =
      -(⟪j x, Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ +
        (ρ x / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ -u y) x +
          ⟪u x, Matrix.toEuclideanLin D⁻¹ (u x - 2 • Ftilde x)⟫_ℝ)) := by
  intro u
  have hu_eq : ∀ y, u y = Ftilde y - F y := fun y ↦ by
    dsimp [u]
    rw [hj y, markovCurrent_apply, markovCurrent_apply, sub_sub_sub_cancel_right, ← smul_sub,
      smul_smul, inv_mul_cancel₀ (hρ_pos y).ne', one_smul]
  have hdiff_eq : (fun y ↦ F y - Ftilde y) = fun y ↦ -u y := funext fun y ↦ by
    rw [hu_eq y, neg_sub]
  have hsum_eq : F x + Ftilde x = -(u x - 2 • Ftilde x) := by rw [hu_eq x, two_smul]; abel
  rw [← hu_eq x, hdiff_eq, show F x - Ftilde x = -u x from by rw [hu_eq x, neg_sub], hsum_eq,
    map_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Pointwise `d`-dimensional collapse (`:528 → :535`): for positive-definite `D` and
`j = J_{F̃, ρ}`, the corrected `:528` integrand equals `- level25Integrand D F ρ j x` plus the
exact divergence `-(1 / 2) div(ρ • (-u))`. -/
theorem radonNikodym_pointwise_collapse {d : ℕ} {D : Mat(d)} (hD : D.PosDef)
    {F Ftilde : Euc(d) → Euc(d)} {ρ : Euc(d) → ℝ} {j : Euc(d) → Euc(d)} {x : Euc(d)}
    (hρ_pos : ∀ y, 0 < ρ y) (hρ_diff : DifferentiableAt ℝ ρ x)
    (hj : ∀ y, j y = markovCurrent Ftilde D ρ y)
    (hu_diff : DifferentiableAt ℝ (fun y ↦ (ρ y)⁻¹ • (j y - markovCurrent F D ρ y)) x) :
    let u : Euc(d) → Euc(d) := fun y ↦ (ρ y)⁻¹ • (j y - markovCurrent F D ρ y);
    -(⟪j x, Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ +
        (ρ x / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ -u y) x +
          ⟪u x, Matrix.toEuclideanLin D⁻¹ (u x - 2 • Ftilde x)⟫_ℝ)) =
      -level25Integrand D F ρ j x -
        (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv (fun y ↦ ρ y • (-u y)) x := by
  intro u
  have hdiv_prod := vecFieldDiv_smul_vec (w := fun y ↦ -u y) hρ_diff hu_diff.neg
  rw [inner_neg_right] at hdiv_prod
  have hdiv_u : ρ x * ProbabilityTheory.vecFieldDiv (fun y ↦ -u y) x =
      ⟪gradient ρ x, u x⟫_ℝ + ProbabilityTheory.vecFieldDiv (fun y ↦ ρ y • (-u y)) x := by
    linarith
  have hj_eq : j x + (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x) = ρ x • Ftilde x := by
    rw [hj x, markovCurrent_apply]; abel
  have h1 : ⟪j x, Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ + (1 / 2 : ℝ) * ⟪gradient ρ x, u x⟫_ℝ =
      ⟪j x + (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient ρ x),
        Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, inner_toEuclideanLin_mul_inv hD]
  have hcombine :
      ⟪j x, Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ + (1 / 2 : ℝ) * ⟪gradient ρ x, u x⟫_ℝ =
        (ρ x / 2) * ⟪u x, Matrix.toEuclideanLin D⁻¹ (2 • Ftilde x)⟫_ℝ := by
    rw [h1, hj_eq, real_inner_smul_left, covInner_symm hD.isHermitian.isSymm (Ftilde x) (u x),
      two_smul, map_add, inner_add_right]
    ring
  have hquad : ⟪u x, Matrix.toEuclideanLin D⁻¹ (u x - 2 • Ftilde x)⟫_ℝ =
      ⟪u x, Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ -
        ⟪u x, Matrix.toEuclideanLin D⁻¹ (2 • Ftilde x)⟫_ℝ := by rw [map_sub, inner_sub_right]
  have h_u_norm : (ρ x / 2) * ⟪u x, Matrix.toEuclideanLin D⁻¹ (u x)⟫_ℝ =
      level25Integrand D F ρ j x := by
    dsimp [u]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, level25Integrand_apply]
    field_simp [(hρ_pos x).ne']
  have hmul : (ρ x / 2) * ProbabilityTheory.vecFieldDiv (fun y ↦ -u y) x =
      (1 / 2 : ℝ) * (ρ x * ProbabilityTheory.vecFieldDiv (fun y ↦ -u y) x) := by ring
  rw [mul_add, hmul, hdiv_u, hquad, mul_sub]
  linarith [hcombine, h_u_norm]

private lemma vecFieldDiv_oneDim {b : Euc(1) → Euc(1)} {g : ℝ → ℝ} (θ : ℝ)
    (hb : ∀ y : Euc(1), b y 0 = g (y 0)) :
    ProbabilityTheory.vecFieldDiv b (e1 θ) = deriv g θ := by
  rw [ProbabilityTheory.vecFieldDiv_apply, Fin.sum_univ_one]
  let e0 : Euc(1) := EuclideanSpace.single (0 : Fin 1) 1
  have heq : (fun t : ℝ ↦ b (e1 θ + t • e0) 0) = fun t ↦ g (θ + t) := by
    ext t; rw [hb]; simp [e0]
  have hdiff_equiv : DifferentiableAt ℝ b (e1 θ) ↔ DifferentiableAt ℝ g θ := by
    let p : Euc(1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let ι : ℝ →L[ℝ] Euc(1) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e0
    have hιθ : ι θ = e1 θ := by ext i; fin_cases i; simp [ι, e0]
    constructor
    · intro h
      have hcomp : (fun t ↦ b (ι t) 0) = g := by ext t; rw [hb]; simp [ι, e0]
      have h' : DifferentiableAt ℝ b (ι θ) := by rwa [hιθ]
      rw [← hcomp]
      exact p.differentiableAt.comp θ (h'.comp θ ι.differentiableAt)
    · intro h
      have hcomp : (fun y : Euc(1) ↦ g (p y) • e0) = b := by
        ext y i; fin_cases i; simp [p, e0, hb y]
      rw [← hcomp]; exact (h.comp (e1 θ) p.differentiableAt).smul_const e0
  by_cases hdiff : DifferentiableAt ℝ b (e1 θ)
  · have hfd : HasDerivAt (fun t : ℝ ↦ b (e1 θ + t • e0) 0) (fderiv ℝ b (e1 θ) e0 0) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ e1 θ + t • e0) e0 (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add (e1 θ)).congr_deriv (one_smul ℝ e0)
      have h2 : HasFDerivAt b (fderiv ℝ b (e1 θ)) (e1 θ + (0 : ℝ) • e0) := by
        simpa using hdiff.hasFDerivAt
      exact (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (h2.comp_hasDerivAt (0 : ℝ) h1)
    rw [heq] at hfd
    have hcomp : deriv (fun t ↦ g (θ + t)) 0 = deriv g θ := by
      simpa using deriv_comp_const_add g θ 0
    rw [← hcomp, hfd.deriv]
  · have hg : ¬DifferentiableAt ℝ g θ := fun h ↦ hdiff (hdiff_equiv.mpr h)
    rw [fderiv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hg]; simp

private lemma differentiableAt_lift_oneDim {f : ℝ → ℝ} {x : Euc(1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    DifferentiableAt ℝ (fun y : Euc(1) ↦ f (y 0)) x :=
  hf.comp x (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ).differentiableAt

private lemma differentiableAt_lift_vec_oneDim {f : ℝ → ℝ} {x : Euc(1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    DifferentiableAt ℝ (fun y : Euc(1) ↦ e1 (f (y 0))) x := by
  let e0 : Euc(1) := EuclideanSpace.single (0 : Fin 1) 1
  rw [show (fun y : Euc(1) ↦ e1 (f (y 0))) = fun y ↦ f (y 0) • e0 by
    ext y i; fin_cases i; simp [e0]]
  exact (differentiableAt_lift_oneDim hf).smul_const e0

/-- 1D `2π`-periodic integration-by-parts reduction (`:528 → :535`): for divergence-free
constant current `j₀`, `2π`-periodic `C²` density `ρ > 0`, and `2π`-periodic `C¹` drift `F`,
integrating the corrected `:528` expression over `[0, 2π]` yields `- ∫ level25Integrand`. -/
theorem radonNikodym_periodic_ibp_1d {d₀ : ℝ} (hd₀ : 0 < d₀) {F ρ : ℝ → ℝ} (j₀ : ℝ)
    (hρ_per : Function.Periodic ρ (2 * π)) (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hF_per : Function.Periodic F (2 * π)) (hF_cd : ContDiff ℝ 1 F) :
    let D : Mat(1) := Matrix.diagonal (fun _ ↦ d₀);
    let FHat : Euc(1) → Euc(1) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ F (x 0));
    let ρHat : Euc(1) → ℝ := fun x ↦ ρ (x 0);
    let jHat : Euc(1) → Euc(1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ j₀);
    let FtildeHat : Euc(1) → Euc(1) := fun x ↦
      (ρHat x)⁻¹ • jHat x + (1 / 2 : ℝ) • Matrix.toEuclideanLin D (gradient (Real.log ∘ ρHat) x);
    let uHat : Euc(1) → Euc(1) := fun x ↦ (ρHat x)⁻¹ • (jHat x - markovCurrent FHat D ρHat x);
    ∫ θ in (0 : ℝ)..(2 * π),
      -(⟪jHat (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)),
            Matrix.toEuclideanLin D⁻¹ (uHat (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)))⟫_ℝ +
        (ρ θ / 2) *
          (ProbabilityTheory.vecFieldDiv (fun y ↦ -uHat y)
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) +
            ⟪uHat (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)),
              Matrix.toEuclideanLin D⁻¹
                (uHat (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) -
                  2 • FtildeHat (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)))⟫_ℝ)) =
      - ∫ θ in (0 : ℝ)..(2 * π),
        level25Integrand D FHat ρHat jHat (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) := by
  intro D FHat ρHat jHat FtildeHat uHat
  let e0 : Euc(1) := EuclideanSpace.single (0 : Fin 1) 1
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by decide)
  have hD_pos : D.PosDef := Matrix.PosDef.diagonal fun _ ↦ hd₀
  have hDe0 : Matrix.toEuclideanLin D e0 0 = d₀ := by simp [Matrix.toLpLin_apply, e0, D]
  have hgrad_ρ : ∀ x : Euc(1), gradient ρHat x = deriv ρ (x 0) • e0 := fun x ↦ by
    have hcomp : ρHat = ρ ∘ (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ) := rfl
    have hfd : HasFDerivAt ρHat
        (deriv ρ (x 0) • (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ)) x := by
      rw [hcomp]
      convert (hρ1.differentiable_one (x 0)).hasDerivAt.comp_hasFDerivAt x
        (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ).hasFDerivAt using 1
    rw [gradient, hfd.fderiv]
    refine (InnerProductSpace.toDual ℝ Euc(1)).injective ?_
    ext v
    change (InnerProductSpace.toDual ℝ Euc(1))
      ((InnerProductSpace.toDual ℝ Euc(1)).symm _) v = _
    rw [(InnerProductSpace.toDual ℝ Euc(1)).apply_symm_apply]
    simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hmarkov_1d : ∀ (G : ℝ → ℝ) (x : Euc(1)),
      markovCurrent (fun y ↦ e1 (G (y 0))) D ρHat x =
        e1 (ρ (x 0) * G (x 0) - (d₀ / 2) * deriv ρ (x 0)) := fun G x ↦ by
    ext i; fin_cases i
    simp only [markovCurrent_apply, ρHat, hgrad_ρ x, map_smul, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    change ρ (x 0) * G (x 0) - (1 / 2 : ℝ) * (deriv ρ (x 0) * Matrix.toEuclideanLin D e0 0) = _
    rw [hDe0]; ring
  have hFtilde_1d : ∀ x : Euc(1),
      FtildeHat x = e1 ((ρ (x 0))⁻¹ * j₀ + (d₀ / 2) * (deriv ρ (x 0) / ρ (x 0))) := fun x ↦ by
    dsimp [FtildeHat, ρHat, jHat]
    rw [gradient_log_comp (hρ_pos (x 0))
      (differentiableAt_lift_oneDim (hρ1.differentiable_one (x 0))), hgrad_ρ x]
    ext i; fin_cases i
    simp only [map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (ρ (x 0))⁻¹ * j₀ + (1 / 2 : ℝ) *
      ((ρ (x 0))⁻¹ * (deriv ρ (x 0) * Matrix.toEuclideanLin D e0 0)) = _
    rw [hDe0]; ring
  have hj_eq : ∀ x : Euc(1), jHat x = markovCurrent FtildeHat D ρHat x := fun x ↦ by
    ext i; fin_cases i
    simp only [jHat, markovCurrent_apply, ρHat, hFtilde_1d x, hgrad_ρ x, map_smul,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change j₀ = ρ (x 0) * ((ρ (x 0))⁻¹ * j₀ + (d₀ / 2) * (deriv ρ (x 0) / ρ (x 0))) -
      (1 / 2 : ℝ) * (deriv ρ (x 0) * Matrix.toEuclideanLin D e0 0)
    rw [hDe0]; field_simp [(hρ_pos (x 0)).ne']; ring
  let u1d : ℝ → ℝ := fun θ ↦ (ρ θ)⁻¹ * (j₀ - (ρ θ * F θ - (d₀ / 2) * deriv ρ θ))
  have hu_1d : ∀ x : Euc(1), uHat x = e1 (u1d (x 0)) := fun x ↦ by
    ext i; fin_cases i
    dsimp [uHat, u1d, jHat, ρHat, FHat]; rw [hmarkov_1d F x]
  have hderiv_ρ1 : ContDiff ℝ 1 (deriv ρ) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hρ_cd).2.2
  have hu1d_cd : ContDiff ℝ 1 u1d :=
    (hρ1.inv fun θ ↦ (hρ_pos θ).ne').mul
      (contDiff_const.sub ((hρ1.mul hF_cd).sub (contDiff_const.mul hderiv_ρ1)))
  have hcollapse : ∀ θ : ℝ,
      -(⟪jHat (e1 θ), Matrix.toEuclideanLin D⁻¹ (uHat (e1 θ))⟫_ℝ +
        (ρ θ / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ -uHat y) (e1 θ) +
          ⟪uHat (e1 θ),
            Matrix.toEuclideanLin D⁻¹ (uHat (e1 θ) - 2 • FtildeHat (e1 θ))⟫_ℝ)) =
      (-level25Integrand D FHat ρHat jHat (e1 θ)) -
        (1 / 2 : ℝ) * deriv (fun t ↦ ρ t * (-u1d t)) θ := fun θ ↦ by
    have hu_diff_x : DifferentiableAt ℝ
        (fun y ↦ (ρHat y)⁻¹ • (jHat y - markovCurrent FHat D ρHat y)) (e1 θ) := by
      change DifferentiableAt ℝ uHat (e1 θ)
      rw [show uHat = fun y ↦ e1 (u1d (y 0)) from funext hu_1d]
      exact differentiableAt_lift_vec_oneDim (hu1d_cd.differentiable_one θ)
    have hpt := radonNikodym_pointwise_collapse hD_pos (fun y ↦ hρ_pos (y 0))
      (differentiableAt_lift_oneDim (hρ1.differentiable_one θ)) hj_eq hu_diff_x
    have hdiv_eq : ProbabilityTheory.vecFieldDiv (fun y ↦ ρHat y • (-uHat y)) (e1 θ) =
        deriv (fun t ↦ ρ t * (-u1d t)) θ :=
      vecFieldDiv_oneDim θ fun y ↦ by rw [hu_1d y]; rfl
    change _ = -level25Integrand D FHat ρHat jHat (e1 θ) -
      (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv (fun y ↦ ρHat y • (-uHat y)) (e1 θ) at hpt
    rw [hpt, hdiv_eq]
  have hl25_1d : ∀ θ : ℝ,
      level25Integrand D FHat ρHat jHat (e1 θ) =
        (1 / (2 * d₀)) * (ρ θ)⁻¹ * (j₀ - (ρ θ * F θ - (d₀ / 2) * deriv ρ θ)) ^ 2 := fun θ ↦ by
    rw [level25Integrand_apply]
    dsimp only [FHat, ρHat, jHat]
    rw [hmarkov_1d F (e1 θ),
      show D⁻¹ = Matrix.diagonal (fun _ ↦ d₀⁻¹) from inv_diagonal_const hd₀.ne',
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_one, Matrix.mulVec_diagonal]
    simp only [PiLp.sub_apply]
    field_simp [hd₀.ne']
  have hl25_cont : Continuous (fun θ ↦ level25Integrand D FHat ρHat jHat (e1 θ)) := by
    simp_rw [hl25_1d]
    exact (continuous_const.mul (hρ1.continuous.inv₀ fun θ ↦ (hρ_pos θ).ne')).mul
      ((continuous_const.sub ((hρ1.continuous.mul hF_cd.continuous).sub
        (continuous_const.mul hρ1.continuous_deriv_one))).pow 2)
  have hibp_cont : Continuous (fun θ ↦ deriv (fun t ↦ ρ t * (-u1d t)) θ) :=
    (hρ1.mul hu1d_cd.neg).continuous_deriv_one
  have hibp_zero : ∫ θ in (0 : ℝ)..(2 * π), deriv (fun t ↦ ρ t * (-u1d t)) θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ ((hρ1.mul hu1d_cd.neg).differentiable_one θ).hasDerivAt) (ci hibp_cont)]
    have hp1 := hρ_per 0
    have hp2 : u1d (0 + 2 * π) = u1d 0 := by
      dsimp [u1d]; rw [hρ_per 0, hF_per 0, periodic_deriv hρ_per 0]
    rw [zero_add] at hp1 hp2; rw [hp1, hp2, sub_self]
  have hfun : (fun θ ↦ -(⟪jHat (e1 θ), Matrix.toEuclideanLin D⁻¹ (uHat (e1 θ))⟫_ℝ +
        (ρ θ / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ -uHat y) (e1 θ) +
          ⟪uHat (e1 θ),
            Matrix.toEuclideanLin D⁻¹ (uHat (e1 θ) - 2 • FtildeHat (e1 θ))⟫_ℝ))) =
      fun θ ↦ (-level25Integrand D FHat ρHat jHat (e1 θ)) -
        (1 / 2 : ℝ) * deriv (fun t ↦ ρ t * (-u1d t)) θ := funext hcollapse
  have h_neg_int : IntervalIntegrable
      (fun θ ↦ -level25Integrand D FHat ρHat jHat (e1 θ)) volume 0 (2 * π) :=
    ci hl25_cont.neg
  have h_ibp_int : IntervalIntegrable
      (fun θ ↦ (1 / 2 : ℝ) * deriv (fun t ↦ ρ t * (-u1d t)) θ) volume 0 (2 * π) :=
    ci (continuous_const.mul hibp_cont)
  change ∫ θ in (0 : ℝ)..(2 * π),
      -(⟪jHat (e1 θ), Matrix.toEuclideanLin D⁻¹ (uHat (e1 θ))⟫_ℝ +
        (ρ θ / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ -uHat y) (e1 θ) +
          ⟪uHat (e1 θ),
            Matrix.toEuclideanLin D⁻¹ (uHat (e1 θ) - 2 • FtildeHat (e1 θ))⟫_ℝ)) =
      - ∫ θ in (0 : ℝ)..(2 * π), level25Integrand D FHat ρHat jHat (e1 θ)
  rw [hfun, intervalIntegral.integral_sub h_neg_int h_ibp_int,
    intervalIntegral.integral_const_mul, hibp_zero, mul_zero, sub_zero,
    intervalIntegral.integral_neg]

/-- Disproof of the literal `+(1/2) ∇ · F` coefficient inside `(1/2)[...]` in Eq. (50)
(`:515`): the literal expression gives divergence coefficient `1/4` instead of `1/2`, failing to
match `ProbabilityTheory.omActionC1 T 1 F (fun _ ↦ D) φ` on `C^∞` `2π`-periodic drifts. -/
theorem erratum_omAction_div_coeff :
    ¬ (∀ (T : ℝ) (D : Mat(1)) (F : Euc(1) → Euc(1)) (φ : ℝ → Euc(1)),
      0 < T → D.PosDef → ContDiff ℝ ⊤ F → ContDiff ℝ ⊤ φ →
      (∀ x : Euc(1), F (x + WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * π)) = F x) →
      ProbabilityTheory.fwActionC1 T F (fun _ ↦ D) φ +
          (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..T, ProbabilityTheory.vecFieldDiv F (φ t) =
        ProbabilityTheory.omActionC1 T 1 F (fun _ ↦ D) φ) := by
  intro hall
  let F : Euc(1) → Euc(1) := fun x ↦ e1 (Real.sin (x 0))
  let φ : ℝ → Euc(1) := fun _ ↦ 0
  have hF_cd : ContDiff ℝ ⊤ F := by
    let e0 : Euc(1) := EuclideanSpace.single (0 : Fin 1) 1
    rw [show F = fun x : Euc(1) ↦ Real.sin (x 0) • e0 by
      ext x i; fin_cases i; simp [F, e0]]
    exact (Real.contDiff_sin.comp
      (EuclideanSpace.proj (0 : Fin 1) : Euc(1) →L[ℝ] ℝ).contDiff).smul contDiff_const
  have hF_per : ∀ x : Euc(1), F (x + WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * π)) = F x := fun x ↦ by
    ext i; fin_cases i; simp [F, Real.sin_add_two_pi]
  have heq := hall 1 1 F φ zero_lt_one Matrix.PosDef.one hF_cd contDiff_const hF_per
  rw [ProbabilityTheory.omActionC1_apply, ProbabilityTheory.omDivPenalty_apply, one_pow] at heq
  have hdiv : ProbabilityTheory.vecFieldDiv F 0 = 1 := by
    simpa [e1_zero, Real.deriv_sin, Real.cos_zero] using
      vecFieldDiv_oneDim (b := F) (g := Real.sin) 0 (fun _ ↦ rfl)
  have hφ0 : φ = fun _ ↦ (0 : Euc(1)) := rfl
  simp_rw [hφ0, hdiv, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at heq
  linarith

/-- Disproof of the literal `- (F - F̃) · D⁻¹ (F + F̃)` sign in Eq. (51) (`:520`): the wrong
sign flips the quadratic drift energy difference on a uniform `C^∞` `IsRingDensity` witness with
smooth `2π`-periodic drifts and zero velocity/current. -/
theorem erratum_radonNikodym_sign_520 :
    ¬ (∀ (D : Mat(1)) (F Ftilde : Euc(1) → Euc(1)) (ρ : ℝ → ℝ) (v : Euc(1)) (x : Euc(1)),
      D.PosDef → IsRingDensity ρ → ContDiff ℝ ⊤ ρ → ContDiff ℝ ⊤ F → ContDiff ℝ ⊤ Ftilde →
      (∀ y : Euc(1), F (y + WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * π)) = F y) →
      (∀ y : Euc(1), Ftilde (y + WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * π)) = Ftilde y) →
      ρ (x 0) * (-((1 / 2 : ℝ) * ⟪v - F x, Matrix.toEuclideanLin D⁻¹ (v - F x)⟫_ℝ +
          (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv F x) +
        ((1 / 2 : ℝ) * ⟪v - Ftilde x, Matrix.toEuclideanLin D⁻¹ (v - Ftilde x)⟫_ℝ +
          (1 / 2 : ℝ) * ProbabilityTheory.vecFieldDiv Ftilde x)) =
        -⟪ρ (x 0) • v, Matrix.toEuclideanLin D⁻¹ (Ftilde x - F x)⟫_ℝ -
          (ρ (x 0) / 2) * (ProbabilityTheory.vecFieldDiv (fun y ↦ F y - Ftilde y) x -
            ⟪F x - Ftilde x, Matrix.toEuclideanLin D⁻¹ (F x + Ftilde x)⟫_ℝ)) := by
  intro hall
  let F : Euc(1) → Euc(1) := fun _ ↦ e1 1
  let Ftilde : Euc(1) → Euc(1) := fun _ ↦ 0
  let ρ : ℝ → ℝ := fun _ ↦ (2 * π)⁻¹
  have hfalse := hall 1 F Ftilde ρ 0 0 Matrix.PosDef.one isRingDensity_uniform contDiff_const
    contDiff_const contDiff_const (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [ρ, zero_sub, sub_zero, add_zero, ProbabilityTheory.vecFieldDiv_const, smul_zero,
    inner_zero_left, inner_neg_left, map_neg, inner_neg_right, neg_neg, mul_zero, Ftilde] at hfalse
  rw [show F 0 = e1 1 from rfl, inner_e1_one_inv] at hfalse
  have hpi : 0 < (2 * π)⁻¹ := inv_pos.mpr Real.two_pi_pos
  linarith

/-- Disproof of the literal `- ((j - J)/ρ) · D⁻¹ ((j - J)/ρ - 2 F̃)` sign in Eq. (52) (`:528`):
on a uniform `C^∞` `IsRingDensity` with zero current `j = 0` and auxiliary drift `F̃ = 0`
satisfying Eq. (44), both the pointwise `:528` integrand and its `[0, 2π]` integral are strictly
positive (`+1/2`), whereas `- ∫ level25Integrand = -1/2`. -/
theorem erratum_radonNikodym_sign_528 :
    ¬ (∀ (D : Mat(1)) (F Ftilde : Euc(1) → Euc(1)) (ρ : ℝ → ℝ) (j : Euc(1) → Euc(1)),
      D.PosDef → IsRingDensity ρ → ContDiff ℝ ⊤ ρ → ContDiff ℝ ⊤ F → ContDiff ℝ ⊤ Ftilde →
      (∀ y : Euc(1), F (y + WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * π)) = F y) →
      (∀ y : Euc(1), Ftilde (y + WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * π)) = Ftilde y) →
      (∀ y : Euc(1), ProbabilityTheory.vecFieldDiv j y = 0) →
      (∀ y : Euc(1), j y = markovCurrent Ftilde D (fun x ↦ ρ (x 0)) y) →
      ∫ θ in (0 : ℝ)..(2 * π),
        -(⟪j (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)), Matrix.toEuclideanLin D⁻¹
            ((ρ θ)⁻¹ • (j (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) -
              markovCurrent F D (fun x ↦ ρ (x 0)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ))))⟫_ℝ +
          (ρ θ / 2) *
            (ProbabilityTheory.vecFieldDiv
                (fun y ↦ -((ρ (y 0))⁻¹ • (j y - markovCurrent F D (fun x ↦ ρ (x 0)) y)))
                (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) -
              ⟪(ρ θ)⁻¹ • (j (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) -
                  markovCurrent F D (fun x ↦ ρ (x 0)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ))),
                Matrix.toEuclideanLin D⁻¹
                  ((ρ θ)⁻¹ • (j (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) -
                      markovCurrent F D (fun x ↦ ρ (x 0)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ))) -
                    2 • Ftilde (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)))⟫_ℝ)) =
        - ∫ θ in (0 : ℝ)..(2 * π),
          level25Integrand D F (fun x ↦ ρ (x 0)) j (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ))) := by
  intro hall
  let F : Euc(1) → Euc(1) := fun _ ↦ e1 1
  let Ftilde : Euc(1) → Euc(1) := fun _ ↦ 0
  let ρ : ℝ → ℝ := fun _ ↦ (2 * π)⁻¹
  let j : Euc(1) → Euc(1) := fun _ ↦ 0
  have hfalse := hall 1 F Ftilde ρ j Matrix.PosDef.one isRingDensity_uniform contDiff_const
    contDiff_const contDiff_const (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y ↦ ProbabilityTheory.vecFieldDiv_const 0 y)
    (fun y ↦ by simp [j, Ftilde, ρ, markovCurrent_apply])
  have hJ : ∀ y : Euc(1), markovCurrent F 1 (fun x ↦ ρ (x 0)) y = e1 (2 * π)⁻¹ := fun y ↦ by
    ext i; fin_cases i; simp [F, ρ, markovCurrent_apply]
  have hu : ∀ y : Euc(1),
      (ρ (y 0))⁻¹ • (j y - markovCurrent F 1 (fun x ↦ ρ (x 0)) y) = e1 (-1) := fun y ↦ by
    rw [hJ y]; ext i; fin_cases i
    simp only [j, ρ, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, inv_inv]
    change (2 * π) * (0 - (2 * π)⁻¹) = -1
    rw [zero_sub, mul_neg, mul_inv_cancel₀ Real.two_pi_pos.ne']
  have hdiv_u : ∀ y : Euc(1),
      ProbabilityTheory.vecFieldDiv
        (fun z ↦ -((ρ (z 0))⁻¹ • (j z - markovCurrent F 1 (fun x ↦ ρ (x 0)) z))) y = 0 :=
    fun y ↦ by
      rw [show (fun z ↦ -((ρ (z 0))⁻¹ • (j z - markovCurrent F 1 (fun x ↦ ρ (x 0)) z))) =
        fun _ ↦ -e1 (-1) from funext fun z ↦ by rw [hu z]]
      exact ProbabilityTheory.vecFieldDiv_const _ y
  have hu_pt : ∀ θ : ℝ,
      (ρ θ)⁻¹ • (j (e1 θ) - markovCurrent F 1 (fun x ↦ ρ (x 0)) (e1 θ)) = e1 (-1) :=
    fun θ ↦ hu (e1 θ)
  simp_rw [hdiv_u] at hfalse
  have hLHS : ∀ θ : ℝ,
      -(⟪j (e1 θ), Matrix.toEuclideanLin (1 : Mat(1))⁻¹
          ((ρ θ)⁻¹ • (j (e1 θ) - markovCurrent F 1 (fun x ↦ ρ (x 0)) (e1 θ)))⟫_ℝ +
        (ρ θ / 2) * (0 - ⟪(ρ θ)⁻¹ • (j (e1 θ) - markovCurrent F 1 (fun x ↦ ρ (x 0)) (e1 θ)),
          Matrix.toEuclideanLin (1 : Mat(1))⁻¹
            ((ρ θ)⁻¹ • (j (e1 θ) - markovCurrent F 1 (fun x ↦ ρ (x 0)) (e1 θ)) -
              2 • Ftilde (e1 θ))⟫_ℝ)) = (4 * π)⁻¹ := by
    intro θ
    rw [hu_pt θ]
    change -(⟪(0 : Euc(1)), _⟫_ℝ + (ρ θ / 2) * (0 - ⟪e1 (-1),
      Matrix.toEuclideanLin (1 : Mat(1))⁻¹ (e1 (-1) - 2 • (0 : Euc(1)))⟫_ℝ)) = _
    rw [smul_zero, sub_zero, inner_zero_left, zero_add, zero_sub, inner_e1_one_inv]
    dsimp [ρ]; field_simp [Real.two_pi_pos.ne']; norm_num
  have hRHS : ∀ θ : ℝ, level25Integrand 1 F (fun x ↦ ρ (x 0)) j (e1 θ) = (4 * π)⁻¹ := fun θ ↦ by
    rw [level25Integrand_apply, hJ (e1 θ)]
    change (1 / 2 : ℝ) * (ρ θ)⁻¹ * ⟪(0 : Euc(1)) - e1 (2 * π)⁻¹,
      Matrix.toEuclideanLin (1 : Mat(1))⁻¹ ((0 : Euc(1)) - e1 (2 * π)⁻¹)⟫_ℝ = _
    rw [zero_sub, show -e1 (2 * π)⁻¹ = e1 (-(2 * π)⁻¹) by ext i; rfl, inner_e1_one_inv]
    dsimp [ρ]; field_simp [Real.two_pi_pos.ne']; norm_num
  rw [intervalIntegral.integral_congr fun θ _ ↦ hLHS θ,
    intervalIntegral.integral_congr fun θ _ ↦ hRHS θ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hfalse
  have hpi : 0 < (2 * π) * (4 * π)⁻¹ := mul_pos Real.two_pi_pos (inv_pos.mpr (by positivity))
  linarith

end Papers.arxiv_2406_15561
