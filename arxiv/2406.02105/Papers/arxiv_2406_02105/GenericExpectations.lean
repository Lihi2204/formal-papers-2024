module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v1),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.SetupAndNC1
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Generic Expectations of Kernel NC1 Metrics and Inverse-Square Moments

This module formalizes Appendix C (`app:general_results_nc1`) of Vignesh Kothapalli and Tom Tirer,
*"Can Kernel Methods Explain How the Data Affects Neural Collapse?"* (`arXiv:2406.02105v1`),
deriving expected values of within-class and between-class kernel traces under a three-case
two-class kernel moment structure, the second-order ratio expectation expansion with explicit
remainder bounds, and the Gaussian fourth-moment and inverse-square moment calculations.

## Main declarations

* `Papers.arxiv_2406_02105.HasTwoClassKernelMoments`: three-case expectation structure for a
  two-class random kernel matrix ($V_1(c)$ on the diagonal, $V_2(c)$ on off-diagonal within-class
  pairs, and $V_3$ on cross-class pairs).
* `Papers.arxiv_2406_02105.sum_fin_diag_offDiag`: closed-form evaluation of a double sum over
  `Fin m × Fin m` taking a constant value `a` on the diagonal and `b` off the diagonal.
* `Papers.arxiv_2406_02105.paperExpectedTraceWithin`,
  `Papers.arxiv_2406_02105.paperExpectedTraceBetween`,
  `Papers.arxiv_2406_02105.exactExpectedTraceWithin`, and
  `Papers.arxiv_2406_02105.exactExpectedTraceBetween`: closed-form expected kernel traces for
  balanced and general two-class sample counts.
* `Papers.arxiv_2406_02105.memLp_paperKernelTraceWithin`,
  `Papers.arxiv_2406_02105.memLp_paperKernelTraceBetween`,
  `Papers.arxiv_2406_02105.memLp_kernelTraceWithin`,
  `Papers.arxiv_2406_02105.memLp_kernelTraceBetween`,
  `Papers.arxiv_2406_02105.integrable_paperKernelTraceWithin`,
  `Papers.arxiv_2406_02105.integral_paperKernelTraceWithin`,
  `Papers.arxiv_2406_02105.integrable_paperKernelTraceBetween`,
  `Papers.arxiv_2406_02105.integral_paperKernelTraceBetween`,
  `Papers.arxiv_2406_02105.integrable_kernelTraceWithin`,
  `Papers.arxiv_2406_02105.integral_kernelTraceWithin`,
  `Papers.arxiv_2406_02105.integrable_kernelTraceBetween`, and
  `Papers.arxiv_2406_02105.integral_kernelTraceBetween`: $L^p$ membership, integrability,
  and exact expectation formulas for within-class and between-class kernel traces.
* `Papers.arxiv_2406_02105.seltmanRatioCorrection`,
  `Papers.arxiv_2406_02105.seltmanRatioRemainder`,
  `Papers.arxiv_2406_02105.ratio_sub_mean_ratio_eq_seltman`,
  `Papers.arxiv_2406_02105.abs_seltmanRatioRemainder_le`,
  `Papers.arxiv_2406_02105.integral_ratio_eq_seltman`,
  `Papers.arxiv_2406_02105.integral_paperKernelTrace_ratio_eq_seltman`, and
  `Papers.arxiv_2406_02105.integral_kernelNc1_eq_seltman`: exact second-order ratio expectation
  identity, remainder estimate, and application to kernel $\mathcal{N}\mathcal{C}_1$.
* `Papers.arxiv_2406_02105.seltmanInvSqApprox`,
  `Papers.arxiv_2406_02105.integral_sq_gaussianReal_param`,
  `Papers.arxiv_2406_02105.integral_pow_four_gaussianReal_param`,
  `Papers.arxiv_2406_02105.variance_sq_gaussianReal_param`, and
  `Papers.arxiv_2406_02105.seltman_inv_sq_formula_eq`: Gaussian second and fourth moments and
  second-order approximation formula for $\mathbb{E}[1 / X^2]$.
* `Papers.arxiv_2406_02105.not_integrable_inv_sq_gaussianReal` and
  `Papers.arxiv_2406_02105.lintegral_inv_sq_gaussianReal_eq_top`: non-integrability and
  infinite Lebesgue integral of $x \mapsto 1 / x^2$ under any non-degenerate real Gaussian law.
* `Papers.arxiv_2406_02105.exists_twoClassGaussian_kernelMoments_witness`: concrete non-vacuity
  witness for `HasTwoClassKernelMoments` on an independent two-class Gaussian sample family.

## Source correspondence

* Appendix C (`eq:app:generic_exp_Q_cases`, Eq. (27)): `HasTwoClassKernelMoments`.
* Appendix C (Lemma C.1 `lemma:generic_exp_tr_W`, Eqs. (28)–(29)): `paperExpectedTraceWithin`,
  `integral_paperKernelTraceWithin`, `exactExpectedTraceWithin`, `integral_kernelTraceWithin`.
* Appendix C (Lemma C.2 `lemma:generic_exp_tr_B`, Eqs. (30)–(31)): `paperExpectedTraceBetween`,
  `integral_paperKernelTraceBetween`, `exactExpectedTraceBetween`, `integral_kernelTraceBetween`.
* Appendix C (Lemma C.3 `lemma:generic_exp_nc1`, Eqs. (32)–(35)): `seltmanRatioCorrection`,
  `seltmanRatioRemainder`, `ratio_sub_mean_ratio_eq_seltman`, `integral_ratio_eq_seltman`,
  `integral_paperKernelTrace_ratio_eq_seltman`, `integral_kernelNc1_eq_seltman`.
* Appendix C (Lemma C.4 `lemma:exp_1_x`, Eqs. (36)–(41)): `seltmanInvSqApprox`,
  `integral_sq_gaussianReal_param`, `integral_pow_four_gaussianReal_param`,
  `variance_sq_gaussianReal_param`, `seltman_inv_sq_formula_eq`.

## Formalization Notes

In `arXiv:2406.02105v1`, Appendix C (Lemma C.4 `lemma:exp_1_x`, Eq. (36)) states that for a
Gaussian random variable $x^{c,i} \sim \mathcal{N}(\mu_c, \sigma_c^2)$ (where $\sigma_c > 0$ under
Assumption 1), $\mathbb{E}[1 / (x^{c,i})^2] = \frac{1}{\mu_c^2 + \sigma_c^2} +
\frac{2\sigma_c^4 + 4\sigma_c^2 \mu_c^2}{(\mu_c^2 + \sigma_c^2)^3}$. While the right-hand side is
the exact second-order moment expansion $\frac{1}{\mathbb{E}[X^2]} +
\frac{\mathrm{Var}(X^2)}{\mathbb{E}[X^2]^3}$ (`seltman_inv_sq_moments_eq`,
`seltman_inv_sq_formula_eq`), the function $x \mapsto 1 / x^2$ has a non-integrable pole at the
origin where the Gaussian density is strictly positive, so $1 / X^2$ is not integrable under
$\mathcal{N}(\mu_c, \sigma_c^2)$ (`not_integrable_inv_sq_gaussianReal`) and its extended Lebesgue
integral is $+\infty$ (`lintegral_inv_sq_gaussianReal_eq_top`) whenever $\sigma_c \neq 0$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Three-Case Kernel Expectation Structure -/

/-- Three-case expectation structure for a two-class random kernel matrix: within-class diagonal
expectation `V₁ c` (`c = c'`, `i = j`), within-class off-diagonal expectation `V₂ c` (`c = c'`,
`i ≠ j`), and between-class expectation `V₃` (`c ≠ c'`). -/
def HasTwoClassKernelMoments {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : Fin 2 → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin 2) × Fin (n c)) → Ω → α)
    (V₁ : Fin 2 → ℝ) (V₂ : Fin 2 → ℝ) (V₃ : ℝ) : Prop :=
  (∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) ∧
  (∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, Q (X ⟨c, i⟩ ω) (X ⟨c, i⟩ ω) ∂μ) = V₁ c) ∧
  (∀ (c : Fin 2) (i j : Fin (n c)), i ≠ j → (∫ ω, Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω) ∂μ) = V₂ c) ∧
  (∀ (c c' : Fin 2), c ≠ c' → ∀ (i : Fin (n c)) (j : Fin (n c')),
    (∫ ω, Q (X ⟨c, i⟩ ω) (X ⟨c', j⟩ ω) ∂μ) = V₃)

theorem hasTwoClassKernelMoments_def {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : Fin 2 → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin 2) × Fin (n c)) → Ω → α)
    (V₁ : Fin 2 → ℝ) (V₂ : Fin 2 → ℝ) (V₃ : ℝ) :
    HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃ ↔
      (∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) ∧
      (∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, Q (X ⟨c, i⟩ ω) (X ⟨c, i⟩ ω) ∂μ) = V₁ c) ∧
      (∀ (c : Fin 2) (i j : Fin (n c)), i ≠ j → (∫ ω, Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω) ∂μ) = V₂ c) ∧
      (∀ (c c' : Fin 2), c ≠ c' → ∀ (i : Fin (n c)) (j : Fin (n c')),
        (∫ ω, Q (X ⟨c, i⟩ ω) (X ⟨c', j⟩ ω) ∂μ) = V₃) :=
  Iff.rfl

/-- Closed-form evaluation of a double sum over `Fin m × Fin m` taking value `a` on the diagonal
and `b` off the diagonal. -/
theorem sum_fin_diag_offDiag {m : ℕ} (a b : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, if i = j then a else b) =
      (m : ℝ) * ((m : ℝ) - 1) * b + (m : ℝ) * a := by
  have hrow (i : Fin m) :
      (∑ j : Fin m, if i = j then a else b) = (a - b) + (m : ℝ) * b := by
    have hsplit (j : Fin m) :
        (if i = j then a else b) = (if j = i then a - b else 0) + b := by
      split_ifs with h1 h2 h2
      · ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Evaluation of a double sum over `Fin m × Fin m` whose diagonal entries equal `a` and whose
off-diagonal entries equal `b`. -/
theorem sum_fin_eq_diag_offDiag {m : ℕ} {f : Fin m → Fin m → ℝ} {a b : ℝ}
    (hdiag : ∀ i, f i i = a) (hoff : ∀ i j, i ≠ j → f i j = b) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) = (m : ℝ) * ((m : ℝ) - 1) * b + (m : ℝ) * a := by
  have hcongr (i j : Fin m) : f i j = if i = j then a else b := by
    split_ifs with hij
    · subst hij
      exact hdiag i
    · exact hoff i j hij
  simp_rw [hcongr]
  exact sum_fin_diag_offDiag a b

/-! ### Closed-Form Expected Kernel Traces -/

/-- Closed-form expression for $\mathbb{E}[\mathrm{tr}(\mathbf{\Sigma}_W(\mathbf{H}))]$ under the
balanced-class kernel trace formula with two classes. -/
def paperExpectedTraceWithin (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) : ℝ :=
  ∑ c : Fin 2, (((n c : ℝ) / (totalSamples n : ℝ)) * V₁ c -
    (1 / (2 * (n c : ℝ) ^ 2)) * ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c))

theorem paperExpectedTraceWithin_def (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) :
    paperExpectedTraceWithin n V₁ V₂ =
      ∑ c : Fin 2, (((n c : ℝ) / (totalSamples n : ℝ)) * V₁ c -
        (1 / (2 * (n c : ℝ) ^ 2)) * ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) :=
  rfl

/-- Closed-form expression for $\mathbb{E}[\mathrm{tr}(\mathbf{\Sigma}_B(\mathbf{H}))]$ under the
balanced-class kernel trace formula with two classes. -/
def paperExpectedTraceBetween (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) : ℝ :=
  (∑ c : Fin 2, (1 / (2 * (n c : ℝ) ^ 2) - 1 / (totalSamples n : ℝ) ^ 2) *
      ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) -
    (2 * (n 0 : ℝ) * (n 1 : ℝ) / (totalSamples n : ℝ) ^ 2) * V₃

theorem paperExpectedTraceBetween_def (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) :
    paperExpectedTraceBetween n V₁ V₂ V₃ =
      (∑ c : Fin 2, (1 / (2 * (n c : ℝ) ^ 2) - 1 / (totalSamples n : ℝ) ^ 2) *
          ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) -
        (2 * (n 0 : ℝ) * (n 1 : ℝ) / (totalSamples n : ℝ) ^ 2) * V₃ :=
  rfl

/-- Exact expected value of `kernelTraceWithin` for two classes with arbitrary sample counts. -/
def exactExpectedTraceWithin (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) : ℝ :=
  (1 / (totalSamples n : ℝ)) * (∑ c : Fin 2, (n c : ℝ) * V₁ c) -
    (1 / (totalSamples n : ℝ)) * ∑ c : Fin 2, (1 / (n c : ℝ)) *
      ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)

theorem exactExpectedTraceWithin_def (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) :
    exactExpectedTraceWithin n V₁ V₂ =
      (1 / (totalSamples n : ℝ)) * (∑ c : Fin 2, (n c : ℝ) * V₁ c) -
        (1 / (totalSamples n : ℝ)) * ∑ c : Fin 2, (1 / (n c : ℝ)) *
          ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) :=
  rfl

/-- Exact expected value of `kernelTraceBetween` for two classes with arbitrary sample counts. -/
def exactExpectedTraceBetween (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) : ℝ :=
  (1 / 2) * (∑ c : Fin 2, (1 / (n c : ℝ) ^ 2) *
      ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) -
    (2 / (2 * (totalSamples n : ℝ))) *
      (∑ c : Fin 2, (1 / (n c : ℝ)) *
        (((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) +
          (n 0 : ℝ) * (n 1 : ℝ) * V₃)) +
    (1 / (totalSamples n : ℝ) ^ 2) *
      ((∑ c : Fin 2, ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) +
        2 * (n 0 : ℝ) * (n 1 : ℝ) * V₃)

theorem exactExpectedTraceBetween_def (n : Fin 2 → ℕ) (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) :
    exactExpectedTraceBetween n V₁ V₂ V₃ =
      (1 / 2) * (∑ c : Fin 2, (1 / (n c : ℝ) ^ 2) *
          ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) -
        (2 / (2 * (totalSamples n : ℝ))) *
          (∑ c : Fin 2, (1 / (n c : ℝ)) *
            (((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) +
              (n 0 : ℝ) * (n 1 : ℝ) * V₃)) +
        (1 / (totalSamples n : ℝ) ^ 2) *
          ((∑ c : Fin 2, ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) +
            2 * (n 0 : ℝ) * (n 1 : ℝ) * V₃) :=
  rfl

private theorem sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ c : Fin 2, f c) = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem totalSamples_fin_two (n : Fin 2 → ℕ) :
    totalSamples n = n 0 + n 1 := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_zero, add_zero]
  rfl

private theorem paperKernelTraceWithin_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    paperKernelTraceWithin n Q X =
      (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
        (1 / (C : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩) :=
  rfl

private theorem paperKernelTraceBetween_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    paperKernelTraceBetween n Q X =
      (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
        (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) :=
  rfl

private theorem kernelTraceWithin_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceWithin n Q X =
      (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
        (1 / (totalSamples n : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ)) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩) :=
  rfl

private theorem kernelTraceBetween_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceBetween n Q X =
      (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
        (2 / ((C : ℝ) * (totalSamples n : ℝ))) *
          (∑ c : Fin C, (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩) (X p)) +
        (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) :=
  rfl

private lemma balanced_fin_two_casts {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c) (hbal : n 0 = n 1) :
    (n 0 : ℝ) ≠ 0 ∧ (n 1 : ℝ) = (n 0 : ℝ) ∧ (totalSamples n : ℝ) = 2 * (n 0 : ℝ) :=
  ⟨Nat.cast_ne_zero.mpr (hn 0).ne', congrArg Nat.cast hbal.symm, by
    rw [totalSamples_fin_two, ← hbal]; push_cast; ring⟩

/-- When both classes have equal positive sample count `n 0 = n 1`, `exactExpectedTraceWithin`
equals `paperExpectedTraceWithin`. -/
theorem exactExpectedTraceWithin_eq_paperExpectedTraceWithin {n : Fin 2 → ℕ}
    (hn : ∀ c, 0 < n c) (hbal : n 0 = n 1) (V₁ V₂ : Fin 2 → ℝ) :
    exactExpectedTraceWithin n V₁ V₂ = paperExpectedTraceWithin n V₁ V₂ := by
  obtain ⟨hm, hn1_cast, hN⟩ := balanced_fin_two_casts hn hbal
  rw [exactExpectedTraceWithin_def, paperExpectedTraceWithin_def]
  simp_rw [sum_fin_two]
  rw [hn1_cast, hN]
  field_simp [hm]
  ring

/-- When both classes have equal positive sample count `n 0 = n 1`, `exactExpectedTraceBetween`
equals `paperExpectedTraceBetween`. -/
theorem exactExpectedTraceBetween_eq_paperExpectedTraceBetween {n : Fin 2 → ℕ}
    (hn : ∀ c, 0 < n c) (hbal : n 0 = n 1) (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) :
    exactExpectedTraceBetween n V₁ V₂ V₃ = paperExpectedTraceBetween n V₁ V₂ V₃ := by
  obtain ⟨hm, hn1_cast, hN⟩ := balanced_fin_two_casts hn hbal
  rw [exactExpectedTraceBetween_def, paperExpectedTraceBetween_def]
  simp_rw [sum_fin_two]
  rw [hn1_cast, hN]
  field_simp [hm]
  ring

/-- When both classes have equal positive sample count `n 0 = n 1`, `kernelTraceWithin` equals
`paperKernelTraceWithin` pointwise. -/
theorem kernelTraceWithin_eq_paperKernelTraceWithin {α : Type*} {n : Fin 2 → ℕ}
    (hn : ∀ c, 0 < n c) (hbal : n 0 = n 1) (Q : α → α → ℝ) (X : ((c : Fin 2) × Fin (n c)) → α) :
    kernelTraceWithin n Q X = paperKernelTraceWithin n Q X := by
  obtain ⟨hm, hn1_cast, hN⟩ := balanced_fin_two_casts hn hbal
  rw [kernelTraceWithin_eq, paperKernelTraceWithin_eq]
  simp_rw [sum_fin_two]
  rw [Nat.cast_ofNat, hn1_cast, hN]
  field_simp [hm]

/-- When both classes have equal positive sample count `n 0 = n 1`, `kernelTraceBetween` equals
`paperKernelTraceBetween` pointwise. -/
theorem kernelTraceBetween_eq_paperKernelTraceBetween {α : Type*} {n : Fin 2 → ℕ}
    (hn : ∀ c, 0 < n c) (hbal : n 0 = n 1) (Q : α → α → ℝ) (X : ((c : Fin 2) × Fin (n c)) → α) :
    kernelTraceBetween n Q X = paperKernelTraceBetween n Q X := by
  obtain ⟨hm, hn1_cast, hN⟩ := balanced_fin_two_casts hn hbal
  have hsum :
      (∑ i : Fin (n 0), ∑ p, Q (X ⟨0, i⟩) (X p)) +
        (∑ i : Fin (n 1), ∑ p, Q (X ⟨1, i⟩) (X p)) =
        ∑ p, ∑ q, Q (X p) (X q) := by
    rw [Fintype.sum_sigma (f := fun p => ∑ q, Q (X p) (X q)), sum_fin_two]
  rw [kernelTraceBetween_eq, paperKernelTraceBetween_eq]
  simp_rw [sum_fin_two]
  rw [Nat.cast_ofNat, hn1_cast, hN]
  have hfactor :
      (1 / (n 0 : ℝ)) * (∑ i : Fin (n 0), ∑ p, Q (X ⟨0, i⟩) (X p)) +
        (1 / (n 0 : ℝ)) * (∑ i : Fin (n 1), ∑ p, Q (X ⟨1, i⟩) (X p)) =
      (1 / (n 0 : ℝ)) * ∑ p, ∑ q, Q (X p) (X q) := by
    rw [← mul_add, hsum]
  rw [hfactor]
  have hcoef :
      (2 / (2 * (2 * (n 0 : ℝ)))) * ((1 / (n 0 : ℝ)) * ∑ p, ∑ q, Q (X p) (X q)) =
        (2 / (2 * (n 0 : ℝ)) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := by
    rw [← mul_assoc]
    congr 1
    field_simp [hm]
  rw [hcoef]
  ring

/-! ### Integrability and Expectation of Kernel Traces -/

private theorem integrable_within_class_sum {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α}
    (hQ : ∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) (c : Fin C) :
    Integrable (fun ω => ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hQ ⟨c, i⟩ ⟨c, j⟩

private theorem integrable_cross_class_sum {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α}
    (hQ : ∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) (c c' : Fin C) :
    Integrable (fun ω => ∑ i : Fin (n c), ∑ j : Fin (n c'), Q (X ⟨c, i⟩ ω) (X ⟨c', j⟩ ω)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hQ ⟨c, i⟩ ⟨c', j⟩

private theorem integral_within_class_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) (c : Fin 2) :
    (∫ ω, (∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω)) ∂μ) =
      (n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hmom.1 ⟨c, i⟩ ⟨c, j⟩]
  simp_rw [integral_finsetSum _ fun j _ => hmom.1 ⟨c, _⟩ ⟨c, j⟩]
  exact sum_fin_eq_diag_offDiag (hmom.2.1 c) (hmom.2.2.1 c)

private theorem integral_cross_class_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) {c c' : Fin 2} (hcc : c ≠ c') :
    (∫ ω, (∑ i : Fin (n c), ∑ j : Fin (n c'), Q (X ⟨c, i⟩ ω) (X ⟨c', j⟩ ω)) ∂μ) =
      (n c : ℝ) * (n c' : ℝ) * V₃ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hmom.1 ⟨c, i⟩ ⟨c', j⟩]
  simp_rw [integral_finsetSum _ fun j _ => hmom.1 ⟨c, _⟩ ⟨c', j⟩, hmom.2.2.2 c c' hcc,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem integral_row_class_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) (c : Fin 2) :
    (∫ ω, (∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩ ω) (X p ω)) ∂μ) =
      ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) +
        (n 0 : ℝ) * (n 1 : ℝ) * V₃ := by
  fin_cases c
  · change (∫ ω, (∑ i : Fin (n 0), ∑ p, Q (X ⟨0, i⟩ ω) (X p ω)) ∂μ) =
        ((n 0 : ℝ) * ((n 0 : ℝ) - 1) * V₂ 0 + (n 0 : ℝ) * V₁ 0) +
          (n 0 : ℝ) * (n 1 : ℝ) * V₃
    have hinner (ω : Ω) (i : Fin (n 0)) :
        (∑ p, Q (X ⟨0, i⟩ ω) (X p ω)) =
          (∑ j : Fin (n 0), Q (X ⟨0, i⟩ ω) (X ⟨0, j⟩ ω)) +
            (∑ j : Fin (n 1), Q (X ⟨0, i⟩ ω) (X ⟨1, j⟩ ω)) := by
      rw [Fintype.sum_sigma (f := fun p => Q (X ⟨0, i⟩ ω) (X p ω)), Fin.sum_univ_two]
    have heq (ω : Ω) :
        (∑ i : Fin (n 0), ∑ p, Q (X ⟨0, i⟩ ω) (X p ω)) =
          (∑ i : Fin (n 0), ∑ j : Fin (n 0), Q (X ⟨0, i⟩ ω) (X ⟨0, j⟩ ω)) +
            (∑ i : Fin (n 0), ∑ j : Fin (n 1), Q (X ⟨0, i⟩ ω) (X ⟨1, j⟩ ω)) := by
      rw [Finset.sum_congr rfl fun i _ => hinner ω i, Finset.sum_add_distrib]
    rw [integral_congr_ae (ae_of_all _ heq),
      integral_add (integrable_within_class_sum hmom.1 0) (integrable_cross_class_sum hmom.1 0 1),
      integral_within_class_sum hmom 0, integral_cross_class_sum hmom (by decide)]
  · change (∫ ω, (∑ i : Fin (n 1), ∑ p, Q (X ⟨1, i⟩ ω) (X p ω)) ∂μ) =
        ((n 1 : ℝ) * ((n 1 : ℝ) - 1) * V₂ 1 + (n 1 : ℝ) * V₁ 1) +
          (n 0 : ℝ) * (n 1 : ℝ) * V₃
    have hinner (ω : Ω) (i : Fin (n 1)) :
        (∑ p, Q (X ⟨1, i⟩ ω) (X p ω)) =
          (∑ j : Fin (n 0), Q (X ⟨1, i⟩ ω) (X ⟨0, j⟩ ω)) +
            (∑ j : Fin (n 1), Q (X ⟨1, i⟩ ω) (X ⟨1, j⟩ ω)) := by
      rw [Fintype.sum_sigma (f := fun p => Q (X ⟨1, i⟩ ω) (X p ω)), Fin.sum_univ_two]
    have heq (ω : Ω) :
        (∑ i : Fin (n 1), ∑ p, Q (X ⟨1, i⟩ ω) (X p ω)) =
          (∑ i : Fin (n 1), ∑ j : Fin (n 1), Q (X ⟨1, i⟩ ω) (X ⟨1, j⟩ ω)) +
            (∑ i : Fin (n 1), ∑ j : Fin (n 0), Q (X ⟨1, i⟩ ω) (X ⟨0, j⟩ ω)) := by
      rw [Finset.sum_congr rfl fun i _ => hinner ω i, Finset.sum_add_distrib]
      ring
    rw [integral_congr_ae (ae_of_all _ heq),
      integral_add (integrable_within_class_sum hmom.1 1) (integrable_cross_class_sum hmom.1 1 0),
      integral_within_class_sum hmom 1, integral_cross_class_sum hmom (by decide)]
    ring

private theorem integral_all_pairs_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∫ ω, (∑ p, ∑ q, Q (X p ω) (X q ω)) ∂μ) =
      (∑ c : Fin 2, ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c)) +
        2 * (n 0 : ℝ) * (n 1 : ℝ) * V₃ := by
  have heq (ω : Ω) :
      (∑ p, ∑ q, Q (X p ω) (X q ω)) =
        (∑ i : Fin (n 0), ∑ p, Q (X ⟨0, i⟩ ω) (X p ω)) +
          (∑ i : Fin (n 1), ∑ p, Q (X ⟨1, i⟩ ω) (X p ω)) := by
    rw [Fintype.sum_sigma (f := fun p => ∑ q, Q (X p ω) (X q ω)), sum_fin_two]
  rw [integral_congr_ae (ae_of_all _ heq),
    integral_add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => hmom.1 ⟨0, i⟩ p)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => hmom.1 ⟨1, i⟩ p),
    integral_row_class_sum hmom 0, integral_row_class_sum hmom 1, sum_fin_two]
  ring

private theorem integral_diag_pairs_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∑ p : (c : Fin 2) × Fin (n c), ∫ ω, Q (X p ω) (X p ω) ∂μ) =
      ∑ c : Fin 2, (n c : ℝ) * V₁ c := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [hmom.2.1 c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem integral_sum_inv_sq_within_class_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∑ c : Fin 2, ∫ ω, (1 / (n c : ℝ) ^ 2) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω) ∂μ) =
      ∑ c : Fin 2, (1 / (n c : ℝ) ^ 2) *
        ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_within_class_sum hmom c]

private theorem memLp_within_class_sum {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α} {p₀ : ℝ≥0∞}
    (hQ : ∀ p q, MemLp (fun ω => Q (X p ω) (X q ω)) p₀ μ) (c : Fin C) :
    MemLp (fun ω => ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω)) p₀ μ :=
  memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => hQ ⟨c, i⟩ ⟨c, j⟩

/-- $L^p$ membership of `paperKernelTraceWithin` whenever every kernel entry is in $L^p$. -/
theorem memLp_paperKernelTraceWithin {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α} {p₀ : ℝ≥0∞}
    (hQ : ∀ p q, MemLp (fun ω => Q (X p ω) (X q ω)) p₀ μ) :
    MemLp (fun ω => paperKernelTraceWithin n Q (fun p => X p ω)) p₀ μ := by
  simp_rw [paperKernelTraceWithin_eq]
  exact ((memLp_finsetSum _ fun p _ => hQ p p).const_mul _).sub
    ((memLp_finsetSum _ fun c _ => (memLp_within_class_sum hQ c).const_mul _).const_mul _)

/-- $L^p$ membership of `paperKernelTraceBetween` whenever every kernel entry is in $L^p$. -/
theorem memLp_paperKernelTraceBetween {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α} {p₀ : ℝ≥0∞}
    (hQ : ∀ p q, MemLp (fun ω => Q (X p ω) (X q ω)) p₀ μ) :
    MemLp (fun ω => paperKernelTraceBetween n Q (fun p => X p ω)) p₀ μ := by
  simp_rw [paperKernelTraceBetween_eq]
  exact ((memLp_finsetSum _ fun c _ => (memLp_within_class_sum hQ c).const_mul _).const_mul _).sub
    ((memLp_finsetSum _ fun p _ => memLp_finsetSum _ fun q _ => hQ p q).const_mul _)

/-- $L^p$ membership of `kernelTraceWithin` whenever every kernel entry is in $L^p$. -/
theorem memLp_kernelTraceWithin {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α} {p₀ : ℝ≥0∞}
    (hQ : ∀ p q, MemLp (fun ω => Q (X p ω) (X q ω)) p₀ μ) :
    MemLp (fun ω => kernelTraceWithin n Q (fun p => X p ω)) p₀ μ := by
  simp_rw [kernelTraceWithin_eq]
  exact ((memLp_finsetSum _ fun p _ => hQ p p).const_mul _).sub
    ((memLp_finsetSum _ fun c _ => (memLp_within_class_sum hQ c).const_mul _).const_mul _)

/-- $L^p$ membership of `kernelTraceBetween` whenever every kernel entry is in $L^p$. -/
theorem memLp_kernelTraceBetween {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α} {p₀ : ℝ≥0∞}
    (hQ : ∀ p q, MemLp (fun ω => Q (X p ω) (X q ω)) p₀ μ) :
    MemLp (fun ω => kernelTraceBetween n Q (fun p => X p ω)) p₀ μ := by
  simp_rw [kernelTraceBetween_eq]
  exact (((memLp_finsetSum _ fun c _ => (memLp_within_class_sum hQ c).const_mul _).const_mul _).sub
    ((memLp_finsetSum _ fun c _ =>
      (memLp_finsetSum _ fun i _ =>
        memLp_finsetSum _ fun p _ => hQ ⟨c, i⟩ p).const_mul _).const_mul _)).add
    ((memLp_finsetSum _ fun p _ => memLp_finsetSum _ fun q _ => hQ p q).const_mul _)

/-- Integrability of `paperKernelTraceWithin` whenever every kernel entry is integrable. -/
theorem integrable_paperKernelTraceWithin {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α}
    (hQ : ∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) :
    Integrable (fun ω => paperKernelTraceWithin n Q (fun p => X p ω)) μ := by
  simp_rw [paperKernelTraceWithin_eq]
  exact ((integrable_finsetSum _ fun p _ => hQ p p).const_mul _).sub
    ((integrable_finsetSum _ fun c _ =>
      (integrable_within_class_sum hQ c).const_mul _).const_mul _)

/-- Closed-form expectation of `paperKernelTraceWithin` under `HasTwoClassKernelMoments`. -/
theorem integral_paperKernelTraceWithin {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∫ ω, paperKernelTraceWithin n Q (fun p => X p ω) ∂μ) =
      paperExpectedTraceWithin n V₁ V₂ := by
  simp_rw [paperKernelTraceWithin_eq]
  rw [integral_sub
      ((integrable_finsetSum _ fun p _ => hmom.1 p p).const_mul _)
      ((integrable_finsetSum _ fun c _ =>
        (integrable_within_class_sum hmom.1 c).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun p _ => hmom.1 p p,
    integral_finsetSum _ fun c _ => (integrable_within_class_sum hmom.1 c).const_mul _,
    integral_diag_pairs_sum hmom, integral_sum_inv_sq_within_class_sum hmom,
    paperExpectedTraceWithin_def]
  simp only [Nat.cast_ofNat, Fin.sum_univ_two]
  ring

/-- Integrability of `paperKernelTraceBetween` whenever every kernel entry is integrable. -/
theorem integrable_paperKernelTraceBetween {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α}
    (hQ : ∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) :
    Integrable (fun ω => paperKernelTraceBetween n Q (fun p => X p ω)) μ := by
  simp_rw [paperKernelTraceBetween_eq]
  exact ((integrable_finsetSum _ fun c _ =>
      (integrable_within_class_sum hQ c).const_mul _).const_mul _).sub
    ((integrable_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ => hQ p q).const_mul _)

/-- Closed-form expectation of `paperKernelTraceBetween` under `HasTwoClassKernelMoments`. -/
theorem integral_paperKernelTraceBetween {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∫ ω, paperKernelTraceBetween n Q (fun p => X p ω) ∂μ) =
      paperExpectedTraceBetween n V₁ V₂ V₃ := by
  simp_rw [paperKernelTraceBetween_eq]
  rw [integral_sub
      ((integrable_finsetSum _ fun c _ =>
        (integrable_within_class_sum hmom.1 c).const_mul _).const_mul _)
      ((integrable_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun q _ => hmom.1 p q).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun c _ => (integrable_within_class_sum hmom.1 c).const_mul _,
    integral_all_pairs_sum hmom, integral_sum_inv_sq_within_class_sum hmom,
    paperExpectedTraceBetween_def]
  simp only [Nat.cast_ofNat, Fin.sum_univ_two]
  ring

/-- Integrability of `kernelTraceWithin` whenever every kernel entry is integrable. -/
theorem integrable_kernelTraceWithin {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α}
    (hQ : ∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) :
    Integrable (fun ω => kernelTraceWithin n Q (fun p => X p ω)) μ := by
  simp_rw [kernelTraceWithin_eq]
  exact ((integrable_finsetSum _ fun p _ => hQ p p).const_mul _).sub
    ((integrable_finsetSum _ fun c _ =>
      (integrable_within_class_sum hQ c).const_mul _).const_mul _)

/-- Exact expectation of `kernelTraceWithin` under `HasTwoClassKernelMoments` for arbitrary
two-class sample counts. -/
theorem integral_kernelTraceWithin {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∫ ω, kernelTraceWithin n Q (fun p => X p ω) ∂μ) =
      exactExpectedTraceWithin n V₁ V₂ := by
  simp_rw [kernelTraceWithin_eq]
  rw [integral_sub
      ((integrable_finsetSum _ fun p _ => hmom.1 p p).const_mul _)
      ((integrable_finsetSum _ fun c _ =>
        (integrable_within_class_sum hmom.1 c).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun p _ => hmom.1 p p,
    integral_finsetSum _ fun c _ => (integrable_within_class_sum hmom.1 c).const_mul _,
    integral_diag_pairs_sum hmom]
  have hoff :
      (∑ c : Fin 2, ∫ ω, (1 / (n c : ℝ)) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω) ∂μ) =
        ∑ c : Fin 2, (1 / (n c : ℝ)) *
          ((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, integral_within_class_sum hmom c]
  rw [hoff, exactExpectedTraceWithin_def]

/-- Integrability of `kernelTraceBetween` whenever every kernel entry is integrable. -/
theorem integrable_kernelTraceBetween {C : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin C → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin C) × Fin (n c)) → Ω → α}
    (hQ : ∀ p q, Integrable (fun ω => Q (X p ω) (X q ω)) μ) :
    Integrable (fun ω => kernelTraceBetween n Q (fun p => X p ω)) μ := by
  simp_rw [kernelTraceBetween_eq]
  exact (((integrable_finsetSum _ fun c _ =>
      (integrable_within_class_sum hQ c).const_mul _).const_mul _).sub
    ((integrable_finsetSum _ fun c _ =>
      (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun p _ => hQ ⟨c, i⟩ p).const_mul _).const_mul _)).add
    ((integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hQ p q).const_mul _)

/-- Exact expectation of `kernelTraceBetween` under `HasTwoClassKernelMoments` for arbitrary
two-class sample counts. -/
theorem integral_kernelTraceBetween {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃) :
    (∫ ω, kernelTraceBetween n Q (fun p => X p ω) ∂μ) =
      exactExpectedTraceBetween n V₁ V₂ V₃ := by
  simp_rw [kernelTraceBetween_eq, Nat.cast_ofNat]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_finsetSum _ fun c _ => (integrable_within_class_sum hmom.1 c).const_mul _,
    integral_finsetSum _ fun c _ => (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun p _ => hmom.1 ⟨c, i⟩ p).const_mul _,
    integral_all_pairs_sum hmom, integral_sum_inv_sq_within_class_sum hmom]
  · have hsecond :
        (∑ c : Fin 2, ∫ ω, (1 / (n c : ℝ)) *
            ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩ ω) (X p ω) ∂μ) =
          ∑ c : Fin 2, (1 / (n c : ℝ)) *
            (((n c : ℝ) * ((n c : ℝ) - 1) * V₂ c + (n c : ℝ) * V₁ c) +
              (n 0 : ℝ) * (n 1 : ℝ) * V₃) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, integral_row_class_sum hmom c]
    rw [hsecond, exactExpectedTraceBetween_def]
  · exact (integrable_finsetSum _ fun c _ =>
      (integrable_within_class_sum hmom.1 c).const_mul _).const_mul _
  · exact (integrable_finsetSum _ fun c _ =>
      (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun p _ => hmom.1 ⟨c, i⟩ p).const_mul _).const_mul _
  · exact ((integrable_finsetSum _ fun c _ =>
        (integrable_within_class_sum hmom.1 c).const_mul _).const_mul _).sub
      ((integrable_finsetSum _ fun c _ =>
        (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun p _ => hmom.1 ⟨c, i⟩ p).const_mul _).const_mul _)
  · exact (integrable_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ => hmom.1 p q).const_mul _

/-! ### Seltman Ratio Expectation Expansion and Remainder Bounds -/

/-- Second-order Taylor/delta-method correction term for $\mathbb{E}[W / B]$ around
$(\mathbb{E}[W], \mathbb{E}[B])$:
$\frac{\mathrm{Var}(B)\,\mathbb{E}[W]}{\mathbb{E}[B]^3} -
\frac{\mathrm{Cov}(W, B)}{\mathbb{E}[B]^2}$. -/
def seltmanRatioCorrection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W B : Ω → ℝ) : ℝ :=
  variance B μ * (∫ ω, W ω ∂μ) / (∫ ω, B ω ∂μ) ^ 3 -
    covariance W B μ / (∫ ω, B ω ∂μ) ^ 2

theorem seltmanRatioCorrection_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W B : Ω → ℝ) :
    seltmanRatioCorrection μ W B =
      variance B μ * (∫ ω, W ω ∂μ) / (∫ ω, B ω ∂μ) ^ 3 -
        covariance W B μ / (∫ ω, B ω ∂μ) ^ 2 :=
  rfl

/-- Exact higher-order remainder in the second-order expansion of $W / B - \mu_W / \mu_B$. -/
def seltmanRatioRemainder (μ_W μ_B W B : ℝ) : ℝ :=
  (B - μ_B) ^ 2 / (B * μ_B ^ 3) * ((W - μ_W) * μ_B - μ_W * (B - μ_B))

theorem seltmanRatioRemainder_def (μ_W μ_B W B : ℝ) :
    seltmanRatioRemainder μ_W μ_B W B =
      (B - μ_B) ^ 2 / (B * μ_B ^ 3) * ((W - μ_W) * μ_B - μ_W * (B - μ_B)) :=
  rfl

/-- Exact pointwise algebraic decomposition of $W / B - \mu_W / \mu_B$ into linear, quadratic,
and cubic-and-higher remainder terms. -/
theorem ratio_sub_mean_ratio_eq_seltman {μ_W μ_B W B : ℝ} (hB : B ≠ 0) (hμB : μ_B ≠ 0) :
    W / B - μ_W / μ_B =
      (W - μ_W) / μ_B - μ_W * (B - μ_B) / μ_B ^ 2 +
        μ_W * (B - μ_B) ^ 2 / μ_B ^ 3 - (W - μ_W) * (B - μ_B) / μ_B ^ 2 +
        seltmanRatioRemainder μ_W μ_B W B := by
  rw [seltmanRatioRemainder_def]
  field_simp [hB, hμB]
  ring

/-- Eventwise upper bound on `|seltmanRatioRemainder μ_W μ_B W B|` when `|B|` is bounded below by
`δ > 0`. -/
theorem abs_seltmanRatioRemainder_le {μ_W μ_B W B δ : ℝ}
    (hδ : 0 < δ) (hB : δ ≤ |B|) (hμB : μ_B ≠ 0) :
    |seltmanRatioRemainder μ_W μ_B W B| ≤
      |W - μ_W| * (B - μ_B) ^ 2 / (δ * |μ_B| ^ 2) +
        |μ_W| * |B - μ_B| ^ 3 / (δ * |μ_B| ^ 3) := by
  have hμB_pos : 0 < |μ_B| := abs_pos.mpr hμB
  have hB_pos : 0 < |B| := lt_of_lt_of_le hδ hB
  have hden_le : δ * |μ_B| ^ 3 ≤ |B| * |μ_B| ^ 3 :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have hden_pos : 0 < δ * |μ_B| ^ 3 := by positivity
  have hquot :
      |(B - μ_B) ^ 2 / (B * μ_B ^ 3)| ≤ (B - μ_B) ^ 2 / (δ * |μ_B| ^ 3) := by
    rw [abs_div, abs_sq, abs_mul, abs_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hlin :
      |(W - μ_W) * μ_B - μ_W * (B - μ_B)| ≤
        |W - μ_W| * |μ_B| + |μ_W| * |B - μ_B| := by
    calc
      |(W - μ_W) * μ_B - μ_W * (B - μ_B)|
        ≤ |(W - μ_W) * μ_B| + |μ_W * (B - μ_B)| := abs_sub _ _
      _ = |W - μ_W| * |μ_B| + |μ_W| * |B - μ_B| := by rw [abs_mul, abs_mul]
  rw [seltmanRatioRemainder_def, abs_mul]
  calc
    |(B - μ_B) ^ 2 / (B * μ_B ^ 3)| * |(W - μ_W) * μ_B - μ_W * (B - μ_B)|
      ≤ ((B - μ_B) ^ 2 / (δ * |μ_B| ^ 3)) * (|W - μ_W| * |μ_B| + |μ_W| * |B - μ_B|) :=
        mul_le_mul hquot hlin (abs_nonneg _) (by positivity)
    _ = |W - μ_W| * (B - μ_B) ^ 2 / (δ * |μ_B| ^ 2) +
          |μ_W| * |B - μ_B| ^ 3 / (δ * |μ_B| ^ 3) := by
        have hcube : (B - μ_B) ^ 2 * |B - μ_B| = |B - μ_B| ^ 3 := by
          rw [← sq_abs]
          ring
        have hμB_ne : |μ_B| ≠ 0 := hμB_pos.ne'
        have hδ_ne : δ ≠ 0 := hδ.ne'
        have hswap :
            (B - μ_B) ^ 2 * (|μ_W| * |B - μ_B|) = |μ_W| * ((B - μ_B) ^ 2 * |B - μ_B|) := by
          ring
        rw [mul_add, div_mul_eq_mul_div, div_mul_eq_mul_div, hswap, hcube]
        congr 1
        field_simp [hδ_ne, hμB_ne]

private def seltmanPolyTerms (μ_W μ_B W B : ℝ) : ℝ :=
  (W - μ_W) / μ_B - μ_W * (B - μ_B) / μ_B ^ 2 +
    μ_W * (B - μ_B) ^ 2 / μ_B ^ 3 - (W - μ_W) * (B - μ_B) / μ_B ^ 2

private theorem integrable_seltman_poly_terms {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W B : Ω → ℝ}
    (hW : MemLp W 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun ω => seltmanPolyTerms (∫ ω', W ω' ∂μ) (∫ ω', B ω' ∂μ) (W ω) (B ω)) μ := by
  set μ_W := ∫ ω, W ω ∂μ
  set μ_B := ∫ ω, B ω ∂μ
  have hWc : MemLp (fun ω => W ω - μ_W) 2 μ := hW.sub (memLp_const μ_W)
  have hBc : MemLp (fun ω => B ω - μ_B) 2 μ := hB.sub (memLp_const μ_B)
  exact ((((hWc.integrable one_le_two).div_const μ_B).sub
      (((hBc.integrable one_le_two).const_mul μ_W).div_const (μ_B ^ 2))).add
    (((hBc.integrable_sq).const_mul μ_W).div_const (μ_B ^ 3))).sub
    ((hWc.integrable_mul hBc).div_const (μ_B ^ 2))

private theorem integral_seltman_poly_terms {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W B : Ω → ℝ}
    (hW : MemLp W 2 μ) (hB : MemLp B 2 μ) :
    (∫ ω, seltmanPolyTerms (∫ ω', W ω' ∂μ) (∫ ω', B ω' ∂μ) (W ω) (B ω) ∂μ) =
      seltmanRatioCorrection μ W B := by
  set μ_W := ∫ ω, W ω ∂μ
  set μ_B := ∫ ω, B ω ∂μ
  have hWc : MemLp (fun ω => W ω - μ_W) 2 μ := hW.sub (memLp_const μ_W)
  have hBc : MemLp (fun ω => B ω - μ_B) 2 μ := hB.sub (memLp_const μ_B)
  have ht1 : Integrable (fun ω => (W ω - μ_W) / μ_B) μ :=
    (hWc.integrable one_le_two).div_const μ_B
  have ht2 : Integrable (fun ω => μ_W * (B ω - μ_B) / μ_B ^ 2) μ :=
    ((hBc.integrable one_le_two).const_mul μ_W).div_const (μ_B ^ 2)
  have ht3 : Integrable (fun ω => μ_W * (B ω - μ_B) ^ 2 / μ_B ^ 3) μ :=
    ((hBc.integrable_sq).const_mul μ_W).div_const (μ_B ^ 3)
  have ht4 : Integrable (fun ω => (W ω - μ_W) * (B ω - μ_B) / μ_B ^ 2) μ :=
    (hWc.integrable_mul hBc).div_const (μ_B ^ 2)
  simp_rw [seltmanPolyTerms]
  rw [integral_sub _ ht4, integral_add _ ht3, integral_sub ht1 ht2]
  · have hi1 : (∫ ω, (W ω - μ_W) / μ_B ∂μ) = 0 := by
      rw [integral_div, integral_sub (hW.integrable one_le_two) (integrable_const μ_W),
        integral_const, probReal_univ, one_smul]
      simp [μ_W]
    have hi2 : (∫ ω, μ_W * (B ω - μ_B) / μ_B ^ 2 ∂μ) = 0 := by
      rw [integral_div, integral_const_mul,
        integral_sub (hB.integrable one_le_two) (integrable_const μ_B),
        integral_const, probReal_univ, one_smul]
      simp [μ_B]
    have hi3 : (∫ ω, μ_W * (B ω - μ_B) ^ 2 / μ_B ^ 3 ∂μ) =
        variance B μ * μ_W / μ_B ^ 3 := by
      rw [integral_div, integral_const_mul, ← variance_eq_integral hB.aemeasurable]
      ring
    have hi4 : (∫ ω, (W ω - μ_W) * (B ω - μ_B) / μ_B ^ 2 ∂μ) =
        covariance W B μ / μ_B ^ 2 := by
      rw [integral_div, covariance]
    rw [hi1, hi2, hi3, hi4, seltmanRatioCorrection_def]
    ring
  · exact ht1.sub ht2
  · exact (ht1.sub ht2).add ht3

/-- Integrability of the Seltman ratio remainder whenever `W` and `B` are in $L^2(\mu)$, `B ≠ 0`
almost surely, `𝔼[B] ≠ 0`, and `W / B` is integrable. -/
theorem integrable_seltmanRatioRemainder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W B : Ω → ℝ}
    (hW : MemLp W 2 μ) (hB : MemLp B 2 μ)
    (hB_ne : ∀ᵐ ω ∂μ, B ω ≠ 0) (hμB : (∫ ω, B ω ∂μ) ≠ 0)
    (hWB : Integrable (fun ω => W ω / B ω) μ) :
    Integrable (fun ω =>
      seltmanRatioRemainder (∫ ω', W ω' ∂μ) (∫ ω', B ω' ∂μ) (W ω) (B ω)) μ := by
  set μ_W := ∫ ω, W ω ∂μ
  set μ_B := ∫ ω, B ω ∂μ
  have hdiff := (hWB.sub (integrable_const (μ_W / μ_B))).sub (integrable_seltman_poly_terms hW hB)
  refine hdiff.congr ?_
  filter_upwards [hB_ne] with ω hω
  dsimp only [Pi.sub_apply]
  rw [ratio_sub_mean_ratio_eq_seltman hω hμB, seltmanPolyTerms]
  ring

/-- Exact expectation identity for a ratio of random variables $W / B$ around
$(\mathbb{E}[W], \mathbb{E}[B])$. -/
theorem integral_ratio_eq_seltman {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W B : Ω → ℝ}
    (hW : MemLp W 2 μ) (hB : MemLp B 2 μ)
    (hB_ne : ∀ᵐ ω ∂μ, B ω ≠ 0) (hμB : (∫ ω, B ω ∂μ) ≠ 0)
    (hWB : Integrable (fun ω => W ω / B ω) μ) :
    (∫ ω, W ω / B ω ∂μ) =
      (∫ ω, W ω ∂μ) / (∫ ω, B ω ∂μ) +
        seltmanRatioCorrection μ W B +
        ∫ ω, seltmanRatioRemainder (∫ ω', W ω' ∂μ) (∫ ω', B ω' ∂μ) (W ω) (B ω) ∂μ := by
  set μ_W := ∫ ω, W ω ∂μ
  set μ_B := ∫ ω, B ω ∂μ
  have hpoly_int := integrable_seltman_poly_terms hW hB
  have hrem_int := integrable_seltmanRatioRemainder hW hB hB_ne hμB hWB
  have hae : (fun ω => W ω / B ω) =ᵐ[μ] fun ω =>
      μ_W / μ_B + seltmanPolyTerms μ_W μ_B (W ω) (B ω) +
        seltmanRatioRemainder μ_W μ_B (W ω) (B ω) := by
    filter_upwards [hB_ne] with ω hω
    have hpt := ratio_sub_mean_ratio_eq_seltman (μ_W := μ_W) (W := W ω) hω hμB
    rw [seltmanPolyTerms]
    linarith
  rw [integral_congr_ae hae, integral_add _ hrem_int, integral_add (integrable_const _) hpoly_int,
    integral_const, probReal_univ, one_smul, integral_seltman_poly_terms hW hB]
  exact (integrable_const _).add hpoly_int

/-- Moment bound on the remainder in the expectation of a ratio $W / B$ when $|B| \ge \delta > 0$
almost surely. -/
theorem abs_integral_ratio_sub_seltman_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W B : Ω → ℝ} {δ : ℝ}
    (hW : MemLp W 2 μ) (hB : MemLp B 2 μ)
    (hδ_pos : 0 < δ) (hδ : ∀ᵐ ω ∂μ, δ ≤ |B ω|) (hμB : (∫ ω, B ω ∂μ) ≠ 0)
    (hWB : Integrable (fun ω => W ω / B ω) μ)
    (hW3 : Integrable (fun ω =>
      |W ω - ∫ ω', W ω' ∂μ| * (B ω - ∫ ω', B ω' ∂μ) ^ 2) μ)
    (hB3 : Integrable (fun ω => |B ω - ∫ ω', B ω' ∂μ| ^ 3) μ) :
    |(∫ ω, W ω / B ω ∂μ) -
        ((∫ ω, W ω ∂μ) / (∫ ω, B ω ∂μ) + seltmanRatioCorrection μ W B)| ≤
      (∫ ω, |W ω - ∫ ω', W ω' ∂μ| * (B ω - ∫ ω', B ω' ∂μ) ^ 2 ∂μ) /
          (δ * |∫ ω, B ω ∂μ| ^ 2) +
        |∫ ω, W ω ∂μ| * (∫ ω, |B ω - ∫ ω', B ω' ∂μ| ^ 3 ∂μ) /
          (δ * |∫ ω, B ω ∂μ| ^ 3) := by
  set μ_W := ∫ ω, W ω ∂μ
  set μ_B := ∫ ω, B ω ∂μ
  have hB_ne : ∀ᵐ ω ∂μ, B ω ≠ 0 := by
    filter_upwards [hδ] with ω hω
    exact abs_pos.mp (lt_of_lt_of_le hδ_pos hω)
  have hrem_int := integrable_seltmanRatioRemainder hW hB hB_ne hμB hWB
  have hbound_int : Integrable (fun ω =>
      |W ω - μ_W| * (B ω - μ_B) ^ 2 / (δ * |μ_B| ^ 2) +
        |μ_W| * |B ω - μ_B| ^ 3 / (δ * |μ_B| ^ 3)) μ :=
    (hW3.div_const _).add ((hB3.const_mul _).div_const _)
  have hexp := integral_ratio_eq_seltman hW hB hB_ne hμB hWB
  have hsub : (∫ ω, W ω / B ω ∂μ) - (μ_W / μ_B + seltmanRatioCorrection μ W B) =
      ∫ ω, seltmanRatioRemainder μ_W μ_B (W ω) (B ω) ∂μ := by
    linarith
  rw [hsub]
  calc
    |∫ ω, seltmanRatioRemainder μ_W μ_B (W ω) (B ω) ∂μ|
      ≤ ∫ ω, |seltmanRatioRemainder μ_W μ_B (W ω) (B ω)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (|W ω - μ_W| * (B ω - μ_B) ^ 2 / (δ * |μ_B| ^ 2) +
          |μ_W| * |B ω - μ_B| ^ 3 / (δ * |μ_B| ^ 3)) ∂μ := by
        refine integral_mono_ae hrem_int.abs hbound_int ?_
        filter_upwards [hδ] with ω hω
        exact abs_seltmanRatioRemainder_le hδ_pos hω hμB
    _ = (∫ ω, |W ω - μ_W| * (B ω - μ_B) ^ 2 ∂μ) / (δ * |μ_B| ^ 2) +
          |μ_W| * (∫ ω, |B ω - μ_B| ^ 3 ∂μ) / (δ * |μ_B| ^ 3) := by
        rw [integral_add (hW3.div_const _) ((hB3.const_mul _).div_const _),
          integral_div, integral_div, integral_const_mul]

/-- Corollary of `abs_integral_ratio_sub_seltman_le` when `W` and `B` belong to $L^3(\mu)$ and
$|B| \ge \delta > 0$ almost surely. -/
theorem abs_integral_ratio_sub_seltman_le_of_memLp_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W B : Ω → ℝ} {δ : ℝ}
    (hW3 : MemLp W 3 μ) (hB3 : MemLp B 3 μ)
    (hδ_pos : 0 < δ) (hδ : ∀ᵐ ω ∂μ, δ ≤ |B ω|) (hμB : (∫ ω, B ω ∂μ) ≠ 0) :
    |(∫ ω, W ω / B ω ∂μ) -
        ((∫ ω, W ω ∂μ) / (∫ ω, B ω ∂μ) + seltmanRatioCorrection μ W B)| ≤
      (∫ ω, |W ω - ∫ ω', W ω' ∂μ| * (B ω - ∫ ω', B ω' ∂μ) ^ 2 ∂μ) /
          (δ * |∫ ω, B ω ∂μ| ^ 2) +
        |∫ ω, W ω ∂μ| * (∫ ω, |B ω - ∫ ω', B ω' ∂μ| ^ 3 ∂μ) /
          (δ * |∫ ω, B ω ∂μ| ^ 3) := by
  set μ_W := ∫ ω, W ω ∂μ
  set μ_B := ∫ ω, B ω ∂μ
  have hW2 : MemLp W 2 μ := hW3.mono_exponent (by norm_num)
  have hB2 : MemLp B 2 μ := hB3.mono_exponent (by norm_num)
  have hWB : Integrable (fun ω => W ω / B ω) μ := by
    refine ((hW2.integrable one_le_two).norm.const_mul δ⁻¹).mono'
      (hW2.aemeasurable.div hB2.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hδ] with ω hω
    rw [Real.norm_eq_abs, abs_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos hω) (abs_nonneg _)
  have hcube {f : Ω → ℝ} (hf : MemLp f 3 μ) : Integrable (fun ω => |f ω| ^ 3) μ := by
    have h := hf.norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    rw [memLp_one_iff_integrable] at h
    refine h.congr (ae_of_all _ fun ω => ?_)
    dsimp only
    have hto : (3 : ℝ≥0∞).toReal = ((3 : ℕ) : ℝ) := by norm_num
    rw [Real.norm_eq_abs, hto, Real.rpow_natCast]
  have hWc_cube : Integrable (fun ω => |W ω - μ_W| ^ 3) μ := hcube (hW3.sub (memLp_const μ_W))
  have hBc_cube : Integrable (fun ω => |B ω - μ_B| ^ 3) μ := hcube (hB3.sub (memLp_const μ_B))
  have hWB_mix : Integrable (fun ω => |W ω - μ_W| * (B ω - μ_B) ^ 2) μ := by
    refine (hWc_cube.add hBc_cube).mono'
      ((hW2.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.mul
        ((hB2.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_sq]
    dsimp only [Pi.add_apply]
    have hsq : (B ω - μ_B) ^ 2 = |B ω - μ_B| ^ 2 := (sq_abs _).symm
    rw [hsq]
    rcases le_total |W ω - μ_W| |B ω - μ_B| with hle | hle
    · have h1 : |W ω - μ_W| * |B ω - μ_B| ^ 2 ≤ |B ω - μ_B| ^ 3 := by
        calc
          |W ω - μ_W| * |B ω - μ_B| ^ 2 ≤ |B ω - μ_B| * |B ω - μ_B| ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = |B ω - μ_B| ^ 3 := by ring
      linarith [pow_nonneg (abs_nonneg (W ω - μ_W)) 3]
    · have h1 : |W ω - μ_W| * |B ω - μ_B| ^ 2 ≤ |W ω - μ_W| ^ 3 := by
        calc
          |W ω - μ_W| * |B ω - μ_B| ^ 2 ≤ |W ω - μ_W| * |W ω - μ_W| ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) hle 2) (abs_nonneg _)
          _ = |W ω - μ_W| ^ 3 := by ring
      linarith [pow_nonneg (abs_nonneg (B ω - μ_B)) 3]
  exact abs_integral_ratio_sub_seltman_le hW2 hB2 hδ_pos hδ hμB hWB hWB_mix hBc_cube

/-- Application of the Seltman ratio expansion to the balanced-class kernel trace ratio
`paperKernelTraceWithin / paperKernelTraceBetween`. -/
theorem integral_paperKernelTrace_ratio_eq_seltman {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α}
    {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃)
    (hW : MemLp (fun ω => paperKernelTraceWithin n Q (fun p => X p ω)) 2 μ)
    (hB : MemLp (fun ω => paperKernelTraceBetween n Q (fun p => X p ω)) 2 μ)
    (hB_ne : ∀ᵐ ω ∂μ, paperKernelTraceBetween n Q (fun p => X p ω) ≠ 0)
    (hμB : paperExpectedTraceBetween n V₁ V₂ V₃ ≠ 0)
    (hWB : Integrable (fun ω =>
      paperKernelTraceWithin n Q (fun p => X p ω) /
        paperKernelTraceBetween n Q (fun p => X p ω)) μ) :
    (∫ ω, paperKernelTraceWithin n Q (fun p => X p ω) /
        paperKernelTraceBetween n Q (fun p => X p ω) ∂μ) =
      paperExpectedTraceWithin n V₁ V₂ / paperExpectedTraceBetween n V₁ V₂ V₃ +
        seltmanRatioCorrection μ
          (fun ω => paperKernelTraceWithin n Q (fun p => X p ω))
          (fun ω => paperKernelTraceBetween n Q (fun p => X p ω)) +
        ∫ ω, seltmanRatioRemainder
          (paperExpectedTraceWithin n V₁ V₂)
          (paperExpectedTraceBetween n V₁ V₂ V₃)
          (paperKernelTraceWithin n Q (fun p => X p ω))
          (paperKernelTraceBetween n Q (fun p => X p ω)) ∂μ := by
  have hEW := integral_paperKernelTraceWithin hmom
  have hEB := integral_paperKernelTraceBetween hmom
  have hμB' : (∫ ω, paperKernelTraceBetween n Q (fun p => X p ω) ∂μ) ≠ 0 := by
    rwa [hEB]
  have h := integral_ratio_eq_seltman hW hB hB_ne hμB' hWB
  rwa [hEW, hEB] at h

/-- Exact Seltman ratio expectation expansion for `kernelNc1` under `HasTwoClassKernelMoments`
for arbitrary two-class sample counts. -/
theorem integral_kernelNc1_eq_seltman {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : Fin 2 → ℕ} {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α}
    {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃)
    (hW : MemLp (fun ω => kernelTraceWithin n Q (fun p => X p ω)) 2 μ)
    (hB : MemLp (fun ω => kernelTraceBetween n Q (fun p => X p ω)) 2 μ)
    (hB_ne : ∀ᵐ ω ∂μ, kernelTraceBetween n Q (fun p => X p ω) ≠ 0)
    (hμB : exactExpectedTraceBetween n V₁ V₂ V₃ ≠ 0)
    (hnc1 : Integrable (fun ω => kernelNc1 n Q (fun p => X p ω)) μ) :
    (∫ ω, kernelNc1 n Q (fun p => X p ω) ∂μ) =
      exactExpectedTraceWithin n V₁ V₂ / exactExpectedTraceBetween n V₁ V₂ V₃ +
        seltmanRatioCorrection μ
          (fun ω => kernelTraceWithin n Q (fun p => X p ω))
          (fun ω => kernelTraceBetween n Q (fun p => X p ω)) +
        ∫ ω, seltmanRatioRemainder
          (exactExpectedTraceWithin n V₁ V₂)
          (exactExpectedTraceBetween n V₁ V₂ V₃)
          (kernelTraceWithin n Q (fun p => X p ω))
          (kernelTraceBetween n Q (fun p => X p ω)) ∂μ := by
  have hEW := integral_kernelTraceWithin hmom
  have hEB := integral_kernelTraceBetween hmom
  have hμB' : (∫ ω, kernelTraceBetween n Q (fun p => X p ω) ∂μ) ≠ 0 := by
    rwa [hEB]
  have hWB : Integrable (fun ω =>
      kernelTraceWithin n Q (fun p => X p ω) / kernelTraceBetween n Q (fun p => X p ω)) μ := by
    simpa only [kernelNc1_def] using hnc1
  have h := integral_ratio_eq_seltman hW hB hB_ne hμB' hWB
  simp_rw [kernelNc1_def]
  rwa [hEW, hEB] at h

/-- Balanced-class specialization of `integral_kernelNc1_eq_seltman` when `n 0 = n 1`, yielding
the closed-form ratio `paperExpectedTraceWithin / paperExpectedTraceBetween`. -/
theorem integral_kernelNc1_eq_seltman_of_balanced {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : Fin 2 → ℕ} (hbal : n 0 = n 1) {Q : α → α → ℝ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → α}
    {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hmom : HasTwoClassKernelMoments μ n Q X V₁ V₂ V₃)
    (hW : MemLp (fun ω => paperKernelTraceWithin n Q (fun p => X p ω)) 2 μ)
    (hB : MemLp (fun ω => paperKernelTraceBetween n Q (fun p => X p ω)) 2 μ)
    (hB_ne : ∀ᵐ ω ∂μ, paperKernelTraceBetween n Q (fun p => X p ω) ≠ 0)
    (hμB : paperExpectedTraceBetween n V₁ V₂ V₃ ≠ 0)
    (hnc1 : Integrable (fun ω => kernelNc1 n Q (fun p => X p ω)) μ) :
    (∫ ω, kernelNc1 n Q (fun p => X p ω) ∂μ) =
      paperExpectedTraceWithin n V₁ V₂ / paperExpectedTraceBetween n V₁ V₂ V₃ +
        seltmanRatioCorrection μ
          (fun ω => paperKernelTraceWithin n Q (fun p => X p ω))
          (fun ω => paperKernelTraceBetween n Q (fun p => X p ω)) +
        ∫ ω, seltmanRatioRemainder
          (paperExpectedTraceWithin n V₁ V₂)
          (paperExpectedTraceBetween n V₁ V₂ V₃)
          (paperKernelTraceWithin n Q (fun p => X p ω))
          (paperKernelTraceBetween n Q (fun p => X p ω)) ∂μ := by
  have hn0 : n 0 ≠ 0 := by
    intro h0
    have h1 : n 1 = 0 := hbal.symm.trans h0
    apply hμB
    rw [paperExpectedTraceBetween_def, sum_fin_two, h0, h1]
    simp
  have hn : ∀ c : Fin 2, 0 < n c := by
    intro c
    fin_cases c
    · exact Nat.pos_of_ne_zero hn0
    · change 0 < n 1
      rw [← hbal]
      exact Nat.pos_of_ne_zero hn0
  have hW_eq (ω : Ω) :
      kernelTraceWithin n Q (fun p => X p ω) = paperKernelTraceWithin n Q (fun p => X p ω) :=
    kernelTraceWithin_eq_paperKernelTraceWithin hn hbal Q (fun p => X p ω)
  have hB_eq (ω : Ω) :
      kernelTraceBetween n Q (fun p => X p ω) = paperKernelTraceBetween n Q (fun p => X p ω) :=
    kernelTraceBetween_eq_paperKernelTraceBetween hn hbal Q (fun p => X p ω)
  have hnc1_eq (ω : Ω) :
      kernelNc1 n Q (fun p => X p ω) =
        paperKernelTraceWithin n Q (fun p => X p ω) /
          paperKernelTraceBetween n Q (fun p => X p ω) := by
    rw [kernelNc1_def, hW_eq, hB_eq]
  simp_rw [hnc1_eq] at hnc1 ⊢
  exact integral_paperKernelTrace_ratio_eq_seltman hmom hW hB hB_ne hμB hnc1

/-! ### Gaussian Moments and Second-Order Inverse-Square Formula -/

/-- Second-order delta-method approximation to $\mathbb{E}[1 / X^2]$ for
$X \sim \mathcal{N}(\mu, \sigma^2)$:
$\frac{1}{\mu^2 + \sigma^2} + \frac{2\sigma^4 + 4\sigma^2\mu^2}{(\mu^2 + \sigma^2)^3}$. -/
def seltmanInvSqApprox (μ σ : ℝ) : ℝ :=
  1 / (μ ^ 2 + σ ^ 2) + (2 * σ ^ 4 + 4 * σ ^ 2 * μ ^ 2) / (μ ^ 2 + σ ^ 2) ^ 3

theorem seltmanInvSqApprox_def (μ σ : ℝ) :
    seltmanInvSqApprox μ σ =
      1 / (μ ^ 2 + σ ^ 2) + (2 * σ ^ 4 + 4 * σ ^ 2 * μ ^ 2) / (μ ^ 2 + σ ^ 2) ^ 3 :=
  rfl

theorem seltmanInvSqApprox_pos {μ σ : ℝ} (hσ : σ ≠ 0) :
    0 < seltmanInvSqApprox μ σ := by
  have hden : 0 < μ ^ 2 + σ ^ 2 := by positivity
  have hnum : 0 ≤ 2 * σ ^ 4 + 4 * σ ^ 2 * μ ^ 2 := by positivity
  rw [seltmanInvSqApprox_def]
  positivity

/-- The second raw moment of $X \sim \mathcal{N}(\mu, \sigma^2)$ is $\mu^2 + \sigma^2$. -/
theorem integral_sq_gaussianReal_param (μ σ : ℝ) :
    (∫ x, x ^ 2 ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) = μ ^ 2 + σ ^ 2 := by
  rw [TauCeti.Probability.integral_sq_gaussianReal]
  simp only [NNReal.coe_mk]
  ring

/-- The fourth raw moment of $X \sim \mathcal{N}(\mu, \sigma^2)$ is
$3\sigma^4 + 6\sigma^2\mu^2 + \mu^4$. -/
theorem integral_pow_four_gaussianReal_param (μ σ : ℝ) :
    (∫ x, x ^ 4 ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
      3 * σ ^ 4 + 6 * σ ^ 2 * μ ^ 2 + μ ^ 4 := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set P := gaussianReal μ v
  have h4 : MemLp (fun x : ℝ => x - μ) 4 P :=
    (memLp_id_gaussianReal 4).sub (memLp_const μ)
  have hint4 : Integrable (fun x : ℝ => (x - μ) ^ 4) P := by
    have h := h4.norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    rw [memLp_one_iff_integrable] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have hto : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [Real.norm_eq_abs, hto, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs,
      ← pow_mul]
  have hint3 : Integrable (fun x : ℝ => (x - μ) ^ 3) P := by
    refine (hint4.add (integrable_const (1 : ℝ))).mono'
      ((h4.aestronglyMeasurable).pow 3) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    dsimp only [Pi.add_apply]
    have habs4 : |x - μ| ^ 4 = (x - μ) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rcases le_total |x - μ| 1 with hx | hx
    · have hle : |x - μ| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
      linarith [pow_nonneg (abs_nonneg (x - μ)) 4]
    · have hle : |x - μ| ^ 3 ≤ |x - μ| ^ 4 := by
        calc
          |x - μ| ^ 3 = |x - μ| ^ 3 * 1 := (mul_one _).symm
          _ ≤ |x - μ| ^ 3 * |x - μ| :=
            mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg _) 3)
          _ = |x - μ| ^ 4 := by ring
      linarith
  have hint2 : Integrable (fun x : ℝ => (x - μ) ^ 2) P :=
    (h4.mono_exponent (by norm_num)).integrable_sq
  have hint1 : Integrable (fun x : ℝ => x - μ) P :=
    h4.integrable (by norm_num)
  have hm4 : (∫ x, (x - μ) ^ 4 ∂P) = 3 * σ ^ 4 := by
    rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal]
    dsimp only [v]
    rw [NNReal.coe_mk]
    ring
  have hm3 : (∫ x, (x - μ) ^ 3 ∂P) = 0 := by
    have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v 1
    rw [centralMoment] at hodd
    simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal] using hodd
  have hm2 : (∫ x, (x - μ) ^ 2 ∂P) = σ ^ 2 := by
    have heven := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1
    have hdf : Nat.doubleFactorial (2 * 1 - 1) = 1 := rfl
    dsimp only [v] at heven
    simpa [hdf, NNReal.coe_mk] using heven
  have hm1 : (∫ x, (x - μ) ∂P) = 0 := by
    have hid : Integrable (fun x : ℝ => x) P :=
      (memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl
    rw [integral_sub hid (integrable_const μ)]
    have hid_int : (∫ x : ℝ, x ∂P) = μ := integral_id_gaussianReal
    rw [hid_int, integral_const, probReal_univ, one_smul, sub_self]
  have hfun :
      (fun x : ℝ => x ^ 4) = fun x : ℝ =>
        (x - μ) ^ 4 + 4 * μ * (x - μ) ^ 3 + 6 * μ ^ 2 * (x - μ) ^ 2 +
          4 * μ ^ 3 * (x - μ) + μ ^ 4 := by
    ext x
    ring
  rw [hfun, integral_add, integral_add, integral_add, integral_add,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    hm4, hm3, hm2, hm1]
  · ring
  · exact hint4
  · exact hint3.const_mul _
  · exact hint4.add (hint3.const_mul _)
  · exact hint2.const_mul _
  · exact (hint4.add (hint3.const_mul _)).add (hint2.const_mul _)
  · exact hint1.const_mul _
  · exact ((hint4.add (hint3.const_mul _)).add (hint2.const_mul _)).add (hint1.const_mul _)
  · exact integrable_const _

/-- The variance of $X^2$ for $X \sim \mathcal{N}(\mu, \sigma^2)$ is
$2\sigma^4 + 4\sigma^2\mu^2$. -/
theorem variance_sq_gaussianReal_param (μ σ : ℝ) :
    variance (fun x : ℝ => x ^ 2) (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
      2 * σ ^ 4 + 4 * σ ^ 2 * μ ^ 2 := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set P := gaussianReal μ v
  have hint4 : Integrable (fun x : ℝ => (x ^ 2) ^ 2) P := by
    have h := (memLp_id_gaussianReal (μ := μ) (v := v) 4).norm_rpow
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    rw [memLp_one_iff_integrable] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have hto : ((4 : ℝ≥0) : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [id_eq, Real.norm_eq_abs, hto, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      sq_abs]
  have hmem2 : MemLp (fun x : ℝ => x ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hint4
  rw [variance_eq_sub hmem2]
  have hpow : ((fun x : ℝ => x ^ 2) ^ 2) = fun x : ℝ => x ^ 4 := by
    ext x
    dsimp only [Pi.pow_apply]
    ring
  change (∫ x, ((fun x : ℝ => x ^ 2) ^ 2) x ∂P) - (∫ x, x ^ 2 ∂P) ^ 2 = _
  rw [hpow]
  dsimp only [P, v]
  rw [integral_pow_four_gaussianReal_param, integral_sq_gaussianReal_param]
  ring

/-- Algebraic simplification of the second-order moment expansion for $\mathbb{E}[1 / X^2]$. -/
theorem seltman_inv_sq_formula_eq (μ σ : ℝ) :
    1 / (μ ^ 2 + σ ^ 2) +
        ((3 * σ ^ 4 + 6 * σ ^ 2 * μ ^ 2 + μ ^ 4) - (μ ^ 2 + σ ^ 2) ^ 2) /
          (μ ^ 2 + σ ^ 2) ^ 3 =
      seltmanInvSqApprox μ σ := by
  rw [seltmanInvSqApprox_def]
  congr 2
  ring

/-- Equality between the moment-ratio formula
$\frac{1}{\mathbb{E}[X^2]} + \frac{\mathrm{Var}(X^2)}{\mathbb{E}[X^2]^3}$ and
`seltmanInvSqApprox μ σ` for $X \sim \mathcal{N}(\mu, \sigma^2)$. -/
theorem seltman_inv_sq_moments_eq (μ σ : ℝ) :
    1 / (∫ x, x ^ 2 ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) +
      variance (fun x : ℝ => x ^ 2) (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) /
        (∫ x, x ^ 2 ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ^ 3 =
      seltmanInvSqApprox μ σ := by
  rw [integral_sq_gaussianReal_param, variance_sq_gaussianReal_param, seltmanInvSqApprox_def]

/-! ### Non-Integrability of $1 / X^2$ Under Non-Degenerate Gaussian Laws -/

/-- For every mean `μ` and every nonzero standard deviation `σ ≠ 0`, the function
$x \mapsto 1 / x^2$ is not integrable with respect to `gaussianReal μ (NNReal.mk (σ ^ 2) _)`. -/
theorem not_integrable_inv_sq_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ Integrable (fun x : ℝ => 1 / x ^ 2)
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    intro h
    have hv_coe : (v : ℝ) = 0 := congrArg NNReal.toReal h
    dsimp only [v] at hv_coe
    rw [NNReal.coe_mk, sq_eq_zero_iff] at hv_coe
    exact hσ hv_coe
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  intro hint
  have hpdf : Integrable (fun x : ℝ => gaussianPDFReal μ v x * (1 / x ^ 2)) volume := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp hint
  set c : ℝ :=
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(|μ| + 1) ^ 2 / (2 * (v : ℝ)))
  have hc_pos : 0 < c := by positivity
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, c ≤ gaussianPDFReal μ v x := by
    intro x hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
    have hdiff_abs : |x - μ| ≤ |μ| + 1 := by
      have htri : |x - μ| ≤ |x| + |μ| := abs_sub x μ
      linarith
    have hsq : (x - μ) ^ 2 ≤ (|μ| + 1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    have hexp_arg : -(|μ| + 1) ^ 2 / (2 * (v : ℝ)) ≤ -(x - μ) ^ 2 / (2 * (v : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    rw [gaussianPDFReal_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
  have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (hpdf.integrableOn.const_mul c⁻¹).mono'
      ((measurable_id.pow_const (-2 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_pos : 0 < x := hx.1
    have hrpow_eq : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_two, one_div]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx_pos.le (-2)), hrpow_eq]
    have h1 : c * (1 / x ^ 2) ≤ gaussianPDFReal μ v x * (1 / x ^ 2) :=
      mul_le_mul_of_nonneg_right (hbound x hx) (by positivity)
    calc
      1 / x ^ 2 = c⁻¹ * (c * (1 / x ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * (gaussianPDFReal μ v x * (1 / x ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
  have hlt : (-1 : ℝ) < -2 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow_int
  linarith

/-- For every mean `μ` and every nonzero standard deviation `σ ≠ 0`, the extended Lebesgue
integral of $x \mapsto 1 / x^2$ under `gaussianReal μ (NNReal.mk (σ ^ 2) _)` is `⊤`. -/
theorem lintegral_inv_sq_gaussianReal_eq_top (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (∫⁻ x, ENNReal.ofReal (1 / x ^ 2)
      ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) = ⊤ := by
  set P := gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have hnot : ¬ Integrable (fun x : ℝ => 1 / x ^ 2) P :=
    not_integrable_inv_sq_gaussianReal μ hσ
  have haesm : AEStronglyMeasurable (fun x : ℝ => 1 / x ^ 2) P :=
    (measurable_const.div (measurable_id.pow_const 2)).aestronglyMeasurable
  have hnot_fin : ¬ HasFiniteIntegral (fun x : ℝ => 1 / x ^ 2) P :=
    fun hfin => hnot ⟨haesm, hfin⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)] at hnot_fin
  exact eq_top_iff.mpr (not_lt.mp hnot_fin)

/-- Because $x \mapsto 1 / x^2$ is not Bochner-integrable under
`gaussianReal μ (NNReal.mk (σ ^ 2) _)` when `σ ≠ 0`, Mathlib's totalized Bochner integral
evaluates to `0`, whereas `seltmanInvSqApprox μ σ` is strictly positive. -/
theorem integral_inv_sq_gaussianReal_ne_seltmanInvSqApprox (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (∫ x, 1 / x ^ 2 ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ≠
      seltmanInvSqApprox μ σ := by
  rw [integral_undef (not_integrable_inv_sq_gaussianReal μ hσ)]
  exact (seltmanInvSqApprox_pos (μ := μ) hσ).ne

/-! ### Non-Vacuity Witness on a Two-Class Gaussian Sample Family -/

/-- Non-vacuity witness: an independent two-class 1D Gaussian sample family (`n = ![2, 2]`,
class means `-2` and `2`, variance `1 / 4`, linear kernel `Q x y = x * y`) satisfies
`HasTwoClassKernelMoments` and yields positive expected within-class and between-class traces
`1 / 8` and `65 / 16`. -/
theorem exists_twoClassGaussian_kernelMoments_witness :
    ∃ (μ : Measure (((c : Fin 2) × Fin (![2, 2] c)) → ℝ))
      (X : ((c : Fin 2) × Fin (![2, 2] c)) → (((c : Fin 2) × Fin (![2, 2] c)) → ℝ) → ℝ)
      (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ),
      IsProbabilityMeasure μ ∧
      HasTwoClassKernelMoments μ ![2, 2] (fun x y => x * y) X V₁ V₂ V₃ ∧
      paperExpectedTraceWithin ![2, 2] V₁ V₂ = 1 / 8 ∧
      paperExpectedTraceBetween ![2, 2] V₁ V₂ V₃ = 65 / 16 := by
  let n : Fin 2 → ℕ := ![2, 2]
  let m : Fin 2 → ℝ := ![-2, 2]
  let v : ℝ≥0 := NNReal.mk (1 / 4) (by norm_num)
  let P : ((c : Fin 2) × Fin (n c)) → Measure ℝ := fun p => gaussianReal (m p.1) v
  let Ω := ((c : Fin 2) × Fin (n c)) → ℝ
  let μ : Measure Ω := Measure.pi P
  let X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ := fun p ω => ω p
  let V₁ : Fin 2 → ℝ := fun c => (m c) ^ 2 + (v : ℝ)
  let V₂ : Fin 2 → ℝ := fun c => (m c) ^ 2
  let V₃ : ℝ := m 0 * m 1
  have hmp (p : (c : Fin 2) × Fin (n c)) : MeasurePreserving (X p) μ (P p) :=
    measurePreserving_eval P p
  have hmem2 (p : (c : Fin 2) × Fin (n c)) : MemLp (X p) 2 μ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp p)
  have hQ_int (p q : (c : Fin 2) × Fin (n c)) :
      Integrable (fun ω => X p ω * X q ω) μ :=
    (hmem2 p).integrable_mul (hmem2 q)
  have hmean (p : (c : Fin 2) × Fin (n c)) : (∫ ω, X p ω ∂μ) = m p.1 := by
    calc
      (∫ ω, X p ω ∂μ) = ∫ ω, id (X p ω) ∂μ := rfl
      _ = ∫ x, id x ∂(μ.map (X p)) :=
        (integral_map (hmp p).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, id x ∂(P p) := by rw [(hmp p).map_eq]
      _ = m p.1 := integral_id_gaussianReal
  have hdiag (c : Fin 2) (i : Fin (n c)) :
      (∫ ω, X ⟨c, i⟩ ω * X ⟨c, i⟩ ω ∂μ) = V₁ c := by
    calc
      (∫ ω, X ⟨c, i⟩ ω * X ⟨c, i⟩ ω ∂μ)
        = ∫ ω, (X ⟨c, i⟩ ω) ^ 2 ∂μ := by simp only [sq]
      _ = ∫ x, x ^ 2 ∂(μ.map (X ⟨c, i⟩)) :=
        (integral_map (hmp ⟨c, i⟩).aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable).symm
      _ = ∫ x, x ^ 2 ∂(P ⟨c, i⟩) := by rw [(hmp ⟨c, i⟩).map_eq]
      _ = (v : ℝ) + (m c) ^ 2 := TauCeti.Probability.integral_sq_gaussianReal (m c) v
      _ = V₁ c := add_comm _ _
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (μ := P) (X := fun _ => id) fun _ => aemeasurable_id
  have hoff_pair {p q : (c : Fin 2) × Fin (n c)} (hpq : p ≠ q) :
      (∫ ω, X p ω * X q ω ∂μ) = m p.1 * m q.1 := by
    have hind : X p ⟂ᵢ[μ] X q := ProbabilityTheory.iIndepFun.indepFun hindep hpq
    have hcov0 : covariance (X p) (X q) μ = 0 := hind.covariance_eq_zero (hmem2 p) (hmem2 q)
    have hcov_sub : covariance (X p) (X q) μ = μ[X p * X q] - μ[X p] * μ[X q] :=
      covariance_eq_sub (hmem2 p) (hmem2 q)
    change (∫ ω, (X p * X q) ω ∂μ) = m p.1 * m q.1
    rw [hmean p, hmean q] at hcov_sub
    linarith
  have hoff_within (c : Fin 2) (i j : Fin (n c)) (hij : i ≠ j) :
      (∫ ω, X ⟨c, i⟩ ω * X ⟨c, j⟩ ω ∂μ) = V₂ c := by
    have hpq : (⟨c, i⟩ : (c : Fin 2) × Fin (n c)) ≠ ⟨c, j⟩ :=
      fun h => hij (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [hoff_pair hpq]
    simp [V₂, sq]
  have hoff_between (c c' : Fin 2) (hcc : c ≠ c') (i : Fin (n c)) (j : Fin (n c')) :
      (∫ ω, X ⟨c, i⟩ ω * X ⟨c', j⟩ ω ∂μ) = V₃ := by
    have hpq : (⟨c, i⟩ : (c : Fin 2) × Fin (n c)) ≠ ⟨c', j⟩ :=
      fun h => hcc (congrArg Sigma.fst h)
    rw [hoff_pair hpq]
    fin_cases c <;> fin_cases c'
    · exact absurd rfl hcc
    · rfl
    · exact mul_comm (m 1) (m 0)
    · exact absurd rfl hcc
  have hmom : HasTwoClassKernelMoments μ n (fun x y => x * y) X V₁ V₂ V₃ :=
    ⟨hQ_int, hdiag, hoff_within, hoff_between⟩
  have hN : totalSamples n = 4 := by
    rw [totalSamples_fin_two]
    simp [n]
  have hW : paperExpectedTraceWithin n V₁ V₂ = 1 / 8 := by
    rw [paperExpectedTraceWithin_def]
    simp_rw [sum_fin_two]
    rw [hN]
    dsimp only [n, V₁, V₂, m, v]
    simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_mk]
    norm_num
  have hB : paperExpectedTraceBetween n V₁ V₂ V₃ = 65 / 16 := by
    rw [paperExpectedTraceBetween_def]
    simp_rw [sum_fin_two]
    rw [hN]
    dsimp only [n, V₁, V₂, V₃, m, v]
    simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_mk]
    norm_num
  exact ⟨μ, X, V₁, V₂, V₃, inferInstance, hmom, hW, hB⟩

end Papers.arxiv_2406_02105
