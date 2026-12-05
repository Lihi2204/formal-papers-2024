module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Parastoo
   Sadeghi, Tobias J. Oechtering, Mikael Skoglund, "Quantifying Privacy via Information
   Density", arXiv:2402.12967 (v1), https://arxiv.org/abs/2402.12967v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12967.MechanismDesign

/-!
# Source Discrepancies and Boundary Counterexamples

This module documents and formalizes explicit finite-alphabet counterexamples on `Fin 2` under
the uniform binary prior `binaryUniformPrior` ($P_X(0) = P_X(1) = 1/2$, $p_{\min}(P_X) = 1/2$)
for the two boundary condition discrepancies in Grosse, Saeidian, Sadeghi, Oechtering, and
Skoglund, *"Quantifying Privacy via Information Density"* (`arXiv:2402.12967v1`):

1. **Closed vs. strict inequality in Corollary 1 (`sections/newrelations.tex`, `corr:PML->ALIP`)**:
   at $\varepsilon = \log(1 / (1 - p_{\min}(P_X))) = \ln 2$, `idKernel` satisfies $\ln 2$-PML while
   failing $(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$.
2. **Omitted logarithm in the high-privacy threshold of Proposition 3 (`sections/mechdesign.tex`,
   `prop:optimalPML`) and Corollary 4 (`sections/mechdesign.tex`, `corr:optMech`)**: both statements
   write $\varepsilon_u < 1 / (1 - p_{\min})$ instead of
   $\varepsilon_u < \log(1 / (1 - p_{\min}))$. At $\varepsilon_u = \ln 2 < 2 = 1 / (1 - 1/2)$,
   `idKernel` is uniquely optimal for $\ln 2$-PML under expected truthful-reporting utility
   (`expectedUtility binaryUniformPrior (fun x y ↦ if x = y then 1 else 0)`), yet fails
   $(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2402_12967.counterexample_corr_PML_to_ALIP_boundary`: counterexample to the
  closed endpoint $\varepsilon \le \log(1 / (1 - p_{\min}))$ in Corollary 1.
- `Papers.arxiv_2402_12967.log_two_lt_inv_one_sub_pMin_binaryUniform`: verification that
  $\varepsilon_u = \ln 2$ satisfies $\varepsilon_u < 1 / (1 - p_{\min}(P_X))$ for
  `binaryUniformPrior`.
- `Papers.arxiv_2402_12967.isOptimalPML_binaryUniformPrior_idKernel_truthful`: `idKernel` is
  optimal for $\ln 2$-PML under expected truthful-reporting utility.
- `Papers.arxiv_2402_12967.counterexample_prop_optimalPML_threshold`: counterexample to the
  stated threshold $\varepsilon_u < 1 / (1 - p_{\min})$ in Proposition 3 and Corollary 4.

## Source correspondence

From `sections/newrelations.tex` and
`sections/mechdesign.tex` (`arXiv:2402.12967v1`):

- `sections/newrelations.tex`, `\label{corr:PML->ALIP}`:
  `counterexample_corr_PML_to_ALIP_boundary`.
- `sections/mechdesign.tex`, `\label{corr:optMech}`:
  `log_two_lt_inv_one_sub_pMin_binaryUniform`,
  `isOptimalPML_binaryUniformPrior_idKernel_truthful`,
  `counterexample_prop_optimalPML_threshold`.

## Formalization notes

- See `Papers/arxiv_2402_12967/README.md` (`## Formalization Notes`) for full details on both
  boundary discrepancies.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section BoundaryCounterexamples

/-- Counterexample to the non-strict inequality $\varepsilon \le \log(1 / (1 - p_{\min}))$ in
Corollary 1 (`sections/newrelations.tex`, `corr:PML->ALIP`): on `Fin 2` with `binaryUniformPrior`,
$\varepsilon = \ln 2 = \log(1 / (1 - p_{\min}))$, `idKernel` satisfies $\ln 2$-PML, yet fails
$(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$. -/
theorem counterexample_corr_PML_to_ALIP_boundary :
    Real.log 2 ≤ Real.log (1 / (1 - pMin binaryUniformPrior)) ∧
      IsPML binaryUniformPrior (idKernel : Fin 2 → Fin 2 → ℝ)
        isProbDist_binaryUniformPrior (Real.log 2) ∧
      ∀ ε_l : ℝ, ¬ IsALIP binaryUniformPrior (idKernel : Fin 2 → Fin 2 → ℝ) ε_l (Real.log 2) :=
  ⟨by
    rw [pMin_binaryUniformPrior]
    norm_num,
    isPML_binaryUniformPrior_idKernel_log_two,
    not_isALIP_binaryUniformPrior_idKernel⟩

/-- Under `binaryUniformPrior`, $1 / (1 - p_{\min}(P_X)) = 2$ and $\ln 2 < 2$, so
$\varepsilon_u = \ln 2$ satisfies the unlogged threshold $\varepsilon_u < 1 / (1 - p_{\min}(P_X))$
written in Proposition 3 and Corollary 4 of `sections/mechdesign.tex`. -/
lemma log_two_lt_inv_one_sub_pMin_binaryUniform :
    Real.log 2 < 1 / (1 - pMin binaryUniformPrior) := by
  rw [pMin_binaryUniformPrior]
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  linarith

/-- Under `binaryUniformPrior` and expected truthful-reporting utility
$u(x, y) = \mathbf{1}_{x = y}$, `idKernel` achieves utility $1$ and is optimal among all
$\ln 2$-PML mechanisms. -/
theorem isOptimalPML_binaryUniformPrior_idKernel_truthful :
    IsOptimalMechanism
      (expectedUtility binaryUniformPrior (fun x y : Fin 2 ↦ if x = y then (1 : ℝ) else 0))
      (fun K ↦ IsPML binaryUniformPrior K isProbDist_binaryUniformPrior (Real.log 2))
      (idKernel : Fin 2 → Fin 2 → ℝ) := by
  refine ⟨isDiscreteMarkovKernel_idKernel, isPML_binaryUniformPrior_idKernel_log_two, ?_⟩
  intro Q hQ _
  have hid_val :
      expectedUtility binaryUniformPrior (fun x y : Fin 2 ↦ if x = y then (1 : ℝ) else 0)
        (idKernel : Fin 2 → Fin 2 → ℝ) = 1 := by
    simp [expectedUtility_def, binaryUniformPrior_apply, idKernel_apply]
  rw [hid_val, expectedUtility_def, Fin.sum_univ_two]
  simp only [binaryUniformPrior_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, ↓reduceIte,
    mul_one, mul_zero, add_zero, one_ne_zero, zero_add]
  have h0 : Q 0 0 ≤ 1 := hQ.le_one 0 0
  have h1 : Q 1 1 ≤ 1 := hQ.le_one 1 1
  linarith

/-- Counterexample to the stated threshold $\varepsilon_u < 1 / (1 - p_{\min})$ in Proposition 3
(`sections/mechdesign.tex`, `prop:optimalPML`) and Corollary 4 (`corr:optMech`): under
`binaryUniformPrior` at $\varepsilon_u = \ln 2 < 1 / (1 - p_{\min}(P_X))$, `idKernel` is optimal
for $\ln 2$-PML under expected truthful-reporting utility, whereas no mechanism satisfies
$(\varepsilon_l, \ln 2)$-ALIP with the same utility (and `idKernel` fails
$(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$). -/
theorem counterexample_prop_optimalPML_threshold :
    Real.log 2 < 1 / (1 - pMin binaryUniformPrior) ∧
      IsOptimalMechanism
        (expectedUtility binaryUniformPrior (fun x y : Fin 2 ↦ if x = y then (1 : ℝ) else 0))
        (fun K ↦ IsPML binaryUniformPrior K isProbDist_binaryUniformPrior (Real.log 2))
        (idKernel : Fin 2 → Fin 2 → ℝ) ∧
      ∀ ε_l : ℝ,
        ¬ IsOptimalMechanism
          (expectedUtility binaryUniformPrior (fun x y : Fin 2 ↦ if x = y then (1 : ℝ) else 0))
          (fun K ↦ IsALIP binaryUniformPrior K ε_l (Real.log 2))
          (idKernel : Fin 2 → Fin 2 → ℝ) :=
  ⟨log_two_lt_inv_one_sub_pMin_binaryUniform,
    isOptimalPML_binaryUniformPrior_idKernel_truthful,
    fun ε_l hopt ↦ not_isALIP_binaryUniformPrior_idKernel ε_l hopt.2.1⟩

end BoundaryCounterexamples

end Papers.arxiv_2402_12967
