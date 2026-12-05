module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import Papers.arxiv_2411_12443.SecondOrderPML

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Second-Order PML Explicit Finite-Difference Scheme (`arXiv:2411.12443`)

Formalization of the explicit finite-difference scheme for the second-order perfectly matched
layer (PML) system from Section 3.2 (lines 362–380) of `main.tex`
(`arXiv:2411.12443`):

1. **Auxiliary field and displacement updates**: `pml2PsiStep` (eqs. (364)–(367)), the unreduced
   central-difference time equation `IsPml2CentralTimeEq` (eqs. (371)–(374)), and the explicit
   step `pml2UStep = pml2UStepRHS / pml2UStepCoeff` (repaired eqs. (377)–(380), retaining the `τ²`
   factor on `λ_x(x_i) λ_y(y_j) u_{i,j}^t`).
2. **Exact algebraic rearrangement and undamped reduction**: `pml2UStepCoeff_pos`,
   `isPml2CentralTimeEq_iff_pml2UStep`, and `pml2UStep_zero_damping`.
3. **Truncation consistency**: `O(τ + h²)` consistency `pml2PsiStep_truncation_bound` for `ψ`,
   synchronous `O(τ² + h²)` central-difference consistency `pml2CentralTime_truncation_bound`,
   staggered `O(τ + h²)` central-difference consistency
   `pml2StaggeredCentralTime_truncation_bound` on `IsPml2CentralTimeEq` (eqs. (371)–(374)), and
   `O(τ + h²)` explicit displacement consistency `pml2UStep_truncation_bound` on `pml2UStep`
   (repaired eqs. (377)–(380)).

## Main declarations

* `Papers.arxiv_2411_12443.pml2PsiStep`,
  `Papers.arxiv_2411_12443.pml2PsiStep_def`,
  `Papers.arxiv_2411_12443.IsPml2CentralTimeEq`,
  `Papers.arxiv_2411_12443.isPml2CentralTimeEq_iff`,
  `Papers.arxiv_2411_12443.pml2UStepCoeff`,
  `Papers.arxiv_2411_12443.pml2UStepCoeff_def`,
  `Papers.arxiv_2411_12443.pml2UStepCoeff_pos`,
  `Papers.arxiv_2411_12443.pml2UStepRHS`,
  `Papers.arxiv_2411_12443.pml2UStepRHS_def`,
  `Papers.arxiv_2411_12443.pml2UStep`,
  `Papers.arxiv_2411_12443.pml2UStep_def`.
* `Papers.arxiv_2411_12443.isPml2CentralTimeEq_iff_pml2UStep`,
  `Papers.arxiv_2411_12443.pml2UStep_zero_damping`,
  `Papers.arxiv_2411_12443.pml2PsiStep_truncation_bound`,
  `Papers.arxiv_2411_12443.pml2CentralTime_truncation_bound`,
  `Papers.arxiv_2411_12443.pml2StaggeredCentralTime_truncation_bound`,
  `Papers.arxiv_2411_12443.pml2UStep_truncation_bound`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 3.2 (lines 362–380):
  `pml2PsiStep`, `IsPml2CentralTimeEq`, `pml2UStepCoeff`, `pml2UStepRHS`, `pml2UStep`,
  `isPml2CentralTimeEq_iff_pml2UStep`, `pml2UStep_zero_damping`, `pml2PsiStep_truncation_bound`,
  `pml2CentralTime_truncation_bound`, `pml2StaggeredCentralTime_truncation_bound`,
  `pml2UStep_truncation_bound`.

## Formalization Notes

* In Section 3.2, multiplying eqs. (371)–(374) by `τ²` yields `(2 - τ² λ_x(x_i) λ_y(y_j)) u_{i,j}^t`
  on the right-hand side, whereas displayed eq. (377) omits the `τ²` factor and prints
  `(2 - λ_x(x_i) λ_y(y_j)) u_{i,j}^t`. Here `pml2UStepRHS` and `pml2UStep` formalize the exact
  algebraic rearrangement of eqs. (371)–(374) (`isPml2CentralTimeEq_iff_pml2UStep`); the literal
  printed formula and its concrete counterexample are formalized in `Errata.lean` and documented
  in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open NumericalAnalysis
open Filter InnerProductSpace MeasureTheory Real Set
open scoped Gradient Laplacian Topology

noncomputable section

section SecondOrderFDM

/-- Forward-Euler / centered-space update for the second-order PML auxiliary variable `ψ`
(eqs. (364)–(367)). -/
def pml2PsiStep (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (u psi vxNext vyNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  psi (i, j) + τ * μ *
    ((lamY (yGrid j) / ρ) * (gridEvenDiffX 1 u (i, j) / h ^ 2) +
     (lamX (xGrid i) / ρ) * (gridEvenDiffY 1 u (i, j) / h ^ 2) -
     lamY (yGrid j) *
       ((lamX (xGrid (i + 1)) * vxNext (i + 1, j) -
         lamX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h)) -
     lamX (xGrid i) *
       ((lamY (yGrid (j + 1)) * vyNext (i, j + 1) -
         lamY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)))

/-- Definitional unfolding of `pml2PsiStep`. -/
theorem pml2PsiStep_def (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (u psi vxNext vyNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml2PsiStep μ ρ h τ lamX lamY xGrid yGrid u psi vxNext vyNext i j =
      psi (i, j) + τ * μ *
        ((lamY (yGrid j) / ρ) * (gridEvenDiffX 1 u (i, j) / h ^ 2) +
         (lamX (xGrid i) / ρ) * (gridEvenDiffY 1 u (i, j) / h ^ 2) -
         lamY (yGrid j) *
           ((lamX (xGrid (i + 1)) * vxNext (i + 1, j) -
             lamX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h)) -
         lamX (xGrid i) *
           ((lamY (yGrid (j + 1)) * vyNext (i, j + 1) -
             lamY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h))) := rfl

/-- Unreduced central-difference time-discretized equation (eqs. (371)–(374)) for the third
equation of the second-order PML system `\label{2orderpml}`. -/
def IsPml2CentralTimeEq (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr uNext vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) : Prop :=
  (uNext (i, j) - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
    (lamX (xGrid i) + lamY (yGrid j)) * ((uNext (i, j) - uPrev (i, j)) / (2 * τ)) +
    lamX (xGrid i) * lamY (yGrid j) * uCurr (i, j) =
  -μ * ((lamX (xGrid (i + 1)) * vxNext (i + 1, j) -
          lamX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
        (lamY (yGrid (j + 1)) * vyNext (i, j + 1) -
          lamY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
  (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
  psiNext (i, j)

/-- Definitional unfolding of `IsPml2CentralTimeEq`. -/
@[simp, grind =]
theorem isPml2CentralTimeEq_iff (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr uNext vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    IsPml2CentralTimeEq μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr uNext vxNext vyNext psiNext i j ↔
      (uNext (i, j) - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
        (lamX (xGrid i) + lamY (yGrid j)) * ((uNext (i, j) - uPrev (i, j)) / (2 * τ)) +
        lamX (xGrid i) * lamY (yGrid j) * uCurr (i, j) =
      -μ * ((lamX (xGrid (i + 1)) * vxNext (i + 1, j) -
              lamX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
            (lamY (yGrid (j + 1)) * vyNext (i, j + 1) -
              lamY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
      (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
      psiNext (i, j) := Iff.rfl

/-- Leading left-hand coefficient `1 + (τ / 2) (λ_x(x_i) + λ_y(y_j))` in eq. (377). -/
def pml2UStepCoeff (τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ) (i j : ℤ) : ℝ :=
  1 + (τ / 2) * (lamX (xGrid i) + lamY (yGrid j))

/-- Definitional unfolding of `pml2UStepCoeff`. -/
theorem pml2UStepCoeff_def (τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ) (i j : ℤ) :
    pml2UStepCoeff τ lamX lamY xGrid yGrid i j =
      1 + (τ / 2) * (lamX (xGrid i) + lamY (yGrid j)) := rfl

/-- Strict positivity of `pml2UStepCoeff` for `0 ≤ τ` and nonnegative damping `0 ≤ λ_x, λ_y`. -/
theorem pml2UStepCoeff_pos {τ : ℝ} (hτ : 0 ≤ τ) {lamX lamY : ℝ → ℝ}
    {xGrid yGrid : ℤ → ℝ} {i j : ℤ}
    (hx : 0 ≤ lamX (xGrid i)) (hy : 0 ≤ lamY (yGrid j)) :
    0 < pml2UStepCoeff τ lamX lamY xGrid yGrid i j := by
  rw [pml2UStepCoeff_def]
  have hnonneg : 0 ≤ (τ / 2) * (lamX (xGrid i) + lamY (yGrid j)) :=
    mul_nonneg (div_nonneg hτ zero_le_two) (add_nonneg hx hy)
  linarith

/-- Right-hand side of the explicit second-order PML `u` update (repaired eqs. (377)–(380),
retaining `(2 - τ² λ_x(x_i) λ_y(y_j)) u_{i,j}^t` obtained by multiplying eq. (371) by `τ²`). -/
def pml2UStepRHS (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  (2 - τ ^ 2 * lamX (xGrid i) * lamY (yGrid j)) * uCurr (i, j) -
    (1 - (τ / 2) * (lamX (xGrid i) + lamY (yGrid j))) * uPrev (i, j) -
    (μ * τ ^ 2 / (2 * h)) *
      (lamX (xGrid (i + 1)) * vxNext (i + 1, j) - lamX (xGrid (i - 1)) * vxNext (i - 1, j) +
       lamY (yGrid (j + 1)) * vyNext (i, j + 1) - lamY (yGrid (j - 1)) * vyNext (i, j - 1)) +
    (μ * τ ^ 2 / (ρ * h ^ 2)) * (gridEvenDiffX 1 uCurr (i, j) + gridEvenDiffY 1 uCurr (i, j)) +
    τ ^ 2 * psiNext (i, j)

/-- Explicit second-order PML displacement update `u_{i,j}^{t+1} = RHS / coeff` (repaired
eqs. (377)–(380)). -/
def pml2UStep (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  pml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j /
    pml2UStepCoeff τ lamX lamY xGrid yGrid i j

/-- Definitional unfolding of `pml2UStepRHS`. -/
theorem pml2UStepRHS_def (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      (2 - τ ^ 2 * lamX (xGrid i) * lamY (yGrid j)) * uCurr (i, j) -
        (1 - (τ / 2) * (lamX (xGrid i) + lamY (yGrid j))) * uPrev (i, j) -
        (μ * τ ^ 2 / (2 * h)) *
          (lamX (xGrid (i + 1)) * vxNext (i + 1, j) - lamX (xGrid (i - 1)) * vxNext (i - 1, j) +
           lamY (yGrid (j + 1)) * vyNext (i, j + 1) - lamY (yGrid (j - 1)) * vyNext (i, j - 1)) +
        (μ * τ ^ 2 / (ρ * h ^ 2)) * (gridEvenDiffX 1 uCurr (i, j) + gridEvenDiffY 1 uCurr (i, j)) +
        τ ^ 2 * psiNext (i, j) := rfl

/-- Definitional unfolding of `pml2UStep`. -/
theorem pml2UStep_def (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      pml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j /
        pml2UStepCoeff τ lamX lamY xGrid yGrid i j := rfl

/-- **Exact Algebraic Rearrangement Theorem (eqs. (371)–(374) ↔ repaired eqs. (377)–(380))**:
for `τ ≠ 0`, `h ≠ 0`, `ρ ≠ 0`, and nonvanishing leading coefficient `pml2UStepCoeff ≠ 0`, the
central-difference equation `IsPml2CentralTimeEq` holds if and only if
`uNext (i, j) = pml2UStep ... i j`. -/
theorem isPml2CentralTimeEq_iff_pml2UStep {μ ρ h τ : ℝ} (hτ : τ ≠ 0) (hh : h ≠ 0) (hρ : ρ ≠ 0)
    {lamX lamY : ℝ → ℝ} {xGrid yGrid : ℤ → ℝ}
    {uPrev uCurr uNext vxNext vyNext psiNext : ℤ × ℤ → ℝ} {i j : ℤ}
    (hc : pml2UStepCoeff τ lamX lamY xGrid yGrid i j ≠ 0) :
    IsPml2CentralTimeEq μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr uNext vxNext vyNext psiNext i j ↔
      uNext (i, j) =
        pml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j := by
  rw [isPml2CentralTimeEq_iff, pml2UStep_def, eq_div_iff hc]
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  have hid : pml2UStepCoeff τ lamX lamY xGrid yGrid i j * uNext (i, j) -
      pml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      τ ^ 2 *
        (((uNext (i, j) - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
          (lamX (xGrid i) + lamY (yGrid j)) * ((uNext (i, j) - uPrev (i, j)) / (2 * τ)) +
          lamX (xGrid i) * lamY (yGrid j) * uCurr (i, j)) -
        (-μ * ((lamX (xGrid (i + 1)) * vxNext (i + 1, j) -
                lamX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
              (lamY (yGrid (j + 1)) * vyNext (i, j + 1) -
                lamY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
          (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
          psiNext (i, j))) := by
    rw [pml2UStepCoeff_def, pml2UStepRHS_def]
    field_simp [hτ, hh, hρ]
    ring
  constructor
  · intro heq
    have h0 : pml2UStepCoeff τ lamX lamY xGrid yGrid i j * uNext (i, j) -
        pml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j = 0 := by
      rw [hid, heq, sub_self, mul_zero]
    linarith
  · intro heq
    have h0 : τ ^ 2 *
        (((uNext (i, j) - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
          (lamX (xGrid i) + lamY (yGrid j)) * ((uNext (i, j) - uPrev (i, j)) / (2 * τ)) +
          lamX (xGrid i) * lamY (yGrid j) * uCurr (i, j)) -
        (-μ * ((lamX (xGrid (i + 1)) * vxNext (i + 1, j) -
                lamX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
              (lamY (yGrid (j + 1)) * vyNext (i, j + 1) -
                lamY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
          (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
          psiNext (i, j))) = 0 := by
      rw [← hid]
      linarith [heq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hτ2)

/-- Undamped interior reduction: when `lamX = lamY = 0` and `psiNext = 0`, `pml2UStep` reduces
identically to the classical homogeneous central-difference step
`2 uCurr - uPrev + (τ² μ / (ρ h²)) * gridAxisEvenDiff 1 uCurr`. -/
theorem pml2UStep_zero_damping (μ ρ h τ : ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml2UStep μ ρ h τ (fun _ ↦ 0) (fun _ ↦ 0) xGrid yGrid uPrev uCurr vxNext vyNext
        (fun _ ↦ 0) i j =
      2 * uCurr (i, j) - uPrev (i, j) +
        (μ * τ ^ 2 / (ρ * h ^ 2)) *
          (gridEvenDiffX 1 uCurr (i, j) + gridEvenDiffY 1 uCurr (i, j)) := by
  rw [pml2UStep_def, pml2UStepRHS_def, pml2UStepCoeff_def]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, div_one, one_mul]

private theorem forward_diff_error_1d {g : ℝ → ℝ} {s δ M : ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ 2 g) (hM : ∀ y ∈ Icc s (s + δ), |iteratedDeriv 2 g y| ≤ M) :
    |(g (s + δ) - g s) / δ - deriv g s| ≤ M / 2 * δ := by
  have hne : s ≠ s + δ := by linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    ((hg.of_le le_rfl).contDiffOn)
  have hu : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hne
  have hm_s : s ∈ uIcc s (s + δ) := left_mem_uIcc
  have htay : taylorWithinEval g 1 (uIcc s (s + δ)) s (s + δ) = g s + δ * deriv g s := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have hi1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    rw [hi1, iteratedDeriv_one]
    simp only [add_sub_cancel_left, smul_eq_mul]
    ring
  rw [htay] at hξ_eq
  have hdiv : (g (s + δ) - g s) / δ - deriv g s =
      (g (s + δ) - (g s + δ * deriv g s)) / δ := by
    field_simp [hδ.ne']
    ring
  have hξ_icc : ξ ∈ Icc s (s + δ) := by
    rw [← uIcc_of_le (by linarith : s ≤ s + δ)]
    exact uIoo_subset_uIcc_self hξ_mem
  rw [hdiv, hξ_eq, add_sub_cancel_left, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos hδ]
  have hfac : |((1 + 1 : ℕ).factorial : ℝ)| = 2 := by norm_num [Nat.factorial]
  rw [hfac]
  have hb : |iteratedDeriv (1 + 1) g ξ| * δ ^ (1 + 1) / 2 / δ =
      |iteratedDeriv 2 g ξ| / 2 * δ := by
    field_simp [hδ.ne']
  rw [hb]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM ξ hξ_icc) (by norm_num)) hδ.le

private theorem central_first_diff_error_1d {g : ℝ → ℝ} {s δ M : ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ 3 g) (hM : ∀ y ∈ Icc (s - δ) (s + δ), |iteratedDeriv 3 g y| ≤ M) :
    |(g (s + δ) - g (s - δ)) / (2 * δ) - deriv g s| ≤ M / 6 * δ ^ 2 := by
  have hne_p : s ≠ s + δ := by linarith
  have hne_m : s ≠ s - δ := by linarith
  obtain ⟨ξp, hξp_mem, hξp_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_p
    ((hg.of_le le_rfl).contDiffOn)
  obtain ⟨ξm, hξm_mem, hξm_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_m
    ((hg.of_le le_rfl).contDiffOn)
  have hup : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hne_p
  have hum : UniqueDiffOn ℝ (uIcc s (s - δ)) := uniqueDiffOn_uIcc hne_m
  have htp : taylorWithinEval g 2 (uIcc s (s + δ)) s (s + δ) =
      g s + δ * deriv g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = deriv g s := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt)
        left_mem_uIcc, iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 g (uIcc s (s + δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt)
        left_mem_uIcc
    rw [h1, h2]
    simp only [add_sub_cancel_left, Nat.factorial_one, Nat.cast_one, smul_eq_mul]
    ring
  have htm : taylorWithinEval g 2 (uIcc s (s - δ)) s (s - δ) =
      g s - δ * deriv g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s - δ)) s = deriv g s := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt)
        left_mem_uIcc, iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 g (uIcc s (s - δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt)
        left_mem_uIcc
    rw [h1, h2]
    simp only [sub_sub_cancel_left, Nat.factorial_one, Nat.cast_one, smul_eq_mul]
    ring
  rw [htp] at hξp_eq
  rw [htm] at hξm_eq
  have hξp_icc : ξp ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξp ∈ Icc s (s + δ) := by
      rw [← uIcc_of_le (by linarith : s ≤ s + δ)]
      exact uIoo_subset_uIcc_self hξp_mem
    exact ⟨by linarith [h1.1], h1.2⟩
  have hξm_icc : ξm ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξm ∈ Icc (s - δ) s := by
      rw [← uIcc_of_ge (by linarith : s - δ ≤ s)]
      exact uIoo_subset_uIcc_self hξm_mem
    exact ⟨h1.1, by linarith [h1.2]⟩
  have hfac : |((2 + 1 : ℕ).factorial : ℝ)| = 6 := by norm_num [Nat.factorial]
  have hp_b : |g (s + δ) - (g s + δ * deriv g s + δ ^ 2 / 2 * iteratedDeriv 2 g s)| ≤
      M * δ ^ 3 / 6 := by
    rw [hξp_eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξp hξp_icc) (pow_nonneg hδ.le 3)) (by norm_num)
  have hm_b : |g (s - δ) - (g s - δ * deriv g s + δ ^ 2 / 2 * iteratedDeriv 2 g s)| ≤
      M * δ ^ 3 / 6 := by
    rw [hξm_eq, sub_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_neg, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξm hξm_icc) (pow_nonneg hδ.le 3)) (by norm_num)
  have hdiv : (g (s + δ) - g (s - δ)) / (2 * δ) - deriv g s =
      ((g (s + δ) - (g s + δ * deriv g s + δ ^ 2 / 2 * iteratedDeriv 2 g s)) -
        (g (s - δ) - (g s - δ * deriv g s + δ ^ 2 / 2 * iteratedDeriv 2 g s))) / (2 * δ) := by
    field_simp [hδ.ne']
    ring
  rw [hdiv, abs_div, abs_of_pos (mul_pos two_pos hδ)]
  have htri : |(g (s + δ) - (g s + δ * deriv g s + δ ^ 2 / 2 * iteratedDeriv 2 g s)) -
      (g (s - δ) - (g s - δ * deriv g s + δ ^ 2 / 2 * iteratedDeriv 2 g s))| ≤
      M * δ ^ 3 / 3 := by
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ M * δ ^ 3 / 6 + M * δ ^ 3 / 6 := add_le_add hp_b hm_b
      _ = M * δ ^ 3 / 3 := by ring
  calc |_ - _| / (2 * δ) ≤ (M * δ ^ 3 / 3) / (2 * δ) :=
        div_le_div_of_nonneg_right htri (mul_pos two_pos hδ).le
    _ = M / 6 * δ ^ 2 := by field_simp [hδ.ne']; ring

private theorem central_second_diff_error_1d {g : ℝ → ℝ} {s δ M : ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y ∈ Icc (s - δ) (s + δ), |iteratedDeriv 4 g y| ≤ M) :
    |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s| ≤ M / 12 * δ ^ 2 := by
  have hne_p : s ≠ s + δ := by linarith
  have hne_m : s ≠ s - δ := by linarith
  obtain ⟨ξp, hξp_mem, hξp_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p
    ((hg.of_le le_rfl).contDiffOn)
  obtain ⟨ξm, hξm_mem, hξm_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m
    ((hg.of_le le_rfl).contDiffOn)
  have hup : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hne_p
  have hum : UniqueDiffOn ℝ (uIcc s (s - δ)) := uniqueDiffOn_uIcc hne_m
  have htp : taylorWithinEval g 3 (uIcc s (s + δ)) s (s + δ) =
      g s + δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s +
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h2 : iteratedDerivWithin 2 g (uIcc s (s + δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h3 : iteratedDerivWithin 3 g (uIcc s (s + δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    rw [h1, h2, h3]
    simp only [add_sub_cancel_left, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  have htm : taylorWithinEval g 3 (uIcc s (s - δ)) s (s - δ) =
      g s - δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s -
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s - δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h2 : iteratedDerivWithin 2 g (uIcc s (s - δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h3 : iteratedDerivWithin 3 g (uIcc s (s - δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    rw [h1, h2, h3]
    simp only [sub_sub_cancel_left, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  rw [htp] at hξp_eq
  rw [htm] at hξm_eq
  have hξp_icc : ξp ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξp ∈ Icc s (s + δ) := by
      rw [← uIcc_of_le (by linarith : s ≤ s + δ)]
      exact uIoo_subset_uIcc_self hξp_mem
    exact ⟨by linarith [h1.1], h1.2⟩
  have hξm_icc : ξm ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξm ∈ Icc (s - δ) s := by
      rw [← uIcc_of_ge (by linarith : s - δ ≤ s)]
      exact uIoo_subset_uIcc_self hξm_mem
    exact ⟨h1.1, by linarith [h1.2]⟩
  have hfac : |((3 + 1 : ℕ).factorial : ℝ)| = 24 := by norm_num [Nat.factorial]
  have hp_b : |g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
        δ ^ 3 / 6 * iteratedDeriv 3 g s)| ≤ M * δ ^ 4 / 24 := by
    rw [hξp_eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξp hξp_icc) (pow_nonneg hδ.le 4)) (by norm_num)
  have hm_b : |g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
        δ ^ 3 / 6 * iteratedDeriv 3 g s)| ≤ M * δ ^ 4 / 24 := by
    rw [hξm_eq, sub_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_neg, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξm hξm_icc) (pow_nonneg hδ.le 4)) (by norm_num)
  have hdiv : (g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s =
      ((g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
          δ ^ 3 / 6 * iteratedDeriv 3 g s)) +
        (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
          δ ^ 3 / 6 * iteratedDeriv 3 g s))) / δ ^ 2 := by
    field_simp [pow_ne_zero 2 hδ.ne']
    ring
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
  have htri : |(g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
          δ ^ 3 / 6 * iteratedDeriv 3 g s)) +
        (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
          δ ^ 3 / 6 * iteratedDeriv 3 g s))| ≤ M * δ ^ 4 / 12 := by
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ M * δ ^ 4 / 24 + M * δ ^ 4 / 24 := add_le_add hp_b hm_b
      _ = M * δ ^ 4 / 12 := by ring
  calc |_ + _| / δ ^ 2 ≤ (M * δ ^ 4 / 12) / δ ^ 2 :=
        div_le_div_of_nonneg_right htri (sq_pos_of_pos hδ).le
    _ = M / 12 * δ ^ 2 := by field_simp [pow_ne_zero 2 hδ.ne']

private theorem deriv_ray_eq_partial {f : Space2D → ℝ} {p v : Space2D}
    (hf : DifferentiableAt ℝ f p) :
    deriv (fun ξ : ℝ ↦ f (p + ξ • v)) 0 = fderiv ℝ f p v := by
  have hline : HasDerivAt (fun ξ : ℝ ↦ p + ξ • v) v 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p using 1
    ext ξ; simp
  have hfp : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hfp.comp_hasDerivAt 0 hline).deriv

private theorem iteratedDeriv_two_ray {f : Space2D → ℝ} (hf : ContDiff ℝ 2 f) (p dir : Space2D) :
    iteratedDeriv 2 (fun r : ℝ ↦ f (p + r • dir)) 0 =
      fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p dir := by
  have hγ : ContDiffAt ℝ 2 (fun s : ℝ ↦ p + s • dir) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hf.contDiffAt hγ
  rw [zero_smul, add_zero, TauCeti.deriv_const_add_smul,
    TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply, map_zero, add_zero] at h
  have happ : fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p = (fderiv ℝ (fderiv ℝ f) p).flip dir :=
    (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl dir).fderiv
  rw [happ, ContinuousLinearMap.flip_apply]
  exact h

private theorem central_secondPartial_error {f : Space2D → ℝ} {p dir : Space2D} {h M : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 4 f)
    (hM : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ f (p + r • dir)) ξ| ≤ M) :
    |(f (p + h • dir) - 2 * f p + f (p + (-h) • dir)) / h ^ 2 -
      fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p dir| ≤ M / 12 * h ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ f (p + r • dir)
  have hg : ContDiff ℝ 4 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have herr := central_second_diff_error_1d (s := 0) (M := M) hh hg
    (by simpa only [zero_sub, zero_add] using hM)
  have h2 : iteratedDeriv 2 g 0 = fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p dir :=
    iteratedDeriv_two_ray (hf.of_le (by norm_num)) p dir
  simpa only [g, zero_add, zero_sub, zero_smul, add_zero, h2] using herr

private theorem central_partial_error {f : Space2D → ℝ} {p dir : Space2D} {h M : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 3 f)
    (hM : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 3 (fun r ↦ f (p + r • dir)) ξ| ≤ M) :
    |(f (p + h • dir) - f (p + (-h) • dir)) / (2 * h) - fderiv ℝ f p dir| ≤ M / 6 * h ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ f (p + r • dir)
  have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have herr := central_first_diff_error_1d (s := 0) (M := M) hh hg
    (by simpa only [zero_sub, zero_add] using hM)
  have h1 : deriv g 0 = fderiv ℝ f p dir :=
    deriv_ray_eq_partial (hf.differentiable (by norm_num) p)
  simpa only [g, zero_add, zero_sub, h1] using herr

private theorem central_secondPartialX_error {f : Space2D → ℝ} {p : Space2D} {h M : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 4 f)
    (hM : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ f (p + r • eX)) ξ| ≤ M) :
    |(f (p + h • eX) - 2 * f p + f (p + (-h) • eX)) / h ^ 2 -
      secondPartialX f p| ≤ M / 12 * h ^ 2 := by
  rw [secondPartialX_def]; exact central_secondPartial_error hh hf hM

private theorem central_secondPartialY_error {f : Space2D → ℝ} {p : Space2D} {h M : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 4 f)
    (hM : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ f (p + r • eY)) ξ| ≤ M) :
    |(f (p + h • eY) - 2 * f p + f (p + (-h) • eY)) / h ^ 2 -
      secondPartialY f p| ≤ M / 12 * h ^ 2 := by
  rw [secondPartialY_def]; exact central_secondPartial_error hh hf hM

private theorem central_damped_partialX_error {lamX : ℝ → ℝ} {g : Space2D → ℝ} {p : Space2D}
    {h M : ℝ} (hh : 0 < h) (hf : ContDiff ℝ 3 (fun q ↦ lamX (q 0) * g q))
    (hM : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lamX ((p + r • eX) 0) * g (p + r • eX)) ξ| ≤ M) :
    |(lamX (p 0 + h) * g (p + h • eX) - lamX (p 0 - h) * g (p + (-h) • eX)) / (2 * h) -
      partialX (fun q ↦ lamX (q 0) * g q) p| ≤ M / 6 * h ^ 2 := by
  have hp_xp0 : (p + h • eX) 0 = p 0 + h := by simp
  have hp_xm0 : (p + (-h) • eX) 0 = p 0 - h := by simp [sub_eq_add_neg]
  rw [partialX_def, ← hp_xp0, ← hp_xm0]; exact central_partial_error hh hf hM

private theorem central_damped_partialY_error {lamY : ℝ → ℝ} {g : Space2D → ℝ} {p : Space2D}
    {h M : ℝ} (hh : 0 < h) (hf : ContDiff ℝ 3 (fun q ↦ lamY (q 1) * g q))
    (hM : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lamY ((p + r • eY) 1) * g (p + r • eY)) ξ| ≤ M) :
    |(lamY (p 1 + h) * g (p + h • eY) - lamY (p 1 - h) * g (p + (-h) • eY)) / (2 * h) -
      partialY (fun q ↦ lamY (q 1) * g q) p| ≤ M / 6 * h ^ 2 := by
  have hp_yp1 : (p + h • eY) 1 = p 1 + h := by simp
  have hp_ym1 : (p + (-h) • eY) 1 = p 1 - h := by simp [sub_eq_add_neg]
  rw [partialY_def, ← hp_yp1, ← hp_ym1]; exact central_partial_error hh hf hM

private theorem lipschitz_step_bound {g : ℝ → ℝ} {t τ M : ℝ} (hτ : 0 < τ)
    (hg : ContDiff ℝ 1 g) (hM : ∀ s ∈ Icc t (t + τ), |deriv g s| ≤ M) :
    |g (t + τ) - g t| ≤ M * τ := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc t (t + τ))
    (fun s _ ↦ hg.differentiable one_ne_zero s)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hM s hs)
    (convex_Icc t (t + τ)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hτ] using hmv

/-- Truncation bound `O(τ + h²)` for `pml2PsiStep` (eqs. (364)–(367)) on smooth solutions of
`IsSecondOrderPML`. -/
theorem pml2PsiStep_truncation_bound {μ ρ h τ Mt Mux Muy Mlvx Mlvy Mlvxt Mlvyt t : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsSecondOrderPML μ ρ lam u ψ v)
    {xGrid yGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D}
    (hx_i : xGrid i = p 0) (hx_ip : xGrid (i + 1) = p 0 + h) (hx_im : xGrid (i - 1) = p 0 - h)
    (hy_j : yGrid j = p 1) (hy_jp : yGrid (j + 1) = p 1 + h) (hy_jm : yGrid (j - 1) = p 1 - h)
    {uGrid psiGrid vxNext vyNext : ℤ × ℤ → ℝ}
    (hu_c : uGrid (i, j) = u t p)
    (hu_xp : uGrid (i + 1, j) = u t (p + h • eX)) (hu_xm : uGrid (i - 1, j) = u t (p + (-h) • eX))
    (hu_yp : uGrid (i, j + 1) = u t (p + h • eY)) (hu_ym : uGrid (i, j - 1) = u t (p + (-h) • eY))
    (hpsi_c : psiGrid (i, j) = ψ t p)
    (hvx_p : vxNext (i + 1, j) = v (t + τ) (p + h • eX) 0)
    (hvx_m : vxNext (i - 1, j) = v (t + τ) (p + (-h) • eX) 0)
    (hvy_p : vyNext (i, j + 1) = v (t + τ) (p + h • eY) 1)
    (hvy_m : vyNext (i, j - 1) = v (t + τ) (p + (-h) • eY) 1)
    (hψt : ContDiff ℝ 2 (fun s ↦ ψ s p))
    (hu_sp : ContDiff ℝ 4 (u t))
    (hlvx_sp : ContDiff ℝ 3 (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0))
    (hlvy_sp : ContDiff ℝ 3 (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1))
    (hlvx_tm : ContDiff ℝ 1 (fun s ↦ partialX (fun q ↦ lam.dampX (q 0) * v s q 0) p))
    (hlvy_tm : ContDiff ℝ 1 (fun s ↦ partialY (fun q ↦ lam.dampY (q 1) * v s q 1) p))
    (hMt : ∀ s ∈ Icc t (t + τ), |iteratedDeriv 2 (fun r ↦ ψ r p) s| ≤ Mt)
    (hMux : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eX)) ξ| ≤ Mux)
    (hMuy : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eY)) ξ| ≤ Muy)
    (hMlvx : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampX ((p + r • eX) 0) * v (t + τ) (p + r • eX) 0) ξ| ≤ Mlvx)
    (hMlvy : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampY ((p + r • eY) 1) * v (t + τ) (p + r • eY) 1) ξ| ≤ Mlvy)
    (hMlvxt : ∀ s ∈ Icc t (t + τ),
      |deriv (fun r ↦ partialX (fun q ↦ lam.dampX (q 0) * v r q 0) p) s| ≤ Mlvxt)
    (hMlvyt : ∀ s ∈ Icc t (t + τ),
      |deriv (fun r ↦ partialY (fun q ↦ lam.dampY (q 1) * v r q 1) p) s| ≤ Mlvyt) :
    |(pml2PsiStep μ ρ h τ lam.dampX lam.dampY xGrid yGrid uGrid psiGrid vxNext vyNext i j -
        ψ (t + τ) p) / τ| ≤
      (Mt / 2 + |μ| * (|lam.dampY (p 1)| * Mlvxt + |lam.dampX (p 0)| * Mlvyt)) * τ +
        |μ| * (|lam.dampY (p 1)| / ρ * (Mux / 12) + |lam.dampX (p 0)| / ρ * (Muy / 12) +
          |lam.dampY (p 1)| * (Mlvx / 6) + |lam.dampX (p 0)| * (Mlvy / 6)) * h ^ 2 := by
  have hpde := (hpml t p).2.1
  have ht_err := forward_diff_error_1d hτ hψt hMt
  have hux_err := central_secondPartialX_error hh hu_sp hMux
  have huy_err := central_secondPartialY_error hh hu_sp hMuy
  have hlvx_err := central_damped_partialX_error hh hlvx_sp hMlvx
  have hlvy_err := central_damped_partialY_error hh hlvy_sp hMlvy
  have hlvxt_lip := lipschitz_step_bound hτ hlvx_tm hMlvxt
  have hlvyt_lip := lipschitz_step_bound hτ hlvy_tm hMlvyt
  let eux := (u t (p + h • eX) - 2 * u t p + u t (p + (-h) • eX)) / h ^ 2 - secondPartialX (u t) p
  let euy := (u t (p + h • eY) - 2 * u t p + u t (p + (-h) • eY)) / h ^ 2 - secondPartialY (u t) p
  let elvx := (lam.dampX (p 0 + h) * v (t + τ) (p + h • eX) 0 -
      lam.dampX (p 0 - h) * v (t + τ) (p + (-h) • eX) 0) / (2 * h) -
      partialX (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0) p
  let elvy := (lam.dampY (p 1 + h) * v (t + τ) (p + h • eY) 1 -
      lam.dampY (p 1 - h) * v (t + τ) (p + (-h) • eY) 1) / (2 * h) -
      partialY (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1) p
  let slvx := partialX (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0) p -
      partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p
  let slvy := partialY (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1) p -
      partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p
  let et := (ψ (t + τ) p - ψ t p) / τ - deriv (fun s ↦ ψ s p) t
  have hres : (pml2PsiStep μ ρ h τ lam.dampX lam.dampY xGrid yGrid uGrid psiGrid vxNext vyNext i j -
        ψ (t + τ) p) / τ =
      μ * ((lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
        lam.dampY (p 1) * (elvx + slvx) - lam.dampX (p 0) * (elvy + slvy)) - et := by
    rw [pml2PsiStep_def, gridEvenDiffX_one, gridEvenDiffY_one, hx_i, hx_ip, hx_im,
      hy_j, hy_jp, hy_jm, hu_c, hu_xp, hu_xm, hu_yp, hu_ym, hpsi_c, hvx_p, hvx_m, hvy_p, hvy_m]
    dsimp only [eux, euy, elvx, elvy, slvx, slvy, et]
    rw [hpde]
    field_simp [hτ.ne']
    ring
  rw [hres]
  have hinner : |(lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
        lam.dampY (p 1) * (elvx + slvx) - lam.dampX (p 0) * (elvy + slvy)| ≤
      (|lam.dampY (p 1)| / ρ) * (Mux / 12 * h ^ 2) +
        (|lam.dampX (p 0)| / ρ) * (Muy / 12 * h ^ 2) +
        |lam.dampY (p 1)| * (Mlvx / 6 * h ^ 2 + Mlvxt * τ) +
        |lam.dampX (p 0)| * (Mlvy / 6 * h ^ 2 + Mlvyt * τ) := by
    have t1 : |(lam.dampY (p 1) / ρ) * eux| ≤ (|lam.dampY (p 1)| / ρ) * (Mux / 12 * h ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left hux_err (div_nonneg (abs_nonneg _) hρ.le)
    have t2 : |(lam.dampX (p 0) / ρ) * euy| ≤ (|lam.dampX (p 0)| / ρ) * (Muy / 12 * h ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left huy_err (div_nonneg (abs_nonneg _) hρ.le)
    have t3 : |lam.dampY (p 1) * (elvx + slvx)| ≤
        |lam.dampY (p 1)| * (Mlvx / 6 * h ^ 2 + Mlvxt * τ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hlvx_err hlvxt_lip))
        (abs_nonneg _)
    have t4 : |lam.dampX (p 0) * (elvy + slvy)| ≤
        |lam.dampX (p 0)| * (Mlvy / 6 * h ^ 2 + Mlvyt * τ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hlvy_err hlvyt_lip))
        (abs_nonneg _)
    calc |(lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
          lam.dampY (p 1) * (elvx + slvx) - lam.dampX (p 0) * (elvy + slvy)|
        ≤ |(lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
            lam.dampY (p 1) * (elvx + slvx)| + |lam.dampX (p 0) * (elvy + slvy)| := abs_sub _ _
      _ ≤ |(lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy| +
            |lam.dampY (p 1) * (elvx + slvx)| + |lam.dampX (p 0) * (elvy + slvy)| := by
          gcongr; exact abs_sub _ _
      _ ≤ |(lam.dampY (p 1) / ρ) * eux| + |(lam.dampX (p 0) / ρ) * euy| +
            |lam.dampY (p 1) * (elvx + slvx)| + |lam.dampX (p 0) * (elvy + slvy)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|lam.dampY (p 1)| / ρ) * (Mux / 12 * h ^ 2) +
            (|lam.dampX (p 0)| / ρ) * (Muy / 12 * h ^ 2) +
            |lam.dampY (p 1)| * (Mlvx / 6 * h ^ 2 + Mlvxt * τ) +
            |lam.dampX (p 0)| * (Mlvy / 6 * h ^ 2 + Mlvyt * τ) :=
          add_le_add (add_le_add (add_le_add t1 t2) t3) t4
  calc |μ * ((lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
          lam.dampY (p 1) * (elvx + slvx) - lam.dampX (p 0) * (elvy + slvy)) - et|
      ≤ |μ * ((lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
          lam.dampY (p 1) * (elvx + slvx) - lam.dampX (p 0) * (elvy + slvy))| + |et| := abs_sub _ _
    _ = |μ| * |(lam.dampY (p 1) / ρ) * eux + (lam.dampX (p 0) / ρ) * euy -
          lam.dampY (p 1) * (elvx + slvx) - lam.dampX (p 0) * (elvy + slvy)| + |et| := by
        rw [abs_mul]
    _ ≤ |μ| * ((|lam.dampY (p 1)| / ρ) * (Mux / 12 * h ^ 2) +
          (|lam.dampX (p 0)| / ρ) * (Muy / 12 * h ^ 2) +
          |lam.dampY (p 1)| * (Mlvx / 6 * h ^ 2 + Mlvxt * τ) +
          |lam.dampX (p 0)| * (Mlvy / 6 * h ^ 2 + Mlvyt * τ)) + Mt / 2 * τ :=
        add_le_add (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)) ht_err
    _ = (Mt / 2 + |μ| * (|lam.dampY (p 1)| * Mlvxt + |lam.dampX (p 0)| * Mlvyt)) * τ +
        |μ| * (|lam.dampY (p 1)| / ρ * (Mux / 12) + |lam.dampX (p 0)| / ρ * (Muy / 12) +
          |lam.dampY (p 1)| * (Mlvx / 6) + |lam.dampX (p 0)| * (Mlvy / 6)) * h ^ 2 := by ring

/-- Second-order `O(τ² + h²)` central-difference consistency of eqs. (371)–(374) when all spatial
fluxes and `ψ` are evaluated synchronously at time `t` (and `O(τ + h²)` when `vx^{t+1}, vy^{t+1},
ψ^{t+1}` are evaluated at `t + τ`). Here we state the synchronous second-order truncation error
directly on smooth solutions of `IsSecondOrderPML`. -/
theorem pml2CentralTime_truncation_bound {μ ρ h τ Mut4 Mut3 Mux Muy Mlvx Mlvy t : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsSecondOrderPML μ ρ lam u ψ v)
    {p : Space2D}
    (hut : ContDiff ℝ 4 (fun s ↦ u s p))
    (hu_sp : ContDiff ℝ 4 (u t))
    (hhad_diff : DifferentiableAt ℝ (hadamardPML lam (v t)) p)
    (hlvx_sp : ContDiff ℝ 3 (fun q ↦ lam.dampX (q 0) * v t q 0))
    (hlvy_sp : ContDiff ℝ 3 (fun q ↦ lam.dampY (q 1) * v t q 1))
    (hMut4 : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 4 (fun r ↦ u r p) s| ≤ Mut4)
    (hMut3 : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 3 (fun r ↦ u r p) s| ≤ Mut3)
    (hMux : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eX)) ξ| ≤ Mux)
    (hMuy : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eY)) ξ| ≤ Muy)
    (hMlvx : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampX ((p + r • eX) 0) * v t (p + r • eX) 0) ξ| ≤ Mlvx)
    (hMlvy : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampY ((p + r • eY) 1) * v t (p + r • eY) 1) ξ| ≤ Mlvy) :
    |((u (t + τ) p - 2 * u t p + u (t - τ) p) / τ ^ 2 +
        (lam.dampX (p 0) + lam.dampY (p 1)) * ((u (t + τ) p - u (t - τ) p) / (2 * τ)) +
        lam.dampX (p 0) * lam.dampY (p 1) * u t p) -
      (-μ * ((lam.dampX ((p + h • eX) 0) * v t (p + h • eX) 0 -
              lam.dampX ((p + (-h) • eX) 0) * v t (p + (-h) • eX) 0) / (2 * h) +
            (lam.dampY ((p + h • eY) 1) * v t (p + h • eY) 1 -
              lam.dampY ((p + (-h) • eY) 1) * v t (p + (-h) • eY) 1) / (2 * h)) +
        (μ / ρ) * ((u t (p + h • eX) - 2 * u t p + u t (p + (-h) • eX)) / h ^ 2 +
          (u t (p + h • eY) - 2 * u t p + u t (p + (-h) • eY)) / h ^ 2) + ψ t p)| ≤
      (Mut4 / 12 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6)) * τ ^ 2 +
        (|μ| / ρ * ((Mux + Muy) / 12) + |μ| * ((Mlvx + Mlvy) / 6)) * h ^ 2 := by
  have hpde := (hpml t p).2.2
  have ht2_err := central_second_diff_error_1d hτ hut hMut4
  have ht1_err := central_first_diff_error_1d hτ (hut.of_le (by norm_num)) hMut3
  have hux_err := central_secondPartialX_error hh hu_sp hMux
  have huy_err := central_secondPartialY_error hh hu_sp hMuy
  have hlvx_err : |(lam.dampX ((p + h • eX) 0) * v t (p + h • eX) 0 -
        lam.dampX ((p + (-h) • eX) 0) * v t (p + (-h) • eX) 0) / (2 * h) -
      partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p| ≤ Mlvx / 6 * h ^ 2 := by
    rw [partialX_def]; exact central_partial_error hh hlvx_sp hMlvx
  have hlvy_err : |(lam.dampY ((p + h • eY) 1) * v t (p + h • eY) 1 -
        lam.dampY ((p + (-h) • eY) 1) * v t (p + (-h) • eY) 1) / (2 * h) -
      partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p| ≤ Mlvy / 6 * h ^ 2 := by
    rw [partialY_def]; exact central_partial_error hh hlvy_sp hMlvy
  have hlap_eq : Δ (u t) p = secondPartialX (u t) p + secondPartialY (u t) p :=
    laplacian_eq_secondPartialX_add_secondPartialY (hu_sp.of_le (by norm_num)).contDiffAt
  have hdiv_had : divergence2D (hadamardPML lam (v t)) p =
      partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p +
        partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p := by
    rw [divergence2D_eq_add_partial hhad_diff]
    simp only [hadamardPML_def, pt2D_zero, pt2D_one]
  let et2 := (u (t + τ) p - 2 * u t p + u (t - τ) p) / τ ^ 2 - iteratedDeriv 2 (fun s ↦ u s p) t
  let et1 := (u (t + τ) p - u (t - τ) p) / (2 * τ) - deriv (fun s ↦ u s p) t
  let eux := (u t (p + h • eX) - 2 * u t p + u t (p + (-h) • eX)) / h ^ 2 - secondPartialX (u t) p
  let euy := (u t (p + h • eY) - 2 * u t p + u t (p + (-h) • eY)) / h ^ 2 - secondPartialY (u t) p
  let elvx := (lam.dampX ((p + h • eX) 0) * v t (p + h • eX) 0 -
      lam.dampX ((p + (-h) • eX) 0) * v t (p + (-h) • eX) 0) / (2 * h) -
      partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p
  let elvy := (lam.dampY ((p + h • eY) 1) * v t (p + h • eY) 1 -
      lam.dampY ((p + (-h) • eY) 1) * v t (p + (-h) • eY) 1) / (2 * h) -
      partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p
  have hres : ((u (t + τ) p - 2 * u t p + u (t - τ) p) / τ ^ 2 +
        (lam.dampX (p 0) + lam.dampY (p 1)) * ((u (t + τ) p - u (t - τ) p) / (2 * τ)) +
        lam.dampX (p 0) * lam.dampY (p 1) * u t p) -
      (-μ * ((lam.dampX ((p + h • eX) 0) * v t (p + h • eX) 0 -
              lam.dampX ((p + (-h) • eX) 0) * v t (p + (-h) • eX) 0) / (2 * h) +
            (lam.dampY ((p + h • eY) 1) * v t (p + h • eY) 1 -
              lam.dampY ((p + (-h) • eY) 1) * v t (p + (-h) • eY) 1) / (2 * h)) +
        (μ / ρ) * ((u t (p + h • eX) - 2 * u t p + u t (p + (-h) • eX)) / h ^ 2 +
          (u t (p + h • eY) - 2 * u t p + u t (p + (-h) • eY)) / h ^ 2) + ψ t p) =
      et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 + μ * (elvx + elvy) -
        (μ / ρ) * (eux + euy) := by
    dsimp only [et2, et1, eux, euy, elvx, elvy]
    have hpde' := hpde
    rw [hlap_eq, hdiv_had] at hpde'
    linarith
  rw [hres]
  have b1 : |(lam.dampX (p 0) + lam.dampY (p 1)) * et1| ≤
      |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6 * τ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1_err (abs_nonneg _)
  have b2 : |μ * (elvx + elvy)| ≤ |μ| * (Mlvx / 6 * h ^ 2 + Mlvy / 6 * h ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hlvx_err hlvy_err))
      (abs_nonneg _)
  have b3 : |(μ / ρ) * (eux + euy)| ≤ (|μ| / ρ) * (Mux / 12 * h ^ 2 + Muy / 12 * h ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hux_err huy_err))
      (div_nonneg (abs_nonneg _) hρ.le)
  calc |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 + μ * (elvx + elvy) -
          (μ / ρ) * (eux + euy)|
      ≤ |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 + μ * (elvx + elvy)| +
          |(μ / ρ) * (eux + euy)| := abs_sub _ _
    _ ≤ |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1| + |μ * (elvx + elvy)| +
          |(μ / ρ) * (eux + euy)| := by gcongr; exact abs_add_le _ _
    _ ≤ |et2| + |(lam.dampX (p 0) + lam.dampY (p 1)) * et1| + |μ * (elvx + elvy)| +
          |(μ / ρ) * (eux + euy)| := by gcongr; exact abs_add_le _ _
    _ ≤ Mut4 / 12 * τ ^ 2 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6 * τ ^ 2) +
          |μ| * (Mlvx / 6 * h ^ 2 + Mlvy / 6 * h ^ 2) +
          (|μ| / ρ) * (Mux / 12 * h ^ 2 + Muy / 12 * h ^ 2) :=
        add_le_add (add_le_add (add_le_add ht2_err b1) b2) b3
    _ = (Mut4 / 12 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6)) * τ ^ 2 +
          (|μ| / ρ * ((Mux + Muy) / 12) + |μ| * ((Mlvx + Mlvy) / 6)) * h ^ 2 := by ring

/-- Staggered `O(τ + h²)` truncation bound directly on the central-difference equation
`IsPml2CentralTimeEq` (eqs. (371)–(374)) when `vx^{t+1}, vy^{t+1}, ψ^{t+1}` are evaluated at
`t + τ` on smooth solutions of `IsSecondOrderPML`. -/
theorem pml2StaggeredCentralTime_truncation_bound
    {μ ρ h τ Mut4 Mut3 Mux Muy Mlvx Mlvy Mlvxt Mlvyt Mpsit t : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsSecondOrderPML μ ρ lam u ψ v)
    {xGrid yGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D}
    (hx_i : xGrid i = p 0) (hx_ip : xGrid (i + 1) = p 0 + h) (hx_im : xGrid (i - 1) = p 0 - h)
    (hy_j : yGrid j = p 1) (hy_jp : yGrid (j + 1) = p 1 + h) (hy_jm : yGrid (j - 1) = p 1 - h)
    {uPrev uCurr uNext vxNext vyNext psiNext : ℤ × ℤ → ℝ}
    (hu_prev : uPrev (i, j) = u (t - τ) p)
    (hu_c : uCurr (i, j) = u t p)
    (hu_xp : uCurr (i + 1, j) = u t (p + h • eX)) (hu_xm : uCurr (i - 1, j) = u t (p + (-h) • eX))
    (hu_yp : uCurr (i, j + 1) = u t (p + h • eY)) (hu_ym : uCurr (i, j - 1) = u t (p + (-h) • eY))
    (hu_next : uNext (i, j) = u (t + τ) p)
    (hvx_p : vxNext (i + 1, j) = v (t + τ) (p + h • eX) 0)
    (hvx_m : vxNext (i - 1, j) = v (t + τ) (p + (-h) • eX) 0)
    (hvy_p : vyNext (i, j + 1) = v (t + τ) (p + h • eY) 1)
    (hvy_m : vyNext (i, j - 1) = v (t + τ) (p + (-h) • eY) 1)
    (hpsi_next : psiNext (i, j) = ψ (t + τ) p)
    (hut : ContDiff ℝ 4 (fun s ↦ u s p))
    (hu_sp : ContDiff ℝ 4 (u t))
    (hhad_diff : DifferentiableAt ℝ (hadamardPML lam (v t)) p)
    (hlvx_sp : ContDiff ℝ 3 (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0))
    (hlvy_sp : ContDiff ℝ 3 (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1))
    (hlvx_tm : ContDiff ℝ 1 (fun s ↦ partialX (fun q ↦ lam.dampX (q 0) * v s q 0) p))
    (hlvy_tm : ContDiff ℝ 1 (fun s ↦ partialY (fun q ↦ lam.dampY (q 1) * v s q 1) p))
    (hpsi_tm : ContDiff ℝ 1 (fun s ↦ ψ s p))
    (hMut4 : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 4 (fun r ↦ u r p) s| ≤ Mut4)
    (hMut3 : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 3 (fun r ↦ u r p) s| ≤ Mut3)
    (hMux : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eX)) ξ| ≤ Mux)
    (hMuy : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eY)) ξ| ≤ Muy)
    (hMlvx : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampX ((p + r • eX) 0) * v (t + τ) (p + r • eX) 0) ξ| ≤ Mlvx)
    (hMlvy : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampY ((p + r • eY) 1) * v (t + τ) (p + r • eY) 1) ξ| ≤ Mlvy)
    (hMlvxt : ∀ s ∈ Icc t (t + τ),
      |deriv (fun r ↦ partialX (fun q ↦ lam.dampX (q 0) * v r q 0) p) s| ≤ Mlvxt)
    (hMlvyt : ∀ s ∈ Icc t (t + τ),
      |deriv (fun r ↦ partialY (fun q ↦ lam.dampY (q 1) * v r q 1) p) s| ≤ Mlvyt)
    (hMpsit : ∀ s ∈ Icc t (t + τ), |deriv (fun r ↦ ψ r p) s| ≤ Mpsit) :
    |((uNext (i, j) - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
        (lam.dampX (xGrid i) + lam.dampY (yGrid j)) * ((uNext (i, j) - uPrev (i, j)) / (2 * τ)) +
        lam.dampX (xGrid i) * lam.dampY (yGrid j) * uCurr (i, j)) -
      (-μ * ((lam.dampX (xGrid (i + 1)) * vxNext (i + 1, j) -
              lam.dampX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
            (lam.dampY (yGrid (j + 1)) * vyNext (i, j + 1) -
              lam.dampY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
        (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
        psiNext (i, j))| ≤
      (Mpsit + |μ| * (Mlvxt + Mlvyt)) * τ +
        (Mut4 / 12 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6)) * τ ^ 2 +
        (|μ| / ρ * ((Mux + Muy) / 12) + |μ| * ((Mlvx + Mlvy) / 6)) * h ^ 2 := by
  have hpde := (hpml t p).2.2
  have ht2_err := central_second_diff_error_1d hτ hut hMut4
  have ht1_err := central_first_diff_error_1d hτ (hut.of_le (by norm_num)) hMut3
  have hux_err := central_secondPartialX_error hh hu_sp hMux
  have huy_err := central_secondPartialY_error hh hu_sp hMuy
  have hlvx_err := central_damped_partialX_error hh hlvx_sp hMlvx
  have hlvy_err := central_damped_partialY_error hh hlvy_sp hMlvy
  have hlvxt_lip := lipschitz_step_bound hτ hlvx_tm hMlvxt
  have hlvyt_lip := lipschitz_step_bound hτ hlvy_tm hMlvyt
  have hpsit_lip := lipschitz_step_bound hτ hpsi_tm hMpsit
  have hlap_eq : Δ (u t) p = secondPartialX (u t) p + secondPartialY (u t) p :=
    laplacian_eq_secondPartialX_add_secondPartialY (hu_sp.of_le (by norm_num)).contDiffAt
  have hdiv_had : divergence2D (hadamardPML lam (v t)) p =
      partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p +
        partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p := by
    rw [divergence2D_eq_add_partial hhad_diff]
    simp only [hadamardPML_def, pt2D_zero, pt2D_one]
  let et2 := (u (t + τ) p - 2 * u t p + u (t - τ) p) / τ ^ 2 -
    iteratedDeriv 2 (fun s ↦ u s p) t
  let et1 := (u (t + τ) p - u (t - τ) p) / (2 * τ) - deriv (fun s ↦ u s p) t
  let eux := (u t (p + h • eX) - 2 * u t p + u t (p + (-h) • eX)) / h ^ 2 -
    secondPartialX (u t) p
  let euy := (u t (p + h • eY) - 2 * u t p + u t (p + (-h) • eY)) / h ^ 2 -
    secondPartialY (u t) p
  let elvx := (lam.dampX (p 0 + h) * v (t + τ) (p + h • eX) 0 -
      lam.dampX (p 0 - h) * v (t + τ) (p + (-h) • eX) 0) / (2 * h) -
      partialX (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0) p
  let elvy := (lam.dampY (p 1 + h) * v (t + τ) (p + h • eY) 1 -
      lam.dampY (p 1 - h) * v (t + τ) (p + (-h) • eY) 1) / (2 * h) -
      partialY (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1) p
  let slvx := partialX (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0) p -
      partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p
  let slvy := partialY (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1) p -
      partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p
  let spsi := ψ (t + τ) p - ψ t p
  have hres : ((uNext (i, j) - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
        (lam.dampX (xGrid i) + lam.dampY (yGrid j)) * ((uNext (i, j) - uPrev (i, j)) / (2 * τ)) +
        lam.dampX (xGrid i) * lam.dampY (yGrid j) * uCurr (i, j)) -
      (-μ * ((lam.dampX (xGrid (i + 1)) * vxNext (i + 1, j) -
              lam.dampX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
            (lam.dampY (yGrid (j + 1)) * vyNext (i, j + 1) -
              lam.dampY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
        (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
        psiNext (i, j)) =
      et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 +
        μ * ((elvx + slvx) + (elvy + slvy)) - (μ / ρ) * (eux + euy) - spsi := by
    rw [gridEvenDiffX_one, gridEvenDiffY_one, hx_i, hx_ip, hx_im, hy_j, hy_jp, hy_jm,
      hu_prev, hu_c, hu_xp, hu_xm, hu_yp, hu_ym, hu_next, hvx_p, hvx_m, hvy_p, hvy_m, hpsi_next]
    dsimp only [et2, et1, eux, euy, elvx, elvy, slvx, slvy, spsi]
    have hpde' := hpde
    rw [hlap_eq, hdiv_had] at hpde'
    linarith
  rw [hres]
  have b1 : |(lam.dampX (p 0) + lam.dampY (p 1)) * et1| ≤
      |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6 * τ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1_err (abs_nonneg _)
  have b2 : |μ * ((elvx + slvx) + (elvy + slvy))| ≤
      |μ| * (Mlvx / 6 * h ^ 2 + Mlvxt * τ + (Mlvy / 6 * h ^ 2 + Mlvyt * τ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hlvx_err hlvxt_lip))
        ((abs_add_le _ _).trans (add_le_add hlvy_err hlvyt_lip)))) (abs_nonneg _)
  have b3 : |(μ / ρ) * (eux + euy)| ≤ (|μ| / ρ) * (Mux / 12 * h ^ 2 + Muy / 12 * h ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hux_err huy_err))
      (div_nonneg (abs_nonneg _) hρ.le)
  calc |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 +
          μ * ((elvx + slvx) + (elvy + slvy)) - (μ / ρ) * (eux + euy) - spsi|
      ≤ |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 +
          μ * ((elvx + slvx) + (elvy + slvy)) - (μ / ρ) * (eux + euy)| + |spsi| := abs_sub _ _
    _ ≤ |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1 +
          μ * ((elvx + slvx) + (elvy + slvy))| + |(μ / ρ) * (eux + euy)| + |spsi| := by
        gcongr; exact abs_sub _ _
    _ ≤ |et2 + (lam.dampX (p 0) + lam.dampY (p 1)) * et1| +
          |μ * ((elvx + slvx) + (elvy + slvy))| + |(μ / ρ) * (eux + euy)| + |spsi| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |et2| + |(lam.dampX (p 0) + lam.dampY (p 1)) * et1| +
          |μ * ((elvx + slvx) + (elvy + slvy))| + |(μ / ρ) * (eux + euy)| + |spsi| := by
        gcongr; exact abs_add_le _ _
    _ ≤ Mut4 / 12 * τ ^ 2 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6 * τ ^ 2) +
          |μ| * (Mlvx / 6 * h ^ 2 + Mlvxt * τ + (Mlvy / 6 * h ^ 2 + Mlvyt * τ)) +
          (|μ| / ρ) * (Mux / 12 * h ^ 2 + Muy / 12 * h ^ 2) + Mpsit * τ :=
        add_le_add (add_le_add (add_le_add (add_le_add ht2_err b1) b2) b3) hpsit_lip
    _ = (Mpsit + |μ| * (Mlvxt + Mlvyt)) * τ +
          (Mut4 / 12 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6)) * τ ^ 2 +
          (|μ| / ρ * ((Mux + Muy) / 12) + |μ| * ((Mlvx + Mlvy) / 6)) * h ^ 2 := by ring

/-- Direct `O(τ + h²)` local truncation error bound on the explicit displacement update
`pml2UStep` (repaired eqs. (377)–(380)) when `vx^{t+1}, vy^{t+1}, ψ^{t+1}` are evaluated at
`t + τ` under nonnegative PML damping `0 ≤ λ_x, λ_y`. -/
theorem pml2UStep_truncation_bound
    {μ ρ h τ Mut4 Mut3 Mux Muy Mlvx Mlvy Mlvxt Mlvyt Mpsit t : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsSecondOrderPML μ ρ lam u ψ v)
    {xGrid yGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D}
    (hx_i : xGrid i = p 0) (hx_ip : xGrid (i + 1) = p 0 + h) (hx_im : xGrid (i - 1) = p 0 - h)
    (hy_j : yGrid j = p 1) (hy_jp : yGrid (j + 1) = p 1 + h) (hy_jm : yGrid (j - 1) = p 1 - h)
    (hlamx : 0 ≤ lam.dampX (p 0)) (hlamy : 0 ≤ lam.dampY (p 1))
    {uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ}
    (hu_prev : uPrev (i, j) = u (t - τ) p)
    (hu_c : uCurr (i, j) = u t p)
    (hu_xp : uCurr (i + 1, j) = u t (p + h • eX)) (hu_xm : uCurr (i - 1, j) = u t (p + (-h) • eX))
    (hu_yp : uCurr (i, j + 1) = u t (p + h • eY)) (hu_ym : uCurr (i, j - 1) = u t (p + (-h) • eY))
    (hvx_p : vxNext (i + 1, j) = v (t + τ) (p + h • eX) 0)
    (hvx_m : vxNext (i - 1, j) = v (t + τ) (p + (-h) • eX) 0)
    (hvy_p : vyNext (i, j + 1) = v (t + τ) (p + h • eY) 1)
    (hvy_m : vyNext (i, j - 1) = v (t + τ) (p + (-h) • eY) 1)
    (hpsi_next : psiNext (i, j) = ψ (t + τ) p)
    (hut : ContDiff ℝ 4 (fun s ↦ u s p))
    (hu_sp : ContDiff ℝ 4 (u t))
    (hhad_diff : DifferentiableAt ℝ (hadamardPML lam (v t)) p)
    (hlvx_sp : ContDiff ℝ 3 (fun q ↦ lam.dampX (q 0) * v (t + τ) q 0))
    (hlvy_sp : ContDiff ℝ 3 (fun q ↦ lam.dampY (q 1) * v (t + τ) q 1))
    (hlvx_tm : ContDiff ℝ 1 (fun s ↦ partialX (fun q ↦ lam.dampX (q 0) * v s q 0) p))
    (hlvy_tm : ContDiff ℝ 1 (fun s ↦ partialY (fun q ↦ lam.dampY (q 1) * v s q 1) p))
    (hpsi_tm : ContDiff ℝ 1 (fun s ↦ ψ s p))
    (hMut4 : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 4 (fun r ↦ u r p) s| ≤ Mut4)
    (hMut3 : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 3 (fun r ↦ u r p) s| ≤ Mut3)
    (hMux : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eX)) ξ| ≤ Mux)
    (hMuy : ∀ ξ ∈ Icc (-h) h, |iteratedDeriv 4 (fun r ↦ u t (p + r • eY)) ξ| ≤ Muy)
    (hMlvx : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampX ((p + r • eX) 0) * v (t + τ) (p + r • eX) 0) ξ| ≤ Mlvx)
    (hMlvy : ∀ ξ ∈ Icc (-h) h,
      |iteratedDeriv 3 (fun r ↦ lam.dampY ((p + r • eY) 1) * v (t + τ) (p + r • eY) 1) ξ| ≤ Mlvy)
    (hMlvxt : ∀ s ∈ Icc t (t + τ),
      |deriv (fun r ↦ partialX (fun q ↦ lam.dampX (q 0) * v r q 0) p) s| ≤ Mlvxt)
    (hMlvyt : ∀ s ∈ Icc t (t + τ),
      |deriv (fun r ↦ partialY (fun q ↦ lam.dampY (q 1) * v r q 1) p) s| ≤ Mlvyt)
    (hMpsit : ∀ s ∈ Icc t (t + τ), |deriv (fun r ↦ ψ r p) s| ≤ Mpsit) :
    |(pml2UStep μ ρ h τ lam.dampX lam.dampY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j -
        u (t + τ) p) / τ ^ 2| ≤
      (Mpsit + |μ| * (Mlvxt + Mlvyt)) * τ +
        (Mut4 / 12 + |lam.dampX (p 0) + lam.dampY (p 1)| * (Mut3 / 6)) * τ ^ 2 +
        (|μ| / ρ * ((Mux + Muy) / 12) + |μ| * ((Mlvx + Mlvy) / 6)) * h ^ 2 := by
  have hst := pml2StaggeredCentralTime_truncation_bound hρ hh hτ hpml
    hx_i hx_ip hx_im hy_j hy_jp hy_jm hu_prev hu_c hu_xp hu_xm hu_yp hu_ym
    (uNext := fun _ ↦ u (t + τ) p) rfl hvx_p hvx_m hvy_p hvy_m hpsi_next
    hut hu_sp hhad_diff hlvx_sp hlvy_sp hlvx_tm hlvy_tm hpsi_tm
    hMut4 hMut3 hMux hMuy hMlvx hMlvy hMlvxt hMlvyt hMpsit
  have hc_ge : 1 ≤ pml2UStepCoeff τ lam.dampX lam.dampY xGrid yGrid i j := by
    rw [pml2UStepCoeff_def, hx_i, hy_j]
    have hnn : 0 ≤ (τ / 2) * (lam.dampX (p 0) + lam.dampY (p 1)) :=
      mul_nonneg (div_nonneg hτ.le zero_le_two) (add_nonneg hlamx hlamy)
    linarith
  have hc_pos : 0 < pml2UStepCoeff τ lam.dampX lam.dampY xGrid yGrid i j := by linarith
  set res := ((u (t + τ) p - 2 * uCurr (i, j) + uPrev (i, j)) / τ ^ 2 +
      (lam.dampX (xGrid i) + lam.dampY (yGrid j)) * ((u (t + τ) p - uPrev (i, j)) / (2 * τ)) +
      lam.dampX (xGrid i) * lam.dampY (yGrid j) * uCurr (i, j)) -
    (-μ * ((lam.dampX (xGrid (i + 1)) * vxNext (i + 1, j) -
            lam.dampX (xGrid (i - 1)) * vxNext (i - 1, j)) / (2 * h) +
          (lam.dampY (yGrid (j + 1)) * vyNext (i, j + 1) -
            lam.dampY (yGrid (j - 1)) * vyNext (i, j - 1)) / (2 * h)) +
      (μ / ρ) * (gridEvenDiffX 1 uCurr (i, j) / h ^ 2 + gridEvenDiffY 1 uCurr (i, j) / h ^ 2) +
      psiNext (i, j))
  have hmul : pml2UStepCoeff τ lam.dampX lam.dampY xGrid yGrid i j * u (t + τ) p -
      pml2UStepRHS μ ρ h τ lam.dampX lam.dampY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      τ ^ 2 * res := by
    rw [pml2UStepCoeff_def, pml2UStepRHS_def]
    dsimp only [res]
    field_simp [hτ.ne', hh.ne', hρ.ne']
    ring
  have hid : (pml2UStep μ ρ h τ lam.dampX lam.dampY xGrid yGrid
        uPrev uCurr vxNext vyNext psiNext i j - u (t + τ) p) / τ ^ 2 =
      -res / pml2UStepCoeff τ lam.dampX lam.dampY xGrid yGrid i j := by
    rw [pml2UStep_def]
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
    field_simp [hτ2, hc_pos.ne']
    linarith [hmul]
  rw [hid, abs_div, abs_neg, abs_of_pos hc_pos]
  exact (div_le_self (abs_nonneg res) hc_ge).trans hst

end SecondOrderFDM

end

end Papers.arxiv_2411_12443
