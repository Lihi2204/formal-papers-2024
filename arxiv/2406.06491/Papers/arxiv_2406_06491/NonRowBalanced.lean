module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Culp, Wilten Nicola, "Input Driven
   Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov
   Exponents", arXiv:2406.06491 (v1), https://arxiv.org/abs/2406.06491v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2406_06491.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Non-Row-Balanced Synchronization, Spectral Thresholds, and Nonlinear Stability

This module formalizes Subsections 2.2 and 2.3 of `arXiv:2406.06491v1` (Jordan Culp and Wilten
Nicola, *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined
Conditional Lyapunov Exponents*), together with the nonlinear Floquet–Lyapunov local exponential
stability theorem connecting negative conditional Lyapunov exponents to true nonlinear trajectories
around periodic synchronous solutions:

- **Neuron-specific input synchronization**: For an arbitrary weight matrix $\omega$ with row sums
  $\Omega_i = \sum_{j=1}^N \omega_{ij}$, the spatially homogeneous state $x_i(t) = x_s(t)$ solves
  $\dot{x}_i = -x_i + \sum_{j=1}^N \omega_{ij}\phi(x_j) + c_i(t)$ if and only if
  $c_i(t) = \dot{x}_s(t) + x_s(t) - \Omega_i \phi(x_s(t))$. When $\phi(x_s(t)) \neq 0$, this
  forcing is neuron-independent if and only if all row sums $\Omega_i$ coincide; under
  `IsRowBalanced ω`, it reduces to the common input $\dot{x}_s(t) + x_s(t)$.
- **Exact nonlinear perturbation equation and Fréchet linearization**: Under
  $c_i(t) = \mathrm{syncForcingInput}\,\omega\,\phi\,x_s\,t\,i$, perturbations
  $\epsilon(t) = x(t) - \mathrm{syncVec}\,N\,(x_s(t))$ satisfy the exact nonlinear system
  $\dot{\epsilon}_i = -\epsilon_i + \sum_{j=1}^N \omega_{ij}(\phi(x_s(t) + \epsilon_j) -
  \phi(x_s(t)))$, and the Fréchet derivative of `rnnGeneralField ω φ c t` at
  `syncVec N (x_s t)` is `-I_N + φ'(x_s(t))ω` (`variationalMatrix ω φ x_s t`), matching the
  row-balanced variational operator. We also provide a concrete $N = 2$ non-row-balanced witness
  distinguishing this operator from the diagonal row-sum expression written with $\epsilon_i$.
- **Spectral stability threshold equivalences and divergence above threshold**: When $q > 0$,
  $l_i = -1 + \mu_i q \le 0 \iff \mu_i \le q^{-1}$ and $l_i < 0 \iff \mu_i < q^{-1}$, whereas
  $q^{-1} < \mu_i$ implies exponential divergence of `msfAmplitude μ φ x_s`.
- **Nonlinear Floquet–Lyapunov local exponential stability**: For complex-diagonalizable $\omega$,
  $C^2$ transfer function $\phi$, and continuous $T$-periodic $x_s$ ($T > 0$) whose conditional
  Lyapunov exponents are strictly negative, small initial perturbations decay exponentially on
  $[0, \infty)$, yielding immediate corollaries for both `rnnCommonField` and `rnnGeneralField`.

## Main declarations

* `Papers.arxiv_2406_06491.hasDerivAt_rnnGeneralField_syncVec_iff`,
  `Papers.arxiv_2406_06491.syncForcingInput_const_iff_rowSum_const`: characterization of
  synchronizing neuron-specific inputs and neuron-independence.
* `Papers.arxiv_2406_06491.hasDerivAt_perturbation_rnnGeneralField_iff`,
  `Papers.arxiv_2406_06491.hasFDerivAt_rnnGeneralField_syncVec`,
  `Papers.arxiv_2406_06491.exists_nonRowBalanced_fderiv_ne_rowSumDiag`: exact perturbation ODE,
  Fréchet linearization, and $N = 2$ variational witness.
* `Papers.arxiv_2406_06491.condLyapunovExp_nonpos_iff_le_inv`,
  `Papers.arxiv_2406_06491.condLyapunovExp_neg_iff_lt_inv`,
  `Papers.arxiv_2406_06491.forall_hasEigenvalue_condLyapunovExp_neg_iff`,
  `Papers.arxiv_2406_06491.condLyapunovExp_threshold_discrepancy`,
  `Papers.arxiv_2406_06491.tendsto_msfAmplitude_atTop_of_inv_lt`: spectral threshold equivalences,
  reciprocal-vs-$q$ witness, and supercritical amplitude divergence.
* `Papers.arxiv_2406_06491.exists_localExpStability_nonlinearPerturbation_of_periodic`,
  `Papers.arxiv_2406_06491.exists_localExpStability_rnnCommonField_of_periodic`,
  `Papers.arxiv_2406_06491.exists_localExpStability_rnnGeneralField_of_periodic`: nonlinear
  Floquet–Lyapunov local exponential stability theorems.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06491v1`):
  - Subsection 2.2, synchronizing input formula (lines 190–197):
    `rnnGeneralField_syncVec_apply`, `hasDerivAt_rnnGeneralField_syncVec_iff`,
    `syncForcingInput_const_iff_rowSum_const`.
  - Subsection 2.2, perturbation linearization and identical conditional Lyapunov spectrum
    (lines 198–203): `hasDerivAt_perturbation_rnnGeneralField_iff`,
    `hasFDerivAt_rnnGeneralField_syncVec`, `exists_nonRowBalanced_fderiv_ne_rowSumDiag`.
  - Subsections 2.3 and 2.4, eigenvalue threshold in terms of $q^{-1}$ (lines 208–212, 253–259):
    `condLyapunovExp_nonpos_iff_le_inv`, `condLyapunovExp_neg_iff_lt_inv`,
    `forall_hasEigenvalue_condLyapunovExp_neg_iff`, `condLyapunovExp_threshold_discrepancy`,
    `tendsto_msfAmplitude_atTop_of_inv_lt`.
  - Subsections 2.2–2.4, local asymptotic stability of periodic synchronous trajectories:
    `exists_localExpStability_nonlinearPerturbation_of_periodic`,
    `exists_localExpStability_rnnCommonField_of_periodic`,
    `exists_localExpStability_rnnGeneralField_of_periodic`.

## Formalization Notes

* `manuscript.tex`, line 200 (`arXiv:2406.06491v1`): the displayed
  variational equation writes $\sum_{j=1}^N \omega_{ij}\phi'(x_s)\epsilon_i$ with summand index
  $\epsilon_i$ instead of $\epsilon_j$; `hasFDerivAt_rnnGeneralField_syncVec` proves the exact
  Fréchet derivative has $\epsilon_j$, and `exists_nonRowBalanced_fderiv_ne_rowSumDiag` exhibits an
  explicit $N = 2$ non-row-balanced diagonalizable witness where the two expressions differ.
* `manuscript.tex`, lines 210–212 (`arXiv:2406.06491v1`): line 210
  writes $q^{-1} = \lim_{T \to \infty} \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds'$ (the integral
  defining $q$) and line 212 states that eigenvalue real parts must lie to the left of $q$ rather
  than $q^{-1}$ (for $q > 0$); `condLyapunovExp_neg_iff_lt_inv` establishes the sharp $q > 0$
  reciprocal criterion $\mu < q^{-1}$, and `condLyapunovExp_threshold_discrepancy` records concrete
  witnesses at $q = 41 / 50$ and $q = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06491

open Filter MeasureTheory
open scoped Matrix Topology

/-! ### Neuron-specific input synchronization for non-row-balanced weights -/

/-- Evaluating `rnnGeneralField` on a spatially homogeneous vector `syncVec N s` collapses the
coupling sum via the neuron row sum $\Omega_i = \sum_{j=1}^N \omega_{ij}$. -/
theorem rnnGeneralField_syncVec_apply {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ : ℝ → ℝ)
    (c : ℝ → Fin N → ℝ) (t s : ℝ) (i : Fin N) :
    rnnGeneralField ω φ c t (syncVec N s) i = -s + rowSum ω i * φ s + c t i := by
  rw [rnnGeneralField_apply, rowSum_def, Finset.sum_mul]
  simp only [syncVec_apply]

/-- Substituting the neuron-specific forcing `syncForcingInput ω φ x_s` into `rnnGeneralField` along
`syncVec N (x_s t)` yields the homogeneous derivative vector `syncVec N (deriv x_s t)`. -/
theorem rnnGeneralField_syncForcingInput_syncVec {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) (t : ℝ) :
    rnnGeneralField ω φ (syncForcingInput ω φ x_s) t (syncVec N (x_s t)) =
      syncVec N (deriv x_s t) := by
  ext i
  rw [rnnGeneralField_syncVec_apply, syncForcingInput_apply, syncVec_apply]
  ring

/-- A differentiable scalar trajectory $x_s$ lifts to a synchronous solution `t ↦ syncVec N (x_s t)`
of the general neuron-specific-input RNN at time $t$ if and only if each neuron receives the exact
forcing $c_i(t) = \dot{x}_s(t) + x_s(t) - \Omega_i \phi(x_s(t))$. -/
theorem hasDerivAt_rnnGeneralField_syncVec_iff {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) (c : ℝ → Fin N → ℝ) (t : ℝ) (hx : DifferentiableAt ℝ x_s t) :
    HasDerivAt (fun s ↦ syncVec N (x_s s)) (rnnGeneralField ω φ c t (syncVec N (x_s t))) t ↔
      ∀ i : Fin N, c t i = syncForcingInput ω φ x_s t i := by
  rw [hasDerivAt_pi]
  refine forall_congr' fun i ↦ ?_
  have hx_i : HasDerivAt (fun s ↦ syncVec N (x_s s) i) (deriv x_s t) t := by
    simpa only [syncVec_apply] using hx.hasDerivAt
  constructor
  · intro h
    have heq := h.unique hx_i
    rw [rnnGeneralField_syncVec_apply] at heq
    rw [syncForcingInput_apply]
    linarith
  · intro hci
    have heq : rnnGeneralField ω φ c t (syncVec N (x_s t)) i = deriv x_s t := by
      rw [rnnGeneralField_syncVec_apply, hci, syncForcingInput_apply]
      ring
    rwa [heq]

/-- When $\phi(x_s(t)) \neq 0$, the synchronizing input profile `syncForcingInput ω φ x_s t` takes a
common neuron-independent value across all neurons if and only if all row sums $\Omega_i$ of
$\omega$ are equal. -/
theorem syncForcingInput_const_iff_rowSum_const {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) (t : ℝ) (hφ : φ (x_s t) ≠ 0) :
    (∀ i j : Fin N, syncForcingInput ω φ x_s t i = syncForcingInput ω φ x_s t j) ↔
      ∀ i j : Fin N, rowSum ω i = rowSum ω j := by
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  simp only [syncForcingInput_apply]
  exact ⟨fun h ↦ mul_right_cancel₀ hφ (by linarith), fun h ↦ by rw [h]⟩

/-- Under exact row-balance (`IsRowBalanced ω`), the synchronizing neuron-specific input vector
collapses to the spatially homogeneous input `syncVec N (deriv x_s t + x_s t)`. -/
theorem IsRowBalanced.syncForcingInput_eq_syncVec {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ x_s : ℝ → ℝ) (t : ℝ) :
    syncForcingInput ω φ x_s t = syncVec N (deriv x_s t + x_s t) := by
  ext i
  rw [hω.syncForcingInput_eq, syncVec_apply]

/-- Under exact row-balance (`IsRowBalanced ω`), driving `rnnGeneralField` with
`syncForcingInput ω φ x_s` coincides identically with driving `rnnCommonField` with the scalar
common input $t \mapsto \dot{x}_s(t) + x_s(t)$. -/
theorem IsRowBalanced.rnnGeneralField_syncForcingInput_eq {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ x_s : ℝ → ℝ) :
    rnnGeneralField ω φ (syncForcingInput ω φ x_s) =
      rnnCommonField ω φ (fun t ↦ deriv x_s t + x_s t) := by
  have hinput : syncForcingInput ω φ x_s = fun t ↦ syncVec N (deriv x_s t + x_s t) := by
    ext t i
    rw [hω.syncForcingInput_eq, syncVec_apply]
  rw [hinput, rnnGeneralField_syncVec_input]

/-! ### Nonlinear perturbation ODE, Fréchet linearization, and $N = 2$ discrepancy witness -/

/-- Exact algebraic decomposition of `rnnGeneralField` at a perturbed state
`syncVec N (x_s t) + ε` when neuron $i$ receives `syncForcingInput ω φ x_s t i`: the row-sum term
$-\Omega_i \phi(x_s(t))$ cancels $\sum_j \omega_{ij}\phi(x_s(t))$ identically, leaving the exact
row-balanced perturbation increment. -/
theorem rnnGeneralField_add_eq_of_syncForcingInput {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) {c : ℝ → Fin N → ℝ} {t : ℝ} (ε : Fin N → ℝ) {i : Fin N}
    (hci : c t i = syncForcingInput ω φ x_s t i) :
    rnnGeneralField ω φ c t (syncVec N (x_s t) + ε) i =
      deriv x_s t + (-ε i + ∑ j : Fin N, ω i j * (φ (x_s t + ε j) - φ (x_s t))) := by
  rw [rnnGeneralField_apply, hci, syncForcingInput_apply, rowSum_def]
  simp only [Pi.add_apply, syncVec_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- Set-restricted (`HasDerivWithinAt`) equivalence between the full general-input RNN trajectory
`s ↦ syncVec N (x_s s) + ε s` and the nonlinear perturbation ODE for `ε` when
`c t = syncForcingInput ω φ x_s t`. -/
theorem hasDerivWithinAt_perturbation_rnnGeneralField_iff {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) {c : ℝ → Fin N → ℝ} (ε : ℝ → Fin N → ℝ) {S : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x_s (deriv x_s t) S t) (hc : c t = syncForcingInput ω φ x_s t) :
    HasDerivWithinAt (fun s ↦ syncVec N (x_s s) + ε s)
        (rnnGeneralField ω φ c t (syncVec N (x_s t) + ε t)) S t ↔
      HasDerivWithinAt ε
        (fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t))) S t := by
  have hsync : HasDerivWithinAt (fun s ↦ syncVec N (x_s s)) (syncVec N (deriv x_s t)) S t :=
    hasDerivWithinAt_pi.mpr fun i ↦ by simpa only [syncVec_apply] using hx
  have hrhs : rnnGeneralField ω φ c t (syncVec N (x_s t) + ε t) =
      syncVec N (deriv x_s t) +
        fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t)) := by
    ext i
    rw [Pi.add_apply, syncVec_apply,
      rnnGeneralField_add_eq_of_syncForcingInput ω φ x_s (ε t) (congr_fun hc i)]
  rw [hrhs]
  constructor
  · intro h
    refine ((h.sub hsync).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ext i; simp) (by ext i; simp)).congr_deriv ?_
    ext i; simp
  · intro h
    exact (hsync.add h).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl

/-- For any weight matrix $\omega$ (without assuming row-balance), if $x_s$ is differentiable at $t$
and $c(t) = \mathrm{syncForcingInput}\,\omega\,\phi\,x_s\,t$, then
$x(s) = \mathrm{syncVec}\,N\,(x_s(s)) + \epsilon(s)$ satisfies the full general-input RNN ODE at $t$
if and only if $\epsilon$ satisfies
$\dot{\epsilon}_i = -\epsilon_i + \sum_{j=1}^N \omega_{ij}(\phi(x_s(t) + \epsilon_j) -
\phi(x_s(t)))$, identical to the row-balanced perturbation ODE. -/
theorem hasDerivAt_perturbation_rnnGeneralField_iff {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) {c : ℝ → Fin N → ℝ} (ε : ℝ → Fin N → ℝ) {t : ℝ}
    (hx : DifferentiableAt ℝ x_s t) (hc : c t = syncForcingInput ω φ x_s t) :
    HasDerivAt (fun s ↦ syncVec N (x_s s) + ε s)
        (rnnGeneralField ω φ c t (syncVec N (x_s t) + ε t)) t ↔
      HasDerivAt ε (fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t))) t := by
  simp only [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_perturbation_rnnGeneralField_iff ω φ x_s ε
    hx.hasDerivAt.hasDerivWithinAt hc

/-- Exact Fréchet derivative of `rnnGeneralField ω φ c t` at a synchronous state `syncVec N (x_s t)`
for an arbitrary coupling matrix $\omega$ and arbitrary external input $c$: when $\phi$ is
differentiable at $x_s(t)$, the linearization is given by `variationalMatrix ω φ x_s t`
($-I_N + \phi'(x_s(t))\omega$, acting on $\epsilon_j$), coinciding identically with the row-balanced
common-input variational operator. -/
theorem hasFDerivAt_rnnGeneralField_syncVec {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) (c : ℝ → Fin N → ℝ) (t : ℝ) (hφ : DifferentiableAt ℝ φ (x_s t)) :
    HasFDerivAt (rnnGeneralField ω φ c t)
      (LinearMap.toContinuousLinearMap (variationalMatrix ω φ x_s t).mulVecLin)
      (syncVec N (x_s t)) := by
  rw [hasFDerivAt_pi']
  intro i
  let x₀ : Fin N → ℝ := syncVec N (x_s t)
  let proj : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hcoord : ∀ j : Fin N,
      HasFDerivAt (fun x : Fin N → ℝ ↦ ω i j * φ (x j))
        ((ω i j * deriv φ (x_s t)) • proj j) x₀ := by
    intro j
    have hφj : HasDerivAt φ (deriv φ (x_s t)) (proj j x₀) := by
      simpa only [proj, x₀, ContinuousLinearMap.proj_apply, syncVec_apply] using hφ.hasDerivAt
    exact (hφj.comp_hasFDerivAt x₀ (proj j).hasFDerivAt).const_mul (ω i j) |>.congr_fderiv
      (by ext v; simp [mul_assoc, mul_comm (ω i j)])
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hcoord j
  have hcomb := ((proj i).hasFDerivAt.neg.add hsum).add (hasFDerivAt_const (c t i) x₀)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp [rnnGeneralField_apply, proj]
  · ext ε
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, variationalMatrix_mulVec_apply,
      Finset.mul_sum]
    simp only [proj, add_zero, add_apply, neg_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Concrete $N = 2$ non-row-balanced, complex-diagonalizable witness distinguishing the true
Fréchet variational action `((-I_2 + φ'(x_s(0))ω)ε)_0 = -2` from the diagonal row-sum expression
`-ε_0 + ∑_j ω_{0j} φ'(x_s(0)) ε_0 = 0` printed with summand factor $\epsilon_i$ instead of
$\epsilon_j$. -/
theorem exists_nonRowBalanced_fderiv_ne_rowSumDiag :
    ∃ (ω : Matrix (Fin 2) (Fin 2) ℝ) (x_s : ℝ → ℝ) (ε : Fin 2 → ℝ),
      ¬ IsRowBalanced ω ∧ IsComplexDiagonalizable ω ∧
      (variationalMatrix ω Real.tanh x_s 0 *ᵥ ε) 0 = -2 ∧
      -ε 0 + (∑ j : Fin 2, ω 0 j * deriv Real.tanh (x_s 0) * ε 0) = 0 ∧
      (variationalMatrix ω Real.tanh x_s 0 *ᵥ ε) 0 ≠
        -ε 0 + ∑ j : Fin 2, ω 0 j * deriv Real.tanh (x_s 0) * ε 0 := by
  let ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let Pmat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else -1
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then (2 : ℂ)⁻¹ else if i = 0 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹
  have hP_mul : Pmat * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_inv_mul : Pinv * Pmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨Pmat, Pinv, hP_mul, hP_inv_mul⟩
  let eig : Fin 2 → ℂ := ![1, -1]
  have hnot_bal : ¬ IsRowBalanced ω := by
    rw [isRowBalanced_iff]
    intro h
    have h0 := h 0
    rw [rowSum_def, Fin.sum_univ_two] at h0
    simp [ω] at h0
  have hdiag : IsComplexDiagonalizable ω := by
    rw [isComplexDiagonalizable_iff]
    refine ⟨P, eig, ?_⟩
    ext i j
    change (ω.map Complex.ofReal) i j = (Pinv * Matrix.diagonal eig * Pmat) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ω, Pmat, Pinv, eig, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
  have hdtanh : deriv Real.tanh 0 = 1 := by
    rw [Real.deriv_tanh, Real.cosh_zero]
    norm_num
  refine ⟨ω, fun _ ↦ 0, ![1, -1], hnot_bal, hdiag, ?_, ?_, ?_⟩
  · rw [variationalMatrix_mulVec_apply, hdtanh, Fin.sum_univ_two]
    norm_num [ω]
  · rw [Fin.sum_univ_two, hdtanh]
    norm_num [ω]
  · rw [variationalMatrix_mulVec_apply, Fin.sum_univ_two, Fin.sum_univ_two, hdtanh]
    norm_num [ω]

/-! ### Spectral stability threshold equivalences and supercritical divergence -/

/-- When the asymptotic slope average satisfies $q > 0$, a conditional Lyapunov exponent
$l = -1 + \mu q$ is nonpositive if and only if $\mu \le q^{-1}$. -/
theorem condLyapunovExp_nonpos_iff_le_inv {μ q : ℝ} (hq : 0 < q) :
    condLyapunovExp μ q ≤ 0 ↔ μ ≤ q⁻¹ := by
  rw [condLyapunovExp_def, ← one_div, le_div_iff₀ hq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When $q > 0$, a conditional Lyapunov exponent $l = -1 + \mu q$ is strictly negative if and only
if $\mu < q^{-1}$. -/
theorem condLyapunovExp_neg_iff_lt_inv {μ q : ℝ} (hq : 0 < q) :
    condLyapunovExp μ q < 0 ↔ μ < q⁻¹ := by
  rw [condLyapunovExp_def, ← one_div, lt_div_iff₀ hq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When $q > 0$, a conditional Lyapunov exponent $l = -1 + \mu q$ is strictly positive if and only
if $q^{-1} < \mu$. -/
theorem condLyapunovExp_pos_iff_inv_lt {μ q : ℝ} (hq : 0 < q) :
    0 < condLyapunovExp μ q ↔ q⁻¹ < μ := by
  rw [condLyapunovExp_def, ← one_div, div_lt_iff₀ hq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $q > 0$, nonpositivity of all conditional Lyapunov exponents of $\omega$ is equivalent to
every complex eigenvalue of $\omega$ having real part at most $q^{-1}$. -/
theorem forall_hasEigenvalue_condLyapunovExp_nonpos_iff {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {q : ℝ} (hq : 0 < q) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
        condLyapunovExp μ.re q ≤ 0) ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ → μ.re ≤ q⁻¹ :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ condLyapunovExp_nonpos_iff_le_inv hq

/-- For $q > 0$, strict negativity of all conditional Lyapunov exponents of $\omega$ is equivalent
to every complex eigenvalue of $\omega$ having real part strictly less than $q^{-1}$. -/
theorem forall_hasEigenvalue_condLyapunovExp_neg_iff {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {q : ℝ} (hq : 0 < q) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
        condLyapunovExp μ.re q < 0) ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ → μ.re < q⁻¹ :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ condLyapunovExp_neg_iff_lt_inv hq

/-- Concrete witnesses for the spectral-threshold formulas: at $q = 41 / 50$ (arising from
$A = 0.6$, $q = 1 - A^2 / 2$), the reciprocal threshold $q^{-1} = 50 / 41$ differs from $q$, and
$\mu = 1$ satisfies $\mathrm{condLyapunovExp}\,1\,(41 / 50) < 0$ without satisfying $\mu \le q$;
moreover, at $q = 0$, $\mathrm{condLyapunovExp}\,1\,0 = -1 < 0$ whereas $1 \le 0^{-1}$ fails. -/
theorem condLyapunovExp_threshold_discrepancy :
    ((41 : ℝ) / 50)⁻¹ = 50 / 41 ∧
    ((41 : ℝ) / 50)⁻¹ ≠ (41 : ℝ) / 50 ∧
    condLyapunovExp 1 (41 / 50) < 0 ∧ ¬ ((1 : ℝ) ≤ 41 / 50) ∧
    condLyapunovExp 1 0 = -1 ∧ ¬ ((1 : ℝ) ≤ (0 : ℝ)⁻¹) := by
  rw [condLyapunovExp_def, condLyapunovExp_def]
  norm_num

/-- Whenever `HasTimeAvgDeriv φ x_s q` holds and `0 < condLyapunovExp μ q`, the modal perturbation
amplitude `msfAmplitude μ φ x_s t` diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_msfAmplitude_atTop_of_condLyapunovExp_pos {μ q : ℝ} {φ x_s : ℝ → ℝ}
    (havg : HasTimeAvgDeriv φ x_s q) (hl : 0 < condLyapunovExp μ q) :
    Tendsto (msfAmplitude μ φ x_s) atTop atTop := by
  rw [hasTimeAvgDeriv_iff] at havg
  rw [condLyapunovExp_def] at hl
  set l : ℝ := -1 + μ * q
  have hrate : Tendsto (fun t : ℝ ↦ -1 + μ * timeAvgDeriv φ x_s t) atTop (𝓝 l) := by
    simpa [l] using tendsto_const_nhds.add (havg.const_mul μ)
  have hev : ∀ᶠ t : ℝ in atTop, l / 2 < -1 + μ * timeAvgDeriv φ x_s t :=
    hrate.eventually (lt_mem_nhds (half_lt_self hl))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (l / 2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (half_pos hl) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
  rw [msfAmplitude_def]
  apply Real.exp_le_exp.mpr
  have hmul := mul_lt_mul_of_pos_left ht ht_pos
  rw [timeAvgDeriv_def] at hmul
  have hident : t * (-1 + μ * (t⁻¹ * ∫ s in 0..t, deriv φ (x_s s))) =
      -t + μ * ∫ s in 0..t, deriv φ (x_s s) := by
    calc
      t * (-1 + μ * (t⁻¹ * ∫ s in 0..t, deriv φ (x_s s)))
        = -t + μ * ((t * t⁻¹) * ∫ s in 0..t, deriv φ (x_s s)) := by ring
      _ = -t + μ * ∫ s in 0..t, deriv φ (x_s s) := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
  linarith

/-- Above the reciprocal threshold ($q^{-1} < \mu$ with $q > 0$), if `HasTimeAvgDeriv φ x_s q`
holds, the perturbation amplitude factor `msfAmplitude μ φ x_s` grows unboundedly as $t \to \infty$.
-/
theorem tendsto_msfAmplitude_atTop_of_inv_lt {μ q : ℝ} {φ x_s : ℝ → ℝ}
    (havg : HasTimeAvgDeriv φ x_s q) (hq : 0 < q) (hμ : q⁻¹ < μ) :
    Tendsto (msfAmplitude μ φ x_s) atTop atTop :=
  tendsto_msfAmplitude_atTop_of_condLyapunovExp_pos havg
    ((condLyapunovExp_pos_iff_inv_lt hq).mpr hμ)

/-! ### Nonlinear Floquet–Lyapunov local exponential stability for periodic synchronous states -/

private lemma exists_abs_le_of_periodic_continuous {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic g T) (hcont : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |g t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ↦ ?_⟩
  let s : ℝ := Int.fract (t / T) * T
  have hs_mem : s ∈ Set.Icc 0 T := ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
    by simpa using mul_le_mul_of_nonneg_right (Int.fract_lt_one (t / T)).le hT.le⟩
  have ht_eq : s + ⌊t / T⌋ • T = t := by
    rw [zsmul_eq_mul]
    calc
      Int.fract (t / T) * T + (⌊t / T⌋ : ℝ) * T = (Int.fract (t / T) + ⌊t / T⌋) * T := by ring
      _ = t / T * T := by rw [Int.fract_add_floor]
      _ = t := div_mul_cancel₀ t hT.ne'
  have hg_eq : g t = g s := by rw [← ht_eq, (hper.zsmul ⌊t / T⌋) s]
  rw [hg_eq]
  exact (Real.norm_eq_abs (g s) ▸ hC s hs_mem).trans (le_max_left C 0)

private lemma exists_quadratic_remainder_bound_of_contDiff_two {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (R : ℝ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x u : ℝ, x ∈ Set.Icc (-R) R → x + u ∈ Set.Icc (-R) R →
      |φ (x + u) - φ x - deriv φ x * u| ≤ M₂ * u ^ 2 := by
  have hφ1 : ContDiff ℝ ((1 : ℕ) + 1) φ := hφ
  obtain ⟨hφ_diff, _, hφ'_cd⟩ := contDiff_succ_iff_deriv.mp hφ1
  have hφ'1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv φ) := hφ'_cd
  obtain ⟨hφ'_diff, _, hφ''_cd⟩ := contDiff_succ_iff_deriv.mp hφ'1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hφ''_cd.continuous.continuousOn
  let M₂ : ℝ := max C 0
  refine ⟨M₂, le_max_right C 0, fun x u hx hxu ↦ ?_⟩
  have h_lip : ∀ y ∈ Set.Icc (-R) R, ‖deriv φ y - deriv φ x‖ ≤ M₂ * ‖y - x‖ := fun y hy ↦
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hφ'_diff z).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ (hC z hz).trans (le_max_left C 0)) hx hy
  let g : ℝ → ℝ := fun s ↦ φ (x + s) - deriv φ x * s
  have hg_deriv : ∀ s ∈ Set.uIcc 0 u,
      HasDerivWithinAt g (deriv φ (x + s) - deriv φ x) (Set.uIcc 0 u) s := by
    intro s _
    have h1 := ((hφ_diff (x + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add x)).congr_deriv
      (mul_one _)
    have h2 := ((hasDerivAt_id s).const_mul (deriv φ x)).congr_deriv (mul_one _)
    exact (h1.sub h2).hasDerivWithinAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl
  have hg_bound : ∀ s ∈ Set.uIcc 0 u, ‖deriv φ (x + s) - deriv φ x‖ ≤ M₂ * ‖u‖ := by
    intro s hs
    have hxs_mem : x + s ∈ Set.Icc (-R) R := by
      rcases Set.mem_uIcc.mp hs with ⟨hs0, hsu⟩ | ⟨hsu, hs0⟩
      · exact ⟨by linarith [hx.1], by linarith [hxu.2]⟩
      · exact ⟨by linarith [hxu.1], by linarith [hx.2]⟩
    have hs_norm : ‖s‖ ≤ ‖u‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases Set.mem_uIcc.mp hs with ⟨hs0, hsu⟩ | ⟨hsu, hs0⟩
      · rw [abs_of_nonneg hs0, abs_of_nonneg (hs0.trans hsu)]; exact hsu
      · rw [abs_of_nonpos hs0, abs_of_nonpos (hsu.trans hs0)]; linarith
    calc
      ‖deriv φ (x + s) - deriv φ x‖ ≤ M₂ * ‖(x + s) - x‖ := h_lip (x + s) hxs_mem
      _ = M₂ * ‖s‖ := by simp
      _ ≤ M₂ * ‖u‖ := mul_le_mul_of_nonneg_left hs_norm (le_max_right C 0)
  have h_mvt := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bound Set.left_mem_uIcc Set.right_mem_uIcc
  have hg_diff : g u - g 0 = φ (x + u) - φ x - deriv φ x * u := by simp [g]; ring
  rw [hg_diff] at h_mvt
  simpa only [Real.norm_eq_abs, sub_zero, sq_abs, mul_assoc, ← sq] using h_mvt

private lemma hasDerivWithinAt_normSq {f : ℝ → ℂ} {f' : ℂ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun s ↦ Complex.normSq (f s)) (2 * (star (f t) * f').re) S t := by
  have hre : HasDerivWithinAt (fun s ↦ (f s).re) f'.re S t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have him : HasDerivWithinAt (fun s ↦ (f s).im) f'.im S t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hcomb : HasDerivWithinAt (fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im)
      ((f'.re * (f t).re + (f t).re * f'.re) + (f'.im * (f t).im + (f t).im * f'.im)) S t :=
    ((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl
  refine (hcomb.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (Complex.normSq_apply (f s)).symm)
    (Complex.normSq_apply (f t)).symm).congr_deriv ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma exp_decay_of_bootstrap_hasDerivWithinAt {V V' : ℝ → ℝ} {η γ : ℝ}
    (hγ : 0 < γ) (hV_nonneg : ∀ t ∈ Set.Ici 0, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt V (V' t) (Set.Ici 0) t)
    (hV_ineq : ∀ t ∈ Set.Ici 0, V t ≤ η → V' t ≤ -2 * γ * V t)
    (hV0 : V 0 < η) :
    ∀ t ∈ Set.Ici 0, V t ≤ V 0 * Real.exp (-2 * γ * t) := by
  have hV_cont : ContinuousOn V (Set.Ici 0) := fun t ht ↦ (hV_deriv t ht).continuousWithinAt
  have hgron : ∀ b : ℝ, 0 ≤ b → (∀ s ∈ Set.Ico 0 b, V s ≤ η) →
      ∀ s ∈ Set.Icc 0 b, V s ≤ V 0 * Real.exp (-2 * γ * s) := by
    intro b _ hsub s hs
    have h := le_gronwallBound_of_liminf_deriv_right_le (f := V) (f' := V') (δ := V 0)
      (K := -2 * γ) (ε := 0) (a := 0) (b := b) (hV_cont.mono Set.Icc_subset_Ici_self)
      (fun x hx _ hr ↦ ((hV_deriv x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)).liminf_right_slope_le
        hr) le_rfl (fun x hx ↦ by simpa only [add_zero] using hV_ineq x hx.1 (hsub x hx)) s hs
    simpa only [gronwallBound_ε0, sub_zero] using h
  have hV_lt : ∀ t ∈ Set.Ici 0, V t < η := by
    intro t ht
    by_contra hge
    push Not at hge
    let S : Set ℝ := Set.Icc 0 t ∩ V ⁻¹' Set.Ici η
    have hS_closed : IsClosed S :=
      (hV_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun x hx ↦ hx.1.1⟩
    let tStar : ℝ := sInf S
    have htStar_mem : tStar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ hS_bdd
    have hsub : ∀ s ∈ Set.Ico 0 tStar, V s ≤ η := by
      intro s hs
      by_contra hlt
      push Not at hlt
      exact notMem_of_lt_csInf hs.2 hS_bdd ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hlt.le⟩
    have hbound_star := hgron tStar htStar_mem.1.1 hsub tStar ⟨htStar_mem.1.1, le_rfl⟩
    have hexp_le : Real.exp (-2 * γ * tStar) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [htStar_mem.1.1, hγ])
    have hV_star_lt : V tStar < η :=
      (hbound_star.trans (mul_le_of_le_one_right (hV_nonneg 0 le_rfl) hexp_le)).trans_lt hV0
    exact (lt_self_iff_false η).mp (htStar_mem.2.trans_lt hV_star_lt)
  exact fun t ht ↦ hgron t ht (fun s hs ↦ (hV_lt s hs.1).le) t ⟨ht, le_rfl⟩

private lemma hasDerivWithinAt_floquetMode {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val)
    {φ x_s B : ℝ → ℝ} {q t : ℝ} (hB : HasDerivAt B (deriv φ (x_s t) - q) t)
    {ε : ℝ → Fin N → ℝ}
    (hε : HasDerivWithinAt ε
      (fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t))) (Set.Ici 0) t)
    (k : Fin N) :
    let z : ℝ → ℂ := fun s ↦ Complex.exp (-eig k * (B s : ℂ)) * (P.val *ᵥ fun j ↦ (ε s j : ℂ)) k
    let rRem : Fin N → ℂ :=
      fun j ↦ ((φ (x_s t + ε t j) - φ (x_s t) - deriv φ (x_s t) * ε t j : ℝ) : ℂ)
    HasDerivWithinAt z
      (((-1 : ℂ) + eig k * (q : ℂ)) * z t +
        Complex.exp (-eig k * (B t : ℂ)) * (eig k * (P.val *ᵥ rRem) k)) (Set.Ici 0) t := by
  intro z rRem
  let dC : ℂ := Complex.ofReal (deriv φ (x_s t))
  have hP_omega : ∀ u : Fin N → ℝ,
      (P.val *ᵥ fun i ↦ ((∑ j : Fin N, ω i j * u j : ℝ) : ℂ)) k =
        eig k * (P.val *ᵥ fun j ↦ (u j : ℂ)) k := by
    intro u
    let uC : Fin N → ℂ := fun j ↦ (u j : ℂ)
    have hmap : (fun i : Fin N ↦ ((∑ j : Fin N, ω i j * u j : ℝ) : ℂ)) =
        (ω.map Complex.ofReal) *ᵥ uC := by ext i; simp [Matrix.mulVec, dotProduct, uC]
    have hvec : P.val *ᵥ ((P⁻¹.val * Matrix.diagonal eig * P.val) *ᵥ uC) =
        Matrix.diagonal eig *ᵥ (P.val *ᵥ uC) := by
      calc
        P.val *ᵥ ((P⁻¹.val * Matrix.diagonal eig * P.val) *ᵥ uC)
          = ((P.val * P⁻¹.val) * Matrix.diagonal eig * P.val) *ᵥ uC := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Matrix.diagonal eig *ᵥ (P.val *ᵥ uC) := by
              rw [Units.mul_inv, Matrix.one_mul, Matrix.mulVec_mulVec]
    rw [hmap, hP, hvec, Matrix.mulVec_diagonal]
  have hη_deriv : HasDerivWithinAt (fun s ↦ (P.val *ᵥ fun j ↦ (ε s j : ℂ)) k)
      (((-1 : ℂ) + eig k * dC) * (P.val *ᵥ fun j ↦ (ε t j : ℂ)) k +
        eig k * (P.val *ᵥ rRem) k) (Set.Ici 0) t := by
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.mp hε j)).const_mul (P.val k j)
    refine hsum.congr_deriv ?_
    let rR : Fin N → ℝ := fun m ↦ φ (x_s t + ε t m) - φ (x_s t) - deriv φ (x_s t) * ε t m
    have hsplit : ∀ j : Fin N,
        ((-ε t j + ∑ m : Fin N, ω j m * (φ (x_s t + ε t m) - φ (x_s t)) : ℝ) : ℂ) =
          -(ε t j : ℂ) + dC * ((∑ m : Fin N, ω j m * ε t m : ℝ) : ℂ) +
            ((∑ m : Fin N, ω j m * rR m : ℝ) : ℂ) := by
      intro j
      have hterm : ∀ m : Fin N, ω j m * (φ (x_s t + ε t m) - φ (x_s t)) =
          deriv φ (x_s t) * (ω j m * ε t m) + ω j m * rR m := fun m ↦ by dsimp [rR]; ring
      have hreal : -ε t j + (∑ m : Fin N, ω j m * (φ (x_s t + ε t m) - φ (x_s t))) =
          -ε t j + deriv φ (x_s t) * (∑ m : Fin N, ω j m * ε t m) + ∑ m : Fin N, ω j m * rR m := by
        simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hreal]; dsimp [dC]; push_cast; ring
    have hsum_eq : (∑ j : Fin N, P.val k j *
          ((-ε t j + ∑ m : Fin N, ω j m * (φ (x_s t + ε t m) - φ (x_s t)) : ℝ) : ℂ)) =
        (∑ j : Fin N, P.val k j * -(ε t j : ℂ)) +
          (∑ j : Fin N, P.val k j * (dC * ((∑ m : Fin N, ω j m * ε t m : ℝ) : ℂ))) +
          ∑ j : Fin N, P.val k j * ((∑ m : Fin N, ω j m * rR m : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsplit j]; ring
    simp only [Complex.ofRealCLM_apply]
    rw [hsum_eq]
    have h1 : (∑ j : Fin N, P.val k j * -(ε t j : ℂ)) = -(P.val *ᵥ fun j ↦ (ε t j : ℂ)) k := by
      change _ = -∑ j : Fin N, P.val k j * (ε t j : ℂ)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ mul_neg _ _
    have h2 : (∑ j : Fin N, P.val k j * (dC * ((∑ m : Fin N, ω j m * ε t m : ℝ) : ℂ))) =
        dC * (eig k * (P.val *ᵥ fun j ↦ (ε t j : ℂ)) k) := by
      rw [← hP_omega (ε t)]
      change _ = dC * ∑ j : Fin N, P.val k j * ((∑ m : Fin N, ω j m * ε t m : ℝ) : ℂ)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ j : Fin N, P.val k j * ((∑ m : Fin N, ω j m * rR m : ℝ) : ℂ)) =
        eig k * (P.val *ᵥ rRem) k := hP_omega rR
    rw [h1, h2, h3]
    ring
  have hexp_deriv : HasDerivWithinAt (fun s ↦ Complex.exp (-eig k * (B s : ℂ)))
      (Complex.exp (-eig k * (B t : ℂ)) * (-eig k * (dC - (q : ℂ))))
      (Set.Ici 0) t := by
    have hB_c := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (hB.hasDerivWithinAt (s := Set.Ici 0))).const_mul (-eig k)
    refine hB_c.cexp.congr_deriv ?_
    simp only [Function.comp_def, Complex.ofRealCLM_apply, dC]; push_cast; ring
  refine ((hexp_deriv.mul hη_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv ?_
  dsimp [z]
  ring

/-- **Nonlinear Floquet–Lyapunov local exponential stability**: If $\omega$ is
complex-diagonalizable, $\phi$ is $C^2$, $x_s$ is continuous and $T$-periodic ($T > 0$), and every
complex eigenvalue $\mu$ of $\omega$ has strictly negative conditional Lyapunov exponent
$\mathrm{condLyapunovExp}\,\mu.\mathrm{re}\,(\mathrm{timeAvgDeriv}\,\phi\,x_s\,T) < 0$, then there
exist $\delta > 0$, $K > 0$, and $\gamma > 0$ such that every solution $\epsilon$ of the exact
nonlinear perturbation ODE on $[0, \infty)$ with $\|\epsilon(0)\| < \delta$ satisfies
$\|\epsilon(t)\| \le K \|\epsilon(0)\| \exp(-\gamma t)$ for all $t \ge 0$ and converges to $0$ as
$t \to \infty$. -/
theorem exists_localExpStability_nonlinearPerturbation_of_periodic {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω : IsComplexDiagonalizable ω)
    {φ x_s : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hx_cont : Continuous x_s)
    {T : ℝ} (hT : 0 < T) (hx_per : Function.Periodic x_s T)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
      condLyapunovExp μ.re (timeAvgDeriv φ x_s T) < 0) :
    ∃ δ > 0, ∃ K > 0, ∃ γ > 0, ∀ ε : ℝ → Fin N → ℝ,
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt ε
        (fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t))) (Set.Ici 0) t) →
      ‖ε 0‖ < δ →
      (∀ t ∈ Set.Ici 0, ‖ε t‖ ≤ K * ‖ε 0‖ * Real.exp (-γ * t)) ∧ Tendsto ε atTop (𝓝 0) := by
  rcases eq_zero_or_neZero N with rfl | hN
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun ε _ _ ↦ ⟨fun t _ ↦ ?_, ?_⟩⟩
    · rw [Subsingleton.elim (ε t) 0, Subsingleton.elim (ε 0) 0, norm_zero]; simp
    · rw [show ε = 0 from funext fun t ↦ Subsingleton.elim (ε t) 0]; exact tendsto_const_nhds
  obtain ⟨P, eig, hP⟩ := isComplexDiagonalizable_iff.mp hω
  let q : ℝ := timeAvgDeriv φ x_s T
  have heig_all : ∀ k : Fin N, -1 + (eig k).re * q < 0 := fun k ↦ by
    simpa only [condLyapunovExp_def] using
      (forall_hasEigenvalue_iff_forall_eig hP (fun μ ↦ condLyapunovExp μ.re q < 0)).mp heig k
  let lMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ -1 + (eig k).re * q)
  have hlMax_neg : lMax < 0 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ heig_all k
  let γ : ℝ := -lMax / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have heig_le : ∀ k : Fin N, -1 + (eig k).re * q ≤ -2 * γ := fun k ↦ by
    have hk := Finset.le_sup' (fun m ↦ -1 + (eig m).re * q) (Finset.mem_univ k)
    dsimp [γ]; linarith
  have hφ1 : ContDiff ℝ ((1 : ℕ) + 1) φ := hφ
  have hφ'_cont : Continuous (deriv φ) := (contDiff_succ_iff_deriv.mp hφ1).2.2.continuous
  let gSlope : ℝ → ℝ := fun s ↦ deriv φ (x_s s) - q
  have hg_cont : Continuous gSlope := (hφ'_cont.comp hx_cont).sub continuous_const
  have hg_per : Function.Periodic gSlope T := fun s ↦ by simp [gSlope, hx_per s]
  let B : ℝ → ℝ := fun t ↦ ∫ s in 0..t, gSlope s
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (deriv φ (x_s t) - q) t :=
    fun t ↦ (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hB_cont : Continuous B := (show Differentiable ℝ B from fun t ↦
    (hB_deriv t).differentiableAt).continuous
  have hB_per : Function.Periodic B T := by
    intro t
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 t)
      (hg_cont.intervalIntegrable (μ := volume) t (t + T))).symm
    have hshift : ∫ s in t..(t + T), gSlope s = ∫ s in 0..T, gSlope s := by
      simpa using hg_per.intervalIntegral_add_eq t 0
    have hzero : ∫ s in 0..T, gSlope s = 0 := by
      have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ q) volume 0 T := intervalIntegrable_const
      have hcont_d : Continuous fun s : ℝ ↦ deriv φ (x_s s) := hφ'_cont.comp hx_cont
      have hsub := intervalIntegral.integral_sub (hcont_d.intervalIntegrable (μ := volume) 0 T)
        hconst_int
      dsimp [gSlope]
      rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        show q = T⁻¹ * ∫ s in 0..T, deriv φ (x_s s) from timeAvgDeriv_def φ x_s T,
        ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, sub_self]
    dsimp [B]; rw [hadj, hshift, hzero, add_zero]
  obtain ⟨M_B, _, hMB⟩ := exists_abs_le_of_periodic_continuous hT hB_per hB_cont
  obtain ⟨R_x, _, hRx⟩ := exists_abs_le_of_periodic_continuous hT hx_per hx_cont
  obtain ⟨M₂, hM2_nonneg, hM2⟩ := exists_quadratic_remainder_bound_of_contDiff_two hφ (R_x + 1)
  let M_eig : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ ‖eig k‖)
  have hMeig_nonneg : 0 ≤ M_eig :=
    (norm_nonneg (eig 0)).trans (Finset.le_sup' (fun k : Fin N ↦ ‖eig k‖) (Finset.mem_univ 0))
  let E_max : ℝ := Real.exp (M_eig * M_B)
  have hE_pos : 0 < E_max := Real.exp_pos _
  have hexp_le : ∀ (s : ℝ) (k : Fin N) (t : ℝ), |s| = 1 →
      ‖Complex.exp ((s : ℂ) * eig k * (B t : ℂ))‖ ≤ E_max := by
    intro s k t hs
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hs, one_mul]
    exact mul_le_mul (Finset.le_sup' (fun m ↦ ‖eig m‖) (Finset.mem_univ k)) (hMB t)
      (abs_nonneg _) hMeig_nonneg
  have hexp_neg_le : ∀ (k : Fin N) (t : ℝ), ‖Complex.exp (-eig k * (B t : ℂ))‖ ≤ E_max :=
    fun k t ↦ by simpa using hexp_le (-1) k t (by norm_num)
  have hexp_pos_le : ∀ (k : Fin N) (t : ℝ), ‖Complex.exp (eig k * (B t : ℂ))‖ ≤ E_max :=
    fun k t ↦ by simpa using hexp_le 1 k t (by norm_num)
  let C_Pinv : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin N ↦ ∑ k : Fin N, ‖P⁻¹.val i k‖)
  have hCPinv_nonneg : 0 ≤ C_Pinv := (Finset.sum_nonneg fun k _ ↦ norm_nonneg (P⁻¹.val 0 k)).trans
    (Finset.le_sup' (fun i : Fin N ↦ ∑ k : Fin N, ‖P⁻¹.val i k‖) (Finset.mem_univ 0))
  let C_P : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ ∑ j : Fin N, ‖P.val k j‖)
  have hCP_nonneg : 0 ≤ C_P := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (P.val 0 j)).trans
    (Finset.le_sup' (fun k : Fin N ↦ ∑ j : Fin N, ‖P.val k j‖) (Finset.mem_univ 0))
  let C₁ : ℝ := 1 + E_max * C_Pinv
  have hC1_pos : 0 < C₁ := by positivity
  let C₂ : ℝ := 1 + Real.sqrt N * E_max * C_P
  have hC2_pos : 0 < C₂ := by positivity
  let C_nl : ℝ := 1 + 2 * (N : ℝ) * E_max * M_eig * C_P * M₂ * C₁
  have hCnl_pos : 0 < C_nl := by positivity
  let εMax : ℝ := min 1 (2 * γ / C_nl)
  have hεMax_pos : 0 < εMax := lt_min zero_lt_one (div_pos (by positivity) hCnl_pos)
  let η_V : ℝ := (εMax / C₁) ^ 2
  let δ : ℝ := εMax / (C₁ * C₂)
  let K : ℝ := C₁ * C₂
  refine ⟨δ, by positivity, K, by positivity, γ, hγ_pos, fun ε hε hε0 ↦ ?_⟩
  let η : ℝ → Fin N → ℂ := fun t ↦ P.val *ᵥ fun j ↦ (ε t j : ℂ)
  let z : Fin N → ℝ → ℂ := fun k t ↦ Complex.exp (-eig k * (B t : ℂ)) * η t k
  let V : ℝ → ℝ := fun t ↦ ∑ k : Fin N, Complex.normSq (z k t)
  have hV_nonneg : ∀ t : ℝ, 0 ≤ V t :=
    fun t ↦ Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (z k t)
  have hzk_le_sqrtV : ∀ (t : ℝ) (k : Fin N), ‖z k t‖ ≤ Real.sqrt (V t) := fun t k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (z k t)), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun m _ ↦ Complex.normSq_nonneg (z m t))
      (Finset.mem_univ k))
  have hε_le_sqrtV : ∀ t : ℝ, ‖ε t‖ ≤ C₁ * Real.sqrt (V t) := by
    intro t
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC1_pos.le (Real.sqrt_nonneg _))]
    intro i
    have hrec : (ε t i : ℂ) = (P⁻¹.val *ᵥ η t) i := by
      have hv : (fun j : Fin N ↦ (ε t j : ℂ)) = P⁻¹.val *ᵥ η t := by
        dsimp [η]; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact congr_fun hv i
    have hη_z : ∀ k : Fin N, η t k = Complex.exp (eig k * (B t : ℂ)) * z k t := fun k ↦ by
      dsimp [z]; rw [← mul_assoc, ← Complex.exp_add]
      have hcancel : eig k * (B t : ℂ) + -eig k * (B t : ℂ) = 0 := by ring
      rw [hcancel, Complex.exp_zero, one_mul]
    rw [← Complex.norm_real, hrec]
    calc
      ‖(P⁻¹.val *ᵥ η t) i‖ = ‖∑ k : Fin N, P⁻¹.val i k * η t k‖ := rfl
      _ ≤ ∑ k : Fin N, ‖P⁻¹.val i k * η t k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin N, ‖P⁻¹.val i k‖ * (E_max * Real.sqrt (V t)) := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, hη_z k, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hexp_pos_le k t) (hzk_le_sqrtV t k) (norm_nonneg _) hE_pos.le)
            (norm_nonneg _)
      _ ≤ C_Pinv * (E_max * Real.sqrt (V t)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun m : Fin N ↦ ∑ k : Fin N, ‖P⁻¹.val m k‖) (Finset.mem_univ i))
            (by positivity)
      _ ≤ C₁ * Real.sqrt (V t) := by dsimp [C₁]; nlinarith [Real.sqrt_nonneg (V t)]
  have hV_le_ε : ∀ t : ℝ, V t ≤ (C₂ * ‖ε t‖) ^ 2 := by
    intro t
    have hzk_bound : ∀ k : Fin N, ‖z k t‖ ≤ E_max * C_P * ‖ε t‖ := by
      intro k
      have hηk : ‖η t k‖ ≤ C_P * ‖ε t‖ := calc
        ‖η t k‖ = ‖∑ j : Fin N, P.val k j * (ε t j : ℂ)‖ := rfl
        _ ≤ ∑ j : Fin N, ‖P.val k j * (ε t j : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, ‖P.val k j‖ * ‖ε t‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (ε t) j) (norm_nonneg _)
        _ ≤ C_P * ‖ε t‖ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun m : Fin N ↦ ∑ j : Fin N, ‖P.val m j‖) (Finset.mem_univ k))
              (norm_nonneg _)
      dsimp [z]; rw [norm_mul, mul_assoc]
      exact mul_le_mul (hexp_neg_le k t) hηk (norm_nonneg _) hE_pos.le
    calc
      V t = ∑ k : Fin N, ‖z k t‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ Complex.normSq_eq_norm_sq (z k t)
      _ ≤ ∑ _k : Fin N, (E_max * C_P * ‖ε t‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hzk_bound k) 2
      _ = (N : ℝ) * (E_max * C_P * ‖ε t‖) ^ 2 := by simp
      _ = (Real.sqrt N * E_max * C_P * ‖ε t‖) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
      _ ≤ (C₂ * ‖ε t‖) ^ 2 := pow_le_pow_left₀ (by positivity)
          (by dsimp [C₂]; nlinarith [norm_nonneg (ε t)]) 2
  let rRem : ℝ → Fin N → ℝ :=
    fun t j ↦ φ (x_s t + ε t j) - φ (x_s t) - deriv φ (x_s t) * ε t j
  let nlTerm : Fin N → ℝ → ℂ := fun k t ↦
    Complex.exp (-eig k * (B t : ℂ)) * (eig k * (P.val *ᵥ fun j ↦ (rRem t j : ℂ)) k)
  let zDeriv : Fin N → ℝ → ℂ := fun k t ↦ ((-1 : ℂ) + eig k * (q : ℂ)) * z k t + nlTerm k t
  let VDeriv : ℝ → ℝ := fun t ↦ ∑ k : Fin N, 2 * (star (z k t) * zDeriv k t).re
  have hV_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt V (VDeriv t) (Set.Ici 0) t := fun t ht ↦
    HasDerivWithinAt.fun_sum fun k _ ↦
      hasDerivWithinAt_normSq (hasDerivWithinAt_floquetMode hP (hB_deriv t) (hε t ht) k)
  have hV_ineq : ∀ t ∈ Set.Ici 0, V t ≤ η_V → VDeriv t ≤ -2 * γ * V t := by
    intro t _ hVt
    have hsqrt_le : Real.sqrt (V t) ≤ εMax / C₁ :=
      (Real.sqrt_le_sqrt hVt).trans_eq (Real.sqrt_sq (by positivity))
    have hεt_le_max : ‖ε t‖ ≤ εMax :=
      (hε_le_sqrtV t).trans ((mul_le_mul_of_nonneg_left hsqrt_le hC1_pos.le).trans_eq
        (mul_div_cancel₀ εMax hC1_pos.ne'))
    have hεt_le_one : ‖ε t‖ ≤ 1 := hεt_le_max.trans (min_le_left _ _)
    have hεt_le_gap : C_nl * ‖ε t‖ ≤ 2 * γ :=
      (mul_le_mul_of_nonneg_left (hεt_le_max.trans (min_le_right _ _)) hCnl_pos.le).trans_eq
        (mul_div_cancel₀ (2 * γ) hCnl_pos.ne')
    have hr_bound : ∀ j : Fin N, |rRem t j| ≤ M₂ * ‖ε t‖ ^ 2 := by
      intro j
      have hj_le : |ε t j| ≤ ‖ε t‖ := norm_le_pi_norm (ε t) j
      have hxt := abs_le.mp (hRx t)
      have hjt := abs_le.mp (hj_le.trans hεt_le_one)
      exact (hM2 (x_s t) (ε t j) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).trans
        (sq_abs (ε t j) ▸ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hj_le 2) hM2_nonneg)
    have hnl_bound : ∀ k : Fin N,
        ‖nlTerm k t‖ ≤ E_max * M_eig * C_P * M₂ * C₁ * ‖ε t‖ * Real.sqrt (V t) := by
      intro k
      have hPr : ‖(P.val *ᵥ fun j ↦ (rRem t j : ℂ)) k‖ ≤ C_P * (M₂ * ‖ε t‖ ^ 2) := calc
        ‖(P.val *ᵥ fun j ↦ (rRem t j : ℂ)) k‖
          = ‖∑ j : Fin N, P.val k j * (rRem t j : ℂ)‖ := rfl
        _ ≤ ∑ j : Fin N, ‖P.val k j * (rRem t j : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, ‖P.val k j‖ * (M₂ * ‖ε t‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hr_bound j) (norm_nonneg _)
        _ ≤ C_P * (M₂ * ‖ε t‖ ^ 2) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun m : Fin N ↦ ∑ j : Fin N, ‖P.val m j‖) (Finset.mem_univ k))
              (by positivity)
      have hsq_split : ‖ε t‖ ^ 2 ≤ C₁ * ‖ε t‖ * Real.sqrt (V t) := by
        rw [sq, mul_comm C₁, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hε_le_sqrtV t) (norm_nonneg _)
      dsimp [nlTerm]; rw [norm_mul, norm_mul]
      calc
        ‖Complex.exp (-eig k * (B t : ℂ))‖ * (‖eig k‖ * ‖(P.val *ᵥ fun j ↦ (rRem t j : ℂ)) k‖)
          ≤ E_max * (M_eig * (C_P * (M₂ * ‖ε t‖ ^ 2))) := mul_le_mul (hexp_neg_le k t)
              (mul_le_mul (Finset.le_sup' (fun m ↦ ‖eig m‖) (Finset.mem_univ k)) hPr
                (norm_nonneg _) hMeig_nonneg) (by positivity) hE_pos.le
        _ = (E_max * M_eig * C_P * M₂) * ‖ε t‖ ^ 2 := by ring
        _ ≤ (E_max * M_eig * C_P * M₂) * (C₁ * ‖ε t‖ * Real.sqrt (V t)) :=
            mul_le_mul_of_nonneg_left hsq_split (by positivity)
        _ = E_max * M_eig * C_P * M₂ * C₁ * ‖ε t‖ * Real.sqrt (V t) := by ring
    have hterm_le : ∀ k : Fin N,
        2 * (star (z k t) * zDeriv k t).re ≤
          -4 * γ * Complex.normSq (z k t) +
            (2 * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t := by
      intro k
      have hsplit_re : 2 * (star (z k t) * zDeriv k t).re =
          2 * (-1 + (eig k).re * q) * Complex.normSq (z k t) +
            2 * (star (z k t) * nlTerm k t).re := by
        simp only [zDeriv, Complex.star_def, Complex.normSq_apply, mul_add, Complex.add_re,
          Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im]
        ring
      have hnl_re : 2 * (star (z k t) * nlTerm k t).re ≤
          (2 * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t := calc
        2 * (star (z k t) * nlTerm k t).re ≤ 2 * ‖star (z k t) * nlTerm k t‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
        _ = 2 * (‖z k t‖ * ‖nlTerm k t‖) := by rw [norm_mul, norm_star]
        _ ≤ 2 * (Real.sqrt (V t) *
              (E_max * M_eig * C_P * M₂ * C₁ * ‖ε t‖ * Real.sqrt (V t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hzk_le_sqrtV t k) (hnl_bound k)
              (norm_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
        _ = (2 * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t := by
            rw [show 2 * (Real.sqrt (V t) *
                (E_max * M_eig * C_P * M₂ * C₁ * ‖ε t‖ * Real.sqrt (V t))) =
              (2 * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * (Real.sqrt (V t)) ^ 2 by ring,
              Real.sq_sqrt (hV_nonneg t)]
      have hk := heig_le k
      nlinarith [Complex.normSq_nonneg (z k t)]
    have hsum_le : VDeriv t ≤
        -4 * γ * V t + (2 * (N : ℝ) * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t := calc
      VDeriv t ≤ ∑ k : Fin N, (-4 * γ * Complex.normSq (z k t) +
          (2 * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = -4 * γ * V t + (2 * (N : ℝ) * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    have hnl_le_Cnl : (2 * (N : ℝ) * E_max * M_eig * C_P * M₂ * C₁) * ‖ε t‖ * V t ≤
        C_nl * ‖ε t‖ * V t := by dsimp [C_nl]; nlinarith [norm_nonneg (ε t), hV_nonneg t]
    have hgap_V := mul_le_mul_of_nonneg_right hεt_le_gap (hV_nonneg t)
    linarith
  have hV0_lt : V 0 < η_V := by
    have hC2_ε0 : C₂ * ‖ε 0‖ < εMax / C₁ := by
      simpa only [δ, show C₂ * (εMax / (C₁ * C₂)) = εMax / C₁ by
        field_simp [hC1_pos.ne', hC2_pos.ne']] using mul_lt_mul_of_pos_left hε0 hC2_pos
    exact (hV_le_ε 0).trans_lt (pow_lt_pow_left₀ hC2_ε0 (by positivity) (by norm_num))
  have hV_exp := exp_decay_of_bootstrap_hasDerivWithinAt hγ_pos (fun t _ ↦ hV_nonneg t)
    hV_deriv hV_ineq hV0_lt
  have hε_decay : ∀ t ∈ Set.Ici 0, ‖ε t‖ ≤ K * ‖ε 0‖ * Real.exp (-γ * t) := by
    intro t ht
    have hsqrt_V : Real.sqrt (V t) ≤ Real.sqrt (V 0) * Real.exp (-γ * t) := by
      refine (Real.sqrt_le_sqrt (hV_exp t ht)).trans_eq ?_
      rw [Real.sqrt_mul (hV_nonneg 0), show -2 * γ * t = -γ * t + -γ * t by ring, Real.exp_add,
        ← sq, Real.sqrt_sq (Real.exp_nonneg _)]
    have hsqrt_V0 : Real.sqrt (V 0) ≤ C₂ * ‖ε 0‖ :=
      (Real.sqrt_le_sqrt (hV_le_ε 0)).trans_eq (Real.sqrt_sq (by positivity))
    calc
      ‖ε t‖ ≤ C₁ * Real.sqrt (V t) := hε_le_sqrtV t
      _ ≤ C₁ * ((C₂ * ‖ε 0‖) * Real.exp (-γ * t)) := mul_le_mul_of_nonneg_left
          (hsqrt_V.trans (mul_le_mul_of_nonneg_right hsqrt_V0 (Real.exp_nonneg _))) hC1_pos.le
      _ = K * ‖ε 0‖ * Real.exp (-γ * t) := by dsimp [K]; ring
  refine ⟨hε_decay, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbot : Tendsto (fun t : ℝ ↦ -γ * t) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hγ_pos (show Tendsto (fun t : ℝ ↦ t) atTop atTop from tendsto_id))
  have hexp_zero : Tendsto (fun t : ℝ ↦ K * ‖ε 0‖ * Real.exp (-γ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul (K * ‖ε 0‖)
  exact squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg (ε t))
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hε_decay t ht) hexp_zero

/-- **Nonlinear local exponential stability for row-balanced common-input RNNs**: Under
`IsRowBalanced ω`, `IsComplexDiagonalizable ω`, $C^2$ transfer function $\phi$, and a continuous
$T$-periodic ($T > 0$) synchronous solution $x_s$ of $\dot{x}_s = -x_s + c(t)$ on $[0, \infty)$
whose conditional Lyapunov exponents are strictly negative, every solution $x$ of `rnnCommonField`
starting within $\delta$ of `syncVec N (x_s 0)` converges exponentially to `syncVec N (x_s t)`. -/
theorem exists_localExpStability_rnnCommonField_of_periodic {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω_bal : IsRowBalanced ω) (hω_diag : IsComplexDiagonalizable ω)
    {φ c x_s : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hx_cont : Continuous x_s)
    {T : ℝ} (hT : 0 < T) (hx_per : Function.Periodic x_s T)
    (hx_ode : ∀ t ∈ Set.Ici 0, HasDerivWithinAt x_s (-x_s t + c t) (Set.Ici 0) t)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
      condLyapunovExp μ.re (timeAvgDeriv φ x_s T) < 0) :
    ∃ δ > 0, ∃ K > 0, ∃ γ > 0, ∀ x : ℝ → Fin N → ℝ,
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt x (rnnCommonField ω φ c t (x t)) (Set.Ici 0) t) →
      ‖x 0 - syncVec N (x_s 0)‖ < δ →
      (∀ t ∈ Set.Ici 0,
        ‖x t - syncVec N (x_s t)‖ ≤ K * ‖x 0 - syncVec N (x_s 0)‖ * Real.exp (-γ * t)) ∧
        Tendsto (fun t ↦ x t - syncVec N (x_s t)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, K, hK, γ, hγ, hstab⟩ :=
    exists_localExpStability_nonlinearPerturbation_of_periodic hω_diag hφ hx_cont hT hx_per heig
  refine ⟨δ, hδ, K, hK, γ, hγ, fun x hx hx0 ↦ hstab (fun t ↦ x t - syncVec N (x_s t)) ?_ hx0⟩
  intro t ht
  rw [hasDerivWithinAt_pi]
  intro i
  have hsub_i : HasDerivWithinAt (fun s ↦ (x s - syncVec N (x_s s)) i)
      (rnnCommonField ω φ c t (x t) i - (-x_s t + c t)) (Set.Ici 0) t :=
    ((hasDerivWithinAt_pi.mp (hx t ht) i).sub (hx_ode t ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp) (by simp)
  refine hsub_i.congr_deriv ?_
  rw [rnnCommonField_apply]
  have hrow : ∑ j : Fin N, ω i j * φ (x_s t) = 0 := by
    rw [← Finset.sum_mul, hω_bal.sum_eq_zero i, zero_mul]
  simp only [Pi.sub_apply, syncVec_apply, mul_sub, Finset.sum_sub_distrib, hrow, sub_zero]
  have hsum_eq : (∑ j : Fin N, ω i j * φ (x t j)) =
      ∑ j : Fin N, ω i j * φ (x_s t + (x t j - x_s t)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [add_sub_cancel]
  rw [hsum_eq]
  ring

/-- **Nonlinear local exponential stability for non-row-balanced neuron-specific-input RNNs**: For
any complex-diagonalizable weight matrix $\omega$ (without assuming row-balance), $C^2$ transfer
function $\phi$, and differentiable $T$-periodic ($T > 0$) synchronous trajectory $x_s$ with
strictly negative conditional Lyapunov exponents, driving `rnnGeneralField` with
`syncForcingInput ω φ x_s` makes `syncVec N ∘ x_s` locally exponentially asymptotically stable on
$[0, \infty)$. -/
theorem exists_localExpStability_rnnGeneralField_of_periodic {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω_diag : IsComplexDiagonalizable ω)
    {φ x_s : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hx_diff : Differentiable ℝ x_s)
    {T : ℝ} (hT : 0 < T) (hx_per : Function.Periodic x_s T)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
      condLyapunovExp μ.re (timeAvgDeriv φ x_s T) < 0) :
    ∃ δ > 0, ∃ K > 0, ∃ γ > 0, ∀ x : ℝ → Fin N → ℝ,
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt x
        (rnnGeneralField ω φ (syncForcingInput ω φ x_s) t (x t)) (Set.Ici 0) t) →
      ‖x 0 - syncVec N (x_s 0)‖ < δ →
      (∀ t ∈ Set.Ici 0,
        ‖x t - syncVec N (x_s t)‖ ≤ K * ‖x 0 - syncVec N (x_s 0)‖ * Real.exp (-γ * t)) ∧
        Tendsto (fun t ↦ x t - syncVec N (x_s t)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, K, hK, γ, hγ, hstab⟩ :=
    exists_localExpStability_nonlinearPerturbation_of_periodic hω_diag hφ hx_diff.continuous hT
      hx_per heig
  refine ⟨δ, hδ, K, hK, γ, hγ, fun x hx hx0 ↦ hstab (fun t ↦ x t - syncVec N (x_s t)) ?_ hx0⟩
  intro t ht
  let ε : ℝ → Fin N → ℝ := fun s ↦ x s - syncVec N (x_s s)
  have hx_decomp : x = fun s ↦ syncVec N (x_s s) + ε s := by ext s i; simp [ε]
  rw [hx_decomp] at hx
  exact (hasDerivWithinAt_perturbation_rnnGeneralField_iff ω φ x_s ε
    (hx_diff t).hasDerivAt.hasDerivWithinAt rfl).mp (hx t ht)

end Papers.arxiv_2406_06491
