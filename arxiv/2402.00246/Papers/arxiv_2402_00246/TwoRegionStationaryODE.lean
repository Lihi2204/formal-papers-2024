module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert C. Soewongsono, Michael J. Landis,
   "A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and
   Extinction Dynamics", arXiv:2402.00246 (v1), https://arxiv.org/abs/2402.00246. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00246.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2402_00246.GeoSSESimulation

/-!
# Closed-Form ODE Solution and Stationary Frequencies for the Two-Region GeoSSE Model

Analytical solution, spectral decomposition, asymptotic convergence, finite mixing times, and
numerical benchmark comparisons for the reduced state-frequency ordinary differential equation of
the two-region GeoSSE model (`arXiv:2402.00246v1`, Sections 2.7–2.8, Section 3.3, and
Appendix 8.4), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_00246.twoRegionODEMatrix`, `Papers.arxiv_2402_00246.twoRegionODEVector`:
  coefficient matrix $M$ and affine drift vector $r$ of the reduced two-region ODE
  $\Pi' = M \Pi + r$.
* `Papers.arxiv_2402_00246.numA`, `Papers.arxiv_2402_00246.denomA`,
  `Papers.arxiv_2402_00246.discR1`, `Papers.arxiv_2402_00246.discR2`,
  `Papers.arxiv_2402_00246.discR`, `Papers.arxiv_2402_00246.eigenvalue1`,
  `Papers.arxiv_2402_00246.eigenvalue2`, `Papers.arxiv_2402_00246.eigenvector1`,
  `Papers.arxiv_2402_00246.eigenvector2`: closed-form rational and spectral quantities.
* `Papers.arxiv_2402_00246.stationaryFreqA`, `Papers.arxiv_2402_00246.stationaryFreqB`,
  `Papers.arxiv_2402_00246.stationaryFreqAB`, `Papers.arxiv_2402_00246.stationaryVec`,
  `Papers.arxiv_2402_00246.coeffC1`, `Papers.arxiv_2402_00246.coeffC2`,
  `Papers.arxiv_2402_00246.twoRegionTrajectory`,
  `Papers.arxiv_2402_00246.twoRegionTrajectoryAB`: equilibrium vector and closed-form state
  trajectory.
* `Papers.arxiv_2402_00246.lemma_solve_general_solution`,
  `Papers.arxiv_2402_00246.lemma_solve_tendsto_stationary`: existence, uniqueness, and
  asymptotic convergence of the closed-form ODE trajectory.
* `Papers.arxiv_2402_00246.IsEpsStationaryAt`,
  `Papers.arxiv_2402_00246.exists_stationary_mixing_time`: finite $\varepsilon$-stationary
  mixing time over step $\Delta t > 0$.
* `Papers.arxiv_2402_00246.diversitreeComparisonRates1`,
  `Papers.arxiv_2402_00246.diversitreeComparisonRates1_stationary`: numerical verification of the
  stationary state frequencies on the benchmark two-region rate set.

## Source correspondence

* `main.tex`, Section 2.7, Lemma 5 (`\label{lemma::solve}`,
  lines 788–864) and Appendix 8.4 (`\label{subsec::prooflemma5}`, lines 1315–1580):
  `twoRegionODEMatrix`, `twoRegionODEVector`, `reducedFreqDrift_twoRegion_eq_mulVec_add`,
  `lemma_solve_general_solution`, `eigenvalue2_lt_zero_iff`, `lemma_solve_tendsto_stationary`,
  `denomA_pos_and_stationary_third_of_reducedFreqDrift_zero`.
* `main.tex`, Section 2.8 (`\label{subsec::derivestationary-time}`,
  lines 868–884): `IsEpsStationaryAt`, `exists_stationary_mixing_time`.
* `main.tex`, Section 3.3 (`\label{subsec:comparing}`,
  lines 1166–1182): `diversitreeComparisonRates1`, `diversitreeComparisonRates1_stationary`.

## Formalization Notes

In Section 2.7 Lemma 5 and Appendix 8.4 (`\label{eq::stationary_proof}`,
lines 1517–1533) of `arXiv:2402.00246v1`, the equilibrium formula $\hat{\Pi}_{\{A\}} =
\mathrm{num}_A / \mathrm{denom}_A$ requires $\mathrm{denom}_A \neq 0$, and the limit
$e^{\lambda_2 t} \to 0$ as $t \to \infty$ requires $\lambda_2 < 0$, which under positive rates is
equivalent to $\mathrm{denom}_A > 0$. Positive symmetric rate parameters can satisfy
$\mathrm{denom}_A = 0$ with no equilibrium (`lemma_solve_counterexample_denomA_zero`) or
$\mathrm{denom}_A < 0$ with $\lambda_2 > 0$, $\hat{\Pi}_{\{A,B\}} < 0$, and divergent trajectories
(`lemma_solve_counterexample_denomA_neg`).
-/

public section

open Filter

namespace Papers.arxiv_2402_00246

section ClosedFormDefs

/-- Coefficient matrix $M \in \mathbb{R}^{2 \times 2}$ of the reduced two-region GeoSSE linear ODE
$\Pi' = M \Pi + r$ on $(\Pi_{\{A\}}, \Pi_{\{B\}})$. -/
def twoRegionODEMatrix (rates : GeoSSERates TwoRegion) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        -(rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)
      else
        -(rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)
    else
      if j = 0 then
        -(rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A)
      else
        -(rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A)

lemma twoRegionODEMatrix_def (rates : GeoSSERates TwoRegion) :
    twoRegionODEMatrix rates = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then
          -(rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)
        else
          -(rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)
      else
        if j = 0 then
          -(rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A)
        else
          -(rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by
  rfl

@[simp]
lemma twoRegionODEMatrix_apply (rates : GeoSSERates TwoRegion) (i j : Fin 2) :
    twoRegionODEMatrix rates i j =
      if i = 0 then
        if j = 0 then
          -(rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)
        else
          -(rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)
      else
        if j = 0 then
          -(rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A)
        else
          -(rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by
  rfl

/-- Constant affine drift vector $r \in \mathbb{R}^2$ of the reduced two-region GeoSSE ODE
$\Pi' = M \Pi + r$. -/
def twoRegionODEVector (rates : GeoSSERates TwoRegion) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B
    else
      rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A

lemma twoRegionODEVector_def (rates : GeoSSERates TwoRegion) :
    twoRegionODEVector rates = fun i ↦
      if i = 0 then
        rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B
      else
        rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A := by
  rfl

@[simp]
lemma twoRegionODEVector_apply (rates : GeoSSERates TwoRegion) (i : Fin 2) :
    twoRegionODEVector rates i =
      if i = 0 then
        rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B
      else
        rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A := by
  rfl

/-- Numerator $(w_A + b^A_B + e_B)(e_B + d_{BA} - w_B)$ of the endemic region-$A$ equilibrium
frequency $\hat{\Pi}_{\{A\}}$. -/
def numA (rates : GeoSSERates TwoRegion) : ℝ :=
  (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
    (rates.e .B + rates.d .B .A - rates.w .B)

lemma numA_def :
    numA = fun rates ↦
      (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
        (rates.e .B + rates.d .B .A - rates.w .B) := by
  rfl

@[simp]
lemma numA_apply (rates : GeoSSERates TwoRegion) :
    numA rates =
      (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
        (rates.e .B + rates.d .B .A - rates.w .B) := by
  rfl

/-- Common equilibrium denominator
$(e_A + d_{AB} + b^A_B + e_B)(e_B + d_{BA} + b^A_B + e_A) -
(w_B + b^A_B + e_A)(w_A + b^A_B + e_B)$ of the two-region GeoSSE ODE system. -/
def denomA (rates : GeoSSERates TwoRegion) : ℝ :=
  (rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
      (rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) -
    (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) *
      (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)

lemma denomA_def :
    denomA = fun rates ↦
      (rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
          (rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) -
        (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) *
          (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) := by
  rfl

@[simp]
lemma denomA_apply (rates : GeoSSERates TwoRegion) :
    denomA rates =
      (rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
          (rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) -
        (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) *
          (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) := by
  rfl

/-- First spectral discriminant component $R_1$ built from speciation and extinction rates in the
two-region GeoSSE model. -/
def discR1 (rates : GeoSSERates TwoRegion) : ℝ :=
  let bAB := rates.b {TwoRegion.A} {TwoRegion.B}
  4 * bAB ^ 2 +
    4 * (bAB * rates.e .A + bAB * rates.e .B + bAB * rates.w .A + bAB * rates.w .B) +
    4 * (rates.e .A * rates.e .B + rates.e .A * rates.w .A +
      rates.e .B * rates.w .B + rates.w .A * rates.w .B)

lemma discR1_def :
    discR1 = fun rates ↦
      let bAB := rates.b {TwoRegion.A} {TwoRegion.B}
      4 * bAB ^ 2 +
        4 * (bAB * rates.e .A + bAB * rates.e .B + bAB * rates.w .A + bAB * rates.w .B) +
        4 * (rates.e .A * rates.e .B + rates.e .A * rates.w .A +
          rates.e .B * rates.w .B + rates.w .A * rates.w .B) := by
  rfl

@[simp]
lemma discR1_apply (rates : GeoSSERates TwoRegion) :
    discR1 rates =
      4 * rates.b {TwoRegion.A} {TwoRegion.B} ^ 2 +
        4 * (rates.b {TwoRegion.A} {TwoRegion.B} * rates.e .A +
          rates.b {TwoRegion.A} {TwoRegion.B} * rates.e .B +
          rates.b {TwoRegion.A} {TwoRegion.B} * rates.w .A +
          rates.b {TwoRegion.A} {TwoRegion.B} * rates.w .B) +
        4 * (rates.e .A * rates.e .B + rates.e .A * rates.w .A +
          rates.e .B * rates.w .B + rates.w .A * rates.w .B) := by
  rfl

/-- Second spectral discriminant component $R_2 = -2 d_{AB} d_{BA} + (d_{AB}^2 + d_{BA}^2)$ built
from dispersal rates in the two-region GeoSSE model. -/
def discR2 (rates : GeoSSERates TwoRegion) : ℝ :=
  -2 * rates.d .A .B * rates.d .B .A + (rates.d .A .B ^ 2 + rates.d .B .A ^ 2)

lemma discR2_def :
    discR2 = fun rates ↦
      -2 * rates.d .A .B * rates.d .B .A + (rates.d .A .B ^ 2 + rates.d .B .A ^ 2) := by
  rfl

@[simp]
lemma discR2_apply (rates : GeoSSERates TwoRegion) :
    discR2 rates =
      -2 * rates.d .A .B * rates.d .B .A + (rates.d .A .B ^ 2 + rates.d .B .A ^ 2) := by
  rfl

/-- Square-root spectral discriminant $R = \sqrt{R_1 + R_2}$ of `twoRegionODEMatrix`. -/
noncomputable def discR (rates : GeoSSERates TwoRegion) : ℝ :=
  Real.sqrt (discR1 rates + discR2 rates)

lemma discR_def : discR = fun rates ↦ Real.sqrt (discR1 rates + discR2 rates) := by
  rfl

@[simp]
lemma discR_apply (rates : GeoSSERates TwoRegion) :
    discR rates = Real.sqrt (discR1 rates + discR2 rates) := by
  rfl

/-- Smaller eigenvalue $\lambda_1 = \frac{1}{2}(-2 b^A_B - d_{AB} - d_{BA} - 2 e_A - 2 e_B - R)$
of `twoRegionODEMatrix`. -/
noncomputable def eigenvalue1 (rates : GeoSSERates TwoRegion) : ℝ :=
  (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
    2 * rates.e .A - 2 * rates.e .B - discR rates)

lemma eigenvalue1_def :
    eigenvalue1 = fun rates ↦
      (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B - discR rates) := by
  rfl

@[simp]
lemma eigenvalue1_apply (rates : GeoSSERates TwoRegion) :
    eigenvalue1 rates =
      (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B - discR rates) := by
  rfl

/-- Larger eigenvalue $\lambda_2 = \frac{1}{2}(-2 b^A_B - d_{AB} - d_{BA} - 2 e_A - 2 e_B + R)$
of `twoRegionODEMatrix`. -/
noncomputable def eigenvalue2 (rates : GeoSSERates TwoRegion) : ℝ :=
  (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
    2 * rates.e .A - 2 * rates.e .B + discR rates)

lemma eigenvalue2_def :
    eigenvalue2 = fun rates ↦
      (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B + discR rates) := by
  rfl

@[simp]
lemma eigenvalue2_apply (rates : GeoSSERates TwoRegion) :
    eigenvalue2 rates =
      (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B + discR rates) := by
  rfl

/-- First eigenvector $\nu_1 \in \mathbb{R}^2$ of `twoRegionODEMatrix` associated with
`eigenvalue1`, normalized with second coordinate equal to $1$. -/
noncomputable def eigenvector1 (rates : GeoSSERates TwoRegion) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      -(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
        (-rates.d .A .B + rates.d .B .A - discR rates)
    else 1

lemma eigenvector1_def (rates : GeoSSERates TwoRegion) :
    eigenvector1 rates = fun i ↦
      if i = 0 then
        -(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
          (-rates.d .A .B + rates.d .B .A - discR rates)
      else 1 := by
  rfl

@[simp]
lemma eigenvector1_apply (rates : GeoSSERates TwoRegion) (i : Fin 2) :
    eigenvector1 rates i =
      if i = 0 then
        -(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
          (-rates.d .A .B + rates.d .B .A - discR rates)
      else 1 := by
  rfl

/-- Second eigenvector $\nu_2 \in \mathbb{R}^2$ of `twoRegionODEMatrix` associated with
`eigenvalue2`, normalized with second coordinate equal to $1$. -/
noncomputable def eigenvector2 (rates : GeoSSERates TwoRegion) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      -(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
        (-rates.d .A .B + rates.d .B .A + discR rates)
    else 1

lemma eigenvector2_def (rates : GeoSSERates TwoRegion) :
    eigenvector2 rates = fun i ↦
      if i = 0 then
        -(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
          (-rates.d .A .B + rates.d .B .A + discR rates)
      else 1 := by
  rfl

@[simp]
lemma eigenvector2_apply (rates : GeoSSERates TwoRegion) (i : Fin 2) :
    eigenvector2 rates i =
      if i = 0 then
        -(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
          (-rates.d .A .B + rates.d .B .A + discR rates)
      else 1 := by
  rfl

/-- Equilibrium frequency $\hat{\Pi}_{\{A\}} = \mathrm{num}_A / \mathrm{denom}_A$ of endemic state
$\{A\}$ in the two-region GeoSSE ODE system. -/
noncomputable def stationaryFreqA (rates : GeoSSERates TwoRegion) : ℝ :=
  numA rates / denomA rates

lemma stationaryFreqA_def : stationaryFreqA = fun rates ↦ numA rates / denomA rates := by
  rfl

@[simp]
lemma stationaryFreqA_apply (rates : GeoSSERates TwoRegion) :
    stationaryFreqA rates = numA rates / denomA rates := by
  rfl

/-- Equilibrium frequency $\hat{\Pi}_{\{B\}} =
1 - \frac{e_A + d_{AB} + b^A_B + e_B}{w_A + b^A_B + e_B} \frac{\mathrm{num}_A}{\mathrm{denom}_A}$
of endemic state $\{B\}$ in the two-region GeoSSE ODE system. -/
noncomputable def stationaryFreqB (rates : GeoSSERates TwoRegion) : ℝ :=
  1 - ((rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) /
      (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)) *
    (numA rates / denomA rates)

lemma stationaryFreqB_def :
    stationaryFreqB = fun rates ↦
      1 - ((rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) /
          (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)) *
        (numA rates / denomA rates) := by
  rfl

@[simp]
lemma stationaryFreqB_apply (rates : GeoSSERates TwoRegion) :
    stationaryFreqB rates =
      1 - ((rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) /
          (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B)) *
        (numA rates / denomA rates) := by
  rfl

/-- Equilibrium frequency $\hat{\Pi}_{\{A,B\}} = 1 - \hat{\Pi}_{\{A\}} - \hat{\Pi}_{\{B\}}$ of
widespread state $\{A, B\}$ in the two-region GeoSSE ODE system. -/
noncomputable def stationaryFreqAB (rates : GeoSSERates TwoRegion) : ℝ :=
  1 - stationaryFreqA rates - stationaryFreqB rates

lemma stationaryFreqAB_def :
    stationaryFreqAB = fun rates ↦ 1 - stationaryFreqA rates - stationaryFreqB rates := by
  rfl

@[simp]
lemma stationaryFreqAB_apply (rates : GeoSSERates TwoRegion) :
    stationaryFreqAB rates = 1 - stationaryFreqA rates - stationaryFreqB rates := by
  rfl

/-- Equilibrium vector $K = (\hat{\Pi}_{\{A\}}, \hat{\Pi}_{\{B\}}) \in \mathbb{R}^2$ of the reduced
two-region GeoSSE ODE system. -/
noncomputable def stationaryVec (rates : GeoSSERates TwoRegion) : Fin 2 → ℝ :=
  ![stationaryFreqA rates, stationaryFreqB rates]

lemma stationaryVec_def (rates : GeoSSERates TwoRegion) :
    stationaryVec rates = ![stationaryFreqA rates, stationaryFreqB rates] := by
  rfl

@[simp]
lemma stationaryVec_zero (rates : GeoSSERates TwoRegion) :
    stationaryVec rates 0 = stationaryFreqA rates := by
  rfl

@[simp]
lemma stationaryVec_one (rates : GeoSSERates TwoRegion) :
    stationaryVec rates 1 = stationaryFreqB rates := by
  rfl

/-- First eigenmode amplitude $C_1$ determined by initial endemic frequencies
$(\Pi_A^0, \Pi_B^0)$. -/
noncomputable def coeffC1 (rates : GeoSSERates TwoRegion) (piA0 piB0 : ℝ) : ℝ :=
  ((piA0 - stationaryFreqA rates) *
      (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B)) / discR rates -
    ((piB0 - stationaryFreqB rates) *
      (rates.d .A .B - rates.d .B .A - discR rates)) / (2 * discR rates)

lemma coeffC1_def (rates : GeoSSERates TwoRegion) :
    coeffC1 rates = fun piA0 piB0 ↦
      ((piA0 - stationaryFreqA rates) *
          (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B)) / discR rates -
        ((piB0 - stationaryFreqB rates) *
          (rates.d .A .B - rates.d .B .A - discR rates)) / (2 * discR rates) := by
  rfl

@[simp]
lemma coeffC1_apply (rates : GeoSSERates TwoRegion) (piA0 piB0 : ℝ) :
    coeffC1 rates piA0 piB0 =
      ((piA0 - stationaryFreqA rates) *
          (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B)) / discR rates -
        ((piB0 - stationaryFreqB rates) *
          (rates.d .A .B - rates.d .B .A - discR rates)) / (2 * discR rates) := by
  rfl

/-- Second eigenmode amplitude $C_2$ determined by initial endemic frequencies
$(\Pi_A^0, \Pi_B^0)$. -/
noncomputable def coeffC2 (rates : GeoSSERates TwoRegion) (piA0 piB0 : ℝ) : ℝ :=
  ((stationaryFreqA rates - piA0) *
      (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B)) / discR rates +
    (piB0 - stationaryFreqB rates) *
      (1 + (rates.d .A .B - rates.d .B .A - discR rates) / (2 * discR rates))

lemma coeffC2_def (rates : GeoSSERates TwoRegion) :
    coeffC2 rates = fun piA0 piB0 ↦
      ((stationaryFreqA rates - piA0) *
          (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B)) / discR rates +
        (piB0 - stationaryFreqB rates) *
          (1 + (rates.d .A .B - rates.d .B .A - discR rates) / (2 * discR rates)) := by
  rfl

@[simp]
lemma coeffC2_apply (rates : GeoSSERates TwoRegion) (piA0 piB0 : ℝ) :
    coeffC2 rates piA0 piB0 =
      ((stationaryFreqA rates - piA0) *
          (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B)) / discR rates +
        (piB0 - stationaryFreqB rates) *
          (1 + (rates.d .A .B - rates.d .B .A - discR rates) / (2 * discR rates)) := by
  rfl

/-- Closed-form endemic frequency trajectory
$\Pi(t) = C_1 \nu_1 e^{\lambda_1 t} + C_2 \nu_2 e^{\lambda_2 t} + K$ of the reduced two-region
GeoSSE ODE starting from $(\Pi_A^0, \Pi_B^0)$ at $t = 0$. -/
noncomputable def twoRegionTrajectory (rates : GeoSSERates TwoRegion) (piA0 piB0 t : ℝ) :
    Fin 2 → ℝ :=
  fun k ↦
    coeffC1 rates piA0 piB0 * eigenvector1 rates k * Real.exp (eigenvalue1 rates * t) +
      coeffC2 rates piA0 piB0 * eigenvector2 rates k * Real.exp (eigenvalue2 rates * t) +
      stationaryVec rates k

lemma twoRegionTrajectory_def (rates : GeoSSERates TwoRegion) (piA0 piB0 t : ℝ) :
    twoRegionTrajectory rates piA0 piB0 t = fun k ↦
      coeffC1 rates piA0 piB0 * eigenvector1 rates k * Real.exp (eigenvalue1 rates * t) +
        coeffC2 rates piA0 piB0 * eigenvector2 rates k * Real.exp (eigenvalue2 rates * t) +
        stationaryVec rates k := by
  rfl

@[simp]
lemma twoRegionTrajectory_apply (rates : GeoSSERates TwoRegion) (piA0 piB0 t : ℝ) (k : Fin 2) :
    twoRegionTrajectory rates piA0 piB0 t k =
      coeffC1 rates piA0 piB0 * eigenvector1 rates k * Real.exp (eigenvalue1 rates * t) +
        coeffC2 rates piA0 piB0 * eigenvector2 rates k * Real.exp (eigenvalue2 rates * t) +
        stationaryVec rates k := by
  rfl

/-- Widespread state frequency trajectory
$\Pi_{\{A,B\}}(t) = 1 - \Pi_{\{A\}}(t) - \Pi_{\{B\}}(t)$ recovered from conservation of total
frequency. -/
noncomputable def twoRegionTrajectoryAB (rates : GeoSSERates TwoRegion) (piA0 piB0 t : ℝ) : ℝ :=
  1 - twoRegionTrajectory rates piA0 piB0 t 0 - twoRegionTrajectory rates piA0 piB0 t 1

lemma twoRegionTrajectoryAB_def (rates : GeoSSERates TwoRegion) (piA0 piB0 : ℝ) :
    twoRegionTrajectoryAB rates piA0 piB0 = fun t ↦
      1 - twoRegionTrajectory rates piA0 piB0 t 0 - twoRegionTrajectory rates piA0 piB0 t 1 := by
  rfl

@[simp]
lemma twoRegionTrajectoryAB_apply (rates : GeoSSERates TwoRegion) (piA0 piB0 t : ℝ) :
    twoRegionTrajectoryAB rates piA0 piB0 t =
      1 - twoRegionTrajectory rates piA0 piB0 t 0 - twoRegionTrajectory rates piA0 piB0 t 1 := by
  rfl

end ClosedFormDefs

section DriftReduction

private lemma positivity_components {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    0 < rates.w .A ∧ 0 < rates.w .B ∧ 0 < rates.e .A ∧ 0 < rates.e .B ∧
      0 < rates.d .A .B ∧ 0 < rates.d .B .A ∧
      0 < rates.b {TwoRegion.A} {TwoRegion.B} := by
  rw [GeoSSERates.isPositive_iff] at hpos
  rcases hpos with ⟨hw, he, hd, hb⟩
  exact ⟨hw .A, hw .B, he .A, he .B, hd .A .B (by decide), hd .B .A (by decide),
    hb {.A} {.B} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) (by decide)⟩

/-- Explicit formula for the un-normalized frequency drift $\hat{\mu}_{\Pi_{\{A\}}}$ of endemic
range state $\{A\}$ in a two-region GeoSSE model. -/
theorem reducedFreqDrift_twoRegion_rangeA (rates : GeoSSERates TwoRegion)
    (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift rates freq rangeA =
      freq rangeA * (rates.w .A - rates.e .A - rates.d .A .B) +
        freq rangeAB * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) := by
  have hdispG : dispersalGainRate rates freq rangeA = 0 := by
    rw [dispersalGainRate_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hk : k.1 = TwoRegion.A := by simpa using k.2
    have hl := l.2
    simp [hk] at hl
  have hsdiffAB : ({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.A} =
      {TwoRegion.B} := by decide
  have hunivA : (Finset.univ : Finset TwoRegion) \ {TwoRegion.A} = {TwoRegion.B} := by decide
  simp only [reducedFreqDrift_apply, geosseGainRate_apply, geosseLossRate_apply, hdispG,
    withinSpecGainRate_apply, betweenSpecGainRate_apply, extinctionGainRate_apply,
    withinSpecLossRate_apply, dispersalLossRate_apply, betweenSpecLossRate_apply,
    extinctionLossRate_apply, sum_rangeState_twoRegion, rangeA_val, rangeB_val, rangeAB_val]
  have hss1 : ¬ (({TwoRegion.A} : Finset TwoRegion) ⊂ {TwoRegion.A}) := by decide
  have hss2 : ¬ (({TwoRegion.A} : Finset TwoRegion) ⊂ {TwoRegion.B}) := by decide
  have hss3 : ({TwoRegion.A} : Finset TwoRegion) ⊂ {TwoRegion.A, TwoRegion.B} := by decide
  have hss4 : ¬ (({TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.A}) := by decide
  have hss5 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.A}) := by decide
  have hc1 : ¬ (({TwoRegion.A} : Finset TwoRegion) ⊆ {TwoRegion.A} ∧
      (({TwoRegion.A} : Finset TwoRegion) \ {TwoRegion.A}).card = 1) := by decide
  have hc2 : ¬ (({TwoRegion.A} : Finset TwoRegion) ⊆ {TwoRegion.B} ∧
      (({TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.A}).card = 1) := by decide
  have hc3 : ({TwoRegion.A} : Finset TwoRegion) ⊆ {TwoRegion.A, TwoRegion.B} ∧
      (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.A}).card = 1 := by decide
  simp only [hss1, hss2, hss3, hss4, hss5, hc1, hc2, hc3, hsdiffAB, hunivA,
    Finset.card_singleton, and_self, ↓reduceIte, Finset.sum_singleton,
    Finset.sum_pair (by decide : TwoRegion.A ≠ TwoRegion.B), Finset.singleton_inj, reduceCtorEq]
  ring

/-- Explicit formula for the un-normalized frequency drift $\hat{\mu}_{\Pi_{\{B\}}}$ of endemic
range state $\{B\}$ in a symmetric two-region GeoSSE model. -/
theorem reducedFreqDrift_twoRegion_rangeB {rates : GeoSSERates TwoRegion}
    (hsym : rates.IsSymmetric) (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift rates freq rangeB =
      freq rangeB * (rates.w .B - rates.e .B - rates.d .B .A) +
        freq rangeAB * (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by
  have hbBA : rates.b {TwoRegion.B} {TwoRegion.A} = rates.b {TwoRegion.A} {TwoRegion.B} :=
    (GeoSSERates.isSymmetric_iff rates).mp hsym {TwoRegion.B} {TwoRegion.A}
  have hdispG : dispersalGainRate rates freq rangeB = 0 := by
    rw [dispersalGainRate_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hk : k.1 = TwoRegion.B := by simpa using k.2
    have hl := l.2
    simp [hk] at hl
  have hsdiffAB : ({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.B} =
      {TwoRegion.A} := by decide
  have hunivB : (Finset.univ : Finset TwoRegion) \ {TwoRegion.B} = {TwoRegion.A} := by decide
  simp only [reducedFreqDrift_apply, geosseGainRate_apply, geosseLossRate_apply, hdispG,
    withinSpecGainRate_apply, betweenSpecGainRate_apply, extinctionGainRate_apply,
    withinSpecLossRate_apply, dispersalLossRate_apply, betweenSpecLossRate_apply,
    extinctionLossRate_apply, sum_rangeState_twoRegion, rangeA_val, rangeB_val, rangeAB_val]
  have hss1 : ¬ (({TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.A}) := by decide
  have hss2 : ¬ (({TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.B}) := by decide
  have hss3 : ({TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.A, TwoRegion.B} := by decide
  have hss4 : ¬ (({TwoRegion.A} : Finset TwoRegion) ⊂ {TwoRegion.B}) := by decide
  have hss5 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.B}) := by decide
  have hc1 : ¬ (({TwoRegion.B} : Finset TwoRegion) ⊆ {TwoRegion.A} ∧
      (({TwoRegion.A} : Finset TwoRegion) \ {TwoRegion.B}).card = 1) := by decide
  have hc2 : ¬ (({TwoRegion.B} : Finset TwoRegion) ⊆ {TwoRegion.B} ∧
      (({TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.B}).card = 1) := by decide
  have hc3 : ({TwoRegion.B} : Finset TwoRegion) ⊆ {TwoRegion.A, TwoRegion.B} ∧
      (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.B}).card = 1 := by decide
  simp only [hss1, hss2, hss3, hss4, hss5, hc1, hc2, hc3, hsdiffAB, hunivB, hbBA,
    Finset.card_singleton, and_self, ↓reduceIte, Finset.sum_singleton,
    Finset.sum_pair (by decide : TwoRegion.A ≠ TwoRegion.B), Finset.singleton_inj, reduceCtorEq]
  ring

/-- Explicit formula for the un-normalized frequency drift $\hat{\mu}_{\Pi_{\{A,B\}}}$ of
widespread range state $\{A, B\}$ in a symmetric two-region GeoSSE model. -/
theorem reducedFreqDrift_twoRegion_rangeAB {rates : GeoSSERates TwoRegion}
    (hsym : rates.IsSymmetric) (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift rates freq rangeAB =
      (rates.d .A .B * freq rangeA + rates.d .B .A * freq rangeB) -
        freq rangeAB * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.e .B) := by
  have hbBA : rates.b {TwoRegion.B} {TwoRegion.A} = rates.b {TwoRegion.A} {TwoRegion.B} :=
    (GeoSSERates.isSymmetric_iff rates).mp hsym {TwoRegion.B} {TwoRegion.A}
  have hdispG : dispersalGainRate rates freq rangeAB =
      freq rangeA * rates.d .A .B + freq rangeB * rates.d .B .A := by
    rw [dispersalGainRate_apply]
    let kA : {x // x ∈ rangeAB.1} := ⟨.A, by simp⟩
    let kB : {x // x ∈ rangeAB.1} := ⟨.B, by simp⟩
    have hatt : rangeAB.1.attach = {kA, kB} := by
      ext ⟨x, hx⟩; cases x <;> simp [kA, kB]
    rw [hatt, Finset.sum_pair (by decide : kA ≠ kB)]
    let lB : {x // x ∈ rangeAB.1.erase kA.1} := ⟨.B, by simp [kA]⟩
    let lA : {x // x ∈ rangeAB.1.erase kB.1} := ⟨.A, by simp [kB]⟩
    have hattA : (rangeAB.1.erase kA.1).attach = {lB} := by
      ext ⟨x, hx⟩; cases x <;> simp [kA, lB] at hx ⊢
    have hattB : (rangeAB.1.erase kB.1).attach = {lA} := by
      ext ⟨x, hx⟩; cases x <;> simp [kB, lA] at hx ⊢
    rw [hattA, hattB, Finset.sum_singleton, Finset.sum_singleton]
    have hrA : (⟨rangeAB.1.erase lB.1,
        ⟨kA.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp lB.2).1.symm, kA.2⟩⟩⟩ :
        RangeState TwoRegion) = rangeA := by
      apply Subtype.ext; ext x; cases x <;> simp [lB]
    have hrB : (⟨rangeAB.1.erase lA.1,
        ⟨kB.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp lA.2).1.symm, kB.2⟩⟩⟩ :
        RangeState TwoRegion) = rangeB := by
      apply Subtype.ext; ext x; cases x <;> simp [lA]
    rw [hrA, hrB]
  have hsdiffA : ({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.A} =
      {TwoRegion.B} := by decide
  have hsdiffB : ({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.B} =
      {TwoRegion.A} := by decide
  have hunivAB : (Finset.univ : Finset TwoRegion) \ {TwoRegion.A, TwoRegion.B} = ∅ := by decide
  have hneA : ({TwoRegion.A} : Finset TwoRegion) ≠ {TwoRegion.A, TwoRegion.B} := by decide
  have hneB : ({TwoRegion.B} : Finset TwoRegion) ≠ {TwoRegion.A, TwoRegion.B} := by decide
  simp only [reducedFreqDrift_apply, geosseGainRate_apply, geosseLossRate_apply, hdispG,
    withinSpecGainRate_apply, betweenSpecGainRate_apply, extinctionGainRate_apply,
    withinSpecLossRate_apply, dispersalLossRate_apply, betweenSpecLossRate_apply,
    extinctionLossRate_apply, sum_rangeState_twoRegion, rangeA_val, rangeB_val, rangeAB_val]
  have hss1 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.A}) := by decide
  have hss2 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.B}) := by decide
  have hss3 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊂
      {TwoRegion.A, TwoRegion.B}) := by decide
  have hss4 : ({TwoRegion.A} : Finset TwoRegion) ⊂ {TwoRegion.A, TwoRegion.B} := by decide
  have hss5 : ({TwoRegion.B} : Finset TwoRegion) ⊂ {TwoRegion.A, TwoRegion.B} := by decide
  have hc1 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊆ {TwoRegion.A} ∧
      (({TwoRegion.A} : Finset TwoRegion) \ {TwoRegion.A, TwoRegion.B}).card = 1) := by decide
  have hc2 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊆ {TwoRegion.B} ∧
      (({TwoRegion.B} : Finset TwoRegion) \ {TwoRegion.A, TwoRegion.B}).card = 1) := by decide
  have hc3 : ¬ (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) ⊆ {TwoRegion.A, TwoRegion.B} ∧
      (({TwoRegion.A, TwoRegion.B} : Finset TwoRegion) \
        {TwoRegion.A, TwoRegion.B}).card = 1) := by decide
  simp only [hss1, hss2, hss3, hss4, hss5, hc1, hc2, hc3, hsdiffA, hsdiffB, hunivAB, hneA, hneB,
    hbBA, ↓reduceIte, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair (by decide : TwoRegion.A ≠ TwoRegion.B)]
  ring

/-- Exact net-diversification identity for the sum of the three un-normalized two-region frequency
drifts across $\{A\}$, $\{B\}$, and $\{A, B\}$. -/
theorem sum_reducedFreqDrift_twoRegion {rates : GeoSSERates TwoRegion}
    (hsym : rates.IsSymmetric) (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift rates freq rangeA + reducedFreqDrift rates freq rangeB +
        reducedFreqDrift rates freq rangeAB =
      freq rangeA * (rates.w .A - rates.e .A) + freq rangeB * (rates.w .B - rates.e .B) +
        freq rangeAB * (rates.w .A + rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B}) := by
  rw [reducedFreqDrift_twoRegion_rangeA, reducedFreqDrift_twoRegion_rangeB hsym,
    reducedFreqDrift_twoRegion_rangeAB hsym]
  ring

/-- Whenever $\Pi_{\{A\}} + \Pi_{\{B\}} + \Pi_{\{A,B\}} = 1$ in a symmetric two-region GeoSSE
model, the endemic drift vector $(\hat{\mu}_{\Pi_{\{A\}}}, \hat{\mu}_{\Pi_{\{B\}}})$ reduces to
$M \Pi + r$. -/
theorem reducedFreqDrift_twoRegion_eq_mulVec_add {rates : GeoSSERates TwoRegion}
    (hsym : rates.IsSymmetric) {freq : RangeState TwoRegion → ℝ}
    (hsum : freq rangeA + freq rangeB + freq rangeAB = 1) :
    ![reducedFreqDrift rates freq rangeA, reducedFreqDrift rates freq rangeB] =
      (twoRegionODEMatrix rates).mulVec ![freq rangeA, freq rangeB] +
        twoRegionODEVector rates := by
  have hAB : freq rangeAB = 1 - freq rangeA - freq rangeB := by linarith
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, twoRegionODEMatrix_apply, twoRegionODEVector_apply,
      ↓reduceIte, one_ne_zero, reducedFreqDrift_twoRegion_rangeA, hAB]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, twoRegionODEMatrix_apply, twoRegionODEVector_apply,
      ↓reduceIte, one_ne_zero, reducedFreqDrift_twoRegion_rangeB hsym, hAB]
    ring

end DriftReduction

section SpectralAndEquilibrium

/-- Factored product representation $R_1 = 4 (w_A + b^A_B + e_B)(w_B + b^A_B + e_A)$ of the first
discriminant component. -/
theorem discR1_eq_four_mul (rates : GeoSSERates TwoRegion) :
    discR1 rates =
      4 * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
        (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by
  rw [discR1_apply]; ring

/-- Square representation $R_2 = (d_{AB} - d_{BA})^2$ of the second discriminant component. -/
theorem discR2_eq_sq (rates : GeoSSERates TwoRegion) :
    discR2 rates = (rates.d .A .B - rates.d .B .A) ^ 2 := by
  rw [discR2_apply]; ring

/-- Under positive rates, the discriminant radicand $R_1 + R_2$ is strictly positive. -/
theorem discR1_add_discR2_pos {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    0 < discR1 rates + discR2 rates := by
  rcases positivity_components hpos with ⟨hwA, hwB, heA, heB, _, _, hbAB⟩
  rw [discR1_eq_four_mul, discR2_eq_sq]
  have h1 : 0 < 4 * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
      (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by positivity
  have h2 : 0 ≤ (rates.d .A .B - rates.d .B .A) ^ 2 := sq_nonneg _
  linarith

/-- Under positive rates, the square-root discriminant $R$ is strictly positive. -/
theorem discR_pos {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    0 < discR rates :=
  Real.sqrt_pos.mpr (discR1_add_discR2_pos hpos)

private lemma sq_discR {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    discR rates ^ 2 = discR1 rates + discR2 rates :=
  Real.sq_sqrt (discR1_add_discR2_pos hpos).le

/-- Under positive rates, the eigenvalues satisfy $\lambda_1 < \lambda_2$. -/
theorem eigenvalue1_lt_eigenvalue2 {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    eigenvalue1 rates < eigenvalue2 rates := by
  have hR := discR_pos hpos
  rw [eigenvalue1_apply, eigenvalue2_apply]
  linarith

/-- Under positive rates, the smaller eigenvalue $\lambda_1$ is strictly negative. -/
theorem eigenvalue1_lt_zero {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    eigenvalue1 rates < 0 := by
  rcases positivity_components hpos with ⟨_, _, heA, heB, hdAB, hdBA, hbAB⟩
  have hR := discR_pos hpos
  rw [eigenvalue1_apply]
  linarith

/-- Trace identity $\lambda_1 + \lambda_2 = \mathrm{tr}(M)$ for `twoRegionODEMatrix`. -/
theorem eigenvalue1_add_eigenvalue2 (rates : GeoSSERates TwoRegion) :
    eigenvalue1 rates + eigenvalue2 rates = Matrix.trace (twoRegionODEMatrix rates) := by
  rw [eigenvalue1_apply, eigenvalue2_apply, Matrix.trace_fin_two]
  simp only [Fin.isValue, twoRegionODEMatrix_apply, ↓reduceIte, one_ne_zero]
  ring

/-- Determinant identity $\mathrm{denom}_A = \det(M)$ for `twoRegionODEMatrix`. -/
theorem denomA_eq_det (rates : GeoSSERates TwoRegion) :
    denomA rates = Matrix.det (twoRegionODEMatrix rates) := by
  rw [denomA_apply, Matrix.det_fin_two]
  simp only [Fin.isValue, twoRegionODEMatrix_apply, ↓reduceIte, one_ne_zero]
  ring

/-- Under positive rates, $\lambda_1 \lambda_2 = \mathrm{denom}_A$. -/
theorem eigenvalue1_mul_eigenvalue2 {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    eigenvalue1 rates * eigenvalue2 rates = denomA rates := by
  have hsq := sq_discR hpos
  rw [eigenvalue1_apply, eigenvalue2_apply, denomA_apply]
  calc
    (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B - discR rates) *
      ((1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B + discR rates))
      = (1 / 4 : ℝ) * ((-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
          2 * rates.e .A - 2 * rates.e .B) ^ 2 - discR rates ^ 2) := by ring
    _ = (1 / 4 : ℝ) * ((-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
          2 * rates.e .A - 2 * rates.e .B) ^ 2 - (discR1 rates + discR2 rates)) := by rw [hsq]
    _ = _ := by rw [discR1_apply, discR2_apply]; ring

private lemma mulVec_eigenvector_sign {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    (twoRegionODEMatrix rates).mulVec
        ![-(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
            (-rates.d .A .B + rates.d .B .A + sgn * discR rates), 1] =
      ((1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B + sgn * discR rates)) •
        ![-(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
            (-rates.d .A .B + rates.d .B .A + sgn * discR rates), 1] := by
  rcases positivity_components hpos with ⟨_, hwB, heA, _, _, _, hbAB⟩
  have hS : rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B ≠ 0 := by linarith
  have hsq : discR rates ^ 2 =
      4 * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
        (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) +
        (rates.d .A .B - rates.d .B .A) ^ 2 := by
    rw [sq_discR hpos, discR1_eq_four_mul, discR2_eq_sq]
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, twoRegionODEMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
      one_ne_zero]
    field_simp [hS]
    linear_combination discR rates ^ 2 * hsgn + hsq
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, twoRegionODEMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
      one_ne_zero]
    field_simp [hS]
    ring

/-- Under positive rates, `eigenvector1` is a right eigenvector of `twoRegionODEMatrix` with
eigenvalue `eigenvalue1`. -/
theorem mulVec_eigenvector1 {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    (twoRegionODEMatrix rates).mulVec (eigenvector1 rates) =
      eigenvalue1 rates • eigenvector1 rates := by
  have heq : eigenvector1 rates =
      ![-(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
          (-rates.d .A .B + rates.d .B .A + (-1 : ℝ) * discR rates), 1] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [Fin.isValue, eigenvector1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, one_ne_zero]; ring
  have hlam : eigenvalue1 rates =
      (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B + (-1 : ℝ) * discR rates) := by
    rw [eigenvalue1_apply]; ring
  rw [heq, hlam]
  exact mulVec_eigenvector_sign hpos (-1) (by norm_num)

/-- Under positive rates, `eigenvector2` is a right eigenvector of `twoRegionODEMatrix` with
eigenvalue `eigenvalue2`. -/
theorem mulVec_eigenvector2 {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    (twoRegionODEMatrix rates).mulVec (eigenvector2 rates) =
      eigenvalue2 rates • eigenvector2 rates := by
  have heq : eigenvector2 rates =
      ![-(1 / (2 * (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B))) *
          (-rates.d .A .B + rates.d .B .A + (1 : ℝ) * discR rates), 1] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [eigenvector2_apply]
  have hlam : eigenvalue2 rates =
      (1 / 2 : ℝ) * (-2 * rates.b {TwoRegion.A} {TwoRegion.B} - rates.d .A .B - rates.d .B .A -
        2 * rates.e .A - 2 * rates.e .B + (1 : ℝ) * discR rates) := by
    rw [eigenvalue2_apply]; ring
  rw [heq, hlam]
  exact mulVec_eigenvector_sign hpos 1 (by norm_num)

/-- First-coordinate separation $\nu_{1,0} - \nu_{2,0} = R / (b^A_B + e_A + w_B)$ of the two
eigenvectors. -/
theorem eigenvector1_sub_eigenvector2_zero (rates : GeoSSERates TwoRegion) :
    eigenvector1 rates 0 - eigenvector2 rates 0 =
      discR rates / (rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B) := by
  by_cases hS : rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B = 0
  · simp [eigenvector1_apply, eigenvector2_apply, hS]
  · simp only [Fin.isValue, eigenvector1_apply, eigenvector2_apply, ↓reduceIte]
    field_simp [hS]
    ring

/-- Under positive rates, `(eigenvector1 rates, eigenvector2 rates)` are linearly independent, as
witnessed by $\nu_{1,0} - \nu_{2,0} \neq 0$. -/
theorem eigenvector1_sub_eigenvector2_zero_ne_zero {rates : GeoSSERates TwoRegion}
    (hpos : rates.IsPositive) :
    eigenvector1 rates 0 - eigenvector2 rates 0 ≠ 0 := by
  rcases positivity_components hpos with ⟨_, hwB, heA, _, _, _, hbAB⟩
  rw [eigenvector1_sub_eigenvector2_zero]
  exact div_ne_zero (discR_pos hpos).ne' (by linarith)

/-- Region-exchange symmetric quotient formula
$\hat{\Pi}_{\{B\}} = (w_B + b^A_B + e_A)(e_A + d_{AB} - w_A) / \mathrm{denom}_A$ under positive
rates and $\mathrm{denom}_A \neq 0$. -/
theorem stationaryFreqB_eq_div_denomA {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (hdenom : denomA rates ≠ 0) :
    stationaryFreqB rates =
      (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) *
        (rates.e .A + rates.d .A .B - rates.w .A) / denomA rates := by
  rcases positivity_components hpos with ⟨hwA, _, _, heB, _, _, hbAB⟩
  have hwAeB : rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B ≠ 0 := by linarith
  rw [stationaryFreqB_apply, numA_apply]
  field_simp [hwAeB, hdenom]
  rw [denomA_apply]
  ring

/-- Under positive rates and $\mathrm{denom}_A \neq 0$, `stationaryVec` is the unique equilibrium
solution of $M K + r = 0$. -/
theorem mulVec_stationaryVec_add_odeVector {rates : GeoSSERates TwoRegion}
    (hpos : rates.IsPositive) (hdenom : denomA rates ≠ 0) :
    (twoRegionODEMatrix rates).mulVec (stationaryVec rates) + twoRegionODEVector rates = 0 := by
  rcases positivity_components hpos with ⟨hwA, _, _, heB, _, _, hbAB⟩
  have hwAeB : rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B ≠ 0 := by linarith
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, twoRegionODEMatrix_apply, twoRegionODEVector_apply, stationaryVec_zero,
      stationaryVec_one, stationaryFreqA_apply, stationaryFreqB_apply, ↓reduceIte, one_ne_zero]
    field_simp [hwAeB]
    ring
  · simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, twoRegionODEMatrix_apply, twoRegionODEVector_apply, stationaryVec_zero,
      stationaryVec_one, stationaryFreqA_apply, stationaryFreqB_eq_div_denomA hpos hdenom,
      numA_apply, ↓reduceIte, one_ne_zero]
    field_simp [hdenom]
    rw [denomA_apply]
    ring

end SpectralAndEquilibrium

section TrajectoryAndStationarity

/-- At $t = 0$, `twoRegionTrajectory` evaluates to the prescribed initial endemic frequencies
$(\Pi_A^0, \Pi_B^0)$ under positive rates. -/
theorem twoRegionTrajectory_zero {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (piA0 piB0 : ℝ) :
    twoRegionTrajectory rates piA0 piB0 0 = ![piA0, piB0] := by
  rcases positivity_components hpos with ⟨_, hwB, heA, _, _, _, hbAB⟩
  have hS : rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A + rates.w .B ≠ 0 := by linarith
  have hR : discR rates ≠ 0 := (discR_pos hpos).ne'
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Fin.isValue, twoRegionTrajectory_apply, mul_zero, Real.exp_zero, mul_one,
      coeffC1_apply, coeffC2_apply, eigenvector1_apply, eigenvector2_apply, stationaryVec_zero,
      Matrix.cons_val_zero, ↓reduceIte]
    field_simp [hS, hR]
    ring
  · simp only [Fin.isValue, twoRegionTrajectory_apply, mul_zero, Real.exp_zero, mul_one,
      coeffC1_apply, coeffC2_apply, eigenvector1_apply, eigenvector2_apply, stationaryVec_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, one_ne_zero]
    field_simp [hR]
    ring

/-- Under positive rates, at $t = 0$ `twoRegionTrajectoryAB` evaluates to $\Pi_{AB}^0$ whenever
$\Pi_A^0 + \Pi_B^0 + \Pi_{AB}^0 = 1$. -/
theorem twoRegionTrajectoryAB_zero {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    {piA0 piB0 piAB0 : ℝ} (hsum : piA0 + piB0 + piAB0 = 1) :
    twoRegionTrajectoryAB rates piA0 piB0 0 = piAB0 := by
  rw [twoRegionTrajectoryAB_apply, twoRegionTrajectory_zero hpos]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Under positive rates and $\mathrm{denom}_A \neq 0$, `twoRegionTrajectory` satisfies the affine
linear ODE $\Pi'(t) = M \Pi(t) + r$ coordinatewise for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_twoRegionTrajectory {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (hdenom : denomA rates ≠ 0) (piA0 piB0 t : ℝ) (k : Fin 2) :
    HasDerivAt (fun s ↦ twoRegionTrajectory rates piA0 piB0 s k)
      (((twoRegionODEMatrix rates).mulVec (twoRegionTrajectory rates piA0 piB0 t) +
        twoRegionODEVector rates) k) t := by
  have heig1 := congrFun (mulVec_eigenvector1 hpos) k
  have heig2 := congrFun (mulVec_eigenvector2 hpos) k
  have heq := congrFun (mulVec_stationaryVec_add_odeVector hpos hdenom) k
  have hd1 : HasDerivAt (fun s ↦ Real.exp (eigenvalue1 rates * s))
      (Real.exp (eigenvalue1 rates * t) * eigenvalue1 rates) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (eigenvalue1 rates)).exp
  have hd2 : HasDerivAt (fun s ↦ Real.exp (eigenvalue2 rates * s))
      (Real.exp (eigenvalue2 rates * t) * eigenvalue2 rates) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (eigenvalue2 rates)).exp
  have hsum : HasDerivAt (fun s ↦ twoRegionTrajectory rates piA0 piB0 s k)
      (coeffC1 rates piA0 piB0 * eigenvector1 rates k *
          (Real.exp (eigenvalue1 rates * t) * eigenvalue1 rates) +
        coeffC2 rates piA0 piB0 * eigenvector2 rates k *
          (Real.exp (eigenvalue2 rates * t) * eigenvalue2 rates) + 0) t := by
    simpa only [twoRegionTrajectory_apply, Pi.add_def] using
      ((hd1.const_mul (coeffC1 rates piA0 piB0 * eigenvector1 rates k)).add
        (hd2.const_mul (coeffC2 rates piA0 piB0 * eigenvector2 rates k))).add
        (hasDerivAt_const t (stationaryVec rates k))
  refine hsum.congr_deriv ?_
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, twoRegionTrajectory_apply] at heig1 heig2 heq ⊢
  linear_combination
    -(coeffC1 rates piA0 piB0 * Real.exp (eigenvalue1 rates * t)) * heig1 -
      (coeffC2 rates piA0 piB0 * Real.exp (eigenvalue2 rates * t)) * heig2 - heq

private lemma eq_zero_of_hasDerivAt_const_mul {g : ℝ → ℝ} {lam : ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (lam * g t) t) : ∀ t, g t = 0 := by
  let φ : ℝ → ℝ := fun t ↦ g t * Real.exp (-lam * t)
  have hφ : ∀ t, HasDerivAt φ 0 t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (-lam * s))
        (Real.exp (-lam * t) * (-lam)) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (-lam)).exp
    convert (hderiv t).mul hexp using 1
    ring
  have hdiff : Differentiable ℝ φ := fun t ↦ (hφ t).differentiableAt
  have hzero : ∀ t, deriv φ t = 0 := fun t ↦ (hφ t).deriv
  intro t
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero hdiff hzero t 0
  simp only [φ, hg0, zero_mul] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero _)

private lemma left_eigenform_pair {M : Matrix (Fin 2) (Fin 2) ℝ} {u w : Fin 2 → ℝ} {lam mu : ℝ}
    (hu : M.mulVec u = lam • u) (hw : M.mulVec w = mu • w) (hu1 : u 1 = 1) (hw1 : w 1 = 1)
    (hne : u 0 - w 0 ≠ 0) (v : Fin 2 → ℝ) :
    (M.mulVec v) 0 - w 0 * (M.mulVec v) 1 = lam * (v 0 - w 0 * v 1) := by
  have hu0 := congrFun hu 0
  have hu1' := congrFun hu 1
  have hw0 := congrFun hw 0
  have hw1' := congrFun hw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply, smul_eq_mul,
    hu1, hw1, mul_one] at hu0 hu1' hw0 hw1' ⊢
  have hlin : (u 0 - w 0) * (((M 0 0 * v 0 + M 0 1 * v 1) - w 0 * (M 1 0 * v 0 + M 1 1 * v 1)) -
      lam * (v 0 - w 0 * v 1)) = 0 := by
    linear_combination
      (v 0 - w 0 * v 1) * (hu0 - w 0 * hu1') + (u 0 * v 1 - v 0) * (hw0 - w 0 * hw1')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hne)

/-- Existence, initial-value satisfaction, and global uniqueness of the closed-form solution
`twoRegionTrajectory` to the reduced two-region GeoSSE ODE $\Pi'(t) = M \Pi(t) + r$ under positive
rates and $\mathrm{denom}_A \neq 0$. -/
theorem lemma_solve_general_solution {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (hdenom : denomA rates ≠ 0) (piA0 piB0 : ℝ) :
    twoRegionTrajectory rates piA0 piB0 0 = ![piA0, piB0] ∧
      (∀ piAB0 : ℝ, piA0 + piB0 + piAB0 = 1 →
        twoRegionTrajectoryAB rates piA0 piB0 0 = piAB0) ∧
      (∀ t k, HasDerivAt (fun s ↦ twoRegionTrajectory rates piA0 piB0 s k)
        (((twoRegionODEMatrix rates).mulVec (twoRegionTrajectory rates piA0 piB0 t) +
          twoRegionODEVector rates) k) t) ∧
      (∀ Y : ℝ → Fin 2 → ℝ, Y 0 = ![piA0, piB0] →
        (∀ t k, HasDerivAt (fun s ↦ Y s k)
          (((twoRegionODEMatrix rates).mulVec (Y t) + twoRegionODEVector rates) k) t) →
        ∀ t, Y t = twoRegionTrajectory rates piA0 piB0 t) := by
  refine ⟨twoRegionTrajectory_zero hpos piA0 piB0,
    fun _ hsum ↦ twoRegionTrajectoryAB_zero hpos hsum,
    hasDerivAt_twoRegionTrajectory hpos hdenom piA0 piB0, ?_⟩
  intro Y hY0 hYderiv t
  let D : ℝ → Fin 2 → ℝ := fun s k ↦ Y s k - twoRegionTrajectory rates piA0 piB0 s k
  have hD0 : ∀ k, D 0 k = 0 := by
    intro k
    dsimp only [D]
    rw [hY0, twoRegionTrajectory_zero hpos piA0 piB0, sub_self]
  have hDderiv : ∀ s k, HasDerivAt (fun u ↦ D u k)
      (((twoRegionODEMatrix rates).mulVec (D s)) k) s := by
    intro s k
    convert (hYderiv s k).sub (hasDerivAt_twoRegionTrajectory hpos hdenom piA0 piB0 s k) using 1
    simp only [D, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hδ := eigenvector1_sub_eigenvector2_zero_ne_zero hpos
  have hg1 : ∀ s, D s 0 - eigenvector2 rates 0 * D s 1 = 0 := by
    refine eq_zero_of_hasDerivAt_const_mul (lam := eigenvalue1 rates) (by simp [hD0]) (fun s ↦ ?_)
    convert (hDderiv s 0).sub ((hDderiv s 1).const_mul (eigenvector2 rates 0)) using 1
    exact (left_eigenform_pair (mulVec_eigenvector1 hpos) (mulVec_eigenvector2 hpos)
      (by simp) (by simp) hδ (D s)).symm
  have hg2 : ∀ s, D s 0 - eigenvector1 rates 0 * D s 1 = 0 := by
    refine eq_zero_of_hasDerivAt_const_mul (lam := eigenvalue2 rates) (by simp [hD0]) (fun s ↦ ?_)
    convert (hDderiv s 0).sub ((hDderiv s 1).const_mul (eigenvector1 rates 0)) using 1
    exact (left_eigenform_pair (mulVec_eigenvector2 hpos) (mulVec_eigenvector1 hpos)
      (by simp) (by simp) (sub_ne_zero.mpr (sub_ne_zero.mp hδ).symm) (D s)).symm
  have hD1 : Y t 1 - twoRegionTrajectory rates piA0 piB0 t 1 = 0 := by
    have hsub : (eigenvector1 rates 0 - eigenvector2 rates 0) * D t 1 = 0 := by
      linear_combination hg1 t - hg2 t
    exact (mul_eq_zero.mp hsub).resolve_left hδ
  have hD0t : Y t 0 - twoRegionTrajectory rates piA0 piB0 t 0 = 0 := by
    have h : D t 0 = 0 := by linear_combination hg1 t + eigenvector2 rates 0 * hD1
    exact h
  exact funext (Fin.forall_fin_two.mpr ⟨sub_eq_zero.mp hD0t, sub_eq_zero.mp hD1⟩)

/-- Under positive rates, the larger eigenvalue $\lambda_2$ is strictly negative if and only if
$\mathrm{denom}_A > 0$. -/
theorem eigenvalue2_lt_zero_iff {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive) :
    eigenvalue2 rates < 0 ↔ 0 < denomA rates := by
  have h1 := eigenvalue1_lt_zero hpos
  rw [← eigenvalue1_mul_eigenvalue2 hpos]
  exact ⟨fun h2 ↦ mul_pos_of_neg_of_neg h1 h2, fun hmul ↦ by nlinarith⟩

private lemma tendsto_exp_neg_mul_atTop {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (nhds 0) := by
  have hpos : 0 < -lam := neg_pos.mpr hlam
  have htop : Tendsto (fun t : ℝ ↦ (-lam) * t) atTop atTop :=
    Tendsto.const_mul_atTop hpos tendsto_id
  have hbot : Tendsto (fun t : ℝ ↦ lam * t) atTop atBot := by
    simpa only [Function.comp_def, neg_mul, neg_neg] using tendsto_neg_atTop_atBot.comp htop
  exact Real.tendsto_exp_atBot.comp hbot

/-- Under positive rates and $\mathrm{denom}_A > 0$, all three closed-form state frequency
trajectories converge as $t \to \infty$ to $(\hat{\Pi}_{\{A\}}, \hat{\Pi}_{\{B\}},
\hat{\Pi}_{\{A,B\}})$ from every initial condition $(\Pi_A^0, \Pi_B^0)$. -/
theorem lemma_solve_tendsto_stationary {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (hdenom : 0 < denomA rates) (piA0 piB0 : ℝ) :
    Tendsto (fun t ↦ twoRegionTrajectory rates piA0 piB0 t 0) atTop
        (nhds (stationaryFreqA rates)) ∧
      Tendsto (fun t ↦ twoRegionTrajectory rates piA0 piB0 t 1) atTop
        (nhds (stationaryFreqB rates)) ∧
      Tendsto (fun t ↦ twoRegionTrajectoryAB rates piA0 piB0 t) atTop
        (nhds (stationaryFreqAB rates)) := by
  have h1 := tendsto_exp_neg_mul_atTop (eigenvalue1_lt_zero hpos)
  have h2 := tendsto_exp_neg_mul_atTop ((eigenvalue2_lt_zero_iff hpos).mpr hdenom)
  have htraj : ∀ k : Fin 2, Tendsto (fun t ↦ twoRegionTrajectory rates piA0 piB0 t k) atTop
      (nhds (stationaryVec rates k)) := by
    intro k
    have hc1 := h1.const_mul (coeffC1 rates piA0 piB0 * eigenvector1 rates k)
    have hc2 := h2.const_mul (coeffC2 rates piA0 piB0 * eigenvector2 rates k)
    simpa [twoRegionTrajectory_apply] using (hc1.add hc2).add tendsto_const_nhds
  have hA : Tendsto (fun t ↦ twoRegionTrajectory rates piA0 piB0 t 0) atTop
      (nhds (stationaryFreqA rates)) := by simpa using htraj 0
  have hB : Tendsto (fun t ↦ twoRegionTrajectory rates piA0 piB0 t 1) atTop
      (nhds (stationaryFreqB rates)) := by simpa using htraj 1
  refine ⟨hA, hB, ?_⟩
  have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hA).sub hB
  simpa only [twoRegionTrajectoryAB_apply, stationaryFreqAB_apply] using hsub

end TrajectoryAndStationarity

section CounterexamplesAndBridges

/-- Positive symmetric two-region rate parameters can have $\mathrm{denom}_A = 0$, $\lambda_2 = 0$,
and no equilibrium vector $K \in \mathbb{R}^2$ solving $M K + r = 0$. -/
theorem lemma_solve_counterexample_denomA_zero :
    let r0 := twoRegionRates 4 4 1 1 1 6 1
    r0.IsSymmetric ∧ r0.IsPositive ∧ denomA r0 = 0 ∧ eigenvalue2 r0 = 0 ∧
      ¬ ∃ K : Fin 2 → ℝ, (twoRegionODEMatrix r0).mulVec K + twoRegionODEVector r0 = 0 := by
  dsimp only
  set r0 := twoRegionRates 4 4 1 1 1 6 1
  have hsym : r0.IsSymmetric := twoRegionRates_isSymmetric _ _ _ _ _ _ _
  have hpos : r0.IsPositive := by rw [twoRegionRates_isPositive_iff]; norm_num
  have hdenom : denomA r0 = 0 := by simp [r0, denomA_apply]; norm_num
  have hrad : discR1 r0 + discR2 r0 = 13 ^ 2 := by
    rw [discR1_apply, discR2_apply]
    simp only [r0, twoRegionRates_b_A_B, twoRegionRates_e_A, twoRegionRates_e_B,
      twoRegionRates_w_A, twoRegionRates_w_B, twoRegionRates_d_A_B, twoRegionRates_d_B_A]
    norm_num
  have hR : discR r0 = 13 := by
    rw [discR_apply, hrad, Real.sqrt_sq (by norm_num)]
  have heig2 : eigenvalue2 r0 = 0 := by
    rw [eigenvalue2_apply, hR]
    simp only [r0, twoRegionRates_b_A_B, twoRegionRates_d_A_B, twoRegionRates_d_B_A,
      twoRegionRates_e_A, twoRegionRates_e_B]
    norm_num
  refine ⟨hsym, hpos, hdenom, heig2, ?_⟩
  rintro ⟨K, hK⟩
  have h0 := congrFun hK 0
  have h1 := congrFun hK 1
  simp only [r0, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, twoRegionODEMatrix_apply, twoRegionODEVector_apply, ↓reduceIte, one_ne_zero,
    twoRegionRates_e_A, twoRegionRates_e_B, twoRegionRates_w_A, twoRegionRates_w_B,
    twoRegionRates_d_A_B, twoRegionRates_d_B_A, twoRegionRates_b_A_B] at h0 h1
  linarith

/-- Positive symmetric two-region rate parameters can have $\mathrm{denom}_A < 0$,
$\lambda_2 > 0$, $\hat{\Pi}_{\{A,B\}} < 0$, and non-convergent trajectories from initial endemic
frequencies $(1/2, 1/4)$. -/
theorem lemma_solve_counterexample_denomA_neg :
    let rNeg := twoRegionRates 10 10 1 1 1 1 1
    rNeg.IsSymmetric ∧ rNeg.IsPositive ∧ denomA rNeg < 0 ∧ 0 < eigenvalue2 rNeg ∧
      stationaryFreqAB rNeg < 0 ∧
      ¬ Tendsto (fun t ↦ twoRegionTrajectory rNeg (1 / 2) (1 / 4) t 1) atTop
        (nhds (stationaryFreqB rNeg)) := by
  dsimp only
  set rNeg := twoRegionRates 10 10 1 1 1 1 1
  have hsym : rNeg.IsSymmetric := twoRegionRates_isSymmetric _ _ _ _ _ _ _
  have hpos : rNeg.IsPositive := by rw [twoRegionRates_isPositive_iff]; norm_num
  have hdenom : denomA rNeg < 0 := by simp [rNeg, denomA_apply]; norm_num
  have hrad : discR1 rNeg + discR2 rNeg = 24 ^ 2 := by
    rw [discR1_apply, discR2_apply]
    simp only [rNeg, twoRegionRates_b_A_B, twoRegionRates_e_A, twoRegionRates_e_B,
      twoRegionRates_w_A, twoRegionRates_w_B, twoRegionRates_d_A_B, twoRegionRates_d_B_A]
    norm_num
  have hR : discR rNeg = 24 := by
    rw [discR_apply, hrad, Real.sqrt_sq (by norm_num)]
  have heig1 : eigenvalue1 rNeg = -16 := by
    rw [eigenvalue1_apply, hR]; simp [rNeg]; norm_num
  have heig2 : eigenvalue2 rNeg = 8 := by
    rw [eigenvalue2_apply, hR]; simp [rNeg]; norm_num
  have hAB : stationaryFreqAB rNeg < 0 := by
    simp [rNeg, stationaryFreqAB_apply, stationaryFreqA_apply, stationaryFreqB_apply,
      numA_apply, denomA_apply]
    norm_num
  refine ⟨hsym, hpos, hdenom, by linarith, hAB, ?_⟩
  intro htend
  have hK2 : stationaryFreqB rNeg = 3 / 4 := by
    simp [rNeg, stationaryFreqB_apply, numA_apply, denomA_apply]; norm_num
  have hC1 : coeffC1 rNeg (1 / 2) (1 / 4) = -3 / 8 := by
    rw [coeffC1_apply, hR, hK2]; simp [rNeg, stationaryFreqA_apply, numA_apply, denomA_apply]
    norm_num
  have hC2 : coeffC2 rNeg (1 / 2) (1 / 4) = -1 / 8 := by
    rw [coeffC2_apply, hR, hK2]; simp [rNeg, stationaryFreqA_apply, numA_apply, denomA_apply]
    norm_num
  have he1 : Tendsto (fun t : ℝ ↦ (-3 / 8 : ℝ) * Real.exp (-16 * t)) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (by norm_num : (-16 : ℝ) < 0)).const_mul (-3 / 8 : ℝ)
  have htraj_eq : (fun t ↦ twoRegionTrajectory rNeg (1 / 2) (1 / 4) t 1) =
      fun t ↦ (-3 / 8 : ℝ) * Real.exp (-16 * t) + (-1 / 8 : ℝ) * Real.exp (8 * t) + 3 / 4 := by
    ext t
    rw [twoRegionTrajectory_apply, stationaryVec_one, eigenvector1_apply, eigenvector2_apply,
      hC1, hC2, heig1, heig2, hK2]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_one]
  rw [htraj_eq, hK2] at htend
  have hexp8 : Tendsto (fun t : ℝ ↦ Real.exp (8 * t)) atTop (nhds 0) := by
    have hsub := (htend.sub_const (3 / 4 : ℝ)).sub he1
    have hmul := hsub.const_mul (-8 : ℝ)
    convert hmul using 1
    · ext t; ring
    · norm_num
  have htop8 : Tendsto (fun t : ℝ ↦ Real.exp (8 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) tendsto_id)
  exact not_tendsto_nhds_of_tendsto_atTop htop8 0 hexp8

/-- Whenever the uniform vector $(1/3, 1/3, 1/3)$ has zero un-normalized drift across all three
range states under symmetric positive rates, $\mathrm{denom}_A$ factors positively as
$3 (w_A + b^A_B + e_B)(w_B + b^A_B + e_A) > 0$ and the stationary frequencies equal
$(1/3, 1/3, 1/3)$. -/
theorem denomA_pos_and_stationary_third_of_reducedFreqDrift_zero {rates : GeoSSERates TwoRegion}
    (hsym : rates.IsSymmetric) (hpos : rates.IsPositive)
    (hzero : ∀ i : RangeState TwoRegion, reducedFreqDrift rates (fun _ ↦ (1 / 3 : ℝ)) i = 0) :
    denomA rates =
        3 * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
          (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) ∧
      0 < denomA rates ∧
      stationaryFreqA rates = 1 / 3 ∧
      stationaryFreqB rates = 1 / 3 ∧
      stationaryFreqAB rates = 1 / 3 := by
  rcases positivity_components hpos with ⟨hwA, hwB, heA, heB, _, _, hbAB⟩
  have hA0 := hzero rangeA
  have hB0 := hzero rangeB
  rw [reducedFreqDrift_twoRegion_rangeA] at hA0
  rw [reducedFreqDrift_twoRegion_rangeB hsym] at hB0
  have hrelA : rates.e .A + rates.d .A .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B =
      2 * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) := by linarith
  have hrelB : rates.e .B + rates.d .B .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A =
      2 * (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by linarith
  have hnumB : rates.e .B + rates.d .B .A - rates.w .B =
      rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A := by linarith
  have hdenom_eq : denomA rates =
      3 * (rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B) *
        (rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A) := by
    rw [denomA_apply, hrelA, hrelB]; ring
  have hS1 : 0 < rates.w .A + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .B := by linarith
  have hS2 : 0 < rates.w .B + rates.b {TwoRegion.A} {TwoRegion.B} + rates.e .A := by linarith
  have hdenom_pos : 0 < denomA rates := by rw [hdenom_eq]; positivity
  have hstatA : stationaryFreqA rates = 1 / 3 := by
    rw [stationaryFreqA_apply, numA_apply, hnumB, hdenom_eq]
    field_simp [hS1.ne', hS2.ne']
  have hstatB : stationaryFreqB rates = 1 / 3 := by
    rw [stationaryFreqB_apply, ← stationaryFreqA_apply, hstatA, hrelA]
    field_simp [hS1.ne']
    ring
  have hstatAB : stationaryFreqAB rates = 1 / 3 := by
    rw [stationaryFreqAB_apply, hstatA, hstatB]; norm_num
  exact ⟨hdenom_eq, hdenom_pos, hstatA, hstatB, hstatAB⟩

/-- Stepwise $\varepsilon$-stationarity predicate $|f(t^*) - f(t^* - \Delta t)| < \varepsilon$ for
a scalar state-frequency trajectory $f$ over step size $\Delta t$ at time $t^*$. -/
def IsEpsStationaryAt (f : ℝ → ℝ) (dt eps tStar : ℝ) : Prop :=
  |f tStar - f (tStar - dt)| < eps

lemma isEpsStationaryAt_def (f : ℝ → ℝ) :
    IsEpsStationaryAt f = fun dt eps tStar ↦ |f tStar - f (tStar - dt)| < eps := by
  rfl

@[simp]
lemma isEpsStationaryAt_iff (f : ℝ → ℝ) (dt eps tStar : ℝ) :
    IsEpsStationaryAt f dt eps tStar ↔ |f tStar - f (tStar - dt)| < eps := by
  rfl

private lemma exists_threshold_of_tendsto {f : ℝ → ℝ} {L dt eps : ℝ}
    (htend : Tendsto f atTop (nhds L)) (hdt : 0 < dt) (heps : 0 < eps) :
    ∃ N : ℝ, ∀ t ≥ N + dt, IsEpsStationaryAt f dt eps t ∧ |f t - L| < eps := by
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (eps / 2) (half_pos heps)
  refine ⟨N, fun t ht ↦ ?_⟩
  have h1 : |f t - L| < eps / 2 := by
    simpa [Real.dist_eq] using hN t (by linarith)
  have h2 : |f (t - dt) - L| < eps / 2 := by
    simpa [Real.dist_eq] using hN (t - dt) (by linarith)
  refine ⟨?_, by linarith⟩
  rw [isEpsStationaryAt_iff]
  calc
    |f t - f (t - dt)| = |(f t - L) - (f (t - dt) - L)| := by ring_nf
    _ ≤ |f t - L| + |f (t - dt) - L| := abs_sub _ _
    _ < eps / 2 + eps / 2 := add_lt_add h1 h2
    _ = eps := add_halves eps

/-- Under positive rates and $\mathrm{denom}_A > 0$, for every initial state $(\Pi_A^0, \Pi_B^0)$,
every step $\Delta t > 0$, and every tolerance $\varepsilon > 0$, there exists a finite mixing time
$T^* > \Delta t$ beyond which all three state trajectories are simultaneously
$\varepsilon$-stationary and within $\varepsilon$ of their stationary limits. -/
theorem exists_stationary_mixing_time {rates : GeoSSERates TwoRegion} (hpos : rates.IsPositive)
    (hdenom : 0 < denomA rates) (piA0 piB0 : ℝ) {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps) :
    ∃ TStar : ℝ, dt < TStar ∧ ∀ t ≥ TStar,
      IsEpsStationaryAt (fun s ↦ twoRegionTrajectory rates piA0 piB0 s 0) dt eps t ∧
      IsEpsStationaryAt (fun s ↦ twoRegionTrajectory rates piA0 piB0 s 1) dt eps t ∧
      IsEpsStationaryAt (fun s ↦ twoRegionTrajectoryAB rates piA0 piB0 s) dt eps t ∧
      |twoRegionTrajectory rates piA0 piB0 t 0 - stationaryFreqA rates| < eps ∧
      |twoRegionTrajectory rates piA0 piB0 t 1 - stationaryFreqB rates| < eps ∧
      |twoRegionTrajectoryAB rates piA0 piB0 t - stationaryFreqAB rates| < eps := by
  obtain ⟨hA, hB, hAB⟩ := lemma_solve_tendsto_stationary hpos hdenom piA0 piB0
  obtain ⟨N0, hN0⟩ := exists_threshold_of_tendsto hA hdt heps
  obtain ⟨N1, hN1⟩ := exists_threshold_of_tendsto hB hdt heps
  obtain ⟨N2, hN2⟩ := exists_threshold_of_tendsto hAB hdt heps
  let M := max 1 (max N0 (max N1 N2))
  refine ⟨M + dt, ?_, fun t ht ↦ ?_⟩
  · have hM1 : 1 ≤ M := le_max_left _ _
    linarith
  · have hM0 : N0 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM1 : N1 ≤ M :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hM2 : N2 ≤ M :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    obtain ⟨hs0, hd0⟩ := hN0 t (by linarith)
    obtain ⟨hs1, hd1⟩ := hN1 t (by linarith)
    obtain ⟨hs2, hd2⟩ := hN2 t (by linarith)
    exact ⟨hs0, hs1, hs2, hd0, hd1, hd2⟩

/-- First benchmark two-region GeoSSE rate configuration
$(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B) =
(0.01, 0.02, 0.169, 0.008, 0.002, 0.178, 0.003)$ used for projection-matrix comparison. -/
noncomputable def diversitreeComparisonRates1 : GeoSSERates TwoRegion :=
  twoRegionRates (1 / 100) (2 / 100) (169 / 1000) (8 / 1000) (2 / 1000) (178 / 1000) (3 / 1000)

lemma diversitreeComparisonRates1_def :
    diversitreeComparisonRates1 =
      twoRegionRates (1 / 100) (2 / 100) (169 / 1000) (8 / 1000) (2 / 1000) (178 / 1000)
        (3 / 1000) := by
  rfl

/-- Positivity, stability ($\mathrm{denom}_A > 0$), and tight numerical enclosures
$(\hat{\Pi}_{\{A\}}, \hat{\Pi}_{\{B\}}, \hat{\Pi}_{\{A,B\}}) \approx (0.057, 0.506, 0.437)$ for
`diversitreeComparisonRates1`. -/
theorem diversitreeComparisonRates1_stationary :
    diversitreeComparisonRates1.IsPositive ∧
      0 < denomA diversitreeComparisonRates1 ∧
      56 / 1000 < stationaryFreqA diversitreeComparisonRates1 ∧
      stationaryFreqA diversitreeComparisonRates1 < 58 / 1000 ∧
      505 / 1000 < stationaryFreqB diversitreeComparisonRates1 ∧
      stationaryFreqB diversitreeComparisonRates1 < 507 / 1000 ∧
      436 / 1000 < stationaryFreqAB diversitreeComparisonRates1 ∧
      stationaryFreqAB diversitreeComparisonRates1 < 438 / 1000 := by
  rw [diversitreeComparisonRates1_def, twoRegionRates_isPositive_iff]
  simp only [denomA_apply, stationaryFreqAB_apply, stationaryFreqA_apply, stationaryFreqB_apply,
    numA_apply, twoRegionRates_w_A, twoRegionRates_w_B, twoRegionRates_e_A, twoRegionRates_e_B,
    twoRegionRates_d_A_B, twoRegionRates_d_B_A, twoRegionRates_b_A_B]
  norm_num

end CounterexamplesAndBridges

end Papers.arxiv_2402_00246
