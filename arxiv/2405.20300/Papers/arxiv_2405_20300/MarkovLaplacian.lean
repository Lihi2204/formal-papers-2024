module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, "Kemeny's constant and the
   Lemoine point of a simplex", arXiv:2405.20300, https://arxiv.org/abs/2405.20300. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import TauCeti.Data.Matrix.Mul

/-!
# Markov Chains, Kemeny's Constant, and the Commute-Time Simplex Embedding

This module formalizes the finite Markov chain preliminaries, Kemeny's constant, commute times,
reversible loop-free Laplacian matrices, Moore–Penrose pseudoinverse factorizations, and the
Euclidean simplex embedding of Karel Devriendt, *Kemeny's constant and the Lemoine point of a
simplex* (`arXiv:2405.20300`), together with the concrete three-state Markov chain example from the
introduction, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_20300.hittingTime`, `Papers.arxiv_2405_20300.commuteTime`:
  expected hitting times $h_{xy}$ and commute times $c_{xy} = h_{xy} + h_{yx}$ of a finite-state
  Markov chain, defined via path-space expectation on `markovChainLaw` and bridged to arbitrary
  measurable realizations via `ProbabilityTheory.HasLaw`.
* `Papers.arxiv_2405_20300.stationaryDist`: unique stationary distribution $\pi$ of a finite
  unichain / irreducible Markov chain, with uniqueness and aperiodic distribution convergence
  $\pi_0 P^n \to \pi$.
* `Papers.arxiv_2405_20300.kemenyConstantAt`, `Papers.arxiv_2405_20300.kemenyConstant`,
  `Papers.arxiv_2405_20300.kemenyConstantAt_eq_kemenyConstant`,
  `Papers.arxiv_2405_20300.kemenyConstant_eq_half_sum_commuteTime`: constancy of
  $K_x = \sum_y \pi(y) h_{xy}$ across starting states $x$ (both with and without aperiodicity) and
  the commute-time identity $K = \frac{1}{2}\sum_{x, y} \pi(x)\pi(y) c_{xy}$.
* `Papers.arxiv_2405_20300.IsLoopFree`, `Papers.arxiv_2405_20300.IsReversibleChain`,
  `Papers.arxiv_2405_20300.three_le_card_of_assumptions`: loop-freeness ($P_{xx} = 0$) and
  reversibility ($\pi(x) P_{xy} = \pi(y) P_{yx}$), together with $|\mathcal{X}| \ge 3$ under the
  standing Markov chain hypotheses.
* `Papers.arxiv_2405_20300.laplacianMatrix`, `Papers.arxiv_2405_20300.laplacianPinv`,
  `Papers.arxiv_2405_20300.laplacianFactorMatrix`,
  `Papers.arxiv_2405_20300.exists_laplacianPinv_factorization`: the random-walk graph Laplacian
  $L$, its Moore–Penrose pseudoinverse $L^\dagger$, quadratic form, positive semidefiniteness,
  one-dimensional constant kernel, inverse action on $\mathrm{span}(1)^\perp$, and full-rank
  affinely independent Gram factorization $L^\dagger = V^T V$ with $V 1 = 0$.
* `Papers.arxiv_2405_20300.laplacianMatrix_mulVec_hittingTime`,
  `Papers.arxiv_2405_20300.commuteTime_eq_laplacianPinv_diag_sub`,
  `Papers.arxiv_2405_20300.markovSimplexBasis`,
  `Papers.arxiv_2405_20300.exists_commuteTime_affineBasis`,
  `Papers.arxiv_2405_20300.exists_commuteTime_simplex`: Laplacian hitting-time equations
  $L h_x = \pi - \delta_x$, $L(h_x - h_y) = \delta_y - \delta_x$,
  $c_{xy} = L^\dagger_{xx} + L^\dagger_{yy} - 2 L^\dagger_{xy}$, and the $(|\mathcal{X}| - 1)$-
  dimensional Euclidean simplex whose squared edge lengths equal the commute times $c_{xy}$.
* `Papers.arxiv_2405_20300.exampleMatrix`,
  `Papers.arxiv_2405_20300.stationaryDist_exampleMatrix`,
  `Papers.arxiv_2405_20300.kemenyConstant_exampleMatrix`: the three-state reversible loop-free
  Markov chain with $\pi = (4/10, 3/10, 3/10)$, $c_{01} = c_{02} = 15/4$, $c_{12} = 5$, and
  $K = 27/20$.

## Source correspondence

* Section 1, Example 1.1 (`main.tex:116–123`): `exampleMatrix`, `isStochasticMatrix_exampleMatrix`,
  `isIrreducible_exampleMatrix`, `isAperiodic_exampleMatrix`, `isReversibleChain_exampleMatrix`,
  `isLoopFree_exampleMatrix`, `stationaryDist_exampleMatrix`, `commuteTime_exampleMatrix_01`,
  `commuteTime_exampleMatrix_02`, `commuteTime_exampleMatrix_12`, `kemenyConstant_exampleMatrix`.
* Section 2:
  * Primitivity and ergodic convergence (`main.tex:142`):
    `isIrreducible_and_isAperiodic_iff_exists_pow_pos`, `tendsto_vecMul_pow_stationaryDist`.
  * Hitting times and Kemeny's constant:
    `hittingTime`, `kemenyConstantAt`, `kemenyConstant`, `kemenyConstantAt_eq_kemenyConstant`,
    `kemenyConstantAt_eq`, `kemenyConstantAt_eq_kemenyConstant_of_isAperiodic`,
    `kemenyConstantAt_eq_of_isAperiodic`.
  * Commute-time formula:
    `commuteTime`, `kemenyConstant_eq_sum_stationaryDist_mul_kemenyConstantAt`,
    `kemenyConstant_eq_sum_hittingTime`, `kemenyConstant_eq_half_sum_commuteTime`.
  * Standing Markov chain assumptions:
    `IsLoopFree`, `IsReversibleChain`, `isReversibleMeasure_stationaryDist`,
    `isReversibleChain_iff_stationaryDist`, `three_le_card_of_assumptions`.
* Section 3:
  * Laplacian quadratic form and pseudoinverse
    factorization: `laplacianMatrix`,
    `dotProduct_laplacianMatrix_mulVec`, `posSemidef_laplacianMatrix`,
    `laplacianMatrix_mulVec_eq_zero_iff_const`, `laplacianPinv`,
    `laplacianMatrix_mulVec_laplacianPinv_of_sum_eq_zero`, `laplacianFactorMatrix`,
    `exists_laplacianPinv_factorization`.
  * Laplacian hitting-time equations and simplex embedding: `laplacianMatrix_mulVec_hittingTime`,
    `laplacianMatrix_mulVec_hittingTime_sub`, `commuteTime_eq_laplacianPinv_diag_sub`,
    `markovSimplexBasis`, `dist_markovSimplexBasis_sq`, `exists_commuteTime_affineBasis`,
    `exists_commuteTime_simplex`.

## Formalization Notes

* In the proof of Lemma 3.2 at `\label{eq: Laplacian quadratic form}` (`main.tex:188–190`,
  `arXiv:2405.20300`), symmetrizing $\sum_{x, y} f(x) L_{xy}(f(y) - f(x))$ over all ordered pairs
  $(x, y) \in \mathcal{X}^2$ introduces a factor of $\frac{1}{2}$, giving
  $f^T L f = -\frac{1}{2} \sum_{x, y \in \mathcal{X}} L_{xy} (f(x) - f(y))^2$ rather than
  $-\sum_{x, y \in \mathcal{X}} L_{xy} (f(x) - f(y))^2$; see `dotProduct_laplacianMatrix_mulVec`.
  Because $\frac{1}{2} > 0$, positive semidefiniteness of $L$, the constant-vector kernel
  characterization, and the statement of Lemma 3.2 are unaffected.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_20300

section LoopFree

variable {X : Type*}

/-- A transition matrix $P$ is **loop-free** if $P_{xx} = 0$ for every state $x \in \mathcal{X}$. -/
def IsLoopFree (P : Matrix X X ℝ) : Prop := ∀ x : X, P x x = 0

/-- Definitional equality for `IsLoopFree`. -/
theorem isLoopFree_def (P : Matrix X X ℝ) : IsLoopFree P = ∀ x : X, P x x = 0 := rfl

/-- Unfolding equivalence for `IsLoopFree`. -/
@[simp, grind =]
theorem isLoopFree_iff {P : Matrix X X ℝ} : IsLoopFree P ↔ ∀ x : X, P x x = 0 := Iff.rfl

end LoopFree

section MarkovChainsAndKemeny

variable {X : Type*} [Fintype X]

/-! ### Mean hitting times and commute times -/

/-- Expected hitting time $h_{xy}$ from state $x$ to state $y$ in the discrete-time Markov chain
with transition matrix $P$, defined via path-space expectation of the first entrance time into
$\{y\}$ on the discrete measurable space (and $0$ when $P$ is not row-stochastic). -/
noncomputable def hittingTime (P : Matrix X X ℝ) (x y : X) : ℝ :=
  @dite ℝ (ProbabilityTheory.IsStochasticMatrix P) (Classical.propDecidable _)
    (fun hP ↦
      let _ : DecidableEq X := Classical.decEq X
      let _ : MeasurableSpace X := ⊤
      have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
      ((Matrix.rowStochastic.toKernel hP.toRowStochastic).meanHittingTime x y).toReal)
    (fun _ ↦ 0)

/-- Definitional unfolding of `hittingTime` via `Kernel.meanHittingTime`. -/
theorem hittingTime_def (P : Matrix X X ℝ) (x y : X) :
    hittingTime P x y =
      @dite ℝ (ProbabilityTheory.IsStochasticMatrix P) (Classical.propDecidable _)
        (fun hP ↦
          let _ : DecidableEq X := Classical.decEq X
          let _ : MeasurableSpace X := ⊤
          have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
          ((Matrix.rowStochastic.toKernel hP.toRowStochastic).meanHittingTime x y).toReal)
        (fun _ ↦ 0) := rfl

/-- On any finite state space with measurable singletons, `hittingTime` coincides with the real
value of `Kernel.meanHittingTime` of the induced Markov kernel. -/
theorem hittingTime_eq_toKernel_meanHittingTime [m : MeasurableSpace X]
    [MeasurableSingletonClass X] [d : DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (x y : X) :
    hittingTime P x y =
      ((Matrix.rowStochastic.toKernel hP.toRowStochastic).meanHittingTime x y).toReal := by
  have hm : m = (⊤ : MeasurableSpace X) :=
    MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ s.toFinite.measurableSet⟩
  subst hm; have hd : d = Classical.decEq X := Subsingleton.elim _ _; subst hd
  rw [hittingTime_def, dite_eq_left hP]

/-- Process-level bridge: for any Markov chain realization `X_proc : ℕ → Ω → X` started at `x` with
transition matrix `P`, `hittingTime P x y` equals the expected first hitting time of `{y}`. -/
theorem hittingTime_eq_lintegral_hittingAfter {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X] [DecidableEq X] {μ : Measure Ω}
    {P : Matrix X X ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) (x y : X)
    {X_proc : ℕ → Ω → X}
    (hLaw : ProbabilityTheory.HasLaw (fun ω n ↦ X_proc n ω)
      (markovChainLaw (Measure.dirac x) (Matrix.rowStochastic.toKernel hP.toRowStochastic)) μ) :
    hittingTime P x y =
      (∫⁻ ω, ENat.toENNReal (hittingAfter X_proc {y} 0 ω) ∂μ).toReal := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  rw [hittingTime_eq_toKernel_meanHittingTime hP x y,
    hLaw.lintegral_hittingAfter_eq (measurableSet_singleton y),
    lintegral_dirac' x (κ.measurable_meanSetHittingTime (measurableSet_singleton y)),
    κ.meanSetHittingTime_singleton x y]

/-- The expected hitting time from any state to itself is zero: $h_{xx} = 0$. -/
@[simp, grind =]
theorem hittingTime_self (P : Matrix X X ℝ) (x : X) : hittingTime P x x = 0 := by
  classical
  by_cases hP : ProbabilityTheory.IsStochasticMatrix P
  · let _ : MeasurableSpace X := ⊤
    have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
    rw [hittingTime_eq_toKernel_meanHittingTime hP x x,
      (Matrix.rowStochastic.toKernel hP.toRowStochastic).meanHittingTime_self x,
      ENNReal.toReal_zero]
  · simp [hittingTime_def]

/-- Expected hitting times are nonnegative: $0 \le h_{xy}$. -/
theorem hittingTime_nonneg (P : Matrix X X ℝ) (x y : X) : 0 ≤ hittingTime P x y := by
  rw [hittingTime_def]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private theorem meanHittingTime_ne_top_of_isIrreducible [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x y : X) :
    (Matrix.rowStochastic.toKernel hP.toRowStochastic).meanHittingTime x y ≠ ⊤ := by
  have : Nonempty X := ⟨x⟩
  let hU : P.IsUnichain := hIrr.isUnichain hP
  exact (hU.toReal_meanHittingTime_eq_fundamentalMatrix x
    ((hIrr.uniqueClosedClass_eq_univ hU).symm ▸ Set.mem_univ y)).1

/-- For distinct states $x \ne y$ in an irreducible finite Markov chain, $1 \le h_{xy}$. -/
theorem one_le_hittingTime_of_ne {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) {x y : X}
    (hxy : x ≠ y) : 1 ≤ hittingTime P x y := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  rw [hittingTime_eq_toKernel_meanHittingTime hP x y]
  simpa using ENNReal.toReal_mono (meanHittingTime_ne_top_of_isIrreducible hP hIrr x y)
    ((Matrix.rowStochastic.toKernel hP.toRowStochastic).one_le_meanHittingTime_of_ne hxy)

/-- First-step recursion for hitting times: for $t \ne x$ in an irreducible finite Markov chain,
$h_{tx} = 1 + \sum_{z \in \mathcal{X}} P_{tz} h_{zx}$. -/
theorem hittingTime_eq_one_add_sum {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) {t x : X}
    (htx : t ≠ x) :
    hittingTime P t x = 1 + ∑ z : X, P t z * hittingTime P z x := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have hstep : κ.meanHittingTime t x = 1 + ∑ z : X, κ.meanHittingTime z x * (κ t) {z} := by
    rw [κ.meanHittingTime_def,
      κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton x)
        (Set.mem_singleton_iff.not.mpr htx), lintegral_fintype]
    congr 1; exact Finset.sum_congr rfl fun z _ ↦ by rw [κ.meanSetHittingTime_singleton]
  have hterm_ne_top : ∀ z : X, κ.meanHittingTime z x * (κ t) {z} ≠ ⊤ := fun z ↦
    ENNReal.mul_ne_top (meanHittingTime_ne_top_of_isIrreducible hP hIrr z x) (measure_ne_top _ _)
  rw [hittingTime_eq_toKernel_meanHittingTime hP t x]
  change (κ.meanHittingTime t x).toReal = _
  rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.sum_ne_top.mpr fun z _ ↦ hterm_ne_top z),
    ENNReal.toReal_one, ENNReal.toReal_sum fun z _ ↦ hterm_ne_top z]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hκz : ((κ t) {z}).toReal = P t z := by
    change ((Matrix.rowStochastic.toKernel hP.toRowStochastic t) {z}).toReal = P t z
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
      hP.coe_toRowStochastic_apply]
  rw [ENNReal.toReal_mul, hκz, mul_comm, hittingTime_eq_toKernel_meanHittingTime hP z x]

/-- Equivalent first-step recursion $h_{tx} = \sum_{z \in \mathcal{X}} P_{tz}(1 + h_{zx})$ for
$t \ne x$ in an irreducible finite Markov chain. -/
theorem hittingTime_eq_sum_one_add {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) {t x : X}
    (htx : t ≠ x) :
    hittingTime P t x = ∑ z : X, P t z * (1 + hittingTime P z x) := by
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hP.row_sum t]
  exact hittingTime_eq_one_add_sum hP hIrr htx

/-- Commute time $c_{xy} = h_{xy} + h_{yx}$ between states $x$ and $y$. -/
noncomputable def commuteTime (P : Matrix X X ℝ) (x y : X) : ℝ :=
  hittingTime P x y + hittingTime P y x

/-- Definitional unfolding of `commuteTime`. -/
theorem commuteTime_def (P : Matrix X X ℝ) (x y : X) :
    commuteTime P x y = hittingTime P x y + hittingTime P y x := rfl

/-- The commute time from any state to itself is zero: $c_{xx} = 0$. -/
@[simp, grind =]
theorem commuteTime_self (P : Matrix X X ℝ) (x : X) : commuteTime P x x = 0 := by
  simp [commuteTime_def]

/-- Commute time is symmetric: $c_{xy} = c_{yx}$. -/
theorem commuteTime_symm (P : Matrix X X ℝ) (x y : X) :
    commuteTime P x y = commuteTime P y x := by rw [commuteTime_def, commuteTime_def, add_comm]

/-- Commute times are nonnegative: $0 \le c_{xy}$. -/
theorem commuteTime_nonneg (P : Matrix X X ℝ) (x y : X) : 0 ≤ commuteTime P x y :=
  add_nonneg (hittingTime_nonneg P x y) (hittingTime_nonneg P y x)

/-- For distinct states $x \ne y$ in an irreducible finite Markov chain, $2 \le c_{xy}$. -/
theorem two_le_commuteTime_of_ne {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) {x y : X}
    (hxy : x ≠ y) : 2 ≤ commuteTime P x y := by
  rw [commuteTime_def]
  linarith [one_le_hittingTime_of_ne hP hIrr hxy, one_le_hittingTime_of_ne hP hIrr hxy.symm]

/-- For distinct states $x \ne y$ in an irreducible finite Markov chain, $0 < c_{xy}$. -/
theorem commuteTime_pos_of_ne {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) {x y : X}
    (hxy : x ≠ y) : 0 < commuteTime P x y :=
  lt_of_lt_of_le (by norm_num) (two_le_commuteTime_of_ne hP hIrr hxy)

/-! ### Stationary distribution and ergodic convergence -/

/-- Stationary probability distribution $\pi$ of a finite unichain transition matrix $P$ (and $0$
when $P$ is not unichain). -/
noncomputable def stationaryDist (P : Matrix X X ℝ) : X → ℝ :=
  let _ : DecidableEq X := Classical.decEq X
  @dite (X → ℝ) P.IsUnichain (Classical.propDecidable _) (fun hU ↦ hU.stationary) (fun _ ↦ 0)

/-- Definitional unfolding of `stationaryDist`. -/
theorem stationaryDist_def (P : Matrix X X ℝ) :
    stationaryDist P =
      let _ : DecidableEq X := Classical.decEq X
      @dite (X → ℝ) P.IsUnichain (Classical.propDecidable _)
        (fun hU ↦ hU.stationary) (fun _ ↦ 0) := rfl

/-- Identification of `stationaryDist P` with `Matrix.IsUnichain.stationary` for any unichain $P$.
-/
theorem stationaryDist_eq_unichain_stationary [d : DecidableEq X] {P : Matrix X X ℝ}
    (hU : P.IsUnichain) : stationaryDist P = hU.stationary := by
  have hd : d = Classical.decEq X := Subsingleton.elim _ _; subst hd
  rw [stationaryDist_def, dite_eq_left hU]

/-- Every coordinate of `stationaryDist P` is nonnegative. -/
theorem stationaryDist_nonneg (P : Matrix X X ℝ) (x : X) : 0 ≤ stationaryDist P x := by
  let _ : DecidableEq X := Classical.decEq X
  by_cases hU : P.IsUnichain
  · rw [stationaryDist_eq_unichain_stationary hU]; exact hU.isProbDist_stationary.nonneg x
  · have h0 : stationaryDist P = 0 := by rw [stationaryDist_def, dite_eq_right hU]
    simp [h0]

/-- On a nonempty finite state space, `stationaryDist P` of an irreducible row-stochastic matrix is
a probability distribution. -/
theorem isProbDist_stationaryDist [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ProbabilityTheory.IsProbDist (stationaryDist P) := by
  classical
  let hU : P.IsUnichain := hIrr.isUnichain hP
  rw [stationaryDist_eq_unichain_stationary hU]; exact hU.isProbDist_stationary

/-- For an irreducible row-stochastic matrix $P$, every state has strictly positive stationary
probability $\pi(x) > 0$. -/
theorem stationaryDist_pos {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x : X) :
    0 < stationaryDist P x := by
  classical
  have : Nonempty X := ⟨x⟩
  let hU : P.IsUnichain := hIrr.isUnichain hP
  rw [stationaryDist_eq_unichain_stationary hU, hU.stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ hU]
  exact Set.mem_univ x

/-- On a nonempty finite state space, the stationary probabilities of an irreducible row-stochastic
matrix sum to $1$. -/
theorem sum_stationaryDist [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∑ x : X, stationaryDist P x = 1 :=
  (isProbDist_stationaryDist hP hIrr).sum_eq_one

/-- `stationaryDist P` is stationary for an irreducible row-stochastic matrix $P$. -/
theorem isStationaryMeasure_stationaryDist [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ProbabilityTheory.IsStationaryMeasure P (stationaryDist P) := by
  classical
  let hU : P.IsUnichain := hIrr.isUnichain hP
  rw [stationaryDist_eq_unichain_stationary hU]; exact hU.isStationaryMeasure_stationary

/-- Left eigenvector stationarity equation $\pi P = \pi$ for `stationaryDist P`. -/
theorem stationaryDist_vecMul [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    stationaryDist P ᵥ* P = stationaryDist P :=
  (ProbabilityTheory.isStationaryMeasure_iff P _).mp (isStationaryMeasure_stationaryDist hP hIrr)

/-- Entrywise stationarity identity $\sum_x \pi(x) P_{xy} = \pi(y)$ for `stationaryDist P`. -/
theorem sum_stationaryDist_mul_apply [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (y : X) :
    ∑ x : X, stationaryDist P x * P x y = stationaryDist P y :=
  congrFun (stationaryDist_vecMul hP hIrr) y

/-- Uniqueness of the stationary probability distribution of an irreducible row-stochastic matrix.
-/
theorem eq_stationaryDist_of_isStationaryMeasure {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ}
    (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) :
    π = stationaryDist P := by
  classical
  have : Nonempty X := hπ_prob.nonempty
  let hU : P.IsUnichain := hIrr.isUnichain hP
  rw [stationaryDist_eq_unichain_stationary hU]; exact hU.eq_stationary hπ_prob hπ_stat

/-- A nonnegative matrix on a finite state space is irreducible and aperiodic if and only if there
exists $t_0 > 0$ such that for all $t \ge t_0$, every entry of $P^t$ is strictly positive. -/
theorem isIrreducible_and_isAperiodic_iff_exists_pow_pos [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ∀ x y : X, 0 ≤ P x y) :
    P.IsIrreducible ∧ P.IsAperiodic ↔
      ∃ t₀ > 0, ∀ t ≥ t₀, ∀ x y : X, 0 < (P ^ t) x y := by
  rw [← Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic]
  refine ⟨fun hPrim ↦ ?_, fun ⟨t₀, ht₀, hall⟩ ↦ ⟨hP, t₀, ht₀, hall t₀ le_rfl⟩⟩
  obtain ⟨t₀, ht₀, hpos⟩ := hPrim.exists_pos_pow
  exact ⟨t₀, ht₀, fun t ht x y ↦ Matrix.pow_apply_pos_of_le hPrim.nonneg ht₀ hpos ht x y⟩

/-- Ergodic convergence: for a finite irreducible aperiodic Markov chain and any initial probability
distribution $\pi_0$, the $n$-step state distribution $\pi_0 P^n$ converges to $\pi$. -/
theorem tendsto_vecMul_pow_stationaryDist [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {π₀ : X → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀) :
    Tendsto (fun n : ℕ ↦ π₀ ᵥ* (P ^ n)) atTop (𝓝 (stationaryDist P)) := by
  have : Nonempty X := hπ₀.nonempty
  let hU : P.IsUnichain := hIrr.isUnichain hP
  rw [stationaryDist_eq_unichain_stationary hU, tendsto_pi_nhds]; intro y
  have hsum := tendsto_finsetSum Finset.univ fun x _ ↦
    (tendsto_const_nhds (x := π₀ x)).mul (hU.tendsto_pow_of_isAperiodic hAp x y)
  simpa only [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hπ₀.sum_eq_one, one_mul] using hsum

/-! ### Kemeny's constant and commute-time representation -/

/-- Expected hitting time $K_x = \sum_{y \in \mathcal{X}} \pi(y) h_{xy}$ from a fixed starting state
$x$ to a target state sampled from the stationary distribution $\pi$. -/
noncomputable def kemenyConstantAt (P : Matrix X X ℝ) (x : X) : ℝ :=
  ∑ y : X, stationaryDist P y * hittingTime P x y

/-- Definitional unfolding of `kemenyConstantAt`. -/
theorem kemenyConstantAt_def (P : Matrix X X ℝ) (x : X) :
    kemenyConstantAt P x = ∑ y : X, stationaryDist P y * hittingTime P x y := rfl

/-- Kemeny's constant $K(P)$ of a finite Markov chain, defined via the trace of the deviation matrix
when $P$ is unichain (and $0$ otherwise). -/
noncomputable def kemenyConstant (P : Matrix X X ℝ) : ℝ :=
  let _ : DecidableEq X := Classical.decEq X
  @dite ℝ P.IsUnichain (Classical.propDecidable _) (fun hU ↦ hU.kemenyConstant) (fun _ ↦ 0)

/-- Definitional unfolding of `kemenyConstant`. -/
theorem kemenyConstant_def (P : Matrix X X ℝ) :
    kemenyConstant P =
      let _ : DecidableEq X := Classical.decEq X
      @dite ℝ P.IsUnichain (Classical.propDecidable _)
        (fun hU ↦ hU.kemenyConstant) (fun _ ↦ 0) := rfl

/-- Identification of `kemenyConstant P` with `Matrix.IsUnichain.kemenyConstant` for any unichain
$P$. -/
theorem kemenyConstant_eq_unichain_kemenyConstant [d : DecidableEq X] {P : Matrix X X ℝ}
    (hU : P.IsUnichain) : kemenyConstant P = hU.kemenyConstant := by
  have hd : d = Classical.decEq X := Subsingleton.elim _ _; subst hd
  rw [kemenyConstant_def, dite_eq_left hU]

/-- In any finite irreducible Markov chain (without requiring aperiodicity), $K_x = K(P)$ for every
starting state $x$. -/
theorem kemenyConstantAt_eq_kemenyConstant {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x : X) :
    kemenyConstantAt P x = kemenyConstant P := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have : Nonempty X := ⟨x⟩
  let hU : P.IsUnichain := hIrr.isUnichain hP
  rw [kemenyConstantAt_def, stationaryDist_eq_unichain_stationary hU,
    kemenyConstant_eq_unichain_kemenyConstant hU,
    ← hU.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible hIrr x]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [hittingTime_eq_toKernel_meanHittingTime hP x y, mul_comm]

/-- In any finite irreducible Markov chain, $K_{x_1} = K_{x_2}$ for all starting states $x_1, x_2$.
-/
theorem kemenyConstantAt_eq {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x₁ x₂ : X) :
    kemenyConstantAt P x₁ = kemenyConstantAt P x₂ := by
  rw [kemenyConstantAt_eq_kemenyConstant hP hIrr x₁,
    kemenyConstantAt_eq_kemenyConstant hP hIrr x₂]

/-- For a finite irreducible aperiodic Markov chain, the partial spectral sums
$\sum_{t < N} (\mathrm{tr}(P^t) - 1)$ converge to $K_x = K(P)$, proving directly from the
aperiodic Neumann series that $K_x$ equals `kemenyConstant P`. -/
theorem kemenyConstantAt_eq_kemenyConstant_of_isAperiodic [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (x : X) :
    kemenyConstantAt P x = kemenyConstant P := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have : Nonempty X := ⟨x⟩
  let hU : P.IsUnichain := hIrr.isUnichain hP
  have hS := hU.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
    (fun z _ ↦ (Matrix.isAperiodic_iff P).mp hAp z)
  let S : ℕ → Matrix X X ℝ := fun N ↦ ∑ t ∈ Finset.range N, (P ^ t - hU.stationaryMatrix)
  have hrow_zero (N : ℕ) : ∑ y : X, S N x y = 0 := by
    simp only [S, Matrix.sum_apply, Matrix.sub_apply, hU.stationaryMatrix_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Finset.sum_sub_distrib, (hP.pow t).row_sum x, hU.isProbDist_stationary.sum_eq_one, sub_self]
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ y : X, S N y y) atTop (𝓝 (kemenyConstant P)) := by
    rw [kemenyConstant_eq_unichain_kemenyConstant hU, hU.kemenyConstant_def]
    exact tendsto_finsetSum Finset.univ fun y _ ↦
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS y) y
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∑ y : X, (S N y y - S N x y)) atTop
      (𝓝 (kemenyConstantAt P x)) := by
    have hD : kemenyConstantAt P x =
        ∑ y : X, (hU.deviationMatrix y y - hU.deviationMatrix x y) := by
      rw [kemenyConstantAt_def, stationaryDist_eq_unichain_stationary hU]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy : y ∈ hU.uniqueClosedClass :=
        (hIrr.uniqueClosedClass_eq_univ hU).symm ▸ Set.mem_univ y
      rw [hittingTime_eq_toKernel_meanHittingTime hP x y,
        hU.toReal_meanHittingTime_eq_deviationMatrix x hy,
        mul_div_cancel₀ _ ((hU.stationary_pos_iff_mem_uniqueClosedClass y).mpr hy).ne']
    rw [hD]
    exact tendsto_finsetSum Finset.univ fun y _ ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS y) y).sub
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS x) y)
  have heq_seq : (fun N : ℕ ↦ ∑ y : X, (S N y y - S N x y)) = fun N : ℕ ↦ ∑ y : X, S N y y := by
    ext N; rw [Finset.sum_sub_distrib, hrow_zero N, sub_zero]
  exact tendsto_nhds_unique hlim_lhs (heq_seq ▸ hlim_rhs)

/-- In a finite irreducible aperiodic Markov chain, $K_{x_1} = K_{x_2}$ for all states $x_1, x_2$.
-/
theorem kemenyConstantAt_eq_of_isAperiodic [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (x₁ x₂ : X) :
    kemenyConstantAt P x₁ = kemenyConstantAt P x₂ := by
  rw [kemenyConstantAt_eq_kemenyConstant_of_isAperiodic hP hIrr hAp x₁,
    kemenyConstantAt_eq_kemenyConstant_of_isAperiodic hP hIrr hAp x₂]

/-- Averaging $K_x$ against the stationary distribution $\pi$ recovers Kemeny's constant:
$K = \sum_{x \in \mathcal{X}} \pi(x) K_x$. -/
theorem kemenyConstant_eq_sum_stationaryDist_mul_kemenyConstantAt [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    kemenyConstant P = ∑ x : X, stationaryDist P x * kemenyConstantAt P x := by
  simp_rw [kemenyConstantAt_eq_kemenyConstant hP hIrr, ← Finset.sum_mul,
    sum_stationaryDist hP hIrr, one_mul]

/-- Stationary double-sum formula $K = \sum_{x, y \in \mathcal{X}} \pi(x)\pi(y) h_{xy}$. -/
theorem kemenyConstant_eq_sum_hittingTime [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    kemenyConstant P =
      ∑ x : X, ∑ y : X, stationaryDist P x * stationaryDist P y * hittingTime P x y := by
  rw [kemenyConstant_eq_sum_stationaryDist_mul_kemenyConstantAt hP hIrr]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [kemenyConstantAt_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm

/-- Commute-time representation of Kemeny's constant:
$K = \frac{1}{2} \sum_{x, y \in \mathcal{X}} \pi(x)\pi(y) c_{xy}$. -/
theorem kemenyConstant_eq_half_sum_commuteTime [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    kemenyConstant P =
      (1 / 2 : ℝ) *
        ∑ x : X, ∑ y : X, stationaryDist P x * stationaryDist P y * commuteTime P x y := by
  have hK := kemenyConstant_eq_sum_hittingTime hP hIrr
  have hswap :
      (∑ x : X, ∑ y : X, stationaryDist P x * stationaryDist P y * hittingTime P y x) =
        ∑ x : X, ∑ y : X, stationaryDist P x * stationaryDist P y * hittingTime P x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [mul_comm (stationaryDist P y) (stationaryDist P x)]
  simp_rw [commuteTime_def, mul_add, Finset.sum_add_distrib]
  linarith [hK, hswap]

/-! ### Reversible Markov chain assumptions and cardinality lower bound -/

/-- A transition matrix $P$ defines a **reversible chain** if it admits a probability distribution
$\pi$ satisfying detailed balance $\pi(x) P_{xy} = \pi(y) P_{yx}$. -/
def IsReversibleChain (P : Matrix X X ℝ) : Prop :=
  ∃ π : X → ℝ, ProbabilityTheory.IsProbDist π ∧ ProbabilityTheory.IsReversibleMeasure P π

/-- Definitional equality for `IsReversibleChain`. -/
theorem isReversibleChain_def (P : Matrix X X ℝ) :
    IsReversibleChain P =
      ∃ π : X → ℝ, ProbabilityTheory.IsProbDist π ∧ ProbabilityTheory.IsReversibleMeasure P π := rfl

/-- Unfolding equivalence for `IsReversibleChain`. -/
@[simp, grind =]
theorem isReversibleChain_iff {P : Matrix X X ℝ} :
    IsReversibleChain P ↔
      ∃ π : X → ℝ, ProbabilityTheory.IsProbDist π ∧ ProbabilityTheory.IsReversibleMeasure P π :=
  Iff.rfl

/-- Any reversible Markov chain lives on a nonempty state space. -/
theorem nonempty_of_isReversibleChain {P : Matrix X X ℝ} (hRev : IsReversibleChain P) :
    Nonempty X := by obtain ⟨_, hπ, _⟩ := hRev; exact hπ.nonempty

/-- For an irreducible row-stochastic reversible chain, `stationaryDist P` satisfies detailed
balance $\pi(x) P_{xy} = \pi(y) P_{yx}$. -/
theorem isReversibleMeasure_stationaryDist {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) :
    ProbabilityTheory.IsReversibleMeasure P (stationaryDist P) := by
  obtain ⟨π, hπ_prob, hπ_rev⟩ := hRev
  rwa [← eq_stationaryDist_of_isStationaryMeasure hP hIrr hπ_prob (hπ_rev.isStationaryMeasure hP)]

/-- Detailed balance equation $\pi(x) P_{xy} = \pi(y) P_{yx}$ for `stationaryDist P`. -/
theorem stationaryDist_mul_apply_comm {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (x y : X) :
    stationaryDist P x * P x y = stationaryDist P y * P y x :=
  (ProbabilityTheory.isReversibleMeasure_iff P (stationaryDist P)).mp
    (isReversibleMeasure_stationaryDist hP hIrr hRev) x y

/-- On a nonempty state space, an irreducible row-stochastic matrix $P$ is reversible if and only if
`stationaryDist P` satisfies detailed balance. -/
theorem isReversibleChain_iff_stationaryDist [Nonempty X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsReversibleChain P ↔ ProbabilityTheory.IsReversibleMeasure P (stationaryDist P) :=
  ⟨isReversibleMeasure_stationaryDist hP hIrr,
    fun h ↦ ⟨stationaryDist P, isProbDist_stationaryDist hP hIrr, h⟩⟩

/-- Every finite aperiodic reversible loop-free Markov chain has at least three states
($|\mathcal{X}| \ge 3$): reversibility rules out $|\mathcal{X}| = 0$, loop-freeness rules out
$|\mathcal{X}| = 1$, and loop-freeness together with aperiodicity rules out $|\mathcal{X}| = 2$. -/
theorem three_le_card_of_assumptions [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    3 ≤ Fintype.card X := by
  have : Nonempty X := nonempty_of_isReversibleChain hRev
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : 1 ≤ Fintype.card X := Fintype.card_pos
  have hne1 : Fintype.card X ≠ 1 := by
    intro hc1
    have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsum : ∑ y : X, P x₀ y = 0 := by
      rw [Finset.sum_eq_single x₀ (fun y _ hne ↦ absurd (Subsingleton.elim y x₀) hne)
        (fun h ↦ absurd (Finset.mem_univ x₀) h)]
      exact hLoop x₀
    linarith [hP.row_sum x₀]
  have hne2 : Fintype.card X ≠ 2 := by
    intro hc2
    let e : X ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
    have huniq_ne : ∀ a b y : X, a ≠ y → b ≠ y → a = b := fun a b y hay hby ↦ by
      apply e.injective
      have hay' : (e a).1 ≠ (e y).1 := fun h ↦ e.injective.ne hay (Fin.ext h)
      have hby' : (e b).1 ≠ (e y).1 := fun h ↦ e.injective.ne hby (Fin.ext h)
      have := (e a).2; have := (e b).2; have := (e y).2
      exact Fin.ext (by omega)
    have hparity : ∀ (k : ℕ) (x y : X),
        ((Even k ∧ x ≠ y) ∨ (Odd k ∧ x = y)) → (P ^ k) x y = 0 := by
      intro k; induction k with
      | zero =>
        rintro x y (⟨_, hxy⟩ | ⟨hodd, _⟩) <;> [simp [hxy]; exact absurd hodd (by decide)]
      | succ k ih =>
        intro x y hcond
        rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hzy : z = y
        · subst hzy; rw [hLoop z, mul_zero]
        · rcases hcond with ⟨heven, hxy⟩ | ⟨hodd, rfl⟩
          · have hzx : x = z := huniq_ne x z y hxy hzy
            have hoddk : Odd k := by simpa [Nat.even_add_one] using heven
            rw [ih x z (Or.inr ⟨hoddk, hzx⟩), zero_mul]
          · have hevenk : Even k := by simpa [Nat.odd_add_one] using hodd
            rw [ih x z (Or.inl ⟨hevenk, Ne.symm hzy⟩), zero_mul]
    obtain ⟨N, hN⟩ := (Matrix.isAperiodic_iff P).mp hAp x₀
    linarith [hN (2 * N + 1) (by omega), hparity (2 * N + 1) x₀ x₀ (Or.inr ⟨⟨N, rfl⟩, rfl⟩)]
  omega

/-- Under the standing Markov chain assumptions, the simplex dimension $|\mathcal{X}| - 1$ is at
least $2$. -/
theorem two_le_card_sub_one_of_assumptions [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    2 ≤ Fintype.card X - 1 := by
  have := three_le_card_of_assumptions hP hAp hRev hLoop; omega

/-- Under the standing Markov chain assumptions, $(|\mathcal{X}| - 1) + 1 = |\mathcal{X}|$. -/
theorem card_sub_one_add_one [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    Fintype.card X - 1 + 1 = Fintype.card X := by
  have := three_le_card_of_assumptions hP hAp hRev hLoop; omega

end MarkovChainsAndKemeny

/-! ### Laplacian matrix, Moore–Penrose pseudoinverse, and simplex embedding -/

section SimplexFromMarkovChain

variable {X : Type*} [Fintype X]

/-- Laplacian matrix $L$ associated with a Markov chain $P$: diagonal entries $L_{xx} = \pi(x)$ and
off-diagonal entries $L_{xy} = -\pi(x) P_{xy}$ for $x \ne y$. -/
noncomputable def laplacianMatrix (P : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦
    @ite ℝ (x = y) (Classical.propDecidable _) (stationaryDist P x) (-(stationaryDist P x * P x y))

/-- Definitional unfolding of `laplacianMatrix`. -/
theorem laplacianMatrix_def (P : Matrix X X ℝ) :
    laplacianMatrix P =
      Matrix.of fun x y ↦
        @ite ℝ (x = y) (Classical.propDecidable _)
          (stationaryDist P x) (-(stationaryDist P x * P x y)) := rfl

/-- Diagonal entry of `laplacianMatrix`: $L_{xx} = \pi(x)$. -/
@[simp, grind =]
theorem laplacianMatrix_apply_self (P : Matrix X X ℝ) (x : X) :
    laplacianMatrix P x x = stationaryDist P x := by simp [laplacianMatrix_def]

/-- Off-diagonal entry of `laplacianMatrix`: $L_{xy} = -\pi(x) P_{xy}$ for $x \ne y$. -/
theorem laplacianMatrix_apply_of_ne (P : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    laplacianMatrix P x y = -(stationaryDist P x * P x y) := by simp [laplacianMatrix_def, hxy]

/-- Entrywise evaluation of `laplacianMatrix` with a `DecidableEq X` instance. -/
theorem laplacianMatrix_apply [DecidableEq X] (P : Matrix X X ℝ) (x y : X) :
    laplacianMatrix P x y =
      if x = y then stationaryDist P x else -(stationaryDist P x * P x y) := by
  by_cases hxy : x = y <;> [(subst hxy; simp); simp [hxy, laplacianMatrix_apply_of_ne P hxy]]

/-- For a loop-free transition matrix $P$, $L_{xy} = \delta_{xy}\pi(x) - \pi(x) P_{xy}$ for all
$x, y \in \mathcal{X}$. -/
theorem laplacianMatrix_apply_of_isLoopFree [DecidableEq X] {P : Matrix X X ℝ}
    (hLoop : IsLoopFree P) (x y : X) :
    laplacianMatrix P x y =
      (if x = y then stationaryDist P x else 0) - stationaryDist P x * P x y := by
  rw [laplacianMatrix_apply]; split_ifs with hxy <;> [(subst hxy; simp [hLoop x]); ring]

/-- For an irreducible reversible Markov chain, `laplacianMatrix P` is symmetric. -/
theorem isSymm_laplacianMatrix {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) :
    (laplacianMatrix P).IsSymm := by
  ext x y; rw [Matrix.transpose_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [laplacianMatrix_apply_of_ne P (Ne.symm hxy), laplacianMatrix_apply_of_ne P hxy,
      stationaryDist_mul_apply_comm hP hIrr hRev y x]

/-- For an irreducible reversible Markov chain, `laplacianMatrix P` is Hermitian. -/
theorem isHermitian_laplacianMatrix {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) :
    (laplacianMatrix P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_laplacianMatrix hP hIrr hRev)

/-- Every row of `laplacianMatrix P` sums to zero when $P$ is row-stochastic and loop-free. -/
theorem sum_laplacianMatrix_row {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hLoop : IsLoopFree P) (x : X) :
    ∑ y : X, laplacianMatrix P x y = 0 := by
  classical
  simp_rw [laplacianMatrix_apply_of_isLoopFree hLoop x]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, hP.row_sum x]; simp

/-- The constant all-ones vector lies in the right kernel of `laplacianMatrix P`: $L 1 = 0$. -/
theorem laplacianMatrix_mulVec_ones {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hLoop : IsLoopFree P) :
    laplacianMatrix P *ᵥ (1 : X → ℝ) = 0 := by
  ext x; simpa [Matrix.mulVec, dotProduct] using sum_laplacianMatrix_row hP hLoop x

/-- The constant all-ones vector lies in the left kernel of `laplacianMatrix P`: $1^T L = 0$. -/
theorem ones_vecMul_laplacianMatrix {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    (1 : X → ℝ) ᵥ* laplacianMatrix P = 0 := by
  rw [← Matrix.mulVec_transpose, (isSymm_laplacianMatrix hP hIrr hRev).eq,
    laplacianMatrix_mulVec_ones hP hLoop]

/-- Laplacian quadratic form identity:
$f^T L f = -\frac{1}{2} \sum_{x, y \in \mathcal{X}} L_{xy} (f(x) - f(y))^2$. -/
theorem dotProduct_laplacianMatrix_mulVec {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (f : X → ℝ) :
    f ⬝ᵥ (laplacianMatrix P *ᵥ f) =
      -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X, laplacianMatrix P x y * (f x - f y) ^ 2 := by
  have hcol (y : X) : ∑ x : X, laplacianMatrix P x y = 0 := by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun (ones_vecMul_laplacianMatrix hP hIrr hRev hLoop) y
  have hexp :
      (∑ x : X, ∑ y : X, laplacianMatrix P x y * (f x - f y) ^ 2) =
        (∑ x : X, f x ^ 2 * ∑ y : X, laplacianMatrix P x y) -
          2 * (f ⬝ᵥ (laplacianMatrix P *ᵥ f)) +
          ∑ y : X, f y ^ 2 * ∑ x : X, laplacianMatrix P x y := by
    have h1 :
        (∑ x : X, ∑ y : X, laplacianMatrix P x y * (f x - f y) ^ 2) =
          (∑ x : X, ∑ y : X, f x ^ 2 * laplacianMatrix P x y) -
            (∑ x : X, ∑ y : X, 2 * (f x * (laplacianMatrix P x y * f y))) +
            ∑ x : X, ∑ y : X, f y ^ 2 * laplacianMatrix P x y := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1]; congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      · simp_rw [← Finset.mul_sum]; rfl
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp]
  simp only [sum_laplacianMatrix_row hP hLoop, hcol, mul_zero, Finset.sum_const_zero, zero_sub,
    add_zero]; ring

/-- Transition-weight form of the Laplacian quadratic form:
$f^T L f = \frac{1}{2} \sum_{x, y \in \mathcal{X}} \pi(x) P_{xy} (f(x) - f(y))^2$. -/
theorem dotProduct_laplacianMatrix_mulVec_eq_sum_stationaryDist {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (f : X → ℝ) :
    f ⬝ᵥ (laplacianMatrix P *ᵥ f) =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, stationaryDist P x * P x y * (f x - f y) ^ 2 := by
  rw [dotProduct_laplacianMatrix_mulVec hP hIrr hRev hLoop f, neg_mul, ← neg_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y <;> [(subst hxy; simp); (rw [laplacianMatrix_apply_of_ne P hxy]; ring)]

/-- The Laplacian matrix $L$ of an irreducible reversible loop-free Markov chain is positive
semidefinite. -/
theorem posSemidef_laplacianMatrix {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    (laplacianMatrix P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_laplacianMatrix hP hIrr hRev) fun f ↦ ?_
  change f ⬝ᵥ (laplacianMatrix P *ᵥ f) ≥ 0
  rw [dotProduct_laplacianMatrix_mulVec_eq_sum_stationaryDist hP hIrr hRev hLoop f]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (stationaryDist_nonneg P x) (hP.nonneg x y)) (sq_nonneg _))

/-- Kernel characterization of `laplacianMatrix P`: for an irreducible reversible loop-free Markov
chain, $L f = 0$ if and only if $f$ is constant on $\mathcal{X}$. -/
theorem laplacianMatrix_mulVec_eq_zero_iff_const {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (f : X → ℝ) :
    laplacianMatrix P *ᵥ f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  refine ⟨fun hLf ↦ ?_, ?_⟩
  · classical
    have hquad :
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, stationaryDist P x * P x y * (f x - f y) ^ 2 = 0 := by
      rw [← dotProduct_laplacianMatrix_mulVec_eq_sum_stationaryDist hP hIrr hRev hLoop f, hLf,
        dotProduct_zero]
    have hsum0 : ∑ x : X, ∑ y : X, stationaryDist P x * P x y * (f x - f y) ^ 2 = 0 := by linarith
    have hnonneg_outer : ∀ x ∈ (Finset.univ : Finset X),
        0 ≤ ∑ y : X, stationaryDist P x * P x y * (f x - f y) ^ 2 :=
      fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg (stationaryDist_nonneg P x) (hP.nonneg x y)) (sq_nonneg _)
    have hedge : ∀ {x y : X}, 0 < P x y → f x = f y := fun {x y} hpos ↦ by
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hsum0 x (Finset.mem_univ x)
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (mul_nonneg (stationaryDist_nonneg P x) (hP.nonneg x z)) (sq_nonneg _)).mp
        hx0 y (Finset.mem_univ y)
      have hpos_wt : 0 < stationaryDist P x * P x y := mul_pos (stationaryDist_pos hP hIrr x) hpos
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy0).resolve_left hpos_wt.ne'))
    have hpath : ∀ (k : ℕ) {x y : X}, 0 < (P ^ k) x y → f x = f y := by
      intro k; induction k with
      | zero =>
        intro x y hpos; rw [pow_zero, Matrix.one_apply] at hpos
        by_contra hne; simp [show x ≠ y from fun h ↦ hne (congrArg f h)] at hpos
      | succ k ih =>
        intro x y hpos; rw [pow_succ, Matrix.mul_apply] at hpos
        obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg hP.nonneg k x z) (hP.nonneg z y)).mp hpos
        have h1 : 0 < (P ^ k) x z := by
          by_contra! hle; simp [le_antisymm hle (Matrix.pow_apply_nonneg hP.nonneg k x z)] at hz
        have h2 : 0 < P z y := by by_contra! hle; simp [le_antisymm hle (hP.nonneg z y)] at hz
        exact (ih h1).trans (hedge h2)
    obtain ⟨x₀⟩ := nonempty_of_isReversibleChain hRev
    refine ⟨f x₀, funext fun y ↦ ?_⟩
    obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).mp hIrr x₀ y
    exact (hpath k hk).symm
  · rintro ⟨c, rfl⟩
    have hc : (fun _ : X ↦ c) = c • (1 : X → ℝ) := by ext; simp
    rw [hc, Matrix.mulVec_smul, laplacianMatrix_mulVec_ones hP hLoop, smul_zero]

/-! ### Moore–Penrose pseudoinverse of the Laplacian -/

/-- Moore–Penrose pseudoinverse $L^\dagger$ of `laplacianMatrix P`. -/
noncomputable def laplacianPinv (P : Matrix X X ℝ) : Matrix X X ℝ := (laplacianMatrix P).pinv

/-- Definitional unfolding of `laplacianPinv`. -/
theorem laplacianPinv_def (P : Matrix X X ℝ) : laplacianPinv P = (laplacianMatrix P).pinv := rfl

/-- `laplacianPinv P` satisfies all four Moore–Penrose equations for `laplacianMatrix P`. -/
theorem isMoorePenroseInverse_laplacianPinv (P : Matrix X X ℝ) :
    Matrix.IsMoorePenroseInverse (laplacianMatrix P) (laplacianPinv P) :=
  Matrix.isMoorePenroseInverse_pinv (laplacianMatrix P)

/-- For an irreducible reversible Markov chain, `laplacianPinv P` is Hermitian. -/
theorem isHermitian_laplacianPinv {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) :
    (laplacianPinv P).IsHermitian := by
  rw [Matrix.IsHermitian, laplacianPinv_def, ← Matrix.pinv_conjTranspose,
    (isHermitian_laplacianMatrix hP hIrr hRev).eq]

/-- For an irreducible reversible Markov chain, `laplacianPinv P` is symmetric. -/
theorem isSymm_laplacianPinv {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) :
    (laplacianPinv P).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_laplacianPinv hP hIrr hRev)

/-- `laplacianMatrix P` and `laplacianPinv P` commute when $P$ is irreducible and reversible. -/
theorem commute_laplacianMatrix_laplacianPinv {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) :
    laplacianMatrix P * laplacianPinv P = laplacianPinv P * laplacianMatrix P := by
  calc laplacianMatrix P * laplacianPinv P
      = (laplacianMatrix P * laplacianPinv P)ᴴ :=
          (isMoorePenroseInverse_laplacianPinv P).2.2.1.eq.symm
    _ = (laplacianPinv P)ᴴ * (laplacianMatrix P)ᴴ := Matrix.conjTranspose_mul _ _
    _ = laplacianPinv P * laplacianMatrix P := by
        rw [(isHermitian_laplacianPinv hP hIrr hRev).eq,
          (isHermitian_laplacianMatrix hP hIrr hRev).eq]

/-- For an irreducible reversible loop-free Markov chain, `laplacianPinv P` is positive
semidefinite. -/
theorem posSemidef_laplacianPinv {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    (laplacianPinv P).PosSemidef := by
  have hpsd :=
    (posSemidef_laplacianMatrix hP hIrr hRev hLoop).conjTranspose_mul_mul_same (laplacianPinv P)
  rwa [(isHermitian_laplacianPinv hP hIrr hRev).eq, laplacianPinv_def,
    Matrix.pinv_mul_self_mul_pinv] at hpsd

/-- `laplacianPinv P` annihilates the constant all-ones vector: $L^\dagger 1 = 0$. -/
theorem laplacianPinv_mulVec_ones {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    laplacianPinv P *ᵥ (1 : X → ℝ) = 0 := by
  have heq : laplacianPinv P = (laplacianPinv P * laplacianPinv P) * laplacianMatrix P := by
    calc laplacianPinv P
        = laplacianPinv P * (laplacianMatrix P * laplacianPinv P) := by
            rw [← Matrix.mul_assoc, (isMoorePenroseInverse_laplacianPinv P).2.1]
      _ = (laplacianPinv P * laplacianPinv P) * laplacianMatrix P := by
            rw [commute_laplacianMatrix_laplacianPinv hP hIrr hRev, Matrix.mul_assoc]
  rw [heq, ← Matrix.mulVec_mulVec, laplacianMatrix_mulVec_ones hP hLoop, Matrix.mulVec_zero]

/-- On $\mathrm{span}(1)^\perp = \{u : \sum_x u(x) = 0\}$, `laplacianPinv P` is a right inverse of
`laplacianMatrix P`: $L (L^\dagger u) = u$. -/
theorem laplacianMatrix_mulVec_laplacianPinv_of_sum_eq_zero {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) {u : X → ℝ}
    (hu : ∑ x : X, u x = 0) :
    laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ u) = u := by
  let v : X → ℝ := u - laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ u)
  have hLv : laplacianMatrix P *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [commute_laplacianMatrix_laplacianPinv hP hIrr hRev, ← Matrix.mul_assoc,
      (isMoorePenroseInverse_laplacianPinv P).1, sub_self]
  obtain ⟨c, hc⟩ := (laplacianMatrix_mulVec_eq_zero_iff_const hP hIrr hRev hLoop v).mp hLv
  have hsum_L : ∑ x : X, (laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ u)) x = 0 := by
    have hdot : (1 : X → ℝ) ⬝ᵥ (laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ u)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ones_vecMul_laplacianMatrix hP hIrr hRev hLoop, zero_dotProduct]
    simpa [dotProduct] using hdot
  have hsum_v : ∑ x : X, v x = 0 := by
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, hu, hsum_L, sub_self]
  rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_v
  have : Nonempty X := nonempty_of_isReversibleChain hRev
  have hc0 : c = 0 :=
    (mul_eq_zero.mp hsum_v).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hv0 : v = 0 := by rw [hc, hc0]; rfl
  exact (sub_eq_zero.mp hv0).symm

/-- On $\mathrm{span}(1)^\perp = \{u : \sum_x u(x) = 0\}$, `laplacianPinv P` is a left inverse of
`laplacianMatrix P`: $L^\dagger (L u) = u$. -/
theorem laplacianPinv_mulVec_laplacianMatrix_of_sum_eq_zero {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) {u : X → ℝ}
    (hu : ∑ x : X, u x = 0) :
    laplacianPinv P *ᵥ (laplacianMatrix P *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, ← commute_laplacianMatrix_laplacianPinv hP hIrr hRev,
    ← Matrix.mulVec_mulVec]
  exact laplacianMatrix_mulVec_laplacianPinv_of_sum_eq_zero hP hIrr hRev hLoop hu

/-! ### Spectral Gram factorization of `laplacianPinv` -/

/-- Canonical $(|\mathcal{X}| - 1) \times |\mathcal{X}|$ spectral factor matrix $V$ satisfying
$L^\dagger = V^T V$, constructed from the first $|\mathcal{X}| - 1$ orthonormal eigenvectors and
reciprocal square-root eigenvalues of `laplacianMatrix P`. -/
noncomputable def laplacianFactorMatrix (P : Matrix X X ℝ) :
    Matrix (Fin (Fintype.card X - 1)) X ℝ :=
  let _ : DecidableEq X := Classical.decEq X
  @dite (Matrix (Fin (Fintype.card X - 1)) X ℝ) (laplacianMatrix P).IsHermitian
    (Classical.propDecidable _)
    (fun hH ↦
      let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
      Matrix.of fun (i : Fin (Fintype.card X - 1)) (x : X) ↦
        let idx : Fin (Fintype.card X) :=
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩
        (√(hH.eigenvalues (e idx)))⁻¹ * (hH.eigenvectorBasis (e idx)) x)
    (fun _ ↦ 0)

/-- Definitional unfolding of `laplacianFactorMatrix`. -/
theorem laplacianFactorMatrix_def (P : Matrix X X ℝ) :
    laplacianFactorMatrix P =
      let _ : DecidableEq X := Classical.decEq X
      @dite (Matrix (Fin (Fintype.card X - 1)) X ℝ) (laplacianMatrix P).IsHermitian
        (Classical.propDecidable _)
        (fun hH ↦
          let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
          Matrix.of fun (i : Fin (Fintype.card X - 1)) (x : X) ↦
            let idx : Fin (Fintype.card X) :=
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩
            (√(hH.eigenvalues (e idx)))⁻¹ * (hH.eigenvectorBasis (e idx)) x)
        (fun _ ↦ 0) := rfl

/-- `laplacianFactorMatrix P` annihilates the all-ones vector: $V 1 = 0$. -/
theorem laplacianFactorMatrix_mulVec_ones {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    laplacianFactorMatrix P *ᵥ (1 : X → ℝ) = 0 := by
  classical
  have hH := isHermitian_laplacianMatrix hP hIrr hRev
  have hV : laplacianFactorMatrix P =
      let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
      Matrix.of fun (i : Fin (Fintype.card X - 1)) (x : X) ↦
        let idx : Fin (Fintype.card X) :=
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩
        (√(hH.eigenvalues (e idx)))⁻¹ * (hH.eigenvectorBasis (e idx)) x := by
    rw [laplacianFactorMatrix_def]; exact dite_eq_left hH
  rw [hV]; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, ← Finset.mul_sum]
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j : X := e ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩
  change (√(hH.eigenvalues j))⁻¹ * ∑ x : X, (hH.eigenvectorBasis j) x = 0
  by_cases heig0 : hH.eigenvalues j = 0
  · simp [heig0]
  · have hdot : (1 : X → ℝ) ⬝ᵥ (laplacianMatrix P *ᵥ ⇑(hH.eigenvectorBasis j)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ones_vecMul_laplacianMatrix hP hIrr hRev hLoop, zero_dotProduct]
    rw [hH.mulVec_eigenvectorBasis j] at hdot
    have hsum : (hH.eigenvalues j) * ∑ x : X, (hH.eigenvectorBasis j) x = 0 := by
      simpa [dotProduct, Finset.mul_sum] using hdot
    rw [(mul_eq_zero.mp hsum).resolve_left heig0, mul_zero]

/-- Spectral Gram factorization `laplacianPinv P = Vᵀ * V` for `V = laplacianFactorMatrix P`. -/
theorem laplacianFactorMatrix_transpose_mul_self [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    laplacianPinv P = (laplacianFactorMatrix P)ᵀ * laplacianFactorMatrix P := by
  have hcard : Fintype.card X - 1 + 1 = Fintype.card X :=
    card_sub_one_add_one hP hAp hRev hLoop
  have hpos_card : 0 < Fintype.card X := by omega
  let _ : DecidableEq X := Classical.decEq X
  let hH : (laplacianMatrix P).IsHermitian := isHermitian_laplacianMatrix hP hIrr hRev
  let hPSD : (laplacianMatrix P).PosSemidef := posSemidef_laplacianMatrix hP hIrr hRev hLoop
  let U : Matrix X X ℝ := (hH.eigenvectorUnitary : Matrix X X ℝ)
  have hUt_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : laplacianMatrix P = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let D : Matrix X X ℝ := Matrix.diagonal hH.eigenvalues
  let Dinv : Matrix X X ℝ := Matrix.diagonal fun j ↦ (hH.eigenvalues j)⁻¹
  let G : Matrix X X ℝ := U * Dinv * Uᵀ
  have hDDinv : D * Dinv = Matrix.diagonal fun j ↦ hH.eigenvalues j * (hH.eigenvalues j)⁻¹ :=
    Matrix.diagonal_mul_diagonal _ _
  have hDinvD : Dinv * D = Matrix.diagonal fun j ↦ (hH.eigenvalues j)⁻¹ * hH.eigenvalues j :=
    Matrix.diagonal_mul_diagonal _ _
  have hLG : laplacianMatrix P * G = U * (D * Dinv) * Uᵀ := by
    calc laplacianMatrix P * G = (U * D * Uᵀ) * (U * Dinv * Uᵀ) := by rw [hspec]
      _ = U * D * (Uᵀ * U) * Dinv * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᵀ := by rw [hUt_mul, Matrix.mul_one, Matrix.mul_assoc U D Dinv]
  have hGL : G * laplacianMatrix P = U * (Dinv * D) * Uᵀ := by
    calc G * laplacianMatrix P = (U * Dinv * Uᵀ) * (U * D * Uᵀ) := by rw [hspec]
      _ = U * Dinv * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Dinv * D) * Uᵀ := by rw [hUt_mul, Matrix.mul_one, Matrix.mul_assoc U Dinv D]
  have hpinv_G : laplacianPinv P = G := by
    rw [laplacianPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse,
      Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc laplacianMatrix P * G * laplacianMatrix P
          = (U * (D * Dinv) * Uᵀ) * (U * D * Uᵀ) := by rw [hLG, hspec]
        _ = U * (D * Dinv) * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (D * Dinv * D) * Uᵀ := by rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = laplacianMatrix P := by
            have h1 : D * Dinv * D = D := by
              rw [hDDinv, Matrix.diagonal_mul_diagonal]
              exact congrArg Matrix.diagonal (funext fun j ↦ mul_inv_mul_cancel _)
            rw [h1, ← hspec]
    · calc G * laplacianMatrix P * G = (U * (Dinv * D) * Uᵀ) * (U * Dinv * Uᵀ) := by rw [hGL]
        _ = U * (Dinv * D) * (Uᵀ * U) * Dinv * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Dinv * D * Dinv) * Uᵀ := by
            rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = G := by
            have h2 : Dinv * D * Dinv = Dinv := by
              rw [hDinvD, Matrix.diagonal_mul_diagonal]
              exact congrArg Matrix.diagonal (funext fun j ↦ by
                simpa only [inv_inv] using mul_inv_mul_cancel (hH.eigenvalues j)⁻¹)
            rw [h2]
    · rw [hLG, hDDinv]
      exact Matrix.isHermitian_iff_isSymm.mpr (by
        simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc])
    · rw [hGL, hDinvD]
      exact Matrix.isHermitian_iff_isSymm.mpr (by
        simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc])
  let k_last : Fin (Fintype.card X) := ⟨Fintype.card X - 1, by omega⟩
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hdet0 : (laplacianMatrix P).det = 0 := by
    by_contra hdet
    have hinj : Function.Injective (laplacianMatrix P).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))
    have h10 : (1 : X → ℝ) = 0 := hinj (by
      rw [laplacianMatrix_mulVec_ones hP hLoop, Matrix.mulVec_zero])
    obtain ⟨x₀⟩ := nonempty_of_isReversibleChain hRev
    exact one_ne_zero (congrFun h10 x₀)
  have hex_zero : ∃ j : X, hH.eigenvalues j = 0 := by
    have hprod : ∏ j : X, hH.eigenvalues j = 0 := by
      simpa using hH.det_eq_prod_eigenvalues.symm.trans hdet0
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact ⟨j, hj⟩
  have hlast_zero : hH.eigenvalues (e k_last) = 0 := by
    obtain ⟨j, hj⟩ := hex_zero
    have hj0 : hH.eigenvalues₀ (e.symm j) = 0 := hj
    have hle_idx : e.symm j ≤ k_last := Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm j).2)
    have hle_val : hH.eigenvalues₀ k_last ≤ hH.eigenvalues₀ (e.symm j) :=
      hH.eigenvalues₀_antitone hle_idx
    have hnn : 0 ≤ hH.eigenvalues (e k_last) := hPSD.eigenvalues_nonneg (e k_last)
    have hek : hH.eigenvalues (e k_last) = hH.eigenvalues₀ k_last := by
      change hH.eigenvalues₀ (e.symm (e k_last)) = hH.eigenvalues₀ k_last
      rw [e.symm_apply_apply]
    linarith
  rw [hpinv_G]; ext x y
  have hV_eq : laplacianFactorMatrix P =
      Matrix.of fun (i : Fin (Fintype.card X - 1)) (z : X) ↦
        let idx : Fin (Fintype.card X) :=
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩
        (√(hH.eigenvalues (e idx)))⁻¹ * (hH.eigenvectorBasis (e idx)) z := by
    rw [laplacianFactorMatrix_def]; exact dite_eq_left hH
  rw [hV_eq, Matrix.mul_apply]
  have hG_entry : G x y =
      ∑ k : Fin (Fintype.card X),
        (hH.eigenvalues (e k))⁻¹ *
          ((hH.eigenvectorBasis (e k)) x * (hH.eigenvectorBasis (e k)) y) := by
    have h1 : G x y = ∑ j : X, U x j * (hH.eigenvalues j)⁻¹ * U y j := by
      change ((U * Dinv) * Uᵀ) x y = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [h1, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change hH.eigenvectorUnitary x (e k) * (hH.eigenvalues (e k))⁻¹ *
        hH.eigenvectorUnitary y (e k) = _
    rw [hH.eigenvectorUnitary_apply, hH.eigenvectorUnitary_apply]; ring
  rw [hG_entry, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k_last)]
  have hlast_term :
      (hH.eigenvalues (e k_last))⁻¹ *
        ((hH.eigenvectorBasis (e k_last)) x * (hH.eigenvectorBasis (e k_last)) y) = 0 := by
    rw [hlast_zero, inv_zero, zero_mul]
  rw [hlast_term, add_zero]
  let emb : Fin (Fintype.card X - 1) ↪ Fin (Fintype.card X) :=
    ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩,
      fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hset_eq : Finset.univ.erase k_last = Finset.univ.map emb := by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · have hlt : k.1 < Fintype.card X - 1 := by
        have hk_ne : k.1 ≠ Fintype.card X - 1 := fun hv ↦ hk (Fin.ext hv)
        have := k.2; omega
      exact ⟨⟨k.1, hlt⟩, trivial, rfl⟩
    · rintro ⟨i, _, rfl⟩ heq
      have hval : i.1 = Fintype.card X - 1 := congrArg Fin.val heq
      have := i.2; omega
  rw [hset_eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let idx : Fin (Fintype.card X) := ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le (Fintype.card X) 1)⟩
  simp only [Matrix.transpose_apply, Matrix.of_apply, emb]
  have hsq : (√(hH.eigenvalues (e idx)))⁻¹ * (√(hH.eigenvalues (e idx)))⁻¹ =
      (hH.eigenvalues (e idx))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hPSD.eigenvalues_nonneg _)]
  change (hH.eigenvalues (e idx))⁻¹ *
      ((hH.eigenvectorBasis (e idx)) x * (hH.eigenvectorBasis (e idx)) y) =
    ((√(hH.eigenvalues (e idx)))⁻¹ * (hH.eigenvectorBasis (e idx)) x) *
      ((√(hH.eigenvalues (e idx)))⁻¹ * (hH.eigenvectorBasis (e idx)) y)
  rw [← hsq]; ring

private theorem affineIndependent_of_laplacianPinv_eq_transpose_mul {d : ℕ} {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) {V : Matrix (Fin d) X ℝ}
    (hV : laplacianPinv P = Vᵀ * V) :
    AffineIndependent ℝ
      (fun x : X ↦ (WithLp.toLp 2 (fun i ↦ V i x) : EuclideanSpace ℝ (Fin d))) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hcomb
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w _ hw 0,
    Finset.weightedVSubOfPoint_apply] at hcomb
  have hVw : V *ᵥ w = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hcomb
  have hpinv_w : laplacianPinv P *ᵥ w = 0 := by
    rw [hV, ← Matrix.mulVec_mulVec, hVw, Matrix.mulVec_zero]
  have hw_eq := laplacianMatrix_mulVec_laplacianPinv_of_sum_eq_zero hP hIrr hRev hLoop hw
  rw [hpinv_w, Matrix.mulVec_zero] at hw_eq
  exact fun x ↦ congrFun hw_eq.symm x

/-- The columns of `laplacianFactorMatrix P` are affinely independent in
$\mathbb{R}^{|\mathcal{X}| - 1}$. -/
theorem affineIndependent_laplacianFactorCols [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    AffineIndependent ℝ (fun x : X ↦
      (WithLp.toLp 2 (fun i ↦ laplacianFactorMatrix P i x) :
        EuclideanSpace ℝ (Fin (Fintype.card X - 1)))) :=
  affineIndependent_of_laplacianPinv_eq_transpose_mul hP hIrr hRev hLoop
    (laplacianFactorMatrix_transpose_mul_self hP hIrr hAp hRev hLoop)

/-- Existence of a $(|\mathcal{X}| - 1) \times |\mathcal{X}|$ matrix $V$ with affinely independent
columns and $V 1 = 0$ such that $L^\dagger = V^T V$. -/
theorem exists_laplacianPinv_factorization [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    ∃ V : Matrix (Fin (Fintype.card X - 1)) X ℝ,
      laplacianPinv P = Vᵀ * V ∧
      V *ᵥ (1 : X → ℝ) = 0 ∧
      AffineIndependent ℝ (fun x : X ↦
        (WithLp.toLp 2 (fun i ↦ V i x) : EuclideanSpace ℝ (Fin (Fintype.card X - 1)))) :=
  ⟨laplacianFactorMatrix P,
    laplacianFactorMatrix_transpose_mul_self hP hIrr hAp hRev hLoop,
    laplacianFactorMatrix_mulVec_ones hP hIrr hRev hLoop,
    affineIndependent_laplacianFactorCols hP hIrr hAp hRev hLoop⟩

/-! ### Laplacian hitting-time equations and commute-time simplex embedding -/

/-- Entrywise Laplacian hitting-time equation: for any states $t, x \in \mathcal{X}$,
$(L h_x)(t) = \pi(t) - \delta_{tx}$. -/
theorem laplacianMatrix_mulVec_hittingTime_apply [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x t : X) :
    (laplacianMatrix P *ᵥ (fun s ↦ hittingTime P s x)) t =
      stationaryDist P t - if t = x then 1 else 0 := by
  have h_off : ∀ s : X, s ≠ x →
      (laplacianMatrix P *ᵥ (fun r ↦ hittingTime P r x)) s = stationaryDist P s := fun s hsx ↦ by
    simp only [Matrix.mulVec, dotProduct, laplacianMatrix_apply_of_isLoopFree hLoop s, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hittingTime_eq_one_add_sum hP hIrr hsx]; ring
  by_cases htx : t = x
  · subst htx
    have : Nonempty X := nonempty_of_isReversibleChain hRev
    have hsum_L : ∑ s : X, (laplacianMatrix P *ᵥ (fun r ↦ hittingTime P r t)) s = 0 := by
      have hdot : (1 : X → ℝ) ⬝ᵥ (laplacianMatrix P *ᵥ (fun r ↦ hittingTime P r t)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ones_vecMul_laplacianMatrix hP hIrr hRev hLoop,
          zero_dotProduct]
      simpa [dotProduct] using hdot
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ t)] at hsum_L
    have herase :
        ∑ s ∈ Finset.univ.erase t, (laplacianMatrix P *ᵥ (fun r ↦ hittingTime P r t)) s =
          ∑ s ∈ Finset.univ.erase t, stationaryDist P s :=
      Finset.sum_congr rfl fun s hs ↦ h_off s (Finset.ne_of_mem_erase hs)
    have hsum_pi := sum_stationaryDist hP hIrr
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ t)] at hsum_pi
    simp only [↓reduceIte]; linarith
  · simp [htx, h_off t htx]

/-- Vector Laplacian hitting-time equation $L h_x = \pi - \delta_x$. -/
theorem laplacianMatrix_mulVec_hittingTime [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x : X) :
    laplacianMatrix P *ᵥ (fun t ↦ hittingTime P t x) =
      fun t ↦ stationaryDist P t - if t = x then 1 else 0 :=
  funext (laplacianMatrix_mulVec_hittingTime_apply hP hIrr hRev hLoop x)

/-- Difference Laplacian equation $L(h_x - h_y) = \delta_y - \delta_x$. -/
theorem laplacianMatrix_mulVec_hittingTime_sub [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x y : X) :
    laplacianMatrix P *ᵥ (fun t ↦ hittingTime P t x - hittingTime P t y) =
      Pi.single y 1 - Pi.single x 1 := by
  have hsub : (fun t ↦ hittingTime P t x - hittingTime P t y) =
      (fun t ↦ hittingTime P t x) - (fun t ↦ hittingTime P t y) := rfl
  rw [hsub, Matrix.mulVec_sub, laplacianMatrix_mulVec_hittingTime hP hIrr hRev hLoop x,
    laplacianMatrix_mulVec_hittingTime hP hIrr hRev hLoop y]
  ext t; simp only [Pi.sub_apply, Pi.single_apply, eq_comm]; ring

/-- Effective-resistance expression for commute times via `laplacianPinv P`:
$c_{xy} = L^\dagger_{xx} + L^\dagger_{yy} - 2 L^\dagger_{xy}$. -/
theorem commuteTime_eq_laplacianPinv_diag_sub {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x y : X) :
    commuteTime P x y =
      laplacianPinv P x x + laplacianPinv P y y - 2 * laplacianPinv P x y := by
  classical
  let u : X → ℝ := Pi.single y 1 - Pi.single x 1
  let hdiff : X → ℝ := fun t ↦ hittingTime P t x - hittingTime P t y
  have hu_sum : ∑ t : X, u t = 0 := by simp [u]
  have hLh : laplacianMatrix P *ᵥ hdiff = u :=
    laplacianMatrix_mulVec_hittingTime_sub hP hIrr hRev hLoop x y
  have hLLu : laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ u) = u :=
    laplacianMatrix_mulVec_laplacianPinv_of_sum_eq_zero hP hIrr hRev hLoop hu_sum
  have hbilin : u ⬝ᵥ (laplacianPinv P *ᵥ u) = u ⬝ᵥ hdiff := by
    calc u ⬝ᵥ (laplacianPinv P *ᵥ u)
        = u ⬝ᵥ (laplacianPinv P *ᵥ (laplacianMatrix P *ᵥ hdiff)) := by rw [hLh]
      _ = (u ᵥ* laplacianPinv P) ⬝ᵥ (laplacianMatrix P *ᵥ hdiff) := Matrix.dotProduct_mulVec _ _ _
      _ = (laplacianPinv P *ᵥ u) ⬝ᵥ (laplacianMatrix P *ᵥ hdiff) := by
          rw [← Matrix.mulVec_transpose, (isSymm_laplacianPinv hP hIrr hRev).eq]
      _ = ((laplacianPinv P *ᵥ u) ᵥ* laplacianMatrix P) ⬝ᵥ hdiff := Matrix.dotProduct_mulVec _ _ _
      _ = (laplacianMatrix P *ᵥ (laplacianPinv P *ᵥ u)) ⬝ᵥ hdiff := by
          rw [← Matrix.mulVec_transpose, (isSymm_laplacianMatrix hP hIrr hRev).eq]
      _ = u ⬝ᵥ hdiff := by rw [hLLu]
  have hrhs : u ⬝ᵥ hdiff = commuteTime P x y := by
    simp only [u, sub_dotProduct, single_dotProduct, one_mul, hdiff, hittingTime_self,
      commuteTime_def]; ring
  have hlhs : u ⬝ᵥ (laplacianPinv P *ᵥ u) =
      laplacianPinv P x x + laplacianPinv P y y - 2 * laplacianPinv P x y := by
    simp only [u, Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct, dotProduct_sub,
      single_dotProduct, one_mul, Matrix.col_apply]
    linarith [(isSymm_laplacianPinv hP hIrr hRev).apply x y]
  linarith

/-- Canonical affine basis of $\mathbb{R}^{|\mathcal{X}| - 1}$ indexed by the states of $P$, whose
vertices are the columns of `laplacianFactorMatrix P`. -/
noncomputable def markovSimplexBasis [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    AffineBasis X ℝ (EuclideanSpace ℝ (Fin (Fintype.card X - 1))) where
  toFun x := WithLp.toLp 2 (fun i ↦ laplacianFactorMatrix P i x)
  ind' := affineIndependent_laplacianFactorCols hP hIrr hAp hRev hLoop
  tot' := by
    rw [(affineIndependent_laplacianFactorCols hP hIrr hAp hRev hLoop
      ).affineSpan_eq_top_iff_card_eq_finrank_add_one, finrank_euclideanSpace_fin]
    exact (card_sub_one_add_one hP hAp hRev hLoop).symm

/-- Vertex evaluation of `markovSimplexBasis` as the corresponding column of
`laplacianFactorMatrix P`. -/
@[simp, grind =]
theorem markovSimplexBasis_apply [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x : X) :
    markovSimplexBasis hP hIrr hAp hRev hLoop x =
      WithLp.toLp 2 (fun i ↦ laplacianFactorMatrix P i x) := rfl

/-- Euclidean inner products between vertices of `markovSimplexBasis` equal entries of
`laplacianPinv P`: $\langle v_x, v_y \rangle = L^\dagger_{xy}$. -/
theorem inner_markovSimplexBasis [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x y : X) :
    ⟪markovSimplexBasis hP hIrr hAp hRev hLoop x,
      markovSimplexBasis hP hIrr hAp hRev hLoop y⟫_ℝ = laplacianPinv P x y := by
  rw [laplacianFactorMatrix_transpose_mul_self hP hIrr hAp hRev hLoop, Matrix.mul_apply,
    markovSimplexBasis_apply, markovSimplexBasis_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.transpose_apply, mul_comm]

/-- The vertices of `markovSimplexBasis` are centered at the origin: $\sum_{x \in \mathcal{X}} v_x
= 0$. -/
theorem sum_markovSimplexBasis [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    ∑ x : X, markovSimplexBasis hP hIrr hAp hRev hLoop x = 0 := by
  apply PiLp.ext; intro i
  simpa [Matrix.mulVec, dotProduct] using
    congrFun (laplacianFactorMatrix_mulVec_ones hP hIrr hRev hLoop) i

/-- Squared Euclidean distances between vertices of `markovSimplexBasis` equal the commute times of
$P$: $\|v_x - v_y\|_2^2 = c_{xy}$. -/
theorem dist_markovSimplexBasis_sq [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) (x y : X) :
    dist (markovSimplexBasis hP hIrr hAp hRev hLoop x)
      (markovSimplexBasis hP hIrr hAp hRev hLoop y) ^ 2 = commuteTime P x y := by
  rw [dist_eq_norm, norm_sub_sq_real, inner_markovSimplexBasis hP hIrr hAp hRev hLoop x y,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_markovSimplexBasis hP hIrr hAp hRev hLoop x x,
    inner_markovSimplexBasis hP hIrr hAp hRev hLoop y y,
    commuteTime_eq_laplacianPinv_diag_sub hP hIrr hRev hLoop x y]; ring

/-- Simplex embedding (`AffineBasis` formulation): for every finite irreducible aperiodic
reversible loop-free Markov chain on $\mathcal{X}$, there exists an affine basis of
$\mathbb{R}^{|\mathcal{X}| - 1}$ whose squared pairwise distances equal the commute times $c_{xy}$.
-/
theorem exists_commuteTime_affineBasis [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    ∃ b : AffineBasis X ℝ (EuclideanSpace ℝ (Fin (Fintype.card X - 1))),
      ∀ x y : X, dist (b x) (b y) ^ 2 = commuteTime P x y :=
  ⟨markovSimplexBasis hP hIrr hAp hRev hLoop,
    dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop⟩

/-- Simplex embedding (`Affine.Simplex` formulation): for every finite irreducible aperiodic
reversible loop-free Markov chain on $\mathcal{X}$, there exists an $(|\mathcal{X}| - 1)$-
dimensional Euclidean simplex whose vertices are bijectively identified with $\mathcal{X}$ and
whose squared edge lengths equal the commute times $c_{xy}$. -/
theorem exists_commuteTime_simplex [DecidableEq X] {P : Matrix X X ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hRev : IsReversibleChain P) (hLoop : IsLoopFree P) :
    ∃ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card X - 1))) (Fintype.card X - 1))
      (e : X ≃ Fin (Fintype.card X - 1 + 1)),
      ∀ x y : X, dist (S.points (e x)) (S.points (e y)) ^ 2 = commuteTime P x y := by
  let b := markovSimplexBasis hP hIrr hAp hRev hLoop
  let e : X ≃ Fin (Fintype.card X - 1 + 1) :=
    Fintype.equivFinOfCardEq (card_sub_one_add_one hP hAp hRev hLoop).symm
  refine ⟨⟨b ∘ e.symm, b.ind.comp_embedding e.symm.toEmbedding⟩, e, fun x y ↦ ?_⟩
  change dist (b (e.symm (e x))) (b (e.symm (e y))) ^ 2 = commuteTime P x y
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact dist_markovSimplexBasis_sq hP hIrr hAp hRev hLoop x y

end SimplexFromMarkovChain

/-! ### Concrete three-state Markov chain example -/

section ExampleChain

/-- Transition matrix of the three-state Markov chain example with rows $(0, 1/2, 1/2)$,
$(2/3, 0, 1/3)$, and $(2/3, 1/3, 0)$. -/
noncomputable def exampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then 0 else if i = 0 then 1 / 2 else if j = 0 then 2 / 3 else 1 / 3

/-- Definitional unfolding of `exampleMatrix`. -/
theorem exampleMatrix_def :
    exampleMatrix =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then 0 else if i = 0 then 1 / 2 else if j = 0 then 2 / 3 else 1 / 3 := rfl

/-- Entrywise evaluation of `exampleMatrix`. -/
@[simp, grind =]
theorem exampleMatrix_apply (i j : Fin 3) :
    exampleMatrix i j =
      if i = j then 0 else if i = 0 then 1 / 2 else if j = 0 then 2 / 3 else 1 / 3 := rfl

/-- `exampleMatrix` is loop-free. -/
theorem isLoopFree_exampleMatrix : IsLoopFree exampleMatrix := fun i ↦ by simp

/-- `exampleMatrix` is row-stochastic. -/
theorem isStochasticMatrix_exampleMatrix : ProbabilityTheory.IsStochasticMatrix exampleMatrix := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

private theorem isPrimitive_exampleMatrix : exampleMatrix.IsPrimitive := by
  refine ⟨isStochasticMatrix_exampleMatrix.nonneg, 2, by omega, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- `exampleMatrix` is irreducible. -/
theorem isIrreducible_exampleMatrix : exampleMatrix.IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic exampleMatrix).mp
    isPrimitive_exampleMatrix).1

/-- `exampleMatrix` is aperiodic. -/
theorem isAperiodic_exampleMatrix : exampleMatrix.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic exampleMatrix).mp
    isPrimitive_exampleMatrix).2

private theorem isProbDist_exampleStationary :
    ProbabilityTheory.IsProbDist (![(4 / 10 : ℝ), 3 / 10, 3 / 10] : Fin 3 → ℝ) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

private theorem isReversibleMeasure_exampleStationary :
    ProbabilityTheory.IsReversibleMeasure exampleMatrix
      (![(4 / 10 : ℝ), 3 / 10, 3 / 10] : Fin 3 → ℝ) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `exampleMatrix` is a reversible Markov chain. -/
theorem isReversibleChain_exampleMatrix : IsReversibleChain exampleMatrix :=
  ⟨![4 / 10, 3 / 10, 3 / 10], isProbDist_exampleStationary, isReversibleMeasure_exampleStationary⟩

/-- The stationary distribution of `exampleMatrix` is $(4/10, 3/10, 3/10)$. -/
theorem stationaryDist_exampleMatrix :
    stationaryDist exampleMatrix = ![4 / 10, 3 / 10, 3 / 10] :=
  (eq_stationaryDist_of_isStationaryMeasure isStochasticMatrix_exampleMatrix
    isIrreducible_exampleMatrix isProbDist_exampleStationary
    (isReversibleMeasure_exampleStationary.isStationaryMeasure
      isStochasticMatrix_exampleMatrix)).symm

private theorem hittingTime_exampleMatrix_eq (i j : Fin 3) (hij : i ≠ j) :
    hittingTime exampleMatrix i j =
      1 + ∑ z : Fin 3, exampleMatrix i z * hittingTime exampleMatrix z j :=
  hittingTime_eq_one_add_sum isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix hij

private theorem hittingTime_exampleMatrix_vals :
    hittingTime exampleMatrix 1 0 = 3 / 2 ∧ hittingTime exampleMatrix 2 0 = 3 / 2 ∧
    hittingTime exampleMatrix 0 1 = 9 / 4 ∧ hittingTime exampleMatrix 2 1 = 5 / 2 ∧
    hittingTime exampleMatrix 0 2 = 9 / 4 ∧ hittingTime exampleMatrix 1 2 = 5 / 2 := by
  have h10 := hittingTime_exampleMatrix_eq 1 0 (by decide)
  have h20 := hittingTime_exampleMatrix_eq 2 0 (by decide)
  have h01 := hittingTime_exampleMatrix_eq 0 1 (by decide)
  have h21 := hittingTime_exampleMatrix_eq 2 1 (by decide)
  have h02 := hittingTime_exampleMatrix_eq 0 2 (by decide)
  have h12 := hittingTime_exampleMatrix_eq 1 2 (by decide)
  simp only [Fin.sum_univ_three, exampleMatrix_apply, Fin.isValue, ↓reduceIte,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    hittingTime_self, mul_zero, zero_mul, add_zero, zero_add] at h10 h20 h01 h21 h02 h12
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Commute time between states $0$ and $1$ in `exampleMatrix` is $15 / 4 = 3.75$. -/
theorem commuteTime_exampleMatrix_01 : commuteTime exampleMatrix 0 1 = 15 / 4 := by
  rw [commuteTime_def, hittingTime_exampleMatrix_vals.2.2.1,
    hittingTime_exampleMatrix_vals.1]; norm_num

/-- Commute time between states $0$ and $2$ in `exampleMatrix` is $15 / 4 = 3.75$. -/
theorem commuteTime_exampleMatrix_02 : commuteTime exampleMatrix 0 2 = 15 / 4 := by
  rw [commuteTime_def, hittingTime_exampleMatrix_vals.2.2.2.2.1,
    hittingTime_exampleMatrix_vals.2.1]; norm_num

/-- Commute time between states $1$ and $2$ in `exampleMatrix` is $5$. -/
theorem commuteTime_exampleMatrix_12 : commuteTime exampleMatrix 1 2 = 5 := by
  rw [commuteTime_def, hittingTime_exampleMatrix_vals.2.2.2.2.2,
    hittingTime_exampleMatrix_vals.2.2.2.1]; norm_num

/-- Kemeny's constant of `exampleMatrix` equals $27 / 20 = 1.35$. -/
theorem kemenyConstant_exampleMatrix : kemenyConstant exampleMatrix = 27 / 20 := by
  rw [← kemenyConstantAt_eq_kemenyConstant isStochasticMatrix_exampleMatrix
    isIrreducible_exampleMatrix 0, kemenyConstantAt_def, Fin.sum_univ_three,
    stationaryDist_exampleMatrix, hittingTime_self, hittingTime_exampleMatrix_vals.2.2.1,
    hittingTime_exampleMatrix_vals.2.2.2.2.1]; norm_num

end ExampleChain

end Papers.arxiv_2405_20300
