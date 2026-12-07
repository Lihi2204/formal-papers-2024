module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.FanoFactor
public import PaperLib.Probability.Moments.JointGeneratingFunction
public import PaperLib.Probability.Moments.SobolSensitivity.BhatiaDavis
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Stochastic Model and Kolmogorov Forward Equations (`arXiv:2405.06123v1`, Section 2)

This module formalizes the two-dimensional time-inhomogeneous linear birth-death model of
fake-news spreading introduced by Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under
standard Lean axioms:

1. **Transition Rates, Jump Probability, Reachable State Space, and Absorbing Set**:
   Cumulative birth rate `birthRate`, cumulative inactivation rate `inactivationRate`, full
   generator matrix `transitionRate`, conditional spreader-increase jump probability
   `spreaderJumpProb`, reachable state space `reachableStateSpace`, and absorbing boundary
   `absorbingStates` together with transition closure and absorption properties.
2. **Probabilistic Observables on Canonical Carriers**:
   State probabilities `stateProb`, absorption probability `absorptionProb`, bivariate
   probability-generating function `bivariatePGF` (`ProbabilityTheory.jointPgf`), first,
   second, and mixed moments (`meanX`, `meanY`, `secondMomentX`, `secondMomentY`,
   `mixedMoment`), variances and covariance (`varX`, `varY`, `covXY`), Pearson correlation
   `corrXY`, Fano factors `fanoX` and `fanoY`, coefficients of variation `cvX` and `cvY`,
   and the adimensional correlation index `corrIndex`.
3. **Two-Dimensional Birth-Death Process Specification and Regional Kolmogorov Equations**:
   The predicate class `IsTwoDimBirthDeathProcess`, Kronecker-delta initial probabilities,
   vanishing outside `reachableStateSpace`, and all five regional Kolmogorov forward equations
   on `[0, ∞)` and `(0, ∞)`.

## Source correspondence

- `Paper-MMAS-arXiv.tex`, Section 2:
  - Eq. (1): `birthRate`, `inactivationRate`, `transitionRate`.
  - Jump probability `π(t)` (Section 2): `spreaderJumpProb`, `spreaderJumpProb_pos`,
    `spreaderJumpProb_lt_one`.
  - Reachable state space `S_j` and Figure 1: `reachableStateSpace`,
    `mem_reachableStateSpace_iff`, `init_mem_reachableStateSpace`,
    `birth_mem_reachableStateSpace`, `inactivation_mem_reachableStateSpace`.
  - Eq. (2) and Eq. (3): `IsTwoDimBirthDeathProcess`,
    `stateProb_zero`, `hasDerivWithinAt_stateProb_interior`,
    `hasDerivWithinAt_stateProb_zero_inactives`, `hasDerivWithinAt_stateProb_init`,
    `hasDerivWithinAt_stateProb_lower_boundary`, `hasDerivWithinAt_stateProb_absorbing`
    (and open-half-line `hasDerivAt_*` counterparts).
- `Paper-MMAS-arXiv.tex`, Sections 3–4:
  - Eq. (4): `bivariatePGF`.
  - Eq. (8) and Eq. (9): `absorbingStates`, `absorptionProb`.
  - Eqs. (10), (11), Eq. (13), Eq. (15), Eq. (19),
    Definition 4.1 (Eq. (21)): `meanX`, `meanY`, `secondMomentX`,
    `secondMomentY`, `mixedMoment`, `varX`, `varY`, `covXY`, `corrXY`, `fanoX`, `fanoY`,
    `cvX`, `cvY`, `corrIndex`.
-/

public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal

namespace Papers.arxiv_2405_06123

/-! ### 1. Transition rates, jump probability, reachable state space, and absorbing set -/

/-- Cumulative spreader birth intensity `n * lam t` when `n` spreaders are active at time `t`. -/
noncomputable def birthRate (lam : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) * lam t

/-- Unapplied definitional unfolding of `birthRate`. -/
theorem birthRate_def (lam : ℝ → ℝ) :
    birthRate lam = fun (n : ℕ) t ↦ (n : ℝ) * lam t := by rfl

/-- Pointwise evaluation of `birthRate`. -/
@[simp, grind =]
theorem birthRate_apply (lam : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    birthRate lam n t = (n : ℝ) * lam t := by rfl

/-- Cumulative spreader inactivation intensity `n * mu t` when `n` spreaders are active at
time `t`. -/
noncomputable def inactivationRate (mu : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) * mu t

/-- Unapplied definitional unfolding of `inactivationRate`. -/
theorem inactivationRate_def (mu : ℝ → ℝ) :
    inactivationRate mu = fun (n : ℕ) t ↦ (n : ℝ) * mu t := by rfl

/-- Pointwise evaluation of `inactivationRate`. -/
@[simp, grind =]
theorem inactivationRate_apply (mu : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    inactivationRate mu n t = (n : ℝ) * mu t := by rfl

/-- Infinitesimal generator rate `q_{p; q}(t)` of the two-dimensional birth-death process from
state `p = (n, k)` to state `q = (n', k')` at time `t`. -/
noncomputable def transitionRate (lam mu : ℝ → ℝ) (p q : ℕ × ℕ) (t : ℝ) : ℝ :=
  if q = (p.1 + 1, p.2) then (p.1 : ℝ) * lam t
  else if 1 ≤ p.1 ∧ q = (p.1 - 1, p.2 + 1) then (p.1 : ℝ) * mu t
  else if q = p then -(p.1 : ℝ) * (lam t + mu t)
  else 0

/-- Unapplied definitional unfolding of `transitionRate`. -/
theorem transitionRate_def (lam mu : ℝ → ℝ) :
    transitionRate lam mu = fun (p q : ℕ × ℕ) t ↦
      if q = (p.1 + 1, p.2) then (p.1 : ℝ) * lam t
      else if 1 ≤ p.1 ∧ q = (p.1 - 1, p.2 + 1) then (p.1 : ℝ) * mu t
      else if q = p then -(p.1 : ℝ) * (lam t + mu t)
      else 0 := by rfl

/-- Pointwise evaluation of `transitionRate`. -/
theorem transitionRate_apply (lam mu : ℝ → ℝ) (p q : ℕ × ℕ) (t : ℝ) :
    transitionRate lam mu p q t =
      if q = (p.1 + 1, p.2) then (p.1 : ℝ) * lam t
      else if 1 ≤ p.1 ∧ q = (p.1 - 1, p.2 + 1) then (p.1 : ℝ) * mu t
      else if q = p then -(p.1 : ℝ) * (lam t + mu t)
      else 0 := by rfl

/-- Birth transition rate from `(n, k)` to `(n + 1, k)`. -/
@[simp]
theorem transitionRate_birth (lam mu : ℝ → ℝ) (n k : ℕ) (t : ℝ) :
    transitionRate lam mu (n, k) (n + 1, k) t = (n : ℝ) * lam t := by
  simp [transitionRate]

/-- Inactivation transition rate from `(n, k)` to `(n - 1, k + 1)` when `1 ≤ n`. -/
@[simp]
theorem transitionRate_inactivation (lam mu : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (t : ℝ) :
    transitionRate lam mu (n, k) (n - 1, k + 1) t = (n : ℝ) * mu t := by
  rw [transitionRate_apply]
  split_ifs with h1 h2 h3
  · exfalso; rcases Prod.ext_iff.mp h1 with ⟨h1', _⟩; omega
  · rfl
  · exact (h2 ⟨hn, rfl⟩).elim
  · exact (h2 ⟨hn, rfl⟩).elim

/-- Diagonal exit rate from `(n, k)` to `(n, k)`. -/
@[simp]
theorem transitionRate_diag (lam mu : ℝ → ℝ) (n k : ℕ) (t : ℝ) :
    transitionRate lam mu (n, k) (n, k) t = -(n : ℝ) * (lam t + mu t) := by
  rw [transitionRate_apply]
  split_ifs with h1 h2 h3
  · exfalso; rcases Prod.ext_iff.mp h1 with ⟨h1', _⟩; omega
  · exfalso; rcases Prod.ext_iff.mp h2.2 with ⟨_, h2'⟩; omega
  · rfl
  · exact (h3 rfl).elim

/-- Instantaneous probability `lam t / (lam t + mu t)` that a jump occurring at time `t`
increases the number of spreaders by one. -/
noncomputable def spreaderJumpProb (lam mu : ℝ → ℝ) (t : ℝ) : ℝ := lam t / (lam t + mu t)

/-- Unapplied definitional unfolding of `spreaderJumpProb`. -/
theorem spreaderJumpProb_def (lam mu : ℝ → ℝ) :
    spreaderJumpProb lam mu = fun t ↦ lam t / (lam t + mu t) := by rfl

/-- Pointwise evaluation of `spreaderJumpProb`. -/
@[simp, grind =]
theorem spreaderJumpProb_apply (lam mu : ℝ → ℝ) (t : ℝ) :
    spreaderJumpProb lam mu t = lam t / (lam t + mu t) := by rfl

/-- Strict positivity of `spreaderJumpProb` when both per-capita intensities are positive. -/
theorem spreaderJumpProb_pos {lam mu : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (hmu : 0 < mu t) :
    0 < spreaderJumpProb lam mu t :=
  div_pos hlam (add_pos hlam hmu)

/-- Strict upper bound `spreaderJumpProb < 1` when both per-capita intensities are positive. -/
theorem spreaderJumpProb_lt_one {lam mu : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (hmu : 0 < mu t) :
    spreaderJumpProb lam mu t < 1 :=
  (div_lt_one (add_pos hlam hmu)).mpr (lt_add_of_pos_right (lam t) hmu)

/-- Open unit-interval membership of `spreaderJumpProb` when both intensities are positive. -/
theorem spreaderJumpProb_mem_Ioo {lam mu : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (hmu : 0 < mu t) :
    spreaderJumpProb lam mu t ∈ Set.Ioo 0 1 :=
  ⟨spreaderJumpProb_pos hlam hmu, spreaderJumpProb_lt_one hlam hmu⟩

/-- Complementary inactivation jump probability `1 - spreaderJumpProb`. -/
theorem one_sub_spreaderJumpProb {lam mu : ℝ → ℝ} {t : ℝ} (h : lam t + mu t ≠ 0) :
    1 - spreaderJumpProb lam mu t = mu t / (lam t + mu t) := by
  rw [spreaderJumpProb_apply, one_sub_div h, add_sub_cancel_left]

/-- Set `S_j = {(n, k) ∈ ℕ × ℕ : k ≥ max(0, j - n)}` of states reachable from `(j, 0)`. -/
def reachableStateSpace (j : ℕ) : Set (ℕ × ℕ) :=
  {p | max (0 : ℤ) ((j : ℤ) - (p.1 : ℤ)) ≤ (p.2 : ℤ)}

/-- Definitional unfolding of `reachableStateSpace`. -/
theorem reachableStateSpace_def (j : ℕ) :
    reachableStateSpace j = {p | max (0 : ℤ) ((j : ℤ) - (p.1 : ℤ)) ≤ (p.2 : ℤ)} := by rfl

/-- Characterization of membership in `reachableStateSpace j` by `j ≤ n + k`. -/
@[simp, grind =]
theorem mem_reachableStateSpace_iff {j : ℕ} {p : ℕ × ℕ} :
    p ∈ reachableStateSpace j ↔ j ≤ p.1 + p.2 := by
  simp only [reachableStateSpace, Set.mem_ofPred_eq, max_le_iff]
  omega

/-- The initial state `(j, 0)` belongs to `reachableStateSpace j`. -/
theorem init_mem_reachableStateSpace (j : ℕ) : (j, 0) ∈ reachableStateSpace j := by simp

/-- Closure of `reachableStateSpace j` under birth transitions `(n, k) ↦ (n + 1, k)`. -/
theorem birth_mem_reachableStateSpace {j n k : ℕ} (hp : (n, k) ∈ reachableStateSpace j) :
    (n + 1, k) ∈ reachableStateSpace j := by
  simp only [mem_reachableStateSpace_iff] at hp ⊢; omega

/-- Closure of `reachableStateSpace j` under inactivation transitions
`(n, k) ↦ (n - 1, k + 1)` when `1 ≤ n`. -/
theorem inactivation_mem_reachableStateSpace {j n k : ℕ}
    (hp : (n, k) ∈ reachableStateSpace j) (hn : 1 ≤ n) :
    (n - 1, k + 1) ∈ reachableStateSpace j := by
  simp only [mem_reachableStateSpace_iff] at hp ⊢; omega

/-- Absorbing state set `A_j = {(0, k) : k ≥ j}` where no active spreaders remain. -/
def absorbingStates (j : ℕ) : Set (ℕ × ℕ) := {p | p.1 = 0 ∧ j ≤ p.2}

/-- Definitional unfolding of `absorbingStates`. -/
theorem absorbingStates_def (j : ℕ) :
    absorbingStates j = {p | p.1 = 0 ∧ j ≤ p.2} := by rfl

/-- Membership characterization for `absorbingStates j`. -/
@[simp, grind =]
theorem mem_absorbingStates_iff {j : ℕ} {p : ℕ × ℕ} :
    p ∈ absorbingStates j ↔ p.1 = 0 ∧ j ≤ p.2 := by rfl

/-- Every absorbing state in `A_j` belongs to `reachableStateSpace j`. -/
theorem absorbingStates_subset_reachableStateSpace (j : ℕ) :
    absorbingStates j ⊆ reachableStateSpace j := by
  intro p hp
  simp only [mem_absorbingStates_iff, mem_reachableStateSpace_iff] at hp ⊢; omega

/-- Within `reachableStateSpace j`, a state is absorbing iff its spreader count is zero. -/
theorem mem_absorbingStates_iff_fst_eq_zero_of_mem_reachable {j : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ reachableStateSpace j) :
    p ∈ absorbingStates j ↔ p.1 = 0 := by
  simp only [mem_reachableStateSpace_iff, mem_absorbingStates_iff] at hp ⊢; omega

/-- Every transition rate out of an absorbing state `p ∈ absorbingStates j` vanishes. -/
theorem transitionRate_eq_zero_of_mem_absorbingStates (lam mu : ℝ → ℝ) {j : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ absorbingStates j) (q : ℕ × ℕ) (t : ℝ) :
    transitionRate lam mu p q t = 0 := by
  rcases hp with ⟨hp1, _⟩; simp [transitionRate, hp1]

/-! ### 2. Probabilistic observables on canonical carriers -/

section Observables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint state probability `p_{n,k}(t) = P(X(t) = n, Y(t) = k)`. -/
noncomputable def stateProb (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) (n k : ℕ) : ℝ :=
  P.real {ω | X t ω = n ∧ Y t ω = k}

/-- Definitional unfolding of `stateProb`. -/
theorem stateProb_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) (n k : ℕ) :
    stateProb P X Y t n k = P.real {ω | X t ω = n ∧ Y t ω = k} := by rfl

/-- Nonnegativity of `stateProb`. -/
theorem stateProb_nonneg (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) (n k : ℕ) :
    0 ≤ stateProb P X Y t n k := measureReal_nonneg

/-- Absorption probability `p_{A_j}(t) = P((X(t), Y(t)) ∈ A_j)`. -/
noncomputable def absorptionProb (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (j : ℕ) (t : ℝ) : ℝ :=
  P.real {ω | (X t ω, Y t ω) ∈ absorbingStates j}

/-- Definitional unfolding of `absorptionProb`. -/
theorem absorptionProb_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (j : ℕ) (t : ℝ) :
    absorptionProb P X Y j t = P.real {ω | (X t ω, Y t ω) ∈ absorbingStates j} := by rfl

/-- Bivariate probability-generating function `G_j(z₁, z₂, t) = E[z₁^{X(t)} z₂^{Y(t)}]`,
defined via `ProbabilityTheory.jointPgf`. -/
noncomputable def bivariatePGF (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (z₁ z₂ t : ℝ) : ℝ :=
  ProbabilityTheory.jointPgf (X t) (Y t) P z₁ z₂

/-- Definitional unfolding of `bivariatePGF`. -/
theorem bivariatePGF_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (z₁ z₂ t : ℝ) :
    bivariatePGF P X Y z₁ z₂ t = ProbabilityTheory.jointPgf (X t) (Y t) P z₁ z₂ := by rfl

/-- Expected number of spreaders `m_X(t) = E[X(t)]`. -/
noncomputable def meanX (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (X t ω : ℝ) ∂P

/-- Definitional unfolding of `meanX`. -/
theorem meanX_def (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    meanX P X t = ∫ ω, (X t ω : ℝ) ∂P := by rfl

/-- Expected number of inactives `m_Y(t) = E[Y(t)]`. -/
noncomputable def meanY (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (Y t ω : ℝ) ∂P

/-- Definitional unfolding of `meanY`. -/
theorem meanY_def (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    meanY P Y t = ∫ ω, (Y t ω : ℝ) ∂P := by rfl

/-- Second raw moment of spreaders `m_{2,X}(t) = E[X(t)^2]`. -/
noncomputable def secondMomentX (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (X t ω : ℝ) ^ 2 ∂P

/-- Definitional unfolding of `secondMomentX`. -/
theorem secondMomentX_def (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    secondMomentX P X t = ∫ ω, (X t ω : ℝ) ^ 2 ∂P := by rfl

/-- Second raw moment of inactives `m_{2,Y}(t) = E[Y(t)^2]`. -/
noncomputable def secondMomentY (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (Y t ω : ℝ) ^ 2 ∂P

/-- Definitional unfolding of `secondMomentY`. -/
theorem secondMomentY_def (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    secondMomentY P Y t = ∫ ω, (Y t ω : ℝ) ^ 2 ∂P := by rfl

/-- First-order mixed moment `m_{X·Y}(t) = E[X(t) Y(t)]`. -/
noncomputable def mixedMoment (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (X t ω : ℝ) * (Y t ω : ℝ) ∂P

/-- Definitional unfolding of `mixedMoment`. -/
theorem mixedMoment_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) :
    mixedMoment P X Y t = ∫ ω, (X t ω : ℝ) * (Y t ω : ℝ) ∂P := by rfl

/-- Variance of spreaders `Var[X(t)]`. -/
noncomputable def varX (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ (X t ω : ℝ)) P

/-- Definitional unfolding of `varX`. -/
theorem varX_def (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    varX P X t = ProbabilityTheory.variance (fun ω ↦ (X t ω : ℝ)) P := by rfl

/-- Variance of inactives `Var[Y(t)]`. -/
noncomputable def varY (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ (Y t ω : ℝ)) P

/-- Definitional unfolding of `varY`. -/
theorem varY_def (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    varY P Y t = ProbabilityTheory.variance (fun ω ↦ (Y t ω : ℝ)) P := by rfl

/-- Covariance `Cov(X(t), Y(t))` between spreaders and inactives. -/
noncomputable def covXY (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.covariance (fun ω ↦ (X t ω : ℝ)) (fun ω ↦ (Y t ω : ℝ)) P

/-- Definitional unfolding of `covXY`. -/
theorem covXY_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) :
    covXY P X Y t =
      ProbabilityTheory.covariance (fun ω ↦ (X t ω : ℝ)) (fun ω ↦ (Y t ω : ℝ)) P := by rfl

/-- Pearson linear correlation coefficient between `X(t)` and `Y(t)`. -/
noncomputable def corrXY (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.pearsonCorr (fun ω ↦ (X t ω : ℝ)) (fun ω ↦ (Y t ω : ℝ)) P

/-- Definitional unfolding of `corrXY`. -/
theorem corrXY_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) :
    corrXY P X Y t =
      ProbabilityTheory.pearsonCorr (fun ω ↦ (X t ω : ℝ)) (fun ω ↦ (Y t ω : ℝ)) P := by rfl

/-- Fano factor (dispersion index) `Var[X(t)] / E[X(t)]` of spreaders. -/
noncomputable def fanoX (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.fanoFactor (fun ω ↦ (X t ω : ℝ)) P

/-- Definitional unfolding of `fanoX`. -/
theorem fanoX_def (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    fanoX P X t = ProbabilityTheory.fanoFactor (fun ω ↦ (X t ω : ℝ)) P := by rfl

/-- Fano factor (dispersion index) `Var[Y(t)] / E[Y(t)]` of inactives. -/
noncomputable def fanoY (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.fanoFactor (fun ω ↦ (Y t ω : ℝ)) P

/-- Definitional unfolding of `fanoY`. -/
theorem fanoY_def (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    fanoY P Y t = ProbabilityTheory.fanoFactor (fun ω ↦ (Y t ω : ℝ)) P := by rfl

/-- Coefficient of variation `√Var[X(t)] / E[X(t)]` of spreaders. -/
noncomputable def cvX (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (varX P X t) / meanX P X t

/-- Definitional unfolding of `cvX`. -/
theorem cvX_def (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    cvX P X t = Real.sqrt (varX P X t) / meanX P X t := by rfl

/-- Coefficient of variation `√Var[Y(t)] / E[Y(t)]` of inactives. -/
noncomputable def cvY (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (varY P Y t) / meanY P Y t

/-- Definitional unfolding of `cvY`. -/
theorem cvY_def (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    cvY P Y t = Real.sqrt (varY P Y t) / meanY P Y t := by rfl

/-- Adimensional correlation index `r(t; j) = E[X(t) Y(t)] / (E[X(t)] * E[Y(t)])`. -/
noncomputable def corrIndex (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) : ℝ :=
  mixedMoment P X Y t / (meanX P X t * meanY P Y t)

/-- Definitional unfolding of `corrIndex`. -/
theorem corrIndex_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (t : ℝ) :
    corrIndex P X Y t = mixedMoment P X Y t / (meanX P X t * meanY P Y t) := by rfl

end Observables

/-! ### 3. Two-dimensional birth-death process class and regional Kolmogorov equations -/

/-- Two-parameter stochastic Markov transition kernel `K s t p q` (`0 ≤ s ≤ t`) generated by the
two-dimensional time-inhomogeneous birth-death transition rates `transitionRate lam mu`:
identity at `t = s`, stochasticity (`0 ≤ K` and `HasSum _ 1`), Chapman–Kolmogorov semigroup law,
right-derivative infinitesimal transition rates at `t = s` (Eq. (1)), and forward
Kolmogorov differential equations for `u ≥ s`. -/
structure IsMarkovTransitionKernel (lam mu : ℝ → ℝ)
    (K : ℝ → ℝ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ) : Prop where
  self : ∀ s : ℝ, 0 ≤ s → ∀ p q : ℕ × ℕ, K s s p q = if p = q then 1 else 0
  nonneg : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p q : ℕ × ℕ, 0 ≤ K s t p q
  hasSum_one : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p : ℕ × ℕ, HasSum (fun q : ℕ × ℕ ↦ K s t p q) 1
  chapman_kolmogorov : ∀ s r t : ℝ, 0 ≤ s → s ≤ r → r ≤ t → ∀ p q : ℕ × ℕ,
    HasSum (fun m : ℕ × ℕ ↦ K s r p m * K r t m q) (K s t p q)
  deriv_self : ∀ s : ℝ, 0 ≤ s → ∀ p q : ℕ × ℕ,
    HasDerivWithinAt (fun u ↦ K s u p q) (transitionRate lam mu p q s) (Set.Ici s) s
  deriv_forward : ∀ s u : ℝ, 0 ≤ s → s ≤ u → ∀ p q : ℕ × ℕ,
    HasDerivWithinAt (fun v ↦ K s v p q)
      ((if 1 ≤ q.1 then ((q.1 - 1 : ℕ) : ℝ) * lam u * K s u p (q.1 - 1, q.2) else 0) +
       (if 1 ≤ q.2 then ((q.1 + 1 : ℕ) : ℝ) * mu u * K s u p (q.1 + 1, q.2 - 1) else 0) -
       (q.1 : ℝ) * (lam u + mu u) * K s u p q)
      (Set.Ici s) u

/-- Finite-dimensional Markov property of `(X, Y)` under `P` with respect to transition kernel
`K`: conditioned on the state `(X s, Y s) = p` and any finite past history on `[0, s]`, the future
state `(X u, Y u) = q` (`s ≤ u`) occurs with transition probability `K s u p q`. -/
@[expose] def IsMarkovProcessWithKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ → Ω → ℕ) (K : ℝ → ℝ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ) : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℝ) (z : Fin m → ℕ × ℕ) (s u : ℝ) (p q : ℕ × ℕ),
    (∀ i, 0 ≤ t i ∧ t i ≤ s) → 0 ≤ s → s ≤ u →
    P.real {ω | (∀ i, (X (t i) ω, Y (t i) ω) = z i) ∧
        (X s ω, Y s ω) = p ∧ (X u ω, Y u ω) = q} =
      P.real {ω | (∀ i, (X (t i) ω, Y (t i) ω) = z i) ∧ (X s ω, Y s ω) = p} * K s u p q

/-- Predicate class specifying a two-dimensional time-inhomogeneous linear birth-death Markov
process `(X(t), Y(t))_{t ≥ 0}` on `(Ω, P)` with per-capita intensities `lam` and `mu`,
deterministic initial state `(j, 0)`, infinitesimal generator `transitionRate lam mu`
(Eq. (1)), and Kolmogorov forward equations (Eq. (2)). -/
class IsTwoDimBirthDeathProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) (lam mu : ℝ → ℝ) (j : ℕ) : Prop where
  measurable_X : ∀ t ≥ 0, Measurable (X t)
  measurable_Y : ∀ t ≥ 0, Measurable (Y t)
  ae_mem_reachable : ∀ t ≥ 0, ∀ᵐ ω ∂P, (X t ω, Y t ω) ∈ reachableStateSpace j
  init_X : X 0 =ᵐ[P] fun _ ↦ j
  init_Y : Y 0 =ᵐ[P] fun _ ↦ 0
  kolmogorov_forward : ∀ t ≥ 0, ∀ n k : ℕ,
    HasDerivWithinAt (fun s ↦ stateProb P X Y s n k)
      ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * stateProb P X Y t (n - 1) k else 0) +
       (if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t * stateProb P X Y t (n + 1) (k - 1) else 0) -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n k)
      (Set.Ici 0) t
  markov_kernel : ∃ K : ℝ → ℝ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ,
    IsMarkovTransitionKernel lam mu K ∧ IsMarkovProcessWithKernel P X Y K

section ProcessProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ} {j : ℕ}

/-- Outside `reachableStateSpace j`, the joint state probability vanishes for all `t ≥ 0`. -/
theorem stateProb_eq_zero_of_not_mem_reachable (lam mu : ℝ → ℝ) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (h : (n, k) ∉ reachableStateSpace j) :
    stateProb P X Y t n k = 0 := by
  rw [stateProb_def, measureReal_def]
  have hzero : P {ω | X t ω = n ∧ Y t ω = k} = 0 := by
    have hnull : P {ω | (X t ω, Y t ω) ∉ reachableStateSpace j} = 0 :=
      ae_iff.mp (IsTwoDimBirthDeathProcess.ae_mem_reachable (P := P) (X := X) (Y := Y)
        (lam := lam) (mu := mu) (j := j) t ht)
    have hsub : {ω | X t ω = n ∧ Y t ω = k} ⊆ {ω | (X t ω, Y t ω) ∉ reachableStateSpace j} := by
      rintro ω ⟨hX, hY⟩ hmem
      exact h (by rwa [← hX, ← hY])
    exact measure_mono_null hsub hnull
  simp [hzero]

/-- Whenever `n + k < j`, the joint state probability vanishes for all `t ≥ 0`. -/
theorem stateProb_eq_zero_of_lt (lam mu : ℝ → ℝ) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (h : n + k < j) :
    stateProb P X Y t n k = 0 :=
  stateProb_eq_zero_of_not_mem_reachable lam mu j ht (by simp; omega)

/-- Kronecker-delta initial state probability at `t = 0`: `p_{n,k}(0) = 1` at `(j, 0)` and `0`
elsewhere. -/
theorem stateProb_zero (lam mu : ℝ → ℝ) (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (n k : ℕ) :
    stateProb P X Y 0 n k = if n = j ∧ k = 0 then 1 else 0 := by
  rw [stateProb_def]
  have hcongr : {ω | X 0 ω = n ∧ Y 0 ω = k} =ᵐ[P] {ω : Ω | j = n ∧ 0 = k} := by
    filter_upwards [IsTwoDimBirthDeathProcess.init_X (P := P) (X := X) (Y := Y)
        (lam := lam) (mu := mu) (j := j),
      IsTwoDimBirthDeathProcess.init_Y (P := P) (X := X) (Y := Y)
        (lam := lam) (mu := mu) (j := j)] with ω hX hY
    simp [hX, hY]
  rw [measureReal_congr hcongr]
  by_cases h : n = j ∧ k = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hemp : {ω : Ω | j = n ∧ 0 = k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, hemp]

/-- Product-of-Kronecker-deltas form of the initial condition `p_{n,k}(0) = δ_{n,j} δ_{k,0}`. -/
theorem stateProb_zero_mul (lam mu : ℝ → ℝ) (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (n k : ℕ) :
    stateProb P X Y 0 n k = (if n = j then 1 else 0) * (if k = 0 then 1 else 0) := by
  rw [stateProb_zero lam mu j]; split_ifs <;> simp_all

/-- Open-half-line `HasDerivAt` form of the master Kolmogorov forward equation for `t > 0`. -/
theorem hasDerivAt_stateProb [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 < t) (n k : ℕ) :
    HasDerivAt (fun s ↦ stateProb P X Y s n k)
      ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * stateProb P X Y t (n - 1) k else 0) +
       (if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t * stateProb P X Y t (n + 1) (k - 1) else 0) -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n k) t :=
  (IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht.le n k).hasDerivAt (Ici_mem_nhds ht)

/-- Interior Kolmogorov forward equation (`n + k > j`, `1 ≤ n`, `1 ≤ k`) on `[0, ∞)`. -/
theorem hasDerivWithinAt_stateProb_interior [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (_hsum : j < n + k) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    HasDerivWithinAt (fun s ↦ stateProb P X Y s n k)
      (stateProb P X Y t (n - 1) k * ((n - 1 : ℕ) : ℝ) * lam t +
       stateProb P X Y t (n + 1) (k - 1) * ((n + 1 : ℕ) : ℝ) * mu t -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n k) (Set.Ici 0) t := by
  have h := IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht n k
  rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hn).elim),
    ite_eq_left_iff.mpr (fun h' ↦ (h' hk).elim)] at h
  convert h using 1; ring

/-- Interior Kolmogorov forward equation (`n + k > j`, `1 ≤ n`, `1 ≤ k`) for `t > 0`. -/
theorem hasDerivAt_stateProb_interior [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 < t) {n k : ℕ} (hsum : j < n + k) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    HasDerivAt (fun s ↦ stateProb P X Y s n k)
      (stateProb P X Y t (n - 1) k * ((n - 1 : ℕ) : ℝ) * lam t +
       stateProb P X Y t (n + 1) (k - 1) * ((n + 1 : ℕ) : ℝ) * mu t -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n k) t :=
  (hasDerivWithinAt_stateProb_interior ht.le hsum hn hk).hasDerivAt (Ici_mem_nhds ht)

/-- Zero-inactives boundary Kolmogorov forward equation (`k = 0`, `n > j`) on `[0, ∞)`. -/
theorem hasDerivWithinAt_stateProb_zero_inactives [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : j < n) :
    HasDerivWithinAt (fun s ↦ stateProb P X Y s n 0)
      (stateProb P X Y t (n - 1) 0 * ((n - 1 : ℕ) : ℝ) * lam t -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n 0) (Set.Ici 0) t := by
  have hn1 : 1 ≤ n := by omega
  have h := IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht n 0
  rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hn1).elim)] at h
  simp only [show ¬(1 ≤ (0 : ℕ)) by decide, ↓reduceIte, add_zero] at h
  convert h using 1; ring

/-- Zero-inactives boundary Kolmogorov forward equation (`k = 0`, `n > j`) for `t > 0`. -/
theorem hasDerivAt_stateProb_zero_inactives [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : j < n) :
    HasDerivAt (fun s ↦ stateProb P X Y s n 0)
      (stateProb P X Y t (n - 1) 0 * ((n - 1 : ℕ) : ℝ) * lam t -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n 0) t :=
  (hasDerivWithinAt_stateProb_zero_inactives ht.le hn).hasDerivAt (Ici_mem_nhds ht)

/-- Initial-state Kolmogorov forward equation at `(j, 0)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_stateProb_init [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ stateProb P X Y s j 0)
      (-(j : ℝ) * (lam t + mu t) * stateProb P X Y t j 0) (Set.Ici 0) t := by
  have h := IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht j 0
  convert h using 1
  split_ifs with hj hk
  · omega
  · have hz : stateProb P X Y t (j - 1) 0 = 0 :=
      stateProb_eq_zero_of_lt lam mu j ht (by omega)
    rw [hz]; ring
  · omega
  · ring

/-- Initial-state Kolmogorov forward equation at `(j, 0)` for `t > 0`. -/
theorem hasDerivAt_stateProb_init [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ stateProb P X Y s j 0)
      (-(j : ℝ) * (lam t + mu t) * stateProb P X Y t j 0) t :=
  (hasDerivWithinAt_stateProb_init ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Lower diagonal boundary Kolmogorov forward equation (`k = j - n`, `1 ≤ n < j`) on
`[0, ∞)`. -/
theorem hasDerivWithinAt_stateProb_lower_boundary [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn1 : 1 ≤ n) (hnj : n < j) :
    HasDerivWithinAt (fun s ↦ stateProb P X Y s n (j - n))
      (stateProb P X Y t (n + 1) (j - n - 1) * ((n + 1 : ℕ) : ℝ) * mu t -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n (j - n)) (Set.Ici 0) t := by
  have hk1 : 1 ≤ j - n := by omega
  have h := IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht n (j - n)
  rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hn1).elim),
    ite_eq_left_iff.mpr (fun h' ↦ (h' hk1).elim),
    stateProb_eq_zero_of_lt lam mu j ht (by omega)] at h
  convert h using 1; ring

/-- Lower diagonal boundary Kolmogorov forward equation (`k = j - n`, `1 ≤ n < j`) for
`t > 0`. -/
theorem hasDerivAt_stateProb_lower_boundary [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn1 : 1 ≤ n) (hnj : n < j) :
    HasDerivAt (fun s ↦ stateProb P X Y s n (j - n))
      (stateProb P X Y t (n + 1) (j - n - 1) * ((n + 1 : ℕ) : ℝ) * mu t -
       (n : ℝ) * (lam t + mu t) * stateProb P X Y t n (j - n)) t :=
  (hasDerivWithinAt_stateProb_lower_boundary ht.le hn1 hnj).hasDerivAt (Ici_mem_nhds ht)

/-- Absorbing boundary Kolmogorov forward equation (`n = 0`, `1 ≤ j ≤ k`) on `[0, ∞)`. -/
theorem hasDerivWithinAt_stateProb_absorbing (lam : ℝ → ℝ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) (hj : 1 ≤ j) {k : ℕ} (hk : j ≤ k) :
    HasDerivWithinAt (fun s ↦ stateProb P X Y s 0 k)
      (stateProb P X Y t 1 (k - 1) * mu t) (Set.Ici 0) t := by
  have hk1 : 1 ≤ k := le_trans hj hk
  have h := IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht 0 k
  rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hk1).elim)] at h
  convert h using 1; simp [mul_comm]

/-- Absorbing boundary Kolmogorov forward equation (`n = 0`, `1 ≤ j ≤ k`) for `t > 0`. -/
theorem hasDerivAt_stateProb_absorbing (lam : ℝ → ℝ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 < t) (hj : 1 ≤ j) {k : ℕ} (hk : j ≤ k) :
    HasDerivAt (fun s ↦ stateProb P X Y s 0 k)
      (stateProb P X Y t 1 (k - 1) * mu t) t :=
  (hasDerivWithinAt_stateProb_absorbing lam ht.le hj hk).hasDerivAt (Ici_mem_nhds ht)

/-- Infinitesimal transition-rate derivative (Eq. (1)): whenever state `p` has
nonzero probability at time `s ≥ 0`, the right-derivative of the conditional transition probability
`P((X u, Y u) = q | (X s, Y s) = p)` at `u = s⁺` equals `transitionRate lam mu p q s`. -/
theorem hasDerivWithinAt_condTransProb (lam mu : ℝ → ℝ) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {s : ℝ} (hs : 0 ≤ s) {p : ℕ × ℕ}
    (hp : stateProb P X Y s p.1 p.2 ≠ 0) (q : ℕ × ℕ) :
    HasDerivWithinAt
      (fun u ↦ P.real {ω | X s ω = p.1 ∧ Y s ω = p.2 ∧ X u ω = q.1 ∧ Y u ω = q.2} /
        stateProb P X Y s p.1 p.2)
      (transitionRate lam mu p q s) (Set.Ici s) s := by
  obtain ⟨K, hK_ker, hK_proc⟩ := IsTwoDimBirthDeathProcess.markov_kernel
    (P := P) (X := X) (Y := Y) (lam := lam) (mu := mu) (j := j)
  have hderiv := hK_ker.deriv_self s hs p q
  refine hderiv.congr (fun u hu ↦ ?_) ?_
  · have hmk := hK_proc 0 Fin.elim0 Fin.elim0 s u p q (fun i ↦ Fin.elim0 i) hs hu
    have hset1 : {ω | (∀ i : Fin 0, (X (Fin.elim0 i) ω, Y (Fin.elim0 i) ω) = Fin.elim0 i) ∧
        (X s ω, Y s ω) = p ∧ (X u ω, Y u ω) = q} =
        {ω | X s ω = p.1 ∧ Y s ω = p.2 ∧ X u ω = q.1 ∧ Y u ω = q.2} := by
      ext ω; simp [Prod.ext_iff, and_assoc]
    have hset2 : {ω | (∀ i : Fin 0, (X (Fin.elim0 i) ω, Y (Fin.elim0 i) ω) = Fin.elim0 i) ∧
        (X s ω, Y s ω) = p} =
        {ω | X s ω = p.1 ∧ Y s ω = p.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [hset1, hset2, ← stateProb_def] at hmk
    rw [hmk, mul_div_cancel_left₀ _ hp]
  · have hmk := hK_proc 0 Fin.elim0 Fin.elim0 s s p q (fun i ↦ Fin.elim0 i) hs le_rfl
    have hset1 : {ω | (∀ i : Fin 0, (X (Fin.elim0 i) ω, Y (Fin.elim0 i) ω) = Fin.elim0 i) ∧
        (X s ω, Y s ω) = p ∧ (X s ω, Y s ω) = q} =
        {ω | X s ω = p.1 ∧ Y s ω = p.2 ∧ X s ω = q.1 ∧ Y s ω = q.2} := by
      ext ω; simp [Prod.ext_iff, and_assoc]
    have hset2 : {ω | (∀ i : Fin 0, (X (Fin.elim0 i) ω, Y (Fin.elim0 i) ω) = Fin.elim0 i) ∧
        (X s ω, Y s ω) = p} =
        {ω | X s ω = p.1 ∧ Y s ω = p.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [hset1, hset2, ← stateProb_def] at hmk
    rw [hmk, mul_div_cancel_left₀ _ hp]

end ProcessProperties

end Papers.arxiv_2405_06123
