module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewa Kim, Demetrio Labate, Kamrun Mily,
   Annalisa Quaini, "Data driven learning to enhance a kinetic model of distressed crowd
   dynamics", arXiv:2411.12974 (v1), https://arxiv.org/abs/2411.12974. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_12974.DomainAndKinematics
public import Papers.arxiv_2411_12974.TransitionOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward Kinetic Equations, Time-Continuous Inverse Problem, and Discrete CFL Stability

Formalization of the kinetic interaction operators, continuous balance system, macroscopic mass
conservation law, time-continuous regularized inverse crowd dynamics problem, explicit time-discrete
forward stepping scheme, and CFL nonnegativity and density invariance from Sections 2.1, 2.2, and
3.1 of Kim, Labate, Mily, and Quaini, *Data driven learning to enhance a kinetic model of distressed
crowd dynamics* (`arXiv:2411.12974v1`).

## Main declarations

- **Interaction operators and continuous kinetic PDE**:
  `Papers.arxiv_2411_12974.walkingDir_eq_unitCircleVec`,
  `Papers.arxiv_2411_12974.envInteraction`,
  `Papers.arxiv_2411_12974.envInteraction_def`,
  `Papers.arxiv_2411_12974.envInteraction_apply`,
  `Papers.arxiv_2411_12974.envInteraction_eq_zero_of_density_one`,
  `Papers.arxiv_2411_12974.sum_envInteraction_eq_zero`,
  `Papers.arxiv_2411_12974.interactionQuadVec`,
  `Papers.arxiv_2411_12974.interactionQuadVec_def`,
  `Papers.arxiv_2411_12974.interactionQuadVec_apply`,
  `Papers.arxiv_2411_12974.interactionQuadVec_nonneg`,
  `Papers.arxiv_2411_12974.sum_interactionQuadVec_eq_sq`,
  `Papers.arxiv_2411_12974.peerInteraction`,
  `Papers.arxiv_2411_12974.peerInteraction_def`,
  `Papers.arxiv_2411_12974.peerInteraction_apply`,
  `Papers.arxiv_2411_12974.peerInteraction_eq_zero_of_density_zero`,
  `Papers.arxiv_2411_12974.sum_peerInteraction_eq_zero`,
  `Papers.arxiv_2411_12974.netInteraction`,
  `Papers.arxiv_2411_12974.netInteraction_def`,
  `Papers.arxiv_2411_12974.netInteraction_apply`,
  `Papers.arxiv_2411_12974.sum_netInteraction_eq_zero`,
  `Papers.arxiv_2411_12974.sum_netInteraction_eight_eq_zero`,
  `Papers.arxiv_2411_12974.IsForwardPDESolution`,
  `Papers.arxiv_2411_12974.macroscopic_continuity_of_isForwardPDESolution`.
- **Time-continuous inverse crowd dynamics problem**:
  `Papers.arxiv_2411_12974.continuousDataMismatch`,
  `Papers.arxiv_2411_12974.continuousDataMismatch_def`,
  `Papers.arxiv_2411_12974.continuousDataMismatch_apply`,
  `Papers.arxiv_2411_12974.continuousTikhonovReg`,
  `Papers.arxiv_2411_12974.continuousTikhonovReg_def`,
  `Papers.arxiv_2411_12974.continuousTikhonovReg_apply`,
  `Papers.arxiv_2411_12974.continuousRegObjective`,
  `Papers.arxiv_2411_12974.continuousRegObjective_def`,
  `Papers.arxiv_2411_12974.continuousRegObjective_apply`,
  `Papers.arxiv_2411_12974.admissibleControlSet`,
  `Papers.arxiv_2411_12974.admissibleControlSet_def`,
  `Papers.arxiv_2411_12974.mem_admissibleControlSet_iff`,
  `Papers.arxiv_2411_12974.continuousDataMismatch_nonneg`,
  `Papers.arxiv_2411_12974.continuousTikhonovReg_nonneg`,
  `Papers.arxiv_2411_12974.continuousRegObjective_nonneg`,
  `Papers.arxiv_2411_12974.convex_admissibleControlSet`,
  `Papers.arxiv_2411_12974.memLp_top_of_mem_admissibleControlSet`,
  `Papers.arxiv_2411_12974.IsTimeContinuousMinimizer`.
- **Explicit time-discrete forward problem and CFL stability**:
  `Papers.arxiv_2411_12974.discreteForwardRhs`,
  `Papers.arxiv_2411_12974.discreteForwardRhs_def`,
  `Papers.arxiv_2411_12974.discreteForwardRhs_apply`,
  `Papers.arxiv_2411_12974.discreteForwardStep`,
  `Papers.arxiv_2411_12974.discreteForwardStep_def`,
  `Papers.arxiv_2411_12974.discreteForwardStep_apply`,
  `Papers.arxiv_2411_12974.discreteForwardStep_eq_iff`,
  `Papers.arxiv_2411_12974.existsUnique_discreteForwardStep`,
  `Papers.arxiv_2411_12974.discreteForwardStep_eq_euler_update`,
  `Papers.arxiv_2411_12974.sum_discreteForwardStep_eq`,
  `Papers.arxiv_2411_12974.discreteForwardStep_nonneg_of_cfl`,
  `Papers.arxiv_2411_12974.localDensity_discreteForwardStep_le_one`,
  `Papers.arxiv_2411_12974.localDensity_discreteForwardStep_mem_Icc`.

## Source correspondence

Anchored to `arXiv.tex`:

- Section 2.1:
  - Environment interaction operator $\mathcal{I}_G^i$, quadratic peer interaction vector
    $\mathbf{b}(\mathbf{f}, \varepsilon)$, peer interaction operator $\mathcal{I}_P^i$, net
    interaction operator $\mathcal{I}^i = \mathcal{I}_G^i + \mathcal{I}_P^i$, conservation laws,
    and vector kinetic PDE `\label{eq:model}` and `\label{eq:model_vec}`:
    `envInteraction`, `sum_envInteraction_eq_zero`, `interactionQuadVec`,
    `sum_interactionQuadVec_eq_sq`, `peerInteraction`, `sum_peerInteraction_eq_zero`,
    `netInteraction`, `sum_netInteraction_eq_zero`, `sum_netInteraction_eight_eq_zero`,
    `IsForwardPDESolution`, `macroscopic_continuity_of_isForwardPDESolution`.
- Section 2.2:
  - Data mismatch functional $\mathcal{J}_c$, Tikhonov regularization
    $\mathcal{R}_c(\varepsilon)$, regularized objective
    $\mathcal{J}_c^{\mathcal{R}}$, admissible control set $\mathcal{E}$, and constrained
    time-continuous inverse problem: `continuousDataMismatch`,
    `continuousTikhonovReg`, `continuousRegObjective`, `admissibleControlSet`,
    `convex_admissibleControlSet`, `memLp_top_of_mem_admissibleControlSet`,
    `IsTimeContinuousMinimizer`.
- Section 3.1:
  - Explicit first-order time-discrete forward equation `\label{eq:model_vec_td}` and updated
    macroscopic density `\label{eq:rhon}`, mass balance, and CFL nonnegativity and $[0, 1]$
    density invariance: `discreteForwardRhs`, `discreteForwardStep`,
    `discreteForwardStep_eq_iff`, `existsUnique_discreteForwardStep`,
    `discreteForwardStep_eq_euler_update`, `sum_discreteForwardStep_eq`,
    `discreteForwardStep_nonneg_of_cfl`, `localDensity_discreteForwardStep_le_one`,
    `localDensity_discreteForwardStep_mem_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2411_12974

section ContinuousKineticSection

/-! ### Kinetic interaction operators and continuous forward PDE -/

/-- Bridge lemma identifying `walkingDir N_d i` with `unitCircleVec (dirAngle N_d i)`. -/
theorem walkingDir_eq_unitCircleVec (N_d : ℕ) (i : Fin N_d) :
    walkingDir N_d i = unitCircleVec (dirAngle N_d i) := by
  rw [walkingDir_def, unitCircleVec_def, dirAngle_def, walkingAngle_def]

/-- Environment interaction operator modeling candidate-environment directional alignment. -/
def envInteraction {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ) (f : Fin N_d → ℝ)
    (i : Fin N_d) : ℝ :=
  (1 - localDensity f) * ((∑ h : Fin N_d, A h i * f h) - f i)

/-- Definitional equation for `envInteraction`. -/
theorem envInteraction_def {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ) (f : Fin N_d → ℝ)
    (i : Fin N_d) :
    envInteraction A f i =
      (1 - localDensity f) * ((∑ h : Fin N_d, A h i * f h) - f i) := rfl

/-- Evaluation lemma for `envInteraction`. -/
@[simp, grind =]
theorem envInteraction_apply {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ) (f : Fin N_d → ℝ)
    (i : Fin N_d) :
    envInteraction A f i =
      (1 - localDensity f) * ((∑ h : Fin N_d, A h i * f h) - f i) := rfl

/-- At maximal local crowd density `localDensity f = 1`, the environment interaction vanishes. -/
theorem envInteraction_eq_zero_of_density_one {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ)
    {f : Fin N_d → ℝ} (hf : localDensity f = 1) (i : Fin N_d) :
    envInteraction A f i = 0 := by
  rw [envInteraction_def, hf, sub_self, zero_mul]

/-- Conservation of mass for the environment interaction operator when `A` has unit row sums. -/
theorem sum_envInteraction_eq_zero {N_d : ℕ} {A : Fin N_d → Fin N_d → ℝ}
    (hA : ∀ h, (∑ i : Fin N_d, A h i) = 1) (f : Fin N_d → ℝ) :
    (∑ i : Fin N_d, envInteraction A f i) = 0 := by
  simp only [envInteraction_def, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hswap : (∑ i : Fin N_d, ∑ h : Fin N_d, A h i * f h) = ∑ h : Fin N_d, f h := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_mul, hA h, one_mul]
  rw [hswap, sub_self, mul_zero]

/-- Quadratic peer-interaction vector whose `i`-th entry equals `f^T B^i(ε) f`. -/
def interactionQuadVec {N_d : ℕ} (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) : ℝ :=
  ∑ h : Fin N_d, ∑ k : Fin N_d, B ε h k i * f h * f k

/-- Definitional equation for `interactionQuadVec`. -/
theorem interactionQuadVec_def {N_d : ℕ} (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) :
    interactionQuadVec B f ε i =
      ∑ h : Fin N_d, ∑ k : Fin N_d, B ε h k i * f h * f k := rfl

/-- Evaluation lemma for `interactionQuadVec`. -/
@[simp, grind =]
theorem interactionQuadVec_apply {N_d : ℕ} (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) :
    interactionQuadVec B f ε i =
      ∑ h : Fin N_d, ∑ k : Fin N_d, B ε h k i * f h * f k := rfl

/-- Nonnegativity of `interactionQuadVec` when the transition tensor and distribution are
nonnegative. -/
theorem interactionQuadVec_nonneg {N_d : ℕ} {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ}
    {f : Fin N_d → ℝ} {ε : ℝ} (hB : ∀ h k i, 0 ≤ B ε h k i) (hf : ∀ h, 0 ≤ f h)
    (i : Fin N_d) :
    0 ≤ interactionQuadVec B f ε i := by
  rw [interactionQuadVec_def]
  exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (hB h k i) (hf h)) (hf k)

/-- Quadratic interaction mass identity: summing `interactionQuadVec B f ε i` over all test
directions equals `(localDensity f) ^ 2` when `B ε` is stochastic. -/
theorem sum_interactionQuadVec_eq_sq {N_d : ℕ}
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ}
    (hB : ∀ h k, (∑ i : Fin N_d, B ε h k i) = 1) (f : Fin N_d → ℝ) :
    (∑ i : Fin N_d, interactionQuadVec B f ε i) = (localDensity f) ^ 2 := by
  simp only [interactionQuadVec_def]
  rw [Finset.sum_comm]
  have houter : (∑ h : Fin N_d, ∑ i : Fin N_d, ∑ k : Fin N_d, B ε h k i * f h * f k) =
      ∑ h : Fin N_d, ∑ k : Fin N_d, f h * f k := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpull : (∑ i : Fin N_d, B ε h k i * f h * f k) =
        (∑ i : Fin N_d, B ε h k i) * (f h * f k) := by
      simp_rw [mul_assoc, ← Finset.sum_mul]
    rw [hpull, hB h k, one_mul]
  rw [houter, localDensity_def, sq, Finset.sum_mul_sum]

/-- Peer interaction operator modeling candidate-field alignment at stress level `ε`. -/
def peerInteraction {N_d : ℕ} (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) : ℝ :=
  localDensity f * (interactionQuadVec B f ε i - f i * localDensity f)

/-- Definitional equation for `peerInteraction`. -/
theorem peerInteraction_def {N_d : ℕ} (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) :
    peerInteraction B f ε i =
      localDensity f * (interactionQuadVec B f ε i - f i * localDensity f) := rfl

/-- Evaluation lemma for `peerInteraction`. -/
@[simp, grind =]
theorem peerInteraction_apply {N_d : ℕ} (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) :
    peerInteraction B f ε i =
      localDensity f * (interactionQuadVec B f ε i - f i * localDensity f) := rfl

/-- In vacuum (`localDensity f = 0`), the peer interaction vanishes. -/
theorem peerInteraction_eq_zero_of_density_zero {N_d : ℕ}
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) {f : Fin N_d → ℝ}
    (hf : localDensity f = 0) (ε : ℝ) (i : Fin N_d) :
    peerInteraction B f ε i = 0 := by
  rw [peerInteraction_def, hf, zero_mul]

/-- Conservation of mass for the peer interaction operator when `B ε` is stochastic. -/
theorem sum_peerInteraction_eq_zero {N_d : ℕ}
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ}
    (hB : ∀ h k, (∑ i : Fin N_d, B ε h k i) = 1) (f : Fin N_d → ℝ) :
    (∑ i : Fin N_d, peerInteraction B f ε i) = 0 := by
  simp only [peerInteraction_def, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_interactionQuadVec_eq_sq hB f, ← localDensity_def, ← sq, sub_self, mul_zero]

/-- Net kinetic interaction operator combining environment and peer interactions. -/
def netInteraction {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ)
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) (f : Fin N_d → ℝ) (ε : ℝ)
    (i : Fin N_d) : ℝ :=
  envInteraction A f i + peerInteraction B f ε i

/-- Definitional equation for `netInteraction`. -/
theorem netInteraction_def {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ)
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) (f : Fin N_d → ℝ) (ε : ℝ)
    (i : Fin N_d) :
    netInteraction A B f ε i = envInteraction A f i + peerInteraction B f ε i := rfl

/-- Evaluation lemma for `netInteraction`. -/
@[simp, grind =]
theorem netInteraction_apply {N_d : ℕ} (A : Fin N_d → Fin N_d → ℝ)
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) (f : Fin N_d → ℝ) (ε : ℝ)
    (i : Fin N_d) :
    netInteraction A B f ε i = envInteraction A f i + peerInteraction B f ε i := rfl

/-- Total interaction conservation law: the net interaction sums to zero across all discrete
directions whenever `A` and `B ε` are stochastic. -/
theorem sum_netInteraction_eq_zero {N_d : ℕ} {A : Fin N_d → Fin N_d → ℝ}
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ}
    (hA : ∀ h, (∑ i : Fin N_d, A h i) = 1)
    (hB : ∀ h k, (∑ i : Fin N_d, B ε h k i) = 1) (f : Fin N_d → ℝ) :
    (∑ i : Fin N_d, netInteraction A B f ε i) = 0 := by
  simp only [netInteraction_def, Finset.sum_add_distrib]
  rw [sum_envInteraction_eq_zero hA f, sum_peerInteraction_eq_zero hB f, add_zero]

/-- Eight-direction total interaction conservation law specialized to the geometric environment
transition matrix `envTransition 8` and peer transition tensor `interactionTransitionTensor 8`. -/
theorem sum_netInteraction_eight_eq_zero
    (uG : Fin 8 → EuclideanSpace ℝ (Fin 2)) (huG : ∀ h, ‖uG h‖ = 1)
    (gradRhoDir : Fin 8 → ℝ) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1)
    (hne : ∀ h k : Fin 8, ¬ (ε = 1 / 2 ∧
      inner ℝ (unitCircleVec (dirAngle 8 k)) (congestionAvoidDir 8 gradRhoDir h) = -1))
    (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, netInteraction (fun h ↦ envTransition 8 (uG h))
      (interactionTransitionTensor 8 gradRhoDir) f ε i) = 0 :=
  sum_netInteraction_eq_zero
    (fun h ↦ sum_envTransition_eight_eq_one (huG h))
    (fun h k ↦ sum_interactionTransitionTensor_eight_eq_one gradRhoDir hε h k (hne h k))
    f

/-- Eight-direction total interaction conservation law for a direction-independent unit vector
`uG` and peer transition tensor `interactionTransitionTensor 8`. -/
theorem sum_netInteraction_eight_const_eq_zero
    (uG : EuclideanSpace ℝ (Fin 2)) (huG : ‖uG‖ = 1)
    (gradRhoDir : Fin 8 → ℝ) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1)
    (hne : ∀ h k : Fin 8, ¬ (ε = 1 / 2 ∧
      inner ℝ (unitCircleVec (dirAngle 8 k)) (congestionAvoidDir 8 gradRhoDir h) = -1))
    (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, netInteraction (fun _ ↦ envTransition 8 uG)
      (interactionTransitionTensor 8 gradRhoDir) f ε i) = 0 :=
  sum_netInteraction_eight_eq_zero (fun _ ↦ uG) (fun _ ↦ huG) gradRhoDir hε hne f

/-- Classical Fréchet solution predicate for the time-continuous kinetic crowd dynamics PDE on a
space-time domain `S`, with peer transition kernel `B` coupled to the macroscopic density field
`ρ(s, y) = localDensity (f s y)`. -/
def IsForwardPDESolution {N_d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2))) : Prop :=
  let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ localDensity (f s y)
  ∀ t x, (t, x) ∈ S →
    ∀ i : Fin N_d, ∃ dt_f : ℝ,
      ∃ DJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasDerivAt (fun s ↦ f s x i) dt_f t ∧
        HasFDerivAt (fun y ↦ kineticFlux N_d (f t y) i) DJ x ∧
        dt_f + (DJ (WithLp.toLp 2 ![1, 0]) 0 + DJ (WithLp.toLp 2 ![0, 1]) 1) =
          netInteraction (A t x) (B ρ t x) (f t x) (ε t x) i

/-- Definitional equation for `IsForwardPDESolution`. -/
theorem isForwardPDESolution_def {N_d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2))) :
    IsForwardPDESolution A B f ε S ↔
      ∀ t x, (t, x) ∈ S →
        ∀ i : Fin N_d, ∃ dt_f : ℝ,
          ∃ DJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasDerivAt (fun s ↦ f s x i) dt_f t ∧
            HasFDerivAt (fun y ↦ kineticFlux N_d (f t y) i) DJ x ∧
            dt_f + (DJ (WithLp.toLp 2 ![1, 0]) 0 + DJ (WithLp.toLp 2 ![0, 1]) 1) =
              netInteraction (A t x)
                (B (fun s y ↦ localDensity (f s y)) t x) (f t x) (ε t x) i := Iff.rfl

/-- Macroscopic continuity conservation law: summing the kinetic PDE over all discrete directions
yields `∂_t ρ + ∇ · (∑_i v_i[ρ] f^i) = 0` at every stochastic space-time point `(t, x) ∈ S`. -/
theorem macroscopic_continuity_of_isForwardPDESolution {N_d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ}
    {B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ}
    {ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hsol : IsForwardPDESolution A B f ε S)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (htx : (t, x) ∈ S)
    (hA : ∀ h, (∑ i : Fin N_d, A t x h i) = 1)
    (hB : ∀ h k,
      (∑ i : Fin N_d, B (fun s y ↦ localDensity (f s y)) t x (ε t x) h k i) = 1) :
    ∃ DJ : Fin N_d → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin N_d, HasFDerivAt (fun y ↦ kineticFlux N_d (f t y) i) (DJ i) x) ∧
      HasDerivAt (fun s ↦ localDensity (f s x))
        (- ∑ i : Fin N_d,
          (DJ i (WithLp.toLp 2 ![1, 0]) 0 + DJ i (WithLp.toLp 2 ![0, 1]) 1)) t := by
  classical
  let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ localDensity (f s y)
  let dt_f : Fin N_d → ℝ := fun i ↦ (hsol t x htx i).choose
  let DJ : Fin N_d → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (hsol t x htx i).choose_spec.choose
  have hdt : ∀ i : Fin N_d, HasDerivAt (fun s ↦ f s x i) (dt_f i) t :=
    fun i ↦ (hsol t x htx i).choose_spec.choose_spec.1
  have hDJ : ∀ i : Fin N_d, HasFDerivAt (fun y ↦ kineticFlux N_d (f t y) i) (DJ i) x :=
    fun i ↦ (hsol t x htx i).choose_spec.choose_spec.2.1
  have hpde : ∀ i : Fin N_d,
      dt_f i + (DJ i (WithLp.toLp 2 ![1, 0]) 0 + DJ i (WithLp.toLp 2 ![0, 1]) 1) =
        netInteraction (A t x) (B ρ t x) (f t x) (ε t x) i :=
    fun i ↦ (hsol t x htx i).choose_spec.choose_spec.2.2
  refine ⟨DJ, hDJ, ?_⟩
  have hsum_deriv : HasDerivAt (fun s ↦ localDensity (f s x)) (∑ i : Fin N_d, dt_f i) t := by
    have hfun : (fun s ↦ localDensity (f s x)) = fun s ↦ ∑ i : Fin N_d, f s x i := by
      ext s
      rw [localDensity_def]
    rw [hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ hdt i
  have hsum_eq : (∑ i : Fin N_d, dt_f i) =
      - ∑ i : Fin N_d, (DJ i (WithLp.toLp 2 ![1, 0]) 0 + DJ i (WithLp.toLp 2 ![0, 1]) 1) := by
    have hdt_eq : ∀ i : Fin N_d,
        dt_f i = netInteraction (A t x) (B ρ t x) (f t x) (ε t x) i -
          (DJ i (WithLp.toLp 2 ![1, 0]) 0 + DJ i (WithLp.toLp 2 ![0, 1]) 1) :=
      fun i ↦ eq_sub_of_add_eq (hpde i)
    have hsum_net : (∑ i : Fin N_d, netInteraction (A t x) (B ρ t x) (f t x) (ε t x) i) = 0 :=
      sum_netInteraction_eq_zero hA hB (f t x)
    simp_rw [hdt_eq, Finset.sum_sub_distrib, hsum_net, zero_sub]
  exact hsum_eq ▸ hsum_deriv

/-- Direct `HasDerivAt` version of `macroscopic_continuity_of_isForwardPDESolution` given explicit
spatial Fréchet derivatives `DJ` of the kinetic fluxes. -/
theorem macroscopic_continuity_of_isForwardPDESolution_of_hasFDerivAt {N_d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ}
    {B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ}
    {ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hsol : IsForwardPDESolution A B f ε S)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (htx : (t, x) ∈ S)
    (hA : ∀ h, (∑ i : Fin N_d, A t x h i) = 1)
    (hB : ∀ h k,
      (∑ i : Fin N_d, B (fun s y ↦ localDensity (f s y)) t x (ε t x) h k i) = 1)
    {DJ : Fin N_d → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hDJ : ∀ i : Fin N_d, HasFDerivAt (fun y ↦ kineticFlux N_d (f t y) i) (DJ i) x) :
    HasDerivAt (fun s ↦ localDensity (f s x))
      (- ∑ i : Fin N_d,
        (DJ i (WithLp.toLp 2 ![1, 0]) 0 + DJ i (WithLp.toLp 2 ![0, 1]) 1)) t := by
  rcases macroscopic_continuity_of_isForwardPDESolution hsol htx hA hB with
    ⟨DJ', hDJ', hderiv⟩
  have heq : DJ' = DJ := funext fun i ↦ (hDJ' i).unique (hDJ i)
  rwa [heq] at hderiv

private lemma envTransition_eight_self_eq_ite (h i : Fin 8) :
    envTransition 8 (unitCircleVec (dirAngle 8 h)) i = if h = i then 1 else 0 := by
  rw [envTransition_eq_dirHatTransition 8 (dirAngle_mem_Ico (by decide) h) i,
    dirHatTransition_def, ← dirAngle_def]
  rcases eq_or_ne h i with rfl | hne
  · rw [ite_eq_left_iff.mpr fun h0 ↦ False.elim (h0 rfl), circularAngleDist_self,
      angularHatWeight_eq_of_le (by positivity), mul_zero, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hne h0)]
    refine angularHatWeight_eq_zero_of_ge ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : (h : ℕ) < 8 := h.isLt
    have h2 : (i : ℕ) < 8 := i.isLt
    have hne_val : (h : ℕ) ≠ (i : ℕ) := fun hv ↦ hne (Fin.ext hv)
    set d : ℕ := if (h : ℕ) ≤ (i : ℕ) then (i : ℕ) - (h : ℕ) else (h : ℕ) - (i : ℕ)
    have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
    have hd7 : d ≤ 7 := by dsimp [d]; split_ifs <;> omega
    have hd1_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd7_real : (d : ℝ) ≤ 7 := by exact_mod_cast hd7
    have habs : |dirAngle 8 h - dirAngle 8 i| = (d : ℝ) * (Real.pi / 4) := by
      rw [dirAngle_eight_eq h, dirAngle_eight_eq i]
      dsimp [d]
      split_ifs with hle
      · have hsub : (h : ℝ) * (Real.pi / 4) - (i : ℝ) * (Real.pi / 4) =
            -(((i : ℕ) - (h : ℕ) : ℕ) : ℝ) * (Real.pi / 4) := by
          rw [Nat.cast_sub hle]
          ring
        rw [hsub, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      · have hlt : (i : ℕ) ≤ (h : ℕ) := by omega
        have hsub : (h : ℝ) * (Real.pi / 4) - (i : ℝ) * (Real.pi / 4) =
            (((h : ℕ) - (i : ℕ) : ℕ) : ℝ) * (Real.pi / 4) := by
          rw [Nat.cast_sub hlt]
          ring
        rw [hsub, abs_of_nonneg (by positivity)]
    rw [circularAngleDist_def, habs]
    split_ifs
    · nlinarith
    · nlinarith

/-- Non-vacuity witness for `IsForwardPDESolution` in the eight-direction setting with positive
macroscopic density `1 / 2`, stress `ε = 1`, and density-gradient-coupled peer transition kernel
`interactionTransitionTensor 8 (fun h ↦ fderiv ℝ (ρ t) x (walkingDir 8 h))`. -/
theorem exists_isForwardPDESolution_eight :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ)
      (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsForwardPDESolution A B f ε Set.univ ∧
        (∀ t x, localDensity (f t x) = 1 / 2) ∧
        (∀ t x, ε t x = 1) ∧
        (∀ t x h, (∑ i : Fin 8, A t x h i) = 1) ∧
        (∀ ρ t x h k, (∑ i : Fin 8, B ρ t x (ε t x) h k i) = 1) := by
  let A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ :=
    fun _ _ h i ↦ envTransition 8 (unitCircleVec (dirAngle 8 h)) i
  let B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ :=
    fun ρ t x ↦ interactionTransitionTensor 8 (fun h ↦ fderiv ℝ (ρ t) x (walkingDir 8 h))
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ _ ↦ 1 / 16
  let ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  have hA_stoch : ∀ t x h, (∑ i : Fin 8, A t x h i) = 1 := fun _ _ h ↦
    sum_envTransition_eight_eq_one (norm_unitCircleVec _)
  have hB_stoch : ∀ ρ t x h k, (∑ i : Fin 8, B ρ t x (ε t x) h k i) = 1 := by
    intro ρ t x h k
    refine sum_interactionTransitionTensor_eight_eq_one
      (fun h ↦ fderiv ℝ (ρ t) x (walkingDir 8 h)) ⟨zero_le_one, le_rfl⟩ h k ?_
    intro ⟨h12, _⟩
    norm_num at h12
  have hB_diag : ∀ h k i : Fin 8,
      interactionTransitionTensor 8 (fun _ ↦ 0) 1 h k i = if k = i then 1 else 0 := by
    intro h k i
    rw [interactionTransitionTensor_def, interactionTransition_eq_angularHatWeight,
      interactionDot_eq_inner (norm_unitCircleVec _) (norm_congestionAvoidDir _ _ _)]
    · have hdir : interactionPreferredDir 1 (unitCircleVec (dirAngle 8 k))
          (congestionAvoidDir 8 (fun _ ↦ 0) h) = unitCircleVec (dirAngle 8 k) := by
        have hvec : interactionPreferredVec 1 (unitCircleVec (dirAngle 8 k))
            (congestionAvoidDir 8 (fun _ ↦ 0) h) = unitCircleVec (dirAngle 8 k) := by
          rw [interactionPreferredVec_def, one_smul, sub_self, zero_smul, add_zero]
        rw [interactionPreferredDir_def, hvec, norm_unitCircleVec, inv_one, one_smul]
      rw [hdir, dirAngle_def 8 i, ← envTransition_def, envTransition_eight_self_eq_ite k i]
    · rw [interactionPreferredVec_def, one_smul, sub_self, zero_smul, add_zero]
      exact unitCircleVec_ne_zero _
  refine ⟨A, B, f, ε, ?_, ?_, fun _ _ ↦ rfl, hA_stoch, hB_stoch⟩
  · intro t x _ i
    refine ⟨0, 0, hasDerivAt_const t (1 / 16 : ℝ),
      hasFDerivAt_const (kineticFlux 8 (fun _ ↦ (1 / 16 : ℝ)) i) x, ?_⟩
    simp only [zero_apply, PiLp.zero_apply, add_zero]
    rw [netInteraction_def, envInteraction_def, peerInteraction_def, interactionQuadVec_def]
    have hsumA : (∑ h : Fin 8, A t x h i * f t x h) = 1 / 16 := by
      simp only [A, f, envTransition_eight_self_eq_ite]
      simp
    have hgrad_zero : (fun h : Fin 8 ↦
        fderiv ℝ (fun y ↦ localDensity (f t y)) x (walkingDir 8 h)) = fun _ ↦ 0 := by
      ext h
      have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ localDensity (f t y)) =
          fun _ ↦ (1 / 2 : ℝ) := by
        ext y
        rw [localDensity_def]
        norm_num
      rw [hconst, fderiv_const_apply]
      simp
    have hB_eval : B (fun s y ↦ localDensity (f s y)) t x (ε t x) =
        interactionTransitionTensor 8 (fun _ ↦ 0) 1 := by
      dsimp only [B, ε]
      rw [hgrad_zero]
    have hsumB : (∑ h : Fin 8, ∑ k : Fin 8,
        B (fun s y ↦ localDensity (f s y)) t x (ε t x) h k i * f t x h * f t x k) =
        1 / 32 := by
      rw [hB_eval]
      simp only [f, hB_diag]
      simp
      norm_num
    have hrho : localDensity (f t x) = 1 / 2 := by
      rw [localDensity_def]
      norm_num
    rw [hsumA, hsumB, hrho]
    norm_num
  · intro t x
    rw [localDensity_def]
    norm_num

end ContinuousKineticSection

section TimeContinuousInverseSection

/-! ### Time-continuous inverse crowd dynamics problem -/

/-- Time-continuous data mismatch objective measuring squared `L^2(Ω)` density error across
observation times `τ_k`. -/
noncomputable def continuousDataMismatch (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ)
    (ρ ρ_v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin N, ∫ x in W.domain, (ρ (τ k) x - ρ_v (τ k) x) ^ 2

/-- Definitional equation for `continuousDataMismatch`. -/
theorem continuousDataMismatch_def (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ)
    (ρ ρ_v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousDataMismatch W N τ ρ ρ_v =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∫ x in W.domain, (ρ (τ k) x - ρ_v (τ k) x) ^ 2 := rfl

/-- Evaluation lemma for `continuousDataMismatch`. -/
@[simp, grind =]
theorem continuousDataMismatch_apply (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ)
    (ρ ρ_v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousDataMismatch W N τ ρ ρ_v =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∫ x in W.domain, (ρ (τ k) x - ρ_v (τ k) x) ^ 2 := rfl

/-- Time-continuous Tikhonov regularization functional penalizing squared `L^2(Ω)` deviation from
a reference stress distribution `ε_ref`. -/
noncomputable def continuousTikhonovReg (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (ξ / 2) * ∑ k : Fin N, ∫ x in W.domain, (ε (τ k) x - ε_ref (τ k) x) ^ 2

/-- Definitional equation for `continuousTikhonovReg`. -/
theorem continuousTikhonovReg_def (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousTikhonovReg W N τ ξ ε ε_ref =
      (ξ / 2) * ∑ k : Fin N, ∫ x in W.domain, (ε (τ k) x - ε_ref (τ k) x) ^ 2 := rfl

/-- Evaluation lemma for `continuousTikhonovReg`. -/
@[simp, grind =]
theorem continuousTikhonovReg_apply (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousTikhonovReg W N τ ξ ε ε_ref =
      (ξ / 2) * ∑ k : Fin N, ∫ x in W.domain, (ε (τ k) x - ε_ref (τ k) x) ^ 2 := rfl

/-- Regularized time-continuous inverse objective combining data mismatch and Tikhonov
regularization. -/
noncomputable def continuousRegObjective (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ρ ρ_v ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  continuousDataMismatch W N τ ρ ρ_v + continuousTikhonovReg W N τ ξ ε ε_ref

/-- Definitional equation for `continuousRegObjective`. -/
theorem continuousRegObjective_def (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ρ ρ_v ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousRegObjective W N τ ξ ρ ρ_v ε ε_ref =
      continuousDataMismatch W N τ ρ ρ_v + continuousTikhonovReg W N τ ξ ε ε_ref := rfl

/-- Evaluation lemma for `continuousRegObjective`. -/
@[simp, grind =]
theorem continuousRegObjective_apply (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ρ ρ_v ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousRegObjective W N τ ξ ρ ρ_v ε ε_ref =
      continuousDataMismatch W N τ ρ ρ_v + continuousTikhonovReg W N τ ξ ε ε_ref := rfl

/-- Admissible spatial control set of a.e. strongly measurable functions taking values in `[0, 1]`
almost everywhere on `W.domain`. -/
def admissibleControlSet (W : WalkableDomain) : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {ε | MeasureTheory.AEStronglyMeasurable ε (MeasureTheory.volume.restrict W.domain) ∧
    ∀ᵐ x ∂(MeasureTheory.volume.restrict W.domain), ε x ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equation for `admissibleControlSet`. -/
theorem admissibleControlSet_def (W : WalkableDomain) :
    admissibleControlSet W =
      {ε | MeasureTheory.AEStronglyMeasurable ε (MeasureTheory.volume.restrict W.domain) ∧
        ∀ᵐ x ∂(MeasureTheory.volume.restrict W.domain), ε x ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `admissibleControlSet`. -/
@[simp, grind =]
theorem mem_admissibleControlSet_iff (W : WalkableDomain)
    (ε : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ε ∈ admissibleControlSet W ↔
      MeasureTheory.AEStronglyMeasurable ε (MeasureTheory.volume.restrict W.domain) ∧
        ∀ᵐ x ∂(MeasureTheory.volume.restrict W.domain), ε x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Nonnegativity of `continuousDataMismatch`. -/
theorem continuousDataMismatch_nonneg (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ)
    (ρ ρ_v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ continuousDataMismatch W N τ ρ ρ_v := by
  rw [continuousDataMismatch_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact MeasureTheory.integral_nonneg fun x ↦ sq_nonneg _

/-- Nonnegativity of `continuousTikhonovReg` for nonnegative regularization weight `0 ≤ ξ`. -/
theorem continuousTikhonovReg_nonneg (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ continuousTikhonovReg W N τ ξ ε ε_ref := by
  rw [continuousTikhonovReg_def]
  refine mul_nonneg (div_nonneg hξ (by norm_num)) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact MeasureTheory.integral_nonneg fun x ↦ sq_nonneg _

/-- Nonnegativity of `continuousRegObjective` for nonnegative regularization weight `0 ≤ ξ`. -/
theorem continuousRegObjective_nonneg (W : WalkableDomain) (N : ℕ) (τ : Fin N → ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (ρ ρ_v ε ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ continuousRegObjective W N τ ξ ρ ρ_v ε ε_ref := by
  rw [continuousRegObjective_def]
  exact add_nonneg (continuousDataMismatch_nonneg W N τ ρ ρ_v)
    (continuousTikhonovReg_nonneg W N τ hξ ε ε_ref)

/-- Convexity of the admissible control set `admissibleControlSet W`. -/
theorem convex_admissibleControlSet (W : WalkableDomain) :
    Convex ℝ (admissibleControlSet W) := by
  intro ε₁ hε₁ ε₂ hε₂ a b ha hb hab
  rw [mem_admissibleControlSet_iff] at hε₁ hε₂ ⊢
  refine ⟨(hε₁.1.const_smul a).add (hε₂.1.const_smul b), ?_⟩
  filter_upwards [hε₁.2, hε₂.2] with x hx₁ hx₂
  change a * ε₁ x + b * ε₂ x ∈ Set.Icc (0 : ℝ) 1
  refine ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩

/-- Every admissible control in `admissibleControlSet W` belongs to `L^∞(W.domain)`. -/
theorem memLp_top_of_mem_admissibleControlSet (W : WalkableDomain)
    {ε : EuclideanSpace ℝ (Fin 2) → ℝ} (hε : ε ∈ admissibleControlSet W) :
    MeasureTheory.MemLp ε ⊤ (MeasureTheory.volume.restrict W.domain) := by
  rw [mem_admissibleControlSet_iff] at hε
  refine MeasureTheory.memLp_top_of_bound hε.1 (1 : ℝ) ?_
  filter_upwards [hε.2] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

/-- Constrained minimizer predicate for the time-continuous inverse crowd dynamics problem:
`S` covers `W.domain` at all times, `ε` is admissible at all times, `(f, ε)` solves the forward
kinetic PDE on `S` (with peer transition kernel `B` coupled to `ρ = localDensity ∘ f`), and no
other admissible control-state pair `(f', ε')` achieves a strictly smaller regularized objective. -/
def IsTimeContinuousMinimizer {N_d : ℕ} (W : WalkableDomain)
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ρ_v ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t, ∀ x ∈ W.domain, (t, x) ∈ S) ∧
    (∀ t, ε t ∈ admissibleControlSet W) ∧
    IsForwardPDESolution A B f ε S ∧
    ∀ f' ε',
      (∀ t, ε' t ∈ admissibleControlSet W) →
      IsForwardPDESolution A B f' ε' S →
      continuousRegObjective W N τ ξ (fun t x ↦ localDensity (f t x)) ρ_v ε ε_ref ≤
        continuousRegObjective W N τ ξ (fun t x ↦ localDensity (f' t x)) ρ_v ε' ε_ref

/-- Definitional equation for `IsTimeContinuousMinimizer`. -/
theorem isTimeContinuousMinimizer_def {N_d : ℕ} (W : WalkableDomain)
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (N : ℕ) (τ : Fin N → ℝ) (ξ : ℝ)
    (ρ_v ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsTimeContinuousMinimizer W A B S N τ ξ ρ_v ε_ref f ε ↔
      (∀ t, ∀ x ∈ W.domain, (t, x) ∈ S) ∧
        (∀ t, ε t ∈ admissibleControlSet W) ∧
        IsForwardPDESolution A B f ε S ∧
        ∀ f' ε',
          (∀ t, ε' t ∈ admissibleControlSet W) →
          IsForwardPDESolution A B f' ε' S →
          continuousRegObjective W N τ ξ (fun t x ↦ localDensity (f t x)) ρ_v ε ε_ref ≤
            continuousRegObjective W N τ ξ (fun t x ↦ localDensity (f' t x)) ρ_v ε' ε_ref :=
  Iff.rfl

/-- Any feasible state-control pair attaining zero regularized objective is a global constrained
minimizer when `0 ≤ ξ`. -/
theorem isTimeContinuousMinimizer_of_objective_eq_zero {N_d : ℕ} (W : WalkableDomain)
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (N : ℕ) (τ : Fin N → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (ρ_v ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hS : ∀ t, ∀ x ∈ W.domain, (t, x) ∈ S)
    (hadm : ∀ t, ε t ∈ admissibleControlSet W)
    (hsol : IsForwardPDESolution A B f ε S)
    (hzero : continuousRegObjective W N τ ξ (fun t x ↦ localDensity (f t x)) ρ_v ε ε_ref = 0) :
    IsTimeContinuousMinimizer W A B S N τ ξ ρ_v ε_ref f ε := by
  refine ⟨hS, hadm, hsol, fun f' ε' _ _ ↦ ?_⟩
  rw [hzero]
  exact continuousRegObjective_nonneg W N τ hξ _ ρ_v ε' ε_ref

/-- Non-vacuity witness for `IsTimeContinuousMinimizer` on `unitDiskDomain` with positive
macroscopic density `1 / 2` and stress `ε = 1`. -/
theorem exists_isTimeContinuousMinimizer_eight :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ)
      (B : (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ)
      (ρ_v ε_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsTimeContinuousMinimizer unitDiskDomain A B (Set.univ ×ˢ unitDiskDomain.domain)
        1 (fun _ ↦ 0) 1 ρ_v ε_ref f ε := by
  rcases exists_isForwardPDESolution_eight with ⟨A, B, f, ε, hsol, _, hε, _, _⟩
  let ρ_v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ localDensity (f t x)
  refine ⟨A, B, ρ_v, ε, f, ε, ?_⟩
  refine isTimeContinuousMinimizer_of_objective_eq_zero unitDiskDomain A B
    (Set.univ ×ˢ unitDiskDomain.domain) 1 (fun _ ↦ 0) zero_le_one ρ_v ε f ε
    (fun _ _ hx ↦ ⟨trivial, hx⟩) ?_ (fun t x _ ↦ hsol t x trivial) ?_
  · intro t
    rw [mem_admissibleControlSet_iff]
    have hconst : ε t = fun _ ↦ (1 : ℝ) := funext (hε t)
    rw [hconst]
    exact ⟨MeasureTheory.aestronglyMeasurable_const,
      MeasureTheory.ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  · rw [continuousRegObjective_def, continuousDataMismatch_def, continuousTikhonovReg_def]
    simp [ρ_v]

end TimeContinuousInverseSection

section TimeDiscreteForwardSection

/-! ### Explicit time-discrete forward problem and CFL stability -/

/-- Explicit right-hand side `g^n_i` of the first-order time-discrete kinetic forward scheme. -/
noncomputable def discreteForwardRhs {N_d : ℕ} (dt : ℝ) (A : Fin N_d → Fin N_d → ℝ)
    (divJ f : Fin N_d → ℝ) (i : Fin N_d) : ℝ :=
  f i / dt - divJ i +
    (1 - localDensity f) * ((∑ h : Fin N_d, A h i * f h) - f i) -
    (localDensity f) ^ 2 * f i

/-- Definitional equation for `discreteForwardRhs`. -/
theorem discreteForwardRhs_def {N_d : ℕ} (dt : ℝ) (A : Fin N_d → Fin N_d → ℝ)
    (divJ f : Fin N_d → ℝ) (i : Fin N_d) :
    discreteForwardRhs dt A divJ f i =
      f i / dt - divJ i +
        (1 - localDensity f) * ((∑ h : Fin N_d, A h i * f h) - f i) -
        (localDensity f) ^ 2 * f i := rfl

/-- Evaluation lemma for `discreteForwardRhs`. -/
@[simp, grind =]
theorem discreteForwardRhs_apply {N_d : ℕ} (dt : ℝ) (A : Fin N_d → Fin N_d → ℝ)
    (divJ f : Fin N_d → ℝ) (i : Fin N_d) :
    discreteForwardRhs dt A divJ f i =
      f i / dt - divJ i +
        (1 - localDensity f) * ((∑ h : Fin N_d, A h i * f h) - f i) -
        (localDensity f) ^ 2 * f i := rfl

/-- Explicit single-step update `f^{n+1}_i` solving the time-discrete forward kinetic equation. -/
noncomputable def discreteForwardStep {N_d : ℕ} (dt : ℝ) (A : Fin N_d → Fin N_d → ℝ)
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) (divJ f : Fin N_d → ℝ)
    (ε : ℝ) (i : Fin N_d) : ℝ :=
  dt * (discreteForwardRhs dt A divJ f i + localDensity f * interactionQuadVec B f ε i)

/-- Definitional equation for `discreteForwardStep`. -/
theorem discreteForwardStep_def {N_d : ℕ} (dt : ℝ) (A : Fin N_d → Fin N_d → ℝ)
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) (divJ f : Fin N_d → ℝ)
    (ε : ℝ) (i : Fin N_d) :
    discreteForwardStep dt A B divJ f ε i =
      dt * (discreteForwardRhs dt A divJ f i +
        localDensity f * interactionQuadVec B f ε i) := rfl

/-- Evaluation lemma for `discreteForwardStep`. -/
@[simp, grind =]
theorem discreteForwardStep_apply {N_d : ℕ} (dt : ℝ) (A : Fin N_d → Fin N_d → ℝ)
    (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ) (divJ f : Fin N_d → ℝ)
    (ε : ℝ) (i : Fin N_d) :
    discreteForwardStep dt A B divJ f ε i =
      dt * (discreteForwardRhs dt A divJ f i +
        localDensity f * interactionQuadVec B f ε i) := rfl

/-- Equivalence between `f_next i = discreteForwardStep dt A B divJ f ε i` and the time-discrete
forward equation `f^{n+1} / Δt - ρ^n b(f^n, ε^{n+1}) = g^n` whenever `dt ≠ 0`. -/
theorem discreteForwardStep_eq_iff {N_d : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (A : Fin N_d → Fin N_d → ℝ) (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (divJ f f_next : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) :
    f_next i = discreteForwardStep dt A B divJ f ε i ↔
      f_next i / dt - localDensity f * interactionQuadVec B f ε i =
        discreteForwardRhs dt A divJ f i := by
  rw [discreteForwardStep_def]
  constructor
  · intro h
    rw [h, mul_div_cancel_left₀ _ hdt, add_sub_cancel_right]
  · intro h
    have hdiv : f_next i / dt =
        discreteForwardRhs dt A divJ f i + localDensity f * interactionQuadVec B f ε i :=
      eq_add_of_sub_eq h
    rw [← mul_div_cancel₀ (f_next i) hdt, hdiv]

/-- Existence and uniqueness of the next-step distribution `f^{n+1}` solving the time-discrete
forward equation whenever `dt ≠ 0`. -/
theorem existsUnique_discreteForwardStep {N_d : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (A : Fin N_d → Fin N_d → ℝ) (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (divJ f : Fin N_d → ℝ) (ε : ℝ) :
    ∃! f_next : Fin N_d → ℝ, ∀ i : Fin N_d,
      f_next i / dt - localDensity f * interactionQuadVec B f ε i =
        discreteForwardRhs dt A divJ f i := by
  refine ⟨discreteForwardStep dt A B divJ f ε, fun i ↦
    (discreteForwardStep_eq_iff hdt A B divJ f (discreteForwardStep dt A B divJ f ε) ε i).mp rfl,
    fun f_next h ↦ funext fun i ↦
      (discreteForwardStep_eq_iff hdt A B divJ f f_next ε i).mpr (h i)⟩

/-- Forward Euler form of `discreteForwardStep` for `dt ≠ 0`. -/
theorem discreteForwardStep_eq_euler_update {N_d : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (A : Fin N_d → Fin N_d → ℝ) (B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (divJ f : Fin N_d → ℝ) (ε : ℝ) (i : Fin N_d) :
    discreteForwardStep dt A B divJ f ε i =
      f i + dt * (-divJ i + netInteraction A B f ε i) := by
  rw [discreteForwardStep_def, discreteForwardRhs_def, netInteraction_def, envInteraction_def,
    peerInteraction_def]
  set S : ℝ := ∑ h : Fin N_d, A h i * f h
  set b : ℝ := interactionQuadVec B f ε i
  set ρ : ℝ := localDensity f
  field_simp [hdt]
  ring

/-- Discrete macroscopic mass balance: summing `discreteForwardStep` over all directions yields
`ρ^{n+1} = ρ^n - Δt ∑_i (∇ · J^n)_i` when `dt ≠ 0` and `A, B ε` are stochastic. -/
theorem sum_discreteForwardStep_eq {N_d : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    {A : Fin N_d → Fin N_d → ℝ} (hA : ∀ h, (∑ i : Fin N_d, A h i) = 1)
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ}
    (hB : ∀ h k, (∑ i : Fin N_d, B ε h k i) = 1)
    (divJ f : Fin N_d → ℝ) :
    localDensity (discreteForwardStep dt A B divJ f ε) =
      localDensity f - dt * ∑ i : Fin N_d, divJ i := by
  rw [localDensity_def]
  simp only [discreteForwardStep_eq_euler_update hdt A B divJ f ε, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib, sum_netInteraction_eq_zero hA hB f, add_zero]
  rw [← localDensity_def]
  ring

/-- CFL nonnegativity: if `f ≥ 0`, `localDensity f ≤ 1`, `A, B ε ≥ 0`, and the spatial transport
divergence satisfies `-divJ i ≥ -c_cfl * f i` with `dt * (c_cfl + 1) ≤ 1`, then
`discreteForwardStep dt A B divJ f ε i ≥ 0` for every direction `i`. -/
theorem discreteForwardStep_nonneg_of_cfl {N_d : ℕ} {dt : ℝ} (hdt : 0 < dt)
    {A : Fin N_d → Fin N_d → ℝ} (hA : ∀ h i, 0 ≤ A h i)
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ} (hB : ∀ h k i, 0 ≤ B ε h k i)
    {divJ f : Fin N_d → ℝ} (hf : ∀ i, 0 ≤ f i) (hρ : localDensity f ≤ 1)
    {c_cfl : ℝ} (hdiv : ∀ i, -c_cfl * f i ≤ -divJ i)
    (hdt_cfl : dt * (c_cfl + 1) ≤ 1) (i : Fin N_d) :
    0 ≤ discreteForwardStep dt A B divJ f ε i := by
  rw [discreteForwardStep_eq_euler_update hdt.ne', netInteraction_def, envInteraction_def,
    peerInteraction_def]
  set ρ : ℝ := localDensity f
  have hρ_nonneg : 0 ≤ ρ := localDensity_nonneg hf
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have hS : 0 ≤ ∑ h : Fin N_d, A h i * f h :=
    Finset.sum_nonneg fun h _ ↦ mul_nonneg (hA h i) (hf h)
  have hb : 0 ≤ interactionQuadVec B f ε i := interactionQuadVec_nonneg hB hf i
  have hdiv_dt : dt * (-c_cfl * f i) ≤ dt * (-divJ i) :=
    mul_le_mul_of_nonneg_left (hdiv i) hdt.le
  have hquad_le : 1 - ρ + ρ ^ 2 ≤ 1 := by
    nlinarith
  have hdt_quad : dt * (c_cfl + 1 - ρ + ρ ^ 2) ≤ 1 := by
    calc
      dt * (c_cfl + 1 - ρ + ρ ^ 2) ≤ dt * (c_cfl + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hdt.le
      _ ≤ 1 := hdt_cfl
  have hcoeff : 0 ≤ 1 - dt * (c_cfl + 1 - ρ + ρ ^ 2) := sub_nonneg.mpr hdt_quad
  have hself : 0 ≤ f i * (1 - dt * (c_cfl + 1 - ρ + ρ ^ 2)) :=
    mul_nonneg (hf i) hcoeff
  have hgain1 : 0 ≤ dt * ((1 - ρ) * ∑ h : Fin N_d, A h i * f h) :=
    mul_nonneg hdt.le (mul_nonneg h1ρ hS)
  have hgain2 : 0 ≤ dt * (ρ * interactionQuadVec B f ε i) :=
    mul_nonneg hdt.le (mul_nonneg hρ_nonneg hb)
  nlinarith

/-- Density upper-bound invariance: if `localDensity f ≤ 1`, `A, B ε` are stochastic, and the net
flux divergence has nonnegative sum `0 ≤ ∑ i, divJ i` (in particular when `divJ = 0`), then
`localDensity (discreteForwardStep dt A B divJ f ε) ≤ 1`. -/
theorem localDensity_discreteForwardStep_le_one {N_d : ℕ} {dt : ℝ} (hdt : 0 < dt)
    {A : Fin N_d → Fin N_d → ℝ} (hA : ∀ h, (∑ i : Fin N_d, A h i) = 1)
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ}
    (hB : ∀ h k, (∑ i : Fin N_d, B ε h k i) = 1)
    {divJ f : Fin N_d → ℝ} (hρ : localDensity f ≤ 1)
    (hdiv : 0 ≤ ∑ i : Fin N_d, divJ i) :
    localDensity (discreteForwardStep dt A B divJ f ε) ≤ 1 := by
  rw [sum_discreteForwardStep_eq hdt.ne' hA hB divJ f]
  have hmul : 0 ≤ dt * ∑ i : Fin N_d, divJ i := mul_nonneg hdt.le hdiv
  linarith

/-- Full `[0, 1]` density invariance under the CFL condition and nonnegative net flux divergence. -/
theorem localDensity_discreteForwardStep_mem_Icc {N_d : ℕ} {dt : ℝ} (hdt : 0 < dt)
    {A : Fin N_d → Fin N_d → ℝ} (hA_nonneg : ∀ h i, 0 ≤ A h i)
    (hA_sum : ∀ h, (∑ i : Fin N_d, A h i) = 1)
    {B : ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ} {ε : ℝ}
    (hB_nonneg : ∀ h k i, 0 ≤ B ε h k i)
    (hB_sum : ∀ h k, (∑ i : Fin N_d, B ε h k i) = 1)
    {divJ f : Fin N_d → ℝ} (hf : ∀ i, 0 ≤ f i) (hρ : localDensity f ≤ 1)
    {c_cfl : ℝ} (hdiv : ∀ i, -c_cfl * f i ≤ -divJ i)
    (hdt_cfl : dt * (c_cfl + 1) ≤ 1) (hdiv_sum : 0 ≤ ∑ i : Fin N_d, divJ i) :
    localDensity (discreteForwardStep dt A B divJ f ε) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨localDensity_nonneg
      (discreteForwardStep_nonneg_of_cfl hdt hA_nonneg hB_nonneg hf hρ hdiv hdt_cfl),
    localDensity_discreteForwardStep_le_one hdt hA_sum hB_sum hρ hdiv_sum⟩

end TimeDiscreteForwardSection

end Papers.arxiv_2411_12974
