module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.Model
public import TauCeti.Probability.Independence.CondExp
public import TauCeti.Probability.Independence.Filtration

import Mathlib.Probability.HasLawExists

/-!
# Gaussian Shock Probability Space and Markovian Policy Trajectories

Canonical Gaussian shock probability spaces and finite-horizon rollouts of the factor process
$\bm{f}_{t+1}$, excess return process $\bm{b}_{t+1}$, normalized attention signal
$\tilde{\bm{s}}_{t+}$, state $x_t$, remaining attention resource $\Lambda_t$, and finite-horizon
cost objective under Markovian feedback policies $(\bm{\lambda}, \bm{u})$ (Section 2 of Cui, Gao,
and Kong, `arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.PeriodShockSpace`, `Papers.arxiv_2403_18528.periodShockLaw`,
  `Papers.arxiv_2403_18528.GaussianShockSpace`,
  `Papers.arxiv_2403_18528.exists_gaussianShockSpace`: canonical product Gaussian probability
  space carrying mutually independent shocks $(\bm{\eta}_{t+1}, \bm{\epsilon}_{t+1},
  \tilde{\bm{v}}_{t+1})$ across periods `t : Fin T` and proof of nonemptiness.
- `Papers.arxiv_2403_18528.AttentionPolicy`, `Papers.arxiv_2403_18528.AdmissiblePolicy`:
  Borel-measurable feedback attention and control policies $(\bm{\lambda}, \bm{u})$.
- `Papers.arxiv_2403_18528.GaussianShockSpace.factor`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.returnVec`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.remBudget`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.periodSignal`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.statePath`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.totalCost`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.costToGo`: dynamical rollouts and cost-to-go
  functionals together with shock-filtration adaptation and independence.

## Source correspondence

- Section 2 (`MMV_learning_one_column.tex`, lines 66–128), problems $(P_C)$ and $(P_{AC})$,
  state/factor/attention dynamics, and period timeline (`fig:period-t`): all declarations in this
  module.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2403_18528

section MeasurabilityHelpers

/-- Joint Borel measurability of `(M, v) ↦ M *ᵥ v` on `Fin k`. -/
lemma measurable_fin_matrix_mulVec (k : ℕ) :
    Measurable (fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) ↦ p.1 *ᵥ p.2) := by
  rw [measurable_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp measurable_snd)

/-- Joint Borel measurability of Euclidean dot product `(u, v) ↦ u ⬝ᵥ v` on `Fin n`. -/
lemma measurable_fin_dotProduct (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)

end MeasurabilityHelpers

section ShocksAndSpace

/-- Period-`t` shock state space: triple `(η_{t+1}, ε_{t+1}, ṽ_{t+1})` in Euclidean spaces. -/
abbrev PeriodShockSpace (n k : ℕ) :=
  EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)

/-- Joint Gaussian law of a single period's independent shock triple
`(η_{t+1}, ε_{t+1}, ṽ_{t+1})`. -/
noncomputable def periodShockLaw {n k T : ℕ} (P : AttentionLQProblem n k T) :
    Measure (PeriodShockSpace n k) :=
  (multivariateGaussian 0 P.sigmaEta).prod
    ((multivariateGaussian 0 P.sigmaEps).prod (multivariateGaussian 0 P.signalBaseCov))

/-- Definitional unfolding of `periodShockLaw`. -/
lemma periodShockLaw_def {n k T : ℕ} (P : AttentionLQProblem n k T) :
    periodShockLaw P = (multivariateGaussian 0 P.sigmaEta).prod
      ((multivariateGaussian 0 P.sigmaEps).prod (multivariateGaussian 0 P.signalBaseCov)) :=
  rfl

/-- `periodShockLaw P` is a probability measure as a product of Gaussian measures. -/
instance isProbabilityMeasure_periodShockLaw {n k T : ℕ} (P : AttentionLQProblem n k T) :
    IsProbabilityMeasure (periodShockLaw P) := by
  rw [periodShockLaw_def]
  infer_instance

/-- Probability space supporting i.i.d. period shock triples
`(η_{t+1}, ε_{t+1}, ṽ_{t+1}) ~ N(0, Σ_η) ⊗ N(0, Σ_ε) ⊗ N(0, R)` (`t : Fin T`). -/
structure GaussianShockSpace {n k T : ℕ} (P : AttentionLQProblem n k T) where
  /-- Sample space $\Omega$. -/
  Ω : Type
  /-- Ambient $\sigma$-algebra on $\Omega$. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure on $\Omega$. -/
  prob : Measure Ω
  /-- `prob` is a probability measure. -/
  [isProb : IsProbabilityMeasure prob]
  /-- Factor innovations $\bm{\eta}_{t+1}$ (`t : Fin T`). -/
  eta : Fin T → Ω → Fin k → ℝ
  /-- Idiosyncratic return noises $\bm{\epsilon}_{t+1}$ (`t : Fin T`). -/
  eps : Fin T → Ω → Fin n → ℝ
  /-- Normalized attention signal noises $\tilde{\bm{v}}_{t+1}$ (`t : Fin T`). -/
  vNorm : Fin T → Ω → Fin k → ℝ
  /-- Measurability of $\bm{\eta}_{t+1}$. -/
  measurable_eta : ∀ t, Measurable (eta t)
  /-- Measurability of $\bm{\epsilon}_{t+1}$. -/
  measurable_eps : ∀ t, Measurable (eps t)
  /-- Measurability of $\tilde{\bm{v}}_{t+1}$. -/
  measurable_vNorm : ∀ t, Measurable (vNorm t)
  /-- Joint product Gaussian law of each period's shock triple `(η_t, ε_t, ṽ_t)`. -/
  hasLaw_period : ∀ t,
    HasLaw (fun ω ↦ (WithLp.toLp 2 (eta t ω), WithLp.toLp 2 (eps t ω),
      WithLp.toLp 2 (vNorm t ω))) (periodShockLaw P) prob
  /-- Mutual independence of period shock triples across `t : Fin T`. -/
  iIndepFun_period :
    iIndepFun (fun t ω ↦ (WithLp.toLp 2 (eta t ω), WithLp.toLp 2 (eps t ω),
      WithLp.toLp 2 (vNorm t ω))) prob

attribute [instance] GaussianShockSpace.mΩ GaussianShockSpace.isProb

/-- Existence of a canonical `GaussianShockSpace P` for every problem specification `P`. -/
theorem exists_gaussianShockSpace {n k T : ℕ} (P : AttentionLQProblem n k T) :
    Nonempty (GaussianShockSpace P) := by
  obtain ⟨Ω, mΩ, μ, X, hmeas, hlaw, hindep, hprob⟩ :=
    ProbabilityTheory.exists_iid (Fin T) (periodShockLaw P)
  refine ⟨⟨Ω, μ,
    (fun t ω ↦ (X t ω).1.ofLp),
    (fun t ω ↦ (X t ω).2.1.ofLp),
    (fun t ω ↦ (X t ω).2.2.ofLp), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t; exact (WithLp.measurable_ofLp 2 (Fin k → ℝ)).comp (measurable_fst.comp (hmeas t))
  · intro t
    exact (WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
      (measurable_fst.comp (measurable_snd.comp (hmeas t)))
  · intro t
    exact (WithLp.measurable_ofLp 2 (Fin k → ℝ)).comp
      (measurable_snd.comp (measurable_snd.comp (hmeas t)))
  · intro t; simpa using hlaw t
  · simpa using hindep

end ShocksAndSpace

section PoliciesAndDynamics

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Period-`t` attention allocation policy mapping `(Λ_t, f_t)` measurably into the feasible
attention simplex `attentionSimplex k Λ_t`. -/
structure AttentionPolicy (k T : ℕ) where
  /-- Allocation map `(t, Λ, f) ↦ λ_t(Λ, f)`. -/
  alloc : Fin T → ℝ → (Fin k → ℝ) → (Fin k → ℝ)
  /-- Borel measurability of `alloc t` for every period `t`. -/
  measurable_alloc : ∀ t, Measurable (Function.uncurry (alloc t))
  /-- Nonnegativity and budget feasibility $\bm{\lambda}_t \in \Delta_{\mathrm{att}}(\Lambda)$
  whenever $\Lambda \ge 0$. -/
  mem_simplex : ∀ t {Λ : ℝ}, 0 ≤ Λ → ∀ f, alloc t Λ f ∈ attentionSimplex k Λ

/-- Full Markovian admissible attention and control policy pair $(\bm{\lambda}, \bm{u})$ for
$(P_{AC})$, where control at period `t+` is a Borel-measurable function of the period-`t+`
state-signal tuple `(x_t, Λ_t, f_t, sNorm_t)`. -/
structure AdmissiblePolicy (n k T : ℕ) where
  /-- Attention allocation policy $\bm{\lambda}_t(\Lambda_t, \bm{f}_t)$. -/
  attn : AttentionPolicy k T
  /-- Control policy $\bm{u}_{t+}(x_t, \Lambda_t, \bm{f}_t, \tilde{\bm{s}}_{t+})$. -/
  ctrl : Fin T → ℝ → ℝ → (Fin k → ℝ) → (Fin k → ℝ) → (Fin n → ℝ)
  /-- Borel measurability of `ctrl t` on the state-signal tuple. -/
  measurable_ctrl : ∀ t, Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
    ctrl t z.1.1.1 z.1.1.2 z.1.2 z.2)

namespace GaussianShockSpace

variable {P} (S : GaussianShockSpace P)

/-- Factor sequence $\bm{f}_t$ driven by innovations $\bm{\eta}$:
$\bm{f}_0$ is given and $\bm{f}_{t+1} = (\bm{I} - \bm{\Phi})\bm{f}_t + \bm{\eta}_{t+1}$. -/
def factor (ω : S.Ω) : ℕ → Fin k → ℝ
  | 0 => P.f0
  | t + 1 =>
    if ht : t < T then (1 - P.phi) *ᵥ factor ω t + S.eta ⟨t, ht⟩ ω
    else factor ω t

/-- Definitional unfolding of `factor`. -/
lemma factor_def (ω : S.Ω) (t : ℕ) :
    S.factor ω t = match t with
      | 0 => P.f0
      | s + 1 => if hs : s < T then (1 - P.phi) *ᵥ S.factor ω s + S.eta ⟨s, hs⟩ ω
        else S.factor ω s := by
  cases t <;> rfl

/-- Definitional unfolding of `factor` at `0`. -/
lemma factor_zero (ω : S.Ω) : S.factor ω 0 = P.f0 := rfl

/-- Definitional unfolding of `factor` at `t + 1`. -/
lemma factor_succ (ω : S.Ω) {t : ℕ} (ht : t < T) :
    S.factor ω (t + 1) = (1 - P.phi) *ᵥ S.factor ω t + S.eta ⟨t, ht⟩ ω := by
  simp [factor, ht]

/-- Definitional unfolding of `factor` at `t + 1` for `¬ t < T`. -/
lemma factor_succ_ge (ω : S.Ω) {t : ℕ} (ht : ¬ t < T) :
    S.factor ω (t + 1) = S.factor ω t := by
  simp [factor, ht]

/-- Excess return vector $\bm{b}_{t+1} = \bm{c} + \bm{D}\bm{f}_{t+1} + \bm{\epsilon}_{t+1}$ for
`t : Fin T`. -/
def returnVec (t : Fin T) (ω : S.Ω) : Fin n → ℝ :=
  P.c + P.D *ᵥ S.factor ω (t.1 + 1) + S.eps t ω

/-- Definitional unfolding of `returnVec`. -/
lemma returnVec_def (t : Fin T) (ω : S.Ω) :
    S.returnVec t ω = P.c + P.D *ᵥ S.factor ω (t.1 + 1) + S.eps t ω := rfl

/-- Remaining attention budget $\Lambda_t$ along policy `π`:
$\Lambda_0$ is given and $\Lambda_{t+1} = \Lambda_t - \sum_j \lambda_{j,t}(\Lambda_t, \bm{f}_t)$. -/
def remBudget (π : AttentionPolicy k T) (ω : S.Ω) : ℕ → ℝ
  | 0 => P.lambda0
  | t + 1 =>
    if ht : t < T then
      let Λt := remBudget π ω t
      Λt - ∑ j, π.alloc ⟨t, ht⟩ Λt (S.factor ω t) j
    else remBudget π ω t

/-- Definitional unfolding of `remBudget`. -/
lemma remBudget_def (π : AttentionPolicy k T) (ω : S.Ω) (t : ℕ) :
    S.remBudget π ω t = match t with
      | 0 => P.lambda0
      | s + 1 =>
        if hs : s < T then
          let Λs := S.remBudget π ω s
          Λs - ∑ j, π.alloc ⟨s, hs⟩ Λs (S.factor ω s) j
        else S.remBudget π ω s := by
  cases t <;> rfl

/-- Definitional unfolding of `remBudget` at `0`. -/
lemma remBudget_zero (π : AttentionPolicy k T) (ω : S.Ω) :
    S.remBudget π ω 0 = P.lambda0 := rfl

/-- Definitional unfolding of `remBudget` at `t + 1` for `t < T`. -/
lemma remBudget_succ (π : AttentionPolicy k T) (ω : S.Ω) {t : ℕ} (ht : t < T) :
    S.remBudget π ω (t + 1) =
      S.remBudget π ω t - ∑ j, π.alloc ⟨t, ht⟩ (S.remBudget π ω t) (S.factor ω t) j := by
  simp [remBudget, ht]

/-- Definitional unfolding of `remBudget` at `t + 1` for `¬ t < T`. -/
lemma remBudget_succ_ge (π : AttentionPolicy k T) (ω : S.Ω) {t : ℕ} (ht : ¬ t < T) :
    S.remBudget π ω (t + 1) = S.remBudget π ω t := by
  simp [remBudget, ht]

/-- Chosen attention vector $\bm{\lambda}_t(\omega)$ at period `t : Fin T` under policy `π`. -/
def chosenAttn (π : AttentionPolicy k T) (t : Fin T) (ω : S.Ω) : Fin k → ℝ :=
  π.alloc t (S.remBudget π ω t.1) (S.factor ω t.1)

/-- Definitional unfolding of `chosenAttn`. -/
lemma chosenAttn_def (π : AttentionPolicy k T) (t : Fin T) (ω : S.Ω) :
    S.chosenAttn π t ω = π.alloc t (S.remBudget π ω t.1) (S.factor ω t.1) := rfl

/-- Period-`t` normalized signal $\tilde{\bm{s}}_{t+}(\bm{\lambda}_t) =
\bm{H}(\bm{\lambda}_t)\bm{f}_{t+1} + \tilde{\bm{v}}_{t+1}$ for `t : Fin T`. -/
noncomputable def periodSignal (π : AttentionPolicy k T) (t : Fin T) (ω : S.Ω) : Fin k → ℝ :=
  signalObsMat P.theta (S.chosenAttn π t ω) *ᵥ S.factor ω (t.1 + 1) + S.vNorm t ω

/-- Definitional unfolding of `periodSignal`. -/
lemma periodSignal_def (π : AttentionPolicy k T) (t : Fin T) (ω : S.Ω) :
    S.periodSignal π t ω =
      signalObsMat P.theta (S.chosenAttn π t ω) *ᵥ S.factor ω (t.1 + 1) + S.vNorm t ω := rfl

/-- State trajectory $x_t$ generated by an admissible policy `pol`:
$x_0$ is given and $x_{t+1} = a_{t+1} x_t + \bm{b}_{t+1}^\top \bm{u}_{t+}$. -/
noncomputable def statePath (pol : AdmissiblePolicy n k T) (ω : S.Ω) : ℕ → ℝ
  | 0 => P.x0
  | t + 1 =>
    if ht : t < T then
      let xt := statePath pol ω t
      let Λt := S.remBudget pol.attn ω t
      let ft := S.factor ω t
      let st := S.periodSignal pol.attn ⟨t, ht⟩ ω
      let ut := pol.ctrl ⟨t, ht⟩ xt Λt ft st
      P.a ⟨t, ht⟩ * xt + S.returnVec ⟨t, ht⟩ ω ⬝ᵥ ut
    else statePath pol ω t

/-- Period-`t` chosen control vector $\bm{u}_{t+}(\omega)$ evaluated at the policy rollout. -/
noncomputable def policyCtrl (pol : AdmissiblePolicy n k T) (t : Fin T) (ω : S.Ω) : Fin n → ℝ :=
  pol.ctrl t (S.statePath pol ω t.1) (S.remBudget pol.attn ω t.1) (S.factor ω t.1)
    (S.periodSignal pol.attn t ω)

/-- Definitional unfolding of `policyCtrl`. -/
lemma policyCtrl_def (pol : AdmissiblePolicy n k T) (t : Fin T) (ω : S.Ω) :
    S.policyCtrl pol t ω =
      pol.ctrl t (S.statePath pol ω t.1) (S.remBudget pol.attn ω t.1) (S.factor ω t.1)
        (S.periodSignal pol.attn t ω) := rfl

/-- Definitional unfolding of `statePath` at `0`. -/
lemma statePath_zero (pol : AdmissiblePolicy n k T) (ω : S.Ω) :
    S.statePath pol ω 0 = P.x0 := rfl

/-- Definitional unfolding of `statePath` at `t + 1`. -/
lemma statePath_succ (pol : AdmissiblePolicy n k T) (ω : S.Ω) {t : ℕ} (ht : t < T) :
    S.statePath pol ω (t + 1) =
      P.a ⟨t, ht⟩ * S.statePath pol ω t +
        S.returnVec ⟨t, ht⟩ ω ⬝ᵥ S.policyCtrl pol ⟨t, ht⟩ ω := by
  simp [statePath, ht, policyCtrl]

/-- Definitional unfolding of `statePath` at `t + 1` for `¬ t < T`. -/
lemma statePath_succ_ge (pol : AdmissiblePolicy n k T) (ω : S.Ω) {t : ℕ} (ht : ¬ t < T) :
    S.statePath pol ω (t + 1) = S.statePath pol ω t := by
  simp [statePath, ht]

/-- Finite-horizon total cost functional inside the expectation in $(P_{AC})$:
$\sum_{t=0}^{T-1} \begin{pmatrix} \bm{u}_{t+} & x_t \end{pmatrix} \bm{B}_t
\begin{pmatrix} \bm{u}_{t+} \\ x_t \end{pmatrix} + q_T x_T^2$. -/
noncomputable def totalCost (pol : AdmissiblePolicy n k T) (ω : S.Ω) : ℝ :=
  (∑ t : Fin T, P.stageCost t (S.policyCtrl pol t ω) (S.statePath pol ω t.1)) +
    P.qT * (S.statePath pol ω T) ^ 2

/-- Definitional unfolding of `totalCost`. -/
lemma totalCost_def (pol : AdmissiblePolicy n k T) (ω : S.Ω) :
    S.totalCost pol ω =
      (∑ t : Fin T, P.stageCost t (S.policyCtrl pol t ω) (S.statePath pol ω t.1)) +
        P.qT * (S.statePath pol ω T) ^ 2 := rfl

/-- Remaining cost-to-go from period `t` onward (`t ≤ T`):
$\sum_{s=t}^{T-1} \text{stageCost}_s(\bm{u}_{s+}, x_s) + q_T x_T^2$. -/
noncomputable def costToGo (pol : AdmissiblePolicy n k T) (t : ℕ) (ω : S.Ω) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t ≤ s.1),
      P.stageCost s (S.policyCtrl pol s ω) (S.statePath pol ω s.1)) +
    P.qT * (S.statePath pol ω T) ^ 2

lemma totalCost_nonneg (pol : AdmissiblePolicy n k T) (ω : S.Ω) : 0 ≤ S.totalCost pol ω := by
  refine add_nonneg (Finset.sum_nonneg fun t _ ↦ P.stageCost_nonneg t _ _) ?_
  exact mul_nonneg P.qT_pos.le (sq_nonneg _)

lemma costToGo_zero (pol : AdmissiblePolicy n k T) (ω : S.Ω) :
    S.costToGo pol 0 ω = S.totalCost pol ω := by
  simp [costToGo, totalCost]

lemma costToGo_T (pol : AdmissiblePolicy n k T) (ω : S.Ω) :
    S.costToGo pol T ω = P.qT * (S.statePath pol ω T) ^ 2 := by
  have hempty : Finset.univ.filter (fun s : Fin T ↦ T ≤ s.1) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact not_le.mpr s.isLt
  simp [costToGo, hempty]

lemma costToGo_eq_stageCost_add (pol : AdmissiblePolicy n k T) (t : Fin T) (ω : S.Ω) :
    S.costToGo pol t.1 ω =
      P.stageCost t (S.policyCtrl pol t ω) (S.statePath pol ω t.1) +
        S.costToGo pol (t.1 + 1) ω := by
  have hsplit : Finset.univ.filter (fun s : Fin T ↦ t.1 ≤ s.1) =
      insert t (Finset.univ.filter (fun s : Fin T ↦ t.1 + 1 ≤ s.1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : t ∉ Finset.univ.filter (fun s : Fin T ↦ t.1 + 1 ≤ s.1) := by
    simp
  rw [costToGo, hsplit, Finset.sum_insert hnot, add_assoc, costToGo]

lemma remBudget_nonneg (π : AttentionPolicy k T) (ω : S.Ω) (t : ℕ) : 0 ≤ S.remBudget π ω t := by
  induction t with
  | zero => exact P.lambda0_nonneg
  | succ t ih =>
    dsimp [remBudget]
    split_ifs with ht
    · have hmem := π.mem_simplex ⟨t, ht⟩ ih (S.factor ω t)
      exact sub_nonneg.mpr hmem.2
    · exact ih

lemma chosenAttn_mem_simplex (π : AttentionPolicy k T) (t : Fin T) (ω : S.Ω) :
    S.chosenAttn π t ω ∈ attentionSimplex k (S.remBudget π ω t.1) :=
  π.mem_simplex t (S.remBudget_nonneg π ω t.1) (S.factor ω t.1)

/-- Period-`t` shock triple as a Euclidean product vector. -/
def periodShock (t : Fin T) (ω : S.Ω) : PeriodShockSpace n k :=
  (WithLp.toLp 2 (S.eta t ω), WithLp.toLp 2 (S.eps t ω), WithLp.toLp 2 (S.vNorm t ω))

/-- Definitional unfolding of `periodShock`. -/
lemma periodShock_def (t : Fin T) (ω : S.Ω) :
    S.periodShock t ω =
      (WithLp.toLp 2 (S.eta t ω), WithLp.toLp 2 (S.eps t ω), WithLp.toLp 2 (S.vNorm t ω)) :=
  rfl

lemma measurable_periodShock (t : Fin T) : Measurable (S.periodShock t) :=
  ((WithLp.measurable_toLp 2 _).comp (S.measurable_eta t)).prodMk
    (((WithLp.measurable_toLp 2 _).comp (S.measurable_eps t)).prodMk
      ((WithLp.measurable_toLp 2 _).comp (S.measurable_vNorm t)))

/-- Sub-$\sigma$-algebra generated by all period shock triples prior to time `t`. -/
@[instance_reducible]
def shockSigmaBefore (t : ℕ) : MeasurableSpace S.Ω :=
  ⨆ s ∈ {s : Fin T | s.1 < t}, MeasurableSpace.comap (S.periodShock s) inferInstance

lemma shockSigmaBefore_le (t : ℕ) : S.shockSigmaBefore t ≤ S.mΩ :=
  iSup₂_le fun s _ ↦ (S.measurable_periodShock s).comap_le

lemma shockSigmaBefore_mono {s t : ℕ} (hst : s ≤ t) :
    S.shockSigmaBefore s ≤ S.shockSigmaBefore t :=
  iSup₂_le fun u hu ↦ le_iSup₂ (f := fun u _ ↦
    MeasurableSpace.comap (S.periodShock u) inferInstance) u (lt_of_lt_of_le hu hst)

/-- Filtration $\mathcal{F}_t^{\mathrm{raw}}$ generated by shocks strictly prior to period `t`. -/
def shockFiltration : Filtration ℕ S.mΩ where
  seq := S.shockSigmaBefore
  mono' _ _ h := S.shockSigmaBefore_mono h
  le' t := S.shockSigmaBefore_le t

/-- Period-`t` shock triple `(eta t, eps t, vNorm t)` is independent of `shockSigmaBefore t.1`. -/
theorem indep_periodShock_shockSigmaBefore (t : Fin T) :
    Indep (MeasurableSpace.comap (S.periodShock t) inferInstance)
      (S.shockSigmaBefore t.1) S.prob := by
  have hdisj : Disjoint ({t} : Set (Fin T)) {s : Fin T | s.1 < t.1} := by
    rw [Set.disjoint_singleton_left]
    simp
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun s : Fin T ↦ (S.measurable_periodShock s).comap_le) S.iIndepFun_period.iIndep hdisj
  simpa [shockSigmaBefore, iSup_singleton] using hind

lemma measurable_factor (t : ℕ) : Measurable[S.shockSigmaBefore t] (fun ω ↦ S.factor ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp [factor]
    split_ifs with ht
    · have hih := ih.mono (S.shockSigmaBefore_mono t.le_succ) le_rfl
      have heta : Measurable[S.shockSigmaBefore (t + 1)] (S.eta ⟨t, ht⟩) := by
        have hm : Measurable (fun p : PeriodShockSpace n k ↦ p.1.ofLp) :=
          (WithLp.measurable_ofLp 2 _).comp measurable_fst
        have hle : MeasurableSpace.comap (S.periodShock ⟨t, ht⟩) inferInstance ≤
            S.shockSigmaBefore (t + 1) :=
          le_iSup₂ (f := fun u _ ↦
            MeasurableSpace.comap (S.periodShock u) inferInstance) ⟨t, ht⟩ (Nat.lt_succ_self t)
        exact (hm.comp (Measurable.of_comap_le le_rfl)).mono hle le_rfl
      have hmul : Measurable[S.shockSigmaBefore (t + 1)]
          (fun ω ↦ (1 - P.phi) *ᵥ S.factor ω t) :=
        ((continuous_const.matrix_mulVec continuous_id).measurable).comp hih
      exact hmul.add heta
    · exact ih.mono (S.shockSigmaBefore_mono t.le_succ) le_rfl

lemma measurable_factor_ambient (t : ℕ) : Measurable (fun ω ↦ S.factor ω t) :=
  (S.measurable_factor t).mono (S.shockSigmaBefore_le t) le_rfl

lemma measurable_remBudget (π : AttentionPolicy k T) (t : ℕ) :
    Measurable[S.shockSigmaBefore t] (fun ω ↦ S.remBudget π ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp [remBudget]
    split_ifs with ht
    · have hih := ih.mono (S.shockSigmaBefore_mono t.le_succ) le_rfl
      have hf := (S.measurable_factor t).mono (S.shockSigmaBefore_mono t.le_succ) le_rfl
      have hsum : Measurable[S.shockSigmaBefore (t + 1)]
          (fun ω ↦ ∑ j, π.alloc ⟨t, ht⟩ (S.remBudget π ω t) (S.factor ω t) j) :=
        Finset.measurable_sum _ fun j _ ↦
          (measurable_pi_apply j).comp ((π.measurable_alloc ⟨t, ht⟩).comp (hih.prodMk hf))
      exact hih.sub hsum
    · exact ih.mono (S.shockSigmaBefore_mono t.le_succ) le_rfl

lemma measurable_chosenAttn (π : AttentionPolicy k T) (t : Fin T) :
    Measurable[S.shockSigmaBefore t.1] (S.chosenAttn π t) :=
  (π.measurable_alloc t).comp ((S.measurable_remBudget π t.1).prodMk (S.measurable_factor t.1))

lemma measurable_chosenAttn_ambient (π : AttentionPolicy k T) (t : Fin T) :
    Measurable (S.chosenAttn π t) :=
  (S.measurable_chosenAttn π t).mono (S.shockSigmaBefore_le t.1) le_rfl

lemma measurable_periodSignal (π : AttentionPolicy k T) (t : Fin T) :
    Measurable (S.periodSignal π t) := by
  have hH : Measurable (fun ω ↦ signalObsMat P.theta (S.chosenAttn π t ω)) :=
    (continuous_signalObsMat P.theta).measurable.comp (S.measurable_chosenAttn_ambient π t)
  have hf : Measurable (fun ω ↦ S.factor ω (t.1 + 1)) := S.measurable_factor_ambient (t.1 + 1)
  exact ((measurable_fin_matrix_mulVec k).comp (hH.prodMk hf)).add (S.measurable_vNorm t)

lemma measurable_returnVec (t : Fin T) : Measurable (S.returnVec t) := by
  have hf : Measurable (fun ω ↦ S.factor ω (t.1 + 1)) := S.measurable_factor_ambient (t.1 + 1)
  have hD : Measurable (fun ω ↦ P.D *ᵥ S.factor ω (t.1 + 1)) :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp hf
  exact (measurable_const.add hD).add (S.measurable_eps t)

lemma measurable_statePath_before (pol : AdmissiblePolicy n k T) (t : ℕ) :
    Measurable[S.shockSigmaBefore t] (fun ω ↦ S.statePath pol ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp [statePath]
    split_ifs with ht
    · have ht1 := S.shockSigmaBefore_mono t.le_succ
      have hih := ih.mono ht1 le_rfl
      have hΛ := (S.measurable_remBudget pol.attn t).mono ht1 le_rfl
      have hf := (S.measurable_factor t).mono ht1 le_rfl
      have hle : MeasurableSpace.comap (S.periodShock ⟨t, ht⟩) inferInstance ≤
          S.shockSigmaBefore (t + 1) :=
        le_iSup₂ (f := fun u _ ↦
          MeasurableSpace.comap (S.periodShock u) inferInstance) ⟨t, ht⟩ (Nat.lt_succ_self t)
      have heps : Measurable[S.shockSigmaBefore (t + 1)] (S.eps ⟨t, ht⟩) :=
        (((WithLp.measurable_ofLp 2 _).comp (measurable_fst.comp measurable_snd)).comp
          (Measurable.of_comap_le le_rfl)).mono hle le_rfl
      have hv : Measurable[S.shockSigmaBefore (t + 1)] (S.vNorm ⟨t, ht⟩) :=
        (((WithLp.measurable_ofLp 2 _).comp (measurable_snd.comp measurable_snd)).comp
          (Measurable.of_comap_le le_rfl)).mono hle le_rfl
      have hlam : Measurable[S.shockSigmaBefore (t + 1)] (S.chosenAttn pol.attn ⟨t, ht⟩) :=
        (S.measurable_chosenAttn pol.attn ⟨t, ht⟩).mono ht1 le_rfl
      have hf1 : Measurable[S.shockSigmaBefore (t + 1)] (fun ω ↦ S.factor ω (t + 1)) :=
        S.measurable_factor (t + 1)
      have hH : Measurable[S.shockSigmaBefore (t + 1)]
          (fun ω ↦ signalObsMat P.theta (S.chosenAttn pol.attn ⟨t, ht⟩ ω)) :=
        (continuous_signalObsMat P.theta).measurable.comp hlam
      have hs : Measurable[S.shockSigmaBefore (t + 1)] (S.periodSignal pol.attn ⟨t, ht⟩) :=
        ((measurable_fin_matrix_mulVec k).comp (hH.prodMk hf1)).add hv
      have hu : Measurable[S.shockSigmaBefore (t + 1)] (fun ω ↦ pol.ctrl ⟨t, ht⟩
          (S.statePath pol ω t) (S.remBudget pol.attn ω t) (S.factor ω t)
          (S.periodSignal pol.attn ⟨t, ht⟩ ω)) :=
        (pol.measurable_ctrl ⟨t, ht⟩).comp (((hih.prodMk hΛ).prodMk hf).prodMk hs)
      have hD : Measurable[S.shockSigmaBefore (t + 1)] (fun ω ↦ P.D *ᵥ S.factor ω (t + 1)) :=
        ((continuous_const.matrix_mulVec continuous_id).measurable).comp hf1
      have hb : Measurable[S.shockSigmaBefore (t + 1)] (S.returnVec ⟨t, ht⟩) :=
        (measurable_const.add hD).add heps
      exact (measurable_const.mul hih).add ((measurable_fin_dotProduct n).comp (hb.prodMk hu))
    · exact ih.mono (S.shockSigmaBefore_mono t.le_succ) le_rfl

lemma measurable_statePath (pol : AdmissiblePolicy n k T) (t : ℕ) :
    Measurable (fun ω ↦ S.statePath pol ω t) :=
  (S.measurable_statePath_before pol t).mono (S.shockSigmaBefore_le t) le_rfl

lemma measurable_policyCtrl (pol : AdmissiblePolicy n k T) (t : Fin T) :
    Measurable (S.policyCtrl pol t) :=
  (pol.measurable_ctrl t).comp
    ((((S.measurable_statePath pol t.1).prodMk
      ((S.measurable_remBudget pol.attn t.1).mono (S.shockSigmaBefore_le t.1) le_rfl)).prodMk
        (S.measurable_factor_ambient t.1)).prodMk (S.measurable_periodSignal pol.attn t))

lemma measurable_costToGo (pol : AdmissiblePolicy n k T) (t : ℕ) :
    Measurable (S.costToGo pol t) := by
  have hstage (s : Fin T) :
      Measurable (fun ω ↦ P.stageCost s (S.policyCtrl pol s ω) (S.statePath pol ω s.1)) := by
    simp only [AttentionLQProblem.stageCost_def]
    have hu := S.measurable_policyCtrl pol s
    have hx := S.measurable_statePath pol s.1
    have hAu : Measurable (fun ω ↦ P.A s *ᵥ S.policyCtrl pol s ω) :=
      (continuous_const.matrix_mulVec continuous_id).measurable.comp hu
    have hdot1 : Measurable (fun ω ↦ S.policyCtrl pol s ω ⬝ᵥ (P.A s *ᵥ S.policyCtrl pol s ω)) :=
      (measurable_fin_dotProduct n).comp (hu.prodMk hAu)
    have hdot2 : Measurable (fun ω ↦ S.policyCtrl pol s ω ⬝ᵥ P.p s) :=
      (measurable_fin_dotProduct n).comp (hu.prodMk measurable_const)
    exact (hdot1.add ((measurable_const.mul hdot2).mul hx)).add
      (measurable_const.mul (hx.pow_const 2))
  exact (Finset.measurable_sum _ fun s _ ↦ hstage s).add
    (measurable_const.mul ((S.measurable_statePath pol T).pow_const 2))

lemma measurable_totalCost (pol : AdmissiblePolicy n k T) : Measurable (S.totalCost pol) := by
  rw [show S.totalCost pol = S.costToGo pol 0 from funext fun ω ↦ (S.costToGo_zero pol ω).symm]
  exact S.measurable_costToGo pol 0

end GaussianShockSpace

end PoliciesAndDynamics

end Papers.arxiv_2403_18528
