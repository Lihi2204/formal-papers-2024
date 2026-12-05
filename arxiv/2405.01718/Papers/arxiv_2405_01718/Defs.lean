module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Decision.EntropicRisk
public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy

import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Robust CVaR and Decision-Dependent NCVaR: Trajectory Objectives and Measure Definitions

Foundational definitions, trajectory dual equivalence, decision-dependent uncertainty budgets,
and measure-theoretic Nested Conditional Value-at-Risk ($\mathrm{NCVaR}$) coherence properties
from Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk* (`arXiv:2405.01718v1`):

1. **Robust $\mathrm{CVaR}$ and predetermined ambiguity objectives** (Section 3): policy and optimal
   value functionals for trajectory-level robust $\mathrm{CVaR}$ (`robustCVaRPolicyVal`,
   `robustCVaROptVal`, `robustCVaRAdmissibleOptVal`), trajectory-level Radon–Nikodym dual
   formulation (`dualTrajRobustCVaRPolicyVal`, `dualTrajRobustCVaROptVal`), kernel-level
   Radon–Nikodym formulation (`kernelRobustCVaRPolicyVal`, `kernelRobustCVaROptVal`),
   single-supremum envelope objectives (`envelopePolicyVal`, `envelopeOptVal`), and nominal
   $\mathrm{CVaR}$ / $\mathrm{EVaR}$ objectives (`cvarPolicyVal`, `cvarOptVal`, `evarPolicyVal`,
   `evarOptVal`), together with trajectory-level dual equivalence across $\alpha \in (0, 1]$
   `rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget`,
   `dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal`, and
   `dualTrajRobustCVaROptVal_eq_robustCVaROptVal`).
2. **Decision-dependent budgets and measure-theoretic $\mathrm{NCVaR}$** (Section 4): bounded
   state-action uncertainty budgets (`IsDecisionDependentBudget`), measure-theoretic
   $\mathrm{NCVaR}$ ambiguity budgets and risk functionals (`ncvarRiskBudget`, `ncvar`) with
   constant-budget reduction to Expected Shortfall and coherence (`ncvar_mono`, `ncvar_add_const`,
   `ncvar_const_smul_of_nonneg`, `ncvar_add_le`).

## Main declarations

* `robustCVaRPolicyVal`, `robustCVaROptVal`,
  `robustCVaRAdmissibleOptVal`, `dualTrajRobustCVaRPolicyVal`,
  `dualTrajRobustCVaROptVal`, `kernelRobustCVaRPolicyVal`,
  `kernelRobustCVaROptVal`, `envelopePolicyVal`,
  `envelopeOptVal`, `cvarPolicyVal`,
  `cvarOptVal`, `evarPolicyVal`,
  `evarOptVal`.
* `rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget`,
  `dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal`,
  `dualTrajRobustCVaROptVal_eq_robustCVaROptVal`.
* `IsDecisionDependentBudget`, `ncvarRiskBudget`,
  `ncvar`, `ncvar_const_eq_rvExpectedShortfall`,
  `ncvar_mono`, `ncvar_add_const`,
  `ncvar_const_smul_of_nonneg`, `ncvar_add_le`.

## Source correspondence

* Section 3: `\eqref{eq:ori_prob}` (`robustCVaRPolicyVal`,
  `robustCVaROptVal`, `robustCVaRAdmissibleOptVal`), `\eqref{eq:dual_prob}`
  (`dualTrajRobustCVaRPolicyVal`, `dualTrajRobustCVaROptVal`, `kernelRobustCVaRPolicyVal`,
  `kernelRobustCVaROptVal`), `\eqref{eq:single_max}` / `\eqref{eq:rn_prob}` / `\eqref{eq:kl_prob}`
  (`envelopePolicyVal`, `envelopeOptVal`), `\eqref{eq:cvar_prob}` (`cvarPolicyVal`, `cvarOptVal`),
  `\eqref{eq:evar_prob}` (`evarPolicyVal`, `evarOptVal`).
* Section 4: Assumption `\label{asu:budget}` (`IsDecisionDependentBudget`),
  Definition `\label{def:NCVaR}` / `\eqref{eq:ncvar_def}` (`ncvarRiskBudget`, `ncvar`).

## Formalization Notes

* In `\eqref{eq:dual_prob}`, the trajectory-level dual representation of `robustCVaRPolicyVal`
  quantifies over trajectory probability measures $Q \in \mathrm{rnRiskBudget}(P_{\tilde{P},\pi},
  \alpha^{-1})$ (`dualTrajRobustCVaRPolicyVal`) rather than one-step transition kernels in
  `rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)` (`kernelRobustCVaRPolicyVal`), because per-step
  likelihood-ratio bounds of $\alpha^{-1}$ compound multiplicatively across horizons. Both
  formulations are defined separately here.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_01718

universe u

/-! ### 1. Robust CVaR and Predetermined Ambiguity Objectives -/

section TrajectoryObjectives

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- Worst-case trajectory $\mathrm{CVaR}_\alpha$ of the infinite-horizon $\gamma$-discounted
return under policy $\pi$ starting at $x_0$ over a transition-kernel ambiguity set
$\mathcal{P}$. -/
noncomputable def robustCVaRPolicyVal (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  sSup ((fun Ptilde : S → A → PMF S ↦
    rvExpectedShortfall (MDP.trajMeasure Ptilde π x₀) (1 - α)
      (MDP.discountedReturn C γ)) '' Pcal)

lemma robustCVaRPolicyVal_def (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ) (γ α : ℝ)
    (π : MDP.HistoryPolicy S A) (x₀ : S) : robustCVaRPolicyVal Pcal C γ α π x₀ =
      sSup ((fun Ptilde : S → A → PMF S ↦ rvExpectedShortfall (MDP.trajMeasure Ptilde π x₀)
        (1 - α) (MDP.discountedReturn C γ)) '' Pcal) := by rfl

@[simp, grind =] lemma robustCVaRPolicyVal_apply (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : robustCVaRPolicyVal Pcal C γ α π x₀ =
      sSup ((fun Ptilde : S → A → PMF S ↦ rvExpectedShortfall (MDP.trajMeasure Ptilde π x₀)
        (1 - α) (MDP.discountedReturn C γ)) '' Pcal) := by rfl

/-- Optimal robust $\mathrm{CVaR}_\alpha$ value starting at $x_0$, minimizing
`robustCVaRPolicyVal` over all history-dependent randomized policies $\pi$. -/
noncomputable def robustCVaROptVal (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀)

lemma robustCVaROptVal_def (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) :
    robustCVaROptVal Pcal C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) := by rfl

@[simp, grind =] lemma robustCVaROptVal_apply (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) : robustCVaROptVal Pcal C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) := by rfl

/-- Optimal robust $\mathrm{CVaR}_\alpha$ value over history-dependent policies admissible with
respect to state-dependent available action sets `avail`. -/
noncomputable def robustCVaRAdmissibleOptVal (avail : S → Set A)
    (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf ((fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) ''
    {π | MDP.IsAdmissibleHistoryPolicy avail π})

lemma robustCVaRAdmissibleOptVal_def (avail : S → Set A) (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) : robustCVaRAdmissibleOptVal avail Pcal C γ α x₀ =
      sInf ((fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) ''
        {π | MDP.IsAdmissibleHistoryPolicy avail π}) := by rfl

@[simp, grind =] lemma robustCVaRAdmissibleOptVal_apply (avail : S → Set A)
    (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) :
    robustCVaRAdmissibleOptVal avail Pcal C γ α x₀ =
      sInf ((fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) ''
        {π | MDP.IsAdmissibleHistoryPolicy avail π}) := by rfl

/-- When all actions are available in every state, `robustCVaRAdmissibleOptVal` coincides with
`robustCVaROptVal`. -/
lemma robustCVaRAdmissibleOptVal_univ (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) :
    robustCVaRAdmissibleOptVal (fun _ ↦ Set.univ) Pcal C γ α x₀ =
      robustCVaROptVal Pcal C γ α x₀ := by
  have hset : {π : MDP.HistoryPolicy S A | MDP.IsAdmissibleHistoryPolicy (fun _ ↦ Set.univ) π} =
      Set.univ := by ext π; simp [MDP.isAdmissibleHistoryPolicy_iff]
  rw [robustCVaRAdmissibleOptVal_apply, hset, Set.image_univ, robustCVaROptVal_apply]

/-- Trajectory-level dual robust $\mathrm{CVaR}_\alpha$ policy evaluation: nested supremum over
$\tilde{P} \in \mathcal{P}$ and trajectory probability measures
$Q \in \mathrm{rnRiskBudget}(\mathrm{trajMeasure}\,\tilde{P}\,\pi\,x_0, \alpha^{-1})$. -/
noncomputable def dualTrajRobustCVaRPolicyVal (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  sSup ((fun Ptilde : S → A → PMF S ↦
    sSup ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
      rnRiskBudget (MDP.trajMeasure Ptilde π x₀) α⁻¹)) '' Pcal)

lemma dualTrajRobustCVaRPolicyVal_def (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀ =
      sSup ((fun Ptilde : S → A → PMF S ↦
        sSup ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
          rnRiskBudget (MDP.trajMeasure Ptilde π x₀) α⁻¹)) '' Pcal) := by rfl

@[simp, grind =] lemma dualTrajRobustCVaRPolicyVal_apply (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀ =
      sSup ((fun Ptilde : S → A → PMF S ↦
        sSup ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
          rnRiskBudget (MDP.trajMeasure Ptilde π x₀) α⁻¹)) '' Pcal) := by rfl

/-- Trajectory-level dual robust $\mathrm{CVaR}_\alpha$ optimal value over history-dependent
policies. -/
noncomputable def dualTrajRobustCVaROptVal (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
    dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀)

lemma dualTrajRobustCVaROptVal_def (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) : dualTrajRobustCVaROptVal Pcal C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
        dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀) := by rfl

@[simp, grind =] lemma dualTrajRobustCVaROptVal_apply (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) : dualTrajRobustCVaROptVal Pcal C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
        dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀) := by rfl

/-- Kernel-level dual robust $\mathrm{CVaR}_\alpha$ policy evaluation: nested supremum over
$\tilde{P} \in \mathcal{P}$ and one-step transition kernels
$Q \in \mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,(\mathrm{fun}\ \_ \_\ \mapsto \alpha^{-1})$. -/
noncomputable def kernelRobustCVaRPolicyVal (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  sSup ((fun Ptilde : S → A → PMF S ↦
    sSup ((fun Q : S → A → PMF S ↦
      ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) ''
        rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹))) '' Pcal)

lemma kernelRobustCVaRPolicyVal_def (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal Pcal C γ α π x₀ =
      sSup ((fun Ptilde : S → A → PMF S ↦ sSup ((fun Q : S → A → PMF S ↦
        ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) ''
          rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹))) '' Pcal) := by rfl

@[simp, grind =] lemma kernelRobustCVaRPolicyVal_apply (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal Pcal C γ α π x₀ =
      sSup ((fun Ptilde : S → A → PMF S ↦ sSup ((fun Q : S → A → PMF S ↦
        ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) ''
          rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹))) '' Pcal) := by rfl

/-- Kernel-level dual robust $\mathrm{CVaR}_\alpha$ optimal value over history-dependent
policies. -/
noncomputable def kernelRobustCVaROptVal (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
    kernelRobustCVaRPolicyVal Pcal C γ α π x₀)

lemma kernelRobustCVaROptVal_def (Pcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) : kernelRobustCVaROptVal Pcal C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
        kernelRobustCVaRPolicyVal Pcal C γ α π x₀) := by rfl

@[simp, grind =] lemma kernelRobustCVaROptVal_apply (Pcal : Set (S → A → PMF S))
    (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) : kernelRobustCVaROptVal Pcal C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
        kernelRobustCVaRPolicyVal Pcal C γ α π x₀) := by rfl

/-- Single-supremum envelope policy value over an ambiguity set $\mathcal{Q}$ of transition
kernels: $\sup_{Q \in \mathcal{Q}} \mathbb{E}_{Q,\pi}[\sum_{t=0}^\infty \gamma^t C(X_t, A_t)]$.
-/
noncomputable def envelopePolicyVal (Qcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  sSup ((fun Q : S → A → PMF S ↦
    ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) '' Qcal)

lemma envelopePolicyVal_def (Qcal : Set (S → A → PMF S)) (C : S → A → ℝ) (γ : ℝ)
    (π : MDP.HistoryPolicy S A) (x₀ : S) : envelopePolicyVal Qcal C γ π x₀ =
      sSup ((fun Q : S → A → PMF S ↦
        ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) '' Qcal) := by rfl

@[simp, grind =] lemma envelopePolicyVal_apply (Qcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : envelopePolicyVal Qcal C γ π x₀ =
      sSup ((fun Q : S → A → PMF S ↦
        ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) '' Qcal) := by rfl

/-- Optimal value of the single-supremum envelope objective over history-dependent policies. -/
noncomputable def envelopeOptVal (Qcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ envelopePolicyVal Qcal C γ π x₀)

lemma envelopeOptVal_def (Qcal : Set (S → A → PMF S)) (C : S → A → ℝ) (γ : ℝ) (x₀ : S) :
    envelopeOptVal Qcal C γ x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ envelopePolicyVal Qcal C γ π x₀) := by rfl

@[simp, grind =] lemma envelopeOptVal_apply (Qcal : Set (S → A → PMF S)) (C : S → A → ℝ)
    (γ : ℝ) (x₀ : S) : envelopeOptVal Qcal C γ x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ envelopePolicyVal Qcal C γ π x₀) := by rfl

/-- Nominal trajectory $\mathrm{CVaR}_\alpha$ policy value under transition kernel $P$, policy
$\pi$, and initial state $x_0$. -/
noncomputable def cvarPolicyVal (P : S → A → PMF S) (C : S → A → ℝ)
    (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  rvExpectedShortfall (MDP.trajMeasure P π x₀) (1 - α) (MDP.discountedReturn C γ)

lemma cvarPolicyVal_def (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ)
    (π : MDP.HistoryPolicy S A) (x₀ : S) : cvarPolicyVal P C γ α π x₀ =
      rvExpectedShortfall (MDP.trajMeasure P π x₀) (1 - α) (MDP.discountedReturn C γ) := by rfl

@[simp, grind =] lemma cvarPolicyVal_apply (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ)
    (π : MDP.HistoryPolicy S A) (x₀ : S) : cvarPolicyVal P C γ α π x₀ =
      rvExpectedShortfall (MDP.trajMeasure P π x₀) (1 - α) (MDP.discountedReturn C γ) := by rfl

/-- Optimal nominal trajectory $\mathrm{CVaR}_\alpha$ value over history-dependent policies. -/
noncomputable def cvarOptVal (P : S → A → PMF S) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ cvarPolicyVal P C γ α π x₀)

lemma cvarOptVal_def (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) :
    cvarOptVal P C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ cvarPolicyVal P C γ α π x₀) := by rfl

@[simp, grind =] lemma cvarOptVal_apply (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) :
    cvarOptVal P C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ cvarPolicyVal P C γ α π x₀) := by rfl

/-- Nominal trajectory Entropic Value-at-Risk ($\mathrm{EVaR}_\alpha$) policy value under
transition kernel $P$, policy $\pi$, and initial state $x_0$. -/
noncomputable def evarPolicyVal (P : S → A → PMF S) (C : S → A → ℝ)
    (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  entropicValueAtRisk (MDP.trajMeasure P π x₀) α (MDP.discountedReturn C γ)

lemma evarPolicyVal_def (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ)
    (π : MDP.HistoryPolicy S A) (x₀ : S) : evarPolicyVal P C γ α π x₀ =
      entropicValueAtRisk (MDP.trajMeasure P π x₀) α (MDP.discountedReturn C γ) := by rfl

@[simp, grind =] lemma evarPolicyVal_apply (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ)
    (π : MDP.HistoryPolicy S A) (x₀ : S) : evarPolicyVal P C γ α π x₀ =
      entropicValueAtRisk (MDP.trajMeasure P π x₀) α (MDP.discountedReturn C γ) := by rfl

/-- Optimal nominal trajectory $\mathrm{EVaR}_\alpha$ value over history-dependent policies. -/
noncomputable def evarOptVal (P : S → A → PMF S) (C : S → A → ℝ)
    (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ evarPolicyVal P C γ α π x₀)

lemma evarOptVal_def (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) :
    evarOptVal P C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ evarPolicyVal P C γ α π x₀) := by rfl

@[simp, grind =] lemma evarOptVal_apply (P : S → A → PMF S) (C : S → A → ℝ) (γ α : ℝ) (x₀ : S) :
    evarOptVal P C γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ evarPolicyVal P C γ α π x₀) := by rfl

end TrajectoryObjectives

/-- **Radon–Nikodym dual representation of Expected Shortfall across all $\alpha \in (0, 1]$**,
unifying the interior representation on $(0, 1)$ and the expectation identity at $\alpha = 1$. -/
theorem rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    rvExpectedShortfall P (1 - α) Z =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' rnRiskBudget P α⁻¹) := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · let _ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
    rw [sub_self, inv_one, rvExpectedShortfall_apply, expectedShortfall_zero,
      ← integral_eq_sSup_rnRiskBudget_one P Z]
    exact integral_map hZ_meas.aemeasurable aestronglyMeasurable_id
  · exact rvExpectedShortfall_eq_sSup_rnRiskBudget ⟨hα.1, hα_lt⟩ hZ_meas hZ_bdd

/-- **Trajectory-level policy equivalence between primal and dual robust $\mathrm{CVaR}_\alpha$**
for all $\alpha \in (0, 1]$, $0 \le \gamma < 1$, and uniformly bounded stage costs $C$. -/
theorem dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (Pcal : Set (S → A → PMF S)) {C : S → A → ℝ}
    {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀ =
      robustCVaRPolicyVal Pcal C γ α π x₀ := by
  rw [dualTrajRobustCVaRPolicyVal_apply, robustCVaRPolicyVal_apply]
  congr 1; ext y; simp only [Set.mem_image]
  refine exists_congr fun Ptilde ↦ and_congr_right fun _ ↦ ?_
  rw [rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩]

/-- **Trajectory-level optimal value equivalence between primal and dual robust
$\mathrm{CVaR}_\alpha$** for all $\alpha \in (0, 1]$, $0 \le \gamma < 1$, and uniformly bounded
stage costs $C$. -/
theorem dualTrajRobustCVaROptVal_eq_robustCVaROptVal {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (Pcal : Set (S → A → PMF S)) {C : S → A → ℝ}
    {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    dualTrajRobustCVaROptVal Pcal C γ α x₀ = robustCVaROptVal Pcal C γ α x₀ := by
  rw [dualTrajRobustCVaROptVal_apply, robustCVaROptVal_apply]
  congr 1; ext y; simp only [Set.mem_range]
  exact exists_congr fun π ↦ by
    rw [dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal Pcal hγ₀ hγ₁ hC hα π x₀]

/-- **Rockafellar–Uryasev minimization formula (`\eqref{eq:cvardef}`) across all
$\alpha \in (0, 1]$**: for any bounded measurable random variable $Z : \Omega \to \mathbb{R}$,
`rvExpectedShortfall P (1 - α) Z` is the least element of
$\{t + \alpha^{-1} \mathbb{E}_P[(Z - t)^+] : t \in \mathbb{R}\}$. -/
theorem isLeast_rockafellarUryasev_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    IsLeast (Set.range fun t : ℝ ↦ t + α⁻¹ * ∫ ω, max (Z ω - t) 0 ∂P)
      (rvExpectedShortfall P (1 - α) Z) := by
  rcases hZ_bdd with ⟨M, hZM⟩
  have hZ_int : Integrable Z P :=
    (integrable_exp_mul_of_measurable_of_bdd P 1 hZ_meas ⟨M, hZM⟩).1
  have hint_pos : ∀ t : ℝ, Integrable (fun ω ↦ max (Z ω - t) 0) P := fun t ↦
    (integrable_exp_mul_of_measurable_of_bdd P 1
      ((hZ_meas.sub measurable_const).max measurable_const)
      ⟨M + |t|, fun ω ↦ by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by
          change Z ω - t ≤ M + |t|
          linarith [abs_le.mp (hZM ω), neg_le_abs t])
          (add_nonneg ((abs_nonneg (Z ω)).trans (hZM ω)) (abs_nonneg t))⟩).1
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · let _ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
    have hes : rvExpectedShortfall P (1 - 1) Z = ∫ ω, Z ω ∂P := by
      rw [sub_self, rvExpectedShortfall_apply, expectedShortfall_zero]
      exact integral_map hZ_meas.aemeasurable aestronglyMeasurable_id
    rw [hes, inv_one]
    refine ⟨⟨-max M 0, ?_⟩, ?_⟩
    · have hmax : ∀ ω, max (Z ω - -max M 0) 0 = Z ω + max M 0 := fun ω ↦ by
        have h1 : -max M 0 ≤ Z ω :=
          (neg_le_neg (le_max_left M 0)).trans (abs_le.mp (hZM ω)).1
        rw [sub_neg_eq_add, max_eq_left (by linarith)]
      simp_rw [hmax]
      rw [one_mul, integral_add hZ_int (integrable_const (max M 0)), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      ring
    · rintro _ ⟨t, rfl⟩
      dsimp only
      rw [one_mul]
      have hpt : ∀ ω, Z ω ≤ t + max (Z ω - t) 0 := fun ω ↦ by
        linarith [le_max_left (Z ω - t) 0]
      have hle := integral_mono hZ_int ((integrable_const t).add (hint_pos t)) hpt
      simpa [integral_add (integrable_const t) (hint_pos t), integral_const,
        probReal_univ] using hle
  · have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα_lt, sub_lt_self 1 hα.1⟩
    let _ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
    have hμ : Integrable id (P.map Z) :=
      (integrable_map_measure aestronglyMeasurable_id hZ_meas.aemeasurable).mpr hZ_int
    have hru := isLeast_range_rockafellarUryasevObj hμ hβ
    have hcongr : (fun t : ℝ ↦ t + α⁻¹ * ∫ ω, max (Z ω - t) 0 ∂P) =
        rockafellarUryasevObj (P.map Z) (1 - α) := by
      ext t
      rw [rockafellarUryasevObj_apply, sub_sub_cancel]
      have hcont : AEStronglyMeasurable (fun x : ℝ ↦ max (x - t) 0) (P.map Z) :=
        ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
      rw [integral_map hZ_meas.aemeasurable hcont]
    rw [hcongr, rvExpectedShortfall_apply]
    exact hru

/-- **Infimum Rockafellar–Uryasev representation (`\eqref{eq:cvardef}`) across all
$\alpha \in (0, 1]$**. -/
theorem rvExpectedShortfall_one_sub_eq_sInf_ru {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    rvExpectedShortfall P (1 - α) Z =
      sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * ∫ ω, max (Z ω - t) 0 ∂P) :=
  (isLeast_rockafellarUryasev_rvExpectedShortfall hα hZ_meas hZ_bdd).csInf_eq.symm

/-! ### 2. Decision-Dependent Budgets and Measure-Theoretic NCVaR -/

section DecisionDependentBudget

/-- Decision-dependent uncertainty budget predicate: $1 \le K_{\max}$ and
$\kappa(x, a) \in [1, K_{\max}]$ for every state $x \in S$ and action $a \in A$. -/
def IsDecisionDependentBudget {S A : Type*} (κ : S → A → ℝ) (Kmax : ℝ) : Prop :=
  1 ≤ Kmax ∧ ∀ x a, κ x a ∈ Set.Icc 1 Kmax

lemma isDecisionDependentBudget_def {S A : Type*} (κ : S → A → ℝ) (Kmax : ℝ) :
    IsDecisionDependentBudget κ Kmax = (1 ≤ Kmax ∧ ∀ x a, κ x a ∈ Set.Icc 1 Kmax) := by rfl

@[simp, grind =] lemma isDecisionDependentBudget_iff {S A : Type*} {κ : S → A → ℝ}
    {Kmax : ℝ} : IsDecisionDependentBudget κ Kmax ↔ 1 ≤ Kmax ∧ ∀ x a, κ x a ∈ Set.Icc 1 Kmax := by
  rfl

/-- Lower bound $1 \le \kappa(x, a)$ from `IsDecisionDependentBudget`. -/
lemma IsDecisionDependentBudget.one_le {S A : Type*} {κ : S → A → ℝ} {Kmax : ℝ}
    (h : IsDecisionDependentBudget κ Kmax) (x : S) (a : A) : 1 ≤ κ x a :=
  ((isDecisionDependentBudget_iff.mp h).2 x a).1

/-- Upper bound $\kappa(x, a) \le K_{\max}$ from `IsDecisionDependentBudget`. -/
lemma IsDecisionDependentBudget.le_max {S A : Type*} {κ : S → A → ℝ} {Kmax : ℝ}
    (h : IsDecisionDependentBudget κ Kmax) (x : S) (a : A) : κ x a ≤ Kmax :=
  ((isDecisionDependentBudget_iff.mp h).2 x a).2

/-- Strict positivity $0 < \kappa(x, a)$ from `IsDecisionDependentBudget`. -/
lemma IsDecisionDependentBudget.pos {S A : Type*} {κ : S → A → ℝ} {Kmax : ℝ}
    (h : IsDecisionDependentBudget κ Kmax) (x : S) (a : A) : 0 < κ x a :=
  zero_lt_one.trans_le (h.one_le x a)

/-- Lower bound $1 \le K_{\max}$ from `IsDecisionDependentBudget`. -/
lemma IsDecisionDependentBudget.one_le_max {S A : Type*} {κ : S → A → ℝ} {Kmax : ℝ}
    (h : IsDecisionDependentBudget κ Kmax) : 1 ≤ Kmax :=
  (isDecisionDependentBudget_iff.mp h).1

end DecisionDependentBudget

section MeasureNCVaR

/-- Measure-theoretic $\mathrm{NCVaR}$ Radon–Nikodym ambiguity set around probability measure
$P$ at confidence level $\alpha$ with sample-dependent budget $\kappa : \Omega \to \mathbb{R}$:
all probability measures $Q \ll P$ satisfying $(dQ / dP)(\omega) \le \kappa(\omega) / \alpha$
$P$-almost everywhere. -/
def ncvarRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (κ : Ω → ℝ) : Set (Measure Ω) :=
  {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
    ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ κ ω / α}

lemma ncvarRiskBudget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (κ : Ω → ℝ) : ncvarRiskBudget P α κ =
      {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
        ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ κ ω / α} := by rfl

@[simp, grind =] lemma mem_ncvarRiskBudget_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {κ : Ω → ℝ} {Q : Measure Ω} :
    Q ∈ ncvarRiskBudget P α κ ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ κ ω / α := by rfl

/-- Measure-theoretic Nested Conditional Value-at-Risk ($\mathrm{NCVaR}$) of
$Z : \Omega \to \mathbb{R}$ under probability measure $P$, confidence level $\alpha$, and budget
$\kappa : \Omega \to \mathbb{R}$. -/
noncomputable def ncvar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (κ : Ω → ℝ) (Z : Ω → ℝ) : ℝ :=
  sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' ncvarRiskBudget P α κ)

lemma ncvar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (κ : Ω → ℝ) (Z : Ω → ℝ) :
    ncvar P α κ Z = sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' ncvarRiskBudget P α κ) := by rfl

@[simp, grind =] lemma ncvar_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (κ : Ω → ℝ) (Z : Ω → ℝ) :
    ncvar P α κ Z = sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' ncvarRiskBudget P α κ) := by rfl

/-- The reference probability measure $P$ belongs to `ncvarRiskBudget P α κ` whenever
$0 < \alpha$ and $\alpha \le \kappa(\omega)$ for all $\omega \in \Omega$. -/
lemma self_mem_ncvarRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) :
    P ∈ ncvarRiskBudget P α κ := by
  rw [mem_ncvarRiskBudget_iff]
  exact ⟨inferInstance, Measure.AbsolutelyContinuous.rfl,
    P.rnDeriv_self.mono fun ω hω ↦ by simp [hω, (one_le_div hα).mpr (hκ ω)]⟩

/-- With a constant budget $\kappa(\omega) \equiv K$, `ncvarRiskBudget P α (fun _ ↦ K)` reduces to
`rnRiskBudget P (K / α)`. -/
lemma ncvarRiskBudget_const_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α K : ℝ) :
    ncvarRiskBudget P α (fun _ ↦ K) = rnRiskBudget P (K / α) := by rfl

/-- With a constant budget $\kappa(\omega) \equiv K$ satisfying $0 < \alpha \le K$,
$\mathrm{NCVaR}_{\alpha, K}(Z)$ equals Expected Shortfall at level $1 - \alpha / K$. -/
theorem ncvar_const_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (K : ℝ) (hα : 0 < α) (hK : α ≤ K)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ncvar P α (fun _ ↦ K) Z = rvExpectedShortfall P (1 - α / K) Z := by
  have hK_pos : 0 < K := hα.trans_le hK
  have hαK : α / K ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hα hK_pos, (div_le_one hK_pos).mpr hK⟩
  rw [ncvar_apply, ncvarRiskBudget_const_eq, ← inv_div α K]
  exact (rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hαK hZ_meas hZ_bdd).symm

private lemma ncvarRiskBudget_image_nonempty_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ}
    (hκ : ∀ ω, α ≤ κ ω) {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' ncvarRiskBudget P α κ).Nonempty ∧
      BddAbove ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' ncvarRiskBudget P α κ) :=
  ⟨⟨∫ ω, Z ω ∂P, ⟨P, self_mem_ncvarRiskBudget P hα hκ, rfl⟩⟩,
    let ⟨M, hZM⟩ := hZ_bdd
    ⟨M, by
      rintro _ ⟨Q, hQ, rfl⟩
      rw [mem_ncvarRiskBudget_iff] at hQ
      let _ := hQ.1
      exact (integral_mono
        (integrable_exp_mul_of_measurable_of_bdd Q 1 hZ_meas ⟨M, hZM⟩).1 (integrable_const M)
        fun ω ↦ (le_abs_self (Z ω)).trans (hZM ω)).trans_eq (by simp)⟩⟩

private lemma integral_le_ncvar {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    (hQ : Q ∈ ncvarRiskBudget P α κ) : ∫ ω, Z ω ∂Q ≤ ncvar P α κ Z := by
  rw [ncvar_apply]
  exact le_csSup (ncvarRiskBudget_image_nonempty_bddAbove P hα hκ hZ_meas hZ_bdd).2 ⟨Q, hQ, rfl⟩

private lemma ncvar_le_of_forall_ncvarRiskBudget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ}
    (hκ : ∀ ω, α ≤ κ ω) {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    {b : ℝ} (hb : ∀ Q ∈ ncvarRiskBudget P α κ, ∫ ω, Z ω ∂Q ≤ b) :
    ncvar P α κ Z ≤ b := by
  rw [ncvar_apply]
  exact csSup_le (ncvarRiskBudget_image_nonempty_bddAbove P hα hκ hZ_meas hZ_bdd).1
    (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ)

/-- **Monotonicity of $\mathrm{NCVaR}$** on bounded measurable random variables whenever
$0 < \alpha \le \kappa$. -/
theorem ncvar_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) (hXY : X ≤ Y) :
    ncvar P α κ X ≤ ncvar P α κ Y :=
  ncvar_le_of_forall_ncvarRiskBudget hα hκ hX_meas hX_bdd fun Q hQ ↦
    let _ := (mem_ncvarRiskBudget_iff.mp hQ).1
    (integral_mono (integrable_exp_mul_of_measurable_of_bdd Q 1 hX_meas hX_bdd).1
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hY_meas hY_bdd).1 hXY).trans
      (integral_le_ncvar hα hκ hY_meas hY_bdd hQ)

/-- **Cash-translation equivariance of $\mathrm{NCVaR}$** on bounded measurable random variables
whenever $0 < \alpha \le \kappa$. -/
theorem ncvar_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (c : ℝ) :
    ncvar P α κ (fun ω ↦ X ω + c) = ncvar P α κ X + c := by
  rcases hX_bdd with ⟨M, hXM⟩
  have hXc_meas : Measurable (fun ω ↦ X ω + c) := hX_meas.add measurable_const
  have hXc_bdd : ∃ M', ∀ ω, |X ω + c| ≤ M' :=
    ⟨M + |c|, fun ω ↦ by linarith [abs_add_le (X ω) c, hXM ω]⟩
  have hshift : ∀ Q : Measure Ω, IsProbabilityMeasure Q →
      ∫ ω, (X ω + c) ∂Q = (∫ ω, X ω ∂Q) + c := fun Q _ ↦ by
    simpa [Pi.add_apply] using integral_add
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hX_meas ⟨M, hXM⟩).1 (integrable_const c)
  refine le_antisymm
    (ncvar_le_of_forall_ncvarRiskBudget hα hκ hXc_meas hXc_bdd fun Q hQ ↦ by
      rw [hshift Q (mem_ncvarRiskBudget_iff.mp hQ).1]
      linarith [integral_le_ncvar hα hκ hX_meas ⟨M, hXM⟩ hQ])
    (by
      have h2 : ncvar P α κ X ≤ ncvar P α κ (fun ω ↦ X ω + c) - c :=
        ncvar_le_of_forall_ncvarRiskBudget hα hκ hX_meas ⟨M, hXM⟩ fun Q hQ ↦ by
          rw [le_sub_iff_add_le, ← hshift Q (mem_ncvarRiskBudget_iff.mp hQ).1]
          exact integral_le_ncvar hα hκ hXc_meas hXc_bdd hQ
      linarith)

/-- **Positive homogeneity of $\mathrm{NCVaR}$** for $0 \le c$ whenever
$0 < \alpha \le \kappa$. -/
theorem ncvar_const_smul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    {c : ℝ} (hc : 0 ≤ c) :
    ncvar P α κ (c • X) = c * ncvar P α κ X := by
  rcases hX_bdd with ⟨M, hXM⟩
  have hcX_meas : Measurable (c • X) := hX_meas.const_mul c
  have hcX_bdd : ∃ M', ∀ ω, |(c • X) ω| ≤ M' := ⟨c * M, fun ω ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hXM ω) hc⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : (0 : ℝ) • X = fun _ ↦ 0 := by ext ω; simp
    have hge0 : 0 ≤ ncvar P α κ (fun _ : Ω ↦ (0 : ℝ)) := by
      simpa using integral_le_ncvar hα hκ measurable_const
        (⟨0, fun _ ↦ by simp⟩ : ∃ M' : ℝ, ∀ _ω : Ω, |(0 : ℝ)| ≤ M')
        (self_mem_ncvarRiskBudget P hα hκ)
    rw [h0, zero_mul]
    exact le_antisymm (ncvar_le_of_forall_ncvarRiskBudget hα hκ measurable_const
      ⟨0, fun _ ↦ by simp⟩ fun Q _ ↦ by simp) hge0
  · have hsmul : ∀ Q : Measure Ω, ∫ ω, (c • X) ω ∂Q = c * ∫ ω, X ω ∂Q := fun Q ↦ by
      simp [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    have h2 : ncvar P α κ X ≤ ncvar P α κ (c • X) / c :=
      ncvar_le_of_forall_ncvarRiskBudget hα hκ hX_meas ⟨M, hXM⟩ fun Q hQ ↦ by
        rw [le_div_iff₀' hc_pos, ← hsmul Q]
        exact integral_le_ncvar hα hκ hcX_meas hcX_bdd hQ
    exact le_antisymm
      (ncvar_le_of_forall_ncvarRiskBudget hα hκ hcX_meas hcX_bdd fun Q hQ ↦ by
        rw [hsmul Q]
        exact mul_le_mul_of_nonneg_left (integral_le_ncvar hα hκ hX_meas ⟨M, hXM⟩ hQ) hc_pos.le)
      ((le_div_iff₀' hc_pos).mp h2)

/-- **Subadditivity of $\mathrm{NCVaR}$** on bounded measurable random variables whenever
$0 < \alpha \le \kappa$. -/
theorem ncvar_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) :
    ncvar P α κ (X + Y) ≤ ncvar P α κ X + ncvar P α κ Y := by
  rcases hX_bdd with ⟨MX, hXM⟩; rcases hY_bdd with ⟨MY, hYM⟩
  refine ncvar_le_of_forall_ncvarRiskBudget hα hκ (hX_meas.add hY_meas)
    ⟨MX + MY, fun ω ↦ (abs_add_le (X ω) (Y ω)).trans (add_le_add (hXM ω) (hYM ω))⟩ fun Q hQ ↦ ?_
  let _ := (mem_ncvarRiskBudget_iff.mp hQ).1
  rw [show ∫ ω, (X + Y) ω ∂Q = (∫ ω, X ω ∂Q) + ∫ ω, Y ω ∂Q from
    integral_add (integrable_exp_mul_of_measurable_of_bdd Q 1 hX_meas ⟨MX, hXM⟩).1
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hY_meas ⟨MY, hYM⟩).1]
  exact add_le_add (integral_le_ncvar hα hκ hX_meas ⟨MX, hXM⟩ hQ)
    (integral_le_ncvar hα hκ hY_meas ⟨MY, hYM⟩ hQ)

section
open scoped BoundedContinuousFunction

/-- Bounded continuous function wrapper for `ncvar` on a topological probability space. -/
noncomputable def bcfNCVaR {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (κ : Ω → ℝ) (f : Ω →ᵇ ℝ) : ℝ :=
  ncvar P α κ f

lemma bcfNCVaR_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (κ : Ω → ℝ) (f : Ω →ᵇ ℝ) : bcfNCVaR P α κ f = ncvar P α κ f := by rfl

@[simp, grind =] lemma bcfNCVaR_apply {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (κ : Ω → ℝ) (f : Ω →ᵇ ℝ) :
    bcfNCVaR P α κ f = ncvar P α κ f := by rfl

/-- **Coherency of $\mathrm{NCVaR}$** (`IsCoherentRiskMeasure`) on `Ω →ᵇ ℝ` whenever
$0 < \alpha \le \kappa(\omega)$ everywhere. -/
theorem isCoherentRiskMeasure_bcfNCVaR {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) :
    IsCoherentRiskMeasure (BoundedContinuousFunction.const Ω (1 : ℝ)) (bcfNCVaR P α κ) := by
  have hbdd : ∀ f : Ω →ᵇ ℝ, ∃ M, ∀ ω, |f ω| ≤ M := fun f ↦
    ⟨‖f‖, fun ω ↦ (Real.norm_eq_abs (f ω)).symm.le.trans (f.norm_coe_le_norm ω)⟩
  rw [isCoherentRiskMeasure_def, isMonetaryRiskMeasure_def]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · simp only [bcfNCVaR_apply]
    exact ncvar_mono hα hκ f.continuous.measurable (hbdd f) g.continuous.measurable (hbdd g)
      fun ω ↦ hfg ω
  · have hadd : (⇑(f + c • BoundedContinuousFunction.const Ω (1 : ℝ))) = fun ω ↦ f ω + c := by
      ext ω; simp
    rw [bcfNCVaR_apply, bcfNCVaR_apply, hadd]
    exact ncvar_add_const hα hκ f.continuous.measurable (hbdd f) c
  · simp only [bcfNCVaR_apply, FunLike.coe_smul]
    exact ncvar_const_smul_of_nonneg hα hκ f.continuous.measurable (hbdd f) hc
  · simp only [bcfNCVaR_apply, FunLike.coe_add]
    exact ncvar_add_le hα hκ f.continuous.measurable (hbdd f) g.continuous.measurable (hbdd g)

end

end MeasureNCVaR

end Papers.arxiv_2405_01718
