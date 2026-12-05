module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v1), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovChain.WeightedLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Finite Markov Decision Processes, Linear Value Approximation, and Projected Bellman Equation

This module formalizes Section 2 (`\label{sec:model}`) and the projected Bellman fixed-point
setup from Aritra Mitra, *"A Simple Finite-Time Analysis of TD Learning with Linear Function
Approximation"* (`arXiv:2403.02476v1`):

1. **Finite MDPs and policy evaluation**: `Papers.«arxiv-2403.02476».FiniteMDP` models
   $\mathcal{M} = (\mathcal{S}, \mathcal{A}, \mathcal{P}, \mathcal{R}, \gamma)$ on finite state
   and action spaces via `PMF` transition kernels, together with the policy-induced row-stochastic
   matrix `FiniteMDP.policyMatrix`, Markov kernel `FiniteMDP.policyKernel`, Bellman operator
   `FiniteMDP.bellmanOp` (`\eqref{eqn:Bellman_op}`), and discounted cumulative value function
   `FiniteMDP.valueFunction` (`\eqref{eqn:v_cum}`), including its Neumann series and path-space
   expectation representation under `ProbabilityTheory.markovChainLaw`.
2. **Linear function approximation and feature covariance**: `LinearFeatureMap` models normalized
   state features $\phi : \mathcal{S} \to \mathbb{R}^K$ (`‖φ(s)‖^2 ≤ 1`) with linearly
   independent columns, the linear value approximator $\hat{V}_\theta = \Phi \theta$
   (`LinearFeatureMap.approxValue`), the stationary-weighted inner product `dInner`, squared norm
   `dNormSq`, feature covariance $\Sigma = \Phi^\top D \Phi$ (`LinearFeatureMap.featureCov`), its
   smallest eigenvalue $\omega = \lambda_{\min}(\Sigma) \in (0, 1]$ (`LinearFeatureMap.minEig`),
   and the $D$-orthogonal projection operator $\Pi_D$ (`LinearFeatureMap.dProj`).
3. **TD(0) direction and projected Bellman equation**: `tdDirection`, `stateTdDirection`, and
   the steady-state TD(0) direction $\bar{g}(\theta)$ (`steadyTdDirection`,
   `\eqref{eqn:steady-stateTD}`), together with existence and uniqueness of the solution $\theta^*$
   to $\Pi_D \mathcal{T}_\mu (\Phi \theta^*) = \Phi \theta^*$ (`projectedBellmanParam`) and the
   equivalence $\bar{g}(\theta) = 0 \iff \Pi_D \mathcal{T}_\mu(\Phi \theta) = \Phi \theta$.

## Main declarations

- `Papers.«arxiv-2403.02476».FiniteMDP`, `FiniteMDP.policyMatrix`, `FiniteMDP.policyReward`,
  `FiniteMDP.policyKernel`, `FiniteMDP.bellmanOp`, `FiniteMDP.valueFunction`,
  `FiniteMDP.valueFunction_eq_tsum_pow_mulVec`,
  `FiniteMDP.valueFunction_eq_integral_tsum_markovChainLaw`.
- `Papers.«arxiv-2403.02476».LinearFeatureMap`, `LinearFeatureMap.featureMatrix`,
  `LinearFeatureMap.approxValue`, `LinearFeatureMap.dInner`, `LinearFeatureMap.dNormSq`,
  `LinearFeatureMap.featureCov`, `LinearFeatureMap.posDef_featureCov`, `LinearFeatureMap.minEig`,
  `LinearFeatureMap.minEig_pos`, `LinearFeatureMap.minEig_le_one`,
  `LinearFeatureMap.minEig_lt_one_of_two_le`, `LinearFeatureMap.dProj`.
- `Papers.«arxiv-2403.02476».tdDirection`, `Papers.«arxiv-2403.02476».stateTdDirection`,
  `Papers.«arxiv-2403.02476».steadyTdDirection`,
  `Papers.«arxiv-2403.02476».steadyTdDirection_eq_zero_iff_dProj_eq`,
  `Papers.«arxiv-2403.02476».existsUnique_projectedBellmanParam`,
  `Papers.«arxiv-2403.02476».projectedBellmanParam`,
  `Papers.«arxiv-2403.02476».steadyTdDirection_projectedBellmanParam`.

## Source correspondence

- `main.tex` (Section 2, lines 83--120; Appendix A, line 75).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

/-! ### 1. Finite MDPs, Policy MRPs, Bellman Operator, and Value Functions -/

/-- A finite-state, finite-action discounted Markov Decision Process
$\mathcal{M} = (\mathcal{S}, \mathcal{A}, \mathcal{P}, \mathcal{R}, \gamma)$
with $\gamma \in (0, 1)$. -/
@[ext]
structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- Action-dependent Markov transition probability mass functions
  $\mathcal{P}(\cdot \mid s, a)$. -/
  transition : S → A → PMF S
  /-- State-action reward function $\mathcal{R}(s, a)$. -/
  reward : S → A → ℝ
  /-- Discount factor $\gamma \in (0, 1)$. -/
  discount : ℝ
  /-- Strict positivity of the discount factor ($0 < \gamma$). -/
  discount_pos : 0 < discount
  /-- Strict contractivity of the discount factor ($\gamma < 1$). -/
  discount_lt_one : discount < 1

namespace FiniteMDP

section PolicyMRP

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A) (μ : S → A)

/-- Policy-induced transition matrix $P_\mu(s, s') = \mathcal{P}(s' \mid s, \mu(s))$. -/
noncomputable def policyMatrix : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (M.transition s (μ s) s').toReal

/-- Definitional equality for `FiniteMDP.policyMatrix`. -/
lemma policyMatrix_def :
    M.policyMatrix μ = Matrix.of fun s s' ↦ (M.transition s (μ s) s').toReal := rfl

/-- Entrywise evaluation of `FiniteMDP.policyMatrix`. -/
@[simp, grind =]
lemma policyMatrix_apply (s s' : S) :
    M.policyMatrix μ s s' = (M.transition s (μ s) s').toReal := rfl

/-- The policy-induced transition matrix $P_\mu$ is row-stochastic. -/
theorem isStochasticMatrix_policyMatrix : IsStochasticMatrix (M.policyMatrix μ) := by
  refine ⟨fun s s' ↦ by simp, fun s ↦ ?_⟩
  simp only [policyMatrix_apply]
  rw [← ENNReal.toReal_sum (fun s' _ ↦ PMF.apply_ne_top _ s'),
    ← tsum_fintype (L := SummationFilter.unconditional S), PMF.tsum_coe, ENNReal.toReal_one]

/-- Policy-induced instantaneous reward vector $R_\mu(s) = \mathcal{R}(s, \mu(s))$. -/
def policyReward : S → ℝ := fun s ↦ M.reward s (μ s)

/-- Definitional equality for `FiniteMDP.policyReward`. -/
lemma policyReward_def : M.policyReward μ = fun s ↦ M.reward s (μ s) := rfl

/-- Pointwise evaluation of `FiniteMDP.policyReward`. -/
@[simp, grind =]
lemma policyReward_apply (s : S) : M.policyReward μ s = M.reward s (μ s) := rfl

/-- Policy-specific Bellman operator $(\mathcal{T}_\mu V)(s) = R_\mu(s) + \gamma \sum_{s'}
P_\mu(s, s') V(s')$. -/
noncomputable def bellmanOp (V : S → ℝ) : S → ℝ :=
  policyBellmanOp M.transition M.reward M.discount μ V

/-- Definitional equality for `FiniteMDP.bellmanOp`. -/
lemma bellmanOp_def :
    M.bellmanOp μ = policyBellmanOp M.transition M.reward M.discount μ := rfl

/-- Pointwise evaluation of `FiniteMDP.bellmanOp`. -/
@[simp, grind =]
lemma bellmanOp_apply (V : S → ℝ) (s : S) :
    M.bellmanOp μ V s = M.policyReward μ s + M.discount * (M.policyMatrix μ *ᵥ V) s := by
  simp [bellmanOp_def, policyBellmanOp_apply, bellmanActionVal_def, Matrix.mulVec, dotProduct]

/-- `FiniteMDP.bellmanOp` is a $\gamma$-contraction in the supremum norm on `S → ℝ`. -/
theorem contractingWith_bellmanOp :
    ContractingWith (⟨M.discount, M.discount_pos.le⟩ : ℝ≥0) (M.bellmanOp μ) :=
  contractingWith_policyBellmanOp M.transition M.reward M.discount_pos.le M.discount_lt_one μ

/-- Discounted value function $V_\mu \in \mathbb{R}^S$ of policy $\mu$. -/
noncomputable def valueFunction : S → ℝ :=
  policyValue M.transition M.reward M.discount_pos.le M.discount_lt_one μ

/-- Definitional equality for `FiniteMDP.valueFunction`. -/
lemma valueFunction_def :
    M.valueFunction μ = policyValue M.transition M.reward M.discount_pos.le M.discount_lt_one μ :=
  rfl

/-- Fixed-point equation $\mathcal{T}_\mu V_\mu = V_\mu$. -/
@[simp, grind =]
theorem bellmanOp_valueFunction : M.bellmanOp μ (M.valueFunction μ) = M.valueFunction μ :=
  policyBellmanOp_policyValue M.transition M.reward M.discount_pos.le M.discount_lt_one μ

/-- Uniqueness of the fixed point of $\mathcal{T}_\mu$. -/
theorem eq_valueFunction_of_bellmanOp_eq {V : S → ℝ} (hV : M.bellmanOp μ V = V) :
    V = M.valueFunction μ :=
  policyValue_unique M.transition M.reward M.discount_pos.le M.discount_lt_one μ hV

end PolicyMRP

section SeriesAndPathExpectation

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (M : FiniteMDP S A) (μ : S → A)

private lemma summable_discount_pow_mul_pow_mulVec (s : S) :
    Summable fun t : ℕ ↦ M.discount ^ t * ((M.policyMatrix μ ^ t) *ᵥ M.policyReward μ) s := by
  classical
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ u : S, |M.policyReward μ u| ≤ R := by
    by_cases hS : Nonempty S
    · refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty fun u ↦ |M.policyReward μ u|),
        le_max_left _ _, fun u ↦ (Finset.le_sup' (fun u ↦ |M.policyReward μ u|)
          (Finset.mem_univ u)).trans (le_max_right _ _)⟩
    · exact ⟨0, le_rfl, fun u ↦ False.elim (hS ⟨u⟩)⟩
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one M.discount_pos.le M.discount_lt_one).mul_right R) fun t ↦ ?_
  have hP := (M.isStochasticMatrix_policyMatrix μ).pow t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_pos.le t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_pos.le t)
  calc |((M.policyMatrix μ ^ t) *ᵥ M.policyReward μ) s|
      = |∑ u : S, (M.policyMatrix μ ^ t) s u * M.policyReward μ u| := rfl
    _ ≤ ∑ u : S, |(M.policyMatrix μ ^ t) s u * M.policyReward μ u| := abs_sum_le_sum_abs _ _
    _ = ∑ u : S, (M.policyMatrix μ ^ t) s u * |M.policyReward μ u| :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (hP.nonneg s u)]
    _ ≤ ∑ u : S, (M.policyMatrix μ ^ t) s u * R :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hR u) (hP.nonneg s u)
    _ = R := by rw [← Finset.sum_mul, hP.row_sum s, one_mul]

private lemma iterate_bellmanOp_zero (n : ℕ) :
    (M.bellmanOp μ)^[n] 0 =
      fun s ↦ ∑ t ∈ Finset.range n,
        M.discount ^ t * ((M.policyMatrix μ ^ t) *ᵥ M.policyReward μ) s := by
  induction n with
  | zero => ext s; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext s
    rw [bellmanOp_apply, Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    simp only [Matrix.mulVec, dotProduct]
    have hswap : M.discount * ∑ u : S, M.policyMatrix μ s u *
        ∑ t ∈ Finset.range n,
          M.discount ^ t * ∑ v : S, (M.policyMatrix μ ^ t) u v * M.policyReward μ v =
        ∑ t ∈ Finset.range n,
          M.discount ^ (t + 1) *
            ∑ v : S, (M.policyMatrix μ ^ (t + 1)) s v * M.policyReward μ v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      calc ∑ x : S, ∑ i : S, M.discount * (M.policyMatrix μ s x *
              (M.discount ^ t * ((M.policyMatrix μ ^ t) x i * M.policyReward μ i)))
          = ∑ i : S, ∑ x : S, M.discount ^ (t + 1) *
              ((M.policyMatrix μ s x * (M.policyMatrix μ ^ t) x i) * M.policyReward μ i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            rw [pow_succ']
            ring
        _ = ∑ i : S, M.discount ^ (t + 1) *
              ((M.policyMatrix μ ^ (t + 1)) s i * M.policyReward μ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_succ' (M.policyMatrix μ) t, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    linarith

/-- Neumann series representation $V_\mu(s) = \sum_{t=0}^{\infty} \gamma^t (P_\mu^t R_\mu)(s)$. -/
theorem valueFunction_eq_tsum_pow_mulVec (s : S) :
    M.valueFunction μ s =
      ∑' t : ℕ, M.discount ^ t * ((M.policyMatrix μ ^ t) *ᵥ M.policyReward μ) s := by
  have hfp : (M.contractingWith_bellmanOp μ).fixedPoint (M.bellmanOp μ) = M.valueFunction μ :=
    ((M.contractingWith_bellmanOp μ).fixedPoint_unique (M.bellmanOp_valueFunction μ)).symm
  have htend : Tendsto (fun n : ℕ ↦ ((M.bellmanOp μ)^[n] 0) s) atTop (𝓝 (M.valueFunction μ s)) :=
    (continuous_apply s).tendsto (M.valueFunction μ) |>.comp
      (hfp ▸ (M.contractingWith_bellmanOp μ).tendsto_iterate_fixedPoint 0)
  simp_rw [iterate_bellmanOp_zero] at htend
  exact tendsto_nhds_unique htend
    (M.summable_discount_pow_mul_pow_mulVec μ s).hasSum.tendsto_sum_nat

/-- Canonical Markov transition kernel on `S` induced by policy `μ`. -/
noncomputable def policyKernel [MeasurableSpace S] [MeasurableSingletonClass S] : Kernel S S :=
  Matrix.rowStochastic.toKernel (M.isStochasticMatrix_policyMatrix μ).toRowStochastic

/-- Definitional equality for `FiniteMDP.policyKernel`. -/
lemma policyKernel_def [MeasurableSpace S] [MeasurableSingletonClass S] :
    M.policyKernel μ =
      Matrix.rowStochastic.toKernel (M.isStochasticMatrix_policyMatrix μ).toRowStochastic := rfl

instance isMarkovKernel_policyKernel [MeasurableSpace S] [MeasurableSingletonClass S] :
    IsMarkovKernel (M.policyKernel μ) := by
  rw [policyKernel_def]; infer_instance

/-- Matrix-power expectation identity under the canonical path measure `markovChainLaw`:
$(P_\mu^t f)(s) = \mathbb{E}[f(s_t) \mid s_0 = s]$. -/
theorem pow_mulVec_eq_integral_markovChainLaw [MeasurableSpace S] [MeasurableSingletonClass S]
    (t : ℕ) (f : S → ℝ) (s : S) :
    ((M.policyMatrix μ ^ t) *ᵥ f) s =
      ∫ ω : ℕ → S, f (ω t) ∂markovChainLaw (Measure.dirac s) (M.policyKernel μ) := by
  have hfmeas : Measurable f := Measurable.of_discrete
  rw [← integral_map (measurable_pi_apply t).aemeasurable hfmeas.aestronglyMeasurable,
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _),
    integral_fintype Integrable.of_finite]
  simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [Measure.real_def, policyKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    (M.isStochasticMatrix_policyMatrix μ).coe_toRowStochastic_pow_apply]

/-- Path-space series expectation representation of $V_\mu(s)$ (`\eqref{eqn:v_cum}`):
$V_\mu(s) = \sum_{t=0}^{\infty} \gamma^t \mathbb{E}[R_\mu(s_t) \mid s_0 = s]$. -/
theorem valueFunction_eq_tsum_integral_markovChainLaw
    [MeasurableSpace S] [MeasurableSingletonClass S] (s : S) :
    M.valueFunction μ s =
      ∑' t : ℕ, M.discount ^ t *
        ∫ ω : ℕ → S, M.policyReward μ (ω t) ∂markovChainLaw (Measure.dirac s) (M.policyKernel μ) :=
  (M.valueFunction_eq_tsum_pow_mulVec μ s).trans (tsum_congr fun t ↦ by
    rw [M.pow_mulVec_eq_integral_markovChainLaw μ t (M.policyReward μ) s])

/-- Full path-space integral representation of the discounted cumulative return
(`\eqref{eqn:v_cum}`):
$V_\mu(s) = \mathbb{E}\big[\sum_{t=0}^{\infty} \gamma^t R_\mu(s_t) \,\big|\, s_0 = s\big]$. -/
theorem valueFunction_eq_integral_tsum_markovChainLaw
    [MeasurableSpace S] [MeasurableSingletonClass S] (s : S) :
    M.valueFunction μ s =
      ∫ ω : ℕ → S, (∑' t : ℕ, M.discount ^ t * M.policyReward μ (ω t))
        ∂markovChainLaw (Measure.dirac s) (M.policyKernel μ) := by
  classical
  set ν := markovChainLaw (Measure.dirac s) (M.policyKernel μ)
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp [ν]⟩
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ u : S, |M.policyReward μ u| ≤ R := by
    by_cases hS : Nonempty S
    · refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty fun u ↦ |M.policyReward μ u|),
        le_max_left _ _, fun u ↦ (Finset.le_sup' (fun u ↦ |M.policyReward μ u|)
          (Finset.mem_univ u)).trans (le_max_right _ _)⟩
    · exact ⟨0, le_rfl, fun u ↦ False.elim (hS ⟨u⟩)⟩
  have hmeas : ∀ t : ℕ,
      AEStronglyMeasurable (fun ω : ℕ → S ↦ M.discount ^ t * M.policyReward μ (ω t)) ν :=
    fun t ↦ ((Measurable.of_discrete (f := M.policyReward μ)).comp
      (measurable_pi_apply t)).const_mul (M.discount ^ t) |>.aestronglyMeasurable
  have hsum_geom : Summable fun t : ℕ ↦ M.discount ^ t * R :=
    (summable_geometric_of_lt_one M.discount_pos.le M.discount_lt_one).mul_right R
  have hsum_lint : (∑' t : ℕ, ∫⁻ ω : ℕ → S, ‖M.discount ^ t * M.policyReward μ (ω t)‖ₑ ∂ν) ≠ ⊤ := by
    have hle : ∀ t : ℕ, (∫⁻ ω : ℕ → S, ‖M.discount ^ t * M.policyReward μ (ω t)‖ₑ ∂ν) ≤
        ENNReal.ofReal (M.discount ^ t * R) := fun t ↦ by
      calc (∫⁻ ω : ℕ → S, ‖M.discount ^ t * M.policyReward μ (ω t)‖ₑ ∂ν)
          ≤ ∫⁻ _ : ℕ → S, ENNReal.ofReal (M.discount ^ t * R) ∂ν := by
            refine lintegral_mono fun ω ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg M.discount_pos.le t)]
            exact mul_le_mul_of_nonneg_left (hR (ω t)) (pow_nonneg M.discount_pos.le t)
        _ = ENNReal.ofReal (M.discount ^ t * R) := by
            rw [lintegral_const, hprob.measure_univ, mul_one]
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun t ↦ mul_nonneg (pow_nonneg M.discount_pos.le t) hR0) hsum_geom]
    exact ENNReal.ofReal_lt_top
  rw [M.valueFunction_eq_tsum_integral_markovChainLaw μ s, integral_tsum hmeas hsum_lint]
  exact tsum_congr fun t ↦
    (integral_const_mul (M.discount ^ t) (fun ω : ℕ → S ↦ M.policyReward μ (ω t))).symm

end SeriesAndPathExpectation

end FiniteMDP

/-! ### 2. Linear Function Approximation, Weighted Inner Product, and Feature Covariance -/

/-- A linear function approximator on finite state space `S` with $K$ normalized, linearly
independent basis features $\phi_k \in \mathbb{R}^S$ ($\|\phi(s)\|^2 \le 1$). -/
@[ext]
structure LinearFeatureMap (S : Type*) [Fintype S] (K : ℕ) where
  /-- State feature map $s \mapsto \phi(s) \in \mathbb{R}^K$ (the rows of $\Phi$). -/
  phi : S → EuclideanSpace ℝ (Fin K)
  /-- Feature normalization $\|\phi(s)\|^2 \le 1$ for all $s \in \mathcal{S}$. -/
  norm_sq_le_one : ∀ s : S, ‖phi s‖ ^ 2 ≤ 1
  /-- Linear independence of the $K$ feature columns $s \mapsto \phi_k(s)$. -/
  linearIndependent : LinearIndependent ℝ (fun k : Fin K ↦ fun s : S ↦ phi s k)

namespace LinearFeatureMap

section FeatureGeometry

variable {S : Type*} [Fintype S] {K : ℕ} (F : LinearFeatureMap S K)

/-- Euclidean norm of every feature vector satisfies $\|\phi(s)\| \le 1$. -/
lemma norm_phi_le_one (s : S) : ‖F.phi s‖ ≤ 1 := by
  nlinarith [norm_nonneg (F.phi s), F.norm_sq_le_one s]

/-- Feature matrix $\Phi \in \mathbb{R}^{S \times K}$ with $s$-th row $\phi(s)^\top$. -/
def featureMatrix : Matrix S (Fin K) ℝ := Matrix.of fun s k ↦ F.phi s k

/-- Definitional equality for `LinearFeatureMap.featureMatrix`. -/
lemma featureMatrix_def : F.featureMatrix = Matrix.of fun s k ↦ F.phi s k := rfl

/-- Entrywise evaluation of `LinearFeatureMap.featureMatrix`. -/
@[simp, grind =]
lemma featureMatrix_apply (s : S) (k : Fin K) : F.featureMatrix s k = F.phi s k := rfl

/-- Parametric linear value approximation $\hat{V}_\theta(s) = \langle \phi(s), \theta \rangle$. -/
noncomputable def approxValue (θ : EuclideanSpace ℝ (Fin K)) : S → ℝ := fun s ↦ ⟪F.phi s, θ⟫

/-- Definitional equality for `LinearFeatureMap.approxValue`. -/
lemma approxValue_def (θ : EuclideanSpace ℝ (Fin K)) :
    F.approxValue θ = fun s ↦ ⟪F.phi s, θ⟫ := rfl

/-- Pointwise evaluation of `LinearFeatureMap.approxValue`. -/
@[simp, grind =]
lemma approxValue_apply (θ : EuclideanSpace ℝ (Fin K)) (s : S) :
    F.approxValue θ s = ⟪F.phi s, θ⟫ := rfl

/-- Matrix-vector form $\hat{V}_\theta = \Phi \theta$. -/
lemma approxValue_eq_mulVec (θ : EuclideanSpace ℝ (Fin K)) :
    F.approxValue θ = F.featureMatrix *ᵥ (fun k ↦ θ k) := by
  ext s
  simp [approxValue_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- `LinearFeatureMap.approxValue` as a linear map $\mathbb{R}^K \to \mathbb{R}^S$. -/
noncomputable def approxValueLinear : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] (S → ℝ) where
  toFun := F.approxValue
  map_add' θ₁ θ₂ := funext fun s ↦ inner_add_right (F.phi s) θ₁ θ₂
  map_smul' c θ := funext fun s ↦ real_inner_smul_right (F.phi s) θ c

/-- Definitional equality for `LinearFeatureMap.approxValueLinear`. -/
lemma approxValueLinear_def :
    (F.approxValueLinear : EuclideanSpace ℝ (Fin K) → (S → ℝ)) = F.approxValue := rfl

/-- Pointwise evaluation of `LinearFeatureMap.approxValueLinear`. -/
@[simp]
lemma approxValueLinear_apply (θ : EuclideanSpace ℝ (Fin K)) :
    F.approxValueLinear θ = F.approxValue θ := rfl

/-- Injectivity of $\theta \mapsto \hat{V}_\theta$ from linear independence of the columns of
$\Phi$. -/
theorem injective_approxValue : Function.Injective F.approxValue := by
  intro θ₁ θ₂ h
  have hsub : (∑ k : Fin K, (θ₁ k - θ₂ k) • fun s : S ↦ F.phi s k) = 0 := by
    ext s
    have hs := congrFun h s
    simp only [approxValue_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hs
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    linarith
  have hzero := Fintype.linearIndependent_iff.mp F.linearIndependent (fun k ↦ θ₁ k - θ₂ k) hsub
  ext k
  exact sub_eq_zero.mp (hzero k)

end FeatureGeometry

/-! ### 3. Weighted Inner Product, Feature Covariance $\Sigma$, and Projection $\Pi_D$ -/

section WeightedInnerAndCovariance

variable {S : Type*} [Fintype S]

/-- Stationary-weighted inner product $\langle x, y \rangle_D = \sum_s \pi(s) x(s) y(s)$. -/
def dInner (π x y : S → ℝ) : ℝ := l2Inner π x y

/-- Definitional equality for `dInner`. -/
lemma dInner_def (π x y : S → ℝ) : dInner π x y = l2Inner π x y := rfl

/-- Expansion of `dInner` as a finite sum. -/
lemma dInner_eq_sum (π x y : S → ℝ) : dInner π x y = ∑ s : S, π s * (x s * y s) := rfl

/-- Stationary-weighted squared norm $\|x\|_D^2 = \langle x, x \rangle_D$. -/
def dNormSq (π x : S → ℝ) : ℝ := l2Inner π x x

/-- Definitional equality for `dNormSq`. -/
lemma dNormSq_def (π x : S → ℝ) : dNormSq π x = l2Inner π x x := rfl

/-- Expansion of `dNormSq` as a finite sum. -/
lemma dNormSq_eq_sum (π x : S → ℝ) : dNormSq π x = ∑ s : S, π s * (x s) ^ 2 := by
  simp only [dNormSq_def, l2Inner_def, sq]

/-- Bridge between `dNormSq π x` and `(weightedLpNorm π x 2) ^ 2`. -/
lemma dNormSq_eq_weightedLpNorm_sq {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s) (x : S → ℝ) :
    dNormSq π x = weightedLpNorm π x 2 ^ 2 := by
  rw [weightedLpNorm_two, weightedL2Norm_def,
    Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπ s) (sq_nonneg (x s))),
    dNormSq_eq_sum]

/-- Nonnegativity of `dNormSq` when $\pi \ge 0$. -/
lemma dNormSq_nonneg {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s) (x : S → ℝ) : 0 ≤ dNormSq π x :=
  l2Inner_self_nonneg hπ x

/-- Cauchy–Schwarz inequality $|\langle x, y \rangle_D| \le \sqrt{\|x\|_D^2} \sqrt{\|y\|_D^2}$. -/
lemma abs_dInner_le_sqrt_mul_sqrt {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s) (x y : S → ℝ) :
    |dInner π x y| ≤ √(dNormSq π x) * √(dNormSq π y) := by
  have h := abs_l2Inner_le_weightedLpNorm hπ x y (p := 2) (q := 2)
  rwa [weightedLpNorm_two, weightedLpNorm_two, weightedL2Norm_def, weightedL2Norm_def,
    ← dNormSq_eq_sum, ← dNormSq_eq_sum] at h

/-- Convexity of $x \mapsto \|x - v\|_D^2$ when $\pi \ge 0$. -/
lemma dNormSq_sum_sub_le {ι : Type*} (t : Finset ι) {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s)
    {w : ι → ℝ} (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (x : ι → S → ℝ) (v : S → ℝ) :
    dNormSq π ((∑ i ∈ t, w i • x i) - v) ≤ ∑ i ∈ t, w i * dNormSq π (x i - v) := by
  simp only [dNormSq_eq_sum]
  have hpt : ∀ s : S, ((∑ i ∈ t, w i • x i) s - v s) ^ 2 ≤ ∑ i ∈ t, w i * (x i s - v s) ^ 2 := by
    intro s
    have hdiff : (∑ i ∈ t, w i • x i) s - v s = ∑ i ∈ t, w i * (x i s - v s) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hw₁, one_mul]
    rw [hdiff]
    exact (Even.convexOn_pow (by decide : Even 2)).map_sum_le hw₀ hw₁ fun i _ ↦ Set.mem_univ _
  calc ∑ s : S, π s * ((∑ i ∈ t, w i • x i) s - v s) ^ 2
      ≤ ∑ s : S, π s * ∑ i ∈ t, w i * (x i s - v s) ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s) (hπ s)
    _ = ∑ i ∈ t, w i * ∑ s : S, π s * (x i s - v s) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; ring

/-- Upper bound $\|\hat{V}_\theta\|_D^2 \le \|\theta\|^2$ for any probability distribution $\pi$ and
normalized features $\|\phi(s)\|^2 \le 1$. -/
theorem dNormSq_approxValue_le_norm_sq {K : ℕ} (F : LinearFeatureMap S K)
    {π : S → ℝ} (hπ : IsProbDist π) (θ : EuclideanSpace ℝ (Fin K)) :
    dNormSq π (F.approxValue θ) ≤ ‖θ‖ ^ 2 := by
  rw [dNormSq_eq_sum]
  calc ∑ s : S, π s * ⟪F.phi s, θ⟫ ^ 2
      ≤ ∑ s : S, π s * (‖F.phi s‖ * ‖θ‖) ^ 2 := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact abs_real_inner_le_norm (F.phi s) θ))
          (hπ.nonneg s)
    _ ≤ ∑ s : S, π s * ‖θ‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sq_nonneg _) (F.norm_sq_le_one s)) (hπ.nonneg s)
    _ = ‖θ‖ ^ 2 := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

variable [DecidableEq S] {K : ℕ} (F : LinearFeatureMap S K)

/-- Feature covariance matrix $\Sigma = \Phi^\top D \Phi \in \mathbb{R}^{K \times K}$, where
$D = \mathrm{diag}(\pi)$. -/
def featureCov (π : S → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  F.featureMatrixᵀ * Matrix.diagonal π * F.featureMatrix

/-- Definitional equality for `LinearFeatureMap.featureCov`. -/
lemma featureCov_def (π : S → ℝ) :
    F.featureCov π = F.featureMatrixᵀ * Matrix.diagonal π * F.featureMatrix := rfl

/-- Entrywise formula $\Sigma_{i, j} = \sum_{s \in \mathcal{S}} \pi(s) \phi_i(s) \phi_j(s)$. -/
lemma featureCov_apply (π : S → ℝ) (i j : Fin K) :
    F.featureCov π i j = ∑ s : S, π s * (F.phi s i * F.phi s j) := by
  simp only [featureCov_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    featureMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Symmetry (Hermitian property) of $\Sigma = \Phi^\top D \Phi$. -/
theorem isHermitian_featureCov (π : S → ℝ) : (F.featureCov π).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, featureCov_apply, mul_comm (F.phi _ j)]

/-- Quadratic form identity $\theta^\top \Sigma \theta = \|\hat{V}_\theta\|_D^2$. -/
theorem dotProduct_featureCov_mulVec (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    (fun k ↦ θ k) ⬝ᵥ (F.featureCov π *ᵥ (fun k ↦ θ k)) = dNormSq π (F.approxValue θ) := by
  calc (fun k ↦ θ k) ⬝ᵥ ((F.featureMatrixᵀ * Matrix.diagonal π * F.featureMatrix) *ᵥ
          (fun k ↦ θ k))
      = (fun k ↦ θ k) ⬝ᵥ (F.featureMatrixᵀ *ᵥ
          (Matrix.diagonal π *ᵥ (F.featureMatrix *ᵥ (fun k ↦ θ k)))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = ((fun k ↦ θ k) ᵥ* F.featureMatrixᵀ) ⬝ᵥ
          (Matrix.diagonal π *ᵥ (F.featureMatrix *ᵥ (fun k ↦ θ k))) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = (F.featureMatrix *ᵥ (fun k ↦ θ k)) ⬝ᵥ
          (Matrix.diagonal π *ᵥ (F.featureMatrix *ᵥ (fun k ↦ θ k))) := by
          rw [Matrix.vecMul_transpose]
    _ = dNormSq π (F.approxValue θ) := by
          rw [← F.approxValue_eq_mulVec]
          simp [dotProduct, Matrix.mulVec_diagonal, dNormSq_eq_sum, sq, mul_left_comm]

/-- Positive definiteness of $\Sigma = \Phi^\top D \Phi$ when $\pi(s) > 0$ for all $s$. -/
theorem posDef_featureCov {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) :
    (F.featureCov π).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (F.isHermitian_featureCov π) fun x hx ↦ ?_
  let θ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ (F.featureCov π *ᵥ x) = dNormSq π (F.approxValue θ) := by
    simpa [θ] using F.dotProduct_featureCov_mulVec π θ
  rw [hquad, dNormSq_eq_sum]
  have hzero : F.approxValue 0 = 0 := F.approxValueLinear.map_zero
  have hne : F.approxValue θ ≠ 0 := fun h0 ↦
    hx (congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ (v : Fin K → ℝ))
      (F.injective_approxValue (h0.trans hzero.symm)))
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hπ s).le (sq_nonneg _))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (hπ s₀) (sq_pos_of_ne_zero hs₀)⟩

/-- Smallest eigenvalue $\omega = \lambda_{\min}(\Sigma)$ of $\Sigma = \Phi^\top D \Phi$. -/
noncomputable def minEig (π : S → ℝ) [NeZero K] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (F.isHermitian_featureCov π).eigenvalues

/-- Definitional equality for `LinearFeatureMap.minEig`. -/
lemma minEig_def (π : S → ℝ) [NeZero K] :
    F.minEig π = Finset.univ.inf' Finset.univ_nonempty (F.isHermitian_featureCov π).eigenvalues :=
  rfl

/-- Every eigenvalue of $\Sigma$ is at least `F.minEig π`. -/
lemma minEig_le_eigenvalue (π : S → ℝ) [NeZero K] (i : Fin K) :
    F.minEig π ≤ (F.isHermitian_featureCov π).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Spectral attainment: there exists an eigenindex attaining `F.minEig π`. -/
lemma exists_eigenvalue_eq_minEig (π : S → ℝ) [NeZero K] :
    ∃ i : Fin K, (F.isHermitian_featureCov π).eigenvalues i = F.minEig π :=
  Finset.exists_mem_eq_inf' Finset.univ_nonempty (F.isHermitian_featureCov π).eigenvalues |>.imp
    fun _ hi ↦ hi.2.symm

private lemma dNormSq_approxValue_eigenvector (π : S → ℝ) (i : Fin K) :
    dNormSq π (F.approxValue ((F.isHermitian_featureCov π).eigenvectorBasis i)) =
      (F.isHermitian_featureCov π).eigenvalues i := by
  set hHerm := F.isHermitian_featureCov π
  set b := hHerm.eigenvectorBasis
  rw [← F.dotProduct_featureCov_mulVec π (b i)]
  have heig : (F.featureCov π) *ᵥ (fun k : Fin K ↦ b i k) =
      hHerm.eigenvalues i • (fun k : Fin K ↦ b i k) := by
    simpa using hHerm.mulVec_eigenvectorBasis i
  rw [heig, dotProduct_smul, smul_eq_mul]
  have hdot : (fun k : Fin K ↦ b i k) ⬝ᵥ (fun k : Fin K ↦ b i k) = 1 := by
    change ⟪b i, b i⟫ = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [hdot, mul_one]

/-- Rayleigh quotient lower bound $\omega \|\theta\|^2 \le \|\hat{V}_\theta\|_D^2$ for all
$\theta \in \mathbb{R}^K$. -/
theorem minEig_mul_norm_sq_le_dNormSq (π : S → ℝ) [NeZero K]
    (θ : EuclideanSpace ℝ (Fin K)) :
    F.minEig π * ‖θ‖ ^ 2 ≤ dNormSq π (F.approxValue θ) := by
  classical
  set hHerm := F.isHermitian_featureCov π
  set b := hHerm.eigenvectorBasis
  let c : Fin K → ℝ := fun i ↦ (b.repr θ) i
  have hrepr : ∑ i : Fin K, c i • b i = θ := b.sum_repr θ
  have horth_ite : ∀ i j : Fin K, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hnorm_sq : ‖θ‖ ^ 2 = ∑ i : Fin K, c i ^ 2 := by
    have h1 : ‖θ‖ ^ 2 = ⟪θ, θ⟫ := (real_inner_self_eq_norm_sq θ).symm
    rw [h1, ← hrepr, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · simp only [real_inner_smul_left, real_inner_smul_right, horth_ite i i, ↓reduceIte, mul_one,
        sq]
    · intro j _ hji
      simp only [real_inner_smul_left, real_inner_smul_right, horth_ite i j, hji.symm, ↓reduceIte,
        mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hquad_eig : dNormSq π (F.approxValue θ) = ∑ i : Fin K, hHerm.eigenvalues i * c i ^ 2 := by
    rw [← F.dotProduct_featureCov_mulVec π θ]
    have hvec : (fun k : Fin K ↦ θ k) = ∑ i : Fin K, c i • (fun k : Fin K ↦ b i k) := by
      ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k) hrepr.symm
      simpa [c] using hk
    rw [hvec, Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    have heig : ∀ j : Fin K, (F.featureCov π) *ᵥ (fun k : Fin K ↦ b j k) =
        hHerm.eigenvalues j • (fun k : Fin K ↦ b j k) := fun j ↦ by
      simpa using hHerm.mulVec_eigenvectorBasis j
    simp_rw [Matrix.mulVec_smul, heig, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have hbi : (fun k : Fin K ↦ b i k) ⬝ᵥ (fun k : Fin K ↦ b i k) = 1 := by
        change ⟪b i, b i⟫ = 1
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      rw [hbi, mul_one]; ring
    · intro j _ hji
      have hbij : (fun k : Fin K ↦ b i k) ⬝ᵥ (fun k : Fin K ↦ b j k) = 0 := by
        change ⟪b j, b i⟫ = 0
        simp only [horth_ite j i, hji, ↓reduceIte]
      rw [hbij, mul_zero, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hnorm_sq, hquad_eig, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (F.minEig_le_eigenvalue π i) (sq_nonneg _)

/-- Strict positivity $\omega > 0$ of the smallest eigenvalue of $\Sigma$ when $\pi > 0$ and
$K \ge 1$. -/
theorem minEig_pos {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) [NeZero K] : 0 < F.minEig π := by
  obtain ⟨i₀, hi₀⟩ := F.exists_eigenvalue_eq_minEig π
  set b := (F.isHermitian_featureCov π).eigenvectorBasis
  have hne : (fun k : Fin K ↦ b i₀ k) ≠ 0 := fun h0 ↦ by
    have : ‖b i₀‖ = 0 := by
      rw [norm_eq_zero]; ext k; exact congrFun h0 k
    linarith [b.orthonormal.1 i₀]
  have hpos := (F.posDef_featureCov hπ).dotProduct_mulVec_pos hne
  rw [star_trivial, F.dotProduct_featureCov_mulVec, F.dNormSq_approxValue_eigenvector π i₀, hi₀]
    at hpos
  exact hpos

/-- The smallest eigenvalue of $\Sigma$ satisfies $\omega \le 1$. -/
theorem minEig_le_one {π : S → ℝ} (hπ : IsProbDist π) [NeZero K] : F.minEig π ≤ 1 := by
  set b := (F.isHermitian_featureCov π).eigenvectorBasis
  have hle := F.minEig_mul_norm_sq_le_dNormSq π (b 0)
  have hle2 := F.dNormSq_approxValue_le_norm_sq hπ (b 0)
  have hnorm : ‖b 0‖ ^ 2 = 1 := by rw [b.orthonormal.1 0, one_pow]
  rw [hnorm, mul_one] at hle
  rw [hnorm] at hle2
  linarith

/-- When $K \ge 2$ and $\pi > 0$, the smallest eigenvalue of $\Sigma$ satisfies $\omega < 1$
strictly. -/
theorem minEig_lt_one_of_two_le {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ s : S, 0 < π s)
    (hK : 2 ≤ K) [NeZero K] : F.minEig π < 1 := by
  set b := (F.isHermitian_featureCov π).eigenvectorBasis
  obtain ⟨i₀, hi₀⟩ := F.exists_eigenvalue_eq_minEig π
  set θ := b i₀
  have hθ_norm : ‖θ‖ = 1 := b.orthonormal.1 i₀
  have horth_ite : ∀ i j : Fin K, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hquad_eq : dNormSq π (F.approxValue θ) = F.minEig π :=
    (F.dNormSq_approxValue_eigenvector π i₀).trans hi₀
  refine lt_of_le_of_ne (F.minEig_le_one hπ) fun hEq ↦ ?_
  have hsum_zero : ∑ s : S, π s * (1 - ⟪F.phi s, θ⟫ ^ 2) = 0 := by
    have h1 : ∑ s : S, π s * (1 - ⟪F.phi s, θ⟫ ^ 2) =
        ∑ s : S, π s - ∑ s : S, π s * ⟪F.phi s, θ⟫ ^ 2 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    change ∑ s : S, π s * (1 - ⟪F.phi s, θ⟫ ^ 2) = 0
    rw [h1, hπ.sum_eq_one]
    have hd : ∑ s : S, π s * ⟪F.phi s, θ⟫ ^ 2 = dNormSq π (F.approxValue θ) := by
      rw [dNormSq_eq_sum]; rfl
    rw [hd, hquad_eq, hEq, sub_self]
  have hterm_nonneg : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ π s * (1 - ⟪F.phi s, θ⟫ ^ 2) := by
    intro s _
    have hcs : ⟪F.phi s, θ⟫ ^ 2 ≤ 1 := by
      calc ⟪F.phi s, θ⟫ ^ 2 ≤ (‖F.phi s‖ * ‖θ‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact abs_real_inner_le_norm (F.phi s) θ)
        _ = ‖F.phi s‖ ^ 2 := by rw [hθ_norm, mul_one]
        _ ≤ 1 := F.norm_sq_le_one s
    exact mul_nonneg (hπ.nonneg s) (sub_nonneg.mpr hcs)
  have hall_one : ∀ s : S, ⟪F.phi s, θ⟫ ^ 2 = 1 := by
    intro s
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero s (Finset.mem_univ s)
    rcases mul_eq_zero.mp hzero with hπ0 | hsub0
    · exact False.elim ((hπ_pos s).ne' hπ0)
    · exact (sub_eq_zero.mp hsub0).symm
  have hphi_collinear : ∀ s : S, F.phi s = ⟪F.phi s, θ⟫ • θ := by
    intro s
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    have hsq : ‖F.phi s - ⟪F.phi s, θ⟫ • θ‖ ^ 2 = ‖F.phi s‖ ^ 2 - ⟪F.phi s, θ⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hθ_norm, mul_one,
        real_inner_smul_right, sq_abs]
      ring
    linarith [F.norm_sq_le_one s, hall_one s, sq_nonneg ‖F.phi s - ⟪F.phi s, θ⟫ • θ‖]
  let i₁ : Fin K := ⟨if (i₀ : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hi₁_ne : i₁ ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i₁] at hv
    split_ifs at hv with h0 <;> omega
  have horth : ⟪θ, b i₁⟫ = 0 := by
    change ⟪b i₀, b i₁⟫ = 0
    simp only [horth_ite i₀ i₁, hi₁_ne.symm, ↓reduceIte]
  have happrox0 : F.approxValue (b i₁) = 0 := by
    ext s
    rw [approxValue_apply, hphi_collinear s, real_inner_smul_left, horth, mul_zero, Pi.zero_apply]
  have hzero : F.approxValue 0 = 0 := F.approxValueLinear.map_zero
  have hbi₁_zero : b i₁ = 0 := F.injective_approxValue (happrox0.trans hzero.symm)
  have hbi₁_norm : ‖b i₁‖ = 1 := b.orthonormal.1 i₁
  rw [hbi₁_zero, norm_zero] at hbi₁_norm
  norm_num at hbi₁_norm

end WeightedInnerAndCovariance

/-! #### Stationary-Weighted $D$-Orthogonal Projection $\Pi_D$ -/

section WeightedL2Equiv

variable {S : Type*}

/-- Isometric linear equivalence between `(S → ℝ)` equipped with $\langle \cdot, \cdot \rangle_D$
and `EuclideanSpace ℝ S` when $\pi(s) > 0$ for all $s \in \mathcal{S}$. -/
noncomputable def toWeightedL2 (π : S → ℝ) (hπ : ∀ s : S, 0 < π s) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun V := WithLp.toLp 2 (fun s ↦ √(π s) * V s)
  invFun v s := v s / √(π s)
  left_inv V := funext fun s ↦ mul_div_cancel_left₀ (V s) (Real.sqrt_pos.mpr (hπ s)).ne'
  right_inv v := by
    ext s
    exact mul_div_cancel₀ (v s) (Real.sqrt_pos.mpr (hπ s)).ne'
  map_add' V₁ V₂ := by ext s; simp [mul_add]
  map_smul' c V := by ext s; simp [mul_left_comm]

/-- Forward evaluation of `toWeightedL2`. -/
@[simp]
lemma toWeightedL2_apply (π : S → ℝ) (hπ : ∀ s : S, 0 < π s) (V : S → ℝ) (s : S) :
    toWeightedL2 π hπ V s = √(π s) * V s := rfl

/-- Inverse evaluation of `toWeightedL2`. -/
@[simp]
lemma toWeightedL2_symm_apply (π : S → ℝ) (hπ : ∀ s : S, 0 < π s) (v : EuclideanSpace ℝ S) (s : S) :
    (toWeightedL2 π hπ).symm v s = v s / √(π s) := rfl

end WeightedL2Equiv

section WeightedProjection

variable {S : Type*} [Fintype S] {K : ℕ} (F : LinearFeatureMap S K)

/-- `toWeightedL2` preserves inner products: $\langle W V_1, W V_2 \rangle_{\mathbb{R}^S} =
\langle V_1, V_2 \rangle_D$. -/
lemma inner_toWeightedL2 (π : S → ℝ) (hπ : ∀ s : S, 0 < π s) (V₁ V₂ : S → ℝ) :
    ⟪toWeightedL2 π hπ V₁, toWeightedL2 π hπ V₂⟫ = dInner π V₁ V₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toWeightedL2_apply, dInner_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc (√(π s) * V₂ s) * (√(π s) * V₁ s)
      = (√(π s) * √(π s)) * (V₁ s * V₂ s) := by ring
    _ = π s * (V₁ s * V₂ s) := by rw [Real.mul_self_sqrt (hπ s).le]

/-- $D$-orthogonal projection $\Pi_D(V)$ onto the feature subspace $\{\Phi \theta : \theta \in
\mathbb{R}^K\}$. -/
noncomputable def dProj {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (V : S → ℝ) : S → ℝ :=
  (toWeightedL2 π hπ).symm
    (((LinearMap.range ((toWeightedL2 π hπ).toLinearMap.comp F.approxValueLinear)).starProjection)
      (toWeightedL2 π hπ V))

/-- Definitional equality for `LinearFeatureMap.dProj`. -/
lemma dProj_def {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (V : S → ℝ) :
    F.dProj hπ V = (toWeightedL2 π hπ).symm
      (((LinearMap.range ((toWeightedL2 π hπ).toLinearMap.comp F.approxValueLinear)).starProjection)
        (toWeightedL2 π hπ V)) := rfl

/-- $\Pi_D(V)$ lies in the span $\{\hat{V}_\theta : \theta \in \mathbb{R}^K\}$. -/
theorem dProj_mem_range {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (V : S → ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin K), F.dProj hπ V = F.approxValue θ := by
  set U := LinearMap.range ((toWeightedL2 π hπ).toLinearMap.comp F.approxValueLinear)
  have hmem : U.starProjection (toWeightedL2 π hπ V) ∈ U := U.starProjection_apply_mem _
  obtain ⟨θ, hθ⟩ := LinearMap.mem_range.mp hmem
  refine ⟨θ, ?_⟩
  rw [dProj_def, ← hθ]
  exact (toWeightedL2 π hπ).symm_apply_apply (F.approxValue θ)

/-- Orthogonality $\langle V - \Pi_D(V), \hat{V}_\theta \rangle_D = 0$ for all $\theta$. -/
theorem dInner_sub_dProj_eq_zero {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (V : S → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    dInner π (V - F.dProj hπ V) (F.approxValue θ) = 0 := by
  set U := LinearMap.range ((toWeightedL2 π hπ).toLinearMap.comp F.approxValueLinear)
  have hmem : toWeightedL2 π hπ (F.approxValue θ) ∈ U :=
    LinearMap.mem_range.mpr ⟨θ, rfl⟩
  have horth : ⟪toWeightedL2 π hπ V - U.starProjection (toWeightedL2 π hπ V),
      toWeightedL2 π hπ (F.approxValue θ)⟫ = 0 :=
    U.starProjection_inner_eq_zero (toWeightedL2 π hπ V) _ hmem
  rw [← inner_toWeightedL2 π hπ (V - F.dProj hπ V) (F.approxValue θ), map_sub, dProj_def,
    (toWeightedL2 π hπ).apply_symm_apply]
  exact horth

/-- Variational characterization: $\Pi_D(V) = \hat{V}_\theta$ iff $\langle V - \hat{V}_\theta,
\hat{V}_{\theta'} \rangle_D = 0$ for all $\theta'$. -/
theorem dProj_eq_approxValue_iff {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) (V : S → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    F.dProj hπ V = F.approxValue θ ↔
      ∀ θ' : EuclideanSpace ℝ (Fin K), dInner π (V - F.approxValue θ) (F.approxValue θ') = 0 := by
  refine ⟨fun h θ' ↦ h ▸ F.dInner_sub_dProj_eq_zero hπ V θ', fun h ↦ ?_⟩
  set U := LinearMap.range ((toWeightedL2 π hπ).toLinearMap.comp F.approxValueLinear)
  have hmem : toWeightedL2 π hπ (F.approxValue θ) ∈ U := LinearMap.mem_range.mpr ⟨θ, rfl⟩
  have horth : ∀ w ∈ U, ⟪toWeightedL2 π hπ V - toWeightedL2 π hπ (F.approxValue θ), w⟫ = 0 := by
    rintro w ⟨θ', rfl⟩
    change ⟪toWeightedL2 π hπ V - toWeightedL2 π hπ (F.approxValue θ),
      toWeightedL2 π hπ (F.approxValue θ')⟫ = 0
    rw [← map_sub, inner_toWeightedL2]
    exact h θ'
  have hproj : U.starProjection (toWeightedL2 π hπ V) = toWeightedL2 π hπ (F.approxValue θ) :=
    U.eq_starProjection_of_mem_of_inner_eq_zero hmem horth
  rw [dProj_def, hproj, (toWeightedL2 π hπ).symm_apply_apply]

end WeightedProjection

end LinearFeatureMap

/-! ### 4. TD(0) Update Direction, Steady-State Dynamics, and Projected Bellman Solution -/

section TDOperators

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A) (μ : S → A)
  {K : ℕ} (F : LinearFeatureMap S K)

/-- Single-sample TD(0) update direction
$g(\theta; s, s') = \big(R_\mu(s) + \gamma \langle \phi(s'), \theta \rangle -
\langle \phi(s), \theta \rangle\big)\phi(s)$. -/
noncomputable def tdDirection (θ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    EuclideanSpace ℝ (Fin K) :=
  (M.policyReward μ s + M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫) • F.phi s

/-- Definitional equality for `tdDirection`. -/
lemma tdDirection_def (θ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    tdDirection M μ F θ s s' =
      (M.policyReward μ s + M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫) • F.phi s := rfl

/-- One-step conditional expected TD(0) direction $\mathbb{E}[g(\theta; s_t, s_{t+1}) \mid s_t = s]
= \sum_{s'} P_\mu(s, s') g(\theta; s, s')$. -/
noncomputable def stateTdDirection (θ : EuclideanSpace ℝ (Fin K)) (s : S) :
    EuclideanSpace ℝ (Fin K) :=
  ∑ s' : S, M.policyMatrix μ s s' • tdDirection M μ F θ s s'

/-- Definitional equality for `stateTdDirection`. -/
lemma stateTdDirection_def (θ : EuclideanSpace ℝ (Fin K)) (s : S) :
    stateTdDirection M μ F θ s =
      ∑ s' : S, M.policyMatrix μ s s' • tdDirection M μ F θ s s' := rfl

/-- Closed-form Bellman evaluation formula
`stateTdDirection M μ F θ s = ((T_μ V̂_θ)(s) - V̂_θ(s)) • φ(s)`. -/
lemma stateTdDirection_eq_bellmanOp_sub (θ : EuclideanSpace ℝ (Fin K)) (s : S) :
    stateTdDirection M μ F θ s =
      (M.bellmanOp μ (F.approxValue θ) s - F.approxValue θ s) • F.phi s := by
  simp only [stateTdDirection_def, tdDirection_def, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    (M.isStochasticMatrix_policyMatrix μ).row_sum s, one_mul, mul_left_comm (M.policyMatrix μ s _),
    M.bellmanOp_apply, Matrix.mulVec, dotProduct, LinearFeatureMap.approxValue_apply,
    Finset.mul_sum]

/-- Steady-state TD(0) update direction $\bar{g}(\theta) = \mathbb{E}_{s \sim \pi, s' \sim
P_\mu(\cdot \mid s)}[g(\theta; s, s')]$ (`\eqref{eqn:steady-stateTD}`). -/
noncomputable def steadyTdDirection (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  ∑ s : S, π s • stateTdDirection M μ F θ s

/-- Definitional equality for `steadyTdDirection`. -/
lemma steadyTdDirection_def (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTdDirection M μ F π θ = ∑ s : S, π s • stateTdDirection M μ F θ s := rfl

/-- Double-sum expansion $\bar{g}(\theta) = \sum_{s, s'} \pi(s) P_\mu(s, s') g(\theta; s, s')$. -/
theorem steadyTdDirection_eq_sum_prod (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTdDirection M μ F π θ =
      ∑ s : S, ∑ s' : S, (π s * M.policyMatrix μ s s') • tdDirection M μ F θ s s' := by
  simp only [steadyTdDirection_def, stateTdDirection_def, Finset.smul_sum, smul_smul]

/-- Inner-product identity $\langle \theta', \bar{g}(\theta) \rangle = \langle \mathcal{T}_\mu
\hat{V}_\theta - \hat{V}_\theta, \hat{V}_{\theta'} \rangle_D$. -/
theorem inner_steadyTdDirection_eq_dInner (π : S → ℝ) (θ' θ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ', steadyTdDirection M μ F π θ⟫ =
      LinearFeatureMap.dInner π (M.bellmanOp μ (F.approxValue θ) - F.approxValue θ)
        (F.approxValue θ') := by
  simp only [steadyTdDirection_def, stateTdDirection_eq_bellmanOp_sub, smul_smul, inner_sum,
    real_inner_smul_right, LinearFeatureMap.dInner_eq_sum, Pi.sub_apply,
    LinearFeatureMap.approxValue_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_comm (F.phi s) θ']
  ring

/-- Equivalence between steady-state zeros $\bar{g}(\theta) = 0$ and the projected Bellman equation
$\Pi_D \mathcal{T}_\mu (\Phi \theta) = \Phi \theta$. -/
theorem steadyTdDirection_eq_zero_iff_dProj_eq {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTdDirection M μ F π θ = 0 ↔
      F.dProj hπ (M.bellmanOp μ (F.approxValue θ)) = F.approxValue θ := by
  rw [F.dProj_eq_approxValue_iff hπ]
  simp_rw [← inner_steadyTdDirection_eq_dInner M μ F π]
  refine ⟨fun h θ' ↦ by rw [h, inner_zero_right], fun h ↦ ?_⟩
  have hself := h (steadyTdDirection M μ F π θ)
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself

/-- Linear part $\bar{A} \theta = \sum_{s} \pi(s) \big(\gamma (P_\mu \hat{V}_\theta)(s) -
\hat{V}_\theta(s)\big) \phi(s)$ of the steady-state TD(0) operator. -/
noncomputable def steadyTdLinearMap (π : S → ℝ) :
    EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) where
  toFun θ := ∑ s : S, (π s * (M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s -
    F.approxValue θ s)) • F.phi s
  map_add' θ₁ θ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hV : F.approxValue (θ₁ + θ₂) = F.approxValue θ₁ + F.approxValue θ₂ :=
      F.approxValueLinear.map_add θ₁ θ₂
    rw [hV, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, ← add_smul]
    congr 1; ring
  map_smul' c θ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hV : F.approxValue (c • θ) = c • F.approxValue θ :=
      F.approxValueLinear.map_smul c θ
    rw [hV, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_smul]
    congr 1; ring

/-- Affine decomposition $\bar{g}(\theta) = \bar{A}\theta - \bar{b}$ where
$\bar{b} = -\sum_s \pi(s) R_\mu(s) \phi(s)$ (Appendix A, line 75). -/
theorem steadyTdDirection_eq_affine (π : S → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTdDirection M μ F π θ =
      steadyTdLinearMap M μ F π θ - (- ∑ s : S, (π s * M.policyReward μ s) • F.phi s) := by
  rw [sub_neg_eq_add, steadyTdDirection_def]
  simp only [stateTdDirection_eq_bellmanOp_sub, smul_smul, M.bellmanOp_apply]
  dsimp only [steadyTdLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← add_smul]
  congr 1
  ring

/-- Quadratic form identity for the linear part $\bar{A}$:
$\langle \theta_1, \bar{A} \theta_2 \rangle = \gamma \langle \hat{V}_{\theta_1}, P_\mu
\hat{V}_{\theta_2} \rangle_D - \langle \hat{V}_{\theta_1}, \hat{V}_{\theta_2} \rangle_D$. -/
theorem inner_steadyTdLinearMap (π : S → ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ₁, steadyTdLinearMap M μ F π θ₂⟫ =
      M.discount * LinearFeatureMap.dInner π (F.approxValue θ₁)
        (M.policyMatrix μ *ᵥ F.approxValue θ₂) -
        LinearFeatureMap.dInner π (F.approxValue θ₁) (F.approxValue θ₂) := by
  dsimp only [steadyTdLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [inner_sum, real_inner_smul_right, LinearFeatureMap.dInner_eq_sum,
    LinearFeatureMap.approxValue_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_comm (F.phi s) θ₁]
  ring

/-- Negative definiteness of $\bar{A}$:
$\langle \theta, \bar{A} \theta \rangle \le -(1 - \gamma) \|\hat{V}_\theta\|_D^2$. -/
theorem inner_self_steadyTdLinearMap_le {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) (θ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ, steadyTdLinearMap M μ F π θ⟫ ≤
      -(1 - M.discount) * LinearFeatureMap.dNormSq π (F.approxValue θ) := by
  rw [inner_steadyTdLinearMap]
  set V := F.approxValue θ
  have hcontract : weightedLpNorm π (M.policyMatrix μ *ᵥ V) 2 ≤ weightedLpNorm π V 2 :=
    (M.isStochasticMatrix_policyMatrix μ).weightedLpNorm_mulVec_le hstat hπ V (by norm_num)
  have hcs : LinearFeatureMap.dInner π V (M.policyMatrix μ *ᵥ V) ≤
      LinearFeatureMap.dNormSq π V := by
    calc LinearFeatureMap.dInner π V (M.policyMatrix μ *ᵥ V)
        ≤ |LinearFeatureMap.dInner π V (M.policyMatrix μ *ᵥ V)| := le_abs_self _
      _ ≤ √(LinearFeatureMap.dNormSq π V) *
            √(LinearFeatureMap.dNormSq π (M.policyMatrix μ *ᵥ V)) :=
          LinearFeatureMap.abs_dInner_le_sqrt_mul_sqrt hπ V (M.policyMatrix μ *ᵥ V)
      _ = weightedLpNorm π V 2 * weightedLpNorm π (M.policyMatrix μ *ᵥ V) 2 := by
          rw [LinearFeatureMap.dNormSq_eq_weightedLpNorm_sq hπ,
            LinearFeatureMap.dNormSq_eq_weightedLpNorm_sq hπ,
            Real.sqrt_sq (weightedLpNorm_nonneg hπ V 2),
            Real.sqrt_sq (weightedLpNorm_nonneg hπ (M.policyMatrix μ *ᵥ V) 2)]
      _ ≤ weightedLpNorm π V 2 * weightedLpNorm π V 2 :=
          mul_le_mul_of_nonneg_left hcontract (weightedLpNorm_nonneg hπ V 2)
      _ = LinearFeatureMap.dNormSq π V := by
          rw [LinearFeatureMap.dNormSq_eq_weightedLpNorm_sq hπ, sq]
  change M.discount * LinearFeatureMap.dInner π V (M.policyMatrix μ *ᵥ V) -
      LinearFeatureMap.dNormSq π V ≤ -(1 - M.discount) * LinearFeatureMap.dNormSq π V
  nlinarith [M.discount_pos, hcs]

/-- Existence and uniqueness of the solution $\theta^*$ to the projected Bellman equation
$\Pi_D \mathcal{T}_\mu (\Phi \theta^*) = \Phi \theta^*$ (and equivalently $\bar{g}(\theta^*) = 0$).
-/
theorem existsUnique_projectedBellmanParam {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) :
    ∃! θStar : EuclideanSpace ℝ (Fin K),
      F.dProj hπ (M.bellmanOp μ (F.approxValue θStar)) = F.approxValue θStar := by
  simp_rw [← steadyTdDirection_eq_zero_iff_dProj_eq M μ F hπ]
  set A := steadyTdLinearMap M μ F π
  set b : EuclideanSpace ℝ (Fin K) := - ∑ s : S, (π s * M.policyReward μ s) • F.phi s
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro θ hθ
    have hle := inner_self_steadyTdLinearMap_le M μ F (fun s ↦ (hπ s).le) hstat θ
    change ⟪θ, A θ⟫ ≤ _ at hle
    rw [hθ, inner_zero_right] at hle
    have hpos1m : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
    have hnorm0 : LinearFeatureMap.dNormSq π (F.approxValue θ) ≤ 0 := by nlinarith
    have hV0 : F.approxValue θ = 0 := by
      ext s
      rw [LinearFeatureMap.dNormSq_eq_sum] at hnorm0
      have hs := le_antisymm
        (Finset.single_le_sum (fun s' _ ↦ mul_nonneg (hπ s').le (sq_nonneg _)) (Finset.mem_univ s)
          |>.trans hnorm0)
        (mul_nonneg (hπ s).le (sq_nonneg _))
      rcases mul_eq_zero.mp hs with hπ0 | hsq0
      · exact False.elim ((hπ s).ne' hπ0)
      · exact sq_eq_zero_iff.mp hsq0
    have hzero : F.approxValue 0 = 0 := F.approxValueLinear.map_zero
    exact F.injective_approxValue (hV0.trans hzero.symm)
  have hbij : Function.Bijective A :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨θStar, hθStar, huniq⟩ := hbij.existsUnique b
  refine ⟨θStar, ?_, fun θ hθ ↦ huniq θ ?_⟩
  · dsimp only
    rw [steadyTdDirection_eq_affine, hθStar, sub_self]
  · dsimp only at hθ
    rw [steadyTdDirection_eq_affine, sub_eq_zero] at hθ
    exact hθ

/-- Unique solution $\theta^* \in \mathbb{R}^K$ of the projected Bellman equation
$\Pi_D \mathcal{T}_\mu (\Phi \theta^*) = \Phi \theta^*$. -/
noncomputable def projectedBellmanParam {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) : EuclideanSpace ℝ (Fin K) :=
  (existsUnique_projectedBellmanParam M μ F hπ hstat).choose

/-- Definitional equality for `projectedBellmanParam`. -/
lemma projectedBellmanParam_def {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) :
    projectedBellmanParam M μ F hπ hstat =
      (existsUnique_projectedBellmanParam M μ F hπ hstat).choose := rfl

/-- `projectedBellmanParam` solves the projected Bellman equation
$\Pi_D \mathcal{T}_\mu (\Phi \theta^*) = \Phi \theta^*$. -/
@[simp]
theorem dProj_bellmanOp_projectedBellmanParam {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) :
    F.dProj hπ (M.bellmanOp μ (F.approxValue (projectedBellmanParam M μ F hπ hstat))) =
      F.approxValue (projectedBellmanParam M μ F hπ hstat) :=
  (existsUnique_projectedBellmanParam M μ F hπ hstat).choose_spec.1

/-- `projectedBellmanParam` is a zero of the steady-state TD(0) direction ($\bar{g}(\theta^*) = 0$).
-/
@[simp]
theorem steadyTdDirection_projectedBellmanParam {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) :
    steadyTdDirection M μ F π (projectedBellmanParam M μ F hπ hstat) = 0 :=
  (steadyTdDirection_eq_zero_iff_dProj_eq M μ F hπ _).mpr
    (dProj_bellmanOp_projectedBellmanParam M μ F hπ hstat)

/-- Uniqueness of `projectedBellmanParam`. -/
theorem eq_projectedBellmanParam_of_dProj_eq {π : S → ℝ} (hπ : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) {θ : EuclideanSpace ℝ (Fin K)}
    (hθ : F.dProj hπ (M.bellmanOp μ (F.approxValue θ)) = F.approxValue θ) :
    θ = projectedBellmanParam M μ F hπ hstat :=
  (existsUnique_projectedBellmanParam M μ F hπ hstat).choose_spec.2 θ hθ

end TDOperators

end Papers.arxiv_2403_02476
