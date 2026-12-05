module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Saber Jafarpour, Yongxin Chen,
   "Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems", arXiv:2409.09334
   (v1), https://arxiv.org/abs/2409.09334v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems

This module establishes the shared discrete-time stochastic and deterministic rollout trajectories,
Lipschitz drift assumptions, sub-Gaussian vector characterization (`def: subG`), deterministic and
probabilistic reachable sets (`def: DRS`, `def: PRS`), scaling factors $\psi_t$ and $\Psi_t$
(`eq: Psi val`), and norm-concentration constants $\varepsilon_1, \varepsilon_2$
(`eq: epsilon val`).

## Main declarations

- `Papers.arxiv_2409_09334.detTrajectory`, `Papers.arxiv_2409_09334.stochTrajectory`,
  `Papers.arxiv_2409_09334.stochStep`: deterministic and noisy discrete-time state rollouts.
- `Papers.arxiv_2409_09334.IsDriftLipschitz`: step-wise state Lipschitz condition on $f$.
- `Papers.arxiv_2409_09334.IsSubGaussianVec`: zero-mean directional sub-Gaussian random vector
  (`def: subG`), with equivalence to `ProbabilityTheory.IsSubgaussianVec`.
- `Papers.arxiv_2409_09334.detReachableSet`, `Papers.arxiv_2409_09334.IsOverApproxDRS`,
  `Papers.arxiv_2409_09334.IsDeltaPRS`: deterministic reachable set (`def: DRS`),
  over-approximation, and $\delta$-probabilistic reachable set (`def: PRS`).
- `Papers.arxiv_2409_09334.psi`, `Papers.arxiv_2409_09334.psiFactor`,
  `Papers.arxiv_2409_09334.capPsi`, `Papers.arxiv_2409_09334.capPsiLiteral`: cumulative
  squared-Lipschitz products and disturbance variance accumulation, together with recurrence and
  nonzero-Lipschitz equivalence lemmas.
- `Papers.arxiv_2409_09334.eps1`, `Papers.arxiv_2409_09334.eps2`,
  `Papers.arxiv_2409_09334.stochDevRadius`: net-discretization constants and stochastic deviation
  radius.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.09334v1`):
- `\label{sys: d-t ss}`, `\label{sys: d-t ds}`: `stochTrajectory`, `detTrajectory`.
- `\label{ass: Lipschitz f}`: `IsDriftLipschitz`.
- `\label{def: DRS}`, `\label{eq: DRS}`: `detReachableSet`, `IsOverApproxDRS`.
- `\label{def: subG}`, `\label{eq: subG}`: `IsSubGaussianVec`,
  `isSubGaussianVec_iff_isSubgaussianVec`.
- `\label{ass: bounded sigma}`: coordinate-wise / step-wise `IsSubGaussianVec` with proxy
  `(σ t) ^ 2`.
- `\label{def: PRS}`, `\label{eq: def p-PRS}`: `IsDeltaPRS`.
- `\label{eq: Psi val}`: `psi`, `capPsi`, `capPsiLiteral`.
- `\label{eq: epsilon val}`, `\label{eq: thm1}`: `eps1`, `eps2`, `stochDevRadius`.

## Formalization Notes

- For `eq: Psi val`, when some $L_k = 0$ (allowed by `ass: Lipschitz f`, $L_k \ge 0$), the paper's
  literal expression $\psi_{t-1} \sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$ evaluates $0 \cdot 0^{-1}$
  or undefined division by zero. `capPsi` uses the exact recurrence form
  $\sum_{k=0}^{t-1} \sigma_k^2 \prod_{j=k+1}^{t-1} L_j^2$, and `capPsi_eq_capPsiLiteral` proves
  agreement whenever $L_k \ne 0$ for all $k < t$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Filter PaperLib
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_09334

/-! ### 1. Deterministic and Stochastic Rollout Trajectories -/

section DetRollout

variable {E U : Type*}

/-- Deterministic trajectory $x_t$ of `x_{t+1} = f(x_t, u_t, t)` starting at `x₀`, defined via
`Dynamics.stateRollout`. -/
def detTrajectory (f : E → U → ℕ → E) (x₀ : E) (u : ℕ → U) (t : ℕ) : E :=
  Dynamics.stateRollout (fun k x v ↦ f x v k) x₀ u t

lemma detTrajectory_def (f : E → U → ℕ → E) (x₀ : E) (u : ℕ → U) :
    detTrajectory f x₀ u = Dynamics.stateRollout (fun k x v ↦ f x v k) x₀ u := rfl

@[simp, grind =]
lemma detTrajectory_zero (f : E → U → ℕ → E) (x₀ : E) (u : ℕ → U) :
    detTrajectory f x₀ u 0 = x₀ := rfl

@[simp, grind =]
lemma detTrajectory_succ (f : E → U → ℕ → E) (x₀ : E) (u : ℕ → U) (t : ℕ) :
    detTrajectory f x₀ u (t + 1) = f (detTrajectory f x₀ u t) (u t) t := rfl

end DetRollout

section StochRollout

variable {E U : Type*} [Add E]

/-- One-step transition combining deterministic drift `f` and additive noise sample `w`:
$(t, x, u) \mapsto f(x, u, t) + w(t)$. -/
def stochStep (f : E → U → ℕ → E) (w : ℕ → E) (t : ℕ) (x : E) (u : U) : E :=
  f x u t + w t

lemma stochStep_def (f : E → U → ℕ → E) (w : ℕ → E) :
    stochStep f w = fun t x u ↦ f x u t + w t := rfl

@[simp, grind =]
lemma stochStep_apply (f : E → U → ℕ → E) (w : ℕ → E) (t : ℕ) (x : E) (u : U) :
    stochStep f w t x u = f x u t + w t := rfl

/-- Stochastic trajectory $X_t(\omega)$ of `X_{t+1} = f(X_t, u_t, t) + w_t(\omega)` starting at
initial state `x₀`, defined via `Dynamics.stateRollout`. -/
def stochTrajectory {Ω : Type*} (f : E → U → ℕ → E) (w : ℕ → Ω → E)
    (x₀ : E) (u : ℕ → U) (t : ℕ) (ω : Ω) : E :=
  Dynamics.stateRollout (stochStep f fun k ↦ w k ω) x₀ u t

lemma stochTrajectory_def {Ω : Type*} (f : E → U → ℕ → E) (w : ℕ → Ω → E)
    (x₀ : E) (u : ℕ → U) (t : ℕ) :
    stochTrajectory f w x₀ u t =
      fun ω ↦ Dynamics.stateRollout (stochStep f fun k ↦ w k ω) x₀ u t := rfl

@[simp, grind =]
lemma stochTrajectory_zero {Ω : Type*} (f : E → U → ℕ → E) (w : ℕ → Ω → E)
    (x₀ : E) (u : ℕ → U) (ω : Ω) :
    stochTrajectory f w x₀ u 0 ω = x₀ := rfl

@[simp, grind =]
lemma stochTrajectory_succ {Ω : Type*} (f : E → U → ℕ → E) (w : ℕ → Ω → E)
    (x₀ : E) (u : ℕ → U) (t : ℕ) (ω : Ω) :
    stochTrajectory f w x₀ u (t + 1) ω = f (stochTrajectory f w x₀ u t ω) (u t) t + w t ω := rfl

end StochRollout

/-! ### 2. Lipschitz Drift Assumption (`ass: Lipschitz f`) -/

section LipschitzDrift

variable {E U : Type*} [PseudoMetricSpace E]

/-- Step-wise state Lipschitz condition on the vector field `f` with constants `L : ℕ → ℝ`:
for every $t \in \mathbb{Z}_{\ge 0}$, $L_t \ge 0$ and
$\|f(x, u, t) - f(y, u, t)\| \le L_t \|x - y\|$ for all $x, y$ and all $u$. -/
def IsDriftLipschitz (f : E → U → ℕ → E) (L : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 ≤ L t ∧ ∀ x y : E, ∀ u : U, dist (f x u t) (f y u t) ≤ L t * dist x y

lemma isDriftLipschitz_def (f : E → U → ℕ → E) (L : ℕ → ℝ) :
    IsDriftLipschitz f L =
      ∀ t : ℕ, 0 ≤ L t ∧ ∀ x y : E, ∀ u : U, dist (f x u t) (f y u t) ≤ L t * dist x y :=
  rfl

@[simp, grind =]
lemma isDriftLipschitz_iff {f : E → U → ℕ → E} {L : ℕ → ℝ} :
    IsDriftLipschitz f L ↔
      ∀ t : ℕ, 0 ≤ L t ∧ ∀ x y : E, ∀ u : U, dist (f x u t) (f y u t) ≤ L t * dist x y :=
  Iff.rfl

lemma IsDriftLipschitz.nonneg {f : E → U → ℕ → E} {L : ℕ → ℝ}
    (hL : IsDriftLipschitz f L) (t : ℕ) : 0 ≤ L t := (hL t).1

lemma IsDriftLipschitz.dist_le {f : E → U → ℕ → E} {L : ℕ → ℝ}
    (hL : IsDriftLipschitz f L) (t : ℕ) (x y : E) (u : U) :
    dist (f x u t) (f y u t) ≤ L t * dist x y := (hL t).2 x y u

lemma IsDriftLipschitz.norm_sub_le {V : Type*} [NormedAddCommGroup V]
    {f : V → U → ℕ → V} {L : ℕ → ℝ} (hL : IsDriftLipschitz f L) (t : ℕ)
    (x y : V) (u : U) : ‖f x u t - f y u t‖ ≤ L t * ‖x - y‖ := by
  simpa only [dist_eq_norm] using hL.dist_le t x y u

end LipschitzDrift

/-! ### 3. Sub-Gaussian Random Vectors (`def: subG`) & `IsSubgaussianVec` Bridge -/

section SubGaussian

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zero-mean directional sub-Gaussian random vector: $X$ has mean $0$ (in the weak/Bochner sense)
and for every $\lambda \in \mathbb{R}$ and unit vector $\ell \in S(0, 1)$,
$\exp(\lambda \langle \ell, X \rangle)$ is $P$-integrable with expectation at most
$\exp(\lambda^2 \sigma^2 / 2)$. -/
def IsSubGaussianVec (X : Ω → E) (σ : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  0 ≤ σ ∧ (∫ ω, X ω ∂P = 0) ∧
    ∀ (lam : ℝ) (l : E), l ∈ Metric.sphere (0 : E) 1 →
      Integrable (fun ω ↦ Real.exp (lam * inner ℝ l (X ω))) P ∧
      ∫ ω, Real.exp (lam * inner ℝ l (X ω)) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)

lemma isSubGaussianVec_def (X : Ω → E) (σ : ℝ) (P : Measure Ω) :
    IsSubGaussianVec X σ P =
      (0 ≤ σ ∧ (∫ ω, X ω ∂P = 0) ∧
        ∀ (lam : ℝ) (l : E), l ∈ Metric.sphere (0 : E) 1 →
          Integrable (fun ω ↦ Real.exp (lam * inner ℝ l (X ω))) P ∧
          ∫ ω, Real.exp (lam * inner ℝ l (X ω)) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) := rfl

@[simp, grind =]
lemma isSubGaussianVec_iff {X : Ω → E} {σ : ℝ} {P : Measure Ω} :
    IsSubGaussianVec X σ P ↔
      0 ≤ σ ∧ (∫ ω, X ω ∂P = 0) ∧
        ∀ (lam : ℝ) (l : E), l ∈ Metric.sphere (0 : E) 1 →
          Integrable (fun ω ↦ Real.exp (lam * inner ℝ l (X ω))) P ∧
          ∫ ω, Real.exp (lam * inner ℝ l (X ω)) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2) :=
  Iff.rfl

/-- Converting a nonnegative `σ : ℝ` into its squared `ℝ≥0` proxy `⟨σ ^ 2, sq_nonneg σ⟩`. -/
def varProxy (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

@[simp, grind =]
lemma coe_varProxy (σ : ℝ) : (varProxy σ : ℝ) = σ ^ 2 := rfl

/-- Any `IsSubGaussianVec X σ P` gives directional `ProbabilityTheory.HasSubgaussianMGF` along
every unit vector `l ∈ sphere 0 1`. -/
lemma IsSubGaussianVec.hasSubgaussianMGF_of_mem_sphere {X : Ω → E} {σ : ℝ} {P : Measure Ω}
    (hX : IsSubGaussianVec X σ P) {l : E} (hl : l ∈ Metric.sphere (0 : E) 1) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ inner ℝ l (X ω)) (varProxy σ) P where
  integrable_exp_mul t := (hX.2.2 t l hl).1
  mgf_le t := by
    change ∫ ω, Real.exp (t * inner ℝ l (X ω)) ∂P ≤ Real.exp (σ ^ 2 * t ^ 2 / 2)
    simpa only [mul_comm (σ ^ 2) (t ^ 2)] using (hX.2.2 t l hl).2

/-- Any `IsSubGaussianVec X σ P` over a zero or probability measure satisfies the canonical
`ProbabilityTheory.IsSubgaussianVec` with variance proxy `varProxy σ`. -/
theorem IsSubGaussianVec.to_isSubgaussianVec {X : Ω → E} {σ : ℝ} {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] (hX : IsSubGaussianVec X σ P) :
    ProbabilityTheory.IsSubgaussianVec X (varProxy σ) P := by
  rw [ProbabilityTheory.isSubgaussianVec_iff_forall_norm_le_one]
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    simpa only [inner_zero_left] using
      (ProbabilityTheory.HasSubgaussianMGF.fun_zero.mono (bot_le : 0 ≤ varProxy σ))
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let l : E := ‖u‖⁻¹ • u
    have hl : l ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    have hMGF := (hX.hasSubgaussianMGF_of_mem_sphere hl).const_mul ‖u‖
    have hproxy : NNReal.mk (‖u‖ ^ 2) (sq_nonneg ‖u‖) * varProxy σ ≤ varProxy σ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul]
      dsimp only [coe_varProxy]
      have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u, hu]
      exact mul_le_of_le_one_left (sq_nonneg σ) hsq
    refine (hMGF.mono hproxy).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [l]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Conversely, any canonical `ProbabilityTheory.IsSubgaussianVec X (varProxy σ) P` where `X`
has zero Bochner mean satisfies `IsSubGaussianVec X σ P`. -/
theorem isSubGaussianVec_of_isSubgaussianVec {P : Measure Ω}
    {X : Ω → E} {σ : ℝ} (hσ : 0 ≤ σ) (hmean : ∫ ω, X ω ∂P = 0)
    (hX : ProbabilityTheory.IsSubgaussianVec X (varProxy σ) P) :
    IsSubGaussianVec X σ P := by
  refine ⟨hσ, hmean, fun lam l hl ↦ ?_⟩
  have hl1 : ‖l‖ ≤ 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hl
    exact hl.le
  have hMGF := hX.hasSubgaussianMGF_inner_of_norm_le_one hl1
  refine ⟨hMGF.integrable_exp_mul lam, ?_⟩
  simpa only [ProbabilityTheory.mgf, coe_varProxy, mul_comm (σ ^ 2) (lam ^ 2)] using
    hMGF.mgf_le lam

end SubGaussian

section SubGaussianEuclidean

/-- On `EuclideanSpace ℝ (Fin n)`, canonical `ProbabilityTheory.IsSubgaussianVec` automatically
implies zero Bochner mean, hence `IsSubGaussianVec`. -/
theorem isSubGaussianVec_of_isSubgaussianVec_euclidean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : ProbabilityTheory.IsSubgaussianVec X (varProxy σ) P) :
    IsSubGaussianVec X σ P := by
  refine isSubGaussianVec_of_isSubgaussianVec hσ ?_ hX
  have hcoord := hX.hasSubgaussianMGF_coord_euclideanSpace
  have hInt : Integrable X P := by
    have hmeas : AEStronglyMeasurable X P := by
      have hpi : AEMeasurable (fun ω ↦ (X ω).ofLp) P :=
        aemeasurable_pi_iff.mpr fun j ↦ (hcoord j).aemeasurable
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable hpi).congr
        (.of_forall fun ω ↦ by simp) |>.aestronglyMeasurable
    refine Integrable.mono'
      (integrable_finsetSum Finset.univ fun j _ ↦ (hcoord j).integrable.abs)
      hmeas (ae_of_all P fun ω ↦ ?_)
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg (X ω j)), EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt <| calc
      (∑ j : Fin n, ‖X ω j‖ ^ 2) = ∑ j : Fin n, |X ω j| * |X ω j| := by
        simp [Real.norm_eq_abs, sq]
      _ ≤ ∑ j : Fin n, |X ω j| * (∑ k : Fin n, |X ω k|) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (X ω k)) (Finset.mem_univ j))
          (abs_nonneg _)
      _ = (∑ j : Fin n, |X ω j|) ^ 2 := by rw [← Finset.sum_mul, sq]
  ext j
  have hzero : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (∫ ω, X ω ∂P) = 0 := by
    rw [← integral_inner hInt (EuclideanSpace.single j (1 : ℝ))]
    have hproj := (hcoord j).integral_eq_zero
    simpa [EuclideanSpace.inner_single_left] using hproj
  simpa [EuclideanSpace.inner_single_left] using hzero

/-- On `EuclideanSpace ℝ (Fin n)` over a probability space, zero-mean directional
sub-Gaussianity `IsSubGaussianVec X σ P` with nonnegative `σ` is equivalent to
`ProbabilityTheory.IsSubgaussianVec X (varProxy σ) P`. -/
theorem isSubGaussianVec_iff_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ) :
    IsSubGaussianVec X σ P ↔ ProbabilityTheory.IsSubgaussianVec X (varProxy σ) P :=
  ⟨fun h ↦ h.to_isSubgaussianVec, fun h ↦ isSubGaussianVec_of_isSubgaussianVec_euclidean hσ h⟩

end SubGaussianEuclidean

/-! ### 4. Deterministic and Probabilistic Reachable Sets (`def: DRS`, `def: PRS`) -/

section DetReachableSets

variable {E U : Type*}

/-- Deterministic reachable set $\mathcal{R}_t$ of `x_{t+1} = f(x_t, u_t, t)` at time `t`
starting from initial set `X₀` under input sequences `u : ℕ → U` valued in `Uset`. -/
def detReachableSet (f : E → U → ℕ → E) (X₀ : Set E) (Uset : Set U) (t : ℕ) : Set E :=
  {x | ∃ x₀ ∈ X₀, ∃ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) ∧ detTrajectory f x₀ u t = x}

lemma detReachableSet_def (f : E → U → ℕ → E) (X₀ : Set E) (Uset : Set U) (t : ℕ) :
    detReachableSet f X₀ Uset t =
      {x | ∃ x₀ ∈ X₀, ∃ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) ∧ detTrajectory f x₀ u t = x} :=
  rfl

@[simp, grind =]
lemma mem_detReachableSet_iff {f : E → U → ℕ → E} {X₀ : Set E} {Uset : Set U} {t : ℕ} {x : E} :
    x ∈ detReachableSet f X₀ Uset t ↔
      ∃ x₀ ∈ X₀, ∃ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) ∧ detTrajectory f x₀ u t = x :=
  Iff.rfl

lemma detTrajectory_mem_detReachableSet {f : E → U → ℕ → E} {X₀ : Set E} {Uset : Set U}
    {x₀ : E} (hx₀ : x₀ ∈ X₀) {u : ℕ → U} (hu : ∀ τ : ℕ, u τ ∈ Uset) (t : ℕ) :
    detTrajectory f x₀ u t ∈ detReachableSet f X₀ Uset t :=
  ⟨x₀, hx₀, u, hu, rfl⟩

/-- An over-approximation $\overline{\mathcal{R}}_t$ of the deterministic reachable set
$\mathcal{R}_t$. -/
def IsOverApproxDRS (f : E → U → ℕ → E) (X₀ : Set E) (Uset : Set U)
    (t : ℕ) (Rbar : Set E) : Prop :=
  detReachableSet f X₀ Uset t ⊆ Rbar

lemma isOverApproxDRS_def (f : E → U → ℕ → E) (X₀ : Set E) (Uset : Set U)
    (t : ℕ) (Rbar : Set E) :
    IsOverApproxDRS f X₀ Uset t Rbar = (detReachableSet f X₀ Uset t ⊆ Rbar) := rfl

@[simp, grind =]
lemma isOverApproxDRS_iff {f : E → U → ℕ → E} {X₀ : Set E} {Uset : Set U}
    {t : ℕ} {Rbar : Set E} :
    IsOverApproxDRS f X₀ Uset t Rbar ↔ detReachableSet f X₀ Uset t ⊆ Rbar := Iff.rfl

end DetReachableSets

section ProbReachableSets

variable {E U : Type*} [Add E]

/-- $\delta$-probabilistic reachable set ($\delta$-PRS): for $\delta \in (0, 1]$ and
$t \in \mathbb{Z}_{\ge 0}$, $\mathcal{R}_{\delta,t}$ is a $\delta$-PRS of the stochastic system
if for every $x_0 \in \mathcal{X}_0$ and every input sequence $u_\tau \in \mathcal{U}$,
$\mathbb{P}(X_t \in \mathcal{R}_{\delta,t}) \ge 1 - \delta$. -/
def IsDeltaPRS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : E → U → ℕ → E) (w : ℕ → Ω → E) (X₀ : Set E) (Uset : Set U)
    (δ : ℝ) (t : ℕ) (Rδ : Set E) : Prop :=
  δ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ x₀ ∈ X₀, ∀ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) →
      1 - δ ≤ P.real {ω | stochTrajectory f w x₀ u t ω ∈ Rδ}

lemma isDeltaPRS_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : E → U → ℕ → E) (w : ℕ → Ω → E) (X₀ : Set E) (Uset : Set U)
    (δ : ℝ) (t : ℕ) (Rδ : Set E) :
    IsDeltaPRS P f w X₀ Uset δ t Rδ =
      (δ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∀ x₀ ∈ X₀, ∀ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) →
          1 - δ ≤ P.real {ω | stochTrajectory f w x₀ u t ω ∈ Rδ}) := rfl

@[simp, grind =]
lemma isDeltaPRS_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : E → U → ℕ → E} {w : ℕ → Ω → E} {X₀ : Set E} {Uset : Set U}
    {δ : ℝ} {t : ℕ} {Rδ : Set E} :
    IsDeltaPRS P f w X₀ Uset δ t Rδ ↔
      δ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∀ x₀ ∈ X₀, ∀ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) →
          1 - δ ≤ P.real {ω | stochTrajectory f w x₀ u t ω ∈ Rδ} := Iff.rfl

/-- Monotonicity of $\delta$-PRS under set enlargement. -/
lemma IsDeltaPRS.mono_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : E → U → ℕ → E} {w : ℕ → Ω → E} {X₀ : Set E} {Uset : Set U}
    {δ : ℝ} {t : ℕ} {Rδ Rδ' : Set E} (h : IsDeltaPRS P f w X₀ Uset δ t Rδ) (hsub : Rδ ⊆ Rδ') :
    IsDeltaPRS P f w X₀ Uset δ t Rδ' :=
  ⟨h.1, fun x₀ hx₀ u hu ↦ (h.2 x₀ hx₀ u hu).trans
    (measureReal_mono (fun _ hω ↦ hsub hω) (measure_ne_top P _))⟩

end ProbReachableSets

/-! ### 5. Lipschitz Products, Variance Accumulation (`eq: Psi val`), and Concentration Constants -/

section Constants

/-- Cumulative squared Lipschitz product $\psi_t := \prod_{k=0}^t L_k^2$. -/
def psi (L : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (t + 1), (L k) ^ 2

lemma psi_def (L : ℕ → ℝ) (t : ℕ) :
    psi L t = ∏ k ∈ Finset.range (t + 1), (L k) ^ 2 := rfl

@[simp, grind =]
lemma psi_zero (L : ℕ → ℝ) : psi L 0 = (L 0) ^ 2 := by
  simp [psi]

@[simp, grind =]
lemma psi_succ (L : ℕ → ℝ) (t : ℕ) :
    psi L (t + 1) = psi L t * (L (t + 1)) ^ 2 := by
  simp [psi, Finset.prod_range_succ]

lemma psi_nonneg (L : ℕ → ℝ) (t : ℕ) : 0 ≤ psi L t :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

lemma psi_pos_of_ne_zero {L : ℕ → ℝ} {t : ℕ} (hL : ∀ k ≤ t, L k ≠ 0) : 0 < psi L t := by
  refine Finset.prod_pos fun k hk ↦ sq_pos_of_ne_zero ?_
  exact hL k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Propagation factor $\prod_{j=k+1}^{t-1} L_j^2$ from step $k$ to step $t$, equal to
$\psi_{t-1} / \psi_k$ whenever $L_0, \dots, L_{t-1}$ are nonzero and remaining well-defined even
when some $L_j = 0$. -/
def psiFactor (L : ℕ → ℝ) (k t : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico (k + 1) t, (L j) ^ 2

lemma psiFactor_def (L : ℕ → ℝ) (k t : ℕ) :
    psiFactor L k t = ∏ j ∈ Finset.Ico (k + 1) t, (L j) ^ 2 := rfl

lemma psiFactor_nonneg (L : ℕ → ℝ) (k t : ℕ) : 0 ≤ psiFactor L k t :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
lemma psiFactor_self_succ (L : ℕ → ℝ) (k : ℕ) : psiFactor L k (k + 1) = 1 := by
  simp [psiFactor]

lemma psiFactor_succ {L : ℕ → ℝ} {k t : ℕ} (hkt : k < t) :
    psiFactor L k (t + 1) = psiFactor L k t * (L t) ^ 2 := by
  rw [psiFactor_def, psiFactor_def, Finset.prod_Ico_succ_top (by omega)]

lemma psiFactor_mul_psi_eq {L : ℕ → ℝ} {k t : ℕ} (hkt : k < t) :
    psi L k * psiFactor L k t = psi L (t - 1) := by
  rw [psi_def, psiFactor_def, psi_def, show t - 1 + 1 = t by omega,
    ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.prod_Ico_consecutive _ (Nat.zero_le _) hkt]

lemma psiFactor_eq_div {L : ℕ → ℝ} {k t : ℕ} (hkt : k < t) (hLk : ∀ j ≤ k, L j ≠ 0) :
    psiFactor L k t = psi L (t - 1) / psi L k := by
  have hpos : 0 < psi L k := psi_pos_of_ne_zero hLk
  rw [eq_div_iff hpos.ne', mul_comm, psiFactor_mul_psi_eq hkt]

/-- Safe disturbance variance accumulation factor $\Psi_t = \sum_{k=0}^{t-1} \sigma_k^2
\prod_{j=k+1}^{t-1} L_j^2$, satisfying $\Psi_0 = 0$ and $\Psi_{t+1} = L_t^2 \Psi_t + \sigma_t^2$
for all $L_t \ge 0$ (even if some $L_k = 0$), and matching `capPsiLiteral` $\psi_{t-1}
\sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$ when $L_k \ne 0$. -/
def capPsi (L σ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, (σ k) ^ 2 * psiFactor L k t

lemma capPsi_def (L σ : ℕ → ℝ) (t : ℕ) :
    capPsi L σ t = ∑ k ∈ Finset.range t, (σ k) ^ 2 * psiFactor L k t := rfl

@[simp, grind =]
lemma capPsi_zero (L σ : ℕ → ℝ) : capPsi L σ 0 = 0 := by
  simp [capPsi]

@[simp, grind =]
lemma capPsi_succ (L σ : ℕ → ℝ) (t : ℕ) :
    capPsi L σ (t + 1) = (L t) ^ 2 * capPsi L σ t + (σ t) ^ 2 := by
  rw [capPsi_def, capPsi_def, Finset.sum_range_succ, psiFactor_self_succ, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  rw [psiFactor_succ hkt]
  ring

lemma capPsi_nonneg (L σ : ℕ → ℝ) (t : ℕ) : 0 ≤ capPsi L σ t :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (psiFactor_nonneg L k t)

/-- Literal formula $\psi_{t-1} \sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$
(valid when $t \ge 1$ and $L_0, \dots, L_{t-1} \ne 0$). -/
noncomputable def capPsiLiteral (L σ : ℕ → ℝ) (t : ℕ) : ℝ :=
  psi L (t - 1) * ∑ k ∈ Finset.range t, (σ k) ^ 2 * (psi L k)⁻¹

lemma capPsiLiteral_def (L σ : ℕ → ℝ) (t : ℕ) :
    capPsiLiteral L σ t = psi L (t - 1) * ∑ k ∈ Finset.range t, (σ k) ^ 2 * (psi L k)⁻¹ :=
  rfl

/-- Exact equivalence between `capPsi` and `capPsiLiteral` whenever `L k ≠ 0` for all `k < t`. -/
theorem capPsi_eq_capPsiLiteral {L σ : ℕ → ℝ} {t : ℕ} (hL : ∀ k < t, L k ≠ 0) :
    capPsi L σ t = capPsiLiteral L σ t := by
  rw [capPsi_def, capPsiLiteral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  rw [psiFactor_eq_div hkt (fun j hj ↦ hL j (lt_of_le_of_lt hj hkt)), div_eq_mul_inv]
  ring

/-- Time-invariant closed form for `capPsi`: for constant `L` and `σ`,
`(L ^ 2 - 1) * capPsi (fun _ ↦ L) (fun _ ↦ σ) t = σ ^ 2 * (L ^ (2 * t) - 1)`. -/
theorem mul_capPsi_const (L σ : ℝ) (t : ℕ) :
    (L ^ 2 - 1) * capPsi (fun _ ↦ L) (fun _ ↦ σ) t = σ ^ 2 * (L ^ (2 * t) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [capPsi_succ]
    calc
      (L ^ 2 - 1) * (L ^ 2 * capPsi (fun _ ↦ L) (fun _ ↦ σ) t + σ ^ 2)
          = L ^ 2 * ((L ^ 2 - 1) * capPsi (fun _ ↦ L) (fun _ ↦ σ) t) + (L ^ 2 - 1) * σ ^ 2 := by
        ring
      _ = L ^ 2 * (σ ^ 2 * (L ^ (2 * t) - 1)) + (L ^ 2 - 1) * σ ^ 2 := by rw [ih]
      _ = σ ^ 2 * (L ^ (2 * (t + 1)) - 1) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        ring

/-- Time-invariant quotient formula when `L ^ 2 ≠ 1`. -/
theorem capPsi_const_of_sq_ne_one {L : ℝ} (hL : L ^ 2 ≠ 1) (σ : ℝ) (t : ℕ) :
    capPsi (fun _ ↦ L) (fun _ ↦ σ) t = σ ^ 2 * (L ^ (2 * t) - 1) / (L ^ 2 - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hL), mul_comm]
  exact mul_capPsi_const L σ t

/-- Time-invariant evaluation when `L = 1` or `L = -1`: `capPsi` equals `t * σ ^ 2`. -/
@[simp]
theorem capPsi_const_of_sq_eq_one {L : ℝ} (hL : L ^ 2 = 1) (σ : ℝ) (t : ℕ) :
    capPsi (fun _ ↦ L) (fun _ ↦ σ) t = (t : ℝ) * σ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [capPsi_succ, hL, ih, one_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- First net-concentration constant $\varepsilon_1 = \frac{2 \log(1 + 2/\varepsilon)}{(1 -
\varepsilon)^2}$. -/
noncomputable def eps1 (ε : ℝ) : ℝ :=
  2 * Real.log (1 + 2 / ε) / (1 - ε) ^ 2

lemma eps1_def (ε : ℝ) : eps1 ε = 2 * Real.log (1 + 2 / ε) / (1 - ε) ^ 2 := rfl

lemma eps1_nonneg {ε : ℝ} (hε0 : 0 < ε) : 0 ≤ eps1 ε := by
  rw [eps1_def]
  have hlog : 0 ≤ Real.log (1 + 2 / ε) := Real.log_nonneg (by linarith [div_pos zero_lt_two hε0])
  exact div_nonneg (mul_nonneg zero_le_two hlog) (sq_nonneg _)

/-- Second net-concentration constant $\varepsilon_2 = \frac{2}{(1 - \varepsilon)^2}$. -/
noncomputable def eps2 (ε : ℝ) : ℝ :=
  2 / (1 - ε) ^ 2

lemma eps2_def (ε : ℝ) : eps2 ε = 2 / (1 - ε) ^ 2 := rfl

lemma eps2_nonneg (ε : ℝ) : 0 ≤ eps2 ε := by
  rw [eps2_def]
  exact div_nonneg zero_le_two (sq_nonneg _)

/-- High-probability stochastic deviation radius
$r_{\delta,t} = \sqrt{\Psi_t(\varepsilon_1 n + \varepsilon_2 \log(1/\delta))}$. -/
noncomputable def stochDevRadius (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) : ℝ :=
  √(capPsi L σ t * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))

lemma stochDevRadius_def (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) :
    stochDevRadius n L σ δ ε t =
      √(capPsi L σ t * (eps1 ε * n + eps2 ε * Real.log (1 / δ))) := rfl

lemma stochDevRadius_nonneg (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) (t : ℕ) :
    0 ≤ stochDevRadius n L σ δ ε t := Real.sqrt_nonneg _

@[simp]
lemma stochDevRadius_zero (n : ℕ) (L σ : ℕ → ℝ) (δ ε : ℝ) :
    stochDevRadius n L σ δ ε 0 = 0 := by
  simp [stochDevRadius_def]

end Constants

end Papers.arxiv_2409_09334
