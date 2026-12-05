module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Analytical MicroAdam Trajectory and Stepwise Recurrences

Sample space, infinite-product probability measure, state recurrences, moving-average sequences,
and virtual iterates for Analytical MicroAdam (Algorithm 3 of `arXiv:2405.15593v1`), formalized
under standard Lean axioms.

## Main declarations

- **Sample space & product measure**: `MicroAdamSample`, `microAdamMeasure`,
  `instIsProbabilityMeasureMicroAdam`.
- **Algorithm 3 state & virtual iterates**: `microAdamCore`, `microAdamCorePrefix`,
  `microAdamTheta`, `microAdamError`, `microAdamM`, `microAdamV`, `microAdamVHat`,
  `microAdamGrad`, `microAdamCompGrad`, `microAdamZeta`, `microAdamMPrime`, `microAdamBigE`,
  `microAdamBigZ`, `microAdamDiagDiff`, `microAdamThetaPrime`, `microAdamXVirt`.
- **Monotonicity & nonnegativity**: `microAdamV_and_vHat_nonneg`, `microAdamVHat_nonneg`,
  `microAdamVHat_mono`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`):
  - `\label{alg:microAdam}` (Algorithm 3, lines 465–479) and Appendix E (lines 843–857,
    1065–1071).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

/-! ### Analytical MicroAdam stochastic execution -/

/-- Sample space $\Omega = \mathbb{N} \to \Xi_g \times \Xi_q$ indexing per-step stochastic
gradient and error-quantizer draws. -/
abbrev MicroAdamSample (Ξ_g Ξ_q : Type*) : Type _ := ℕ → Ξ_g × Ξ_q

/-- Canonical infinite-product measure
$\bigotimes_{n \in \mathbb{N}} (\mu_g \otimes \mu_q)$ driving Analytical MicroAdam. -/
noncomputable def microAdamMeasure {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q) :
    Measure (MicroAdamSample Ξ_g Ξ_q) :=
  Measure.infinitePi fun _ : ℕ ↦ μ_g.prod μ_q

/-- Definitional unfolding of `microAdamMeasure`. -/
theorem microAdamMeasure_def {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q) :
    microAdamMeasure μ_g μ_q = Measure.infinitePi fun _ : ℕ ↦ μ_g.prod μ_q := rfl

/-- `microAdamMeasure` is a probability measure whenever $\mu_g$ and $\mu_q$ are probability
measures. -/
instance instIsProbabilityMeasureMicroAdam {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g]
    [MeasurableSpace Ξ_q] (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q)
    [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q] :
    IsProbabilityMeasure (microAdamMeasure μ_g μ_q) := by
  rw [microAdamMeasure_def]
  infer_instance

section PureTrajectory

variable {d : ℕ} {Ξ_g Ξ_q : Type*}

/-- Recursive state tuple $(\theta_{n+1}, e_{n+1}, m_n, v_n, \hat{v}_n)$ of Analytical MicroAdam
after $n$ completed steps. -/
noncomputable def microAdamCore
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    ℕ → MicroAdamSample Ξ_g Ξ_q →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (θ₁, 0, 0, 0, 0)
  | n + 1, ω =>
    let (θ_t, e_t, m_prev, v_prev, vHat_prev) :=
      microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω
    let g_t := gradOracle (n + 1) (ω n).1 θ_t
    let gTilde_t := C (g_t + e_t)
    let e_next := Q (ω n).2 (e_t + g_t - gTilde_t)
    let m_t := β₁ • m_prev + (1 - β₁) • gTilde_t
    let v_t := β₂ • v_prev + (1 - β₂) • vecSq gTilde_t
    let vHat_t := vecMaxEntry v_t vHat_prev
    let θ_next := θ_t - η • adamPrecond m_t vHat_t ε
    (θ_next, e_next, m_t, v_t, vHat_t)

/-- Prefix-factored version of `microAdamCore` depending only on the first $n$ noise draws
`Finset.range n → Ξ_g × Ξ_q`. -/
noncomputable def microAdamCorePrefix
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    ∀ n : ℕ, (Finset.range n → Ξ_g × Ξ_q) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (θ₁, 0, 0, 0, 0)
  | n + 1, h =>
    let hPrev : Finset.range n → Ξ_g × Ξ_q := fun i ↦
      h ⟨i.1, Finset.mem_range.mpr ((Finset.mem_range.mp i.2).trans (Nat.lt_succ_self n))⟩
    let (θ_t, e_t, m_prev, v_prev, vHat_prev) :=
      microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n hPrev
    let stepNoise := h ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    let g_t := gradOracle (n + 1) stepNoise.1 θ_t
    let gTilde_t := C (g_t + e_t)
    let e_next := Q stepNoise.2 (e_t + g_t - gTilde_t)
    let m_t := β₁ • m_prev + (1 - β₁) • gTilde_t
    let v_t := β₂ • v_prev + (1 - β₂) • vecSq gTilde_t
    let vHat_t := vecMaxEntry v_t vHat_prev
    let θ_next := θ_t - η • adamPrecond m_t vHat_t ε
    (θ_next, e_next, m_t, v_t, vHat_t)

/-- Parameter iterate $\theta_t$ ($t \ge 1$, with $\theta_0 = \theta_1 = \theta_{\mathrm{init}}$)
of Analytical MicroAdam. -/
noncomputable def microAdamTheta
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω).1

/-- Error feedback iterate $e_t$ ($t \ge 1$, initialized at $e_1 = 0$) of Analytical MicroAdam. -/
noncomputable def microAdamError
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω).2.1

/-- First-order moment $m_t$ ($m_0 = 0$) of Analytical MicroAdam. -/
noncomputable def microAdamM
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ t ω).2.2.1

/-- Second-order moment $v_t$ ($v_0 = 0$) of Analytical MicroAdam. -/
noncomputable def microAdamV
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ t ω).2.2.2.1

/-- AMSGrad normalized second moment $\hat{v}_t = \max(v_t, \hat{v}_{t-1})$ ($\hat{v}_0 = 0$). -/
noncomputable def microAdamVHat
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ t ω).2.2.2.2

/-- Uncompressed stochastic gradient $g_t = \widetilde{\nabla}_\theta f(\theta_t)$ ($t \ge 1$;
$0$ at $t = 0$) in Analytical MicroAdam. -/
noncomputable def microAdamGrad
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else
    gradOracle t (ω (t - 1)).1 (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)

/-- Compressed error-corrected gradient $\tilde{g}_t = \mathcal{C}(g_t + e_t)$ ($t \ge 1$;
$0$ at $t = 0$) in Analytical MicroAdam. -/
noncomputable def microAdamCompGrad
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else
    C (microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω +
        microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω)

/-- Error quantization noise $\zeta_t = e_{t+1} - (e_t + g_t - \tilde{g}_t)$ ($t \ge 1$;
$0$ at $t = 0$) in Analytical MicroAdam. -/
noncomputable def microAdamZeta
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else
    microAdamError C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω -
      (microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω +
        microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
        microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω)

/-- Uncompressed gradient moving average
$m'_t = (1 - \beta_1) \sum_{\tau=1}^t \beta_1^{t-\tau} g_\tau$. -/
noncomputable def microAdamMPrime
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t,
    (β₁ ^ (t - τ)) • microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ τ ω

/-- Moving-average error sequence
$\mathcal{E}_t = (1 - \beta_1) \sum_{\tau=1}^t \beta_1^{t-\tau} e_\tau$. -/
noncomputable def microAdamBigE
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t,
    (β₁ ^ (t - τ)) • microAdamError C Q gradOracle β₁ β₂ ε η θ₁ τ ω

/-- Moving-average quantization-noise sequence
$\mathcal{Z}_t = (1 - \beta_1) \sum_{\tau=1}^t \beta_1^{t-\tau} \zeta_\tau$. -/
noncomputable def microAdamBigZ
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t,
    (β₁ ^ (t - τ)) • microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ τ ω

/-- Preconditioner increment
$D_t = \frac{1}{\sqrt{\hat{v}_{t-1} + \epsilon}} - \frac{1}{\sqrt{\hat{v}_t + \epsilon}}$
($t \ge 1$; $0$ at $t = 0$). -/
noncomputable def microAdamDiagDiff
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else
    WithLp.toLp 2 fun i ↦
      1 / Real.sqrt (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω i + ε) -
        1 / Real.sqrt (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω i + ε)

/-- First virtual iterate
$\theta'_t = \theta_t - \eta \frac{\mathcal{E}_t}{\sqrt{\hat{v}_{t-1} + \epsilon}}$
($\theta'_1 = \theta_1$). -/
noncomputable def microAdamThetaPrime
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω -
    η • adamPrecond (microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁ t ω)
      (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω) ε

/-- Second virtual iterate
$x_t = \theta'_t - \eta \frac{\beta_1}{1 - \beta_1}
\frac{m'_{t-1} + \mathcal{Z}_{t-1}}{\sqrt{\hat{v}_{t-1} + \epsilon}}$ ($x_1 = \theta_1$). -/
noncomputable def microAdamXVirt
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  microAdamThetaPrime C Q gradOracle β₁ β₂ ε η θ₁ t ω -
    (η * β₁ / (1 - β₁)) •
      adamPrecond (microAdamMPrime C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω +
          microAdamBigZ C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω)
        (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω) ε

/-! ### Step-by-step unfolding identities for Algorithm 3 -/

variable {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}

/-- Prefix factorization of `microAdamCore`: step $n$ depends only on `Finset.range n`. -/
theorem microAdamCore_eq_prefix (n : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω =
      microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n ((Finset.range n).restrict ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [microAdamCore, microAdamCorePrefix, ih]
    rfl

theorem microAdamTheta_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω).1 := rfl

theorem microAdamError_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω).2.1 := rfl

theorem microAdamM_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamM C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ t ω).2.2.1 := rfl

theorem microAdamV_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ t ω).2.2.2.1 := rfl

theorem microAdamVHat_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ t ω).2.2.2.2 := rfl

theorem microAdamMPrime_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamMPrime C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t,
        (β₁ ^ (t - τ)) • microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ τ ω := rfl

theorem microAdamBigE_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t,
        (β₁ ^ (t - τ)) • microAdamError C Q gradOracle β₁ β₂ ε η θ₁ τ ω := rfl

theorem microAdamBigZ_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamBigZ C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t,
        (β₁ ^ (t - τ)) • microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ τ ω := rfl

theorem microAdamThetaPrime_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamThetaPrime C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω -
        η • adamPrecond (microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁ t ω)
          (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω) ε := rfl

theorem microAdamXVirt_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamXVirt C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      microAdamThetaPrime C Q gradOracle β₁ β₂ ε η θ₁ t ω -
        (η * β₁ / (1 - β₁)) •
          adamPrecond (microAdamMPrime C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω +
              microAdamBigZ C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω)
            (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω) ε := rfl

@[simp]
theorem microAdamTheta_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = θ₁ := rfl

@[simp]
theorem microAdamTheta_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ 1 ω = θ₁ := rfl

@[simp]
theorem microAdamError_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamError C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := rfl

@[simp]
theorem microAdamError_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamError C Q gradOracle β₁ β₂ ε η θ₁ 1 ω = 0 := rfl

@[simp]
theorem microAdamM_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamM C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := rfl

@[simp]
theorem microAdamV_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamV C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := rfl

@[simp]
theorem microAdamVHat_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := rfl

@[simp]
theorem microAdamGrad_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by simp [microAdamGrad]

@[simp]
theorem microAdamCompGrad_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by simp [microAdamCompGrad]

@[simp]
theorem microAdamZeta_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by simp [microAdamZeta]

@[simp]
theorem microAdamDiagDiff_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by simp [microAdamDiagDiff]

/-- Unfolding of $g_t$ for $t \ge 1$. -/
theorem microAdamGrad_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      gradOracle t (ω (t - 1)).1 (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
  rw [microAdamGrad, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Unfolding of $\tilde{g}_t = \mathcal{C}(g_t + e_t)$ for $t \ge 1$. -/
theorem microAdamCompGrad_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      C (microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω +
          microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
  rw [microAdamCompGrad, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Error update $e_{t+1} = \mathcal{Q}(e_t + g_t - \tilde{g}_t)$ for $t \ge 1$. -/
theorem microAdamError_succ {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamError C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω =
      Q (ω (t - 1)).2
        (microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω +
          microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
          microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamError, microAdamCore, microAdamCompGrad, microAdamGrad, microAdamTheta]

/-- First-moment update $m_t = \beta_1 m_{t-1} + (1 - \beta_1) \tilde{g}_t$ for $t \ge 1$. -/
theorem microAdamM_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamM C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      β₁ • microAdamM C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω +
        (1 - β₁) • microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamM, microAdamCore, microAdamCompGrad, microAdamGrad, microAdamTheta, microAdamError]

/-- Second-moment update $v_t = \beta_2 v_{t-1} + (1 - \beta_2) \tilde{g}_t^2$ for $t \ge 1$. -/
theorem microAdamV_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      β₂ • microAdamV C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω +
        (1 - β₂) • vecSq (microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamV, microAdamCore, microAdamCompGrad, microAdamGrad, microAdamTheta, microAdamError]

/-- AMSGrad second-moment normalization $\hat{v}_t = \max(v_t, \hat{v}_{t-1})$ for $t \ge 1$. -/
theorem microAdamVHat_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      vecMaxEntry (microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t ω)
        (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamVHat, microAdamV, microAdamCore]

/-- Parameter update $\theta_{t+1} = \theta_t - \eta \frac{m_t}{\sqrt{\hat{v}_t + \epsilon}}$
for $t \ge 1$. -/
theorem microAdamTheta_succ {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω =
      microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω -
        η • adamPrecond (microAdamM C Q gradOracle β₁ β₂ ε η θ₁ t ω)
          (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω) ε := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamTheta, microAdamM, microAdamVHat, microAdamCore]

/-- Unfolding of quantization noise $\zeta_t$ for $t \ge 1$. -/
theorem microAdamZeta_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      microAdamError C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω -
        (microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω +
          microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
          microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
  rw [microAdamZeta, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Unfolding of preconditioner difference $D_t$ for $t \ge 1$. -/
theorem microAdamDiagDiff_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁ t ω =
      WithLp.toLp 2 fun i ↦
        1 / Real.sqrt (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω i + ε) -
          1 / Real.sqrt (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω i + ε) := by
  rw [microAdamDiagDiff, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

@[simp]
theorem microAdamBigE_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by
  simp [microAdamBigE]

@[simp]
theorem microAdamBigE_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁ 1 ω = 0 := by
  simp [microAdamBigE]

@[simp]
theorem microAdamMPrime_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamMPrime C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by
  simp [microAdamMPrime]

@[simp]
theorem microAdamBigZ_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamBigZ C Q gradOracle β₁ β₂ ε η θ₁ 0 ω = 0 := by
  simp [microAdamBigZ]

@[simp]
theorem microAdamThetaPrime_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamThetaPrime C Q gradOracle β₁ β₂ ε η θ₁ 1 ω = θ₁ := by
  simp [microAdamThetaPrime]

@[simp]
theorem microAdamXVirt_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamXVirt C Q gradOracle β₁ β₂ ε η θ₁ 1 ω = θ₁ := by
  simp [microAdamXVirt]

/-- Nonnegativity of $v_t$ and $\hat{v}_t$ for $\beta_2 \in [0, 1]$. -/
theorem microAdamV_and_vHat_nonneg (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) :
    ∀ t (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d),
      0 ≤ microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t ω i ∧
        0 ≤ microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω i
  | 0, ω, i => by simp
  | t + 1, ω, i => by
    obtain ⟨hv_prev, hvHat_prev⟩ := microAdamV_and_vHat_nonneg hβ₂0 hβ₂1 t ω i
    have hv : 0 ≤ microAdamV C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω i := by
      rw [microAdamV_of_pos (by omega : 1 ≤ t + 1)]
      simp only [Nat.add_sub_cancel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply]
      have h1β : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1
      have hsq : 0 ≤ (microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω i) ^ 2 :=
        sq_nonneg _
      nlinarith
    refine ⟨hv, ?_⟩
    rw [microAdamVHat_of_pos (by omega : 1 ≤ t + 1), vecMaxEntry_apply]
    simpa only [Nat.add_sub_cancel] using le_max_of_le_right hvHat_prev

/-- Coordinatewise nonnegativity of $\hat{v}_t$ for $\beta_2 \in [0, 1]$. -/
theorem microAdamVHat_nonneg (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ)
    (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d) :
    0 ≤ microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω i :=
  (microAdamV_and_vHat_nonneg hβ₂0 hβ₂1 t ω i).2

/-- Monotonicity $\hat{v}_{t, i} \le \hat{v}_{t+1, i}$ across iterations. -/
theorem microAdamVHat_mono (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d) :
    microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω i ≤
      microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω i := by
  rw [microAdamVHat_of_pos (Nat.succ_pos t), vecMaxEntry_apply]
  exact le_max_right _ _

end PureTrajectory

end Papers.arxiv_2405_15593
