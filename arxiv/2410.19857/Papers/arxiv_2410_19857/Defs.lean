module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Guillermo Venegas-Pineda, Hildeberto
   Jardón-Kojakhmetov, Ming Cao, "Co-evolutionary control of a class of coupled mixed-feedback
   systems", arXiv:2410.19857 (v2), https://arxiv.org/abs/2410.19857v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Rhythmic Neuromorphic Networks and Mixed-Feedback Dynamics (`arXiv:2410.19857v2`, §2)

This module formalizes the mathematical definitions, dynamical equations, spectral-bifurcation
characterizations, and constructive adjacency-matrix synthesis of Section 2 (`\label{sec:setup}`,
`main.tex`, lines 91–141) and the underlying rhythmic network framework of
*Co-evolutionary control of a class of coupled mixed-feedback systems* (`arXiv:2410.19857v2`) by
Luis Guillermo Venegas-Pineda, Hildeberto Jardón-Kojakhmetov, and Ming Cao:

1. **Static mixed-feedback neuromorphic network (Equation `(1)`)**:
   - The $2N$-dimensional fast-slow ODE system
     $$
     \dot{x}_i = -x_i - y_i + S\left(\alpha x_i + \beta \sum_{j=1}^N A_{ij} x_j\right), \qquad
     \dot{y}_i = \varepsilon (x_i - y_i),
     $$
     where $0 < \varepsilon \ll 1$ is the timescale separation parameter, $S : \mathbb{R} \to
     \mathbb{R}$ is a locally odd sigmoid activation function (`IsLocallyOddSigmoid`, instantiated
     by `Real.tanh`), $A \in \mathbb{R}^{N \times N}$ is the network adjacency matrix, $\alpha > 0$
     is the global self-positive feedback parameter, and $\beta > 0$ is the global coupling
     strength.
   - Equilibrium at the origin $(x, y) = (0, 0)$ whenever $S(0) = 0$ (and in particular for any odd
     or locally odd sigmoid $S$), monotonicity and global $S'(0)$-Lipschitz bound of any locally odd
     sigmoid, and verification that `Real.tanh` satisfies all locally odd sigmoid axioms.

2. **Isolated mixed-feedback node (`\eqref{eq:mixed}`) and Hopf threshold
   (`Remark \ref{rem:hopf}`)**:
   - Exact linearization of the isolated node $\dot{x} = -x - y + S(\alpha x)$,
     $\dot{y} = \varepsilon (x - y)$ at the origin, yielding the Jacobian
     $\begin{pmatrix} -1 + \alpha S'(0) & -1 \\ \varepsilon & -\varepsilon \end{pmatrix}$.
   - Proof that the true Hopf threshold for $0 < \varepsilon < 1$ occurs at
     $\alpha = (1 + \varepsilon) / S'(0)$ (zero trace, positive determinant
     $\varepsilon(1 - \varepsilon)$), whereas at the value $\alpha^* = 1 / S'(0)$ stated in
     `Remark \ref{rem:hopf}` the trace is $-\varepsilon < 0$ and the origin remains linearly
     asymptotically stable for all $\alpha < (1 + \varepsilon) / S'(0)$, together with a global
     strict Lyapunov function certifying asymptotic stability for $S = \tanh$ at $\alpha = 1$.

3. **Rhythmic networks, rhythmic profiles, and synchronization regimes**:
   - Periodic network oscillations (`IsRhythmicTrajectory`) with common period $T > 0$, relative
     amplitudes $\rho_i = \sigma_i / \sigma_0$, relative phases $\theta_i = \varphi_i - \varphi_0$,
     and complete, proportional (phase), and shifting (amplitude) synchronization regimes.
   - Non-vanishing imaginary part of the rhythmic profile vector under the inverse-design phase
     condition $\theta_k \notin \{0, \pi\} \pmod{2\pi}$.

4. **Fast and full Jacobians at the origin and constructive adjacency synthesis $A = Q D Q^{-1}$**:
   - Fast-subsystem Jacobian $J_0^f = (\alpha - 1) I_N + \beta A$, eigenvalue shifting, modal
     $2 \times 2$ Jacobian blocks, and Hopf critical values $\alpha_{\beta,1}(\varepsilon)$ and
     $\beta_{\alpha,1}(\varepsilon)$.
   - Constructive synthesis $A = Q D Q^{-1}$, eigenvector realization $A u_k = \mu_k u_k$, and
     reality ($\overline{A} = A$) for complex-conjugate leading eigenpairs.

## Main declarations

* `staticFastInput`, `staticFastRHS`, `staticSlowRHS`, `IsStaticNetworkSolution` — static
  mixed-feedback network dynamics `(1)`.
* `tanh_odd`, `deriv_tanh_zero`, `deriv_tanh_bounds`, `abs_tanh_sub_tanh_le`,
  `IsLocallyOddSigmoid`, `isLocallyOddSigmoid_tanh`, `IsLocallyOddSigmoid.strictMono`,
  `IsLocallyOddSigmoid.lipschitz_bound` — locally odd sigmoid axioms (a)–(d) and `Real.tanh`.
* `isolatedNodeRHS`, `isolatedNodeJacobian`, `hasFDerivAt_isolatedNodeRHS_zero`,
  `isolatedNode_hopf_threshold`, `isolatedNode_origin_stable_below_hopf`,
  `isolatedNode_tanh_lyapunov_at_crit_fast` — isolated node `\eqref{eq:mixed}` and Hopf threshold.
* `IsRhythmicTrajectory`, `relAmplitude`, `relPhase`, `IsCompleteSync`, `IsProportionalSync`,
  `IsShiftingSync` — rhythmic profiles and synchronization regimes.
* `fastJacobian`, `modeBlockJacobian`, `synthesizedAdjacency`, `rhythmicProfileVector_im_ne_zero` —
  Jacobians, Hopf critical values, and constructive eigenstructure design $A = Q D Q^{-1}$.
-/

@[expose] public section

namespace Papers.arxiv_2410_19857

open Matrix Filter Topology BigOperators

/-! ## Section 2: Static Mixed-Feedback Neuromorphic Network (`Eq:StaticNetwork`) -/

/-- The affine input $\alpha x_i + \beta \sum_{j=1}^N A_{ij} x_j$ to the sigmoid nonlinearity $S$
at node $i$ in Equation `(1)`. -/
def staticFastInput {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  α * x i + β * ∑ j : Fin N, A i j * x j

theorem staticFastInput_def {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    staticFastInput α β A x i = α * x i + β * ∑ j : Fin N, A i j * x j :=
  rfl

@[simp]
theorem staticFastInput_zero {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    staticFastInput α β A 0 i = 0 := by
  simp [staticFastInput]

/-- Right-hand side $-x_i - y_i + S\left(\alpha x_i + \beta \sum_{j=1}^N A_{ij} x_j\right)$ of the
fast dynamics in Equation `(1)`. -/
def staticFastRHS {N : ℕ} (S : ℝ → ℝ) (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  -x i - y i + S (staticFastInput α β A x i)

theorem staticFastRHS_def {N : ℕ} (S : ℝ → ℝ) (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) (i : Fin N) :
    staticFastRHS S α β A x y i =
      -x i - y i + S (staticFastInput α β A x i) :=
  rfl

/-- Right-hand side $\varepsilon (x_i - y_i)$ of the slow dynamics in Equation `(1)`. -/
def staticSlowRHS {N : ℕ} (ε : ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  ε * (x i - y i)

theorem staticSlowRHS_def {N : ℕ} (ε : ℝ) (x y : Fin N → ℝ) (i : Fin N) :
    staticSlowRHS ε x y i = ε * (x i - y i) :=
  rfl

@[simp]
theorem staticSlowRHS_zero {N : ℕ} (ε : ℝ) (i : Fin N) :
    staticSlowRHS ε (0 : Fin N → ℝ) 0 i = 0 := by
  simp [staticSlowRHS]

/-- A time-indexed pair of trajectories $(x, y) : \mathbb{R} \to (\text{Fin } N \to \mathbb{R})
\times (\text{Fin } N \to \mathbb{R})$ solves the $2N$-dimensional static mixed-feedback
neuromorphic network `(1)` on a time domain $U \subseteq \mathbb{R}$.
-/
def IsStaticNetworkSolution {N : ℕ} (S : ℝ → ℝ) (α β ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, ∀ i : Fin N,
    HasDerivAt (fun s => x s i) (staticFastRHS S α β A (x t) (y t) i) t ∧
    HasDerivAt (fun s => y s i) (staticSlowRHS ε (x t) (y t) i) t

theorem isStaticNetworkSolution_iff {N : ℕ} (S : ℝ → ℝ) (α β ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x y : ℝ → Fin N → ℝ) (U : Set ℝ) :
    IsStaticNetworkSolution S α β ε A x y U ↔
      ∀ t ∈ U, ∀ i : Fin N,
        HasDerivAt (fun s => x s i) (staticFastRHS S α β A (x t) (y t) i) t ∧
        HasDerivAt (fun s => y s i) (staticSlowRHS ε (x t) (y t) i) t :=
  Iff.rfl

/-- Every odd function $S : \mathbb{R} \to \mathbb{R}$ vanishes at the origin: $S(0) = 0$. -/
theorem odd_map_zero {S : ℝ → ℝ} (hS : Function.Odd S) : S 0 = 0 := by
  have h0 := hS 0
  simp only [neg_zero] at h0
  linarith

/-- For any odd activation function $S$, the fast vector field `staticFastRHS` vanishes at the
origin $(x, y) = (0, 0)$. -/
@[simp]
theorem staticFastRHS_zero_of_odd {N : ℕ} {S : ℝ → ℝ} (hS : Function.Odd S)
    (α β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    staticFastRHS S α β A 0 0 i = 0 := by
  simp [staticFastRHS, odd_map_zero hS]

/-- The origin $(x(t), y(t)) \equiv (0, 0)$ is an exact equilibrium trajectory of the static
mixed-feedback neuromorphic network `(1)` for every odd activation $S$ and all parameters
$\alpha, \beta, \varepsilon$ and adjacency matrix $A$. -/
theorem isStaticNetworkSolution_zero_of_odd {N : ℕ} {S : ℝ → ℝ} (hS : Function.Odd S)
    (α β ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (U : Set ℝ) :
    IsStaticNetworkSolution S α β ε A (fun _ => 0) (fun _ => 0) U := by
  intro t _ i
  simp only [staticFastRHS_zero_of_odd hS, staticSlowRHS_zero]
  exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩

/-- For any activation function $S$ vanishing at the origin ($S(0) = 0$), the fast vector field
`staticFastRHS` vanishes at $(x, y) = (0, 0)$. -/
theorem staticFastRHS_zero_of_apply_zero {N : ℕ} {S : ℝ → ℝ} (hS0 : S 0 = 0)
    (α β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    staticFastRHS S α β A 0 0 i = 0 := by
  simp [staticFastRHS, hS0]

/-- The origin $(x(t), y(t)) \equiv (0, 0)$ is an exact equilibrium trajectory of the static
mixed-feedback neuromorphic network `(1)` whenever $S(0) = 0$. -/
theorem isStaticNetworkSolution_zero_of_apply_zero {N : ℕ} {S : ℝ → ℝ} (hS0 : S 0 = 0)
    (α β ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (U : Set ℝ) :
    IsStaticNetworkSolution S α β ε A (fun _ => 0) (fun _ => 0) U := by
  intro t _ i
  simp only [staticFastRHS_zero_of_apply_zero hS0, staticSlowRHS_zero]
  exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩

/-! ### Properties of the Canonical Sigmoid `Real.tanh` Used in Section 2.1 -/

/-- `Real.tanh` is an odd function (`Function.Odd Real.tanh`), satisfying the odd sigmoid hypothesis
of Section 2 and Section 2.1 (`\label{sec:generalities_simulations}`,
`main.tex:253`). -/
theorem tanh_odd : Function.Odd Real.tanh :=
  fun x => Real.tanh_neg x

/-- The derivative of `Real.tanh` at the origin equals $1$. -/
theorem deriv_tanh_zero : deriv Real.tanh 0 = 1 := by
  rw [Real.deriv_tanh, Real.cosh_zero, one_pow, div_one]

/-- The derivative of `Real.tanh` satisfies $0 < \tanh'(x) \le 1$ for every $x \in \mathbb{R}$. -/
theorem deriv_tanh_bounds (x : ℝ) :
    0 < deriv Real.tanh x ∧ deriv Real.tanh x ≤ 1 := by
  rw [Real.deriv_tanh, ← Real.one_sub_tanh_sq]
  refine ⟨?_, ?_⟩
  · linarith [Real.tanh_sq_lt_one x]
  · linarith [sq_nonneg (Real.tanh x)]

/-- `Real.tanh` is bounded in $(-1, 1)$: $|\tanh(x)| < 1$ for all $x \in \mathbb{R}$. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

/-- `Real.tanh` is $1$-Lipschitz on $\mathbb{R}$: $|\tanh(x) - \tanh(y)| \le |x - y|$. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) :
    |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hnorm : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv Real.tanh z‖ ≤ (1 : ℝ) := by
    intro z _
    rcases deriv_tanh_bounds z with ⟨hpos, hle⟩
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hle
  have hdiff : Differentiable ℝ Real.tanh := fun z => (Real.hasDerivAt_tanh z).differentiableAt
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hdiff z) hnorm
      (Set.mem_univ y) (Set.mem_univ x)

/-! ### Locally Odd Sigmoid Activation -/

/-- A locally odd sigmoid activation $S : \mathbb{R} \to \mathbb{R}$ with derivative $S'$
satisfying conditions (a)–(d) of the network setup:
(a) $S(0) = 0$;
(b) $S'(x) > 0$ for all $x \in \mathbb{R}$;
(c) $S'(x) \le S'(0)$ for all $x \in \mathbb{R}$ ($\mathrm{argmax}\,S' = 0$);
(d) $S(x) = -S(-x)$ on an open neighborhood $(-\delta, \delta)$ of $0$. -/
structure IsLocallyOddSigmoid (S S' : ℝ → ℝ) : Prop where
  /-- Condition (a): $S(0) = 0$. -/
  apply_zero : S 0 = 0
  /-- Differentiability with derivative $S'$. -/
  hasDerivAt : ∀ x : ℝ, HasDerivAt S (S' x) x
  /-- Condition (b): $S'(x) > 0$ for all $x \in \mathbb{R}$. -/
  deriv_pos : ∀ x : ℝ, 0 < S' x
  /-- Condition (c): $S'$ attains its global maximum at $0$. -/
  deriv_le_zero : ∀ x : ℝ, S' x ≤ S' 0
  /-- Condition (d): $S$ is odd on a neighborhood $(-\delta, \delta)$ of $0$. -/
  local_odd : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → S x = -S (-x)

/-- `Real.tanh` with derivative $x \mapsto 1 / \cosh^2(x)$ is a locally odd sigmoid. -/
theorem isLocallyOddSigmoid_tanh :
    IsLocallyOddSigmoid Real.tanh (fun x => 1 / Real.cosh x ^ 2) where
  apply_zero := Real.tanh_zero
  hasDerivAt := Real.hasDerivAt_tanh
  deriv_pos x := by
    have h := (deriv_tanh_bounds x).1
    rwa [Real.deriv_tanh] at h
  deriv_le_zero x := by
    have h := (deriv_tanh_bounds x).2
    rw [Real.deriv_tanh] at h
    simpa [Real.cosh_zero] using h
  local_odd := ⟨1, one_pos, fun x _ => by rw [Real.tanh_neg, neg_neg]⟩

/-- Every locally odd sigmoid is strictly increasing on $\mathbb{R}$. -/
theorem IsLocallyOddSigmoid.strictMono {S S' : ℝ → ℝ} (hS : IsLocallyOddSigmoid S S') :
    StrictMono S :=
  strictMono_of_deriv_pos fun x => by
    rw [(hS.hasDerivAt x).deriv]
    exact hS.deriv_pos x

/-- Every locally odd sigmoid is globally $S'(0)$-Lipschitz:
$|S(u) - S(v)| \le S'(0) |u - v|$ for all $u, v \in \mathbb{R}$. -/
theorem IsLocallyOddSigmoid.lipschitz_bound {S S' : ℝ → ℝ} (hS : IsLocallyOddSigmoid S S')
    (u v : ℝ) : |S u - S v| ≤ S' 0 * |u - v| := by
  have hnorm : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv S z‖ ≤ S' 0 := by
    intro z _
    rw [(hS.hasDerivAt z).deriv, Real.norm_eq_abs, abs_of_pos (hS.deriv_pos z)]
    exact hS.deriv_le_zero z
  have hdiff : Differentiable ℝ S := fun z => (hS.hasDerivAt z).differentiableAt
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hdiff z) hnorm
      (Set.mem_univ v) (Set.mem_univ u)

/-! ## Section 2: Rhythmic Networks, Profiles, and Synchronization Categories -/

/-- A network trajectory $x : \mathbb{R} \to \text{Fin } N \to \mathbb{R}$ is rhythmic with common
period $T > 0$ (§2, p. 3) if $T > 0$ and every oscillator node $i$ is $T$-periodic. -/
def IsRhythmicTrajectory {N : ℕ} (x : ℝ → Fin N → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ∀ i : Fin N, Function.Periodic (fun t => x t i) T

@[simp]
theorem isRhythmicTrajectory_iff {N : ℕ} (x : ℝ → Fin N → ℝ) (T : ℝ) :
    IsRhythmicTrajectory x T ↔ 0 < T ∧ ∀ i : Fin N, Function.Periodic (fun t => x t i) T :=
  Iff.rfl

/-- Relative amplitude $\rho_i = \sigma_i / \sigma_0$ of node $i$ with respect to the dominant
oscillator node $0$ (node $1$ in $1$-indexed notation; §2, p. 3). -/
noncomputable def relAmplitude {N : ℕ} [NeZero N] (σ : Fin N → ℝ) (i : Fin N) : ℝ :=
  σ i / σ 0

theorem relAmplitude_def {N : ℕ} [NeZero N] (σ : Fin N → ℝ) (i : Fin N) :
    relAmplitude σ i = σ i / σ 0 :=
  rfl

/-- Relative phase $\theta_i = \varphi_i - \varphi_0$ of node $i$ with respect to the dominant
oscillator node $0$ (§2, p. 3). -/
def relPhase {N : ℕ} [NeZero N] (φ : Fin N → ℝ) (i : Fin N) : ℝ :=
  φ i - φ 0

theorem relPhase_def {N : ℕ} [NeZero N] (φ : Fin N → ℝ) (i : Fin N) :
    relPhase φ i = φ i - φ 0 :=
  rfl

@[simp]
theorem relAmplitude_zero {N : ℕ} [NeZero N] {σ : Fin N → ℝ} (hσ₀ : σ 0 ≠ 0) :
    relAmplitude σ 0 = 1 :=
  div_self hσ₀

@[simp]
theorem relPhase_zero {N : ℕ} [NeZero N] (φ : Fin N → ℝ) :
    relPhase φ 0 = 0 :=
  sub_self (φ 0)

/-- Under the dominance condition $|\sigma_0| \ge |\sigma_i|$ with $\sigma_0 \neq 0$, every
relative amplitude satisfies $|\rho_i| \le 1$. -/
theorem abs_relAmplitude_le_one {N : ℕ} [NeZero N] {σ : Fin N → ℝ}
    (hσ₀ : σ 0 ≠ 0) (hdom : ∀ i : Fin N, |σ i| ≤ |σ 0|) (i : Fin N) :
    |relAmplitude σ i| ≤ 1 := by
  rw [relAmplitude, abs_div]
  exact (div_le_one (abs_pos.mpr hσ₀)).mpr (hdom i)

/-- **Proportional (or phase) synchronization** (§2, p. 3): $\theta_i \equiv 0 \pmod{2\pi}$ for all
nodes $i$, i.e., every relative phase is an integer multiple of $2\pi$. -/
def IsProportionalSync {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, ∃ k : ℤ, θ i = (k : ℝ) * (2 * Real.pi)

@[simp]
theorem isProportionalSync_iff {N : ℕ} (θ : Fin N → ℝ) :
    IsProportionalSync θ ↔ ∀ i : Fin N, ∃ k : ℤ, θ i = (k : ℝ) * (2 * Real.pi) :=
  Iff.rfl

/-- **Shifting (or amplitude) synchronization** (§2, p. 3): $\rho_i = 1$ for all nodes $i$. -/
def IsShiftingSync {N : ℕ} (ρ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, ρ i = 1

@[simp]
theorem isShiftingSync_iff {N : ℕ} (ρ : Fin N → ℝ) :
    IsShiftingSync ρ ↔ ∀ i : Fin N, ρ i = 1 :=
  Iff.rfl

/-- **Complete synchronization** (§2, p. 3): $\rho_i = 1$ and $\theta_i \equiv 0 \pmod{2\pi}$ for
all nodes $i$. -/
def IsCompleteSync {N : ℕ} (ρ θ : Fin N → ℝ) : Prop :=
  IsShiftingSync ρ ∧ IsProportionalSync θ

@[simp]
theorem isCompleteSync_iff {N : ℕ} (ρ θ : Fin N → ℝ) :
    IsCompleteSync ρ θ ↔ IsShiftingSync ρ ∧ IsProportionalSync θ :=
  Iff.rfl

/-- When phases $\varphi_i$ lie in $[0, 2\pi)$, proportional synchronization $\theta_i \equiv 0
\pmod{2\pi}$ forces exact phase equality $\varphi_i = \varphi_0$ for all nodes $i$. -/
theorem phase_eq_of_isProportionalSync {N : ℕ} [NeZero N] {φ : Fin N → ℝ}
    (hφ : ∀ i : Fin N, φ i ∈ Set.Ico 0 (2 * Real.pi))
    (hsync : IsProportionalSync (relPhase φ)) (i : Fin N) :
    φ i = φ 0 := by
  rcases hsync i with ⟨k, hk⟩
  rw [relPhase] at hk
  have hi := hφ i
  have h0 := hφ 0
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    linarith [hi.1, hi.2, h0.1, h0.2]
  have hgt_neg1 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
    linarith [hi.1, hi.2, h0.1, h0.2]
  have hk_lt : (k : ℝ) < 1 := (mul_lt_mul_iff_left₀ hpi).mp hlt1
  have hk_gt : (-1 : ℝ) < (k : ℝ) := (mul_lt_mul_iff_left₀ hpi).mp hgt_neg1
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- When $\sigma_0 \neq 0$ and phases $\varphi_i \in [0, 2\pi)$, complete synchronization of
$(\rho, \theta) = (\text{relAmplitude } \sigma, \text{relPhase } \varphi)$ is equivalent to uniform
amplitudes $\sigma_i = \sigma_0$ and uniform phases $\varphi_i = \varphi_0$. -/
theorem isCompleteSync_rel_iff_eq {N : ℕ} [NeZero N] {σ φ : Fin N → ℝ}
    (hσ₀ : σ 0 ≠ 0) (hφ : ∀ i : Fin N, φ i ∈ Set.Ico 0 (2 * Real.pi)) :
    IsCompleteSync (relAmplitude σ) (relPhase φ) ↔
      (∀ i : Fin N, σ i = σ 0) ∧ (∀ i : Fin N, φ i = φ 0) := by
  constructor
  · rintro ⟨hρ, hθ⟩
    refine ⟨fun i => ?_, phase_eq_of_isProportionalSync hφ hθ⟩
    have hi := hρ i
    rw [relAmplitude, div_eq_one_iff_eq hσ₀] at hi
    exact hi
  · rintro ⟨hσ, hφ_eq⟩
    refine ⟨fun i => ?_, fun i => ⟨0, ?_⟩⟩
    · rw [relAmplitude, hσ i, div_self hσ₀]
    · rw [relPhase, hφ_eq i, sub_self, Int.cast_zero, zero_mul]

/-! ## Section 2: Fast and Full Jacobians at the Origin & Hopf Critical Parameters -/

/-- The fast-subsystem Jacobian $J_0^f = (\alpha - 1) I_N + \beta A$ at the origin for an odd
sigmoid $S$ with $S'(0) = 1$ (§2, p. 3). -/
def fastJacobian {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (α - 1) • (1 : Matrix (Fin N) (Fin N) ℝ) + β • A

theorem fastJacobian_def {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    fastJacobian α β A = (α - 1) • (1 : Matrix (Fin N) (Fin N) ℝ) + β • A :=
  rfl

/-- Continuous linear map induced by the fast-subsystem Jacobian $J_0^f = (\alpha - 1) I_N +
\beta A$ on $\mathbb{R}^N$. -/
noncomputable def fastJacobianMap {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.mulVecLin (fastJacobian α β A)).toContinuousLinearMap

@[simp]
theorem fastJacobianMap_apply {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    fastJacobianMap α β A v = fastJacobian α β A *ᵥ v :=
  rfl

/-- **Linearization of the fast dynamics at the origin (§2, p. 3)**: whenever $S'(0) = 1$
(`HasDerivAt S 1 0`), the Fréchet derivative of $x \mapsto \mathrm{staticFastRHS}\,S\,\alpha\,\beta
\,A\,x\,0$ at $x = 0$ is `fastJacobianMap α β A`, i.e. multiplication by
$J_0^f = (\alpha - 1) I_N + \beta A$. -/
theorem hasFDerivAt_staticFastRHS_zero {N : ℕ} {S : ℝ → ℝ}
    (hS : HasDerivAt S 1 0) (α β : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt (fun x : Fin N → ℝ => staticFastRHS S α β A x 0)
      (fastJacobianMap α β A) 0 := by
  let L_in : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i =>
    α • ContinuousLinearMap.proj (R := ℝ) i +
      β • ∑ j : Fin N, A i j • ContinuousLinearMap.proj (R := ℝ) j
  let L_coord : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i =>
    -(ContinuousLinearMap.proj (R := ℝ) i) + L_in i
  have hpi : HasFDerivAt (fun x : Fin N → ℝ => staticFastRHS S α β A x 0)
      (ContinuousLinearMap.pi L_coord) 0 := by
    rw [hasFDerivAt_pi]
    intro i
    have hLin_eq : ∀ x : Fin N → ℝ, staticFastInput α β A x i = L_in i x := fun x => by
      simp [L_in, staticFastInput, Finset.mul_sum]
    have hLin_zero : L_in i 0 = 0 := map_zero (L_in i)
    have hS_comp : HasFDerivAt (fun x : Fin N → ℝ => S (L_in i x)) (L_in i) 0 := by
      have hcomp := HasDerivAt.comp_hasFDerivAt (0 : Fin N → ℝ) (hLin_zero ▸ hS)
        ((L_in i).hasFDerivAt (x := 0))
      rw [one_smul] at hcomp
      exact hcomp
    have hneg : HasFDerivAt (fun x : Fin N → ℝ => -(ContinuousLinearMap.proj (R := ℝ) i x))
        (-(ContinuousLinearMap.proj (R := ℝ) i)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.neg
    have hadd := hneg.add hS_comp
    have hfn_eq : (fun x : Fin N → ℝ => staticFastRHS S α β A x 0 i) =
        fun x : Fin N → ℝ => -(ContinuousLinearMap.proj (R := ℝ) i x) + S (L_in i x) := by
      ext x
      simp [staticFastRHS, hLin_eq x]
    rw [hfn_eq]
    exact hadd
  have hmap : ContinuousLinearMap.pi L_coord = fastJacobianMap α β A := by
    ext v i
    rw [ContinuousLinearMap.pi_apply, fastJacobianMap_apply, fastJacobian, add_mulVec,
      smul_mulVec, one_mulVec, smul_mulVec]
    simp only [L_coord, L_in, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply, neg_apply,
      smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      Matrix.mulVec, dotProduct]
    ring
  rw [← hmap]
  exact hpi

/-- Linearization of the fast dynamics at the origin for the canonical sigmoid $S = \tanh$. -/
theorem hasFDerivAt_staticFastRHS_tanh_zero {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt (fun x : Fin N → ℝ => staticFastRHS Real.tanh α β A x 0)
      (fastJacobianMap α β A) 0 := by
  have hS : HasDerivAt Real.tanh 1 0 := by
    simpa [Real.cosh_zero] using Real.hasDerivAt_tanh 0
  exact hasFDerivAt_staticFastRHS_zero hS α β A

/-- Full $2N$-dimensional vector field of the static mixed-feedback network `(1)`. -/
def staticNetworkRHS {N : ℕ} (S : ℝ → ℝ) (α β ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) :=
  fun p => (staticFastRHS S α β A p.1 p.2, staticSlowRHS ε p.1 p.2)

/-- Full $2N \times 2N$ Jacobian linear map $J_0$ at the origin:
$(u, v) \mapsto (J_0^f u - v, \varepsilon (u - v))$ (§2, p. 3). -/
noncomputable def fullJacobianMap {N : ℕ} (α β ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (fastJacobianMap α β A ∘L ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ) -
      ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).prod
    (ε • (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ) -
      ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))

@[simp]
theorem fullJacobianMap_apply {N : ℕ} (α β ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    fullJacobianMap α β ε A (u, v) = (fastJacobian α β A *ᵥ u - v, ε • (u - v)) :=
  rfl

/-- **Linearization of the full $2N$-dimensional network `(1)` at $(0, 0)$ (§2, p. 3)**: whenever
$S'(0) = 1$, the Fréchet derivative of `staticNetworkRHS S α β ε A` at $(0, 0)$ is
`fullJacobianMap α β ε A`. -/
theorem hasFDerivAt_staticNetworkRHS_zero {N : ℕ} {S : ℝ → ℝ}
    (hS : HasDerivAt S 1 0) (α β ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt (staticNetworkRHS S α β ε A) (fullJacobianMap α β ε A) (0, 0) := by
  let z : (Fin N → ℝ) × (Fin N → ℝ) := (0, 0)
  have hfst : HasFDerivAt (Prod.fst : (Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ)
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)) z := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : (Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ)
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)) z := hasFDerivAt_snd
  have hfast : HasFDerivAt (fun p : (Fin N → ℝ) × (Fin N → ℝ) => staticFastRHS S α β A p.1 p.2)
      (fastJacobianMap α β A ∘L ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ) -
        ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)) z := by
    have h1 := (hasFDerivAt_staticFastRHS_zero hS α β A).comp z hfst
    have hsub := h1.sub hsnd
    convert hsub using 1
    ext p i
    simp [staticFastRHS]
    ring
  have hslow : HasFDerivAt (fun p : (Fin N → ℝ) × (Fin N → ℝ) => staticSlowRHS ε p.1 p.2)
      (ε • (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ) -
        ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) z := by
    have hsmul := (hfst.sub hsnd).const_smul ε
    convert hsmul using 1
    ext p i
    simp [staticSlowRHS]
  exact hfast.prodMk hslow

/-- Complex extension of the fast Jacobian $J_0^f = (\alpha - 1) I_N + \beta A$ for analyzing
complex eigenpairs $(w_x, \mu_1) \in \mathbb{C}^N \times \mathbb{C}$ (§2, pp. 3–4). -/
def fastJacobianComplex {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((α - 1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (β : ℂ) • A

/-- **Fast Jacobian eigenvalue shifting theorem** (§2, p. 3): if $w_x$ is a right eigenvector of
$A$ with eigenvalue $\mu_1$ ($A w_x = \mu_1 w_x$), then $w_x$ is a right eigenvector of the fast
Jacobian $J_0^f(\alpha, \beta, A)$ with eigenvalue $(\alpha - 1) + \beta \mu_1$. -/
theorem fastJacobian_mulVec_eigenvector {N : ℕ}
    (α β μ₁ : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (hw : A *ᵥ w = μ₁ • w) :
    fastJacobian α β A *ᵥ w = (α - 1 + β * μ₁) • w := by
  rw [fastJacobian, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hw,
    smul_smul, ← add_smul]

/-- Complex version of the fast Jacobian eigenvalue shifting theorem (§2, p. 3). -/
theorem fastJacobianComplex_mulVec_eigenvector {N : ℕ}
    (α β : ℝ) (μ₁ : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ)
    (hw : A *ᵥ w = μ₁ • w) :
    fastJacobianComplex α β A *ᵥ w = (((α - 1 : ℝ) : ℂ) + (β : ℂ) * μ₁) • w := by
  rw [fastJacobianComplex, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hw,
    smul_smul, ← add_smul]

/-- The critical fast self-feedback parameter $\alpha = 1 - \beta \mathrm{Re}(\mu_1)$ at which
the leading eigenvalue $(\alpha - 1) + \beta \mu_1$ of $J_0^f$ crosses the imaginary axis (§2, p.
3). -/
def fastCritAlpha (β : ℝ) (μ₁ : ℂ) : ℝ :=
  1 - β * μ₁.re

theorem fastCritAlpha_def (β : ℝ) (μ₁ : ℂ) :
    fastCritAlpha β μ₁ = 1 - β * μ₁.re :=
  rfl

/-- At the critical parameter $\alpha = 1 - \beta \mathrm{Re}(\mu_1)$, the shifted leading
eigenvalue $(\alpha - 1) + \beta \mu_1$ of $J_0^f$ is purely imaginary ($\mathrm{Re} = 0$),
while for every non-leading eigenvalue $\mu_i$ with $\mathrm{Re}(\mu_i) <
\mathrm{Re}(\mu_1)$ and $\beta > 0$, the shifted eigenvalue $(\alpha - 1) + \beta \mu_i$ has
strictly negative real part (§2, p. 3). -/
theorem fastCritAlpha_leading_purelyImaginary_and_nonleading_neg (β : ℝ) (hβ : 0 < β)
    (μ₁ μᵢ : ℂ) (hdom : μᵢ.re < μ₁.re) :
    ((((fastCritAlpha β μ₁ - 1 : ℝ) : ℂ) + (β : ℂ) * μ₁).re = 0) ∧
    ((((fastCritAlpha β μ₁ - 1 : ℝ) : ℂ) + (β : ℂ) * μᵢ).re < 0) := by
  simp only [fastCritAlpha, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · ring
  · nlinarith

/-- The $2 \times 2$ modal block $\begin{pmatrix} \alpha - 1 + \beta \mu_1 & -1 \\ \varepsilon &
-\varepsilon \end{pmatrix}$ of the full $2N \times 2N$ Jacobian $J_0$ at the origin along an
eigenvector of $A$ with eigenvalue $\mu_1$ (§2, p. 3). -/
def modeBlockJacobian (α β ε μ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α - 1 + β * μ₁, -1; ε, -ε]

/-- Complexification of `modeBlockJacobian` for spectral and Hopf analysis. -/
def modeBlockJacobianComplex (α β ε μ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((α - 1 + β * μ₁ : ℝ) : ℂ)), (-1 : ℂ); (ε : ℂ), (-(ε : ℂ))]

/-- **Modal subspace reduction of the full $2N \times 2N$ Jacobian (§2, p. 3)**: if $A w = \mu_1 w$,
then the Fréchet derivative `fullJacobianMap α β ε A` leaves the $2$-dimensional modal plane
$\{(c_0 w, c_1 w) \mid c \in \mathbb{R}^2\}$ invariant and acts on it via `modeBlockJacobian α β ε
μ₁`. -/
theorem fullJacobianMap_modal_action {N : ℕ}
    (α β ε μ₁ : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (hw : A *ᵥ w = μ₁ • w) (c : Fin 2 → ℝ) :
    fullJacobianMap α β ε A (c 0 • w, c 1 • w) =
      ((modeBlockJacobian α β ε μ₁ *ᵥ c) 0 • w,
       (modeBlockJacobian α β ε μ₁ *ᵥ c) 1 • w) := by
  ext i
  · simp only [fullJacobianMap_apply, Matrix.mulVec_smul, fastJacobian_mulVec_eigenvector α β μ₁ A w
      hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modeBlockJacobian, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · simp only [fullJacobianMap_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, modeBlockJacobian,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Trace of the $2 \times 2$ modal Jacobian block `modeBlockJacobian`. -/
@[simp]
theorem trace_modeBlockJacobian (α β ε μ₁ : ℝ) :
    (modeBlockJacobian α β ε μ₁).trace = α - 1 + β * μ₁ - ε := by
  simp [modeBlockJacobian, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Determinant of the $2 \times 2$ modal Jacobian block `modeBlockJacobian`. -/
@[simp]
theorem det_modeBlockJacobian (α β ε μ₁ : ℝ) :
    (modeBlockJacobian α β ε μ₁).det = ε * (2 - α - β * μ₁) := by
  simp [modeBlockJacobian, Matrix.det_fin_two]
  ring

/-- The critical Hopf bifurcation parameter $\alpha_{\beta,1}(\varepsilon) = 1 + \varepsilon -
\beta \mu_1$ at which the leading modal block of the full Jacobian $J_0$ has zero trace and positive
determinant $\varepsilon(1 - \varepsilon) > 0$ (hence purely imaginary eigenvalues $\pm i
\sqrt{\varepsilon(1 - \varepsilon)}$) for $0 < \varepsilon < 1$ (§2, p. 3). -/
def hopfCritAlpha (β ε μ₁ : ℝ) : ℝ :=
  1 + ε - β * μ₁

/-- Dual critical coupling strength $\beta_{\alpha,1}(\varepsilon) = (1 + \varepsilon - \alpha) /
\mu_1$ for $\mu_1 \neq 0$ (§2, p. 3). -/
noncomputable def hopfCritBeta (α ε μ₁ : ℝ) : ℝ :=
  (1 + ε - α) / μ₁

/-- At $\alpha = \alpha_{\beta,1}(\varepsilon)$, the leading modal Jacobian block has trace $0$ and
determinant $\varepsilon (1 - \varepsilon) > 0$ for all $0 < \varepsilon < 1$. -/
theorem hopfCritAlpha_trace_zero_and_det_pos (β ε μ₁ : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μ₁).trace = 0 ∧
    (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μ₁).det = ε * (1 - ε) ∧
    0 < (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μ₁).det := by
  have htr : (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μ₁).trace = 0 := by
    rw [trace_modeBlockJacobian, hopfCritAlpha]
    ring
  have hdet : (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μ₁).det = ε * (1 - ε) := by
    rw [det_modeBlockJacobian, hopfCritAlpha]
    ring
  refine ⟨htr, hdet, ?_⟩
  rw [hdet]
  exact mul_pos hε₀ (sub_pos.mpr hε₁)

/-- **Purely imaginary Hopf eigenpairs at $\alpha = \alpha_{\beta,1}(\varepsilon)$ (§2, p. 3)**:
for $0 < \varepsilon < 1$, letting $\omega = \sqrt{\varepsilon(1 - \varepsilon)} > 0$, the complex
modal Jacobian `modeBlockJacobianComplex (hopfCritAlpha β ε μ₁) β ε μ₁` has explicit nonzero right
eigenvectors $v_{\pm} = (1, \varepsilon \mp i \omega)^\top$ with purely imaginary eigenvalues
$\pm i \omega$. -/
theorem hopfCritAlpha_purelyImaginary_eigenvectors (β ε μ₁ : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let ω := Real.sqrt (ε * (1 - ε))
    let M := modeBlockJacobianComplex (hopfCritAlpha β ε μ₁) β ε μ₁
    let v_pos : Fin 2 → ℂ := ![1, (ε : ℂ) - Complex.I * (ω : ℂ)]
    let v_neg : Fin 2 → ℂ := ![1, (ε : ℂ) + Complex.I * (ω : ℂ)]
    0 < ω ∧ v_pos ≠ 0 ∧ v_neg ≠ 0 ∧
    M *ᵥ v_pos = (Complex.I * (ω : ℂ)) • v_pos ∧
    M *ᵥ v_neg = (-(Complex.I * (ω : ℂ))) • v_neg := by
  intro ω M v_pos v_neg
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (mul_pos hε₀ (sub_pos.mpr hε₁))
  have hω_sq : ((ω : ℂ) ^ 2) = (ε : ℂ) * (1 - (ε : ℂ)) := by
    have hreal : ω ^ 2 = ε * (1 - ε) := Real.sq_sqrt (mul_pos hε₀ (sub_pos.mpr hε₁)).le
    exact_mod_cast hreal
  have hI_sq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hv_pos_ne : v_pos ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v_pos] at h0
  have hv_neg_ne : v_neg ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v_neg] at h0
  have hdiag : ((hopfCritAlpha β ε μ₁ - 1 + β * μ₁ : ℝ) : ℂ) = (ε : ℂ) := by
    have hr : hopfCritAlpha β ε μ₁ - 1 + β * μ₁ = ε := by rw [hopfCritAlpha]; ring
    exact_mod_cast hr
  refine ⟨hω_pos, hv_pos_ne, hv_neg_ne, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [M, v_pos, modeBlockJacobianComplex, hdiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [M, v_pos, modeBlockJacobianComplex, hdiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (ω : ℂ) ^ 2 * hI_sq - hω_sq
  · ext i
    fin_cases i
    · simp [M, v_neg, modeBlockJacobianComplex, hdiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [M, v_neg, modeBlockJacobianComplex, hdiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (ω : ℂ) ^ 2 * hI_sq - hω_sq

/-- **Strict stability of all non-leading real modes at $\alpha = \alpha_{\beta,1}(\varepsilon)$
(§2, p. 3)**: for $\beta > 0$, $0 < \varepsilon < 1$, and any non-leading eigenvalue $\mu_i <
\mu_1$, the $i$-th modal Jacobian block has strictly negative trace, strictly positive determinant,
and every complex eigenvalue $\lambda \in \mathbb{C}$ of `modeBlockJacobianComplex` has strictly
negative real part ($\mathrm{Re}(\lambda) < 0$). -/
theorem hopfCritAlpha_nonleading_strictly_stable (β ε μ₁ μᵢ : ℝ)
    (hβ : 0 < β) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hdom : μᵢ < μ₁) :
    (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μᵢ).trace < 0 ∧
    0 < (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μᵢ).det ∧
    ∀ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      modeBlockJacobianComplex (hopfCritAlpha β ε μ₁) β ε μᵢ *ᵥ v = lam • v →
      lam.re < 0 := by
  set T : ℝ := (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μᵢ).trace
  set D : ℝ := (modeBlockJacobian (hopfCritAlpha β ε μ₁) β ε μᵢ).det
  have hT_eq : T = β * (μᵢ - μ₁) := by
    simp only [T, trace_modeBlockJacobian, hopfCritAlpha]
    ring
  have hD_eq : D = ε * (1 - ε + β * (μ₁ - μᵢ)) := by
    simp only [D, det_modeBlockJacobian, hopfCritAlpha]
    ring
  have hT_neg : T < 0 := by rw [hT_eq]; nlinarith
  have hD_pos : 0 < D := by
    rw [hD_eq]
    exact mul_pos hε₀ (by nlinarith)
  refine ⟨hT_neg, hD_pos, fun lam v hv heig => ?_⟩
  have hrow0 := congrFun heig 0
  have hrow1 := congrFun heig 1
  simp only [modeBlockJacobianComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at hrow0 hrow1
  have hv0_ne : v 0 ≠ 0 := by
    intro h0
    rw [h0] at hrow0
    have hv1_zero : v 1 = 0 := by linear_combination -hrow0
    apply hv
    ext j
    fin_cases j <;> simp [h0, hv1_zero]
  have hchar : lam ^ 2 - (T : ℂ) * lam + (D : ℂ) = 0 := by
    have hpoly_v0 : (lam ^ 2 - (T : ℂ) * lam + (D : ℂ)) * v 0 = 0 := by
      have hT_c : (T : ℂ) = (((hopfCritAlpha β ε μ₁ - 1 + β * μᵢ : ℝ) : ℂ)) - (ε : ℂ) := by
        have hr : T = hopfCritAlpha β ε μ₁ - 1 + β * μᵢ - ε := by
          simp [T, trace_modeBlockJacobian]
        exact_mod_cast hr
      have hD_c : (D : ℂ) = (ε : ℂ) * (1 - (((hopfCritAlpha β ε μ₁ - 1 + β * μᵢ : ℝ) : ℂ))) := by
        have hr : D = ε * (1 - (hopfCritAlpha β ε μ₁ - 1 + β * μᵢ)) := by
          simp only [D, det_modeBlockJacobian]
          ring
        exact_mod_cast hr
      rw [hT_c, hD_c]
      linear_combination -(lam + (ε : ℂ)) * hrow0 + hrow1
    exact (mul_eq_zero.mp hpoly_v0).resolve_right hv0_ne
  have hre : lam.re ^ 2 - lam.im ^ 2 - T * lam.re + D = 0 := by
    have h := congrArg Complex.re hchar
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, sq] at h
    linarith
  have him : lam.im * (2 * lam.re - T) = 0 := by
    have h := congrArg Complex.im hchar
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, sq] at h
    linarith
  rcases mul_eq_zero.mp him with him0 | hre2
  · rw [him0] at hre
    by_contra hge
    push Not at hge
    nlinarith [sq_nonneg lam.re]
  · linarith

/-- Similarly, for $\mu_1 \neq 0$, setting $\beta = \beta_{\alpha,1}(\varepsilon)$ yields zero trace
and determinant $\varepsilon (1 - \varepsilon)$ on the leading modal block. -/
theorem hopfCritBeta_trace_zero_and_det (α ε μ₁ : ℝ) (hμ₁ : μ₁ ≠ 0) :
    (modeBlockJacobian α (hopfCritBeta α ε μ₁) ε μ₁).trace = 0 ∧
    (modeBlockJacobian α (hopfCritBeta α ε μ₁) ε μ₁).det = ε * (1 - ε) := by
  have hmul : hopfCritBeta α ε μ₁ * μ₁ = 1 + ε - α := div_mul_cancel₀ (1 + ε - α) hμ₁
  refine ⟨?_, ?_⟩
  · rw [trace_modeBlockJacobian, hmul]
    ring
  · rw [det_modeBlockJacobian, hmul]
    ring

/-! ### Isolated Mixed-Feedback Node and Hopf Threshold Analysis -/

/-- Right-hand side of the isolated mixed-feedback node `\eqref{eq:mixed}`:
$\dot{x} = -x - y + S(\alpha x)$, $\dot{y} = \varepsilon (x - y)$. -/
def isolatedNodeRHS (S : ℝ → ℝ) (α ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 - p.2 + S (α * p.1), ε * (p.1 - p.2))

theorem isolatedNodeRHS_def (S : ℝ → ℝ) (α ε : ℝ) (p : ℝ × ℝ) :
    isolatedNodeRHS S α ε p = (-p.1 - p.2 + S (α * p.1), ε * (p.1 - p.2)) :=
  rfl

/-- Whenever $S(0) = 0$, the origin $(0, 0)$ is an equilibrium of `isolatedNodeRHS`. -/
theorem isolatedNodeRHS_zero {S : ℝ → ℝ} (hS0 : S 0 = 0) (α ε : ℝ) :
    isolatedNodeRHS S α ε (0, 0) = (0, 0) := by
  simp [isolatedNodeRHS, hS0]

/-- Jacobian matrix $\begin{pmatrix} -1 + \alpha s_0 & -1 \\ \varepsilon & -\varepsilon
\end{pmatrix}$ of the isolated mixed-feedback node `\eqref{eq:mixed}` at the origin with slope
$s_0 = S'(0)$. -/
def isolatedNodeJacobian (α ε s0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + α * s0, -1; ε, -ε]

/-- Complexification of `isolatedNodeJacobian` for eigenvalue and Hopf analysis. -/
def isolatedNodeJacobianComplex (α ε s0 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((-1 + α * s0 : ℝ) : ℂ), (-1 : ℂ); (ε : ℂ), (-(ε : ℂ))]

@[simp]
theorem trace_isolatedNodeJacobian (α ε s0 : ℝ) :
    (isolatedNodeJacobian α ε s0).trace = α * s0 - 1 - ε := by
  simp [isolatedNodeJacobian, Matrix.trace, Fin.sum_univ_two]
  ring

@[simp]
theorem det_isolatedNodeJacobian (α ε s0 : ℝ) :
    (isolatedNodeJacobian α ε s0).det = ε * (2 - α * s0) := by
  simp [isolatedNodeJacobian, Matrix.det_fin_two]
  ring

/-- Continuous linear map induced by `isolatedNodeJacobian α ε s0` on $\mathbb{R} \times
\mathbb{R}$. -/
noncomputable def isolatedNodeJacobianMap (α ε s0 : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-1 + α * s0) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ε • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp]
theorem isolatedNodeJacobianMap_apply (α ε s0 x y : ℝ) :
    isolatedNodeJacobianMap α ε s0 (x, y) = ((-1 + α * s0) * x - y, ε * (x - y)) :=
  rfl

/-- Exact Fréchet derivative of the isolated node vector field `isolatedNodeRHS` at $(0, 0)$ for
any activation $S$ differentiable at $0$ with derivative $s_0 = S'(0)$. -/
theorem hasFDerivAt_isolatedNodeRHS_zero {S : ℝ → ℝ} {s0 : ℝ}
    (hSd : HasDerivAt S s0 0) (α ε : ℝ) :
    HasFDerivAt (isolatedNodeRHS S α ε) (isolatedNodeJacobianMap α ε s0) (0, 0) := by
  let z : ℝ × ℝ := (0, 0)
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have harg : HasFDerivAt (fun p : ℝ × ℝ => α * p.1)
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ) z := hfst.const_smul α
  have hS0 : HasDerivAt S s0 (α * z.1) := by simpa [z] using hSd
  have hScomp : HasFDerivAt (fun p : ℝ × ℝ => S (α * p.1))
      (s0 • (α • ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    hS0.comp_hasFDerivAt z harg
  have hfast : HasFDerivAt (fun p : ℝ × ℝ => -p.1 - p.2 + S (α * p.1))
      ((-1 + α * s0) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h1 := ((hfst.neg).sub hsnd).add hScomp
    convert h1 using 1
    refine ContinuousLinearMap.ext fun p => ?_
    simp [smul_eq_mul]
    ring
  have hslow : HasFDerivAt (fun p : ℝ × ℝ => ε * (p.1 - p.2))
      (ε • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hfst.sub hsnd).const_smul ε
  exact hfast.prodMk hslow

/-- **Exact Hopf bifurcation threshold of the isolated node `\eqref{eq:mixed}`**: for
$0 < \varepsilon < 1$ and $s_0 = S'(0) > 0$, the linearization at the origin has zero trace and
positive determinant $\varepsilon(1 - \varepsilon)$ at $\alpha = (1 + \varepsilon) / s_0$, whereas
at the value $\alpha^* = 1 / s_0$ stated in `Remark \ref{rem:hopf}` the trace is $-\varepsilon < 0$
and the determinant is $\varepsilon > 0$. -/
theorem isolatedNode_hopf_threshold (ε s0 : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hs0 : 0 < s0) :
    (isolatedNodeJacobian ((1 + ε) / s0) ε s0).trace = 0 ∧
    (isolatedNodeJacobian ((1 + ε) / s0) ε s0).det = ε * (1 - ε) ∧
    0 < (isolatedNodeJacobian ((1 + ε) / s0) ε s0).det ∧
    (isolatedNodeJacobian (1 / s0) ε s0).trace = -ε ∧
    (isolatedNodeJacobian (1 / s0) ε s0).trace < 0 ∧
    (isolatedNodeJacobian (1 / s0) ε s0).det = ε ∧
    0 < (isolatedNodeJacobian (1 / s0) ε s0).det := by
  have hs0' : s0 ≠ 0 := hs0.ne'
  have h1 : (1 + ε) / s0 * s0 = 1 + ε := div_mul_cancel₀ (1 + ε) hs0'
  have h2 : 1 / s0 * s0 = 1 := div_mul_cancel₀ 1 hs0'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trace_isolatedNodeJacobian, h1]; ring
  · rw [det_isolatedNodeJacobian, h1]; ring
  · rw [det_isolatedNodeJacobian, h1]; nlinarith
  · rw [trace_isolatedNodeJacobian, h2]; ring
  · rw [trace_isolatedNodeJacobian, h2]; linarith
  · rw [det_isolatedNodeJacobian, h2]; ring
  · rw [det_isolatedNodeJacobian, h2]; linarith

/-- **Linear asymptotic stability of the isolated node below the true Hopf threshold**: for
$0 < \varepsilon < 1$, $s_0 > 0$, and every $\alpha < (1 + \varepsilon) / s_0$ (including the
interval $[1 / s_0, (1 + \varepsilon) / s_0)$ above the literal value $\alpha^* = 1 / s_0$ of
`Remark \ref{rem:hopf}`), every complex eigenvalue of the linearized isolated node has strictly
negative real part. -/
theorem isolatedNode_origin_stable_below_hopf (α ε s0 : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hs0 : 0 < s0) (hα : α < (1 + ε) / s0) :
    (isolatedNodeJacobian α ε s0).trace < 0 ∧
    0 < (isolatedNodeJacobian α ε s0).det ∧
    ∀ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      isolatedNodeJacobianComplex α ε s0 *ᵥ v = lam • v →
      lam.re < 0 := by
  have hdom : α * s0 - (1 + ε) < 0 := by
    have hlt : α * s0 < 1 + ε := (lt_div_iff₀ hs0).mp hα
    linarith
  have hmain := hopfCritAlpha_nonleading_strictly_stable 1 ε 0 (α * s0 - (1 + ε))
    one_pos hε₀ hε₁ hdom
  have hmat : isolatedNodeJacobian α ε s0 =
      modeBlockJacobian (hopfCritAlpha 1 ε 0) 1 ε (α * s0 - (1 + ε)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isolatedNodeJacobian, modeBlockJacobian, hopfCritAlpha]
    ring
  have hmatC : isolatedNodeJacobianComplex α ε s0 =
      modeBlockJacobianComplex (hopfCritAlpha 1 ε 0) 1 ε (α * s0 - (1 + ε)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isolatedNodeJacobianComplex, modeBlockJacobianComplex, hopfCritAlpha]
    ring
  rw [hmat, hmatC]
  exact hmain

private theorem mul_tanh_sub_self_lt_zero {u : ℝ} (hu : u ≠ 0) :
    u * (Real.tanh u - u) < 0 := by
  have hpos : ∀ z : ℝ, 0 < z → Real.tanh z < z := by
    intro z hz
    let f : ℝ → ℝ := fun w => w - Real.tanh w
    have hf_deriv : ∀ w : ℝ, HasDerivAt f (Real.tanh w ^ 2) w := fun w => by
      have hd : HasDerivAt f (1 - 1 / Real.cosh w ^ 2) w :=
        (hasDerivAt_id w).sub (Real.hasDerivAt_tanh w)
      have hsq : 1 - 1 / Real.cosh w ^ 2 = Real.tanh w ^ 2 := by
        linarith [Real.one_sub_tanh_sq w]
      rwa [hsq] at hd
    have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
      fun w _ => (hf_deriv w).continuousAt.continuousWithinAt
    have hf_pos : ∀ w ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f w := by
      intro w hw
      rw [interior_Ici] at hw
      rw [(hf_deriv w).deriv]
      have htw : 0 < Real.tanh w := by
        have := isLocallyOddSigmoid_tanh.strictMono hw
        simpa [Real.tanh_zero] using this
      exact sq_pos_of_pos htw
    have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont hf_pos
    have hlt : f 0 < f z := hmono (le_refl (0 : ℝ)) (le_of_lt hz) hz
    have hf0 : f 0 = 0 := by simp [f, Real.tanh_zero]
    linarith [hlt, hf0]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hneg := hpos (-u) (neg_pos.mpr hlt)
    rw [Real.tanh_neg] at hneg
    nlinarith
  · have := hpos u hgt
    nlinarith

/-- **Global Lyapunov stability of the isolated `Real.tanh` node at $\alpha = 1 = 1 / \tanh'(0)$**:
along any trajectory of `\eqref{eq:mixed}` with $S = \tanh$, $\alpha = 1$, and $\varepsilon > 0$,
the quadratic energy $V(t) = \frac{1}{2} x(t)^2 + \frac{1}{2\varepsilon} y(t)^2$ is non-increasing
and has strictly negative derivative whenever $(x(s), y(s)) \neq (0, 0)$, ruling out a limit cycle
at $\alpha = 1 / S'(0)$. -/
theorem isolatedNode_tanh_lyapunov_at_crit_fast (ε t₀ : ℝ) (hε : 0 < ε)
    {x y : ℝ → ℝ}
    (hx : ∀ s ∈ Set.Ici t₀, HasDerivAt x (-x s - y s + Real.tanh (1 * x s)) s)
    (hy : ∀ s ∈ Set.Ici t₀, HasDerivAt y (ε * (x s - y s)) s)
    {t : ℝ} (ht : t₀ ≤ t) :
    let V : ℝ → ℝ := fun s => (1 / 2) * (x s) ^ 2 + (1 / (2 * ε)) * (y s) ^ 2
    V t ≤ V t₀ ∧
    ∀ s ∈ Set.Ici t₀,
      HasDerivAt V (x s * (Real.tanh (x s) - x s) - (y s) ^ 2) s ∧
      x s * (Real.tanh (x s) - x s) - (y s) ^ 2 ≤ 0 ∧
      ((x s, y s) ≠ (0, 0) → x s * (Real.tanh (x s) - x s) - (y s) ^ 2 < 0) := by
  intro V
  have hV_deriv : ∀ s ∈ Set.Ici t₀,
      HasDerivAt V (x s * (Real.tanh (x s) - x s) - (y s) ^ 2) s := by
    intro s hs
    have hx2 : HasDerivAt (fun r => (1 / 2 : ℝ) * (x r) ^ 2)
        ((1 / 2 : ℝ) * ((-x s - y s + Real.tanh (1 * x s)) * x s +
          x s * (-x s - y s + Real.tanh (1 * x s)))) s :=
      (((hx s hs).mul (hx s hs)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [sq])
    have hy2 : HasDerivAt (fun r => (1 / (2 * ε)) * (y r) ^ 2)
        ((1 / (2 * ε)) * (ε * (x s - y s) * y s + y s * (ε * (x s - y s)))) s :=
      (((hy s hs).mul (hy s hs)).const_mul (1 / (2 * ε))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [sq])
    have hsum := hx2.add hy2
    have heq : (1 / 2 : ℝ) * ((-x s - y s + Real.tanh (1 * x s)) * x s +
          x s * (-x s - y s + Real.tanh (1 * x s))) +
        (1 / (2 * ε)) * (ε * (x s - y s) * y s + y s * (ε * (x s - y s))) =
        x s * (Real.tanh (x s) - x s) - (y s) ^ 2 := by
      have hεne : ε ≠ 0 := hε.ne'
      simp only [one_mul]
      field_simp
      ring
    rwa [heq] at hsum
  have hV_neg : ∀ s ∈ Set.Ici t₀,
      x s * (Real.tanh (x s) - x s) - (y s) ^ 2 ≤ 0 ∧
      ((x s, y s) ≠ (0, 0) → x s * (Real.tanh (x s) - x s) - (y s) ^ 2 < 0) := by
    intro s _
    have hxt : x s * (Real.tanh (x s) - x s) ≤ 0 := by
      by_cases hxs : x s = 0
      · simp [hxs]
      · exact (mul_tanh_sub_self_lt_zero hxs).le
    refine ⟨by linarith [sq_nonneg (y s)], fun hne => ?_⟩
    by_cases hxs : x s = 0
    · have hys : y s ≠ 0 := fun hy0 => hne (Prod.ext hxs hy0)
      have : 0 < (y s) ^ 2 := sq_pos_of_ne_zero hys
      simp [hxs]
      linarith
    · have hlt := mul_tanh_sub_self_lt_zero hxs
      linarith [sq_nonneg (y s)]
  have hanti : AntitoneOn V (Set.Ici t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun s hs => (hV_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hV_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hV_deriv s (interior_subset hs)).deriv]
        exact (hV_neg s (interior_subset hs)).1)
  refine ⟨hanti (le_refl t₀) ht ht, fun s hs => ?_⟩
  exact ⟨hV_deriv s hs, (hV_neg s hs).1, (hV_neg s hs).2⟩

/-! ## Section 2: Constructive Adjacency Matrix Synthesis $A = Q D Q^{-1}$ -/

/-- The rhythmic profile target eigenvector $w_x = (1, \rho_2 e^{i \theta_2}, \dots,
\rho_N e^{i \theta_N}) \in \mathbb{C}^N$ with normalized relative amplitude $\rho_0 = 1$ and phase
$\theta_0 = 0$ (§2, p. 4). -/
noncomputable def rhythmicProfileVector {N : ℕ} (ρ θ : Fin N → ℝ) : Fin N → ℂ :=
  fun i => (ρ i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)

theorem rhythmicProfileVector_def {N : ℕ} (ρ θ : Fin N → ℝ) (i : Fin N) :
    rhythmicProfileVector ρ θ i = (ρ i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) :=
  rfl

@[simp]
theorem rhythmicProfileVector_zero {N : ℕ} [NeZero N] {ρ θ : Fin N → ℝ}
    (hρ₀ : ρ 0 = 1) (hθ₀ : θ 0 = 0) :
    rhythmicProfileVector ρ θ 0 = 1 := by
  simp [rhythmicProfileVector, hρ₀, hθ₀]

/-- If $\theta$ is not an integer multiple of $\pi$ (equivalently $\theta \notin \{0, \pi\}
\pmod{2\pi}$), then $\sin \theta \neq 0$. -/
theorem sin_ne_zero_of_not_int_mul_pi {θ : ℝ}
    (hθ : ¬ ∃ m : ℤ, θ = (m : ℝ) * Real.pi) : Real.sin θ ≠ 0 := by
  intro hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨m, hm⟩
  exact hθ ⟨m, hm.symm⟩

/-- Under $\rho_k \neq 0$ and $\sin \theta_k \neq 0$, the $k$-th entry of `rhythmicProfileVector`
has nonzero imaginary part (explaining the non-real phase requirement in Step 1 of the
inverse-design procedure). -/
theorem rhythmicProfileVector_im_ne_zero {N : ℕ} {ρ θ : Fin N → ℝ} {k : Fin N}
    (hρ : ρ k ≠ 0) (hsin : Real.sin (θ k) ≠ 0) :
    (rhythmicProfileVector ρ θ k).im ≠ 0 := by
  rw [rhythmicProfileVector, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  exact mul_ne_zero hρ hsin

/-- Under $\rho_k \neq 0$ and $\theta_k \notin \{0, \pi\} \pmod{2\pi}$ (i.e., $\theta_k$ is not
an integer multiple of $\pi$), the $k$-th entry of `rhythmicProfileVector` has nonzero imaginary
part. -/
theorem rhythmicProfileVector_im_ne_zero_of_phase {N : ℕ} {ρ θ : Fin N → ℝ} {k : Fin N}
    (hρ : ρ k ≠ 0) (hθ : ¬ ∃ m : ℤ, θ k = (m : ℝ) * Real.pi) :
    (rhythmicProfileVector ρ θ k).im ≠ 0 :=
  rhythmicProfileVector_im_ne_zero hρ (sin_ne_zero_of_not_int_mul_pi hθ)

/-- Constructive adjacency matrix synthesis $A = Q * \mathrm{diag}(\mu) * Q^{-1}$ over a
commutative ring $R$ (§2, `main.tex:123-135`, and §§2.2–2.3, 3.2). -/
noncomputable def synthesizedAdjacency {N : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) R) (μ : Fin N → R) : Matrix (Fin N) (Fin N) R :=
  Q * diagonal μ * Q⁻¹

theorem synthesizedAdjacency_def {N : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) R) (μ : Fin N → R) :
    synthesizedAdjacency Q μ = Q * diagonal μ * Q⁻¹ :=
  rfl

/-- **Eigenstructure realization theorem** (§2, p. 4): when $Q$ is invertible (`IsUnit Q.det`),
every column $Q_{\bullet, k}$ of $Q$ (in particular the first column $w_x = Q_{\bullet, 0}$) is a
right eigenvector of $A = Q D Q^{-1}$ with eigenvalue $\mu_k$. -/
theorem synthesizedAdjacency_mulVec_col {N : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) R) (μ : Fin N → R) (hQ : IsUnit Q.det) (k : Fin N) :
    synthesizedAdjacency Q μ *ᵥ (fun i => Q i k) = μ k • (fun i => Q i k) := by
  have hcol : (fun i => Q i k) = Q *ᵥ Pi.single k 1 :=
    (Matrix.mulVec_single_one Q k).symm
  have hcancel : Q⁻¹ *ᵥ (Q *ᵥ Pi.single k 1) = Pi.single k 1 := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ, one_mulVec]
  rw [hcol, synthesizedAdjacency, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hcancel,
    diagonal_mulVec_single, mul_one, Matrix.mulVec_single, ← hcol]
  ext i
  exact mul_comm (Q i k) (μ k)

/-- Entrywise complex conjugate of a complex matrix
$\overline{M}_{ij} = \mathrm{conj}(M_{ij})$. -/
def conjMatrix {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ :=
  M.map (starRingEnd ℂ)

@[simp]
theorem conjMatrix_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    conjMatrix M i j = star (M i j) :=
  rfl

@[simp]
theorem conjMatrix_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    conjMatrix (A * B) = conjMatrix A * conjMatrix B :=
  Matrix.map_mul (f := starRingEnd ℂ)

/-- If $Q P = \overline{Q}$, $P^2 = I$, and $P \mathrm{diag}(\bar{\mu}) P =
\mathrm{diag}(\mu)$ (which encodes the complex-conjugate basis ordering
$Q = (w_x, \bar{w}_x, u_3, \dots, u_N)$ with $\mu_2 = \bar{\mu}_1$ and real $u_k, \mu_k$ for $k \ge
3$ via the column-1/2 swap permutation matrix $P$), then $A = Q \mathrm{diag}(\mu) Q^{-1}$
is purely real ($\overline{A} = A$; §2, p. 4). -/
theorem conjMatrix_synthesizedAdjacency_eq {N : ℕ}
    (Q P : Matrix (Fin N) (Fin N) ℂ) (μ : Fin N → ℂ)
    (hQ : IsUnit Q.det)
    (hQP : Q * P = conjMatrix Q)
    (hP2 : P * P = 1)
    (hDP : P * diagonal (fun i => star (μ i)) * P = diagonal μ) :
    conjMatrix (synthesizedAdjacency Q μ) = synthesizedAdjacency Q μ := by
  have hconjD : conjMatrix (diagonal μ) = diagonal (fun i => star (μ i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [conjMatrix, diagonal]
    · simp [conjMatrix, diagonal, hij]
  have hQinv : conjMatrix (Q⁻¹) = P * Q⁻¹ := by
    have h1 : conjMatrix Q * (P * Q⁻¹) = 1 := by
      calc conjMatrix Q * (P * Q⁻¹)
        _ = Q * (P * P) * Q⁻¹ := by rw [← hQP]; noncomm_ring
        _ = Q * Q⁻¹ := by rw [hP2, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv Q hQ
    have h2 : conjMatrix Q * conjMatrix (Q⁻¹) = 1 := by
      rw [← conjMatrix_mul, Matrix.mul_nonsing_inv Q hQ]
      ext i j
      by_cases hij : i = j <;> simp [conjMatrix, Matrix.one_apply, hij]
    have hQconj_unit : IsUnit (conjMatrix Q).det := by
      rw [← hQP, det_mul]
      have hP_unit : IsUnit P.det := isUnit_iff_exists_inv.mpr ⟨P.det, by
        rw [← det_mul, hP2, det_one]⟩
      exact hQ.mul hP_unit
    calc conjMatrix (Q⁻¹)
      _ = (conjMatrix Q)⁻¹ * (conjMatrix Q * conjMatrix (Q⁻¹)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQconj_unit, Matrix.one_mul]
      _ = (conjMatrix Q)⁻¹ * (conjMatrix Q * (P * Q⁻¹)) := by rw [h2, h1]
      _ = P * Q⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQconj_unit, Matrix.one_mul]
  calc conjMatrix (synthesizedAdjacency Q μ)
    _ = conjMatrix Q * conjMatrix (diagonal μ) * conjMatrix (Q⁻¹) := by
        simp [synthesizedAdjacency]
    _ = (Q * P) * diagonal (fun i => star (μ i)) * (P * Q⁻¹) := by
        rw [hQP, hconjD, hQinv]
    _ = Q * (P * diagonal (fun i => star (μ i)) * P) * Q⁻¹ := by
        noncomm_ring
    _ = synthesizedAdjacency Q μ := by
        rw [hDP, synthesizedAdjacency]

/-- Permutation matrix swapping the first two indices `0` and `1` and fixing all indices `k ≥ 2`,
used to certify reality of $A = Q \mathrm{diag}(\mu) Q^{-1}$ for complex-conjugate leading
eigenpairs (§2, p. 4). -/
def conjSwapMatrix {N : ℕ} (hN : 2 ≤ N) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if i = Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ j then 1 else 0

/-- **Concrete reality theorem for complex-conjugate eigenpair synthesis (§2, p. 4)**:
when $N \ge 2$, $Q = (w_x, \bar{w}_x, u_3, \dots, u_N)$ is invertible with real columns $u_3,
\dots, u_N$, and $\mu = (\mu_1, \bar{\mu}_1, \mu_3, \dots, \mu_N)$ with real $\mu_3, \dots,
\mu_N$, every entry of $A = Q \mathrm{diag}(\mu) Q^{-1}$ has zero imaginary part. -/
theorem synthesizedAdjacency_im_eq_zero_of_conjPair {N : ℕ} (hN : 2 ≤ N)
    (Q : Matrix (Fin N) (Fin N) ℂ) (μ : Fin N → ℂ)
    (hQ : IsUnit Q.det)
    (hcol01 : ∀ i : Fin N, Q i ⟨1, by omega⟩ = star (Q i ⟨0, by omega⟩))
    (hcol_real : ∀ i j : Fin N, 2 ≤ j.val → (Q i j).im = 0)
    (hμ01 : μ ⟨1, by omega⟩ = star (μ ⟨0, by omega⟩))
    (hμ_real : ∀ j : Fin N, 2 ≤ j.val → (μ j).im = 0) :
    ∀ i j : Fin N, (synthesizedAdjacency Q μ i j).im = 0 := by
  let e0 : Fin N := ⟨0, by omega⟩
  let e1 : Fin N := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin N) := Equiv.swap e0 e1
  let P : Matrix (Fin N) (Fin N) ℂ := conjSwapMatrix hN
  have hσ_invol : ∀ k : Fin N, σ (σ k) = k := fun k => Equiv.swap_apply_self e0 e1 k
  have hP_apply : ∀ i j : Fin N, P i j = if i = σ j then 1 else 0 := fun _ _ => rfl
  have hQP : Q * P = conjMatrix Q := by
    ext i j
    rw [Matrix.mul_apply, conjMatrix_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [hP_apply, ↓reduceIte, mul_one]
      by_cases hj0 : j = e0
      · subst hj0
        have hσ0 : σ e0 = e1 := Equiv.swap_apply_left e0 e1
        rw [hσ0, hcol01 i]
      · by_cases hj1 : j = e1
        · subst hj1
          have hσ1 : σ e1 = e0 := Equiv.swap_apply_right e0 e1
          rw [hσ1, hcol01 i, star_star]
        · have hj2 : 2 ≤ j.val := by
            have hne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            omega
          have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj1
          rw [hσj, Complex.star_def, Complex.conj_eq_iff_im.mpr (hcol_real i j hj2)]
    · intro k _ hk
      simp [hP_apply, hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hP2 : P * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [hP_apply, ↓reduceIte, mul_one, hσ_invol]
    · intro k _ hk
      simp [hP_apply, hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hDP : P * diagonal (fun i => star (μ i)) * P = diagonal μ := by
    ext i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [hP_apply, ↓reduceIte, mul_one, Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [hσ_invol, ↓reduceIte, one_mul, diagonal_apply_eq]
        by_cases hj0 : i = e0
        · subst hj0
          have hσ0 : σ e0 = e1 := Equiv.swap_apply_left e0 e1
          rw [hσ0, hμ01, star_star]
        · by_cases hj1 : i = e1
          · subst hj1
            have hσ1 : σ e1 = e0 := Equiv.swap_apply_right e0 e1
            rw [hσ1, hμ01]
          · have hi2 : 2 ≤ i.val := by
              have hne0 : i.val ≠ 0 := fun h => hj0 (Fin.ext h)
              have hne1 : i.val ≠ 1 := fun h => hj1 (Fin.ext h)
              omega
            have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hj0 hj1
            rw [hσi, Complex.star_def, Complex.conj_eq_iff_im.mpr (hμ_real i hi2)]
      · simp only [hσ_invol, hij, ↓reduceIte, zero_mul, diagonal_apply_ne _ hij]
    · intro k _ hk
      simp [hP_apply, hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hconj := conjMatrix_synthesizedAdjacency_eq Q P μ hQ hQP hP2 hDP
  intro i j
  have hij := congrFun (congrFun hconj i) j
  rw [conjMatrix_apply, Complex.star_def] at hij
  exact Complex.conj_eq_iff_im.mp hij

end Papers.arxiv_2410_19857
