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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.ODE.Gronwall
public import Papers.arxiv_2410_19857.Defs
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Closed-Loop Error Dynamics, Co-evolution, and Global Existence (`arXiv:2410.19857v2`)

This module formalizes the closed-loop control architecture, error dynamics, ideal and
neuromodulation-inspired (Hebbian) integral controllers, Lyapunov/Grönwall bounds, the
co-evolutionary single-node controller implementation of Sections 2 and 3 (`main.tex`, lines
144–304, 452–466, 689–742), and global ODE existence via Picard–Lindelöf of *Co-evolutionary
control of a class of coupled mixed-feedback systems* (`arXiv:2410.19857v2`):

1. **General closed-loop and error dynamics (`\eqref{Eq:ClosedLoop_General}`, `\eqref{eq:error}`)**:
   - Reference network $(\alpha_r, \beta_r, A_r)$ and plant network $(\alpha_p, \beta_p, A_p)$ with
     additive control input $u_i$ inside the plant sigmoid, error coordinates $e_{X_i} = X_i - x_i$,
     $e_{Y_i} = Y_i - y_i$, and reduction of closed-loop solutions to error dynamics.
2. **Forcing term `\eqref{eq:Fi}`, ideal controller `\eqref{Eq:ClosedLoop_Ideal}`, and Hebbian
   controller `\eqref{eq:u_hebbian}`**:
   - Exact algebraic decomposition of the reference-minus-plant sigmoid argument difference into
     $F_i - u_i$, exact cancellation to the globally exponentially stable linear error system
     `\eqref{eq:error0}` when $u_i = F_i$, integral ideal law $\dot{u}_i = k_i(F_i - u_i)$, and
     leaky Hebbian law $\dot{u}_i = \tau(-\lambda u_i + k e_{X_i})$.
3. **Lyapunov, Grönwall, and uniform oscillator bounds**:
   - Weighted energy $V_i(e_{X_i}, e_{Y_i}) = \frac{1}{2} e_{X_i}^2 + \frac{1}{2\varepsilon}
     e_{Y_i}^2$, exponential decay of `\eqref{eq:error0}`, perturbed error bound
     `forcedError_lyapunov_bound`, automatic uniform oscillator bounds `oscillator_uniform_bound`,
     and exponential tracking bound `adaptiveCoupling_error_bound`.
4. **Co-evolutionary network implementation (`\eqref{eq:oneC}`–`\eqref{eq:ai2}`)**:
   - Single isolated controller node $(x_c, y_c)$ with multiplicative coupling $a_i x_c$,
     piecewise sliding-mode target coupling $a_i^*$ of `\eqref{eq:ai}` with uniform bound
     $|a_i^*| \le m / \delta$, ideal and Hebbian adaptation laws, reduction to
     `\eqref{eq:controlfull}` at $x_c = 1$, and exact sign-reversal verification for printed
     Equation `\eqref{eq:ai2}`.
5. **Global ODE existence (Picard–Lindelöf)**:
   - Global existence on all of $\mathbb{R}$ from arbitrary initial data at $t_0 \in \mathbb{R}$
     for the static network `\eqref{Eq:StaticNetwork}` (`exists_isStaticNetworkSolution`), the
     ideal closed-loop system (`exists_isIdealClosedLoopSolution`), and the Hebbian closed-loop
     system (`exists_isHebbianClosedLoopSolution`) under a global $L$-Lipschitz activation $S$.

## Main declarations

* `closedLoopPlantInput`, `closedLoopPlantFastRHS`, `IsClosedLoopControlSolution`, `errorCoord`,
  `errorFastRHS`, `errorSlowRHS`, `IsErrorControlSolution`,
  `isErrorControlSolution_of_isClosedLoopControlSolution` — closed-loop and error dynamics.
* `forcingTerm`, `staticFastInput_ref_sub_plant_eq_forcingTerm`,
  `sigmoidArgDiff_eq_forcingTerm_sub`, `errorFastRHS_eq_linear_of_idealControl`,
  `adaptiveCouplingRHS`, `IsIdealClosedLoopSolution`,
  `hebbianControllerRHS`, `IsHebbianErrorSolution`, `IsHebbianClosedLoopSolution` — forcing term
  and ideal/Hebbian controllers.
* `errorLyapunov`, `linearError_exponential_decay`, `forcedError_lyapunov_bound`,
  `oscStateBound`, `oscSlowBound`, `oscDerivBound`, `oscillator_uniform_bound`,
  `adaptiveCoupling_error_bound` — Lyapunov, Grönwall, and oscillator bounds.
* `coevControllerFastRHS`, `coevControllerSlowRHS`, `coevPlantInput`, `coevPlantFastRHS`,
  `IsCoevClosedLoopSolution`, `coevTargetCoupling`, `coevIdealLaw`, `coevHebbianLaw`,
  `coevIdeal_xc_eq_one_reduces_to_ideal`, `coevHebbian_direct_subst_identity`,
  `coevHebbian_eq_ai2_sign_mismatch` — Section 3 co-evolutionary implementation.
* `exists_isStaticNetworkSolution`, `exists_isClosedLoopControlSolution`,
  `exists_isMismatchedIdealClosedLoopSolution`, `exists_isIdealClosedLoopSolution`,
  `exists_isHebbianClosedLoopSolution` — global ODE existence via Picard–Lindelöf.
-/

@[expose] public section

namespace Papers.arxiv_2410_19857

open Matrix Filter Topology BigOperators Set

/-! ## Closed-Loop and Error Dynamics (`Eq:ClosedLoop_General`, `eq:error`) -/

/-- Affine input $\alpha_p x_i + \beta_p \sum_{j=1}^N (A_p)_{ij} x_j + u_i$ to the plant sigmoid
in `\eqref{Eq:ClosedLoop_General}`. -/
def closedLoopPlantInput {N : ℕ} (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x u : Fin N → ℝ) (i : Fin N) : ℝ :=
  staticFastInput α_p β_p A_p x i + u i

theorem closedLoopPlantInput_def {N : ℕ} (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x u : Fin N → ℝ) (i : Fin N) :
    closedLoopPlantInput α_p β_p A_p x u i = staticFastInput α_p β_p A_p x i + u i :=
  rfl

/-- Right-hand side $-x_i - y_i + S(\alpha_p x_i + \beta_p \sum_j (A_p)_{ij} x_j + u_i)$ of the
controlled plant fast dynamics in `\eqref{Eq:ClosedLoop_General}`. -/
def closedLoopPlantFastRHS {N : ℕ} (S : ℝ → ℝ) (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x y u : Fin N → ℝ) (i : Fin N) : ℝ :=
  -x i - y i + S (closedLoopPlantInput α_p β_p A_p x u i)

theorem closedLoopPlantFastRHS_def {N : ℕ} (S : ℝ → ℝ) (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x y u : Fin N → ℝ) (i : Fin N) :
    closedLoopPlantFastRHS S α_p β_p A_p x y u i =
      -x i - y i + S (closedLoopPlantInput α_p β_p A_p x u i) :=
  rfl

/-- Trajectory predicate for the general closed-loop control system `\eqref{Eq:ClosedLoop_General}`
with reference $(\alpha_r, \beta_r, A_r)$, plant $(\alpha_p, \beta_p, A_p)$, and additive control
input $u(t)$. -/
def IsClosedLoopControlSolution {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p ε : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (u x y X Y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, ∀ i : Fin N,
    HasDerivAt (fun s => X s i) (staticFastRHS S α_r β_r A_r (X t) (Y t) i) t ∧
    HasDerivAt (fun s => Y s i) (staticSlowRHS ε (X t) (Y t) i) t ∧
    HasDerivAt (fun s => x s i)
      (closedLoopPlantFastRHS S α_p β_p A_p (x t) (y t) (u t) i) t ∧
    HasDerivAt (fun s => y s i) (staticSlowRHS ε (x t) (y t) i) t

/-- Node-wise error coordinate $e_i := X_i - x_i$. -/
def errorCoord {N : ℕ} (X x : Fin N → ℝ) (i : Fin N) : ℝ :=
  X i - x i

@[simp]
theorem errorCoord_apply {N : ℕ} (X x : Fin N → ℝ) (i : Fin N) :
    errorCoord X x i = X i - x i :=
  rfl

/-- Right-hand side of the fast error equation in `\eqref{eq:error}`:
$-e_{X_i} - e_{Y_i} + S(\alpha_r X_i + \beta_r \sum_j (A_r)_{ij} X_j)
- S(\alpha_p x_i + \beta_p \sum_j (A_p)_{ij} x_j + u_i)$. -/
def errorFastRHS {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x u e_X e_Y : Fin N → ℝ) (i : Fin N) : ℝ :=
  -e_X i - e_Y i + S (staticFastInput α_r β_r A_r X i) -
    S (closedLoopPlantInput α_p β_p A_p x u i)

theorem errorFastRHS_def {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x u e_X e_Y : Fin N → ℝ) (i : Fin N) :
    errorFastRHS S α_r α_p β_r β_p A_p A_r X x u e_X e_Y i =
      -e_X i - e_Y i + S (staticFastInput α_r β_r A_r X i) -
        S (closedLoopPlantInput α_p β_p A_p x u i) :=
  rfl

/-- Right-hand side $\varepsilon (e_{X_i} - e_{Y_i})$ of the slow error equation in
`\eqref{eq:error}`. -/
def errorSlowRHS {N : ℕ} (ε : ℝ) (e_X e_Y : Fin N → ℝ) (i : Fin N) : ℝ :=
  ε * (e_X i - e_Y i)

theorem errorSlowRHS_def {N : ℕ} (ε : ℝ) (e_X e_Y : Fin N → ℝ) (i : Fin N) :
    errorSlowRHS ε e_X e_Y i = ε * (e_X i - e_Y i) :=
  rfl

/-- Trajectory predicate for the general error dynamics `\eqref{eq:error}`. -/
def IsErrorControlSolution {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p ε : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x u e_X e_Y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, ∀ i : Fin N,
    HasDerivAt (fun s => e_X s i)
      (errorFastRHS S α_r α_p β_r β_p A_p A_r (X t) (x t) (u t) (e_X t) (e_Y t) i) t ∧
    HasDerivAt (fun s => e_Y s i) (errorSlowRHS ε (e_X t) (e_Y t) i) t

/-- Every solution of the closed-loop system `\eqref{Eq:ClosedLoop_General}` induces a solution of
the error dynamics `\eqref{eq:error}` in coordinates $e_X = X - x$, $e_Y = Y - y$. -/
theorem isErrorControlSolution_of_isClosedLoopControlSolution {N : ℕ}
    (S : ℝ → ℝ) (α_r α_p β_r β_p ε : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (u x y X Y : ℝ → Fin N → ℝ) (U : Set ℝ)
    (hsol : IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y U) :
    IsErrorControlSolution S α_r α_p β_r β_p ε A_p A_r X x u
      (fun t => errorCoord (X t) (x t)) (fun t => errorCoord (Y t) (y t)) U := by
  intro t ht i
  rcases hsol t ht i with ⟨hXi, hYi, hxi, hyi⟩
  refine ⟨?_, ?_⟩
  · exact (hXi.sub hxi).congr_deriv (by
      simp only [errorFastRHS, staticFastRHS_def, closedLoopPlantFastRHS, errorCoord]
      ring)
  · exact (hYi.sub hyi).congr_deriv (by
      simp only [errorSlowRHS, staticSlowRHS_def, errorCoord]
      ring)

/-! ## Forcing Term (`eq:Fi`), Ideal Controller, and Hebbian Controller (`eq:u_hebbian`) -/

/-- Forcing expression $F_i$ of `\eqref{eq:Fi}`:
$$
F_i = \alpha_r e_{X_i} + (\alpha_r - \alpha_p) x_i +
  \sum_{j=1}^N \left(\beta_r (A_r)_{ij} e_{X_j} +
    (\beta_r (A_r)_{ij} - \beta_p (A_p)_{ij}) x_j\right).
$$ -/
def forcingTerm {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (x e_X : Fin N → ℝ) (i : Fin N) : ℝ :=
  α_r * e_X i + (α_r - α_p) * x i +
    ∑ j : Fin N, (β_r * A_r i j * e_X j + (β_r * A_r i j - β_p * A_p i j) * x j)

theorem forcingTerm_def {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (x e_X : Fin N → ℝ) (i : Fin N) :
    forcingTerm α_r α_p β_r β_p A_p A_r x e_X i =
      α_r * e_X i + (α_r - α_p) * x i +
        ∑ j : Fin N, (β_r * A_r i j * e_X j + (β_r * A_r i j - β_p * A_p i j) * x j) :=
  rfl

/-- Exact algebraic decomposition of the reference-minus-plant sigmoid input difference into
`forcingTerm`. -/
theorem staticFastInput_ref_sub_plant_eq_forcingTerm {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x : Fin N → ℝ) (i : Fin N) :
    staticFastInput α_r β_r A_r X i - staticFastInput α_p β_p A_p x i =
      forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i := by
  simp only [staticFastInput_def, forcingTerm, errorCoord, Finset.mul_sum]
  have hsum :
      (∑ j : Fin N, β_r * (A_r i j * X j)) - (∑ j : Fin N, β_p * (A_p i j * x j)) =
        ∑ j : Fin N, (β_r * A_r i j * (X j - x j) + (β_r * A_r i j - β_p * A_p i j) * x j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- Discrepancy between the reference and closed-loop plant sigmoid inputs equals $F_i - u_i$. -/
theorem sigmoidArgDiff_eq_forcingTerm_sub {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x u : Fin N → ℝ) (i : Fin N) :
    staticFastInput α_r β_r A_r X i - closedLoopPlantInput α_p β_p A_p x u i =
      forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i - u i := by
  rw [closedLoopPlantInput, ← sub_sub, staticFastInput_ref_sub_plant_eq_forcingTerm]

/-- **Exact nonlinearity elimination (`\eqref{eq:controlfull}` → `\eqref{eq:error0}`)**: whenever
$u_i = F_i$, the sigmoidal terms in `\eqref{eq:error}` cancel identically and the fast error
equation reduces to $\dot{e}_{X_i} = -e_{X_i} - e_{Y_i}$. -/
theorem errorFastRHS_eq_linear_of_idealControl {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x u e_Y : Fin N → ℝ) (i : Fin N)
    (hcond : u i = forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i) :
    errorFastRHS S α_r α_p β_r β_p A_p A_r X x u (errorCoord X x) e_Y i =
      -errorCoord X x i - e_Y i := by
  have harg : staticFastInput α_r β_r A_r X i = closedLoopPlantInput α_p β_p A_p x u i := by
    have hdiff := sigmoidArgDiff_eq_forcingTerm_sub α_r α_p β_r β_p A_p A_r X x u i
    linarith
  simp [errorFastRHS, harg]

/-- First-order integral tracking right-hand side $k_i (\mathrm{target} - \mathrm{state})$. -/
def adaptiveCouplingRHS (k_i target state : ℝ) : ℝ :=
  k_i * (target - state)

theorem adaptiveCouplingRHS_def (k_i target state : ℝ) :
    adaptiveCouplingRHS k_i target state = k_i * (target - state) :=
  rfl

/-- Trajectory predicate for the integral ideal closed-loop system `\eqref{Eq:ClosedLoop_Ideal}`:
general closed-loop dynamics together with $\dot{u}_i = k_i (F_i - u_i)$. -/
def IsIdealClosedLoopSolution {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p ε : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ)
    (u x y X Y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y U ∧
  ∀ t ∈ U, ∀ i : Fin N,
    HasDerivAt (fun s => u s i)
      (adaptiveCouplingRHS (k i)
        (forcingTerm α_r α_p β_r β_p A_p A_r (x t) (errorCoord (X t) (x t)) i) (u t i)) t

/-- Right-hand side $\tau (-\lambda u_i + k e_{X_i})$ of the neuromodulation-inspired (Hebbian)
integral controller `\eqref{eq:u_hebbian}`. -/
def hebbianControllerRHS (τ lam k e_Xi u_i : ℝ) : ℝ :=
  τ * (-lam * u_i + k * e_Xi)

theorem hebbianControllerRHS_def (τ lam k e_Xi u_i : ℝ) :
    hebbianControllerRHS τ lam k e_Xi u_i = τ * (-lam * u_i + k * e_Xi) :=
  rfl

/-- Trajectory predicate for the coupled Hebbian error-controller system `\eqref{eq:errorr}` +
`\eqref{eq:u_hebbian}`. -/
def IsHebbianErrorSolution {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p ε τ lam k : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x u e_X e_Y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  IsErrorControlSolution S α_r α_p β_r β_p ε A_p A_r X x u e_X e_Y U ∧
  ∀ t ∈ U, ∀ i : Fin N,
    HasDerivAt (fun s => u s i) (hebbianControllerRHS τ lam k (e_X t i) (u t i)) t

/-- Trajectory predicate for the full Hebbian closed-loop system `\eqref{Eq:ClosedLoop_General}` +
`\eqref{eq:u_hebbian}`. -/
def IsHebbianClosedLoopSolution {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p ε τ lam k : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (u x y X Y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y U ∧
  ∀ t ∈ U, ∀ i : Fin N,
    HasDerivAt (fun s => u s i)
      (hebbianControllerRHS τ lam k (errorCoord (X t) (x t) i) (u t i)) t

/-- Every solution of the Hebbian closed-loop system induces a solution of the Hebbian error
system. -/
theorem isHebbianErrorSolution_of_closedLoop {N : ℕ}
    (S : ℝ → ℝ) (α_r α_p β_r β_p ε τ lam k : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (u x y X Y : ℝ → Fin N → ℝ) (U : Set ℝ)
    (hsol : IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε τ lam k A_p A_r u x y X Y U) :
    IsHebbianErrorSolution S α_r α_p β_r β_p ε τ lam k A_p A_r X x u
      (fun t => errorCoord (X t) (x t)) (fun t => errorCoord (Y t) (y t)) U :=
  ⟨isErrorControlSolution_of_isClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r
      u x y X Y U hsol.1, hsol.2⟩

/-! ## Lyapunov, Grönwall, and Uniform Oscillator Bounds -/

/-- Weighted quadratic Lyapunov function
$V(e_X, e_Y) = \frac{1}{2} e_X^2 + \frac{1}{2\varepsilon} e_Y^2$. -/
noncomputable def errorLyapunov (ε e_Xi e_Yi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * e_Xi ^ 2 + (1 / (2 * ε)) * e_Yi ^ 2

theorem errorLyapunov_def (ε e_Xi e_Yi : ℝ) :
    errorLyapunov ε e_Xi e_Yi = (1 / 2 : ℝ) * e_Xi ^ 2 + (1 / (2 * ε)) * e_Yi ^ 2 :=
  rfl

theorem errorLyapunov_nonneg {ε : ℝ} (hε : 0 < ε) (e_Xi e_Yi : ℝ) :
    0 ≤ errorLyapunov ε e_Xi e_Yi := by
  unfold errorLyapunov
  positivity

theorem sq_le_two_mul_errorLyapunov {ε : ℝ} (hε : 0 < ε) (e_Xi e_Yi : ℝ) :
    e_Xi ^ 2 ≤ 2 * errorLyapunov ε e_Xi e_Yi := by
  unfold errorLyapunov
  have h2 : 0 ≤ (1 / (2 * ε)) * e_Yi ^ 2 := by positivity
  linarith

theorem sq_le_two_mul_eps_mul_errorLyapunov {ε : ℝ} (hε : 0 < ε) (e_Xi e_Yi : ℝ) :
    e_Yi ^ 2 ≤ 2 * ε * errorLyapunov ε e_Xi e_Yi := by
  unfold errorLyapunov
  have h1 : 0 ≤ ε * e_Xi ^ 2 := by positivity
  have h2 : 2 * ε * ((1 / (2 * ε)) * e_Yi ^ 2) = e_Yi ^ 2 := by
    field_simp [hε.ne']
  linarith

/-- Time derivative of `errorLyapunov ε (e_X t) (e_Y t)` along
$\dot{e}_X = -e_X - e_Y + d$, $\dot{e}_Y = \varepsilon (e_X - e_Y)$. -/
theorem hasDerivAt_errorLyapunov {ε : ℝ} (hε : ε ≠ 0)
    {e_X e_Y d : ℝ → ℝ} {t : ℝ}
    (heX : HasDerivAt e_X (-e_X t - e_Y t + d t) t)
    (heY : HasDerivAt e_Y (ε * (e_X t - e_Y t)) t) :
    HasDerivAt (fun s => errorLyapunov ε (e_X s) (e_Y s))
      (-e_X t ^ 2 - e_Y t ^ 2 + e_X t * d t) t := by
  unfold errorLyapunov
  have h1 : HasDerivAt (fun s => (1 / 2 : ℝ) * e_X s ^ 2)
      (e_X t * (-e_X t - e_Y t + d t)) t := by
    have hsq : (fun s => (1 / 2 : ℝ) * e_X s ^ 2) = fun s => (1 / 2 : ℝ) * (e_X s * e_X s) := by
      ext s; ring
    rw [hsq]
    exact ((heX.mul heX).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => (1 / (2 * ε)) * e_Y s ^ 2)
      (e_Y t * (e_X t - e_Y t)) t := by
    have hsq : (fun s => (1 / (2 * ε)) * e_Y s ^ 2) =
        fun s => (1 / (2 * ε)) * (e_Y s * e_Y s) := by
      ext s; ring
    rw [hsq]
    exact ((heY.mul heY).const_mul (1 / (2 * ε))).congr_deriv (by field_simp [hε]; ring)
  exact (h1.add h2).congr_deriv (by ring)

/-- **Global exponential stability of the linear error system `\eqref{eq:error0}`**: every solution
of $\dot{e}_X = -e_X - e_Y$, $\dot{e}_Y = \varepsilon (e_X - e_Y)$ with $\varepsilon > 0$ decays
exponentially at rate $2 \min(1, \varepsilon)$. -/
theorem linearError_exponential_decay {ε t₀ : ℝ} (hε : 0 < ε)
    {e_X e_Y : ℝ → ℝ}
    (heX : ∀ s ∈ Ici t₀, HasDerivAt e_X (-e_X s - e_Y s) s)
    (heY : ∀ s ∈ Ici t₀, HasDerivAt e_Y (ε * (e_X s - e_Y s)) s)
    {t : ℝ} (ht : t₀ ≤ t) :
    errorLyapunov ε (e_X t) (e_Y t) ≤
      errorLyapunov ε (e_X t₀) (e_Y t₀) *
        Real.exp (-(2 * min 1 ε * (t - t₀))) ∧
    e_X t ^ 2 ≤
      2 * errorLyapunov ε (e_X t₀) (e_Y t₀) *
        Real.exp (-(2 * min 1 ε * (t - t₀))) := by
  have hVderiv : ∀ s ∈ Ici t₀,
      HasDerivAt (fun u => errorLyapunov ε (e_X u) (e_Y u)) (-e_X s ^ 2 - e_Y s ^ 2) s := by
    intro s hs
    have hX0 : HasDerivAt e_X (-e_X s - e_Y s + (fun _ : ℝ => (0 : ℝ)) s) s := by
      simpa using heX s hs
    simpa using hasDerivAt_errorLyapunov (d := fun _ => 0) hε.ne' hX0 (heY s hs)
  have hVle : ∀ s ∈ Ici t₀,
      -e_X s ^ 2 - e_Y s ^ 2 ≤ -(2 * min 1 ε) * errorLyapunov ε (e_X s) (e_Y s) := by
    intro s _
    unfold errorLyapunov
    have hm1 : min 1 ε ≤ 1 := min_le_left 1 ε
    have hm2 : min 1 ε ≤ ε := min_le_right 1 ε
    have hterm1 : min 1 ε * e_X s ^ 2 ≤ e_X s ^ 2 := by
      nlinarith [sq_nonneg (e_X s)]
    have hterm2 : (min 1 ε / ε) * e_Y s ^ 2 ≤ e_Y s ^ 2 := by
      have hdiv : min 1 ε / ε ≤ 1 := (div_le_one hε).mpr hm2
      nlinarith [sq_nonneg (e_Y s)]
    have hrew : -(2 * min 1 ε) * (1 / 2 * e_X s ^ 2 + 1 / (2 * ε) * e_Y s ^ 2) =
        -(min 1 ε * e_X s ^ 2 + (min 1 ε / ε) * e_Y s ^ 2) := by
      field_simp [hε.ne']
    linarith
  have hdecay := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hVderiv hVle ht
  refine ⟨hdecay, ?_⟩
  have hsq := sq_le_two_mul_errorLyapunov hε (e_X t) (e_Y t)
  linarith

/-- **Lyapunov bound for the perturbed linear error system**: if $\dot{e}_X = -e_X - e_Y + d$,
$\dot{e}_Y = \varepsilon (e_X - e_Y)$ with $\varepsilon > 0$ and $|d(s)| \le D$ on $[t_0, \infty)$,
then with $\mu = \min(1, 2\varepsilon) > 0$,
$$
V(t) \le V(t_0) e^{-\mu (t - t_0)} + \frac{D^2}{2\mu} (1 - e^{-\mu (t - t_0)}) \quad \text{and}
\quad e_X(t)^2 \le 2 V(t_0) e^{-\mu (t - t_0)} + \frac{D^2}{\mu}.
$$ -/
theorem forcedError_lyapunov_bound {ε D t₀ : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    {e_X e_Y d : ℝ → ℝ}
    (heX : ∀ s ∈ Ici t₀, HasDerivAt e_X (-e_X s - e_Y s + d s) s)
    (heY : ∀ s ∈ Ici t₀, HasDerivAt e_Y (ε * (e_X s - e_Y s)) s)
    (hd : ∀ s ∈ Ici t₀, |d s| ≤ D)
    {t : ℝ} (ht : t₀ ≤ t) :
    let μ := min 1 (2 * ε)
    errorLyapunov ε (e_X t) (e_Y t) ≤
      errorLyapunov ε (e_X t₀) (e_Y t₀) * Real.exp (-(μ * (t - t₀))) +
        (D ^ 2 / (2 * μ)) * (1 - Real.exp (-(μ * (t - t₀)))) ∧
    e_X t ^ 2 ≤
      2 * errorLyapunov ε (e_X t₀) (e_Y t₀) * Real.exp (-(μ * (t - t₀))) +
        D ^ 2 / μ := by
  intro μ
  have hμ : 0 < μ := lt_min zero_lt_one (by positivity)
  let g : ℝ → ℝ := fun s => errorLyapunov ε (e_X s) (e_Y s) - D ^ 2 / (2 * μ)
  have hg_deriv : ∀ s ∈ Ici t₀,
      HasDerivAt g (-e_X s ^ 2 - e_Y s ^ 2 + e_X s * d s) s := by
    intro s hs
    exact (hasDerivAt_errorLyapunov hε.ne' (heX s hs) (heY s hs)).sub_const (D ^ 2 / (2 * μ))
  have hg_le : ∀ s ∈ Ici t₀,
      -e_X s ^ 2 - e_Y s ^ 2 + e_X s * d s ≤ -μ * g s := by
    intro s hs
    have hyoung : e_X s * d s ≤ (1 / 2 : ℝ) * e_X s ^ 2 + (1 / 2 : ℝ) * d s ^ 2 := by
      have hsq : 0 ≤ (e_X s - d s) ^ 2 := sq_nonneg (e_X s - d s)
      linarith
    have hd_sq : d s ^ 2 ≤ D ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hD]; exact hd s hs)
    have hm1 : μ ≤ 1 := min_le_left 1 (2 * ε)
    have hm2 : μ ≤ 2 * ε := min_le_right 1 (2 * ε)
    have hV1 : μ * ((1 / 2 : ℝ) * e_X s ^ 2) ≤ (1 / 2 : ℝ) * e_X s ^ 2 := by
      nlinarith [sq_nonneg (e_X s)]
    have hV2 : μ * ((1 / (2 * ε)) * e_Y s ^ 2) ≤ e_Y s ^ 2 := by
      have hdiv : μ / (2 * ε) ≤ 1 := (div_le_one (by positivity)).mpr hm2
      have hrew : μ * ((1 / (2 * ε)) * e_Y s ^ 2) = (μ / (2 * ε)) * e_Y s ^ 2 := by ring
      rw [hrew]
      nlinarith [sq_nonneg (e_Y s)]
    have hrew : -μ * g s =
        -μ * ((1 / 2 : ℝ) * e_X s ^ 2 + (1 / (2 * ε)) * e_Y s ^ 2) + (1 / 2 : ℝ) * D ^ 2 := by
      dsimp [g]
      rw [errorLyapunov_def]
      field_simp [hμ.ne']
      ring
    linarith
  have h1 := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hg_deriv hg_le ht
  dsimp [g] at h1
  have hVbound : errorLyapunov ε (e_X t) (e_Y t) ≤
      errorLyapunov ε (e_X t₀) (e_Y t₀) * Real.exp (-(μ * (t - t₀))) +
        (D ^ 2 / (2 * μ)) * (1 - Real.exp (-(μ * (t - t₀)))) := by
    linarith
  refine ⟨hVbound, ?_⟩
  have hsq := sq_le_two_mul_errorLyapunov hε (e_X t) (e_Y t)
  have hexp_nn : 0 ≤ (D ^ 2 / μ) * Real.exp (-(μ * (t - t₀))) := by positivity
  have h2 : 2 * ((D ^ 2 / (2 * μ)) * (1 - Real.exp (-(μ * (t - t₀))))) =
      D ^ 2 / μ - (D ^ 2 / μ) * Real.exp (-(μ * (t - t₀))) := by
    field_simp [hμ.ne']
  linarith

/-- Uniform fast-variable bound for a mixed-feedback oscillator under $|d| \le S_{\max}$ and
initial data $|u(t_0)|, |v(t_0)| \le R_0$. -/
noncomputable def oscStateBound (ε S_max R₀ : ℝ) : ℝ :=
  Real.sqrt (R₀ ^ 2 * (1 + 1 / ε) + S_max ^ 2 / min 1 (2 * ε))

/-- Uniform slow-variable bound for a mixed-feedback oscillator under $|d| \le S_{\max}$ and
initial data $|u(t_0)|, |v(t_0)| \le R_0$. -/
noncomputable def oscSlowBound (ε S_max R₀ : ℝ) : ℝ :=
  Real.sqrt (R₀ ^ 2 * (ε + 1) + ε * S_max ^ 2 / min 1 (2 * ε))

/-- Uniform fast-derivative bound $|\dot{u}(t)| \le |u(t)| + |v(t)| + S_{\max}$. -/
noncomputable def oscDerivBound (ε S_max R₀ : ℝ) : ℝ :=
  oscStateBound ε S_max R₀ + oscSlowBound ε S_max R₀ + S_max

theorem oscStateBound_nonneg (ε S_max R₀ : ℝ) : 0 ≤ oscStateBound ε S_max R₀ :=
  Real.sqrt_nonneg _

theorem oscSlowBound_nonneg (ε S_max R₀ : ℝ) : 0 ≤ oscSlowBound ε S_max R₀ :=
  Real.sqrt_nonneg _

theorem oscDerivBound_nonneg {S_max : ℝ} (hS : 0 ≤ S_max) (ε R₀ : ℝ) :
    0 ≤ oscDerivBound ε S_max R₀ := by
  unfold oscDerivBound
  linarith [oscStateBound_nonneg ε S_max R₀, oscSlowBound_nonneg ε S_max R₀]

/-- **Automatic uniform oscillator boundedness**: any mixed-feedback oscillator $(u, v)$ solving
$\dot{u} = -u - v + d(t)$, $\dot{v} = \varepsilon (u - v)$ with $|d(t)| \le S_{\max}$ on
$[t_0, \infty)$ and $|u(t_0)|, |v(t_0)| \le R_0$ satisfies uniform state and derivative bounds. -/
theorem oscillator_uniform_bound {ε S_max R₀ t₀ : ℝ}
    (hε : 0 < ε) (hS : 0 ≤ S_max) (hR : 0 ≤ R₀)
    {u v d : ℝ → ℝ}
    (hu₀ : |u t₀| ≤ R₀) (hv₀ : |v t₀| ≤ R₀)
    (hu : ∀ s ∈ Ici t₀, HasDerivAt u (-u s - v s + d s) s)
    (hv : ∀ s ∈ Ici t₀, HasDerivAt v (ε * (u s - v s)) s)
    (hd : ∀ s ∈ Ici t₀, |d s| ≤ S_max)
    {t : ℝ} (ht : t₀ ≤ t) :
    |u t| ≤ oscStateBound ε S_max R₀ ∧
    |v t| ≤ oscSlowBound ε S_max R₀ ∧
    |-u t - v t + d t| ≤ oscDerivBound ε S_max R₀ := by
  set μ := min 1 (2 * ε)
  have hμ : 0 < μ := lt_min zero_lt_one (by positivity)
  have hlyap := (forcedError_lyapunov_bound hε hS hu hv hd ht).1
  have hexp_pos : 0 < Real.exp (-(μ * (t - t₀))) := Real.exp_pos _
  have hexp_le_one : Real.exp (-(μ * (t - t₀))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hμ, ht]
  have hV₀_nn : 0 ≤ errorLyapunov ε (u t₀) (v t₀) := errorLyapunov_nonneg hε _ _
  have hV_le : errorLyapunov ε (u t) (v t) ≤
      errorLyapunov ε (u t₀) (v t₀) + S_max ^ 2 / (2 * μ) := by
    have h1 : errorLyapunov ε (u t₀) (v t₀) * Real.exp (-(μ * (t - t₀))) ≤
        errorLyapunov ε (u t₀) (v t₀) := by nlinarith
    have h2 : (S_max ^ 2 / (2 * μ)) * (1 - Real.exp (-(μ * (t - t₀)))) ≤
        S_max ^ 2 / (2 * μ) := by
      have hnn : 0 ≤ S_max ^ 2 / (2 * μ) := by positivity
      nlinarith
    linarith
  have hu₀_sq : u t₀ ^ 2 ≤ R₀ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hu₀)
  have hv₀_sq : v t₀ ^ 2 ≤ R₀ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hv₀)
  have h2V₀ : 2 * errorLyapunov ε (u t₀) (v t₀) ≤ R₀ ^ 2 * (1 + 1 / ε) := by
    rw [errorLyapunov_def]
    have hrew : 2 * ((1 / 2 : ℝ) * u t₀ ^ 2 + (1 / (2 * ε)) * v t₀ ^ 2) =
        u t₀ ^ 2 + v t₀ ^ 2 * (1 / ε) := by field_simp [hε.ne']
    rw [hrew]
    have hdiv : 0 ≤ 1 / ε := by positivity
    nlinarith
  have hu_sq : u t ^ 2 ≤ R₀ ^ 2 * (1 + 1 / ε) + S_max ^ 2 / μ := by
    have hsq := sq_le_two_mul_errorLyapunov hε (u t) (v t)
    have hrew : 2 * (S_max ^ 2 / (2 * μ)) = S_max ^ 2 / μ := by ring
    linarith
  have hu_bd : |u t| ≤ oscStateBound ε S_max R₀ := by
    have hnn : 0 ≤ R₀ ^ 2 * (1 + 1 / ε) + S_max ^ 2 / μ := by positivity
    have hsq' : u t ^ 2 ≤ oscStateBound ε S_max R₀ ^ 2 := by
      rw [oscStateBound, Real.sq_sqrt hnn]
      exact hu_sq
    simpa only [abs_of_nonneg (oscStateBound_nonneg ε S_max R₀)] using sq_le_sq.mp hsq'
  have hv_sq : v t ^ 2 ≤ R₀ ^ 2 * (ε + 1) + ε * S_max ^ 2 / μ := by
    have hsq := sq_le_two_mul_eps_mul_errorLyapunov hε (u t) (v t)
    have h2εV₀ : 2 * ε * errorLyapunov ε (u t₀) (v t₀) ≤ R₀ ^ 2 * (ε + 1) := by
      rw [errorLyapunov_def]
      have hrew : 2 * ε * ((1 / 2 : ℝ) * u t₀ ^ 2 + (1 / (2 * ε)) * v t₀ ^ 2) =
          ε * u t₀ ^ 2 + v t₀ ^ 2 := by field_simp [hε.ne']
      rw [hrew]
      nlinarith
    have hrew : 2 * ε * (S_max ^ 2 / (2 * μ)) = ε * S_max ^ 2 / μ := by ring
    have hmul := mul_le_mul_of_nonneg_left hV_le (show 0 ≤ 2 * ε by positivity)
    linarith
  have hv_bd : |v t| ≤ oscSlowBound ε S_max R₀ := by
    have hnn : 0 ≤ R₀ ^ 2 * (ε + 1) + ε * S_max ^ 2 / μ := by positivity
    have hsq' : v t ^ 2 ≤ oscSlowBound ε S_max R₀ ^ 2 := by
      rw [oscSlowBound, Real.sq_sqrt hnn]
      exact hv_sq
    simpa only [abs_of_nonneg (oscSlowBound_nonneg ε S_max R₀)] using sq_le_sq.mp hsq'
  have hdt := hd t ht
  have hderiv_bd : |-u t - v t + d t| ≤ oscDerivBound ε S_max R₀ := by
    unfold oscDerivBound
    calc |-u t - v t + d t|
      _ ≤ |-u t - v t| + |d t| := abs_add_le _ _
      _ ≤ |-u t| + |v t| + |d t| := by linarith [abs_sub (-u t) (v t)]
      _ = |u t| + |v t| + |d t| := by rw [abs_neg]
      _ ≤ oscStateBound ε S_max R₀ + oscSlowBound ε S_max R₀ + S_max := by linarith
  exact ⟨hu_bd, hv_bd, hderiv_bd⟩

/-- **Exponential convergence of first-order integral tracking**: if $\dot{z}(t) = k_i(z^*(t) -
z(t))$ with $k_i > 0$ and $|\dot{z}^*(t)| \le M^*$ on $[t_0, \infty)$, then for all $t \ge t_0$:
$$
|z^*(t) - z(t)| \le |z^*(t_0) - z(t_0)| e^{-k_i (t - t_0)} +
  \frac{M^*}{k_i} (1 - e^{-k_i (t - t_0)}) \le |z^*(t_0) - z(t_0)| e^{-k_i (t - t_0)} +
  \frac{M^*}{k_i}.
$$ -/
theorem adaptiveCoupling_error_bound {k_i M_star t₀ : ℝ} (hk : 0 < k_i) (hM : 0 ≤ M_star)
    {a_star a_star' a_ic : ℝ → ℝ}
    (hstar : ∀ s ∈ Ici t₀, HasDerivAt a_star (a_star' s) s)
    (hstar_bd : ∀ s ∈ Ici t₀, |a_star' s| ≤ M_star)
    (ha : ∀ s ∈ Ici t₀, HasDerivAt a_ic (adaptiveCouplingRHS k_i (a_star s) (a_ic s)) s)
    {t : ℝ} (ht : t₀ ≤ t) :
    |a_star t - a_ic t| ≤
      |a_star t₀ - a_ic t₀| * Real.exp (-(k_i * (t - t₀))) +
        (M_star / k_i) * (1 - Real.exp (-(k_i * (t - t₀)))) ∧
    |a_star t - a_ic t| ≤
      |a_star t₀ - a_ic t₀| * Real.exp (-(k_i * (t - t₀))) + M_star / k_i := by
  let g_pos : ℝ → ℝ := fun s => (a_star s - a_ic s) - M_star / k_i
  let g_neg : ℝ → ℝ := fun s => -(a_star s - a_ic s) - M_star / k_i
  have hd_pos : ∀ s ∈ Ici t₀,
      HasDerivAt g_pos (a_star' s - k_i * (a_star s - a_ic s)) s := by
    intro s hs
    exact ((hstar s hs).sub (ha s hs)).sub_const (M_star / k_i)
  have hle_pos : ∀ s ∈ Ici t₀,
      a_star' s - k_i * (a_star s - a_ic s) ≤ -k_i * g_pos s := by
    intro s hs
    have hbd := (abs_le.mp (hstar_bd s hs)).2
    have hrew : -k_i * g_pos s = -k_i * (a_star s - a_ic s) + M_star := by
      dsimp [g_pos]
      field_simp [hk.ne']
      ring
    linarith
  have hd_neg : ∀ s ∈ Ici t₀,
      HasDerivAt g_neg (-(a_star' s - k_i * (a_star s - a_ic s))) s := by
    intro s hs
    exact (((hstar s hs).sub (ha s hs)).neg).sub_const (M_star / k_i)
  have hle_neg : ∀ s ∈ Ici t₀,
      -(a_star' s - k_i * (a_star s - a_ic s)) ≤ -k_i * g_neg s := by
    intro s hs
    have hbd := (abs_le.mp (hstar_bd s hs)).1
    have hrew : -k_i * g_neg s = k_i * (a_star s - a_ic s) + M_star := by
      dsimp [g_neg]
      field_simp [hk.ne']
      ring
    linarith
  have h1 := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd_pos hle_pos ht
  have h2 := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd_neg hle_neg ht
  dsimp [g_pos] at h1
  dsimp [g_neg] at h2
  have hexp_pos : 0 ≤ Real.exp (-(k_i * (t - t₀))) := (Real.exp_pos _).le
  have habs1 : (a_star t₀ - a_ic t₀) * Real.exp (-(k_i * (t - t₀))) ≤
      |a_star t₀ - a_ic t₀| * Real.exp (-(k_i * (t - t₀))) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hexp_pos
  have habs2 : -(a_star t₀ - a_ic t₀) * Real.exp (-(k_i * (t - t₀))) ≤
      |a_star t₀ - a_ic t₀| * Real.exp (-(k_i * (t - t₀))) :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) hexp_pos
  have htight : |a_star t - a_ic t| ≤
      |a_star t₀ - a_ic t₀| * Real.exp (-(k_i * (t - t₀))) +
        (M_star / k_i) * (1 - Real.exp (-(k_i * (t - t₀)))) := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  refine ⟨htight, htight.trans ?_⟩
  have hmk : 0 ≤ (M_star / k_i) * Real.exp (-(k_i * (t - t₀))) := by positivity
  linarith

/-! ## Section 3: Co-evolutionary Implementation (`eq:oneC`–`eq:ai2`) -/

/-- Fast vector field $-x_c - y_c + S(\alpha_c x_c)$ of the single controller node in
`\eqref{eq:oneC}`. -/
def coevControllerFastRHS (S : ℝ → ℝ) (α_c x_c y_c : ℝ) : ℝ :=
  -x_c - y_c + S (α_c * x_c)

theorem coevControllerFastRHS_def (S : ℝ → ℝ) (α_c x_c y_c : ℝ) :
    coevControllerFastRHS S α_c x_c y_c = -x_c - y_c + S (α_c * x_c) :=
  rfl

theorem coevControllerFastRHS_zero_of_apply_zero {S : ℝ → ℝ} (hS0 : S 0 = 0) (α_c : ℝ) :
    coevControllerFastRHS S α_c 0 0 = 0 := by
  simp [coevControllerFastRHS, hS0]

/-- Slow vector field $\varepsilon (x_c - y_c)$ of the single controller node in
`\eqref{eq:oneC}`. -/
def coevControllerSlowRHS (ε x_c y_c : ℝ) : ℝ :=
  ε * (x_c - y_c)

theorem coevControllerSlowRHS_def (ε x_c y_c : ℝ) :
    coevControllerSlowRHS ε x_c y_c = ε * (x_c - y_c) :=
  rfl

@[simp]
theorem coevControllerSlowRHS_zero (ε : ℝ) :
    coevControllerSlowRHS ε 0 0 = 0 := by
  simp [coevControllerSlowRHS]

/-- Affine input $\alpha_p x_i + \beta_p \sum_j (A_p)_{ij} x_j + a_i x_c$ to the plant sigmoid in
the co-evolutionary system `\eqref{eq:oneC}`. -/
def coevPlantInput {N : ℕ} (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x a : Fin N → ℝ) (x_c : ℝ) (i : Fin N) : ℝ :=
  staticFastInput α_p β_p A_p x i + a i * x_c

theorem coevPlantInput_def {N : ℕ} (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x a : Fin N → ℝ) (x_c : ℝ) (i : Fin N) :
    coevPlantInput α_p β_p A_p x a x_c i = staticFastInput α_p β_p A_p x i + a i * x_c :=
  rfl

/-- Fast vector field of the controlled plant in `\eqref{eq:oneC}`. -/
def coevPlantFastRHS {N : ℕ} (S : ℝ → ℝ) (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x y a : Fin N → ℝ) (x_c : ℝ) (i : Fin N) : ℝ :=
  -x i - y i + S (coevPlantInput α_p β_p A_p x a x_c i)

theorem coevPlantFastRHS_def {N : ℕ} (S : ℝ → ℝ) (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x y a : Fin N → ℝ) (x_c : ℝ) (i : Fin N) :
    coevPlantFastRHS S α_p β_p A_p x y a x_c i =
      -x i - y i + S (coevPlantInput α_p β_p A_p x a x_c i) :=
  rfl

/-- Trajectory predicate for the full co-evolutionary closed-loop system `\eqref{eq:oneC}` with
adaptation rate $\tau_c$ and edge-adaptation rule $g_i(a_i, x_c, y_c, x, y, e_X, e_Y)$. -/
def IsCoevClosedLoopSolution {N : ℕ} (S : ℝ → ℝ) (α_r α_p α_c β_r β_p ε τ_c : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → ℝ → ℝ → ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x y : ℝ → Fin N → ℝ) (x_c y_c : ℝ → ℝ) (a X Y : ℝ → Fin N → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U,
    HasDerivAt x_c (coevControllerFastRHS S α_c (x_c t) (y_c t)) t ∧
    HasDerivAt y_c (coevControllerSlowRHS ε (x_c t) (y_c t)) t ∧
    ∀ i : Fin N,
      HasDerivAt (fun s => X s i) (staticFastRHS S α_r β_r A_r (X t) (Y t) i) t ∧
      HasDerivAt (fun s => Y s i) (staticSlowRHS ε (X t) (Y t) i) t ∧
      HasDerivAt (fun s => x s i)
        (coevPlantFastRHS S α_p β_p A_p (x t) (y t) (a t) (x_c t) i) t ∧
      HasDerivAt (fun s => y s i) (staticSlowRHS ε (x t) (y t) i) t ∧
      HasDerivAt (fun s => a s i)
        (τ_c * g i (a t i) (x_c t) (y_c t) (x t) (y t)
          (errorCoord (X t) (x t)) (errorCoord (Y t) (y t))) t

/-- Piecewise sliding-mode target coupling $a_i^*$ of `\eqref{eq:ai}`:
$F_i / x_c$ for $|x_c| \ge \delta$, $F_i / \delta$ for $0 \le x_c < \delta$, and $-F_i / \delta$
for $-\delta < x_c < 0$. -/
noncomputable def coevTargetCoupling (δ x_c F_i : ℝ) : ℝ :=
  if δ ≤ |x_c| then F_i / x_c
  else if 0 ≤ x_c then F_i / δ
  else -F_i / δ

theorem coevTargetCoupling_of_le_abs {δ x_c F_i : ℝ} (h : δ ≤ |x_c|) :
    coevTargetCoupling δ x_c F_i = F_i / x_c := by
  simp [coevTargetCoupling, h]

theorem coevTargetCoupling_sub (δ x_c F₁ F₂ : ℝ) :
    coevTargetCoupling δ x_c F₁ - coevTargetCoupling δ x_c F₂ =
      coevTargetCoupling δ x_c (F₁ - F₂) := by
  unfold coevTargetCoupling
  split_ifs <;> ring

theorem coevTargetCoupling_of_nonneg_lt {δ x_c F_i : ℝ} (h0 : 0 ≤ x_c) (hδ : x_c < δ) :
    coevTargetCoupling δ x_c F_i = F_i / δ := by
  have habs : ¬(δ ≤ |x_c|) := by
    rw [abs_of_nonneg h0, not_le]
    exact hδ
  simp [coevTargetCoupling, habs, h0]

theorem coevTargetCoupling_of_neg_lt {δ x_c F_i : ℝ} (hneg : x_c < 0) (hδ : -δ < x_c) :
    coevTargetCoupling δ x_c F_i = -F_i / δ := by
  have habs : ¬(δ ≤ |x_c|) := by
    rw [abs_of_neg hneg, not_le]
    linarith
  have hnot0 : ¬(0 ≤ x_c) := not_le.mpr hneg
  simp [coevTargetCoupling, habs, hnot0]

/-- Outside the deadzone ($|x_c| \ge \delta > 0$), $a_i^* x_c = F_i$ exactly. -/
theorem mul_coevTargetCoupling_of_le_abs {δ x_c F_i : ℝ} (hδ : 0 < δ) (hxc : δ ≤ |x_c|) :
    coevTargetCoupling δ x_c F_i * x_c = F_i := by
  rw [coevTargetCoupling_of_le_abs hxc]
  have hxc_ne : x_c ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hxc
    linarith
  exact div_mul_cancel₀ F_i hxc_ne

/-- Inside the deadzone ($|x_c| < \delta$), $a_i^* x_c = \frac{|x_c|}{\delta} F_i$ and the residual
mismatch is $F_i - a_i^* x_c = (1 - \frac{|x_c|}{\delta}) F_i$. -/
theorem mul_coevTargetCoupling_of_abs_lt {δ x_c F_i : ℝ} (hδ : 0 < δ) (hxc : |x_c| < δ) :
    coevTargetCoupling δ x_c F_i * x_c = (|x_c| / δ) * F_i ∧
    F_i - coevTargetCoupling δ x_c F_i * x_c = (1 - |x_c| / δ) * F_i := by
  rcases abs_lt.mp hxc with ⟨hleft, hright⟩
  have hmain : coevTargetCoupling δ x_c F_i * x_c = (|x_c| / δ) * F_i := by
    by_cases h0 : 0 ≤ x_c
    · rw [coevTargetCoupling_of_nonneg_lt h0 hright, abs_of_nonneg h0]
      field_simp [hδ.ne']
    · have hneg : x_c < 0 := not_le.mp h0
      rw [coevTargetCoupling_of_neg_lt hneg hleft, abs_of_neg hneg]
      field_simp [hδ.ne']
  refine ⟨hmain, ?_⟩
  rw [hmain]
  ring

/-- Uniform desingularized bound $|a_i^*| \le m / \delta$ whenever $|F_i| \le m$ and
$\delta > 0$. -/
theorem abs_coevTargetCoupling_le {δ x_c F_i m : ℝ} (hδ : 0 < δ) (hF : |F_i| ≤ m) :
    |coevTargetCoupling δ x_c F_i| ≤ m / δ := by
  have hm : 0 ≤ m := (abs_nonneg F_i).trans hF
  by_cases h : δ ≤ |x_c|
  · rw [coevTargetCoupling_of_le_abs h, abs_div]
    exact div_le_div₀ hm hF hδ h
  · by_cases h0 : 0 ≤ x_c
    · simp only [coevTargetCoupling, h, ↓reduceIte, h0, abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right hF hδ.le
    · simp only [coevTargetCoupling, h, ↓reduceIte, h0, abs_div, abs_neg, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right hF hδ.le

/-- Ideal co-evolutionary adaptation law $g_i = a_i^* - a_i$ of
`\eqref{eq:ideal_implementation}`. -/
def coevIdealLaw (a_star a_i : ℝ) : ℝ :=
  a_star - a_i

theorem coevIdealLaw_def (a_star a_i : ℝ) :
    coevIdealLaw a_star a_i = a_star - a_i :=
  rfl

/-- Heuristic Hebbian co-evolutionary adaptation law $g_i = -\lambda a_i + k e_{X_i} x_c$ of
`\eqref{eq:hebbian_implementation}`. -/
def coevHebbianLaw (lam k a_i e_Xi x_c : ℝ) : ℝ :=
  -lam * a_i + k * e_Xi * x_c

theorem coevHebbianLaw_def (lam k a_i e_Xi x_c : ℝ) :
    coevHebbianLaw lam k a_i e_Xi x_c = -lam * a_i + k * e_Xi * x_c :=
  rfl

/-- When $x_c = 1$ (with $\delta \le 1$) and $\tau_c = k_i$, the co-evolutionary plant input and
ideal adaptation law reduce identically to `\eqref{Eq:ClosedLoop_Ideal}`. -/
theorem coevIdeal_xc_eq_one_reduces_to_ideal {N : ℕ}
    (α_p β_p δ k_i F_i : ℝ) (hδ : δ ≤ 1)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x a : Fin N → ℝ) (i : Fin N) :
    coevPlantInput α_p β_p A_p x a 1 i = closedLoopPlantInput α_p β_p A_p x a i ∧
    k_i * coevIdealLaw (coevTargetCoupling δ 1 F_i) (a i) =
      adaptiveCouplingRHS k_i F_i (a i) := by
  refine ⟨?_, ?_⟩
  · simp [coevPlantInput, closedLoopPlantInput]
  · have h1 : δ ≤ |(1 : ℝ)| := by simpa using hδ
    rw [coevTargetCoupling_of_le_abs h1, div_one, coevIdealLaw, adaptiveCouplingRHS]

/-- **Direct-substitution identity for $u_i = a_i x_c$ in `\eqref{eq:u_hebbian}`**: if
$u(t) = a(t) x_c(t)$ satisfies $\dot{u}(t) = \tau(-\lambda u(t) + k e_{X_i})$ and $x_c(t) \neq 0$,
then by the product rule
$a'(t) = (\tau(-\lambda a(t) x_c(t) + k e_{X_i}) - a(t) x_c'(t)) / x_c(t)$. -/
theorem coevHebbian_direct_subst_identity {τ lam k e_Xi t a' xc' : ℝ}
    {a x_c : ℝ → ℝ} (hxc_ne : x_c t ≠ 0)
    (ha : HasDerivAt a a' t) (hxc : HasDerivAt x_c xc' t)
    (hu : HasDerivAt (fun s => a s * x_c s)
      (hebbianControllerRHS τ lam k e_Xi (a t * x_c t)) t) :
    a' = (τ * (-lam * (a t * x_c t) + k * e_Xi) - a t * xc') / x_c t := by
  have hprod : HasDerivAt (fun s => a s * x_c s) (a' * x_c t + a t * xc') t := ha.mul hxc
  have heq : a' * x_c t + a t * xc' = τ * (-lam * (a t * x_c t) + k * e_Xi) :=
    hprod.unique hu
  rw [eq_div_iff hxc_ne]
  linarith

/-- **Sign reversal in printed Equation `\eqref{eq:ai2}`**: the printed right-hand side
$(a_i x_c' - \tau(-\lambda a_i x_c + k e_{X_i})) / x_c$ is the exact negation of the true
product-rule derivative $(\tau(-\lambda a_i x_c + k e_{X_i}) - a_i x_c') / x_c$, and therefore
differs from it whenever $x_c \neq 0$ and the numerator is nonzero. -/
theorem coevHebbian_eq_ai2_sign_mismatch (τ lam k e_Xi a_i x_c xc' : ℝ) :
    (a_i * xc' - τ * (-lam * (a_i * x_c) + k * e_Xi)) / x_c =
      -((τ * (-lam * (a_i * x_c) + k * e_Xi) - a_i * xc') / x_c) ∧
    (x_c ≠ 0 → τ * (-lam * (a_i * x_c) + k * e_Xi) - a_i * xc' ≠ 0 →
      (a_i * xc' - τ * (-lam * (a_i * x_c) + k * e_Xi)) / x_c ≠
        (τ * (-lam * (a_i * x_c) + k * e_Xi) - a_i * xc') / x_c) := by
  refine ⟨by ring, fun hxc hnum heq => ?_⟩
  have hmul := congrArg (fun z => z * x_c) heq
  simp only [div_mul_cancel₀ _ hxc] at hmul
  apply hnum
  linarith

/-! ## Section 5: Global ODE Existence (Picard–Lindelöf) -/

private noncomputable def matrixAbsNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, |A i j|

private theorem matrixAbsNorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixAbsNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem sum_abs_row_le_matrixAbsNorm {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, |A i j| ≤ matrixAbsNorm A :=
  Finset.single_le_sum
    (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg (A i' j))
    (Finset.mem_univ i)

private noncomputable def vecAbsNorm {N : ℕ} (k : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |k i|

private theorem vecAbsNorm_nonneg {N : ℕ} (k : Fin N → ℝ) : 0 ≤ vecAbsNorm k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_apply_le_vecAbsNorm {N : ℕ} (k : Fin N → ℝ) (i : Fin N) :
    |k i| ≤ vecAbsNorm k :=
  Finset.single_le_sum (fun i' _ => abs_nonneg (k i')) (Finset.mem_univ i)

private theorem dist_fst_le {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (a b : A × B) : dist a.1 b.1 ≤ dist a b :=
  (le_max_left (dist a.1 b.1) (dist a.2 b.2)).trans_eq Prod.dist_eq.symm

private theorem dist_snd_le {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (a b : A × B) : dist a.2 b.2 ≤ dist a b :=
  (le_max_right (dist a.1 b.1) (dist a.2 b.2)).trans_eq Prod.dist_eq.symm

private theorem hasDerivAt_fst_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : ℝ → A × B} {φ' : A × B} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => (φ s).1) φ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := A) (F := B) (p := φ t)).comp_hasDerivAt t hφ

private theorem hasDerivAt_snd_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : ℝ → A × B} {φ' : A × B} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => (φ s).2) φ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := A) (F := B) (p := φ t)).comp_hasDerivAt t hφ

private theorem hasDerivAt_coord {N : ℕ} {φ : ℝ → Fin N → ℝ} {φ' : Fin N → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) (i : Fin N) :
    HasDerivAt (fun s => φ s i) (φ' i) t :=
  (hasFDerivAt_apply (𝕜 := ℝ) i (φ t)).comp_hasDerivAt t hφ

private theorem abs_staticFastInput_sub_le {N : ℕ} (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x x' : Fin N → ℝ) (i : Fin N) :
    |staticFastInput α β A x i - staticFastInput α β A x' i| ≤
      (|α| + |β| * matrixAbsNorm A) * dist x x' := by
  have hdiff : staticFastInput α β A x i - staticFastInput α β A x' i =
      α * (x i - x' i) + β * ∑ j : Fin N, A i j * (x j - x' j) := by
    have hsum : (∑ j : Fin N, A i j * x j) - (∑ j : Fin N, A i j * x' j) =
        ∑ j : Fin N, A i j * (x j - x' j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    calc staticFastInput α β A x i - staticFastInput α β A x' i
      _ = α * (x i - x' i) +
            β * ((∑ j : Fin N, A i j * x j) - ∑ j : Fin N, A i j * x' j) := by
          rw [staticFastInput_def, staticFastInput_def]
          ring
      _ = α * (x i - x' i) + β * ∑ j : Fin N, A i j * (x j - x' j) := by rw [hsum]
  have hsum_abs : |∑ j : Fin N, A i j * (x j - x' j)| ≤ matrixAbsNorm A * dist x x' := by
    calc |∑ j : Fin N, A i j * (x j - x' j)|
      _ ≤ ∑ j : Fin N, |A i j * (x j - x' j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, |A i j| * |x j - x' j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin N, |A i j| * dist x x' := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.dist_eq]
          exact dist_le_pi_dist x x' j
      _ = (∑ j : Fin N, |A i j|) * dist x x' := (Finset.sum_mul _ _ _).symm
      _ ≤ matrixAbsNorm A * dist x x' :=
          mul_le_mul_of_nonneg_right (sum_abs_row_le_matrixAbsNorm A i) dist_nonneg
  have hx_i : |x i - x' i| ≤ dist x x' := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x x' i
  calc |staticFastInput α β A x i - staticFastInput α β A x' i|
    _ = |α * (x i - x' i) + β * ∑ j : Fin N, A i j * (x j - x' j)| := by rw [hdiff]
    _ ≤ |α * (x i - x' i)| + |β * ∑ j : Fin N, A i j * (x j - x' j)| := abs_add_le _ _
    _ = |α| * |x i - x' i| + |β| * |∑ j : Fin N, A i j * (x j - x' j)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |α| * dist x x' + |β| * (matrixAbsNorm A * dist x x') :=
        add_le_add (mul_le_mul_of_nonneg_left hx_i (abs_nonneg α))
          (mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β))
    _ = (|α| + |β| * matrixAbsNorm A) * dist x x' := by ring

private theorem dist_staticFastRHS_le {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L) (α β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x y x' y' : Fin N → ℝ) :
    dist (staticFastRHS S α β A x y) (staticFastRHS S α β A x' y') ≤
      (2 + L * (|α| + |β| * matrixAbsNorm A)) * max (dist x x') (dist y y') := by
  set d : ℝ := max (dist x x') (dist y y')
  have hd : 0 ≤ d := le_trans dist_nonneg (le_max_left _ _)
  have hK : 0 ≤ 2 + L * (|α| + |β| * matrixAbsNorm A) := by
    have hm := matrixAbsNorm_nonneg A
    positivity
  rw [dist_pi_le_iff (mul_nonneg hK hd)]
  intro i
  rw [Real.dist_eq]
  have hxi : |x i - x' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x x' i).trans (le_max_left _ _)
  have hyi : |y i - y' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y y' i).trans (le_max_right _ _)
  have hSin : |S (staticFastInput α β A x i) - S (staticFastInput α β A x' i)| ≤
      L * ((|α| + |β| * matrixAbsNorm A) * d) := by
    refine (hS _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have hcoeff : 0 ≤ |α| + |β| * matrixAbsNorm A := by
      have hm := matrixAbsNorm_nonneg A
      positivity
    exact (abs_staticFastInput_sub_le α β A x x' i).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hcoeff)
  have hrew : staticFastRHS S α β A x y i - staticFastRHS S α β A x' y' i =
      -(x i - x' i) - (y i - y' i) +
        (S (staticFastInput α β A x i) - S (staticFastInput α β A x' i)) := by
    simp only [staticFastRHS_def]
    ring
  calc |staticFastRHS S α β A x y i - staticFastRHS S α β A x' y' i|
    _ = |(-(x i - x' i) - (y i - y' i)) +
          (S (staticFastInput α β A x i) - S (staticFastInput α β A x' i))| := by rw [hrew]
    _ ≤ |-(x i - x' i) - (y i - y' i)| +
          |S (staticFastInput α β A x i) - S (staticFastInput α β A x' i)| := abs_add_le _ _
    _ ≤ |-(x i - x' i)| + |y i - y' i| +
          |S (staticFastInput α β A x i) - S (staticFastInput α β A x' i)| := by
        linarith [abs_sub (-(x i - x' i)) (y i - y' i)]
    _ = |x i - x' i| + |y i - y' i| +
          |S (staticFastInput α β A x i) - S (staticFastInput α β A x' i)| := by rw [abs_neg]
    _ ≤ d + d + L * ((|α| + |β| * matrixAbsNorm A) * d) := by linarith
    _ = (2 + L * (|α| + |β| * matrixAbsNorm A)) * d := by ring

private theorem dist_staticSlowRHS_le {N : ℕ} (ε : ℝ) (x y x' y' : Fin N → ℝ) :
    dist (staticSlowRHS ε x y) (staticSlowRHS ε x' y') ≤
      (2 * |ε|) * max (dist x x') (dist y y') := by
  set d : ℝ := max (dist x x') (dist y y')
  have hd : 0 ≤ d := le_trans dist_nonneg (le_max_left _ _)
  have hK : 0 ≤ 2 * |ε| := mul_nonneg zero_le_two (abs_nonneg ε)
  rw [dist_pi_le_iff (mul_nonneg hK hd)]
  intro i
  rw [Real.dist_eq]
  have hxi : |x i - x' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x x' i).trans (le_max_left _ _)
  have hyi : |y i - y' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y y' i).trans (le_max_right _ _)
  have hrew : staticSlowRHS ε x y i - staticSlowRHS ε x' y' i =
      ε * ((x i - x' i) - (y i - y' i)) := by
    simp only [staticSlowRHS_def]
    ring
  calc |staticSlowRHS ε x y i - staticSlowRHS ε x' y' i|
    _ = |ε * ((x i - x' i) - (y i - y' i))| := by rw [hrew]
    _ = |ε| * |(x i - x' i) - (y i - y' i)| := abs_mul _ _
    _ ≤ |ε| * (|x i - x' i| + |y i - y' i|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg ε)
    _ ≤ |ε| * (d + d) := mul_le_mul_of_nonneg_left (add_le_add hxi hyi) (abs_nonneg ε)
    _ = (2 * |ε|) * d := by ring

private theorem lipschitzWith_staticNetworkRHS {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L) (α β ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    LipschitzWith (Real.toNNReal (max (2 + L * (|α| + |β| * matrixAbsNorm A)) (2 * |ε|)))
      (staticNetworkRHS S α β ε A) := by
  refine LipschitzWith.of_dist_le' fun p q => ?_
  refine Prod.dist_eq.trans_le (max_le ?_ ?_)
  · refine (dist_staticFastRHS_le hS hL α β A p.1 p.2 q.1 q.2).trans ?_
    rw [← Prod.dist_eq (x := p) (y := q)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · refine (dist_staticSlowRHS_le ε p.1 p.2 q.1 q.2).trans ?_
    rw [← Prod.dist_eq (x := p) (y := q)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- **Global existence for the static mixed-feedback network (`\eqref{Eq:StaticNetwork}`)**:
for every globally $L$-Lipschitz activation $S : \mathbb{R} \to \mathbb{R}$, parameters
$\alpha, \beta, \varepsilon \in \mathbb{R}$, adjacency matrix $A \in \mathbb{R}^{N \times N}$,
and initial state $(x_0, y_0)$ at $t_0 \in \mathbb{R}$, there exists a global solution $(x, y)$
defined on all of $\mathbb{R}$ satisfying $x(t_0) = x_0$ and $y(t_0) = y_0$. -/
theorem exists_isStaticNetworkSolution {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L) (α β ε t₀ : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x₀ y₀ : Fin N → ℝ) :
    ∃ x y : ℝ → Fin N → ℝ,
      x t₀ = x₀ ∧ y t₀ = y₀ ∧ IsStaticNetworkSolution S α β ε A x y Set.univ := by
  let v := staticNetworkRHS S α β ε A
  have hv := lipschitzWith_staticNetworkRHS hS hL α β ε A
  let z : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun t => ODE.globalSolution v hv (x₀, y₀) (t - t₀)
  have hz0 : z t₀ = (x₀, y₀) := by
    dsimp only [z]
    rw [sub_self, ODE.globalSolution_zero]
  have hz : ∀ t : ℝ, HasDerivAt z (v (z t)) t := fun t =>
    (ODE.hasDerivAt_globalSolution v hv (x₀, y₀) (t - t₀)).comp_sub_const t t₀
  refine ⟨fun t => (z t).1, fun t => (z t).2,
    congrArg Prod.fst hz0, congrArg Prod.snd hz0, fun t _ i => ?_⟩
  exact ⟨hasDerivAt_coord (hasDerivAt_fst_comp (hz t)) i,
    hasDerivAt_coord (hasDerivAt_snd_comp (hz t)) i⟩

private abbrev ClosedLoopState (N : ℕ) : Type :=
  ((Fin N → ℝ) × (Fin N → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ)

private theorem dist_closedLoopPlantFastRHS_le {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L) (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (x y u x' y' u' : Fin N → ℝ) :
    dist (closedLoopPlantFastRHS S α_p β_p A_p x y u)
      (closedLoopPlantFastRHS S α_p β_p A_p x' y' u') ≤
        (2 + L * (|α_p| + |β_p| * matrixAbsNorm A_p + 1)) *
          max (max (dist x x') (dist y y')) (dist u u') := by
  set d : ℝ := max (max (dist x x') (dist y y')) (dist u u')
  have hd_xy : max (dist x x') (dist y y') ≤ d := le_max_left _ _
  have hd_x : dist x x' ≤ d := (le_max_left _ _).trans hd_xy
  have hd_y : dist y y' ≤ d := (le_max_right _ _).trans hd_xy
  have hd_u : dist u u' ≤ d := le_max_right _ _
  have hd : 0 ≤ d := le_trans dist_nonneg hd_u
  have hK : 0 ≤ 2 + L * (|α_p| + |β_p| * matrixAbsNorm A_p + 1) := by
    have hm := matrixAbsNorm_nonneg A_p
    positivity
  rw [dist_pi_le_iff (mul_nonneg hK hd)]
  intro i
  rw [Real.dist_eq]
  have hxi : |x i - x' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x x' i).trans hd_x
  have hyi : |y i - y' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y y' i).trans hd_y
  have hui : |u i - u' i| ≤ d := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist u u' i).trans hd_u
  have hin : |closedLoopPlantInput α_p β_p A_p x u i -
      closedLoopPlantInput α_p β_p A_p x' u' i| ≤
      (|α_p| + |β_p| * matrixAbsNorm A_p + 1) * d := by
    have hrew : closedLoopPlantInput α_p β_p A_p x u i -
        closedLoopPlantInput α_p β_p A_p x' u' i =
        (staticFastInput α_p β_p A_p x i - staticFastInput α_p β_p A_p x' i) +
          (u i - u' i) := by
      simp only [closedLoopPlantInput_def]
      ring
    have hcoeff : 0 ≤ |α_p| + |β_p| * matrixAbsNorm A_p := by
      have hm := matrixAbsNorm_nonneg A_p
      positivity
    have hstat : |staticFastInput α_p β_p A_p x i - staticFastInput α_p β_p A_p x' i| ≤
        (|α_p| + |β_p| * matrixAbsNorm A_p) * d :=
      (abs_staticFastInput_sub_le α_p β_p A_p x x' i).trans
        (mul_le_mul_of_nonneg_left hd_x hcoeff)
    calc |closedLoopPlantInput α_p β_p A_p x u i -
          closedLoopPlantInput α_p β_p A_p x' u' i|
      _ = |(staticFastInput α_p β_p A_p x i - staticFastInput α_p β_p A_p x' i) +
            (u i - u' i)| := by rw [hrew]
      _ ≤ |staticFastInput α_p β_p A_p x i - staticFastInput α_p β_p A_p x' i| +
            |u i - u' i| := abs_add_le _ _
      _ ≤ (|α_p| + |β_p| * matrixAbsNorm A_p) * d + d := add_le_add hstat hui
      _ = (|α_p| + |β_p| * matrixAbsNorm A_p + 1) * d := by ring
  have hSin : |S (closedLoopPlantInput α_p β_p A_p x u i) -
      S (closedLoopPlantInput α_p β_p A_p x' u' i)| ≤
      L * ((|α_p| + |β_p| * matrixAbsNorm A_p + 1) * d) :=
    (hS _ _).trans (mul_le_mul_of_nonneg_left hin hL)
  have hrew : closedLoopPlantFastRHS S α_p β_p A_p x y u i -
      closedLoopPlantFastRHS S α_p β_p A_p x' y' u' i =
      -(x i - x' i) - (y i - y' i) +
        (S (closedLoopPlantInput α_p β_p A_p x u i) -
          S (closedLoopPlantInput α_p β_p A_p x' u' i)) := by
    simp only [closedLoopPlantFastRHS_def]
    ring
  calc |closedLoopPlantFastRHS S α_p β_p A_p x y u i -
        closedLoopPlantFastRHS S α_p β_p A_p x' y' u' i|
    _ = |(-(x i - x' i) - (y i - y' i)) +
          (S (closedLoopPlantInput α_p β_p A_p x u i) -
            S (closedLoopPlantInput α_p β_p A_p x' u' i))| := by rw [hrew]
    _ ≤ |-(x i - x' i) - (y i - y' i)| +
          |S (closedLoopPlantInput α_p β_p A_p x u i) -
            S (closedLoopPlantInput α_p β_p A_p x' u' i)| := abs_add_le _ _
    _ ≤ |-(x i - x' i)| + |y i - y' i| +
          |S (closedLoopPlantInput α_p β_p A_p x u i) -
            S (closedLoopPlantInput α_p β_p A_p x' u' i)| := by
        linarith [abs_sub (-(x i - x' i)) (y i - y' i)]
    _ = |x i - x' i| + |y i - y' i| +
          |S (closedLoopPlantInput α_p β_p A_p x u i) -
            S (closedLoopPlantInput α_p β_p A_p x' u' i)| := by rw [abs_neg]
    _ ≤ d + d + L * ((|α_p| + |β_p| * matrixAbsNorm A_p + 1) * d) := by linarith
    _ = (2 + L * (|α_p| + |β_p| * matrixAbsNorm A_p + 1)) * d := by ring

private def mismatchedIdealClosedLoopRHS {N : ℕ} (S : ℝ → ℝ)
    (α_r α_r' α_p β_r β_r' β_p ε : ℝ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ)
    (p : ClosedLoopState N) : ClosedLoopState N :=
  ((staticFastRHS S α_r β_r A_r p.1.1 p.1.2, staticSlowRHS ε p.1.1 p.1.2),
   ((closedLoopPlantFastRHS S α_p β_p A_p p.2.1.1 p.2.1.2 p.2.2,
     staticSlowRHS ε p.2.1.1 p.2.1.2),
    fun i => adaptiveCouplingRHS (k i)
      (forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i)
      (p.2.2 i)))

private theorem dist_mismatchedIdealAdaptRHS_le {N : ℕ} (α_r' α_p β_r' β_p : ℝ)
    (A_p A_r' : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ)
    (p q : ClosedLoopState N) :
    dist (fun i => adaptiveCouplingRHS (k i)
        (forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i)
        (p.2.2 i))
      (fun i => adaptiveCouplingRHS (k i)
        (forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i)
        (q.2.2 i)) ≤
      (vecAbsNorm k *
        (|α_r'| + |β_r'| * matrixAbsNorm A_r' +
          (|α_p| + |β_p| * matrixAbsNorm A_p) + 1)) * dist p q := by
  have hX : dist p.1.1 q.1.1 ≤ dist p q := (dist_fst_le p.1 q.1).trans (dist_fst_le p q)
  have hx : dist p.2.1.1 q.2.1.1 ≤ dist p q :=
    (dist_fst_le p.2.1 q.2.1).trans ((dist_fst_le p.2 q.2).trans (dist_snd_le p q))
  have hu : dist p.2.2 q.2.2 ≤ dist p q := (dist_snd_le p.2 q.2).trans (dist_snd_le p q)
  have hAr' := matrixAbsNorm_nonneg A_r'
  have hAp := matrixAbsNorm_nonneg A_p
  have hk := vecAbsNorm_nonneg k
  have hK : 0 ≤ vecAbsNorm k *
      (|α_r'| + |β_r'| * matrixAbsNorm A_r' + (|α_p| + |β_p| * matrixAbsNorm A_p) + 1) := by
    positivity
  rw [dist_pi_le_iff (mul_nonneg hK dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have hF_p : forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i =
      staticFastInput α_r' β_r' A_r' p.1.1 i - staticFastInput α_p β_p A_p p.2.1.1 i :=
    (staticFastInput_ref_sub_plant_eq_forcingTerm α_r' α_p β_r' β_p A_p A_r'
      p.1.1 p.2.1.1 i).symm
  have hF_q : forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i =
      staticFastInput α_r' β_r' A_r' q.1.1 i - staticFastInput α_p β_p A_p q.2.1.1 i :=
    (staticFastInput_ref_sub_plant_eq_forcingTerm α_r' α_p β_r' β_p A_p A_r'
      q.1.1 q.2.1.1 i).symm
  have hF : |forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i -
      forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i| ≤
      (|α_r'| + |β_r'| * matrixAbsNorm A_r' + (|α_p| + |β_p| * matrixAbsNorm A_p)) * dist p q := by
    have hr : |staticFastInput α_r' β_r' A_r' p.1.1 i - staticFastInput α_r' β_r' A_r' q.1.1 i| ≤
        (|α_r'| + |β_r'| * matrixAbsNorm A_r') * dist p q :=
      (abs_staticFastInput_sub_le α_r' β_r' A_r' p.1.1 q.1.1 i).trans
        (mul_le_mul_of_nonneg_left hX (by positivity))
    have hp : |staticFastInput α_p β_p A_p p.2.1.1 i - staticFastInput α_p β_p A_p q.2.1.1 i| ≤
        (|α_p| + |β_p| * matrixAbsNorm A_p) * dist p q :=
      (abs_staticFastInput_sub_le α_p β_p A_p p.2.1.1 q.2.1.1 i).trans
        (mul_le_mul_of_nonneg_left hx (by positivity))
    rw [hF_p, hF_q, show (staticFastInput α_r' β_r' A_r' p.1.1 i -
        staticFastInput α_p β_p A_p p.2.1.1 i) -
        (staticFastInput α_r' β_r' A_r' q.1.1 i - staticFastInput α_p β_p A_p q.2.1.1 i) =
      (staticFastInput α_r' β_r' A_r' p.1.1 i - staticFastInput α_r' β_r' A_r' q.1.1 i) -
        (staticFastInput α_p β_p A_p p.2.1.1 i - staticFastInput α_p β_p A_p q.2.1.1 i) by ring]
    linarith [abs_sub (staticFastInput α_r' β_r' A_r' p.1.1 i -
      staticFastInput α_r' β_r' A_r' q.1.1 i)
      (staticFastInput α_p β_p A_p p.2.1.1 i - staticFastInput α_p β_p A_p q.2.1.1 i)]
  have hui : |p.2.2 i - q.2.2 i| ≤ dist p q := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist p.2.2 q.2.2 i).trans hu
  have hdiff : adaptiveCouplingRHS (k i)
        (forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i)
        (p.2.2 i) -
      adaptiveCouplingRHS (k i)
        (forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i)
        (q.2.2 i) =
      k i * ((forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i -
          forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i) -
        (p.2.2 i - q.2.2 i)) := by simp only [adaptiveCouplingRHS_def]; ring
  calc |adaptiveCouplingRHS (k i)
          (forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i)
          (p.2.2 i) -
        adaptiveCouplingRHS (k i)
          (forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i)
          (q.2.2 i)|
    _ = |k i| * |(forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i -
          forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i) -
          (p.2.2 i - q.2.2 i)| := by rw [hdiff, abs_mul]
    _ ≤ |k i| * ((|α_r'| + |β_r'| * matrixAbsNorm A_r' +
          (|α_p| + |β_p| * matrixAbsNorm A_p) + 1) * dist p q) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_sub
          (forcingTerm α_r' α_p β_r' β_p A_p A_r' p.2.1.1 (errorCoord p.1.1 p.2.1.1) i -
            forcingTerm α_r' α_p β_r' β_p A_p A_r' q.2.1.1 (errorCoord q.1.1 q.2.1.1) i)
          (p.2.2 i - q.2.2 i)]
    _ ≤ (vecAbsNorm k * (|α_r'| + |β_r'| * matrixAbsNorm A_r' +
          (|α_p| + |β_p| * matrixAbsNorm A_p) + 1)) * dist p q := by
        have hd : 0 ≤ dist p q := dist_nonneg
        nlinarith [abs_apply_le_vecAbsNorm k i,
          show 0 ≤ (|α_r'| + |β_r'| * matrixAbsNorm A_r' +
            (|α_p| + |β_p| * matrixAbsNorm A_p) + 1) * dist p q by positivity]

private noncomputable def mismatchedIdealClosedLoopLipConst {N : ℕ}
    (L α_r α_r' α_p β_r β_r' β_p ε : ℝ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ) : ℝ :=
  max
    (max (2 + L * (|α_r| + |β_r| * matrixAbsNorm A_r)) (2 * |ε|))
    (max
      (max (2 + L * (|α_p| + |β_p| * matrixAbsNorm A_p + 1)) (2 * |ε|))
      (vecAbsNorm k *
        (|α_r'| + |β_r'| * matrixAbsNorm A_r' + (|α_p| + |β_p| * matrixAbsNorm A_p) + 1)))

private theorem dist_closedLoopCore_le {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_p β_r β_p ε : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (uRHS₁ uRHS₂ : Fin N → ℝ) (K : ℝ)
    (hK1 : 2 + L * (|α_r| + |β_r| * matrixAbsNorm A_r) ≤ K)
    (hK2 : 2 * |ε| ≤ K)
    (hK3 : 2 + L * (|α_p| + |β_p| * matrixAbsNorm A_p + 1) ≤ K)
    (p q : ClosedLoopState N)
    (huRHS : dist uRHS₁ uRHS₂ ≤ K * dist p q) :
    dist
      ((staticFastRHS S α_r β_r A_r p.1.1 p.1.2, staticSlowRHS ε p.1.1 p.1.2),
       ((closedLoopPlantFastRHS S α_p β_p A_p p.2.1.1 p.2.1.2 p.2.2,
         staticSlowRHS ε p.2.1.1 p.2.1.2), uRHS₁))
      ((staticFastRHS S α_r β_r A_r q.1.1 q.1.2, staticSlowRHS ε q.1.1 q.1.2),
       ((closedLoopPlantFastRHS S α_p β_p A_p q.2.1.1 q.2.1.2 q.2.2,
         staticSlowRHS ε q.2.1.1 q.2.1.2), uRHS₂)) ≤ K * dist p q := by
  have h1 : dist p.1 q.1 ≤ dist p q := dist_fst_le p q
  have h2 : dist p.2 q.2 ≤ dist p q := dist_snd_le p q
  have hAr := matrixAbsNorm_nonneg A_r
  have hAp := matrixAbsNorm_nonneg A_p
  have hd1 : max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) ≤ dist p q :=
    (Prod.dist_eq (x := p.1) (y := q.1)).symm.trans_le h1
  have hd21 : max (dist p.2.1.1 q.2.1.1) (dist p.2.1.2 q.2.1.2) ≤ dist p q :=
    (Prod.dist_eq (x := p.2.1) (y := q.2.1)).symm.trans_le ((dist_fst_le p.2 q.2).trans h2)
  have hd2 : max (max (dist p.2.1.1 q.2.1.1) (dist p.2.1.2 q.2.1.2))
      (dist p.2.2 q.2.2) ≤ dist p q :=
    max_le hd21 ((dist_snd_le p.2 q.2).trans h2)
  refine Prod.dist_eq.trans_le (max_le ?_ ?_)
  · refine Prod.dist_eq.trans_le (max_le ?_ ?_)
    · exact (dist_staticFastRHS_le hS hL α_r β_r A_r p.1.1 p.1.2 q.1.1 q.1.2).trans
        ((mul_le_mul_of_nonneg_left hd1 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hK1 dist_nonneg))
    · exact (dist_staticSlowRHS_le ε p.1.1 p.1.2 q.1.1 q.1.2).trans
        ((mul_le_mul_of_nonneg_left hd1 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hK2 dist_nonneg))
  · refine Prod.dist_eq.trans_le (max_le ?_ huRHS)
    refine Prod.dist_eq.trans_le (max_le ?_ ?_)
    · exact (dist_closedLoopPlantFastRHS_le hS hL α_p β_p A_p
          p.2.1.1 p.2.1.2 p.2.2 q.2.1.1 q.2.1.2 q.2.2).trans
        ((mul_le_mul_of_nonneg_left hd2 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hK3 dist_nonneg))
    · exact (dist_staticSlowRHS_le ε p.2.1.1 p.2.1.2 q.2.1.1 q.2.1.2).trans
        ((mul_le_mul_of_nonneg_left hd21 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hK2 dist_nonneg))

private theorem lipschitzWith_mismatchedIdealClosedLoopRHS {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_r' α_p β_r β_r' β_p ε : ℝ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ) :
    LipschitzWith (Real.toNNReal
        (mismatchedIdealClosedLoopLipConst L α_r α_r' α_p β_r β_r' β_p ε A_p A_r A_r' k))
      (mismatchedIdealClosedLoopRHS S α_r α_r' α_p β_r β_r' β_p ε A_p A_r A_r' k) := by
  refine LipschitzWith.of_dist_le' fun p q => ?_
  set K := mismatchedIdealClosedLoopLipConst L α_r α_r' α_p β_r β_r' β_p ε A_p A_r A_r' k
  refine dist_closedLoopCore_le hS hL α_r α_p β_r β_p ε A_p A_r _ _ K
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    p q ?_
  exact (dist_mismatchedIdealAdaptRHS_le α_r' α_p β_r' β_p A_p A_r' k p q).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

/-- **Global existence for the ideal closed-loop system with mismatched controller reference
parameters (`\eqref{Eq:ClosedLoop_General}` + Section 2 mismatch dynamics)**: for every globally
$L$-Lipschitz activation $S$, reference/plant parameters $(\alpha_r, \beta_r, A_r)$ and
$(\alpha_p, \beta_p, A_p)$, mismatched controller model $(\alpha_r', \beta_r', A_r')$, gains $k$,
and initial state $(X_0, Y_0, x_0, y_0, u_0)$ at $t_0 \in \mathbb{R}$, there exists a global
solution $(u, x, y, X, Y)$ on all of $\mathbb{R}$ matching the initial condition at $t_0$. -/
theorem exists_isMismatchedIdealClosedLoopSolution {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_r' α_p β_r β_r' β_p ε t₀ : ℝ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ)
    (X₀ Y₀ x₀ y₀ u₀ : Fin N → ℝ) :
    ∃ u x y X Y : ℝ → Fin N → ℝ,
      X t₀ = X₀ ∧ Y t₀ = Y₀ ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧ u t₀ = u₀ ∧
        IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y Set.univ ∧
        ∀ t : ℝ, ∀ i : Fin N,
          HasDerivAt (fun s => u s i)
            (adaptiveCouplingRHS (k i)
              (forcingTerm α_r' α_p β_r' β_p A_p A_r' (x t) (errorCoord (X t) (x t)) i)
              (u t i)) t := by
  let v := mismatchedIdealClosedLoopRHS S α_r α_r' α_p β_r β_r' β_p ε A_p A_r A_r' k
  have hv :=
    lipschitzWith_mismatchedIdealClosedLoopRHS hS hL α_r α_r' α_p β_r β_r' β_p ε A_p A_r A_r' k
  let z₀ : ClosedLoopState N := ((X₀, Y₀), ((x₀, y₀), u₀))
  let z : ℝ → ClosedLoopState N := fun t => ODE.globalSolution v hv z₀ (t - t₀)
  have hz0 : z t₀ = z₀ := by dsimp only [z]; rw [sub_self, ODE.globalSolution_zero]
  have hz : ∀ t : ℝ, HasDerivAt z (v (z t)) t := fun t =>
    (ODE.hasDerivAt_globalSolution v hv z₀ (t - t₀)).comp_sub_const t t₀
  refine ⟨fun t => (z t).2.2, fun t => (z t).2.1.1, fun t => (z t).2.1.2,
    fun t => (z t).1.1, fun t => (z t).1.2,
    congrArg (fun p : ClosedLoopState N => p.1.1) hz0,
    congrArg (fun p : ClosedLoopState N => p.1.2) hz0,
    congrArg (fun p : ClosedLoopState N => p.2.1.1) hz0,
    congrArg (fun p : ClosedLoopState N => p.2.1.2) hz0,
    congrArg (fun p : ClosedLoopState N => p.2.2) hz0,
    fun t _ i => ?_, fun t i => ?_⟩
  · have href := hasDerivAt_fst_comp (hz t)
    have hplant := hasDerivAt_fst_comp (hasDerivAt_snd_comp (hz t))
    exact ⟨hasDerivAt_coord (hasDerivAt_fst_comp href) i,
      hasDerivAt_coord (hasDerivAt_snd_comp href) i,
      hasDerivAt_coord (hasDerivAt_fst_comp hplant) i,
      hasDerivAt_coord (hasDerivAt_snd_comp hplant) i⟩
  · exact hasDerivAt_coord (hasDerivAt_snd_comp (hasDerivAt_snd_comp (hz t))) i

/-- **Global existence for the ideal closed-loop system (`\eqref{Eq:ClosedLoop_Ideal}`)**:
for every globally $L$-Lipschitz activation $S : \mathbb{R} \to \mathbb{R}$, parameters
$\alpha_r, \alpha_p, \beta_r, \beta_p, \varepsilon \in \mathbb{R}$, adjacency matrices
$A_p, A_r \in \mathbb{R}^{N \times N}$, gains $k : \mathrm{Fin}\,N \to \mathbb{R}$, and initial
state $(X_0, Y_0, x_0, y_0, u_0)$ at $t_0 \in \mathbb{R}$, there exists a global solution
$(u, x, y, X, Y)$ defined on all of $\mathbb{R}$ matching the initial condition at $t_0$. -/
theorem exists_isIdealClosedLoopSolution {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_p β_r β_p ε t₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ)
    (X₀ Y₀ x₀ y₀ u₀ : Fin N → ℝ) :
    ∃ u x y X Y : ℝ → Fin N → ℝ,
      X t₀ = X₀ ∧ Y t₀ = Y₀ ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧ u t₀ = u₀ ∧
        IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r k u x y X Y Set.univ := by
  rcases exists_isMismatchedIdealClosedLoopSolution hS hL α_r α_r α_p β_r β_r β_p ε t₀
      A_p A_r A_r k X₀ Y₀ x₀ y₀ u₀ with
    ⟨u, x, y, X, Y, hX, hY, hx, hy, hu, hcl, had⟩
  exact ⟨u, x, y, X, Y, hX, hY, hx, hy, hu, ⟨hcl, fun t _ i => had t i⟩⟩

/-- **Global existence for the general closed-loop system (`\eqref{Eq:ClosedLoop_General}`)**:
given globally $L$-Lipschitz activation $S$ and initial state $(X_0, Y_0, x_0, y_0, u_0)$ at $t_0$,
there exists a global feedback control trajectory $(u, x, y, X, Y)$ satisfying
`IsClosedLoopControlSolution` on all of $\mathbb{R}$. -/
theorem exists_isClosedLoopControlSolution {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_p β_r β_p ε t₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X₀ Y₀ x₀ y₀ u₀ : Fin N → ℝ) :
    ∃ u x y X Y : ℝ → Fin N → ℝ,
      X t₀ = X₀ ∧ Y t₀ = Y₀ ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧ u t₀ = u₀ ∧
        IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y Set.univ := by
  rcases exists_isIdealClosedLoopSolution hS hL α_r α_p β_r β_p ε t₀ A_p A_r (fun _ => 1)
      X₀ Y₀ x₀ y₀ u₀ with
    ⟨u, x, y, X, Y, hX, hY, hx, hy, hu, hsol⟩
  exact ⟨u, x, y, X, Y, hX, hY, hx, hy, hu, hsol.1⟩

private def hebbianClosedLoopRHS {N : ℕ} (S : ℝ → ℝ) (α_r α_p β_r β_p ε τ lam k : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (p : ClosedLoopState N) : ClosedLoopState N :=
  ((staticFastRHS S α_r β_r A_r p.1.1 p.1.2, staticSlowRHS ε p.1.1 p.1.2),
   ((closedLoopPlantFastRHS S α_p β_p A_p p.2.1.1 p.2.1.2 p.2.2,
     staticSlowRHS ε p.2.1.1 p.2.1.2),
    fun i => hebbianControllerRHS τ lam k (errorCoord p.1.1 p.2.1.1 i) (p.2.2 i)))

private theorem dist_hebbianAdaptRHS_le {N : ℕ} (τ lam k : ℝ)
    (p q : ClosedLoopState N) :
    dist (fun i => hebbianControllerRHS τ lam k (errorCoord p.1.1 p.2.1.1 i) (p.2.2 i))
      (fun i => hebbianControllerRHS τ lam k (errorCoord q.1.1 q.2.1.1 i) (q.2.2 i)) ≤
      (|τ| * (|lam| + 2 * |k|)) * dist p q := by
  have hX : dist p.1.1 q.1.1 ≤ dist p q := (dist_fst_le p.1 q.1).trans (dist_fst_le p q)
  have hx : dist p.2.1.1 q.2.1.1 ≤ dist p q :=
    (dist_fst_le p.2.1 q.2.1).trans ((dist_fst_le p.2 q.2).trans (dist_snd_le p q))
  have hu : dist p.2.2 q.2.2 ≤ dist p q := (dist_snd_le p.2 q.2).trans (dist_snd_le p q)
  rw [dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have hXi : |p.1.1 i - q.1.1 i| ≤ dist p q := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist p.1.1 q.1.1 i).trans hX
  have hxi : |p.2.1.1 i - q.2.1.1 i| ≤ dist p q := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist p.2.1.1 q.2.1.1 i).trans hx
  have hui : |p.2.2 i - q.2.2 i| ≤ dist p q := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist p.2.2 q.2.2 i).trans hu
  have hdiff : hebbianControllerRHS τ lam k (errorCoord p.1.1 p.2.1.1 i) (p.2.2 i) -
      hebbianControllerRHS τ lam k (errorCoord q.1.1 q.2.1.1 i) (q.2.2 i) =
      τ * (-lam * (p.2.2 i - q.2.2 i) +
        k * ((p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i))) := by
    simp only [hebbianControllerRHS_def, errorCoord_apply]; ring
  calc |hebbianControllerRHS τ lam k (errorCoord p.1.1 p.2.1.1 i) (p.2.2 i) -
        hebbianControllerRHS τ lam k (errorCoord q.1.1 q.2.1.1 i) (q.2.2 i)|
    _ = |τ| * |-lam * (p.2.2 i - q.2.2 i) +
          k * ((p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i))| := by rw [hdiff, abs_mul]
    _ ≤ |τ| * (|lam| * |p.2.2 i - q.2.2 i| +
          |k| * |(p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i)|) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)
        calc |-lam * (p.2.2 i - q.2.2 i) +
              k * ((p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i))|
          _ ≤ |-lam * (p.2.2 i - q.2.2 i)| +
                |k * ((p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i))| := abs_add_le _ _
          _ = |lam| * |p.2.2 i - q.2.2 i| +
                |k| * |(p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i)| := by
              rw [abs_mul (-lam), abs_neg lam, abs_mul k]
    _ ≤ (|τ| * (|lam| + 2 * |k|)) * dist p q := by
        have h1 : |lam| * |p.2.2 i - q.2.2 i| ≤ |lam| * dist p q :=
          mul_le_mul_of_nonneg_left hui (abs_nonneg lam)
        have h2 : |k| * |(p.1.1 i - q.1.1 i) - (p.2.1.1 i - q.2.1.1 i)| ≤
            |k| * (dist p q + dist p q) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hXi hxi)) (abs_nonneg k)
        nlinarith [abs_nonneg τ]

private noncomputable def hebbianClosedLoopLipConst {N : ℕ}
    (L α_r α_p β_r β_p ε τ lam k : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  max
    (max (2 + L * (|α_r| + |β_r| * matrixAbsNorm A_r)) (2 * |ε|))
    (max
      (max (2 + L * (|α_p| + |β_p| * matrixAbsNorm A_p + 1)) (2 * |ε|))
      (|τ| * (|lam| + 2 * |k|)))

private theorem lipschitzWith_hebbianClosedLoopRHS {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_p β_r β_p ε τ lam k : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) :
    LipschitzWith (Real.toNNReal (hebbianClosedLoopLipConst L α_r α_p β_r β_p ε τ lam k A_p A_r))
      (hebbianClosedLoopRHS S α_r α_p β_r β_p ε τ lam k A_p A_r) := by
  refine LipschitzWith.of_dist_le' fun p q => ?_
  set K := hebbianClosedLoopLipConst L α_r α_p β_r β_p ε τ lam k A_p A_r
  refine dist_closedLoopCore_le hS hL α_r α_p β_r β_p ε A_p A_r _ _ K
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    p q ?_
  exact (dist_hebbianAdaptRHS_le τ lam k p q).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

/-- **Global existence for the Hebbian closed-loop system (`\eqref{Eq:ClosedLoop_General}` +
`\eqref{eq:u_hebbian}`)**: for every globally $L$-Lipschitz activation
$S : \mathbb{R} \to \mathbb{R}$, parameters
$\alpha_r, \alpha_p, \beta_r, \beta_p, \varepsilon, \tau, \lambda, k \in \mathbb{R}$, adjacency
matrices $A_p, A_r \in \mathbb{R}^{N \times N}$, and initial state $(X_0, Y_0, x_0, y_0, u_0)$ at
$t_0 \in \mathbb{R}$, there exists a global solution $(u, x, y, X, Y)$ defined on all of
$\mathbb{R}$ matching the initial condition at $t_0$. -/
theorem exists_isHebbianClosedLoopSolution {N : ℕ} {S : ℝ → ℝ} {L : ℝ}
    (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_p β_r β_p ε τ lam k t₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X₀ Y₀ x₀ y₀ u₀ : Fin N → ℝ) :
    ∃ u x y X Y : ℝ → Fin N → ℝ,
      X t₀ = X₀ ∧ Y t₀ = Y₀ ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧ u t₀ = u₀ ∧
        IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε τ lam k A_p A_r u x y X Y Set.univ := by
  let v := hebbianClosedLoopRHS S α_r α_p β_r β_p ε τ lam k A_p A_r
  have hv := lipschitzWith_hebbianClosedLoopRHS hS hL α_r α_p β_r β_p ε τ lam k A_p A_r
  let z₀ : ClosedLoopState N := ((X₀, Y₀), ((x₀, y₀), u₀))
  let z : ℝ → ClosedLoopState N := fun t => ODE.globalSolution v hv z₀ (t - t₀)
  have hz0 : z t₀ = z₀ := by
    dsimp only [z]
    rw [sub_self, ODE.globalSolution_zero]
  have hz : ∀ t : ℝ, HasDerivAt z (v (z t)) t := fun t =>
    (ODE.hasDerivAt_globalSolution v hv z₀ (t - t₀)).comp_sub_const t t₀
  refine ⟨fun t => (z t).2.2, fun t => (z t).2.1.1, fun t => (z t).2.1.2,
    fun t => (z t).1.1, fun t => (z t).1.2,
    congrArg (fun p : ClosedLoopState N => p.1.1) hz0,
    congrArg (fun p : ClosedLoopState N => p.1.2) hz0,
    congrArg (fun p : ClosedLoopState N => p.2.1.1) hz0,
    congrArg (fun p : ClosedLoopState N => p.2.1.2) hz0,
    congrArg (fun p : ClosedLoopState N => p.2.2) hz0,
    ⟨fun t _ i => ?_, fun t _ i => ?_⟩⟩
  · have href := hasDerivAt_fst_comp (hz t)
    have hplant := hasDerivAt_fst_comp (hasDerivAt_snd_comp (hz t))
    exact ⟨hasDerivAt_coord (hasDerivAt_fst_comp href) i,
      hasDerivAt_coord (hasDerivAt_snd_comp href) i,
      hasDerivAt_coord (hasDerivAt_fst_comp hplant) i,
      hasDerivAt_coord (hasDerivAt_snd_comp hplant) i⟩
  · exact hasDerivAt_coord (hasDerivAt_snd_comp (hasDerivAt_snd_comp (hz t))) i

end Papers.arxiv_2410_19857

