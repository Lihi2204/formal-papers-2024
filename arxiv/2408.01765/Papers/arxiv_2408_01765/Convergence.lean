module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlu Zhang, Yansha Deng, Toktam Mahmoodi,
   "Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated Learning",
   arXiv:2408.01765 (v1), https://arxiv.org/abs/2408.01765, DOI:
   https://doi.org/10.1109/GLOBECOM52923.2024.10901166. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01765.SystemModel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis and Counterexamples for Pruned TT-Fed

Formalizes Section III.A (Eqs. (14)–(19)) of Xinlu Zhang, Yansha Deng, and Toktam
Mahmoodi, *Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated
Learning* (`arXiv:2408.01765v1`):

1. **Standing assumptions (Eqs. (14)–(17))**: $L$-smoothness (`IsLSmooth`),
   bounded global model drift (`BoundedGlobalDrift`), bounded local gradient drift
   (`BoundedLocalDrift`), and bounded pruning-induced noise (`BoundedPruningNoise`).
2. **Literal Theorem 1 bound (Eqs. (18)–(19)) and counterexamples**: defines
   `omega1`, `omega2`, and `theorem1UpperBound`, and constructs explicit counterexamples showing
   that the literal statement of Theorem 1 fails under all standing assumptions when either (a) no
   step-size upper bound is imposed on $\xi$, (b) the paper's heuristic tier weights
   (Eq. (5)) assign zero weight to every active tier in early rounds, or (c) weight-space pruning
   noise shifts the model by $O(\sqrt{\rho_{m, k}} D)$ in a single step while `theorem1UpperBound`
   scales the pruning term by $\xi (S_m^2 / D_m^2)$.
3. **Repaired $L$-smoothness descent and multi-tier pruned convergence**: proves the quadratic
   upper bound `descent_lemma_of_lipschitz_gradient` via the fundamental theorem of calculus,
   the general telescoping bound `repaired_convergence_bound`, and the asynchronous stale-anchored
   multi-tier pruned TT-Fed expected gradient-norm convergence bound
   `ttfed_pruned_convergence_bound` (together with its $\xi = 1/(2 L)$ specialization
   `ttfed_pruned_convergence_bound_half_inv_L`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_01765.IsLSmooth`, `BoundedGlobalDrift`, `BoundedLocalDrift`,
  `BoundedPruningNoise`
- `Papers.arxiv_2408_01765.omega1`, `omega2`, `theorem1UpperBound`
- `Papers.arxiv_2408_01765.theorem1_counterexample_large_step`,
  `theorem1_counterexample_early_rounds`, `theorem1_counterexample_pruning_scaling`
- `Papers.arxiv_2408_01765.descent_lemma_of_lipschitz_gradient`,
  `repaired_convergence_bound`, `applyEuclideanMask`,
  `ttfed_pruned_convergence_bound`, `ttfed_pruned_convergence_bound_half_inv_L`,
  `ttfed_pruned_convergence_nonvacuity_witness`

## Source correspondence

Anchored to `conference_main.tex`:
- Section III.A (Eqs. (14)–(17)): `IsLSmooth`, `BoundedGlobalDrift`,
  `BoundedLocalDrift`, `BoundedPruningNoise`.
- Section III.A Theorem 1 (Eqs. (18)–(19)): `omega1`, `omega2`,
  `theorem1UpperBound`, `theorem1_counterexample_large_step`,
  `theorem1_counterexample_early_rounds`, `theorem1_counterexample_pruning_scaling`,
  `descent_lemma_of_lipschitz_gradient`, `repaired_convergence_bound`,
  `ttfed_pruned_convergence_bound`, `ttfed_pruned_convergence_bound_half_inv_L`.

## Formalization notes

Theorem 1 (Eq. (18)) as stated in `arXiv:2408.01765v1` omits an upper bound on the step
parameter $\xi$, omits a positive weight lower bound on active tiers, and scales weight-space
pruning noise by $\xi S_m^2 / D_m^2$; these failure modes are demonstrated formally below and
repaired in `ttfed_pruned_convergence_bound`. (See `README.md#formalization-notes`.)
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2408_01765

/-! ### 1. Standing Convergence Assumptions (Eqs. (14)–(17)) -/

/-- $L$-smoothness of the global objective:
$\|\nabla F(w_1) - \nabla F(w_2)\| \le L \|w_1 - w_2\|$. -/
def IsLSmooth {E : Type*} [SeminormedAddCommGroup E] (grad : E → E) (L : ℝ) : Prop :=
  ∀ w₁ w₂ : E, ‖grad w₁ - grad w₂‖ ≤ L * ‖w₁ - w₂‖

/-- Definitional unfolding of `IsLSmooth`. -/
theorem isLSmooth_def {E : Type*} [SeminormedAddCommGroup E] (grad : E → E) (L : ℝ) :
    IsLSmooth grad L = ∀ w₁ w₂ : E, ‖grad w₁ - grad w₂‖ ≤ L * ‖w₁ - w₂‖ := by rfl

/-- Bounded global model drift across $m$ rounds:
$\langle w_{\mathrm{G}}^{k-m} - w_{\mathrm{G}}^{k-1}, \nabla F(w_{\mathrm{G}}^{k-1}) \rangle
\le \delta \|\nabla F(w_{\mathrm{G}}^{k-1})\|^2$ and
$\|w_{\mathrm{G}}^{k-m} - w_{\mathrm{G}}^{k-1}\| \le \varepsilon$. -/
def BoundedGlobalDrift {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    (wPast wPrev gradPrev : E) (δ eps : ℝ) : Prop :=
  ⟪wPast - wPrev, gradPrev⟫ ≤ δ * ‖gradPrev‖ ^ 2 ∧ ‖wPast - wPrev‖ ≤ eps

/-- Definitional unfolding of `BoundedGlobalDrift`. -/
theorem boundedGlobalDrift_def {E : Type*} [SeminormedAddCommGroup E] [Inner ℝ E]
    (wPast wPrev gradPrev : E) (δ eps : ℝ) :
    BoundedGlobalDrift wPast wPrev gradPrev δ eps =
      (⟪wPast - wPrev, gradPrev⟫ ≤ δ * ‖gradPrev‖ ^ 2 ∧ ‖wPast - wPrev‖ ≤ eps) := by rfl

/-- Bounded local gradient drift across $m$ rounds:
$\|\nabla f(w_{\mathrm{G}}^{k-m})\| \le \beta \|\nabla f(w_{\mathrm{G}}^{k-1})\|$ and
$\|\nabla f(w_{\mathrm{G}}^{k-1}) - \nabla f(w_{\mathrm{G}}^{k-m})\| \le \phi$. -/
def BoundedLocalDrift {E : Type*} [SeminormedAddCommGroup E]
    (gradPast gradPrev : E) (β phi : ℝ) : Prop :=
  ‖gradPast‖ ≤ β * ‖gradPrev‖ ∧ ‖gradPrev - gradPast‖ ≤ phi

/-- Definitional unfolding of `BoundedLocalDrift`. -/
theorem boundedLocalDrift_def {E : Type*} [SeminormedAddCommGroup E]
    (gradPast gradPrev : E) (β phi : ℝ) :
    BoundedLocalDrift gradPast gradPrev β phi =
      (‖gradPast‖ ≤ β * ‖gradPrev‖ ∧ ‖gradPrev - gradPast‖ ≤ phi) := by rfl

/-- Bounded pruning-induced noise variance:
$\mathbb{E}\|\boldsymbol{w} - \boldsymbol{w} \odot \boldsymbol{m}\|^2 \le \rho_{m, k} D^2$. -/
def BoundedPruningNoise (expNoiseSq ρ D : ℝ) : Prop :=
  expNoiseSq ≤ ρ * D ^ 2

/-- Definitional unfolding of `BoundedPruningNoise`. -/
theorem boundedPruningNoise_def (expNoiseSq ρ D : ℝ) :
    BoundedPruningNoise expNoiseSq ρ D = (expNoiseSq ≤ ρ * D ^ 2) := by rfl

/-! ### 2. Literal Theorem 1 Bound (Eqs. (18)–(19)) -/

/-- Auxiliary tier drift sum $\Omega_1$:
$\Omega_1 = \sum_{m=1}^M \frac{S_m^2}{D_m^2} \varepsilon^2$. -/
def omega1 (M : ℕ) (S Dm : ℕ → ℝ) (eps : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (S m ^ 2 / Dm m ^ 2) * eps ^ 2

/-- Definitional unfolding of `omega1`. -/
theorem omega1_def (M : ℕ) (S Dm : ℕ → ℝ) (eps : ℝ) :
    omega1 M S Dm eps = ∑ m ∈ Finset.Icc 1 M, (S m ^ 2 / Dm m ^ 2) * eps ^ 2 := by rfl

/-- Auxiliary cross-tier local drift sum $\Omega_2$:
$\Omega_2 = \sum_{m=1}^M \sum_{j=1, j \neq m}^M S_j^2 \phi^2$. -/
def omega2 (M : ℕ) (S : ℕ → ℝ) (phi : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ (Finset.Icc 1 M).erase m, S j ^ 2 * phi ^ 2

/-- Definitional unfolding of `omega2`. -/
theorem omega2_def (M : ℕ) (S : ℕ → ℝ) (phi : ℝ) :
    omega2 M S phi =
      ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ (Finset.Icc 1 M).erase m, S j ^ 2 * phi ^ 2 := by rfl

/-- Right-hand side upper bound claimed in Theorem 1. -/
def theorem1UpperBound (K M : ℕ) (L δ ξ D eps phi expF0 fStar : ℝ)
    (S Dm : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) : ℝ :=
  (expF0 - fStar) / (1 - 4 * L * δ) +
    ξ * ((3 * L * D ^ 2) / ((1 - 4 * L * δ) * (M : ℝ))) *
      (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, (S m ^ 2 / Dm m ^ 2) * ρ m k) +
    (K : ℝ) * ξ * L * eps ^ 2 / (1 - 4 * L * δ) +
    (ξ * (K : ℝ) / ((1 - 4 * L * δ) * (2 * (M : ℝ)))) *
      (3 * L * omega1 M S Dm eps + ((M : ℝ) - 1) / (L * D ^ 2) * omega2 M S phi)

/-- Definitional unfolding of `theorem1UpperBound`. -/
theorem theorem1UpperBound_def (K M : ℕ) (L δ ξ D eps phi expF0 fStar : ℝ)
    (S Dm : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) :
    theorem1UpperBound K M L δ ξ D eps phi expF0 fStar S Dm ρ =
      (expF0 - fStar) / (1 - 4 * L * δ) +
        ξ * ((3 * L * D ^ 2) / ((1 - 4 * L * δ) * (M : ℝ))) *
          (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, (S m ^ 2 / Dm m ^ 2) * ρ m k) +
        (K : ℝ) * ξ * L * eps ^ 2 / (1 - 4 * L * δ) +
        (ξ * (K : ℝ) / ((1 - 4 * L * δ) * (2 * (M : ℝ)))) *
          (3 * L * omega1 M S Dm eps + ((M : ℝ) - 1) / (L * D ^ 2) * omega2 M S phi) := by rfl

/-! ### 3. Counterexamples to Literal Theorem 1 -/

private lemma hasGradientAt_half_sq (x : ℝ) :
    HasGradientAt (fun w : ℝ ↦ (1 / 2) * w ^ 2) x x := by
  have hmul : HasDerivAt (fun w : ℝ ↦ w * w) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2) * w ^ 2) x x := by
    convert hmul.const_mul (1 / 2 : ℝ) using 1
    · ext w
      ring
    · ring
  exact hd.hasGradientAt'

/-- Counterexample 1 to literal Theorem 1: on $E = \mathbb{R}$ with quadratic loss
$F(w) = \frac{1}{2} w^2$ ($L = 1$, $w^* = 0$, $w^0 = 1$), $K = 1$, $M = 1$, and all standing
assumptions (Eqs. (14)–(17)) satisfied, choosing step size $\xi = 10$ (no upper
bound on $\xi$ is stated in Theorem 1) produces $w_{\mathrm{G}}^1 = 1 - \xi = -9$, so the
left-hand side of Eq. (18) equals $202.5$ and strictly exceeds `theorem1UpperBound`. -/
theorem theorem1_counterexample_large_step :
    let F : ℝ → ℝ := fun w ↦ (1 / 2) * w ^ 2
    let grad : ℝ → ℝ := fun w ↦ w
    let wG : ℕ → ℝ := fun k ↦ if k = 0 then 1 else -9
    let L : ℝ := 1
    let δ : ℝ := 1 / 8
    let eps : ℝ := 1 / 100
    let β : ℝ := 1
    let phi : ℝ := 1 / 100
    let D : ℝ := 1
    let ξ : ℝ := 10
    let S : ℕ → ℝ := fun _ ↦ 1
    let Dm : ℕ → ℝ := fun _ ↦ 1
    let ρ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    0 < L ∧ 0 < δ ∧ δ < 1 / (4 * L) ∧ 0 < eps ∧ 0 < β ∧ 0 < phi ∧ 0 < D ∧ 0 < ξ ∧
    (∀ x, HasGradientAt F (grad x) x) ∧
    IsLSmooth grad L ∧
    (∀ k ∈ Finset.Icc 1 1, ∀ m ∈ Finset.Icc 1 1,
      BoundedGlobalDrift (wG (k - m)) (wG (k - 1)) (grad (wG (k - 1))) δ eps ∧
      BoundedLocalDrift (grad (wG (k - m))) (grad (wG (k - 1))) β phi ∧
      BoundedPruningNoise 0 (ρ m k) D) ∧
    wG 1 = localUpdate (wG 0) ξ (grad (wG 0)) ∧
    theorem1UpperBound 1 1 L δ ξ D eps phi (F (wG 0)) (F 0) S Dm ρ <
      (ξ / (4 * L)) * ∑ k ∈ Finset.Icc 1 1, ‖grad (wG k)‖ ^ 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hasGradientAt_half_sq, ?_, ?_, ?_, ?_⟩
  · intro w₁ w₂
    simp [Real.norm_eq_abs]
  · intro k hk m hm
    rw [Finset.mem_Icc] at hk hm
    have hk1 : k = 1 := by omega
    have hm1 : m = 1 := by omega
    subst hk1 hm1
    rw [boundedGlobalDrift_def, boundedLocalDrift_def, boundedPruningNoise_def]
    simp
  · rw [localUpdate_def]
    norm_num
  · rw [theorem1UpperBound_def, omega1_def, omega2_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.erase_singleton,
      Finset.sum_empty, Nat.cast_one]
    norm_num [Real.norm_eq_abs]

/-- Counterexample 2 to literal Theorem 1: on $E = \mathbb{R}$ with
$F(w) = \frac{1}{2} w^2$ ($L = 1$, $w^* = 0$, $w^0 = 1$), $K = 100$, and $M = 201$, under the
paper's exact heuristic tier weights `tierWeight 201 k m`, every active tier
$m \mid k$ in rounds $k \in \{1, \dots, 100\}$ satisfies $k + m \le 2k \le 200 < 201$ and
therefore receives weight $\alpha_m^k = 0$ (`tierWeight_eq_zero_of_add_le`). Consequently
$w_{\mathrm{G}}^k = 1$ for all $k \le 100$ (`globalAggr_eq_prev_of_active_weight_zero`), all
standing assumptions (Eqs. (14)–(17)) hold with $\xi = 1/4$ and $\delta = 1/8$,
yet the left-hand side of Eq. (18) equals $100 / 16 = 6.25$ and strictly exceeds
`theorem1UpperBound`. -/
theorem theorem1_counterexample_early_rounds :
    let F : ℝ → ℝ := fun w ↦ (1 / 2) * w ^ 2
    let grad : ℝ → ℝ := fun w ↦ w
    let wG : ℕ → ℝ := fun _ ↦ 1
    let L : ℝ := 1
    let δ : ℝ := 1 / 8
    let eps : ℝ := 1 / 1000
    let β : ℝ := 1
    let phi : ℝ := 1 / 1000
    let D : ℝ := 1
    let ξ : ℝ := 1 / 4
    let S : ℕ → ℝ := fun _ ↦ 1
    let Dm : ℕ → ℝ := fun _ ↦ 1
    let ρ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    0 < L ∧ 0 < δ ∧ δ < 1 / (4 * L) ∧ 0 < eps ∧ 0 < β ∧ 0 < phi ∧ 0 < D ∧ 0 < ξ ∧
    (∀ x, HasGradientAt F (grad x) x) ∧
    IsLSmooth grad L ∧
    (∀ k ∈ Finset.Icc 1 100,
      globalAggr 201 k (tierWeight 201 k)
        (fun m ↦ localUpdate (wG (k - m)) ξ (grad (wG (k - m)))) (wG (k - 1)) = wG k) ∧
    (∀ k ∈ Finset.Icc 1 100, ∀ m ∈ Finset.Icc 1 201,
      BoundedGlobalDrift (wG (k - m)) (wG (k - 1)) (grad (wG (k - 1))) δ eps ∧
      BoundedLocalDrift (grad (wG (k - m))) (grad (wG (k - 1))) β phi ∧
      BoundedPruningNoise 0 (ρ m k) D) ∧
    theorem1UpperBound 100 201 L δ ξ D eps phi (F (wG 0)) (F 0) S Dm ρ <
      (ξ / (4 * L)) * ∑ k ∈ Finset.Icc 1 100, ‖grad (wG k)‖ ^ 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hasGradientAt_half_sq, ?_, ?_, ?_, ?_⟩
  · intro w₁ w₂
    simp [Real.norm_eq_abs]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine globalAggr_eq_prev_of_active_weight_zero 201 k (tierWeight 201 k) _ 1 ?_
      (sum_tierWeight_eq_one (by omega) hk.1)
    intro m hm hact
    rw [Finset.mem_Icc] at hm
    rw [tierActive_iff] at hact
    have hle : m ≤ k := Nat.le_of_dvd hk.1 (Nat.dvd_of_mod_eq_zero hact)
    exact tierWeight_eq_zero_of_add_le (by omega)
  · intro k _ m _
    rw [boundedGlobalDrift_def, boundedLocalDrift_def, boundedPruningNoise_def]
    simp
  · rw [theorem1UpperBound_def, omega1_def, omega2_def]
    have hsum_inner : ∀ m ∈ Finset.Icc 1 201,
        ∑ j ∈ (Finset.Icc 1 201).erase m, (1 : ℝ) ^ 2 * (1 / 1000 : ℝ) ^ 2 =
          200 * (1 / 1000 : ℝ) ^ 2 := by
      intro m hm
      rw [Finset.sum_const, Finset.card_erase_of_mem hm]
      norm_num
    rw [Finset.sum_congr rfl hsum_inner]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    norm_num [Real.norm_eq_abs]

private lemma hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (target x : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - target‖ ^ 2) (x - target) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : E ↦ w - target) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const target
  have hsq := (hsub.norm_sq).const_mul (1 / 2 : ℝ)
  convert hsq using 1
  ext v
  simp

/-- Coordinatewise Hadamard pruning mask on `EuclideanSpace ℝ ι`, lifting
`SystemModel.applyPruningMask` to the $L^2$ Hilbert model space. -/
def applyEuclideanMask {ι : Type*} (w : EuclideanSpace ℝ ι) (m : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (applyPruningMask w.ofLp m)

/-- Definitional unfolding of `applyEuclideanMask`. -/
theorem applyEuclideanMask_def {ι : Type*} (w : EuclideanSpace ℝ ι) (m : ι → ℝ) :
    applyEuclideanMask w m = WithLp.toLp 2 (applyPruningMask w.ofLp m) := by rfl

/-- Counterexample 3 to literal Theorem 1: even when BOTH missing conditions ($0 < \xi \le
\alpha_{\min} / (6 L)$ and $\alpha_m^k = 1 \ge \alpha_{\min} > 0$) are enforced alongside
$\delta < 1 / (4 L)$ and all standing assumptions (Eqs. (14)–(17)), weight-space pruning
(Eq. (9)) on $F(w) = \frac{1}{2} \|w - (1, 1)\|^2$ starting at $w^0 = (1, 1) = w^*$ with $K = 1$,
$M = 1$, $S_1 = 1$, $D_1 = 10$, $\xi = 1/6$, $D = 1$, $\rho_{1, 1} = 1$, and mask $(1, 0)$ yields
$\frac{\xi}{4 L} \|\nabla F(w_{\mathrm{G}}^1)\|^2 = 1/24 > \mathrm{theorem1UpperBound}$. This
demonstrates why a sound bound must scale pruning noise by $O(1/\xi + L)$ without the spurious
$S_m^2 / D_m^2$ suppression factor for $D_m > S_m$. -/
theorem theorem1_counterexample_pruning_scaling :
    let target : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2) * ‖w - target‖ ^ 2
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ w - target
    let mask : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let wG : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then target else applyEuclideanMask target mask
    let L : ℝ := 1
    let δ : ℝ := 1 / 8
    let eps : ℝ := 1 / 1000
    let β : ℝ := 1
    let phi : ℝ := 1 / 1000
    let D : ℝ := 1
    let ξ : ℝ := 1 / 6
    let αmin : ℝ := 1
    let S : ℕ → ℝ := fun _ ↦ 1
    let Dm : ℕ → ℝ := fun _ ↦ 10
    let ρ : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    0 < L ∧ 0 < δ ∧ δ < 1 / (4 * L) ∧ 0 < eps ∧ 0 < β ∧ 0 < phi ∧ 0 < D ∧
    0 < ξ ∧ ξ ≤ αmin / (6 * L) ∧ 0 < αmin ∧
    (∀ x, HasGradientAt F (grad x) x) ∧
    IsLSmooth grad L ∧
    (let wL1 := localUpdate (wG 0) ξ (grad (wG 0))
     wG 1 = globalAggr 1 1 (fun _ ↦ 1) (fun _ ↦ applyEuclideanMask wL1 mask) (wG 0) ∧
     BoundedGlobalDrift (wG 0) (wG 0) (grad (wG 0)) δ eps ∧
     BoundedLocalDrift (grad (wG 0)) (grad (wG 0)) β phi ∧
     BoundedPruningNoise (‖wL1 - applyEuclideanMask wL1 mask‖ ^ 2) (ρ 1 1) D) ∧
    theorem1UpperBound 1 1 L δ ξ D eps phi (F (wG 0)) (F target) S Dm ρ <
      (ξ / (4 * L)) * ∑ k ∈ Finset.Icc 1 1, ‖grad (wG k)‖ ^ 2 := by
  dsimp only
  have hnorm_diff :
      ‖applyEuclideanMask (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
          (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) -
        WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, applyEuclideanMask_def, applyPruningMask_apply]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hasGradientAt_half_norm_sq_sub _, ?_, ?_, ?_⟩
  · intro w₁ w₂
    simp [sub_sub_sub_cancel_right]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [globalAggr_def, tierActive_iff, localUpdate_def]
    · rw [boundedGlobalDrift_def]
      simp
    · rw [boundedLocalDrift_def]
      simp
    · rw [boundedPruningNoise_def]
      have hzero_ite :
          (if (0 : ℕ) = 0 then WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) else
            applyEuclideanMask (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
              (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) =
            WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by simp
      rw [hzero_ite, localUpdate_def, sub_self, smul_zero, sub_zero, norm_sub_rev, hnorm_diff]
      norm_num
  · rw [theorem1UpperBound_def, omega1_def, omega2_def]
    have hone_ite :
        (if (1 : ℕ) = 0 then WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) else
          applyEuclideanMask (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
            (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) =
          applyEuclideanMask (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
            (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by simp
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.erase_singleton,
      Finset.sum_empty, Nat.cast_one, hone_ite, hnorm_diff]
    norm_num [sub_self]

/-! ### 4. Repaired $L$-Smoothness Descent and Multi-Tier Pruned Convergence -/

/-- Quadratic upper bound (descent lemma) for functions with $L$-Lipschitz gradient on any real
inner product space, proved via the fundamental theorem of calculus along the segment
$t \mapsto x + t (y - x)$ over $[0, 1]$. -/
theorem descent_lemma_of_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {grad : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt F (grad x) x) (hL : IsLSmooth grad L) (hL0 : 0 ≤ L)
    (x y : E) :
    F y ≤ F x + ⟪grad x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  set d : E := y - x
  have hgrad_lip : LipschitzWith (Real.toNNReal L) grad := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simpa [dist_eq_norm, Real.coe_toNNReal L hL0] using hL u v
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ F (x + s • d)) ⟪grad (x + t • d), d⟫ t := by
    intro t
    have hseg : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have hf : HasFDerivAt F (InnerProductSpace.toDual ℝ E (grad (x + t • d))) (x + t • d) :=
      hasGradientAt_iff_hasFDerivAt.mp (hgrad (x + t • d))
    have hcomp := hf.comp_hasDerivAt t hseg
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hcont_integrand : Continuous (fun t : ℝ ↦ ⟪grad (x + t • d), d⟫) :=
    (hgrad_lip.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ⟪grad (x + t • d), d⟫)
      MeasureTheory.volume 0 1 := hcont_integrand.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (L * ‖d‖ ^ 2) * t)
      MeasureTheory.volume 0 1 := (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, ⟪grad (x + t • d), d⟫ = F y - F x := by
    simpa [d] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint1
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪grad (x + t • d), d⟫ ≤ ⟪grad x, d⟫ + (L * ‖d‖ ^ 2) * t := by
    intro t ht
    have hdiff : ⟪grad (x + t • d), d⟫ - ⟪grad x, d⟫ = ⟪grad (x + t • d) - grad x, d⟫ := by
      rw [inner_sub_left]
    have hcs : ⟪grad (x + t • d) - grad x, d⟫ ≤ ‖grad (x + t • d) - grad x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip : ‖grad (x + t • d) - grad x‖ ≤ L * (t * ‖d‖) := by
      calc
        ‖grad (x + t • d) - grad x‖ ≤ L * ‖(x + t • d) - x‖ := hL (x + t • d) x
        _ = L * (t * ‖d‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hmul : ‖grad (x + t • d) - grad x‖ * ‖d‖ ≤ (L * ‖d‖ ^ 2) * t :=
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg d)).trans_eq (by ring)
    linarith
  have hint_rhs :
      ∫ t in (0 : ℝ)..1, (⟪grad x, d⟫ + (L * ‖d‖ ^ 2) * t) = ⟪grad x, d⟫ + (L / 2) * ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  have hmono :
      ∫ t in (0 : ℝ)..1, ⟪grad (x + t • d), d⟫ ≤
        ∫ t in (0 : ℝ)..1, (⟪grad x, d⟫ + (L * ‖d‖ ^ 2) * t) :=
    intervalIntegral.integral_mono_on zero_le_one hint1 (intervalIntegrable_const.add hint2) hbound
  linarith

/-- Telescoping gradient-norm convergence bound for an $L$-smooth objective under inner-product
descent alignment and quadratic step-size control. -/
theorem repaired_convergence_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {grad : E → E} {wG dir : ℕ → E} {driftErr noiseErr : ℕ → ℝ}
    {L ξ c1 c2 fStar : ℝ} (K : ℕ)
    (hgrad : ∀ x, HasGradientAt F (grad x) x) (hL : IsLSmooth grad L)
    (hL0 : 0 < L) (hξ0 : 0 < ξ) (hc1 : c1 ≤ 1 / 2) (hc2 : 0 < c2)
    (hξ : ξ ≤ 1 / (2 * L * c2)) (hfStar : fStar ≤ F (wG K))
    (hstep : ∀ k < K, wG (k + 1) = wG k - ξ • dir k)
    (halign : ∀ k < K, ⟪grad (wG k), dir k⟫ ≥ (1 - c1) * ‖grad (wG k)‖ ^ 2 - driftErr k)
    (hnorm : ∀ k < K, ‖dir k‖ ^ 2 ≤ c2 * ‖grad (wG k)‖ ^ 2 + noiseErr k) :
    (ξ / 4) * ∑ k ∈ Finset.range K, ‖grad (wG k)‖ ^ 2 ≤
      F (wG 0) - fStar +
        ∑ k ∈ Finset.range K, (ξ * driftErr k + (L * ξ ^ 2 / 2) * noiseErr k) := by
  have hstep_bound : ∀ k ∈ Finset.range K,
      (ξ / 4) * ‖grad (wG k)‖ ^ 2 ≤
        (F (wG k) - F (wG (k + 1))) + (ξ * driftErr k + (L * ξ ^ 2 / 2) * noiseErr k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdesc := descent_lemma_of_lipschitz_gradient hgrad hL hL0.le (wG k) (wG (k + 1))
    rw [hstep k hk, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg hξ0.le, mul_pow, ← hstep k hk] at hdesc
    have h1 : -(ξ * ⟪grad (wG k), dir k⟫) ≤
        -(ξ * (1 - c1) * ‖grad (wG k)‖ ^ 2) + ξ * driftErr k := by
      have ha := mul_le_mul_of_nonneg_left (halign k hk) hξ0.le; linarith
    have h2 : (L / 2) * (ξ ^ 2 * ‖dir k‖ ^ 2) ≤
        (L / 2 * (ξ ^ 2 * c2)) * ‖grad (wG k)‖ ^ 2 + (L * ξ ^ 2 / 2) * noiseErr k := by
      have hb := mul_le_mul_of_nonneg_left (hnorm k hk) (sq_nonneg ξ)
      have hc := mul_le_mul_of_nonneg_left hb (div_nonneg hL0.le (by norm_num : (0 : ℝ) ≤ 2))
      linarith
    have hc1_term : (ξ / 2) * ‖grad (wG k)‖ ^ 2 ≤ ξ * (1 - c1) * ‖grad (wG k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hξ_mul : ξ * (2 * L * c2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hξ
    have hc2_term : (L / 2 * (ξ ^ 2 * c2)) * ‖grad (wG k)‖ ^ 2 ≤
        (ξ / 4) * ‖grad (wG k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum hstep_bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub'] at hsum; linarith

private lemma norm_sq_add_ten_ninths_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ (10 / 9 : ℝ) * ‖a‖ ^ 2 + 10 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - 9 * ‖b‖)]

private lemma norm_sq_sum_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → E)
    (hw0 : ∀ m ∈ s, 0 ≤ w m) (hw1 : ∑ m ∈ s, w m ≤ 1) :
    ‖∑ m ∈ s, w m • v m‖ ^ 2 ≤ ∑ m ∈ s, w m * ‖v m‖ ^ 2 := by
  have htri : ‖∑ m ∈ s, w m • v m‖ ≤ ∑ m ∈ s, w m * ‖v m‖ :=
    (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun m hm ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw0 m hm)])
  have hdecomp : ∑ m ∈ s, w m * ‖v m‖ =
      ∑ m ∈ s, Real.sqrt (w m) * (Real.sqrt (w m) * ‖v m‖) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw0 m hm)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun m ↦ Real.sqrt (w m)) (fun m ↦ Real.sqrt (w m) * ‖v m‖)
  have hsq1 : ∑ m ∈ s, Real.sqrt (w m) ^ 2 = ∑ m ∈ s, w m :=
    Finset.sum_congr rfl fun m hm ↦ Real.sq_sqrt (hw0 m hm)
  have hsq2 : ∑ m ∈ s, (Real.sqrt (w m) * ‖v m‖) ^ 2 = ∑ m ∈ s, w m * ‖v m‖ ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by rw [mul_pow, Real.sq_sqrt (hw0 m hm)]
  have hnonneg : 0 ≤ ∑ m ∈ s, w m * ‖v m‖ ^ 2 :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw0 m hm) (sq_nonneg _)
  calc
    ‖∑ m ∈ s, w m • v m‖ ^ 2 ≤ (∑ m ∈ s, w m * ‖v m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = (∑ m ∈ s, Real.sqrt (w m) * (Real.sqrt (w m) * ‖v m‖)) ^ 2 := by rw [hdecomp]
    _ ≤ (∑ m ∈ s, Real.sqrt (w m) ^ 2) * (∑ m ∈ s, (Real.sqrt (w m) * ‖v m‖) ^ 2) := hcs
    _ = (∑ m ∈ s, w m) * (∑ m ∈ s, w m * ‖v m‖ ^ 2) := by rw [hsq1, hsq2]
    _ ≤ 1 * (∑ m ∈ s, w m * ‖v m‖ ^ 2) := mul_le_mul_of_nonneg_right hw1 hnonneg
    _ = ∑ m ∈ s, w m * ‖v m‖ ^ 2 := one_mul _

private lemma globalAggr_sub_prev {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M k : ℕ) (α : ℕ → ℝ) (wTier : ℕ → E) (wPrev : E)
    (hsum : ∑ m ∈ Finset.Icc 1 M, α m = 1) :
    globalAggr M k α wTier wPrev - wPrev =
      ∑ m ∈ Finset.Icc 1 M, (if tierActive k m then α m else 0) • (wTier m - wPrev) := by
  have hwPrev : wPrev = ∑ m ∈ Finset.Icc 1 M, α m • wPrev := by
    rw [← Finset.sum_smul, hsum, one_smul]
  rw [globalAggr_def]
  conv_lhs =>
    arg 2
    rw [hwPrev]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · exact (smul_sub _ _ _).symm
  · simp

private lemma sum_Icc_sub_pred (K : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, (a (k - 1) - a k) = a 0 - a K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hmem : K + 1 ∉ Finset.Icc 1 K := by simp
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert hmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma ttfed_pointwise_step_bound {U ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradLocal : U → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {wG : ℕ → EuclideanSpace ℝ ι} {mask : ℕ → ℕ → U → ι → ℝ}
    {S : ℕ → Finset U} {Du : U → ℝ} {α : ℕ → ℝ}
    {L δ eps β phi σHet ξ αmin : ℝ} (M k : ℕ)
    (hM : 1 ≤ M) (_hk1 : 1 ≤ k)
    (hgrad : ∀ x, HasGradientAt F (grad x) x) (hL : IsLSmooth grad L)
    (hL0 : 0 < L) (hξ0 : 0 < ξ) (_hαmin0 : 0 < αmin) (hβ0 : 0 ≤ β) (_hσ0 : 0 ≤ σHet)
    (hmargin : 0 < (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ)
    (hDu_nonneg : ∀ m ∈ Finset.Icc 1 M, ∀ u ∈ S m, 0 ≤ Du u)
    (hDm_pos : ∀ m ∈ Finset.Icc 1 M, 0 < ∑ u ∈ S m, Du u)
    (hα_nonneg : ∀ m ∈ Finset.Icc 1 M, 0 ≤ α m)
    (hα_sum : ∑ m ∈ Finset.Icc 1 M, α m = 1)
    (hα_active : ∀ m ∈ Finset.Icc 1 M, tierActive k m → αmin ≤ α m)
    (hstep : wG k = globalAggr M k α
      (fun m ↦ intraTierAggr (S m) Du
        (fun u ↦ applyEuclideanMask
          (localUpdate (wG (k - m)) ξ (gradLocal u (wG (k - m)))) (mask k m u)))
      (wG (k - 1)))
    (hglobal : ∀ m ∈ Finset.Icc 1 M, tierActive k m →
      BoundedGlobalDrift (wG (k - m)) (wG (k - 1)) (grad (wG (k - 1))) δ eps)
    (hlocal : ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m,
      BoundedLocalDrift (gradLocal u (wG (k - m))) (gradLocal u (wG (k - 1))) β phi)
    (hhet : ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m,
      ‖gradLocal u (wG (k - 1)) - grad (wG (k - 1))‖ ≤ σHet) :
    let wAct : ℕ → ℝ := fun m ↦ if tierActive k m then α m else 0
    let errSq : ℕ → U → ℝ := fun m u ↦
      ‖localUpdate (wG (k - m)) ξ (gradLocal u (wG (k - m))) -
        applyEuclideanMask
          (localUpdate (wG (k - m)) ξ (gradLocal u (wG (k - m)))) (mask k m u)‖ ^ 2
    ((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin *
        ‖grad (wG (k - 1))‖ ^ 2 ≤
      (F (wG (k - 1)) - F (wG k)) +
        ∑ m ∈ Finset.Icc 1 M, wAct m *
          ((4 / ξ + 10 * L) *
              (∑ u ∈ S m, (Du u / ∑ v ∈ S m, Du v) * errSq m u) +
            10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
            (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
  intro wAct errSq
  set wPrev := wG (k - 1)
  set gPrev := grad wPrev
  let wLocal : ℕ → U → EuclideanSpace ℝ ι := fun m u ↦
    localUpdate (wG (k - m)) ξ (gradLocal u (wG (k - m)))
  let wPruned : ℕ → U → EuclideanSpace ℝ ι := fun m u ↦
    applyEuclideanMask (wLocal m u) (mask k m u)
  let eVec : ℕ → U → EuclideanSpace ℝ ι := fun m u ↦ wPruned m u - wLocal m u
  let pWt : ℕ → U → ℝ := fun m u ↦ Du u / ∑ v ∈ S m, Du v
  let gBar : ℕ → EuclideanSpace ℝ ι := fun m ↦ ∑ u ∈ S m, pWt m u • gradLocal u (wG (k - m))
  let eBar : ℕ → EuclideanSpace ℝ ι := fun m ↦ ∑ u ∈ S m, pWt m u • eVec m u
  let Δ : ℕ → EuclideanSpace ℝ ι := fun m ↦ wG (k - m) - wPrev
  let dTier : ℕ → EuclideanSpace ℝ ι := fun m ↦ Δ m - ξ • gBar m + eBar m
  have hp_nonneg : ∀ m ∈ Finset.Icc 1 M, ∀ u ∈ S m, 0 ≤ pWt m u := fun m hm u hu ↦
    div_nonneg (hDu_nonneg m hm u hu) (hDm_pos m hm).le
  have hp_sum : ∀ m ∈ Finset.Icc 1 M, ∑ u ∈ S m, pWt m u = 1 := by
    intro m hm
    dsimp [pWt]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hDm_pos m hm).ne'
  have htier_sub : ∀ m ∈ Finset.Icc 1 M,
      intraTierAggr (S m) Du (wPruned m) - wPrev = dTier m := by
    intro m hm
    have hconst : intraTierAggr (S m) Du (fun _ ↦ wPrev) = wPrev :=
      intraTierAggr_const (S m) Du (hDm_pos m hm).ne' wPrev
    have hsub : intraTierAggr (S m) Du (wPruned m) - wPrev =
        ∑ u ∈ S m, pWt m u • (wPruned m u - wPrev) := by
      conv_lhs =>
        arg 2
        rw [← hconst]
      rw [intraTierAggr_def, intraTierAggr_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← smul_sub]
    have hterm : ∀ u ∈ S m,
        pWt m u • (wPruned m u - wPrev) =
          pWt m u • (wG (k - m) - wPrev) - pWt m u • (ξ • gradLocal u (wG (k - m))) +
            pWt m u • eVec m u := by
      intro u _
      have hu : wPruned m u - wPrev =
          (wG (k - m) - wPrev) - ξ • gradLocal u (wG (k - m)) + eVec m u := by
        dsimp [eVec, wLocal]
        rw [localUpdate_def]
        abel
      rw [hu, smul_add, smul_sub]
    rw [hsub, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ u ∈ S m, pWt m u • (wG (k - m) - wPrev) = Δ m := by
      rw [← Finset.sum_smul, hp_sum m hm, one_smul]
    have h2 : ∑ u ∈ S m, pWt m u • (ξ • gradLocal u (wG (k - m))) = ξ • gBar m := by
      dsimp [gBar]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ smul_comm _ _ _
    rw [h1, h2]
  have hdiff : wG k - wPrev = ∑ m ∈ Finset.Icc 1 M, wAct m • dTier m := by
    rw [hstep, globalAggr_sub_prev M k α _ wPrev hα_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    dsimp [wAct]
    split_ifs with hact
    · exact congrArg (α m • ·) (htier_sub m hm)
    · simp
  have hwAct_nonneg : ∀ m ∈ Finset.Icc 1 M, 0 ≤ wAct m := fun m hm ↦ by
    dsimp [wAct]; split_ifs <;> [exact hα_nonneg m hm; exact le_rfl]
  have hwAct_sum_le : ∑ m ∈ Finset.Icc 1 M, wAct m ≤ 1 := by
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans hα_sum.le
    dsimp [wAct]
    split_ifs <;> [exact le_rfl; exact hα_nonneg m hm]
  have hαmin_le_sum : αmin ≤ ∑ m ∈ Finset.Icc 1 M, wAct m := by
    have h1mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
    have h1_le := Finset.single_le_sum hwAct_nonneg h1mem
    have h1_eq : wAct 1 = α 1 := by
      dsimp [wAct]
      split_ifs with h
      · rfl
      · exact absurd (tierActive_one k) h
    linarith [hα_active 1 h1mem (tierActive_one k)]
  have htier_step : ∀ m ∈ Finset.Icc 1 M, tierActive k m →
      ⟪gPrev, dTier m⟫ + (L / 2) * ‖dTier m‖ ^ 2 ≤
        -((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2 +
          ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u) +
            10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
            (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
    intro m hm hact
    have hg_drift := hglobal m hm hact
    have heBar_sq : ‖eBar m‖ ^ 2 ≤ ∑ u ∈ S m, pWt m u * errSq m u := by
      have hconv := norm_sq_sum_smul_le (S m) (pWt m) (eVec m)
        (hp_nonneg m hm) (hp_sum m hm).le
      refine hconv.trans_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
      dsimp [errSq, eVec, wPruned, wLocal]
      rw [norm_sub_rev]
    have hgDiff_sq : ‖gBar m - gPrev‖ ^ 2 ≤ 2 * phi ^ 2 + 2 * σHet ^ 2 := by
      have hsub : gBar m - gPrev =
          ∑ u ∈ S m, pWt m u • (gradLocal u (wG (k - m)) - gPrev) := by
        have hg_const : gPrev = ∑ u ∈ S m, pWt m u • gPrev := by
          rw [← Finset.sum_smul, hp_sum m hm, one_smul]
        conv_lhs =>
          arg 2
          rw [hg_const]
        dsimp [gBar]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ (smul_sub _ _ _).symm
      rw [hsub]
      have hconv := norm_sq_sum_smul_le (S m) (pWt m)
        (fun u ↦ gradLocal u (wG (k - m)) - gPrev) (hp_nonneg m hm) (hp_sum m hm).le
      have hterm : ∀ u ∈ S m, pWt m u * ‖gradLocal u (wG (k - m)) - gPrev‖ ^ 2 ≤
          pWt m u * (2 * phi ^ 2 + 2 * σHet ^ 2) := by
        intro u hu
        have hloc := (hlocal m hm hact u hu).2
        have hht := hhet m hm hact u hu
        have htri : ‖gradLocal u (wG (k - m)) - gPrev‖ ≤ phi + σHet := by
          calc
            ‖gradLocal u (wG (k - m)) - gPrev‖ =
                ‖(gradLocal u (wG (k - m)) - gradLocal u wPrev) +
                  (gradLocal u wPrev - gPrev)‖ := by
              rw [sub_add_sub_cancel]
            _ ≤ ‖gradLocal u (wG (k - m)) - gradLocal u wPrev‖ +
                ‖gradLocal u wPrev - gPrev‖ := norm_add_le _ _
            _ ≤ phi + σHet := add_le_add (by simpa [norm_sub_rev] using hloc) hht
        have hsq : ‖gradLocal u (wG (k - m)) - gPrev‖ ^ 2 ≤ (phi + σHet) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : ‖gradLocal u (wG (k - m)) - gPrev‖ ^ 2 ≤ 2 * phi ^ 2 + 2 * σHet ^ 2 := by
          nlinarith [sq_nonneg (phi - σHet)]
        exact mul_le_mul_of_nonneg_left hsq2 (hp_nonneg m hm u hu)
      refine hconv.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      rw [← Finset.sum_mul, hp_sum m hm, one_mul]
    have hgBar_sq : ‖gBar m‖ ^ 2 ≤ β ^ 2 * ((9 / 8 : ℝ) * ‖gPrev‖ ^ 2 + 9 * σHet ^ 2) := by
      have hconv := norm_sq_sum_smul_le (S m) (pWt m)
        (fun u ↦ gradLocal u (wG (k - m))) (hp_nonneg m hm) (hp_sum m hm).le
      have hterm : ∀ u ∈ S m, pWt m u * ‖gradLocal u (wG (k - m))‖ ^ 2 ≤
          pWt m u * (β ^ 2 * ((9 / 8 : ℝ) * ‖gPrev‖ ^ 2 + 9 * σHet ^ 2)) := by
        intro u hu
        have hloc := (hlocal m hm hact u hu).1
        have hht := hhet m hm hact u hu
        have hprev_u : ‖gradLocal u wPrev‖ ≤ ‖gPrev‖ + σHet := by
          calc
            ‖gradLocal u wPrev‖ = ‖gPrev + (gradLocal u wPrev - gPrev)‖ := by
              rw [add_sub_cancel]
            _ ≤ ‖gPrev‖ + ‖gradLocal u wPrev - gPrev‖ := norm_add_le _ _
            _ ≤ ‖gPrev‖ + σHet := add_le_add_right hht _
        have hnorm_u : ‖gradLocal u (wG (k - m))‖ ≤ β * (‖gPrev‖ + σHet) :=
          hloc.trans (mul_le_mul_of_nonneg_left hprev_u hβ0)
        have hsq_u : ‖gradLocal u (wG (k - m))‖ ^ 2 ≤ (β * (‖gPrev‖ + σHet)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
        have hsq2 : ‖gradLocal u (wG (k - m))‖ ^ 2 ≤
            β ^ 2 * ((9 / 8 : ℝ) * ‖gPrev‖ ^ 2 + 9 * σHet ^ 2) := by
          have h98 : (‖gPrev‖ + σHet) ^ 2 ≤ (9 / 8 : ℝ) * ‖gPrev‖ ^ 2 + 9 * σHet ^ 2 := by
            nlinarith [sq_nonneg (‖gPrev‖ - 8 * σHet)]
          calc
            ‖gradLocal u (wG (k - m))‖ ^ 2 ≤ β ^ 2 * (‖gPrev‖ + σHet) ^ 2 := by
              nlinarith only [hsq_u]
            _ ≤ β ^ 2 * ((9 / 8 : ℝ) * ‖gPrev‖ ^ 2 + 9 * σHet ^ 2) :=
              mul_le_mul_of_nonneg_left h98 (sq_nonneg β)
        exact mul_le_mul_of_nonneg_left hsq2 (hp_nonneg m hm u hu)
      refine hconv.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      rw [← Finset.sum_mul, hp_sum m hm, one_mul]
    have hinner : ⟪gPrev, dTier m⟫ =
        ⟪gPrev, Δ m⟫ - ξ * ‖gPrev‖ ^ 2 + ξ * ⟪gPrev, gPrev - gBar m⟫ + ⟪gPrev, eBar m⟫ := by
      have h1 : ⟪gPrev, dTier m⟫ = ⟪gPrev, Δ m⟫ - ξ * ⟪gPrev, gBar m⟫ + ⟪gPrev, eBar m⟫ := by
        dsimp [dTier]
        rw [inner_add_right, inner_sub_right, inner_smul_right]
      have h2 : ⟪gPrev, gPrev - gBar m⟫ = ‖gPrev‖ ^ 2 - ⟪gPrev, gBar m⟫ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      rw [h1, h2]
      ring
    have hcs_g : ξ * ⟪gPrev, gPrev - gBar m⟫ ≤
        (ξ / 16) * ‖gPrev‖ ^ 2 + 4 * ξ * ‖gBar m - gPrev‖ ^ 2 := by
      have hcs := real_inner_le_norm gPrev (gPrev - gBar m)
      rw [norm_sub_rev] at hcs
      have hy : ‖gPrev‖ * ‖gBar m - gPrev‖ ≤
          (1 / 16 : ℝ) * ‖gPrev‖ ^ 2 + 4 * ‖gBar m - gPrev‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖gPrev‖ - 8 * ‖gBar m - gPrev‖)]
      have hmul := mul_le_mul_of_nonneg_left (hcs.trans hy) hξ0.le
      linarith only [hmul]
    have hcs_e : ⟪gPrev, eBar m⟫ ≤ (ξ / 16) * ‖gPrev‖ ^ 2 + (4 / ξ) * ‖eBar m‖ ^ 2 := by
      have hcs := real_inner_le_norm gPrev (eBar m)
      have hsq : 0 ≤ (ξ * ‖gPrev‖ - 8 * ‖eBar m‖) ^ 2 := sq_nonneg _
      have hy : ξ * (‖gPrev‖ * ‖eBar m‖) ≤
          ξ * ((ξ / 16) * ‖gPrev‖ ^ 2 + (4 / ξ) * ‖eBar m‖ ^ 2) := by
        have hdiv : ξ * (4 / ξ) = 4 := mul_div_cancel₀ 4 hξ0.ne'
        nlinarith only [hsq, hdiv]
      exact hcs.trans (le_of_mul_le_mul_left (by nlinarith only [hy]) hξ0)
    have hquad_d : ‖dTier m‖ ^ 2 ≤
        (10 / 9 : ℝ) * ξ ^ 2 * ‖gBar m‖ ^ 2 + 20 * eps ^ 2 + 20 * ‖eBar m‖ ^ 2 := by
      have hdecomp : dTier m = (-(ξ • gBar m)) + (Δ m + eBar m) := by
        dsimp [dTier]; abel
      rw [hdecomp]
      have htn := norm_sq_add_ten_ninths_le (-(ξ • gBar m)) (Δ m + eBar m)
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hξ0.le, mul_pow] at htn
      have hbe : ‖Δ m + eBar m‖ ^ 2 ≤ 2 * ‖Δ m‖ ^ 2 + 2 * ‖eBar m‖ ^ 2 := by
        have htri := norm_add_le (Δ m) (eBar m)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq, sq_nonneg (‖Δ m‖ - ‖eBar m‖)]
      have hΔ_sq : ‖Δ m‖ ^ 2 ≤ eps ^ 2 := by
        have hle := hg_drift.2
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith only [htn, hbe, hΔ_sq]
    have hquad_scaled : (L / 2) * ‖dTier m‖ ^ 2 ≤
        (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 * ‖gPrev‖ ^ 2 + 5 * L * β ^ 2 * ξ ^ 2 * σHet ^ 2 +
          10 * L * eps ^ 2 + 10 * L * ‖eBar m‖ ^ 2 := by
      have h1 : (L / 2) * ((10 / 9 : ℝ) * ξ ^ 2 * ‖gBar m‖ ^ 2) ≤
          (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 * ‖gPrev‖ ^ 2 + 5 * L * β ^ 2 * ξ ^ 2 * σHet ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hgBar_sq
          (by positivity : 0 ≤ (L / 2) * ((10 / 9 : ℝ) * ξ ^ 2))
        linarith only [hmul]
      have h2 := mul_le_mul_of_nonneg_left hquad_d (div_nonneg hL0.le (by norm_num : (0 : ℝ) ≤ 2))
      linarith only [h1, h2]
    have hξ_gDiff : 4 * ξ * ‖gBar m - gPrev‖ ^ 2 ≤ 8 * ξ * phi ^ 2 + 8 * ξ * σHet ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgDiff_sq (by positivity : 0 ≤ 4 * ξ)
      linarith only [hmul]
    have heBar_coeff : 0 ≤ 4 / ξ + 10 * L := by positivity
    have heBar_bound : (4 / ξ + 10 * L) * ‖eBar m‖ ^ 2 ≤
        (4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u) :=
      mul_le_mul_of_nonneg_left heBar_sq heBar_coeff
    have hdrift_inner := hg_drift.1
    have hinner' : ⟪gPrev, dTier m⟫ =
        ⟪wG (k - m) - wPrev, gPrev⟫ - ξ * ‖gPrev‖ ^ 2 +
          ξ * ⟪gPrev, gPrev - gBar m⟫ + ⟪gPrev, eBar m⟫ := by
      rw [hinner]
      dsimp [Δ]
      rw [real_inner_comm gPrev (wG (k - m) - wPrev)]
    have hsplit1 : (4 / ξ + 10 * L) * ‖eBar m‖ ^ 2 =
        (4 / ξ) * ‖eBar m‖ ^ 2 + 10 * L * ‖eBar m‖ ^ 2 := by ring
    have hsplit2 : (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2 =
        8 * ξ * σHet ^ 2 + 5 * L * β ^ 2 * ξ ^ 2 * σHet ^ 2 := by ring
    have hsplit3 : -((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2 =
        δ * ‖gPrev‖ ^ 2 - ξ * ‖gPrev‖ ^ 2 + (ξ / 16) * ‖gPrev‖ ^ 2 +
          (ξ / 16) * ‖gPrev‖ ^ 2 + (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 * ‖gPrev‖ ^ 2 := by ring
    linarith only [hinner', hdrift_inner, hcs_g, hcs_e, hξ_gDiff, hquad_scaled,
      heBar_bound, hsplit1, hsplit2, hsplit3]
  have hdesc := descent_lemma_of_lipschitz_gradient hgrad hL hL0.le wPrev (wG k)
  rw [hdiff] at hdesc
  have hinner_all : ⟪gPrev, ∑ m ∈ Finset.Icc 1 M, wAct m • dTier m⟫ =
      ∑ m ∈ Finset.Icc 1 M, wAct m * ⟪gPrev, dTier m⟫ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ inner_smul_right _ _ _
  have hnorm_all : ‖∑ m ∈ Finset.Icc 1 M, wAct m • dTier m‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, wAct m * ‖dTier m‖ ^ 2 :=
    norm_sq_sum_smul_le (Finset.Icc 1 M) wAct dTier hwAct_nonneg hwAct_sum_le
  have hsum_terms :
      ∑ m ∈ Finset.Icc 1 M, wAct m * (⟪gPrev, dTier m⟫ + (L / 2) * ‖dTier m‖ ^ 2) ≤
        ∑ m ∈ Finset.Icc 1 M, wAct m *
          (-((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2 +
            ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u) +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    by_cases hact : tierActive k m
    · exact mul_le_mul_of_nonneg_left (htier_step m hm hact) (hwAct_nonneg m hm)
    · dsimp [wAct]
      split_ifs
      simp
  have hdesc_comb :
      F (wG k) - F wPrev ≤
        (∑ m ∈ Finset.Icc 1 M, wAct m) *
            (-((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2) +
          ∑ m ∈ Finset.Icc 1 M, wAct m *
            ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u) +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
    have hsplit :
        ∑ m ∈ Finset.Icc 1 M, wAct m *
            (-((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2 +
              ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u) +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) =
          (∑ m ∈ Finset.Icc 1 M, wAct m) *
              (-((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2) +
            ∑ m ∈ Finset.Icc 1 M, wAct m *
              ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u) +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdesc' : F (wG k) - F wPrev ≤
        ∑ m ∈ Finset.Icc 1 M, wAct m * (⟪gPrev, dTier m⟫ + (L / 2) * ‖dTier m‖ ^ 2) := by
      have hquad :=
        mul_le_mul_of_nonneg_left hnorm_all (div_nonneg hL0.le (by norm_num : (0 : ℝ) ≤ 2))
      rw [Finset.mul_sum] at hquad
      have hcomb : ∑ m ∈ Finset.Icc 1 M, wAct m * (⟪gPrev, dTier m⟫ + (L / 2) * ‖dTier m‖ ^ 2) =
          (∑ m ∈ Finset.Icc 1 M, wAct m * ⟪gPrev, dTier m⟫) +
            ∑ m ∈ Finset.Icc 1 M, (L / 2) * (wAct m * ‖dTier m‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      linarith only [hdesc, hinner_all, hquad, hcomb]
    exact hdesc'.trans (hsum_terms.trans_eq hsplit)
  have hfront :
      ((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin * ‖gPrev‖ ^ 2 ≤
        (∑ m ∈ Finset.Icc 1 M, wAct m) *
          (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * ‖gPrev‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hαmin_le_sum
      (mul_nonneg hmargin.le (sq_nonneg ‖gPrev‖))
    linarith only [hmul]
  linarith only [hdesc_comb, hfront]

/-- Repaired asynchronous multi-tier pruned TT-Fed expected convergence theorem: under
`1 ≤ M`, simplex tier weights with active floor `αmin > 0` (`tierActive k m`), the exact
four-step asynchronous TT-Fed update (`localUpdate`, `applyEuclideanMask` / `applyPruningMask`,
`intraTierAggr`, `globalAggr`) across rounds `k ∈ Finset.Icc 1 K`, Assumptions 1–4
(Eqs. (14)–(17), including expected weight-space pruning noise `BoundedPruningNoise` and
temporal local gradient drift `BoundedLocalDrift`), local-to-global gradient dissimilarity
bound `σHet`, `δ < 1 / (4 * L)`, and step-size/staleness descent margin
`δ < (7 / 8) * ξ - (5 / 8) * L * β ^ 2 * ξ ^ 2`, the expected squared gradient norm sum
$\sum_{k=1}^K \mathbb{E}\|\nabla F(w_{\mathrm{G}}^{k-1})\|^2$ is explicitly bounded in terms of
$\mathbb{E}[F(w_{\mathrm{G}}^0)] - f^*$, $\rho_{m, k} D^2$, $\varepsilon^2$, $\phi^2$, and
$\sigma_{\mathrm{het}}^2$. -/
theorem ttfed_pruned_convergence_bound
    {Ω U ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] [Fintype ι]
    {F : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradLocal : U → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {wG : ℕ → Ω → EuclideanSpace ℝ ι} {mask : ℕ → ℕ → U → Ω → ι → ℝ}
    {S : ℕ → Finset U} {Du : U → ℝ} {α : ℕ → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}
    {L δ eps β phi D σHet ξ αmin fStar : ℝ} (K M : ℕ)
    (hM : 1 ≤ M) (hgrad : ∀ x, HasGradientAt F (grad x) x) (hL : IsLSmooth grad L)
    (hL0 : 0 < L) (hξ0 : 0 < ξ) (hαmin0 : 0 < αmin) (hβ0 : 0 ≤ β) (hσ0 : 0 ≤ σHet)
    (_hδ : δ < 1 / (4 * L))
    (hmargin : δ < (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2)
    (hDu_nonneg : ∀ m ∈ Finset.Icc 1 M, ∀ u ∈ S m, 0 ≤ Du u)
    (hDm_pos : ∀ m ∈ Finset.Icc 1 M, 0 < ∑ u ∈ S m, Du u)
    (hfStar : fStar ≤ ∫ ω, F (wG K ω) ∂μ)
    (hα_nonneg : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 ≤ α k m)
    (hα_sum : ∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, α k m = 1)
    (hα_active : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → αmin ≤ α k m)
    (hstep : ∀ k ∈ Finset.Icc 1 K, ∀ ω,
      wG k ω = globalAggr M k (α k)
        (fun m ↦ intraTierAggr (S m) Du
          (fun u ↦ applyEuclideanMask
            (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω))) (mask k m u ω)))
        (wG (k - 1) ω))
    (hglobal : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ ω,
      BoundedGlobalDrift (wG (k - m) ω) (wG (k - 1) ω) (grad (wG (k - 1) ω)) δ eps)
    (hlocal : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m, ∀ ω,
      BoundedLocalDrift (gradLocal u (wG (k - m) ω)) (gradLocal u (wG (k - 1) ω)) β phi)
    (hhet : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m, ∀ ω,
      ‖gradLocal u (wG (k - 1) ω) - grad (wG (k - 1) ω)‖ ≤ σHet)
    (hprune : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m,
      BoundedPruningNoise
        (∫ ω, ‖localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)) -
          applyEuclideanMask
            (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)))
            (mask k m u ω)‖ ^ 2 ∂μ)
        (ρ m k) D)
    (hF_int : ∀ k ∈ Finset.Icc 0 K, MeasureTheory.Integrable (fun ω ↦ F (wG k ω)) μ)
    (hgrad_int : ∀ k ∈ Finset.Icc 1 K,
      MeasureTheory.Integrable (fun ω ↦ ‖grad (wG (k - 1) ω)‖ ^ 2) μ)
    (hprune_int : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m,
      MeasureTheory.Integrable
        (fun ω ↦ ‖localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)) -
          applyEuclideanMask
            (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)))
            (mask k m u ω)‖ ^ 2) μ) :
    ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ ≤
      (1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin)) *
        ((∫ ω, F (wG 0 ω) ∂μ - fStar) +
          ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
            (if tierActive k m then α k m else 0) *
              ((4 / ξ + 10 * L) * D ^ 2 * ρ m k +
                10 * L * eps ^ 2 +
                8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) := by
  set cDesc : ℝ := (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ
  have hcDesc_pos : 0 < cDesc := sub_pos.mpr hmargin
  let wAct : ℕ → ℕ → ℝ := fun k m ↦ if tierActive k m then α k m else 0
  let pWt : ℕ → U → ℝ := fun m u ↦ Du u / ∑ v ∈ S m, Du v
  have hp_nonneg : ∀ m ∈ Finset.Icc 1 M, ∀ u ∈ S m, 0 ≤ pWt m u := fun m hm u hu ↦
    div_nonneg (hDu_nonneg m hm u hu) (hDm_pos m hm).le
  have hp_sum : ∀ m ∈ Finset.Icc 1 M, ∑ u ∈ S m, pWt m u = 1 := by
    intro m hm
    dsimp [pWt]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hDm_pos m hm).ne'
  have hround : ∀ k ∈ Finset.Icc 1 K,
      cDesc * αmin * (∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ) ≤
        ((∫ ω, F (wG (k - 1) ω) ∂μ) - (∫ ω, F (wG k ω) ∂μ)) +
          ∑ m ∈ Finset.Icc 1 M, wAct k m *
            ((4 / ξ + 10 * L) * D ^ 2 * ρ m k +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    let errSq : ℕ → U → Ω → ℝ := fun m u ω ↦
      ‖localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)) -
        applyEuclideanMask
          (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω))) (mask k m u ω)‖ ^ 2
    let rhsFun : Ω → ℝ := fun ω ↦
      (F (wG (k - 1) ω) - F (wG k ω)) +
        ∑ m ∈ Finset.Icc 1 M, wAct k m *
          ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u ω) +
            10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
            (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)
    have hpt : ∀ ω, cDesc * αmin * ‖grad (wG (k - 1) ω)‖ ^ 2 ≤ rhsFun ω := by
      intro ω
      exact ttfed_pointwise_step_bound (wG := fun j ↦ wG j ω)
        (mask := fun j m u ↦ mask j m u ω) M k hM hk_mem.1 hgrad hL hL0 hξ0 hαmin0 hβ0 hσ0
        hcDesc_pos hDu_nonneg hDm_pos (hα_nonneg k hk) (hα_sum k hk) (hα_active k hk)
        (hstep k hk ω) (fun m hm hact ↦ hglobal k hk m hm hact ω)
        (fun m hm hact u hu ↦ hlocal k hk m hm hact u hu ω)
        (fun m hm hact u hu ↦ hhet k hk m hm hact u hu ω)
    have hint_lhs : MeasureTheory.Integrable
        (fun ω ↦ cDesc * αmin * ‖grad (wG (k - 1) ω)‖ ^ 2) μ :=
      (hgrad_int k hk).const_mul _
    have hint_F_prev : MeasureTheory.Integrable (fun ω ↦ F (wG (k - 1) ω)) μ :=
      hF_int (k - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hint_F_curr : MeasureTheory.Integrable (fun ω ↦ F (wG k ω)) μ :=
      hF_int k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk_mem.2⟩)
    have hint_sum : MeasureTheory.Integrable
        (fun ω ↦ ∑ m ∈ Finset.Icc 1 M, wAct k m *
          ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u ω) +
            10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
            (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) μ := by
      refine MeasureTheory.integrable_finsetSum _ fun m hm ↦ ?_
      by_cases hact : tierActive k m
      · have hint_u : MeasureTheory.Integrable
            (fun ω ↦ ∑ u ∈ S m, pWt m u * errSq m u ω) μ :=
          MeasureTheory.integrable_finsetSum _ fun u hu ↦
            (hprune_int k hk m hm hact u hu).const_mul _
        exact ((((hint_u.const_mul _).add (MeasureTheory.integrable_const _)).add
          (MeasureTheory.integrable_const _)).add
          (MeasureTheory.integrable_const _)).const_mul _
      · dsimp [wAct]
        split_ifs
        simp
    have hint_rhs : MeasureTheory.Integrable rhsFun μ :=
      (hint_F_prev.sub hint_F_curr).add hint_sum
    have hint_mono := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
    have hlhs_eq : ∫ ω, cDesc * αmin * ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ =
        cDesc * αmin * ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ :=
      MeasureTheory.integral_const_mul _ _
    have hrhs_eq : ∫ ω, rhsFun ω ∂μ =
        ((∫ ω, F (wG (k - 1) ω) ∂μ) - (∫ ω, F (wG k ω) ∂μ)) +
          ∑ m ∈ Finset.Icc 1 M, wAct k m *
            ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * (∫ ω, errSq m u ω ∂μ)) +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
      have hadd : ∫ ω, rhsFun ω ∂μ =
          (∫ ω, F (wG (k - 1) ω) - F (wG k ω) ∂μ) +
            ∫ ω, (∑ m ∈ Finset.Icc 1 M, wAct k m *
              ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u ω) +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) ∂μ :=
        MeasureTheory.integral_add (hint_F_prev.sub hint_F_curr) hint_sum
      have hsub : ∫ ω, F (wG (k - 1) ω) - F (wG k ω) ∂μ =
          (∫ ω, F (wG (k - 1) ω) ∂μ) - (∫ ω, F (wG k ω) ∂μ) :=
        MeasureTheory.integral_sub hint_F_prev hint_F_curr
      have hsum_int :
          ∫ ω, (∑ m ∈ Finset.Icc 1 M, wAct k m *
              ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u ω) +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) ∂μ =
            ∑ m ∈ Finset.Icc 1 M, wAct k m *
              ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * (∫ ω, errSq m u ω ∂μ)) +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          by_cases hact : tierActive k m
          · have hint_u : MeasureTheory.Integrable
                (fun ω ↦ ∑ u ∈ S m, pWt m u * errSq m u ω) μ :=
              MeasureTheory.integrable_finsetSum _ fun u hu ↦
                (hprune_int k hk m hm hact u hu).const_mul _
            have hint_c1 : MeasureTheory.Integrable
                (fun ω ↦ (4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u ω) +
                  10 * L * eps ^ 2) μ :=
              (hint_u.const_mul _).add (MeasureTheory.integrable_const _)
            have hint_c2 : MeasureTheory.Integrable
                (fun ω ↦ (4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * errSq m u ω) +
                  10 * L * eps ^ 2 + 8 * ξ * phi ^ 2) μ :=
              hint_c1.add (MeasureTheory.integrable_const _)
            rw [MeasureTheory.integral_const_mul,
              MeasureTheory.integral_add hint_c2 (MeasureTheory.integrable_const _),
              MeasureTheory.integral_add hint_c1 (MeasureTheory.integrable_const _),
              MeasureTheory.integral_add (hint_u.const_mul _) (MeasureTheory.integrable_const _),
              MeasureTheory.integral_const_mul,
              MeasureTheory.integral_finsetSum _ fun u hu ↦
                (hprune_int k hk m hm hact u hu).const_mul _,
              MeasureTheory.integral_const, MeasureTheory.integral_const,
              MeasureTheory.integral_const]
            simp only [MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
            have hsum_eq :
                ∑ u ∈ S m, ∫ ω, pWt m u * errSq m u ω ∂μ =
                  ∑ u ∈ S m, pWt m u * ∫ ω, errSq m u ω ∂μ :=
              Finset.sum_congr rfl fun u _ ↦ MeasureTheory.integral_const_mul _ _
            rw [hsum_eq]
          · dsimp [wAct]
            split_ifs
            simp
        · intro m hm
          by_cases hact : tierActive k m
          · have hint_u : MeasureTheory.Integrable
                (fun ω ↦ ∑ u ∈ S m, pWt m u * errSq m u ω) μ :=
              MeasureTheory.integrable_finsetSum _ fun u hu ↦
                (hprune_int k hk m hm hact u hu).const_mul _
            exact ((((hint_u.const_mul _).add (MeasureTheory.integrable_const _)).add
              (MeasureTheory.integrable_const _)).add
              (MeasureTheory.integrable_const _)).const_mul _
          · dsimp [wAct]
            split_ifs
            simp
      rw [hadd, hsub, hsum_int]
    have hnoise_bound :
        ∑ m ∈ Finset.Icc 1 M, wAct k m *
            ((4 / ξ + 10 * L) * (∑ u ∈ S m, pWt m u * (∫ ω, errSq m u ω ∂μ)) +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) ≤
          ∑ m ∈ Finset.Icc 1 M, wAct k m *
            ((4 / ξ + 10 * L) * D ^ 2 * ρ m k +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      by_cases hact : tierActive k m
      · have hw_nonneg : 0 ≤ wAct k m := by
          dsimp [wAct]; split_ifs; exact hα_nonneg k hk m hm
        refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
        have hsum_u : ∑ u ∈ S m, pWt m u * (∫ ω, errSq m u ω ∂μ) ≤ D ^ 2 * ρ m k := by
          have hterm_u : ∀ u ∈ S m, pWt m u * (∫ ω, errSq m u ω ∂μ) ≤
              pWt m u * (D ^ 2 * ρ m k) := by
            intro u hu
            have hp_noise := hprune k hk m hm hact u hu
            rw [boundedPruningNoise_def] at hp_noise
            exact mul_le_mul_of_nonneg_left (hp_noise.trans_eq (mul_comm _ _))
              (hp_nonneg m hm u hu)
          exact (Finset.sum_le_sum hterm_u).trans_eq
            (by rw [← Finset.sum_mul, hp_sum m hm, one_mul])
        have hc_nonneg : 0 ≤ 4 / ξ + 10 * L := by positivity
        have hmul_u := mul_le_mul_of_nonneg_left hsum_u hc_nonneg
        linarith
      · dsimp [wAct]
        split_ifs
        simp
    linarith
  have hsum := Finset.sum_le_sum hround
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_Icc_sub_pred K (fun j ↦ ∫ ω, F (wG j ω) ∂μ)] at hsum
  have hpos : 0 < cDesc * αmin := mul_pos hcDesc_pos hαmin0
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hpos.le)
  have hlhs :
      ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ =
        (1 / (cDesc * αmin)) *
          (cDesc * αmin * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ) := by
    field_simp [hpos.ne']
  have hrhs :
      (1 / (cDesc * αmin)) *
          (((∫ ω, F (wG 0 ω) ∂μ) - (∫ ω, F (wG K ω) ∂μ)) +
            ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, wAct k m *
              ((4 / ξ + 10 * L) * D ^ 2 * ρ m k +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) ≤
        (1 / (cDesc * αmin)) *
          ((∫ ω, F (wG 0 ω) ∂μ - fStar) +
            ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, wAct k m *
              ((4 / ξ + 10 * L) * D ^ 2 * ρ m k +
                10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
                (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hpos.le)
    linarith
  exact hlhs.trans_le (hmul.trans hrhs)

/-- Specialization of `ttfed_pruned_convergence_bound` to the step size $\xi = 1 / (2 L)$ and
gradient non-expansion $\beta \le 1$, where the paper's assumption $\frac{1}{4 L} > \delta$ alone
implies the descent margin and recovers the explicit $(1 - 4 L \delta)$ denominator of Eq. (18). -/
theorem ttfed_pruned_convergence_bound_half_inv_L
    {Ω U ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] [Fintype ι]
    {F : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradLocal : U → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {wG : ℕ → Ω → EuclideanSpace ℝ ι} {mask : ℕ → ℕ → U → Ω → ι → ℝ}
    {S : ℕ → Finset U} {Du : U → ℝ} {α : ℕ → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}
    {L δ eps β phi D σHet αmin fStar : ℝ} (K M : ℕ)
    (hM : 1 ≤ M) (hgrad : ∀ x, HasGradientAt F (grad x) x) (hL : IsLSmooth grad L)
    (hL0 : 0 < L) (hαmin0 : 0 < αmin) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hσ0 : 0 ≤ σHet)
    (hδ : δ < 1 / (4 * L))
    (hDu_nonneg : ∀ m ∈ Finset.Icc 1 M, ∀ u ∈ S m, 0 ≤ Du u)
    (hDm_pos : ∀ m ∈ Finset.Icc 1 M, 0 < ∑ u ∈ S m, Du u)
    (hfStar : fStar ≤ ∫ ω, F (wG K ω) ∂μ)
    (hα_nonneg : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 ≤ α k m)
    (hα_sum : ∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, α k m = 1)
    (hα_active : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → αmin ≤ α k m)
    (hstep : ∀ k ∈ Finset.Icc 1 K, ∀ ω,
      wG k ω = globalAggr M k (α k)
        (fun m ↦ intraTierAggr (S m) Du
          (fun u ↦ applyEuclideanMask
            (localUpdate (wG (k - m) ω) (1 / (2 * L)) (gradLocal u (wG (k - m) ω)))
            (mask k m u ω)))
        (wG (k - 1) ω))
    (hglobal : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ ω,
      BoundedGlobalDrift (wG (k - m) ω) (wG (k - 1) ω) (grad (wG (k - 1) ω)) δ eps)
    (hlocal : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m, ∀ ω,
      BoundedLocalDrift (gradLocal u (wG (k - m) ω)) (gradLocal u (wG (k - 1) ω)) β phi)
    (hhet : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m, ∀ ω,
      ‖gradLocal u (wG (k - 1) ω) - grad (wG (k - 1) ω)‖ ≤ σHet)
    (hprune : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m,
      BoundedPruningNoise
        (∫ ω, ‖localUpdate (wG (k - m) ω) (1 / (2 * L)) (gradLocal u (wG (k - m) ω)) -
          applyEuclideanMask
            (localUpdate (wG (k - m) ω) (1 / (2 * L)) (gradLocal u (wG (k - m) ω)))
            (mask k m u ω)‖ ^ 2 ∂μ)
        (ρ m k) D)
    (hF_int : ∀ k ∈ Finset.Icc 0 K, MeasureTheory.Integrable (fun ω ↦ F (wG k ω)) μ)
    (hgrad_int : ∀ k ∈ Finset.Icc 1 K,
      MeasureTheory.Integrable (fun ω ↦ ‖grad (wG (k - 1) ω)‖ ^ 2) μ)
    (hprune_int : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → ∀ u ∈ S m,
      MeasureTheory.Integrable
        (fun ω ↦ ‖localUpdate (wG (k - m) ω) (1 / (2 * L)) (gradLocal u (wG (k - m) ω)) -
          applyEuclideanMask
            (localUpdate (wG (k - m) ω) (1 / (2 * L)) (gradLocal u (wG (k - m) ω)))
            (mask k m u ω)‖ ^ 2) μ) :
    (1 / (4 * L)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ ≤
      (1 / ((1 - 4 * L * δ) * αmin)) *
        ((∫ ω, F (wG 0 ω) ∂μ - fStar) +
          ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
            (if tierActive k m then α k m else 0) *
              (18 * L * D ^ 2 * ρ m k +
                10 * L * eps ^ 2 +
                (4 / L) * phi ^ 2 +
                (4 / L + (5 / 4) * (β ^ 2 / L)) * σHet ^ 2)) := by
  set ξ : ℝ := 1 / (2 * L)
  have hξ0 : 0 < ξ := div_pos one_pos (mul_pos (by norm_num) hL0)
  have hβ_sq : β ^ 2 ≤ 1 := by nlinarith
  have hquad_ge : (1 / (4 * L) : ℝ) ≤ (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 := by
    have hL_ne : L ≠ 0 := hL0.ne'
    have h1 : (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * 1 * ξ ^ 2 = 9 / (32 * L) := by
      dsimp [ξ]; field_simp [hL_ne]; ring
    have h2 : (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 ≤ (5 / 8 : ℝ) * L * 1 * ξ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_sq (by positivity)) (sq_nonneg ξ)
    have h3 : 1 / (4 * L) ≤ 9 / (32 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hmargin : δ < (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 := lt_of_lt_of_le hδ hquad_ge
  have hbase := ttfed_pruned_convergence_bound μ K M hM hgrad hL hL0 hξ0 hαmin0 hβ0 hσ0
    hδ hmargin hDu_nonneg hDm_pos hfStar hα_nonneg hα_sum hα_active hstep hglobal hlocal hhet
    hprune hF_int hgrad_int hprune_int
  have h14δ_pos : 0 < 1 - 4 * L * δ := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * L)).mp hδ
    linarith
  have hcDesc_ge : (1 - 4 * L * δ) / (4 * L) ≤
      (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ := by
    have heq : (1 - 4 * L * δ) / (4 * L) = 1 / (4 * L) - δ := by
      field_simp [hL0.ne']
    linarith
  have hcDesc_pos : 0 < (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ :=
    sub_pos.mpr hmargin
  have hinv_le :
      1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin) ≤
        (4 * L) / ((1 - 4 * L * δ) * αmin) := by
    have hden_le : ((1 - 4 * L * δ) / (4 * L)) * αmin ≤
        ((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin :=
      mul_le_mul_of_nonneg_right hcDesc_ge hαmin0.le
    have hden_pos : 0 < ((1 - 4 * L * δ) / (4 * L)) * αmin :=
      mul_pos (div_pos h14δ_pos (by positivity)) hαmin0
    calc
      1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin) ≤
          1 / (((1 - 4 * L * δ) / (4 * L)) * αmin) :=
        one_div_le_one_div_of_le hden_pos hden_le
      _ = (4 * L) / ((1 - 4 * L * δ) * αmin) := by
        field_simp [hL0.ne', h14δ_pos.ne', hαmin0.ne']
  have hcoeff_simp :
      ((4 / ξ + 10 * L) = 18 * L) ∧ (8 * ξ = 4 / L) ∧
        (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2 = 4 / L + (5 / 4) * (β ^ 2 / L)) := by
    dsimp [ξ]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hL0.ne'] <;> ring
  have hrhs_nonneg : 0 ≤ (∫ ω, F (wG 0 ω) ∂μ - fStar) +
      ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
        (if tierActive k m then α k m else 0) *
          (18 * L * D ^ 2 * ρ m k +
            10 * L * eps ^ 2 +
            (4 / L) * phi ^ 2 +
            (4 / L + (5 / 4) * (β ^ 2 / L)) * σHet ^ 2) := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ :=
      Finset.sum_nonneg fun k _ ↦ MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _
    have hdiv_pos : 0 < 1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin) :=
      div_pos one_pos (mul_pos hcDesc_pos hαmin0)
    have hbound' : 0 ≤
        (1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin)) *
          ((∫ ω, F (wG 0 ω) ∂μ - fStar) +
            ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
              (if tierActive k m then α k m else 0) *
                (18 * L * D ^ 2 * ρ m k +
                  10 * L * eps ^ 2 +
                  (4 / L) * phi ^ 2 +
                  (4 / L + (5 / 4) * (β ^ 2 / L)) * σHet ^ 2)) := by
      rw [← hcoeff_simp.1, ← hcoeff_simp.2.2, ← hcoeff_simp.2.1]
      exact hsum_nonneg.trans hbase
    exact nonneg_of_mul_nonneg_right hbound' hdiv_pos
  have hmul_sum :
      (1 / (4 * L)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ ≤
        (1 / (4 * L)) *
          ((1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin)) *
            ((∫ ω, F (wG 0 ω) ∂μ - fStar) +
              ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
                (if tierActive k m then α k m else 0) *
                  (18 * L * D ^ 2 * ρ m k +
                    10 * L * eps ^ 2 +
                    (4 / L) * phi ^ 2 +
                    (4 / L + (5 / 4) * (β ^ 2 / L)) * σHet ^ 2))) := by
    rw [← hcoeff_simp.1, ← hcoeff_simp.2.2, ← hcoeff_simp.2.1]
    exact mul_le_mul_of_nonneg_left hbase (by positivity)
  refine hmul_sum.trans ?_
  have hfactor :
      (1 / (4 * L)) *
          (1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin)) ≤
        1 / ((1 - 4 * L * δ) * αmin) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 1 / (4 * L))
    refine h1.trans_eq ?_
    field_simp [hL0.ne', h14δ_pos.ne', hαmin0.ne']
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfactor hrhs_nonneg

private lemma integral_boolSymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂((2⁻¹ : ENNReal) • MeasureTheory.Measure.dirac true +
       (2⁻¹ : ENNReal) • MeasureTheory.Measure.dirac false) =
      (2⁻¹ : ℝ) • f true + (2⁻¹ : ℝ) • f false := by
  rw [MeasureTheory.integral_add_measure
      ((MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp))
      ((MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

/-- Unconditional joint non-vacuity witness for `ttfed_pruned_convergence_bound` on a non-Dirac
`Bool` probability space with `M = 2` tiers, `K = 2` rounds, asynchronous staleness (`k - m`),
heterogeneous local gradients (`σHet = 1 / 50`), and nontrivial random weight pruning. -/
theorem ttfed_pruned_convergence_nonvacuity_witness :
    let μ : MeasureTheory.Measure Bool := (2⁻¹ : ENNReal) • MeasureTheory.Measure.dirac true +
      (2⁻¹ : ENNReal) • MeasureTheory.Measure.dirac false
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2) * ‖w‖ ^ 2
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ w
    let eHet : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 0 else 1 / 100)
    let gradLocal : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u w ↦ if u = 0 then w + eHet else w - eHet
    let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 1 / 20)
    let mask : ℕ → ℕ → Fin 2 → Bool → Fin 2 → ℝ :=
      fun k m u ω i ↦ if k = 1 ∧ m = 1 ∧ u = 0 ∧ ¬ω ∧ i = 1 then 0 else 1
    let S : ℕ → Finset (Fin 2) := fun m ↦ if m = 1 then {0} else {1}
    let Du : Fin 2 → ℝ := fun u ↦ if u = 0 then 2 else 3
    let α : ℕ → ℕ → ℝ := fun _ m ↦ if m = 1 then 1 / 4 else 3 / 4
    let ρ : ℕ → ℕ → ℝ := fun _ _ ↦ 1 / 100
    let L : ℝ := 1; let δ : ℝ := 5 / 256; let eps : ℝ := 1 / 50; let β : ℝ := 2
    let phi : ℝ := 1 / 50; let D : ℝ := 1; let σHet : ℝ := 1 / 50; let ξ : ℝ := 1 / 32
    let αmin : ℝ := 1 / 4; let fStar : ℝ := 0
    ∃ wG : ℕ → Bool → EuclideanSpace ℝ (Fin 2),
      MeasureTheory.IsProbabilityMeasure μ ∧ (∀ x, HasGradientAt F (grad x) x) ∧
      IsLSmooth grad L ∧ (0 < L ∧ 0 < ξ ∧ 0 < αmin ∧ 0 ≤ β ∧ 0 ≤ σHet ∧
        δ < 1 / (4 * L) ∧ δ < (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2) ∧
      (∀ m ∈ Finset.Icc 1 2, ∀ u ∈ S m, 0 ≤ Du u) ∧
      (∀ m ∈ Finset.Icc 1 2, 0 < ∑ u ∈ S m, Du u) ∧ fStar ≤ ∫ ω, F (wG 2 ω) ∂μ ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, 0 ≤ α k m) ∧
      (∀ k ∈ Finset.Icc 1 2, ∑ m ∈ Finset.Icc 1 2, α k m = 1) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → αmin ≤ α k m) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ ω, wG k ω = globalAggr 2 k (α k)
        (fun m ↦ intraTierAggr (S m) Du (fun u ↦ applyEuclideanMask
          (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω))) (mask k m u ω)))
        (wG (k - 1) ω)) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ ω,
        BoundedGlobalDrift (wG (k - m) ω) (wG (k - 1) ω) (grad (wG (k - 1) ω)) δ eps) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ u ∈ S m, ∀ ω,
        BoundedLocalDrift (gradLocal u (wG (k - m) ω)) (gradLocal u (wG (k - 1) ω)) β phi) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ u ∈ S m, ∀ ω,
        ‖gradLocal u (wG (k - 1) ω) - grad (wG (k - 1) ω)‖ ≤ σHet) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ u ∈ S m,
        BoundedPruningNoise (∫ ω, ‖localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)) -
          applyEuclideanMask (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)))
            (mask k m u ω)‖ ^ 2 ∂μ) (ρ m k) D) ∧
      (∀ ω, wG 0 ω = w0) ∧ (wG 1 true ≠ wG 1 false) ∧
      (∑ k ∈ Finset.Icc 1 2, ∫ ω, ‖grad (wG (k - 1) ω)‖ ^ 2 ∂μ ≤
        (1 / (((7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 - δ) * αmin)) *
          ((∫ ω, F (wG 0 ω) ∂μ - fStar) + ∑ k ∈ Finset.Icc 1 2, ∑ m ∈ Finset.Icc 1 2,
            (if tierActive k m then α k m else 0) * ((4 / ξ + 10 * L) * D ^ 2 * ρ m k +
              10 * L * eps ^ 2 + 8 * ξ * phi ^ 2 +
              (8 * ξ + 5 * L * β ^ 2 * ξ ^ 2) * σHet ^ 2))) := by
  intro μ F grad eHet gradLocal w0 mask S Du α ρ L δ eps β phi D σHet ξ αmin fStar
  have hprob : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨by rw [show μ Set.univ = 2⁻¹ + 2⁻¹ by simp [μ]]; exact ENNReal.inv_two_add_inv_two⟩
  let w1 : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then 127 / 128 else if ω then 317 / 6400 else 3 / 80)
  let w2 : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ globalAggr 2 2 (α 2)
    (fun m ↦ intraTierAggr (S m) Du (fun u ↦ applyEuclideanMask
      (localUpdate (if m = 1 then w1 ω else w0) ξ (gradLocal u (if m = 1 then w1 ω else w0)))
      (mask 2 m u ω))) (w1 ω)
  let wG : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    if k = 0 then w0 else if k = 1 then w1 ω else w2 ω
  have hstep : ∀ k ∈ Finset.Icc 1 2, ∀ ω,
      wG k ω = globalAggr 2 k (α k) (fun m ↦ intraTierAggr (S m) Du (fun u ↦ applyEuclideanMask
        (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω))) (mask k m u ω)))
        (wG (k - 1) ω) := by
    intro k hk ω; rw [Finset.mem_Icc] at hk
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · apply PiLp.ext; intro i
      simp only [wG, w1, globalAggr_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
        Finset.Icc_self, Finset.sum_singleton, tierActive_iff, intraTierAggr_def, S, Du, α,
        applyEuclideanMask_def, localUpdate_def, gradLocal, eHet, w0, mask, ξ]
      cases ω <;> fin_cases i <;> norm_num
    · change w2 ω = _; dsimp only [w2]
      simp only [globalAggr_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
        Finset.Icc_self, Finset.sum_singleton]
      have hw0' : wG 0 ω = w0 := rfl; have hw1' : wG 1 ω = w1 ω := rfl; simp [hw0', hw1']
  have hw1_ne : wG 1 true ≠ wG 1 false := by
    intro h; have h1 := congrArg (fun v ↦ v.ofLp 1) h; dsimp only [wG, w1] at h1; norm_num at h1
  have hgrad : ∀ x, HasGradientAt F (grad x) x := fun x ↦ by
    simpa [F, grad] using hasGradientAt_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
  have hL : IsLSmooth grad L := fun x y ↦ by simp [grad, L]
  have hscalar : 0 < L ∧ 0 < ξ ∧ 0 < αmin ∧ 0 ≤ β ∧ 0 ≤ σHet ∧ δ < 1 / (4 * L) ∧
      δ < (7 / 8 : ℝ) * ξ - (5 / 8 : ℝ) * L * β ^ 2 * ξ ^ 2 := by
    dsimp only [L, ξ, αmin, β, σHet, δ]; norm_num
  have hDu_nonneg : ∀ m ∈ Finset.Icc 1 2, ∀ u ∈ S m, 0 ≤ Du u :=
    fun _ _ _ _ ↦ by dsimp [Du]; split_ifs <;> norm_num
  have hDm_pos : ∀ m ∈ Finset.Icc 1 2, 0 < ∑ u ∈ S m, Du u :=
    fun _ _ ↦ by dsimp [S, Du]; split_ifs <;> norm_num
  have hfStar : fStar ≤ ∫ ω, F (wG 2 ω) ∂μ :=
    MeasureTheory.integral_nonneg fun _ ↦ by dsimp [F, fStar]; positivity
  have hα_nonneg : ∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, 0 ≤ α k m :=
    fun _ _ _ _ ↦ by dsimp [α]; split_ifs <;> norm_num
  have hα_sum : ∀ k ∈ Finset.Icc 1 2, ∑ m ∈ Finset.Icc 1 2, α k m = 1 := fun _ _ ↦ by
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    dsimp [α]; norm_num
  have hα_active : ∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → αmin ≤ α k m :=
    fun _ _ _ _ _ ↦ by dsimp [α, αmin]; split_ifs <;> norm_num
  have hglobal : ∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ ω,
      BoundedGlobalDrift (wG (k - m) ω) (wG (k - 1) ω) (grad (wG (k - 1) ω)) δ eps := by
    intro k hk m hm _ ω; rw [Finset.mem_Icc] at hk hm; rw [boundedGlobalDrift_def]
    by_cases hkm : k = 2 ∧ m = 2
    · obtain ⟨rfl, rfl⟩ := hkm
      rw [show wG (2 - 2) ω = w0 from rfl, show wG (2 - 1) ω = w1 ω from rfl]
      have h1 : ⟪w0 - w1 ω, grad (w1 ω)⟫ ≤ δ * ‖grad (w1 ω)‖ ^ 2 := by
        cases ω <;> simp only [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
          grad, w0, w1, δ, dotProduct, Fin.sum_univ_two] <;> norm_num
      have h2 : ‖w0 - w1 ω‖ ^ 2 ≤ eps ^ 2 := by
        cases ω <;>
          (dsimp only [w0, w1, eps]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num)
      exact ⟨h1, by dsimp only [eps] at h2 ⊢; nlinarith [norm_nonneg (w0 - w1 ω)]⟩
    · rw [show k - m = k - 1 by omega, sub_self, inner_zero_left, norm_zero]
      exact ⟨by dsimp [δ]; positivity, by dsimp [eps]; norm_num⟩
  have hlocal : ∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ u ∈ S m, ∀ ω,
      BoundedLocalDrift (gradLocal u (wG (k - m) ω)) (gradLocal u (wG (k - 1) ω)) β phi := by
    intro k hk m hm _ u hu ω; rw [Finset.mem_Icc] at hk hm; rw [boundedLocalDrift_def]
    by_cases hkm : k = 2 ∧ m = 2
    · obtain ⟨rfl, rfl⟩ := hkm; have hu1 : u = 1 := (by simpa [S] using hu); subst hu1
      rw [show wG (2 - 2) ω = w0 from rfl, show wG (2 - 1) ω = w1 ω from rfl]
      have h1sq : ‖gradLocal 1 w0‖ ^ 2 ≤ (β * ‖gradLocal 1 (w1 ω)‖) ^ 2 := by
        cases ω <;>
          (rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]; simp only [gradLocal, eHet, w0, w1, β]; norm_num)
      have h2sq : ‖gradLocal 1 (w1 ω) - gradLocal 1 w0‖ ^ 2 ≤ phi ^ 2 := by
        cases ω <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
           simp only [gradLocal, eHet, w0, w1, phi]; norm_num)
      dsimp only [β, phi] at h1sq h2sq ⊢
      exact ⟨by nlinarith [norm_nonneg (gradLocal 1 w0), norm_nonneg (gradLocal 1 (w1 ω))],
        by nlinarith [norm_nonneg (gradLocal 1 (w1 ω) - gradLocal 1 w0)]⟩
    · rw [show k - m = k - 1 by omega, sub_self, norm_zero]
      exact ⟨by dsimp [β]; linarith [norm_nonneg (gradLocal u (wG (k - 1) ω))],
        by dsimp [phi]; norm_num⟩
  have hhet : ∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ u ∈ S m, ∀ ω,
      ‖gradLocal u (wG (k - 1) ω) - grad (wG (k - 1) ω)‖ ≤ σHet := fun k _ _ _ _ u _ ω ↦ by
    have hsq : ‖gradLocal u (wG (k - 1) ω) - grad (wG (k - 1) ω)‖ ^ 2 ≤ σHet ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp [gradLocal, grad, eHet, σHet]; split_ifs <;> norm_num
    dsimp only [σHet] at hsq ⊢
    nlinarith [norm_nonneg (gradLocal u (wG (k - 1) ω) - grad (wG (k - 1) ω))]
  have hmask_id : ∀ w : EuclideanSpace ℝ (Fin 2), applyEuclideanMask w (fun _ ↦ 1) = w :=
    fun w ↦ by rw [applyEuclideanMask_def]; apply PiLp.ext; intro i; simp
  have hprune : ∀ k ∈ Finset.Icc 1 2, ∀ m ∈ Finset.Icc 1 2, tierActive k m → ∀ u ∈ S m,
      BoundedPruningNoise (∫ ω, ‖localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)) -
        applyEuclideanMask (localUpdate (wG (k - m) ω) ξ (gradLocal u (wG (k - m) ω)))
          (mask k m u ω)‖ ^ 2 ∂μ) (ρ m k) D := by
    intro k hk m hm _ u _; rw [Finset.mem_Icc] at hk hm
    rw [boundedPruningNoise_def, integral_boolSymm]; dsimp [ρ, D]
    by_cases hcond : k = 1 ∧ m = 1 ∧ u = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hcond; have ht : mask 1 1 0 true = fun _ ↦ 1 := rfl
      rw [ht, hmask_id, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      simp only [Nat.sub_self, wG, w0, localUpdate_def, applyEuclideanMask_def, gradLocal, eHet,
        mask, ξ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    · have ht : mask k m u true = fun _ ↦ 1 := by ext i; dsimp [mask]; simp
      have hf : mask k m u false = fun _ ↦ 1 := by
        ext i; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcond
      rw [ht, hf, hmask_id, hmask_id]; norm_num
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Bool → E),
      MeasureTheory.Integrable f μ := fun f ↦ MeasureTheory.Integrable.add_measure
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp))
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp))
  exact ⟨wG, hprob, hgrad, hL, hscalar, hDu_nonneg, hDm_pos, hfStar, hα_nonneg, hα_sum,
    hα_active, hstep, hglobal, hlocal, hhet, hprune, (fun _ ↦ rfl), hw1_ne,
    ttfed_pruned_convergence_bound (F := F) (grad := grad) (gradLocal := gradLocal) (wG := wG)
      (mask := mask) (S := S) (Du := Du) (α := α) (ρ := ρ) μ 2 2 (by decide) hgrad hL
      hscalar.1 hscalar.2.1 hscalar.2.2.1 hscalar.2.2.2.1 hscalar.2.2.2.2.1 hscalar.2.2.2.2.2.1
      hscalar.2.2.2.2.2.2 hDu_nonneg hDm_pos hfStar hα_nonneg hα_sum hα_active hstep hglobal hlocal
      hhet hprune (fun _ _ ↦ hint _) (fun _ _ ↦ hint _) (fun _ _ _ _ _ _ _ ↦ hint _)⟩

attribute [nolint defsWithUnderscore] IsLSmooth BoundedGlobalDrift BoundedLocalDrift
  BoundedPruningNoise omega1 omega2 theorem1UpperBound applyEuclideanMask

end Papers.arxiv_2408_01765
