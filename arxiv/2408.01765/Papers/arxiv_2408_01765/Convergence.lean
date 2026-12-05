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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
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
   step-size upper bound is imposed on $\xi$, or (b) the paper's heuristic tier weights
   (Eq. (5)) assign zero weight to every active tier in early rounds.
3. **Repaired $L$-smoothness descent and multi-tier pruned convergence**: proves the quadratic
   upper bound `descent_lemma_of_lipschitz_gradient` via the fundamental theorem of calculus,
   the general telescoping bound `repaired_convergence_bound`, and the multi-tier pruned TT-Fed
   gradient-norm convergence bound `ttfed_pruned_convergence_bound` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_01765.IsLSmooth`, `BoundedGlobalDrift`, `BoundedLocalDrift`,
  `BoundedPruningNoise`
- `Papers.arxiv_2408_01765.omega1`, `omega2`, `theorem1UpperBound`
- `Papers.arxiv_2408_01765.theorem1_counterexample_large_step`,
  `theorem1_counterexample_early_rounds`
- `Papers.arxiv_2408_01765.descent_lemma_of_lipschitz_gradient`,
  `repaired_convergence_bound`, `ttfed_pruned_convergence_bound`

## Source correspondence

Anchored to `conference_main.tex`:
- Section III.A (Eqs. (14)–(17)): `IsLSmooth`, `BoundedGlobalDrift`,
  `BoundedLocalDrift`, `BoundedPruningNoise`.
- Section III.A Theorem 1 (Eqs. (18)–(19)): `omega1`, `omega2`,
  `theorem1UpperBound`, `theorem1_counterexample_large_step`,
  `theorem1_counterexample_early_rounds`, `descent_lemma_of_lipschitz_gradient`,
  `repaired_convergence_bound`, `ttfed_pruned_convergence_bound`.

## Formalization notes

Theorem 1 (Eq. (18)) as stated in `arXiv:2408.01765v1` omits an upper bound on the step
parameter $\xi$ and a positive weight lower bound on active tiers; both failure modes are
demonstrated formally below and repaired in `repaired_convergence_bound` and
`ttfed_pruned_convergence_bound`. (See `README.md#formalization-notes`.)
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2408_01765

/-! ### 1. Standing Convergence Assumptions (`\label{eq16}`–`\label{eq20}`) -/

/-- $L$-smoothness of the global objective:
$\|\nabla F(w_1) - \nabla F(w_2)\| \le L \|w_1 - w_2\|$. -/
def IsLSmooth {E : Type*} [SeminormedAddCommGroup E] (grad : E → E) (L : ℝ) : Prop :=
  ∀ w₁ w₂ : E, ‖grad w₁ - grad w₂‖ ≤ L * ‖w₁ - w₂‖

/-- Definitional unfolding of `IsLSmooth`. -/
theorem isLSmooth_def {E : Type*} [SeminormedAddCommGroup E] (grad : E → E) (L : ℝ) :
    IsLSmooth grad L = ∀ w₁ w₂ : E, ‖grad w₁ - grad w₂‖ ≤ L * ‖w₁ - w₂‖ := rfl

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
      (⟪wPast - wPrev, gradPrev⟫ ≤ δ * ‖gradPrev‖ ^ 2 ∧ ‖wPast - wPrev‖ ≤ eps) := rfl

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
      (‖gradPast‖ ≤ β * ‖gradPrev‖ ∧ ‖gradPrev - gradPast‖ ≤ phi) := rfl

/-- Bounded pruning-induced noise variance:
$\mathbb{E}\|\boldsymbol{w} - \boldsymbol{w} \odot \boldsymbol{m}\|^2 \le \rho_{m, k} D^2$. -/
def BoundedPruningNoise (expNoiseSq ρ D : ℝ) : Prop :=
  expNoiseSq ≤ ρ * D ^ 2

/-- Definitional unfolding of `BoundedPruningNoise`. -/
theorem boundedPruningNoise_def (expNoiseSq ρ D : ℝ) :
    BoundedPruningNoise expNoiseSq ρ D = (expNoiseSq ≤ ρ * D ^ 2) := rfl

/-! ### 2. Literal Theorem 1 Bound (`\label{eq21}`–`\label{eq22}`) -/

/-- Auxiliary tier drift sum $\Omega_1$:
$\Omega_1 = \sum_{m=1}^M \frac{S_m^2}{D_m^2} \varepsilon^2$. -/
def omega1 (M : ℕ) (S Dm : ℕ → ℝ) (eps : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (S m ^ 2 / Dm m ^ 2) * eps ^ 2

/-- Definitional unfolding of `omega1`. -/
theorem omega1_def (M : ℕ) (S Dm : ℕ → ℝ) (eps : ℝ) :
    omega1 M S Dm eps = ∑ m ∈ Finset.Icc 1 M, (S m ^ 2 / Dm m ^ 2) * eps ^ 2 := rfl

/-- Auxiliary cross-tier local drift sum $\Omega_2$:
$\Omega_2 = \sum_{m=1}^M \sum_{j=1, j \neq m}^M S_j^2 \phi^2$. -/
def omega2 (M : ℕ) (S : ℕ → ℝ) (phi : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ (Finset.Icc 1 M).erase m, S j ^ 2 * phi ^ 2

/-- Definitional unfolding of `omega2`. -/
theorem omega2_def (M : ℕ) (S : ℕ → ℝ) (phi : ℝ) :
    omega2 M S phi =
      ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ (Finset.Icc 1 M).erase m, S j ^ 2 * phi ^ 2 := rfl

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
          (3 * L * omega1 M S Dm eps + ((M : ℝ) - 1) / (L * D ^ 2) * omega2 M S phi) := rfl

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
assumptions (`\label{eq16}`–`\label{eq20}`) satisfied, choosing step size $\xi = 10$ (no upper
bound on $\xi$ is stated in Theorem 1) produces $w_{\mathrm{G}}^1 = 1 - \xi = -9$, so the
left-hand side of `\label{eq21}` equals $202.5$ and strictly exceeds `theorem1UpperBound`. -/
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
standing assumptions (`\label{eq16}`–`\label{eq20}`) hold with $\xi = 1/4$ and $\delta = 1/8$,
yet the left-hand side of `\label{eq21}` equals $100 / 16 = 6.25$ and strictly exceeds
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

private lemma norm_sq_three_add_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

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

/-- Repaired multi-tier pruned TT-Fed convergence theorem: when `1 ≤ M`, tier weights form a
simplex with positive floor `αmin > 0` on active tiers (`tierActive k m`), the step size
satisfies `0 < ξ ≤ αmin / (6 * L)`, and Assumptions 1–4 (`\label{eq16}`–`\label{eq20}`) hold, the
sum of squared gradient norms is bounded explicitly in terms of the pruning noise terms
$D^2 \rho_{m, k}$, global staleness drift $\varepsilon^2$, and local gradient drift $\phi^2$. -/
theorem ttfed_pruned_convergence_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {grad : E → E} {wG : ℕ → E}
    {wStale gLocal dirTier : ℕ → ℕ → E} {α : ℕ → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}
    {L δ eps β phi D ξ αmin fStar : ℝ} (K M : ℕ)
    (hM : 1 ≤ M) (hgrad : ∀ x, HasGradientAt F (grad x) x) (hL : IsLSmooth grad L)
    (hL0 : 0 < L) (hξ0 : 0 < ξ) (hαmin0 : 0 < αmin)
    (hξ : ξ ≤ αmin / (6 * L)) (hfStar : fStar ≤ F (wG K))
    (hα_nonneg : ∀ k < K, ∀ m ∈ Finset.Icc 1 M, 0 ≤ α k m)
    (hα_sum : ∀ k < K, ∑ m ∈ Finset.Icc 1 M, α k m = 1)
    (hα_active : ∀ k < K, ∀ m ∈ Finset.Icc 1 M, tierActive k m → αmin ≤ α k m)
    (hstep : ∀ k < K,
      wG (k + 1) = wG k - ξ • ∑ m ∈ Finset.Icc 1 M,
        if tierActive k m then α k m • dirTier k m else 0)
    (hglobal : ∀ k < K, ∀ m ∈ Finset.Icc 1 M, tierActive k m →
      BoundedGlobalDrift (wStale k m) (wG k) (grad (wG k)) δ eps)
    (hlocal : ∀ k < K, ∀ m ∈ Finset.Icc 1 M, tierActive k m →
      BoundedLocalDrift (gLocal k m) (grad (wStale k m)) β phi)
    (hprune : ∀ k < K, ∀ m ∈ Finset.Icc 1 M, tierActive k m →
      BoundedPruningNoise (‖dirTier k m - gLocal k m‖ ^ 2) (ρ m k) D) :
    ∑ k ∈ Finset.range K, ‖grad (wG k)‖ ^ 2 ≤
      (4 / (ξ * αmin)) *
        (F (wG 0) - fStar +
          (ξ + 3 * L * ξ ^ 2 / 2) *
            ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc 1 M,
              (if tierActive k m then α k m else 0) *
                (D ^ 2 * ρ m k + 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2)) := by
  let dir : ℕ → E := fun k ↦
    ∑ m ∈ Finset.Icc 1 M, if tierActive k m then α k m • dirTier k m else 0
  let wAct : ℕ → ℕ → ℝ := fun k m ↦ if tierActive k m then α k m else 0
  let errSum : ℕ → ℝ := fun k ↦
    ∑ m ∈ Finset.Icc 1 M, wAct k m * (D ^ 2 * ρ m k + 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2)
  have htier_bounds : ∀ k < K, ∀ m ∈ Finset.Icc 1 M, tierActive k m →
      (1 / 2) * ‖grad (wG k)‖ ^ 2 - (D ^ 2 * ρ m k + 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2) ≤
        ⟪grad (wG k), dirTier k m⟫ ∧
      ‖dirTier k m‖ ^ 2 ≤
        3 * ‖grad (wG k)‖ ^ 2 + 3 * (D ^ 2 * ρ m k + 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2) := by
    intro k hk m hm hact
    have hg_drift := (hglobal k hk m hm hact).2
    have hl_drift := (hlocal k hk m hm hact).2
    have hp_noise : ‖dirTier k m - gLocal k m‖ ^ 2 ≤ D ^ 2 * ρ m k := by
      have := hprune k hk m hm hact; rw [boundedPruningNoise_def] at this; linarith
    have hgrad_diff : ‖gLocal k m - grad (wG k)‖ ≤ L * eps + phi := by
      have h1 : ‖grad (wStale k m) - grad (wG k)‖ ≤ L * eps :=
        (hL (wStale k m) (wG k)).trans (mul_le_mul_of_nonneg_left hg_drift hL0.le)
      have h2 : ‖gLocal k m - grad (wStale k m)‖ ≤ phi := by
        simpa [norm_sub_rev] using hl_drift
      calc
        ‖gLocal k m - grad (wG k)‖ =
            ‖(gLocal k m - grad (wStale k m)) + (grad (wStale k m) - grad (wG k))‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ ‖gLocal k m - grad (wStale k m)‖ + ‖grad (wStale k m) - grad (wG k)‖ :=
          norm_add_le _ _
        _ ≤ phi + L * eps := add_le_add h2 h1
        _ = L * eps + phi := add_comm _ _
    have hquad_drift : ‖gLocal k m - grad (wG k)‖ ^ 2 ≤ 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2 := by
      have hsq : ‖gLocal k m - grad (wG k)‖ ^ 2 ≤ (L * eps + phi) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgrad_diff 2
      nlinarith [sq_nonneg (L * eps - phi)]
    have hdecomp : dirTier k m =
        grad (wG k) + (gLocal k m - grad (wG k)) + (dirTier k m - gLocal k m) := by abel
    refine ⟨?_, ?_⟩
    · have hinner : ⟪grad (wG k), dirTier k m⟫ = ‖grad (wG k)‖ ^ 2 +
          ⟪grad (wG k), gLocal k m - grad (wG k)⟫ + ⟪grad (wG k), dirTier k m - gLocal k m⟫ := by
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
      have hcs1 : -⟪grad (wG k), gLocal k m - grad (wG k)⟫ ≤
          (1 / 4) * ‖grad (wG k)‖ ^ 2 + ‖gLocal k m - grad (wG k)‖ ^ 2 := by
        have h := real_inner_le_norm (-grad (wG k)) (gLocal k m - grad (wG k))
        rw [inner_neg_left, norm_neg] at h
        nlinarith [sq_nonneg ((1 / 2) * ‖grad (wG k)‖ - ‖gLocal k m - grad (wG k)‖)]
      have hcs2 : -⟪grad (wG k), dirTier k m - gLocal k m⟫ ≤
          (1 / 4) * ‖grad (wG k)‖ ^ 2 + ‖dirTier k m - gLocal k m‖ ^ 2 := by
        have h := real_inner_le_norm (-grad (wG k)) (dirTier k m - gLocal k m)
        rw [inner_neg_left, norm_neg] at h
        nlinarith [sq_nonneg ((1 / 2) * ‖grad (wG k)‖ - ‖dirTier k m - gLocal k m‖)]
      linarith
    · conv_lhs => rw [hdecomp]
      have h3 := norm_sq_three_add_le
        (grad (wG k)) (gLocal k m - grad (wG k)) (dirTier k m - gLocal k m)
      linarith
  have halign_all : ∀ k < K,
      (αmin / 2) * ‖grad (wG k)‖ ^ 2 - errSum k ≤ ⟪grad (wG k), dir k⟫ := by
    intro k hk
    have hwAct_nonneg : ∀ m ∈ Finset.Icc 1 M, 0 ≤ wAct k m := by
      intro m hm; dsimp [wAct]; split_ifs <;> [exact hα_nonneg k hk m hm; exact le_rfl]
    have hαmin_le_sum : αmin ≤ ∑ m ∈ Finset.Icc 1 M, wAct k m := by
      have h1mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
      have h1_le := Finset.single_le_sum hwAct_nonneg h1mem
      have h1_eq : wAct k 1 = α k 1 := ite_eq_left_iff.mpr fun h ↦ absurd (tierActive_one k) h
      linarith [hα_active k hk 1 h1mem (tierActive_one k)]
    have hdir_eq : dir k = ∑ m ∈ Finset.Icc 1 M, wAct k m • dirTier k m :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp [wAct]; split_ifs <;> simp
    rw [hdir_eq, inner_sum]
    have hterm : ∀ m ∈ Finset.Icc 1 M, wAct k m * ((1 / 2) * ‖grad (wG k)‖ ^ 2) -
        wAct k m * (D ^ 2 * ρ m k + 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2) ≤
        ⟪grad (wG k), wAct k m • dirTier k m⟫ := by
      intro m hm; rw [inner_smul_right]; dsimp [wAct]; split_ifs with hact
      · have hb := (htier_bounds k hk m hm hact).1; nlinarith [hα_nonneg k hk m hm]
      · simp
    have hsum_terms := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_terms
    have hfront : (αmin / 2) * ‖grad (wG k)‖ ^ 2 ≤
        (∑ m ∈ Finset.Icc 1 M, wAct k m) * ((1 / 2) * ‖grad (wG k)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖grad (wG k)‖)]
    dsimp [errSum]; linarith
  have hnorm_all : ∀ k < K, ‖dir k‖ ^ 2 ≤ 3 * ‖grad (wG k)‖ ^ 2 + 3 * errSum k := by
    intro k hk
    have hwAct_nonneg : ∀ m ∈ Finset.Icc 1 M, 0 ≤ wAct k m := by
      intro m hm; dsimp [wAct]; split_ifs <;> [exact hα_nonneg k hk m hm; exact le_rfl]
    have hwAct_sum_le : ∑ m ∈ Finset.Icc 1 M, wAct k m ≤ 1 := by
      refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (hα_sum k hk).le
      dsimp [wAct]
      split_ifs <;> [exact le_rfl; exact hα_nonneg k hk m hm]
    have hdir_eq : dir k = ∑ m ∈ Finset.Icc 1 M, wAct k m • dirTier k m :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp [wAct]; split_ifs <;> simp
    rw [hdir_eq]
    have hconv := norm_sq_sum_smul_le (Finset.Icc 1 M) (wAct k) (dirTier k)
      hwAct_nonneg hwAct_sum_le
    have hterm : ∀ m ∈ Finset.Icc 1 M, wAct k m * ‖dirTier k m‖ ^ 2 ≤
        wAct k m * (3 * ‖grad (wG k)‖ ^ 2) +
          3 * (wAct k m * (D ^ 2 * ρ m k + 2 * L ^ 2 * eps ^ 2 + 2 * phi ^ 2)) := by
      intro m hm; dsimp [wAct]; split_ifs with hact
      · have hb := (htier_bounds k hk m hm hact).2; nlinarith [hα_nonneg k hk m hm]
      · simp
    have hsum_terms := (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum])
    have hfront : (∑ m ∈ Finset.Icc 1 M, wAct k m) * (3 * ‖grad (wG k)‖ ^ 2) ≤
        3 * ‖grad (wG k)‖ ^ 2 := by nlinarith [sq_nonneg (‖grad (wG k)‖)]
    dsimp [errSum]; linarith
  have hspec := repaired_convergence_bound (wG := wG) (dir := fun k ↦ αmin⁻¹ • dir k)
    (driftErr := fun k ↦ αmin⁻¹ * errSum k) (noiseErr := fun k ↦ (3 * αmin⁻¹ ^ 2) * errSum k)
    (ξ := ξ * αmin) (c1 := 1 / 2) (c2 := 3 / αmin ^ 2) (fStar := fStar)
    K hgrad hL hL0 (mul_pos hξ0 hαmin0) le_rfl (div_pos (by norm_num) (sq_pos_of_pos hαmin0))
    ?_ hfStar ?_ ?_ ?_
  · have herr_eq : ∑ k ∈ Finset.range K, ((ξ * αmin) * (αmin⁻¹ * errSum k) +
        (L * (ξ * αmin) ^ 2 / 2) * ((3 * αmin⁻¹ ^ 2) * errSum k)) =
        (ξ + 3 * L * ξ ^ 2 / 2) * ∑ k ∈ Finset.range K, errSum k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hαmin0.ne']
    rw [herr_eq] at hspec
    have hpos : 0 < ξ * αmin := mul_pos hξ0 hαmin0
    have hmul := mul_le_mul_of_nonneg_left hspec (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hpos.le)
    calc
      ∑ k ∈ Finset.range K, ‖grad (wG k)‖ ^ 2 =
          (4 / (ξ * αmin)) * ((ξ * αmin / 4) * ∑ k ∈ Finset.range K, ‖grad (wG k)‖ ^ 2) := by
        field_simp [hpos.ne']
      _ ≤ (4 / (ξ * αmin)) *
          (F (wG 0) - fStar + (ξ + 3 * L * ξ ^ 2 / 2) * ∑ k ∈ Finset.range K, errSum k) := hmul
  · have hmul : ξ * αmin ≤ αmin ^ 2 / (6 * L) := by
      have ha := mul_le_mul_of_nonneg_right hξ hαmin0.le
      nlinarith [show αmin / (6 * L) * αmin = αmin ^ 2 / (6 * L) by ring]
    refine hmul.trans_eq ?_; field_simp [hL0.ne', hαmin0.ne']; ring
  · intro k hk; rw [hstep k hk, smul_smul, mul_assoc, mul_inv_cancel₀ hαmin0.ne', mul_one]
  · intro k hk; rw [inner_smul_right]
    have ha := mul_le_mul_of_nonneg_left (halign_all k hk) (inv_nonneg.mpr hαmin0.le)
    refine (le_of_eq ?_).trans ha; field_simp [hαmin0.ne']; ring
  · intro k hk; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hαmin0.le), mul_pow]
    refine (mul_le_mul_of_nonneg_left (hnorm_all k hk) (sq_nonneg _)).trans_eq ?_
    field_simp [hαmin0.ne']

end Papers.arxiv_2408_01765
