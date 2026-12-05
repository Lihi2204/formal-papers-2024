module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v1),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17242.LocalInequality
public import Papers.arxiv_2409_17242.ObstacleCounting
public import Papers.arxiv_2409_17242.GaugeEquivalence
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Sub-Ballistic Lieb–Robinson Bounds, Phase Diagram, and Non-Vacuous Witnesses

This module completes the formalization of Christopher L. Baldwin,
*Sub-ballistic operator growth in spin chains with heavy-tailed random fields*
(`arXiv:2409.17242v1`), under standard Lean axioms.

Combining the horizon-$T$ time-reversal correspondence (`DisorderedSpinChain.reverse`), the
strong-field local obstacle inequalities and nested integral bounds, the Borel–Cantelli
obstacle-counting asymptotics for power-law random fields, and the Section IV gauge-equivalence
construction (`GaugeEquivalence.lean`), we establish:

1. Deterministic Heisenberg-picture factorial, exponential, and single-obstacle Lieb–Robinson
   bounds on `DisorderedSpinChain N d`, together with the conventional ballistic bound and pure-
   and mixed-state linear-response commutator bounds (Eqs. (10)–(12), (23)–(24), (41a)–(41b)).
2. Almost-sure explicit sub-ballistic Lieb–Robinson bounds, stretched-exponential decay for all
   dynamical exponents $1 \le z < 1 / \alpha$ when $\alpha < 1$ with field-only decay constant
   $C' > 0$, pure- and mixed-state linear-response suppression, headline corollaries ruling out
   ballistic growth ($\alpha < 1$), diffusive growth ($\alpha < 1/2$), and arbitrary finite
   exponents at sufficiently small $\alpha$, and the full phase-diagram impossibility theorem for
   $z < \max\{1 / \alpha, 1\}$ (Eqs. (51)–(54), Fig. 1).
3. Critical $z = 1 / \alpha$ (including $\alpha = 1$) almost-sure infinite-subsequence suppression
   along a single strictly increasing random site sequence $y_0 < y_1 < \cdots$ for arbitrarily
   small generalized velocities $v > 0$ (Eq. (55)).
4. Concrete non-vacuous witnesses on $\bigotimes_{j \in \mathbb{N}} \mathrm{Pareto}(1, \alpha)$
   coupled to interacting $N$-qubit Pauli-$X X$ / Pauli-$Z$ spin chains, ruling out super-diffusive
   growth ($z = 3/2$ at $\alpha = 1/2$) and diffusive growth ($z = 2$ at $\alpha = 1/3$), paired
   with an almost-sure heavy-tailed witness of exact ballistic transport when the derivative bound
   is dropped.

## Main declarations

- `Papers.«arxiv-2409.17242».DisorderedSpinChain.lrWeight_le_factorial_obstacleCount`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.lrWeight_le_exp_obstacleCount`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.lrWeight_strong_obstacle_le`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.liebRobinson_linearResponse_state`: deterministic
  Heisenberg-picture obstacle and state/ensemble linear-response bounds.
- `Papers.«arxiv-2409.17242».typicalFieldScale`, `Papers.«arxiv-2409.17242».stretchedExpConst`:
  field-only typical scale $h_0 > 0$ and stretched-exponential decay constant $C' > 0$.
- `Papers.«arxiv-2409.17242».subballistic_lr_bound_explicit_ae`,
  `Papers.«arxiv-2409.17242».subballistic_stretched_exp_bound_ae`,
  `Papers.«arxiv-2409.17242».subballistic_linear_response_ae`,
  `Papers.«arxiv-2409.17242».subballistic_linear_response_state_ae`,
  `Papers.«arxiv-2409.17242».impossibility_of_ballistic_growth_ae`,
  `Papers.«arxiv-2409.17242».impossibility_of_diffusive_growth_ae`,
  `Papers.«arxiv-2409.17242».impossibility_of_finite_exponent_for_small_alpha_ae`,
  `Papers.«arxiv-2409.17242».phase_diagram_impossibility_ae`: almost-sure sub-ballistic
  Lieb–Robinson, linear-response, and phase-diagram impossibility theorems.
- `Papers.«arxiv-2409.17242».critical_subsequence_step_ae`,
  `Papers.«arxiv-2409.17242».critical_subsequence_bound_ae`,
  `Papers.«arxiv-2409.17242».exists_critical_subsequence_ae`: critical $z = 1 / \alpha$
  almost-sure infinite-subsequence suppression.
- `Papers.«arxiv-2409.17242».paretoFieldModelOf`, `Papers.«arxiv-2409.17242».paretoFieldModel`,
  `Papers.«arxiv-2409.17242».qubitPauliChain`,
  `Papers.«arxiv-2409.17242».exists_nonvacuous_pareto_spinChain_witness`,
  `Papers.«arxiv-2409.17242».exists_nonvacuous_diffusive_pareto_witness`,
  `Papers.«arxiv-2409.17242».exists_heavy_tail_ballistic_without_deriv_bound`: concrete heavy-tailed
  qubit spin-chain witnesses.

## Source correspondence

- `main.tex` (`arXiv:2409.17242v1`):
  - Abstract, Intro, Sec. IV (`main.tex:19–21, 53–54, 704–705`):
    `impossibility_of_ballistic_growth_ae`, `impossibility_of_diffusive_growth_ae`,
    `impossibility_of_finite_exponent_for_small_alpha_ae`, `phase_diagram_impossibility_ae`.
  - Sec. II.B–C, Eqs. (10)–(12), (23)–(24): `DisorderedSpinChain.liebRobinson_factorial`,
    `DisorderedSpinChain.liebRobinson_exp`, `DisorderedSpinChain.liebRobinson_linearResponse`,
    `DisorderedSpinChain.liebRobinson_linearResponse_state`.
  - `[Heisenberg_note]` & Sec. III.A, Eqs. (41a)–(41b):
    `DisorderedSpinChain.lrWeight_le_factorial_obstacleCount`,
    `DisorderedSpinChain.lrWeight_le_exp_obstacleCount`.
  - Sec. III.D, Eqs. (51)–(54) & Fig. 1: `subballistic_lr_bound_explicit_ae`,
    `subballistic_stretched_exp_bound_ae`, `subballistic_linear_response_ae`,
    `subballistic_linear_response_state_ae`.
  - Sec. III.D, Eq. (55): `DisorderedSpinChain.lrWeight_strong_obstacle_le`,
    `critical_subsequence_step_ae`, `critical_subsequence_bound_ae`,
    `exists_critical_subsequence_ae`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory PaperLib.QuantumInformation intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2409_17242

namespace DisorderedSpinChain

section HeisenbergObstacleBounds

/-- Time-reversal invariance of the effective obstacle coupling constant. -/
@[simp]
lemma reverse_couplingConstant {N d : ℕ} (C : DisorderedSpinChain N d) (T h₀ : ℝ) :
    (C.reverse T).couplingConstant h₀ = C.couplingConstant h₀ := by
  simp only [couplingConstant_def, reverse_J, reverse_ζ, reverse_b, reverse_Δ]

/-- Conventional factorial Lieb–Robinson bound for a disordered spin chain (Eq. (23)). -/
theorem liebRobinson_factorial {N d : ℕ} (C : DisorderedSpinChain N d)
    {x y : Fin N} (hxy : x ≤ y) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {t : ℝ} (ht : 0 ≤ t) :
    lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
      2 * ‖A_x‖ * (4 * C.J * t) ^ (y.1 - x.1) / Nat.factorial (y.1 - x.1) := by
  simpa only [toNearestNeighborChain_J] using
    PaperLib.QuantumInformation.liebRobinson_factorial C.toNearestNeighborChain hxy hAx ht

/-- Conventional exponential Lieb–Robinson bound with ballistic velocity $4 e J$ (Eq. (24)). -/
theorem liebRobinson_exp {N d : ℕ} (C : DisorderedSpinChain N d)
    {x y : Fin N} (hxy : x ≤ y) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {t : ℝ} (ht : 0 ≤ t) :
    lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
      2 * ‖A_x‖ * Real.exp (4 * Real.exp 1 * C.J * t - ((y.1 - x.1 : ℕ) : ℝ)) := by
  simpa only [toNearestNeighborChain_J] using
    PaperLib.QuantumInformation.liebRobinson_exp C.toNearestNeighborChain hxy hAx ht

/-- Pure-state linear-response commutator bound controlled by `lrWeight` (Eqs. (11)–(12)). -/
theorem liebRobinson_linearResponse {N d : ℕ} (C : DisorderedSpinChain N d)
    (y : Fin N) (A_x B_y : SpinChainOp N d) (hBy : IsSupportedOn ({y} : Finset (Fin N)) B_y)
    (t : ℝ) (ψ : SpinChainSpace N d) (hψ : ‖ψ‖ = 1) :
    ‖⟪ψ, ⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆ ψ⟫_ℂ‖ ≤
      ‖⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆‖ ∧
    ‖⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆‖ ≤
      2 * lrWeight C.toNearestNeighborChain.hamiltonian A_x y t * ‖B_y‖ :=
  PaperLib.QuantumInformation.liebRobinson_linearResponse C.toNearestNeighborChain.hamiltonian
    y A_x B_y hBy t ψ hψ

/-- General state/ensemble linear-response bound (Sec. II.B, Eqs. (11)–(12)): for any continuous
linear expectation functional $\varphi : \mathrm{SpinChainOp}\,N\,d \toL[\mathbb{C}] \mathbb{C}$
with $\lVert \varphi \rVert \le 1$ (including any pure state or mixed density-matrix ensemble),
the linear-response function $\chi_{AB}(t) = i \varphi([A_x(t), B_y])$ satisfies
$\lvert \chi_{AB}(t) \rvert \le \lVert [\mathcal{P}_{\ge y} A_x(t), B_y] \rVert \le
2 \lVert \mathcal{P}_{\ge y} A_x(t) \rVert \lVert B_y \rVert$. -/
theorem liebRobinson_linearResponse_state {N d : ℕ} (C : DisorderedSpinChain N d)
    (y : Fin N) (A_x B_y : SpinChainOp N d) (hBy : IsSupportedOn ({y} : Finset (Fin N)) B_y)
    (t : ℝ) (φ : SpinChainOp N d →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    ‖Complex.I * φ ⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆‖ ≤
      ‖⁅projSuperop (geSites N y)
        (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆‖ ∧
    ‖⁅projSuperop (geSites N y)
        (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆‖ ≤
      2 * lrWeight C.toNearestNeighborChain.hamiltonian A_x y t * ‖B_y‖ := by
  have hy_sub : ({y} : Finset (Fin N)) ⊆ geSites N y := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp
  have hlie : ⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆ =
      ⁅projSuperop (geSites N y)
        (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆ :=
    (projSuperop_lie_of_subset hy_sub hBy
      (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x)).symm
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_I, one_mul, hlie]
    calc ‖φ ⁅projSuperop (geSites N y)
            (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆‖
        ≤ ‖φ‖ * ‖⁅projSuperop (geSites N y)
            (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆‖ :=
          φ.le_opNorm _
      _ ≤ 1 * ‖⁅projSuperop (geSites N y)
            (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ = ‖⁅projSuperop (geSites N y)
            (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x), B_y⁆‖ := one_mul _
  · set P := projSuperop (geSites N y) (heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x)
    change ‖P * B_y - B_y * P‖ ≤ 2 * ‖P‖ * ‖B_y‖
    calc ‖P * B_y - B_y * P‖
        ≤ ‖P * B_y‖ + ‖B_y * P‖ := norm_sub_le _ _
      _ ≤ ‖P‖ * ‖B_y‖ + ‖B_y‖ * ‖P‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖P‖ * ‖B_y‖ := by ring

/-- Deterministic Heisenberg-picture factorial Lieb–Robinson bound in terms of the number
`obstacleCount` of disjoint 3-site obstacle blocks between $x$ and $y$ (Eq. (41a)). -/
theorem lrWeight_le_factorial_obstacleCount {N d : ℕ} (C : DisorderedSpinChain N d)
    {x y : Fin N} (hxy : x ≤ y) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {h : ℕ → ℝ}
    (hfield : ∀ j : Fin N, C.field j = h j.1) {h₀ M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    let n := obstacleCount h x.1 (y.1 - x.1) h₀ M
    lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
      4 * ‖A_x‖ * (C.couplingConstant h₀ * t / M) ^ n / Nat.factorial n := by
  classical
  intro n
  let r : ℕ := y.1 - x.1
  have hxy_add : x.1 + r = y.1 := Nat.add_sub_of_le hxy
  let B : Finset ℕ := (Finset.range (r / 3)).filter (fun b ↦ isObstacleBlock h x.1 h₀ M b)
  have hB_card : B.card = n := by
    dsimp only [B, n, r]
    rw [obstacleCount_def]
  let emb : Fin n ↪o ℕ := B.orderEmbOfFin hB_card
  have hemb_lt : ∀ i : Fin n, emb i < r / 3 := fun i ↦
    Finset.mem_range.mp (Finset.mem_filter.mp (B.orderEmbOfFin_mem hB_card i)).1
  have hemb_obs : ∀ i : Fin n, isObstacleBlock h x.1 h₀ M (emb i) := fun i ↦
    (Finset.mem_filter.mp (B.orderEmbOfFin_mem hB_card i)).2
  have hcenter_le_y : ∀ i : Fin n, x.1 + 2 + 3 * emb i + 1 ≤ y.1 := fun i ↦ by
    have hmul : 3 * (emb i + 1) ≤ 3 * (r / 3) := Nat.mul_le_mul_left 3 (hemb_lt i)
    have hdiv : 3 * (r / 3) ≤ r := Nat.mul_div_le r 3
    omega
  let centers : Fin n → Fin N := fun i ↦
    ⟨x.1 + 2 + 3 * emb i, by
      have := hcenter_le_y i
      have := y.isLt
      omega⟩
  have hfirst : ∀ i : Fin n, (x : ℤ) + 2 ≤ (centers i : ℤ) := fun i ↦ by
    change (x.1 : ℤ) + 2 ≤ ((x.1 + 2 + 3 * emb i : ℕ) : ℤ)
    omega
  have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      (centers ⟨i, by omega⟩ : ℤ) + 3 ≤ (centers ⟨i + 1, hi⟩ : ℤ) := fun i hi ↦ by
    have hlt : emb ⟨i, by omega⟩ < emb ⟨i + 1, hi⟩ :=
      emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    change ((x.1 + 2 + 3 * emb ⟨i, by omega⟩ : ℕ) : ℤ) + 3 ≤
      ((x.1 + 2 + 3 * emb ⟨i + 1, hi⟩ : ℕ) : ℤ)
    omega
  have hlast : ∀ i : Fin n, (centers i : ℤ) + 1 ≤ (y : ℤ) := fun i ↦ by
    have := hcenter_le_y i
    change ((x.1 + 2 + 3 * emb i : ℕ) : ℤ) + 1 ≤ (y.1 : ℤ)
    omega
  rw [← C.transformedWeight_reverse_eq_lrWeight t A_x y, ← C.reverse_couplingConstant t h₀]
  refine (C.reverse t).transformedWeight_le_factorial_of_obstacles hAx hM n centers
    hfirst hstep hlast (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ht
  · rw [reverse_field, hfield]
    dsimp only [centers]
    rw [show x.1 + 2 + 3 * emb i - 1 = x.1 + 1 + 3 * emb i by omega]
    exact ((isObstacleBlock_iff h x.1 h₀ M (emb i)).mp (hemb_obs i)).1.le
  · rw [reverse_field, hfield]
    exact ((isObstacleBlock_iff h x.1 h₀ M (emb i)).mp (hemb_obs i)).2.1
  · rw [reverse_field, hfield]
    dsimp only [centers]
    rw [show x.1 + 2 + 3 * emb i + 1 = x.1 + 3 + 3 * emb i by omega]
    exact ((isObstacleBlock_iff h x.1 h₀ M (emb i)).mp (hemb_obs i)).2.2.le

/-- Deterministic Heisenberg-picture exponential Lieb–Robinson bound in terms of `obstacleCount`
(Eq. (41b)). -/
theorem lrWeight_le_exp_obstacleCount {N d : ℕ} (C : DisorderedSpinChain N d)
    {x y : Fin N} (hxy : x ≤ y) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {h : ℕ → ℝ}
    (hfield : ∀ j : Fin N, C.field j = h j.1) {h₀ M : ℝ} (hM : 0 < M) (hh0 : 0 ≤ h₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let n := obstacleCount h x.1 (y.1 - x.1) h₀ M
    lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
      4 * ‖A_x‖ * Real.exp (Real.exp 1 * C.couplingConstant h₀ * t / M - n) := by
  intro n
  have hfac := C.lrWeight_le_factorial_obstacleCount hxy hAx hfield hM ht (h₀ := h₀)
  have hu_nn : 0 ≤ C.couplingConstant h₀ * t / M :=
    div_nonneg (mul_nonneg (C.couplingConstant_nonneg hh0) ht) hM.le
  have hexp := pow_div_factorial_le_exp_mul_sub hu_nn n
  calc lrWeight C.toNearestNeighborChain.hamiltonian A_x y t
      ≤ 4 * ‖A_x‖ * ((C.couplingConstant h₀ * t / M) ^ n / Nat.factorial n) := by
          simpa only [mul_div_assoc] using hfac
    _ ≤ 4 * ‖A_x‖ * Real.exp (Real.exp 1 * (C.couplingConstant h₀ * t / M) - n) := by gcongr
    _ = 4 * ‖A_x‖ * Real.exp (Real.exp 1 * C.couplingConstant h₀ * t / M - n) := by
          rw [show Real.exp 1 * (C.couplingConstant h₀ * t / M) =
            Real.exp 1 * C.couplingConstant h₀ * t / M by ring]

/-- Single strong-obstacle Heisenberg Lieb–Robinson bound past site $j + 1$:
$f_x(j + 1, t) \le 2 \lVert A_x \rVert K t / |h_j|$ (Eq. (55)). -/
theorem lrWeight_strong_obstacle_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0) {h₀ : ℝ}
    (hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀) (hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀)
    {x : Fin N} (hxj : (x : ℤ) + 2 ≤ (j : ℤ)) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {t : ℝ} (ht : 0 ≤ t) :
    lrWeight C.toNearestNeighborChain.hamiltonian A_x ((j : ℤ) + 1) t ≤
      2 * ‖A_x‖ * (C.couplingConstant h₀ * t / |C.field j|) := by
  have hh0 : 0 ≤ h₀ := le_trans (abs_nonneg _) hhL
  rw [← C.transformedWeight_reverse_eq_lrWeight t A_x ((j : ℤ) + 1),
    ← C.reverse_couplingConstant t h₀]
  have hobs := (C.reverse t).transformedWeight_obstacle_le j hj0 hjN
    (by simpa only [reverse_field] using hhj) (by simpa only [reverse_field] using hhL)
    (by simpa only [reverse_field] using hhR) (k := (j : ℤ) - 3) (by omega) le_rfl hAx ht
  rw [reverse_field] at hobs
  have hint : ∫ u in 0..t, (C.reverse t).transformedWeight A_x ((j : ℤ) - 3 + 1) u ≤
      t * (2 * ‖A_x‖) := by
    calc ∫ u in 0..t, (C.reverse t).transformedWeight A_x ((j : ℤ) - 3 + 1) u
        ≤ ∫ _u in 0..t, (2 * ‖A_x‖) :=
          intervalIntegral.integral_mono_on ht
            (((C.reverse t).continuous_transformedWeight A_x _).intervalIntegrable 0 t)
            intervalIntegrable_const (fun u _ ↦ (C.reverse t).transformedWeight_le A_x _ u)
      _ = t * (2 * ‖A_x‖) := by
          simp [smul_eq_mul]
          ring
  have hK_nn : 0 ≤ (C.reverse t).couplingConstant h₀ / |C.field j| :=
    div_nonneg ((C.reverse t).couplingConstant_nonneg hh0) (abs_nonneg _)
  exact (hobs.trans (mul_le_mul_of_nonneg_left hint hK_nn)).trans_eq (by ring)

end HeisenbergObstacleBounds

end DisorderedSpinChain

section SubballisticMainTheorems

/-- Uniform effective obstacle coupling constant
$K(d, J, \zeta, b, \Delta, h_0) := 8 d (d - 1) J [\zeta + 2 h_0 b + 4 (d^2 - d + 3) J] / \Delta$,
independent of chain size $N$ and disorder realization $\omega$. -/
def uniformCouplingConstant (d : ℕ) (J ζ b Δ h₀ : ℝ) : ℝ :=
  8 * (d : ℝ) * ((d : ℝ) - 1) * J * (ζ + 2 * h₀ * b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * J) / Δ

/-- Definitional expansion of `uniformCouplingConstant`. -/
lemma uniformCouplingConstant_def (d : ℕ) (J ζ b Δ h₀ : ℝ) :
    uniformCouplingConstant d J ζ b Δ h₀ =
      8 * (d : ℝ) * ((d : ℝ) - 1) * J *
        (ζ + 2 * h₀ * b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * J) / Δ := by rfl

private lemma dim_factors_nonneg (d : ℕ) :
    0 ≤ (d : ℝ) * ((d : ℝ) - 1) ∧ 0 ≤ (d : ℝ) ^ 2 - (d : ℝ) + 3 := by
  have h1 : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
  exact ⟨h1, by linarith [show (d : ℝ) ^ 2 - (d : ℝ) + 3 = (d : ℝ) * ((d : ℝ) - 1) + 3 by ring]⟩

/-- Nonnegativity of `uniformCouplingConstant` for nonnegative bounds and positive gap. -/
lemma uniformCouplingConstant_nonneg {d : ℕ} {J ζ b Δ h₀ : ℝ}
    (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) (hh0 : 0 ≤ h₀) :
    0 ≤ uniformCouplingConstant d J ζ b Δ h₀ := by
  rw [uniformCouplingConstant_def]
  obtain ⟨hdd, hquad⟩ := dim_factors_nonneg d
  have hmul : 0 ≤ 8 * (d : ℝ) * ((d : ℝ) - 1) * J := by
    rw [show 8 * (d : ℝ) * ((d : ℝ) - 1) * J = 8 * ((d : ℝ) * ((d : ℝ) - 1)) * J by ring]
    positivity
  exact div_nonneg (mul_nonneg hmul (by positivity)) hΔ.le

/-- `DisorderedSpinChain.couplingConstant` agrees with `uniformCouplingConstant` at the chain's
own parameters. -/
lemma DisorderedSpinChain.couplingConstant_eq_uniform {N d : ℕ}
    (C : DisorderedSpinChain N d) (h₀ : ℝ) :
    C.couplingConstant h₀ = uniformCouplingConstant d C.J C.ζ C.b C.Δ h₀ := by
  rw [DisorderedSpinChain.couplingConstant_def, uniformCouplingConstant_def]

/-- Monotonicity of `couplingConstant` under uniform parameter bounds $C.J \le J$, $C.\zeta \le
\zeta$, $C.b \le b$, and $\Delta \le C.\Delta$. -/
lemma DisorderedSpinChain.couplingConstant_le_uniform {N d : ℕ}
    (C : DisorderedSpinChain N d) {J ζ b Δ h₀ : ℝ}
    (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) (hh0 : 0 ≤ h₀)
    (hCJ : C.J ≤ J) (hCζ : C.ζ ≤ ζ) (hCb : C.b ≤ b) (hCΔ : Δ ≤ C.Δ) :
    C.couplingConstant h₀ ≤ uniformCouplingConstant d J ζ b Δ h₀ := by
  rw [DisorderedSpinChain.couplingConstant_def, uniformCouplingConstant_def]
  obtain ⟨hdd, hquad⟩ := dim_factors_nonneg d
  have h8 : 0 ≤ 8 * ((d : ℝ) * ((d : ℝ) - 1)) := by positivity
  have h1 : 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J ≤ 8 * (d : ℝ) * ((d : ℝ) - 1) * J := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCJ h8
  have h2 : C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * C.J ≤
      ζ + 2 * h₀ * b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * J := by
    linarith [mul_le_mul_of_nonneg_left hCb (by positivity : 0 ≤ 2 * h₀),
      mul_le_mul_of_nonneg_left hCJ (by positivity : 0 ≤ 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3))]
  have h1_nn : 0 ≤ 8 * (d : ℝ) * ((d : ℝ) - 1) * J := by
    simpa only [mul_assoc] using mul_nonneg h8 hJ
  have h2_nn : 0 ≤ ζ + 2 * h₀ * b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * J := by positivity
  have hC2_nn : 0 ≤ C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * C.J := by
    have := C.hζ
    have := C.hb
    have := C.hJ
    positivity
  exact (div_le_div_of_nonneg_right (mul_le_mul h1 h2 hC2_nn h1_nn) C.hΔ.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg h1_nn h2_nn) hΔ hCΔ)

/-- Canonical typical field scale $h_0 > 0$ associated with a `PowerLawFieldModel`, satisfying
$\Pr[|h_0| < h_0] \ge 1 / 2$ and depending only on the field distribution. -/
def typicalFieldScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) : ℝ := (exists_typicalScale F).choose

/-- Definitional expansion of `typicalFieldScale`. -/
lemma typicalFieldScale_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) :
    typicalFieldScale F = (exists_typicalScale F).choose := by rfl

/-- Strict positivity of `typicalFieldScale F`. -/
lemma typicalFieldScale_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) : 0 < typicalFieldScale F :=
  (exists_typicalScale F).choose_spec.1

/-- Lower bound $1 / 2 \le \mathrm{typicalProb}\,F\,(\mathrm{typicalFieldScale}\,F)$. -/
lemma half_le_typicalProb_typicalFieldScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) :
    1 / 2 ≤ typicalProb F (typicalFieldScale F) := (exists_typicalScale F).choose_spec.2

/-- Strict positivity of `typicalProb F (typicalFieldScale F)`. -/
lemma typicalProb_typicalFieldScale_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) :
    0 < typicalProb F (typicalFieldScale F) :=
  lt_of_lt_of_le (by norm_num) (half_le_typicalProb_typicalFieldScale F)

/-- Field-distribution stretched-exponential constant $C' := C_0 p(h_0)^2 / 12 > 0$, depending
solely on the random field model `F` and nothing else. -/
def stretchedExpConst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : PowerLawFieldModel P) : ℝ := F.C₀ * (typicalProb F (typicalFieldScale F)) ^ 2 / 12

/-- Definitional expansion of `stretchedExpConst`. -/
lemma stretchedExpConst_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) :
    stretchedExpConst F = F.C₀ * (typicalProb F (typicalFieldScale F)) ^ 2 / 12 := by rfl

/-- Strict positivity of `stretchedExpConst F`. -/
lemma stretchedExpConst_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) : 0 < stretchedExpConst F := by
  rw [stretchedExpConst_def]
  have := typicalProb_typicalFieldScale_pos F
  positivity [F.hC₀]

private lemma tendsto_const_mul_inv_rpow {c η : ℝ} (hη : 0 < η) :
    Tendsto (fun r : ℕ ↦ c * ((r : ℝ) ^ η)⁻¹) atTop (nhds 0) := by
  simpa only [mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul c

/-- Algebraic equivalence between the additive and front-factored exponent forms of the explicit
sub-ballistic Lieb–Robinson bound (Eq. (51)). -/
lemma exp_arg_eq_front {C₀ p α β K t r : ℝ} (hC₀ : C₀ ≠ 0) (hp : p ≠ 0) (hr : 0 < r) :
    let v₀ := 6 * Real.exp 1 * K / (C₀ * p ^ 2)
    Real.exp 1 * K * t / r ^ β - C₀ * p ^ 2 * r ^ (1 - α * β) / 6 =
      -(C₀ * p ^ 2 * r ^ (1 - α * β) / 6) * (1 - v₀ * t / r ^ (1 + (1 - α) * β)) := by
  intro v₀
  have hrpow : r ^ (1 - α * β) / r ^ (1 + (1 - α) * β) = 1 / r ^ β := by
    rw [← Real.rpow_sub hr, show (1 - α * β) - (1 + (1 - α) * β) = -β by ring,
      Real.rpow_neg hr.le, one_div]
  have hmul : (C₀ * p ^ 2 / 6) * v₀ = Real.exp 1 * K := by
    dsimp only [v₀]
    field_simp [hC₀, hp]
  calc Real.exp 1 * K * t / r ^ β - C₀ * p ^ 2 * r ^ (1 - α * β) / 6
      = ((C₀ * p ^ 2 / 6) * v₀) * t * (1 / r ^ β) - C₀ * p ^ 2 * r ^ (1 - α * β) / 6 := by
          rw [hmul]
          ring
    _ = ((C₀ * p ^ 2 / 6) * v₀) * t * (r ^ (1 - α * β) / r ^ (1 + (1 - α) * β)) -
          C₀ * p ^ 2 * r ^ (1 - α * β) / 6 := by rw [hrpow]
    _ = -(C₀ * p ^ 2 * r ^ (1 - α * β) / 6) * (1 - v₀ * t / r ^ (1 + (1 - α) * β)) := by ring

/-- Explicit almost-sure sub-ballistic Lieb–Robinson bound for any $\beta \in (0, 1 / \alpha)$ in
both additive and front-factored forms (Eq. (51)), valid uniformly across all system sizes $N$ and
all disordered spin chains realizing the random fields `F`. -/
theorem subballistic_lr_bound_explicit_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (d : ℕ) {J ζ b Δ : ℝ}
    (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) {h₀ : ℝ}
    (hh0 : 0 ≤ h₀) (hp : 0 < typicalProb F h₀) (x_site : ℕ) {β : ℝ}
    (hβ : 0 < β) (hβα : β < 1 / F.α) :
    let K := uniformCouplingConstant d J ζ b Δ h₀
    let p := typicalProb F h₀
    let v₀ := 6 * Real.exp 1 * K / (F.C₀ * p ^ 2)
    ∀ᵐ ω ∂P, ∃ R : ℕ, 1 ≤ R ∧
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
        x.1 = x_site → x ≤ y → R ≤ y.1 - x.1 →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x → 0 ≤ t →
        lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
          4 * ‖A_x‖ * Real.exp
            (Real.exp 1 * K * t / ((y.1 - x.1 : ℕ) : ℝ) ^ β -
              F.C₀ * p ^ 2 * ((y.1 - x.1 : ℕ) : ℝ) ^ (1 - F.α * β) / 6) ∧
        lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
          4 * ‖A_x‖ * Real.exp
            (-(F.C₀ * p ^ 2 * ((y.1 - x.1 : ℕ) : ℝ) ^ (1 - F.α * β) / 6) *
              (1 - v₀ * t / ((y.1 - x.1 : ℕ) : ℝ) ^ (1 + (1 - F.α) * β))) := by
  intro K p v₀
  filter_upwards [obstacleCount_eventually_ge_ae F x_site hβ hβα hp] with ω hω
  rcases Filter.eventually_atTop.mp hω with ⟨R₀, hR₀⟩
  refine ⟨max R₀ 1, le_max_right R₀ 1, ?_⟩
  intro N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht
  set r : ℕ := y.1 - x.1 with hr_def
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have := (le_max_right R₀ 1).trans hr
    positivity
  have hM_pos : 0 < (r : ℝ) ^ β := Real.rpow_pos_of_pos hr_pos β
  have hexp_obs := C.lrWeight_le_exp_obstacleCount hxy hAx (h := fun j ↦ F.field j ω)
    hfield hM_pos hh0 ht (h₀ := h₀)
  dsimp only at hexp_obs
  rw [← hr_def, hx] at hexp_obs
  have hK_le : C.couplingConstant h₀ ≤ K :=
    C.couplingConstant_le_uniform hJ hζ hb hΔ hh0 hCJ hCζ hCb hCΔ
  have hn_ge := hR₀ r ((le_max_left R₀ 1).trans hr)
  have hterm1 : Real.exp 1 * C.couplingConstant h₀ * t / (r : ℝ) ^ β ≤
      Real.exp 1 * K * t / (r : ℝ) ^ β :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (Real.exp_pos 1).le) ht)
      hM_pos.le
  have hterm2 : F.C₀ * p ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 6 ≤
      (obstacleCount (fun j ↦ F.field j ω) x_site r h₀ ((r : ℝ) ^ β) : ℝ) := by
    dsimp only [p]
    linarith
  have hbound1 : lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
      4 * ‖A_x‖ * Real.exp (Real.exp 1 * K * t / (r : ℝ) ^ β -
        F.C₀ * p ^ 2 * (r : ℝ) ^ (1 - F.α * β) / 6) :=
    hexp_obs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  refine ⟨hbound1, ?_⟩
  have hfront := exp_arg_eq_front (α := F.α) (β := β) (K := K) (t := t) F.hC₀.ne' hp.ne' hr_pos
  dsimp only [p, v₀] at hbound1 hfront ⊢
  rwa [← hfront]

/-- **Main Sub-Ballistic Stretched-Exponential Lieb–Robinson Theorem** (Sec. III.D, Eqs. (52)–(54),
`main.tex:667–676`): when $\alpha < 1$, for every dynamical exponent $z \in [1, 1 / \alpha)$
(including $z = 1$), every stretched-exponential exponent
$\gamma < (1 - \alpha z) / (1 - \alpha)$, and every generalized velocity $v > 0$, almost surely
beyond a finite random distance $R'$ all spin chains realizing `F` with uniform bounds
$(J, \zeta, b, \Delta)$ obey $f_x(y, t) \le 4 \lVert A_x \rVert \exp(-C' |y - x|^\gamma)$ whenever
$v t \le |y - x|^z$, where $C' = \mathrm{stretchedExpConst}\,F > 0$ depends solely on `F`. -/
theorem subballistic_stretched_exp_bound_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (hα : F.α < 1) {z γ v : ℝ}
    (hz1 : 1 ≤ z) (hzα : z < 1 / F.α) (hγ : γ < (1 - F.α * z) / (1 - F.α)) (hv : 0 < v)
    (x_site d : ℕ) {J ζ b Δ : ℝ} (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
        x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x → 0 ≤ t → v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) ^ z →
        lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
          4 * ‖A_x‖ * Real.exp (-stretchedExpConst F * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  have h1mα : 0 < 1 - F.α := sub_pos.mpr hα
  have h1mαz : 0 < 1 - F.α * z := by
    have := (lt_div_iff₀' F.hα).mp hzα
    linarith
  let γ₀ : ℝ := (1 - F.α * z) / (2 * (1 - F.α))
  have hγ₀_lt : γ₀ < (1 - F.α * z) / (1 - F.α) := by
    dsimp only [γ₀]
    rw [div_lt_div_iff₀ (by positivity) h1mα]
    nlinarith
  let γ₁ : ℝ := max γ γ₀
  have hγ₁_pos : 0 < γ₁ := (div_pos h1mαz (by positivity)).trans_le (le_max_right γ γ₀)
  have hγ₁_lt : γ₁ < (1 - F.α * z) / (1 - F.α) := max_lt hγ hγ₀_lt
  have hγ_le : γ ≤ γ₁ := le_max_left γ γ₀
  have hγ₁_lt_one : γ₁ < 1 := by
    have hα_le : F.α ≤ F.α * z := le_mul_of_one_le_right F.hα.le hz1
    have hdiv_le_one : (1 - F.α * z) / (1 - F.α) ≤ 1 := (div_le_one h1mα).mpr (by linarith)
    exact hγ₁_lt.trans_le hdiv_le_one
  let β : ℝ := (1 - γ₁) / F.α
  have hβ : 0 < β := div_pos (sub_pos.mpr hγ₁_lt_one) F.hα
  have hβα : β < 1 / F.α := div_lt_div_of_pos_right (by linarith) F.hα
  have h1mαβ : 1 - F.α * β = γ₁ := by
    dsimp only [β]
    rw [mul_div_cancel₀ _ F.hα.ne']
    ring
  have hzβ : z - β < γ₁ := by
    have hmul : γ₁ * (1 - F.α) < 1 - F.α * z := (lt_div_iff₀ h1mα).mp hγ₁_lt
    linarith [(lt_div_iff₀' F.hα).mpr (show F.α * (z - γ₁) < 1 - γ₁ by nlinarith)]
  let h₀ := typicalFieldScale F
  have hh0 : 0 ≤ h₀ := (typicalFieldScale_pos F).le
  have hp : 0 < typicalProb F h₀ := typicalProb_typicalFieldScale_pos F
  let K := uniformCouplingConstant d J ζ b Δ h₀
  have hK_nn : 0 ≤ K := uniformCouplingConstant_nonneg hJ hζ hb hΔ hh0
  let η : ℝ := γ₁ - (z - β)
  have hC'_pos : 0 < stretchedExpConst F := stretchedExpConst_pos F
  rcases Filter.eventually_atTop.mp
      ((tendsto_const_mul_inv_rpow (c := Real.exp 1 * K / v) (sub_pos.mpr hzβ)).eventually
        (Iic_mem_nhds hC'_pos)) with ⟨R₂, hR₂⟩
  filter_upwards [subballistic_lr_bound_explicit_ae F d hJ hζ hb hΔ hh0 hp x_site hβ hβα]
    with ω ⟨R₁, hR₁_ge1, hR₁⟩
  refine ⟨max R₁ R₂, hR₁_ge1.trans (le_max_left R₁ R₂), ?_⟩
  intro N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht hvt
  set r : ℕ := y.1 - x.1
  have hr₁ : R₁ ≤ r := (le_max_left R₁ R₂).trans hr
  have hr₂ : R₂ ≤ r := (le_max_right R₁ R₂).trans hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR₁_ge1.trans hr₁
  have hr_pos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans_le hr_ge1
  have hexp := (hR₁ N C x y A_x t hx hxy hr₁ hCJ hCζ hCb hCΔ hfield hAx ht).1
  rw [h1mαβ] at hexp
  have ht_le : t ≤ (r : ℝ) ^ z / v := (le_div_iff₀' hv).mpr hvt
  have hKt : Real.exp 1 * K * t / (r : ℝ) ^ β ≤ (Real.exp 1 * K / v) * (r : ℝ) ^ (z - β) := by
    calc Real.exp 1 * K * t / (r : ℝ) ^ β
        ≤ Real.exp 1 * K * ((r : ℝ) ^ z / v) / (r : ℝ) ^ β :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le (mul_nonneg (Real.exp_pos 1).le hK_nn))
            (Real.rpow_pos_of_pos hr_pos β).le
      _ = (Real.exp 1 * K / v) * ((r : ℝ) ^ z / (r : ℝ) ^ β) := by ring
      _ = (Real.exp 1 * K / v) * (r : ℝ) ^ (z - β) := by rw [← Real.rpow_sub hr_pos]
  have hrpow_split : (r : ℝ) ^ (z - β) = ((r : ℝ) ^ η)⁻¹ * (r : ℝ) ^ γ₁ := by
    rw [show z - β = -η + γ₁ by dsimp only [η]; ring, Real.rpow_add hr_pos,
      Real.rpow_neg hr_pos.le]
  have hsmall :
      (Real.exp 1 * K / v) * (r : ℝ) ^ (z - β) ≤ stretchedExpConst F * (r : ℝ) ^ γ₁ := by
    rw [hrpow_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR₂ r hr₂) (Real.rpow_pos_of_pos hr_pos _).le
  have hrpow_le : (r : ℝ) ^ γ ≤ (r : ℝ) ^ γ₁ := Real.rpow_le_rpow_of_exponent_le hr_ge1 hγ_le
  have hC'_def : F.C₀ * (typicalProb F h₀) ^ 2 * (r : ℝ) ^ γ₁ / 6 =
      2 * stretchedExpConst F * (r : ℝ) ^ γ₁ := by
    rw [stretchedExpConst_def]
    dsimp only [h₀]
    ring
  refine hexp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hrpow_le hC'_pos.le]

/-- Pure-state sub-ballistic linear-response corollary: for $\alpha < 1$, $1 \le z < 1 / \alpha$,
$\gamma < (1 - \alpha z) / (1 - \alpha)$, and $v > 0$, the linear-response commutator expectation
decays at least as $8 \lVert A_x \rVert \lVert B_y \rVert \exp(-C' |y - x|^\gamma)$ along
$v t \le |y - x|^z$. -/
theorem subballistic_linear_response_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (hα : F.α < 1) {z γ v : ℝ}
    (hz1 : 1 ≤ z) (hzα : z < 1 / F.α) (hγ : γ < (1 - F.α * z) / (1 - F.α)) (hv : 0 < v)
    (x_site d : ℕ) {J ζ b Δ : ℝ} (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N)
        (A_x B_y : SpinChainOp N d) (ψ : SpinChainSpace N d) (t : ℝ),
        x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x → IsSupportedOn ({y} : Finset (Fin N)) B_y →
        ‖ψ‖ = 1 → 0 ≤ t → v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) ^ z →
        ‖⟪ψ, ⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆ ψ⟫_ℂ‖ ≤
          8 * ‖A_x‖ * ‖B_y‖ * Real.exp (-stretchedExpConst F * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  filter_upwards [subballistic_stretched_exp_bound_ae F hα hz1 hzα hγ hv x_site d hJ hζ hb hΔ]
    with ω ⟨R', hR'_ge1, hR'⟩
  refine ⟨R', hR'_ge1,
    fun N C x y A_x B_y ψ t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx hBy hψ ht hvt ↦ ?_⟩
  have hlr := C.liebRobinson_linearResponse y A_x B_y hBy t ψ hψ
  have hwt := hR' N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht hvt
  exact (hlr.1.trans hlr.2).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt zero_le_two)
      (norm_nonneg B_y)).trans_eq (by ring))

/-- General state/ensemble sub-ballistic linear-response corollary (Eqs. (11)–(12) + Eq. (54)):
for any normalized state/ensemble functional $\varphi$ with $\lVert \varphi \rVert \le 1$,
$\lvert \chi_{AB}(t) \rvert = \lvert i \varphi([A_x(t), B_y]) \rvert \le
8 \lVert A_x \rVert \lVert B_y \rVert \exp(-C' |y - x|^\gamma)$ along $v t \le |y - x|^z$. -/
theorem subballistic_linear_response_state_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (hα : F.α < 1) {z γ v : ℝ}
    (hz1 : 1 ≤ z) (hzα : z < 1 / F.α) (hγ : γ < (1 - F.α * z) / (1 - F.α)) (hv : 0 < v)
    (x_site d : ℕ) {J ζ b Δ : ℝ} (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N)
        (A_x B_y : SpinChainOp N d) (φ : SpinChainOp N d →L[ℂ] ℂ) (t : ℝ),
        x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x → IsSupportedOn ({y} : Finset (Fin N)) B_y →
        ‖φ‖ ≤ 1 → 0 ≤ t → v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) ^ z →
        ‖Complex.I * φ ⁅heisenbergEvol C.toNearestNeighborChain.hamiltonian t A_x, B_y⁆‖ ≤
          8 * ‖A_x‖ * ‖B_y‖ * Real.exp (-stretchedExpConst F * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  filter_upwards [subballistic_stretched_exp_bound_ae F hα hz1 hzα hγ hv x_site d hJ hζ hb hΔ]
    with ω ⟨R', hR'_ge1, hR'⟩
  refine ⟨R', hR'_ge1,
    fun N C x y A_x B_y φ t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx hBy hφ ht hvt ↦ ?_⟩
  have hlr := C.liebRobinson_linearResponse_state y A_x B_y hBy t φ hφ
  have hwt := hR' N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht hvt
  exact (hlr.1.trans hlr.2).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt zero_le_two)
      (norm_nonneg B_y)).trans_eq (by ring))

/-- **Impossibility of Ballistic Operator Growth for $\alpha < 1$** (`main.tex:20, 74, 192, 704`):
for every velocity $v > 0$ (however small) and every stretched-exponential exponent $\gamma < 1$,
almost surely beyond a finite distance $R'$ any operator evolving for time $v t \le |y - x|$
decays at least as $4 \lVert A_x \rVert \exp(-C' |y - x|^\gamma)$. -/
theorem impossibility_of_ballistic_growth_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (hα : F.α < 1) {γ v : ℝ}
    (hγ : γ < 1) (hv : 0 < v) (x_site d : ℕ) {J ζ b Δ : ℝ}
    (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
        x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x → 0 ≤ t → v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) →
        lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
          4 * ‖A_x‖ * Real.exp (-stretchedExpConst F * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  have hzα : (1 : ℝ) < 1 / F.α := (one_lt_div F.hα).mpr hα
  have hγ' : γ < (1 - F.α * 1) / (1 - F.α) := by
    rwa [mul_one, div_self (sub_ne_zero.mpr hα.ne')]
  filter_upwards [subballistic_stretched_exp_bound_ae F hα le_rfl hzα hγ' hv x_site d hJ hζ hb hΔ]
    with ω ⟨R', hR'_ge1, hR'⟩
  refine ⟨R', hR'_ge1, fun N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht hvt ↦ ?_⟩
  exact hR' N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht (by rwa [Real.rpow_one])

/-- **Impossibility of Diffusive Operator Growth for $\alpha < 1 / 2$** (`main.tex:20, 74, 192,
704`): whenever $\alpha < 1 / 2$, for every diffusion scale $v > 0$ and every
$\gamma < (1 - 2\alpha) / (1 - \alpha)$, almost surely beyond a finite distance $R'$ any operator
evolving for diffusive time $v t \le |y - x|^2$ decays at least as
$4 \lVert A_x \rVert \exp(-C' |y - x|^\gamma)$. -/
theorem impossibility_of_diffusive_growth_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (hα : F.α < 1 / 2) {γ v : ℝ}
    (hγ : γ < (1 - 2 * F.α) / (1 - F.α)) (hv : 0 < v) (x_site d : ℕ) {J ζ b Δ : ℝ}
    (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
        x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x → 0 ≤ t → v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) ^ 2 →
        lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
          4 * ‖A_x‖ * Real.exp (-stretchedExpConst F * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  have hα1 : F.α < 1 := by linarith
  have hzα : (2 : ℝ) < 1 / F.α := (lt_div_iff₀' F.hα).mpr (by linarith)
  have hγ' : γ < (1 - F.α * 2) / (1 - F.α) := by
    simpa only [mul_comm F.α 2] using hγ
  filter_upwards
    [subballistic_stretched_exp_bound_ae F hα1 (by norm_num) hzα hγ' hv x_site d hJ hζ hb hΔ]
    with ω ⟨R', hR'_ge1, hR'⟩
  refine ⟨R', hR'_ge1, fun N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht hvt ↦ ?_⟩
  exact hR' N C x y A_x t hx hxy hr hCJ hCζ hCb hCΔ hfield hAx ht
    (by simpa only [Real.rpow_two] using hvt)

/-- **Phase-Diagram Impossibility Theorem** (Fig. 1, `main.tex:47, 53`): for *any* power-law tail
exponent $\alpha > 0$ and *any* dynamical exponent $z < \max\{1 / \alpha, 1\}$ in the forbidden
region, there exist $C' > 0$ and $\gamma > 0$ (depending only on $F$ and $z$) such that for every
generalized velocity $v > 0$, site index $x_{\mathrm{site}}$, local dimension $d$, and uniform
spin-chain bounds $(J, \zeta, b, \Delta)$, almost surely beyond a finite distance $R'$ operator
growth with $v t \le |y - x|^z$ is stretched-exponentially suppressed. -/
theorem phase_diagram_impossibility_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) {z : ℝ}
    (hz : z < max (1 / F.α) 1) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ {v : ℝ}, 0 < v → ∀ (x_site d : ℕ) {J ζ b Δ : ℝ},
        0 ≤ J → 0 ≤ ζ → 0 ≤ b → 0 < Δ →
        ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
          ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
            x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
            C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
            (∀ j : Fin N, C.field j = F.field j.1 ω) →
            IsSupportedOn ({x} : Finset (Fin N)) A_x → 0 ≤ t →
            v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) ^ z →
            lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
              4 * ‖A_x‖ * Real.exp (-C' * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  rcases lt_or_ge z 1 with hz1 | hz1
  · refine ⟨1 / 2, by norm_num, 1, zero_lt_one, ?_⟩
    intro v hv x_site d J ζ b Δ hJ hζ hb hΔ
    rcases Filter.eventually_atTop.mp
        ((tendsto_const_mul_inv_rpow (c := 4 * Real.exp 1 * J / v) (sub_pos.mpr hz1)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨R₀, hR₀⟩
    refine Filter.Eventually.of_forall fun ω ↦ ⟨max R₀ 1, le_max_right R₀ 1, ?_⟩
    intro N C x y A_x t _hx hxy hr hCJ _hCζ _hCb _hCΔ _hfield hAx ht hvt
    set r : ℕ := y.1 - x.1
    have hr₀ : R₀ ≤ r := (le_max_left R₀ 1).trans hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have := (le_max_right R₀ 1).trans hr
      positivity
    have hJt : 4 * Real.exp 1 * C.J * t ≤ (4 * Real.exp 1 * J / v) * (r : ℝ) ^ z := by
      calc 4 * Real.exp 1 * C.J * t
          ≤ 4 * Real.exp 1 * J * ((r : ℝ) ^ z / v) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCJ (by positivity [Real.exp_pos 1]))
              ((le_div_iff₀' hv).mpr hvt) ht (by positivity [Real.exp_pos 1])
        _ = (4 * Real.exp 1 * J / v) * (r : ℝ) ^ z := by ring
    have hrpow_eq : (r : ℝ) ^ z = ((r : ℝ) ^ (1 - z))⁻¹ * (r : ℝ) := by
      rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add_one hr_pos.ne', show -(1 - z) + 1 = z by ring]
    have hsmall : (4 * Real.exp 1 * J / v) * (r : ℝ) ^ z ≤ (1 / 2 : ℝ) * (r : ℝ) := by
      rw [hrpow_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR₀ r hr₀) hr_pos.le
    refine (C.liebRobinson_exp hxy hAx ht).trans ?_
    refine (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg A_x] : 2 * ‖A_x‖ ≤ 4 * ‖A_x‖)
      (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [Real.rpow_one]
    linarith
  · have hzα : z < 1 / F.α := (lt_max_iff.mp hz).resolve_right (by linarith)
    have hα1 : F.α < 1 := by
      have := (lt_div_iff₀' F.hα).mp (lt_of_le_of_lt hz1 hzα)
      linarith
    have h1mα : 0 < 1 - F.α := sub_pos.mpr hα1
    have h1mαz : 0 < 1 - F.α * z := by
      have := (lt_div_iff₀' F.hα).mp hzα
      linarith
    let γ : ℝ := (1 - F.α * z) / (2 * (1 - F.α))
    have hγ_pos : 0 < γ := div_pos h1mαz (by positivity)
    have hγ_lt : γ < (1 - F.α * z) / (1 - F.α) := by
      dsimp only [γ]
      rw [div_lt_div_iff₀ (by positivity) h1mα]
      nlinarith
    exact ⟨stretchedExpConst F, stretchedExpConst_pos F, γ, hγ_pos,
      fun hv x_site d _ _ _ _ hJ hζ hb hΔ ↦
        subballistic_stretched_exp_bound_ae F hα1 hz1 hzα hγ_lt hv x_site d hJ hζ hb hΔ⟩

/-- **Impossibility of Arbitrary Finite Dynamical Exponents at Small $\alpha$** (`main.tex:20,
705`): for any finite dynamical exponent $z \in \mathbb{R}$, whenever the power-law tail exponent
satisfies $\alpha < 1 / \max(z, 1)$, operator growth with exponent $z$ is almost surely
stretched-exponentially suppressed. -/
theorem impossibility_of_finite_exponent_for_small_alpha_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (z : ℝ)
    (hα : F.α < 1 / max z 1) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ {v : ℝ}, 0 < v → ∀ (x_site d : ℕ) {J ζ b Δ : ℝ},
        0 ≤ J → 0 ≤ ζ → 0 ≤ b → 0 < Δ →
        ∀ᵐ ω ∂P, ∃ R' : ℕ, 1 ≤ R' ∧
          ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x y : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
            x.1 = x_site → x ≤ y → R' ≤ y.1 - x.1 →
            C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
            (∀ j : Fin N, C.field j = F.field j.1 ω) →
            IsSupportedOn ({x} : Finset (Fin N)) A_x → 0 ≤ t →
            v * t ≤ ((y.1 - x.1 : ℕ) : ℝ) ^ z →
            lrWeight C.toNearestNeighborChain.hamiltonian A_x y t ≤
              4 * ‖A_x‖ * Real.exp (-C' * ((y.1 - x.1 : ℕ) : ℝ) ^ γ) := by
  have hz_lt : z < max (1 / F.α) 1 := by
    have hmax_pos : 0 < max z 1 := lt_of_lt_of_le zero_lt_one (le_max_right z 1)
    have hmul : F.α * max z 1 < 1 := (lt_div_iff₀ hmax_pos).mp hα
    exact (le_max_left z 1).trans_lt (((lt_div_iff₀' F.hα).mpr hmul).trans_le (le_max_left _ 1))
  exact phase_diagram_impossibility_ae F hz_lt

end SubballisticMainTheorems

section CriticalSubsequence

/-- At the critical exponent $z = 1 / \alpha$ (for *every* $\alpha > 0$, including $\alpha = 1$),
given any $v > 0$, $\varepsilon > 0$, and $R \ge 3$, almost surely there exists a site along the
3-spaced progression $y_m = x_{\mathrm{site}} + R + 3 m$ past which operator spreading is bounded
by $2 \lVert A_x \rVert \varepsilon$ whenever $v t \le (y_m + 1 - x_{\mathrm{site}})^{1/\alpha}$
(Eq. (55)). -/
theorem critical_subsequence_step_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x_site : ℕ) {R : ℕ} (hR : 3 ≤ R)
    (d : ℕ) {J ζ b Δ : ℝ} (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ)
    {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ m : ℕ,
      let y_idx := x_site + R + 3 * m
      ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
        y_idx + 1 < N → x.1 = x_site →
        C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
        (∀ j : Fin N, C.field j = F.field j.1 ω) →
        IsSupportedOn ({x} : Finset (Fin N)) A_x →
        0 ≤ t → v * t ≤ ((y_idx + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α) →
        lrWeight C.toNearestNeighborChain.hamiltonian A_x ((y_idx : ℤ) + 1) t ≤
          2 * ‖A_x‖ * ε := by
  let h₀ := typicalFieldScale F
  have hh0 : 0 ≤ h₀ := (typicalFieldScale_pos F).le
  have hp : 0 < typicalProb F h₀ := typicalProb_typicalFieldScale_pos F
  let K := uniformCouplingConstant d J ζ b Δ h₀
  have hK_nn : 0 ≤ K := uniformCouplingConstant_nonneg hJ hζ hb hΔ hh0
  let A : ℝ := max (K / (v * ε)) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hK_le_A : K / (v * ε) ≤ A := le_max_left _ 1
  filter_upwards [ae_exists_strongObstacle_along_seq F x_site hR hp hA_pos]
    with ω ⟨m, hmL, hmC, hmR⟩
  refine ⟨m, ?_⟩
  intro y_idx N C x A_x t hyN hx hCJ hCζ hCb hCΔ hfield hAx ht hvt
  let j : Fin N := ⟨y_idx, by omega⟩
  have hj0 : 0 < j.1 := by
    dsimp only [j, y_idx]
    omega
  have hxj : (x : ℤ) + 2 ≤ (j : ℤ) := by
    change (x.1 : ℤ) + 2 ≤ (y_idx : ℤ)
    dsimp only [y_idx]
    omega
  have hry_pos : (0 : ℝ) < ((y_idx + 1 - x_site : ℕ) : ℝ) := by
    have : 1 ≤ y_idx + 1 - x_site := by
      dsimp only [y_idx]
      omega
    positivity
  have hfj_gt : A * ((y_idx + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α) < |C.field j| := by
    simpa only [j, y_idx, hfield] using hmC
  have hfj_pos : 0 < |C.field j| :=
    (mul_pos hA_pos (Real.rpow_pos_of_pos hry_pos _)).trans hfj_gt
  have hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀ := by
    rw [hfield]
    exact hmL.le
  have hhR : |C.field ⟨j.1 + 1, hyN⟩| ≤ h₀ := by
    rw [hfield]
    exact hmR.le
  have hobs := C.lrWeight_strong_obstacle_le j hj0 hyN (abs_pos.mp hfj_pos) hhL hhR hxj hAx ht
  have hK_le : C.couplingConstant h₀ ≤ K :=
    C.couplingConstant_le_uniform hJ hζ hb hΔ hh0 hCJ hCζ hCb hCΔ
  have hnum_le : C.couplingConstant h₀ * t ≤ ε * |C.field j| := by
    calc C.couplingConstant h₀ * t
        ≤ K * (((y_idx + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α) / v) :=
          mul_le_mul hK_le ((le_div_iff₀' hv).mpr hvt) ht hK_nn
      _ = ε * ((K / (v * ε)) * ((y_idx + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α)) := by
          field_simp [hv.ne', hε.ne']
      _ ≤ ε * (A * ((y_idx + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α)) := by gcongr
      _ ≤ ε * |C.field j| := mul_le_mul_of_nonneg_left hfj_gt.le hε.le
  exact hobs.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hfj_pos).mpr hnum_le) (by positivity))

/-- **Simultaneous Critical Infinite-Subsequence Theorem**: for *any* $\alpha > 0$ (including the
marginal case $\alpha = 1$), on a single full-measure event of random field realizations, for
*every* generalized velocity $v > 0$, *every* tolerance $\varepsilon > 0$, and *every* distance
threshold $R \in \mathbb{N}$, there exists a site $y_{\mathrm{idx}} \ge x_{\mathrm{site}} + R$
beyond which $f_x(y_{\mathrm{idx}} + 1, t) \le 2 \lVert A_x \rVert \varepsilon$ whenever
$v t \le (y_{\mathrm{idx}} + 1 - x_{\mathrm{site}})^{1 / \alpha}$. -/
theorem critical_subsequence_bound_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x_site d : ℕ) {J ζ b Δ : ℝ}
    (hJ : 0 ≤ J) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    ∀ᵐ ω ∂P, ∀ (v ε : ℝ), 0 < v → 0 < ε → ∀ R : ℕ,
      ∃ y_idx : ℕ, x_site + R ≤ y_idx ∧
        ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
          y_idx + 1 < N → x.1 = x_site →
          C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
          (∀ j : Fin N, C.field j = F.field j.1 ω) →
          IsSupportedOn ({x} : Finset (Fin N)) A_x →
          0 ≤ t → v * t ≤ ((y_idx + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α) →
          lrWeight C.toNearestNeighborChain.hamiltonian A_x ((y_idx : ℤ) + 1) t ≤
            2 * ‖A_x‖ * ε := by
  have hae_grid (p : ℕ × ℕ) :=
    critical_subsequence_step_ae F x_site (le_max_right p.2 3) d hJ hζ hb hΔ
      (v := 1 / (p.1 + 1 : ℝ)) (ε := 1 / (p.1 + 1 : ℝ)) (by positivity) (by positivity)
  filter_upwards [ae_all_iff.mpr hae_grid] with ω hω v ε hv hε R
  rcases exists_nat_one_div_lt (lt_min hv hε) with ⟨k, hk⟩
  have hk_v : 1 / (k + 1 : ℝ) ≤ v := (hk.trans_le (min_le_left v ε)).le
  have hk_ε : 1 / (k + 1 : ℝ) ≤ ε := (hk.trans_le (min_le_right v ε)).le
  rcases hω (k, R) with ⟨m, hm⟩
  refine ⟨x_site + max R 3 + 3 * m, by
      have := le_max_left R 3
      omega,
    fun N C x A_x t hyN hx hCJ hCζ hCb hCΔ hfield hAx ht hvt ↦ ?_⟩
  exact (hm N C x A_x t hyN hx hCJ hCζ hCb hCΔ hfield hAx ht
    ((mul_le_mul_of_nonneg_right hk_v ht).trans hvt)).trans
    (mul_le_mul_of_nonneg_left hk_ε (by positivity))

/-- **Universal Critical Site-Subsequence Theorem** (`main.tex:691–696`, Eq. (55)): for *any*
$\alpha > 0$ (including $\alpha = 1$), almost surely there exists a *single* strictly increasing
subsequence of sites $y_{\mathrm{seq}} : \mathbb{N} \to \mathbb{N}$ (depending solely on the field
realization $\omega$ and $x_{\mathrm{site}}$) such that for *every* local dimension $d$, *every*
tuple of uniform bounds $(J, \zeta, b, \Delta)$, *every* generalized velocity $v > 0$, and *every*
$\varepsilon > 0$, for all sufficiently large indices $i$, no operator can spread past
$y_{\mathrm{seq}}(i)$ with weight exceeding $2 \lVert A_x \rVert \varepsilon$ within time
$v t \le (y_{\mathrm{seq}}(i) - x_{\mathrm{site}})^{1 / \alpha}$. -/
theorem exists_critical_subsequence_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (x_site : ℕ) :
    ∀ᵐ ω ∂P, ∃ y_seq : ℕ → ℕ,
      StrictMono y_seq ∧ x_site < y_seq 0 ∧
      ∀ (d : ℕ) {J ζ b Δ : ℝ}, 0 ≤ J → 0 ≤ ζ → 0 ≤ b → 0 < Δ →
        ∀ {v ε : ℝ}, 0 < v → 0 < ε →
          ∀ᶠ i : ℕ in atTop,
            ∀ (N : ℕ) (C : DisorderedSpinChain N d) (x : Fin N) (A_x : SpinChainOp N d) (t : ℝ),
              y_seq i < N → x.1 = x_site →
              C.J ≤ J → C.ζ ≤ ζ → C.b ≤ b → Δ ≤ C.Δ →
              (∀ j : Fin N, C.field j = F.field j.1 ω) →
              IsSupportedOn ({x} : Finset (Fin N)) A_x →
              0 ≤ t → v * t ≤ ((y_seq i - x_site : ℕ) : ℝ) ^ (1 / F.α) →
              lrWeight C.toNearestNeighborChain.hamiltonian A_x (y_seq i : ℤ) t ≤
                2 * ‖A_x‖ * ε := by
  classical
  let h₀ := typicalFieldScale F
  have hh0 : 0 ≤ h₀ := (typicalFieldScale_pos F).le
  have hp : 0 < typicalProb F h₀ := typicalProb_typicalFieldScale_pos F
  have hae_grid (p : ℕ × ℕ) :=
    ae_exists_strongObstacle_along_seq F x_site (le_max_right p.2 3) hp
      (by positivity : (0 : ℝ) < (p.1 + 1 : ℝ))
  filter_upwards [ae_all_iff.mpr hae_grid] with ω hω
  let stepCenter : ℕ → ℕ → ℕ := fun i R ↦
    x_site + max R 3 + 3 * (hω (i, R)).choose
  let c_seq : ℕ → ℕ := fun n ↦
    Nat.rec (stepCenter 0 3) (fun i prev ↦ stepCenter (i + 1) (prev - x_site + 1)) n
  have hc_zero : c_seq 0 = stepCenter 0 3 := rfl
  have hc_succ : ∀ i, c_seq (i + 1) = stepCenter (i + 1) (c_seq i - x_site + 1) := fun _ ↦ rfl
  have hc_ge : ∀ i : ℕ, x_site + 3 ≤ c_seq i := by
    intro i
    cases i with
    | zero =>
      rw [hc_zero]
      dsimp only [stepCenter]
      omega
    | succ i =>
      rw [hc_succ]
      dsimp only [stepCenter]
      have := le_max_right (c_seq i - x_site + 1) 3
      omega
  have hc_strict : StrictMono c_seq :=
    strictMono_nat_of_lt_succ fun i ↦ by
      have hge := hc_ge i
      have hmax := le_max_left (c_seq i - x_site + 1) 3
      rw [hc_succ]
      dsimp only [stepCenter]
      omega
  have hc_obs : ∀ i : ℕ,
      |F.field (c_seq i - 1) ω| < h₀ ∧
      (i + 1 : ℝ) * ((c_seq i + 1 - x_site : ℕ) : ℝ) ^ (1 / F.α) < |F.field (c_seq i) ω| ∧
      |F.field (c_seq i + 1) ω| < h₀ := by
    intro i
    cases i with
    | zero =>
      rw [hc_zero]
      simpa only [stepCenter, Nat.cast_zero, zero_add] using (hω (0, 3)).choose_spec
    | succ i =>
      rw [hc_succ]
      simpa only [stepCenter, Nat.cast_add, Nat.cast_one] using
        (hω (i + 1, c_seq i - x_site + 1)).choose_spec
  let y_seq : ℕ → ℕ := fun i ↦ c_seq i + 1
  have hy_strict : StrictMono y_seq := fun i₁ i₂ hlt ↦ Nat.add_lt_add_right (hc_strict hlt) 1
  have hy0 : x_site < y_seq 0 := by
    have := hc_ge 0
    dsimp only [y_seq]
    omega
  refine ⟨y_seq, hy_strict, hy0, ?_⟩
  intro d J ζ b Δ hJ hζ hb hΔ v ε hv hε
  let K := uniformCouplingConstant d J ζ b Δ h₀
  have hK_nn : 0 ≤ K := uniformCouplingConstant_nonneg hJ hζ hb hΔ hh0
  obtain ⟨I, hI⟩ := exists_nat_gt (K / (v * ε))
  refine Filter.eventually_atTop.mpr ⟨I, fun i hi N C x A_x t hyN hx hCJ hCζ hCb hCΔ hfield hAx ht
      hvt ↦ ?_⟩
  obtain ⟨hmL, hmC, hmR⟩ := hc_obs i
  let j : Fin N := ⟨c_seq i, by
    dsimp only [y_seq] at hyN
    omega⟩
  have hj0 : 0 < j.1 := by
    have := hc_ge i
    dsimp only [j]
    omega
  have hjN : j.1 + 1 < N := by simpa only [j, y_seq] using hyN
  have hxj : (x : ℤ) + 2 ≤ (j : ℤ) := by
    have := hc_ge i
    dsimp only [j]
    omega
  have hry_pos : (0 : ℝ) < ((y_seq i - x_site : ℕ) : ℝ) := by
    have := hc_ge i
    have : 1 ≤ y_seq i - x_site := by
      dsimp only [y_seq]
      omega
    positivity
  have hfj_gt : (i + 1 : ℝ) * ((y_seq i - x_site : ℕ) : ℝ) ^ (1 / F.α) < |C.field j| := by
    simpa only [j, y_seq, hfield] using hmC
  have hfj_pos : 0 < |C.field j| :=
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hry_pos _)).trans hfj_gt
  have hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀ := by
    rw [hfield]
    exact hmL.le
  have hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀ := by
    rw [hfield]
    exact hmR.le
  have hobs := C.lrWeight_strong_obstacle_le j hj0 hjN (abs_pos.mp hfj_pos) hhL hhR hxj hAx ht
  have hK_le : C.couplingConstant h₀ ≤ K :=
    C.couplingConstant_le_uniform hJ hζ hb hΔ hh0 hCJ hCζ hCb hCΔ
  have hK_le_i : K / (v * ε) ≤ (i + 1 : ℝ) := by
    have hI_le : (I : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hnum_le : C.couplingConstant h₀ * t ≤ ε * |C.field j| := by
    calc C.couplingConstant h₀ * t
        ≤ K * (((y_seq i - x_site : ℕ) : ℝ) ^ (1 / F.α) / v) :=
          mul_le_mul hK_le ((le_div_iff₀' hv).mpr hvt) ht hK_nn
      _ = ε * ((K / (v * ε)) * ((y_seq i - x_site : ℕ) : ℝ) ^ (1 / F.α)) := by
          field_simp [hv.ne', hε.ne']
      _ ≤ ε * ((i + 1 : ℝ) * ((y_seq i - x_site : ℕ) : ℝ) ^ (1 / F.α)) := by gcongr
      _ ≤ ε * |C.field j| := mul_le_mul_of_nonneg_left hfj_gt.le hε.le
  have hidx_eq : ((j : ℤ) + 1) = (y_seq i : ℤ) := by
    dsimp only [j, y_seq]
    omega
  rw [← hidx_eq]
  exact hobs.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hfj_pos).mpr hnum_le) (by positivity))

end CriticalSubsequence

section NonVacuousParetoWitness

/-- Infinite product measure $\bigotimes_{j \in \mathbb{N}} \mathrm{Pareto}(1, \alpha)$ on
$\mathbb{R}^{\mathbb{N}}$. -/
def paretoProductMeasureOf (α : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 α)

/-- Definitional expansion of `paretoProductMeasureOf`. -/
lemma paretoProductMeasureOf_def (α : ℝ) :
    paretoProductMeasureOf α = Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 α) := by rfl

local instance instFactHalfPos : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩

local instance instFactThirdPos : Fact ((0 : ℝ) < 1 / 3) := ⟨by norm_num⟩

local instance instIsProbabilityMeasureParetoFact (α : ℝ) [h : Fact (0 < α)] :
    IsProbabilityMeasure (paretoMeasure 1 α) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one h.out

/-- Probability-measure instance on `paretoProductMeasureOf α` whenever `0 < α`. -/
instance instIsProbabilityMeasureParetoProductOf (α : ℝ) [Fact (0 < α)] :
    IsProbabilityMeasure (paretoProductMeasureOf α) := by
  rw [paretoProductMeasureOf_def]
  infer_instance

/-- Concrete heavy-tailed `PowerLawFieldModel` with i.i.d. $\mathrm{Pareto}(1, \alpha)$ site
fields, tail constant $C_0 = 1$, and exponent $\alpha > 0$. -/
def paretoFieldModelOf (α : ℝ) [hα : Fact (0 < α)] :
    PowerLawFieldModel (paretoProductMeasureOf α) where
  field := fun j ω ↦ ω j
  hmeas := fun j ↦ measurable_pi_apply j
  hindep := by
    rw [paretoProductMeasureOf_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ paretoMeasure 1 α)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  hident := fun j ↦
    { aemeasurable_fst := (measurable_pi_apply j).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by
        rw [paretoProductMeasureOf_def,
          Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ paretoMeasure 1 α) j,
          Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ paretoMeasure 1 α) 0] }
  C₀ := 1
  hC₀ := zero_lt_one
  α := α
  hα := hα.out
  htail := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hmeas_set : MeasurableSet {x : ℝ | u < |x|} :=
      measurableSet_Ioi.preimage continuous_abs.measurable
    have hmap : paretoProductMeasureOf α {ω : ℕ → ℝ | u < |ω 0|} =
        (paretoMeasure 1 α) {x : ℝ | u < |x|} := by
      have hpre : {ω : ℕ → ℝ | u < |ω 0|} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {x : ℝ | u < |x|} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hmeas_set, paretoProductMeasureOf_def,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ paretoMeasure 1 α) 0]
    have hae_eq : ({x : ℝ | u < |x|} : Set ℝ) =ᵐ[paretoMeasure 1 α] Set.Ioi u := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
      simp [abs_of_nonneg (zero_le_one.trans hx)]
    have huniv : (paretoMeasure 1 α).real Set.univ = 1 := by
      rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
    have hprob_eq : (paretoProductMeasureOf α).real {ω : ℕ → ℝ | u < |ω 0|} = u ^ (-α) := by
      rw [Measure.real_def, hmap, measure_congr hae_eq, ← Measure.real_def,
        show (Set.Ioi u : Set ℝ) = (Set.Iic u)ᶜ from Set.compl_Iic.symm,
        measureReal_compl measurableSet_Iic, huniv, ← ProbabilityTheory.cdf_eq_real,
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα.out u,
        ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hu))]
      have hpow : (1 / u) ^ α = u ^ (-α) := by
        rw [one_div, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
      linarith
    rw [hprob_eq, one_mul, div_self (Real.rpow_pos_of_pos hu_pos _).ne']

/-- Evaluation of `(paretoFieldModelOf α).α`. -/
@[simp] lemma paretoFieldModelOf_α (α : ℝ) [Fact (0 < α)] : (paretoFieldModelOf α).α = α := by rfl

/-- Evaluation of `(paretoFieldModelOf α).C₀`. -/
@[simp] lemma paretoFieldModelOf_C₀ (α : ℝ) [Fact (0 < α)] : (paretoFieldModelOf α).C₀ = 1 := by
  rfl

/-- Infinite product probability measure $\bigotimes_{j \in \mathbb{N}} \mathrm{Pareto}(1, 1/2)$
on $\mathbb{R}^{\mathbb{N}}$. -/
def paretoProductMeasure : Measure (ℕ → ℝ) := paretoProductMeasureOf (1 / 2)

/-- Definitional expansion of `paretoProductMeasure`. -/
lemma paretoProductMeasure_def :
    paretoProductMeasure = Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 (1 / 2)) := by rfl

/-- Probability-measure instance on `paretoProductMeasure`. -/
instance instIsProbabilityMeasureParetoProduct : IsProbabilityMeasure paretoProductMeasure := by
  rw [paretoProductMeasure]
  infer_instance

/-- Concrete heavy-tailed `PowerLawFieldModel` with i.i.d. $\mathrm{Pareto}(1, 1/2)$ site fields,
tail constant $C_0 = 1$, and exponent $\alpha = 1 / 2 < 1$. -/
def paretoFieldModel : PowerLawFieldModel paretoProductMeasure := paretoFieldModelOf (1 / 2)

/-- Evaluation of `paretoFieldModel.α`. -/
@[simp] lemma paretoFieldModel_α : paretoFieldModel.α = 1 / 2 := by rfl

/-- Evaluation of `paretoFieldModel.C₀`. -/
@[simp] lemma paretoFieldModel_C₀ : paretoFieldModel.C₀ = 1 := by rfl

/-- Concrete $N$-qubit nearest-neighbor disordered spin chain with static two-site Pauli-$X X$
interactions ($J = 1$, $\zeta = 0$), Pauli-$Z$ local field operators ($b = 1$, spectral gap
$\Delta = 2$), and on-site fields $h_j$. -/
def qubitPauliChain (N : ℕ) (h : ℕ → ℝ) : DisorderedSpinChain N 2 where
  J := 1
  hJ := zero_le_one
  ζ := 0
  hζ := le_rfl
  b := 1
  hb := zero_le_one
  Δ := 2
  hΔ := zero_lt_two
  bond := fun m _ ↦
    embedSiteOp ⟨m.1, by omega⟩ pauliXLocal * embedSiteOp ⟨m.1 + 1, by omega⟩ pauliXLocal
  bondDeriv := fun _ _ ↦ 0
  hbond_deriv := fun _ t ↦ hasDerivAt_const t _
  hbond_deriv_cont := fun _ ↦ continuous_const
  hbond_sa := fun m _ ↦ by
    let m₁ : Fin N := ⟨m.1, by omega⟩
    let m₂ : Fin N := ⟨m.1 + 1, by omega⟩
    have hm12 : m₁ ≠ m₂ := fun h ↦ by
      have := Fin.ext_iff.mp h
      dsimp only [m₁, m₂] at this
      omega
    rw [adjoint_mul_op, ← embedSiteOp_adjoint, ← embedSiteOp_adjoint, pauliXLocal_sa]
    exact (isSupportedOn_embedSiteOp m₂ pauliXLocal).commute_of_disjoint
      (Finset.disjoint_singleton.mpr hm12.symm) (isSupportedOn_embedSiteOp m₁ pauliXLocal)
  hbond_supp := fun m _ ↦
    ((isSupportedOn_embedSiteOp ⟨m.1, by omega⟩ pauliXLocal).mono (by simp)).mul
      ((isSupportedOn_embedSiteOp ⟨m.1 + 1, by omega⟩ pauliXLocal).mono (by simp))
  hbond_norm := fun m _ ↦ by
    calc ‖embedSiteOp (N := N) ⟨m.1, by omega⟩ pauliXLocal *
            embedSiteOp (N := N) ⟨m.1 + 1, by omega⟩ pauliXLocal‖
        ≤ ‖embedSiteOp (N := N) ⟨m.1, by omega⟩ pauliXLocal‖ *
            ‖embedSiteOp (N := N) ⟨m.1 + 1, by omega⟩ pauliXLocal‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by
          rw [norm_embedSiteOp, norm_embedSiteOp]
          exact mul_le_mul norm_pauliXLocal_le_one norm_pauliXLocal_le_one (norm_nonneg _)
            zero_le_one
      _ = 1 := one_mul 1
  hbond_deriv_norm := fun _ _ ↦ by simp
  localOp := fun _ ↦ pauliZLocal
  hlocal_sa := fun _ ↦ pauliZLocal_sa
  hlocal_norm := fun _ ↦ norm_pauliZLocal_eq_one.le
  hlocal_gap := fun _ a c hac ↦ pauliZLocal_gap a c hac
  field := fun j ↦ h j.1

/-- Bond norm parameter of `qubitPauliChain`. -/
@[simp] lemma qubitPauliChain_J (N : ℕ) (h : ℕ → ℝ) : (qubitPauliChain N h).J = 1 := by rfl
/-- Bond derivative norm parameter of `qubitPauliChain`. -/
@[simp] lemma qubitPauliChain_ζ (N : ℕ) (h : ℕ → ℝ) : (qubitPauliChain N h).ζ = 0 := by rfl
/-- Local operator norm parameter of `qubitPauliChain`. -/
@[simp] lemma qubitPauliChain_b (N : ℕ) (h : ℕ → ℝ) : (qubitPauliChain N h).b = 1 := by rfl
/-- Local spectral gap parameter of `qubitPauliChain`. -/
@[simp] lemma qubitPauliChain_Δ (N : ℕ) (h : ℕ → ℝ) : (qubitPauliChain N h).Δ = 2 := by rfl
/-- On-site field profile of `qubitPauliChain`. -/
@[simp] lemma qubitPauliChain_field (N : ℕ) (h : ℕ → ℝ) (j : Fin N) :
    (qubitPauliChain N h).field j = h j.1 := by rfl

private lemma qubitPauliChain_bond0_comm_ne_zero {N : ℕ} (hN : 2 ≤ N) (h : ℕ → ℝ) :
    ⁅embedSiteOp (N := N) ⟨0, by omega⟩ pauliZLocal,
      (qubitPauliChain N h).bond ⟨0, by omega⟩ 0⁆ ≠ 0 := fun hlie ↦ by
  let A₀ : SpinChainOp N 2 := embedSiteOp ⟨0, by omega⟩ pauliZLocal
  let j₀ : Fin N := ⟨0, by omega⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  have hj01 : j₁ ≠ j₀ := fun heq ↦ by
    have := Fin.ext_iff.mp heq
    dsimp only [j₀, j₁] at this
    omega
  let X₀ : SpinChainOp N 2 := embedSiteOp j₀ pauliXLocal
  let X₁ : SpinChainOp N 2 := embedSiteOp j₁ pauliXLocal
  have hX1_sq : X₁ * X₁ = 1 := by
    dsimp only [X₁]
    rw [← embedSiteOp_mul, pauliXLocal_sq, embedSiteOp_one]
  have hX1_comm : X₁ * A₀ = A₀ * X₁ :=
    (isSupportedOn_embedSiteOp j₁ pauliXLocal).commute_of_disjoint
      (Finset.disjoint_singleton.mpr hj01) (isSupportedOn_embedSiteOp j₀ pauliZLocal)
  have hmul_X1 : (A₀ * (X₀ * X₁) - (X₀ * X₁) * A₀) * X₁ = A₀ * X₀ - X₀ * A₀ := by
    rw [sub_mul]
    simp only [mul_assoc]
    rw [← mul_assoc X₁ A₀ X₁, hX1_comm, mul_assoc A₀ X₁ X₁, hX1_sq, mul_one, mul_one]
  have hZX_zero : A₀ * X₀ - X₀ * A₀ = 0 := by
    have h0 : (A₀ * (X₀ * X₁) - (X₀ * X₁) * A₀) * X₁ = 0 := by
      change ⁅A₀, (qubitPauliChain N h).bond ⟨0, by omega⟩ 0⁆ * X₁ = 0
      rw [hlie, zero_mul]
    exact hmul_X1.symm.trans h0
  let cfg₀ : Fin N → Fin 2 := fun _ ↦ 0
  let cfg₁ : Fin N → Fin 2 := Function.update cfg₀ j₀ 1
  have hme := congrArg (fun M : SpinChainOp N 2 ↦ ⟪chainKet cfg₀, M (chainKet cfg₁)⟫_ℂ) hZX_zero
  rw [sub_apply, inner_sub_right, zero_apply, inner_zero_right] at hme
  have hcfg : ∀ i ≠ j₀, cfg₀ i = cfg₁ i := fun i hi ↦ by simp [cfg₀, cfg₁, hi]
  have h1 : ⟪chainKet cfg₀, (A₀ * X₀) (chainKet cfg₁)⟫_ℂ = 1 := by
    dsimp only [A₀, X₀, j₀]
    rw [← embedSiteOp_mul, matrixElem_embedSiteOp, ite_eq_left_iff.mpr (fun hn ↦ absurd hcfg hn)]
    have hm : (pauliZLocal * pauliXLocal) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      ext b
      fin_cases b <;> simp [pauliZLocal_def, pauliXLocal_def]
    dsimp only [cfg₀, cfg₁, j₀]
    rw [Function.update_self, hm, EuclideanSpace.inner_single_left]
    simp
  have h2 : ⟪chainKet cfg₀, (X₀ * A₀) (chainKet cfg₁)⟫_ℂ = -1 := by
    dsimp only [A₀, X₀, j₀]
    rw [← embedSiteOp_mul, matrixElem_embedSiteOp, ite_eq_left_iff.mpr (fun hn ↦ absurd hcfg hn)]
    have hm : (pauliXLocal * pauliZLocal) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        -EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      ext b
      fin_cases b <;> simp [pauliZLocal_def, pauliXLocal_def]
    dsimp only [cfg₀, cfg₁, j₀]
    rw [Function.update_self, hm, inner_neg_right, EuclideanSpace.inner_single_left]
    simp
  rw [h1, h2] at hme
  norm_num at hme

/-- **Concrete Non-Vacuous Witness at $\alpha = 1 / 2$**: the infinite-product
$\mathrm{Pareto}(1, 1/2)$ random field model `paretoFieldModel` ($\alpha = 1/2 < 1$, critical
exponent $z_c = 2$) and the interacting $N$-qubit Pauli-$X X$ / Pauli-$Z$ spin chains
`qubitPauliChain N` jointly inhabit all hypotheses of `subballistic_stretched_exp_bound_ae`,
non-vacuously ruling out super-diffusive operator growth ($z = 3 / 2 < 2$) with
stretched-exponential decay $\exp(-C' y^{1/4})$. -/
theorem exists_nonvacuous_pareto_spinChain_witness :
    paretoFieldModel.α = 1 / 2 ∧
    0 < stretchedExpConst paretoFieldModel ∧
    (∀ᵐ ω ∂paretoProductMeasure, ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (hN : 4 ≤ N) (y : Fin N) (t : ℝ),
        R' ≤ y.1 → 0 ≤ t → t ≤ (y.1 : ℝ) ^ (3 / 2 : ℝ) →
        let C := qubitPauliChain N (fun j ↦ paretoFieldModel.field j ω)
        let A₀ : SpinChainOp N 2 := embedSiteOp ⟨0, by omega⟩ pauliZLocal
        ‖A₀‖ = 1 ∧ ⁅A₀, C.bond ⟨0, by omega⟩ 0⁆ ≠ 0 ∧
        lrWeight C.toNearestNeighborChain.hamiltonian A₀ y t ≤
          4 * Real.exp (-stretchedExpConst paretoFieldModel * (y.1 : ℝ) ^ (1 / 4 : ℝ))) := by
  refine ⟨paretoFieldModel_α, stretchedExpConst_pos paretoFieldModel, ?_⟩
  have hmain := subballistic_stretched_exp_bound_ae paretoFieldModel
    (by rw [paretoFieldModel_α]; norm_num) (z := 3 / 2) (γ := 1 / 4) (v := 1)
    (by norm_num) (by rw [paretoFieldModel_α]; norm_num)
    (by rw [paretoFieldModel_α]; norm_num) zero_lt_one
    0 2 (J := 1) (ζ := 0) (b := 1) (Δ := 2) zero_le_one le_rfl zero_le_one zero_lt_two
  filter_upwards [hmain] with ω ⟨R', hR'_ge1, hR'⟩
  refine ⟨R', hR'_ge1, ?_⟩
  intro N hN y t hy ht hvt C A₀
  have hA₀_norm : ‖A₀‖ = 1 := by
    dsimp only [A₀]
    rw [norm_embedSiteOp, norm_pauliZLocal_eq_one]
  have hwt := hR' N C ⟨0, by omega⟩ y A₀ t rfl (Fin.mk_le_mk.mpr (Nat.zero_le y.1))
    (by simpa using hy) le_rfl le_rfl le_rfl le_rfl (fun _ ↦ rfl)
    (isSupportedOn_embedSiteOp _ _) ht (by simpa only [Nat.sub_zero, one_mul] using hvt)
  rw [hA₀_norm, mul_one, Nat.sub_zero] at hwt
  exact ⟨hA₀_norm, qubitPauliChain_bond0_comm_ne_zero (by omega) _, hwt⟩

/-- **Concrete Non-Vacuous Diffusive-Suppression Witness at $\alpha = 1 / 3 < 1 / 2$**: on
`paretoFieldModelOf (1 / 3)` ($\alpha = 1 / 3 < 1 / 2$, critical exponent $z_c = 3 > 2$),
`impossibility_of_diffusive_growth_ae` non-vacuously rules out diffusive operator growth
($z = 2$, $t \le y^2$) on interacting $N$-qubit Pauli-$X X$ / Pauli-$Z$ spin chains with
stretched-exponential decay $\exp(-C' y^{1/4})$. -/
theorem exists_nonvacuous_diffusive_pareto_witness :
    (paretoFieldModelOf (1 / 3)).α = 1 / 3 ∧
    0 < stretchedExpConst (paretoFieldModelOf (1 / 3)) ∧
    (∀ᵐ ω ∂paretoProductMeasureOf (1 / 3), ∃ R' : ℕ, 1 ≤ R' ∧
      ∀ (N : ℕ) (hN : 4 ≤ N) (y : Fin N) (t : ℝ),
        R' ≤ y.1 → 0 ≤ t → t ≤ (y.1 : ℝ) ^ 2 →
        let C := qubitPauliChain N (fun j ↦ (paretoFieldModelOf (1 / 3)).field j ω)
        let A₀ : SpinChainOp N 2 := embedSiteOp ⟨0, by omega⟩ pauliZLocal
        ‖A₀‖ = 1 ∧ ⁅A₀, C.bond ⟨0, by omega⟩ 0⁆ ≠ 0 ∧
        lrWeight C.toNearestNeighborChain.hamiltonian A₀ y t ≤
          4 * Real.exp
            (-stretchedExpConst (paretoFieldModelOf (1 / 3)) * (y.1 : ℝ) ^ (1 / 4 : ℝ))) := by
  let F₃ := paretoFieldModelOf (1 / 3)
  refine ⟨paretoFieldModelOf_α (1 / 3), stretchedExpConst_pos F₃, ?_⟩
  have hdiff := impossibility_of_diffusive_growth_ae F₃
    (by rw [paretoFieldModelOf_α]; norm_num) (γ := 1 / 4) (v := 1)
    (by rw [paretoFieldModelOf_α]; norm_num) zero_lt_one
    0 2 (J := 1) (ζ := 0) (b := 1) (Δ := 2) zero_le_one le_rfl zero_le_one zero_lt_two
  filter_upwards [hdiff] with ω ⟨R', hR'_ge1, hR'⟩
  refine ⟨R', hR'_ge1, ?_⟩
  intro N hN y t hy ht hvt C A₀
  have hA₀_norm : ‖A₀‖ = 1 := by
    dsimp only [A₀]
    rw [norm_embedSiteOp, norm_pauliZLocal_eq_one]
  have hwt := hR' N C ⟨0, by omega⟩ y A₀ t rfl (Fin.mk_le_mk.mpr (Nat.zero_le y.1))
    (by simpa using hy) le_rfl le_rfl le_rfl le_rfl (fun _ ↦ rfl)
    (isSupportedOn_embedSiteOp _ _) ht (by simpa only [Nat.sub_zero, one_mul] using hvt)
  rw [hA₀_norm, mul_one, Nat.sub_zero] at hwt
  exact ⟨hA₀_norm, qubitPauliChain_bond0_comm_ne_zero (by omega) _, hwt⟩

/-- **Sharpness of the Bounded-Derivative Assumption Under Heavy-Tailed Random Fields**
(Sec. IV, `main.tex:707–713`): for *every* heavy-tailed `PowerLawFieldModel` `F` (including
$\alpha < 1$), for every disorder realization $\omega$ and every chain length $N \ge 2$, there
exists a continuous bounded-norm `NearestNeighborChain N 2` (`J = 1`, Pauli-$Z$ local operators,
and exact heavy-tailed fields `C.field j = F.field j ω`) whose spread weight at ballistic time
$T = (N - 1)\pi$ equals $1$, contrasting directly with `impossibility_of_ballistic_growth_ae` when
bounded bond derivatives are imposed. -/
theorem exists_heavy_tail_ballistic_without_deriv_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : PowerLawFieldModel P) (ω : Ω)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ C_h : NearestNeighborChain N 2,
      C_h.J = 1 ∧
      (∀ j : Fin N, C_h.field j = F.field j.1 ω) ∧
      C_h.localOp = (fun _ ↦ pauliZLocal) ∧
      lrWeight C_h.hamiltonian (embedSiteOp ⟨0, by omega⟩ pauliZLocal)
        ((N - 1 : ℕ) : ℤ) (((N - 1 : ℕ) : ℝ) * Real.pi) = 1 := by
  have hcounter := no_subballistic_bound_without_deriv_bound hN (fun j : Fin N ↦ F.field j.1 ω)
  refine ⟨gaugeIntroduceFieldsRev (ballisticSwapChain N)
      (fun _ ↦ pauliZLocal) (fun _ ↦ pauliZLocal_sa) (fun j ↦ F.field j.1 ω)
      (((N - 1 : ℕ) : ℝ) * Real.pi),
    hcounter.1, fun j ↦ congr_fun hcounter.2.1 j, hcounter.2.2.1, hcounter.2.2.2.2.2.2⟩

end NonVacuousParetoWitness

end Papers.arxiv_2409_17242
