module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. S. Boxonov, U. A. Rozikov, "Stability
   analysis of a three-dimensional system of Topp model with diabetes", arXiv:2405.00323,
   https://arxiv.org/abs/2405.00323v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00323.Model
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Discrete-Time Topp Model: Global Trajectory Behavior and Invariant Subboxes

This module formalizes the global asymptotic behavior of trajectories of the three-dimensional
discrete-time Topp operator $W$ inside the compact invariant box $\Omega$, forward invariance
of the subboxes $\Omega_1$ and $\Omega_2$, convergence to the pathological boundary equilibrium
$(g_0 / g_1, 0, 0)$ in both the single-equilibrium regime $r_1^2 < 4 r_2 d_0$ and the
two-equilibrium regime $r_1^2 = 4 r_2 d_0$, convergence to the interior physiological equilibrium
$(x^*, y^*, z^*)$ when $\beta$-cell mass remains above $z^*$, and concrete trajectory
convergence witnesses from the numerical examples.

## Main declarations

- `trajX`, `trajY`, `trajZ`: coordinate sequences $(x^{(n)}, y^{(n)}, z^{(n)}) = W^n(u_0)$.
- `trajX_succ`, `trajY_succ`, `trajZ_succ`: one-step recurrence relations along trajectories.
- `iterate_mem_invariantBox`: forward invariance of $\Omega$ along all iterates $W^n(u_0)$.
- `tendsto_state_iff`: coordinatewise convergence characterization in `Fin 3 → ℝ`.
- `antitone_trajZ`, `tendsto_trajZ_zero_of_lt`, `tendsto_trajY_zero_of_tendsto_trajZ`,
  `tendsto_trajX_of_tendsto_trajY`: componentwise monotonicity and asymptotic limits.
- `tendsto_iterate_fixedPt₁_of_lt`: global convergence of every trajectory in $\Omega$ to
  $(g_0 / g_1, 0, 0)$ when $r_1^2 < 4 r_2 d_0$.
- `toppOp_mapsTo_invariantSubbox₁`, `toppOp_mapsTo_invariantSubbox₂`: forward invariance of
  $\Omega_1$ and $\Omega_2$ under $W$.
- `tendsto_iterate_of_eq_case₁`, `tendsto_iterate_of_eq_case₂`, `tendsto_iterate_of_eq_case₃`:
  global trajectory convergence in the two-equilibrium regime $r_1^2 = 4 r_2 d_0$.
- `fig1_init₁_mem_invariantBox`, `fig1_init₂_mem_invariantBox`, `fig1_traj₁_tendsto`,
  `fig1_traj₂_tendsto`, `fig2_subbox₂_mem`, `fig2_traj_subbox₂_tendsto`: concrete trajectory
  convergence results for the numerical parameter configurations.

## Source correspondence

- Source file: `RB-GIB.tex`.
- Trajectory recurrence equations: Section 4, equation .
- Componentwise convergence lemma: Section 4, Lemma .
- Global convergence in the unique-fixed-point regime: Section 4, Theorem .
- Forward invariance of $\Omega_1$ and $\Omega_2$: Section 4, Proposition .
- Global convergence in the two-fixed-point regime: Section 4, Theorem .
- Numerical trajectory examples: Section 4, Figure 1 and Figure 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00323

/-! ### Trajectory coordinates and recurrence relations -/

/-- Glucose coordinate $x^{(n)} = (W^n(u_0))_0$ along the trajectory starting at $u_0$. -/
noncomputable def trajX (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ((toppOp p)^[n] u₀) 0

/-- Insulin coordinate $y^{(n)} = (W^n(u_0))_1$ along the trajectory starting at $u_0$. -/
noncomputable def trajY (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ((toppOp p)^[n] u₀) 1

/-- Pancreatic $\beta$-cell mass coordinate $z^{(n)} = (W^n(u_0))_2$ along the trajectory
starting at $u_0$. -/
noncomputable def trajZ (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ((toppOp p)^[n] u₀) 2

/-- Initial glucose coordinate $x^{(0)} = (u_0)_0$. -/
@[simp] theorem trajX_zero (p : ToppParams) (u₀ : Fin 3 → ℝ) : trajX p u₀ 0 = u₀ 0 := rfl

/-- Initial insulin coordinate $y^{(0)} = (u_0)_1$. -/
@[simp] theorem trajY_zero (p : ToppParams) (u₀ : Fin 3 → ℝ) : trajY p u₀ 0 = u₀ 1 := rfl

/-- Initial $\beta$-cell mass coordinate $z^{(0)} = (u_0)_2$. -/
@[simp] theorem trajZ_zero (p : ToppParams) (u₀ : Fin 3 → ℝ) : trajZ p u₀ 0 = u₀ 2 := rfl

/-- One-step glucose recurrence $x^{(n+1)} = g_0 - g_1 x^{(n)} - c x^{(n)} y^{(n)} + x^{(n)}$. -/
theorem trajX_succ (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) :
    trajX p u₀ (n + 1) =
      p.g₀ - p.g₁ * trajX p u₀ n - p.c * trajX p u₀ n * trajY p u₀ n + trajX p u₀ n := by
  simp [trajX, trajY, Function.iterate_succ_apply']

/-- One-step insulin recurrence
$y^{(n+1)} = \frac{s_1 (x^{(n)})^2}{s_2 + (x^{(n)})^2} z^{(n)} - k y^{(n)} + y^{(n)}$. -/
theorem trajY_succ (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) :
    trajY p u₀ (n + 1) =
      p.s₁ * (trajX p u₀ n) ^ 2 / (p.s₂ + (trajX p u₀ n) ^ 2) * trajZ p u₀ n -
        p.k * trajY p u₀ n + trajY p u₀ n := by
  simp [trajX, trajY, trajZ, Function.iterate_succ_apply']

/-- One-step $\beta$-cell mass recurrence
$z^{(n+1)} = (-d_0 + r_1 x^{(n)} - r_2 (x^{(n)})^2) z^{(n)} + z^{(n)}$. -/
theorem trajZ_succ (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) :
    trajZ p u₀ (n + 1) =
      (-p.d₀ + p.r₁ * trajX p u₀ n - p.r₂ * (trajX p u₀ n) ^ 2) * trajZ p u₀ n +
        trajZ p u₀ n := by
  simp [trajX, trajZ, Function.iterate_succ_apply']

/-- Every iterate $W^n(u_0)$ of an initial state $u_0 \in \Omega$ remains in $\Omega$ under
admissible parameters. -/
theorem iterate_mem_invariantBox (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) (n : ℕ) :
    (toppOp p)^[n] u₀ ∈ invariantBox p := by
  induction n with
  | zero => exact hu₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact toppOp_mapsTo_invariantBox p hp ih

/-- Convergence of a trajectory $W^n(u_0)$ to `state x y z` in `Fin 3 → ℝ` is equivalent to
convergence of its three coordinate sequences `trajX`, `trajY`, `trajZ` to `x`, `y`, `z`. -/
theorem tendsto_state_iff (p : ToppParams) (u₀ : Fin 3 → ℝ) (x y z : ℝ) :
    Filter.Tendsto (fun n ↦ (toppOp p)^[n] u₀) Filter.atTop (nhds (state x y z)) ↔
      Filter.Tendsto (trajX p u₀) Filter.atTop (nhds x) ∧
        Filter.Tendsto (trajY p u₀) Filter.atTop (nhds y) ∧
        Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds z) := by
  rw [tendsto_pi_nhds, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [state_zero, IsEmpty.forall_iff, and_true]
  exact Iff.rfl

/-! ### Private trajectory bounds and algebraic identities -/

private theorem trajX_nonneg (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) (n : ℕ) :
    0 ≤ trajX p u₀ n :=
  le_trans (le_of_lt p.g₀_pos) (iterate_mem_invariantBox p hp hu₀ n).1

private theorem trajX_le_A (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) (n : ℕ) :
    trajX p u₀ n ≤ p.A :=
  (iterate_mem_invariantBox p hp hu₀ n).2.1

private theorem trajY_nonneg (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) (n : ℕ) :
    0 ≤ trajY p u₀ n :=
  (iterate_mem_invariantBox p hp hu₀ n).2.2.1

private theorem trajZ_nonneg (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) (n : ℕ) :
    0 ≤ trajZ p u₀ n :=
  (iterate_mem_invariantBox p hp hu₀ n).2.2.2.2.1

private theorem trajZ_succ_eq_mul (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) :
    trajZ p u₀ (n + 1) =
      (1 - p.d₀ + p.r₁ * trajX p u₀ n - p.r₂ * (trajX p u₀ n) ^ 2) * trajZ p u₀ n := by
  rw [trajZ_succ]
  ring

private theorem quadFactor_le_disc_shift (p : ToppParams) (x : ℝ) :
    1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 ≤
      1 + (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) / (4 * p.r₂) := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hsq : 0 ≤ p.r₂ * (x - p.r₁ / (2 * p.r₂)) ^ 2 :=
    mul_nonneg (le_of_lt hr₂) (sq_nonneg _)
  have hid :
      1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 =
        1 + (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) / (4 * p.r₂) -
          p.r₂ * (x - p.r₁ / (2 * p.r₂)) ^ 2 := by
    field_simp
    ring
  linarith

private theorem quadFactor_eq_one_sub_sq (p : ToppParams) (hdisc : p.r₁ ^ 2 = 4 * p.r₂ * p.d₀)
    (x : ℝ) :
    1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 = 1 - p.r₂ * (x - p.xStar) ^ 2 := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  rw [ToppParams.xStar_def]
  have h4r₂ : 4 * p.r₂ ≠ 0 := by positivity
  apply mul_left_cancel₀ h4r₂
  have hid :
      4 * p.r₂ * (1 - p.r₂ * (x - p.r₁ / (2 * p.r₂)) ^ 2) =
        4 * p.r₂ * (1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2) + (4 * p.r₂ * p.d₀ - p.r₁ ^ 2) := by
    field_simp
    ring
  linarith

/-! ### Componentwise convergence and global stability in the unique-fixed-point regime -/

/-- Under admissible parameters, the $\beta$-cell mass sequence $z^{(n)}$ is monotonically
nonincreasing along every trajectory in $\Omega$. -/
theorem antitone_trajZ (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) :
    Antitone (trajZ p u₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [trajZ_succ_eq_mul]
  exact mul_le_of_le_one_left (trajZ_nonneg p hp hu₀ n) (quadFactor_le_one p hp (trajX p u₀ n))

/-- Under admissible parameters with $r_1^2 < 4 r_2 d_0$, the $\beta$-cell mass sequence $z^{(n)}$
converges to $0$ for every initial point $u_0 \in \Omega$. -/
theorem tendsto_trajZ_zero_of_lt (p : ToppParams) (hp : IsAdmissibleParams p)
    (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) :
    Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds 0) := by
  set q : ℝ := 1 + (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) / (4 * p.r₂)
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hq_nonneg : 0 ≤ q := by
    have hx₀_mem : trajX p u₀ 0 ∈ Set.Icc 0 p.A :=
      ⟨trajX_nonneg p hp hu₀ 0, trajX_le_A p hp hu₀ 0⟩
    exact le_trans (quadFactor_nonneg_of_mem_Icc p hp.2.2.1 hx₀_mem)
      (quadFactor_le_disc_shift p (trajX p u₀ 0))
  have hq_lt_one : q < 1 := by
    dsimp [q]
    have hneg : p.r₁ ^ 2 - 4 * p.r₂ * p.d₀ < 0 := sub_neg.mpr hlt
    have hdiv : (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) / (4 * p.r₂) < 0 :=
      div_neg_of_neg_of_pos hneg (by positivity)
    linarith
  have hbound : ∀ n : ℕ, trajZ p u₀ n ≤ q ^ n * trajZ p u₀ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [trajZ_succ_eq_mul, pow_succ' q n, mul_assoc]
      calc
        (1 - p.d₀ + p.r₁ * trajX p u₀ n - p.r₂ * (trajX p u₀ n) ^ 2) * trajZ p u₀ n
            ≤ q * trajZ p u₀ n :=
          mul_le_mul_of_nonneg_right (quadFactor_le_disc_shift p (trajX p u₀ n))
            (trajZ_nonneg p hp hu₀ n)
        _ ≤ q * (q ^ n * trajZ p u₀ 0) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
  have hlim : Filter.Tendsto (fun n ↦ q ^ n * trajZ p u₀ 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
      (trajZ p u₀ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (trajZ_nonneg p hp hu₀) hbound

/-- Under admissible parameters, if $z^{(n)} \to 0$ along a trajectory in $\Omega$, then the
insulin sequence $y^{(n)}$ also converges to $0$. -/
theorem tendsto_trajY_zero_of_tendsto_trajZ (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p)
    (hz : Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds 0)) :
    Filter.Tendsto (trajY p u₀) Filter.atTop (nhds 0) := by
  set r : ℝ := 1 - p.k
  have hk : 0 < p.k := p.k_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hp.2.1
  have hr_lt_one : r < 1 := by
    dsimp [r]
    linarith
  have hstep : ∀ n : ℕ, trajY p u₀ (n + 1) ≤ r * trajY p u₀ n + p.s₁ * trajZ p u₀ n := by
    intro n
    rw [trajY_succ]
    have hdenom : 0 < p.s₂ + (trajX p u₀ n) ^ 2 := by positivity
    have hhill : p.s₁ * (trajX p u₀ n) ^ 2 / (p.s₂ + (trajX p u₀ n) ^ 2) ≤ p.s₁ := by
      rw [div_le_iff₀ hdenom]
      nlinarith
    have hmul :
        p.s₁ * (trajX p u₀ n) ^ 2 / (p.s₂ + (trajX p u₀ n) ^ 2) * trajZ p u₀ n ≤
          p.s₁ * trajZ p u₀ n :=
      mul_le_mul_of_nonneg_right hhill (trajZ_nonneg p hp hu₀ n)
    dsimp [r]
    linarith
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hz (ε * p.k / (2 * p.s₁)) (by positivity)
  have htail : ∀ m : ℕ, trajY p u₀ (N + m) ≤ r ^ m * trajY p u₀ N + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp
      linarith
    | succ m ih =>
      have hz_small : p.s₁ * trajZ p u₀ (N + m) ≤ ε * p.k / 2 := by
        have hdist := hN (N + m) (Nat.le_add_right N m)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (trajZ_nonneg p hp hu₀ (N + m))] at hdist
        have hmul := (lt_div_iff₀' (show 0 < 2 * p.s₁ by positivity)).mp hdist
        linarith
      calc
        trajY p u₀ (N + (m + 1)) = trajY p u₀ (N + m + 1) := by ring_nf
        _ ≤ r * trajY p u₀ (N + m) + p.s₁ * trajZ p u₀ (N + m) := hstep (N + m)
        _ ≤ r * (r ^ m * trajY p u₀ N + ε / 2) + ε * p.k / 2 := by
          linarith [mul_le_mul_of_nonneg_left ih hr_nonneg]
        _ = r ^ (m + 1) * trajY p u₀ N + ε / 2 := by
          dsimp [r]
          rw [pow_succ']
          ring
  have hpow_lim : Filter.Tendsto (fun m ↦ r ^ m * trajY p u₀ N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const
      (trajY p u₀ N)
  rw [Metric.tendsto_atTop] at hpow_lim
  obtain ⟨M, hM⟩ := hpow_lim (ε / 2) (by positivity)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  have hy_nonneg : 0 ≤ trajY p u₀ n := trajY_nonneg p hp hu₀ n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hy_nonneg]
  have hm_ge : M ≤ n - N := Nat.le_sub_of_add_le' hn
  have hpow_lt : r ^ (n - N) * trajY p u₀ N < ε / 2 := by
    have hdist := hM (n - N) hm_ge
    have hnonneg : 0 ≤ r ^ (n - N) * trajY p u₀ N :=
      mul_nonneg (pow_nonneg hr_nonneg _) (trajY_nonneg p hp hu₀ N)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
  have hdecomp : N + (n - N) = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right N M) hn)
  have hy_bound := htail (n - N)
  rw [hdecomp] at hy_bound
  linarith

/-- Under admissible parameters, if $y^{(n)} \to 0$ along a trajectory in $\Omega$, then the
glucose sequence $x^{(n)}$ converges to $g_0 / g_1$. -/
theorem tendsto_trajX_of_tendsto_trajY (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p)
    (hy : Filter.Tendsto (trajY p u₀) Filter.atTop (nhds 0)) :
    Filter.Tendsto (trajX p u₀) Filter.atTop (nhds (p.g₀ / p.g₁)) := by
  set r : ℝ := 1 - p.g₁
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hc : 0 < p.c := p.c_pos
  have hA : 0 < p.A := p.A_pos
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (le_of_lt hp.1)
  have hr_lt_one : r < 1 := by
    dsimp [r]
    linarith
  have hstep :
      ∀ n : ℕ,
        |trajX p u₀ (n + 1) - p.g₀ / p.g₁| ≤
          r * |trajX p u₀ n - p.g₀ / p.g₁| + p.c * p.A * trajY p u₀ n := by
    intro n
    have hid :
        trajX p u₀ (n + 1) - p.g₀ / p.g₁ =
          r * (trajX p u₀ n - p.g₀ / p.g₁) - p.c * trajX p u₀ n * trajY p u₀ n := by
      rw [trajX_succ]
      dsimp [r]
      field_simp
      ring
    rw [hid]
    have habs1 :
        |r * (trajX p u₀ n - p.g₀ / p.g₁) - p.c * trajX p u₀ n * trajY p u₀ n| ≤
          |r * (trajX p u₀ n - p.g₀ / p.g₁)| + |p.c * trajX p u₀ n * trajY p u₀ n| :=
      abs_sub _ _
    have habs2 :
        |r * (trajX p u₀ n - p.g₀ / p.g₁)| = r * |trajX p u₀ n - p.g₀ / p.g₁| := by
      rw [abs_mul, abs_of_nonneg hr_nonneg]
    have hprod_nonneg : 0 ≤ p.c * trajX p u₀ n * trajY p u₀ n :=
      mul_nonneg (mul_nonneg (le_of_lt hc) (trajX_nonneg p hp hu₀ n)) (trajY_nonneg p hp hu₀ n)
    have habs3 :
        |p.c * trajX p u₀ n * trajY p u₀ n| ≤ p.c * p.A * trajY p u₀ n := by
      rw [abs_of_nonneg hprod_nonneg]
      have hcx : p.c * trajX p u₀ n ≤ p.c * p.A :=
        mul_le_mul_of_nonneg_left (trajX_le_A p hp hu₀ n) (le_of_lt hc)
      exact mul_le_mul_of_nonneg_right hcx (trajY_nonneg p hp hu₀ n)
    linarith
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hy (ε * p.g₁ / (2 * (p.c * p.A))) (by positivity)
  have htail : ∀ m : ℕ, |trajX p u₀ (N + m) - p.g₀ / p.g₁| ≤
      r ^ m * |trajX p u₀ N - p.g₀ / p.g₁| + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp
      linarith
    | succ m ih =>
      have hy_small : p.c * p.A * trajY p u₀ (N + m) ≤ ε * p.g₁ / 2 := by
        have hdist := hN (N + m) (Nat.le_add_right N m)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (trajY_nonneg p hp hu₀ (N + m))] at hdist
        have hmul := (lt_div_iff₀' (show 0 < 2 * (p.c * p.A) by positivity)).mp hdist
        linarith
      calc
        |trajX p u₀ (N + (m + 1)) - p.g₀ / p.g₁|
            = |trajX p u₀ (N + m + 1) - p.g₀ / p.g₁| := by ring_nf
        _ ≤ r * |trajX p u₀ (N + m) - p.g₀ / p.g₁| + p.c * p.A * trajY p u₀ (N + m) :=
          hstep (N + m)
        _ ≤ r * (r ^ m * |trajX p u₀ N - p.g₀ / p.g₁| + ε / 2) + ε * p.g₁ / 2 := by
          linarith [mul_le_mul_of_nonneg_left ih hr_nonneg]
        _ = r ^ (m + 1) * |trajX p u₀ N - p.g₀ / p.g₁| + ε / 2 := by
          dsimp [r]
          rw [pow_succ']
          ring
  have hpow_lim :
      Filter.Tendsto (fun m ↦ r ^ m * |trajX p u₀ N - p.g₀ / p.g₁|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const
      |trajX p u₀ N - p.g₀ / p.g₁|
  rw [Metric.tendsto_atTop] at hpow_lim
  obtain ⟨M, hM⟩ := hpow_lim (ε / 2) (by positivity)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hm_ge : M ≤ n - N := Nat.le_sub_of_add_le' hn
  have hpow_lt : r ^ (n - N) * |trajX p u₀ N - p.g₀ / p.g₁| < ε / 2 := by
    have hdist := hM (n - N) hm_ge
    have hnonneg : 0 ≤ r ^ (n - N) * |trajX p u₀ N - p.g₀ / p.g₁| :=
      mul_nonneg (pow_nonneg hr_nonneg _) (abs_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
  have hdecomp : N + (n - N) = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right N M) hn)
  have hx_bound := htail (n - N)
  rw [hdecomp] at hx_bound
  linarith

/-- Global asymptotic stability of the boundary equilibrium $(g_0 / g_1, 0, 0)$ in $\Omega$:
under admissible parameters with $r_1^2 < 4 r_2 d_0$, the trajectory $W^n(u_0)$ converges to
$(g_0 / g_1, 0, 0)$ for every initial state $u_0 \in \Omega$. -/
theorem tendsto_iterate_fixedPt₁_of_lt (p : ToppParams) (hp : IsAdmissibleParams p)
    (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p) :
    Filter.Tendsto (fun n ↦ (toppOp p)^[n] u₀) Filter.atTop
      (nhds (state (p.g₀ / p.g₁) 0 0)) := by
  have hz := tendsto_trajZ_zero_of_lt p hp hlt hu₀
  have hy := tendsto_trajY_zero_of_tendsto_trajZ p hp hu₀ hz
  have hx := tendsto_trajX_of_tendsto_trajY p hp hu₀ hy
  exact (tendsto_state_iff p u₀ (p.g₀ / p.g₁) 0 0).mpr ⟨hx, hy, hz⟩

/-! ### Forward invariance of subboxes $\Omega_1$ and $\Omega_2$ -/

/-- Under admissible parameters, the subbox $\Omega_1 = \{(x, y, z) \in \Omega : x \le g_0 / g_1\}$
is forward invariant under $W$. -/
theorem toppOp_mapsTo_invariantSubbox₁ (p : ToppParams) (hp : IsAdmissibleParams p) :
    Set.MapsTo (toppOp p) (invariantSubbox₁ p) (invariantSubbox₁ p) := by
  intro u hu
  refine ⟨toppOp_mapsTo_invariantBox p hp hu.1, ?_⟩
  rw [toppOp_zero]
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hc : 0 < p.c := p.c_pos
  have hx0 : 0 ≤ u 0 := le_trans (le_of_lt p.g₀_pos) hu.1.1
  have hy0 : 0 ≤ u 1 := hu.1.2.2.1
  have hcxy : 0 ≤ p.c * u 0 * u 1 := by positivity
  have h1g₁ : 0 ≤ 1 - p.g₁ := sub_nonneg.mpr (le_of_lt hp.1)
  have hmul : (1 - p.g₁) * u 0 ≤ (1 - p.g₁) * (p.g₀ / p.g₁) :=
    mul_le_mul_of_nonneg_left hu.2 h1g₁
  have hid : p.g₀ + (1 - p.g₁) * (p.g₀ / p.g₁) = p.g₀ / p.g₁ := by
    field_simp
    ring
  linarith

/-- Under admissible parameters, the subbox $\Omega_2 = \{(x, y, z) \in \Omega_1 : z < z^*\}$
is forward invariant under $W$. -/
theorem toppOp_mapsTo_invariantSubbox₂ (p : ToppParams) (hp : IsAdmissibleParams p) :
    Set.MapsTo (toppOp p) (invariantSubbox₂ p) (invariantSubbox₂ p) := by
  intro u hu
  refine ⟨toppOp_mapsTo_invariantSubbox₁ p hp hu.1, ?_⟩
  rw [toppOp_two]
  have hz0 : 0 ≤ u 2 := hu.1.1.2.2.2.2.1
  have hfac : 1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2 ≤ 1 :=
    quadFactor_le_one p hp (u 0)
  have hmul : (1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 ≤ u 2 :=
    mul_le_of_le_one_left hz0 hfac
  linarith [hu.2]

private theorem iterate_mem_invariantSubbox₂ (p : ToppParams) (hp : IsAdmissibleParams p)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantSubbox₂ p) (n : ℕ) :
    (toppOp p)^[n] u₀ ∈ invariantSubbox₂ p := by
  induction n with
  | zero => exact hu₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact toppOp_mapsTo_invariantSubbox₂ p hp ih

/-! ### Global trajectory convergence in the two-fixed-point regime -/

private theorem tendsto_xyzStar_of_tendsto_trajZ_pos (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantBox p)
    {zbar : ℝ} (hzbar_pos : 0 < zbar)
    (hz : Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds zbar)) :
    Filter.Tendsto (trajX p u₀) Filter.atTop (nhds p.xStar) ∧
      Filter.Tendsto (trajY p u₀) Filter.atTop (nhds p.yStar) ∧
      zbar = p.zStar := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hc : 0 < p.c := p.c_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hk : 0 < p.k := p.k_pos
  have hxStar_pos : 0 < p.xStar := p.xStar_pos
  have hz_ge : ∀ n : ℕ, zbar ≤ trajZ p u₀ n :=
    fun n ↦ (antitone_trajZ p hp hu₀).le_of_tendsto hz n
  have hdiff_lim :
      Filter.Tendsto (fun n ↦ trajZ p u₀ n - trajZ p u₀ (n + 1)) Filter.atTop (nhds 0) := by
    simpa using hz.sub (hz.comp (Filter.tendsto_add_atTop_nat 1))
  have hsq_bound :
      ∀ n : ℕ, p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 * zbar ≤ trajZ p u₀ n - trajZ p u₀ (n + 1) := by
    intro n
    have heq :
        p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 * trajZ p u₀ n =
          trajZ p u₀ n - trajZ p u₀ (n + 1) := by
      rw [trajZ_succ_eq_mul, quadFactor_eq_one_sub_sq p h2.1]
      ring
    have hmul :
        p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 * zbar ≤
          p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 * trajZ p u₀ n :=
      mul_le_mul_of_nonneg_left (hz_ge n) (by positivity)
    linarith
  have hprod_lim :
      Filter.Tendsto (fun n ↦ p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 * zbar)
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
      (fun _ ↦ by positivity) hsq_bound
  have hsq_lim :
      Filter.Tendsto (fun n ↦ (trajX p u₀ n - p.xStar) ^ 2) Filter.atTop (nhds 0) := by
    have heq :
        (fun n ↦ (trajX p u₀ n - p.xStar) ^ 2) =
          (fun n ↦ p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 * zbar / (p.r₂ * zbar)) := by
      ext n
      field_simp
    rw [heq]
    simpa using hprod_lim.div_const (p.r₂ * zbar)
  have hx_lim : Filter.Tendsto (trajX p u₀) Filter.atTop (nhds p.xStar) := by
    rw [Metric.tendsto_atTop] at hsq_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_lim (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
    rw [Real.dist_eq]
    nlinarith [sq_abs (trajX p u₀ n - p.xStar), abs_nonneg (trajX p u₀ n - p.xStar)]
  have hcy_lim :
      Filter.Tendsto (fun n ↦ p.c * trajX p u₀ n * trajY p u₀ n) Filter.atTop
        (nhds (p.g₀ - p.g₁ * p.xStar)) := by
    have heq :
        (fun n ↦ p.c * trajX p u₀ n * trajY p u₀ n) =
          (fun n ↦ p.g₀ - p.g₁ * trajX p u₀ n + trajX p u₀ n - trajX p u₀ (n + 1)) := by
      ext n
      rw [trajX_succ]
      ring
    rw [heq]
    have hx_next : Filter.Tendsto (fun n ↦ trajX p u₀ (n + 1)) Filter.atTop (nhds p.xStar) :=
      hx_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim :=
      (((tendsto_const_nhds (x := p.g₀)).sub (hx_lim.const_mul p.g₁)).add hx_lim).sub hx_next
    convert hlim using 1
    ring
  have hcx_lim :
      Filter.Tendsto (fun n ↦ p.c * trajX p u₀ n) Filter.atTop (nhds (p.c * p.xStar)) :=
    hx_lim.const_mul p.c
  have hcx_ne : p.c * p.xStar ≠ 0 := by positivity
  have hy_lim : Filter.Tendsto (trajY p u₀) Filter.atTop (nhds p.yStar) := by
    have heq :
        trajY p u₀ =
          (fun n ↦ (p.c * trajX p u₀ n)⁻¹ * (p.c * trajX p u₀ n * trajY p u₀ n)) := by
      ext n
      have hx_pos : 0 < trajX p u₀ n :=
        lt_of_lt_of_le p.g₀_pos (iterate_mem_invariantBox p hp hu₀ n).1
      have hne : p.c * trajX p u₀ n ≠ 0 := by positivity
      field_simp
    rw [heq]
    have hlim := (hcx_lim.inv₀ hcx_ne).mul hcy_lim
    rw [ToppParams.yStar_def]
    convert hlim using 1
    field_simp
  have hzbar_eq : zbar = p.zStar := by
    have hy_next : Filter.Tendsto (fun n ↦ trajY p u₀ (n + 1)) Filter.atTop (nhds p.yStar) :=
      hy_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have hhill_lim :
        Filter.Tendsto (fun n ↦ p.s₁ * (trajX p u₀ n) ^ 2 / (p.s₂ + (trajX p u₀ n) ^ 2))
          Filter.atTop (nhds (p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2))) := by
      have hnum := (hx_lim.pow 2).const_mul p.s₁
      have hden := (tendsto_const_nhds (x := p.s₂)).add (hx_lim.pow 2)
      exact hnum.div hden (by positivity)
    have hrhs_lim :
        Filter.Tendsto (fun n ↦ trajY p u₀ (n + 1)) Filter.atTop
          (nhds (p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * zbar + (1 - p.k) * p.yStar)) := by
      have heq :
          (fun n ↦ trajY p u₀ (n + 1)) =
            (fun n ↦
              p.s₁ * (trajX p u₀ n) ^ 2 / (p.s₂ + (trajX p u₀ n) ^ 2) * trajZ p u₀ n +
                (1 - p.k) * trajY p u₀ n) := by
        ext n
        rw [trajY_succ]
        ring
      rw [heq]
      exact (hhill_lim.mul hz).add (hy_lim.const_mul (1 - p.k))
    have hfixed_y :
        p.yStar = p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * zbar + (1 - p.k) * p.yStar :=
      tendsto_nhds_unique hy_next hrhs_lim
    rw [ToppParams.zStar_def]
    have hden_ne : p.s₂ + p.xStar ^ 2 ≠ 0 := by positivity
    have hs₁x_ne : p.s₁ * p.xStar ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hs₁x_ne
    have hclear : p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * zbar = p.k * p.yStar := by linarith
    calc
      p.s₁ * p.xStar ^ 2 * zbar
          = (p.s₂ + p.xStar ^ 2) * (p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * zbar) := by
        field_simp
      _ = (p.s₂ + p.xStar ^ 2) * (p.k * p.yStar) := by rw [hclear]
      _ = p.s₁ * p.xStar ^ 2 * (p.k * p.yStar * (p.s₂ + p.xStar ^ 2) / (p.s₁ * p.xStar ^ 2)) := by
        field_simp
  exact ⟨hx_lim, hy_lim, hzbar_eq⟩

/-- In the two-fixed-point regime, if a trajectory starting in $\Omega \setminus \Omega_1$
satisfies $x^{(n)} > g_0 / g_1$ for all $n \ge 0$, then $W^n(u_0) \to (g_0 / g_1, 0, 0)$. -/
theorem tendsto_iterate_of_eq_case₁ (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) {u₀ : Fin 3 → ℝ}
    (hu₀ : u₀ ∈ invariantBox p \ invariantSubbox₁ p)
    (hx_gt : ∀ n : ℕ, p.g₀ / p.g₁ < trajX p u₀ n) :
    Filter.Tendsto (fun n ↦ (toppOp p)^[n] u₀) Filter.atTop
      (nhds (state (p.g₀ / p.g₁) 0 0)) := by
  have hu₀_box : u₀ ∈ invariantBox p := hu₀.1
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hxStar_lt : p.xStar < p.g₀ / p.g₁ := by
    rw [ToppParams.xStar_def, lt_div_iff₀ hg₁]
    have h := h2.2.1
    rw [mul_div_assoc] at h
    linarith
  set q : ℝ := 1 - p.r₂ * (p.g₀ / p.g₁ - p.xStar) ^ 2
  have hq_nonneg : 0 ≤ q := by
    have hx₀_mem : trajX p u₀ 0 ∈ Set.Icc 0 p.A :=
      ⟨trajX_nonneg p hp hu₀_box 0, trajX_le_A p hp hu₀_box 0⟩
    have hquad_nonneg : 0 ≤ 1 - p.r₂ * (trajX p u₀ 0 - p.xStar) ^ 2 := by
      rw [← quadFactor_eq_one_sub_sq p h2.1]
      exact quadFactor_nonneg_of_mem_Icc p hp.2.2.1 hx₀_mem
    have hdiff : p.g₀ / p.g₁ - p.xStar ≤ trajX p u₀ 0 - p.xStar := by
      linarith [hx_gt 0]
    have hsq : (p.g₀ / p.g₁ - p.xStar) ^ 2 ≤ (trajX p u₀ 0 - p.xStar) ^ 2 := by
      nlinarith [sub_pos.mpr hxStar_lt]
    dsimp [q]
    nlinarith
  have hq_lt_one : q < 1 := by
    dsimp [q]
    have hpos : 0 < p.g₀ / p.g₁ - p.xStar := sub_pos.mpr hxStar_lt
    have hpos2 : 0 < p.r₂ * (p.g₀ / p.g₁ - p.xStar) ^ 2 := by positivity
    linarith
  have hbound : ∀ n : ℕ, trajZ p u₀ n ≤ q ^ n * trajZ p u₀ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [trajZ_succ_eq_mul, quadFactor_eq_one_sub_sq p h2.1, pow_succ' q n, mul_assoc]
      have hdiff : p.g₀ / p.g₁ - p.xStar ≤ trajX p u₀ n - p.xStar := by
        linarith [hx_gt n]
      have hsq : (p.g₀ / p.g₁ - p.xStar) ^ 2 ≤ (trajX p u₀ n - p.xStar) ^ 2 := by
        nlinarith [sub_pos.mpr hxStar_lt]
      have hfac_le : 1 - p.r₂ * (trajX p u₀ n - p.xStar) ^ 2 ≤ q := by
        dsimp [q]
        nlinarith
      calc
        (1 - p.r₂ * (trajX p u₀ n - p.xStar) ^ 2) * trajZ p u₀ n
            ≤ q * trajZ p u₀ n :=
          mul_le_mul_of_nonneg_right hfac_le (trajZ_nonneg p hp hu₀_box n)
        _ ≤ q * (q ^ n * trajZ p u₀ 0) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
  have hz : Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun n ↦ q ^ n * trajZ p u₀ 0) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
        (trajZ p u₀ 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (trajZ_nonneg p hp hu₀_box) hbound
  have hy := tendsto_trajY_zero_of_tendsto_trajZ p hp hu₀_box hz
  have hx := tendsto_trajX_of_tendsto_trajY p hp hu₀_box hy
  exact (tendsto_state_iff p u₀ (p.g₀ / p.g₁) 0 0).mpr ⟨hx, hy, hz⟩

/-- In the two-fixed-point regime, every trajectory starting in $\Omega_2$ converges to the
boundary equilibrium $(g_0 / g_1, 0, 0)$. -/
theorem tendsto_iterate_of_eq_case₂ (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ invariantSubbox₂ p) :
    Filter.Tendsto (fun n ↦ (toppOp p)^[n] u₀) Filter.atTop
      (nhds (state (p.g₀ / p.g₁) 0 0)) := by
  have hu₀_box : u₀ ∈ invariantBox p := hu₀.1.1
  have hanti : Antitone (trajZ p u₀) := antitone_trajZ p hp hu₀_box
  have hbdd : BddBelow (Set.range (trajZ p u₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact trajZ_nonneg p hp hu₀_box n
  set zbar : ℝ := ⨅ n, trajZ p u₀ n
  have hz_lim : Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds zbar) :=
    tendsto_atTop_ciInf hanti hbdd
  have hzbar_nonneg : 0 ≤ zbar := le_ciInf (trajZ_nonneg p hp hu₀_box)
  have hzbar_lt : zbar < p.zStar :=
    lt_of_le_of_lt (ciInf_le hbdd 0) hu₀.2
  have hz : Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds 0) := by
    by_cases hzbar_eq : zbar = 0
    · rwa [hzbar_eq] at hz_lim
    · have hzbar_pos : 0 < zbar := lt_of_le_of_ne hzbar_nonneg (Ne.symm hzbar_eq)
      obtain ⟨_, _, hzbar_zStar⟩ :=
        tendsto_xyzStar_of_tendsto_trajZ_pos p hp h2 hu₀_box hzbar_pos hz_lim
      linarith
  have hy := tendsto_trajY_zero_of_tendsto_trajZ p hp hu₀_box hz
  have hx := tendsto_trajX_of_tendsto_trajY p hp hu₀_box hy
  exact (tendsto_state_iff p u₀ (p.g₀ / p.g₁) 0 0).mpr ⟨hx, hy, hz⟩

/-- In the two-fixed-point regime, if a trajectory starting in $\Omega_1 \setminus \Omega_2$
satisfies $z^{(n)} > z^*$ for all $n \ge 0$, then $W^n(u_0) \to (x^*, y^*, z^*)$. -/
theorem tendsto_iterate_of_eq_case₃ (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) {u₀ : Fin 3 → ℝ}
    (hu₀ : u₀ ∈ invariantSubbox₁ p \ invariantSubbox₂ p)
    (hz_gt : ∀ n : ℕ, p.zStar < trajZ p u₀ n) :
    Filter.Tendsto (fun n ↦ (toppOp p)^[n] u₀) Filter.atTop
      (nhds (state p.xStar p.yStar p.zStar)) := by
  have hu₀_box : u₀ ∈ invariantBox p := hu₀.1.1
  have hanti : Antitone (trajZ p u₀) := antitone_trajZ p hp hu₀_box
  have hbdd : BddBelow (Set.range (trajZ p u₀)) := by
    refine ⟨p.zStar, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_lt (hz_gt n)
  set zbar : ℝ := ⨅ n, trajZ p u₀ n
  have hz_lim : Filter.Tendsto (trajZ p u₀) Filter.atTop (nhds zbar) :=
    tendsto_atTop_ciInf hanti hbdd
  have hzbar_ge : p.zStar ≤ zbar := le_ciInf fun n ↦ le_of_lt (hz_gt n)
  have hzbar_pos : 0 < zbar := lt_of_lt_of_le (p.zStar_pos h2) hzbar_ge
  obtain ⟨hx_lim, hy_lim, hzbar_eq⟩ :=
    tendsto_xyzStar_of_tendsto_trajZ_pos p hp h2 hu₀_box hzbar_pos hz_lim
  rw [hzbar_eq] at hz_lim
  exact (tendsto_state_iff p u₀ p.xStar p.yStar p.zStar).mpr ⟨hx_lim, hy_lim, hz_lim⟩

/-! ### Concrete trajectory convergence witnesses -/

private theorem fig1Params_one_le_A : 1 ≤ fig1Params.A := by
  rw [ToppParams.A_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 ^ 2 + 4 * 1 * (1 - 2 / 5)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  change (1 : ℝ) ≤ (1 + Real.sqrt (1 ^ 2 + 4 * 1 * (1 - 2 / 5))) / (2 * 1)
  linarith

private theorem fig1Params_B : fig1Params.B = 17 / 12 := by
  rw [ToppParams.B_def]
  change (1 - (3 / 20 : ℝ)) / (3 / 5) = 17 / 12
  norm_num

private theorem fig1Params_C : fig1Params.C = 17 / 120 := by
  rw [ToppParams.C_def]
  change (1 - (3 / 20 : ℝ)) * (1 / 10) / (1 * (3 / 5)) = 17 / 120
  norm_num

private theorem fig1Params_ratio : fig1Params.g₀ / fig1Params.g₁ = 2 / 3 := by
  change (1 / 10 : ℝ) / (3 / 20) = 2 / 3
  norm_num

private theorem fig2Params_one_le_A : 1 ≤ fig2Params.A := by
  rw [ToppParams.A_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 ^ 2 + 4 * 1 * (1 - 1 / 4)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  change (1 : ℝ) ≤ (1 + Real.sqrt (1 ^ 2 + 4 * 1 * (1 - 1 / 4))) / (2 * 1)
  linarith

private theorem fig2Params_B : fig2Params.B = 17 / 12 := by
  rw [ToppParams.B_def]
  change (1 - (3 / 20 : ℝ)) / (3 / 5) = 17 / 12
  norm_num

private theorem fig2Params_C : fig2Params.C = 17 / 120 := by
  rw [ToppParams.C_def]
  change (1 - (3 / 20 : ℝ)) * (1 / 10) / (1 * (3 / 5)) = 17 / 120
  norm_num

private theorem fig2Params_ratio : fig2Params.g₀ / fig2Params.g₁ = 2 / 3 := by
  change (1 / 10 : ℝ) / (3 / 20) = 2 / 3
  norm_num

/-- The first initial state $(0.5, 0.3, 0.016)$ lies in $\Omega$ for `fig1Params`. -/
theorem fig1_init₁_mem_invariantBox :
    state (1 / 2) (3 / 10) (2 / 125) ∈ invariantBox fig1Params := by
  simp only [mem_invariantBox_iff, state_zero, state_one, state_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) ≤ 1 / 2
    norm_num
  · linarith [fig1Params_one_le_A]
  · norm_num
  · rw [fig1Params_B]
    norm_num
  · norm_num
  · rw [fig1Params_C]
    norm_num

/-- The second initial state $(0.5, 0.18, 0.016)$ lies in $\Omega$ for `fig1Params`. -/
theorem fig1_init₂_mem_invariantBox :
    state (1 / 2) (9 / 50) (2 / 125) ∈ invariantBox fig1Params := by
  simp only [mem_invariantBox_iff, state_zero, state_one, state_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) ≤ 1 / 2
    norm_num
  · linarith [fig1Params_one_le_A]
  · norm_num
  · rw [fig1Params_B]
    norm_num
  · norm_num
  · rw [fig1Params_C]
    norm_num

/-- Trajectory convergence to $(2 / 3, 0, 0)$ from $(0.5, 0.3, 0.016)$ under `fig1Params`. -/
theorem fig1_traj₁_tendsto :
    Filter.Tendsto (fun n ↦ (toppOp fig1Params)^[n] (state (1 / 2) (3 / 10) (2 / 125)))
      Filter.atTop (nhds (state (2 / 3) 0 0)) := by
  have h :=
    tendsto_iterate_fixedPt₁_of_lt fig1Params fig1Params_isAdmissible fig1Params_disc_lt
      fig1_init₁_mem_invariantBox
  rwa [fig1Params_ratio] at h

/-- Trajectory convergence to $(2 / 3, 0, 0)$ from $(0.5, 0.18, 0.016)$ under `fig1Params`. -/
theorem fig1_traj₂_tendsto :
    Filter.Tendsto (fun n ↦ (toppOp fig1Params)^[n] (state (1 / 2) (9 / 50) (2 / 125)))
      Filter.atTop (nhds (state (2 / 3) 0 0)) := by
  have h :=
    tendsto_iterate_fixedPt₁_of_lt fig1Params fig1Params_isAdmissible fig1Params_disc_lt
      fig1_init₂_mem_invariantBox
  rwa [fig1Params_ratio] at h

/-- The state $(0.5, 0.1, 0.01)$ belongs to the invariant subbox $\Omega_2$ for `fig2Params`. -/
theorem fig2_subbox₂_mem :
    state (1 / 2) (1 / 10) (1 / 100) ∈ invariantSubbox₂ fig2Params := by
  simp only [mem_invariantSubbox₂_iff, mem_invariantSubbox₁_iff, mem_invariantBox_iff,
    state_zero, state_one, state_two]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · change (1 / 10 : ℝ) ≤ 1 / 2
    norm_num
  · linarith [fig2Params_one_le_A]
  · norm_num
  · rw [fig2Params_B]
    norm_num
  · norm_num
  · rw [fig2Params_C]
    norm_num
  · rw [fig2Params_ratio]
    norm_num
  · rw [fig2Params_zStar]
    norm_num

/-- Trajectory convergence to $(2 / 3, 0, 0)$ from $(0.5, 0.1, 0.01) \in \Omega_2$ under
`fig2Params`. -/
theorem fig2_traj_subbox₂_tendsto :
    Filter.Tendsto (fun n ↦ (toppOp fig2Params)^[n] (state (1 / 2) (1 / 10) (1 / 100)))
      Filter.atTop (nhds (state (2 / 3) 0 0)) := by
  have h :=
    tendsto_iterate_of_eq_case₂ fig2Params fig2Params_isAdmissible
      fig2Params_hasTwoFixedPoints fig2_subbox₂_mem
  rwa [fig2Params_ratio] at h

end Papers.arxiv_2405_00323

end
