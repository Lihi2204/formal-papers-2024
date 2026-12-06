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
  `fig1_traj₂_tendsto`, `fig2_subbox₂_mem`, `fig2_traj_subbox₂_tendsto`,
  `fig2_init₁_mem_invariantSubbox₁`, `fig2_init₂_mem_invariantSubbox₁`, `fig2_traj₁_tendsto`,
  `fig2_traj₂_tendsto`: concrete trajectory convergence results for the numerical parameter
  configurations.

## Source correspondence

- Source file: `RB-GIB.tex`.
- Trajectory recurrence equations: Section 4, Eq. (4.1).
- Componentwise convergence lemma: Section 4, Lemma 3.
- Global convergence in the unique-fixed-point regime: Section 4, Theorem 3.
- Forward invariance of $\Omega_1$ and $\Omega_2$: Section 4, Proposition 2.
- Global convergence in the two-fixed-point regime: Section 4, Theorem 4.
- Numerical trajectory examples: Section 4, Figure 1 and Figure 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00323

/-! ### Trajectory coordinates and recurrence relations -/

/-- Glucose coordinate $x^{(n)} = (W^n(u_0))_0$ along the trajectory starting at $u_0$. -/
@[expose] noncomputable def trajX (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ((toppOp p)^[n] u₀) 0

/-- Insulin coordinate $y^{(n)} = (W^n(u_0))_1$ along the trajectory starting at $u_0$. -/
@[expose] noncomputable def trajY (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ((toppOp p)^[n] u₀) 1

/-- Pancreatic $\beta$-cell mass coordinate $z^{(n)} = (W^n(u_0))_2$ along the trajectory
starting at $u_0$. -/
@[expose] noncomputable def trajZ (p : ToppParams) (u₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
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

private structure IBox where
  xLo : ℕ
  xHi : ℕ
  yLo : ℕ
  yHi : ℕ
  zLo : ℕ
  zHi : ℕ

private def memIBox (u : Fin 3 → ℝ) (b : IBox) : Prop :=
  (b.xLo : ℝ) / 1000000 ≤ u 0 ∧ u 0 ≤ (b.xHi : ℝ) / 1000000 ∧
  (b.yLo : ℝ) / 1000000 ≤ u 1 ∧ u 1 ≤ (b.yHi : ℝ) / 1000000 ∧
  (b.zLo : ℝ) / 1000000 ≤ u 2 ∧ u 2 ≤ (b.zHi : ℝ) / 1000000

private def validIBox (b : IBox) : Bool :=
  decide (b.xLo ≤ b.xHi ∧ b.xHi ≤ 500000 ∧
    b.yLo ≤ b.yHi ∧ b.yHi ≤ 1000000 ∧
    b.zLo ≤ b.zHi)

private def stepIBoxOk (b b' : IBox) : Bool :=
  validIBox b && validIBox b' &&
  decide (
    20000000 * b'.xLo ≤ 2000000000000 + b.xLo * (17000000 - 12 * b.yHi) ∧
    2000000000000 + b.xHi * (17000000 - 12 * b.yLo) ≤ 20000000 * b'.xHi ∧
    10 * b'.yLo * (1000000000000 + 5 * b.xLo * b.xLo) ≤
      50 * b.xLo * b.xLo * b.zLo + 9 * b.yLo * (1000000000000 + 5 * b.xLo * b.xLo) ∧
    50 * b.xHi * b.xHi * b.zHi + 9 * b.yHi * (1000000000000 + 5 * b.xHi * b.xHi) ≤
      10 * b'.yHi * (1000000000000 + 5 * b.xHi * b.xHi) ∧
    4000000000000 * b'.zLo ≤
      b.zLo * (4000000000000 - (1000000 - 2 * b.xLo) * (1000000 - 2 * b.xLo)) ∧
    b.zHi * (4000000000000 - (1000000 - 2 * b.xHi) * (1000000 - 2 * b.xHi)) ≤
      4000000000000 * b'.zHi)

private def checkIBoxChain : List IBox → Bool
  | [] => true
  | [_] => true
  | b₀ :: b₁ :: rest => stepIBoxOk b₀ b₁ && checkIBoxChain (b₁ :: rest)

private theorem toppOp_fig2Params_zero (u : Fin 3 → ℝ) :
    (toppOp fig2Params u) 0 = 1 / 10 + u 0 * (17 / 20 - 3 / 5 * u 1) := by
  rw [toppOp_zero]
  change (1 / 10 : ℝ) - 3 / 20 * u 0 - 3 / 5 * u 0 * u 1 + u 0 = _
  ring

private theorem toppOp_fig2Params_one (u : Fin 3 → ℝ) :
    (toppOp fig2Params u) 1 = (u 0) ^ 2 / (1 / 5 + (u 0) ^ 2) * u 2 + 9 / 10 * u 1 := by
  rw [toppOp_one]
  change (1 : ℝ) * (u 0) ^ 2 / (1 / 5 + (u 0) ^ 2) * u 2 - 1 / 10 * u 1 + u 1 = _
  ring

private theorem toppOp_fig2Params_two (u : Fin 3 → ℝ) :
    (toppOp fig2Params u) 2 = u 2 * (1 - (u 0 - 1 / 2) ^ 2) := by
  rw [toppOp_two]
  change (-(1 / 4 : ℝ) + 1 * u 0 - 1 * (u 0) ^ 2) * u 2 + u 2 = _
  ring

private theorem yLo_step_of_real (x y z y' : ℝ)
    (h : 10 * y' * (1000000000000 + 5 * x * x) ≤
      50 * x * x * z + 9 * y * (1000000000000 + 5 * x * x)) :
    y' / 1000000 ≤ (x / 1000000) ^ 2 / (1 / 5 + (x / 1000000) ^ 2) * (z / 1000000) +
      9 / 10 * (y / 1000000) := by
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  have hD : (0 : ℝ) < 1000000000000 + 5 * x * x := by linarith
  have hden : (0 : ℝ) < 1 / 5 + (x / 1000000) ^ 2 := by positivity
  rw [← sub_nonneg]
  have hid : (x / 1000000) ^ 2 / (1 / 5 + (x / 1000000) ^ 2) * (z / 1000000) +
      9 / 10 * (y / 1000000) - y' / 1000000 =
      (50 * x * x * z + 9 * y * (1000000000000 + 5 * x * x) -
        10 * y' * (1000000000000 + 5 * x * x)) / (10000000 * (1000000000000 + 5 * x * x)) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

private theorem yHi_step_of_real (x y z y' : ℝ)
    (h : 50 * x * x * z + 9 * y * (1000000000000 + 5 * x * x) ≤
      10 * y' * (1000000000000 + 5 * x * x)) :
    (x / 1000000) ^ 2 / (1 / 5 + (x / 1000000) ^ 2) * (z / 1000000) +
      9 / 10 * (y / 1000000) ≤ y' / 1000000 := by
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  have hD : (0 : ℝ) < 1000000000000 + 5 * x * x := by linarith
  have hden : (0 : ℝ) < 1 / 5 + (x / 1000000) ^ 2 := by positivity
  rw [← sub_nonneg]
  have hid : y' / 1000000 - ((x / 1000000) ^ 2 / (1 / 5 + (x / 1000000) ^ 2) * (z / 1000000) +
      9 / 10 * (y / 1000000)) =
      (10 * y' * (1000000000000 + 5 * x * x) -
        (50 * x * x * z + 9 * y * (1000000000000 + 5 * x * x))) /
        (10000000 * (1000000000000 + 5 * x * x)) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

private theorem z_fac_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1 / 2) :
    0 ≤ 1 - (a - 1 / 2) ^ 2 ∧ 1 - (a - 1 / 2) ^ 2 ≤ 1 - (b - 1 / 2) ^ 2 := by
  have h1 : 0 ≤ 1 - (a - 1 / 2) ^ 2 := by nlinarith
  have h2 : 1 - (a - 1 / 2) ^ 2 ≤ 1 - (b - 1 / 2) ^ 2 := by nlinarith
  exact ⟨h1, h2⟩

private theorem memIBox_toppOp_of_stepIBoxOk {b b' : IBox} (hok : stepIBoxOk b b' = true)
    {u : Fin 3 → ℝ} (hu : memIBox u b) : memIBox (toppOp fig2Params u) b' := by
  simp only [stepIBoxOk, Bool.and_eq_true, decide_eq_true_eq, validIBox] at hok
  rcases hok with ⟨⟨⟨hx_ord, hxHi_le, hy_ord, hyHi_le, hz_ord⟩, _⟩, hstep⟩
  rcases hstep with ⟨hxLo_step, hxHi_step, hyLo_step, hyHi_step, hzLo_step, hzHi_step⟩
  rcases hu with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  have hxL_nn : (0 : ℝ) ≤ (b.xLo : ℝ) / 1000000 := by positivity
  have hxH_le : (b.xHi : ℝ) / 1000000 ≤ 1 / 2 := by
    have : (b.xHi : ℝ) ≤ 500000 := by exact_mod_cast hxHi_le
    linarith
  have hyL_nn : (0 : ℝ) ≤ (b.yLo : ℝ) / 1000000 := by positivity
  have hyH_le : (b.yHi : ℝ) / 1000000 ≤ 1 := by
    have : (b.yHi : ℝ) ≤ 1000000 := by exact_mod_cast hyHi_le
    linarith
  have hzL_nn : (0 : ℝ) ≤ (b.zLo : ℝ) / 1000000 := by positivity
  have hx_nn : 0 ≤ u 0 := le_trans hxL_nn hx0
  have hx_le : u 0 ≤ 1 / 2 := le_trans hx1 hxH_le
  have hy_nn : 0 ≤ u 1 := le_trans hyL_nn hy0
  have hy_le : u 1 ≤ 1 := le_trans hy1 hyH_le
  have hz_nn : 0 ≤ u 2 := le_trans hzL_nn hz0
  have hx' := toppOp_fig2Params_zero u
  have hy' := toppOp_fig2Params_one u
  have hz' := toppOp_fig2Params_two u
  have h12yHi : 12 * b.yHi ≤ 17000000 := by omega
  have h12yLo : 12 * b.yLo ≤ 17000000 := by omega
  have h2xLo : 2 * b.xLo ≤ 1000000 := by omega
  have h2xHi : 2 * b.xHi ≤ 1000000 := by omega
  have hsqLo_le : (1000000 - 2 * b.xLo) * (1000000 - 2 * b.xLo) ≤ 4000000000000 := by
    have hle : 1000000 - 2 * b.xLo ≤ 1000000 := Nat.sub_le _ _
    exact le_trans (Nat.mul_le_mul hle hle) (by decide)
  have hsqHi_le : (1000000 - 2 * b.xHi) * (1000000 - 2 * b.xHi) ≤ 4000000000000 := by
    have hle : 1000000 - 2 * b.xHi ≤ 1000000 := Nat.sub_le _ _
    exact le_trans (Nat.mul_le_mul hle hle) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx']
    have hstep_r : (b'.xLo : ℝ) / 1000000 ≤
        1 / 10 + ((b.xLo : ℝ) / 1000000) * (17 / 20 - 3 / 5 * ((b.yHi : ℝ) / 1000000)) := by
      have hcast : (20000000 : ℝ) * b'.xLo ≤
          2000000000000 + (b.xLo : ℝ) * ((17000000 - 12 * b.yHi : ℕ) : ℝ) := by
        exact_mod_cast hxLo_step
      rw [Nat.cast_sub h12yHi] at hcast
      push_cast at hcast
      linarith [hcast]
    have h1 : 0 ≤ 17 / 20 - 3 / 5 * ((b.yHi : ℝ) / 1000000) := by linarith [hyH_le]
    have h2 : 17 / 20 - 3 / 5 * ((b.yHi : ℝ) / 1000000) ≤ 17 / 20 - 3 / 5 * u 1 := by
      linarith [hy1]
    have h3 : ((b.xLo : ℝ) / 1000000) * (17 / 20 - 3 / 5 * ((b.yHi : ℝ) / 1000000)) ≤
        u 0 * (17 / 20 - 3 / 5 * u 1) :=
      mul_le_mul hx0 h2 h1 hx_nn
    linarith [hstep_r, h3]
  · rw [hx']
    have hstep_r : 1 / 10 + ((b.xHi : ℝ) / 1000000) * (17 / 20 - 3 / 5 * ((b.yLo : ℝ) / 1000000)) ≤
        (b'.xHi : ℝ) / 1000000 := by
      have hcast : (2000000000000 : ℝ) + (b.xHi : ℝ) * ((17000000 - 12 * b.yLo : ℕ) : ℝ) ≤
          20000000 * b'.xHi := by exact_mod_cast hxHi_step
      rw [Nat.cast_sub h12yLo] at hcast
      push_cast at hcast
      linarith [hcast]
    have h1 : 0 ≤ 17 / 20 - 3 / 5 * u 1 := by linarith [hy_le]
    have h2 : 17 / 20 - 3 / 5 * u 1 ≤ 17 / 20 - 3 / 5 * ((b.yLo : ℝ) / 1000000) := by
      linarith [hy0]
    have h3 : u 0 * (17 / 20 - 3 / 5 * u 1) ≤
        ((b.xHi : ℝ) / 1000000) * (17 / 20 - 3 / 5 * ((b.yLo : ℝ) / 1000000)) :=
      mul_le_mul hx1 h2 h1 (le_trans hx_nn hx1)
    linarith [hstep_r, h3]
  · rw [hy']
    have hdenL : 0 < (1 / 5 : ℝ) + ((b.xLo : ℝ) / 1000000) ^ 2 := by positivity
    have hdenu : 0 < (1 / 5 : ℝ) + (u 0) ^ 2 := by positivity
    have hhillL : ((b.xLo : ℝ) / 1000000) ^ 2 / (1 / 5 + ((b.xLo : ℝ) / 1000000) ^ 2) ≤
        (u 0) ^ 2 / (1 / 5 + (u 0) ^ 2) := by
      rw [div_le_div_iff₀ hdenL hdenu]
      have hsq : ((b.xLo : ℝ) / 1000000) ^ 2 ≤ (u 0) ^ 2 := by
        simpa [sq] using mul_self_le_mul_self hxL_nn hx0
      nlinarith [hsq]
    have hhillL_nn : 0 ≤ ((b.xLo : ℝ) / 1000000) ^ 2 / (1 / 5 + ((b.xLo : ℝ) / 1000000) ^ 2) := by
      positivity
    have hmul : ((b.xLo : ℝ) / 1000000) ^ 2 / (1 / 5 + ((b.xLo : ℝ) / 1000000) ^ 2) *
          ((b.zLo : ℝ) / 1000000) ≤
        (u 0) ^ 2 / (1 / 5 + (u 0) ^ 2) * u 2 :=
      mul_le_mul hhillL hz0 hzL_nn (by positivity)
    have hcast : (10 : ℝ) * b'.yLo * (1000000000000 + 5 * b.xLo * b.xLo) ≤
        50 * b.xLo * b.xLo * b.zLo + 9 * b.yLo * (1000000000000 + 5 * b.xLo * b.xLo) := by
      exact_mod_cast hyLo_step
    have hstep_r := yLo_step_of_real (b.xLo : ℝ) (b.yLo : ℝ) (b.zLo : ℝ) (b'.yLo : ℝ) hcast
    linarith [hstep_r, hmul, hy0]
  · rw [hy']
    have hdenu : 0 < (1 / 5 : ℝ) + (u 0) ^ 2 := by positivity
    have hdenH : 0 < (1 / 5 : ℝ) + ((b.xHi : ℝ) / 1000000) ^ 2 := by positivity
    have hhillH : (u 0) ^ 2 / (1 / 5 + (u 0) ^ 2) ≤
        ((b.xHi : ℝ) / 1000000) ^ 2 / (1 / 5 + ((b.xHi : ℝ) / 1000000) ^ 2) := by
      rw [div_le_div_iff₀ hdenu hdenH]
      have hsq : (u 0) ^ 2 ≤ ((b.xHi : ℝ) / 1000000) ^ 2 := by
        simpa [sq] using mul_self_le_mul_self hx_nn hx1
      nlinarith [hsq]
    have hmul : (u 0) ^ 2 / (1 / 5 + (u 0) ^ 2) * u 2 ≤
        ((b.xHi : ℝ) / 1000000) ^ 2 / (1 / 5 + ((b.xHi : ℝ) / 1000000) ^ 2) *
          ((b.zHi : ℝ) / 1000000) :=
      mul_le_mul hhillH hz1 hz_nn (by positivity)
    have hcast : (50 : ℝ) * b.xHi * b.xHi * b.zHi +
        9 * b.yHi * (1000000000000 + 5 * b.xHi * b.xHi) ≤
        10 * b'.yHi * (1000000000000 + 5 * b.xHi * b.xHi) := by
      exact_mod_cast hyHi_step
    have hstep_r := yHi_step_of_real (b.xHi : ℝ) (b.yHi : ℝ) (b.zHi : ℝ) (b'.yHi : ℝ) hcast
    linarith [hstep_r, hmul, hy1]
  · rw [hz']
    obtain ⟨hfacL_nn, hfac_le⟩ := z_fac_mono hxL_nn hx0 hx_le
    have hmul : ((b.zLo : ℝ) / 1000000) * (1 - ((b.xLo : ℝ) / 1000000 - 1 / 2) ^ 2) ≤
        u 2 * (1 - (u 0 - 1 / 2) ^ 2) :=
      mul_le_mul hz0 hfac_le hfacL_nn hz_nn
    have hstep_r : (b'.zLo : ℝ) / 1000000 ≤
        ((b.zLo : ℝ) / 1000000) * (1 - ((b.xLo : ℝ) / 1000000 - 1 / 2) ^ 2) := by
      have hcast : (4000000000000 : ℝ) * b'.zLo ≤
          (b.zLo : ℝ) *
            (4000000000000 - (1000000 - 2 * (b.xLo : ℝ)) * (1000000 - 2 * (b.xLo : ℝ))) := by
        zify [hsqLo_le, h2xLo] at hzLo_step
        exact_mod_cast hzLo_step
      have h1 : ((b.zLo : ℝ) / 1000000) * (1 - ((b.xLo : ℝ) / 1000000 - 1 / 2) ^ 2) =
          (b.zLo : ℝ) *
            (4000000000000 - (1000000 - 2 * (b.xLo : ℝ)) * (1000000 - 2 * (b.xLo : ℝ))) /
            4000000000000000000 := by
        ring
      rw [h1, le_div_iff₀ (by positivity),
        show (b'.zLo : ℝ) / 1000000 * 4000000000000000000 = 4000000000000 * (b'.zLo : ℝ) by ring]
      exact hcast
    exact le_trans hstep_r hmul
  · rw [hz']
    obtain ⟨hfacu_nn, hfac_le⟩ := z_fac_mono hx_nn hx1 hxH_le
    have hmul : u 2 * (1 - (u 0 - 1 / 2) ^ 2) ≤
        ((b.zHi : ℝ) / 1000000) * (1 - ((b.xHi : ℝ) / 1000000 - 1 / 2) ^ 2) :=
      mul_le_mul hz1 hfac_le hfacu_nn (le_trans hz_nn hz1)
    have hstep_r : ((b.zHi : ℝ) / 1000000) * (1 - ((b.xHi : ℝ) / 1000000 - 1 / 2) ^ 2) ≤
        (b'.zHi : ℝ) / 1000000 := by
      have hcast :
          (b.zHi : ℝ) *
            (4000000000000 - (1000000 - 2 * (b.xHi : ℝ)) * (1000000 - 2 * (b.xHi : ℝ))) ≤
            4000000000000 * b'.zHi := by
        zify [hsqHi_le, h2xHi] at hzHi_step
        exact_mod_cast hzHi_step
      have h1 : ((b.zHi : ℝ) / 1000000) * (1 - ((b.xHi : ℝ) / 1000000 - 1 / 2) ^ 2) =
          (b.zHi : ℝ) *
            (4000000000000 - (1000000 - 2 * (b.xHi : ℝ)) * (1000000 - 2 * (b.xHi : ℝ))) /
            4000000000000000000 := by
        ring
      rw [h1, div_le_iff₀ (by positivity),
        show (b'.zHi : ℝ) / 1000000 * 4000000000000000000 = 4000000000000 * (b'.zHi : ℝ) by ring]
      exact hcast
    exact le_trans hmul hstep_r

private theorem memIBox_iterate_of_chain :
    ∀ (b₀ : IBox) (rest : List IBox) (u : Fin 3 → ℝ),
      checkIBoxChain (b₀ :: rest) = true → memIBox u b₀ →
      ∀ n (hn : n < (b₀ :: rest).length),
        memIBox ((toppOp fig2Params)^[n] u) ((b₀ :: rest)[n]'hn)
  | b₀, [], u, _, hu, n, hn => by
    have hn0 : n = 0 := Nat.lt_one_iff.mp hn
    subst hn0
    exact hu
  | b₀, b₁ :: rest, u, hchain, hu, n, hn => by
    simp only [checkIBoxChain, Bool.and_eq_true] at hchain
    cases n with
    | zero => exact hu
    | succ m =>
      rw [Function.iterate_succ_apply]
      have hmem₁ : memIBox (toppOp fig2Params u) b₁ :=
        memIBox_toppOp_of_stepIBoxOk hchain.1 hu
      exact memIBox_iterate_of_chain b₁ rest (toppOp fig2Params u) hchain.2 hmem₁ m
        (Nat.succ_lt_succ_iff.mp hn)

private def fig2Pt1Boxes : List IBox :=
  [ ⟨500000, 500000, 300000, 300000, 16000, 16000⟩
  , ⟨435000, 435000, 278888, 278889, 16000, 16000⟩
  , ⟨396959, 396961, 258777, 258779, 15932, 15933⟩
  , ⟨375780, 375783, 239920, 239923, 15762, 15764⟩
  , ⟨365318, 365321, 222451, 222455, 15518, 15521⟩
  , ⟨361760, 361764, 206416, 206422, 15236, 15240⟩
  , ⟨362690, 362696, 191800, 191808, 14944, 14949⟩ ]

private def fig2Pt2Boxes : List IBox :=
  [ ⟨500000, 500000, 180000, 180000, 16000, 16000⟩
  , ⟨471000, 471000, 170888, 170889, 16000, 16000⟩
  , ⟨452056, 452058, 162213, 162215, 15986, 15987⟩
  , ⟨440249, 440252, 154070, 154074, 15949, 15951⟩
  , ⟨433513, 433517, 146512, 146517, 15892, 15895⟩
  , ⟨430375, 430381, 139559, 139566, 15821, 15825⟩
  , ⟨429779, 429786, 133210, 133219, 15744, 15749⟩
  , ⟨430959, 430968, 127448, 127459, 15666, 15672⟩
  , ⟨433357, 433368, 122246, 122260, 15591, 15598⟩
  , ⟨436564, 436577, 117571, 117588, 15521, 15529⟩
  , ⟨440278, 440294, 113387, 113407, 15458, 15467⟩
  , ⟨444277, 444296, 109656, 109680, 15402, 15412⟩
  , ⟨448398, 448420, 106340, 106368, 15354, 15365⟩
  , ⟨452521, 452547, 103403, 103435, 15313, 15325⟩
  , ⟨456558, 456589, 100809, 100845, 15278, 15291⟩
  , ⟨460449, 460484, 98525, 98565, 15249, 15263⟩
  , ⟨464151, 464190, 96519, 96564, 15225, 15240⟩
  , ⟨467636, 467680, 94762, 94812, 15205, 15221⟩
  , ⟨470888, 470938, 93227, 93282, 15189, 15206⟩
  , ⟨473899, 473955, 91890, 91950, 15176, 15194⟩
  , ⟨476669, 476731, 90728, 90793, 15165, 15184⟩
  , ⟨479201, 479270, 89720, 89791, 15156, 15176⟩
  , ⟨481504, 481580, 88848, 88925, 15149, 15170⟩
  , ⟨483587, 483671, 88096, 88179, 15143, 15165⟩
  , ⟨485463, 485555, 87448, 87537, 15138, 15161⟩
  , ⟨487145, 487246, 86891, 86986, 15134, 15158⟩
  , ⟨488648, 488757, 86414, 86515, 15131, 15156⟩
  , ⟨489985, 490103, 86006, 86113, 15129, 15155⟩
  , ⟨491170, 491297, 85658, 85772, 15127, 15154⟩
  , ⟨492217, 492353, 85362, 85483, 15125, 15153⟩
  , ⟨493138, 493284, 85111, 85238, 15124, 15153⟩
  , ⟨493946, 494102, 84898, 85032, 15123, 15153⟩
  , ⟨494653, 494818, 84718, 84859, 15122, 15153⟩
  , ⟨495269, 495444, 84566, 84714, 15121, 15153⟩
  , ⟨495804, 495989, 84438, 84593, 15120, 15153⟩
  , ⟨496268, 496463, 84331, 84492, 15119, 15153⟩
  , ⟨496669, 496874, 84241, 84408, 15118, 15153⟩
  , ⟨497014, 497229, 84165, 84339, 15117, 15153⟩
  , ⟨497311, 497536, 84102, 84282, 15116, 15153⟩
  , ⟨497565, 497800, 84049, 84236, 15115, 15153⟩
  , ⟨497782, 498027, 84004, 84198, 15114, 15153⟩ ]

private theorem fig2Pt1Boxes_ok : checkIBoxChain fig2Pt1Boxes = true := by decide

private theorem fig2Pt2Boxes_ok : checkIBoxChain fig2Pt2Boxes = true := by decide

private theorem fig2Pt2Boxes_zLo_gt :
    fig2Pt2Boxes.all (fun b ↦ decide (15000 < b.zLo)) = true := by decide

private def InFig2Cone (u : Fin 3 → ℝ) : Prop :=
  0 < u 2 - 3 / 200 ∧
  u 2 - 3 / 200 ≤ 1 / 5000 ∧
  -20 * (u 2 - 3 / 200) ≤ u 0 - 1 / 2 ∧
  u 0 - 1 / 2 ≤ 0 ∧
  0 ≤ u 1 - 1 / 12 ∧
  u 1 - 1 / 12 ≤ 10 * (u 2 - 3 / 200)

private theorem toppOp_fig2Params_mapsTo_inFig2Cone :
    Set.MapsTo (toppOp fig2Params) { u | InFig2Cone u } { u | InFig2Cone u } := by
  intro u hu
  rcases hu with ⟨hdz_pos, hdz_le, hdx_lo, hdx_hi, hdy_lo, hdy_hi⟩
  set dx : ℝ := u 0 - 1 / 2
  set dy : ℝ := u 1 - 1 / 12
  set dz : ℝ := u 2 - 3 / 200
  have hz_le : u 2 ≤ 1 / 60 := by dsimp [dz] at hdz_le; linarith
  have hz_pos : 0 < u 2 := by dsimp [dz] at hdz_pos; linarith
  have hx_ge : 2 / 5 ≤ u 0 := by dsimp [dx, dz] at hdx_lo hdz_le; linarith
  have hx_le : u 0 ≤ 1 / 2 := by dsimp [dx] at hdx_hi; linarith
  have hy_le : u 1 ≤ 1 / 10 := by dsimp [dy, dz] at hdy_hi hdz_le; linarith
  have hdz' : (toppOp fig2Params u) 2 - 3 / 200 = dz - u 2 * dx ^ 2 := by
    rw [toppOp_fig2Params_two]; dsimp [dx, dz]; ring
  have hdx' : (toppOp fig2Params u) 0 - 1 / 2 =
      (4 / 5 - 3 / 5 * dy) * dx - 3 / 10 * dy := by
    rw [toppOp_fig2Params_zero]; dsimp [dx, dy]; ring
  have hdy' : (toppOp fig2Params u) 1 - 1 / 12 =
      9 / 10 * dy + 5 / 9 * dz + (4 * dx * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2))) * u 2 := by
    rw [toppOp_fig2Params_one]
    have hden : (1 / 5 : ℝ) + (u 0) ^ 2 ≠ 0 := by positivity
    dsimp [dx, dy, dz]
    field_simp
    ring
  have hquad_bound : u 2 * dx ^ 2 ≤ 1 / 100 * dz := by
    have hdx_abs : dx ^ 2 ≤ (20 * dz) ^ 2 := by nlinarith
    have hmul : u 2 * dx ^ 2 ≤ (19 / 1250) * (400 * dz ^ 2) := by
      have hz19 : u 2 ≤ 19 / 1250 := by dsimp [dz] at hdz_le; linarith
      nlinarith [sq_nonneg dx]
    nlinarith
  have hdz'_lo : 99 / 100 * dz ≤ (toppOp fig2Params u) 2 - 3 / 200 := by
    rw [hdz']; linarith
  have hdz'_hi : (toppOp fig2Params u) 2 - 3 / 200 ≤ dz := by
    rw [hdz']; nlinarith [sq_nonneg dx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hdx']
    have hdxdy : 0 ≤ -3 / 5 * dx * dy := by nlinarith
    have h1 : 4 / 5 * dx - 3 / 10 * dy ≤ (4 / 5 - 3 / 5 * dy) * dx - 3 / 10 * dy := by linarith
    have h2 : -19 * dz ≤ 4 / 5 * dx - 3 / 10 * dy := by linarith
    linarith
  · rw [hdx']
    have hdy_le' : dy ≤ 10 * dz := hdy_hi
    have hcoeff : 0 ≤ 4 / 5 - 3 / 5 * dy := by linarith
    have hdx_nonpos : dx ≤ 0 := hdx_hi
    have hdy_nonneg : 0 ≤ dy := hdy_lo
    nlinarith
  · rw [hdy']
    have hnegdx : 0 ≤ -dx := by dsimp [dx]; linarith [hdx_hi]
    have hden_ge : (9 / 25 : ℝ) ≤ 1 / 5 + (u 0) ^ 2 := by
      have hsq : (2 / 5 : ℝ) ^ 2 ≤ (u 0) ^ 2 := by
        simpa [sq] using mul_self_le_mul_self (by norm_num) hx_ge
      linarith
    have hden_pos : (0 : ℝ) < 9 * (1 / 5 + (u 0) ^ 2) := by positivity
    have hnum_le : 4 * (-dx) * (u 0 + 1 / 2) ≤ 4 * (20 * dz) := by
      have ha : 4 * (-dx) ≤ 4 * (20 * dz) := by linarith [hdx_lo]
      have hb : u 0 + 1 / 2 ≤ 1 := by linarith [hx_le]
      simpa using mul_le_mul ha hb (by linarith [hx_ge]) (by positivity)
    have hfrac_le : 4 * (-dx) * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) ≤
        4 * (20 * dz) / (9 * (9 / 25)) := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have hden_mul : 9 * (9 / 25 : ℝ) ≤ 9 * (1 / 5 + (u 0) ^ 2) := by linarith [hden_ge]
      exact mul_le_mul hnum_le hden_mul (by norm_num) (by positivity)
    have hfrac_le' : 4 * (-dx) * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) ≤ 25 * dz := by
      have hnum_eq : 4 * (20 * dz) / (9 * (9 / 25)) = 2000 / 81 * dz := by ring
      linarith [hfrac_le, hnum_eq, hdz_pos]
    have hfrac_nn : 0 ≤ 4 * (-dx) * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnegdx) (by linarith [hx_ge]))
        (le_of_lt hden_pos)
    have hterm_le : 4 * (-dx) * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) * u 2 ≤
        25 * dz * (1 / 60) :=
      mul_le_mul hfrac_le' hz_le (le_of_lt hz_pos) (by linarith [hdz_pos])
    have hterm_eq : -(4 * dx * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) * u 2) =
        4 * (-dx) * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) * u 2 := by ring
    have hcomb : 0 ≤ 5 / 9 * dz +
        4 * dx * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) * u 2 := by
      linarith [hterm_le, hterm_eq, hdz_pos]
    have hdy_nonneg : 0 ≤ dy := hdy_lo
    linarith [hdy_nonneg, hcomb]
  · rw [hdy']
    have hden_pos : (0 : ℝ) < 9 * (1 / 5 + (u 0) ^ 2) := by positivity
    have hterm_nonpos : 4 * dx * (u 0 + 1 / 2) / (9 * (1 / 5 + (u 0) ^ 2)) * u 2 ≤ 0 := by
      have hnum : 4 * dx * (u 0 + 1 / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hdx_hi]) (by linarith [hx_ge])
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden_pos))
        (le_of_lt hz_pos)
    have hdy_le' : dy ≤ 10 * dz := hdy_hi
    linarith [hterm_nonpos, hdy_le', hdz'_lo]

private theorem iterate_inFig2Cone {u₀ : Fin 3 → ℝ} (hu₀ : InFig2Cone u₀) (m : ℕ) :
    InFig2Cone ((toppOp fig2Params)^[m] u₀) := by
  induction m with
  | zero => exact hu₀
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact toppOp_fig2Params_mapsTo_inFig2Cone ih

/-- The first Figure 2 initial state $(0.5, 0.3, 0.016)$ lies in $\Omega_1$ for `fig2Params`. -/
theorem fig2_init₁_mem_invariantSubbox₁ :
    state (1 / 2) (3 / 10) (2 / 125) ∈ invariantSubbox₁ fig2Params := by
  simp only [mem_invariantSubbox₁_iff, mem_invariantBox_iff, state_zero, state_one, state_two]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (1 / 10 : ℝ) ≤ 1 / 2; norm_num
  · linarith [fig2Params_one_le_A]
  · norm_num
  · rw [fig2Params_B]; norm_num
  · norm_num
  · rw [fig2Params_C]; norm_num
  · rw [fig2Params_ratio]; norm_num

/-- The second Figure 2 initial state $(0.5, 0.18, 0.016)$ lies in $\Omega_1$ for `fig2Params`
(and outside $\Omega_2$, since $0.016 > 0.015 = z^*$). -/
theorem fig2_init₂_mem_invariantSubbox₁ :
    state (1 / 2) (9 / 50) (2 / 125) ∈ invariantSubbox₁ fig2Params := by
  simp only [mem_invariantSubbox₁_iff, mem_invariantBox_iff, state_zero, state_one, state_two]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (1 / 10 : ℝ) ≤ 1 / 2; norm_num
  · linarith [fig2Params_one_le_A]
  · norm_num
  · rw [fig2Params_B]; norm_num
  · norm_num
  · rw [fig2Params_C]; norm_num
  · rw [fig2Params_ratio]; norm_num

/-- Trajectory convergence to $(2 / 3, 0, 0)$ from $(0.5, 0.3, 0.016)$ under `fig2Params`
(Figure 2). -/
theorem fig2_traj₁_tendsto :
    Filter.Tendsto (fun n ↦ (toppOp fig2Params)^[n] (state (1 / 2) (3 / 10) (2 / 125)))
      Filter.atTop (nhds (state (2 / 3) 0 0)) := by
  set u₀ : Fin 3 → ℝ := state (1 / 2) (3 / 10) (2 / 125)
  have hu₀_mem : memIBox u₀ ⟨500000, 500000, 300000, 300000, 16000, 16000⟩ := by
    simp only [memIBox, u₀, state_zero, state_one, state_two]
    norm_num
  have hu₆_box := memIBox_iterate_of_chain
    ⟨500000, 500000, 300000, 300000, 16000, 16000⟩ fig2Pt1Boxes.tail u₀
    fig2Pt1Boxes_ok hu₀_mem 6 (by decide)
  have hu₆_sub₁ : (toppOp fig2Params)^[6] u₀ ∈ invariantSubbox₁ fig2Params := by
    have hmaps : Set.MapsTo (toppOp fig2Params)^[6]
        (invariantSubbox₁ fig2Params) (invariantSubbox₁ fig2Params) :=
      (toppOp_mapsTo_invariantSubbox₁ fig2Params fig2Params_isAdmissible).iterate 6
    exact hmaps fig2_init₁_mem_invariantSubbox₁
  have hu₆_z : ((toppOp fig2Params)^[6] u₀) 2 < fig2Params.zStar := by
    have hz_hi : ((toppOp fig2Params)^[6] u₀) 2 ≤ (14949 : ℝ) / 1000000 := hu₆_box.2.2.2.2.2
    rw [fig2Params_zStar]
    linarith
  have hu₆_sub₂ : (toppOp fig2Params)^[6] u₀ ∈ invariantSubbox₂ fig2Params :=
    ⟨hu₆_sub₁, hu₆_z⟩
  have hconv := tendsto_iterate_of_eq_case₂ fig2Params fig2Params_isAdmissible
    fig2Params_hasTwoFixedPoints hu₆_sub₂
  rw [fig2Params_ratio] at hconv
  have hshift :
      Filter.Tendsto (fun m ↦ (toppOp fig2Params)^[m + 6] u₀) Filter.atTop
        (nhds (state (2 / 3) 0 0)) := by
    simpa [Function.iterate_add_apply] using hconv
  exact (Filter.tendsto_add_atTop_iff_nat 6).mp hshift

/-- Trajectory convergence to $(1 / 2, 1 / 12, 3 / 200)$ from $(0.5, 0.18, 0.016)$ under
`fig2Params` (Figure 2). -/
theorem fig2_traj₂_tendsto :
    Filter.Tendsto (fun n ↦ (toppOp fig2Params)^[n] (state (1 / 2) (9 / 50) (2 / 125)))
      Filter.atTop (nhds (state (1 / 2) (1 / 12) (3 / 200))) := by
  set u₀ : Fin 3 → ℝ := state (1 / 2) (9 / 50) (2 / 125)
  have hu₀_mem : memIBox u₀ ⟨500000, 500000, 180000, 180000, 16000, 16000⟩ := by
    simp only [memIBox, u₀, state_zero, state_one, state_two]
    norm_num
  have hu_chain := memIBox_iterate_of_chain
    ⟨500000, 500000, 180000, 180000, 16000, 16000⟩ fig2Pt2Boxes.tail u₀
    fig2Pt2Boxes_ok hu₀_mem
  have hu₄₀_box := hu_chain 40 (by decide)
  have hu₄₀_cone : InFig2Cone ((toppOp fig2Params)^[40] u₀) := by
    have hbox : (497782 : ℝ) / 1000000 ≤ ((toppOp fig2Params)^[40] u₀) 0 ∧
        ((toppOp fig2Params)^[40] u₀) 0 ≤ 498027 / 1000000 ∧
        (84004 : ℝ) / 1000000 ≤ ((toppOp fig2Params)^[40] u₀) 1 ∧
        ((toppOp fig2Params)^[40] u₀) 1 ≤ 84198 / 1000000 ∧
        (15114 : ℝ) / 1000000 ≤ ((toppOp fig2Params)^[40] u₀) 2 ∧
        ((toppOp fig2Params)^[40] u₀) 2 ≤ 15153 / 1000000 := hu₄₀_box
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hz_gt : ∀ n : ℕ, fig2Params.zStar < trajZ fig2Params u₀ n := by
    intro n
    rw [fig2Params_zStar]
    by_cases hn : n ≤ 40
    · have hn_lt : n < fig2Pt2Boxes.length := by
        have hlen : fig2Pt2Boxes.length = 41 := by decide
        omega
      have hmem := hu_chain n hn_lt
      have hall := List.all_eq_true.mp fig2Pt2Boxes_zLo_gt
      have hzLo_gt : 15000 < (fig2Pt2Boxes[n]'hn_lt).zLo := by
        have := hall (fig2Pt2Boxes[n]'hn_lt) (List.getElem_mem hn_lt)
        exact decide_eq_true_eq.mp this
      have hzLo_r : (3 / 200 : ℝ) < ((fig2Pt2Boxes[n]'hn_lt).zLo : ℝ) / 1000000 := by
        have : (15001 : ℝ) ≤ ((fig2Pt2Boxes[n]'hn_lt).zLo : ℝ) := by exact_mod_cast hzLo_gt
        linarith
      exact lt_of_lt_of_le hzLo_r hmem.2.2.2.2.1
    · have hm : 40 ≤ n := Nat.le_of_not_ge hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hcone := iterate_inFig2Cone hu₄₀_cone m
      have heq : trajZ fig2Params u₀ (m + 40) =
          ((toppOp fig2Params)^[m] ((toppOp fig2Params)^[40] u₀)) 2 := by
        simp [trajZ, Function.iterate_add_apply]
      rw [heq]
      linarith [hcone.1]
  have hu₀_diff : u₀ ∈ invariantSubbox₁ fig2Params \ invariantSubbox₂ fig2Params := by
    refine ⟨fig2_init₂_mem_invariantSubbox₁, ?_⟩
    intro h2
    have hz_lt := h2.2
    rw [fig2Params_zStar] at hz_lt
    have hz_val : u₀ 2 = 2 / 125 := by simp [u₀]
    linarith
  have hconv := tendsto_iterate_of_eq_case₃ fig2Params fig2Params_isAdmissible
    fig2Params_hasTwoFixedPoints hu₀_diff hz_gt
  rwa [fig2Params_xStar, fig2Params_yStar, fig2Params_zStar] at hconv

end Papers.arxiv_2405_00323

end
