module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.Defs

/-!
# Virtual Queues and Lyapunov Drift Definitions (`arXiv:2401.07170v1`)

This module defines the auxiliary parameter bounds $\gamma_{\min}, \gamma_{\max}$, interval
projection $[z]_{\mathrm{lo}}^{\mathrm{hi}}$, virtual queues $Q[k]$ and $J[k]$
(`\eqref{eq:q-update}`–`\eqref{eq:j-update}`), threshold indicator $1_i[k]$ (`\eqref{eq:one-i}`),
Lyapunov function $L[k]$, and one-step Lyapunov drift $\Delta[k]$ of Section III of
`arXiv:2401.07170v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.gammaMin`, `Papers.arxiv_2401_07170.gammaMax`,
  `Papers.arxiv_2401_07170.projInterval`: interval bounds and projection
  $[z]_{\mathrm{lo}}^{\mathrm{hi}}$.
* `Papers.arxiv_2401_07170.virtualQueueQ`, `Papers.arxiv_2401_07170.virtualQueueJ`,
  `Papers.arxiv_2401_07170.queueIndicator`, `Papers.arxiv_2401_07170.lyapunovL`,
  `Papers.arxiv_2401_07170.lyapunovDrift`, `Papers.arxiv_2401_07170.driftConstB`: virtual
  queues `\eqref{eq:q-update}`–`\eqref{eq:j-update}`, threshold indicator `\eqref{eq:one-i}`, and
  Lyapunov drift.

## Source correspondence

* Section III-A, III-C, and III-D of `adaptive-renewals-v11.tex` (`arXiv:2401.07170v1`), equations
  `\eqref{eq:gamma-min}`–`\eqref{eq:one-i}` and `\eqref{eq:Delta}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-- Minimum auxiliary parameter $\gamma_{\min} = 1 / t_{\max}$ (`\eqref{eq:gamma-min}`). -/
def gammaMin (tMax : ℝ) : ℝ := 1 / tMax

/-- Maximum auxiliary parameter $\gamma_{\max} = 1 / t_{\min}$ (`\eqref{eq:gamma-max}`). -/
def gammaMax (tMin : ℝ) : ℝ := 1 / tMin

@[simp]
theorem gammaMin_def (tMax : ℝ) : gammaMin tMax = 1 / tMax := by rfl

@[simp]
theorem gammaMax_def (tMin : ℝ) : gammaMax tMin = 1 / tMin := by rfl

theorem gammaMin_pos {tMax : ℝ} (htMax : 0 < tMax) : 0 < gammaMin tMax :=
  one_div_pos.mpr htMax

theorem gammaMax_pos {tMin : ℝ} (htMin : 0 < tMin) : 0 < gammaMax tMin :=
  one_div_pos.mpr htMin

theorem gammaMin_le_gammaMax {tMin tMax : ℝ} (htMin : 0 < tMin) (hle : tMin ≤ tMax) :
    gammaMin tMax ≤ gammaMax tMin :=
  one_div_le_one_div_of_le htMin hle

/-- Projection $[z]_{\mathrm{lo}}^{\mathrm{hi}} = \max(\mathrm{lo}, \min(\mathrm{hi}, z))$ of a
real number $z$ onto $[\mathrm{lo}, \mathrm{hi}]$ (Section III-C). -/
def projInterval (lo hi z : ℝ) : ℝ :=
  max lo (min hi z)

theorem projInterval_def (lo hi z : ℝ) : projInterval lo hi z = max lo (min hi z) := by rfl

@[simp]
theorem projInterval_eq_projIcc {lo hi : ℝ} (h : lo ≤ hi) (z : ℝ) :
    projInterval lo hi z = (Set.projIcc lo hi h z : ℝ) := by rfl

theorem continuous_projInterval (lo hi : ℝ) : Continuous (projInterval lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem projInterval_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (z : ℝ) :
    projInterval lo hi z ∈ Set.Icc lo hi :=
  (Set.projIcc lo hi h z).2

theorem projInterval_eq_self {lo hi z : ℝ} (hz : z ∈ Set.Icc lo hi) :
    projInterval lo hi z = z := by
  simp [projInterval, min_eq_right hz.2, max_eq_right hz.1]

theorem projInterval_mono {lo hi z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    projInterval lo hi z₁ ≤ projInterval lo hi z₂ :=
  max_le_max_left lo (min_le_min_left hi hz)

theorem abs_projInterval_sub_projInterval_le {lo hi : ℝ} (h : lo ≤ hi) (x y : ℝ) :
    |projInterval lo hi x - projInterval lo hi y| ≤ |x - y| := by
  simpa [projInterval_eq_projIcc h] using Set.abs_projIcc_sub_projIcc (h := h) (c := x) (d := y)

theorem sq_projInterval_zero_le {hi : ℝ} (hhi : 0 ≤ hi) (z : ℝ) :
    (projInterval 0 hi z) ^ 2 ≤ z ^ 2 := by
  rw [projInterval_def]
  rcases le_total z 0 with hz0 | hz0
  · have hmin : min hi z = z := min_eq_right (hz0.trans hhi)
    rw [hmin, max_eq_left hz0]
    nlinarith
  · rcases le_total hi z with hhiz | hzhi
    · rw [min_eq_left hhiz, max_eq_right hhi]
      nlinarith
    · rw [min_eq_right hzhi, max_eq_right hz0]

/-- Auxiliary 0-based recursion for the virtual queue $Q[k]$ (`\eqref{eq:q-update}`). -/
private def virtualQueueQAux {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | t + 1 =>
    WithLp.toLp 2 fun i : Fin n ↦
      projInterval 0 (q i * v) (virtualQueueQAux v q dec t i + vecPen (dec (t + 1)) i)

/-- Virtual queue process $Q[k] \in \mathbb{R}^n$ with $Q[1] = 0$ and update
$Q_i[k+1] = [Q_i[k] + Y_i[k]]_0^{q_i v}$ for all $k \ge 1$ (`\eqref{eq:q-update}`). -/
def virtualQueueQ {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  virtualQueueQAux v q dec (k - 1)

@[simp]
theorem virtualQueueQ_zero {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) :
    virtualQueueQ v q dec 0 = 0 := by rfl

@[simp]
theorem virtualQueueQ_one {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) :
    virtualQueueQ v q dec 1 = 0 := by rfl

theorem virtualQueueQ_succ {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) {k : ℕ} (hk : 1 ≤ k) :
    virtualQueueQ v q dec (k + 1) =
      WithLp.toLp 2 fun i : Fin n ↦
        projInterval 0 (q i * v) (virtualQueueQ v q dec k i + vecPen (dec k) i) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [virtualQueueQ, virtualQueueQAux, add_comm 1 t]

@[simp]
theorem virtualQueueQ_succ_apply {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    virtualQueueQ v q dec (k + 1) i =
      projInterval 0 (q i * v) (virtualQueueQ v q dec k i + vecPen (dec k) i) := by
  rw [virtualQueueQ_succ v q dec hk]

theorem virtualQueueQ_mem_Icc {n : ℕ} {v : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) {i : Fin n} (hqi : 0 ≤ q i * v) (k : ℕ) :
    virtualQueueQ v q dec k i ∈ Set.Icc 0 (q i * v) := by
  suffices ∀ t : ℕ, virtualQueueQAux v q dec t i ∈ Set.Icc 0 (q i * v) from this (k - 1)
  intro t
  induction t with
  | zero => exact ⟨le_rfl, hqi⟩
  | succ t _ => exact projInterval_mem_Icc hqi _

theorem norm_virtualQueueQ_le {n : ℕ} {v : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i)
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (k : ℕ) :
    ‖virtualQueueQ v q dec k‖ ≤ v * ‖q‖ := by
  have hsq : ‖virtualQueueQ v q dec k‖ ^ 2 ≤ (v * ‖q‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmem := virtualQueueQ_mem_Icc dec (mul_nonneg (hq i) hv) k
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hmem.1, hmem.2, hq i]
  exact le_of_sq_le_sq hsq (mul_nonneg hv (norm_nonneg q))

/-- Auxiliary 0-based recursion for the virtual queue $J[k]$ (`\eqref{eq:j-update}`). -/
private def virtualQueueJAux {n : ℕ}
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (virtualQueueJAux dec γ t + vecDur (dec (t + 1)) - 1 / γ (t + 1)) 0

/-- Virtual queue process $J[k] \in \mathbb{R}$ with $J[1] = 0$ and update
$J[k+1] = [J[k] + T[k] - 1 / \gamma[k]]_0^\infty$ for all $k \ge 1$ (`\eqref{eq:j-update}`). -/
def virtualQueueJ {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  virtualQueueJAux dec γ (k - 1)

@[simp]
theorem virtualQueueJ_zero {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ) :
    virtualQueueJ dec γ 0 = 0 := by rfl

@[simp]
theorem virtualQueueJ_one {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ) :
    virtualQueueJ dec γ 1 = 0 := by rfl

@[simp]
theorem virtualQueueJ_succ {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    virtualQueueJ dec γ (k + 1) =
      max (virtualQueueJ dec γ k + vecDur (dec k) - 1 / γ k) 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [virtualQueueJ, virtualQueueJAux, add_comm 1 t]

theorem virtualQueueJ_nonneg {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ)
    (k : ℕ) :
    0 ≤ virtualQueueJ dec γ k := by
  suffices ∀ t : ℕ, 0 ≤ virtualQueueJAux dec γ t from this (k - 1)
  intro t
  induction t with
  | zero => exact le_rfl
  | succ _ _ => exact le_max_right _ 0

theorem sub_le_virtualQueueJ_succ_sub {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
    (γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    vecDur (dec k) - 1 / γ k ≤ virtualQueueJ dec γ (k + 1) - virtualQueueJ dec γ k := by
  rw [virtualQueueJ_succ dec γ hk]
  linarith [le_max_left (virtualQueueJ dec γ k + vecDur (dec k) - 1 / γ k) 0]

/-- Threshold indicator $1_i[k] = \mathbf{1}\{Q_i[k] > q_i v - y_{i,\max}\}$
(`\eqref{eq:one-i}`). -/
def queueIndicator {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n)) (yMax : Fin n → ℝ)
    (Q : ℕ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℕ) : ℝ :=
  if Q k i > q i * v - yMax i then 1 else 0

theorem queueIndicator_def {n : ℕ} (v : ℝ) (q : EuclideanSpace ℝ (Fin n)) (yMax : Fin n → ℝ)
    (Q : ℕ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℕ) :
    queueIndicator v q yMax Q i k = if Q k i > q i * v - yMax i then 1 else 0 := by rfl

/-- Lyapunov function $L[k] = \frac{1}{2} J[k]^2 + \frac{1}{2} \|Q[k]\|^2$ (Section III-D). -/
def lyapunovL {n : ℕ} (Q : ℕ → EuclideanSpace ℝ (Fin n)) (J : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * (J k) ^ 2 + (1 / 2) * ‖Q k‖ ^ 2

theorem lyapunovL_def {n : ℕ} (Q : ℕ → EuclideanSpace ℝ (Fin n)) (J : ℕ → ℝ) (k : ℕ) :
    lyapunovL Q J k = (1 / 2) * (J k) ^ 2 + (1 / 2) * ‖Q k‖ ^ 2 := by rfl

theorem lyapunovL_nonneg {n : ℕ} (Q : ℕ → EuclideanSpace ℝ (Fin n)) (J : ℕ → ℝ) (k : ℕ) :
    0 ≤ lyapunovL Q J k := by
  rw [lyapunovL_def]
  positivity

/-- One-step Lyapunov drift $\Delta[k] = L[k+1] - L[k]$ (Section III-D). -/
def lyapunovDrift {n : ℕ} (Q : ℕ → EuclideanSpace ℝ (Fin n)) (J : ℕ → ℝ) (k : ℕ) : ℝ :=
  lyapunovL Q J (k + 1) - lyapunovL Q J k

theorem lyapunovDrift_def {n : ℕ} (Q : ℕ → EuclideanSpace ℝ (Fin n)) (J : ℕ → ℝ) (k : ℕ) :
    lyapunovDrift Q J k = lyapunovL Q J (k + 1) - lyapunovL Q J k := by rfl

/-- Constant $b = \frac{1}{2}\bigl(c^2 + (t_{\max} - t_{\min})^2\bigr)$ in `\eqref{eq:Delta}`. -/
def driftConstB (tMin tMax c : ℝ) : ℝ :=
  (1 / 2) * (c ^ 2 + (tMax - tMin) ^ 2)

@[simp]
theorem driftConstB_def (tMin tMax c : ℝ) :
    driftConstB tMin tMax c = (1 / 2) * (c ^ 2 + (tMax - tMin) ^ 2) := by rfl

theorem driftConstB_nonneg (tMin tMax c : ℝ) : 0 ≤ driftConstB tMin tMax c := by
  rw [driftConstB_def]
  positivity

end

end Papers.arxiv_2401_07170
