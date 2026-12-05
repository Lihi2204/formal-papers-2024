module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.LowerBoundsCC

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Saddle-Point Core for Strongly-Convex-Strongly-Concave Lower Bounds

Closed-form spectral solution and zero-chain tail lower bounds for the strongly-convex-strongly-
concave (SCSC) bidiagonal quadratic minimax game
$$f(x, y) = c \langle x, A y \rangle + \frac{\mu}{2}\|x\|^2 - \frac{\mu}{2}\|y\|^2
  + b_0 \langle e_0, y \rangle,$$
where $A$ is upper bidiagonal (`upperBidiagMul`), $c, \mu, b_0 > 0$, $\alpha = \mu^2 / c^2$, and
$q(\alpha) = \frac{2 + \alpha - \sqrt{\alpha^2 + 4\alpha}}{2} \in (0, 1)$:

- `Papers.arxiv_2405_16126.tridiagDecayRate`, `Papers.arxiv_2405_16126.tridiagDecayRate_quad`,
  `Papers.arxiv_2405_16126.exp_neg_le_tridiagDecayRate`: characteristic root $q(\alpha) \in
  (0, 1)$ and elementary logarithmic/exponential lower bounds.
- `Papers.arxiv_2405_16126.tridiagSaddleY`, `Papers.arxiv_2405_16126.tridiagSaddleX`,
  `Papers.arxiv_2405_16126.tridiagSaddleY_solves_system`: exact closed-form stationary saddle
  point $(x^*, y^*)$ solving $(A^\top A + \alpha I) y^* = r e_0$.
- `Papers.arxiv_2405_16126.tridiagSaddleY_zeroChain_dist_sq_ge`: exact first-principles tail
  squared-norm lower bound $\|\hat{y} - y^*\|^2 \ge \frac{1}{8} q^{2M} \|y^*\|^2$ for every
  $\hat{y} \in \mathcal{F}_M$ (supporting Lemmas `\label{lem:lower-scsc-001}` and
  `\label{lem:lowerboundG2modified}` in `Papers.arxiv_2405_16126.LowerBoundsSCSCComm` and
  `Papers.arxiv_2405_16126.LowerBoundsSCSCRounds`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Appendix F (`\label{lem:lower-scsc-001}`, lines 1754–1799).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Note 7) for documented notes
on Appendix F.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Exact Closed-Form Solution of the Bidiagonal SCSC Saddle-Point System -/

section TridiagonalSaddle

/-- Characteristic decay root $q(\alpha) := \frac{2 + \alpha - \sqrt{\alpha^2 + 4\alpha}}{2}$
for $\alpha > 0$, solving $q + q^{-1} = 2 + \alpha$. -/
noncomputable def tridiagDecayRate (α : ℝ) : ℝ :=
  (2 + α - Real.sqrt (α ^ 2 + 4 * α)) / 2

/-- Definitional unfolding of `tridiagDecayRate`. -/
theorem tridiagDecayRate_def (α : ℝ) :
    tridiagDecayRate α = (2 + α - Real.sqrt (α ^ 2 + 4 * α)) / 2 := rfl

/-- For $\alpha > 0$, `tridiagDecayRate α` lies strictly in $(0, 1)$. -/
theorem tridiagDecayRate_mem_Ioo {α : ℝ} (hα : 0 < α) :
    0 < tridiagDecayRate α ∧ tridiagDecayRate α < 1 := by
  rw [tridiagDecayRate_def]
  have hrad : 0 ≤ α ^ 2 + 4 * α := by positivity
  have hlt1 : Real.sqrt (α ^ 2 + 4 * α) < 2 + α := by
    have hsq : α ^ 2 + 4 * α < (2 + α) ^ 2 := by nlinarith
    have h1 : Real.sqrt (α ^ 2 + 4 * α) < Real.sqrt ((2 + α) ^ 2) :=
      Real.sqrt_lt_sqrt hrad hsq
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hgt : α < Real.sqrt (α ^ 2 + 4 * α) := by
    have hsq : α ^ 2 < α ^ 2 + 4 * α := by linarith
    have h1 : Real.sqrt (α ^ 2) < Real.sqrt (α ^ 2 + 4 * α) :=
      Real.sqrt_lt_sqrt (sq_nonneg α) hsq
    rwa [Real.sqrt_sq hα.le] at h1
  exact ⟨by linarith, by linarith⟩

/-- Characteristic quadratic equation $q^2 - (2 + \alpha) q + 1 = 0$ for `q = tridiagDecayRate α`.
-/
theorem tridiagDecayRate_quad {α : ℝ} (hα : 0 < α) :
    tridiagDecayRate α ^ 2 - (2 + α) * tridiagDecayRate α + 1 = 0 := by
  rw [tridiagDecayRate_def]
  have hsq : Real.sqrt (α ^ 2 + 4 * α) ^ 2 = α ^ 2 + 4 * α :=
    Real.sq_sqrt (by positivity)
  have hexp :
      ((2 + α - Real.sqrt (α ^ 2 + 4 * α)) / 2) ^ 2 -
        (2 + α) * ((2 + α - Real.sqrt (α ^ 2 + 4 * α)) / 2) + 1 =
      (Real.sqrt (α ^ 2 + 4 * α) ^ 2 - (α ^ 2 + 4 * α)) / 4 := by ring
  rw [hexp, hsq]
  ring

/-- Upper bound on $1 / q(\alpha)$:
$$q(\alpha)^{-1} = \frac{2 + \alpha + \sqrt{\alpha^2 + 4\alpha}}{2}
  \le 1 + \alpha + \sqrt{\alpha}.$$ -/
theorem inv_tridiagDecayRate_eq {α : ℝ} (hα : 0 < α) :
    (tridiagDecayRate α)⁻¹ = (2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2 := by
  have hq : tridiagDecayRate α ≠ 0 := (tridiagDecayRate_mem_Ioo hα).1.ne'
  have hquad := tridiagDecayRate_quad hα
  have hprod : tridiagDecayRate α * ((2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2) = 1 := by
    rw [tridiagDecayRate_def]
    have hsq : Real.sqrt (α ^ 2 + 4 * α) ^ 2 = α ^ 2 + 4 * α := Real.sq_sqrt (by positivity)
    have hcalc : ((2 + α - Real.sqrt (α ^ 2 + 4 * α)) / 2) *
        ((2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2) =
        ((2 + α) ^ 2 - Real.sqrt (α ^ 2 + 4 * α) ^ 2) / 4 := by ring
    rw [hcalc, hsq]
    ring
  exact inv_eq_of_mul_eq_one_right hprod

/-- Elementary logarithmic bound on $1 / q(\alpha)$: for all $\alpha > 0$,
$$\log(q(\alpha)^{-1}) \le \alpha + \sqrt{\alpha}.$$ -/
theorem log_inv_tridiagDecayRate_le {α : ℝ} (hα : 0 < α) :
    Real.log (tridiagDecayRate α)⁻¹ ≤ α + Real.sqrt α := by
  rw [inv_tridiagDecayRate_eq hα]
  have hrad_le : Real.sqrt (α ^ 2 + 4 * α) ≤ α + 2 * Real.sqrt α := by
    have hsq : α ^ 2 + 4 * α ≤ (α + 2 * Real.sqrt α) ^ 2 := by
      have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have hnn : 0 ≤ 4 * α * Real.sqrt α := by positivity
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hinv_le : (2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2 ≤ 1 + (α + Real.sqrt α) := by
    linarith
  have hpos : 0 < (2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2 := by positivity
  calc Real.log ((2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2)
      ≤ Real.log (1 + (α + Real.sqrt α)) :=
        Real.log_le_log hpos hinv_le
    _ ≤ α + Real.sqrt α := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (α + Real.sqrt α))
        linarith

/-- Lower bound on $q(\alpha)$ in exponential form:
$\exp(-(\alpha + \sqrt{\alpha})) \le q(\alpha)$. -/
theorem exp_neg_le_tridiagDecayRate {α : ℝ} (hα : 0 < α) :
    Real.exp (-(α + Real.sqrt α)) ≤ tridiagDecayRate α := by
  have hq_pos : 0 < tridiagDecayRate α := (tridiagDecayRate_mem_Ioo hα).1
  have hlog := log_inv_tridiagDecayRate_le hα
  rw [Real.log_inv] at hlog
  have h1 : -(α + Real.sqrt α) ≤ Real.log (tridiagDecayRate α) := by linarith
  calc Real.exp (-(α + Real.sqrt α))
      ≤ Real.exp (Real.log (tridiagDecayRate α)) := Real.exp_le_exp.mpr h1
    _ = tridiagDecayRate α := Real.exp_log hq_pos

/-- Exact closed-form $y^* \in \mathbb{R}^d$ solving $(A^\top A + \alpha I) y^* = r e_0$:
$$y_j^* = \frac{r}{(1 - q)(1 + q^{2d + 1})} \bigl(q^{j + 1} - q^{2d + 1 - j}\bigr)$$
for $j \in \mathrm{Fin}\ d$, where $q = \mathrm{tridiagDecayRate}\ \alpha$. -/
noncomputable def tridiagSaddleY (d : ℕ) (α r : ℝ) : Vec d :=
  let q := tridiagDecayRate α
  let coeff := r / ((1 - q) * (1 + q ^ (2 * d + 1)))
  WithLp.toLp 2 fun j : Fin d ↦ coeff * (q ^ (j.val + 1) - q ^ (2 * d + 1 - j.val))

/-- Exact closed-form $x^* := -(c / \mu) A y^* \in \mathbb{R}^d$. -/
noncomputable def tridiagSaddleX (d : ℕ) (c μ b₀ : ℝ) : Vec d :=
  (-(c / μ)) • upperBidiagMul (tridiagSaddleY d (μ ^ 2 / c ^ 2) (μ * b₀ / c ^ 2))

/-- Exact coordinate identity $(A^\top A y^* + \alpha y^*)_j = r \cdot \mathbf{1}_{j=0}$
for `yStar = tridiagSaddleY d α r` (proving stationarity $\nabla_y f(x^*, y^*) = 0$ of the
SCSC bidiagonal quadratic minimax game). -/
theorem tridiagSaddleY_solves_system {d : ℕ} (hd : 0 < d) {α r : ℝ} (hα : 0 < α) :
    let yStar := tridiagSaddleY d α r
    lowerBidiagMul (upperBidiagMul yStar) + α • yStar = r • stdBasis0 d := by
  intro yStar
  set q := tridiagDecayRate α
  have hq0 : 0 < q := (tridiagDecayRate_mem_Ioo hα).1
  have hq1 : q < 1 := (tridiagDecayRate_mem_Ioo hα).2
  have hquad : q ^ 2 - (2 + α) * q + 1 = 0 := tridiagDecayRate_quad hα
  have hq_rec : ∀ m : ℕ, (2 + α) * q ^ (m + 1) = q ^ m + q ^ (m + 2) := by
    intro m
    have h := congrArg (q ^ m * ·) hquad
    simp only [mul_zero] at h
    have e1 : q ^ m * q ^ 2 = q ^ (m + 2) := by rw [← pow_add]
    have e2 : q ^ m * q = q ^ (m + 1) := by rw [pow_succ]
    nlinarith
  have hden_ne : (1 - q) * (1 + q ^ (2 * d + 1)) ≠ 0 := by
    have h1 : 0 < 1 - q := by linarith
    have h2 : 0 < 1 + q ^ (2 * d + 1) := by positivity
    positivity
  set coeff := r / ((1 - q) * (1 + q ^ (2 * d + 1)))
  let v : ℕ → ℝ := fun k ↦ q ^ (k + 1) - q ^ (2 * d + 1 - k)
  have hy_coord : ∀ j : Fin d, yStar.ofLp j = coeff * v j.val := fun _ ↦ rfl
  apply WithLp.ofLp_injective 2
  ext j
  change (lowerBidiagMul (upperBidiagMul yStar)).ofLp j + α * yStar.ofLp j =
    r * (stdBasis0 d).ofLp j
  by_cases hj0 : j.val = 0
  · have hLHS : (lowerBidiagMul (upperBidiagMul yStar)).ofLp j = (upperBidiagMul yStar).ofLp j := by
      simp [lowerBidiagMul_apply, hj0]
    rw [hLHS, upperBidiagMul_apply]
    have hRHS : r * (stdBasis0 d).ofLp j = r := by
      simp [stdBasis0_apply, hj0]
    rw [hRHS]
    by_cases hd1 : j.val + 1 < d
    · simp only [hd1, ↓reduceDIte]
      simp only [hy_coord, hj0, zero_add]
      have h01 : (1 + α) * v 0 - v 1 = (1 - q) * (1 + q ^ (2 * d + 1)) := by
        simp only [v, zero_add, Nat.sub_zero, pow_one]
        have hsub : 2 * d + 1 - 1 = 2 * d := by omega
        have h11 : (1 : ℕ) + 1 = 2 := rfl
        rw [hsub, h11]
        have hr1 : (2 + α) * q = 1 + q ^ 2 := by nlinarith
        have hr2 : (2 + α) * q ^ (2 * d + 1) = q ^ (2 * d) + q ^ (2 * d + 2) :=
          hq_rec (2 * d)
        have hpow : q ^ (2 * d + 2) = q ^ (2 * d + 1) * q := by rw [pow_succ]
        nlinarith
      calc coeff * v 0 - coeff * v 1 + α * (coeff * v 0)
          = coeff * ((1 + α) * v 0 - v 1) := by ring
        _ = coeff * ((1 - q) * (1 + q ^ (2 * d + 1))) := by rw [h01]
        _ = r := div_mul_cancel₀ r hden_ne
    · have hd_eq1 : d = 1 := by omega
      simp only [hd1, ↓reduceDIte]
      simp only [hy_coord, hj0]
      have h0 : (1 + α) * v 0 = (1 - q) * (1 + q ^ (2 * d + 1)) := by
        simp only [v, hd_eq1, zero_add, Nat.sub_zero, pow_one]
        have h3 : 2 * 1 + 1 = 3 := rfl
        rw [h3]
        have hr1 : (2 + α) * q = 1 + q ^ 2 := by nlinarith
        have hr3 : (2 + α) * q ^ 3 = q ^ 2 + q ^ 4 := by
          simpa using hq_rec 2
        have hp4 : q ^ 4 = q ^ 3 * q := by rw [pow_succ]
        nlinarith
      calc coeff * v 0 + α * (coeff * v 0) = coeff * ((1 + α) * v 0) := by ring
        _ = coeff * ((1 - q) * (1 + q ^ (2 * d + 1))) := by rw [h0]
        _ = r := div_mul_cancel₀ r hden_ne
  · have hRHS : r * (stdBasis0 d).ofLp j = 0 := by simp [stdBasis0_apply, hj0]
    rw [hRHS]
    have hLHS : (lowerBidiagMul (upperBidiagMul yStar)).ofLp j =
        (upperBidiagMul yStar).ofLp j - (upperBidiagMul yStar).ofLp ⟨j.val - 1, by omega⟩ := by
      simp [lowerBidiagMul_apply, hj0]
    rw [hLHS, upperBidiagMul_apply, upperBidiagMul_apply]
    have hprev_lt : j.val - 1 + 1 < d := by omega
    have hprev_eq : (⟨j.val - 1 + 1, hprev_lt⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
    simp only [hprev_lt, ↓reduceDIte, hprev_eq]
    by_cases hnext : j.val + 1 < d
    · simp only [hnext, ↓reduceDIte, hy_coord]
      have hint : (2 + α) * v j.val - v (j.val - 1) - v (j.val + 1) = 0 := by
        simp only [v]
        set k := 2 * d + 1 - j.val - 1
        have e1 : j.val - 1 + 1 = j.val := by omega
        have e1' : j.val + 1 + 1 = j.val + 2 := by omega
        have e2 : 2 * d + 1 - (j.val - 1) = k + 2 := by omega
        have e3 : 2 * d + 1 - j.val = k + 1 := by omega
        have e4 : 2 * d + 1 - (j.val + 1) = k := by omega
        have hrA := hq_rec j.val
        have hrB := hq_rec k
        rw [e1, e1', e2, e3, e4]
        linarith
      calc coeff * v j.val - coeff * v (j.val + 1) -
            (coeff * v (j.val - 1) - coeff * v j.val) + α * (coeff * v j.val)
          = coeff * ((2 + α) * v j.val - v (j.val - 1) - v (j.val + 1)) := by ring
        _ = 0 := by rw [hint, mul_zero]
    · simp only [hnext, ↓reduceDIte, hy_coord]
      have hj_eq : j.val = d - 1 := by omega
      have hlast : (2 + α) * v j.val - v (j.val - 1) = 0 := by
        rw [hj_eq]
        simp only [v]
        have e1 : d - 1 + 1 = d := by omega
        have e2 : d - 1 - 1 + 1 = d - 1 := by omega
        have e3 : 2 * d + 1 - (d - 1) = d + 2 := by omega
        have e4 : 2 * d + 1 - (d - 1 - 1) = d + 3 := by omega
        rw [e1, e2, e3, e4]
        have hrA := hq_rec (d - 1)
        have hrB := hq_rec (d + 1)
        have ed1 : d - 1 + 1 = d := by omega
        have ed2 : d - 1 + 2 = d + 1 := by omega
        have ed3 : d + 1 + 1 = d + 2 := by omega
        have ed4 : d + 1 + 2 = d + 3 := by omega
        rw [ed1, ed2] at hrA
        rw [ed3, ed4] at hrB
        linarith
      calc coeff * v j.val - (coeff * v (j.val - 1) - coeff * v j.val) +
            α * (coeff * v j.val)
          = coeff * ((2 + α) * v j.val - v (j.val - 1)) := by ring
        _ = 0 := by rw [hlast, mul_zero]

/-- Coordinate evaluation of `tridiagSaddleY`. -/
@[simp, grind =]
theorem tridiagSaddleY_apply {d : ℕ} (α r : ℝ) (j : Fin d) :
    (tridiagSaddleY d α r).ofLp j =
      (r / ((1 - tridiagDecayRate α) * (1 + tridiagDecayRate α ^ (2 * d + 1)))) *
        (tridiagDecayRate α ^ (j.val + 1) - tridiagDecayRate α ^ (2 * d + 1 - j.val)) := rfl

/-- Exact stationarity of `(tridiagSaddleX d c μ b₀, tridiagSaddleY d (μ^2 / c^2) (μ * b₀ / c^2))`
for the SCSC bidiagonal quadratic minimax game
$f(x, y) = c \langle x, A y \rangle + \frac{\mu}{2}\|x\|^2 - \frac{\mu}{2}\|y\|^2 +
b_0 \langle e_0, y \rangle$: both $\nabla_x f(x^*, y^*) = c A y^* + \mu x^* = 0$ and
$-\nabla_y f(x^*, y^*) = -c A^\top x^* + \mu y^* - b_0 e_0 = 0$. -/
theorem tridiagSaddle_isStationary {d : ℕ} (hd : 0 < d) {c μ b₀ : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) :
    let xStar := tridiagSaddleX d c μ b₀
    let yStar := tridiagSaddleY d (μ ^ 2 / c ^ 2) (μ * b₀ / c ^ 2)
    c • upperBidiagMul yStar + μ • xStar = 0 ∧
      (-(c • lowerBidiagMul xStar) + μ • yStar - b₀ • stdBasis0 d) = 0 := by
  intro xStar yStar
  have hα : 0 < μ ^ 2 / c ^ 2 := by positivity
  have hx : c • upperBidiagMul yStar + μ • xStar = 0 := by
    simp only [xStar, tridiagSaddleX, smul_smul]
    have hcoeff : μ * -(c / μ) = -c := by field_simp [hμ.ne']
    rw [hcoeff, neg_smul, add_neg_cancel]
  refine ⟨hx, ?_⟩
  have hB_smul : ∀ (a : ℝ) (v : Vec d), lowerBidiagMul (a • v) = a • lowerBidiagMul v := by
    intro a v
    apply WithLp.ofLp_injective 2
    ext j
    simp only [lowerBidiagMul_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hsys := tridiagSaddleY_solves_system hd hα (r := μ * b₀ / c ^ 2)
  have hscale := congrArg ((c ^ 2 / μ) • ·) hsys
  simp only [smul_add, smul_smul] at hscale
  have hc1 : (c ^ 2 / μ) * (μ ^ 2 / c ^ 2) = μ := by field_simp [hc.ne', hμ.ne']
  have hc2 : (c ^ 2 / μ) * (μ * b₀ / c ^ 2) = b₀ := by field_simp [hc.ne', hμ.ne']
  rw [hc1, hc2] at hscale
  have hx_term : -(c • lowerBidiagMul xStar) =
      (c ^ 2 / μ) • lowerBidiagMul (upperBidiagMul yStar) := by
    simp only [xStar, tridiagSaddleX, hB_smul, smul_smul]
    rw [← neg_smul]
    congr 1
    field_simp [hμ.ne']
  rw [hx_term, hscale, sub_self]

/-- Non-vanishing of `tridiagSaddleY d α r` whenever $d \ge 1$, $\alpha > 0$, and $r \ne 0$:
in fact $y_0^* \ne 0$ and $\|y^*\| > 0$. -/
theorem tridiagSaddleY_norm_pos {d : ℕ} (hd : 0 < d) {α r : ℝ} (hα : 0 < α) (hr : r ≠ 0) :
    0 < ‖tridiagSaddleY d α r‖ := by
  set q := tridiagDecayRate α
  have hq0 : 0 < q := (tridiagDecayRate_mem_Ioo hα).1
  have hq1 : q < 1 := (tridiagDecayRate_mem_Ioo hα).2
  have hne : tridiagSaddleY d α r ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : Vec d ↦ v.ofLp ⟨0, hd⟩) h0
    simp only [tridiagSaddleY_apply, PiLp.zero_apply, zero_add, Nat.sub_zero] at hcoord
    have hden_ne : (1 - q) * (1 + q ^ (2 * d + 1)) ≠ 0 := by
      have h1 : 0 < 1 - q := by linarith
      have h2 : 0 < 1 + q ^ (2 * d + 1) := by positivity
      positivity
    have hdiff_pos : 0 < q ^ 1 - q ^ (2 * d + 1) := by
      have hlt : q ^ (2 * d + 1) < q ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
      linarith
    have hprod_ne : r / ((1 - q) * (1 + q ^ (2 * d + 1))) * (q ^ 1 - q ^ (2 * d + 1)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hr hden_ne) hdiff_pos.ne'
    exact hprod_ne hcoord
  exact norm_pos_iff.mpr hne

/-- Existence of a positive tail length $L_0 \ge 1$ with $q(\alpha)^{2 L_0} \le \tau$ for any
$\alpha > 0$ and $\tau > 0$. -/
theorem exists_tridiag_L0 {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ tridiagDecayRate α ^ (2 * L₀) ≤ τ := by
  set q := tridiagDecayRate α
  have hq0 : 0 < q := (tridiagDecayRate_mem_Ioo hα).1
  have hq1 : q < 1 := (tridiagDecayRate_mem_Ioo hα).2
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hτ hq2_lt
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have hpow_le : q ^ (2 * (N + 1)) ≤ (q ^ 2) ^ N := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  exact le_trans hpow_le hN.le

/-- **Tail Squared-Norm Lower Bound** (exact first-principles proof of Lemmas
`\label{lem:lower-scsc-001}` and `\label{lem:lowerboundG2modified}`):
for any $M \in \mathbb{N}$, $\alpha > 0$, $q = \mathrm{tridiagDecayRate}\ \alpha \in (0, 1)$,
and any dimension $d \ge M + 2 L_0$ with $L_0 \ge 1$ and $q^{2 L_0} \le 1/2$, every vector
$\hat{y} \in \mathcal{F}_M$ satisfies
$$\|\hat{y} - y^*\|^2 \ge \frac{1}{8} q^{2 M} \|y^*\|^2.$$ -/
theorem tridiagSaddleY_zeroChain_dist_sq_ge {d M L₀ : ℕ} {α r : ℝ}
    (hα : 0 < α) (hL₀ : 0 < L₀) (hd : M + 2 * L₀ ≤ d)
    (hqL : tridiagDecayRate α ^ (2 * L₀) ≤ 1 / 2)
    {yHat : Vec d} (hyHat : inZeroChain M yHat) :
    (1 / 8 : ℝ) * tridiagDecayRate α ^ (2 * M) * ‖tridiagSaddleY d α r‖ ^ 2 ≤
      ‖yHat - tridiagSaddleY d α r‖ ^ 2 := by
  set q := tridiagDecayRate α
  set yStar := tridiagSaddleY d α r
  have hq0 : 0 < q := (tridiagDecayRate_mem_Ioo hα).1
  have hq1 : q < 1 := (tridiagDecayRate_mem_Ioo hα).2
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hq2_sub_ne : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2_lt.ne
  have h1mq2_pos : 0 < 1 - q ^ 2 := by linarith
  set coeff := r / ((1 - q) * (1 + q ^ (2 * d + 1)))
  have hfactor : ∀ j : Fin d,
      yStar.ofLp j = coeff * (q ^ (j.val + 1) * (1 - q ^ (2 * (d - j.val)))) := by
    intro j
    rw [tridiagSaddleY_apply]
    have hexp : j.val + 1 + 2 * (d - j.val) = 2 * d + 1 - j.val := by omega
    conv_rhs => rw [mul_sub, mul_one, ← pow_add, hexp]
  have hnorm_ub : ‖yStar‖ ^ 2 ≤ coeff ^ 2 * q ^ 2 / (1 - q ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hterm_ub : ∀ j : Fin d, (yStar.ofLp j) ^ 2 ≤ coeff ^ 2 * q ^ 2 * (q ^ 2) ^ j.val := by
      intro j
      rw [hfactor j]
      have hsub_nn : 0 ≤ 1 - q ^ (2 * (d - j.val)) := by
        have hle1 : q ^ (2 * (d - j.val)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        linarith
      have hsub_le : 1 - q ^ (2 * (d - j.val)) ≤ 1 := by
        have hnn : 0 ≤ q ^ (2 * (d - j.val)) := pow_nonneg hq0.le _
        linarith
      have hsub_sq : (1 - q ^ (2 * (d - j.val))) ^ 2 ≤ 1 := by nlinarith
      have hpow_eq : (q ^ (j.val + 1)) ^ 2 = q ^ 2 * (q ^ 2) ^ j.val := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      calc (coeff * (q ^ (j.val + 1) * (1 - q ^ (2 * (d - j.val))))) ^ 2
          = coeff ^ 2 * (q ^ (j.val + 1)) ^ 2 * (1 - q ^ (2 * (d - j.val))) ^ 2 := by ring
        _ ≤ coeff ^ 2 * (q ^ (j.val + 1)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsub_sq (by positivity)
        _ = coeff ^ 2 * q ^ 2 * (q ^ 2) ^ j.val := by rw [mul_one, hpow_eq]; ring
    have hsum_ub : ∑ j : Fin d, (yStar.ofLp j) ^ 2 ≤
        coeff ^ 2 * q ^ 2 * ∑ k ∈ Finset.range d, (q ^ 2) ^ k := by
      calc ∑ j : Fin d, (yStar.ofLp j) ^ 2
          ≤ ∑ j : Fin d, coeff ^ 2 * q ^ 2 * (q ^ 2) ^ j.val :=
            Finset.sum_le_sum fun j _ ↦ hterm_ub j
        _ = coeff ^ 2 * q ^ 2 * ∑ j : Fin d, (q ^ 2) ^ j.val := by rw [Finset.mul_sum]
        _ = coeff ^ 2 * q ^ 2 * ∑ k ∈ Finset.range d, (q ^ 2) ^ k := by
            rw [Fin.sum_univ_eq_sum_range]
    have hgeom : ∑ k ∈ Finset.range d, (q ^ 2) ^ k ≤ 1 / (1 - q ^ 2) := by
      rw [geom_sum_eq hq2_lt.ne]
      have heq : ((q ^ 2) ^ d - 1) / (q ^ 2 - 1) = (1 - (q ^ 2) ^ d) / (1 - q ^ 2) := by
        field_simp [hq2_sub_ne, h1mq2_pos.ne']; ring
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ h1mq2_pos.le
      have : 0 ≤ (q ^ 2) ^ d := by positivity
      linarith
    calc ∑ j : Fin d, (yStar.ofLp j) ^ 2
        ≤ coeff ^ 2 * q ^ 2 * ∑ k ∈ Finset.range d, (q ^ 2) ^ k := hsum_ub
      _ ≤ coeff ^ 2 * q ^ 2 * (1 / (1 - q ^ 2)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = coeff ^ 2 * q ^ 2 / (1 - q ^ 2) := by ring
  have htail_le :
      ∑ k : Fin L₀,
        (yStar.ofLp ⟨M + k.val, by omega⟩) ^ 2 ≤ ‖yHat - yStar‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    let fIdx : Fin L₀ → Fin d := fun k ↦ ⟨M + k.val, by omega⟩
    have hinj : Function.Injective fIdx := by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [fIdx] at hv
      exact Fin.ext (by omega)
    have hsum_eq : ∑ k : Fin L₀, (yStar.ofLp ⟨M + k.val, by omega⟩) ^ 2 =
        ∑ j ∈ Finset.univ.image fIdx, (yHat.ofLp j - yStar.ofLp j) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (yStar.ofLp (fIdx k)) ^ 2 = (yHat.ofLp (fIdx k) - yStar.ofLp (fIdx k)) ^ 2
      rw [hyHat (fIdx k) (Nat.le_add_right M k.val), zero_sub, neg_sq]
    rw [hsum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hterm_lb : ∀ k : Fin L₀,
      (1 / 4 : ℝ) * coeff ^ 2 * q ^ 2 * q ^ (2 * M) * (q ^ 2) ^ k.val ≤
        (yStar.ofLp ⟨M + k.val, by omega⟩) ^ 2 := by
    intro k
    rw [hfactor ⟨M + k.val, by omega⟩]
    have hq_tail : q ^ (2 * (d - (M + k.val))) ≤ 1 / 2 :=
      le_trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hqL
    have h1m_ge : (1 / 2 : ℝ) ≤ 1 - q ^ (2 * (d - (M + k.val))) := by linarith
    have h1m_sq : (1 / 4 : ℝ) ≤ (1 - q ^ (2 * (d - (M + k.val)))) ^ 2 := by nlinarith
    have hpow_eq : (q ^ (M + k.val + 1)) ^ 2 = q ^ 2 * q ^ (2 * M) * (q ^ 2) ^ k.val := by
      rw [← pow_mul, ← pow_mul]
      have : (M + k.val + 1) * 2 = 2 + 2 * M + 2 * k.val := by ring
      rw [this, pow_add, pow_add]
    calc (1 / 4 : ℝ) * coeff ^ 2 * q ^ 2 * q ^ (2 * M) * (q ^ 2) ^ k.val
        = coeff ^ 2 * (q ^ (M + k.val + 1)) ^ 2 * (1 / 4 : ℝ) := by rw [hpow_eq]; ring
      _ ≤ coeff ^ 2 * (q ^ (M + k.val + 1)) ^ 2 * (1 - q ^ (2 * (d - (M + k.val)))) ^ 2 :=
          mul_le_mul_of_nonneg_left h1m_sq (by positivity)
      _ = (coeff * (q ^ (M + k.val + 1) * (1 - q ^ (2 * (d - (M + k.val)))))) ^ 2 := by ring
  have hgeom_lb : (1 / 2 : ℝ) / (1 - q ^ 2) ≤ ∑ k : Fin L₀, (q ^ 2) ^ k.val := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hq2_lt.ne]
    have heq : ((q ^ 2) ^ L₀ - 1) / (q ^ 2 - 1) = (1 - q ^ (2 * L₀)) / (1 - q ^ 2) := by
      rw [← pow_mul]
      field_simp [hq2_sub_ne, h1mq2_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) h1mq2_pos.le
  have hsum_lb : (1 / 8 : ℝ) * q ^ (2 * M) * (coeff ^ 2 * q ^ 2 / (1 - q ^ 2)) ≤
      ∑ k : Fin L₀, (yStar.ofLp ⟨M + k.val, by omega⟩) ^ 2 := by
    calc (1 / 8 : ℝ) * q ^ (2 * M) * (coeff ^ 2 * q ^ 2 / (1 - q ^ 2))
        = (1 / 4 : ℝ) * coeff ^ 2 * q ^ 2 * q ^ (2 * M) * ((1 / 2 : ℝ) / (1 - q ^ 2)) := by ring
      _ ≤ (1 / 4 : ℝ) * coeff ^ 2 * q ^ 2 * q ^ (2 * M) * ∑ k : Fin L₀, (q ^ 2) ^ k.val :=
          mul_le_mul_of_nonneg_left hgeom_lb (by positivity)
      _ = ∑ k : Fin L₀,
            (1 / 4 : ℝ) * coeff ^ 2 * q ^ 2 * q ^ (2 * M) * (q ^ 2) ^ k.val := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin L₀, (yStar.ofLp ⟨M + k.val, by omega⟩) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm_lb k
  have hcomb : (1 / 8 : ℝ) * q ^ (2 * M) * ‖yStar‖ ^ 2 ≤
      (1 / 8 : ℝ) * q ^ (2 * M) * (coeff ^ 2 * q ^ 2 / (1 - q ^ 2)) :=
    mul_le_mul_of_nonneg_left hnorm_ub (by positivity)
  exact le_trans hcomb (le_trans hsum_lb htail_le)

/-- Sharp elementary bound on $2 \log(q(\alpha)^{-1})$: for every $\alpha > 0$,
$$2 \log(q(\alpha)^{-1}) \le 2 \sqrt{\alpha}.$$ -/
theorem two_log_inv_tridiagDecayRate_le_two_sqrt {α : ℝ} (hα : 0 < α) :
    2 * Real.log (tridiagDecayRate α)⁻¹ ≤ 2 * Real.sqrt α := by
  set t : ℝ := Real.sqrt α / 2
  have ht0 : 0 ≤ t := by positivity
  have ht_sq : t ^ 2 = α / 4 := by
    simp only [t, div_pow, Real.sq_sqrt hα.le]; ring
  have hinv_sq : (tridiagDecayRate α)⁻¹ = (Real.sqrt (1 + t ^ 2) + t) ^ 2 := by
    rw [inv_tridiagDecayRate_eq hα]
    have hsq1 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + α / 4 := by
      rw [Real.sq_sqrt (by positivity), ht_sq]
    have hprod : 2 * Real.sqrt (1 + t ^ 2) * t = Real.sqrt (α ^ 2 + 4 * α) / 2 := by
      have h1 : Real.sqrt (1 + t ^ 2) * Real.sqrt α = Real.sqrt ((1 + t ^ 2) * α) :=
        (Real.sqrt_mul (by positivity) α).symm
      have h2 : (1 + t ^ 2) * α = (α ^ 2 + 4 * α) / 4 := by rw [ht_sq]; ring
      have h3 : Real.sqrt ((α ^ 2 + 4 * α) / 4) = Real.sqrt (α ^ 2 + 4 * α) / 2 := by
        rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      calc 2 * Real.sqrt (1 + t ^ 2) * t = Real.sqrt (1 + t ^ 2) * Real.sqrt α := by
            simp only [t]; ring
        _ = Real.sqrt ((1 + t ^ 2) * α) := h1
        _ = Real.sqrt ((α ^ 2 + 4 * α) / 4) := by rw [h2]
        _ = Real.sqrt (α ^ 2 + 4 * α) / 2 := h3
    calc (2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2
        = (1 + α / 4) + α / 4 + Real.sqrt (α ^ 2 + 4 * α) / 2 := by ring
      _ = Real.sqrt (1 + t ^ 2) ^ 2 + t ^ 2 + 2 * Real.sqrt (1 + t ^ 2) * t := by
          rw [hprod, hsq1, ht_sq]
      _ = (Real.sqrt (1 + t ^ 2) + t) ^ 2 := by ring
  have hbase_pos : 0 < Real.sqrt (1 + t ^ 2) + t := by positivity
  have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
    have hsq : 1 + t ^ 2 ≤ (1 + t ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one] at h
    linarith
  have hlog_le : Real.log (Real.sqrt (1 + t ^ 2) + t) ≤ t := by
    calc Real.log (Real.sqrt (1 + t ^ 2) + t)
        ≤ Real.log (Real.exp t) := Real.log_le_log hbase_pos (by linarith)
      _ = t := Real.log_exp t
  rw [hinv_sq, Real.log_pow]
  have : 2 * ((2 : ℕ) * Real.log (Real.sqrt (1 + t ^ 2) + t)) ≤ 4 * t := by
    push_cast; linarith
  have h4t : 4 * t = 2 * Real.sqrt α := by simp only [t]; ring
  linarith

/-- Comparison with the Appendix F exponent in Lemma `\label{lem:lower-scsc-001}`: for all
$0 < \alpha \le 16$ (equivalently $\delta \ge \sqrt{n}\mu$ when $\alpha = 16 n \mu^2 / \delta^2$),
$$2 \log(q(\alpha)^{-1}) \le \frac{16}{1 + \sqrt{1 / \alpha + 1}}.$$ -/
theorem two_log_inv_tridiagDecayRate_le_appendixF {α : ℝ} (hα : 0 < α) (hα16 : α ≤ 16) :
    2 * Real.log (tridiagDecayRate α)⁻¹ ≤ 16 / (1 + Real.sqrt (1 / α + 1)) := by
  have hden_pos : 0 < 1 + Real.sqrt (1 / α + 1) := by positivity
  by_cases hα12 : α ≤ 12
  · refine le_trans (two_log_inv_tridiagDecayRate_le_two_sqrt hα) ?_
    rw [le_div_iff₀ hden_pos]
    have hprod_sqrt : Real.sqrt α * Real.sqrt (1 / α + 1) = Real.sqrt (1 + α) := by
      rw [← Real.sqrt_mul hα.le]
      congr 1; field_simp [hα.ne']
    have h1 : Real.sqrt α ≤ 3.5 := by
      have hsq : α ≤ (3.5 : ℝ) ^ 2 := by linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h2 : Real.sqrt (1 + α) ≤ 4 := by
      have hsq : 1 + α ≤ (4 : ℝ) ^ 2 := by linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num)] at this
    calc 2 * Real.sqrt α * (1 + Real.sqrt (1 / α + 1))
        = 2 * Real.sqrt α + 2 * (Real.sqrt α * Real.sqrt (1 / α + 1)) := by ring
      _ = 2 * Real.sqrt α + 2 * Real.sqrt (1 + α) := by rw [hprod_sqrt]
      _ ≤ 2 * 3.5 + 2 * 4 := by linarith
      _ ≤ 16 := by norm_num
  · push Not at hα12
    have hinv_le : (tridiagDecayRate α)⁻¹ ≤ Real.exp (3.8 : ℝ) := by
      rw [inv_tridiagDecayRate_eq hα]
      have hrad : Real.sqrt (α ^ 2 + 4 * α) ≤ 18 := by
        have hsq : α ^ 2 + 4 * α ≤ (18 : ℝ) ^ 2 := by nlinarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by norm_num)] at this
      have hval : (2 + α + Real.sqrt (α ^ 2 + 4 * α)) / 2 ≤ 18 := by linarith
      have hexp : (18 : ℝ) ≤ Real.exp (3.8 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3.8) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.factorial, Nat.cast_one, Nat.cast_mul] at h
        norm_num at h ⊢
        linarith
      linarith
    have hq_inv_pos : 0 < (tridiagDecayRate α)⁻¹ := inv_pos.mpr (tridiagDecayRate_mem_Ioo hα).1
    have hlog_le : Real.log (tridiagDecayRate α)⁻¹ ≤ 3.8 := by
      calc Real.log (tridiagDecayRate α)⁻¹ ≤ Real.log (Real.exp (3.8 : ℝ)) :=
            Real.log_le_log hq_inv_pos hinv_le
        _ = 3.8 := Real.log_exp _
    have hrhs_ge : (7.6 : ℝ) ≤ 16 / (1 + Real.sqrt (1 / α + 1)) := by
      rw [le_div_iff₀ hden_pos]
      have hinv_a : 1 / α + 1 ≤ (13 / 12 : ℝ) := by
        have : 1 / α ≤ 1 / 12 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hα12.le
        linarith
      have hsqrt_le : Real.sqrt (1 / α + 1) ≤ 1.1 := by
        have := Real.sqrt_le_sqrt (le_trans hinv_a (by norm_num : (13 / 12 : ℝ) ≤ 1.1 ^ 2))
        rwa [Real.sqrt_sq (by norm_num)] at this
      linarith
    linarith

end TridiagonalSaddle

end Papers.arxiv_2405_16126
