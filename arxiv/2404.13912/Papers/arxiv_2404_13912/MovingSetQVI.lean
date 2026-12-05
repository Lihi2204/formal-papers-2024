module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, "Linear Convergence Results for Inertial Type
Projection Algorithm for Quasi-Variational Inequalities", arXiv:2404.13912 (v1),
https://arxiv.org/abs/2404.13912. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_13912/README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.MovingSetQVI
public import Papers.arxiv_2404_13912.InertialProjection

/-!
# Moving-Set Specialization and Linear Convergence for Quasi-Variational Inequalities

This module formalizes the moving-set specialization `K(x) = c(x) + C` of the inertial type
gradient projection algorithm and its linear convergence theory in real Hilbert spaces from
Section 3 (lines 375–381) of Yonghong Yao, Lateef O. Jolaoso, and Yekini Shehu, *Linear
Convergence Results for Inertial Type Projection Algorithm for Quasi-Variational Inequalities*
(`arXiv:2404.13912v1`), inside `namespace Papers.arxiv_2404_13912`:

1. **Moving-set projection recursion (`movingSet c C`)**: reduces the initial and recursive
   projected-gradient updates of `Papers.arxiv_2404_13912.inertialQVIX (movingSet c C) A γ θ z₀`
   onto a
   nonempty closed convex base set `C` to single projections onto `C` via translation equivariance
   (`c y + Metric.nearestPointProj C (y - γ • A y - c y)`), and pairs them with Nesterov–Scrimali
   `lam`-Lipschitz projection sensitivity (`Optimization.norm_nearestPointProj_movingSet_sub_le`)
   to establish per-step contraction bounds with modulus
   `Papers.arxiv_2404_13912.inertialQVIStepBeta`.
2. **Moving-set linear convergence and constant-set Stampacchia specialization**: establishes the
   initial-distance geometric rate bound
   `Papers.arxiv_2404_13912.inertialQVI_movingSet_explicit_rate_bound`,
   proves unique solvability and linear convergence of both `{x_k}` and `{z_k}` on arbitrary real
   Hilbert spaces under `lam + √(1 - μ ^ 2 / L ^ 2) < 1`
   (`Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence`), proves the sharp
   nontrivial-space
   variant replacing `lam + √(1 - μ ^ 2 / L ^ 2) < 1` by `lam < 1`
   (`Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence_of_lt_one`), and specializes
   `c ≡ 0`
   (`lam = 0`) to classical Stampacchia variational inequalities on a constant set `C` for step
   sizes `0 < γ < 2 * μ / L ^ 2` (`Papers.arxiv_2404_13912.inertialQVI_const_linear_convergence`).
3. **Intended-domain moving-ball witnesses**: constructs concrete non-degenerate moving-ball
   witnesses on `EuclideanSpace ℝ (Fin 2)` in the reflected-averaging regime `θ_k = 1 / 3`
   converging linearly from `z₀ = 0` to `2 • e₀ ≠ 0`
   (`Papers.arxiv_2404_13912.planar_inertialQVI_movingSet_witness`), and on infinite-dimensional
   `lp (fun _ : ℕ ↦ ℝ) 2` with non-scalar strongly monotone operator `inertialQVIDiagOp` (`μ = 2`,
   `L = 3`), moving unit ball `c(x) = (1 / 5) • x + 3 • e₀` (`0 ∉ K(0)`), and alternating positive
   (`> 1`) and negative inertia schedule `l2AlternatingTheta`
   (`Papers.arxiv_2404_13912.l2_inertialQVI_movingSet_witness`).

## Main declarations

- `Papers.arxiv_2404_13912.inertialQVIX_movingSet_zero`,
  `Papers.arxiv_2404_13912.inertialQVIX_movingSet_succ`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_movingSet_zero_sub_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_movingSet_succ_sub_le`: base-set projection
  evaluation formulas
  and per-step error bounds for `inertialQVIX (movingSet c C) A γ θ z₀`.
- `Papers.arxiv_2404_13912.inertialQVI_movingSet_explicit_rate_bound`,
  `Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence`,
  `Papers.arxiv_2404_13912.add_sqrt_lt_one_of_satisfiesQVIStepCondition`,
  `Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence_of_lt_one`: moving-set
  explicit geometric
  rate bound and linear convergence theorems.
- `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_zero_iff`,
  `Papers.arxiv_2404_13912.inertialQVI_const_linear_convergence`: step-size equivalence
  `0 < γ < 2 * μ / L ^ 2` at `lam = 0` and linear convergence for constant-set Stampacchia
  variational inequalities.
- `Papers.arxiv_2404_13912.planar_inertialQVI_movingSet_witness`,
  `Papers.arxiv_2404_13912.l2MovingBallCenter`,
  `Papers.arxiv_2404_13912.l2MovingBallCenter_def`,
  `Papers.arxiv_2404_13912.l2MovingBallCenter_apply`,
  `Papers.arxiv_2404_13912.norm_l2MovingBallCenter_sub`,
  `Papers.arxiv_2404_13912.not_mem_movingSet_l2MovingBallCenter_zero`,
  `Papers.arxiv_2404_13912.not_isQuasiVariationalInequalitySol_l2MovingBall_zero`,
  `Papers.arxiv_2404_13912.l2_inertialQVI_movingSet_witness`: planar and `ℓ²(ℕ)` moving-ball
  linear
  convergence witnesses.

## Source correspondence

Anchored to `Inertial_type_QVI.tex` (`arXiv:2404.13912v1`):

- Section 3, Algorithm 1 and Nesterov–
  Scrimali moving-set projection sensitivity (lines 375–376):
  `Optimization.norm_nearestPointProj_movingSet_sub_le` (re-exported),
  `Papers.arxiv_2404_13912.inertialQVIX_movingSet_zero`,
  `Papers.arxiv_2404_13912.inertialQVIX_movingSet_succ`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_movingSet_zero_sub_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_movingSet_succ_sub_le`.
- Section 3, Corollary 3.4 (lines 378–381):
  `Papers.arxiv_2404_13912.inertialQVI_movingSet_explicit_rate_bound`,
  `Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence`,
  `Papers.arxiv_2404_13912.add_sqrt_lt_one_of_satisfiesQVIStepCondition`,
  `Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence_of_lt_one`,
  `Papers.arxiv_2404_13912.planar_inertialQVI_movingSet_witness`,
  `Papers.arxiv_2404_13912.l2MovingBallCenter`,
  `Papers.arxiv_2404_13912.l2MovingBallCenter_def`,
  `Papers.arxiv_2404_13912.l2MovingBallCenter_apply`,
  `Papers.arxiv_2404_13912.norm_l2MovingBallCenter_sub`,
  `Papers.arxiv_2404_13912.not_mem_movingSet_l2MovingBallCenter_zero`,
  `Papers.arxiv_2404_13912.not_isQuasiVariationalInequalitySol_l2MovingBall_zero`,
  `Papers.arxiv_2404_13912.l2_inertialQVI_movingSet_witness`.
- Section 1 (`\label{eq:VIP}`, lines 95–99) and Section 3 constant-constraint specialization
  (`K(x) ≡ C`, `c ≡ 0`, `λ = 0`):
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_zero_iff`,
  `Papers.arxiv_2404_13912.inertialQVI_const_linear_convergence`.

## Formalization Notes

Two formalization notes apply to lines 375–381 of `Inertial_type_QVI.tex`:

1. In the paragraph preceding Corollary 3.4 (line 375), the cross-reference
   `\eqref{eq: gamma condition}` refers in context to the parametric projection Lipschitz condition
   `\eqref{eq: lambda condition}`, whose first bound `‖P_{K(x)}(z) - P_{K(y)}(z)‖ ≤ λ * ‖x - y‖`
   holds with the same constant `λ` when `c` is `λ`-Lipschitz by Nesterov and Scrimali
   (`Optimization.norm_nearestPointProj_movingSet_sub_le`), whereas `\eqref{eq: gamma condition}`
   is the step-size inequality assumed in Corollary 3.4.
2. Corollary 3.4 (lines 378–381) assumes that `c` is `λ`-Lipschitz and `γ ≥ 0` satisfies
   `\eqref{eq: gamma condition}` without explicitly restating `λ + √(1 - μ ^ 2 / L ^ 2) < 1` from
   `\eqref{eq: lambda condition}` (or `λ < 1`). Since `\eqref{eq: gamma condition}` is obtained by
   squaring `√(1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1 - λ`, at `λ = 2` (for example `c(x) = 2 • x`,
   `C = Metric.closedBall 0 1`, `A = id`, and `μ = L = γ = 1` on `ℝ²`; see
   `Optimization.exists_multiple_isQuasiVariationalInequalitySol_movingSet_at_lam_two`) the
   step-size inequality `\eqref{eq: gamma condition}` holds strictly while the solution set
   `{0} ∪ Metric.sphere 0 1` is non-singleton. Including `λ + √(1 - μ ^ 2 / L ^ 2) < 1`
   (`Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence`), or on any nontrivial real
   Hilbert
   space simply `λ < 1` alongside `\eqref{eq: gamma condition}`
   (`Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence_of_lt_one`), ensures unique
   solvability
   and linear convergence.
-/

@[expose] public section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2404_13912

open Optimization

/-! ### 1. Moving-set specialization of the inertial gradient projection iteration -/

section MovingSetIteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Initial projected iterate formula for the moving-set constraint multifunction `movingSet c C`
onto a nonempty closed convex base set `C` in a real Hilbert space:
`x_0 = c z₀ + Metric.nearestPointProj C (z₀ - γ • A z₀ - c z₀)`. -/
theorem inertialQVIX_movingSet_zero (c A : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) :
    inertialQVIX (movingSet c C) A γ θ z₀ 0 =
      c z₀ + Metric.nearestPointProj C (z₀ - γ • A z₀ - c z₀) := by
  rw [inertialQVIX_zero, nearestPointProj_movingSet_of_isClosed_convex c hC_ne hC_closed hC_conv]

/-- Recursive projected-gradient update formula for the moving-set constraint multifunction
`movingSet c C` onto a nonempty closed convex base set `C` in a real Hilbert space: in terms of
`y_k = inertialQVIY (movingSet c C) A γ θ z₀ k`,
`x_{k + 1} = c y_k + Metric.nearestPointProj C (y_k - γ • A y_k - c y_k)`. -/
theorem inertialQVIX_movingSet_succ (c A : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIX (movingSet c C) A γ θ z₀ (k + 1) =
      c (inertialQVIY (movingSet c C) A γ θ z₀ k) +
        Metric.nearestPointProj C
          (inertialQVIY (movingSet c C) A γ θ z₀ k -
            γ • A (inertialQVIY (movingSet c C) A γ θ z₀ k) -
            c (inertialQVIY (movingSet c C) A γ θ z₀ k)) := by
  rw [inertialQVIX_succ, nearestPointProj_movingSet_of_isClosed_convex c hC_ne hC_closed hC_conv]

/-- Initial forward-backward error bound for `movingSet c C` at any solution `xStar` of
$\mathrm{QVI}(K_{c, C}, A)$, inheriting the exact Lipschitz modulus `lam` of `c` via
Nesterov–Scrimali projection stability. -/
theorem norm_inertialQVIX_movingSet_zero_sub_le
    {C : Set H} {c A : H → H} {μ L lam γ : ℝ} (θ : ℕ → ℝ) (z₀ : H) {xStar : H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hStrong : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hxStar : IsQuasiVariationalInequalitySol (movingSet c C) A xStar) :
    ‖inertialQVIX (movingSet c C) A γ θ z₀ 0 - xStar‖ ≤
      inertialQVIStepBeta μ L lam γ * ‖z₀ - xStar‖ :=
  norm_inertialQVIX_zero_sub_le θ z₀ (movingSet_nonempty c hC_ne) (isClosed_movingSet c hC_closed)
    (convex_movingSet c hC_conv) hStrong hLip
    (norm_nearestPointProj_movingSet_sub_le hC_ne hC_closed hC_conv hc) hγ hxStar

/-- Per-step forward-backward error bound for `movingSet c C` at any solution `xStar` of
$\mathrm{QVI}(K_{c, C}, A)$, inheriting the exact Lipschitz modulus `lam` of `c` via
Nesterov–Scrimali projection stability. -/
theorem norm_inertialQVIX_movingSet_succ_sub_le
    {C : Set H} {c A : H → H} {μ L lam γ : ℝ} (θ : ℕ → ℝ) (z₀ : H) {xStar : H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hStrong : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hxStar : IsQuasiVariationalInequalitySol (movingSet c C) A xStar) (k : ℕ) :
    ‖inertialQVIX (movingSet c C) A γ θ z₀ (k + 1) - xStar‖ ≤
      inertialQVIStepBeta μ L lam γ * ‖inertialQVIY (movingSet c C) A γ θ z₀ k - xStar‖ :=
  norm_inertialQVIX_succ_sub_le θ z₀ (movingSet_nonempty c hC_ne) (isClosed_movingSet c hC_closed)
    (convex_movingSet c hC_conv) hStrong hLip
    (norm_nearestPointProj_movingSet_sub_le hC_ne hC_closed hC_conv hc) hγ hxStar k

end MovingSetIteration

/-! ### 2. Moving-set linear convergence and constant-set Stampacchia specialization -/

section MovingSetLinearConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit initial-distance geometric rate bound for the moving-set inertial gradient projection
algorithm when `0 < μ ≤ L`: the contraction rate
`q = Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b)` lies in `(0, 1)` and
both `‖x_k - xStar‖` and `‖z_k - xStar‖` are bounded above by
`Real.sqrt 2 * ‖z₀ - xStar‖ * q ^ k`. -/
theorem inertialQVI_movingSet_explicit_rate_bound
    {C : Set H} {c A : H → H} {μ L lam a b γ : ℝ} {θ : ℕ → ℝ} (z₀ : H) {xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hlam : 0 ≤ lam) (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hγ : SatisfiesQVIStepCondition μ L lam γ)
    (hxStar : IsQuasiVariationalInequalitySol (movingSet c C) A xStar) :
    Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k : ℕ,
        ‖inertialQVIX (movingSet c C) A γ θ z₀ k - xStar‖ ≤
          Real.sqrt 2 * ‖z₀ - xStar‖ *
            Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ^ k ∧
        ‖inertialQVIZ (movingSet c C) A γ θ z₀ k - xStar‖ ≤
          Real.sqrt 2 * ‖z₀ - xStar‖ *
            Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ^ k :=
  inertialQVI_explicit_rate_bound z₀ hμ hμL hStrong hLip (movingSet_nonempty c hC_ne)
    (isClosed_movingSet c hC_closed) (convex_movingSet c hC_conv) hlam
    (norm_nearestPointProj_movingSet_sub_le hC_ne hC_closed hC_conv hc) hSmall ha hab hb hθ hγ
    hxStar

/-- **Linear convergence of the inertial gradient projection algorithm for moving-set
quasi-variational inequalities**: in a real Hilbert space `H`, if `A : H → H` is `μ`-strongly
monotone (`0 < μ`) and `L`-Lipschitz (`0 < L`), `C ⊆ H` is nonempty, closed, and convex,
`c : H → H` is `lam`-Lipschitz (`0 ≤ lam`) with `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, the
relaxation sequence satisfies `θ k ∈ [a, b]` with `0 < a ≤ b < 1`, and the step size `γ` satisfies
`SatisfiesQVIStepCondition μ L lam γ`, then $\mathrm{QVI}(K_{c, C}, A)$ admits a unique solution
`xStar` and both `{x_k}` and `{z_k}` converge linearly in norm to `xStar`. -/
theorem inertialQVI_movingSet_linear_convergence
    {C : Set H} {c A : H → H} {μ L lam a b γ : ℝ} {θ : ℕ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hlam : 0 ≤ lam) (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hγ : SatisfiesQVIStepCondition μ L lam γ) (z₀ : H) :
    ∃ xStar : H,
      IsQuasiVariationalInequalitySol (movingSet c C) A xStar ∧
      (∀ y, IsQuasiVariationalInequalitySol (movingSet c C) A y → y = xStar) ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, ∃ M ≥ 0,
        (∀ k : ℕ,
          ‖inertialQVIX (movingSet c C) A γ θ z₀ k - xStar‖ ≤ M * q ^ k ∧
          ‖inertialQVIZ (movingSet c C) A γ θ z₀ k - xStar‖ ≤ M * q ^ k) ∧
        Tendsto (inertialQVIX (movingSet c C) A γ θ z₀) atTop (𝓝 xStar) ∧
        Tendsto (inertialQVIZ (movingSet c C) A γ θ z₀) atTop (𝓝 xStar) :=
  inertialQVI_linear_convergence hμ hL hStrong hLip (movingSet_nonempty c hC_ne)
    (isClosed_movingSet c hC_closed) (convex_movingSet c hC_conv) hlam
    (norm_nearestPointProj_movingSet_sub_le hC_ne hC_closed hC_conv hc) hSmall ha hab hb hθ hγ z₀

/-- On any nontrivial real inner product space, if `A : E → E` is `μ`-strongly monotone (`0 < μ`)
and `L`-Lipschitz, `lam < 1`, and `SatisfiesQVIStepCondition μ L lam γ` holds, then
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1` follows automatically. -/
theorem add_sqrt_lt_one_of_satisfiesQVIStepCondition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {A : E → E} {μ L lam γ : ℝ} (hμ : 0 < μ)
    (hStrong : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam1 : lam < 1) (hγ : SatisfiesQVIStepCondition μ L lam γ) :
    lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1 :=
  add_sqrt_lt_one_of_qviStepWindow_of_lt_one hμ
    (le_lipschitz_of_isStronglyMonotoneOperator hStrong hLip) hlam1 hγ.abs_sub_lt

/-- **Sharp nontrivial-space moving-set linear convergence under `lam < 1`**: in any nontrivial
real Hilbert space `H`, if `A : H → H` is `μ`-strongly monotone (`0 < μ`) and `L`-Lipschitz
(`0 < L`), `C ⊆ H` is nonempty, closed, and convex, `c : H → H` is `lam`-Lipschitz with
`0 ≤ lam < 1`, `θ k ∈ [a, b]` with `0 < a ≤ b < 1`, and `SatisfiesQVIStepCondition μ L lam γ`
holds, then `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1` holds automatically and
$\mathrm{QVI}(K_{c, C}, A)$ admits a unique solution `xStar` to which both `{x_k}` and `{z_k}`
converge linearly in norm. -/
theorem inertialQVI_movingSet_linear_convergence_of_lt_one [Nontrivial H]
    {C : Set H} {c A : H → H} {μ L lam a b γ : ℝ} {θ : ℕ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hγ : SatisfiesQVIStepCondition μ L lam γ) (z₀ : H) :
    ∃ xStar : H,
      IsQuasiVariationalInequalitySol (movingSet c C) A xStar ∧
      (∀ y, IsQuasiVariationalInequalitySol (movingSet c C) A y → y = xStar) ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, ∃ M ≥ 0,
        (∀ k : ℕ,
          ‖inertialQVIX (movingSet c C) A γ θ z₀ k - xStar‖ ≤ M * q ^ k ∧
          ‖inertialQVIZ (movingSet c C) A γ θ z₀ k - xStar‖ ≤ M * q ^ k) ∧
        Tendsto (inertialQVIX (movingSet c C) A γ θ z₀) atTop (𝓝 xStar) ∧
        Tendsto (inertialQVIZ (movingSet c C) A γ θ z₀) atTop (𝓝 xStar) :=
  inertialQVI_movingSet_linear_convergence hμ hL hStrong hLip hC_ne hC_closed hC_conv hlam0 hc
    (add_sqrt_lt_one_of_satisfiesQVIStepCondition hμ hStrong hLip hlam1 hγ) ha hab hb hθ hγ z₀

/-- At zero center sensitivity `lam = 0` with `0 < μ` and `0 < L`,
`SatisfiesQVIStepCondition μ L 0 γ` is equivalent to the classical forward-backward step-size
interval `0 < γ` and `γ < 2 * μ / L ^ 2`. -/
theorem satisfiesQVIStepCondition_zero_iff {μ L γ : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    SatisfiesQVIStepCondition μ L 0 γ ↔ 0 < γ ∧ γ < 2 * μ / L ^ 2 := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  rw [satisfiesQVIStepCondition_iff]
  have hrad : μ ^ 2 - L ^ 2 * 0 * (2 - 0) = μ ^ 2 := by ring
  rw [hrad, Real.sqrt_sq hμ.le, abs_lt]
  have htwo : μ / L ^ 2 + μ / L ^ 2 = 2 * μ / L ^ 2 := by
    have hne : L ^ 2 ≠ 0 := hL2.ne'
    field_simp
    ring
  exact ⟨fun ⟨_, hlow, hhigh⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hpos, hub⟩ ↦ ⟨hpos.le, by linarith, by linarith⟩⟩

/-- **Constant-set Stampacchia variational inequality specialization**: for a nonempty closed convex
subset `C` of a real Hilbert space `H`, a `μ`-strongly monotone (`0 < μ`) and `L`-Lipschitz
(`0 < L`) operator `A : H → H`, relaxation sequence `θ k ∈ [a, b]` (`0 < a ≤ b < 1`), and step
size `0 < γ < 2 * μ / L ^ 2`, the constant-constraint problem `K = fun _ ↦ C` admits a unique
solution `xStar` and both `{x_k}` and `{z_k}` converge linearly in norm to `xStar`. -/
theorem inertialQVI_const_linear_convergence
    {C : Set H} {A : H → H} {μ L a b γ : ℝ} {θ : ℕ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hγ0 : 0 < γ) (hγ_ub : γ < 2 * μ / L ^ 2) (z₀ : H) :
    ∃ xStar : H,
      IsQuasiVariationalInequalitySol (fun _ ↦ C) A xStar ∧
      (∀ y, IsQuasiVariationalInequalitySol (fun _ ↦ C) A y → y = xStar) ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, ∃ M ≥ 0,
        (∀ k : ℕ,
          ‖inertialQVIX (fun _ ↦ C) A γ θ z₀ k - xStar‖ ≤ M * q ^ k ∧
          ‖inertialQVIZ (fun _ ↦ C) A γ θ z₀ k - xStar‖ ≤ M * q ^ k) ∧
        Tendsto (inertialQVIX (fun _ ↦ C) A γ θ z₀) atTop (𝓝 xStar) ∧
        Tendsto (inertialQVIZ (fun _ ↦ C) A γ θ z₀) atTop (𝓝 xStar) := by
  have hmov : movingSet (fun _ : H ↦ (0 : H)) C = fun _ ↦ C := funext (movingSet_zero C)
  rw [← hmov]
  have hγ : SatisfiesQVIStepCondition μ L 0 γ :=
    (satisfiesQVIStepCondition_zero_iff hμ hL).mpr ⟨hγ0, hγ_ub⟩
  rcases subsingleton_or_nontrivial H with hSub | hNontriv
  · obtain ⟨u₀, hu₀⟩ := hC_ne
    refine ⟨0, ?_, fun y _ ↦ hSub.elim y 0, 1 / 2, by norm_num, 0, le_rfl, ?_, ?_, ?_⟩
    · rw [isQuasiVariationalInequalitySol_movingSet_iff]
      exact ⟨by rwa [hSub.elim (0 - (0 : H)) u₀],
        fun u _ ↦ by rw [hSub.elim ((0 : H) + u - 0) 0, inner_zero_right]⟩
    · intro k
      rw [hSub.elim (inertialQVIX (movingSet (fun _ : H ↦ 0) C) A γ θ z₀ k) 0,
        hSub.elim (inertialQVIZ (movingSet (fun _ : H ↦ 0) C) A γ θ z₀ k) 0]
      simp
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ hSub.elim 0 _)
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ hSub.elim 0 _)
  · exact inertialQVI_movingSet_linear_convergence_of_lt_one hμ hL hStrong hLip
      hC_ne hC_closed hC_conv le_rfl one_pos (fun _ _ ↦ by simp) ha hab hb hθ hγ z₀

end MovingSetLinearConvergence

/-! ### 3. Intended-domain moving-ball witnesses in `ℝ²` and `ℓ²(ℕ)` -/

section MovingBallWitnesses

/-- Planar moving-ball witness instantiating `inertialQVI_movingSet_linear_convergence_of_lt_one`
on `EuclideanSpace ℝ (Fin 2)` with `C = Metric.closedBall 0 1`, `c = planarMovingBallCenter`
(`lam = 1 / 2 < 1`), `A = id` (`μ = L = 1`), `γ = 1`, reflected-averaging schedule
`θ = fun _ ↦ 1 / 3` (`inertialExtrapFactor (1 / 3) = 1`), and `z₀ = 0`, establishing linear
convergence of both `{x_k}` and `{z_k}` to the unique boundary solution `2 • e₀ ≠ 0`. -/
theorem planar_inertialQVI_movingSet_witness :
    inertialExtrapFactor (1 / 3 : ℝ) = 1 ∧
      ((2 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      IsQuasiVariationalInequalitySol (movingSet planarMovingBallCenter (Metric.closedBall 0 1))
        id ((2 : ℝ) • EuclideanSpace.single 0 1) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        IsQuasiVariationalInequalitySol (movingSet planarMovingBallCenter (Metric.closedBall 0 1))
          id y → y = (2 : ℝ) • EuclideanSpace.single 0 1) ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, ∃ M ≥ 0,
        (∀ k : ℕ,
          ‖inertialQVIX (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id 1
              (fun _ ↦ (1 / 3 : ℝ)) 0 k - (2 : ℝ) • EuclideanSpace.single 0 1‖ ≤ M * q ^ k ∧
          ‖inertialQVIZ (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id 1
              (fun _ ↦ (1 / 3 : ℝ)) 0 k - (2 : ℝ) • EuclideanSpace.single 0 1‖ ≤ M * q ^ k) ∧
        Tendsto (inertialQVIX (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id 1
            (fun _ ↦ (1 / 3 : ℝ)) 0) atTop (𝓝 ((2 : ℝ) • EuclideanSpace.single 0 1)) ∧
        Tendsto (inertialQVIZ (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id 1
            (fun _ ↦ (1 / 3 : ℝ)) 0) atTop (𝓝 ((2 : ℝ) • EuclideanSpace.single 0 1)) := by
  have hne0 : ((2 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have hnorm : ‖((2 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 0 := by
      rw [h, norm_zero]
    rw [norm_smul, PiLp.norm_single] at hnorm
    norm_num at hnorm
  have hγ : SatisfiesQVIStepCondition 1 1 (1 / 2) 1 := by
    rw [satisfiesQVIStepCondition_iff]; norm_num
  obtain ⟨xStar, hxSol, hxUniq, hconv⟩ :=
    inertialQVI_movingSet_linear_convergence_of_lt_one (H := EuclideanSpace ℝ (Fin 2))
      (C := Metric.closedBall 0 1) (c := planarMovingBallCenter) (A := id)
      (μ := 1) (L := 1) (lam := 1 / 2) (a := 1 / 3) (b := 1 / 3) (γ := 1)
      (θ := fun _ ↦ (1 / 3 : ℝ)) one_pos one_pos isStronglyMonotoneOperator_one_id
      (fun _ _ ↦ by simp) (Metric.nonempty_closedBall.mpr zero_le_one) Metric.isClosed_closedBall
      (convex_closedBall 0 1) (by norm_num) (by norm_num)
      (fun x y ↦ (norm_planarMovingBallCenter_sub x y).le) (by norm_num) le_rfl (by norm_num)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) hγ 0
  have hxEq : xStar = (2 : ℝ) • EuclideanSpace.single 0 1 :=
    isQuasiVariationalInequalitySol_planarMovingBallCenter_iff.mp hxSol
  subst hxEq
  exact ⟨inertialExtrapFactor_one_third, hne0, hxSol, hxUniq, hconv⟩

/-- Infinite-dimensional affine contraction center `x ↦ (1 / 5) • x + 3 • e₀` on
`lp (fun _ : ℕ ↦ ℝ) 2` for the moving unit-ball witness. -/
noncomputable def l2MovingBallCenter (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 / 5 : ℝ) • x + (3 : ℝ) • lp.single 2 0 (1 : ℝ)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.l2MovingBallCenter`. -/
theorem l2MovingBallCenter_def :
    l2MovingBallCenter =
      fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 5 : ℝ) • x + (3 : ℝ) • lp.single 2 0 (1 : ℝ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.l2MovingBallCenter`. -/
@[simp, grind =]
theorem l2MovingBallCenter_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2MovingBallCenter x = (1 / 5 : ℝ) • x + (3 : ℝ) • lp.single 2 0 (1 : ℝ) :=
  rfl

/-- Exact `(1 / 5)`-Lipschitz difference norm of `Papers.arxiv_2404_13912.l2MovingBallCenter`. -/
theorem norm_l2MovingBallCenter_sub (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖l2MovingBallCenter x - l2MovingBallCenter y‖ = (1 / 5 : ℝ) * ‖x - y‖ := by
  rw [l2MovingBallCenter_apply, l2MovingBallCenter_apply,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
  norm_num

/-- At `z₀ = 0`, `0` lies strictly outside the moving unit ball
`movingSet l2MovingBallCenter (Metric.closedBall 0 1) 0` because
`‖-(3 : ℝ) • lp.single 2 0 1‖ = 3 > 1`. -/
theorem not_mem_movingSet_l2MovingBallCenter_zero :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ movingSet l2MovingBallCenter (Metric.closedBall 0 1) 0 := by
  rw [mem_movingSet_iff, l2MovingBallCenter_apply, smul_zero, zero_add, zero_sub,
    Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  norm_num

/-- The initial point `z₀ = 0 : lp (fun _ : ℕ ↦ ℝ) 2` is not a solution of
$\mathrm{QVI}(K_{\text{l2MovingBallCenter}, \overline{B}(0, 1)}, \text{inertialQVIDiagOp})$. -/
theorem not_isQuasiVariationalInequalitySol_l2MovingBall_zero :
    ¬ IsQuasiVariationalInequalitySol
        (movingSet l2MovingBallCenter (Metric.closedBall 0 1)) inertialQVIDiagOp 0 :=
  fun h ↦ not_mem_movingSet_l2MovingBallCenter_zero h.mem

/-- Infinite-dimensional moving-ball witness on `lp (fun _ : ℕ ↦ ℝ) 2` with base set
`C = Metric.closedBall 0 1`, center `l2MovingBallCenter` (`lam = 1 / 5 < 1`), non-scalar diagonal
operator `inertialQVIDiagOp` (`μ = 2 < L = 3`), step size `γ = 2 / 9`, alternating schedule
`l2AlternatingTheta` (`inertialExtrapFactor (θ 0) = 2 > 1` and
`inertialExtrapFactor (θ 1) = -2 / 3 < 0`), and initial iterate `z₀ = 0` (`0 ∉ K(0)`), proving
unique solvability and linear convergence. -/
theorem l2_inertialQVI_movingSet_witness :
    inertialExtrapFactor (l2AlternatingTheta 0) = 2 ∧
      inertialExtrapFactor (l2AlternatingTheta 1) = -(2 / 3 : ℝ) ∧
      (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ movingSet l2MovingBallCenter (Metric.closedBall 0 1) 0 ∧
      ¬ IsQuasiVariationalInequalitySol
          (movingSet l2MovingBallCenter (Metric.closedBall 0 1)) inertialQVIDiagOp 0 ∧
      ∃ xStar : lp (fun _ : ℕ ↦ ℝ) 2,
        IsQuasiVariationalInequalitySol
          (movingSet l2MovingBallCenter (Metric.closedBall 0 1)) inertialQVIDiagOp xStar ∧
        (∀ y, IsQuasiVariationalInequalitySol
          (movingSet l2MovingBallCenter (Metric.closedBall 0 1)) inertialQVIDiagOp y → y = xStar) ∧
        ∃ q ∈ Ioo (0 : ℝ) 1, ∃ M ≥ 0,
          (∀ k : ℕ,
            ‖inertialQVIX (movingSet l2MovingBallCenter (Metric.closedBall 0 1))
                inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0 k - xStar‖ ≤ M * q ^ k ∧
            ‖inertialQVIZ (movingSet l2MovingBallCenter (Metric.closedBall 0 1))
                inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0 k - xStar‖ ≤ M * q ^ k) ∧
          Tendsto (inertialQVIX (movingSet l2MovingBallCenter (Metric.closedBall 0 1))
              inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0) atTop (𝓝 xStar) ∧
          Tendsto (inertialQVIZ (movingSet l2MovingBallCenter (Metric.closedBall 0 1))
              inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0) atTop (𝓝 xStar) := by
  have hθ0 : inertialExtrapFactor (l2AlternatingTheta 0) = 2 := by
    norm_num [l2AlternatingTheta_def, inertialExtrapFactor_apply]
  have hθ1 : inertialExtrapFactor (l2AlternatingTheta 1) = -(2 / 3 : ℝ) := by
    norm_num [l2AlternatingTheta_def, inertialExtrapFactor_apply]
  have hγ : SatisfiesQVIStepCondition 2 3 (1 / 5) (2 / 9) := by
    rw [satisfiesQVIStepCondition_iff]
    refine ⟨by norm_num, ?_⟩
    have hsub : |(2 / 9 : ℝ) - 2 / 3 ^ 2| = 0 := by norm_num
    rw [hsub]
    exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (v : ℕ → ℝ) 0) h
      simp at h0⟩
  refine ⟨hθ0, hθ1, not_mem_movingSet_l2MovingBallCenter_zero,
    not_isQuasiVariationalInequalitySol_l2MovingBall_zero,
    inertialQVI_movingSet_linear_convergence_of_lt_one (H := lp (fun _ : ℕ ↦ ℝ) 2)
      (C := Metric.closedBall 0 1) (c := l2MovingBallCenter) (A := inertialQVIDiagOp)
      (μ := 2) (L := 3) (lam := 1 / 5) (a := 1 / 4) (b := 3 / 4) (γ := 2 / 9)
      (θ := l2AlternatingTheta) (by norm_num) (by norm_num)
      isStronglyMonotoneOperator_inertialQVIDiagOp norm_inertialQVIDiagOp_sub_le
      (Metric.nonempty_closedBall.mpr zero_le_one) Metric.isClosed_closedBall
      (convex_closedBall 0 1) (by norm_num) (by norm_num)
      (fun x y ↦ (norm_l2MovingBallCenter_sub x y).le) (by norm_num) (by norm_num) (by norm_num)
      l2AlternatingTheta_mem_Icc hγ 0⟩

end MovingBallWitnesses

end Papers.arxiv_2404_13912
