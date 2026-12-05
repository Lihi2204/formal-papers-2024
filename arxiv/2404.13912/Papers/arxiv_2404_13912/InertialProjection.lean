module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, "Linear Convergence Results for Inertial Type
Projection Algorithm for Quasi-Variational Inequalities", arXiv:2404.13912 (v1),
https://arxiv.org/abs/2404.13912. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_13912/README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ProjectionComplement
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Inertial Type Gradient Projection Algorithm for Quasi-Variational Inequalities

This module formalizes the inertial type gradient projection algorithm and its linear convergence
theory for quasi-variational inequalities in real Hilbert spaces from Section 3 of Yao, Jolaoso,
and Shehu (`arXiv:2404.13912v1`), inside `namespace Papers.arxiv_2404_13912`:

1. **Step-size condition**: defines `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition μ L lam γ`
capturing
   `0 ≤ γ` together with the quadratic contraction window
   `|γ - μ / L ^ 2| < √(μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2`, derives strict positivity
   `0 < γ`, and verifies that the optimal step size `γ = μ / L ^ 2` satisfies the condition.
2. **Inertial gradient projection iteration**: defines the inertial extrapolation factor
   `Papers.arxiv_2404_13912.inertialExtrapFactor θ = (1 - 2 * θ) / θ` and the coupled sequence
   generator
   `Papers.arxiv_2404_13912.inertialQVIPair` with component sequences
   `Papers.arxiv_2404_13912.inertialQVIX`,
   `Papers.arxiv_2404_13912.inertialQVIZ`, and `Papers.arxiv_2404_13912.inertialQVIY`
   initialized at `z_{-1} = z_0`.
3. **Range of the inertial factor and special parameter regimes**: proves that
   `inertialExtrapFactor` maps `Set.Ioo 0 1` bijectively onto `Set.Ioi (-1)`, taking negative
   values on `(1 / 2, 1)`, positive values on `(0, 1 / 2)`, and values exceeding `1` on
   `(0, 1 / 3)`, and specializes the recursion at `θ_k = 1 / 3` (averaging reflected gradient
   projection) and `θ_k = 1 / 2` (relaxed forward-backward projection).
4. **Lyapunov contraction and linear convergence**: establishes the convex-combination rewrite
   `y_k = (1 - θ_k) • x_k + θ_k • z_k`, the per-step forward-backward contraction factor
   `Papers.arxiv_2404_13912.inertialQVIStepBeta`, the affine norm-square identities for `y_k -
   x_*` and
   `z_{k + 1} - x_*`, the sharp Lyapunov contraction factor
   `Papers.arxiv_2404_13912.inertialQVILyapunovRate`, geometric decay bounds, and linear
   convergence of both
   `{x_k}` and `{z_k}` to the unique quasi-variational inequality solution.
5. **Infinite-dimensional `ℓ²(ℕ)` witness**: constructs a non-scalar strongly monotone Lipschitz
   diagonal operator (`μ = 2 < L = 3`), a `1 / 5`-contractive moving constraint multifunction, and
   an alternating inertia schedule exercising both `inertialExtrapFactor > 1` and
   `inertialExtrapFactor < 0` from initial point `z_0 = 0 ≠ x_*` on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_def`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_iff`,
  `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition.nonneg`,
  `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition.abs_sub_lt`,
  `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition.gamma_pos`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_div_sq`.
- `Papers.arxiv_2404_13912.inertialExtrapFactor`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_def`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_apply`,
  `Papers.arxiv_2404_13912.inertialQVIPair`,
  `Papers.arxiv_2404_13912.inertialQVIPair_def`, `Papers.arxiv_2404_13912.inertialQVIX`,
  `Papers.arxiv_2404_13912.inertialQVIX_def`, `Papers.arxiv_2404_13912.inertialQVIZ`,
  `Papers.arxiv_2404_13912.inertialQVIZ_def`,
  `Papers.arxiv_2404_13912.inertialQVIY`, `Papers.arxiv_2404_13912.inertialQVIY_def`,
  `Papers.arxiv_2404_13912.inertialQVIZ_zero`, `Papers.arxiv_2404_13912.inertialQVIX_zero`,
  `Papers.arxiv_2404_13912.inertialQVIY_init_of_eq`,
  `Papers.arxiv_2404_13912.inertialQVIZ_succ`,
  `Papers.arxiv_2404_13912.inertialQVIY_apply`, `Papers.arxiv_2404_13912.inertialQVIX_succ`.
- `Papers.arxiv_2404_13912.inertialExtrapFactor_gt_neg_one`,
  `Papers.arxiv_2404_13912.bijOn_inertialExtrapFactor_Ioo`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_mem_Ioo_neg_one_zero`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_pos`,
  `Papers.arxiv_2404_13912.one_lt_inertialExtrapFactor`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_inv_three`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_one_third`,
  `Papers.arxiv_2404_13912.inertialQVIY_const_one_third`,
  `Papers.arxiv_2404_13912.inertialQVIZ_succ_const_one_third`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_inv_two`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_one_half`,
  `Papers.arxiv_2404_13912.inertialQVIY_const_one_half`,
  `Papers.arxiv_2404_13912.inertialQVIZ_succ_succ_const_one_half`.
- `Papers.arxiv_2404_13912.inertialQVIY_eq_convex_comb`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta_def`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta_nonneg`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta_lt_one`,
  `Papers.arxiv_2404_13912.norm_inertialQVIY_sub_add_smul_sq_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_succ_sub_le_add`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_zero_sub_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_succ_sub_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIY_sub_sq`,
  `Papers.arxiv_2404_13912.norm_inertialQVIZ_succ_sub_sq`,
  `Papers.arxiv_2404_13912.le_lipschitz_of_isStronglyMonotoneOperator`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate_def`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate_pos`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate_lt_one`,
  `Papers.arxiv_2404_13912.inertialQVI_lyapunov_succ_le`,
  `Papers.arxiv_2404_13912.inertialQVI_lyapunov_le_pow`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_sub_le_geom`,
  `Papers.arxiv_2404_13912.norm_inertialQVIZ_sub_le_geom`,
  `Papers.arxiv_2404_13912.inertialQVI_explicit_rate_bound`,
  `Papers.arxiv_2404_13912.inertialQVI_linear_convergence`.
- `Papers.arxiv_2404_13912.inertialQVIDiagWeight`,
  `Papers.arxiv_2404_13912.memℓp_inertialQVIDiagWeight_mul`,
  `Papers.arxiv_2404_13912.inertialQVIDiagOp`,
  `Papers.arxiv_2404_13912.isStronglyMonotoneOperator_inertialQVIDiagOp`,
  `Papers.arxiv_2404_13912.norm_inertialQVIDiagOp_sub_le`,
  `Papers.arxiv_2404_13912.l2ContractionShift`,
  `Papers.arxiv_2404_13912.l2AlternatingTheta`,
  `Papers.arxiv_2404_13912.not_isQuasiVariationalInequalitySol_l2_zero`,
  `Papers.arxiv_2404_13912.l2_inertialQVI_linear_convergence_witness`.

## Source correspondence

Anchored to `Inertial_type_QVI.tex` (`arXiv:2404.13912v1`):

- Assumption 3.1:
  `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_def`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_iff`,
  `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition.gamma_pos`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_div_sq`.
- Algorithm 1:
  `Papers.arxiv_2404_13912.inertialExtrapFactor`, `Papers.arxiv_2404_13912.inertialQVIPair`,
  `Papers.arxiv_2404_13912.inertialQVIX`, `Papers.arxiv_2404_13912.inertialQVIZ`,
  `Papers.arxiv_2404_13912.inertialQVIY`,
  `Papers.arxiv_2404_13912.inertialQVIZ_zero`, `Papers.arxiv_2404_13912.inertialQVIX_zero`,
  `Papers.arxiv_2404_13912.inertialQVIY_init_of_eq`,
  `Papers.arxiv_2404_13912.inertialQVIZ_succ`,
  `Papers.arxiv_2404_13912.inertialQVIY_apply`, `Papers.arxiv_2404_13912.inertialQVIX_succ`.
- Remark 3.2(a)–(b) and Remark 3.5(b):
  `Papers.arxiv_2404_13912.inertialExtrapFactor_gt_neg_one`,
  `Papers.arxiv_2404_13912.bijOn_inertialExtrapFactor_Ioo`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_mem_Ioo_neg_one_zero`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_pos`,
  `Papers.arxiv_2404_13912.one_lt_inertialExtrapFactor`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_one_third`,
  `Papers.arxiv_2404_13912.inertialQVIY_const_one_third`,
  `Papers.arxiv_2404_13912.inertialQVIZ_succ_const_one_third`,
  `Papers.arxiv_2404_13912.inertialExtrapFactor_one_half`,
  `Papers.arxiv_2404_13912.inertialQVIY_const_one_half`,
  `Papers.arxiv_2404_13912.inertialQVIZ_succ_succ_const_one_half`.
- Theorem 3.3 and proof equations `\label{equi}`,
  `\label{oppos2a}`:
  `Papers.arxiv_2404_13912.inertialQVIY_eq_convex_comb`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta_nonneg`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta_lt_one`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_succ_sub_le_add`,
  `Papers.arxiv_2404_13912.norm_inertialQVIY_sub_add_smul_sq_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_zero_sub_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_succ_sub_le`,
  `Papers.arxiv_2404_13912.norm_inertialQVIY_sub_sq`,
  `Papers.arxiv_2404_13912.norm_inertialQVIZ_succ_sub_sq`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate_pos`,
  `Papers.arxiv_2404_13912.inertialQVILyapunovRate_lt_one`,
  `Papers.arxiv_2404_13912.inertialQVI_lyapunov_succ_le`,
  `Papers.arxiv_2404_13912.inertialQVI_lyapunov_le_pow`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_sub_le_geom`,
  `Papers.arxiv_2404_13912.norm_inertialQVIZ_sub_le_geom`,
  `Papers.arxiv_2404_13912.inertialQVI_explicit_rate_bound`,
  `Papers.arxiv_2404_13912.inertialQVI_linear_convergence`.

## Formalization Notes

Theorem 3.3 holds unconditionally as stated. Two minor algebraic formalization
notes arise in its proof display `\eqref{app4pre}`–`\eqref{oppos2a}`:

1. In `\eqref{app4pre}`, keeping the coefficients of `‖x_k - x_*‖ ^ 2` and `‖z_k - x_*‖ ^ 2`
   separate from line 346 (`β ^ 2 + θ_k * (1 - β ^ 2)` and `β ^ 2 + (1 - θ_k) * (1 - β ^ 2)`)
   yields the per-step Lyapunov contraction factor
   `max (β ^ 2 + b * (1 - β ^ 2)) (β ^ 2 + (1 - a) * (1 - β ^ 2)) ∈ (0, 1)`
   (`Papers.arxiv_2404_13912.inertialQVILyapunovRate`), rather than bounding both squared norms by
   their sum
   and taking `max {β ^ 2, b * (1 - β ^ 2), (1 - a) * (1 - β ^ 2)}`.
2. In `\eqref{oppos}` and `\eqref{oppos2a}`, the initial Lyapunov sum satisfies
   `‖x_0 - x_*‖ ^ 2 + ‖z_0 - x_*‖ ^ 2 ≤ (1 + β ^ 2) * ‖z_0 - x_*‖ ^ 2 ≤ 2 * ‖z_0 - x_*‖ ^ 2`
   (by `\eqref{ee3}` at `k = 0`) rather than `= 2 * ‖x_0 - x_*‖ ^ 2`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2404_13912

open Optimization

/-! ### 1. Step-size condition -/

section StepCondition

/-- Step-size condition for the inertial quasi-variational gradient projection algorithm: `0 ≤ γ`
and `|γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2`. -/
def SatisfiesQVIStepCondition (μ L lam γ : ℝ) : Prop :=
  0 ≤ γ ∧ |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2

/-- Definitional equality for `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition`. -/
theorem satisfiesQVIStepCondition_def (μ L lam γ : ℝ) :
    SatisfiesQVIStepCondition μ L lam γ =
      (0 ≤ γ ∧ |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2404_13912.SatisfiesQVIStepCondition`. -/
@[simp, grind =]
theorem satisfiesQVIStepCondition_iff {μ L lam γ : ℝ} :
    SatisfiesQVIStepCondition μ L lam γ ↔
      0 ≤ γ ∧ |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2 :=
  Iff.rfl

/-- Nonnegativity `0 ≤ γ` extracted from `SatisfiesQVIStepCondition`. -/
theorem SatisfiesQVIStepCondition.nonneg {μ L lam γ : ℝ}
    (h : SatisfiesQVIStepCondition μ L lam γ) : 0 ≤ γ :=
  h.1

/-- Strict distance-to-center inequality extracted from `SatisfiesQVIStepCondition`. -/
theorem SatisfiesQVIStepCondition.abs_sub_lt {μ L lam γ : ℝ}
    (h : SatisfiesQVIStepCondition μ L lam γ) :
    |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2 :=
  h.2

/-- Every step size satisfying `SatisfiesQVIStepCondition μ L lam γ` with `0 < μ`, `0 < L`,
`0 ≤ lam`, and `lam ≤ 2` is strictly positive. -/
theorem SatisfiesQVIStepCondition.gamma_pos {μ L lam γ : ℝ}
    (h : SatisfiesQVIStepCondition μ L lam γ)
    (hμ : 0 < μ) (hL : 0 < L) (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) :
    0 < γ :=
  pos_of_qviStepWindow hμ hL hlam0 hlam2 h.2

/-- At the centered step size `γ = μ / L ^ 2`, `SatisfiesQVIStepCondition μ L lam (μ / L ^ 2)`
holds whenever `0 < μ ≤ L` and `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`. -/
theorem satisfiesQVIStepCondition_div_sq {μ L lam : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1) :
    SatisfiesQVIStepCondition μ L lam (μ / L ^ 2) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  refine ⟨div_nonneg hμ.le (sq_nonneg L), ?_⟩
  rw [sub_self, abs_zero]
  exact div_pos (Real.sqrt_pos.mpr (qviStepDiscriminant_pos hμ hμL hSmall)) (sq_pos_of_pos hL)

end StepCondition

/-! ### 2. Inertial type gradient projection algorithm -/

section ExtrapFactor

/-- The inertial extrapolation coefficient `(1 - 2 * θ) / θ` associated with relaxation parameter
`θ : ℝ`. -/
noncomputable def inertialExtrapFactor (θ : ℝ) : ℝ :=
  (1 - 2 * θ) / θ

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.inertialExtrapFactor`. -/
theorem inertialExtrapFactor_def :
    inertialExtrapFactor = fun θ ↦ (1 - 2 * θ) / θ :=
  rfl

/-- Pointwise formula for `Papers.arxiv_2404_13912.inertialExtrapFactor`. -/
@[grind =]
theorem inertialExtrapFactor_apply (θ : ℝ) :
    inertialExtrapFactor θ = (1 - 2 * θ) / θ :=
  rfl

/-- Initialization identity for the inertial extrapolation step: when `z_{-1} = z_0`, the initial
extrapolated point `z_0 + inertialExtrapFactor θ_{-1} • (z_0 - z_{-1})` equals `z_0` for any
scalar `θPrev : ℝ`. -/
theorem inertialQVIY_init_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {zPrev z₀ : E} (hInit : zPrev = z₀) (θPrev : ℝ) :
    z₀ + inertialExtrapFactor θPrev • (z₀ - zPrev) = z₀ := by
  rw [hInit, sub_self, smul_zero, add_zero]

end ExtrapFactor

section InertialAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled iterate pair `(x_k, z_k)` of the inertial gradient projection algorithm for
$\mathrm{QVI}(K, A)$ with step size `γ : ℝ`, relaxation sequence `θ : ℕ → ℝ`, and initial point
`z₀ : H` (`z_{-1} = z_0`). -/
noncomputable def inertialQVIPair (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) :
    ℕ → H × H
  | 0 => (Metric.nearestPointProj (K z₀) (z₀ - γ • A z₀), z₀)
  | k + 1 =>
      let p := inertialQVIPair K A γ θ z₀ k
      let zNext := (1 - θ k) • p.2 + θ k • p.1
      let y := zNext + inertialExtrapFactor (θ k) • (zNext - p.2)
      (Metric.nearestPointProj (K y) (y - γ • A y), zNext)

/-- Stepwise definitional equation for `Papers.arxiv_2404_13912.inertialQVIPair`. -/
theorem inertialQVIPair_def (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) :
    ∀ k : ℕ,
      inertialQVIPair K A γ θ z₀ k =
        match k with
        | 0 => (Metric.nearestPointProj (K z₀) (z₀ - γ • A z₀), z₀)
        | m + 1 =>
            let p := inertialQVIPair K A γ θ z₀ m
            let zNext := (1 - θ m) • p.2 + θ m • p.1
            let y := zNext + inertialExtrapFactor (θ m) • (zNext - p.2)
            (Metric.nearestPointProj (K y) (y - γ • A y), zNext)
  | 0 => rfl
  | _ + 1 => rfl

/-- Projected iterate sequence `x_k` generated by the inertial gradient projection algorithm for
$\mathrm{QVI}(K, A)$. -/
noncomputable def inertialQVIX (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : H :=
  (inertialQVIPair K A γ θ z₀ k).1

/-- Definitional unfolding of `Papers.arxiv_2404_13912.inertialQVIX`. -/
theorem inertialQVIX_def (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIX K A γ θ z₀ k = (inertialQVIPair K A γ θ z₀ k).1 :=
  rfl

/-- Averaged iterate sequence `z_k` generated by the inertial gradient projection algorithm for
$\mathrm{QVI}(K, A)$. -/
noncomputable def inertialQVIZ (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : H :=
  (inertialQVIPair K A γ θ z₀ k).2

/-- Definitional unfolding of `Papers.arxiv_2404_13912.inertialQVIZ`. -/
theorem inertialQVIZ_def (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIZ K A γ θ z₀ k = (inertialQVIPair K A γ θ z₀ k).2 :=
  rfl

/-- Extrapolated sequence `y_k = z_{k + 1} + inertialExtrapFactor (θ k) • (z_{k + 1} - z_k)` of
the inertial gradient projection algorithm for $\mathrm{QVI}(K, A)$ for `k ≥ 0`. -/
noncomputable def inertialQVIY (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : H :=
  inertialQVIZ K A γ θ z₀ (k + 1) +
    inertialExtrapFactor (θ k) •
      (inertialQVIZ K A γ θ z₀ (k + 1) - inertialQVIZ K A γ θ z₀ k)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.inertialQVIY`. -/
theorem inertialQVIY_def (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) :
    inertialQVIY K A γ θ z₀ = fun k ↦
      inertialQVIZ K A γ θ z₀ (k + 1) +
        inertialExtrapFactor (θ k) •
          (inertialQVIZ K A γ θ z₀ (k + 1) - inertialQVIZ K A γ θ z₀ k) :=
  rfl

/-- Initial value `z_0 = z₀` of `Papers.arxiv_2404_13912.inertialQVIZ`. -/
@[simp, grind =]
theorem inertialQVIZ_zero (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) :
    inertialQVIZ K A γ θ z₀ 0 = z₀ :=
  rfl

/-- Initial projected iterate `x_0 = P_{K(z_0)}(z_0 - γ • A(z_0))` of
`Papers.arxiv_2404_13912.inertialQVIX`. -/
@[simp, grind =]
theorem inertialQVIX_zero (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) :
    inertialQVIX K A γ θ z₀ 0 = Metric.nearestPointProj (K z₀) (z₀ - γ • A z₀) :=
  rfl

/-- Recursive averaging update `z_{k + 1} = (1 - θ_k) • z_k + θ_k • x_k` for
`Papers.arxiv_2404_13912.inertialQVIZ`. -/
@[simp, grind =]
theorem inertialQVIZ_succ (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIZ K A γ θ z₀ (k + 1) =
      (1 - θ k) • inertialQVIZ K A γ θ z₀ k + θ k • inertialQVIX K A γ θ z₀ k :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.inertialQVIY`. -/
@[simp, grind =]
theorem inertialQVIY_apply (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIY K A γ θ z₀ k =
      inertialQVIZ K A γ θ z₀ (k + 1) +
        inertialExtrapFactor (θ k) •
          (inertialQVIZ K A γ θ z₀ (k + 1) - inertialQVIZ K A γ θ z₀ k) :=
  rfl

/-- Recursive projected-gradient update `x_{k + 1} = P_{K(y_k)}(y_k - γ • A(y_k))` for
`Papers.arxiv_2404_13912.inertialQVIX`. -/
@[simp, grind =]
theorem inertialQVIX_succ (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIX K A γ θ z₀ (k + 1) =
      Metric.nearestPointProj (K (inertialQVIY K A γ θ z₀ k))
        (inertialQVIY K A γ θ z₀ k - γ • A (inertialQVIY K A γ θ z₀ k)) :=
  rfl

/-- Reformulation of `x_0` as `qviForwardBackward K A γ z₀`. -/
theorem inertialQVIX_zero_eq_qviForwardBackward (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ)
    (z₀ : H) :
    inertialQVIX K A γ θ z₀ 0 = qviForwardBackward K A γ z₀ :=
  rfl

/-- Reformulation of `x_{k + 1}` as `qviForwardBackward K A γ (inertialQVIY K A γ θ z₀ k)`. -/
theorem inertialQVIX_succ_eq_qviForwardBackward (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ)
    (z₀ : H) (k : ℕ) :
    inertialQVIX K A γ θ z₀ (k + 1) = qviForwardBackward K A γ (inertialQVIY K A γ θ z₀ k) :=
  rfl

end InertialAlgorithm

/-! ### 3. Range of the inertial factor and special parameter regimes -/

section ExtrapFactorProperties

/-- For every `θ ∈ (0, 1)`, the inertial extrapolation factor `(1 - 2 * θ) / θ` exceeds `-1`. -/
theorem inertialExtrapFactor_gt_neg_one {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    -1 < inertialExtrapFactor θ := by
  rw [inertialExtrapFactor_apply, lt_div_iff₀ hθ.1]
  linarith [hθ.2]

/-- The inertial extrapolation map `θ ↦ (1 - 2 * θ) / θ` restricts to a bijection from `(0, 1)`
onto `(-1, +∞)`, with inverse `t ↦ 1 / (t + 2)`. -/
theorem bijOn_inertialExtrapFactor_Ioo :
    BijOn inertialExtrapFactor (Ioo (0 : ℝ) 1) (Ioi (-1 : ℝ)) := by
  have hleft : ∀ θ ∈ Ioo (0 : ℝ) 1, 1 / (inertialExtrapFactor θ + 2) = θ := by
    intro θ hθ
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    have hden : inertialExtrapFactor θ + 2 ≠ 0 := by
      have hgt : -1 < inertialExtrapFactor θ := inertialExtrapFactor_gt_neg_one hθ
      linarith
    rw [inertialExtrapFactor_apply]
    field_simp [hθ0, hden]
    ring
  refine ⟨fun _ hθ ↦ inertialExtrapFactor_gt_neg_one hθ, ?_, ?_⟩
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    calc θ₁ = 1 / (inertialExtrapFactor θ₁ + 2) := (hleft θ₁ hθ₁).symm
      _ = 1 / (inertialExtrapFactor θ₂ + 2) := by rw [heq]
      _ = θ₂ := hleft θ₂ hθ₂
  · intro t ht
    rw [mem_Ioi] at ht
    have htpos : 0 < t + 2 := by linarith
    have ht2 : t + 2 ≠ 0 := htpos.ne'
    refine ⟨1 / (t + 2), ⟨div_pos one_pos htpos, (div_lt_one htpos).mpr (by linarith)⟩, ?_⟩
    rw [inertialExtrapFactor_apply]
    field_simp [ht2]
    ring

/-- When `θ ∈ (1 / 2, 1)`, the inertial extrapolation factor lies in the negative interval
`(-1, 0)`. -/
theorem inertialExtrapFactor_mem_Ioo_neg_one_zero {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) 1) :
    inertialExtrapFactor θ ∈ Ioo (-1 : ℝ) 0 := by
  have hpos : 0 < θ := by linarith [hθ.1]
  refine ⟨inertialExtrapFactor_gt_neg_one ⟨hpos, hθ.2⟩, ?_⟩
  rw [inertialExtrapFactor_apply]
  exact div_neg_of_neg_of_pos (by linarith [hθ.1]) hpos

/-- When `θ ∈ (0, 1 / 2)`, the inertial extrapolation factor is strictly positive. -/
theorem inertialExtrapFactor_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < inertialExtrapFactor θ := by
  rw [inertialExtrapFactor_apply]
  exact div_pos (by linarith [hθ.2]) hθ.1

/-- When `θ ∈ (0, 1 / 3)`, the inertial extrapolation factor is strictly greater than `1` (lying
outside `[0, 1]`). -/
theorem one_lt_inertialExtrapFactor {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 3)) :
    1 < inertialExtrapFactor θ := by
  rw [inertialExtrapFactor_apply, lt_div_iff₀ hθ.1]
  linarith [hθ.2]

/-- Simp-normal form evaluation of `inertialExtrapFactor` at `3⁻¹`. -/
@[simp]
theorem inertialExtrapFactor_inv_three :
    inertialExtrapFactor (3⁻¹ : ℝ) = 1 := by
  rw [inertialExtrapFactor_apply]
  norm_num

/-- At `θ = 1 / 3`, the inertial extrapolation factor equals `1`. -/
theorem inertialExtrapFactor_one_third :
    inertialExtrapFactor (1 / 3 : ℝ) = 1 := by
  rw [one_div, inertialExtrapFactor_inv_three]

/-- Simp-normal form evaluation of `inertialExtrapFactor` at `2⁻¹`. -/
@[simp]
theorem inertialExtrapFactor_inv_two :
    inertialExtrapFactor (2⁻¹ : ℝ) = 0 := by
  rw [inertialExtrapFactor_apply]
  norm_num

/-- At `θ = 1 / 2`, the inertial extrapolation factor vanishes. -/
theorem inertialExtrapFactor_one_half :
    inertialExtrapFactor (1 / 2 : ℝ) = 0 := by
  rw [one_div, inertialExtrapFactor_inv_two]

end ExtrapFactorProperties

section SpecialRegimes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For the constant schedule `θ_k = 1 / 3`, the extrapolated point becomes the reflection
`y_k = 2 • z_{k + 1} - z_k`. -/
theorem inertialQVIY_const_one_third (K : H → Set H) (A : H → H) (γ : ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIY K A γ (fun _ ↦ (1 / 3 : ℝ)) z₀ k =
      (2 : ℝ) • inertialQVIZ K A γ (fun _ ↦ (1 / 3 : ℝ)) z₀ (k + 1) -
        inertialQVIZ K A γ (fun _ ↦ (1 / 3 : ℝ)) z₀ k := by
  rw [inertialQVIY_apply, inertialExtrapFactor_one_third, one_smul, two_smul]
  abel

/-- For the constant schedule `θ_k = 1 / 3`, the averaged iterate satisfies
`z_{k + 1} = (2 / 3) • z_k + (1 / 3) • x_k`. -/
theorem inertialQVIZ_succ_const_one_third (K : H → Set H) (A : H → H) (γ : ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIZ K A γ (fun _ ↦ (1 / 3 : ℝ)) z₀ (k + 1) =
      (2 / 3 : ℝ) • inertialQVIZ K A γ (fun _ ↦ (1 / 3 : ℝ)) z₀ k +
        (1 / 3 : ℝ) • inertialQVIX K A γ (fun _ ↦ (1 / 3 : ℝ)) z₀ k := by
  rw [inertialQVIZ_succ]
  norm_num

/-- For the constant schedule `θ_k = 1 / 2`, the inertial extrapolation term vanishes and
`y_k = z_{k + 1}`. -/
theorem inertialQVIY_const_one_half (K : H → Set H) (A : H → H) (γ : ℝ) (z₀ : H) (k : ℕ) :
    inertialQVIY K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ k =
      inertialQVIZ K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ (k + 1) := by
  rw [inertialQVIY_apply, inertialExtrapFactor_one_half, zero_smul, add_zero]

/-- For the constant schedule `θ_k = 1 / 2`, the recursion reduces to the half-averaged
relaxed projection iteration
`z_{k + 2} = (1 / 2) • z_{k + 1} + (1 / 2) • P_{K(z_{k + 1})}(z_{k + 1} - γ • A(z_{k + 1}))`. -/
theorem inertialQVIZ_succ_succ_const_one_half (K : H → Set H) (A : H → H) (γ : ℝ) (z₀ : H)
    (k : ℕ) :
    inertialQVIZ K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ (k + 2) =
      (1 / 2 : ℝ) • inertialQVIZ K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ (k + 1) +
        (1 / 2 : ℝ) •
          Metric.nearestPointProj
            (K (inertialQVIZ K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ (k + 1)))
            (inertialQVIZ K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ (k + 1) -
              γ • A (inertialQVIZ K A γ (fun _ ↦ (1 / 2 : ℝ)) z₀ (k + 1))) := by
  rw [inertialQVIZ_succ, inertialQVIX_succ, inertialQVIY_const_one_half]
  norm_num

end SpecialRegimes

/-! ### 4. Lyapunov contraction and linear convergence -/

section StepBetaAndLyapunovRate

/-- Per-step forward-backward contraction modulus
`β = Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) + lam`. -/
noncomputable def inertialQVIStepBeta (μ L lam γ : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) + lam

/-- Definitional unfolding of `Papers.arxiv_2404_13912.inertialQVIStepBeta`. -/
theorem inertialQVIStepBeta_def (μ L lam γ : ℝ) :
    inertialQVIStepBeta μ L lam γ = Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) + lam :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2404_13912.inertialQVIStepBeta` whenever `0 ≤ lam`. -/
theorem inertialQVIStepBeta_nonneg {μ L lam γ : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ inertialQVIStepBeta μ L lam γ :=
  add_nonneg (Real.sqrt_nonneg _) hlam

/-- Strict contraction `inertialQVIStepBeta μ L lam γ < 1` under `0 < μ ≤ L`,
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, and `SatisfiesQVIStepCondition μ L lam γ`. -/
theorem inertialQVIStepBeta_lt_one {μ L lam γ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1)
    (hγ : SatisfiesQVIStepCondition μ L lam γ) :
    inertialQVIStepBeta μ L lam γ < 1 := by
  rw [inertialQVIStepBeta_def, add_comm]
  exact (qviStepWindow_iff hμ hμL hSmall).mp hγ.2

/-- Sharp per-step squared-norm Lyapunov contraction factor
`max (β ^ 2 + b * (1 - β ^ 2)) (β ^ 2 + (1 - a) * (1 - β ^ 2))`. -/
def inertialQVILyapunovRate (β a b : ℝ) : ℝ :=
  max (β ^ 2 + b * (1 - β ^ 2)) (β ^ 2 + (1 - a) * (1 - β ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2404_13912.inertialQVILyapunovRate`. -/
theorem inertialQVILyapunovRate_def (β a b : ℝ) :
    inertialQVILyapunovRate β a b =
      max (β ^ 2 + b * (1 - β ^ 2)) (β ^ 2 + (1 - a) * (1 - β ^ 2)) :=
  rfl

/-- Strict positivity of `Papers.arxiv_2404_13912.inertialQVILyapunovRate` for `0 ≤ β < 1` and `0
< a ≤ b`. -/
theorem inertialQVILyapunovRate_pos {β a b : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ha : 0 < a) (hab : a ≤ b) :
    0 < inertialQVILyapunovRate β a b := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hβ_sq : β ^ 2 < 1 := by
    have hpow : β ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hβ1 hβ0 two_ne_zero
    linarith
  have hleft : 0 < β ^ 2 + b * (1 - β ^ 2) := by
    nlinarith [sq_nonneg β]
  exact lt_of_lt_of_le hleft (le_max_left _ _)

/-- Strict upper bound `inertialQVILyapunovRate β a b < 1` for `0 ≤ β < 1` and `0 < a`, `b < 1`. -/
theorem inertialQVILyapunovRate_lt_one {β a b : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ha : 0 < a) (hb : b < 1) :
    inertialQVILyapunovRate β a b < 1 := by
  have hβ_sq : β ^ 2 < 1 := by
    have hpow : β ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hβ1 hβ0 two_ne_zero
    linarith
  rw [inertialQVILyapunovRate_def]
  refine max_lt ?_ ?_
  · nlinarith
  · nlinarith

end StepBetaAndLyapunovRate

section InnerProductIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Whenever `θ k ≠ 0`, the extrapolated point `y_k` equals the convex-type combination
`(1 - θ k) • x_k + θ k • z_k`. -/
theorem inertialQVIY_eq_convex_comb (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ : H)
    {k : ℕ} (hθ : θ k ≠ 0) :
    inertialQVIY K A γ θ z₀ k =
      (1 - θ k) • inertialQVIX K A γ θ z₀ k + θ k • inertialQVIZ K A γ θ z₀ k := by
  set xk : H := inertialQVIX K A γ θ z₀ k
  set zk : H := inertialQVIZ K A γ θ z₀ k
  have hdiff : ((1 - θ k) • zk + θ k • xk) - zk = θ k • (xk - zk) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hmul : inertialExtrapFactor (θ k) * θ k = 1 - 2 * θ k := by
    rw [inertialExtrapFactor_apply]
    exact div_mul_cancel₀ (1 - 2 * θ k) hθ
  rw [inertialQVIY_apply, inertialQVIZ_succ]
  change ((1 - θ k) • zk + θ k • xk) +
      inertialExtrapFactor (θ k) • (((1 - θ k) • zk + θ k • xk) - zk) =
    (1 - θ k) • xk + θ k • zk
  have h1 : (1 - θ k) • zk = zk - θ k • zk := by rw [sub_smul, one_smul]
  have h2 : (1 - θ k) • xk = xk - θ k • xk := by rw [sub_smul, one_smul]
  have h3 : (1 - 2 * θ k) • (xk - zk) =
      (xk - (θ k • xk + θ k • xk)) - (zk - (θ k • zk + θ k • zk)) := by
    rw [two_mul, smul_sub, sub_smul, sub_smul, add_smul, add_smul, one_smul, one_smul]
  rw [hdiff, smul_smul, hmul, h1, h2, h3]
  abel

/-- Affine norm-square identity for `y_k - w` whenever `θ k ≠ 0`:
`‖y_k - w‖ ^ 2 = (1 - θ k) * ‖x_k - w‖ ^ 2 + θ k * ‖z_k - w‖ ^ 2 -`
`θ k * (1 - θ k) * ‖x_k - z_k‖ ^ 2`. -/
theorem norm_inertialQVIY_sub_sq (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ w : H)
    {k : ℕ} (hθ : θ k ≠ 0) :
    ‖inertialQVIY K A γ θ z₀ k - w‖ ^ 2 =
      (1 - θ k) * ‖inertialQVIX K A γ θ z₀ k - w‖ ^ 2 +
        θ k * ‖inertialQVIZ K A γ θ z₀ k - w‖ ^ 2 -
        θ k * (1 - θ k) *
          ‖inertialQVIX K A γ θ z₀ k - inertialQVIZ K A γ θ z₀ k‖ ^ 2 := by
  set xk : H := inertialQVIX K A γ θ z₀ k
  set zk : H := inertialQVIZ K A γ θ z₀ k
  have hsub : ((1 - θ k) • xk + θ k • zk) - w =
      (1 - θ k) • (xk - w) + θ k • (zk - w) := by
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hxz : (xk - w) - (zk - w) = xk - zk := by abel
  rw [inertialQVIY_eq_convex_comb K A γ θ z₀ hθ, hsub,
    norm_one_sub_smul_add_smul_sq (θ k) (xk - w) (zk - w), hxz]

/-- Affine norm-square identity for `z_{k + 1} - w`:
`‖z_{k + 1} - w‖ ^ 2 = (1 - θ k) * ‖z_k - w‖ ^ 2 + θ k * ‖x_k - w‖ ^ 2 -`
`θ k * (1 - θ k) * ‖x_k - z_k‖ ^ 2`. -/
theorem norm_inertialQVIZ_succ_sub_sq (K : H → Set H) (A : H → H) (γ : ℝ) (θ : ℕ → ℝ) (z₀ w : H)
    (k : ℕ) :
    ‖inertialQVIZ K A γ θ z₀ (k + 1) - w‖ ^ 2 =
      (1 - θ k) * ‖inertialQVIZ K A γ θ z₀ k - w‖ ^ 2 +
        θ k * ‖inertialQVIX K A γ θ z₀ k - w‖ ^ 2 -
        θ k * (1 - θ k) *
          ‖inertialQVIX K A γ θ z₀ k - inertialQVIZ K A γ θ z₀ k‖ ^ 2 := by
  set xk : H := inertialQVIX K A γ θ z₀ k
  set zk : H := inertialQVIZ K A γ θ z₀ k
  have hsub : ((1 - θ k) • zk + θ k • xk) - w =
      (1 - θ k) • (zk - w) + θ k • (xk - w) := by
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hzx : (zk - w) - (xk - w) = zk - xk := by abel
  rw [inertialQVIZ_succ, hsub, norm_one_sub_smul_add_smul_sq (θ k) (zk - w) (xk - w), hzx,
    norm_sub_rev zk xk]

/-- Zarantonello squared-norm bound on the forward step residual:
`‖y_k - xStar + γ • (A xStar - A y_k)‖ ^ 2 ≤`
`(1 - 2 * μ * γ + γ ^ 2 * L ^ 2) * ‖y_k - xStar‖ ^ 2`. -/
theorem norm_inertialQVIY_sub_add_smul_sq_le (K : H → Set H) {A : H → H} {μ L γ : ℝ}
    (θ : ℕ → ℝ) (z₀ xStar : H)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hγ : 0 ≤ γ) (k : ℕ) :
    ‖inertialQVIY K A γ θ z₀ k - xStar + γ • (A xStar - A (inertialQVIY K A γ θ z₀ k))‖ ^ 2 ≤
      (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) * ‖inertialQVIY K A γ θ z₀ k - xStar‖ ^ 2 := by
  set yk : H := inertialQVIY K A γ θ z₀ k
  have hvec : yk - xStar + γ • (A xStar - A yk) = (yk - xStar) - γ • (A yk - A xStar) := by
    rw [smul_sub, smul_sub]
    abel
  have hmono : μ * ‖yk - xStar‖ ^ 2 ≤ ⟪A yk - A xStar, yk - xStar⟫_ℝ :=
    isStronglyMonotoneOperator_iff.mp hStrong yk xStar
  have hLipSq : ‖A yk - A xStar‖ ^ 2 ≤ L ^ 2 * ‖yk - xStar‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hLip yk xStar) 2
    rwa [mul_pow] at h
  rw [hvec, norm_sub_sq_real (yk - xStar) (γ • (A yk - A xStar)), real_inner_smul_right,
    real_inner_comm (A yk - A xStar) (yk - xStar), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [sq_nonneg γ]

/-- In any nontrivial real inner product space, the strong-monotonicity modulus `μ` of an
`L`-Lipschitz operator `A` satisfies `μ ≤ L`. -/
theorem le_lipschitz_of_isStronglyMonotoneOperator [Nontrivial H] {μ L : ℝ} {A : H → H}
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    μ ≤ L := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne H
  have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
  exact le_of_mul_le_mul_right ((hStrong.mul_norm_sub_le u v).trans (hLip u v)) hpos

end InnerProductIdentities

section GeomConvergenceHelper

private lemma sqrt_pow_of_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    Real.sqrt (r ^ k) = Real.sqrt r ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hr m), ih, pow_succ]

private lemma tendsto_of_norm_sub_le_geom {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    {xStar : E} {C q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hbound : ∀ k : ℕ, ‖u k - xStar‖ ≤ C * q ^ k) :
    Tendsto u atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C

end GeomConvergenceHelper

section LinearConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected triangle-and-nonexpansiveness bound splitting `‖x_{k + 1} - xStar‖` into the
parametric projection drift `lam * ‖y_k - xStar‖` and the forward step residual
`‖y_k - xStar + γ • (A xStar - A y_k)‖`. -/
theorem norm_inertialQVIX_succ_sub_le_add {K : H → Set H} {A : H → H} {lam γ : ℝ}
    (θ : ℕ → ℝ) (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hxStar : IsQuasiVariationalInequalitySol K A xStar) (k : ℕ) :
    ‖inertialQVIX K A γ θ z₀ (k + 1) - xStar‖ ≤
      lam * ‖inertialQVIY K A γ θ z₀ k - xStar‖ +
        ‖inertialQVIY K A γ θ z₀ k - xStar + γ • (A xStar - A (inertialQVIY K A γ θ z₀ k))‖ := by
  set yk : H := inertialQVIY K A γ θ z₀ k
  have hFix : xStar = Metric.nearestPointProj (K xStar) (xStar - γ • A xStar) := by
    rw [← qviForwardBackward_apply]
    exact (isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
      (hK_ne xStar) (hK_closed xStar) (hK_conv xStar) hγ).mp hxStar
  rw [inertialQVIX_succ]
  nth_rw 1 [hFix]
  have htri :=
    norm_sub_le_norm_sub_add_norm_sub
      (Metric.nearestPointProj (K yk) (yk - γ • A yk))
      (Metric.nearestPointProj (K xStar) (yk - γ • A yk))
      (Metric.nearestPointProj (K xStar) (xStar - γ • A xStar))
  have h1 := hProj yk xStar (yk - γ • A yk)
  have h2 :=
    norm_nearestPointProj_sub_le_of_isClosed_convex (hK_ne xStar) (hK_closed xStar)
      (hK_conv xStar) (yk - γ • A yk) (xStar - γ • A xStar)
  have hvec : (yk - γ • A yk) - (xStar - γ • A xStar) = yk - xStar + γ • (A xStar - A yk) := by
    rw [smul_sub]
    abel
  rw [hvec] at h2
  linarith

/-- Initial forward-backward error bound
`‖x_0 - xStar‖ ≤ inertialQVIStepBeta μ L lam γ * ‖z₀ - xStar‖` at any solution `xStar` of
$\mathrm{QVI}(K, A)$. -/
theorem norm_inertialQVIX_zero_sub_le {K : H → Set H} {A : H → H} {μ L lam γ : ℝ}
    (θ : ℕ → ℝ) (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hxStar : IsQuasiVariationalInequalitySol K A xStar) :
    ‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ≤ inertialQVIStepBeta μ L lam γ * ‖z₀ - xStar‖ := by
  have hFix : xStar = qviForwardBackward K A γ xStar :=
    (isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
      (hK_ne xStar) (hK_closed xStar) (hK_conv xStar) hγ).mp hxStar
  rw [inertialQVIX_zero_eq_qviForwardBackward]
  nth_rw 1 [hFix]
  rw [inertialQVIStepBeta_def, add_comm]
  exact norm_qviForwardBackward_sub_le hK_ne hK_closed hK_conv hStrong hLip hγ.le hProj z₀ xStar

/-- Per-step forward-backward error bound
`‖x_{k + 1} - xStar‖ ≤ inertialQVIStepBeta μ L lam γ * ‖y_k - xStar‖` at any solution `xStar` of
$\mathrm{QVI}(K, A)$. -/
theorem norm_inertialQVIX_succ_sub_le {K : H → Set H} {A : H → H} {μ L lam γ : ℝ}
    (θ : ℕ → ℝ) (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hxStar : IsQuasiVariationalInequalitySol K A xStar) (k : ℕ) :
    ‖inertialQVIX K A γ θ z₀ (k + 1) - xStar‖ ≤
      inertialQVIStepBeta μ L lam γ * ‖inertialQVIY K A γ θ z₀ k - xStar‖ := by
  have hFix : xStar = qviForwardBackward K A γ xStar :=
    (isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
      (hK_ne xStar) (hK_closed xStar) (hK_conv xStar) hγ).mp hxStar
  rw [inertialQVIX_succ_eq_qviForwardBackward]
  nth_rw 1 [hFix]
  rw [inertialQVIStepBeta_def, add_comm]
  exact norm_qviForwardBackward_sub_le hK_ne hK_closed hK_conv hStrong hLip hγ.le hProj
    (inertialQVIY K A γ θ z₀ k) xStar

/-- One-step contraction of the coupled squared-norm Lyapunov functional
`‖x_k - xStar‖ ^ 2 + ‖z_k - xStar‖ ^ 2` with rate
`inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b`. -/
theorem inertialQVI_lyapunov_succ_le {K : H → Set H} {A : H → H} {μ L lam a b γ : ℝ}
    {θ : ℕ → ℝ} (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hβ : inertialQVIStepBeta μ L lam γ ≤ 1)
    (ha : 0 < a) (hb : b ≤ 1) {k : ℕ} (hθ : θ k ∈ Icc a b)
    (hxStar : IsQuasiVariationalInequalitySol K A xStar) :
    ‖inertialQVIX K A γ θ z₀ (k + 1) - xStar‖ ^ 2 +
        ‖inertialQVIZ K A γ θ z₀ (k + 1) - xStar‖ ^ 2 ≤
      inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b *
        (‖inertialQVIX K A γ θ z₀ k - xStar‖ ^ 2 +
          ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ^ 2) := by
  set β : ℝ := inertialQVIStepBeta μ L lam γ
  set ρ : ℝ := inertialQVILyapunovRate β a b
  have hβ0 : 0 ≤ β := inertialQVIStepBeta_nonneg hlam
  have hβ_sq : β ^ 2 ≤ 1 := by
    have hpow : β ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
    linarith
  have hθ_pos : 0 < θ k := lt_of_lt_of_le ha hθ.1
  have hθ_le_one : θ k ≤ 1 := hθ.2.trans hb
  have hx_step :=
    norm_inertialQVIX_succ_sub_le θ z₀ hK_ne hK_closed hK_conv hStrong hLip hProj hγ hxStar k
  have hx_sq : ‖inertialQVIX K A γ θ z₀ (k + 1) - xStar‖ ^ 2 ≤
      β ^ 2 * ‖inertialQVIY K A γ θ z₀ k - xStar‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hx_step 2
    rwa [mul_pow] at hpow
  have hy_sq := norm_inertialQVIY_sub_sq K A γ θ z₀ xStar hθ_pos.ne'
  have hz_sq := norm_inertialQVIZ_succ_sub_sq K A γ θ z₀ xStar k
  have hdiss : 0 ≤ θ k * (1 - θ k) * (1 + β ^ 2) *
      ‖inertialQVIX K A γ θ z₀ k - inertialQVIZ K A γ θ z₀ k‖ ^ 2 := by
    have h1 : 0 ≤ 1 - θ k := sub_nonneg.mpr hθ_le_one
    have h2 : 0 ≤ 1 + β ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ_pos.le h1) h2) (sq_nonneg _)
  have hc1 : β ^ 2 + θ k * (1 - β ^ 2) ≤ ρ := by
    have hle : β ^ 2 + θ k * (1 - β ^ 2) ≤ β ^ 2 + b * (1 - β ^ 2) := by
      nlinarith [hθ.2]
    exact hle.trans (le_max_left _ _)
  have hc2 : β ^ 2 + (1 - θ k) * (1 - β ^ 2) ≤ ρ := by
    have hle : β ^ 2 + (1 - θ k) * (1 - β ^ 2) ≤ β ^ 2 + (1 - a) * (1 - β ^ 2) := by
      nlinarith [hθ.1]
    exact hle.trans (le_max_right _ _)
  have hnx : 0 ≤ ‖inertialQVIX K A γ θ z₀ k - xStar‖ ^ 2 := sq_nonneg _
  have hnz : 0 ≤ ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Iterated `k`-step contraction of the coupled squared-norm Lyapunov functional
`‖x_k - xStar‖ ^ 2 + ‖z_k - xStar‖ ^ 2`. -/
theorem inertialQVI_lyapunov_le_pow {K : H → Set H} {A : H → H} {μ L lam a b γ : ℝ}
    {θ : ℕ → ℝ} (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hβ : inertialQVIStepBeta μ L lam γ < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hxStar : IsQuasiVariationalInequalitySol K A xStar) (k : ℕ) :
    ‖inertialQVIX K A γ θ z₀ k - xStar‖ ^ 2 +
        ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ^ 2 ≤
      inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b ^ k *
        (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) := by
  have hρ_pos : 0 < inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b :=
    inertialQVILyapunovRate_pos (inertialQVIStepBeta_nonneg hlam) hβ ha hab
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hstep :=
        inertialQVI_lyapunov_succ_le z₀ hK_ne hK_closed hK_conv hStrong hLip hlam hProj hγ hβ.le
          ha hb.le (hθ k) hxStar
      calc ‖inertialQVIX K A γ θ z₀ (k + 1) - xStar‖ ^ 2 +
              ‖inertialQVIZ K A γ θ z₀ (k + 1) - xStar‖ ^ 2
          ≤ inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b *
              (‖inertialQVIX K A γ θ z₀ k - xStar‖ ^ 2 +
                ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ^ 2) := hstep
        _ ≤ inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b *
              (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b ^ k *
                (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b ^ (k + 1) *
              (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) := by ring

/-- Geometric error bound on the projected iterate sequence `x_k` with rate
`Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b)`. -/
theorem norm_inertialQVIX_sub_le_geom {K : H → Set H} {A : H → H} {μ L lam a b γ : ℝ}
    {θ : ℕ → ℝ} (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hβ : inertialQVIStepBeta μ L lam γ < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hxStar : IsQuasiVariationalInequalitySol K A xStar) (k : ℕ) :
    ‖inertialQVIX K A γ θ z₀ k - xStar‖ ≤
      Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) *
        Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ^ k := by
  set ρ : ℝ := inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b
  have hρ : 0 ≤ ρ :=
    (inertialQVILyapunovRate_pos (inertialQVIStepBeta_nonneg hlam) hβ ha hab).le
  have hlyap :=
    inertialQVI_lyapunov_le_pow z₀ hK_ne hK_closed hK_conv hStrong hLip hlam hProj hγ hβ ha hab
      hb hθ hxStar k
  have hx_le : ‖inertialQVIX K A γ θ z₀ k - xStar‖ ^ 2 ≤
      ρ ^ k * (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hlyap
  calc ‖inertialQVIX K A γ θ z₀ k - xStar‖
      = Real.sqrt (‖inertialQVIX K A γ θ z₀ k - xStar‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (ρ ^ k * (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2)) :=
        Real.sqrt_le_sqrt hx_le
    _ = Real.sqrt (ρ ^ k) *
          Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) :=
        Real.sqrt_mul (pow_nonneg hρ k) _
    _ = Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) *
          Real.sqrt ρ ^ k := by
        rw [sqrt_pow_of_nonneg hρ k, mul_comm]

/-- Geometric error bound on the averaged iterate sequence `z_k` with rate
`Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b)`. -/
theorem norm_inertialQVIZ_sub_le_geom {K : H → Set H} {A : H → H} {μ L lam a b γ : ℝ}
    {θ : ℕ → ℝ} (z₀ : H) {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hγ : 0 < γ) (hβ : inertialQVIStepBeta μ L lam γ < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ : ∀ k, θ k ∈ Icc a b)
    (hxStar : IsQuasiVariationalInequalitySol K A xStar) (k : ℕ) :
    ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ≤
      Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) *
        Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ^ k := by
  set ρ : ℝ := inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b
  have hρ : 0 ≤ ρ :=
    (inertialQVILyapunovRate_pos (inertialQVIStepBeta_nonneg hlam) hβ ha hab).le
  have hlyap :=
    inertialQVI_lyapunov_le_pow z₀ hK_ne hK_closed hK_conv hStrong hLip hlam hProj hγ hβ ha hab
      hb hθ hxStar k
  have hz_le : ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ^ 2 ≤
      ρ ^ k * (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans hlyap
  calc ‖inertialQVIZ K A γ θ z₀ k - xStar‖
      = Real.sqrt (‖inertialQVIZ K A γ θ z₀ k - xStar‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (ρ ^ k * (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2)) :=
        Real.sqrt_le_sqrt hz_le
    _ = Real.sqrt (ρ ^ k) *
          Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) :=
        Real.sqrt_mul (pow_nonneg hρ k) _
    _ = Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) *
          Real.sqrt ρ ^ k := by
        rw [sqrt_pow_of_nonneg hρ k, mul_comm]

/-- Explicit initial-distance linear rate bound for the inertial gradient projection algorithm
when `0 < μ ≤ L`: the contraction rate
`q = Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b)` lies in `(0, 1)`
and both `‖x_k - xStar‖` and `‖z_k - xStar‖` are bounded above by
`Real.sqrt 2 * ‖z₀ - xStar‖ * q ^ k`. -/
theorem inertialQVI_explicit_rate_bound {K : H → Set H} {A : H → H} {μ L lam a b γ : ℝ}
    {θ : ℕ → ℝ} (z₀ : H) {xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hK_ne : ∀ x, (K x).Nonempty)
    (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hθ : ∀ k, θ k ∈ Icc a b)
    (hγ : SatisfiesQVIStepCondition μ L lam γ)
    (hxStar : IsQuasiVariationalInequalitySol K A xStar) :
    Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k : ℕ,
        ‖inertialQVIX K A γ θ z₀ k - xStar‖ ≤
          Real.sqrt 2 * ‖z₀ - xStar‖ *
            Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ^ k ∧
        ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ≤
          Real.sqrt 2 * ‖z₀ - xStar‖ *
            Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b) ^ k := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hlam2 : lam ≤ 2 := (lt_one_of_add_sqrt_lt_one hSmall).le.trans (by norm_num)
  have hγ_pos : 0 < γ := hγ.gamma_pos hμ hL hlam hlam2
  set β : ℝ := inertialQVIStepBeta μ L lam γ
  have hβ0 : 0 ≤ β := inertialQVIStepBeta_nonneg hlam
  have hβ1 : β < 1 := inertialQVIStepBeta_lt_one hμ hμL hSmall hγ
  set ρ : ℝ := inertialQVILyapunovRate β a b
  have hρ0 : 0 < ρ := inertialQVILyapunovRate_pos hβ0 hβ1 ha hab
  have hρ1 : ρ < 1 := inertialQVILyapunovRate_lt_one hβ0 hβ1 ha hb
  have hq0 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hq1 : Real.sqrt ρ < 1 := by
    calc Real.sqrt ρ < Real.sqrt 1 := Real.sqrt_lt_sqrt hρ0.le hρ1
      _ = 1 := Real.sqrt_one
  have hx0 :=
    norm_inertialQVIX_zero_sub_le θ z₀ hK_ne hK_closed hK_conv hStrong hLip hProj hγ_pos hxStar
  have hx0_sq : ‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 ≤ β ^ 2 * ‖z₀ - xStar‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hx0 2
    rwa [mul_pow] at hpow
  have hβ_sq : β ^ 2 ≤ 1 := by
    have hpow : β ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hβ0 hβ1.le 2
    linarith
  have hC_sq : ‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2 ≤
      2 * ‖z₀ - xStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z₀ - xStar‖]
  have hC : Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2) ≤
      Real.sqrt 2 * ‖z₀ - xStar‖ := by
    calc Real.sqrt (‖inertialQVIX K A γ θ z₀ 0 - xStar‖ ^ 2 + ‖z₀ - xStar‖ ^ 2)
        ≤ Real.sqrt (2 * ‖z₀ - xStar‖ ^ 2) := Real.sqrt_le_sqrt hC_sq
      _ = Real.sqrt 2 * Real.sqrt (‖z₀ - xStar‖ ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ‖z₀ - xStar‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  refine ⟨⟨hq0, hq1⟩, fun k ↦ ?_⟩
  have hqk : 0 ≤ Real.sqrt ρ ^ k := pow_nonneg hq0.le k
  exact
    ⟨(norm_inertialQVIX_sub_le_geom z₀ hK_ne hK_closed hK_conv hStrong hLip hlam hProj hγ_pos hβ1
        ha hab hb hθ hxStar k).trans (mul_le_mul_of_nonneg_right hC hqk),
     (norm_inertialQVIZ_sub_le_geom z₀ hK_ne hK_closed hK_conv hStrong hLip hlam hProj hγ_pos hβ1
        ha hab hb hθ hxStar k).trans (mul_le_mul_of_nonneg_right hC hqk)⟩

/-- **Linear convergence of the inertial type gradient projection algorithm for quasi-variational
inequalities**: in a real Hilbert space `H`, if `A : H → H` is `μ`-strongly monotone (`0 < μ`) and
`L`-Lipschitz (`0 < L`), each `K x` is nonempty, closed, and convex, the parametric projection
`x ↦ Metric.nearestPointProj (K x) z` is `lam`-Lipschitz (`0 ≤ lam`) uniformly in `z` with
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, the relaxation sequence satisfies `θ k ∈ [a, b]` with
`0 < a ≤ b < 1`, and the step size `γ` satisfies `SatisfiesQVIStepCondition μ L lam γ`, then
$\mathrm{QVI}(K, A)$ admits a unique solution `xStar` and both `{x_k}` and `{z_k}` converge
linearly in norm to `xStar`. -/
theorem inertialQVI_linear_convergence
    {K : H → Set H} {A : H → H} {μ L lam a b γ : ℝ} {θ : ℕ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hK_ne : ∀ x, (K x).Nonempty)
    (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hθ : ∀ k, θ k ∈ Icc a b)
    (hγ : SatisfiesQVIStepCondition μ L lam γ)
    (z₀ : H) :
    ∃ xStar : H,
      IsQuasiVariationalInequalitySol K A xStar ∧
      (∀ y, IsQuasiVariationalInequalitySol K A y → y = xStar) ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, ∃ C ≥ 0,
        (∀ k : ℕ,
          ‖inertialQVIX K A γ θ z₀ k - xStar‖ ≤ C * q ^ k ∧
          ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ≤ C * q ^ k) ∧
        Tendsto (inertialQVIX K A γ θ z₀) atTop (𝓝 xStar) ∧
        Tendsto (inertialQVIZ K A γ θ z₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxSol, hxUniq⟩ :=
    existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one
      hμ hL hStrong hLip hK_ne hK_closed hK_conv hlam hProj hSmall
  refine ⟨xStar, hxSol, hxUniq, ?_⟩
  by_cases hN : Nontrivial H
  · have hμL : μ ≤ L := le_lipschitz_of_isStronglyMonotoneOperator hStrong hLip
    obtain ⟨hq, hgeom⟩ :=
      inertialQVI_explicit_rate_bound z₀ hμ hμL hStrong hLip hK_ne hK_closed hK_conv
        hlam hProj hSmall ha hab hb hθ hγ hxSol
    refine ⟨Real.sqrt (inertialQVILyapunovRate (inertialQVIStepBeta μ L lam γ) a b), hq,
      Real.sqrt 2 * ‖z₀ - xStar‖, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _), hgeom,
      tendsto_of_norm_sub_le_geom hq (fun k ↦ (hgeom k).1),
      tendsto_of_norm_sub_le_geom hq (fun k ↦ (hgeom k).2)⟩
  · have hSub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hN
    have hq : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hgeom : ∀ k : ℕ,
        ‖inertialQVIX K A γ θ z₀ k - xStar‖ ≤ (0 : ℝ) * (1 / 2 : ℝ) ^ k ∧
        ‖inertialQVIZ K A γ θ z₀ k - xStar‖ ≤ (0 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      rw [hSub.elim (inertialQVIX K A γ θ z₀ k) xStar,
        hSub.elim (inertialQVIZ K A γ θ z₀ k) xStar]
      simp
    exact ⟨1 / 2, hq, 0, le_rfl, hgeom,
      tendsto_of_norm_sub_le_geom hq (fun k ↦ (hgeom k).1),
      tendsto_of_norm_sub_le_geom hq (fun k ↦ (hgeom k).2)⟩

end LinearConvergence

/-! ### 5. Infinite-dimensional `ℓ²(ℕ)` non-vacuity witness -/

section L2Witness

/-- Non-constant diagonal weight sequence `n ↦ 2 + 1 / (n + 1)` bounded between `2` and `3`. -/
noncomputable def inertialQVIDiagWeight (n : ℕ) : ℝ :=
  2 + 1 / ((n : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2404_13912.inertialQVIDiagWeight`. -/
theorem inertialQVIDiagWeight_def (n : ℕ) :
    inertialQVIDiagWeight n = 2 + 1 / ((n : ℝ) + 1) :=
  rfl

private lemma two_le_inertialQVIDiagWeight (n : ℕ) : 2 ≤ inertialQVIDiagWeight n := by
  rw [inertialQVIDiagWeight_def]
  have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma inertialQVIDiagWeight_le_three (n : ℕ) : inertialQVIDiagWeight n ≤ 3 := by
  rw [inertialQVIDiagWeight_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hn1
  linarith

/-- Pointwise multiplication by `inertialQVIDiagWeight` preserves `Memℓp · 2`. -/
theorem memℓp_inertialQVIDiagWeight_mul (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ inertialQVIDiagWeight n * x n) 2 := by
  refine ((lp.memℓp x).const_smul (3 : ℝ)).mono' fun n ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [two_le_inertialQVIDiagWeight n]),
    Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_right (inertialQVIDiagWeight_le_three n) (norm_nonneg (x n))

/-- Non-scalar strongly monotone Lipschitz diagonal operator
`(A x)_n = (2 + 1 / (n + 1)) * x_n` on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def inertialQVIDiagOp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ inertialQVIDiagWeight n * x n, memℓp_inertialQVIDiagWeight_mul x⟩

/-- Definitional unfolding of `Papers.arxiv_2404_13912.inertialQVIDiagOp`. -/
theorem inertialQVIDiagOp_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    inertialQVIDiagOp x =
      ⟨fun n ↦ inertialQVIDiagWeight n * x n, memℓp_inertialQVIDiagWeight_mul x⟩ :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2404_13912.inertialQVIDiagOp`. -/
@[simp, grind =]
theorem inertialQVIDiagOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    inertialQVIDiagOp x n = inertialQVIDiagWeight n * x n :=
  rfl

/-- The diagonal operator `inertialQVIDiagOp` on `lp (fun _ : ℕ ↦ ℝ) 2` is `2`-strongly
monotone. -/
theorem isStronglyMonotoneOperator_inertialQVIDiagOp :
    IsStronglyMonotoneOperator 2 inertialQVIDiagOp := by
  rw [isStronglyMonotoneOperator_iff]
  intro x y
  rw [← real_inner_self_eq_norm_sq (x - y)]
  have h1 : HasSum (fun n : ℕ ↦ 2 * ⟪(x - y) n, (x - y) n⟫_ℝ) (2 * ⟪x - y, x - y⟫_ℝ) :=
    (lp.hasSum_inner (𝕜 := ℝ) (x - y) (x - y)).mul_left 2
  have h2 : HasSum
      (fun n : ℕ ↦ ⟪(inertialQVIDiagOp x - inertialQVIDiagOp y) n, (x - y) n⟫_ℝ)
      ⟪inertialQVIDiagOp x - inertialQVIDiagOp y, x - y⟫_ℝ :=
    lp.hasSum_inner (𝕜 := ℝ) (inertialQVIDiagOp x - inertialQVIDiagOp y) (x - y)
  refine hasSum_le (fun n ↦ ?_) h1 h2
  simp only [lp.coeFn_sub, Pi.sub_apply, inertialQVIDiagOp_apply, RCLike.inner_apply,
    conj_trivial]
  nlinarith [two_le_inertialQVIDiagWeight n, sq_nonneg (x n - y n)]

/-- The diagonal operator `inertialQVIDiagOp` on `lp (fun _ : ℕ ↦ ℝ) 2` is `3`-Lipschitz. -/
theorem norm_inertialQVIDiagOp_sub_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖inertialQVIDiagOp x - inertialQVIDiagOp y‖ ≤ 3 * ‖x - y‖ := by
  have hsq : ‖inertialQVIDiagOp x - inertialQVIDiagOp y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num,
      ← real_inner_self_eq_norm_sq (inertialQVIDiagOp x - inertialQVIDiagOp y),
      ← real_inner_self_eq_norm_sq (x - y)]
    have h1 :=
      lp.hasSum_inner (𝕜 := ℝ) (inertialQVIDiagOp x - inertialQVIDiagOp y)
        (inertialQVIDiagOp x - inertialQVIDiagOp y)
    have h2 := (lp.hasSum_inner (𝕜 := ℝ) (x - y) (x - y)).mul_left 9
    refine hasSum_le (fun n ↦ ?_) h1 h2
    simp only [lp.coeFn_sub, Pi.sub_apply, inertialQVIDiagOp_apply, RCLike.inner_apply,
      conj_trivial]
    have hw2 : inertialQVIDiagWeight n ^ 2 ≤ 9 := by
      nlinarith [two_le_inertialQVIDiagWeight n, inertialQVIDiagWeight_le_three n]
    calc (inertialQVIDiagWeight n * x n - inertialQVIDiagWeight n * y n) *
            (inertialQVIDiagWeight n * x n - inertialQVIDiagWeight n * y n)
        = inertialQVIDiagWeight n ^ 2 * (x n - y n) ^ 2 := by ring
      _ ≤ 9 * (x n - y n) ^ 2 := mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
      _ = 9 * ((x n - y n) * (x n - y n)) := by ring
  calc ‖inertialQVIDiagOp x - inertialQVIDiagOp y‖
      = Real.sqrt (‖inertialQVIDiagOp x - inertialQVIDiagOp y‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((3 * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 3 * ‖x - y‖ := Real.sqrt_sq (by positivity)

/-- Moving singleton constraint multifunction `x ↦ {(1 / 5) • x + e₀}` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2ContractionShift (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {(1 / 5 : ℝ) • x + lp.single 2 0 (1 : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2404_13912.l2ContractionShift`. -/
theorem l2ContractionShift_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2ContractionShift x = {(1 / 5 : ℝ) • x + lp.single 2 0 (1 : ℝ)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_13912.l2ContractionShift`. -/
@[simp, grind =]
theorem mem_l2ContractionShift_iff {x w : lp (fun _ : ℕ ↦ ℝ) 2} :
    w ∈ l2ContractionShift x ↔ w = (1 / 5 : ℝ) • x + lp.single 2 0 (1 : ℝ) :=
  Iff.rfl

/-- Nearest-point projection onto `l2ContractionShift x` evaluates to
`(1 / 5) • x + lp.single 2 0 1`. -/
@[simp]
theorem nearestPointProj_l2ContractionShift (x z : lp (fun _ : ℕ ↦ ℝ) 2) :
    Metric.nearestPointProj (l2ContractionShift x) z =
      (1 / 5 : ℝ) • x + lp.single 2 0 (1 : ℝ) := by
  rw [l2ContractionShift_def, nearestPointProj_singleton]

/-- Exact `(1 / 5)`-Lipschitz parametric projection sensitivity of `l2ContractionShift`. -/
theorem norm_nearestPointProj_l2ContractionShift_sub (x y z : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖Metric.nearestPointProj (l2ContractionShift x) z -
        Metric.nearestPointProj (l2ContractionShift y) z‖ =
      (1 / 5 : ℝ) * ‖x - y‖ := by
  rw [nearestPointProj_l2ContractionShift, nearestPointProj_l2ContractionShift,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
  norm_num

/-- Alternating relaxation sequence `θ_k = 1 / 4` for even `k` and `θ_k = 3 / 4` for odd `k`,
simultaneously exercising extrapolation factors `> 1` and `< 0`. -/
noncomputable def l2AlternatingTheta (k : ℕ) : ℝ :=
  if Even k then (1 / 4 : ℝ) else (3 / 4 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2404_13912.l2AlternatingTheta`. -/
theorem l2AlternatingTheta_def (k : ℕ) :
    l2AlternatingTheta k = if Even k then (1 / 4 : ℝ) else (3 / 4 : ℝ) :=
  rfl

/-- Every value of `l2AlternatingTheta` lies in `[1 / 4, 3 / 4]`. -/
theorem l2AlternatingTheta_mem_Icc (k : ℕ) :
    l2AlternatingTheta k ∈ Icc (1 / 4 : ℝ) (3 / 4 : ℝ) := by
  rw [l2AlternatingTheta_def]
  split_ifs <;> constructor <;> norm_num

/-- The origin `0 : lp (fun _ : ℕ ↦ ℝ) 2` is not a solution of
$\mathrm{QVI}(\text{l2ContractionShift}, \text{inertialQVIDiagOp})$. -/
theorem not_isQuasiVariationalInequalitySol_l2_zero :
    ¬ IsQuasiVariationalInequalitySol l2ContractionShift inertialQVIDiagOp 0 := by
  rintro ⟨hmem, -⟩
  rw [mem_l2ContractionShift_iff, smul_zero, zero_add] at hmem
  have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (v : ℕ → ℝ) 0) hmem
  simp at h0

/-- Intended-domain infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`:
`inertialQVIDiagOp` (`μ = 2 < L = 3`), `l2ContractionShift` (`lam = 1 / 5 > 0`), step size
`γ = 2 / 9`, initial iterate `z₀ = 0` (which is not a solution), and `l2AlternatingTheta`
(`inertialExtrapFactor (θ 0) = 2 > 1` and `inertialExtrapFactor (θ 1) = -2 / 3 < 0`) jointly
satisfy all hypotheses of `inertialQVI_linear_convergence`. -/
theorem l2_inertialQVI_linear_convergence_witness :
    inertialExtrapFactor (l2AlternatingTheta 0) = 2 ∧
      inertialExtrapFactor (l2AlternatingTheta 1) = -(2 / 3 : ℝ) ∧
      ¬ IsQuasiVariationalInequalitySol l2ContractionShift inertialQVIDiagOp 0 ∧
      ∃ xStar : lp (fun _ : ℕ ↦ ℝ) 2,
        IsQuasiVariationalInequalitySol l2ContractionShift inertialQVIDiagOp xStar ∧
        (∀ y, IsQuasiVariationalInequalitySol l2ContractionShift inertialQVIDiagOp y →
          y = xStar) ∧
        ∃ q ∈ Ioo (0 : ℝ) 1, ∃ C ≥ 0,
          (∀ k : ℕ,
            ‖inertialQVIX l2ContractionShift inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0 k -
                xStar‖ ≤ C * q ^ k ∧
            ‖inertialQVIZ l2ContractionShift inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0 k -
                xStar‖ ≤ C * q ^ k) ∧
          Tendsto
            (inertialQVIX l2ContractionShift inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0)
            atTop (𝓝 xStar) ∧
          Tendsto
            (inertialQVIZ l2ContractionShift inertialQVIDiagOp (2 / 9) l2AlternatingTheta 0)
            atTop (𝓝 xStar) := by
  have hθ0 : inertialExtrapFactor (l2AlternatingTheta 0) = 2 := by
    norm_num [l2AlternatingTheta_def, inertialExtrapFactor_apply]
  have hθ1 : inertialExtrapFactor (l2AlternatingTheta 1) = -(2 / 3 : ℝ) := by
    norm_num [l2AlternatingTheta_def, inertialExtrapFactor_apply]
  have hSmall : (1 / 5 : ℝ) + Real.sqrt (1 - (2 : ℝ) ^ 2 / (3 : ℝ) ^ 2) < 1 := by
    have hlt : Real.sqrt (5 / 9 : ℝ) < 4 / 5 := by
      calc Real.sqrt (5 / 9 : ℝ)
          < Real.sqrt ((4 / 5 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 4 / 5 := Real.sqrt_sq (by norm_num)
    have hrad : (1 : ℝ) - (2 : ℝ) ^ 2 / (3 : ℝ) ^ 2 = 5 / 9 := by norm_num
    rw [hrad]
    linarith
  have hγ : SatisfiesQVIStepCondition 2 3 (1 / 5) (2 / 9) := by
    have hdiv : (2 : ℝ) / (3 : ℝ) ^ 2 = 2 / 9 := by norm_num
    rw [← hdiv]
    exact satisfiesQVIStepCondition_div_sq (by norm_num) (by norm_num) hSmall
  refine ⟨hθ0, hθ1, not_isQuasiVariationalInequalitySol_l2_zero,
    inertialQVI_linear_convergence
      (μ := 2) (L := 3) (lam := 1 / 5) (a := 1 / 4) (b := 3 / 4) (γ := 2 / 9)
      (by norm_num) (by norm_num)
      isStronglyMonotoneOperator_inertialQVIDiagOp
      norm_inertialQVIDiagOp_sub_le
      (fun x ↦ ⟨(1 / 5 : ℝ) • x + lp.single 2 0 (1 : ℝ), rfl⟩)
      (fun _ ↦ isClosed_singleton)
      (fun _ ↦ convex_singleton _)
      (by norm_num)
      (fun x y z ↦ (norm_nearestPointProj_l2ContractionShift_sub x y z).le)
      hSmall
      (by norm_num) (by norm_num) (by norm_num)
      l2AlternatingTheta_mem_Icc
      hγ
      0⟩

end L2Witness

end Papers.arxiv_2404_13912
