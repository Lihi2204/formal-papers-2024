module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Maciej
   Paszyński, Eirik Valseth, "Stabilization of isogeometric finite element method with optimal
   test functions computed from $L_2$ norm residual minimization", arXiv:2411.15565 (v1),
   https://arxiv.org/abs/2411.15565. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Advection–Diffusion Operator, Homogeneous Uniqueness, and First Model Problem

Formalizes the two-dimensional advection–diffusion boundary value problem on $\Omega = (0, 1)^2$,
homogeneous Dirichlet uniqueness via the divergence theorem, and the first exact-solution benchmark
from Section 2.1 of `arXiv:2411.15565v1`:
1. The unit square `unitSquareBox` / `unitSquareOpen`, the advection–diffusion operator
   `advectionDiffusionOp` vs. the literally printed operator `advectionDiffusionPrintedOp` in
   `\label{eq:advection}`, and homogeneous uniqueness `homog_advectionDiffusionOp_eq_zero`.
2. Separable product partial-derivative and advection–diffusion calculus lemmas on
   `EuclideanSpace ℝ (Fin 2)`.
3. The first model problem with $\beta = (1, 1)$ and homogeneous Dirichlet
   boundary conditions (`firstModelFactor`, `firstModelExact`, `firstModelPrinted`), showing that
   $u_{\mathrm{exact}}(x_0, x_1) = \phi_\varepsilon(x_0)\phi_\varepsilon(x_1)$ satisfies
   $(\partial_0 + \partial_1 - \varepsilon \Delta) u_{\mathrm{exact}} =
   \phi_\varepsilon(x_0) + \phi_\varepsilon(x_1) > 0$ on $(0, 1)^2$.

## Main declarations

- `Papers.arxiv_2411_15565.unitSquareBox`,
  `Papers.arxiv_2411_15565.unitSquareOpen`,
  `Papers.arxiv_2411_15565.mem_unitSquareBox_iff`,
  `Papers.arxiv_2411_15565.mem_unitSquareOpen_iff`,
  `Papers.arxiv_2411_15565.mem_frontier_unitSquareBox_iff`,
  `Papers.arxiv_2411_15565.advectionDiffusionOp`,
  `Papers.arxiv_2411_15565.advectionDiffusionPrintedOp`,
  `Papers.arxiv_2411_15565.advectionDiffusionOp_eq_partialDeriv`,
  `Papers.arxiv_2411_15565.homog_advectionDiffusionOp_eq_zero`,
  `Papers.arxiv_2411_15565.advectionDiffusionPrintedOp_ne_advectionDiffusionOp_witness`
- `Papers.arxiv_2411_15565.partialDeriv_prod_separable`,
  `Papers.arxiv_2411_15565.advectionDiffusionOp_separable`,
  `Papers.arxiv_2411_15565.advectionDiffusionPrintedOp_separable`
- `Papers.arxiv_2411_15565.firstModelFactor`,
  `Papers.arxiv_2411_15565.firstModelPrintedFactor`,
  `Papers.arxiv_2411_15565.firstModelExact`,
  `Papers.arxiv_2411_15565.firstModelPrinted`,
  `Papers.arxiv_2411_15565.contDiff_firstModelExact`,
  `Papers.arxiv_2411_15565.contDiff_firstModelPrinted`,
  `Papers.arxiv_2411_15565.advectionDiffusionOp_firstModelExact`,
  `Papers.arxiv_2411_15565.firstModelExact_eq_zero_on_frontier`,
  `Papers.arxiv_2411_15565.firstModelFactor_pos_of_mem_Ioo`,
  `Papers.arxiv_2411_15565.advectionDiffusionOp_firstModelExact_ne_zero_witness`,
  `Papers.arxiv_2411_15565.firstModelPrinted_frontier_ne_zero_witness`,
  `Papers.arxiv_2411_15565.firstModelPrinted_not_homog_lit`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2411.15565v1`), Section 2.1:
- `\label{eq:advection}`: `advectionDiffusionOp`, `advectionDiffusionPrintedOp`,
  `homog_advectionDiffusionOp_eq_zero`,
  `advectionDiffusionPrintedOp_ne_advectionDiffusionOp_witness`.
- `\label{eq:first}` (`First model problem`): `firstModelFactor`, `firstModelPrintedFactor`,
  `firstModelExact`, `firstModelPrinted`, `advectionDiffusionOp_firstModelExact`,
  `firstModelExact_eq_zero_on_frontier`,
  `advectionDiffusionOp_firstModelExact_ne_zero_witness`,
  `firstModelPrinted_frontier_ne_zero_witness`, `firstModelPrinted_not_homog_lit`.

## Formalization Notes

Three discrepancies occur in Section 2.1 of `arXiv:2411.15565v1`:
1. Equation `\label{eq:advection}` prints the second advection term as
   $\beta_y \frac{\partial u}{\partial x}$ instead of $\beta_y \frac{\partial u}{\partial y}$.
2. For the first model problem, any $C^2$ solution of the homogeneous
   advection–diffusion equation with zero Dirichlet boundary conditions vanishes identically on
   $(0, 1)^2$ (`homog_advectionDiffusionOp_eq_zero`). The stated formula
   $u_{\mathrm{exact}}(x_1, x_2) = \phi_\varepsilon(x_1)\phi_\varepsilon(x_2)$ instead satisfies
   $(\partial_x + \partial_y - \varepsilon \Delta) u_{\mathrm{exact}}(x_1, x_2)
   = \phi_\varepsilon(x_1) + \phi_\varepsilon(x_2) > 0$ on $(0, 1)^2$ (since
   $\phi_\varepsilon' - \varepsilon \phi_\varepsilon'' = 1$).
3. Equation `\label{eq:first}` also prints $\exp(\frac{x_2}{\epsilon} - 1)$ instead of
   $\exp(\frac{x_2}{\epsilon}) - 1$ in the second factor, which violates both the PDE and the
   homogeneous Dirichlet condition at $x_2 = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_15565

open InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis Set
open scoped ContDiff Real

/-! ### 1. Unit Square Domain, Advection–Diffusion Operator, and Homogeneous Uniqueness -/

section DomainAndOperator

/-- Closed unit square `[0, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  PDE.euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))

/-- Definitional expansion of `unitSquareBox`. -/
theorem unitSquareBox_def :
    unitSquareBox = PDE.euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

/-- Open unit square `(0, 1)^2` in `EuclideanSpace ℝ (Fin 2)` as `interior unitSquareBox`. -/
def unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior unitSquareBox

/-- Definitional expansion of `unitSquareOpen`. -/
theorem unitSquareOpen_def : unitSquareOpen = interior unitSquareBox := rfl

@[simp, grind =]
theorem mem_unitSquareBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareBox ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
  simp [unitSquareBox_def, PDE.mem_euclideanBox_iff, Fin.forall_fin_two]

@[simp, grind =]
theorem mem_unitSquareOpen_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareOpen ↔ (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) := by
  simp [unitSquareOpen_def, unitSquareBox_def, PDE.interior_euclideanBox,
    Fin.forall_fin_two]

/-- Characterization of `frontier unitSquareBox`: points in `[0, 1]^2` with at least one
coordinate on `{0, 1}`. -/
theorem mem_frontier_unitSquareBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier unitSquareBox ↔
      x ∈ unitSquareBox ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) := by
  rw [unitSquareBox_def, (PDE.isClosed_euclideanBox 0 _).frontier_eq,
    ← unitSquareBox_def, ← unitSquareOpen_def]
  simp only [mem_sdiff, mem_unitSquareBox_iff, mem_unitSquareOpen_iff]
  constructor
  · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩
    refine ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ?_⟩
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h00, h01, h10, h11⟩
    exact hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm h00), lt_of_le_of_ne h0u h01⟩,
      ⟨lt_of_le_of_ne h1l (Ne.symm h10), lt_of_le_of_ne h1u h11⟩⟩
  · rintro ⟨⟨h0, h1⟩, hbd⟩
    refine ⟨⟨h0, h1⟩, fun hint ↦ ?_⟩
    rcases hbd with h | h | h | h <;> linarith [hint.1.1, hint.1.2, hint.2.1, hint.2.2]

/-- Classical advection–diffusion operator
$L_{\varepsilon,\beta} u = \beta_0 \partial_0 u + \beta_1 \partial_1 u - \varepsilon \Delta u$
on `EuclideanSpace ℝ (Fin 2)`. -/
def advectionDiffusionOp (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x - ε * Δ u x

/-- Definitional expansion of `advectionDiffusionOp`. -/
theorem advectionDiffusionOp_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionOp ε β u x =
      β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x - ε * Δ u x :=
  rfl

/-- Literally printed advection–diffusion expression from `\label{eq:advection}`, which writes
$\beta_y \frac{\partial u}{\partial x}$ in the second term. -/
def advectionDiffusionPrintedOp (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 0 u x - ε * Δ u x

/-- Definitional expansion of `advectionDiffusionPrintedOp`. -/
theorem advectionDiffusionPrintedOp_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionPrintedOp ε β u x =
      β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 0 u x - ε * Δ u x :=
  rfl

/-- For `C^2` functions, `advectionDiffusionOp ε β u x` expands in coordinate partial derivatives
as `β 0 * ∂₀ u x + β 1 * ∂₁ u x - ε * (∂₀ ∂₀ u x + ∂₁ ∂₁ u x)`. -/
theorem advectionDiffusionOp_eq_partialDeriv {ε : ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    advectionDiffusionOp ε β u x =
      β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x -
        ε * (PDE.partialDeriv 0 (PDE.partialDeriv 0 u) x +
          PDE.partialDeriv 1 (PDE.partialDeriv 1 u) x) := by
  rw [advectionDiffusionOp_def, PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu,
    Fin.sum_univ_two]

private lemma spatialDiv_spatialGrad_sub_convection {ε : ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    PDE.spatialDiv
        (fun y ↦ ε • (u y • PDE.spatialGrad u y) - ((1 / 2 : ℝ) * (u y) ^ 2) • β) x =
      ε * ‖PDE.spatialGrad u x‖ ^ 2 - u x * advectionDiffusionOp ε β u x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hg : ContDiffAt ℝ 1 (PDE.spatialGrad u) x := by
    have hEq : PDE.spatialGrad u =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap) ∘
          fderiv ℝ u := funext fun y ↦ PDE.spatialGrad_eq_gradient u y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.contDiff).contDiffAt.comp x
        (hu.fderiv_right (m := 1) (by norm_num))
  have hg1 : DifferentiableAt ℝ (PDE.spatialGrad u) x := hg.differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun y ↦ u y • PDE.spatialGrad u y) x := hu1.smul hg1
  have h2 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℝ) * (u y) ^ 2) • β) x :=
    (((hu1.pow 2).const_mul (1 / 2 : ℝ)).smul (differentiableAt_const β))
  have hF_sub : PDE.spatialDiv
        (fun y ↦ ε • (u y • PDE.spatialGrad u y) - ((1 / 2 : ℝ) * (u y) ^ 2) • β) x =
      PDE.spatialDiv (fun y ↦ ε • (u y • PDE.spatialGrad u y)) x -
        PDE.spatialDiv (fun y ↦ ((1 / 2 : ℝ) * (u y) ^ 2) • β) x := by
    simp only [PDE.spatialDiv_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact PDE.partialDeriv_sub i
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (h1.const_smul ε))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h2)
  have hdiv1 : PDE.spatialDiv (fun y ↦ ε • (u y • PDE.spatialGrad u y)) x =
      ε * (‖PDE.spatialGrad u x‖ ^ 2 + u x * Δ u x) := by
    have hsm : (fun y ↦ ε • (u y • PDE.spatialGrad u y)) =
        fun y ↦ (ε * u y) • PDE.spatialGrad u y := by
      ext y i; simp [mul_assoc]
    rw [hsm, PDE.spatialDiv_smul (hu1.const_mul ε) hg1,
      PDE.spatialDiv_spatialGrad hu]
    have hgrad_mul : PDE.spatialGrad (fun y ↦ ε * u y) x =
        ε • PDE.spatialGrad u x := by
      ext i
      simp only [PDE.spatialGrad_apply, PiLp.smul_apply, smul_eq_mul,
        PDE.partialDeriv_apply]
      rw [fderiv_const_mul hu1]
      simp
    rw [hgrad_mul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hdiv2 : PDE.spatialDiv (fun y ↦ ((1 / 2 : ℝ) * (u y) ^ 2) • β) x =
      u x * (β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x) := by
    have hsm : (fun y ↦ ((1 / 2 : ℝ) * (u y) ^ 2) • β) =
        fun y ↦ ((1 / 2 : ℝ) * (u y) ^ 2) • (fun _ ↦ β) y := rfl
    have hds := PDE.spatialDiv_smul (φ := fun y ↦ (1 / 2 : ℝ) * (u y) ^ 2)
      (u := fun _ ↦ β) ((hu1.pow 2).const_mul (1 / 2 : ℝ)) (differentiableAt_const β)
    rw [hsm, hds]
    have hconst_div : PDE.spatialDiv (fun _ ↦ β) x = 0 := by
      simp [PDE.spatialDiv_apply]
    have hgrad_sq : PDE.spatialGrad (fun y ↦ (1 / 2 : ℝ) * (u y) ^ 2) x =
        u x • PDE.spatialGrad u x := by
      ext i
      have hhd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (u y) ^ 2)
          (((1 / 2 : ℝ) * (2 * u x)) • fderiv ℝ u x) x := by
        have hp := (hasDerivAt_pow 2 (u x)).comp_hasFDerivAt x hu1.hasFDerivAt
        simpa [smul_smul] using hp.const_mul (1 / 2 : ℝ)
      have hpd : PDE.partialDeriv i (fun y ↦ (1 / 2 : ℝ) * (u y) ^ 2) x =
          u x * PDE.partialDeriv i u x := by
        rw [PDE.partialDeriv_apply, hhd.fderiv]
        simp [PDE.partialDeriv_apply]
      simpa only [PDE.spatialGrad_apply, PiLp.smul_apply, smul_eq_mul] using hpd
    rw [hconst_div, mul_zero, add_zero, hgrad_sq, real_inner_smul_left,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PDE.spatialGrad_apply]
  rw [hF_sub, hdiv1, hdiv2, advectionDiffusionOp_def]
  ring

/-- **Homogeneous Dirichlet uniqueness for the advection–diffusion equation on `(0, 1)^2`**:
if `0 < ε`, `u` is `C^2` on `ℝ^2`, vanishes on `frontier unitSquareBox`, and satisfies
`advectionDiffusionOp ε β u x = 0` on `unitSquareOpen`, then `u x = 0` on `unitSquareOpen`. -/
theorem homog_advectionDiffusionOp_eq_zero {ε : ℝ} (hε : 0 < ε) (β : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hbdy : ∀ x ∈ frontier unitSquareBox, u x = 0)
    (hpde : ∀ x ∈ unitSquareOpen, advectionDiffusionOp ε β u x = 0) :
    ∀ x ∈ unitSquareOpen, u x = 0 := by
  let b1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
  have hhab : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i < b1 i := fun _ ↦ zero_lt_one
  have hle : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i ≤ b1 i := fun i ↦ (hhab i).le
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ ε • (u y • PDE.spatialGrad u y) - ((1 / 2 : ℝ) * (u y) ^ 2) • β
  have hgrad_cd : ContDiff ℝ 1 (PDE.spatialGrad u) := by
    have hEq : PDE.spatialGrad u =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap) ∘
          fderiv ℝ u := funext fun y ↦ PDE.spatialGrad_eq_gradient u y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.contDiff).comp
        (hu.fderiv_right (m := 1) (by norm_num))
  have hφ_cd : ContDiff ℝ 1 φ := by
    have hA : ContDiff ℝ 1 (fun y ↦ ε • (u y • PDE.spatialGrad u y)) :=
      (contDiff_const (c := ε)).smul ((hu.of_le (by norm_num)).smul hgrad_cd)
    have hB : ContDiff ℝ 1 (fun y ↦ ((1 / 2 : ℝ) * (u y) ^ 2) • β) :=
      ((contDiff_const (c := (1 / 2 : ℝ))).mul ((hu.of_le (by norm_num)).pow 2)).smul
        (contDiff_const (c := β))
    exact hA.sub hB
  have hdiv_cd : ContDiff ℝ 0 (PDE.spatialDiv φ) := by
    have hEq : PDE.spatialDiv φ =
        fun x ↦ ∑ i : Fin 2, PDE.partialDeriv i (fun y ↦ φ y i) x := rfl
    rw [hEq]
    exact ContDiff.sum fun i _ ↦
      PDE.ContDiff.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ_cd)
        (m := 0) (by norm_num) i
  have hGG : ∫ x in unitSquareBox, PDE.spatialDiv φ x = 0 :=
    PDE.integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier hle
      hφ_cd.continuous.continuousOn
      (hφ_cd.differentiable one_ne_zero).differentiableOn
      (hdiv_cd.continuous.continuousOn.integrableOn_compact
        (PDE.isCompact_euclideanBox 0 b1))
      fun x hx ↦ by simp [φ, hbdy x hx]
  have hpde_box : ∀ x ∈ unitSquareBox,
      PDE.spatialDiv φ x = ε * ‖PDE.spatialGrad u x‖ ^ 2 := by
    intro x hx
    have hx_cl : x ∈ closure unitSquareOpen := by
      rw [unitSquareOpen_def, unitSquareBox_def, PDE.closure_interior_euclideanBox hhab]
      exact hx
    have hzero_rhs : u x * advectionDiffusionOp ε β u x = 0 := by
      have hcont_ad : Continuous (advectionDiffusionOp ε β u) := by
        have hpd0 : Continuous (PDE.partialDeriv 0 u) :=
          ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        have hpd1 : Continuous (PDE.partialDeriv 1 u) :=
          ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        have hlap : Continuous (Δ u) := by
          have hEq : Δ u = fun y ↦ PDE.partialDeriv 0 (PDE.partialDeriv 0 u) y +
              PDE.partialDeriv 1 (PDE.partialDeriv 1 u) y := funext fun y ↦ by
            rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt,
              Fin.sum_univ_two]
          rw [hEq]
          exact (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 0)
            (m := 0) (by norm_num) 0 |>.continuous).add
            (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 1)
            (m := 0) (by norm_num) 1 |>.continuous)
        exact ((continuous_const.mul hpd0).add (continuous_const.mul hpd1)).sub
          (continuous_const.mul hlap)
      have hcl_sub : closure unitSquareOpen ⊆ {y | advectionDiffusionOp ε β u y = 0} :=
        closure_minimal (fun y hy ↦ hpde y hy) (isClosed_singleton.preimage hcont_ad)
      rw [hcl_sub hx_cl, mul_zero]
    rw [spatialDiv_spatialGrad_sub_convection hu.contDiffAt, hzero_rhs, sub_zero]
  have hnorm_int_zero : ∫ x in unitSquareBox, ε * ‖PDE.spatialGrad u x‖ ^ 2 = 0 := by
    rw [unitSquareBox_def, ← setIntegral_congr_fun
      (PDE.isClosed_euclideanBox 0 b1).measurableSet hpde_box]
    exact hGG
  have hint_norm : IntegrableOn (fun x ↦ ε * ‖PDE.spatialGrad u x‖ ^ 2)
      unitSquareBox volume :=
    (continuous_const.mul (hgrad_cd.continuous.norm.pow 2)).continuousOn.integrableOn_compact
      (PDE.isCompact_euclideanBox 0 b1)
  have hint_open_le :
      ∫ x in unitSquareOpen, ε * ‖PDE.spatialGrad u x‖ ^ 2 ≤
        ∫ x in unitSquareBox, ε * ‖PDE.spatialGrad u x‖ ^ 2 :=
    setIntegral_mono_set hint_norm (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ hx ↦ interior_subset hx)
  have hint_open_nn : 0 ≤ ∫ x in unitSquareOpen, ε * ‖PDE.spatialGrad u x‖ ^ 2 :=
    setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ by positivity
  have hint_open_zero : ∫ x in unitSquareOpen, ε * ‖PDE.spatialGrad u x‖ ^ 2 = 0 := by
    linarith
  have hae_zero : ∀ᵐ x ∂(volume.restrict unitSquareOpen),
      ε * ‖PDE.spatialGrad u x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (hint_norm.mono_set interior_subset)).mp hint_open_zero
  have hgrad_open_zero : ∀ x ∈ unitSquareOpen, PDE.spatialGrad u x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < ε * ‖PDE.spatialGrad u x‖ ^ 2 :=
      mul_pos hε (pow_pos (norm_pos_iff.mpr hne) 2)
    have hcont : Continuous (fun y ↦ ε * ‖PDE.spatialGrad u y‖ ^ 2) :=
      continuous_const.mul (hgrad_cd.continuous.norm.pow 2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      ((hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)))
      (isOpen_interior.mem_nhds hx)
    have hnull : volume.restrict unitSquareOpen
        {y | ε * ‖PDE.spatialGrad u y‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae_zero
    have hnull' :
        volume ({y | ε * ‖PDE.spatialGrad u y‖ ^ 2 ≠ 0} ∩ unitSquareOpen) = 0 := by
      have hle : volume ({y | ε * ‖PDE.spatialGrad u y‖ ^ 2 ≠ 0} ∩ unitSquareOpen) ≤
          volume.restrict unitSquareOpen {y | ε * ‖PDE.spatialGrad u y‖ ^ 2 ≠ 0} := by
        rw [unitSquareOpen_def, Measure.restrict_apply' isOpen_interior.measurableSet]
      exact le_antisymm (hle.trans hnull.le) bot_le
    have hsub : Metric.ball x r ⊆
        {y | ε * ‖PDE.spatialGrad u y‖ ^ 2 ≠ 0} ∩ unitSquareOpen :=
      fun y hy ↦ ⟨ne_of_gt (Set.mem_Ioi.mp (hball hy).1), (hball hy).2⟩
    exact (Metric.measure_ball_pos volume x hr).ne' (measure_mono_null hsub hnull')
  intro x hx
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v
  have hmem_x := (mem_unitSquareOpen_iff.mp hx)
  let t₀ : ℝ := 1 - x 0
  have ht₀_pos : 0 < t₀ := sub_pos.mpr hmem_x.1.2
  have hγ_ray : ∀ t ∈ Ico (0 : ℝ) t₀, γ t ∈ unitSquareOpen := fun t ht ↦ by
    rw [mem_unitSquareOpen_iff]
    have h0 : γ t 0 = x 0 + t := by simp [γ, v]
    have h1 : γ t 1 = x 1 := by simp [γ, v]
    rw [h0, h1]
    exact ⟨⟨by linarith [hmem_x.1.1, ht.1], by linarith [ht.2]⟩, hmem_x.2⟩
  have hγ_t₀_fr : γ t₀ ∈ frontier unitSquareBox := by
    rw [mem_frontier_unitSquareBox_iff, mem_unitSquareBox_iff]
    have h0 : γ t₀ 0 = 1 := by simp [γ, v, t₀]
    have h1 : γ t₀ 1 = x 1 := by simp [γ, v]
    rw [h0, h1]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨hmem_x.2.1.le, hmem_x.2.2.le⟩⟩, Or.inr (Or.inl rfl)⟩
  have hg_cont : ContinuousOn (u ∘ γ) (Icc 0 t₀) :=
    (hu.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hg_hasDeriv : ∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt (u ∘ γ) 0 t := fun t ht ↦ by
    have hγt : γ t ∈ unitSquareOpen := hγ_ray t ⟨ht.1.le, ht.2⟩
    have hud : DifferentiableAt ℝ u (γ t) := hu.differentiable (by norm_num) (γ t)
    have hγd : HasDerivAt γ v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp := hud.hasFDerivAt.comp_hasDerivAt t hγd
    have hzero : fderiv ℝ u (γ t) v = 0 := by
      rw [← inner_gradient_left, ← PDE.spatialGrad_eq_gradient,
        hgrad_open_zero (γ t) hγt, inner_zero_left]
    rwa [hzero] at hcomp
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (u ∘ γ) (fun _ ↦ 0) ht₀_pos hg_cont
    hg_hasDeriv
  rw [sub_zero, eq_comm, div_eq_zero_iff] at hslope
  have hconst : u (γ 0) = u (γ t₀) := (sub_eq_zero.mp (hslope.resolve_right ht₀_pos.ne')).symm
  simpa [γ, hbdy (γ t₀) hγ_t₀_fr] using hconst

/-- Witness showing that the literally printed operator `advectionDiffusionPrintedOp` in
`\label{eq:advection}` differs from `advectionDiffusionOp`: for `β = (0, 1)` and `u x = x 1`,
`advectionDiffusionOp ε β u x = 1` whereas `advectionDiffusionPrintedOp ε β u x = 0`. -/
theorem advectionDiffusionPrintedOp_ne_advectionDiffusionOp_witness (ε : ℝ) :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    x ∈ unitSquareOpen ∧
      advectionDiffusionOp ε β u x = 1 ∧ advectionDiffusionPrintedOp ε β u x = 0 := by
  intro β u x
  have hx : x ∈ unitSquareOpen := by rw [mem_unitSquareOpen_iff]; norm_num [x]
  have hu_cd : ContDiff ℝ 2 u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hpd0 : PDE.partialDeriv 0 u x = 0 := by
    change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x)
      (EuclideanSpace.single 0 1) = 0
    rw [ContinuousLinearMap.fderiv]
    simp [EuclideanSpace.proj]
  have hpd1 : PDE.partialDeriv 1 u x = 1 := by
    change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x)
      (EuclideanSpace.single 1 1) = 1
    rw [ContinuousLinearMap.fderiv]
    simp [EuclideanSpace.proj]
  have hlap : Δ u x = 0 := by
    rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu_cd.contDiffAt, Fin.sum_univ_two]
    have hp0 : PDE.partialDeriv 0 u = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) y)
        (EuclideanSpace.single 0 1) = 0
      rw [ContinuousLinearMap.fderiv]
      simp [EuclideanSpace.proj]
    have hp1 : PDE.partialDeriv 1 u = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) y)
        (EuclideanSpace.single 1 1) = 1
      rw [ContinuousLinearMap.fderiv]
      simp [EuclideanSpace.proj]
    rw [hp0, hp1]
    simp
  refine ⟨hx, ?_, ?_⟩
  · rw [advectionDiffusionOp_def, hpd0, hpd1, hlap]
    simp [β]
  · rw [advectionDiffusionPrintedOp_def, hpd0, hlap]
    simp

end DomainAndOperator

/-! ### 2. Helper Calculus for Separable Product Functions on `EuclideanSpace ℝ (Fin 2)` -/

section SeparableCalculus

/-- Coordinate partial derivatives of a separable function `(x₀, x₁) ↦ f x₀ * g x₁`. -/
theorem partialDeriv_prod_separable {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) x =
      deriv f (x 0) * g (x 1) ∧
    PDE.partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) x =
      f (x 0) * deriv g (x 1) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0))
      (deriv f (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x :=
    (hf (x 0)).hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 1))
      (deriv g (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) x :=
    (hg (x 1)).hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))
      (f (x 0) • (deriv g (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) +
        g (x 1) • (deriv f (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x :=
    h0.mul h1
  have hfd := hprod.fderiv
  constructor
  · rw [PDE.partialDeriv_apply, hfd]
    simp [EuclideanSpace.proj, mul_comm]
  · rw [PDE.partialDeriv_apply, hfd]
    simp [EuclideanSpace.proj]

/-- Action of `advectionDiffusionOp` on a separable product `(x₀, x₁) ↦ f x₀ * g x₁`. -/
theorem advectionDiffusionOp_separable {ε : ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionOp ε β (fun y ↦ f (y 0) * g (y 1)) x =
      (β 0 * deriv f (x 0) - ε * deriv (deriv f) (x 0)) * g (x 1) +
        f (x 0) * (β 1 * deriv g (x 1) - ε * deriv (deriv g) (x 1)) := by
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) :=
    (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).mul
      (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hpd1 : PDE.partialDeriv 0 (fun y ↦ f (y 0) * g (y 1)) =
      fun y ↦ deriv f (y 0) * g (y 1) :=
    funext fun y ↦ (partialDeriv_prod_separable hf1 hg1 y).1
  have hpd2 : PDE.partialDeriv 1 (fun y ↦ f (y 0) * g (y 1)) =
      fun y ↦ f (y 0) * deriv g (y 1) :=
    funext fun y ↦ (partialDeriv_prod_separable hf1 hg1 y).2
  rw [advectionDiffusionOp_eq_partialDeriv hcd.contDiffAt, hpd1, hpd2]
  have h00 := (partialDeriv_prod_separable hf' hg1 x).1
  have h11 := (partialDeriv_prod_separable hf1 hg' x).2
  rw [h00, h11]
  ring

/-- Action of `advectionDiffusionPrintedOp` on a separable product `(x₀, x₁) ↦ f x₀ * g x₁`. -/
theorem advectionDiffusionPrintedOp_separable {ε : ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionPrintedOp ε β (fun y ↦ f (y 0) * g (y 1)) x =
      ((β 0 + β 1) * deriv f (x 0) - ε * deriv (deriv f) (x 0)) * g (x 1) -
        ε * f (x 0) * deriv (deriv g) (x 1) := by
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) :=
    (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).mul
      (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hpd1 : PDE.partialDeriv 0 (fun y ↦ f (y 0) * g (y 1)) =
      fun y ↦ deriv f (y 0) * g (y 1) :=
    funext fun y ↦ (partialDeriv_prod_separable hf1 hg1 y).1
  have hpd2 : PDE.partialDeriv 1 (fun y ↦ f (y 0) * g (y 1)) =
      fun y ↦ f (y 0) * deriv g (y 1) :=
    funext fun y ↦ (partialDeriv_prod_separable hf1 hg1 y).2
  rw [advectionDiffusionPrintedOp_def,
    PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt, Fin.sum_univ_two,
    hpd1, hpd2]
  have h00 := (partialDeriv_prod_separable hf' hg1 x).1
  have h11 := (partialDeriv_prod_separable hf1 hg' x).2
  rw [h00, h11]
  ring

end SeparableCalculus

/-! ### 3. First Model Problem and Printed-Formula Discrepancy -/

section FirstModelProblem

/-- 1D boundary-layer factor
$t \mapsto t + \frac{\exp(t / \varepsilon) - 1}{1 - \exp(1 / \varepsilon)}$. -/
def firstModelFactor (ε t : ℝ) : ℝ :=
  t + (Real.exp (t / ε) - 1) / (1 - Real.exp (1 / ε))

/-- Definitional expansion of `firstModelFactor`. -/
theorem firstModelFactor_def (ε t : ℝ) :
    firstModelFactor ε t = t + (Real.exp (t / ε) - 1) / (1 - Real.exp (1 / ε)) := rfl

@[simp, grind =]
theorem firstModelFactor_zero (ε : ℝ) : firstModelFactor ε 0 = 0 := by
  simp [firstModelFactor_def]

@[simp, grind =]
theorem firstModelFactor_one {ε : ℝ} (hε : ε ≠ 0) : firstModelFactor ε 1 = 0 := by
  have hne : 1 - Real.exp (1 / ε) ≠ 0 := by
    intro h
    have hexp : Real.exp (1 / ε) = Real.exp 0 := by linarith [Real.exp_zero]
    exact (one_div_ne_zero hε) (Real.exp_injective hexp)
  rw [firstModelFactor_def]
  field_simp [hne]
  ring

/-- Printed second factor in `\label{eq:first}`, with $\exp(t / \varepsilon - 1)$ instead of
$\exp(t / \varepsilon) - 1$. -/
def firstModelPrintedFactor (ε t : ℝ) : ℝ :=
  t + Real.exp (t / ε - 1) / (1 - Real.exp (1 / ε))

/-- Definitional expansion of `firstModelPrintedFactor`. -/
theorem firstModelPrintedFactor_def (ε t : ℝ) :
    firstModelPrintedFactor ε t = t + Real.exp (t / ε - 1) / (1 - Real.exp (1 / ε)) := rfl

/-- Exact solution of the first advection–diffusion model problem (`\label{eq:first}`, repaired):
$u(x_0, x_1) = \phi_\varepsilon(x_0) \phi_\varepsilon(x_1)$ with
$\phi_\varepsilon(t) = t + \frac{\exp(t / \varepsilon) - 1}{1 - \exp(1 / \varepsilon)}$. -/
def firstModelExact (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  firstModelFactor ε (x 0) * firstModelFactor ε (x 1)

/-- Definitional expansion of `firstModelExact`. -/
theorem firstModelExact_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    firstModelExact ε x = firstModelFactor ε (x 0) * firstModelFactor ε (x 1) := rfl

/-- Literally printed formula in `\label{eq:first}` of `arXiv:2411.15565v1`. -/
def firstModelPrinted (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  firstModelFactor ε (x 0) * firstModelPrintedFactor ε (x 1)

/-- Definitional expansion of `firstModelPrinted`. -/
theorem firstModelPrinted_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    firstModelPrinted ε x = firstModelFactor ε (x 0) * firstModelPrintedFactor ε (x 1) := rfl

private theorem contDiff_firstModelFactor (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (firstModelFactor ε) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + (Real.exp (t / ε) - 1) / (1 - Real.exp (1 / ε)))
  fun_prop

/-- Smoothness (`C^∞`) of `firstModelExact ε` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_firstModelExact (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (firstModelExact ε) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((contDiff_firstModelFactor ε).comp h0).mul ((contDiff_firstModelFactor ε).comp h1)

private theorem contDiff_firstModelPrintedFactor (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (firstModelPrintedFactor ε) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + Real.exp (t / ε - 1) / (1 - Real.exp (1 / ε)))
  fun_prop

/-- Smoothness (`C^∞`) of `firstModelPrinted ε` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_firstModelPrinted (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (firstModelPrinted ε) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((contDiff_firstModelFactor ε).comp h0).mul ((contDiff_firstModelPrintedFactor ε).comp h1)

private theorem hasDerivAt_firstModelFactor (ε t : ℝ) :
    HasDerivAt (firstModelFactor ε)
      (1 + (1 / ε) * Real.exp (t / ε) / (1 - Real.exp (1 / ε))) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ε) (1 / ε) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const ε
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / ε) - 1) (Real.exp (t / ε) * (1 / ε)) t := by
    simpa using (hdiv.exp).sub_const 1
  have hq : HasDerivAt (fun s : ℝ ↦ (Real.exp (s / ε) - 1) / (1 - Real.exp (1 / ε)))
      ((Real.exp (t / ε) * (1 / ε)) / (1 - Real.exp (1 / ε))) t :=
    hexp.div_const _
  have hadd := (hasDerivAt_id t).add hq
  refine hadd.congr_deriv ?_
  ring

private theorem hasDerivAt_firstModelFactor_deriv (ε t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + (1 / ε) * Real.exp (s / ε) / (1 - Real.exp (1 / ε)))
      ((1 / ε ^ 2) * Real.exp (t / ε) / (1 - Real.exp (1 / ε))) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ε) (1 / ε) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const ε
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / ε) * Real.exp (s / ε) / (1 - Real.exp (1 / ε)))
      (((1 / ε) * (Real.exp (t / ε) * (1 / ε))) / (1 - Real.exp (1 / ε))) t :=
    ((hdiv.exp).const_mul (1 / ε)).div_const _
  have hadd := (hasDerivAt_const t (1 : ℝ)).add h1
  refine hadd.congr_deriv ?_
  ring

private theorem firstModelFactor_ode {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    deriv (firstModelFactor ε) t - ε * deriv (deriv (firstModelFactor ε)) t = 1 := by
  have hderiv_fun : deriv (firstModelFactor ε) =
      fun s : ℝ ↦ 1 + (1 / ε) * Real.exp (s / ε) / (1 - Real.exp (1 / ε)) :=
    funext fun s ↦ (hasDerivAt_firstModelFactor ε s).deriv
  have h1 : deriv (firstModelFactor ε) t =
      1 + (1 / ε) * Real.exp (t / ε) / (1 - Real.exp (1 / ε)) :=
    congrFun hderiv_fun t
  have h2 : deriv (deriv (firstModelFactor ε)) t =
      (1 / ε ^ 2) * Real.exp (t / ε) / (1 - Real.exp (1 / ε)) := by
    rw [hderiv_fun]
    exact (hasDerivAt_firstModelFactor_deriv ε t).deriv
  rw [h1, h2]
  have hterm : ε * ((1 / ε ^ 2) * Real.exp (t / ε) / (1 - Real.exp (1 / ε))) =
      (1 / ε) * Real.exp (t / ε) / (1 - Real.exp (1 / ε)) := by
    field_simp [hε]
  linarith

private theorem hasDerivAt_firstModelPrintedFactor (ε t : ℝ) :
    HasDerivAt (firstModelPrintedFactor ε)
      (1 + (1 / ε) * Real.exp (t / ε - 1) / (1 - Real.exp (1 / ε))) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ε - 1) (1 / ε) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const ε).sub_const 1
  have hq : HasDerivAt (fun s : ℝ ↦ Real.exp (s / ε - 1) / (1 - Real.exp (1 / ε)))
      ((Real.exp (t / ε - 1) * (1 / ε)) / (1 - Real.exp (1 / ε))) t :=
    hdiv.exp.div_const _
  refine ((hasDerivAt_id t).add hq).congr_deriv ?_
  ring

private theorem hasDerivAt_firstModelPrintedFactor_deriv (ε t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + (1 / ε) * Real.exp (s / ε - 1) / (1 - Real.exp (1 / ε)))
      ((1 / ε ^ 2) * Real.exp (t / ε - 1) / (1 - Real.exp (1 / ε))) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ε - 1) (1 / ε) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const ε).sub_const 1
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / ε) * Real.exp (s / ε - 1) / (1 - Real.exp (1 / ε)))
      (((1 / ε) * (Real.exp (t / ε - 1) * (1 / ε))) / (1 - Real.exp (1 / ε))) t :=
    ((hdiv.exp).const_mul (1 / ε)).div_const _
  refine ((hasDerivAt_const t (1 : ℝ)).add h1).congr_deriv ?_
  ring

private theorem deriv_deriv_firstModelPrintedFactor (ε t : ℝ) :
    deriv (deriv (firstModelPrintedFactor ε)) t =
      (1 / ε ^ 2) * Real.exp (t / ε - 1) / (1 - Real.exp (1 / ε)) := by
  have hfun : deriv (firstModelPrintedFactor ε) =
      fun s : ℝ ↦ 1 + (1 / ε) * Real.exp (s / ε - 1) / (1 - Real.exp (1 / ε)) :=
    funext fun s ↦ (hasDerivAt_firstModelPrintedFactor ε s).deriv
  rw [hfun]
  exact (hasDerivAt_firstModelPrintedFactor_deriv ε t).deriv

/-- **First model problem PDE identity**: for every `ε ≠ 0` and every `x`, `firstModelExact ε`
satisfies $(\partial_0 + \partial_1 - \varepsilon \Delta) u_{\mathrm{exact}}(x) =
\phi_\varepsilon(x_0) + \phi_\varepsilon(x_1)$.
In particular, on $(0, 1)^2$ with $\varepsilon > 0$ it satisfies the advection–diffusion equation
with source $f(x) = \phi_\varepsilon(x_0) + \phi_\varepsilon(x_1) > 0$, rather than homogeneous
forcing $0$. -/
theorem advectionDiffusionOp_firstModelExact {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionOp ε (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) (firstModelExact ε) x =
      firstModelFactor ε (x 0) + firstModelFactor ε (x 1) := by
  have heq : firstModelExact ε = fun y ↦ firstModelFactor ε (y 0) * firstModelFactor ε (y 1) := rfl
  rw [heq, advectionDiffusionOp_separable ((contDiff_firstModelFactor ε).of_le (by simp))
    ((contDiff_firstModelFactor ε).of_le (by simp)) x]
  simp [firstModelFactor_ode hε]
  ring

/-- **Homogeneous Dirichlet boundary values of `firstModelExact`**: for every `ε ≠ 0` and every
$x \in \partial [0, 1]^2$, `firstModelExact ε x = 0`. -/
theorem firstModelExact_eq_zero_on_frontier {ε : ℝ} (hε : ε ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier unitSquareBox) :
    firstModelExact ε x = 0 := by
  rw [mem_frontier_unitSquareBox_iff] at hx
  rcases hx with ⟨_, h | h | h | h⟩ <;>
    simp [firstModelExact_def, h, firstModelFactor_one hε]

/-- Positivity of `firstModelFactor ε t` on `(0, 1)` for `ε > 0` (by strict convexity of `exp`). -/
theorem firstModelFactor_pos_of_mem_Ioo {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo 0 1) :
    0 < firstModelFactor ε t := by
  have hexp_gt_one : 1 < Real.exp (1 / ε) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hε)
  have hden_neg : 1 - Real.exp (1 / ε) < 0 := sub_neg.mpr hexp_gt_one
  have h01 : (0 : ℝ) ≠ 1 / ε := (one_div_pos.mpr hε).ne
  have hlt := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / ε)) h01
    (sub_pos.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hlt
  have hnum : Real.exp (t / ε) - 1 < t * (Real.exp (1 / ε) - 1) := by
    have hmul : t * (1 / ε) = t / ε := by ring
    rw [hmul] at hlt
    linarith
  rw [firstModelFactor_def]
  have hdiv : t * (Real.exp (1 / ε) - 1) / (1 - Real.exp (1 / ε)) = -t := by
    have hne : 1 - Real.exp (1 / ε) ≠ 0 := hden_neg.ne
    field_simp [hne]
    ring
  have hdiv_lt : -t < (Real.exp (t / ε) - 1) / (1 - Real.exp (1 / ε)) := by
    rw [← hdiv]
    exact div_lt_div_of_neg_of_lt hden_neg hnum
  linarith

/-- Witness showing that for `ε > 0`, `firstModelExact ε` does not satisfy the homogeneous
advection–diffusion PDE `advectionDiffusionOp ε (1, 1) u x = 0` at the interior point `(1/2, 1/2)`.
-/
theorem advectionDiffusionOp_firstModelExact_ne_zero_witness {ε : ℝ} (hε : 0 < ε) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    x₀ ∈ unitSquareOpen ∧
      0 < advectionDiffusionOp ε (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))
        (firstModelExact ε) x₀ := by
  intro x₀
  have hx₀ : x₀ ∈ unitSquareOpen := by
    rw [mem_unitSquareOpen_iff]
    norm_num [x₀]
  refine ⟨hx₀, ?_⟩
  rw [advectionDiffusionOp_firstModelExact hε.ne']
  have hf : 0 < firstModelFactor ε (1 / 2) :=
    firstModelFactor_pos_of_mem_Ioo hε ⟨by norm_num, by norm_num⟩
  simpa [x₀] using add_pos hf hf

/-- Witness showing that the literally printed formula `firstModelPrinted ε` in `\label{eq:first}`
does not vanish on the boundary edge `x 1 = 0` for `ε = 1` at `(1/2, 0)`. -/
theorem firstModelPrinted_frontier_ne_zero_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    x₀ ∈ frontier unitSquareBox ∧ firstModelPrinted 1 x₀ ≠ 0 := by
  intro x₀
  have hx_box : x₀ ∈ unitSquareBox := by
    rw [mem_unitSquareBox_iff]
    norm_num [x₀]
  have hx_front : x₀ ∈ frontier unitSquareBox :=
    mem_frontier_unitSquareBox_iff.mpr ⟨hx_box, Or.inr (Or.inr (Or.inl (by simp [x₀])))⟩
  refine ⟨hx_front, ?_⟩
  have hf1 : 0 < firstModelFactor 1 (1 / 2) :=
    firstModelFactor_pos_of_mem_Ioo zero_lt_one ⟨by norm_num, by norm_num⟩
  have hp : firstModelPrintedFactor 1 0 < 0 := by
    rw [firstModelPrintedFactor_def]
    simp only [zero_sub, zero_add, div_one]
    exact div_neg_of_pos_of_neg (Real.exp_pos (-1))
      (sub_neg.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  rw [firstModelPrinted_def]
  exact mul_ne_zero hf1.ne' hp.ne

/-- Witness showing that at `x = (1/2, 1/2)` and `ε = 1/10`, the literally printed formula
`firstModelPrinted (1 / 10)` does not satisfy the literally printed homogeneous equation
`advectionDiffusionPrintedOp (1 / 10) (1, 1) u x = 0`. -/
theorem firstModelPrinted_not_homog_lit :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    x ∈ unitSquareOpen ∧
      advectionDiffusionPrintedOp (1 / 10) (WithLp.toLp 2 ![1, 1])
        (firstModelPrinted (1 / 10)) x ≠ 0 := by
  intro x
  have hx : x ∈ unitSquareOpen := by rw [mem_unitSquareOpen_iff]; norm_num [x]
  refine ⟨hx, ?_⟩
  have heq : firstModelPrinted (1 / 10) =
      fun y ↦ firstModelFactor (1 / 10) (y 0) * firstModelPrintedFactor (1 / 10) (y 1) := rfl
  rw [heq, advectionDiffusionPrintedOp_separable
    ((contDiff_firstModelFactor (1 / 10)).of_le (by simp))
    ((contDiff_firstModelPrintedFactor (1 / 10)).of_le (by simp)) x]
  have hb0 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
  have hb1 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
  have hx0 : x 0 = 1 / 2 := rfl
  have hx1 : x 1 = 1 / 2 := rfl
  have h1 : deriv (firstModelFactor (1 / 10)) (1 / 2) =
      1 + 10 * Real.exp 5 / (1 - Real.exp 10) := by
    rw [(hasDerivAt_firstModelFactor (1 / 10) (1 / 2)).deriv]; norm_num
  have h2 : deriv (deriv (firstModelFactor (1 / 10))) (1 / 2) =
      100 * Real.exp 5 / (1 - Real.exp 10) := by
    have hfn : deriv (firstModelFactor (1 / 10)) =
        fun s : ℝ ↦ 1 + (1 / (1 / 10 : ℝ)) * Real.exp (s / (1 / 10 : ℝ)) /
          (1 - Real.exp (1 / (1 / 10 : ℝ))) :=
      funext fun s ↦ (hasDerivAt_firstModelFactor (1 / 10) s).deriv
    rw [hfn, (hasDerivAt_firstModelFactor_deriv (1 / 10) (1 / 2)).deriv]; norm_num
  have hp2 : deriv (deriv (firstModelPrintedFactor (1 / 10))) (1 / 2) =
      100 * Real.exp 4 / (1 - Real.exp 10) := by
    rw [deriv_deriv_firstModelPrintedFactor]; norm_num
  rw [hb0, hb1, hx0, hx1, h1, h2, hp2]
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hexp_pow_le : (Real.exp 1) ^ 4 < 81 ∧ (Real.exp 1) ^ 5 < 243 ∧ 4000 < (Real.exp 1) ^ 10 := by
    have h4 : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three he1_pos.le (by norm_num)
    have h5 : (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three he1_pos.le (by norm_num)
    have h10 : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_⟩ <;> norm_num at h4 h5 h10 ⊢ <;> linarith
  have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have he10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  have h10_gt : 4000 < Real.exp 10 := he10 ▸ hexp_pow_le.2.2
  have hne : 1 - Real.exp 10 < 0 := by linarith
  have hf_pos : 0 < firstModelFactor (1 / 10) (1 / 2) :=
    firstModelFactor_pos_of_mem_Ioo (by norm_num) ⟨by norm_num, by norm_num⟩
  have hpf_pos : 0 < firstModelPrintedFactor (1 / 10) (1 / 2) := by
    rw [firstModelPrintedFactor_def]
    have hexp4_lt : Real.exp 4 < 1 / 2 * (Real.exp 10 - 1) := by linarith [he4, hexp_pow_le.1]
    have hdiv_eq : -(1 / 2 : ℝ) = (1 / 2 * (Real.exp 10 - 1)) / (1 - Real.exp 10) := by
      field_simp [hne.ne]; ring
    have hdiv_lt : -(1 / 2 : ℝ) < Real.exp 4 / (1 - Real.exp 10) := by
      rw [hdiv_eq]; exact div_lt_div_of_neg_of_lt hne hexp4_lt
    rw [show (1 / 2 : ℝ) / (1 / 10 : ℝ) - 1 = 4 by norm_num,
      show (1 : ℝ) / (1 / 10 : ℝ) = 10 by norm_num]
    linarith
  have hcoeff1 : 0 < (1 + 1 : ℝ) * (1 + 10 * Real.exp 5 / (1 - Real.exp 10)) -
      1 / 10 * (100 * Real.exp 5 / (1 - Real.exp 10)) := by
    have hrew : (1 + 1 : ℝ) * (1 + 10 * Real.exp 5 / (1 - Real.exp 10)) -
        1 / 10 * (100 * Real.exp 5 / (1 - Real.exp 10)) =
        (2 * (1 - Real.exp 10) + 10 * Real.exp 5) / (1 - Real.exp 10) := by
      field_simp [hne.ne]; ring
    rw [hrew]
    refine div_pos_of_neg_of_neg ?_ hne
    have h5_lt : Real.exp 5 < 243 := he5 ▸ hexp_pow_le.2.1
    linarith
  have hterm2 : 0 < -(1 / 10 * firstModelFactor (1 / 10) (1 / 2) *
      (100 * Real.exp 4 / (1 - Real.exp 10))) := by
    have hneg : 100 * Real.exp 4 / (1 - Real.exp 10) < 0 :=
      div_neg_of_pos_of_neg (by positivity) hne
    have hmul_neg : 1 / 10 * firstModelFactor (1 / 10) (1 / 2) *
        (100 * Real.exp 4 / (1 - Real.exp 10)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) hf_pos) hneg
    linarith
  have hpos := add_pos (mul_pos hcoeff1 hpf_pos) hterm2
  linarith

end FirstModelProblem

end Papers.arxiv_2411_15565

end
