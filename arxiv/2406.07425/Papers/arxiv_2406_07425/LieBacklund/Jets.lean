module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v1), https://arxiv.org/abs/2406.07425v1, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Directional Derivatives and Jet Expansions for Lie-Bäcklund Residuals

This module provides the directional-derivative calculus and higher-order jet chain rules
supporting Proposition 1 of `arXiv:2406.07425v1` under
standard Lean axioms:

- `dirDeriv`, its symmetry (`dirDeriv_comm`), regularity (`contDiffAt_dirDeriv`), coordinate
  partial identities in 2, 3, 4, and 5 jet variables, and `HasDerivAt`/`ContDiffAt` bridges for
  `partial2U` and `partial2Ux`;
- general jet expansions `evalSecondOrder_derivs_gen` and `evalThirdOrder_derivs_gen`;
- fifth-order Taylor jet reduction (`lieBacklundResidual_eq_jetPoly5`) and the exact quadratic
  expansion in $u_{xxxx}$ (`lieBacklundResidual_jetPoly5_expand`).

## Main declarations

- `Papers.arxiv_2406_07425.dirDeriv`, `Papers.arxiv_2406_07425.dirDeriv_comm`,
  `Papers.arxiv_2406_07425.hasDerivAt_partial2_axes`,
  `Papers.arxiv_2406_07425.contDiffAt_partial2U`,
  `Papers.arxiv_2406_07425.contDiffAt_partial2Ux`
- `Papers.arxiv_2406_07425.evalSecondOrder_derivs_gen`,
  `Papers.arxiv_2406_07425.evalThirdOrder_derivs_gen`
- `Papers.arxiv_2406_07425.lieBacklundResidual_eq_jetPoly5`,
  `Papers.arxiv_2406_07425.lieBacklundResidual_jetPoly5_expand`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2,
  Proposition 1 (`\label{Prop-Gen-LB-3rd-order}`,
  lines 441–498): directional jet calculus underlying `L_E \eta |_{E=0} = 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07425

open Filter Topology

/-! ### Directional derivatives and coordinate-axis bridges -/

/-- Directional derivative $\mathrm{D}_v g(p) = (\mathrm{D}g)(p)(v)$ of a scalar function
$g : E \to \mathbb{R}$ on a real normed vector space $E$. -/
noncomputable def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (v : E) (p : E) : ℝ :=
  fderiv ℝ g p v

theorem dirDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (v : E) :
    dirDeriv g v = fun p ↦ fderiv ℝ g p v := by
  rfl

@[simp]
theorem dirDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (v p : E) :
    dirDeriv g v p = fderiv ℝ g p v := by
  rfl

/-- Local equality of directional derivatives under germ equality `g₁ =ᶠ[𝓝 p] g₂`. -/
theorem dirDeriv_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → ℝ} {v p : E} (h : g₁ =ᶠ[𝓝 p] g₂) :
    dirDeriv g₁ v p = dirDeriv g₂ v p := by
  rw [dirDeriv_apply, dirDeriv_apply, h.fderiv_eq]

/-- Additivity of `dirDeriv` in the direction argument. -/
theorem dirDeriv_add_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (v w p : E) :
    dirDeriv g (v + w) p = dirDeriv g v p + dirDeriv g w p := by
  rw [dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, map_add]

/-- Homogeneity of `dirDeriv` in the direction argument. -/
theorem dirDeriv_smul_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c : ℝ) (v p : E) :
    dirDeriv g (c • v) p = c * dirDeriv g v p := by
  rw [dirDeriv_apply, dirDeriv_apply, map_smul, smul_eq_mul]

/-- `dirDeriv` along the zero direction vanishes. -/
theorem dirDeriv_zero_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (p : E) :
    dirDeriv g 0 p = 0 := by
  rw [dirDeriv_apply, map_zero]

/-- Linearity of `dirDeriv` under subtraction of differentiable functions. -/
theorem dirDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → ℝ} {v p : E} (h₁ : DifferentiableAt ℝ g₁ p)
    (h₂ : DifferentiableAt ℝ g₂ p) :
    dirDeriv (fun q ↦ g₁ q - g₂ q) v p = dirDeriv g₁ v p - dirDeriv g₂ v p := by
  rw [dirDeriv_apply, dirDeriv_apply, dirDeriv_apply,
    show (fun q ↦ g₁ q - g₂ q) = g₁ - g₂ from rfl, fderiv_sub h₁ h₂]
  rfl

/-- `dirDeriv` lowers local $C^n$ regularity by one order. -/
theorem contDiffAt_dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {v : E} {p : E} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g p) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (dirDeriv g v) p :=
  (hg.fderiv_right hmn).clm_apply contDiffAt_const

/-- Symmetry of mixed second-order directional derivatives for $C^2$ functions. -/
theorem dirDeriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {p : E} (hg : ContDiffAt ℝ 2 g p) (v w : E) :
    dirDeriv (dirDeriv g v) w p = dirDeriv (dirDeriv g w) v p := by
  have hs := hg.isSymmSndFDerivAt (by simp)
  have hf : ∀ u : E, fderiv ℝ (fun q ↦ fderiv ℝ g q u) p =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) p) := fun u ↦ by
    have h1 := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    exact (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt).comp p h1).fderiv
  rw [dirDeriv_apply, dirDeriv_apply]
  change fderiv ℝ (fun q ↦ fderiv ℝ g q v) p w = fderiv ℝ (fun q ↦ fderiv ℝ g q w) p v
  rw [hf v, hf w]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hs w v

/-- Chain rule along a curve in $\mathbb{R}^3$ expressed via `dirDeriv`. -/
theorem hasDerivAt_comp_dirDeriv3 {g : ℝ × ℝ × ℝ → ℝ}
    {a₁ a₂ a₃ : ℝ → ℝ} {a₁' a₂' a₃' x : ℝ}
    (hg : DifferentiableAt ℝ g (a₁ x, a₂ x, a₃ x))
    (ha₁ : HasDerivAt a₁ a₁' x) (ha₂ : HasDerivAt a₂ a₂' x) (ha₃ : HasDerivAt a₃ a₃' x) :
    HasDerivAt (fun s ↦ g (a₁ s, a₂ s, a₃ s))
      (dirDeriv g (1, 0, 0) (a₁ x, a₂ x, a₃ x) * a₁' +
        dirDeriv g (0, 1, 0) (a₁ x, a₂ x, a₃ x) * a₂' +
        dirDeriv g (0, 0, 1) (a₁ x, a₂ x, a₃ x) * a₃') x := by
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt x (ha₁.prodMk (ha₂.prodMk ha₃))
  have hdecomp : (a₁', a₂', a₃') = a₁' • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      a₂' • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + a₃' • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, hdecomp, map_add, map_add,
    map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Chain rule along a curve in $\mathbb{R}^4$ expressed via `dirDeriv`. -/
theorem hasDerivAt_comp_dirDeriv4 {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    {a₁ a₂ a₃ a₄ : ℝ → ℝ} {a₁' a₂' a₃' a₄' x : ℝ}
    (hg : DifferentiableAt ℝ g (a₁ x, a₂ x, a₃ x, a₄ x))
    (ha₁ : HasDerivAt a₁ a₁' x) (ha₂ : HasDerivAt a₂ a₂' x)
    (ha₃ : HasDerivAt a₃ a₃' x) (ha₄ : HasDerivAt a₄ a₄' x) :
    HasDerivAt (fun s ↦ g (a₁ s, a₂ s, a₃ s, a₄ s))
      (dirDeriv g (1, 0, 0, 0) (a₁ x, a₂ x, a₃ x, a₄ x) * a₁' +
        dirDeriv g (0, 1, 0, 0) (a₁ x, a₂ x, a₃ x, a₄ x) * a₂' +
        dirDeriv g (0, 0, 1, 0) (a₁ x, a₂ x, a₃ x, a₄ x) * a₃' +
        dirDeriv g (0, 0, 0, 1) (a₁ x, a₂ x, a₃ x, a₄ x) * a₄') x := by
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt x (ha₁.prodMk (ha₂.prodMk (ha₃.prodMk ha₄)))
  have hdecomp : (a₁', a₂', a₃', a₄') =
      a₁' • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₂' • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₃' • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        a₄' • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, hdecomp,
    map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Chain rule along a curve in $\mathbb{R}^5$ expressed via `dirDeriv`. -/
theorem hasDerivAt_comp_dirDeriv5 {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {a₁ a₂ a₃ a₄ a₅ : ℝ → ℝ} {a₁' a₂' a₃' a₄' a₅' x : ℝ}
    (hg : DifferentiableAt ℝ g (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x))
    (ha₁ : HasDerivAt a₁ a₁' x) (ha₂ : HasDerivAt a₂ a₂' x) (ha₃ : HasDerivAt a₃ a₃' x)
    (ha₄ : HasDerivAt a₄ a₄' x) (ha₅ : HasDerivAt a₅ a₅' x) :
    HasDerivAt (fun s ↦ g (a₁ s, a₂ s, a₃ s, a₄ s, a₅ s))
      (dirDeriv g (1, 0, 0, 0, 0) (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x) * a₁' +
        dirDeriv g (0, 1, 0, 0, 0) (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x) * a₂' +
        dirDeriv g (0, 0, 1, 0, 0) (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x) * a₃' +
        dirDeriv g (0, 0, 0, 1, 0) (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x) * a₄' +
        dirDeriv g (0, 0, 0, 0, 1) (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x) * a₅') x := by
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt x
    (ha₁.prodMk (ha₂.prodMk (ha₃.prodMk (ha₄.prodMk ha₅))))
  have hdecomp : (a₁', a₂', a₃', a₄', a₅') =
      a₁' • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₂' • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₃' • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₄' • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        a₅' • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, dirDeriv_apply, hdecomp,
    map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- First coordinate partial of a differentiable 3-variable function via `dirDeriv`. -/
theorem dirDeriv3_e₀ {g : ℝ × ℝ × ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (u₀, u₁, u₂)) :
    dirDeriv g (1, 0, 0) (u₀, u₁, u₂) = deriv (fun w ↦ g (w, u₁, u₂)) u₀ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv3 hg (hasDerivAt_id u₀)
      (hasDerivAt_const u₀ u₁) (hasDerivAt_const u₀ u₂)).deriv.symm

/-- Second coordinate partial of a differentiable 3-variable function via `dirDeriv`. -/
theorem dirDeriv3_e₁ {g : ℝ × ℝ × ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (u₀, u₁, u₂)) :
    dirDeriv g (0, 1, 0) (u₀, u₁, u₂) = deriv (fun w ↦ g (u₀, w, u₂)) u₁ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv3 hg (hasDerivAt_const u₁ u₀)
      (hasDerivAt_id u₁) (hasDerivAt_const u₁ u₂)).deriv.symm

/-- Third coordinate partial of a differentiable 3-variable function via `dirDeriv`. -/
theorem dirDeriv3_e₂ {g : ℝ × ℝ × ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (u₀, u₁, u₂)) :
    dirDeriv g (0, 0, 1) (u₀, u₁, u₂) = deriv (fun w ↦ g (u₀, u₁, w)) u₂ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv3 hg (hasDerivAt_const u₂ u₀)
      (hasDerivAt_const u₂ u₁) (hasDerivAt_id u₂)).deriv.symm

/-- Coordinate `HasDerivAt` along the third slot of a differentiable 3-variable function. -/
theorem dirDeriv3_hasDerivAt_2 {g : ℝ × ℝ × ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (u₀, u₁, u₂)) :
    HasDerivAt (fun w ↦ g (u₀, u₁, w)) (dirDeriv g (0, 0, 1) (u₀, u₁, u₂)) u₂ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    hasDerivAt_comp_dirDeriv3 hg (hasDerivAt_const u₂ u₀)
      (hasDerivAt_const u₂ u₁) (hasDerivAt_id u₂)

/-- Coordinate `HasDerivAt` along slot 0 of a differentiable 4-variable function. -/
theorem dirDeriv4_hasDerivAt_0 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂)) :
    HasDerivAt (fun w ↦ g (w, u₀, u₁, u₂)) (dirDeriv g (1, 0, 0, 0) (x, u₀, u₁, u₂)) x := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    hasDerivAt_comp_dirDeriv4 hg (hasDerivAt_id x) (hasDerivAt_const x u₀)
      (hasDerivAt_const x u₁) (hasDerivAt_const x u₂)

/-- Coordinate `HasDerivAt` along slot 1 of a differentiable 4-variable function. -/
theorem dirDeriv4_hasDerivAt_1 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂)) :
    HasDerivAt (fun w ↦ g (x, w, u₁, u₂)) (dirDeriv g (0, 1, 0, 0) (x, u₀, u₁, u₂)) u₀ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    hasDerivAt_comp_dirDeriv4 hg (hasDerivAt_const u₀ x) (hasDerivAt_id u₀)
      (hasDerivAt_const u₀ u₁) (hasDerivAt_const u₀ u₂)

/-- Coordinate `HasDerivAt` along slot 2 of a differentiable 4-variable function. -/
theorem dirDeriv4_hasDerivAt_2 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂)) :
    HasDerivAt (fun w ↦ g (x, u₀, w, u₂)) (dirDeriv g (0, 0, 1, 0) (x, u₀, u₁, u₂)) u₁ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    hasDerivAt_comp_dirDeriv4 hg (hasDerivAt_const u₁ x) (hasDerivAt_const u₁ u₀)
      (hasDerivAt_id u₁) (hasDerivAt_const u₁ u₂)

/-- Coordinate `HasDerivAt` along slot 3 of a differentiable 4-variable function. -/
theorem dirDeriv4_hasDerivAt_3 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂)) :
    HasDerivAt (fun w ↦ g (x, u₀, u₁, w)) (dirDeriv g (0, 0, 0, 1) (x, u₀, u₁, u₂)) u₂ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    hasDerivAt_comp_dirDeriv4 hg (hasDerivAt_const u₂ x) (hasDerivAt_const u₂ u₀)
      (hasDerivAt_const u₂ u₁) (hasDerivAt_id u₂)

/-- Second slot partial ($u$) of a differentiable 5-variable function via `dirDeriv`. -/
theorem dirDeriv5_e₀ {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂, u₃)) :
    dirDeriv g (0, 1, 0, 0, 0) (x, u₀, u₁, u₂, u₃) = deriv (fun w ↦ g (x, w, u₁, u₂, u₃)) u₀ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv5 hg (hasDerivAt_const u₀ x) (hasDerivAt_id u₀)
      (hasDerivAt_const u₀ u₁) (hasDerivAt_const u₀ u₂) (hasDerivAt_const u₀ u₃)).deriv.symm

/-- Third slot partial ($u_x$) of a differentiable 5-variable function via `dirDeriv`. -/
theorem dirDeriv5_e₁ {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂, u₃)) :
    dirDeriv g (0, 0, 1, 0, 0) (x, u₀, u₁, u₂, u₃) = deriv (fun w ↦ g (x, u₀, w, u₂, u₃)) u₁ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv5 hg (hasDerivAt_const u₁ x) (hasDerivAt_const u₁ u₀)
      (hasDerivAt_id u₁) (hasDerivAt_const u₁ u₂) (hasDerivAt_const u₁ u₃)).deriv.symm

/-- Fourth slot partial ($u_{xx}$) of a differentiable 5-variable function via `dirDeriv`. -/
theorem dirDeriv5_e₂ {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂, u₃)) :
    dirDeriv g (0, 0, 0, 1, 0) (x, u₀, u₁, u₂, u₃) = deriv (fun w ↦ g (x, u₀, u₁, w, u₃)) u₂ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv5 hg (hasDerivAt_const u₂ x) (hasDerivAt_const u₂ u₀)
      (hasDerivAt_const u₂ u₁) (hasDerivAt_id u₂) (hasDerivAt_const u₂ u₃)).deriv.symm

/-- Fifth slot partial ($u_{xxx}$) of a differentiable 5-variable function via `dirDeriv`. -/
theorem dirDeriv5_e₃ {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂, u₃)) :
    dirDeriv g (0, 0, 0, 0, 1) (x, u₀, u₁, u₂, u₃) = deriv (fun w ↦ g (x, u₀, u₁, u₂, w)) u₃ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    (hasDerivAt_comp_dirDeriv5 hg (hasDerivAt_const u₃ x) (hasDerivAt_const u₃ u₀)
      (hasDerivAt_const u₃ u₁) (hasDerivAt_const u₃ u₂) (hasDerivAt_id u₃)).deriv.symm

/-- Coordinate `HasDerivAt` along the fifth slot ($u_{xxx}$) of a differentiable 5-variable map. -/
theorem dirDeriv5_hasDerivAt_4 {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hg : DifferentiableAt ℝ g (x, u₀, u₁, u₂, u₃)) :
    HasDerivAt (fun w ↦ g (x, u₀, u₁, u₂, w))
      (dirDeriv g (0, 0, 0, 0, 1) (x, u₀, u₁, u₂, u₃)) u₃ := by
  simpa only [id_eq, mul_one, mul_zero, add_zero, zero_add] using
    hasDerivAt_comp_dirDeriv5 hg (hasDerivAt_const u₃ x) (hasDerivAt_const u₃ u₀)
      (hasDerivAt_const u₃ u₁) (hasDerivAt_const u₃ u₂) (hasDerivAt_id u₃)

/-- Coordinate `HasDerivAt` identities for `partial2U` and `partial2Ux` of a differentiable
two-variable function $G(u_0, u_1)$. -/
theorem hasDerivAt_partial2_axes {G : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ}
    (hG : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (u₀, u₁)) :
    HasDerivAt (fun w ↦ G w u₁) (partial2U G u₀ u₁) u₀ ∧
    HasDerivAt (fun w ↦ G u₀ w) (partial2Ux G u₀ u₁) u₁ := by
  refine ⟨?_, ?_⟩
  · simpa only [partial2U_apply, id_eq, mul_one, mul_zero, add_zero] using
      hasDerivAt_comp2 hG (hasDerivAt_id u₀) (hasDerivAt_const u₀ u₁)
  · simpa only [partial2Ux_apply, id_eq, mul_one, mul_zero, zero_add] using
      hasDerivAt_comp2 hG (hasDerivAt_const u₁ u₀) (hasDerivAt_id u₁)

/-- Local $C^m$ regularity of `partial2U G` from $C^n$ regularity ($m + 1 \le n$) of $G$. -/
theorem contDiffAt_partial2U {G : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ} {m n : WithTop ℕ∞}
    (hG : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ G q.1 q.2) (u₀, u₁)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ partial2U G q.1 q.2) (u₀, u₁) := by
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ G q.1 q.2
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have hev : dirDeriv G₂ (1, 0) =ᶠ[𝓝 (u₀, u₁)] fun q : ℝ × ℝ ↦ partial2U G q.1 q.2 := by
    filter_upwards [(hG.of_le h1).eventually (by norm_num)] with q hq
    have hcomp := (hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hval : dirDeriv G₂ (1, 0) q = deriv (fun w ↦ G w q.2) q.1 := by
      rw [dirDeriv_apply]
      simpa only [G₂, Function.comp_def, id_eq] using hcomp.deriv.symm
    rw [hval, partial2U_apply]
  exact (contDiffAt_dirDeriv (v := (1, 0)) hG hmn).congr_of_eventuallyEq hev.symm

/-- Local $C^m$ regularity of `partial2Ux G` from $C^n$ regularity ($m + 1 \le n$) of $G$. -/
theorem contDiffAt_partial2Ux {G : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ} {m n : WithTop ℕ∞}
    (hG : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ G q.1 q.2) (u₀, u₁)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ partial2Ux G q.1 q.2) (u₀, u₁) := by
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ G q.1 q.2
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have hev : dirDeriv G₂ (0, 1) =ᶠ[𝓝 (u₀, u₁)] fun q : ℝ × ℝ ↦ partial2Ux G q.1 q.2 := by
    filter_upwards [(hG.of_le h1).eventually (by norm_num)] with q hq
    have hcomp := (hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have hval : dirDeriv G₂ (0, 1) q = deriv (fun w ↦ G q.1 w) q.2 := by
      rw [dirDeriv_apply]
      simpa only [G₂, Function.comp_def, id_eq] using hcomp.deriv.symm
    rw [hval, partial2Ux_apply]
  exact (contDiffAt_dirDeriv (v := (0, 1)) hG hmn).congr_of_eventuallyEq hev.symm

/-! ### Jet-curve differentiation and general residual expansions -/

private noncomputable def jetCurve3 (u : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (u s, deriv u s, iteratedDeriv 2 u s)

private noncomputable def jetCurve5 (u : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (s, u s, deriv u s, iteratedDeriv 2 u s, iteratedDeriv 3 u s)

private lemma hasDerivAt_iteratedDeriv {u : ℝ → ℝ} {n : ℕ} {m : WithTop ℕ∞}
    (hu : ContDiff ℝ m u) (hn : (n : WithTop ℕ∞) < m) (s : ℝ) :
    HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u s) s := by
  have h := (hu.differentiable_iteratedDeriv n hn).differentiableAt.hasDerivAt (x := s)
  rwa [← iteratedDeriv_succ] at h

private lemma hasDerivAt_comp_jetCurve3 {h : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {s : ℝ}
    (hh : DifferentiableAt ℝ h (jetCurve3 u s)) (hu : ContDiff ℝ 4 u) :
    HasDerivAt (fun t ↦ h (jetCurve3 u t))
      (dirDeriv h (1, 0, 0) (jetCurve3 u s) * deriv u s +
        dirDeriv h (0, 1, 0) (jetCurve3 u s) * iteratedDeriv 2 u s +
        dirDeriv h (0, 0, 1) (jetCurve3 u s) * iteratedDeriv 3 u s) s :=
  hasDerivAt_comp_dirDeriv3 hh ((hu.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (by simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hu (n := 1) (by norm_num) s)
    (hasDerivAt_iteratedDeriv hu (n := 2) (by norm_num) s)

private lemma eventually_deriv_comp_jetCurve3 {h : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hh : ContDiffAt ℝ 1 h (jetCurve3 u x)) (hu : ContDiff ℝ 4 u) :
    deriv (fun t ↦ h (jetCurve3 u t)) =ᶠ[𝓝 x] fun s ↦
      dirDeriv h (1, 0, 0) (jetCurve3 u s) * deriv u s +
        dirDeriv h (0, 1, 0) (jetCurve3 u s) * iteratedDeriv 2 u s +
        dirDeriv h (0, 0, 1) (jetCurve3 u s) * iteratedDeriv 3 u s := by
  have hc1 : Continuous (deriv u) := by
    rw [← iteratedDeriv_one]; exact hu.continuous_iteratedDeriv 1 (by norm_num)
  have hc : Continuous (jetCurve3 u) :=
    hu.continuous.prodMk (hc1.prodMk (hu.continuous_iteratedDeriv 2 (by norm_num)))
  filter_upwards [hc.continuousAt.eventually (hh.eventually (by norm_num))] with s hs
  exact (hasDerivAt_comp_jetCurve3 (hs.differentiableAt (by norm_num)) hu).deriv

private lemma hasDerivAt_comp_jetCurve5 {h : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {s : ℝ}
    (hh : DifferentiableAt ℝ h (jetCurve5 u s)) (hu : ContDiff ℝ 5 u) :
    HasDerivAt (fun t ↦ h (jetCurve5 u t))
      (dirDeriv h (1, 0, 0, 0, 0) (jetCurve5 u s) * 1 +
        dirDeriv h (0, 1, 0, 0, 0) (jetCurve5 u s) * deriv u s +
        dirDeriv h (0, 0, 1, 0, 0) (jetCurve5 u s) * iteratedDeriv 2 u s +
        dirDeriv h (0, 0, 0, 1, 0) (jetCurve5 u s) * iteratedDeriv 3 u s +
        dirDeriv h (0, 0, 0, 0, 1) (jetCurve5 u s) * iteratedDeriv 4 u s) s :=
  hasDerivAt_comp_dirDeriv5 hh (hasDerivAt_id s)
    ((hu.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (by simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hu (n := 1) (by norm_num) s)
    (hasDerivAt_iteratedDeriv hu (n := 2) (by norm_num) s)
    (hasDerivAt_iteratedDeriv hu (n := 3) (by norm_num) s)

private lemma eventually_deriv_comp_jetCurve5 {h : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hh : ContDiffAt ℝ 1 h (jetCurve5 u x)) (hu : ContDiff ℝ 5 u) :
    deriv (fun t ↦ h (jetCurve5 u t)) =ᶠ[𝓝 x] fun s ↦
      dirDeriv h (1, 0, 0, 0, 0) (jetCurve5 u s) * 1 +
        dirDeriv h (0, 1, 0, 0, 0) (jetCurve5 u s) * deriv u s +
        dirDeriv h (0, 0, 1, 0, 0) (jetCurve5 u s) * iteratedDeriv 2 u s +
        dirDeriv h (0, 0, 0, 1, 0) (jetCurve5 u s) * iteratedDeriv 3 u s +
        dirDeriv h (0, 0, 0, 0, 1) (jetCurve5 u s) * iteratedDeriv 4 u s := by
  have hc1 : Continuous (deriv u) := by
    rw [← iteratedDeriv_one]; exact hu.continuous_iteratedDeriv 1 (by norm_num)
  have hc : Continuous (jetCurve5 u) := continuous_id.prodMk (hu.continuous.prodMk (hc1.prodMk
    ((hu.continuous_iteratedDeriv 2 (by norm_num)).prodMk
      (hu.continuous_iteratedDeriv 3 (by norm_num)))))
  filter_upwards [hc.continuousAt.eventually (hh.eventually (by norm_num))] with s hs
  exact (hasDerivAt_comp_jetCurve5 (hs.differentiableAt (by norm_num)) hu).deriv

/-- Master Jet Lemma 1: expansion of $g(s) = F(u(s), u'(s), u''(s))$ and its first three
derivatives at $x$ for any $C^5$ profile $u$ matching $(u_0, u_1, u_2)$ at $x$. -/
theorem evalSecondOrder_derivs_gen {F : ℝ → ℝ → ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hF : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (u₀, u₁, u₂)) :
    let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2; let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂)
    let e₀ : ℝ × ℝ × ℝ := (1, 0, 0); let e₁ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
    ∃ Q₁ Q₀ R₄ R₃ R₂ R₁ : ℝ,
      Q₁ = 2 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
        2 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p ∧
      R₄ = 3 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
        3 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p ∧
      R₃ = 3 * dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₂ p * u₁ +
        3 * dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₂ p * u₂ +
        3 * dirDeriv (dirDeriv F₃ e₁) e₂ p ∧
      ∀ (u : ℝ → ℝ) (x : ℝ), ContDiff ℝ 5 u →
        u x = u₀ → deriv u x = u₁ → iteratedDeriv 2 u x = u₂ →
        let u₃ := iteratedDeriv 3 u x; let u₄ := iteratedDeriv 4 u x
        let u₅ := iteratedDeriv 5 u x
        evalSecondOrder F u x = F u₀ u₁ u₂ ∧
        deriv (evalSecondOrder F u) x =
          dirDeriv F₃ e₀ p * u₁ + dirDeriv F₃ e₁ p * u₂ + dirDeriv F₃ e₂ p * u₃ ∧
        iteratedDeriv 2 (evalSecondOrder F u) x =
          dirDeriv F₃ e₂ p * u₄ + dirDeriv (dirDeriv F₃ e₂) e₂ p * u₃ ^ 2 + Q₁ * u₃ + Q₀ ∧
        iteratedDeriv 3 (evalSecondOrder F u) x =
          dirDeriv F₃ e₂ p * u₅ + 3 * dirDeriv (dirDeriv F₃ e₂) e₂ p * u₃ * u₄ + R₄ * u₄ +
            dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p * u₃ ^ 3 +
            R₃ * u₃ ^ 2 + R₂ * u₃ + R₁ := by
  intro F₃ p e₀ e₁ e₂
  have hF2 : ContDiffAt ℝ 2 F₃ p := hF.of_le (by norm_num)
  have hd_e₀ : ContDiffAt ℝ 3 (dirDeriv F₃ e₀) p := contDiffAt_dirDeriv hF (by norm_num)
  have hd_e₁ : ContDiffAt ℝ 3 (dirDeriv F₃ e₁) p := contDiffAt_dirDeriv hF (by norm_num)
  have hd_e₂ : ContDiffAt ℝ 3 (dirDeriv F₃ e₂) p := contDiffAt_dirDeriv hF (by norm_num)
  have hcomm01 := dirDeriv_comm hF2 e₁ e₀; have hcomm02 := dirDeriv_comm hF2 e₂ e₀
  have hcomm12 := dirDeriv_comm hF2 e₂ e₁
  have hcomm_2vw : ∀ v w : ℝ × ℝ × ℝ,
      dirDeriv (dirDeriv (dirDeriv F₃ e₂) v) w p = dirDeriv (dirDeriv (dirDeriv F₃ v) w) e₂ p :=
    fun v w ↦ by
      have h1 : dirDeriv (dirDeriv F₃ e₂) v =ᶠ[𝓝 p] dirDeriv (dirDeriv F₃ v) e₂ := by
        filter_upwards [hF2.eventually (by norm_num)] with q hq; exact dirDeriv_comm hq e₂ v
      have ha : dirDeriv (dirDeriv (dirDeriv F₃ e₂) v) w p =
          dirDeriv (dirDeriv (dirDeriv F₃ v) e₂) w p := dirDeriv_congr_nhds h1
      exact ha.trans (dirDeriv_comm (contDiffAt_dirDeriv (v := v) hF
        (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 4)) e₂ w)
  let Q₁ := 2 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
    2 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p
  let Q₀ := dirDeriv (dirDeriv F₃ e₀) e₀ p * u₁ ^ 2 +
    2 * dirDeriv (dirDeriv F₃ e₀) e₁ p * u₁ * u₂ +
    dirDeriv (dirDeriv F₃ e₁) e₁ p * u₂ ^ 2 + dirDeriv F₃ e₀ p * u₂
  let R₄ := 3 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
    3 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p
  let R₃ := 3 * dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₂ p * u₁ +
    3 * dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₂ p * u₂ + 3 * dirDeriv (dirDeriv F₃ e₁) e₂ p
  let R₂ := dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₀) e₂ p * u₁ ^ 2 +
    2 * dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₁) e₂ p * u₁ * u₂ +
    dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₁) e₂ p * u₂ ^ 2 +
    2 * (dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₀ p * u₁ +
      dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₁ p * u₂) * u₁ +
    2 * (dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₀ p * u₁ +
      dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₁ p * u₂) * u₂ +
    3 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₂ + 3 * dirDeriv (dirDeriv F₃ e₀) e₁ p * u₁ +
    3 * dirDeriv (dirDeriv F₃ e₁) e₁ p * u₂ + dirDeriv F₃ e₀ p
  let R₁ := (dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₀) e₀ p * u₁ +
      dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₀) e₁ p * u₂) * u₁ ^ 2 +
    2 * (dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₁) e₀ p * u₁ +
      dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₁) e₁ p * u₂) * u₁ * u₂ +
    (dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₁) e₀ p * u₁ +
      dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₁) e₁ p * u₂) * u₂ ^ 2 +
    (3 * dirDeriv (dirDeriv F₃ e₀) e₀ p * u₁ + 3 * dirDeriv (dirDeriv F₃ e₀) e₁ p * u₂) * u₂
  refine ⟨Q₁, Q₀, R₄, R₃, R₂, R₁, rfl, rfl, rfl, fun u x hu hx0 hx1 hx2 ↦ ?_⟩
  let u₃ := iteratedDeriv 3 u x; let u₄ := iteratedDeriv 4 u x; let u₅ := iteratedDeriv 5 u x
  have hu4 : ContDiff ℝ 4 u := hu.of_le (by norm_num)
  have hγx : jetCurve3 u x = p := by simp [jetCurve3, p, hx0, hx1, hx2]
  have hg_eq : evalSecondOrder F u = fun s ↦ F₃ (jetCurve3 u s) := by
    ext s; rw [evalSecondOrder_apply]; rfl
  have hd1_ev : deriv (evalSecondOrder F u) =ᶠ[𝓝 x] fun s ↦
      dirDeriv F₃ e₀ (jetCurve3 u s) * deriv u s +
        dirDeriv F₃ e₁ (jetCurve3 u s) * iteratedDeriv 2 u s +
        dirDeriv F₃ e₂ (jetCurve3 u s) * iteratedDeriv 3 u s := by
    rw [hg_eq]; exact eventually_deriv_comp_jetCurve3 (hγx ▸ hF.of_le (by norm_num)) hu4
  have hstep : ∀ {h : ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 h p →
      HasDerivAt (fun s ↦ h (jetCurve3 u s))
        (dirDeriv h e₀ p * u₁ + dirDeriv h e₁ p * u₂ + dirDeriv h e₂ p * u₃) x := fun hh ↦ by
    have h1 := hasDerivAt_comp_jetCurve3 ((hγx ▸ hh).differentiableAt (by norm_num)) hu4
    rwa [hγx, hx1, hx2] at h1
  have hu₁' : HasDerivAt (deriv u) u₂ x := by
    simpa [iteratedDeriv_one, hx2] using hasDerivAt_iteratedDeriv hu (n := 1) (by norm_num) x
  have hu₂' : HasDerivAt (iteratedDeriv 2 u) u₃ x :=
    hasDerivAt_iteratedDeriv hu (n := 2) (by norm_num) x
  have hu₃' : HasDerivAt (iteratedDeriv 3 u) u₄ x :=
    hasDerivAt_iteratedDeriv hu (n := 3) (by norm_num) x
  have du4 : HasDerivAt (iteratedDeriv 4 u) u₅ x :=
    hasDerivAt_iteratedDeriv hu (n := 4) (by norm_num) x
  have hd_e₀_1 := hd_e₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hd_e₁_1 := hd_e₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hd_e₂_1 := hd_e₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hd2_hasDeriv : HasDerivAt (fun s ↦ dirDeriv F₃ e₀ (jetCurve3 u s) * deriv u s +
        dirDeriv F₃ e₁ (jetCurve3 u s) * iteratedDeriv 2 u s +
        dirDeriv F₃ e₂ (jetCurve3 u s) * iteratedDeriv 3 u s)
      (((dirDeriv (dirDeriv F₃ e₀) e₀ p * u₁ + dirDeriv (dirDeriv F₃ e₀) e₁ p * u₂ +
          dirDeriv (dirDeriv F₃ e₀) e₂ p * u₃) * u₁ + dirDeriv F₃ e₀ p * u₂) +
      ((dirDeriv (dirDeriv F₃ e₁) e₀ p * u₁ + dirDeriv (dirDeriv F₃ e₁) e₁ p * u₂ +
          dirDeriv (dirDeriv F₃ e₁) e₂ p * u₃) * u₂ + dirDeriv F₃ e₁ p * u₃) +
      ((dirDeriv (dirDeriv F₃ e₂) e₀ p * u₁ + dirDeriv (dirDeriv F₃ e₂) e₁ p * u₂ +
          dirDeriv (dirDeriv F₃ e₂) e₂ p * u₃) * u₃ + dirDeriv F₃ e₂ p * u₄)) x := by
    convert (((hstep hd_e₀_1).fun_mul hu₁').fun_add
      ((hstep hd_e₁_1).fun_mul hu₂')).fun_add ((hstep hd_e₂_1).fun_mul hu₃') using 1
    rw [hγx, hx1, hx2]
  let G₂ : ℝ → ℝ := fun s ↦
    (dirDeriv (dirDeriv F₃ e₀) e₀ (jetCurve3 u s) * deriv u s ^ 2 +
      2 * dirDeriv (dirDeriv F₃ e₀) e₁ (jetCurve3 u s) * deriv u s * iteratedDeriv 2 u s +
      dirDeriv (dirDeriv F₃ e₁) e₁ (jetCurve3 u s) * iteratedDeriv 2 u s ^ 2 +
      dirDeriv F₃ e₀ (jetCurve3 u s) * iteratedDeriv 2 u s) +
    (2 * dirDeriv (dirDeriv F₃ e₀) e₂ (jetCurve3 u s) * deriv u s +
      2 * dirDeriv (dirDeriv F₃ e₁) e₂ (jetCurve3 u s) * iteratedDeriv 2 u s +
      dirDeriv F₃ e₁ (jetCurve3 u s)) * iteratedDeriv 3 u s +
    dirDeriv (dirDeriv F₃ e₂) e₂ (jetCurve3 u s) * iteratedDeriv 3 u s ^ 2 +
    dirDeriv F₃ e₂ (jetCurve3 u s) * iteratedDeriv 4 u s
  have hc1_4 : Continuous (deriv u) := by
    rw [← iteratedDeriv_one]; exact hu4.continuous_iteratedDeriv 1 (by norm_num)
  have hcont_γ3 : Continuous (jetCurve3 u) :=
    hu4.continuous.prodMk (hc1_4.prodMk (hu4.continuous_iteratedDeriv 2 (by norm_num)))
  have hd2_ev : deriv (deriv (evalSecondOrder F u)) =ᶠ[𝓝 x] G₂ := by
    refine hd1_ev.deriv.trans ?_
    filter_upwards [hcont_γ3.continuousAt.eventually ((hγx ▸ hd_e₀_1).eventually (by norm_num)),
      hcont_γ3.continuousAt.eventually ((hγx ▸ hd_e₁_1).eventually (by norm_num)),
      hcont_γ3.continuousAt.eventually ((hγx ▸ hd_e₂_1).eventually (by norm_num)),
      hcont_γ3.continuousAt.eventually ((hγx ▸ hF2).eventually (by norm_num))] with
      s hs0 hs1 hs2 hFs
    have du1 : HasDerivAt (deriv u) (iteratedDeriv 2 u s) s := by
      simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hu4 (n := 1) (by norm_num) s
    rw [((((hasDerivAt_comp_jetCurve3 (hs0.differentiableAt (by norm_num)) hu4).fun_mul du1).fun_add
      ((hasDerivAt_comp_jetCurve3 (hs1.differentiableAt (by norm_num)) hu4).fun_mul
        (hasDerivAt_iteratedDeriv hu4 (n := 2) (by norm_num) s))).fun_add
      ((hasDerivAt_comp_jetCurve3 (hs2.differentiableAt (by norm_num)) hu4).fun_mul
        (hasDerivAt_iteratedDeriv hu (n := 3) (by norm_num) s))).deriv]
    dsimp only [G₂]; rw [dirDeriv_comm hFs e₁ e₀, dirDeriv_comm hFs e₂ e₀,
      dirDeriv_comm hFs e₂ e₁]; ring
  have hd3_val : iteratedDeriv 3 (evalSecondOrder F u) x =
      dirDeriv F₃ e₂ p * u₅ + 3 * dirDeriv (dirDeriv F₃ e₂) e₂ p * u₃ * u₄ +
        R₄ * u₄ + dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p * u₃ ^ 3 +
        R₃ * u₃ ^ 2 + R₂ * u₃ + R₁ := by
    have hd_e₀_2 := hd_e₀.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hd_e₁_2 := hd_e₁.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hd_e₂_2 := hd_e₂.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have t1 := (hstep (contDiffAt_dirDeriv (v := e₀) hd_e₀_2 (by norm_num))).fun_mul
      (by convert hu₁'.fun_pow 2 using 1)
    have t2 := (((hstep (contDiffAt_dirDeriv (v := e₁) hd_e₀_2 (by norm_num))).const_mul 2).fun_mul
      hu₁').fun_mul hu₂'
    have t3 := (hstep (contDiffAt_dirDeriv (v := e₁) hd_e₁_2 (by norm_num))).fun_mul
      (by convert hu₂'.fun_pow 2 using 1)
    have t4 := (hstep hd_e₀_1).fun_mul hu₂'
    have t5 :=
      ((((hstep (contDiffAt_dirDeriv (v := e₂) hd_e₀_2 (by norm_num))).const_mul 2).fun_mul hu₁'
        |>.fun_add
        (((hstep (contDiffAt_dirDeriv (v := e₂) hd_e₁_2 (by norm_num))).const_mul 2).fun_mul hu₂')
        |>.fun_add (hstep hd_e₁_1)).fun_mul hu₃')
    have t6 := (hstep (contDiffAt_dirDeriv (v := e₂) hd_e₂_2 (by norm_num))).fun_mul
      (by convert hu₃'.fun_pow 2 using 1)
    have hall := (((((t1.fun_add t2).fun_add t3).fun_add t4).fun_add t5).fun_add t6).fun_add
      ((hstep hd_e₂_1).fun_mul du4)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_ev.deriv_eq, hall.deriv,
      hγx, hx1, hx2]
    rw [hcomm01, hcomm02, hcomm12, hcomm_2vw e₂ e₀, hcomm_2vw e₂ e₁, hcomm_2vw e₀ e₂,
      hcomm_2vw e₁ e₂]
    dsimp only [u₃, u₄, u₅, R₄, R₃, R₂, R₁]; ring
  refine ⟨by rw [evalSecondOrder_apply, hx0, hx1, hx2], ?_, ?_, hd3_val⟩
  · rw [hd1_ev.eq_of_nhds, hγx, hx1, hx2]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq, hd2_hasDeriv.deriv]
    dsimp only [Q₁, Q₀, u₃, u₄]; rw [hcomm01, hcomm02, hcomm12]; ring

/-- Master Jet Lemma 2: expansion of $\psi(s) = \eta(s, u(s), u'(s), u''(s), u'''(s))$ and its
first two derivatives at $x$ for any $C^5$ profile $u$ matching $(u_0, u_1, u_2, u_3)$ at $x$. -/
theorem evalThirdOrder_derivs_gen {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hη : ContDiffAt ℝ 3
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (x, u₀, u₁, u₂, u₃)) :
    let η₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    let q : ℝ × ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂, u₃)
    let ex : ℝ × ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0, 0); let e₀ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0, 0)
    let e₁ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0, 0); let e₂ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1, 0)
    let e₃ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0, 1)
    ∃ S₀ : ℝ,
      S₀ =
        (dirDeriv (dirDeriv η₅ ex) ex q + dirDeriv (dirDeriv η₅ ex) e₀ q * u₁ +
          dirDeriv (dirDeriv η₅ ex) e₁ q * u₂ + dirDeriv (dirDeriv η₅ ex) e₂ q * u₃) +
        (dirDeriv (dirDeriv η₅ e₀) ex q + dirDeriv (dirDeriv η₅ e₀) e₀ q * u₁ +
          dirDeriv (dirDeriv η₅ e₀) e₁ q * u₂ + dirDeriv (dirDeriv η₅ e₀) e₂ q * u₃) * u₁ +
        (dirDeriv (dirDeriv η₅ e₁) ex q + dirDeriv (dirDeriv η₅ e₁) e₀ q * u₁ +
          dirDeriv (dirDeriv η₅ e₁) e₁ q * u₂ + dirDeriv (dirDeriv η₅ e₁) e₂ q * u₃) * u₂ +
        (dirDeriv (dirDeriv η₅ e₂) ex q + dirDeriv (dirDeriv η₅ e₂) e₀ q * u₁ +
          dirDeriv (dirDeriv η₅ e₂) e₁ q * u₂ + dirDeriv (dirDeriv η₅ e₂) e₂ q * u₃) * u₃ +
        dirDeriv η₅ e₀ q * u₂ + dirDeriv η₅ e₁ q * u₃ ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ 5 u → u x = u₀ → deriv u x = u₁ →
        iteratedDeriv 2 u x = u₂ → iteratedDeriv 3 u x = u₃ →
        let u₄ := iteratedDeriv 4 u x; let u₅ := iteratedDeriv 5 u x
        evalThirdOrder η u x = η x u₀ u₁ u₂ u₃ ∧
        deriv (evalThirdOrder η u) x =
          dirDeriv η₅ e₃ q * u₄ +
            (dirDeriv η₅ ex q + dirDeriv η₅ e₀ q * u₁ + dirDeriv η₅ e₁ q * u₂ +
              dirDeriv η₅ e₂ q * u₃) ∧
        iteratedDeriv 2 (evalThirdOrder η u) x =
          dirDeriv η₅ e₃ q * u₅ + dirDeriv (dirDeriv η₅ e₃) e₃ q * u₄ ^ 2 +
            (2 * (dirDeriv (dirDeriv η₅ ex) e₃ q + dirDeriv (dirDeriv η₅ e₀) e₃ q * u₁ +
              dirDeriv (dirDeriv η₅ e₁) e₃ q * u₂ + dirDeriv (dirDeriv η₅ e₂) e₃ q * u₃) +
              dirDeriv η₅ e₂ q) * u₄ + S₀ := by
  intro η₅ q ex e₀ e₁ e₂ e₃
  have hη2 : ContDiffAt ℝ 2 η₅ q := hη.of_le (by norm_num)
  let D₀ := fun (h : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) ↦
    dirDeriv h ex q + dirDeriv h e₀ q * u₁ + dirDeriv h e₁ q * u₂ + dirDeriv h e₂ q * u₃
  let S₀ := D₀ (dirDeriv η₅ ex) + D₀ (dirDeriv η₅ e₀) * u₁ + D₀ (dirDeriv η₅ e₁) * u₂ +
    D₀ (dirDeriv η₅ e₂) * u₃ + dirDeriv η₅ e₀ q * u₂ + dirDeriv η₅ e₁ q * u₃
  refine ⟨S₀, rfl, fun u hu hx0 hx1 hx2 hx3 ↦ ?_⟩
  let u₄ := iteratedDeriv 4 u x; let u₅ := iteratedDeriv 5 u x
  have hqx : jetCurve5 u x = q := by simp [jetCurve5, q, hx0, hx1, hx2, hx3]
  have hψ_eq : evalThirdOrder η u = fun s ↦ η₅ (jetCurve5 u s) := by
    ext s; rw [evalThirdOrder_apply]; rfl
  have hd1_ev : deriv (evalThirdOrder η u) =ᶠ[𝓝 x] fun s ↦
      dirDeriv η₅ ex (jetCurve5 u s) * 1 + dirDeriv η₅ e₀ (jetCurve5 u s) * deriv u s +
        dirDeriv η₅ e₁ (jetCurve5 u s) * iteratedDeriv 2 u s +
        dirDeriv η₅ e₂ (jetCurve5 u s) * iteratedDeriv 3 u s +
        dirDeriv η₅ e₃ (jetCurve5 u s) * iteratedDeriv 4 u s := by
    rw [hψ_eq]; exact eventually_deriv_comp_jetCurve5 (hqx ▸ hη.of_le (by norm_num)) hu
  have hstep5 : ∀ {h : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 h q →
      HasDerivAt (fun s ↦ h (jetCurve5 u s)) (D₀ h + dirDeriv h e₃ q * u₄) x := fun hh ↦ by
    have h1 := hasDerivAt_comp_jetCurve5 ((hqx ▸ hh).differentiableAt (by norm_num)) hu
    rw [hqx, hx1, hx2, hx3] at h1; convert h1 using 1; dsimp only [D₀, u₄]; ring
  have du1 : HasDerivAt (deriv u) u₂ x := by
    simpa [iteratedDeriv_one, hx2] using hasDerivAt_iteratedDeriv hu (n := 1) (by norm_num) x
  have du2 : HasDerivAt (iteratedDeriv 2 u) u₃ x := by
    simpa [hx3] using hasDerivAt_iteratedDeriv hu (n := 2) (by norm_num) x
  have du3 : HasDerivAt (iteratedDeriv 3 u) u₄ x :=
    hasDerivAt_iteratedDeriv hu (n := 3) (by norm_num) x
  have du4 : HasDerivAt (iteratedDeriv 4 u) u₅ x :=
    hasDerivAt_iteratedDeriv hu (n := 4) (by norm_num) x
  refine ⟨by rw [evalThirdOrder_apply, hx0, hx1, hx2, hx3], ?_, ?_⟩
  · rw [hd1_ev.eq_of_nhds, hqx, hx1, hx2, hx3]; ring
  · have h1m : (1 : WithTop ℕ∞) + 1 ≤ 3 := by norm_num
    have hall :=
      ((((((hstep5 (contDiffAt_dirDeriv (v := ex) hη h1m)).mul_const 1).fun_add
        ((hstep5 (contDiffAt_dirDeriv (v := e₀) hη h1m)).fun_mul du1)).fun_add
        ((hstep5 (contDiffAt_dirDeriv (v := e₁) hη h1m)).fun_mul du2)).fun_add
        ((hstep5 (contDiffAt_dirDeriv (v := e₂) hη h1m)).fun_mul du3)).fun_add
        ((hstep5 (contDiffAt_dirDeriv (v := e₃) hη h1m)).fun_mul du4))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq, hall.deriv, hqx, hx1, hx2, hx3]
    dsimp only [S₀, D₀, u₄, u₅]
    rw [dirDeriv_comm hη2 e₃ ex, dirDeriv_comm hη2 e₃ e₀,
      dirDeriv_comm hη2 e₃ e₁, dirDeriv_comm hη2 e₃ e₂]; ring

/-- Reduction of `lieBacklundResidual F η u x` to evaluation on the fifth-order Taylor polynomial
`jetPoly5` matching $u$ up to order $5$ at $x$. -/
theorem lieBacklundResidual_eq_jetPoly5 {F : ℝ → ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (u x, deriv u x, iteratedDeriv 2 u x))
    (hη : ContDiffAt ℝ 3
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (x, u x, deriv u x, iteratedDeriv 2 u x, iteratedDeriv 3 u x))
    (hu : ContDiff ℝ 5 u) :
    lieBacklundResidual F η u x =
      lieBacklundResidual F η (jetPoly5 x (u x) (deriv u x) (iteratedDeriv 2 u x)
        (iteratedDeriv 3 u x) (iteratedDeriv 4 u x) (iteratedDeriv 5 u x)) x := by
  let v := jetPoly5 x (u x) (deriv u x) (iteratedDeriv 2 u x)
    (iteratedDeriv 3 u x) (iteratedDeriv 4 u x) (iteratedDeriv 5 u x)
  obtain ⟨_, _, _, _, _, _, _, _, _, hF_gen⟩ := evalSecondOrder_derivs_gen hF
  obtain ⟨_, _, hη_gen⟩ := evalThirdOrder_derivs_gen hη
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hF_gen u x hu rfl rfl rfl
  obtain ⟨hψ0, hψ1, hψ2⟩ := hη_gen u hu rfl rfl rfl rfl
  obtain ⟨vg0, vg1, vg2, vg3⟩ := hF_gen v x (contDiff_jetPoly5 _ _ _ _ _ _ _)
    (jetPoly5_eval_self _ _ _ _ _ _ _) (deriv_jetPoly5_self _ _ _ _ _ _ _)
    (iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _)
  obtain ⟨vψ0, vψ1, vψ2⟩ := hη_gen v (contDiff_jetPoly5 _ _ _ _ _ _ _)
    (jetPoly5_eval_self _ _ _ _ _ _ _) (deriv_jetPoly5_self _ _ _ _ _ _ _)
    (iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _)
    (iteratedDeriv_three_jetPoly5_self _ _ _ _ _ _ _)
  simp only [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply,
    jetPoly5_eval_self, deriv_jetPoly5_self, iteratedDeriv_two_jetPoly5_self,
    iteratedDeriv_three_jetPoly5_self, iteratedDeriv_four_jetPoly5_self,
    iteratedDeriv_five_jetPoly5_self, v] at vg0 vg1 vg2 vg3 vψ0 vψ1 vψ2 ⊢
  rw [hg0, hg1, hg2, hg3, hψ0, hψ1, hψ2, vg0, vg1, vg2, vg3, vψ0, vψ1, vψ2]

/-- Master Jet Lemma 3: quadratic-in-$u_4$ structure of `lieBacklundResidual F η` evaluated on
`jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅`. -/
theorem lieBacklundResidual_jetPoly5_expand {F : ℝ → ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (hF : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (u₀, u₁, u₂))
    (hη : ContDiffAt ℝ 3
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (x, u₀, u₁, u₂, u₃)) :
    let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2; let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂)
    let e₀ : ℝ × ℝ × ℝ := (1, 0, 0); let e₁ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
    let η₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    let q : ℝ × ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂, u₃)
    let ex : ℝ × ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0, 0); let f₀ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0, 0)
    let f₁ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0, 0); let f₂ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1, 0)
    let f₃ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0, 1)
    ∀ u₄ u₅ : ℝ, lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) x =
      (-dirDeriv F₃ e₂ p * dirDeriv (dirDeriv η₅ f₃) f₃ q) * u₄ ^ 2 +
        (3 * dirDeriv (dirDeriv F₃ e₂) e₂ p * dirDeriv η₅ f₃ q * u₃ +
          3 * (dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
            dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂) * dirDeriv η₅ f₃ q -
          2 * dirDeriv F₃ e₂ p *
            (dirDeriv (dirDeriv η₅ ex) f₃ q + dirDeriv (dirDeriv η₅ f₀) f₃ q * u₁ +
              dirDeriv (dirDeriv η₅ f₁) f₃ q * u₂ + dirDeriv (dirDeriv η₅ f₂) f₃ q * u₃)) *
          u₄ + lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ 0 0) x := by
  intro F₃ p e₀ e₁ e₂ η₅ q ex f₀ f₁ f₂ f₃
  obtain ⟨Q₁, Q₀, _, R₃, R₂, R₁, _, hR₄, _, hF_jets⟩ := evalSecondOrder_derivs_gen hF
  obtain ⟨S₀, _, hη_jets⟩ := evalThirdOrder_derivs_gen hη
  have hF_diff : DifferentiableAt ℝ F₃ p := hF.differentiableAt (by norm_num)
  have hη_diff : DifferentiableAt ℝ η₅ q := hη.differentiableAt (by norm_num)
  let c₂ : ℝ := -dirDeriv F₃ e₂ p * dirDeriv (dirDeriv η₅ f₃) f₃ q
  let c₁ : ℝ := 3 * dirDeriv (dirDeriv F₃ e₂) e₂ p * dirDeriv η₅ f₃ q * u₃ +
    3 * (dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
      dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂) * dirDeriv η₅ f₃ q -
    2 * dirDeriv F₃ e₂ p *
      (dirDeriv (dirDeriv η₅ ex) f₃ q + dirDeriv (dirDeriv η₅ f₀) f₃ q * u₁ +
        dirDeriv (dirDeriv η₅ f₁) f₃ q * u₂ + dirDeriv (dirDeriv η₅ f₂) f₃ q * u₃)
  let c₀ : ℝ := dirDeriv η₅ f₀ q * F u₀ u₁ u₂ +
    dirDeriv η₅ f₁ q * (dirDeriv F₃ e₀ p * u₁ + dirDeriv F₃ e₁ p * u₂ + dirDeriv F₃ e₂ p * u₃) +
    dirDeriv η₅ f₂ q * (dirDeriv (dirDeriv F₃ e₂) e₂ p * u₃ ^ 2 + Q₁ * u₃ + Q₀) +
    dirDeriv η₅ f₃ q * (dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p * u₃ ^ 3 +
      R₃ * u₃ ^ 2 + R₂ * u₃ + R₁) -
    (dirDeriv F₃ e₀ p * η x u₀ u₁ u₂ u₃ +
      dirDeriv F₃ e₁ p * (dirDeriv η₅ ex q + dirDeriv η₅ f₀ q * u₁ +
        dirDeriv η₅ f₁ q * u₂ + dirDeriv η₅ f₂ q * u₃) + dirDeriv F₃ e₂ p * S₀)
  have h_eval : ∀ u₄ u₅ : ℝ,
      lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) x = c₂ * u₄ ^ 2 + c₁ * u₄ + c₀ := by
    intro u₄ u₅
    obtain ⟨hg0, hg1, hg2, hg3⟩ := hF_jets (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) x
      (contDiff_jetPoly5 _ _ _ _ _ _ _) (jetPoly5_eval_self _ _ _ _ _ _ _)
      (deriv_jetPoly5_self _ _ _ _ _ _ _) (iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _)
    obtain ⟨hψ0, hψ1, hψ2⟩ := hη_jets (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅)
      (contDiff_jetPoly5 _ _ _ _ _ _ _) (jetPoly5_eval_self _ _ _ _ _ _ _)
      (deriv_jetPoly5_self _ _ _ _ _ _ _) (iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _)
      (iteratedDeriv_three_jetPoly5_self _ _ _ _ _ _ _)
    rw [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply]
    simp only [jetPoly5_eval_self, deriv_jetPoly5_self, iteratedDeriv_two_jetPoly5_self,
      iteratedDeriv_three_jetPoly5_self, iteratedDeriv_four_jetPoly5_self,
      iteratedDeriv_five_jetPoly5_self] at hg0 hg1 hg2 hg3 hψ0 hψ1 hψ2 ⊢
    rw [partialU_apply, partialUx_apply, partialUxx_apply,
      ← dirDeriv3_e₀ hF_diff, ← dirDeriv3_e₁ hF_diff, ← dirDeriv3_e₂ hF_diff,
      ← dirDeriv5_e₀ hη_diff, ← dirDeriv5_e₁ hη_diff, ← dirDeriv5_e₂ hη_diff,
      ← dirDeriv5_e₃ hη_diff, hg0, hg1, hg2, hg3, hψ0, hψ1, hψ2, hR₄]
    dsimp only [c₂, c₁, c₀]; ring
  intro u₄ u₅; have h00 := h_eval 0 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h00
  rw [h_eval u₄ u₅, h00]

end Papers.arxiv_2406_07425
