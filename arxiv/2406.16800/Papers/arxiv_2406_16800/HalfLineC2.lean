module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.Spaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Half-Line $C^2([0, \infty])$ Calculus and Second-Derivative Tests

Calculus foundations on the one-point compactified half-line $C([0, \infty])$
(`C(ℝ≥0∞, ℝ)`) supporting the snapping-out and Walsh Feller generators and Lord Kelvin reflection
extensions:

1. Half-line $C^2$ regularity (`IsHalfLineC2`), right-hand first and second derivatives
   (`halfLineDeriv`, `halfLineSecondDeriv`), and the continuous second-derivative operator
   (`halfLineLaplacian`), together with exponential decay maps, restriction from
   `laplacianEReal.domain`, and $C^2$ gluing at $x = 0$ into `laplacianEReal.domain`.
2. Second-derivative tests on `[0, ∞]` at interior maxima and at the boundary point `0`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `halfLineFun`, `halfLineDeriv`, `halfLineSecondDeriv`, `IsHalfLineC2`, `halfLineLaplacian`,
  `expDecayMap`, `isHalfLineC2_expDecayMap`, `isHalfLineC2_restrictEReal`,
  `gluedEReal`, `gluedEReal_mem_laplacianEReal_domain`.
* `halfLineSecondDeriv_nonpos_of_isMax_pos`, `halfLineDeriv_zero_nonpos_of_isMax`,
  `halfLineSecondDeriv_zero_nonpos_of_isMax`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 1.1–1.2 & Proposition `\label{tgt:prop1}`, `\label{tgt:prop2}`: half-line $C^2$ domain
  conditions and positive-maximum derivative bounds.
* Lemma `\label{coo:lem1}` (Step IV) & Theorem `\label{coc:thm1}`(c): $C^2$ gluing at $x = 0$
  into the domain of the 1D Laplacian on $C([-\infty, \infty])$.

-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Set

namespace Papers.arxiv_2406_16800

/-! ### 1. Half-line $C^2([0, \infty])$ regularity and derivatives -/

section HalfLineC2

/-- View `f : C(ℝ≥0∞, ℝ)` as a function `ℝ → ℝ` via `ENNReal.ofReal`. -/
def halfLineFun (f : C(ℝ≥0∞, ℝ)) (x : ℝ) : ℝ :=
  f (ENNReal.ofReal x)

@[simp, grind =]
theorem halfLineFun_apply (f : C(ℝ≥0∞, ℝ)) (x : ℝ) :
    halfLineFun f x = f (ENNReal.ofReal x) :=
  rfl

/-- Right-hand first derivative of `f : C(ℝ≥0∞, ℝ)` along `[0, ∞)`. -/
def halfLineDeriv (f : C(ℝ≥0∞, ℝ)) (x : ℝ) : ℝ :=
  derivWithin (halfLineFun f) (Ici (0 : ℝ)) x

theorem halfLineDeriv_def (f : C(ℝ≥0∞, ℝ)) (x : ℝ) :
    halfLineDeriv f x = derivWithin (halfLineFun f) (Ici (0 : ℝ)) x :=
  rfl

/-- Right-hand second derivative of `f : C(ℝ≥0∞, ℝ)` along `[0, ∞)`. -/
def halfLineSecondDeriv (f : C(ℝ≥0∞, ℝ)) (x : ℝ) : ℝ :=
  derivWithin (halfLineDeriv f) (Ici (0 : ℝ)) x

theorem halfLineSecondDeriv_def (f : C(ℝ≥0∞, ℝ)) (x : ℝ) :
    halfLineSecondDeriv f x = derivWithin (halfLineDeriv f) (Ici (0 : ℝ)) x :=
  rfl

/-- Half-line $C^2([0, \infty])$ regularity: `f` is twice continuously differentiable on `[0, ∞)`
and its second derivative extends continuously to `[0, ∞]`. -/
def IsHalfLineC2 (f : C(ℝ≥0∞, ℝ)) : Prop :=
  ContDiffOn ℝ 2 (halfLineFun f) (Ici (0 : ℝ)) ∧
    ∃ g : C(ℝ≥0∞, ℝ), ∀ x : ℝ, 0 ≤ x → halfLineSecondDeriv f x = g (ENNReal.ofReal x)

theorem isHalfLineC2_def (f : C(ℝ≥0∞, ℝ)) :
    IsHalfLineC2 f ↔
      ContDiffOn ℝ 2 (halfLineFun f) (Ici (0 : ℝ)) ∧
        ∃ g : C(ℝ≥0∞, ℝ), ∀ x : ℝ, 0 ≤ x → halfLineSecondDeriv f x = g (ENNReal.ofReal x) :=
  Iff.rfl

@[simp, grind =]
theorem isHalfLineC2_iff (f : C(ℝ≥0∞, ℝ)) :
    IsHalfLineC2 f ↔
      ContDiffOn ℝ 2 (halfLineFun f) (Ici (0 : ℝ)) ∧
        ∃ g : C(ℝ≥0∞, ℝ), ∀ x : ℝ, 0 ≤ x → halfLineSecondDeriv f x = g (ENNReal.ofReal x) :=
  Iff.rfl

/-- For `IsHalfLineC2 f`, the continuous second derivative `f'' ∈ C(ℝ≥0∞, ℝ)`. -/
def halfLineLaplacian {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) : C(ℝ≥0∞, ℝ) :=
  hf.2.choose

@[simp, grind =]
theorem halfLineLaplacian_ofReal {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) {x : ℝ} (hx : 0 ≤ x) :
    halfLineLaplacian hf (ENNReal.ofReal x) = halfLineSecondDeriv f x :=
  (hf.2.choose_spec x hx).symm

/-- Any continuous function on `[0, ∞]` agreeing with `halfLineSecondDeriv f` on `[0, ∞)` coincides
with `halfLineLaplacian hf`. -/
theorem halfLineLaplacian_eq {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) {g : C(ℝ≥0∞, ℝ)}
    (hg : ∀ x : ℝ, 0 ≤ x → halfLineSecondDeriv f x = g (ENNReal.ofReal x)) :
    halfLineLaplacian hf = g := by
  ext x
  cases x with
  | coe y =>
      have h1 := halfLineLaplacian_ofReal hf y.coe_nonneg
      have h2 := hg y y.coe_nonneg
      simpa [ENNReal.ofReal_coe_nnreal] using h1.trans h2
  | top =>
      have ht1 := ((halfLineLaplacian hf).continuous.tendsto ⊤).comp
        (ENNReal.tendsto_coe_nhds_top.mpr tendsto_id)
      have ht2 := (g.continuous.tendsto ⊤).comp (ENNReal.tendsto_coe_nhds_top.mpr tendsto_id)
      refine tendsto_nhds_unique ht1 (ht2.congr fun y : ℝ≥0 ↦ ?_)
      have h1 := halfLineLaplacian_ofReal hf y.coe_nonneg
      have h2 := hg y y.coe_nonneg
      simpa [ENNReal.ofReal_coe_nnreal] using (h1.trans h2).symm

theorem IsHalfLineC2.differentiableOn_Ici {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    DifferentiableOn ℝ (halfLineFun f) (Ici (0 : ℝ)) :=
  ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp
    ((show (2 : WithTop ℕ∞) = 1 + 1 by norm_num) ▸ hf.1)).1

theorem IsHalfLineC2.contDiffOn_deriv {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    ContDiffOn ℝ 1 (halfLineDeriv f) (Ici (0 : ℝ)) :=
  ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp
    ((show (2 : WithTop ℕ∞) = 1 + 1 by norm_num) ▸ hf.1)).2.2

theorem IsHalfLineC2.differentiableOn_deriv {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    DifferentiableOn ℝ (halfLineDeriv f) (Ici (0 : ℝ)) :=
  ((contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Ici 0)).mp
    ((show (1 : WithTop ℕ∞) = 0 + 1 by norm_num) ▸ hf.contDiffOn_deriv)).1

theorem IsHalfLineC2.continuousOn_secondDeriv {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    ContinuousOn (halfLineSecondDeriv f) (Ici (0 : ℝ)) :=
  contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Ici 0)).mp
    ((show (1 : WithTop ℕ∞) = 0 + 1 by norm_num) ▸ hf.contDiffOn_deriv)).2.2

theorem IsHalfLineC2.halfLineDeriv_eq_deriv {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) {x : ℝ}
    (hx : 0 < x) :
    halfLineDeriv f x = deriv (halfLineFun f) x :=
  ((hf.differentiableOn_Ici x hx.le).differentiableAt (Ici_mem_nhds hx)).derivWithin
    (uniqueDiffOn_Ici 0 x hx.le)

theorem IsHalfLineC2.halfLineSecondDeriv_eq_deriv {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) {x : ℝ}
    (hx : 0 < x) :
    halfLineSecondDeriv f x = deriv (deriv (halfLineFun f)) x := by
  have heq : halfLineDeriv f =ᶠ[𝓝 x] deriv (halfLineFun f) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hf.halfLineDeriv_eq_deriv hy
  have hdw : halfLineSecondDeriv f x = deriv (halfLineDeriv f) x :=
    ((hf.differentiableOn_deriv x hx.le).differentiableAt (Ici_mem_nhds hx)).derivWithin
      (uniqueDiffOn_Ici 0 x hx.le)
  exact hdw.trans heq.deriv_eq

/-- For `IsHalfLineC2 f`, `f''(∞) = 0` and `lim_{x → ∞} f'(x) = 0`. -/
theorem IsHalfLineC2.laplacian_top_and_tendsto_deriv_zero {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    halfLineLaplacian hf ⊤ = 0 ∧ Tendsto (halfLineDeriv f) atTop (𝓝 0) := by
  have hmf : Tendsto (halfLineFun f) atTop (𝓝 (f ⊤)) :=
    (tendsto_ennreal_atTop_iff_ofReal f (f ⊤)).mp ((continuous_ennreal_iff f).mp f.continuous).2
  have hlg : Tendsto (fun x : ℝ ↦ halfLineLaplacian hf (ENNReal.ofReal x)) atTop
      (𝓝 (halfLineLaplacian hf ⊤)) :=
    (tendsto_ennreal_atTop_iff_ofReal (halfLineLaplacian hf) _).mp
      ((continuous_ennreal_iff (halfLineLaplacian hf)).mp (halfLineLaplacian hf).continuous).2
  have hl : Tendsto (fun x : ℝ ↦ deriv (deriv (halfLineFun f)) x) atTop
      (𝓝 (halfLineLaplacian hf ⊤)) := by
    refine hlg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [halfLineLaplacian_ofReal hf hx.le, hf.halfLineSecondDeriv_eq_deriv hx]
  obtain ⟨hl0, hderiv0⟩ := tendsto_deriv_atTop_zero_of_contDiffOn hf.1 hmf hl
  refine ⟨hl0, hderiv0.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (hf.halfLineDeriv_eq_deriv hx).symm

@[simp, grind =]
theorem halfLineLaplacian_top {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    halfLineLaplacian hf ⊤ = 0 :=
  hf.laplacian_top_and_tendsto_deriv_zero.1

theorem IsHalfLineC2.tendsto_deriv_atTop_zero {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) :
    Tendsto (halfLineDeriv f) atTop (𝓝 0) :=
  hf.laplacian_top_and_tendsto_deriv_zero.2

/-- Construct `IsHalfLineC2 f` from explicit first and second derivative functions on `[0, ∞)`
with `f''` continuous on `[0, ∞)` and convergent at `+∞`. -/
theorem isHalfLineC2_of_hasDerivWithinAt {f : C(ℝ≥0∞, ℝ)} {df ddf : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (halfLineFun f) (df x) (Ici 0) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt df (ddf x) (Ici 0) x)
    (hcont : ContinuousOn ddf (Ici 0)) {l : ℝ} (hlim : Tendsto ddf atTop (𝓝 l)) :
    IsHalfLineC2 f := by
  have hdf_eq : Set.EqOn (halfLineDeriv f) df (Ici 0) := fun x hx ↦
    (h1 x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hddf_eq : Set.EqOn (halfLineSecondDeriv f) ddf (Ici 0) := fun x hx ↦
    ((h2 x hx).congr hdf_eq (hdf_eq hx)).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hcd2 : ContDiffOn ℝ 2 (halfLineFun f) (Ici 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun x hx ↦ (h1 x hx).differentiableWithinAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun x hx ↦ ((h2 x hx).congr hdf_eq (hdf_eq hx)).differentiableWithinAt,
      fun h ↦ absurd h (by decide), contDiffOn_zero.mpr (hcont.congr hddf_eq)⟩
  refine ⟨hcd2, mkHalfLine ddf hcont l hlim, fun x hx ↦ ?_⟩
  rw [mkHalfLine_ofReal _ _ _ _ hx, hddf_eq hx]

theorem isHalfLineC2_const (c : ℝ) : IsHalfLineC2 (ContinuousMap.const ℝ≥0∞ c) :=
  isHalfLineC2_of_hasDerivWithinAt
    (fun _ _ ↦ hasDerivWithinAt_const _ _ c)
    (fun _ _ ↦ hasDerivWithinAt_const _ _ (0 : ℝ))
    continuousOn_const tendsto_const_nhds

theorem halfLineDeriv_const (c x : ℝ) (hx : 0 ≤ x) :
    halfLineDeriv (ContinuousMap.const ℝ≥0∞ c) x = 0 :=
  (hasDerivWithinAt_const x (Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem halfLineSecondDeriv_const (c x : ℝ) (hx : 0 ≤ x) :
    halfLineSecondDeriv (ContinuousMap.const ℝ≥0∞ c) x = 0 := by
  have h : HasDerivWithinAt (halfLineDeriv (ContinuousMap.const ℝ≥0∞ c)) 0 (Ici 0) x :=
    (hasDerivWithinAt_const x (Ici 0) (0 : ℝ)).congr
      (fun y hy ↦ halfLineDeriv_const c y hy) (halfLineDeriv_const c x hx)
  exact h.derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem isHalfLineC2_zero : IsHalfLineC2 (0 : C(ℝ≥0∞, ℝ)) :=
  isHalfLineC2_const 0

theorem halfLineDeriv_add {f₁ f₂ : C(ℝ≥0∞, ℝ)} (h₁ : IsHalfLineC2 f₁) (h₂ : IsHalfLineC2 f₂)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineDeriv (f₁ + f₂) x = halfLineDeriv f₁ x + halfLineDeriv f₂ x :=
  ((h₁.differentiableOn_Ici x hx).hasDerivWithinAt.add
    (h₂.differentiableOn_Ici x hx).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem halfLineSecondDeriv_add {f₁ f₂ : C(ℝ≥0∞, ℝ)} (h₁ : IsHalfLineC2 f₁) (h₂ : IsHalfLineC2 f₂)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineSecondDeriv (f₁ + f₂) x = halfLineSecondDeriv f₁ x + halfLineSecondDeriv f₂ x := by
  have hd : HasDerivWithinAt (halfLineDeriv (f₁ + f₂))
      (halfLineSecondDeriv f₁ x + halfLineSecondDeriv f₂ x) (Ici 0) x :=
    ((h₁.differentiableOn_deriv x hx).hasDerivWithinAt.add
      (h₂.differentiableOn_deriv x hx).hasDerivWithinAt).congr
      (fun _ hy ↦ halfLineDeriv_add h₁ h₂ hy) (halfLineDeriv_add h₁ h₂ hx)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem isHalfLineC2_add {f₁ f₂ : C(ℝ≥0∞, ℝ)} (h₁ : IsHalfLineC2 f₁) (h₂ : IsHalfLineC2 f₂) :
    IsHalfLineC2 (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, halfLineLaplacian h₁ + halfLineLaplacian h₂, fun x hx ↦ ?_⟩
  rw [halfLineSecondDeriv_add h₁ h₂ hx, ContinuousMap.add_apply,
    halfLineLaplacian_ofReal h₁ hx, halfLineLaplacian_ofReal h₂ hx]

theorem halfLineLaplacian_add {f₁ f₂ : C(ℝ≥0∞, ℝ)} (h₁ : IsHalfLineC2 f₁) (h₂ : IsHalfLineC2 f₂) :
    halfLineLaplacian (isHalfLineC2_add h₁ h₂) = halfLineLaplacian h₁ + halfLineLaplacian h₂ :=
  halfLineLaplacian_eq (isHalfLineC2_add h₁ h₂) fun x hx ↦ by
    rw [halfLineSecondDeriv_add h₁ h₂ hx, ContinuousMap.add_apply,
      halfLineLaplacian_ofReal h₁ hx, halfLineLaplacian_ofReal h₂ hx]

theorem halfLineDeriv_smul {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineDeriv (c • f) x = c * halfLineDeriv f x :=
  ((hf.differentiableOn_Ici x hx).hasDerivWithinAt.const_mul c).derivWithin
    (uniqueDiffOn_Ici 0 x hx)

theorem halfLineSecondDeriv_smul {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) (c : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    halfLineSecondDeriv (c • f) x = c * halfLineSecondDeriv f x := by
  have hd : HasDerivWithinAt (halfLineDeriv (c • f)) (c * halfLineSecondDeriv f x) (Ici 0) x :=
    ((hf.differentiableOn_deriv x hx).hasDerivWithinAt.const_mul c).congr
      (fun _ hy ↦ halfLineDeriv_smul hf c hy) (halfLineDeriv_smul hf c hx)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem isHalfLineC2_smul {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) (c : ℝ) :
    IsHalfLineC2 (c • f) := by
  refine ⟨hf.1.const_smul c, c • halfLineLaplacian hf, fun x hx ↦ ?_⟩
  rw [halfLineSecondDeriv_smul hf c hx, ContinuousMap.smul_apply, smul_eq_mul,
    halfLineLaplacian_ofReal hf hx]

theorem halfLineLaplacian_smul {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f) (c : ℝ) :
    halfLineLaplacian (isHalfLineC2_smul hf c) = c • halfLineLaplacian hf :=
  halfLineLaplacian_eq (isHalfLineC2_smul hf c) fun x hx ↦ by
    rw [halfLineSecondDeriv_smul hf c hx, ContinuousMap.smul_apply, smul_eq_mul,
      halfLineLaplacian_ofReal hf hx]

theorem halfLineDeriv_mul {f₁ f₂ : C(ℝ≥0∞, ℝ)} (h₁ : IsHalfLineC2 f₁) (h₂ : IsHalfLineC2 f₂)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineDeriv (f₁ * f₂) x =
      halfLineDeriv f₁ x * halfLineFun f₂ x + halfLineFun f₁ x * halfLineDeriv f₂ x :=
  ((h₁.differentiableOn_Ici x hx).hasDerivWithinAt.mul
    (h₂.differentiableOn_Ici x hx).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem isHalfLineC2_mul {f₁ f₂ : C(ℝ≥0∞, ℝ)} (h₁ : IsHalfLineC2 f₁) (h₂ : IsHalfLineC2 f₂) :
    IsHalfLineC2 (f₁ * f₂) := by
  refine isHalfLineC2_of_hasDerivWithinAt
    (df := fun x ↦ halfLineDeriv f₁ x * halfLineFun f₂ x + halfLineFun f₁ x * halfLineDeriv f₂ x)
    (ddf := fun x ↦ halfLineSecondDeriv f₁ x * halfLineFun f₂ x +
      2 * (halfLineDeriv f₁ x * halfLineDeriv f₂ x) +
      halfLineFun f₁ x * halfLineSecondDeriv f₂ x)
    (fun x hx ↦ (h₁.differentiableOn_Ici x hx).hasDerivWithinAt.fun_mul
      (h₂.differentiableOn_Ici x hx).hasDerivWithinAt)
    (fun x hx ↦ by
      have ha := (h₁.differentiableOn_deriv x hx).hasDerivWithinAt.fun_mul
        (h₂.differentiableOn_Ici x hx).hasDerivWithinAt
      have hb := (h₁.differentiableOn_Ici x hx).hasDerivWithinAt.fun_mul
        (h₂.differentiableOn_deriv x hx).hasDerivWithinAt
      refine (ha.fun_add hb).congr_deriv ?_
      change halfLineSecondDeriv f₁ x * halfLineFun f₂ x +
          halfLineDeriv f₁ x * halfLineDeriv f₂ x +
          (halfLineDeriv f₁ x * halfLineDeriv f₂ x +
            halfLineFun f₁ x * halfLineSecondDeriv f₂ x) = _
      ring)
    ?_ (l := 0) ?_
  · have hc1 : ContinuousOn (halfLineFun f₁) (Ici 0) := h₁.1.continuousOn
    have hc2 : ContinuousOn (halfLineFun f₂) (Ici 0) := h₂.1.continuousOn
    have hd1 : ContinuousOn (halfLineDeriv f₁) (Ici 0) := h₁.contDiffOn_deriv.continuousOn
    have hd2 : ContinuousOn (halfLineDeriv f₂) (Ici 0) := h₂.contDiffOn_deriv.continuousOn
    exact ((h₁.continuousOn_secondDeriv.mul hc2).add
      (continuousOn_const.mul (hd1.mul hd2))).add (hc1.mul h₂.continuousOn_secondDeriv)
  · have hf1 : Tendsto (halfLineFun f₁) atTop (𝓝 (f₁ ⊤)) :=
      (tendsto_ennreal_atTop_iff_ofReal f₁ _).mp ((continuous_ennreal_iff f₁).mp f₁.continuous).2
    have hf2 : Tendsto (halfLineFun f₂) atTop (𝓝 (f₂ ⊤)) :=
      (tendsto_ennreal_atTop_iff_ofReal f₂ _).mp ((continuous_ennreal_iff f₂).mp f₂.continuous).2
    have hdd1 : Tendsto (halfLineSecondDeriv f₁) atTop (𝓝 0) := by
      have h := (tendsto_ennreal_atTop_iff_ofReal (halfLineLaplacian h₁) 0).mp
        (halfLineLaplacian_top h₁ ▸
          ((continuous_ennreal_iff (halfLineLaplacian h₁)).mp
            (halfLineLaplacian h₁).continuous).2)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact halfLineLaplacian_ofReal h₁ hx
    have hdd2 : Tendsto (halfLineSecondDeriv f₂) atTop (𝓝 0) := by
      have h := (tendsto_ennreal_atTop_iff_ofReal (halfLineLaplacian h₂) 0).mp
        (halfLineLaplacian_top h₂ ▸
          ((continuous_ennreal_iff (halfLineLaplacian h₂)).mp
            (halfLineLaplacian h₂).continuous).2)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact halfLineLaplacian_ofReal h₂ hx
    have hlim := ((hdd1.mul hf2).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (h₁.tendsto_deriv_atTop_zero.mul h₂.tendsto_deriv_atTop_zero))).add (hf1.mul hdd2)
    simpa using hlim

/-- Exponential decay function `x ↦ exp (-a * x)` in `C(ℝ≥0∞, ℝ)` for `a > 0`. -/
def expDecayMap (a : ℝ) (ha : 0 < a) : C(ℝ≥0∞, ℝ) :=
  mkHalfLine (fun x : ℝ ↦ Real.exp (-(a * x)))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn 0
    (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha tendsto_id)))

@[simp, grind =]
theorem expDecayMap_ofReal {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    expDecayMap a ha (ENNReal.ofReal x) = Real.exp (-(a * x)) :=
  mkHalfLine_ofReal _ _ _ _ hx

@[simp, grind =]
theorem expDecayMap_zero {a : ℝ} (ha : 0 < a) : expDecayMap a ha 0 = 1 := by
  simpa using expDecayMap_ofReal ha le_rfl

@[simp, grind =]
theorem expDecayMap_top {a : ℝ} (ha : 0 < a) : expDecayMap a ha ⊤ = 0 :=
  mkHalfLine_top _ _ _ _

theorem norm_expDecayMap_le {a : ℝ} (ha : 0 < a) : ‖expDecayMap a ha‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro x
  cases x with
  | top => simp
  | coe y =>
      have h : expDecayMap a ha (y : ℝ≥0∞) = Real.exp (-(a * (y : ℝ))) := by
        simpa [ENNReal.ofReal_coe_nnreal] using expDecayMap_ofReal ha y.coe_nonneg
      rw [h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le y.coe_nonneg))

private lemma hasDerivAt_exp_neg_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(a * y))) (-a * Real.exp (-(a * x))) x := by
  have hm : HasDerivAt (fun y : ℝ ↦ -(a * y)) (-a) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul a).fun_neg
  exact hm.exp.congr_deriv (by ring)

theorem isHalfLineC2_expDecayMap {a : ℝ} (ha : 0 < a) : IsHalfLineC2 (expDecayMap a ha) := by
  have hd1 : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (halfLineFun (expDecayMap a ha))
      (-a * Real.exp (-(a * x))) (Ici 0) x := fun x hx ↦
    (hasDerivAt_exp_neg_mul a x).hasDerivWithinAt.congr
      (fun _ hy ↦ expDecayMap_ofReal ha hy) (expDecayMap_ofReal ha hx)
  have hd2 : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun y : ℝ ↦ -a * Real.exp (-(a * y)))
      (a ^ 2 * Real.exp (-(a * x))) (Ici 0) x := fun x _ ↦
    ((hasDerivAt_exp_neg_mul a x).const_mul (-a)).hasDerivWithinAt.congr_deriv (by ring)
  have hlim : Tendsto (fun x : ℝ ↦ a ^ 2 * Real.exp (-(a * x))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha tendsto_id))
    simpa using he.const_mul (a ^ 2)
  exact isHalfLineC2_of_hasDerivWithinAt hd1 hd2
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn hlim

theorem halfLineDeriv_expDecayMap {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    halfLineDeriv (expDecayMap a ha) x = -a * Real.exp (-(a * x)) :=
  ((hasDerivAt_exp_neg_mul a x).hasDerivWithinAt.congr
    (fun _ hy ↦ expDecayMap_ofReal ha hy) (expDecayMap_ofReal ha hx)).derivWithin
    (uniqueDiffOn_Ici 0 x hx)

theorem halfLineSecondDeriv_expDecayMap {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    halfLineSecondDeriv (expDecayMap a ha) x = a ^ 2 * Real.exp (-(a * x)) :=
  ((((hasDerivAt_exp_neg_mul a x).const_mul (-a)).congr_deriv (by ring)).hasDerivWithinAt.congr
    (fun _ hy ↦ halfLineDeriv_expDecayMap ha hy) (halfLineDeriv_expDecayMap ha hx)).derivWithin
    (uniqueDiffOn_Ici 0 x hx)

private lemma toEReal_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal)
  rw [Real.coe_toNNReal x hx]

/-- Restriction from `laplacianEReal.domain` to `[0, ∞]` preserves `IsHalfLineC2` and commutes
with the Laplacian. -/
theorem isHalfLineC2_restrictEReal {F : C(EReal, ℝ)} (hF : F ∈ laplacianEReal.domain) :
    IsHalfLineC2 (restrictEReal F) := by
  have hf2 : ContDiff ℝ 2 (fun x : ℝ ↦ F x) := hF.1
  have hf1 : ContDiff ℝ 1 (deriv (fun x : ℝ ↦ F x)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
  have hEq : Set.EqOn (halfLineFun (restrictEReal F)) (fun x : ℝ ↦ F x) (Ici 0) := fun x hx ↦ by
    change F (ENNReal.ofReal x).toEReal = F (x : EReal)
    rw [toEReal_ofReal hx]
  refine isHalfLineC2_of_hasDerivWithinAt
    (df := deriv (fun x : ℝ ↦ F x)) (ddf := fun x ↦ deriv (deriv (fun y : ℝ ↦ F y)) x)
    (fun x hx ↦ ((hf2.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).congr hEq
      (hEq hx))
    (fun x _ ↦ (hf1.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt)
    (by
      have hcont := (laplacianEReal ⟨F, hF⟩).continuous.comp continuous_coe_real_ereal
      exact hcont.continuousOn.congr fun x _ ↦ (laplacianEReal_apply_coe ⟨F, hF⟩ x).symm)
    (l := 0) ?_
  have htop := ((laplacianEReal ⟨F, hF⟩).continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop
  rw [laplacianEReal_apply_top ⟨F, hF⟩] at htop
  exact htop.congr fun x ↦ laplacianEReal_apply_coe ⟨F, hF⟩ x

theorem halfLineDeriv_restrictEReal {F : C(EReal, ℝ)} (hF : F ∈ laplacianEReal.domain)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineDeriv (restrictEReal F) x = deriv (fun y : ℝ ↦ F y) x := by
  have hEq : Set.EqOn (halfLineFun (restrictEReal F)) (fun y : ℝ ↦ F y) (Ici 0) := fun y hy ↦ by
    change F (ENNReal.ofReal y).toEReal = F (y : EReal)
    rw [toEReal_ofReal hy]
  exact (((hF.1.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).congr hEq
    (hEq hx)).derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem halfLineLaplacian_restrictEReal {F : C(EReal, ℝ)} (hF : F ∈ laplacianEReal.domain) :
    halfLineLaplacian (isHalfLineC2_restrictEReal hF) = restrictEReal (laplacianEReal ⟨F, hF⟩) := by
  refine halfLineLaplacian_eq (isHalfLineC2_restrictEReal hF) fun x hx ↦ ?_
  have hf1 : ContDiff ℝ 1 (deriv (fun y : ℝ ↦ F y)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF.1).2.2
  have hd : HasDerivWithinAt (halfLineDeriv (restrictEReal F))
      (deriv (deriv (fun y : ℝ ↦ F y)) x) (Ici 0) x :=
    ((hf1.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).congr
      (fun _ hy ↦ halfLineDeriv_restrictEReal hF hy) (halfLineDeriv_restrictEReal hF hx)
  rw [halfLineSecondDeriv, hd.derivWithin (uniqueDiffOn_Ici 0 x hx), restrictEReal_apply,
    toEReal_ofReal hx, laplacianEReal_apply_coe ⟨F, hF⟩ x]

/-- Glue two functions `f, g : C(ℝ≥0∞, ℝ)` agreeing at `0` into `C(EReal, ℝ)` by setting
`F(x) = f(x)` for `x ≥ 0` and `F(-x) = g(x)` for `x ≥ 0`. -/
def gluedEReal (f g : C(ℝ≥0∞, ℝ)) (h0 : f 0 = g 0) : C(EReal, ℝ) :=
  mkEReal (fun x : ℝ ↦ if 0 ≤ x then f (ENNReal.ofReal x) else g (ENNReal.ofReal (-x)))
    (by
      have hpos : ContinuousOn (fun x : ℝ ↦ f (ENNReal.ofReal x)) (Ici 0) :=
        (f.continuous.comp ENNReal.continuous_ofReal).continuousOn
      have hneg : ContinuousOn (fun x : ℝ ↦ g (ENNReal.ofReal (-x))) (Iic 0) :=
        (g.continuous.comp (ENNReal.continuous_ofReal.comp continuous_neg)).continuousOn
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact ((hneg.continuousAt (Iic_mem_nhds hx)).congr
          (by filter_upwards [Iio_mem_nhds hx] with y hy; simp [not_le.mpr hy]))
      · rw [continuousAt_iff_continuous_left'_right']
        refine ⟨?_, ?_⟩
        · have hl := (hneg.continuousWithinAt (le_refl 0)).mono Iio_subset_Iic_self
          refine hl.congr_of_eventuallyEq ?_ (by simp [h0])
          filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
          simp [not_le.mpr hy]
        · have hr := (hpos.continuousWithinAt (le_refl 0)).mono Ioi_subset_Ici_self
          refine hr.congr_of_eventuallyEq ?_ (by simp)
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          simp [hy.le]
      · exact ((hpos.continuousAt (Ici_mem_nhds hx)).congr
          (by filter_upwards [Ioi_mem_nhds hx] with y hy; simp [hy.le])))
    (g ⊤) (f ⊤)
    (by
      have hlim := ((tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp
        ((continuous_ennreal_iff g).mp g.continuous).2).comp tendsto_neg_atBot_atTop
      refine hlim.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      simp [not_le.mpr hx])
    (by
      have hlim := (tendsto_ennreal_atTop_iff_ofReal f (f ⊤)).mp
        ((continuous_ennreal_iff f).mp f.continuous).2
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [hx])

@[simp, grind =]
theorem gluedEReal_of_nonneg (f g : C(ℝ≥0∞, ℝ)) (h0 : f 0 = g 0) {x : ℝ} (hx : 0 ≤ x) :
    gluedEReal f g h0 (x : EReal) = f (ENNReal.ofReal x) := by
  simp [gluedEReal, hx]

theorem gluedEReal_neg_of_nonneg (f g : C(ℝ≥0∞, ℝ)) (h0 : f 0 = g 0) {x : ℝ} (hx : 0 ≤ x) :
    gluedEReal f g h0 ((-x : ℝ) : EReal) = g (ENNReal.ofReal x) := by
  rw [gluedEReal, mkEReal_coe]
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [h0]
  · simp [not_le.mpr (neg_lt_zero.mpr hpos)]

@[simp, grind =]
theorem gluedEReal_top (f g : C(ℝ≥0∞, ℝ)) (h0 : f 0 = g 0) : gluedEReal f g h0 ⊤ = f ⊤ :=
  rfl

@[simp, grind =]
theorem gluedEReal_bot (f g : C(ℝ≥0∞, ℝ)) (h0 : f 0 = g 0) : gluedEReal f g h0 ⊥ = g ⊤ :=
  rfl

@[simp, grind =]
theorem restrictEReal_gluedEReal (f g : C(ℝ≥0∞, ℝ)) (h0 : f 0 = g 0) :
    restrictEReal (gluedEReal f g h0) = f := by
  ext x
  cases x with
  | top => rfl
  | coe y =>
      change gluedEReal f g h0 ((y : ℝ) : EReal) = f (y : ℝ≥0∞)
      rw [gluedEReal_of_nonneg f g h0 y.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma hasDerivAt_of_left_right_Ici {φ ψ₁ ψ₂ : ℝ → ℝ} {d : ℝ}
    (h1 : HasDerivWithinAt ψ₁ d (Ici 0) 0) (h2 : HasDerivWithinAt ψ₂ (-d) (Ici 0) 0)
    (heq_pos : ∀ x ≥ 0, φ x = ψ₁ x) (heq_neg : ∀ x ≥ 0, φ (-x) = ψ₂ x) :
    HasDerivAt φ d 0 := by
  rw [hasDerivAt_iff_tendsto_slope, ← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h2' : Tendsto (fun x : ℝ ↦ slope ψ₂ 0 (-x)) (𝓝[<] 0) (𝓝 (-d)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp h2).comp
        (by
          rw [Set.Ici_sdiff_left]
          exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ neg_pos.mpr hx))
    have hneg := h2'.neg
    rw [neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    have h0' : ψ₂ 0 = φ 0 := by simpa using (heq_neg 0 le_rfl).symm
    have hfx : ψ₂ (-x) = φ x := by simpa using (heq_neg (-x) (neg_nonneg.mpr hx.le)).symm
    simp only [slope_def_field, sub_zero, h0', hfx, div_neg, neg_neg]
  · have h1' := hasDerivWithinAt_iff_tendsto_slope.mp h1
    rw [Set.Ici_sdiff_left] at h1'
    refine h1'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [slope_def_field, sub_zero, heq_pos x hx.le, heq_pos 0 le_rfl]

/-- **Gluing regularity into `laplacianEReal.domain`**: if `f, g : C(ℝ≥0∞, ℝ)` satisfy
`IsHalfLineC2` and match at `0` with `f 0 = g 0`, `g'(0) = -f'(0)`, and `g''(0) = f''(0)`,
then `gluedEReal f g h0` belongs to `laplacianEReal.domain`. -/
theorem gluedEReal_mem_laplacianEReal_domain {f g : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f)
    (hg : IsHalfLineC2 g) (h0 : f 0 = g 0)
    (hd1 : halfLineDeriv g 0 = -halfLineDeriv f 0)
    (hd2 : halfLineSecondDeriv g 0 = halfLineSecondDeriv f 0) :
    gluedEReal f g h0 ∈ laplacianEReal.domain := by
  let F : C(EReal, ℝ) := gluedEReal f g h0
  let F' : ℝ → ℝ := fun x ↦ if 0 ≤ x then halfLineDeriv f x else -halfLineDeriv g (-x)
  have hF''0 : halfLineLaplacian hf 0 = halfLineLaplacian hg 0 := by
    have h0f := halfLineLaplacian_ofReal hf le_rfl
    have h0g := halfLineLaplacian_ofReal hg le_rfl
    simp only [ENNReal.ofReal_zero] at h0f h0g
    rw [h0f, h0g, hd2]
  let F'' : C(EReal, ℝ) := gluedEReal (halfLineLaplacian hf) (halfLineLaplacian hg) hF''0
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y) (F' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hgd := ((hg.differentiableOn_Ici (-x) (neg_pos.mpr hx).le).differentiableAt
        (Ici_mem_nhds (neg_pos.mpr hx))).hasDerivAt
      have hcomp : HasDerivAt (fun y : ℝ ↦ halfLineFun g (-y)) (-halfLineDeriv g (-x)) x := by
        have h := hgd.comp x (hasDerivAt_id x).fun_neg
        rw [hg.halfLineDeriv_eq_deriv (neg_pos.mpr hx)]
        exact h.congr_deriv (by ring)
      refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by simp [F', not_le.mpr hx])
      filter_upwards [Iio_mem_nhds hx] with y hy
      simpa [F, halfLineFun] using gluedEReal_neg_of_nonneg f g h0 (neg_nonneg.mpr hy.le)
    · have h1 : HasDerivWithinAt (halfLineFun f) (halfLineDeriv f 0) (Ici 0) 0 :=
        (hf.differentiableOn_Ici 0 le_rfl).hasDerivWithinAt
      have h2 : HasDerivWithinAt (halfLineFun g) (-halfLineDeriv f 0) (Ici 0) 0 :=
        hd1 ▸ (hg.differentiableOn_Ici 0 le_rfl).hasDerivWithinAt
      exact (hasDerivAt_of_left_right_Ici h1 h2
        (fun y hy ↦ gluedEReal_of_nonneg f g h0 hy)
        (fun y hy ↦ gluedEReal_neg_of_nonneg f g h0 hy)).congr_deriv (by simp [F'])
    · have hfd := ((hf.differentiableOn_Ici x hx.le).differentiableAt (Ici_mem_nhds hx)).hasDerivAt
      rw [← hf.halfLineDeriv_eq_deriv hx] at hfd
      refine (hfd.congr_of_eventuallyEq ?_).congr_deriv (by simp [F', hx.le])
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact gluedEReal_of_nonneg f g h0 hy.le
  have hF'_deriv : ∀ x : ℝ, HasDerivAt F' (F'' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hgd := ((hg.differentiableOn_deriv (-x) (neg_pos.mpr hx).le).differentiableAt
        (Ici_mem_nhds (neg_pos.mpr hx))).hasDerivAt
      have hdw : halfLineSecondDeriv g (-x) = deriv (halfLineDeriv g) (-x) :=
        ((hg.differentiableOn_deriv (-x) (neg_pos.mpr hx).le).differentiableAt
          (Ici_mem_nhds (neg_pos.mpr hx))).derivWithin (uniqueDiffOn_Ici 0 (-x) (neg_pos.mpr hx).le)
      have hcomp : HasDerivAt (fun y : ℝ ↦ -halfLineDeriv g (-y))
          (halfLineSecondDeriv g (-x)) x := by
        have h := (hgd.comp x (hasDerivAt_id x).fun_neg).fun_neg
        rw [hdw]
        exact h.congr_deriv (by ring)
      refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Iio_mem_nhds hx] with y hy
        simp [F', not_le.mpr hy]
      · have hval := gluedEReal_neg_of_nonneg (halfLineLaplacian hf) (halfLineLaplacian hg) hF''0
          (neg_nonneg.mpr hx.le)
        rw [neg_neg] at hval
        change halfLineSecondDeriv g (-x) = F'' (x : EReal)
        rw [show F'' (x : EReal) = halfLineLaplacian hg (ENNReal.ofReal (-x)) from hval,
          halfLineLaplacian_ofReal hg (neg_nonneg.mpr hx.le)]
    · have hneg : HasDerivWithinAt (fun y : ℝ ↦ -halfLineDeriv g y) (-halfLineSecondDeriv f 0)
          (Ici 0) 0 := by
        rw [← hd2]
        exact (hg.differentiableOn_deriv 0 le_rfl).hasDerivWithinAt.fun_neg
      have hderiv0 : HasDerivAt F' (halfLineSecondDeriv f 0) 0 :=
        hasDerivAt_of_left_right_Ici (φ := F')
          (hf.differentiableOn_deriv 0 le_rfl).hasDerivWithinAt hneg
          (fun y hy ↦ by simp [F', hy])
          (fun y hy ↦ by
            rcases eq_or_lt_of_le hy with rfl | hpos
            · simp [F', hd1]
            · simp [F', not_le.mpr (neg_lt_zero.mpr hpos)])
      refine hderiv0.congr_deriv ?_
      have h0f := halfLineLaplacian_ofReal hf le_rfl
      simp only [ENNReal.ofReal_zero] at h0f
      change halfLineSecondDeriv f 0 = F'' (0 : ℝ)
      rw [show F'' (0 : ℝ) = halfLineLaplacian hf 0 by
        simpa using gluedEReal_of_nonneg (halfLineLaplacian hf) (halfLineLaplacian hg) hF''0 le_rfl,
        h0f]
    · have hfd := ((hf.differentiableOn_deriv x hx.le).differentiableAt
        (Ici_mem_nhds hx)).hasDerivAt
      have hdw : halfLineSecondDeriv f x = deriv (halfLineDeriv f) x :=
        ((hf.differentiableOn_deriv x hx.le).differentiableAt
          (Ici_mem_nhds hx)).derivWithin (uniqueDiffOn_Ici 0 x hx.le)
      rw [← hdw] at hfd
      refine (hfd.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [F', hy.le]
      · rw [show F'' (x : EReal) = halfLineLaplacian hf (ENNReal.ofReal x) from
          gluedEReal_of_nonneg (halfLineLaplacian hf) (halfLineLaplacian hg) hF''0 hx.le,
          halfLineLaplacian_ofReal hf hx.le]
  have hderiv_eq : deriv (fun y : ℝ ↦ F y) = F' := funext fun x ↦ (hF_deriv x).deriv
  have hcd2 : ContDiff ℝ 2 (fun y : ℝ ↦ F y) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hF_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [hderiv_eq, show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hF'_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [contDiff_zero, show deriv F' = fun x : ℝ ↦ F'' x from funext fun x ↦ (hF'_deriv x).deriv]
    exact F''.continuous.comp continuous_coe_real_ereal
  exact ⟨hcd2, F'', fun x ↦ by rw [hderiv_eq]; exact (hF'_deriv x).deriv⟩

end HalfLineC2

/-! ### 2. Second-derivative tests on `[0, ∞]` -/

section SecondDerivTest

/-- At an interior global maximum `x₀ > 0` of `f : C(ℝ≥0∞, ℝ)` with `IsHalfLineC2 f`,
`f''(x₀) ≤ 0`. -/
theorem halfLineSecondDeriv_nonpos_of_isMax_pos {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hmax : ∀ x : ℝ≥0∞, f x ≤ f (ENNReal.ofReal x₀)) :
    halfLineSecondDeriv f x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hcont := (hf.continuousOn_secondDeriv.continuousAt (Ici_mem_nhds hx₀))
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp hcont (halfLineSecondDeriv f x₀) hpos
  set η : ℝ := min (δ / 2) (x₀ / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hx₀)
  have hdd_pos : ∀ t ∈ Icc x₀ (x₀ + η), 0 < halfLineSecondDeriv f t := fun t ht ↦ by
    have hdist : dist t x₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_left (δ / 2) (x₀ / 2)]
    have hlt := hδ_pos hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hdf0 : halfLineDeriv f x₀ = 0 := by
    have hloc : IsLocalMax (halfLineFun f) x₀ :=
      Filter.Eventually.of_forall fun y ↦ hmax (ENNReal.ofReal y)
    rw [hf.halfLineDeriv_eq_deriv hx₀]
    exact hloc.deriv_eq_zero
  have hdf_pos : ∀ t ∈ Ioo x₀ (x₀ + η), 0 < halfLineDeriv f t := fun t ht ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (halfLineDeriv f) (halfLineSecondDeriv f)
      ht.1
      (hf.contDiffOn_deriv.continuousOn.mono fun y hy ↦ le_trans hx₀.le hy.1)
      (fun y hy ↦ by
        have hy0 : 0 < y := hx₀.trans hy.1
        have hd := ((hf.differentiableOn_deriv y hy0.le).differentiableAt
          (Ici_mem_nhds hy0)).hasDerivAt
        have hdw : halfLineSecondDeriv f y = deriv (halfLineDeriv f) y :=
          ((hf.differentiableOn_deriv y hy0.le).differentiableAt (Ici_mem_nhds hy0)).derivWithin
            (uniqueDiffOn_Ici 0 y hy0.le)
        rwa [hdw])
    have hc_pos : 0 < halfLineSecondDeriv f c := hdd_pos c ⟨hc.1.le, hc.2.le.trans ht.2.le⟩
    rw [hdf0, sub_zero] at hslope
    have hden : 0 < t - x₀ := sub_pos.mpr ht.1
    rw [hslope] at hc_pos
    exact (div_pos_iff_of_pos_right hden).mp hc_pos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (halfLineFun f) (halfLineDeriv f)
    (by linarith : x₀ < x₀ + η)
    (hf.1.continuousOn.mono fun y hy ↦ le_trans hx₀.le hy.1)
    (fun y hy ↦ by
      have hy0 : 0 < y := hx₀.trans hy.1
      have hd := ((hf.differentiableOn_Ici y hy0.le).differentiableAt
        (Ici_mem_nhds hy0)).hasDerivAt
      rwa [hf.halfLineDeriv_eq_deriv hy0])
  have hc_pos : 0 < halfLineDeriv f c := hdf_pos c hc
  rw [hslope] at hc_pos
  have hgt : halfLineFun f x₀ < halfLineFun f (x₀ + η) :=
    sub_pos.mp ((div_pos_iff_of_pos_right (by linarith : 0 < x₀ + η - x₀)).mp hc_pos)
  have hle := hmax (ENNReal.ofReal (x₀ + η))
  simp only [halfLineFun_apply] at hgt
  linarith

/-- At a global maximum at `0` of `f : C(ℝ≥0∞, ℝ)` with `IsHalfLineC2 f`, `f'(0) ≤ 0`. -/
theorem halfLineDeriv_zero_nonpos_of_isMax {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f)
    (hmax : ∀ x : ℝ≥0∞, f x ≤ f 0) :
    halfLineDeriv f 0 ≤ 0 := by
  have ht :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hf.differentiableOn_Ici 0 le_rfl).hasDerivWithinAt
  rw [Set.Ici_sdiff_left] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by simpa using hmax (ENNReal.ofReal x)))
    hx.le

/-- At a global maximum at `0` with `f'(0) = 0`, `f''(0) ≤ 0`. -/
theorem halfLineSecondDeriv_zero_nonpos_of_isMax {f : C(ℝ≥0∞, ℝ)} (hf : IsHalfLineC2 f)
    (hmax : ∀ x : ℝ≥0∞, f x ≤ f 0) (hd0 : halfLineDeriv f 0 = 0) :
    halfLineSecondDeriv f 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hcont := hf.continuousOn_secondDeriv.continuousWithinAt (le_refl (0 : ℝ))
  obtain ⟨δ, hδ, hδ_pos⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hcont (halfLineSecondDeriv f 0) hpos
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hdd_pos : ∀ t ∈ Icc (0 : ℝ) η, 0 < halfLineSecondDeriv f t := fun t ht ↦ by
    have hlt := hδ_pos ht.1
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, show η = δ / 2 from rfl])
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hdf_pos : ∀ t ∈ Ioo (0 : ℝ) η, 0 < halfLineDeriv f t := fun t ht ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (halfLineDeriv f) (halfLineSecondDeriv f)
      ht.1
      (hf.contDiffOn_deriv.continuousOn.mono fun y hy ↦ hy.1)
      (fun y hy ↦ by
        have hd := ((hf.differentiableOn_deriv y hy.1.le).differentiableAt
          (Ici_mem_nhds hy.1)).hasDerivAt
        have hdw : halfLineSecondDeriv f y = deriv (halfLineDeriv f) y :=
          ((hf.differentiableOn_deriv y hy.1.le).differentiableAt (Ici_mem_nhds hy.1)).derivWithin
            (uniqueDiffOn_Ici 0 y hy.1.le)
        rwa [hdw])
    have hc_pos : 0 < halfLineSecondDeriv f c := hdd_pos c ⟨hc.1.le, hc.2.le.trans ht.2.le⟩
    rw [hd0, sub_zero, sub_zero] at hslope
    rw [hslope] at hc_pos
    exact (div_pos_iff_of_pos_right ht.1).mp hc_pos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (halfLineFun f) (halfLineDeriv f) hη
    (hf.1.continuousOn.mono fun y hy ↦ hy.1)
    (fun y hy ↦ by
      have hd := ((hf.differentiableOn_Ici y hy.1.le).differentiableAt
        (Ici_mem_nhds hy.1)).hasDerivAt
      rwa [hf.halfLineDeriv_eq_deriv hy.1])
  have hc_pos : 0 < halfLineDeriv f c := hdf_pos c hc
  rw [hslope, sub_zero] at hc_pos
  have hgt : halfLineFun f 0 < halfLineFun f η :=
    sub_pos.mp ((div_pos_iff_of_pos_right hη).mp hc_pos)
  have hle := hmax (ENNReal.ofReal η)
  simp only [halfLineFun_apply, ENNReal.ofReal_zero] at hgt
  linarith

end SecondDerivTest

end Papers.arxiv_2406_16800
