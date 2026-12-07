module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Emmanuel Witrant, "Convection-Enabled Boundary Control of a 2D Channel Flow",
   arXiv:2403.15958 (v2), https://arxiv.org/abs/2403.15958. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15958.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Euclidean 2D Differential Operators, `TauCeti.PDE` Bridge, and Compact-Box Calculus

This module bridges the canonical coordinate-free Navier-Stokes predicate
`TauCeti.PDE.IsClassicalNavierStokesOn` on `EuclideanSpace ℝ (Fin 2)` (from
`PaperLib.Analysis.PDE.IncompressibleFluid`) with the 2D coordinate differential operators
(`partialX2D`, `partialY2D`, `laplacian2D`, `divergence2D`, `convectionX2D`, `convectionY2D`)
of Belhadjoudja, Krstic, and Witrant (`arXiv:2403.15958v2`), and provides compact-box `ContDiffOn`
partial-derivative extraction and Fubini swap lemmas on $[0, L_x] \times [0, L_y]$.

## Main declarations

- `Papers.arxiv_2403_15958.mkVec2CLM`: continuous linear map
  `(ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)` implementing `mkVec2`.
- `Papers.arxiv_2403_15958.differentiableAt_x_of_contDiffOn`,
  `Papers.arxiv_2403_15958.differentiableAt_y_of_contDiffOn`,
  `Papers.arxiv_2403_15958.continuousOn_partialX2D_of_contDiffOn`,
  `Papers.arxiv_2403_15958.continuousOn_partialY2D_of_contDiffOn`,
  `Papers.arxiv_2403_15958.continuousOn_partialXX2D_of_contDiffOn`,
  `Papers.arxiv_2403_15958.continuousOn_partialYY2D_of_contDiffOn`:
  coordinate differentiability and joint continuity of partial derivatives from `ContDiffOn`.
- `Papers.arxiv_2403_15958.pointwiseDiv_toVecField2D_eq`,
  `Papers.arxiv_2403_15958.directionalConvection_toVecField2D_zero`,
  `Papers.arxiv_2403_15958.directionalConvection_toVecField2D_one`,
  `Papers.arxiv_2403_15958.laplacian_toVecField2D_apply`,
  `Papers.arxiv_2403_15958.gradient_toScalarField2D_apply`,
  `Papers.arxiv_2403_15958.isNavierStokesAt_of_isClassicalNavierStokesOn`:
  exact bridge from `TauCeti.PDE.IsClassicalNavierStokesOn` to coordinatewise `IsNavierStokesAt`.
- `Papers.arxiv_2403_15958.continuousOn_intervalIntegral_y_of_uncurry`,
  `Papers.arxiv_2403_15958.continuousOn_intervalIntegral_x_of_uncurry`,
  `Papers.arxiv_2403_15958.intervalIntegral_swap_of_uncurry`:
  parametric integral continuity and Fubini swap on $[0, L_x] \times [0, L_y]$.
-/

public section

namespace Papers.arxiv_2403_15958

open MeasureTheory Set Filter
open scoped ContDiff Gradient Laplacian InnerProductSpace Topology

/-! ### Coordinate Maps between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

/-- Continuous linear map `(x, y) ↦ mkVec2 x y` from `ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkVec2CLM : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) 1)

@[simp]
theorem mkVec2CLM_apply (p : ℝ × ℝ) : mkVec2CLM p = mkVec2 p.1 p.2 := by
  ext i
  fin_cases i <;> simp [mkVec2CLM, EuclideanSpace.single]

/-- Continuous linear map `q ↦ (q 0, q 1)` from `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ`. -/
noncomputable def vec2ToProdCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

@[simp]
theorem vec2ToProdCLM_apply (q : EuclideanSpace ℝ (Fin 2)) : vec2ToProdCLM q = (q 0, q 1) := by
  rfl

theorem contDiff_mkVec2_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ mkVec2 p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ mkVec2 p.1 p.2) = mkVec2CLM := by
    ext p i; simp
  rw [h]
  exact mkVec2CLM.contDiff

theorem contDiff_vec2ToProd :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0, q 1)) :=
  vec2ToProdCLM.contDiff

private lemma hasDerivAt_prod_left (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x := by
  have hEq : (fun x' : ℝ ↦ (x', y)) =
      fun x' ↦ x' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), y) := by
    ext x' <;> simp
  rw [hEq]
  simpa using ((hasDerivAt_id x).smul_const ((1 : ℝ), (0 : ℝ))).add_const ((0 : ℝ), y)

private lemma hasDerivAt_prod_right (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y := by
  have hEq : (fun y' : ℝ ↦ (x, y')) =
      fun y' ↦ y' • ((0 : ℝ), (1 : ℝ)) + (x, (0 : ℝ)) := by
    ext y' <;> simp
  rw [hEq]
  simpa using ((hasDerivAt_id y).smul_const ((0 : ℝ), (1 : ℝ))).add_const (x, (0 : ℝ))

private lemma hasDerivAt_mkVec2_x (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ mkVec2 x' y) (EuclideanSpace.single (0 : Fin 2) 1) x := by
  have hEq : (fun x' : ℝ ↦ mkVec2 x' y) =
      fun x' ↦ x' • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x' i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hEq]
  simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_mkVec2_y (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ mkVec2 x y') (EuclideanSpace.single (1 : Fin 2) 1) y := by
  have hEq : (fun y' : ℝ ↦ mkVec2 x y') =
      fun y' ↦ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y' • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext y' i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hEq]
  simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-! ### Partial Derivatives and Joint Continuity from `ContDiffOn` on Open Sets -/

/-- Directional derivative along `(1, 0)` equals `partialX2D` for a Fréchet differentiable
2D scalar field. -/
theorem partialX2D_eq_fderiv {w : ℝ → ℝ → ℝ} {x y : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x, y)) :
    partialX2D w x y = fderiv ℝ (Function.uncurry w) (x, y) (1, 0) := by
  rw [partialX2D_def]
  have hcomp : HasDerivAt (Function.uncurry w ∘ fun x' : ℝ ↦ (x', y))
      (fderiv ℝ (Function.uncurry w) (x, y) (1, 0)) x :=
    hw.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_left x y)
  exact hcomp.deriv

/-- Directional derivative along `(0, 1)` equals `partialY2D` for a Fréchet differentiable
2D scalar field. -/
theorem partialY2D_eq_fderiv {w : ℝ → ℝ → ℝ} {x y : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x, y)) :
    partialY2D w x y = fderiv ℝ (Function.uncurry w) (x, y) (0, 1) := by
  rw [partialY2D_def]
  have hcomp : HasDerivAt (Function.uncurry w ∘ fun y' : ℝ ↦ (x, y'))
      (fderiv ℝ (Function.uncurry w) (x, y) (0, 1)) y :=
    hw.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_right x y)
  exact hcomp.deriv

/-- Differentiability in `x` at `(x, y)` from `ContDiffOn ℝ 1` on an open set `U`. -/
theorem differentiableAt_x_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 1 (Function.uncurry w) U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    DifferentiableAt ℝ (fun x' ↦ w x' y) x := by
  have hd : DifferentiableAt ℝ (Function.uncurry w) (x, y) :=
    (hw.contDiffAt (hU.mem_nhds hxy)).differentiableAt one_ne_zero
  exact (hd.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_left x y)).differentiableAt

/-- Differentiability in `y` at `(x, y)` from `ContDiffOn ℝ 1` on an open set `U`. -/
theorem differentiableAt_y_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 1 (Function.uncurry w) U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    DifferentiableAt ℝ (fun y' ↦ w x y') y := by
  have hd : DifferentiableAt ℝ (Function.uncurry w) (x, y) :=
    (hw.contDiffAt (hU.mem_nhds hxy)).differentiableAt one_ne_zero
  exact (hd.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_right x y)).differentiableAt

/-- If `Function.uncurry w` is `ContDiffOn ℝ (n + 1)` on an open set `U`, then
`Function.uncurry (partialX2D w)` is `ContDiffOn ℝ n` on `U`. -/
theorem contDiffOn_partialX2D_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {n : ℕ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry w) U) :
    ContDiffOn ℝ n (Function.uncurry (partialX2D w)) U := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ (Function.uncurry w)) U :=
    hw.fderiv_of_isOpen hU (m := (n : WithTop ℕ∞)) (by norm_cast)
  have happ : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) p (1, 0)) U :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ (Function.uncurry w) p :=
    (hw.contDiffAt (hU.mem_nhds hp)).differentiableAt (by positivity)
  exact partialX2D_eq_fderiv hd

/-- If `Function.uncurry w` is `ContDiffOn ℝ (n + 1)` on an open set `U`, then
`Function.uncurry (partialY2D w)` is `ContDiffOn ℝ n` on `U`. -/
theorem contDiffOn_partialY2D_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {n : ℕ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry w) U) :
    ContDiffOn ℝ n (Function.uncurry (partialY2D w)) U := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ (Function.uncurry w)) U :=
    hw.fderiv_of_isOpen hU (m := (n : WithTop ℕ∞)) (by norm_cast)
  have happ : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) p (0, 1)) U :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ (Function.uncurry w) p :=
    (hw.contDiffAt (hU.mem_nhds hp)).differentiableAt (by positivity)
  exact partialY2D_eq_fderiv hd

/-- Joint continuity of `partialX2D w` on an open set `U` where `w` is `C^1`. -/
theorem continuousOn_partialX2D_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 1 (Function.uncurry w) U) :
    ContinuousOn (Function.uncurry (partialX2D w)) U :=
  (contDiffOn_partialX2D_of_contDiffOn (n := 0) hU hw).continuousOn

/-- Joint continuity of `partialY2D w` on an open set `U` where `w` is `C^1`. -/
theorem continuousOn_partialY2D_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 1 (Function.uncurry w) U) :
    ContinuousOn (Function.uncurry (partialY2D w)) U :=
  (contDiffOn_partialY2D_of_contDiffOn (n := 0) hU hw).continuousOn

/-- Joint continuity of `partialXX2D w` on an open set `U` where `w` is `C^2`. -/
theorem continuousOn_partialXX2D_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 (Function.uncurry w) U) :
    ContinuousOn (Function.uncurry (partialXX2D w)) U := by
  have h1 : ContDiffOn ℝ 1 (Function.uncurry (partialX2D w)) U :=
    contDiffOn_partialX2D_of_contDiffOn (n := 1) hU hw
  have hEq : Function.uncurry (partialXX2D w) = Function.uncurry (partialX2D (partialX2D w)) := by
    ext ⟨x, y⟩
    exact (partialXX2D_def w x y).trans (partialX2D_def (partialX2D w) x y).symm
  rw [hEq]
  exact continuousOn_partialX2D_of_contDiffOn hU h1

/-- Joint continuity of `partialYY2D w` on an open set `U` where `w` is `C^2`. -/
theorem continuousOn_partialYY2D_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 (Function.uncurry w) U) :
    ContinuousOn (Function.uncurry (partialYY2D w)) U := by
  have h1 : ContDiffOn ℝ 1 (Function.uncurry (partialY2D w)) U :=
    contDiffOn_partialY2D_of_contDiffOn (n := 1) hU hw
  have hEq : Function.uncurry (partialYY2D w) = Function.uncurry (partialY2D (partialY2D w)) := by
    ext ⟨x, y⟩
    exact (partialYY2D_def w x y).trans (partialY2D_def (partialY2D w) x y).symm
  rw [hEq]
  exact continuousOn_partialY2D_of_contDiffOn hU h1

/-- Differentiability of `x' ↦ partialX2D w x' y` at `(x, y) ∈ U` from `ContDiffOn ℝ 2`. -/
theorem differentiableAt_ux_x_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 (Function.uncurry w) U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    DifferentiableAt ℝ (fun x' ↦ partialX2D w x' y) x :=
  differentiableAt_x_of_contDiffOn hU (contDiffOn_partialX2D_of_contDiffOn (n := 1) hU hw) hxy

/-- Differentiability of `y' ↦ partialY2D w x y'` at `(x, y) ∈ U` from `ContDiffOn ℝ 2`. -/
theorem differentiableAt_uy_y_of_contDiffOn {w : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 (Function.uncurry w) U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    DifferentiableAt ℝ (fun y' ↦ partialY2D w x y') y :=
  differentiableAt_y_of_contDiffOn hU (contDiffOn_partialY2D_of_contDiffOn (n := 1) hU hw) hxy

/-! ### Exact Coordinate Bridge to `TauCeti.PDE` on `EuclideanSpace ℝ (Fin 2)` -/

private lemma fderiv_apply_single_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 2) → F} {x y : ℝ}
    (hg : DifferentiableAt ℝ g (mkVec2 x y)) :
    fderiv ℝ g (mkVec2 x y) (EuclideanSpace.single (0 : Fin 2) 1) =
      deriv (fun x' : ℝ ↦ g (mkVec2 x' y)) x :=
  (hg.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mkVec2_x x y)).deriv.symm

private lemma fderiv_apply_single_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 2) → F} {x y : ℝ}
    (hg : DifferentiableAt ℝ g (mkVec2 x y)) :
    fderiv ℝ g (mkVec2 x y) (EuclideanSpace.single (1 : Fin 2) 1) =
      deriv (fun y' : ℝ ↦ g (mkVec2 x y')) y :=
  (hg.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkVec2_y x y)).deriv.symm

private lemma proj_deriv_eq {g : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    (deriv g t) i = deriv (fun s ↦ g s i) t := by
  have hproj : HasDerivAt (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (g s))
      ((EuclideanSpace.proj (𝕜 := ℝ) i) (deriv g t)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  exact hproj.deriv.symm

private lemma fderiv_toVecField2D_single_zero_apply {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hW : DifferentiableAt ℝ (toVecField2D u v) (mkVec2 x y)) :
    (fderiv ℝ (toVecField2D u v) (mkVec2 x y) (EuclideanSpace.single (0 : Fin 2) 1)) 0 =
        partialX2D u x y ∧
      (fderiv ℝ (toVecField2D u v) (mkVec2 x y) (EuclideanSpace.single (0 : Fin 2) 1)) 1 =
        partialX2D v x y := by
  have hd : DifferentiableAt ℝ (fun x' ↦ toVecField2D u v (mkVec2 x' y)) x :=
    (hW.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mkVec2_x x y)).differentiableAt
  rw [fderiv_apply_single_zero hW]
  constructor
  · rw [proj_deriv_eq hd 0, partialX2D_def]
    simp only [toVecField2D_apply_zero, mkVec2_apply_zero, mkVec2_apply_one]
  · rw [proj_deriv_eq hd 1, partialX2D_def]
    simp only [toVecField2D_apply_one, mkVec2_apply_zero, mkVec2_apply_one]

private lemma fderiv_toVecField2D_single_one_apply {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hW : DifferentiableAt ℝ (toVecField2D u v) (mkVec2 x y)) :
    (fderiv ℝ (toVecField2D u v) (mkVec2 x y) (EuclideanSpace.single (1 : Fin 2) 1)) 0 =
        partialY2D u x y ∧
      (fderiv ℝ (toVecField2D u v) (mkVec2 x y) (EuclideanSpace.single (1 : Fin 2) 1)) 1 =
        partialY2D v x y := by
  have hd : DifferentiableAt ℝ (fun y' ↦ toVecField2D u v (mkVec2 x y')) y :=
    (hW.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkVec2_y x y)).differentiableAt
  rw [fderiv_apply_single_one hW]
  constructor
  · rw [proj_deriv_eq hd 0, partialY2D_def]
    simp only [toVecField2D_apply_zero, mkVec2_apply_zero, mkVec2_apply_one]
  · rw [proj_deriv_eq hd 1, partialY2D_def]
    simp only [toVecField2D_apply_one, mkVec2_apply_zero, mkVec2_apply_one]

/-- The canonical coordinate-free divergence `TauCeti.PDE.pointwiseDiv` of `toVecField2D u v`
equals `divergence2D u v x y = u_x + v_y`. -/
theorem pointwiseDiv_toVecField2D_eq {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hW : DifferentiableAt ℝ (toVecField2D u v) (mkVec2 x y)) :
    TauCeti.PDE.pointwiseDiv (toVecField2D u v) (mkVec2 x y) = divergence2D u v x y := by
  rw [TauCeti.PDE.pointwiseDiv_apply, divergence2D_def]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  have hb0 : b.toBasis 0 = EuclideanSpace.single (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.single]
  have hb1 : b.toBasis 1 = EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.single]
  have hr0 : ∀ w : EuclideanSpace ℝ (Fin 2), b.toBasis.repr w 0 = w 0 := fun w ↦ by simp [b]
  have hr1 : ∀ w : EuclideanSpace ℝ (Fin 2), b.toBasis.repr w 1 = w 1 := fun w ↦ by simp [b]
  rw [hr0, hr1, hb0, hb1]
  rw [(fderiv_toVecField2D_single_zero_apply hW).1, (fderiv_toVecField2D_single_one_apply hW).2]

/-- The first component of canonical `TauCeti.PDE.directionalConvection` equals
`convectionX2D u v x y = u u_x + v u_y`. -/
theorem directionalConvection_toVecField2D_zero {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hW : DifferentiableAt ℝ (toVecField2D u v) (mkVec2 x y)) :
    TauCeti.PDE.directionalConvection (toVecField2D u v) (toVecField2D u v) (mkVec2 x y) 0 =
      convectionX2D u v x y := by
  rw [TauCeti.PDE.directionalConvection_apply, convectionX2D_def]
  have hdecomp : toVecField2D u v (mkVec2 x y) =
      u x y • EuclideanSpace.single (0 : Fin 2) 1 +
        v x y • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hdecomp, map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    (fderiv_toVecField2D_single_zero_apply hW).1,
    (fderiv_toVecField2D_single_one_apply hW).1]

/-- The second component of canonical `TauCeti.PDE.directionalConvection` equals
`convectionY2D u v x y = u v_x + v v_y`. -/
theorem directionalConvection_toVecField2D_one {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hW : DifferentiableAt ℝ (toVecField2D u v) (mkVec2 x y)) :
    TauCeti.PDE.directionalConvection (toVecField2D u v) (toVecField2D u v) (mkVec2 x y) 1 =
      convectionY2D u v x y := by
  rw [TauCeti.PDE.directionalConvection_apply, convectionY2D_def]
  have hdecomp : toVecField2D u v (mkVec2 x y) =
      u x y • EuclideanSpace.single (0 : Fin 2) 1 +
        v x y • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hdecomp, map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    (fderiv_toVecField2D_single_zero_apply hW).2,
    (fderiv_toVecField2D_single_one_apply hW).2]

/-- The components of the canonical gradient `∇ (toScalarField2D p)` equal `(p_x, p_y)`. -/
theorem gradient_toScalarField2D_apply {p : ℝ → ℝ → ℝ} {x y : ℝ}
    (hp : DifferentiableAt ℝ (toScalarField2D p) (mkVec2 x y)) :
    ∇ (toScalarField2D p) (mkVec2 x y) 0 = partialX2D p x y ∧
      ∇ (toScalarField2D p) (mkVec2 x y) 1 = partialY2D p x y := by
  have h0 : ∇ (toScalarField2D p) (mkVec2 x y) 0 =
      ⟪∇ (toScalarField2D p) (mkVec2 x y), EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  have h1 : ∇ (toScalarField2D p) (mkVec2 x y) 1 =
      ⟪∇ (toScalarField2D p) (mkVec2 x y), EuclideanSpace.single (1 : Fin 2) 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  constructor
  · have hgrad : ⟪∇ (toScalarField2D p) (mkVec2 x y), EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ =
        fderiv ℝ (toScalarField2D p) (mkVec2 x y) (EuclideanSpace.single (0 : Fin 2) 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h0, hgrad, fderiv_apply_single_zero hp, partialX2D_def]
    simp only [toScalarField2D_apply, mkVec2_apply_zero, mkVec2_apply_one]
  · have hgrad : ⟪∇ (toScalarField2D p) (mkVec2 x y), EuclideanSpace.single (1 : Fin 2) 1⟫_ℝ =
        fderiv ℝ (toScalarField2D p) (mkVec2 x y) (EuclideanSpace.single (1 : Fin 2) 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h1, hgrad, fderiv_apply_single_one hp, partialY2D_def]
    simp only [toScalarField2D_apply, mkVec2_apply_zero, mkVec2_apply_one]

/-- The components of the canonical vector Laplacian `Δ (toVecField2D u v)` equal
`(laplacian2D u x y, laplacian2D v x y)` on any open set `Ω` where `toVecField2D u v` is `C^2`. -/
theorem laplacian_toVecField2D_apply {u v : ℝ → ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ 2 (toVecField2D u v) Ω) {x y : ℝ}
    (hxy : mkVec2 x y ∈ Ω) :
    Δ (toVecField2D u v) (mkVec2 x y) 0 = laplacian2D u x y ∧
      Δ (toVecField2D u v) (mkVec2 x y) 1 = laplacian2D v x y := by
  have hW_at : ContDiffAt ℝ 2 (toVecField2D u v) (mkVec2 x y) := hW.contDiffAt (hΩ.mem_nhds hxy)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (toVecField2D u v)) (mkVec2 x y) :=
    (hW_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.single]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.single]
  rw [Fin.sum_univ_two, hb0, hb1] at hlap
  have hd0 : DifferentiableAt ℝ
      (fun q ↦ fderiv ℝ (toVecField2D u v) q (EuclideanSpace.single (0 : Fin 2) 1))
      (mkVec2 x y) :=
    hfd_diff.clm_apply (differentiableAt_const _)
  have hd1 : DifferentiableAt ℝ
      (fun q ↦ fderiv ℝ (toVecField2D u v) q (EuclideanSpace.single (1 : Fin 2) 1))
      (mkVec2 x y) :=
    hfd_diff.clm_apply (differentiableAt_const _)
  rw [fderiv_apply_single_zero hd0, fderiv_apply_single_one hd1] at hlap
  have hline0 : DifferentiableAt ℝ (fun x' ↦ mkVec2 x' y) x :=
    (hasDerivAt_mkVec2_x x y).differentiableAt
  have hline1 : DifferentiableAt ℝ (fun y' ↦ mkVec2 x y') y :=
    (hasDerivAt_mkVec2_y x y).differentiableAt
  have hdx : DifferentiableAt ℝ
      (fun x' ↦ fderiv ℝ (toVecField2D u v) (mkVec2 x' y) (EuclideanSpace.single (0 : Fin 2) 1))
      x :=
    DifferentiableAt.comp (g := fun q ↦ fderiv ℝ (toVecField2D u v) q
      (EuclideanSpace.single (0 : Fin 2) 1)) x hd0 hline0
  have hdy : DifferentiableAt ℝ
      (fun y' ↦ fderiv ℝ (toVecField2D u v) (mkVec2 x y') (EuclideanSpace.single (1 : Fin 2) 1))
      y :=
    DifferentiableAt.comp (g := fun q ↦ fderiv ℝ (toVecField2D u v) q
      (EuclideanSpace.single (1 : Fin 2) 1)) y hd1 hline1
  have hEv0 : ∀ᶠ x' in 𝓝 x,
      (fderiv ℝ (toVecField2D u v) (mkVec2 x' y) (EuclideanSpace.single (0 : Fin 2) 1)) 0 =
        partialX2D u x' y ∧
      (fderiv ℝ (toVecField2D u v) (mkVec2 x' y) (EuclideanSpace.single (0 : Fin 2) 1)) 1 =
        partialX2D v x' y := by
    have hmem : (fun x' ↦ mkVec2 x' y) ⁻¹' Ω ∈ 𝓝 x :=
      hline0.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hxy)
    filter_upwards [hmem] with x' hx'
    exact fderiv_toVecField2D_single_zero_apply
      ((hW.contDiffAt (hΩ.mem_nhds hx')).differentiableAt (by norm_num))
  have hEv1 : ∀ᶠ y' in 𝓝 y,
      (fderiv ℝ (toVecField2D u v) (mkVec2 x y') (EuclideanSpace.single (1 : Fin 2) 1)) 0 =
        partialY2D u x y' ∧
      (fderiv ℝ (toVecField2D u v) (mkVec2 x y') (EuclideanSpace.single (1 : Fin 2) 1)) 1 =
        partialY2D v x y' := by
    have hmem : (fun y' ↦ mkVec2 x y') ⁻¹' Ω ∈ 𝓝 y :=
      hline1.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hxy)
    filter_upwards [hmem] with y' hy'
    exact fderiv_toVecField2D_single_one_apply
      ((hW.contDiffAt (hΩ.mem_nhds hy')).differentiableAt (by norm_num))
  constructor
  · rw [hlap, PiLp.add_apply, proj_deriv_eq hdx 0, proj_deriv_eq hdy 0,
      laplacian2D_def, partialXX2D_def, partialYY2D_def]
    rw [Filter.EventuallyEq.deriv_eq (hEv0.mono fun _ h ↦ h.1),
      Filter.EventuallyEq.deriv_eq (hEv1.mono fun _ h ↦ h.1)]
  · rw [hlap, PiLp.add_apply, proj_deriv_eq hdx 1, proj_deriv_eq hdy 1,
      laplacian2D_def, partialXX2D_def, partialYY2D_def]
    rw [Filter.EventuallyEq.deriv_eq (hEv0.mono fun _ h ↦ h.2),
      Filter.EventuallyEq.deriv_eq (hEv1.mono fun _ h ↦ h.2)]

/-- Bridge from canonical `TauCeti.PDE.IsClassicalNavierStokesOn` on an open set `Ω ⊆ ℝ²` to the
coordinatewise Navier-Stokes predicate `IsNavierStokesAt`. -/
theorem isNavierStokesAt_of_isClassicalNavierStokesOn
    {R : ℝ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {U V P : ℝ → ℝ → ℝ → ℝ}
    (hΩ : IsOpen Ω)
    (hNS : TauCeti.PDE.IsClassicalNavierStokesOn (1 / R) 0 I Ω
      (toVecField U V) (toScalarField P))
    {t : ℝ} (ht : t ∈ I) {x y : ℝ} (hxy : mkVec2 x y ∈ Ω) :
    IsNavierStokesAt R U V P x y t := by
  obtain ⟨hW_c2, hdiv, hp_diff, hmom⟩ := hNS t ht
  obtain ⟨hWt_diff, heq⟩ := hmom (mkVec2 x y) hxy
  have hsliceW : (fun q ↦ toVecField U V (t, q)) = toVecField2D (sliceAt U t) (sliceAt V t) := by
    ext q
    rw [toVecField_def, toVecField2D_def]
    simp only [sliceAt_def]
  have hsliceP : (fun q ↦ toScalarField P (t, q)) = toScalarField2D (sliceAt P t) := by
    ext q
    simp only [toScalarField_apply, toScalarField2D_apply, sliceAt_def]
  rw [hsliceW] at hW_c2 hdiv heq
  rw [hsliceP] at hp_diff heq
  have hW_diff : DifferentiableAt ℝ (toVecField2D (sliceAt U t) (sliceAt V t)) (mkVec2 x y) :=
    (hW_c2.contDiffAt (hΩ.mem_nhds hxy)).differentiableAt (by norm_num)
  have hP_diff_at : DifferentiableAt ℝ (toScalarField2D (sliceAt P t)) (mkVec2 x y) :=
    hp_diff.differentiableAt (hΩ.mem_nhds hxy)
  have hlap := laplacian_toVecField2D_apply hΩ hW_c2 hxy
  have hgrad := gradient_toScalarField2D_apply hP_diff_at
  have hconv0 := directionalConvection_toVecField2D_zero hW_diff
  have hconv1 := directionalConvection_toVecField2D_one hW_diff
  have hdiv_pt := hdiv.pointwiseDiv_eq_zero hxy
  rw [pointwiseDiv_toVecField2D_eq hW_diff] at hdiv_pt
  have ht0 : (deriv (fun s ↦ toVecField U V (s, mkVec2 x y)) t) 0 = partialT U x y t := by
    rw [proj_deriv_eq hWt_diff 0, partialT_def]
    simp only [toVecField_apply_zero, mkVec2_apply_zero, mkVec2_apply_one]
  have ht1 : (deriv (fun s ↦ toVecField U V (s, mkVec2 x y)) t) 1 = partialT V x y t := by
    rw [proj_deriv_eq hWt_diff 1, partialT_def]
    simp only [toVecField_apply_one, mkVec2_apply_zero, mkVec2_apply_one]
  have heq0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
  have heq1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply,
    PiLp.zero_apply] at heq0 heq1
  rw [ht0, hconv0, hlap.1, hgrad.1] at heq0
  rw [ht1, hconv1, hlap.2, hgrad.2] at heq1
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian_def, convectionX_def, partialX_def]
    linarith
  · rw [laplacian_def, convectionY_def, partialY_def]
    linarith
  · rw [divergence_def]
    exact hdiv_pt

/-! ### Compact-Box Continuity, Parametric Integrals, and Fubini Swap -/

/-- Slice continuity in $x$ on $[0, L_x]$ from joint `ContinuousOn` on
$[0, L_x] \times [0, L_y]$. -/
theorem continuousOn_x_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ}
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    {y : ℝ} (hy : y ∈ Set.Icc 0 Ly) :
    ContinuousOn (fun x ↦ Φ x y) (Set.Icc 0 Lx) :=
  hΦ.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩

/-- Slice continuity in $y$ on $[0, L_y]$ from joint `ContinuousOn` on
$[0, L_x] \times [0, L_y]$. -/
theorem continuousOn_y_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ}
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    {x : ℝ} (hx : x ∈ Set.Icc 0 Lx) :
    ContinuousOn (fun y ↦ Φ x y) (Set.Icc 0 Ly) :=
  hΦ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩

/-- 1D interval integrability in $x$ on $0..L_x$ from `ContinuousOn` on
$[0, L_x] \times [0, L_y]$ with $0 \le L_x$. -/
theorem intervalIntegrable_x_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ} (hLx : 0 ≤ Lx)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    {y : ℝ} (hy : y ∈ Set.Icc 0 Ly) :
    IntervalIntegrable (fun x ↦ Φ x y) volume 0 Lx := by
  have hc : ContinuousOn (fun x ↦ Φ x y) (Set.uIcc 0 Lx) := by
    rw [Set.uIcc_of_le hLx]
    exact continuousOn_x_of_uncurry hΦ hy
  exact hc.intervalIntegrable

/-- 1D interval integrability in $y$ on $0..L_y$ from `ContinuousOn` on
$[0, L_x] \times [0, L_y]$ with $0 \le L_y$. -/
theorem intervalIntegrable_y_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ} (hLy : 0 ≤ Ly)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    {x : ℝ} (hx : x ∈ Set.Icc 0 Lx) :
    IntervalIntegrable (fun y ↦ Φ x y) volume 0 Ly := by
  have hc : ContinuousOn (fun y ↦ Φ x y) (Set.uIcc 0 Ly) := by
    rw [Set.uIcc_of_le hLy]
    exact continuousOn_y_of_uncurry hΦ hx
  exact hc.intervalIntegrable

/-- Parametric integral continuity of `x ↦ ∫ y in 0..Ly, Φ x y` on `[0, Lx]` from joint
`ContinuousOn` on `[0, Lx] × [0, Ly]`. -/
theorem continuousOn_intervalIntegral_y_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ} (hLy : 0 ≤ Ly)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..Ly, Φ x y) (Set.Icc 0 Lx) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) Lx ×ˢ Set.Icc (0 : ℝ) Ly) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hΦ
  intro x₀ hx₀
  have h_tendsto : Tendsto (fun x : Set.Icc (0 : ℝ) Lx ↦ ∫ y in (0 : ℝ)..Ly, Φ x.1 y)
      (𝓝 ⟨x₀, hx₀⟩) (𝓝 (∫ y in (0 : ℝ)..Ly, Φ x₀ y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C) ?_ ?_ (intervalIntegrable_const) ?_
    · exact Eventually.of_forall fun x ↦
        ((continuousOn_y_of_uncurry hΦ x.2).aestronglyMeasurable measurableSet_Icc).mono_set
          (by rw [Set.uIoc_of_le hLy]; exact Set.Ioc_subset_Icc_self)
    · exact Eventually.of_forall fun x ↦ ae_of_all _ fun y hy ↦ by
        rw [Set.uIoc_of_le hLy] at hy
        exact hC (x.1, y) ⟨x.2, Set.Ioc_subset_Icc_self hy⟩
    · refine ae_of_all _ fun y hy ↦ ?_
      rw [Set.uIoc_of_le hLy] at hy
      have hy' : y ∈ Set.Icc (0 : ℝ) Ly := Set.Ioc_subset_Icc_self hy
      have hsub : Continuous (fun x : Set.Icc (0 : ℝ) Lx ↦ Φ x.1 y) :=
        (continuousOn_x_of_uncurry hΦ hy').domRestrict
      exact hsub.continuousAt
  exact (continuousWithinAt_iff_continuousAt_domRestrict _ hx₀).mpr h_tendsto

/-- Parametric integral continuity of `y ↦ ∫ x in 0..Lx, Φ x y` on `[0, Ly]` from joint
`ContinuousOn` on `[0, Lx] × [0, Ly]`. -/
theorem continuousOn_intervalIntegral_x_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ} (hLx : 0 ≤ Lx)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..Lx, Φ x y) (Set.Icc 0 Ly) := by
  have hswap : ContinuousOn (Function.uncurry fun y x ↦ Φ x y) (Set.Icc 0 Ly ×ˢ Set.Icc 0 Lx) :=
    hΦ.comp continuous_swap.continuousOn fun ⟨_, _⟩ ⟨hy, hx⟩ ↦ ⟨hx, hy⟩
  exact continuousOn_intervalIntegral_y_of_uncurry hLx hswap

/-- Interval integrability of the outer `x`-integral `x ↦ ∫ y in 0..Ly, Φ x y` on `0..Lx`. -/
theorem intervalIntegrable_intervalIntegral_y_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, Φ x y) volume 0 Lx := by
  have hc : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..Ly, Φ x y) (Set.uIcc 0 Lx) := by
    rw [Set.uIcc_of_le hLx]
    exact continuousOn_intervalIntegral_y_of_uncurry hLy hΦ
  exact hc.intervalIntegrable

/-- Interval integrability of the outer `y`-integral `y ↦ ∫ x in 0..Lx, Φ x y` on `0..Ly`. -/
theorem intervalIntegrable_intervalIntegral_x_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..Lx, Φ x y) volume 0 Ly := by
  have hc : ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..Lx, Φ x y) (Set.uIcc 0 Ly) := by
    rw [Set.uIcc_of_le hLy]
    exact continuousOn_intervalIntegral_x_of_uncurry hLx hΦ
  exact hc.intervalIntegrable

/-- Fubini's theorem for interval integrals on $[0, L_x] \times [0, L_y]$ of a jointly continuous
function `Φ`. -/
theorem intervalIntegral_swap_of_uncurry {Φ : ℝ → ℝ → ℝ} {Lx Ly : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, Φ x y) =
      ∫ y in (0 : ℝ)..Ly, ∫ x in (0 : ℝ)..Lx, Φ x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  have hint : IntegrableOn (Function.uncurry Φ) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    hΦ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hint.mono_set ?_
  rw [Set.uIoc_of_le hLx, Set.uIoc_of_le hLy]
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

end Papers.arxiv_2403_15958
