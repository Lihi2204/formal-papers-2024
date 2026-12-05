module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12841.NullSurfaces
public import PaperLib.Analysis.PDE.HirotaSoliton

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MKdV-System Surfaces and General MKdV Reduction (Section 6.0 & 6.2)

Formalization of the Section 6 introduction (lines 318–333) and the general MKdV and Hirota
bilinear reductions of Section 6.2 (lines 404–430) of Gürses and Pekcan, *Moving null curves and
integrability* (`arXiv:2401.12841v1`), built on `NullSurfaces` and `HirotaSoliton` under
standard Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- **General MKdV-system (`n = 2`) & specialization**: `mkdvSystem_zeroCurvature_iff`,
  `mkdvSystem_f_eq_iff`, `mkdvMeanCurvature`, `mkdvGaussCurvature`, `mkdvCurvatures_contDiff`,
  `mkdvSpecialization_zeroCurvature_iff`, `mkdv_integrability_eqs`,
  `IsMovingNullSurfaceAt.mkdv_A_B_eq`, `IsMovingNullSurfaceAt.mkdv_curvatures`.
- **Hirota reduction**: `mkdv_hirota_eq_pde`, `mkdv_hirota_zeroCurvature`.

## Source correspondence

- `Nullcurves-January23-2024.tex`, Sec. 6 intro (lines 318–333): eqs. (319)–(332).
- `Nullcurves-January23-2024.tex`, Sec. 6.2 (lines 404–430): eqs. (405)–(417), (426)–(430).
-/

public section

open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_2401_12841

/-! ### 1. General MKdV Reduction (Section 6.2, Eqs. (405)–(417)) -/

section GeneralMkdv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- MKdV surface mean curvature formula (eq. (415), paper `H = -bilinMeanCurvature`). -/
noncomputable def mkdvMeanCurvature (ε k₀ : ℝ) (κ : ℝ → ℝ → ℝ) (α₀ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  let D := κ s t ^ 2 + 2 * α₀ t
  let κs := deriv (fun y ↦ κ y t) s
  let κss := iteratedDeriv 2 (fun y ↦ κ y t) s
  (ε / D ^ 2) * (2 * κss * D - 2 * κ s t * κs ^ 2 - k₀ * κ s t * D ^ 2)

/-- Definitional unfolding of `mkdvMeanCurvature`. -/
theorem mkdvMeanCurvature_def (ε k₀ : ℝ) (κ : ℝ → ℝ → ℝ) (α₀ : ℝ → ℝ) :
    mkdvMeanCurvature ε k₀ κ α₀ = fun s t ↦
      let D := κ s t ^ 2 + 2 * α₀ t
      let κs := deriv (fun y ↦ κ y t) s
      let κss := iteratedDeriv 2 (fun y ↦ κ y t) s
      (ε / D ^ 2) * (2 * κss * D - 2 * κ s t * κs ^ 2 - k₀ * κ s t * D ^ 2) := by rfl

/-- Pointwise evaluation of `mkdvMeanCurvature`. -/
@[simp, grind =] theorem mkdvMeanCurvature_apply (ε k₀ : ℝ) (κ : ℝ → ℝ → ℝ) (α₀ : ℝ → ℝ)
    (s t : ℝ) :
    mkdvMeanCurvature ε k₀ κ α₀ s t =
      (ε / (κ s t ^ 2 + 2 * α₀ t) ^ 2) *
        (2 * iteratedDeriv 2 (fun y ↦ κ y t) s * (κ s t ^ 2 + 2 * α₀ t) -
          2 * κ s t * deriv (fun y ↦ κ y t) s ^ 2 -
          k₀ * κ s t * (κ s t ^ 2 + 2 * α₀ t) ^ 2) := by rfl

/-- MKdV surface Gauss curvature formula (eqs. (416)–(417)). -/
noncomputable def mkdvGaussCurvature (k₀ : ℝ) (κ : ℝ → ℝ → ℝ) (α₀ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  let D := κ s t ^ 2 + 2 * α₀ t
  let κs := deriv (fun y ↦ κ y t) s
  let κss := iteratedDeriv 2 (fun y ↦ κ y t) s
  let κt := deriv (fun r ↦ κ s r) t
  let κst := deriv (fun r ↦ deriv (fun y ↦ κ y r) s) t
  (4 / D ^ 3) * (D * κss ^ 2 - 2 * κ s t * κs ^ 2 * κss - k₀ * κ s t ^ 3 * D * κss -
    κ s t * D * κst + 2 * k₀ * κ s t ^ 4 * κs ^ 2 + 2 * κ s t ^ 2 * κs * κt +
    2 * κ s t * κs * deriv α₀ t)

/-- Definitional unfolding of `mkdvGaussCurvature`. -/
theorem mkdvGaussCurvature_def (k₀ : ℝ) (κ : ℝ → ℝ → ℝ) (α₀ : ℝ → ℝ) :
    mkdvGaussCurvature k₀ κ α₀ = fun s t ↦
      let D := κ s t ^ 2 + 2 * α₀ t
      let κs := deriv (fun y ↦ κ y t) s
      let κss := iteratedDeriv 2 (fun y ↦ κ y t) s
      let κt := deriv (fun r ↦ κ s r) t
      let κst := deriv (fun r ↦ deriv (fun y ↦ κ y r) s) t
      (4 / D ^ 3) * (D * κss ^ 2 - 2 * κ s t * κs ^ 2 * κss - k₀ * κ s t ^ 3 * D * κss -
        κ s t * D * κst + 2 * k₀ * κ s t ^ 4 * κs ^ 2 + 2 * κ s t ^ 2 * κs * κt +
        2 * κ s t * κs * deriv α₀ t) := by rfl

/-- Pointwise evaluation of `mkdvGaussCurvature`. -/
@[simp, grind =] theorem mkdvGaussCurvature_apply (k₀ : ℝ) (κ : ℝ → ℝ → ℝ) (α₀ : ℝ → ℝ)
    (s t : ℝ) :
    mkdvGaussCurvature k₀ κ α₀ s t =
      (4 / (κ s t ^ 2 + 2 * α₀ t) ^ 3) *
        ((κ s t ^ 2 + 2 * α₀ t) * iteratedDeriv 2 (fun y ↦ κ y t) s ^ 2 -
          2 * κ s t * deriv (fun y ↦ κ y t) s ^ 2 * iteratedDeriv 2 (fun y ↦ κ y t) s -
          k₀ * κ s t ^ 3 * (κ s t ^ 2 + 2 * α₀ t) * iteratedDeriv 2 (fun y ↦ κ y t) s -
          κ s t * (κ s t ^ 2 + 2 * α₀ t) * deriv (fun r ↦ deriv (fun y ↦ κ y r) s) t +
          2 * k₀ * κ s t ^ 4 * deriv (fun y ↦ κ y t) s ^ 2 +
          2 * κ s t ^ 2 * deriv (fun y ↦ κ y t) s * deriv (fun r ↦ κ s r) t +
          2 * κ s t * deriv (fun y ↦ κ y t) s * deriv α₀ t) := by rfl

private lemma contDiff_deriv_s_uncurry {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f y q.2) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f y q.2) q.1) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0) := by
    funext q
    have h : HasDerivAt (fun y ↦ f y q.2) (fderiv ℝ (Function.uncurry f) q (1, 0)) q.1 := by
      change HasDerivAt (Function.uncurry f ∘ fun y ↦ (y, q.2)) _ q.1
      exact ((hf.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact h.deriv
  rw [heq]; exact (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const

private lemma contDiff_deriv_t_uncurry {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ deriv (fun r ↦ f q.1 r) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun r ↦ f q.1 r) q.2) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1) := by
    funext q
    have h : HasDerivAt (fun r ↦ f q.1 r) (fderiv ℝ (Function.uncurry f) q (0, 1)) q.2 := by
      change HasDerivAt (Function.uncurry f ∘ fun r ↦ (q.1, r)) _ q.2
      exact ((hf.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
    exact h.deriv
  rw [heq]; exact (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const

/-- Smoothness of `mkdvMeanCurvature` and `mkdvGaussCurvature` wherever `κ² + 2 α₀ ≠ 0`. -/
theorem mkdvCurvatures_contDiff {ε k₀ : ℝ} {κ : ℝ → ℝ → ℝ} {α₀ : ℝ → ℝ}
    (hκ : ContDiff ℝ ⊤ (Function.uncurry κ)) (hα₀ : ContDiff ℝ ⊤ α₀)
    (hD : ∀ s t : ℝ, κ s t ^ 2 + 2 * α₀ t ≠ 0) :
    ContDiff ℝ ⊤ (Function.uncurry (mkdvMeanCurvature ε k₀ κ α₀)) ∧
      ContDiff ℝ ⊤ (Function.uncurry (mkdvGaussCurvature k₀ κ α₀)) := by
  let κs : ℝ → ℝ → ℝ := fun s t ↦ deriv (fun y ↦ κ y t) s
  have hκs : ContDiff ℝ ⊤ (Function.uncurry κs) := contDiff_deriv_s_uncurry hκ
  have hκss : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ κ y q.2) q.1) := by
    have heq : (fun q : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ κ y q.2) q.1) =
        fun q : ℝ × ℝ ↦ deriv (fun y ↦ κs y q.2) q.1 := funext fun q ↦ by
      dsimp [κs]; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]; exact contDiff_deriv_s_uncurry hκs
  have hκt := contDiff_deriv_t_uncurry hκ
  have hκst := contDiff_deriv_t_uncurry hκs
  have hα₀' : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ deriv α₀ q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ deriv α₀ q.2) = fun q : ℝ × ℝ ↦ fderiv ℝ α₀ q.2 (1 : ℝ) :=
      funext fun q ↦ by rw [fderiv_apply_one_eq_deriv]
    rw [heq]; exact ((hα₀.fderiv_right (m := ⊤) le_top).comp contDiff_snd).clm_apply contDiff_const
  have hD_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ Function.uncurry κ q ^ 2 + 2 * α₀ q.2) :=
    (hκ.pow 2).add (contDiff_const.mul (hα₀.comp contDiff_snd))
  have hD_ne : ∀ q : ℝ × ℝ, Function.uncurry κ q ^ 2 + 2 * α₀ q.2 ≠ 0 := fun q ↦ hD q.1 q.2
  have hH_eq : Function.uncurry (mkdvMeanCurvature ε k₀ κ α₀) = fun q : ℝ × ℝ ↦
      (ε / (Function.uncurry κ q ^ 2 + 2 * α₀ q.2) ^ 2) *
        (2 * iteratedDeriv 2 (fun y ↦ κ y q.2) q.1 * (Function.uncurry κ q ^ 2 + 2 * α₀ q.2) -
          2 * Function.uncurry κ q * Function.uncurry κs q ^ 2 -
          k₀ * Function.uncurry κ q * (Function.uncurry κ q ^ 2 + 2 * α₀ q.2) ^ 2) := rfl
  have hK_eq : Function.uncurry (mkdvGaussCurvature k₀ κ α₀) = fun q : ℝ × ℝ ↦
      ((4 : ℝ) / (Function.uncurry κ q ^ 2 + 2 * α₀ q.2) ^ 3) *
        ((Function.uncurry κ q ^ 2 + 2 * α₀ q.2) *
            iteratedDeriv 2 (fun y ↦ κ y q.2) q.1 ^ 2 -
          2 * Function.uncurry κ q * Function.uncurry κs q ^ 2 *
            iteratedDeriv 2 (fun y ↦ κ y q.2) q.1 -
          k₀ * Function.uncurry κ q ^ 3 * (Function.uncurry κ q ^ 2 + 2 * α₀ q.2) *
            iteratedDeriv 2 (fun y ↦ κ y q.2) q.1 -
          Function.uncurry κ q * (Function.uncurry κ q ^ 2 + 2 * α₀ q.2) *
            Function.uncurry (fun s t ↦ deriv (fun r ↦ κs s r) t) q +
          2 * k₀ * Function.uncurry κ q ^ 4 * Function.uncurry κs q ^ 2 +
          2 * Function.uncurry κ q ^ 2 * Function.uncurry κs q *
            Function.uncurry (fun s t ↦ deriv (fun r ↦ κ s r) t) q +
          2 * Function.uncurry κ q * Function.uncurry κs q * deriv α₀ q.2) := rfl
  refine ⟨?_, ?_⟩
  · rw [hH_eq]; exact (contDiff_const.div (hD_cd.pow 2) fun q ↦ pow_ne_zero 2 (hD_ne q)).mul
      ((((contDiff_const.mul hκss).mul hD_cd).sub
        ((contDiff_const.mul hκ).mul (hκs.pow 2))).sub ((contDiff_const.mul hκ).mul (hD_cd.pow 2)))
  · rw [hK_eq]; exact (contDiff_const.div (hD_cd.pow 3) fun q ↦ pow_ne_zero 3 (hD_ne q)).mul
      ((((((((hD_cd.mul (hκss.pow 2)).sub
        (((contDiff_const.mul hκ).mul (hκs.pow 2)).mul hκss)).sub
        (((contDiff_const.mul (hκ.pow 3)).mul hD_cd).mul hκss)).sub
        ((hκ.mul hD_cd).mul hκst)).add
        ((contDiff_const.mul (hκ.pow 4)).mul (hκs.pow 2))).add
        (((contDiff_const.mul (hκ.pow 2)).mul hκs).mul hκt)).add
        (((contDiff_const.mul hκ).mul hκs).mul hα₀')))

/-- **General MKdV-system zero-curvature equivalence (Sec. 6 intro, eqs. (319)–(324))**: For
`n = 2`, `g = κ_{ss} - κ² τ`, `h = τ_{ss} - τ² κ`, and `f = κ τ_s - τ κ_s`, the third
zero-curvature equation `f_s = κ h - τ g` holds identically, so `Matrix.IsZeroCurvatureAt` is
equivalent to the coupled MKdV system `κ_t = κ_{sss} - 3 κ τ κ_s`, `τ_t = τ_{sss} - 3 κ τ τ_s`. -/
theorem mkdvSystem_zeroCurvature_iff {κ τ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hτt : DifferentiableAt ℝ (fun r ↦ τ s r) t)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hκss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ κ z t) y) s)
    (hτss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ τ z t) y) s)
    (hκsss : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y) s)
    (hτsss : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y) s) :
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat
        (κ y r * deriv (fun z ↦ τ z r) y - τ y r * deriv (fun z ↦ κ z r) y)
        (iteratedDeriv 2 (fun z ↦ κ z r) y - κ y r ^ 2 * τ y r)
        (iteratedDeriv 2 (fun z ↦ τ z r) y - τ y r ^ 2 * κ y r)) s t ↔
      deriv (fun r ↦ κ s r) t = iteratedDeriv 3 (fun y ↦ κ y t) s -
        3 * κ s t * τ s t * deriv (fun y ↦ κ y t) s ∧
      deriv (fun r ↦ τ s r) t = iteratedDeriv 3 (fun y ↦ τ y t) s -
        3 * κ s t * τ s t * deriv (fun y ↦ τ y t) s := by
  have hf_diff : DifferentiableAt ℝ
      (fun y ↦ κ y t * deriv (fun z ↦ τ z t) y - τ y t * deriv (fun z ↦ κ z t) y) s :=
    (hκs.mul hτss).sub (hτs.mul hκss)
  have hg_diff : DifferentiableAt ℝ
      (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - κ y t ^ 2 * τ y t) s :=
    hκsss.sub ((hκs.pow 2).mul hτs)
  have hh_diff : DifferentiableAt ℝ
      (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y - τ y t ^ 2 * κ y t) s :=
    hτsss.sub ((hτs.pow 2).mul hκs)
  rw [isZeroCurvatureAt_darboux3_iff hκt hτt hf_diff hg_diff hh_diff]
  have hκ2 : deriv (fun y ↦ deriv (fun z ↦ κ z t) y) s =
      iteratedDeriv 2 (fun z ↦ κ z t) s := by
    rw [← iteratedDeriv_one (f := fun z ↦ κ z t), ← iteratedDeriv_succ (n := 1)]
  have hτ2 : deriv (fun y ↦ deriv (fun z ↦ τ z t) y) s =
      iteratedDeriv 2 (fun z ↦ τ z t) s := by
    rw [← iteratedDeriv_one (f := fun z ↦ τ z t), ← iteratedDeriv_succ (n := 1)]
  have hf_drv : deriv (fun y ↦ κ y t * deriv (fun z ↦ τ z t) y -
        τ y t * deriv (fun z ↦ κ z t) y) s =
      κ s t * iteratedDeriv 2 (fun z ↦ τ z t) s -
        τ s t * iteratedDeriv 2 (fun z ↦ κ z t) s := by
    have hd := ((hκs.hasDerivAt.fun_mul hτss.hasDerivAt).fun_sub
      (hτs.hasDerivAt.fun_mul hκss.hasDerivAt)).deriv
    rw [hκ2, hτ2] at hd; exact hd.trans (by ring)
  have hκ3 : HasDerivAt (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y)
      (iteratedDeriv 3 (fun z ↦ κ z t) s) s := by
    rw [iteratedDeriv_succ (n := 2)]; exact hκsss.hasDerivAt
  have hτ3 : HasDerivAt (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y)
      (iteratedDeriv 3 (fun z ↦ τ z t) s) s := by
    rw [iteratedDeriv_succ (n := 2)]; exact hτsss.hasDerivAt
  have hg_drv : deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - κ y t ^ 2 * τ y t) s =
      iteratedDeriv 3 (fun z ↦ κ z t) s - 2 * κ s t * deriv (fun z ↦ κ z t) s * τ s t -
        κ s t ^ 2 * deriv (fun z ↦ τ z t) s := by
    have hd := (hκ3.fun_sub ((hκs.hasDerivAt.fun_pow 2).fun_mul hτs.hasDerivAt)).deriv
    exact hd.trans (by ring)
  have hh_drv : deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y - τ y t ^ 2 * κ y t) s =
      iteratedDeriv 3 (fun z ↦ τ z t) s - 2 * τ s t * deriv (fun z ↦ τ z t) s * κ s t -
        τ s t ^ 2 * deriv (fun z ↦ κ z t) s := by
    have hd := (hτ3.fun_sub ((hτs.hasDerivAt.fun_pow 2).fun_mul hκs.hasDerivAt)).deriv
    exact hd.trans (by ring)
  rw [hf_drv, hg_drv, hh_drv]
  refine ⟨fun ⟨hk, ht, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hk, ht⟩ ↦ ⟨by linarith, by linarith, by ring⟩⟩

/-- **Determination of `f = κ τ_s - τ κ_s` (Sec. 6 intro, eqs. (326)–(331))**: When `κ ≠ 0` and
`g = κ_{ss} - κ² τ`, the `κ_t = g_s + κ f` flow matches `κ_{sss} - 3 κ τ κ_s` iff
`f = κ τ_s - τ κ_s`. -/
theorem mkdvSystem_f_eq_iff {κ τ f : ℝ → ℝ → ℝ} {s t : ℝ} (hκ0 : κ s t ≠ 0)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hκsss : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y) s) :
    deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - κ y t ^ 2 * τ y t) s +
        κ s t * f s t =
        iteratedDeriv 3 (fun y ↦ κ y t) s - 3 * κ s t * τ s t * deriv (fun y ↦ κ y t) s ↔
      f s t = κ s t * deriv (fun y ↦ τ y t) s - τ s t * deriv (fun y ↦ κ y t) s := by
  have hκ3 : HasDerivAt (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y)
      (iteratedDeriv 3 (fun z ↦ κ z t) s) s := by
    rw [iteratedDeriv_succ (n := 2)]; exact hκsss.hasDerivAt
  have hg_drv : deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - κ y t ^ 2 * τ y t) s =
      iteratedDeriv 3 (fun z ↦ κ z t) s - 2 * κ s t * deriv (fun z ↦ κ z t) s * τ s t -
        κ s t ^ 2 * deriv (fun z ↦ τ z t) s :=
    (hκ3.fun_sub ((hκs.hasDerivAt.fun_pow 2).fun_mul hτs.hasDerivAt)).deriv.trans (by ring)
  rw [hg_drv]
  constructor
  · intro heq
    have hmul : κ s t * (f s t - (κ s t * deriv (fun y ↦ τ y t) s -
        τ s t * deriv (fun y ↦ κ y t) s)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hκ0)
  · intro hf; rw [hf]; ring

/-- **MKdV zero-curvature equivalence (eq. (407))**: With `τ = k₀ κ`, `f = 0`,
`g = κ_{ss} - k₀ κ³`, and `h = k₀ g`, `IsZeroCurvatureAt` is equivalent to the MKdV PDE
`κ_t - κ_{sss} + 3 k₀ κ² κ_s = 0`. -/
theorem mkdvSpecialization_zeroCurvature_iff (k₀ : ℝ) {κ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hκsss : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y) s) :
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (k₀ * κ y r))
      (fun y r ↦ movingTimeMat 0
        (iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3)
        (k₀ * (iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3))) s t ↔
      deriv (fun r ↦ κ s r) t - iteratedDeriv 3 (fun z ↦ κ z t) s +
        3 * k₀ * κ s t ^ 2 * deriv (fun z ↦ κ z t) s = 0 := by
  have hg_diff : DifferentiableAt ℝ
      (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - k₀ * κ y t ^ 3) s :=
    hκsss.sub ((hκs.pow 3).const_mul k₀)
  rw [isZeroCurvatureAt_darboux3_iff hκt (hκt.const_mul k₀) (differentiableAt_const 0)
    hg_diff (hg_diff.const_mul k₀)]
  have hgs : deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - k₀ * κ y t ^ 3) s =
      iteratedDeriv 3 (fun z ↦ κ z t) s - 3 * k₀ * κ s t ^ 2 * deriv (fun z ↦ κ z t) s := by
    have hd1 : HasDerivAt (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y)
        (iteratedDeriv 3 (fun z ↦ κ z t) s) s := by
      rw [iteratedDeriv_succ (n := 2)]; exact hκsss.hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ k₀ * κ y t ^ 3)
        (k₀ * (3 * κ s t ^ 2 * deriv (fun z ↦ κ z t) s)) s :=
      ((hκs.hasDerivAt.fun_pow 3).const_mul k₀).congr_deriv (by ring)
    exact (hd1.fun_sub hd2).deriv.trans (by ring)
  rw [deriv_const_mul k₀ hg_diff, hgs, deriv_const_mul k₀ hκt, deriv_const]
  constructor
  · intro ⟨hk, _, _⟩; linarith
  · intro hmkdv; refine ⟨by linarith, ?_, by ring⟩
    have hk_eq : deriv (fun r ↦ κ s r) t =
        iteratedDeriv 3 (fun z ↦ κ z t) s - 3 * k₀ * κ s t ^ 2 * deriv (fun z ↦ κ z t) s := by
      linarith
    rw [hk_eq]; ring

/-- **MKdV integrability equations (eqs. (409)–(411))**: The coefficients
`C = κ² / 2 + α₀(t)`, `A = k₀ (-κ² / 2 + α₀(t))`, and `B = κ_s` satisfy all three moving-surface
integrability equations (246)–(248) identically. -/
theorem mkdv_integrability_eqs (k₀ : ℝ) {κ : ℝ → ℝ → ℝ} (α₀ : ℝ → ℝ) {s t : ℝ}
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s) :
    let τ : ℝ → ℝ → ℝ := fun y r ↦ k₀ * κ y r
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3
    let A : ℝ → ℝ → ℝ := fun y r ↦ k₀ * (-κ y r ^ 2 / 2 + α₀ r)
    let B : ℝ → ℝ → ℝ := fun y r ↦ deriv (fun z ↦ κ z r) y
    let C : ℝ → ℝ → ℝ := fun y r ↦ κ y r ^ 2 / 2 + α₀ r
    deriv (fun y ↦ A y t) s + τ s t * B s t = f s t ∧
      deriv (fun y ↦ B y t) s + κ s t * A s t - τ s t * C s t = g s t ∧
      deriv (fun y ↦ C y t) s - κ s t * B s t = 0 := by
  intro τ f g A B C
  have hAs : HasDerivAt (fun y ↦ A y t) (-(k₀ * κ s t * deriv (fun z ↦ κ z t) s)) s :=
    ((((hκs.hasDerivAt.fun_pow 2).fun_neg.div_const 2).add_const (α₀ t)).const_mul
      k₀).congr_deriv (by ring)
  have hBs : deriv (fun y ↦ B y t) s = iteratedDeriv 2 (fun z ↦ κ z t) s := by
    change deriv (fun y ↦ deriv (fun z ↦ κ z t) y) s = iteratedDeriv 2 (fun z ↦ κ z t) s
    rw [← iteratedDeriv_one (f := fun z ↦ κ z t), ← iteratedDeriv_succ (n := 1)]
  have hCs : HasDerivAt (fun y ↦ C y t) (κ s t * deriv (fun z ↦ κ z t) s) s :=
    (((hκs.hasDerivAt.fun_pow 2).div_const 2).add_const (α₀ t)).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [τ, f, B]; rw [hAs.deriv]; ring
  · dsimp only [τ, g, A, C]; rw [hBs]; ring
  · dsimp only [B]; rw [hCs.deriv]; ring

/-- Deduction of `B = κ_s` and `A = k₀ (-κ² / 2 + α₀(t))` on any `IsMovingNullSurfaceAt` with
the MKdV specialization and `C = κ² / 2 + α₀(t)` when `κ ≠ 0` near `s`. -/
theorem IsMovingNullSurfaceAt.mkdv_A_B_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ A B : ℝ → ℝ → ℝ} {k₀ : ℝ} {α₀ : ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ (fun y r ↦ k₀ * κ y r) (fun _ _ ↦ 0)
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3)
      (fun y r ↦ k₀ * (iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3))
      A B (fun y r ↦ κ y r ^ 2 / 2 + α₀ r) s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0)
    (hκs : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ (fun z ↦ κ z t) y) :
    B s t = deriv (fun y ↦ κ y t) s ∧ A s t = k₀ * (-κ s t ^ 2 / 2 + α₀ t) := by
  have hCs_ev : (fun y ↦ deriv (fun z ↦ κ z t ^ 2 / 2 + α₀ t) y / κ y t) =ᶠ[𝓝 s]
      fun y ↦ deriv (fun z ↦ κ z t) y := by
    filter_upwards [hκ, hκs] with y hy hyk
    have hd : HasDerivAt (fun z ↦ κ z t ^ 2 / 2 + α₀ t) (κ y t * deriv (fun z ↦ κ z t) y) y :=
      (((hyk.hasDerivAt.fun_pow 2).div_const 2).add_const (α₀ t)).congr_deriv (by ring)
    rw [hd.deriv]; field_simp [hy]
  have hCs_s := hCs_ev.self_of_nhds; dsimp only at hCs_s
  refine ⟨by rw [hS.solve_B_eq hκ.self_of_nhds, hCs_s], ?_⟩
  rw [hS.solve_A_eq hκ, hCs_ev.deriv_eq,
    show deriv (fun y ↦ deriv (fun z ↦ κ z t) y) s = iteratedDeriv 2 (fun z ↦ κ z t) s from
      by rw [← iteratedDeriv_one (f := fun z ↦ κ z t), ← iteratedDeriv_succ (n := 1)]]
  have hκ0 := hκ.self_of_nhds; field_simp [hκ0]; ring

/-- **MKdV curvature formulas (eqs. (415)–(417))** deduced directly from
`nullSurface_weingarten_and_curvatures`. -/
theorem IsMovingNullSurfaceAt.mkdv_curvatures {η : V →L[ℝ] V →L[ℝ] ℝ}
    (hη : η.toBilinForm.IsSymm) {x tVec nVec bVec : ℝ → ℝ → V} {κ : ℝ → ℝ → ℝ}
    {k₀ : ℝ} {α₀ : ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ (fun y r ↦ k₀ * κ y r) (fun _ _ ↦ 0)
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3)
      (fun y r ↦ k₀ * (iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3))
      (fun y r ↦ k₀ * (-κ y r ^ 2 / 2 + α₀ r)) (fun y r ↦ deriv (fun z ↦ κ z r) y)
      (fun y r ↦ κ y r ^ 2 / 2 + α₀ r) s t)
    (hε : ε ^ 2 = 1) (hD : κ s t ^ 2 + 2 * α₀ t ≠ 0)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hκss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ κ z t) y) s)
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hκst : DifferentiableAt ℝ (fun r ↦ deriv (fun z ↦ κ z r) s) t)
    (hα₀ : DifferentiableAt ℝ α₀ t) :
    let B : ℝ → ℝ → ℝ := fun y r ↦ deriv (fun z ↦ κ z r) y
    let C : ℝ → ℝ → ℝ := fun y r ↦ κ y r ^ 2 / 2 + α₀ r
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε κ (fun y r ↦ k₀ * κ y r) (fun _ _ ↦ 0)
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3)
      (fun y r ↦ k₀ * (iteratedDeriv 2 (fun z ↦ κ z r) y - k₀ * κ y r ^ 3))
      (fun y r ↦ k₀ * (-κ y r ^ 2 / 2 + α₀ r)) B C s t
    PseudoEuclidean.bilinWeingartenMeanCurvature W = mkdvMeanCurvature ε k₀ κ α₀ s t ∧
      -PseudoEuclidean.bilinMeanCurvature η x N s t = mkdvMeanCurvature ε k₀ κ α₀ s t ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t = mkdvGaussCurvature k₀ κ α₀ s t := by
  intro B C N W
  have hC : C s t ≠ 0 := fun h0 ↦ hD (by dsimp [C] at h0; linarith)
  have ⟨_, _, _, hH_eq, hW_tr, hK_eq⟩ := nullSurface_weingarten_and_curvatures hη hS hε hC
  have hCs_drv : HasDerivAt (fun y ↦ C y t) (κ s t * deriv (fun z ↦ κ z t) s) s :=
    (((hκs.hasDerivAt.fun_pow 2).div_const 2).add_const (α₀ t)).congr_deriv (by ring)
  have hBs_drv : HasDerivAt (fun y ↦ B y t) (iteratedDeriv 2 (fun z ↦ κ z t) s) s := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]; exact hκss.hasDerivAt
  have hBC_s := (hBs_drv.fun_div hCs_drv hC).deriv
  have hCt_drv : HasDerivAt (fun r ↦ C s r)
      (κ s t * deriv (fun r ↦ κ s r) t + deriv α₀ t) t :=
    (((hκt.hasDerivAt.fun_pow 2).div_const 2).fun_add hα₀.hasDerivAt).congr_deriv (by ring)
  have hBC_t := (hκst.hasDerivAt.fun_div hCt_drv hC).deriv
  have hW_val : PseudoEuclidean.bilinWeingartenMeanCurvature W =
      mkdvMeanCurvature ε k₀ κ α₀ s t := by
    rw [hW_tr, hBC_s, mkdvMeanCurvature_apply]; dsimp only [B, C]; field_simp [hC, hD]; ring
  have hK_val : PseudoEuclidean.bilinGaussCurvature η x N s t =
      mkdvGaussCurvature k₀ κ α₀ s t := by
    rw [hK_eq, hBC_s, hBC_t, mkdvGaussCurvature_apply]; dsimp only [B, C]; field_simp [hC, hD]; ring
  exact ⟨hW_val, hH_eq.symm.trans hW_val, hK_val⟩

end GeneralMkdv

/-! ### 2. Hirota Bilinear MKdV Reduction (`k₀ = -8`, Eqs. (426)–(430)) -/

section HirotaMkdv

private lemma contDiffAt_deriv_slice {f : ℝ → ℝ} {n : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f s) : ContDiffAt ℝ n (deriv f) s := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) s := hf.fderiv_right (by push_cast; exact le_rfl)
  simpa only [fderiv_apply_one_eq_deriv] using hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

private lemma contDiffAt_iteratedDeriv_slice {f : ℝ → ℝ} {n k : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ (n + k : ℕ) f s) : ContDiffAt ℝ n (iteratedDeriv k f) s := by
  induction k generalizing n with
  | zero => simpa only [add_zero, iteratedDeriv_zero] using hf
  | succ k ih =>
    have hk : ContDiffAt ℝ (n + 1 + k : ℕ) f s := by
      have h : n + 1 + k = n + (k + 1) := by omega
      rwa [h]
    simpa only [iteratedDeriv_succ] using contDiffAt_deriv_slice (ih hk)

private lemma mkdvRatioPotential_slice_contDiffAt_three {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 4 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 4 (Function.uncurry r) (s, t)) (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0) :
    ContDiffAt ℝ 3 (fun u ↦ Hirota.mkdvRatioPotential p r u t) s := by
  have hps := hp.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have hrs := hr.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have heq : (fun u ↦ Hirota.mkdvRatioPotential p r u t) =
      fun u ↦ (deriv (fun y ↦ p y t) u * r u t - p u t * deriv (fun y ↦ r y t) u) /
        (p u t ^ 2 + r u t ^ 2) := funext fun u ↦ Hirota.mkdvRatioPotential_apply p r u t
  rw [heq]
  exact (((contDiffAt_deriv_slice (n := 3) hps).mul (hrs.of_le (by norm_num))).sub
    ((hps.of_le (by norm_num)).mul (contDiffAt_deriv_slice (n := 3) hrs))).div
    (((hps.of_le (by norm_num)).pow 2).add ((hrs.of_le (by norm_num)).pow 2)) hΔ

private lemma mkdvRatioPotential_t_differentiableAt {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 4 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 4 (Function.uncurry r) (s, t)) (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0) :
    DifferentiableAt ℝ (fun v ↦ Hirota.mkdvRatioPotential p r s v) t := by
  have hcd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Hirota.mkdvRatioPotential p r q.1 q.2) (s, t) := by
    have hps := Hirota.contDiffAt_partialST (f := p) (a := 1) (m := 1) (n := 0)
      (hp.of_le (by norm_num))
    have hrs := Hirota.contDiffAt_partialST (f := r) (a := 1) (m := 1) (n := 0)
      (hr.of_le (by norm_num))
    have hp0 := hp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 4)
    have hr0 := hr.of_le (by norm_num : (1 : ℕ∞ω) ≤ 4)
    have heq : (fun q : ℝ × ℝ ↦ Hirota.mkdvRatioPotential p r q.1 q.2) = fun q ↦
        (Hirota.partialST 1 0 p q.1 q.2 * r q.1 q.2 -
          p q.1 q.2 * Hirota.partialST 1 0 r q.1 q.2) / (p q.1 q.2 ^ 2 + r q.1 q.2 ^ 2) := by
      funext q; simp [Hirota.mkdvRatioPotential_apply]
    rw [heq]; exact ((hps.mul hr0).sub (hp0.mul hrs)).div ((hp0.pow 2).add (hr0.pow 2)) hΔ
  exact (hcd.comp t ((contDiffAt_const (𝕜 := ℝ)).prodMk
    (contDiffAt_id (𝕜 := ℝ)))).differentiableAt one_ne_zero

/-- MKdV PDE at `k₀ = -8` from the Hirota bilinear equations (428)–(429). -/
theorem mkdv_hirota_eq_pde {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 4 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 4 (Function.uncurry r) (s, t)) (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0)
    (h1 : ∀ᶠ u in 𝓝 s, Hirota.hirotaD2 3 0 p r u t = Hirota.hirotaD2 0 1 p r u t)
    (h2 : ∀ᶠ u in 𝓝 s, Hirota.hirotaD2 2 0 p p u t + Hirota.hirotaD2 2 0 r r u t = 0) :
    let κ := Hirota.mkdvRatioPotential p r
    deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s +
      3 * (-8 : ℝ) * κ s t ^ 2 * deriv (fun u ↦ κ u t) s = 0 := by
  have hpde := Hirota.mkdv_eq_of_hirotaBilinear hp hr hΔ h1 h2; linarith

/-- Zero-curvature equivalence at `k₀ = -8` from the Hirota bilinear eqs. (428)–(429). -/
theorem mkdv_hirota_zeroCurvature {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 4 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 4 (Function.uncurry r) (s, t)) (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0)
    (h1 : ∀ᶠ u in 𝓝 s, Hirota.hirotaD2 3 0 p r u t = Hirota.hirotaD2 0 1 p r u t)
    (h2 : ∀ᶠ u in 𝓝 s, Hirota.hirotaD2 2 0 p p u t + Hirota.hirotaD2 2 0 r r u t = 0) :
    let κ := Hirota.mkdvRatioPotential p r
    Matrix.IsZeroCurvatureAt (fun y q ↦ darbouxLambda3 (κ y q) (-8 * κ y q))
      (fun y q ↦ movingTimeMat 0
        (iteratedDeriv 2 (fun z ↦ κ z q) y - (-8 : ℝ) * κ y q ^ 3)
        (-8 * (iteratedDeriv 2 (fun z ↦ κ z q) y - (-8 : ℝ) * κ y q ^ 3))) s t := by
  intro κ
  have hκcd := mkdvRatioPotential_slice_contDiffAt_three hp hr hΔ
  rw [mkdvSpecialization_zeroCurvature_iff (-8) (mkdvRatioPotential_t_differentiableAt hp hr hΔ)
    ((hκcd.of_le (by norm_num)).differentiableAt one_ne_zero)
    ((contDiffAt_iteratedDeriv_slice (n := 1) (k := 2) hκcd).differentiableAt one_ne_zero)]
  exact mkdv_hirota_eq_pde hp hr hΔ h1 h2

end HirotaMkdv

end Papers.arxiv_2401_12841
