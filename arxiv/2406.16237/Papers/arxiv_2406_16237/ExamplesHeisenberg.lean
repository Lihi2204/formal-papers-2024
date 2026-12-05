module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16237.AdRank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Example 3: Discrete-Time Linear System on the Heisenberg Group `ℍ`

Formalization of Section 3.2, Example 3 (`main.tex` lines 960–1081) of Cavalheiro, Santana, and
Viscovini, *An accessibility condition for discrete-time linear systems on Lie groups*
(`arXiv:2406.16237v1`), on the canonical carrier `TauCeti.Nil` (matched with
`TauCeti.HeisenbergGroup ℝ` via `(x₁, x₂, x₃) ↔ Nil.mk x₂ x₃ x₁`):
* local `LieGroup` structure `nilLieGroup` (never an orphan global instance on `TauCeti.Nil`),
  matrix identification via `HeisenbergGroup.toMatrix`, tangent adjoint, and Heisenberg Lie
  bracket `[(x₁, x₂, x₃), (y₁, y₂, y₃)] = (x₂ y₃ - x₃ y₂, 0, 0)` (`lines 962–981`);
* automorphism `f₀(x₁, x₂, x₃) = (x₁ + x₂ + x₂²/2, x₂, x₂ + x₃)` and its iterated differentials
  `d(f₀)₁^n = [[1, n, 0], [0, 1, 0], [0, n, 1]]` (`lines 991, 1048–1053`);
* right-invariant derivative formula `d̂ F_u(X) = X (-1/2 - 7 u / 6, 1, 1/2)` (`lines 1031–1034`),
  `dim W = 2` (`line 1045`), `accessibilitySubalgebra = ⊤`, and `IsAccessible` (`line 1067`);
* Lean disproofs of:
  - the right-translation typo `x₂ + y₃` in place of `x₂ + y₂` (`line 1004`), and
  - the `rank(𝒱) = 3` and ad-rank claim (`lines 1069–1078`), showing
    `col₀ - 2 • col₁ + col₂ = 0`, `det 𝒱 = 0`, `rank 𝒱 = 2 ≠ 3`, and `¬ SatisfiesAdRank`.

## Main declarations

* `Papers.arxiv_2406_16237.nilLieGroup`, `Papers.arxiv_2406_16237.nilAlgCoord`,
  `Papers.arxiv_2406_16237.nilOfPaper`, `Papers.arxiv_2406_16237.paperOfNil`,
  `Papers.arxiv_2406_16237.nil_lie_bracket`, `Papers.arxiv_2406_16237.nilAut`,
  `Papers.arxiv_2406_16237.groupLieAlgebraMap_nilAut_pow`:
  Heisenberg Lie group realization, bracket, and automorphism differential powers.
* `Papers.arxiv_2406_16237.F_nil`, `Papers.arxiv_2406_16237.addHatDeriv_F_nil`,
  `Papers.arxiv_2406_16237.finrank_controlDerivSpan_F_nil`,
  `Papers.arxiv_2406_16237.accessibilitySubalgebra_F_nil_eq_top`,
  `Papers.arxiv_2406_16237.isAccessible_F_nil`:
  right-invariant derivative, `dim W = 2`, and accessibility.
* `Papers.arxiv_2406_16237.erratum_nil_right_translation`,
  `Papers.arxiv_2406_16237.erratum_nil_adRank`:
  disproofs of the printed right-translation typo and `rank(𝒱) = 3` / ad-rank claim.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3.2, Example 3: lines 960–1081.
-/

@[expose] public section

noncomputable section

open Filter Function Manifold Set TauCeti.Lie
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2406_16237

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section HeisenbergExample

/-- Construct a `3 × 3` matrix from its nine entries (avoiding nested `!![...]` notation under
`module`). -/
def mat3 {α : Type*} (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : α) : Matrix (Fin 3) (Fin 3) α :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a₁₁
    | 0, 1 => a₁₂
    | 0, 2 => a₁₃
    | 1, 0 => a₂₁
    | 1, 1 => a₂₂
    | 1, 2 => a₂₃
    | 2, 0 => a₃₁
    | 2, 1 => a₃₂
    | 2, 2 => a₃₃

/-- Smooth Lie group structure on the canonical carrier `TauCeti.Nil` (`main.tex` line 968).
Defined explicitly rather than as a global instance; activated locally in `HeisenbergExample`. -/
theorem nilLieGroup : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil :=
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil :=
    IsManifold.of_le (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := ω) (m := ∞) le_top
  { contMDiff_mul := by
      let φ := TauCeti.Nil.toProdDiffeomorph
      let μ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun q ↦
        (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2 + q.1.1 * q.2.2.1)
      have hφ1 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ φ p.1) :=
        (φ.contMDiff.of_le (by simp)).comp contMDiff_fst
      have hφ2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ φ p.2) :=
        (φ.contMDiff.of_le (by simp)).comp contMDiff_snd
      have hx1 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ (φ p.1).1) :=
        (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.comp hφ1
      have hy1 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ (φ p.1).2.1) :=
        ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
          (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).contMDiff.comp hφ1
      have hz1 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ (φ p.1).2.2) :=
        ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
          (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).contMDiff.comp hφ1
      have hx2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ (φ p.2).1) :=
        (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.comp hφ2
      have hy2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ (φ p.2).2.1) :=
        ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
          (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).contMDiff.comp hφ2
      have hz2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ (φ p.2).2.2) :=
        ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
          (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).contMDiff.comp hφ2
      have hμ_md : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun p : TauCeti.Nil × TauCeti.Nil ↦ μ (φ p.1, φ p.2)) :=
        (hx1.add hx2).prodMk_space
          ((hy1.add hy2).prodMk_space ((hz1.add hz2).add (hx1.mul hy2)))
      have hcomp : (fun p : TauCeti.Nil × TauCeti.Nil ↦ p.1 * p.2) =
          fun p ↦ φ.symm (μ (φ p.1, φ p.2)) := by
        funext ⟨p, q⟩
        apply TauCeti.Nil.ext <;> simp [μ, φ]
      rw [hcomp]
      exact (φ.symm.contMDiff.of_le (by simp)).comp hμ_md
    contMDiff_inv := by
      let φ := TauCeti.Nil.toProdDiffeomorph
      let ι : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (-q.1, -q.2.1, -q.2.2 + q.1 * q.2.1)
      have hι : ContDiff ℝ ∞ ι :=
        contDiff_fst.neg.prodMk
          (contDiff_snd.fst.neg.prodMk
            (contDiff_snd.snd.neg.add (contDiff_fst.mul contDiff_snd.fst)))
      have hcomp : (fun p : TauCeti.Nil ↦ p⁻¹) = φ.symm ∘ ι ∘ φ := by
        funext p
        apply TauCeti.Nil.ext <;> simp [ι, φ]
      rw [hcomp]
      exact (φ.symm.contMDiff.of_le (by simp)).comp
        (hι.contMDiff.comp (φ.contMDiff.of_le (by simp))) }

attribute [local instance] nilLieGroup

/-- Canonical linear-topological coordinate identification
`GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil ≃L[ℝ] ℝ × ℝ × ℝ` induced at the identity by the
global diffeomorphism `TauCeti.Nil.toProdDiffeomorph`. -/
def nilAlgCoord : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil ≃L[ℝ] ℝ × ℝ × ℝ :=
  TauCeti.Nil.toProdDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (1 : TauCeti.Nil)

private lemma nilAlgCoord_apply (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) :
    nilAlgCoord v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProdDiffeomorph 1 v :=
  DFunLike.congr_fun
    (TauCeti.Nil.toProdDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)
      (x := (1 : TauCeti.Nil))) v

private lemma nil_toProd_one : TauCeti.Nil.toProdDiffeomorph (1 : TauCeti.Nil) = (0, 0, 0) := by
  ext <;> simp

/-- Embedding of the paper's Heisenberg coordinates `(x₁, x₂, x₃)` (with central coordinate `x₁`)
into `TauCeti.Nil` (`Nil.mk x₂ x₃ x₁`). -/
def nilOfPaper (x₁ x₂ x₃ : ℝ) : TauCeti.Nil :=
  TauCeti.Nil.mk x₂ x₃ x₁

/-- Extraction of the paper's Heisenberg coordinates `(x₁, x₂, x₃)` from `TauCeti.Nil`. -/
def paperOfNil (p : TauCeti.Nil) : ℝ × ℝ × ℝ :=
  (p.z, p.x, p.y)

/-- Paper coordinate reordering `(v_z, v_x, v_y)` of a `TauCeti.Nil` tangent vector. -/
def paperOfTangent (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2.2, v.1, v.2.1)

/-- Inverse coordinate reordering `(w₂, w₃, w₁)` from paper coordinates to `TauCeti.Nil`
tangent coordinates. -/
def tangentOfPaper (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.2.1, w.2.2, w.1)

@[simp]
theorem paperOfNil_nilOfPaper (x₁ x₂ x₃ : ℝ) :
    paperOfNil (nilOfPaper x₁ x₂ x₃) = (x₁, x₂, x₃) := by
  simp [paperOfNil, nilOfPaper]

@[simp]
theorem nilOfPaper_paperOfNil (p : TauCeti.Nil) :
    nilOfPaper (paperOfNil p).1 (paperOfNil p).2.1 (paperOfNil p).2.2 = p :=
  TauCeti.Nil.mk_x_y_z p

@[simp]
theorem nilOfPaper_zero : nilOfPaper 0 0 0 = 1 := by
  apply TauCeti.Nil.ext <;> simp [nilOfPaper]

@[simp]
theorem paperOfTangent_tangentOfPaper (w : ℝ × ℝ × ℝ) :
    paperOfTangent (tangentOfPaper w) = w := rfl

@[simp]
theorem tangentOfPaper_paperOfTangent (v : ℝ × ℝ × ℝ) :
    tangentOfPaper (paperOfTangent v) = v := rfl

/-- The group law on `TauCeti.Nil` in `(x₁, x₂, x₃)` coordinates matches `main.tex` line 970:
`(x₁, x₂, x₃) * (y₁, y₂, y₃) = (x₁ + y₁ + x₂ y₃, x₂ + y₂, x₃ + y₃)`. -/
theorem paperOfNil_mul (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    paperOfNil (nilOfPaper x₁ x₂ x₃ * nilOfPaper y₁ y₂ y₃) =
      (x₁ + y₁ + x₂ * y₃, x₂ + y₂, x₃ + y₃) := by
  simp [paperOfNil, nilOfPaper, add_assoc]

/-- The matrix realization of `nilOfPaper x₁ x₂ x₃` via `TauCeti.Nil.toHeisenberg` and
`TauCeti.HeisenbergGroup.toMatrix` matches `main.tex` lines 962–966. -/
theorem toMatrix_toHeisenberg_nilOfPaper (x₁ x₂ x₃ : ℝ) :
    TauCeti.HeisenbergGroup.toMatrix (TauCeti.Nil.toHeisenberg (nilOfPaper x₁ x₂ x₃)) =
      mat3 1 x₂ x₁ 0 1 x₃ 0 0 1 := by
  rw [TauCeti.HeisenbergGroup.toMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat3, nilOfPaper]

private lemma nilAlgCoord_mfderiv_symm_eq (y : ℝ × ℝ × ℝ)
    (hy : y = TauCeti.Nil.toProdDiffeomorph (1 : TauCeti.Nil))
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y) :
    nilAlgCoord
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
          TauCeti.Nil.toProdDiffeomorph.symm y w) = w := by
  subst hy
  exact (nilAlgCoord_apply _).trans
    (TauCeti.Nil.toProdDiffeomorph.mfderiv_apply_mfderiv_symm_apply (by simp) 1 w)

private lemma nilAlgCoord_mfderiv_conj_at_one (f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
    (hf0 : f (0, 0, 0) = (0, 0, 0))
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) :
    nilAlgCoord (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun q : TauCeti.Nil ↦
          TauCeti.Nil.toProdDiffeomorph.symm (f (TauCeti.Nil.toProdDiffeomorph q))) 1 v) =
      fderiv ℝ f (0, 0, 0) (nilAlgCoord v) := by
  let Φ := TauCeti.Nil.toProdDiffeomorph
  have h1 : Φ 1 = (0, 0, 0) := nil_toProd_one
  have hcomp := Φ.symm.mfderiv_diffeomorph_comp (K := 𝓘(ℝ, ℝ × ℝ × ℝ)) (by simp) (f ∘ Φ) 1
  have hcomp2 := Φ.mfderiv_comp_diffeomorph (K := 𝓘(ℝ, ℝ × ℝ × ℝ)) (by simp) f 1
  change nilAlgCoord (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
    ((Φ.symm : ℝ × ℝ × ℝ → TauCeti.Nil) ∘ (f ∘ Φ)) 1 v) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, hcomp2, ContinuousLinearMap.comp_apply]
  have hpt : (f ∘ Φ) 1 = Φ 1 := by
    change f (Φ 1) = Φ 1
    rw [h1, hf0]
  refine (nilAlgCoord_mfderiv_symm_eq ((f ∘ Φ) 1) hpt _).trans ?_
  rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, h1]
  exact congrArg (fderiv ℝ f (0, 0, 0)) (nilAlgCoord_apply v).symm

/-- Explicit tangent adjoint `Ad(g)(Z)` on `TauCeti.Nil` (`main.tex` lines 973–981). -/
theorem nil_tangentAd (g : TauCeti.Nil) (Z : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) :
    let _ : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := nilLieGroup
    let c := nilAlgCoord Z
    nilAlgCoord (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g Z) =
      (c.1, c.2.1, c.2.2 + g.x * c.2.1 - g.y * c.1) := by
  intro _ c
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1, v.2.1, v.2.2 + g.x * v.2.1 - g.y * v.1)
      map_add' := fun a b ↦ by ext <;> simp; ring
      map_smul' := fun c a ↦ by ext <;> simp; ring }
  have hfun :
      (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := 1) g :
          TauCeti.Nil → TauCeti.Nil) =
        fun q ↦ TauCeti.Nil.toProdDiffeomorph.symm (L (TauCeti.Nil.toProdDiffeomorph q)) := by
    funext q
    apply TauCeti.Nil.ext <;> simp [L, TauCeti.Lie.conjDiffeomorph_apply]; ring
  have hL0 : L (0, 0, 0) = (0, 0, 0) := by simp [L]
  rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  change nilAlgCoord (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := 1) g) 1 Z) = _
  rw [hfun, nilAlgCoord_mfderiv_conj_at_one L hL0 Z, L.fderiv]
  rfl

/-- Left-invariant and right-invariant Lie brackets on `TauCeti.Nil` (`main.tex` lines 973–981):
in `(x₁, x₂, x₃)` coordinates, `[X, Y] = (X₂ Y₃ - X₃ Y₂, 0, 0)`. -/
theorem nil_lie_bracket (X Y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) :
    let _ : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := nilLieGroup
    let cx := nilAlgCoord X
    let cy := nilAlgCoord Y
    nilAlgCoord ⁅X, Y⁆ = (0, 0, cx.1 * cy.2.1 - cx.2.1 * cy.1) ∧
      paperOfTangent (nilAlgCoord ⁅X, Y⁆) =
        ((paperOfTangent cx).2.1 * (paperOfTangent cy).2.2 -
          (paperOfTangent cx).2.2 * (paperOfTangent cy).2.1, 0, 0) := by
  intro _ cx cy
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun v ↦ (cy.1, cy.2.1, cy.2.2 + v.1 * cy.2.1 - v.2.1 * cy.1)
  let LcoordLM : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun v ↦ nilAlgCoord (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil)
      map_add' := fun a b ↦ nilAlgCoord.map_add a b
      map_smul' := fun c a ↦ nilAlgCoord.map_smul c a }
  let Lcoord : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := LinearMap.toContinuousLinearMap LcoordLM
  let tanY : TauCeti.Nil → ℝ × ℝ × ℝ :=
    fun g ↦ show ℝ × ℝ × ℝ from TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g Y
  have had_eq : Lcoord ∘ tanY = ψ ∘ (TauCeti.Nil.toProdDiffeomorph : TauCeti.Nil → ℝ × ℝ × ℝ) := by
    funext q
    change nilAlgCoord (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) q Y) = _
    rw [nil_tangentAd]
    simp [ψ, cy]
  let Lψ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun v ↦ (0, 0, v.1 * cy.2.1 - v.2.1 * cy.1)
      map_add' := fun a b ↦ by ext <;> simp; ring
      map_smul' := fun c a ↦ by ext <;> simp; ring }
  have hψ_deriv : HasFDerivAt ψ Lψ (0, 0, 0) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0, 0, 0))).mul_const cy.2.1
    have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).comp (0, 0, 0)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0, 0, 0)))).mul_const cy.1
    have h3 := ((hasFDerivAt_const cy.2.2 (0, 0, 0)).add h1).sub h2
    refine ((hasFDerivAt_const cy.1 (0, 0, 0)).prodMk
      ((hasFDerivAt_const cy.2.1 (0, 0, 0)).prodMk h3)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [Lψ]
    ring
  have hleft : nilAlgCoord ⁅X, Y⁆ = (0, 0, cx.1 * cy.2.1 - cx.2.1 * cy.1) := by
    have hmv := TauCeti.Lie.mvfderiv_tangentAd_apply_one (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) X Y
    have htan_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) tanY 1 :=
      ((TauCeti.Lie.contMDiff_tangentAd_apply_const (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (G := TauCeti.Nil) (show ℝ × ℝ × ℝ from Y)).mdifferentiable (by simp)) 1
    have hclm := Lcoord.mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) htan_diff X
    have hadj_eq :
        nilAlgCoord ⁅X, Y⁆ = mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Lcoord ∘ tanY) 1 X := by
      rw [hclm, hmv]
      rfl
    have h1 : (TauCeti.Nil.toProdDiffeomorph : TauCeti.Nil → ℝ × ℝ × ℝ) 1 = (0, 0, 0) :=
      nil_toProd_one
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (g := (TauCeti.Nil.toProdDiffeomorph : TauCeti.Nil → ℝ × ℝ × ℝ))
      (φ := ψ) (x := (1 : TauCeti.Nil))
      (h1 ▸ hψ_deriv.differentiableAt)
      ((TauCeti.Nil.toProdDiffeomorph.contMDiff.mdifferentiable (by simp)) 1) X
    rw [hadj_eq, had_eq, hcomp, h1, hψ_deriv.fderiv, mvfderiv_apply_eq_mfderiv_apply]
    rw [← nilAlgCoord_apply]
    rfl
  refine ⟨hleft, ?_⟩
  rw [hleft]
  ext <;> simp [paperOfTangent, cx, cy]

/-- The right-translation formula printed in `main.tex` line 1004, which misprints the second
coordinate as `x₂ + y₃` instead of `x₂ + y₂`. -/
def paperPrintedNilRightTrans (y x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 + y.1 + x.2.1 * y.2.2, x.2.1 + y.2.2, x.2.2 + y.2.2)

/-- **Erratum (`main.tex` line 1004)**: `paperPrintedNilRightTrans` sends `(0, 0, 0) * (0, 1, 0)`
to `(0, 0, 0) ≠ (0, 1, 0)`, disagreeing with right translation on `ℍ`. -/
theorem erratum_nil_right_translation :
    ∃ x y : ℝ × ℝ × ℝ,
      paperOfNil (nilOfPaper x.1 x.2.1 x.2.2 * nilOfPaper y.1 y.2.1 y.2.2) ≠
        paperPrintedNilRightTrans y x := by
  refine ⟨(0, 0, 0), (0, 1, 0), ?_⟩
  intro heq
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
  simp [paperPrintedNilRightTrans] at h2

/-- True Jacobian of right translation `x ↦ x * y` in paper coordinates
(`main.tex` lines 1008–1012). -/
theorem fderiv_nil_rightTrans_paper (y x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ × ℝ ↦
        paperOfNil (nilOfPaper z.1 z.2.1 z.2.2 * nilOfPaper y.1 y.2.1 y.2.2)) x v =
      (v.1 + y.2.2 * v.2.1, v.2.1, v.2.2) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun w ↦ (w.1 + y.2.2 * w.2.1, w.2.1, w.2.2)
      map_add' := fun a b ↦ by ext <;> simp; ring
      map_smul' := fun c a ↦ by ext <;> simp; ring }
  have hfn : (fun z : ℝ × ℝ × ℝ ↦
        paperOfNil (nilOfPaper z.1 z.2.1 z.2.2 * nilOfPaper y.1 y.2.1 y.2.2)) =
      fun z ↦ y + L z := by
    funext z
    rw [paperOfNil_mul]
    ext <;> simp [L] <;> ring
  rw [hfn]
  have hd : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ y + L z) L x := L.hasFDerivAt.const_add y
  rw [hd.fderiv]
  rfl

/-- Group automorphism `f₀(x₁, x₂, x₃) = (x₁ + x₂ + x₂² / 2, x₂, x₂ + x₃)` of `TauCeti.Nil`
(`main.tex` line 991). -/
def nilAut : TauCeti.Nil ≃* TauCeti.Nil where
  toFun p := TauCeti.Nil.mk p.x (p.x + p.y) (p.z + p.x + p.x ^ 2 / 2)
  invFun p := TauCeti.Nil.mk p.x (p.y - p.x) (p.z - p.x - p.x ^ 2 / 2)
  left_inv p := by ext <;> simp; ring
  right_inv p := by ext <;> simp; ring
  map_mul' p q := by ext <;> simp <;> ring

@[simp]
theorem nilAut_paper (x₁ x₂ x₃ : ℝ) :
    paperOfNil (nilAut (nilOfPaper x₁ x₂ x₃)) = (x₁ + x₂ + x₂ ^ 2 / 2, x₂, x₂ + x₃) := by
  simp [paperOfNil, nilOfPaper, nilAut]

theorem continuous_nilAut : Continuous nilAut := by
  let φ := TauCeti.Nil.toProdDiffeomorph
  have hcomp : (nilAut : TauCeti.Nil → TauCeti.Nil) =
      fun p ↦ φ.symm ((fun q : ℝ × ℝ × ℝ ↦ (q.1, q.1 + q.2.1, q.2.2 + q.1 + q.1 ^ 2 / 2))
        (φ p)) := by
    funext q
    apply TauCeti.Nil.ext <;> simp [nilAut, φ]
  rw [hcomp]
  have hcont :
      Continuous (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.1 + q.2.1, q.2.2 + q.1 + q.1 ^ 2 / 2)) :=
    continuous_fst.prodMk ((continuous_fst.add continuous_snd.fst).prodMk
      ((continuous_snd.snd.add continuous_fst).add
        ((continuous_fst.pow 2).div_const 2)))
  exact φ.symm.continuous.comp (hcont.comp φ.continuous)

theorem continuous_nilAut_symm : Continuous nilAut.symm := by
  let φ := TauCeti.Nil.toProdDiffeomorph
  have hcomp : (nilAut.symm : TauCeti.Nil → TauCeti.Nil) =
      fun p ↦ φ.symm ((fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1 - q.1, q.2.2 - q.1 - q.1 ^ 2 / 2))
        (φ p)) := by
    funext p
    apply TauCeti.Nil.ext <;> simp [nilAut, φ]
  rw [hcomp]
  have hcont :
      Continuous (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1 - q.1, q.2.2 - q.1 - q.1 ^ 2 / 2)) :=
    continuous_fst.prodMk ((continuous_snd.fst.sub continuous_fst).prodMk
      ((continuous_snd.snd.sub continuous_fst).sub
        ((continuous_fst.pow 2).div_const 2)))
  exact φ.symm.continuous.comp (hcont.comp φ.continuous)

/-- Infinitesimal differential of `f₀` at `1`: in `(x₁, x₂, x₃)` paper coordinates,
`d(f₀)₁ (v₁, v₂, v₃) = (v₁ + v₂, v₂, v₂ + v₃)` (`main.tex` line 1048). -/
theorem groupLieAlgebraMap_nilAut (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) :
    let c := nilAlgCoord v
    nilAlgCoord
        (nilAut.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) v) =
      (c.1, c.1 + c.2.1, c.2.2 + c.1) := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun q ↦ (q.1, q.1 + q.2.1, q.2.2 + q.1 + q.1 ^ 2 / 2)
  have hfun : (nilAut : TauCeti.Nil → TauCeti.Nil) =
      fun q ↦ TauCeti.Nil.toProdDiffeomorph.symm (f (TauCeti.Nil.toProdDiffeomorph q)) := by
    funext q
    apply TauCeti.Nil.ext <;> simp [f, nilAut]
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun z ↦ (z.1, z.1 + z.2.1, z.2.2 + z.1)
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun c a ↦ by ext <;> simp <;> ring }
  have hf_deriv : HasFDerivAt f L (0, 0, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (0, 0, 0) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (0, 0, 0) :=
      hasFDerivAt_fst.comp (0, 0, 0) hasFDerivAt_snd
    have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (0, 0, 0) :=
      hasFDerivAt_snd.comp (0, 0, 0) hasFDerivAt_snd
    have hsq : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 / 2) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
        (0, 0, 0) := by
      have hp := ((hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.comp (0, 0, 0) h1).mul_const (2⁻¹ : ℝ)
      have hfn : (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 / 2) = fun q ↦ q.1 ^ 2 * (2⁻¹ : ℝ) := by
        funext q; simp [div_eq_mul_inv]
      rw [hfn]
      refine hp.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      simp
    refine (h1.prodMk ((h1.add h2).prodMk ((h3.add h1).add hsq))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp [L]
  have hf0 : f (0, 0, 0) = (0, 0, 0) := by simp [f]
  rw [MonoidHom.groupLieAlgebraMap_apply]
  change nilAlgCoord (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (nilAut : TauCeti.Nil → TauCeti.Nil) 1 v) = _
  rw [hfun, nilAlgCoord_mfderiv_conj_at_one f hf0 v, hf_deriv.fderiv]
  rfl

/-- Iterated powers `(d(f₀)₁)^n` in `(x₁, x₂, x₃)` paper coordinates match
`[[1, n, 0], [0, 1, 0], [0, n, 1]]` (`main.tex` lines 1048–1053). -/
theorem groupLieAlgebraMap_nilAut_pow (n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) :
    let T := (nilAut.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, ℝ × ℝ × ℝ)).toLinearMap
    let p := paperOfTangent (nilAlgCoord ((T ^ n) v))
    let q := paperOfTangent (nilAlgCoord v)
    (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ) =
      Matrix.mulVec (mat3 1 (n : ℝ) 0 0 1 0 0 (n : ℝ) 1) ![q.1, q.2.1, q.2.2] := by
  intro T
  have hiter : ∀ k : ℕ, nilAlgCoord ((T ^ k) v) =
      ((nilAlgCoord v).1, (nilAlgCoord v).2.1 + (k : ℝ) * (nilAlgCoord v).1,
        (nilAlgCoord v).2.2 + (k : ℝ) * (nilAlgCoord v).1) := by
    intro k
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ((T ^ k) v)) = _
      rw [groupLieAlgebraMap_nilAut, ih]
      push_cast
      ext <;> simp <;> ring
  have hk := hiter n
  dsimp only
  rw [hk]
  ext i
  fin_cases i <;>
    simp [paperOfTangent, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mat3]; ring

/-- Control curve `F(u) = (-u / 2 - u² / 3, u, u / 2)` on `ℍ` (`main.tex` line 995). -/
def F_nil (u : ℝ) : TauCeti.Nil :=
  nilOfPaper (-u / 2 - u ^ 2 / 3) u (u / 2)

theorem F_nil_zero : F_nil 0 = 1 := by
  apply TauCeti.Nil.ext <;> simp [F_nil, nilOfPaper]

/-- Inverse curve `F(u)⁻¹ = (u / 2 + 5 u² / 6, -u, -u / 2)` (`main.tex` line 1017). -/
theorem F_nil_inv (u : ℝ) :
    paperOfNil (F_nil u)⁻¹ = (u / 2 + 5 * u ^ 2 / 6, -u, -u / 2) := by
  ext <;> simp [F_nil, nilOfPaper, paperOfNil] <;> ring

/-- Discrete-time linear step map on `ℍ` in paper coordinates (`main.tex` line 985). -/
theorem linearStep_F_nil_paper (u x₁ x₂ x₃ : ℝ) :
    paperOfNil (linearStep F_nil nilAut u (nilOfPaper x₁ x₂ x₃)) =
      (x₁ + x₂ + x₂ ^ 2 / 2 + u * x₂ + u * x₃ - u / 2 - u ^ 2 / 3,
        x₂ + u, x₂ + x₃ + u / 2) := by
  ext <;> simp [linearStep_apply, F_nil, paperOfNil, nilOfPaper, nilAut] <;> ring

theorem contMDiff_F_nil : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F_nil := by
  have hcomp : F_nil = TauCeti.Nil.toProdDiffeomorph.symm ∘
      fun u : ℝ ↦ (u, u / 2, -u / 2 - u ^ 2 / 3) := by
    funext u
    apply TauCeti.Nil.ext <;> simp [F_nil, nilOfPaper]
  rw [hcomp]
  exact (TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.of_le (m := ∞) (by simp)).comp
    ((contDiff_id.prodMk ((contDiff_id.div_const 2).prodMk
      ((contDiff_id.neg.div_const 2).sub ((contDiff_id.pow 2).div_const 3)))).contMDiff)

/-- Right-invariant derivative formula `d̂ F_u(X) = X (-1 / 2 - 7 u / 6, 1, 1 / 2)` in paper
coordinates (`main.tex` lines 1031–1034). -/
theorem addHatDeriv_F_nil (u X : ℝ) :
    nilAlgCoord (addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u X) =
        (X, 1 / 2 * X, (-1 / 2 - 7 * u / 6) * X) ∧
      paperOfTangent (nilAlgCoord (addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u X)) =
        ((-1 / 2 - 7 * u / 6) * X, X, 1 / 2 * X) := by
  let _ : ContMDiffMul 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil :=
    ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let cF : ℝ → ℝ × ℝ × ℝ := fun w ↦ (w, w / 2, -w / 2 - w ^ 2 / 3)
  let gR : ℝ → ℝ × ℝ × ℝ := fun w ↦
    let q := cF w
    (q.1 - u, q.2.1 - u / 2, q.2.2 + (u / 2 + 5 * u ^ 2 / 6) + q.1 * (-u / 2))
  have hcomp : (fun w : ℝ ↦ F_nil w * (F_nil u)⁻¹) =
      TauCeti.Nil.toProdDiffeomorph.symm ∘ gR := by
    funext w
    apply TauCeti.Nil.ext <;> simp [gR, cF, F_nil, nilOfPaper] <;> ring
  have hgR_deriv : HasFDerivAt gR
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1, 1 / 2, -1 / 2 - 7 * u / 6)) u := by
    have h1 : HasFDerivAt (fun w : ℝ ↦ w - u) (1 : ℝ →L[ℝ] ℝ) u :=
      (hasFDerivAt_id u).sub_const u
    have h2 : HasFDerivAt (fun w : ℝ ↦ w / 2 - u / 2) ((1 / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) u := by
      have hd := (((hasDerivAt_id u).div_const 2).sub_const (u / 2)).hasFDerivAt
      refine hd.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro t
      simp [div_eq_mul_inv, mul_comm]
    have h3 : HasFDerivAt
        (fun w : ℝ ↦ (-w / 2 - w ^ 2 / 3) + (u / 2 + 5 * u ^ 2 / 6) + w * (-u / 2))
        ((-1 / 2 - 7 * u / 6 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) u := by
      have ha : HasFDerivAt (fun w : ℝ ↦ -w / 2) ((-1 / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) u := by
        have hd := ((hasDerivAt_id u).neg.div_const 2).hasFDerivAt
        refine hd.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro t
        simp [div_eq_mul_inv, mul_comm]
      have hb : HasFDerivAt (fun w : ℝ ↦ w ^ 2 / 3) ((2 * u / 3 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) u := by
        have hp := ((hasDerivAt_pow 2 u).div_const 3).hasFDerivAt
        refine hp.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro t
        simp
        ring
      have hc : HasFDerivAt (fun w : ℝ ↦ w * (-u / 2))
          ((-u / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) u := by
        have hm := (hasFDerivAt_id (𝕜 := ℝ) u).mul_const (-u / 2)
        refine hm.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro t
        simp [mul_comm]
      refine (((ha.sub hb).add_const (u / 2 + 5 * u ^ 2 / 6)).add hc).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro t
      simp
      ring
    refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro t
    ext <;> simp <;> ring
  have hF_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u :=
    (contMDiff_F_nil.mdifferentiable (by simp)) u
  have hR_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (· * (F_nil u)⁻¹) (F_nil u) :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := 1)
      (a := (F_nil u)⁻¹)).mdifferentiable one_ne_zero) (F_nil u)
  have hmain : nilAlgCoord (addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u X) =
      (X, 1 / 2 * X, (-1 / 2 - 7 * u / 6) * X) := by
    let X' : TangentSpace 𝓘(ℝ, ℝ) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm X
    have hX' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) u X' : ℝ) = X :=
      NormedSpace.fromTangentSpace_symm_apply u X
    rw [addHatDeriv_apply]
    have hc := (mfderiv_comp_apply u hR_diff hF_diff X').symm
    change nilAlgCoord (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (· * (F_nil u)⁻¹) (F_nil u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u X')) = _
    rw [hc]
    have hcomp' : ((fun x ↦ x * (F_nil u)⁻¹) ∘ F_nil) =
        TauCeti.Nil.toProdDiffeomorph.symm ∘ gR := hcomp
    rw [hcomp']
    have hc2 := mfderiv_comp_apply u
      ((TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.mdifferentiable (by simp)) (gR u))
      hgR_deriv.differentiableAt.mdifferentiableAt X'
    rw [hc2]
    have hgRu : gR u = TauCeti.Nil.toProdDiffeomorph (1 : TauCeti.Nil) := by
      have h1 : (TauCeti.Nil.toProdDiffeomorph (1 : TauCeti.Nil)) = (0, 0, 0) := nil_toProd_one
      rw [h1]
      ext <;> simp [gR, cF]; ring
    refine (nilAlgCoord_mfderiv_symm_eq (gR u) hgRu _).trans ?_
    rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, hgR_deriv.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hX']
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (1, 1 / 2, -1 / 2 - 7 * u / 6)) X = _
    simp [mul_comm]
  refine ⟨hmain, ?_⟩
  rw [hmain]
  ext <;> simp [paperOfTangent]

/-- For every `U` containing `0` and at least one nonzero point, `W = controlDerivSpan F_nil U`
has dimension `2` (`main.tex` line 1045). -/
theorem finrank_controlDerivSpan_F_nil {U : Set ℝ} (h0 : (0 : ℝ) ∈ U)
    {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hne : u₀ ≠ 0) :
    Module.finrank ℝ (controlDerivSpan 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil U) = 2 := by
  let W := controlDerivSpan 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil U
  let b₁ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := nilAlgCoord.symm (1, 1 / 2, -1 / 2)
  let b₂ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := nilAlgCoord.symm (0, 0, 1)
  have hb₁ : b₁ ∈ W := by
    have hm := mem_controlDerivSpan_of_mem 𝓘(ℝ, ℝ × ℝ × ℝ) (F := F_nil) h0 1
    have hEq : addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil 0 1 = b₁ := by
      apply nilAlgCoord.injective
      simp only [b₁, ContinuousLinearEquiv.apply_symm_apply]
      rw [(addHatDeriv_F_nil 0 1).1]
      norm_num
    rwa [hEq] at hm
  have hu₀_mem : addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u₀ 1 ∈ W :=
    mem_controlDerivSpan_of_mem 𝓘(ℝ, ℝ × ℝ × ℝ) (F := F_nil) hu₀ 1
  have hdiff : nilAlgCoord.symm (0, 0, -7 * u₀ / 6) ∈ W := by
    have hs := W.sub_mem hu₀_mem hb₁
    have hEq :
        addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u₀ 1 - b₁ =
          nilAlgCoord.symm (0, 0, -7 * u₀ / 6) := by
      apply nilAlgCoord.injective
      simp only [map_sub, b₁, ContinuousLinearEquiv.apply_symm_apply, (addHatDeriv_F_nil u₀ 1).1]
      ext <;> simp; ring
    exact hEq ▸ hs
  have hcne : -7 * u₀ / 6 ≠ 0 := by
    have h7 : (-7 : ℝ) ≠ 0 := by norm_num
    exact div_ne_zero (mul_ne_zero h7 hne) (by norm_num)
  have hb₂ : b₂ ∈ W := by
    have hs := W.smul_mem (-7 * u₀ / 6)⁻¹ hdiff
    have hEq : (-7 * u₀ / 6)⁻¹ • nilAlgCoord.symm (0, 0, -7 * u₀ / 6) = b₂ := by
      apply nilAlgCoord.injective
      simp only [map_smul, b₂, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simpa [smul_eq_mul] using inv_mul_cancel₀ hcne
    exact hEq ▸ hs
  have hW_eq : W = Submodule.span ℝ {b₁, b₂} := by
    apply le_antisymm
    · dsimp only [W]
      rw [controlDerivSpan_eq_span, Submodule.span_le]
      rintro _ ⟨x, _, y, rfl⟩
      have heq : addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil x y =
          y • b₁ + ((-7 * x / 6) * y) • b₂ := by
        apply nilAlgCoord.injective
        simp only [map_add, map_smul, b₁, b₂, ContinuousLinearEquiv.apply_symm_apply,
          (addHatDeriv_F_nil x y).1]
        ext <;> simp <;> ring
      rw [heq]
      exact (Submodule.span ℝ {b₁, b₂}).add_mem
        ((Submodule.span ℝ {b₁, b₂}).smul_mem y (Submodule.subset_span (by simp)))
        ((Submodule.span ℝ {b₁, b₂}).smul_mem ((-7 * x / 6) * y)
          (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      exacts [hb₁, hb₂]
  have hind : LinearIndependent ℝ ![b₁, b₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' := congrArg nilAlgCoord hc
    simp only [map_add, map_smul, map_zero, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, b₁, b₂,
      ContinuousLinearEquiv.apply_symm_apply] at hc'
    have h0 := congrArg Prod.fst hc'
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hc'
    dsimp at h0 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hspan_eq : Submodule.span ℝ {b₁, b₂} = Submodule.span ℝ (Set.range ![b₁, b₂]) := by
    congr 1
    ext z
    simp
    tauto
  dsimp only [W] at hW_eq
  rw [hW_eq, hspan_eq, finrank_span_eq_card hind, Fintype.card_fin]

/-- The accessibility Lie subalgebra of the `ℍ` system equals `𝔤` whenever `0 ∈ U` and `U`
contains a nonzero point (`main.tex` line 1067). -/
theorem accessibilitySubalgebra_F_nil_eq_top {U : Set ℝ} (h0 : (0 : ℝ) ∈ U)
    {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hne : u₀ ≠ 0) :
    let _ : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := nilLieGroup
    accessibilitySubalgebra 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut U = ⊤ := by
  let _ : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := nilLieGroup
  let Vsub := controlAdSpan 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut U
  let T := (nilAut.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ℝ × ℝ × ℝ)
    𝓘(ℝ, ℝ × ℝ × ℝ)).toLinearMap
  let b₁ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := nilAlgCoord.symm (1, 1 / 2, -1 / 2)
  let e_x : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := nilAlgCoord.symm (1, 0, 0)
  let e_y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := nilAlgCoord.symm (0, 1, 0)
  let e_z : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := nilAlgCoord.symm (0, 0, 1)
  have hb₁ : b₁ ∈ Vsub := by
    have hm := mem_controlDerivSpan_of_mem 𝓘(ℝ, ℝ × ℝ × ℝ) (F := F_nil) h0 1
    have h1 : addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil 0 1 = b₁ := by
      apply nilAlgCoord.injective
      simp only [b₁, ContinuousLinearEquiv.apply_symm_apply, (addHatDeriv_F_nil 0 1).1]
      norm_num
    rw [← h1]
    exact le_smallestInvariantSubspace _ _ hm
  have hdiff : nilAlgCoord.symm (0, 0, -7 * u₀ / 6) ∈ Vsub := by
    have hu := le_smallestInvariantSubspace T _
      (mem_controlDerivSpan_of_mem 𝓘(ℝ, ℝ × ℝ × ℝ) (F := F_nil) hu₀ 1)
    have hs := Vsub.sub_mem hu hb₁
    have hEq :
        addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil u₀ 1 - b₁ =
          nilAlgCoord.symm (0, 0, -7 * u₀ / 6) := by
      apply nilAlgCoord.injective
      simp only [map_sub, b₁, ContinuousLinearEquiv.apply_symm_apply, (addHatDeriv_F_nil u₀ 1).1]
      ext <;> simp; ring
    exact hEq ▸ hs
  have hcne : -7 * u₀ / 6 ≠ 0 := by
    have h7 : (-7 : ℝ) ≠ 0 := by norm_num
    exact div_ne_zero (mul_ne_zero h7 hne) (by norm_num)
  have he_z : e_z ∈ Vsub := by
    have hs := Vsub.smul_mem (-7 * u₀ / 6)⁻¹ hdiff
    have hEq : (-7 * u₀ / 6)⁻¹ • nilAlgCoord.symm (0, 0, -7 * u₀ / 6) = e_z := by
      apply nilAlgCoord.injective
      simp only [map_smul, e_z, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simpa [smul_eq_mul] using inv_mul_cancel₀ hcne
    exact hEq ▸ hs
  have hTb₁ : T b₁ ∈ Vsub :=
    map_smallestInvariantSubspace_le _ _ ⟨_, hb₁, rfl⟩
  have he_y : e_y ∈ Vsub := by
    have hsub := Vsub.sub_mem hTb₁ hb₁
    have heq : T b₁ - b₁ = nilAlgCoord.symm (0, 1, 1) := by
      apply nilAlgCoord.injective
      simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply]
      change nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) b₁) - nilAlgCoord b₁ = (0, 1, 1)
      rw [groupLieAlgebraMap_nilAut]
      simp only [b₁, ContinuousLinearEquiv.apply_symm_apply]
      ext <;> norm_num
    rw [heq] at hsub
    have hsub2 := Vsub.sub_mem hsub he_z
    have heq2 : nilAlgCoord.symm (0, 1, 1) - e_z = e_y := by
      apply nilAlgCoord.injective
      simp only [map_sub, e_z, e_y, ContinuousLinearEquiv.apply_symm_apply]
      ext <;> norm_num
    exact heq2 ▸ hsub2
  have he_x : e_x ∈ Vsub := by
    have h1 := Vsub.sub_mem hb₁ (Vsub.smul_mem (1 / 2 : ℝ) he_y)
    have h2 := Vsub.sub_mem h1 (Vsub.smul_mem (-1 / 2 : ℝ) he_z)
    have heq : b₁ - (1 / 2 : ℝ) • e_y - (-1 / 2 : ℝ) • e_z = e_x := by
      apply nilAlgCoord.injective
      simp only [map_sub, map_smul, b₁, e_x, e_y, e_z, ContinuousLinearEquiv.apply_symm_apply]
      ext <;> norm_num
    exact heq ▸ h2
  have hV : Vsub = ⊤ := by
    rw [eq_top_iff]
    rintro v _
    have habc : v =
        (nilAlgCoord v).1 • e_x + (nilAlgCoord v).2.1 • e_y + (nilAlgCoord v).2.2 • e_z := by
      apply nilAlgCoord.injective
      simp only [map_add, map_smul, e_x, e_y, e_z, ContinuousLinearEquiv.apply_symm_apply]
      ext <;> simp
    rw [habc]
    exact Vsub.add_mem
      (Vsub.add_mem (Vsub.smul_mem _ he_x) (Vsub.smul_mem _ he_y))
      (Vsub.smul_mem _ he_z)
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule]
  apply top_le_iff.mp
  rw [← hV]
  exact LieSubalgebra.subset_lieSpan

/-- Accessibility of the `ℍ` system on every neighborhood `U` of `0` (`main.tex` line 1067). -/
theorem isAccessible_F_nil {U : Set ℝ} (h0 : (0 : ℝ) ∈ interior U) :
    IsAccessible (linearStep F_nil nilAut) U := by
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let B := Metric.ball (0 : ℝ) r
  have h0B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr
  have hr2B : r / 2 ∈ B := by
    simp [B, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  have htop := accessibilitySubalgebra_F_nil_eq_top h0B hr2B (div_ne_zero hr.ne' two_ne_zero)
  have haccB : IsAccessible (linearStep F_nil nilAut) B :=
    (isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut
      continuous_nilAut continuous_nilAut_symm Metric.isOpen_ball
      (convex_ball 0 r).isPreconnected h0B
      (contMDiff_F_nil.of_le (by simp)).contMDiffOn F_nil_zero).mpr htop
  have hBU : B ⊆ U := hrsub.trans interior_subset
  refine ⟨fun g ↦ (haccB.1 g).mono (interior_mono ?_), fun g ↦ (haccB.2 g).mono (interior_mono ?_)⟩
  · refine Set.iUnion₂_mono fun k _ ↦ ?_
    rintro y ⟨u, hu, rfl⟩
    exact ⟨u, fun i ↦ hBU (hu i), rfl⟩
  · refine Set.iUnion₂_mono fun k _ ↦ ?_
    rintro y ⟨u, hu, rfl⟩
    exact ⟨u, fun i ↦ hBU (hu i), rfl⟩

/-- Compact convex specialization `U = [-1, 1]` of accessibility on `ℍ`
via `Theorem \ref{howToApplyToCompact}` (`main.tex` line 1067). -/
theorem isAccessible_F_nil_Icc :
    IsAccessible (linearStep F_nil nilAut) (Set.Icc (-1 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ interior (Set.Icc (-1 : ℝ) 1) := by
    rw [interior_Icc]
    norm_num
  have htop := accessibilitySubalgebra_F_nil_eq_top h0
    (u₀ := (1 / 2 : ℝ)) (by rw [interior_Icc]; norm_num) (by norm_num)
  exact (isAccessible_linearStep_iff_of_compact_convex 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut
    continuous_nilAut continuous_nilAut_symm (convex_Icc (-1) 1) h0
    contMDiff_F_nil.continuous.continuousOn
    (contMDiff_F_nil.of_le (by simp)).contMDiffOn F_nil_zero).mpr htop

/-- The `3 × 3` matrix `𝒱 = (T² X₀, T X₀, X₀)` printed in `main.tex` lines 1071–1077. -/
def paperNilVMat : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 (3 / 2) (1 / 2) (-1 / 2) 1 1 1 (5 / 2) (3 / 2) (1 / 2)

/-- The three columns of `paperNilVMat` match `(T² X₀, T X₀, X₀)` in paper coordinates
(`main.tex` lines 1069–1077). -/
theorem nil_kalman_vecs :
    let X₀ := addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil 0 1
    let T := (nilAut.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, ℝ × ℝ × ℝ)).toLinearMap
    let p₀ := paperOfTangent (nilAlgCoord X₀)
    let p₁ := paperOfTangent (nilAlgCoord (T X₀))
    let p₂ := paperOfTangent (nilAlgCoord ((T ^ 2) X₀))
    (fun i : Fin 3 ↦ paperNilVMat i 2) = ![p₀.1, p₀.2.1, p₀.2.2] ∧
      (fun i : Fin 3 ↦ paperNilVMat i 1) = ![p₁.1, p₁.2.1, p₁.2.2] ∧
      (fun i : Fin 3 ↦ paperNilVMat i 0) = ![p₂.1, p₂.2.1, p₂.2.2] := by
  intro X₀ T p₀ p₁ p₂
  have hX₀ : nilAlgCoord X₀ = (1, 1 / 2, -1 / 2) := by
    dsimp only [X₀]
    rw [(addHatDeriv_F_nil 0 1).1]
    norm_num
  have hp₀ : p₀ = (-1 / 2, 1, 1 / 2) := by
    dsimp only [p₀]
    rw [hX₀]
    rfl
  have hT₁ : nilAlgCoord (T X₀) = (1, 3 / 2, 1 / 2) := by
    change nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) X₀) = _
    rw [groupLieAlgebraMap_nilAut, hX₀]
    ext <;> norm_num
  have hp₁ : p₁ = (1 / 2, 1, 3 / 2) := by
    dsimp only [p₁]
    rw [hT₁]
    rfl
  have hT₂ : nilAlgCoord ((T ^ 2) X₀) = (1, 5 / 2, 3 / 2) := by
    rw [pow_two, mul_apply_eq_comp]
    change nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (T X₀)) = _
    rw [groupLieAlgebraMap_nilAut, hT₁]
    ext <;> norm_num
  have hp₂ : p₂ = (3 / 2, 1, 5 / 2) := by
    dsimp only [p₂]
    rw [hT₂]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hp₀]; ext i; fin_cases i <;> simp [paperNilVMat, mat3]
  · rw [hp₁]; ext i; fin_cases i <;> simp [paperNilVMat, mat3]
  · rw [hp₂]; ext i; fin_cases i <;> simp [paperNilVMat, mat3]

/-- **Erratum (`main.tex` lines 1069–1078)**: for the Heisenberg example, the columns of `𝒱`
satisfy `col₀ - 2 • col₁ + col₂ = 0` (all three columns lie in the `d(f₀)₁`-invariant plane
`v₃ = v₁ + v₂`), so `det 𝒱 = 0`, `rank 𝒱 = 2 ≠ 3`, and `¬ SatisfiesAdRank 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil
nilAut`. -/
theorem erratum_nil_adRank :
    paperNilVMat.mulVec ![1, -2, 1] = 0 ∧
      paperNilVMat.det = 0 ∧
      paperNilVMat.rank = 2 ∧
      paperNilVMat.rank ≠ 3 ∧
      ¬ SatisfiesAdRank 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut := by
  have hmul : paperNilVMat.mulVec ![1, -2, 1] = 0 := by
    ext i
    fin_cases i <;> simp [paperNilVMat, mat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hdet : paperNilVMat.det = 0 := by
    rw [Matrix.det_fin_three]
    simp [paperNilVMat, mat3]
    norm_num
  have hrank : paperNilVMat.rank = 2 := by
    let c₀ : Fin 3 → ℝ := fun i ↦ paperNilVMat i 0
    let c₁ : Fin 3 → ℝ := fun i ↦ paperNilVMat i 1
    let c₂ : Fin 3 → ℝ := fun i ↦ paperNilVMat i 2
    have hc_rel : c₀ = (2 : ℝ) • c₁ - c₂ := by
      ext i
      fin_cases i <;> simp [c₀, c₁, c₂, paperNilVMat, mat3] <;> norm_num
    have hle : paperNilVMat.rank ≤ 2 := by
      rw [Matrix.rank]
      have hsub : LinearMap.range paperNilVMat.mulVecLin ≤ Submodule.span ℝ {c₁, c₂} := by
        rintro _ ⟨v, rfl⟩
        have hv : paperNilVMat.mulVecLin v = v 0 • c₀ + v 1 • c₁ + v 2 • c₂ := by
          ext i
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c₀, c₁, c₂]
          ring
        rw [hv, hc_rel]
        have hc₀_mem : (2 : ℝ) • c₁ - c₂ ∈ Submodule.span ℝ {c₁, c₂} :=
          (Submodule.span ℝ {c₁, c₂}).sub_mem
            ((Submodule.span ℝ {c₁, c₂}).smul_mem 2 (Submodule.subset_span (by simp)))
            (Submodule.subset_span (by simp))
        exact (Submodule.span ℝ {c₁, c₂}).add_mem
          ((Submodule.span ℝ {c₁, c₂}).add_mem
            ((Submodule.span ℝ {c₁, c₂}).smul_mem (v 0) hc₀_mem)
            ((Submodule.span ℝ {c₁, c₂}).smul_mem (v 1) (Submodule.subset_span (by simp))))
          ((Submodule.span ℝ {c₁, c₂}).smul_mem (v 2) (Submodule.subset_span (by simp)))
      have hfin := Submodule.finrank_mono hsub
      have hcard : Module.finrank ℝ (Submodule.span ℝ {c₁, c₂}) ≤ 2 := by
        have hsp : Submodule.span ℝ {c₁, c₂} = Submodule.span ℝ (Set.range ![c₁, c₂]) := by
          congr 1; ext z; simp; tauto
        rw [hsp]
        exact (finrank_range_le_card (R := ℝ) ![c₁, c₂]).trans (by simp)
      exact hfin.trans hcard
    have hind : LinearIndependent ℝ ![c₁, c₂] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c₁, c₂, paperNilVMat,
        mat3, Matrix.of_apply] at h0 h1
      have ha0 : a 0 = 0 := by linarith
      have ha1 : a 1 = 0 := by linarith
      fin_cases j <;> assumption
    have hge : 2 ≤ paperNilVMat.rank := by
      rw [Matrix.rank]
      have hsub : Submodule.span ℝ (Set.range ![c₁, c₂]) ≤
          LinearMap.range paperNilVMat.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · refine ⟨![0, 1, 0], ?_⟩
          ext i
          fin_cases i <;>
            simp [c₁, paperNilVMat, mat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · refine ⟨![0, 0, 1], ?_⟩
          ext i
          fin_cases i <;>
            simp [c₂, paperNilVMat, mat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hfin := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hind, Fintype.card_fin] at hfin
    omega
  have hnot : ¬ SatisfiesAdRank 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut := by
    intro had
    let T := (nilAut.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, ℝ × ℝ × ℝ)).toLinearMap
    let φ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ (nilAlgCoord v).1 + (nilAlgCoord v).2.2 - (nilAlgCoord v).2.1
        map_add' := fun a b ↦ by simp; ring
        map_smul' := fun r a ↦ by simp; ring }
    have hS0 : LinearMap.range (addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil 0).toLinearMap ≤
        LinearMap.ker φ := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      dsimp [φ]
      rw [(addHatDeriv_F_nil 0 v).1]
      ring
    have hT : (LinearMap.ker φ).map T ≤ LinearMap.ker φ := by
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hv
      rw [LinearMap.mem_ker]
      dsimp [φ] at hv ⊢
      change (nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) v)).1 +
        (nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
          𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) v)).2.2 -
        (nilAlgCoord (nilAut.toMonoidHom.groupLieAlgebraMap
          𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) v)).2.1 = 0
      rw [groupLieAlgebraMap_nilAut]
      linarith
    have hle := smallestInvariantSubspace_le hS0 hT
    have htop : smallestInvariantSubspace T
        (LinearMap.range (addHatDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil 0).toLinearMap) = ⊤ := had
    rw [htop, top_le_iff] at hle
    have hmem : nilAlgCoord.symm (0, 1, 0) ∈ LinearMap.ker φ := by
      rw [hle]
      trivial
    rw [LinearMap.mem_ker] at hmem
    dsimp [φ] at hmem
    simp at hmem
  exact ⟨hmul, hdet, hrank, by omega, hnot⟩

end HeisenbergExample

end Papers.arxiv_2406_16237
