module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Matrix Schur-Stability Bridges via Stein's Theorem (Sections 2.3–2.4)

This module isolates the `PaperLib.Optimization.Control.DiscreteLyapunov.Stein` proof-only
dependencies needed to expose the matrix-level unit-disk spectrum, Stein/Lyapunov matrix equation,
and $(I - A)$ invertibility characterizations of `Matrix.IsSchurStable` (Sections 2.3–2.4) of
Alberto Bemporad, *"An L-BFGS-B approach for linear and nonlinear system identification under
$\ell_1$ and group-Lasso regularization"* (`arXiv:2403.03827v3`), using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `isSchurStable_iff_forall_mem_spectrum_norm_lt_one_real`.
- `isSchurStable_iff_exists_posDef_stein_real`.
- `isUnit_one_sub_of_isSchurStable`.
-/

public section

open Matrix

namespace Papers.arxiv_2403_03827

/-- Spectral characterization of real matrix Schur stability: every complex eigenvalue of `A` lies
strictly inside the open unit disk. -/
theorem isSchurStable_iff_forall_mem_spectrum_norm_lt_one_real
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A.IsSchurStable ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1 :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one

/-- Stein/Lyapunov characterization of real matrix Schur stability: there exist positive definite
matrices `P, Q` solving `P - Aᵀ * P * A = Q`. -/
theorem isSchurStable_iff_exists_posDef_stein_real
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A.IsSchurStable ↔
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ P - Aᵀ * P * A = Q := by
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  simp only [Matrix.steinLinearMap_apply]

/-- If `A` is Schur stable, then `1 - A` is invertible (`IsUnit (1 - A)`). -/
theorem isUnit_one_sub_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) : IsUnit (1 - A) := by
  have hspec := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA
  have h1 : (1 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom) := fun h ↦ by
    have hlt := hspec 1 h
    rw [norm_one] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  have hunitℂ : IsUnit (1 - A.map Complex.ofRealHom) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] using h1
  have hmap : 1 - A.map Complex.ofRealHom = (1 - A).map Complex.ofRealHom := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, map_sub]
    split_ifs <;> simp
  rw [hmap] at hunitℂ
  have hdet_eq : ((1 - A).map Complex.ofRealHom).det = Complex.ofRealHom (1 - A).det :=
    (RingHom.map_det Complex.ofRealHom (1 - A)).symm
  have hdetℂ : Complex.ofRealHom (1 - A).det ≠ 0 := by
    have hd := (Matrix.isUnit_iff_isUnit_det ((1 - A).map Complex.ofRealHom)).mp hunitℂ
    rw [hdet_eq] at hd
    exact hd.ne_zero
  have hdet : (1 - A).det ≠ 0 := fun h ↦ hdetℂ (by simp [h])
  exact (Matrix.isUnit_iff_isUnit_det (1 - A)).mpr (Ne.isUnit hdet)

end Papers.arxiv_2403_03827
