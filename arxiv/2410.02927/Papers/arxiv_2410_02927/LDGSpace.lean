module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Discontinuous Galerkin Spatial Semidiscretization in 2D

Formalization of the 2D Local Discontinuous Galerkin (LDG) spatial discretization on Cartesian
rectangular meshes from Section 2.1 (`\label{subsec:LDG}`, lines 88–220) of
González-Tabernero, López-Salas, Castro-Díaz, and García-Rodríguez (`arXiv:2410.02927`).

## Main declarations
* **Mesh**: `RectMesh`, `RectMesh.dx`, `RectMesh.dy`, `RectMesh.dx_pos`, `RectMesh.dy_pos`,
  `RectMesh.cellRect`, `RectMesh.domainRect`, `RectMesh.iUnion_cellRect`, `RectMesh.uniform`.
* **Polynomial & LDG Spaces**: `tensorPolySubmodule`, `TensorPoly2D`, `evalTensorPoly`, `pderivX`,
  `pderivY`, `LDGSpace`, `ldgEval`, `ldgEval_eq_cell`, `ldgEval_injective`, `ldgDerivX`,
  `ldgDerivY`, `eastInTrace`, `westInTrace`, `northInTrace`, `southInTrace`.
* **Inner Products, Fluxes & Forms**: `rectInner`, `globalInner`, `eastInner`, `westInner`,
  `northInner`, `southInner`, `llfFluxNormal`, `RectFace`, `convOutTrace`, `altU`, `altQ₁`,
  `altQ₂`, `ldgC`, `ldgH`, `ldgD`, `ldgK1`, `ldgK2`, `globalLdgC`, `globalLdgH`, `globalLdgD`,
  `globalLdgK1`, `globalLdgK2`.
* **Consistency & IBP**: `ldgK1_eq_rectInner_derivX_of_continuous_bc`,
  `ldgK2_eq_rectInner_derivY_of_continuous_bc`, `ldgD_eq_rectInner_div_of_continuous`,
  `ldgC_eq_neg_rectInner_div_of_continuous`.

## Source correspondence
* `main.tex` (`\label{subsec:LDG}`, lines 88–220):
  - Mesh & space $\hat{V}$ (98–103): `RectMesh`, `tensorPolySubmodule`, `TensorPoly2D`, `LDGSpace`,
    `ldgEval`.
  - Eqs. (2.3)–(2.10): `rectInner`, `eastInner`, `westInner`, `northInner`, `southInner`, `ldgC`,
    `ldgH`, `ldgD`, `ldgK1`, `ldgK2`, `ldgK1_eq_rectInner_derivX_of_continuous_bc`,
    `ldgK2_eq_rectInner_derivY_of_continuous_bc`, `ldgD_eq_rectInner_div_of_continuous`.
  - LLF & alternating fluxes (121–195): `llfFluxNormal`, `altU`, `altQ₁`, `altQ₂`.
  - Global forms Eqs. (2.11)–(2.13): `globalInner`, `globalLdgC`, `globalLdgH`, `globalLdgD`,
    `globalLdgK1`, `globalLdgK2`.

-/

@[expose] public section

open NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial

namespace Papers.arxiv_2410_02927

/-! ### 2D Cartesian Rectangular Mesh -/

/-- A non-degenerate 2D Cartesian rectangular mesh on `[xMin, xMax] × [yMin, yMax]` with `N ≥ 1`
horizontal cells and `M ≥ 1` vertical cells (`yMax` avoids clashing with `RectMesh.dy`). -/
@[ext]
structure RectMesh (N M : ℕ) where
  /-- Left horizontal domain endpoint. -/
  xMin : ℝ
  /-- Right horizontal domain endpoint. -/
  xMax : ℝ
  /-- Bottom vertical domain endpoint. -/
  yMin : ℝ
  /-- Top vertical domain endpoint. -/
  yMax : ℝ
  /-- Strictly increasing horizontal grid nodes. -/
  x : Fin (N + 1) → ℝ
  /-- Strictly increasing vertical grid nodes. -/
  y : Fin (M + 1) → ℝ
  /-- Strict subdivision witness on `[xMin, xMax]`. -/
  hx : Order.IsStrictIntervalSubdivision x xMin xMax
  /-- Strict subdivision witness on `[yMin, yMax]`. -/
  hy : Order.IsStrictIntervalSubdivision y yMin yMax
  /-- At least one horizontal cell (`1 ≤ N`). -/
  hN : 1 ≤ N
  /-- At least one vertical cell (`1 ≤ M`). -/
  hM : 1 ≤ M

namespace RectMesh

section MeshAPI
variable {N M : ℕ} (mesh : RectMesh N M)

/-- Horizontal cell width `Δ_i x = x_{i+1} - x_i`. -/
def dx (i : Fin N) : ℝ := mesh.x i.succ - mesh.x i.castSucc
theorem dx_def : mesh.dx = fun i ↦ mesh.x i.succ - mesh.x i.castSucc := rfl
@[simp, grind =] theorem dx_apply (i : Fin N) : mesh.dx i = mesh.x i.succ - mesh.x i.castSucc :=
  rfl

/-- Vertical cell height `Δ_j y = y_{j+1} - y_j`. -/
def dy (j : Fin M) : ℝ := mesh.y j.succ - mesh.y j.castSucc
theorem dy_def : mesh.dy = fun j ↦ mesh.y j.succ - mesh.y j.castSucc := rfl
@[simp, grind =] theorem dy_apply (j : Fin M) : mesh.dy j = mesh.y j.succ - mesh.y j.castSucc :=
  rfl

theorem dx_pos (i : Fin N) : 0 < mesh.dx i := sub_pos.mpr (mesh.hx.apply_castSucc_lt_succ i)
theorem dy_pos (j : Fin M) : 0 < mesh.dy j := sub_pos.mpr (mesh.hy.apply_castSucc_lt_succ j)
theorem dx_ne_zero (i : Fin N) : mesh.dx i ≠ 0 := (mesh.dx_pos i).ne'
theorem dy_ne_zero (j : Fin M) : mesh.dy j ≠ 0 := (mesh.dy_pos j).ne'
@[simp, grind =] theorem x_zero : mesh.x 0 = mesh.xMin := mesh.hx.isIntervalSubdivision.apply_zero
@[simp, grind =] theorem x_last : mesh.x (Fin.last N) = mesh.xMax :=
  mesh.hx.isIntervalSubdivision.apply_last
@[simp, grind =] theorem y_zero : mesh.y 0 = mesh.yMin := mesh.hy.isIntervalSubdivision.apply_zero
@[simp, grind =] theorem y_last : mesh.y (Fin.last M) = mesh.yMax :=
  mesh.hy.isIntervalSubdivision.apply_last
theorem xMin_lt_xMax : mesh.xMin < mesh.xMax := mesh.hx.lt_of_pos mesh.hN
theorem yMin_lt_yMax : mesh.yMin < mesh.yMax := mesh.hy.lt_of_pos mesh.hM

/-- Closed rectangular element `□_{ij} = [x_i, x_{i+1}] × [y_j, y_{j+1}]`. -/
def cellRect (i : Fin N) (j : Fin M) : Set (ℝ × ℝ) :=
  Set.Icc (mesh.x i.castSucc) (mesh.x i.succ) ×ˢ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ)
theorem cellRect_def (i : Fin N) (j : Fin M) : mesh.cellRect i j =
    Set.Icc (mesh.x i.castSucc) (mesh.x i.succ) ×ˢ
      Set.Icc (mesh.y j.castSucc) (mesh.y j.succ) := rfl
@[simp, grind =] theorem mem_cellRect_iff (i : Fin N) (j : Fin M) (p : ℝ × ℝ) :
    p ∈ mesh.cellRect i j ↔ p.1 ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ) ∧
      p.2 ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ) := Iff.rfl
/-- Closed spatial domain `[xMin, xMax] × [yMin, yMax]`. -/
def domainRect : Set (ℝ × ℝ) := Set.Icc mesh.xMin mesh.xMax ×ˢ Set.Icc mesh.yMin mesh.yMax
theorem domainRect_def :
    mesh.domainRect = Set.Icc mesh.xMin mesh.xMax ×ˢ Set.Icc mesh.yMin mesh.yMax := rfl
@[simp, grind =] theorem mem_domainRect_iff (p : ℝ × ℝ) : p ∈ mesh.domainRect ↔
    p.1 ∈ Set.Icc mesh.xMin mesh.xMax ∧ p.2 ∈ Set.Icc mesh.yMin mesh.yMax := Iff.rfl

theorem iUnion_cellRect : (⋃ i : Fin N, ⋃ j : Fin M, mesh.cellRect i j) = mesh.domainRect := by
  ext ⟨a, b⟩; simp only [Set.mem_iUnion, mem_cellRect_iff, mem_domainRect_iff]
  have hx := mesh.hx.isIntervalSubdivision.iUnion_Icc_castSucc_succ mesh.hN
  have hy := mesh.hy.isIntervalSubdivision.iUnion_Icc_castSucc_succ mesh.hM
  constructor
  · rintro ⟨i, j, ha, hb⟩
    exact ⟨hx ▸ Set.mem_iUnion.mpr ⟨i, ha⟩, hy ▸ Set.mem_iUnion.mpr ⟨j, hb⟩⟩
  · rintro ⟨ha, hb⟩; rw [← hx, Set.mem_iUnion] at ha; rw [← hy, Set.mem_iUnion] at hb
    obtain ⟨i, hi⟩ := ha; obtain ⟨j, hj⟩ := hb; exact ⟨i, j, hi, hj⟩

/-- Canonical horizontal cell index containing `a ∈ [xMin, xMax]` (closure at `xMax`). -/
noncomputable def cellIndexX (a : ℝ) : Option (Fin N) :=
  @dite _ (a ∈ Set.Ico mesh.xMin mesh.xMax) (Classical.propDecidable _)
    (fun ha ↦ some (mesh.hx.isIntervalSubdivision.existsUnique_mem_Ico ha).choose)
    (fun _ ↦ @ite _ (a = mesh.xMax) (Classical.propDecidable _)
      (some ⟨N - 1, Nat.sub_lt mesh.hN zero_lt_one⟩) none)
/-- Canonical vertical cell index containing `b ∈ [yMin, yMax]` (closure at `yMax`). -/
noncomputable def cellIndexY (b : ℝ) : Option (Fin M) :=
  @dite _ (b ∈ Set.Ico mesh.yMin mesh.yMax) (Classical.propDecidable _)
    (fun hb ↦ some (mesh.hy.isIntervalSubdivision.existsUnique_mem_Ico hb).choose)
    (fun _ ↦ @ite _ (b = mesh.yMax) (Classical.propDecidable _)
      (some ⟨M - 1, Nat.sub_lt mesh.hM zero_lt_one⟩) none)

private lemma cellIndex_mem_Ico {K : ℕ} {s : Fin (K + 1) → ℝ} {a b x : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (i : Fin K)
    (hx : x ∈ Set.Ico (s i.castSucc) (s i.succ)) : x ∈ Set.Ico a b :=
  ⟨(hs.isIntervalSubdivision.mem_Icc i.castSucc).1.trans hx.1,
    hx.2.trans_le (hs.isIntervalSubdivision.mem_Icc i.succ).2⟩

theorem cellIndexX_eq_some_of_mem_Ico (i : Fin N) {a : ℝ}
    (ha : a ∈ Set.Ico (mesh.x i.castSucc) (mesh.x i.succ)) : mesh.cellIndexX a = some i := by
  have hab := cellIndex_mem_Ico mesh.hx i ha; simp only [cellIndexX, hab, ↓reduceDIte]
  exact congrArg some
    ((mesh.hx.isIntervalSubdivision.existsUnique_mem_Ico hab).choose_spec.2 i ha).symm
theorem cellIndexY_eq_some_of_mem_Ico (j : Fin M) {b : ℝ}
    (hb : b ∈ Set.Ico (mesh.y j.castSucc) (mesh.y j.succ)) : mesh.cellIndexY b = some j := by
  have hcd := cellIndex_mem_Ico mesh.hy j hb; simp only [cellIndexY, hcd, ↓reduceDIte]
  exact congrArg some
    ((mesh.hy.isIntervalSubdivision.existsUnique_mem_Ico hcd).choose_spec.2 j hb).symm
theorem cellIndexX_eq_none_of_notMem_Icc {a : ℝ} (ha : a ∉ Set.Icc mesh.xMin mesh.xMax) :
    mesh.cellIndexX a = none := by
  have h1 : a ∉ Set.Ico mesh.xMin mesh.xMax := fun h ↦ ha (Set.Ico_subset_Icc_self h)
  have h2 : a ≠ mesh.xMax := fun h ↦
    ha (by rw [h]; exact Set.right_mem_Icc.mpr mesh.xMin_lt_xMax.le)
  simp only [cellIndexX, h1, ↓reduceDIte, h2, ↓reduceIte]
theorem cellIndexY_eq_none_of_notMem_Icc {b : ℝ} (hb : b ∉ Set.Icc mesh.yMin mesh.yMax) :
    mesh.cellIndexY b = none := by
  have h1 : b ∉ Set.Ico mesh.yMin mesh.yMax := fun h ↦ hb (Set.Ico_subset_Icc_self h)
  have h2 : b ≠ mesh.yMax := fun h ↦
    hb (by rw [h]; exact Set.right_mem_Icc.mpr mesh.yMin_lt_yMax.le)
  simp only [cellIndexY, h1, ↓reduceDIte, h2, ↓reduceIte]
end MeshAPI

theorem isStrictIntervalSubdivision_uniform {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    Order.IsStrictIntervalSubdivision
      (fun i : Fin (N + 1) ↦ a + (i : ℝ) * ((b - a) / N)) a b := by
  rw [Order.isStrictIntervalSubdivision_iff]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  refine ⟨fun i j hij ↦ ?_, by simp, ?_⟩
  · simp only; gcongr; exact Nat.cast_lt.mpr hij
  · simp only [Fin.val_last]; field_simp [hN0]; ring

/-- Canonical uniform `N × M` rectangular mesh on `[ax, bx] × [cy, dy]`. -/
noncomputable def uniform (ax bx cy dy : ℝ) (hab : ax < bx) (hcd : cy < dy)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) : RectMesh N M where
  xMin := ax; xMax := bx; yMin := cy; yMax := dy
  x i := ax + (i : ℝ) * ((bx - ax) / N); y j := cy + (j : ℝ) * ((dy - cy) / M)
  hx := isStrictIntervalSubdivision_uniform hab hN
  hy := isStrictIntervalSubdivision_uniform hcd hM
  hN := hN; hM := hM

@[simp, grind =] theorem uniform_x (ax bx cy dy : ℝ) (hab : ax < bx) (hcd : cy < dy)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (i : Fin (N + 1)) :
    (uniform ax bx cy dy hab hcd N M hN hM).x i = ax + (i : ℝ) * ((bx - ax) / N) := rfl
@[simp, grind =] theorem uniform_y (ax bx cy dy : ℝ) (hab : ax < bx) (hcd : cy < dy)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (j : Fin (M + 1)) :
    (uniform ax bx cy dy hab hcd N M hN hM).y j = cy + (j : ℝ) * ((dy - cy) / M) := rfl
theorem uniform_dx (ax bx cy dy : ℝ) (hab : ax < bx) (hcd : cy < dy)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (i : Fin N) :
    (uniform ax bx cy dy hab hcd N M hN hM).dx i = (bx - ax) / N := by
  simp only [dx_apply, uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
theorem uniform_dy (ax bx cy dy : ℝ) (hab : ax < bx) (hcd : cy < dy)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (j : Fin M) :
    (uniform ax bx cy dy hab hcd N M hN hM).dy j = (dy - cy) / M := by
  simp only [dy_apply, uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
end RectMesh

/-! ### Tensor-Product Polynomial Space and Broken LDG Space -/

section PolynomialSpace

/-- Submodule of `MvPolynomial (Fin 2) ℝ` of coordinate degree at most `k` in each variable. -/
noncomputable def tensorPolySubmodule (k : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {p | p.degreeOf 0 ≤ k ∧ p.degreeOf 1 ≤ k}
  zero_mem' := by simp
  add_mem' {p q} hp hq :=
    ⟨(MvPolynomial.degreeOf_add_le 0 p q).trans (max_le hp.1 hq.1),
      (MvPolynomial.degreeOf_add_le 1 p q).trans (max_le hp.2 hq.2)⟩
  smul_mem' c {p} hp := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact ⟨(MvPolynomial.degreeOf_C_mul_le p 0 c).trans hp.1,
      (MvPolynomial.degreeOf_C_mul_le p 1 c).trans hp.2⟩
theorem tensorPolySubmodule_def (k : ℕ) : (tensorPolySubmodule k : Set (MvPolynomial (Fin 2) ℝ)) =
    {p | p.degreeOf 0 ≤ k ∧ p.degreeOf 1 ≤ k} := rfl
@[simp, grind =] theorem mem_tensorPolySubmodule_iff {k : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    p ∈ tensorPolySubmodule k ↔ p.degreeOf 0 ≤ k ∧ p.degreeOf 1 ≤ k := Iff.rfl
/-- Bivariate tensor-product polynomials `P_k` of degree at most `k` in each variable. -/
abbrev TensorPoly2D (k : ℕ) := ↥(tensorPolySubmodule k)
/-- Pointwise evaluation of `p : TensorPoly2D k` at `(a, b) ∈ ℝ × ℝ`. -/
noncomputable def evalTensorPoly {k : ℕ} (p : TensorPoly2D k) (a b : ℝ) : ℝ :=
  MvPolynomial.eval ![a, b] p.1
theorem evalTensorPoly_def {k : ℕ} (p : TensorPoly2D k) :
    evalTensorPoly p = fun a b ↦ MvPolynomial.eval ![a, b] p.1 := rfl
@[grind =] theorem evalTensorPoly_apply {k : ℕ} (p : TensorPoly2D k) (a b : ℝ) :
    evalTensorPoly p a b = MvPolynomial.eval ![a, b] p.1 := rfl
theorem evalTensorPoly_smul {k : ℕ} (c : ℝ) (p : TensorPoly2D k) (a b : ℝ) :
    evalTensorPoly (c • p) a b = c * evalTensorPoly p a b := by simp [evalTensorPoly_apply]
/-- Formal partial differentiation does not increase `MvPolynomial.degreeOf` in any coordinate. -/
theorem degreeOf_pderiv_le {σ : Type*} (p : MvPolynomial σ ℝ) (i j : σ) :
    (MvPolynomial.pderiv i p).degreeOf j ≤ p.degreeOf j := by
  rw [MvPolynomial.degreeOf_le_iff]; intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  exact (Nat.le_add_right _ _).trans (MvPolynomial.monomial_le_degreeOf j
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)))
/-- Formal partial derivative `∂_x p` of a `TensorPoly2D k` polynomial. -/
noncomputable def pderivX {k : ℕ} (p : TensorPoly2D k) : TensorPoly2D k :=
  ⟨MvPolynomial.pderiv 0 p.1,
    (degreeOf_pderiv_le p.1 0 0).trans p.2.1, (degreeOf_pderiv_le p.1 0 1).trans p.2.2⟩
theorem pderivX_def {k : ℕ} (p : TensorPoly2D k) : pderivX p = ⟨MvPolynomial.pderiv 0 p.1,
    (degreeOf_pderiv_le p.1 0 0).trans p.2.1, (degreeOf_pderiv_le p.1 0 1).trans p.2.2⟩ := rfl
@[simp, grind =] theorem pderivX_coe {k : ℕ} (p : TensorPoly2D k) :
    (pderivX p).1 = MvPolynomial.pderiv 0 p.1 := rfl
/-- Formal partial derivative `∂_y p` of a `TensorPoly2D k` polynomial. -/
noncomputable def pderivY {k : ℕ} (p : TensorPoly2D k) : TensorPoly2D k :=
  ⟨MvPolynomial.pderiv 1 p.1,
    (degreeOf_pderiv_le p.1 1 0).trans p.2.1, (degreeOf_pderiv_le p.1 1 1).trans p.2.2⟩
theorem pderivY_def {k : ℕ} (p : TensorPoly2D k) : pderivY p = ⟨MvPolynomial.pderiv 1 p.1,
    (degreeOf_pderiv_le p.1 1 0).trans p.2.1, (degreeOf_pderiv_le p.1 1 1).trans p.2.2⟩ := rfl
@[simp, grind =] theorem pderivY_coe {k : ℕ} (p : TensorPoly2D k) :
    (pderivY p).1 = MvPolynomial.pderiv 1 p.1 := rfl
private lemma hasDerivAt_mvEval_x (p : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    HasDerivAt (fun a' ↦ MvPolynomial.eval ![a', b] p)
      (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 p)) a := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]; exact hasDerivAt_const a r
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul]
    fin_cases i
    · simpa [MvPolynomial.pderiv_X_self] using hp.fun_mul (hasDerivAt_id a)
    · simpa [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
        hp.fun_mul (hasDerivAt_const a b)
private lemma hasDerivAt_mvEval_y (p : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    HasDerivAt (fun b' ↦ MvPolynomial.eval ![a, b'] p)
      (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 p)) b := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]; exact hasDerivAt_const b r
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul]
    fin_cases i
    · simpa [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)] using
        hp.fun_mul (hasDerivAt_const b a)
    · simpa [MvPolynomial.pderiv_X_self] using hp.fun_mul (hasDerivAt_id b)
theorem hasDerivAt_evalTensorPoly_x {k : ℕ} (p : TensorPoly2D k) (a b : ℝ) :
    HasDerivAt (fun a' ↦ evalTensorPoly p a' b) (evalTensorPoly (pderivX p) a b) a := by
  simpa [evalTensorPoly_apply, pderivX_coe] using hasDerivAt_mvEval_x p.1 a b
theorem hasDerivAt_evalTensorPoly_y {k : ℕ} (p : TensorPoly2D k) (a b : ℝ) :
    HasDerivAt (fun b' ↦ evalTensorPoly p a b') (evalTensorPoly (pderivY p) a b) b := by
  simpa [evalTensorPoly_apply, pderivY_coe] using hasDerivAt_mvEval_y p.1 a b
@[simp, grind =] theorem curriedPartialX_evalTensorPoly {k : ℕ} (p : TensorPoly2D k) (a b : ℝ) :
    curriedPartialX (evalTensorPoly p) a b = evalTensorPoly (pderivX p) a b :=
  curriedPartialX_eq_of_hasDerivAt (hasDerivAt_evalTensorPoly_x p a b)
@[simp, grind =] theorem curriedPartialY_evalTensorPoly {k : ℕ} (p : TensorPoly2D k) (a b : ℝ) :
    curriedPartialY (evalTensorPoly p) a b = evalTensorPoly (pderivY p) a b :=
  curriedPartialY_eq_of_hasDerivAt (hasDerivAt_evalTensorPoly_y p a b)
theorem contDiff_evalTensorPoly {k : ℕ} (p : TensorPoly2D k) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ evalTensorPoly p q.1 q.2) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] p.1)
  induction p.1 using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add _ _ hf hg => simp only [MvPolynomial.eval_add]; exact hf.add hg
  | mul_X _ i hf =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    fin_cases i
    · exact hf.mul contDiff_fst
    · exact hf.mul contDiff_snd
theorem continuous_evalTensorPoly {k : ℕ} (p : TensorPoly2D k) :
    Continuous (fun q : ℝ × ℝ ↦ evalTensorPoly p q.1 q.2) :=
  (contDiff_evalTensorPoly p 0).continuous
/-- Global broken finite element space `V̂` on an `N × M` mesh of degree `≤ k`. -/
abbrev LDGSpace (N M k : ℕ) := Fin N → Fin M → TensorPoly2D k
section LDGEvalSection
variable {N M k : ℕ} (mesh : RectMesh N M)
/-- Piecewise evaluation of `v : LDGSpace N M k` on half-open cells with east/north closure. -/
noncomputable def ldgEval (v : LDGSpace N M k) (a b : ℝ) : ℝ :=
  match mesh.cellIndexX a, mesh.cellIndexY b with
  | some i, some j => evalTensorPoly (v i j) a b | _, _ => 0
theorem ldgEval_def (v : LDGSpace N M k) : ldgEval mesh v = fun a b ↦
    match mesh.cellIndexX a, mesh.cellIndexY b with
    | some i, some j => evalTensorPoly (v i j) a b | _, _ => 0 := rfl
@[grind =] theorem ldgEval_apply (v : LDGSpace N M k) (a b : ℝ) : ldgEval mesh v a b =
    match mesh.cellIndexX a, mesh.cellIndexY b with
    | some i, some j => evalTensorPoly (v i j) a b | _, _ => 0 := rfl
theorem ldgEval_eq_cell_Ico (v : LDGSpace N M k) (i : Fin N) (j : Fin M) {a b : ℝ}
    (ha : a ∈ Set.Ico (mesh.x i.castSucc) (mesh.x i.succ))
    (hb : b ∈ Set.Ico (mesh.y j.castSucc) (mesh.y j.succ)) :
    ldgEval mesh v a b = evalTensorPoly (v i j) a b := by
  rw [ldgEval_apply, mesh.cellIndexX_eq_some_of_mem_Ico i ha,
    mesh.cellIndexY_eq_some_of_mem_Ico j hb]
theorem ldgEval_eq_cell (v : LDGSpace N M k) (i : Fin N) (j : Fin M) {a b : ℝ}
    (ha : a ∈ Set.Ioo (mesh.x i.castSucc) (mesh.x i.succ))
    (hb : b ∈ Set.Ioo (mesh.y j.castSucc) (mesh.y j.succ)) :
    ldgEval mesh v a b = evalTensorPoly (v i j) a b :=
  ldgEval_eq_cell_Ico mesh v i j (Set.Ioo_subset_Ico_self ha) (Set.Ioo_subset_Ico_self hb)
theorem ldgEval_eq_zero_of_notMem (v : LDGSpace N M k) {a b : ℝ}
    (hab : (a, b) ∉ mesh.domainRect) : ldgEval mesh v a b = 0 := by
  rw [RectMesh.mem_domainRect_iff, not_and_or] at hab; rcases hab with ha | hb
  · simp [ldgEval_apply, mesh.cellIndexX_eq_none_of_notMem_Icc ha]
  · simp [ldgEval_apply, mesh.cellIndexY_eq_none_of_notMem_Icc hb]
/-- Two `LDGSpace` elements whose `ldgEval` functions agree on all open cells are equal. -/
theorem eq_of_ldgEval_eqOn_openCells {u v : LDGSpace N M k}
    (h : ∀ (i : Fin N) (j : Fin M), ∀ a ∈ Set.Ioo (mesh.x i.castSucc) (mesh.x i.succ),
      ∀ b ∈ Set.Ioo (mesh.y j.castSucc) (mesh.y j.succ), ldgEval mesh u a b = ldgEval mesh v a b) :
    u = v := by
  funext i j; apply Subtype.ext
  let s : Fin 2 → Set ℝ :=
    ![Set.Ioo (mesh.x i.castSucc) (mesh.x i.succ), Set.Ioo (mesh.y j.castSucc) (mesh.y j.succ)]
  have hs : ∀ m : Fin 2, (s m).Infinite := fun m ↦ by
    fin_cases m
    · exact Set.Ioo_infinite (mesh.hx.apply_castSucc_lt_succ i)
    · exact Set.Ioo_infinite (mesh.hy.apply_castSucc_lt_succ j)
  refine MvPolynomial.funext_set s hs fun x hx ↦ ?_
  have heq := h i j (x 0) (hx 0 trivial) (x 1) (hx 1 trivial)
  rwa [ldgEval_eq_cell mesh u i j (hx 0 trivial) (hx 1 trivial),
    ldgEval_eq_cell mesh v i j (hx 0 trivial) (hx 1 trivial), evalTensorPoly_apply,
    evalTensorPoly_apply, show ![x 0, x 1] = x by ext m; fin_cases m <;> rfl] at heq
theorem ldgEval_injective : Function.Injective (ldgEval mesh : LDGSpace N M k → ℝ → ℝ → ℝ) :=
  fun _ _ huv ↦ eq_of_ldgEval_eqOn_openCells mesh fun _ _ a _ b _ ↦ congrArg (fun f ↦ f a b) huv
end LDGEvalSection

/-- Cellwise horizontal polynomial derivative in `LDGSpace N M k`. -/
noncomputable def ldgDerivX {N M k : ℕ} (v : LDGSpace N M k) : LDGSpace N M k :=
  fun i j ↦ pderivX (v i j)
theorem ldgDerivX_def {N M k : ℕ} (v : LDGSpace N M k) :
    ldgDerivX v = fun i j ↦ pderivX (v i j) := rfl
@[simp, grind =] theorem ldgDerivX_apply {N M k : ℕ} (v : LDGSpace N M k) (i : Fin N) (j : Fin M) :
    ldgDerivX v i j = pderivX (v i j) := rfl
/-- Cellwise vertical polynomial derivative in `LDGSpace N M k`. -/
noncomputable def ldgDerivY {N M k : ℕ} (v : LDGSpace N M k) : LDGSpace N M k :=
  fun i j ↦ pderivY (v i j)
theorem ldgDerivY_def {N M k : ℕ} (v : LDGSpace N M k) :
    ldgDerivY v = fun i j ↦ pderivY (v i j) := rfl
@[simp, grind =] theorem ldgDerivY_apply {N M k : ℕ} (v : LDGSpace N M k) (i : Fin N) (j : Fin M) :
    ldgDerivY v i j = pderivY (v i j) := rfl

section Traces
variable {N M k : ℕ} (mesh : RectMesh N M) (v : LDGSpace N M k)

theorem curriedPartialX_ldgEval_eq_cell (i : Fin N) (j : Fin M) {a b : ℝ}
    (ha : a ∈ Set.Ioo (mesh.x i.castSucc) (mesh.x i.succ))
    (hb : b ∈ Set.Ioo (mesh.y j.castSucc) (mesh.y j.succ)) :
    curriedPartialX (ldgEval mesh v) a b = ldgEval mesh (ldgDerivX v) a b := by
  have hd := (hasDerivAt_evalTensorPoly_x (v i j) a b).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds ha.1 ha.2) fun a' ha' ↦ ldgEval_eq_cell mesh v i j ha' hb)
  rw [curriedPartialX_eq_of_hasDerivAt hd, ldgEval_eq_cell mesh (ldgDerivX v) i j ha hb,
    ldgDerivX_apply]
theorem curriedPartialY_ldgEval_eq_cell (i : Fin N) (j : Fin M) {a b : ℝ}
    (ha : a ∈ Set.Ioo (mesh.x i.castSucc) (mesh.x i.succ))
    (hb : b ∈ Set.Ioo (mesh.y j.castSucc) (mesh.y j.succ)) :
    curriedPartialY (ldgEval mesh v) a b = ldgEval mesh (ldgDerivY v) a b := by
  have hd := (hasDerivAt_evalTensorPoly_y (v i j) a b).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds hb.1 hb.2) fun b' hb' ↦ ldgEval_eq_cell mesh v i j ha hb')
  rw [curriedPartialY_eq_of_hasDerivAt hd, ldgEval_eq_cell mesh (ldgDerivY v) i j ha hb,
    ldgDerivY_apply]

/-- Interior east trace `v_{ij}(x_{i+1}, b)`. -/
noncomputable def eastInTrace (i : Fin N) (j : Fin M) (b : ℝ) : ℝ :=
  evalTensorPoly (v i j) (mesh.x i.succ) b
theorem eastInTrace_def (i : Fin N) (j : Fin M) :
    eastInTrace mesh v i j = fun b ↦ evalTensorPoly (v i j) (mesh.x i.succ) b := rfl
@[simp, grind =] theorem eastInTrace_apply (i : Fin N) (j : Fin M) (b : ℝ) :
    eastInTrace mesh v i j b = evalTensorPoly (v i j) (mesh.x i.succ) b := rfl
/-- Interior west trace `v_{ij}(x_i, b)`. -/
noncomputable def westInTrace (i : Fin N) (j : Fin M) (b : ℝ) : ℝ :=
  evalTensorPoly (v i j) (mesh.x i.castSucc) b
theorem westInTrace_def (i : Fin N) (j : Fin M) :
    westInTrace mesh v i j = fun b ↦ evalTensorPoly (v i j) (mesh.x i.castSucc) b := rfl
@[simp, grind =] theorem westInTrace_apply (i : Fin N) (j : Fin M) (b : ℝ) :
    westInTrace mesh v i j b = evalTensorPoly (v i j) (mesh.x i.castSucc) b := rfl
/-- Interior north trace `v_{ij}(a, y_{j+1})`. -/
noncomputable def northInTrace (i : Fin N) (j : Fin M) (a : ℝ) : ℝ :=
  evalTensorPoly (v i j) a (mesh.y j.succ)
theorem northInTrace_def (i : Fin N) (j : Fin M) :
    northInTrace mesh v i j = fun a ↦ evalTensorPoly (v i j) a (mesh.y j.succ) := rfl
@[simp, grind =] theorem northInTrace_apply (i : Fin N) (j : Fin M) (a : ℝ) :
    northInTrace mesh v i j a = evalTensorPoly (v i j) a (mesh.y j.succ) := rfl
/-- Interior south trace `v_{ij}(a, y_j)`. -/
noncomputable def southInTrace (i : Fin N) (j : Fin M) (a : ℝ) : ℝ :=
  evalTensorPoly (v i j) a (mesh.y j.castSucc)
theorem southInTrace_def (i : Fin N) (j : Fin M) :
    southInTrace mesh v i j = fun a ↦ evalTensorPoly (v i j) a (mesh.y j.castSucc) := rfl
@[simp, grind =] theorem southInTrace_apply (i : Fin N) (j : Fin M) (a : ℝ) :
    southInTrace mesh v i j a = evalTensorPoly (v i j) a (mesh.y j.castSucc) := rfl
end Traces

end PolynomialSpace

/-! ### Inner Products, Local Lax–Friedrichs Flux, Alternating Fluxes, and LDG Forms -/

section InnerProducts
variable {N M : ℕ} (mesh : RectMesh N M)

/-- Volume `L²` inner product `(u, v)_{□_{ij}}`. -/
noncomputable def rectInner (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in mesh.x i.castSucc..mesh.x i.succ, ∫ b in mesh.y j.castSucc..mesh.y j.succ, u a b * v a b
theorem rectInner_def (i : Fin N) (j : Fin M) : rectInner mesh i j = fun u v ↦
    ∫ a in mesh.x i.castSucc..mesh.x i.succ,
      ∫ b in mesh.y j.castSucc..mesh.y j.succ, u a b * v a b := rfl
@[simp, grind =] theorem rectInner_apply (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) :
    rectInner mesh i j u v = ∫ a in mesh.x i.castSucc..mesh.x i.succ,
      ∫ b in mesh.y j.castSucc..mesh.y j.succ, u a b * v a b := rfl
/-- Global broken `L²` inner product `(u, v)_{Ω̂}`. -/
noncomputable def globalInner (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, rectInner mesh i j u v
theorem globalInner_def :
    globalInner mesh = fun u v ↦ ∑ i : Fin N, ∑ j : Fin M, rectInner mesh i j u v := rfl
@[simp, grind =] theorem globalInner_apply (u v : ℝ → ℝ → ℝ) :
    globalInner mesh u v = ∑ i : Fin N, ∑ j : Fin M, rectInner mesh i j u v := rfl
/-- Line `L²` inner product `⟨u, v⟩_{Γ_{ij}^e}` along `x = x_{i+1}`. -/
noncomputable def eastInner (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ b in mesh.y j.castSucc..mesh.y j.succ, u (mesh.x i.succ) b * v (mesh.x i.succ) b
theorem eastInner_def (i : Fin N) (j : Fin M) : eastInner mesh i j = fun u v ↦
    ∫ b in mesh.y j.castSucc..mesh.y j.succ, u (mesh.x i.succ) b * v (mesh.x i.succ) b := rfl
@[simp, grind =] theorem eastInner_apply (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) :
    eastInner mesh i j u v =
      ∫ b in mesh.y j.castSucc..mesh.y j.succ, u (mesh.x i.succ) b * v (mesh.x i.succ) b := rfl
/-- Line `L²` inner product `⟨u, v⟩_{Γ_{ij}^w}` along `x = x_i`. -/
noncomputable def westInner (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ b in mesh.y j.castSucc..mesh.y j.succ, u (mesh.x i.castSucc) b * v (mesh.x i.castSucc) b
theorem westInner_def (i : Fin N) (j : Fin M) : westInner mesh i j = fun u v ↦
    ∫ b in mesh.y j.castSucc..mesh.y j.succ, u (mesh.x i.castSucc) b * v (mesh.x i.castSucc) b :=
  rfl
@[simp, grind =] theorem westInner_apply (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) :
    westInner mesh i j u v = ∫ b in mesh.y j.castSucc..mesh.y j.succ,
      u (mesh.x i.castSucc) b * v (mesh.x i.castSucc) b := rfl
/-- Line `L²` inner product `⟨u, v⟩_{Γ_{ij}^n}` along `y = y_{j+1}`. -/
noncomputable def northInner (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in mesh.x i.castSucc..mesh.x i.succ, u a (mesh.y j.succ) * v a (mesh.y j.succ)
theorem northInner_def (i : Fin N) (j : Fin M) : northInner mesh i j = fun u v ↦
    ∫ a in mesh.x i.castSucc..mesh.x i.succ, u a (mesh.y j.succ) * v a (mesh.y j.succ) := rfl
@[simp, grind =] theorem northInner_apply (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) :
    northInner mesh i j u v =
      ∫ a in mesh.x i.castSucc..mesh.x i.succ, u a (mesh.y j.succ) * v a (mesh.y j.succ) := rfl
/-- Line `L²` inner product `⟨u, v⟩_{Γ_{ij}^s}` along `y = y_j`. -/
noncomputable def southInner (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in mesh.x i.castSucc..mesh.x i.succ, u a (mesh.y j.castSucc) * v a (mesh.y j.castSucc)
theorem southInner_def (i : Fin N) (j : Fin M) : southInner mesh i j = fun u v ↦
    ∫ a in mesh.x i.castSucc..mesh.x i.succ, u a (mesh.y j.castSucc) * v a (mesh.y j.castSucc) :=
  rfl
@[simp, grind =] theorem southInner_apply (i : Fin N) (j : Fin M) (u v : ℝ → ℝ → ℝ) :
    southInner mesh i j u v = ∫ a in mesh.x i.castSucc..mesh.x i.succ,
      u a (mesh.y j.castSucc) * v a (mesh.y j.castSucc) := rfl

theorem rectInner_ldgEval_eq {k : ℕ} (i : Fin N) (j : Fin M) (u v : LDGSpace N M k) :
    rectInner mesh i j (ldgEval mesh u) (ldgEval mesh v) =
      rectInner mesh i j (fun a b ↦ evalTensorPoly (u i j) a b)
        (fun a b ↦ evalTensorPoly (v i j) a b) := by
  simp only [rectInner_apply]
  refine intervalIntegral.integral_congr_Ioo_of_le (mesh.hx.apply_castSucc_lt_succ i).le
    fun a ha ↦ intervalIntegral.integral_congr_Ioo_of_le (mesh.hy.apply_castSucc_lt_succ j).le
      fun b hb ↦ ?_
  rw [ldgEval_eq_cell mesh u i j ha hb, ldgEval_eq_cell mesh v i j ha hb]
end InnerProducts

section FluxesAndForms

/-- Local Lax–Friedrichs scalar normal numerical flux. -/
noncomputable def llfFluxNormal (f₁ f₂ : ℝ → ℝ) (nx ny α uIn uOut : ℝ) : ℝ :=
  (1 / 2) * ((f₁ uIn * nx + f₂ uIn * ny + f₁ uOut * nx + f₂ uOut * ny) - α * (uOut - uIn))
theorem llfFluxNormal_def (f₁ f₂ : ℝ → ℝ) : llfFluxNormal f₁ f₂ = fun nx ny α uIn uOut ↦
    (1 / 2) * ((f₁ uIn * nx + f₂ uIn * ny + f₁ uOut * nx + f₂ uOut * ny) - α * (uOut - uIn)) := rfl
@[simp, grind =] theorem llfFluxNormal_apply (f₁ f₂ : ℝ → ℝ) (nx ny α uIn uOut : ℝ) :
    llfFluxNormal f₁ f₂ nx ny α uIn uOut =
      (1 / 2) * ((f₁ uIn * nx + f₂ uIn * ny + f₁ uOut * nx + f₂ uOut * ny) - α * (uOut - uIn)) :=
  rfl
theorem llfFluxNormal_consistent (f₁ f₂ : ℝ → ℝ) (nx ny α u : ℝ) :
    llfFluxNormal f₁ f₂ nx ny α u u = f₁ u * nx + f₂ u * ny := by
  simp only [llfFluxNormal_apply]; ring
theorem llfFluxNormal_conservative (f₁ f₂ : ℝ → ℝ) (nx ny α uIn uOut : ℝ) :
    llfFluxNormal f₁ f₂ nx ny α uIn uOut + llfFluxNormal f₁ f₂ (-nx) (-ny) α uOut uIn = 0 := by
  simp only [llfFluxNormal_apply]; ring
theorem llfFluxNormal_linear_eq_laxFriedrichsFlux {c₁ c₂ nx ny uIn uOut : ℝ}
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    let lf := laxFriedrichsFlux uIn uOut c₁ c₂ c₁ c₂ nx ny
    llfFluxNormal (fun u ↦ c₁ * u) (fun u ↦ c₂ * u) nx ny
        (laxFriedrichsWaveSpeed c₁ c₂ c₁ c₂ nx ny) uIn uOut = lf.1 * nx + lf.2 * ny := by
  dsimp only; simp only [llfFluxNormal_apply, laxFriedrichsFlux_fst, laxFriedrichsFlux_snd]
  linear_combination -((laxFriedrichsWaveSpeed c₁ c₂ c₁ c₂ nx ny / 2) * (uIn - uOut)) * hn

/-- The four edges of a Cartesian rectangular element `□_{ij}`. -/
inductive RectFace | east | west | north | south deriving DecidableEq

section CellFluxes
variable {N M k : ℕ} (mesh : RectMesh N M) (ω : ℝ → ℝ → ℝ)

/-- Exterior trace `u_{ij}^{out}` on face `face` of cell `(i, j)`. -/
noncomputable def convOutTrace (u : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : ℝ := match face with
  | .east => if h : i.val + 1 < N then westInTrace mesh u ⟨i.val + 1, h⟩ j b
             else ω (mesh.x i.succ) b
  | .west => if h : 0 < i.val then eastInTrace mesh u ⟨i.val - 1, by omega⟩ j b
             else ω (mesh.x i.castSucc) b
  | .north => if h : j.val + 1 < M then southInTrace mesh u i ⟨j.val + 1, h⟩ a
              else ω a (mesh.y j.succ)
  | .south => if h : 0 < j.val then northInTrace mesh u i ⟨j.val - 1, by omega⟩ a
              else ω a (mesh.y j.castSucc)
theorem convOutTrace_def (u : LDGSpace N M k) (i : Fin N) (j : Fin M) (face : RectFace) :
    convOutTrace mesh ω u i j face = fun a b ↦ convOutTrace mesh ω u i j face a b := rfl
@[simp, grind =] theorem convOutTrace_apply (u : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : convOutTrace mesh ω u i j face a b = match face with
      | .east => if h : i.val + 1 < N then westInTrace mesh u ⟨i.val + 1, h⟩ j b
                 else ω (mesh.x i.succ) b
      | .west => if h : 0 < i.val then eastInTrace mesh u ⟨i.val - 1, by omega⟩ j b
                 else ω (mesh.x i.castSucc) b
      | .north => if h : j.val + 1 < M then southInTrace mesh u i ⟨j.val + 1, h⟩ a
                  else ω a (mesh.y j.succ)
      | .south => if h : 0 < j.val then northInTrace mesh u i ⟨j.val - 1, by omega⟩ a
                  else ω a (mesh.y j.castSucc) := rfl
/-- Alternating numerical trace `ũ` on cell `(i, j)`. -/
noncomputable def altU (u : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : ℝ := match face with
  | .east => if _ : i.val + 1 < N then eastInTrace mesh u i j b else ω (mesh.x i.succ) b
  | .west => if h : 0 < i.val then eastInTrace mesh u ⟨i.val - 1, by omega⟩ j b
             else ω (mesh.x i.castSucc) b
  | .north => if _ : j.val + 1 < M then northInTrace mesh u i j a else ω a (mesh.y j.succ)
  | .south => if h : 0 < j.val then northInTrace mesh u i ⟨j.val - 1, by omega⟩ a
              else ω a (mesh.y j.castSucc)
theorem altU_def (u : LDGSpace N M k) (i : Fin N) (j : Fin M) (face : RectFace) :
    altU mesh ω u i j face = fun a b ↦ altU mesh ω u i j face a b := rfl
@[simp, grind =] theorem altU_apply (u : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : altU mesh ω u i j face a b = match face with
      | .east => if _ : i.val + 1 < N then eastInTrace mesh u i j b else ω (mesh.x i.succ) b
      | .west => if h : 0 < i.val then eastInTrace mesh u ⟨i.val - 1, by omega⟩ j b
                 else ω (mesh.x i.castSucc) b
      | .north => if _ : j.val + 1 < M then northInTrace mesh u i j a else ω a (mesh.y j.succ)
      | .south => if h : 0 < j.val then northInTrace mesh u i ⟨j.val - 1, by omega⟩ a
                  else ω a (mesh.y j.castSucc) := rfl
/-- Alternating numerical trace `q̃₁` with East/North inversion and boundary penalties. -/
noncomputable def altQ₁ (u q₁ : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : ℝ := match face with
  | .east => if h : i.val + 1 < N then westInTrace mesh q₁ ⟨i.val + 1, h⟩ j b
             else eastInTrace mesh q₁ i j b +
               (eastInTrace mesh u i j b - ω (mesh.x i.succ) b) / mesh.dy j
  | .west => westInTrace mesh q₁ i j b
  | .north => if h : j.val + 1 < M then southInTrace mesh q₁ i ⟨j.val + 1, h⟩ a
              else northInTrace mesh q₁ i j a +
                (northInTrace mesh u i j a - ω a (mesh.y j.succ)) / mesh.dx i
  | .south => southInTrace mesh q₁ i j a
theorem altQ₁_def (u q₁ : LDGSpace N M k) (i : Fin N) (j : Fin M) (face : RectFace) :
    altQ₁ mesh ω u q₁ i j face = fun a b ↦ altQ₁ mesh ω u q₁ i j face a b := rfl
@[simp, grind =] theorem altQ₁_apply (u q₁ : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : altQ₁ mesh ω u q₁ i j face a b = match face with
      | .east => if h : i.val + 1 < N then westInTrace mesh q₁ ⟨i.val + 1, h⟩ j b
                 else eastInTrace mesh q₁ i j b +
                   (eastInTrace mesh u i j b - ω (mesh.x i.succ) b) / mesh.dy j
      | .west => westInTrace mesh q₁ i j b
      | .north => if h : j.val + 1 < M then southInTrace mesh q₁ i ⟨j.val + 1, h⟩ a
                  else northInTrace mesh q₁ i j a +
                    (northInTrace mesh u i j a - ω a (mesh.y j.succ)) / mesh.dx i
      | .south => southInTrace mesh q₁ i j a := rfl
/-- Alternating numerical trace `q̃₂` with East/North inversion and boundary penalties. -/
noncomputable def altQ₂ (u q₂ : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : ℝ := match face with
  | .east => if h : i.val + 1 < N then westInTrace mesh q₂ ⟨i.val + 1, h⟩ j b
             else eastInTrace mesh q₂ i j b +
               (eastInTrace mesh u i j b - ω (mesh.x i.succ) b) / mesh.dy j
  | .west => westInTrace mesh q₂ i j b
  | .north => if h : j.val + 1 < M then southInTrace mesh q₂ i ⟨j.val + 1, h⟩ a
              else northInTrace mesh q₂ i j a +
                (northInTrace mesh u i j a - ω a (mesh.y j.succ)) / mesh.dx i
  | .south => southInTrace mesh q₂ i j a
theorem altQ₂_def (u q₂ : LDGSpace N M k) (i : Fin N) (j : Fin M) (face : RectFace) :
    altQ₂ mesh ω u q₂ i j face = fun a b ↦ altQ₂ mesh ω u q₂ i j face a b := rfl
@[simp, grind =] theorem altQ₂_apply (u q₂ : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (face : RectFace) (a b : ℝ) : altQ₂ mesh ω u q₂ i j face a b = match face with
      | .east => if h : i.val + 1 < N then westInTrace mesh q₂ ⟨i.val + 1, h⟩ j b
                 else eastInTrace mesh q₂ i j b +
                   (eastInTrace mesh u i j b - ω (mesh.x i.succ) b) / mesh.dy j
      | .west => westInTrace mesh q₂ i j b
      | .north => if h : j.val + 1 < M then southInTrace mesh q₂ i ⟨j.val + 1, h⟩ a
                  else northInTrace mesh q₂ i j a +
                    (northInTrace mesh u i j a - ω a (mesh.y j.succ)) / mesh.dx i
      | .south => southInTrace mesh q₂ i j a := rfl
end CellFluxes

section VariationalForms
variable {N M k : ℕ} (mesh : RectMesh N M)

/-- Local LDG convective form `C_{□_{ij}}(u, v)` (Eq. (2.6)). -/
noncomputable def ldgC (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u v : LDGSpace N M k) (i : Fin N) (j : Fin M) : ℝ :=
  let flux (f : RectFace) (nx ny a b : ℝ) := llfFluxNormal f₁ f₂ nx ny
    (α (evalTensorPoly (u i j) a b) (convOutTrace mesh ω u i j f a b) nx ny)
    (evalTensorPoly (u i j) a b) (convOutTrace mesh ω u i j f a b);
  let vij := fun a b ↦ evalTensorPoly (v i j) a b;
  rectInner mesh i j (fun a b ↦ f₁ (evalTensorPoly (u i j) a b))
    (fun a b ↦ evalTensorPoly (pderivX (v i j)) a b) +
  rectInner mesh i j (fun a b ↦ f₂ (evalTensorPoly (u i j) a b))
    (fun a b ↦ evalTensorPoly (pderivY (v i j)) a b) -
  (eastInner mesh i j (flux .east 1 0) vij + westInner mesh i j (flux .west (-1) 0) vij +
   northInner mesh i j (flux .north 0 1) vij + southInner mesh i j (flux .south 0 (-1)) vij)
theorem ldgC_def (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u v : LDGSpace N M k) : ldgC mesh f₁ f₂ α ω u v = fun i j ↦ ldgC mesh f₁ f₂ α ω u v i j :=
  rfl
@[simp, grind =] theorem ldgC_apply (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u v : LDGSpace N M k) (i : Fin N) (j : Fin M) : ldgC mesh f₁ f₂ α ω u v i j =
      let flux (f : RectFace) (nx ny a b : ℝ) := llfFluxNormal f₁ f₂ nx ny
        (α (evalTensorPoly (u i j) a b) (convOutTrace mesh ω u i j f a b) nx ny)
        (evalTensorPoly (u i j) a b) (convOutTrace mesh ω u i j f a b);
      let vij := fun a b ↦ evalTensorPoly (v i j) a b;
      rectInner mesh i j (fun a b ↦ f₁ (evalTensorPoly (u i j) a b))
        (fun a b ↦ evalTensorPoly (pderivX (v i j)) a b) +
      rectInner mesh i j (fun a b ↦ f₂ (evalTensorPoly (u i j) a b))
        (fun a b ↦ evalTensorPoly (pderivY (v i j)) a b) -
      (eastInner mesh i j (flux .east 1 0) vij + westInner mesh i j (flux .west (-1) 0) vij +
       northInner mesh i j (flux .north 0 1) vij + southInner mesh i j (flux .south 0 (-1)) vij) :=
  rfl
/-- Local LDG reaction form `H_{□_{ij}}(u, v) = (h(u), v)_{□_{ij}}` (Eq. (2.7)). -/
noncomputable def ldgH (h : ℝ → ℝ) (u v : LDGSpace N M k) (i : Fin N) (j : Fin M) : ℝ :=
  rectInner mesh i j (fun a b ↦ h (evalTensorPoly (u i j) a b))
    (fun a b ↦ evalTensorPoly (v i j) a b)
theorem ldgH_def (h : ℝ → ℝ) (u v : LDGSpace N M k) : ldgH mesh h u v = fun i j ↦
    rectInner mesh i j (fun a b ↦ h (evalTensorPoly (u i j) a b))
      (fun a b ↦ evalTensorPoly (v i j) a b) := rfl
@[simp, grind =] theorem ldgH_apply (h : ℝ → ℝ) (u v : LDGSpace N M k) (i : Fin N) (j : Fin M) :
    ldgH mesh h u v i j = rectInner mesh i j (fun a b ↦ h (evalTensorPoly (u i j) a b))
      (fun a b ↦ evalTensorPoly (v i j) a b) := rfl
/-- Local LDG diffusive form `D_{□_{ij}}(q₁, q₂, v)` (Eq. (2.8)). -/
noncomputable def ldgD (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ) (u q₁ q₂ v : LDGSpace N M k)
    (i : Fin N) (j : Fin M) : ℝ :=
  let gf (g : ℝ → ℝ → ℝ) (f : RectFace) (a b : ℝ) :=
    g (altQ₁ mesh ω u q₁ i j f a b) (altQ₂ mesh ω u q₂ i j f a b);
  let vij := fun a b ↦ evalTensorPoly (v i j) a b;
  (-rectInner mesh i j (fun a b ↦ g₁ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b))
      (fun a b ↦ evalTensorPoly (pderivX (v i j)) a b) -
    rectInner mesh i j (fun a b ↦ g₂ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b))
      (fun a b ↦ evalTensorPoly (pderivY (v i j)) a b)) +
  (eastInner mesh i j (gf g₁ .east) vij - westInner mesh i j (gf g₁ .west) vij) +
  (northInner mesh i j (gf g₂ .north) vij - southInner mesh i j (gf g₂ .south) vij)
theorem ldgD_def (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ) (u q₁ q₂ v : LDGSpace N M k) :
    ldgD mesh g₁ g₂ ω u q₁ q₂ v = fun i j ↦ ldgD mesh g₁ g₂ ω u q₁ q₂ v i j := rfl
@[simp, grind =] theorem ldgD_apply (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u q₁ q₂ v : LDGSpace N M k) (i : Fin N) (j : Fin M) : ldgD mesh g₁ g₂ ω u q₁ q₂ v i j =
      let gf (g : ℝ → ℝ → ℝ) (f : RectFace) (a b : ℝ) :=
        g (altQ₁ mesh ω u q₁ i j f a b) (altQ₂ mesh ω u q₂ i j f a b);
      let vij := fun a b ↦ evalTensorPoly (v i j) a b;
      (-rectInner mesh i j
          (fun a b ↦ g₁ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b))
          (fun a b ↦ evalTensorPoly (pderivX (v i j)) a b) -
        rectInner mesh i j
          (fun a b ↦ g₂ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b))
          (fun a b ↦ evalTensorPoly (pderivY (v i j)) a b)) +
      (eastInner mesh i j (gf g₁ .east) vij - westInner mesh i j (gf g₁ .west) vij) +
      (northInner mesh i j (gf g₂ .north) vij - southInner mesh i j (gf g₂ .south) vij) := rfl
/-- Local LDG horizontal gradient form `K¹_{□_{ij}}(u, r₁)` (Eq. (2.9)). -/
noncomputable def ldgK1 (ω : ℝ → ℝ → ℝ) (u r₁ : LDGSpace N M k) (i : Fin N) (j : Fin M) : ℝ :=
  -rectInner mesh i j (fun a b ↦ evalTensorPoly (u i j) a b)
    (fun a b ↦ evalTensorPoly (pderivX (r₁ i j)) a b) +
  eastInner mesh i j (altU mesh ω u i j .east) (fun a b ↦ evalTensorPoly (r₁ i j) a b) -
  westInner mesh i j (altU mesh ω u i j .west) (fun a b ↦ evalTensorPoly (r₁ i j) a b)
theorem ldgK1_def (ω : ℝ → ℝ → ℝ) (u r₁ : LDGSpace N M k) :
    ldgK1 mesh ω u r₁ = fun i j ↦ ldgK1 mesh ω u r₁ i j := rfl
@[simp, grind =] theorem ldgK1_apply (ω : ℝ → ℝ → ℝ) (u r₁ : LDGSpace N M k)
    (i : Fin N) (j : Fin M) : ldgK1 mesh ω u r₁ i j =
      -rectInner mesh i j (fun a b ↦ evalTensorPoly (u i j) a b)
        (fun a b ↦ evalTensorPoly (pderivX (r₁ i j)) a b) +
      eastInner mesh i j (altU mesh ω u i j .east) (fun a b ↦ evalTensorPoly (r₁ i j) a b) -
      westInner mesh i j (altU mesh ω u i j .west) (fun a b ↦ evalTensorPoly (r₁ i j) a b) := rfl
/-- Local LDG vertical gradient form `K²_{□_{ij}}(u, r₂)` (Eq. (2.10)). -/
noncomputable def ldgK2 (ω : ℝ → ℝ → ℝ) (u r₂ : LDGSpace N M k) (i : Fin N) (j : Fin M) : ℝ :=
  -rectInner mesh i j (fun a b ↦ evalTensorPoly (u i j) a b)
    (fun a b ↦ evalTensorPoly (pderivY (r₂ i j)) a b) +
  northInner mesh i j (altU mesh ω u i j .north) (fun a b ↦ evalTensorPoly (r₂ i j) a b) -
  southInner mesh i j (altU mesh ω u i j .south) (fun a b ↦ evalTensorPoly (r₂ i j) a b)
theorem ldgK2_def (ω : ℝ → ℝ → ℝ) (u r₂ : LDGSpace N M k) :
    ldgK2 mesh ω u r₂ = fun i j ↦ ldgK2 mesh ω u r₂ i j := rfl
@[simp, grind =] theorem ldgK2_apply (ω : ℝ → ℝ → ℝ) (u r₂ : LDGSpace N M k)
    (i : Fin N) (j : Fin M) : ldgK2 mesh ω u r₂ i j =
      -rectInner mesh i j (fun a b ↦ evalTensorPoly (u i j) a b)
        (fun a b ↦ evalTensorPoly (pderivY (r₂ i j)) a b) +
      northInner mesh i j (altU mesh ω u i j .north) (fun a b ↦ evalTensorPoly (r₂ i j) a b) -
      southInner mesh i j (altU mesh ω u i j .south) (fun a b ↦ evalTensorPoly (r₂ i j) a b) := rfl
/-- Global LDG convective form `C(u, v)`. -/
noncomputable def globalLdgC (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u v : LDGSpace N M k) : ℝ := ∑ i : Fin N, ∑ j : Fin M, ldgC mesh f₁ f₂ α ω u v i j
theorem globalLdgC_def (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ) :
    globalLdgC mesh f₁ f₂ α ω = fun u v : LDGSpace N M k ↦
      ∑ i : Fin N, ∑ j : Fin M, ldgC mesh f₁ f₂ α ω u v i j := rfl
@[simp, grind =] theorem globalLdgC_apply (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ω : ℝ → ℝ → ℝ) (u v : LDGSpace N M k) :
    globalLdgC mesh f₁ f₂ α ω u v = ∑ i : Fin N, ∑ j : Fin M, ldgC mesh f₁ f₂ α ω u v i j := rfl
/-- Global LDG reaction form `H(u, v)`. -/
noncomputable def globalLdgH (h : ℝ → ℝ) (u v : LDGSpace N M k) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, ldgH mesh h u v i j
theorem globalLdgH_def (h : ℝ → ℝ) : globalLdgH mesh h =
    fun u v : LDGSpace N M k ↦ ∑ i : Fin N, ∑ j : Fin M, ldgH mesh h u v i j := rfl
@[simp, grind =] theorem globalLdgH_apply (h : ℝ → ℝ) (u v : LDGSpace N M k) :
    globalLdgH mesh h u v = ∑ i : Fin N, ∑ j : Fin M, ldgH mesh h u v i j := rfl
/-- Global LDG diffusive form `D(q₁, q₂, v)`. -/
noncomputable def globalLdgD (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u q₁ q₂ v : LDGSpace N M k) : ℝ := ∑ i : Fin N, ∑ j : Fin M, ldgD mesh g₁ g₂ ω u q₁ q₂ v i j
theorem globalLdgD_def (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ) : globalLdgD mesh g₁ g₂ ω =
    fun u q₁ q₂ v : LDGSpace N M k ↦ ∑ i : Fin N, ∑ j : Fin M, ldgD mesh g₁ g₂ ω u q₁ q₂ v i j :=
  rfl
@[simp, grind =] theorem globalLdgD_apply (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u q₁ q₂ v : LDGSpace N M k) : globalLdgD mesh g₁ g₂ ω u q₁ q₂ v =
      ∑ i : Fin N, ∑ j : Fin M, ldgD mesh g₁ g₂ ω u q₁ q₂ v i j := rfl
/-- Global LDG horizontal gradient form `K¹(u, r₁)`. -/
noncomputable def globalLdgK1 (ω : ℝ → ℝ → ℝ) (u r₁ : LDGSpace N M k) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, ldgK1 mesh ω u r₁ i j
theorem globalLdgK1_def (ω : ℝ → ℝ → ℝ) : globalLdgK1 mesh ω =
    fun u r₁ : LDGSpace N M k ↦ ∑ i : Fin N, ∑ j : Fin M, ldgK1 mesh ω u r₁ i j := rfl
@[simp, grind =] theorem globalLdgK1_apply (ω : ℝ → ℝ → ℝ) (u r₁ : LDGSpace N M k) :
    globalLdgK1 mesh ω u r₁ = ∑ i : Fin N, ∑ j : Fin M, ldgK1 mesh ω u r₁ i j := rfl
/-- Global LDG vertical gradient form `K²(u, r₂)`. -/
noncomputable def globalLdgK2 (ω : ℝ → ℝ → ℝ) (u r₂ : LDGSpace N M k) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, ldgK2 mesh ω u r₂ i j
theorem globalLdgK2_def (ω : ℝ → ℝ → ℝ) : globalLdgK2 mesh ω =
    fun u r₂ : LDGSpace N M k ↦ ∑ i : Fin N, ∑ j : Fin M, ldgK2 mesh ω u r₂ i j := rfl
@[simp, grind =] theorem globalLdgK2_apply (ω : ℝ → ℝ → ℝ) (u r₂ : LDGSpace N M k) :
    globalLdgK2 mesh ω u r₂ = ∑ i : Fin N, ∑ j : Fin M, ldgK2 mesh ω u r₂ i j := rfl
end VariationalForms

end FluxesAndForms

/-! ### Consistency and Integration-by-Parts Identities -/

section Consistency

private lemma integrableOn_uIoc_of_continuous {xa xb ya yb : ℝ} (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2)) :
    MeasureTheory.IntegrableOn (Function.uncurry φ) (Set.uIoc xa xb ×ˢ Set.uIoc ya yb) :=
  ((hφ.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
private lemma intervalIntegrable_inner_x {xa xb ya yb : ℝ} (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2)) :
    IntervalIntegrable (fun b ↦ ∫ a in xa..xb, φ a b) MeasureTheory.volume ya yb := by
  have hint := integrableOn_uIoc_of_continuous (xa := xa) (xb := xb) (ya := ya) (yb := yb) φ hφ
  change MeasureTheory.Integrable _ (MeasureTheory.volume.restrict _) at hint
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict] at hint
  rw [intervalIntegrable_iff]; simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hint.integral_prod_right.smul (if xa ≤ xb then (1 : ℝ) else -1)
private lemma intervalIntegrable_inner_y {xa xb ya yb : ℝ} (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2)) :
    IntervalIntegrable (fun a ↦ ∫ b in ya..yb, φ a b) MeasureTheory.volume xa xb := by
  have hint := integrableOn_uIoc_of_continuous (xa := xa) (xb := xb) (ya := ya) (yb := yb) φ hφ
  change MeasureTheory.Integrable _ (MeasureTheory.volume.restrict _) at hint
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict] at hint
  rw [intervalIntegrable_iff]; simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hint.integral_prod_left.smul (if ya ≤ yb then (1 : ℝ) else -1)
private lemma rectInner_ibp_x {xa xb ya yb : ℝ} {F dFx v dvx : ℝ → ℝ → ℝ}
    (hF : Continuous (fun q : ℝ × ℝ ↦ F q.1 q.2)) (hdFx : Continuous (fun q : ℝ × ℝ ↦ dFx q.1 q.2))
    (hv : Continuous (fun q : ℝ × ℝ ↦ v q.1 q.2)) (hdvx : Continuous (fun q : ℝ × ℝ ↦ dvx q.1 q.2))
    (hderivF : ∀ a b, HasDerivAt (fun a' ↦ F a' b) (dFx a b) a)
    (hderivv : ∀ a b, HasDerivAt (fun a' ↦ v a' b) (dvx a b) a) :
    -(∫ a in xa..xb, ∫ b in ya..yb, F a b * dvx a b) +
      (∫ b in ya..yb, F xb b * v xb b) - (∫ b in ya..yb, F xa b * v xa b) =
      ∫ a in xa..xb, ∫ b in ya..yb, dFx a b * v a b := by
  have hibp : ∀ b, (∫ a in xa..xb, F a b * dvx a b) =
      F xb b * v xb b - F xa b * v xa b - ∫ a in xa..xb, dFx a b * v a b := fun b ↦
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun a _ ↦ hderivF a b) (fun a _ ↦ hderivv a b)
      ((hdFx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hdvx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hFvb : Continuous (fun b ↦ F xb b * v xb b) :=
    (hF.comp (continuous_const.prodMk continuous_id)).mul
      (hv.comp (continuous_const.prodMk continuous_id))
  have hFva : Continuous (fun b ↦ F xa b * v xa b) :=
    (hF.comp (continuous_const.prodMk continuous_id)).mul
      (hv.comp (continuous_const.prodMk continuous_id))
  have hsub2 : (∫ b in ya..yb,
      (F xb b * v xb b - F xa b * v xa b) - ∫ a in xa..xb, dFx a b * v a b) =
      (∫ b in ya..yb, F xb b * v xb b - F xa b * v xa b) -
        ∫ b in ya..yb, ∫ a in xa..xb, dFx a b * v a b :=
    intervalIntegral.integral_sub ((hFvb.sub hFva).intervalIntegrable _ _)
      (intervalIntegrable_inner_x (fun a b ↦ dFx a b * v a b) (hdFx.mul hv))
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_of_continuous (fun a b ↦ F a b * dvx a b) (hF.mul hdvx)),
    MeasureTheory.intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_of_continuous (fun a b ↦ dFx a b * v a b) (hdFx.mul hv))]
  simp_rw [hibp]; rw [hsub2, intervalIntegral.integral_sub (hFvb.intervalIntegrable _ _)
    (hFva.intervalIntegrable _ _)]; ring
private lemma rectInner_ibp_y {xa xb ya yb : ℝ} {G dGy v dvy : ℝ → ℝ → ℝ}
    (hG : Continuous (fun q : ℝ × ℝ ↦ G q.1 q.2)) (hdGy : Continuous (fun q : ℝ × ℝ ↦ dGy q.1 q.2))
    (hv : Continuous (fun q : ℝ × ℝ ↦ v q.1 q.2)) (hdvy : Continuous (fun q : ℝ × ℝ ↦ dvy q.1 q.2))
    (hderivG : ∀ a b, HasDerivAt (fun b' ↦ G a b') (dGy a b) b)
    (hderivv : ∀ a b, HasDerivAt (fun b' ↦ v a b') (dvy a b) b) :
    -(∫ a in xa..xb, ∫ b in ya..yb, G a b * dvy a b) +
      (∫ a in xa..xb, G a yb * v a yb) - (∫ a in xa..xb, G a ya * v a ya) =
      ∫ a in xa..xb, ∫ b in ya..yb, dGy a b * v a b := by
  have hibp : ∀ a, (∫ b in ya..yb, G a b * dvy a b) =
      G a yb * v a yb - G a ya * v a ya - ∫ b in ya..yb, dGy a b * v a b := fun a ↦
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun b _ ↦ hderivG a b) (fun b _ ↦ hderivv a b)
      ((hdGy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hdvy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hGvb : Continuous (fun a ↦ G a yb * v a yb) :=
    (hG.comp (continuous_id.prodMk continuous_const)).mul
      (hv.comp (continuous_id.prodMk continuous_const))
  have hGva : Continuous (fun a ↦ G a ya * v a ya) :=
    (hG.comp (continuous_id.prodMk continuous_const)).mul
      (hv.comp (continuous_id.prodMk continuous_const))
  have hsub2 : (∫ a in xa..xb,
      (G a yb * v a yb - G a ya * v a ya) - ∫ b in ya..yb, dGy a b * v a b) =
      (∫ a in xa..xb, G a yb * v a yb - G a ya * v a ya) -
        ∫ a in xa..xb, ∫ b in ya..yb, dGy a b * v a b :=
    intervalIntegral.integral_sub ((hGvb.sub hGva).intervalIntegrable _ _)
      (intervalIntegrable_inner_y (fun a b ↦ dGy a b * v a b) (hdGy.mul hv))
  simp_rw [hibp]; rw [hsub2, intervalIntegral.integral_sub (hGvb.intervalIntegrable _ _)
    (hGva.intervalIntegrable _ _)]; ring
private lemma contDiff_one_partial_continuous {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    ((∀ a b, HasDerivAt (fun a' ↦ G a' b) (curriedPartialX G a b) a) ∧
      Continuous (fun q : ℝ × ℝ ↦ curriedPartialX G q.1 q.2)) ∧
    ((∀ a b, HasDerivAt (fun b' ↦ G a b') (curriedPartialY G a b) b) ∧
      Continuous (fun q : ℝ × ℝ ↦ curriedPartialY G q.1 q.2)) := by
  have hdx : ∀ a b, HasDerivAt (fun a' ↦ G a' b)
      ((fderiv ℝ (Function.uncurry G) (a, b)) (1, 0)) a := fun a b ↦ by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      (hG.differentiable one_ne_zero (a, b)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  have hdy : ∀ a b, HasDerivAt (fun b' ↦ G a b')
      ((fderiv ℝ (Function.uncurry G) (a, b)) (0, 1)) b := fun a b ↦ by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      (hG.differentiable one_ne_zero (a, b)).hasFDerivAt.comp_hasDerivAt b
        ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  have ex : ∀ a b, curriedPartialX G a b = (fderiv ℝ (Function.uncurry G) (a, b)) (1, 0) :=
    fun a b ↦ curriedPartialX_eq_of_hasDerivAt (hdx a b)
  have ey : ∀ a b, curriedPartialY G a b = (fderiv ℝ (Function.uncurry G) (a, b)) (0, 1) :=
    fun a b ↦ curriedPartialY_eq_of_hasDerivAt (hdy a b)
  refine ⟨⟨fun a b ↦ ex a b ▸ hdx a b, ?_⟩, ⟨fun a b ↦ ey a b ▸ hdy a b, ?_⟩⟩ <;>
    [simp_rw [ex]; simp_rw [ey]] <;>
    exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma rectInner_ibp_div2D {N M k : ℕ} (mesh : RectMesh N M) (i : Fin N) (j : Fin M)
    (v : TensorPoly2D k) (F₁ F₂ : ℝ → ℝ → ℝ)
    (hF₁ : ContDiff ℝ 1 (Function.uncurry F₁)) (hF₂ : ContDiff ℝ 1 (Function.uncurry F₂)) :
    (-rectInner mesh i j F₁ (fun a b ↦ evalTensorPoly (pderivX v) a b) -
      rectInner mesh i j F₂ (fun a b ↦ evalTensorPoly (pderivY v) a b)) +
      ((∫ b in mesh.y j.castSucc..mesh.y j.succ,
          F₁ (mesh.x i.succ) b * evalTensorPoly v (mesh.x i.succ) b) -
        ∫ b in mesh.y j.castSucc..mesh.y j.succ,
          F₁ (mesh.x i.castSucc) b * evalTensorPoly v (mesh.x i.castSucc) b) +
      ((∫ a in mesh.x i.castSucc..mesh.x i.succ,
          F₂ a (mesh.y j.succ) * evalTensorPoly v a (mesh.y j.succ)) -
        ∫ a in mesh.x i.castSucc..mesh.x i.succ,
          F₂ a (mesh.y j.castSucc) * evalTensorPoly v a (mesh.y j.castSucc)) =
      rectInner mesh i j (curriedDiv2D F₁ F₂) (fun a b ↦ evalTensorPoly v a b) := by
  obtain ⟨⟨hdF₁, hcontdF₁⟩, _⟩ := contDiff_one_partial_continuous hF₁
  obtain ⟨_, ⟨hdF₂, hcontdF₂⟩⟩ := contDiff_one_partial_continuous hF₂
  have hIBPx := rectInner_ibp_x (xa := mesh.x i.castSucc) (xb := mesh.x i.succ)
    (ya := mesh.y j.castSucc) (yb := mesh.y j.succ) hF₁.continuous hcontdF₁
    (continuous_evalTensorPoly v) (continuous_evalTensorPoly (pderivX v)) hdF₁
    (hasDerivAt_evalTensorPoly_x v)
  have hIBPy := rectInner_ibp_y (xa := mesh.x i.castSucc) (xb := mesh.x i.succ)
    (ya := mesh.y j.castSucc) (yb := mesh.y j.succ) hF₂.continuous hcontdF₂
    (continuous_evalTensorPoly v) (continuous_evalTensorPoly (pderivY v)) hdF₂
    (hasDerivAt_evalTensorPoly_y v)
  have hsplit : rectInner mesh i j (curriedDiv2D F₁ F₂) (fun a b ↦ evalTensorPoly v a b) =
      rectInner mesh i j (curriedPartialX F₁) (fun a b ↦ evalTensorPoly v a b) +
        rectInner mesh i j (curriedPartialY F₂) (fun a b ↦ evalTensorPoly v a b) := by
    simp only [rectInner_apply]
    simp_rw [show ∀ a : ℝ, (∫ b in mesh.y j.castSucc..mesh.y j.succ,
          curriedDiv2D F₁ F₂ a b * evalTensorPoly v a b) =
        (∫ b in mesh.y j.castSucc..mesh.y j.succ, curriedPartialX F₁ a b * evalTensorPoly v a b) +
        (∫ b in mesh.y j.castSucc..mesh.y j.succ,
          curriedPartialY F₂ a b * evalTensorPoly v a b) from fun a ↦ by
      simp_rw [curriedDiv2D_apply, add_mul]
      exact intervalIntegral.integral_add
        (((hcontdF₁.mul (continuous_evalTensorPoly v)).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (((hcontdF₂.mul (continuous_evalTensorPoly v)).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_add
      (intervalIntegrable_inner_y (fun a b ↦ curriedPartialX F₁ a b * evalTensorPoly v a b)
        (hcontdF₁.mul (continuous_evalTensorPoly v)))
      (intervalIntegrable_inner_y (fun a b ↦ curriedPartialY F₂ a b * evalTensorPoly v a b)
        (hcontdF₂.mul (continuous_evalTensorPoly v)))
  simp only [rectInner_apply] at hsplit ⊢; rw [hsplit, ← hIBPx, ← hIBPy]; ring
/-- **Integration-by-parts consistency of `K¹_{□_{ij}}`**: when cell polynomials match across the
west face (if interior) and agree with `ω` on `∂Ω`, `ldgK1` equals `(u_x, r₁)_{□_{ij}}`. -/
theorem ldgK1_eq_rectInner_derivX_of_continuous_bc {N M k : ℕ} (mesh : RectMesh N M)
    (ω : ℝ → ℝ → ℝ) (u r₁ : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (hWest : ∀ h : 0 < i.val, ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      eastInTrace mesh u ⟨i.val - 1, by omega⟩ j b = westInTrace mesh u i j b)
    (hWestBC : i.val = 0 → ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      westInTrace mesh u i j b = ω (mesh.x i.castSucc) b)
    (hEastBC : i.val + 1 = N → ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      eastInTrace mesh u i j b = ω (mesh.x i.succ) b) :
    ldgK1 mesh ω u r₁ i j = rectInner mesh i j (ldgEval mesh (ldgDerivX u)) (ldgEval mesh r₁) := by
  have hE : eastInner mesh i j (altU mesh ω u i j .east) (fun a b ↦ evalTensorPoly (r₁ i j) a b) =
      ∫ b in mesh.y j.castSucc..mesh.y j.succ,
        evalTensorPoly (u i j) (mesh.x i.succ) b * evalTensorPoly (r₁ i j) (mesh.x i.succ) b := by
    refine intervalIntegral.integral_congr fun b hb ↦ ?_
    rw [Set.uIcc_of_le (mesh.hy.apply_castSucc_lt_succ j).le] at hb
    rw [altU_apply]; dsimp only
    split_ifs with hi <;>
      [rw [eastInTrace_apply]; rw [← hEastBC (by omega) b hb, eastInTrace_apply]]
  have hW : westInner mesh i j (altU mesh ω u i j .west) (fun a b ↦ evalTensorPoly (r₁ i j) a b) =
      ∫ b in mesh.y j.castSucc..mesh.y j.succ,
        evalTensorPoly (u i j) (mesh.x i.castSucc) b *
          evalTensorPoly (r₁ i j) (mesh.x i.castSucc) b := by
    refine intervalIntegral.integral_congr fun b hb ↦ ?_
    rw [Set.uIcc_of_le (mesh.hy.apply_castSucc_lt_succ j).le] at hb
    rw [altU_apply]; dsimp only
    split_ifs with hi <;> [rw [hWest hi b hb, westInTrace_apply];
      rw [← hWestBC (by omega) b hb, westInTrace_apply]]
  rw [ldgK1_apply, hE, hW, rectInner_ldgEval_eq, rectInner_apply, rectInner_apply]
  simp only [ldgDerivX_apply]
  exact rectInner_ibp_x (continuous_evalTensorPoly (u i j))
    (continuous_evalTensorPoly (pderivX (u i j))) (continuous_evalTensorPoly (r₁ i j))
    (continuous_evalTensorPoly (pderivX (r₁ i j))) (hasDerivAt_evalTensorPoly_x (u i j))
    (hasDerivAt_evalTensorPoly_x (r₁ i j))
/-- **Integration-by-parts consistency of `K²_{□_{ij}}`**: when cell polynomials match across the
south face (if interior) and agree with `ω` on `∂Ω`, `ldgK2` equals `(u_y, r₂)_{□_{ij}}`. -/
theorem ldgK2_eq_rectInner_derivY_of_continuous_bc {N M k : ℕ} (mesh : RectMesh N M)
    (ω : ℝ → ℝ → ℝ) (u r₂ : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (hSouth : ∀ h : 0 < j.val, ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      northInTrace mesh u i ⟨j.val - 1, by omega⟩ a = southInTrace mesh u i j a)
    (hSouthBC : j.val = 0 → ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      southInTrace mesh u i j a = ω a (mesh.y j.castSucc))
    (hNorthBC : j.val + 1 = M → ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      northInTrace mesh u i j a = ω a (mesh.y j.succ)) :
    ldgK2 mesh ω u r₂ i j = rectInner mesh i j (ldgEval mesh (ldgDerivY u)) (ldgEval mesh r₂) := by
  have hN : northInner mesh i j (altU mesh ω u i j .north)
      (fun a b ↦ evalTensorPoly (r₂ i j) a b) =
      ∫ a in mesh.x i.castSucc..mesh.x i.succ,
        evalTensorPoly (u i j) a (mesh.y j.succ) * evalTensorPoly (r₂ i j) a (mesh.y j.succ) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [Set.uIcc_of_le (mesh.hx.apply_castSucc_lt_succ i).le] at ha
    rw [altU_apply]; dsimp only
    split_ifs with hj <;>
      [rw [northInTrace_apply]; rw [← hNorthBC (by omega) a ha, northInTrace_apply]]
  have hS : southInner mesh i j (altU mesh ω u i j .south)
      (fun a b ↦ evalTensorPoly (r₂ i j) a b) =
      ∫ a in mesh.x i.castSucc..mesh.x i.succ,
        evalTensorPoly (u i j) a (mesh.y j.castSucc) *
          evalTensorPoly (r₂ i j) a (mesh.y j.castSucc) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [Set.uIcc_of_le (mesh.hx.apply_castSucc_lt_succ i).le] at ha
    rw [altU_apply]; dsimp only
    split_ifs with hj <;>
      [rw [hSouth hj a ha, southInTrace_apply]; rw [← hSouthBC (by omega) a ha, southInTrace_apply]]
  rw [ldgK2_apply, hN, hS, rectInner_ldgEval_eq, rectInner_apply, rectInner_apply]
  simp only [ldgDerivY_apply]
  exact rectInner_ibp_y (continuous_evalTensorPoly (u i j))
    (continuous_evalTensorPoly (pderivY (u i j))) (continuous_evalTensorPoly (r₂ i j))
    (continuous_evalTensorPoly (pderivY (r₂ i j))) (hasDerivAt_evalTensorPoly_y (u i j))
    (hasDerivAt_evalTensorPoly_y (r₂ i j))
/-- **Integration-by-parts consistency of `D_{□_{ij}}`**: for `C¹` diffusion fluxes `(g₁, g₂)`,
when `q₁, q₂` are continuous across east/north interior faces and `u = ω` on east/north domain
boundaries (so penalties vanish), `ldgD` equals `(div G(q₁, q₂), v)_{□_{ij}}`. -/
theorem ldgD_eq_rectInner_div_of_continuous {N M k : ℕ} (mesh : RectMesh N M)
    (g₁ g₂ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ) (u q₁ q₂ v : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (hg₁ : ContDiff ℝ 1 (Function.uncurry g₁)) (hg₂ : ContDiff ℝ 1 (Function.uncurry g₂))
    (hEastQ1 : ∀ h : i.val + 1 < N, ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      westInTrace mesh q₁ ⟨i.val + 1, h⟩ j b = eastInTrace mesh q₁ i j b)
    (hEastQ2 : ∀ h : i.val + 1 < N, ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      westInTrace mesh q₂ ⟨i.val + 1, h⟩ j b = eastInTrace mesh q₂ i j b)
    (hNorthQ1 : ∀ h : j.val + 1 < M, ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      southInTrace mesh q₁ i ⟨j.val + 1, h⟩ a = northInTrace mesh q₁ i j a)
    (hNorthQ2 : ∀ h : j.val + 1 < M, ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      southInTrace mesh q₂ i ⟨j.val + 1, h⟩ a = northInTrace mesh q₂ i j a)
    (hEastBC : i.val + 1 = N → ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      eastInTrace mesh u i j b = ω (mesh.x i.succ) b)
    (hNorthBC : j.val + 1 = M → ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      northInTrace mesh u i j a = ω a (mesh.y j.succ)) :
    ldgD mesh g₁ g₂ ω u q₁ q₂ v i j =
      rectInner mesh i j
        (curriedDiv2D
          (fun a b ↦ g₁ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b))
          (fun a b ↦ g₂ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b)))
        (fun a b ↦ evalTensorPoly (v i j) a b) := by
  let G₁ : ℝ → ℝ → ℝ := fun a b ↦ g₁ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b)
  let G₂ : ℝ → ℝ → ℝ := fun a b ↦ g₂ (evalTensorPoly (q₁ i j) a b) (evalTensorPoly (q₂ i j) a b)
  have hpair : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
      (evalTensorPoly (q₁ i j) q.1 q.2, evalTensorPoly (q₂ i j) q.1 q.2)) :=
    (contDiff_evalTensorPoly (q₁ i j) 1).prodMk (contDiff_evalTensorPoly (q₂ i j) 1)
  have hE : eastInner mesh i j
      (fun a b ↦ g₁ (altQ₁ mesh ω u q₁ i j .east a b) (altQ₂ mesh ω u q₂ i j .east a b))
      (fun a b ↦ evalTensorPoly (v i j) a b) =
      ∫ b in mesh.y j.castSucc..mesh.y j.succ,
        G₁ (mesh.x i.succ) b * evalTensorPoly (v i j) (mesh.x i.succ) b := by
    rw [eastInner_apply]; refine intervalIntegral.integral_congr fun b hb ↦ ?_
    rw [Set.uIcc_of_le (mesh.hy.apply_castSucc_lt_succ j).le] at hb
    rw [altQ₁_apply, altQ₂_apply]; dsimp only; split_ifs with hi
    · rw [hEastQ1 hi b hb, hEastQ2 hi b hb, eastInTrace_apply, eastInTrace_apply]
    · simp only [hEastBC (by omega) b hb, sub_self, zero_div, add_zero, eastInTrace_apply]; rfl
  have hN : northInner mesh i j
      (fun a b ↦ g₂ (altQ₁ mesh ω u q₁ i j .north a b) (altQ₂ mesh ω u q₂ i j .north a b))
      (fun a b ↦ evalTensorPoly (v i j) a b) =
      ∫ a in mesh.x i.castSucc..mesh.x i.succ,
        G₂ a (mesh.y j.succ) * evalTensorPoly (v i j) a (mesh.y j.succ) := by
    rw [northInner_apply]; refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [Set.uIcc_of_le (mesh.hx.apply_castSucc_lt_succ i).le] at ha
    rw [altQ₁_apply, altQ₂_apply]; dsimp only; split_ifs with hj
    · rw [hNorthQ1 hj a ha, hNorthQ2 hj a ha, northInTrace_apply, northInTrace_apply]
    · simp only [hNorthBC (by omega) a ha, sub_self, zero_div, add_zero, northInTrace_apply]; rfl
  rw [ldgD_apply]; dsimp only; rw [hE, hN, westInner_apply, southInner_apply]
  simp only [altQ₁_apply, altQ₂_apply, westInTrace_apply, southInTrace_apply]
  exact rectInner_ibp_div2D mesh i j (v i j) G₁ G₂ (hg₁.comp hpair) (hg₂.comp hpair)
private lemma llfFlux_edge_eq {f₁ f₂ : ℝ → ℝ} (α : ℝ → ℝ → ℝ → ℝ → ℝ) {a b nx ny : ℝ}
    (hle : a ≤ b) (uIn uOut v : ℝ → ℝ) (h : ∀ t ∈ Set.Icc a b, uOut t = uIn t) :
    (∫ t in a..b, llfFluxNormal f₁ f₂ nx ny (α (uIn t) (uOut t) nx ny) (uIn t) (uOut t) * v t) =
      ∫ t in a..b, (f₁ (uIn t) * nx + f₂ (uIn t) * ny) * v t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hle] at ht; rw [h t ht, llfFluxNormal_consistent]
/-- **Integration-by-parts consistency of `C_{□_{ij}}`**: for `C¹` convective fluxes `(f₁, f₂)`,
when `u` matches neighboring traces and `ω` on the faces of cell `(i, j)`, `ldgC` equals
`-(div F(u), v)_{□_{ij}}`. -/
theorem ldgC_eq_neg_rectInner_div_of_continuous {N M k : ℕ} (mesh : RectMesh N M)
    (f₁ f₂ : ℝ → ℝ) (α : ℝ → ℝ → ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (u v : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hEast : ∀ h : i.val + 1 < N, ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      westInTrace mesh u ⟨i.val + 1, h⟩ j b = eastInTrace mesh u i j b)
    (hWest : ∀ h : 0 < i.val, ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      eastInTrace mesh u ⟨i.val - 1, by omega⟩ j b = westInTrace mesh u i j b)
    (hNorth : ∀ h : j.val + 1 < M, ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      southInTrace mesh u i ⟨j.val + 1, h⟩ a = northInTrace mesh u i j a)
    (hSouth : ∀ h : 0 < j.val, ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      northInTrace mesh u i ⟨j.val - 1, by omega⟩ a = southInTrace mesh u i j a)
    (hEastBC : i.val + 1 = N → ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      eastInTrace mesh u i j b = ω (mesh.x i.succ) b)
    (hWestBC : i.val = 0 → ∀ b ∈ Set.Icc (mesh.y j.castSucc) (mesh.y j.succ),
      westInTrace mesh u i j b = ω (mesh.x i.castSucc) b)
    (hNorthBC : j.val + 1 = M → ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      northInTrace mesh u i j a = ω a (mesh.y j.succ))
    (hSouthBC : j.val = 0 → ∀ a ∈ Set.Icc (mesh.x i.castSucc) (mesh.x i.succ),
      southInTrace mesh u i j a = ω a (mesh.y j.castSucc)) :
    ldgC mesh f₁ f₂ α ω u v i j =
      -rectInner mesh i j
        (curriedDiv2D (fun a b ↦ f₁ (evalTensorPoly (u i j) a b))
          (fun a b ↦ f₂ (evalTensorPoly (u i j) a b)))
        (fun a b ↦ evalTensorPoly (v i j) a b) := by
  let F₁ : ℝ → ℝ → ℝ := fun a b ↦ f₁ (evalTensorPoly (u i j) a b)
  let F₂ : ℝ → ℝ → ℝ := fun a b ↦ f₂ (evalTensorPoly (u i j) a b)
  let flux (f : RectFace) (nx ny a b : ℝ) := llfFluxNormal f₁ f₂ nx ny
    (α (evalTensorPoly (u i j) a b) (convOutTrace mesh ω u i j f a b) nx ny)
    (evalTensorPoly (u i j) a b) (convOutTrace mesh ω u i j f a b)
  have hy := (mesh.hy.apply_castSucc_lt_succ j).le
  have hx := (mesh.hx.apply_castSucc_lt_succ i).le
  have hE : eastInner mesh i j (flux .east 1 0) (fun a b ↦ evalTensorPoly (v i j) a b) =
      ∫ b in mesh.y j.castSucc..mesh.y j.succ,
        F₁ (mesh.x i.succ) b * evalTensorPoly (v i j) (mesh.x i.succ) b := by
    rw [eastInner_apply, llfFlux_edge_eq α hy _ _ _ fun b hb ↦ by
      simp only [convOutTrace_apply]; split_ifs with hi <;>
        [rw [hEast hi b hb, eastInTrace_apply]; rw [← hEastBC (by omega) b hb, eastInTrace_apply]]]
    simp [F₁]
  have hW : westInner mesh i j (flux .west (-1) 0) (fun a b ↦ evalTensorPoly (v i j) a b) =
      -(∫ b in mesh.y j.castSucc..mesh.y j.succ,
        F₁ (mesh.x i.castSucc) b * evalTensorPoly (v i j) (mesh.x i.castSucc) b) := by
    rw [westInner_apply, llfFlux_edge_eq α hy _ _ _ fun b hb ↦ by
      simp only [convOutTrace_apply]; split_ifs with hi <;>
        [rw [hWest hi b hb, westInTrace_apply]; rw [← hWestBC (by omega) b hb, westInTrace_apply]],
      ← intervalIntegral.integral_neg]; congr 1; ext b; simp [F₁]
  have hN : northInner mesh i j (flux .north 0 1) (fun a b ↦ evalTensorPoly (v i j) a b) =
      ∫ a in mesh.x i.castSucc..mesh.x i.succ,
        F₂ a (mesh.y j.succ) * evalTensorPoly (v i j) a (mesh.y j.succ) := by
    rw [northInner_apply, llfFlux_edge_eq α hx _ _ _ fun a ha ↦ by
      simp only [convOutTrace_apply]; split_ifs with hj <;>
        [rw [hNorth hj a ha, northInTrace_apply];
         rw [← hNorthBC (by omega) a ha, northInTrace_apply]]]
    simp [F₂]
  have hS : southInner mesh i j (flux .south 0 (-1)) (fun a b ↦ evalTensorPoly (v i j) a b) =
      -(∫ a in mesh.x i.castSucc..mesh.x i.succ,
        F₂ a (mesh.y j.castSucc) * evalTensorPoly (v i j) a (mesh.y j.castSucc)) := by
    rw [southInner_apply, llfFlux_edge_eq α hx _ _ _ fun a ha ↦ by
      simp only [convOutTrace_apply]; split_ifs with hj <;>
        [rw [hSouth hj a ha, southInTrace_apply];
         rw [← hSouthBC (by omega) a ha, southInTrace_apply]],
      ← intervalIntegral.integral_neg]; congr 1; ext a; simp [F₂]
  have hibp := rectInner_ibp_div2D mesh i j (v i j) F₁ F₂
    (hf₁.comp (contDiff_evalTensorPoly (u i j) 1)) (hf₂.comp (contDiff_evalTensorPoly (u i j) 1))
  rw [ldgC_apply]; dsimp only
  change rectInner mesh i j F₁ _ + rectInner mesh i j F₂ _ -
      (eastInner mesh i j (flux .east 1 0) _ + westInner mesh i j (flux .west (-1) 0) _ +
       northInner mesh i j (flux .north 0 1) _ + southInner mesh i j (flux .south 0 (-1)) _) = _
  rw [hE, hW, hN, hS]; linarith [hibp]
end Consistency

end Papers.arxiv_2410_02927
