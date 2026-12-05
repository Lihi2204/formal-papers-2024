module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.HpProjector
public import Papers.arxiv_2402_08912.GaussLobatto

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cellwise Right-Endpoint Gauss–Radau Projection and Approximation Bounds

This module formalizes the cellwise right-endpoint Gauss–Radau projection `gaussRadauProj` in
`dgSpace P k` on any one-dimensional partition `Partition1D a b N` for `arXiv:2402.08912v1`
(`\eqref{eq:J-1}`), constructed on each cell via `Approximation.legendreProjIcc` and
`Polynomial.legendre`, and establishes its variational existence and uniqueness, linearity,
polynomial reproduction, subpartition compatibility, `L^∞` stability, and cellwise
`L^∞` / `W^{1, ∞}` / `W^{2, ∞}` / `L^2` Taylor approximation error bounds.

## Main declarations

- `Papers.arxiv_2402_08912.cellGaussRadauPoly`, `gaussRadauProj`: cellwise polynomial and global
  DG element for the right-endpoint Gauss–Radau projection $P_h w$, with linearity, polynomial
  reproduction (`cellGaussRadauPoly_poly`, `gaussRadauProj_poly`), and subpartition compatibility
  (`cellGaussRadauPoly_coarseSubpartition`, `cellGaussRadauPoly_fineSubpartition`).
- `Papers.arxiv_2402_08912.IsGaussRadauProj`, `isGaussRadauProj_gaussRadauProj`,
  `eq_gaussRadauProj_of_isGaussRadauProj`, `existsUnique_isGaussRadauProj`: variational
  characterization (`\eqref{eq:J-1}`) and unique solvability in `dgSpace P k`.
- `Papers.arxiv_2402_08912.gaussRadauStabConst`, `abs_eval_cellGaussRadauPoly_le`: explicit
  mesh-independent `L^∞` stability constant $2k + 1$ and cellwise `L^∞` bound.
- `Papers.arxiv_2402_08912.gaussRadauErrInfConst0`, `gaussRadauErrInfConst1`,
  `gaussRadauErrInfConst2`, `abs_sub_cellGaussRadauPoly_le`, `cellNormSq_sub_gaussRadauProj_le`,
  `cellNorm_sub_gaussRadauProj_le`, `abs_deriv_sub_cellGaussRadauPoly_le`,
  `abs_deriv_deriv_sub_cellGaussRadauPoly_le`: explicit cellwise Taylor approximation bounds.

## Source correspondence

- Section 4.1 (`\label{eq:J-1}`, `lines 496–502`): cellwise right-endpoint Gauss–Radau projection
  $P_h w \in V_h$ satisfying $\int_{I_j} (P_h w) v \, \mathrm{d}x = \int_{I_j} w v \, \mathrm{d}x$
  for all $v \in \mathbb{P}_{k-1}(I_j)$ and $(P_h w)(x_j^-) = w(x_j^-)$.
- Section 4.2 (`lines 550–635`): cellwise approximation properties of $P_h w$ used in the proof of
  Lemma 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial Approximation
open scoped Topology ENNReal

/-! ### 1. Cellwise Gauss–Radau Polynomial and Global Projection `gaussRadauProj` -/

section Construction

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

private noncomputable def refGaussRadauPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) : ℝ[X] :=
  let p0 := Approximation.legendreProjIcc (k - 1) (fun t ↦ w (cellAffineFromRef P j t))
  p0 + Polynomial.C (leftLim w (P.node j.succ) - p0.eval 1) * Polynomial.legendre k

private lemma natDegree_refGaussRadauPoly_le (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    (refGaussRadauPoly P k w j).natDegree ≤ k :=
  (Polynomial.natDegree_add_le _ _).trans <| max_le
    ((Approximation.natDegree_legendreProjIcc_le (k - 1) _).trans (Nat.sub_le k 1))
    ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_legendre k).le)

private lemma eval_refGaussRadauPoly_one (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    (refGaussRadauPoly P k w j).eval 1 = leftLim w (P.node j.succ) := by
  dsimp [refGaussRadauPoly]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.legendre_eval_one]
  ring

/-- Cellwise degree-`≤ k` right-endpoint Gauss–Radau projection polynomial of `w` on cell `j`. -/
noncomputable def cellGaussRadauPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) : ℝ[X] :=
  let p0 := Approximation.legendreProjIcc (k - 1) (fun t ↦ w (cellAffineFromRef P j t))
  (p0 + Polynomial.C (leftLim w (P.node j.succ) - p0.eval 1) * Polynomial.legendre k).comp
    (cellToRefPoly P j)
/-- Definitional unfolding of `cellGaussRadauPoly`. -/
theorem cellGaussRadauPoly_def (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    cellGaussRadauPoly P k w j =
      (let p0 := Approximation.legendreProjIcc (k - 1) (fun t ↦ w (cellAffineFromRef P j t))
      p0 + Polynomial.C (leftLim w (P.node j.succ) - p0.eval 1) * Polynomial.legendre k).comp
        (cellToRefPoly P j) := by rfl

private lemma cellGaussRadauPoly_eq_ref_comp (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    cellGaussRadauPoly P k w j = (refGaussRadauPoly P k w j).comp (cellToRefPoly P j) := rfl

/-- Pointwise evaluation formula for `cellGaussRadauPoly`. -/
theorem eval_cellGaussRadauPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) (x : ℝ) :
    (cellGaussRadauPoly P k w j).eval x =
      let p0 := Approximation.legendreProjIcc (k - 1) (fun t ↦ w (cellAffineFromRef P j t))
      p0.eval (cellAffineToRef P j x) + (leftLim w (P.node j.succ) - p0.eval 1) *
        (Polynomial.legendre k).eval (cellAffineToRef P j x) := by
  rw [cellGaussRadauPoly_eq_ref_comp, Polynomial.eval_comp, eval_cellToRefPoly]
  dsimp [refGaussRadauPoly]; rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-- Natural-degree bound `(cellGaussRadauPoly P k w j).natDegree ≤ k`. -/
theorem natDegree_cellGaussRadauPoly_le (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    (cellGaussRadauPoly P k w j).natDegree ≤ k :=
  Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ (natDegree_refGaussRadauPoly_le P k w j)).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellToRefPoly_le P j)).trans (Nat.mul_one k).le)
/-- Membership `cellGaussRadauPoly P k w j ∈ Polynomial.degreeLE ℝ k`. -/
theorem cellGaussRadauPoly_mem_degreeLE (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    cellGaussRadauPoly P k w j ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_cellGaussRadauPoly_le P k w j))

/-- Exact right-endpoint trace `(cellGaussRadauPoly P k w j).eval (P.node j.succ)` equals
`leftLim w (P.node j.succ)`. -/
@[simp, grind =] theorem eval_cellGaussRadauPoly_succ (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    (cellGaussRadauPoly P k w j).eval (P.node j.succ) = leftLim w (P.node j.succ) := by
  rw [cellGaussRadauPoly_eq_ref_comp, Polynomial.eval_comp, eval_cellToRefPoly,
    cellAffineToRef_succ, eval_refGaussRadauPoly_one]
/-- When `w` is continuous on `P.closedCell j`, `(cellGaussRadauPoly P k w j).eval (P.node j.succ)`
equals `w (P.node j.succ)`. -/
theorem eval_cellGaussRadauPoly_succ_of_continuousOn (k : ℕ) {w : ℝ → ℝ} (j : Fin N)
    (hw : ContinuousOn w (P.closedCell j)) :
    (cellGaussRadauPoly P k w j).eval (P.node j.succ) = w (P.node j.succ) := by
  rw [eval_cellGaussRadauPoly_succ]
  exact leftLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ j)
    (by rwa [← Partition1D.closedCell_def])

/-- Global cellwise right-endpoint Gauss–Radau projection `P_h w : dgSpace P k`. -/
noncomputable def gaussRadauProj (k : ℕ) (w : ℝ → ℝ) : dgSpace P k :=
  ⟨piecewisePoly P (cellGaussRadauPoly P k w),
    piecewisePoly_mem_dgSpace P (cellGaussRadauPoly_mem_degreeLE P k w)⟩
/-- Unfolded function-level definition of `gaussRadauProj`. -/
theorem gaussRadauProj_coe_def (k : ℕ) (w : ℝ → ℝ) :
    (gaussRadauProj P k w : ℝ → ℝ) = piecewisePoly P (cellGaussRadauPoly P k w) := by rfl
@[simp, grind =] theorem dgCellPoly_gaussRadauProj (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    dgCellPoly P (gaussRadauProj P k w) j = cellGaussRadauPoly P k w j :=
  congr_fun (piecewisePoly_injective P (piecewisePoly_dgCellPoly P (gaussRadauProj P k w))) j
/-- On `P.cell j`, `(gaussRadauProj P k w).1` agrees with `(cellGaussRadauPoly P k w j).eval`. -/
theorem eqOn_gaussRadauProj_cell (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    Set.EqOn (gaussRadauProj P k w).1 (fun x ↦ (cellGaussRadauPoly P k w j).eval x) (P.cell j) :=
  eqOn_piecewisePoly_cell P (cellGaussRadauPoly P k w) j
/-- Left-hand trace exactness of `gaussRadauProj` at every cell right endpoint `P.node j.succ`. -/
@[simp, grind =] theorem leftLim_gaussRadauProj_succ (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    leftLim (gaussRadauProj P k w).1 (P.node j.succ) = leftLim w (P.node j.succ) := by
  rw [gaussRadauProj_coe_def, leftLim_piecewisePoly_succ, eval_cellGaussRadauPoly_succ]
/-- Right-hand trace of `gaussRadauProj` at `P.node j.castSucc` equals evaluation of
`cellGaussRadauPoly P k w j`. -/
@[simp, grind =] theorem rightLim_gaussRadauProj_castSucc (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    rightLim (gaussRadauProj P k w).1 (P.node j.castSucc) =
      (cellGaussRadauPoly P k w j).eval (P.node j.castSucc) := by
  rw [gaussRadauProj_coe_def, rightLim_piecewisePoly_castSucc]

end Construction

/-! ### 2. Variational Characterization (`\eqref{eq:J-1}`), Existence, and Uniqueness -/

section Variational

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Variational predicate `IsGaussRadauProj` for `\eqref{eq:J-1}`: `u ∈ V_h` is orthogonal to
all polynomials of degree `< k` against `w` on each cell `I_j` and matches `leftLim w (x_j)`. -/
def IsGaussRadauProj (k : ℕ) (w : ℝ → ℝ) (u : dgSpace P k) : Prop :=
  (∀ j : Fin N, ∀ v : ℝ[X], v.natDegree < k →
    cellInner P j u.1 (fun x ↦ v.eval x) = cellInner P j w (fun x ↦ v.eval x)) ∧
  ∀ j : Fin N, leftLim u.1 (P.node j.succ) = leftLim w (P.node j.succ)
/-- Definitional unfolding of `IsGaussRadauProj`. -/
theorem isGaussRadauProj_def (k : ℕ) (w : ℝ → ℝ) (u : dgSpace P k) :
    IsGaussRadauProj P k w u ↔
      (∀ j : Fin N, ∀ v : ℝ[X], v.natDegree < k →
        cellInner P j u.1 (fun x ↦ v.eval x) = cellInner P j w (fun x ↦ v.eval x)) ∧
      ∀ j : Fin N, leftLim u.1 (P.node j.succ) = leftLim w (P.node j.succ) := by rfl
@[simp, grind =] theorem isGaussRadauProj_iff (k : ℕ) (w : ℝ → ℝ) (u : dgSpace P k) :
    IsGaussRadauProj P k w u ↔
      (∀ j : Fin N, ∀ v : ℝ[X], v.natDegree < k →
        cellInner P j u.1 (fun x ↦ v.eval x) = cellInner P j w (fun x ↦ v.eval x)) ∧
      ∀ j : Fin N, leftLim u.1 (P.node j.succ) = leftLim w (P.node j.succ) := by rfl

/-- Every `HasCellTraces` function on `P` is integrable on each open cell `P.cell j`. -/
theorem HasCellTraces.integrableOn_cell {P : Partition1D a b N} {u : ℝ → ℝ}
    (hu : HasCellTraces P u) (j : Fin N) : IntegrableOn u (P.cell j) := by
  obtain ⟨g, hg_c, hg_eq⟩ := hu j
  exact ((hg_c.integrableOn_compact (P.isCompact_closedCell j)).mono_set
    (P.cell_subset_closedCell j)).congr_fun (fun x hx ↦ (hg_eq hx).symm) (P.measurableSet_cell j)

private lemma intervalIntegrable_ref_of_integrableOn_cell (j : Fin N) {w : ℝ → ℝ}
    (hw : IntegrableOn w (P.cell j)) :
    IntervalIntegrable (fun t ↦ w (cellAffineFromRef P j t)) volume (-1) 1 := by
  have hh_ne : P.cellLen j / 2 ≠ 0 := (half_pos (P.cellLen_pos j)).ne'
  have hivl : IntervalIntegrable w volume (P.node j.castSucc) (P.node j.succ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (P.node_castSucc_le_succ j)).mpr
      (by rwa [← Partition1D.cell_def])
  have hshift := hivl.comp_add_left (P.cellMid j)
  rw [P.node_castSucc_sub_cellMid j, P.node_succ_sub_cellMid j] at hshift
  have hscale := hshift.comp_mul_left (c := P.cellLen j / 2)
  rw [show -P.cellLen j / 2 = -(P.cellLen j / 2) by ring, neg_div, div_self hh_ne] at hscale
  simpa only [cellAffineFromRef_apply] using hscale

private lemma integral_legendre_mul_eval_eq_zero {k : ℕ} {q : ℝ[X]} (hq : q.natDegree < k) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre k).eval t * q.eval t = 0 := by
  have hproj0 : Approximation.legendreProjIcc (k - 1) (fun t ↦ (Polynomial.legendre k).eval t) =
      0 := by
    rw [Approximation.legendreProjIcc_def]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : k ≠ m := by have := Finset.mem_range.mp hm; omega
    rw [Approximation.legendreCoeffIcc_legendre, ite_eq_right_iff.mpr fun h ↦ (hmk h).elim,
      map_zero, zero_mul]
  have horth := Approximation.integral_sub_legendreProjIcc_mul_eval
    ((Polynomial.legendre k).continuous.intervalIntegrable (-1) 1) (p := k - 1) (q := q) (by omega)
  rw [hproj0] at horth
  simpa only [Polynomial.eval_zero, sub_zero] using horth

/-- Shifted cell Legendre polynomial `(Polynomial.legendre k).comp (cellToRefPoly P j)` is
orthogonal on `P.cell j` to every polynomial `v` with `v.natDegree < k`. -/
theorem cellInner_legendre_comp_cellToRefPoly_eq_zero (j : Fin N) {k : ℕ} {v : ℝ[X]}
    (hv : v.natDegree < k) :
    cellInner P j (fun x ↦ ((Polynomial.legendre k).comp (cellToRefPoly P j)).eval x)
      (fun x ↦ v.eval x) = 0 := by
  let q : ℝ[X] := v.comp (cellFromRefPoly P j)
  have hq : q.natDegree < k := Polynomial.natDegree_comp_le.trans_lt <|
    (Nat.mul_le_mul_left _ (natDegree_cellFromRefPoly_le P j)).trans_lt (by omega)
  rw [cellInner_eq_half_cellLen_mul_integral_ref]
  have hcongr : (fun t ↦ ((Polynomial.legendre k).comp (cellToRefPoly P j)).eval
        (cellAffineFromRef P j t) * v.eval (cellAffineFromRef P j t)) =
      fun t ↦ (Polynomial.legendre k).eval t * q.eval t := funext fun t ↦ by
    simp only [q, Polynomial.eval_comp, eval_cellToRefPoly, cellAffineToRef_fromRef,
      eval_cellFromRefPoly]
  rw [hcongr, integral_legendre_mul_eval_eq_zero hq, mul_zero]

/-- Single-cell orthogonality of `cellGaussRadauPoly`: for `IntegrableOn w (P.cell j)` and
`v.natDegree < k`, `cellInner` of `cellGaussRadauPoly P k w j` against `v` equals `cellInner` of
`w` against `v`. -/
theorem cellInner_cellGaussRadauPoly_eq (j : Fin N) {k : ℕ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (P.cell j)) {v : ℝ[X]} (hv : v.natDegree < k) :
    cellInner P j (fun x ↦ (cellGaussRadauPoly P k w j).eval x) (fun x ↦ v.eval x) =
      cellInner P j w (fun x ↦ v.eval x) := by
  let g : ℝ → ℝ := fun t ↦ w (cellAffineFromRef P j t)
  let p0 : ℝ[X] := Approximation.legendreProjIcc (k - 1) g
  let q : ℝ[X] := v.comp (cellFromRefPoly P j)
  have hq_lt : q.natDegree < k := Polynomial.natDegree_comp_le.trans_lt <|
    (Nat.mul_le_mul_left _ (natDegree_cellFromRefPoly_le P j)).trans_lt (by omega)
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    intervalIntegrable_ref_of_integrableOn_cell P j hw
  have horth0 := Approximation.integral_sub_legendreProjIcc_mul_eval hg_int (p := k - 1) (q := q)
    (by omega)
  have hi_p0 : IntervalIntegrable (fun t ↦ p0.eval t * q.eval t) volume (-1) 1 :=
    (p0.continuous.mul q.continuous).intervalIntegrable (-1) 1
  have hp0_eq : (∫ t in (-1 : ℝ)..1, p0.eval t * q.eval t) =
      ∫ t in (-1 : ℝ)..1, g t * q.eval t := by
    have hi_g : IntervalIntegrable (fun t ↦ g t * q.eval t) volume (-1) 1 :=
      hg_int.mul_continuousOn q.continuous.continuousOn
    have hsub : (fun t ↦ (g t - p0.eval t) * q.eval t) =
        fun t ↦ g t * q.eval t - p0.eval t * q.eval t := funext fun _ ↦ sub_mul _ _ _
    rw [hsub, intervalIntegral.integral_sub hi_g hi_p0] at horth0; linarith
  have hi_leg : IntervalIntegrable (fun t ↦ (leftLim w (P.node j.succ) - p0.eval 1) *
      ((Polynomial.legendre k).eval t * q.eval t)) volume (-1) 1 :=
    (continuous_const.mul ((Polynomial.legendre k).continuous.mul
      q.continuous)).intervalIntegrable (-1) 1
  rw [cellInner_eq_half_cellLen_mul_integral_ref, cellInner_eq_half_cellLen_mul_integral_ref]
  congr 1
  have hfun : (fun t ↦ (cellGaussRadauPoly P k w j).eval (cellAffineFromRef P j t) *
        v.eval (cellAffineFromRef P j t)) =
      fun t ↦ p0.eval t * q.eval t +
        (leftLim w (P.node j.succ) - p0.eval 1) * ((Polynomial.legendre k).eval t * q.eval t) :=
    funext fun t ↦ by
      rw [eval_cellGaussRadauPoly, cellAffineToRef_fromRef]
      dsimp only [p0, g, q]; simp only [Polynomial.eval_comp, eval_cellFromRefPoly]; ring
  rw [hfun, intervalIntegral.integral_add hi_p0 hi_leg, intervalIntegral.integral_const_mul,
    integral_legendre_mul_eval_eq_zero hq_lt, mul_zero, add_zero, hp0_eq]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [g, q, Polynomial.eval_comp, eval_cellFromRefPoly]

/-- Any polynomial `p` of degree `≤ k` orthogonal on `P.cell j` to all polynomials of degree `< k`
is a scalar multiple of `(Polynomial.legendre k).comp (cellToRefPoly P j)` determined by its right
endpoint value `p.eval (P.node j.succ)`. -/
theorem eq_C_mul_legendre_comp_of_cellInner_eq_zero (j : Fin N) {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (horth : ∀ v : ℝ[X], v.natDegree < k →
      cellInner P j (fun x ↦ p.eval x) (fun x ↦ v.eval x) = 0) :
    p = Polynomial.C (p.eval (P.node j.succ)) *
      (Polynomial.legendre k).comp (cellToRefPoly P j) := by
  let r : ℝ[X] := p.comp (cellFromRefPoly P j)
  have hr_deg : r.natDegree ≤ k := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ hp).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellFromRefPoly_le P j)).trans (Nat.mul_one k).le)
  have hr_coeff : ∀ m < k, Approximation.legendreCoeffIcc (fun t ↦ r.eval t) m = 0 := fun m hm ↦ by
    let v : ℝ[X] := (Polynomial.legendre m).comp (cellToRefPoly P j)
    have hv_le : v.natDegree ≤ m := Polynomial.natDegree_comp_le.trans <|
      (Nat.mul_le_mul_right _ (Polynomial.natDegree_legendre m).le).trans
        ((Nat.mul_le_mul_left _ (natDegree_cellToRefPoly_le P j)).trans (Nat.mul_one m).le)
    have h0 := horth v (hv_le.trans_lt hm)
    rw [cellInner_eq_half_cellLen_mul_integral_ref] at h0
    have hint0 : (∫ t in (-1 : ℝ)..1, r.eval t * (Polynomial.legendre m).eval t) = 0 := by
      have heq : (∫ t in (-1 : ℝ)..1,
            p.eval (cellAffineFromRef P j t) * v.eval (cellAffineFromRef P j t)) =
          ∫ t in (-1 : ℝ)..1, r.eval t * (Polynomial.legendre m).eval t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          simp only [r, v, Polynomial.eval_comp, eval_cellFromRefPoly, eval_cellToRefPoly,
            cellAffineToRef_fromRef]
      rw [heq] at h0
      exact (mul_eq_zero.mp h0).resolve_left (half_pos (P.cellLen_pos j)).ne'
    rw [Approximation.legendreCoeffIcc_def, hint0, mul_zero]
  have hr_eq : r = Polynomial.C (Approximation.legendreCoeffIcc (fun t ↦ r.eval t) k) *
      Polynomial.legendre k := by
    conv_lhs => rw [← Approximation.legendreProjIcc_poly hr_deg, Approximation.legendreProjIcc_def,
      Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun m hm ↦ by
      rw [hr_coeff m (Finset.mem_range.mp hm), map_zero, zero_mul]), zero_add]
  have hc_eq : Approximation.legendreCoeffIcc (fun t ↦ r.eval t) k = p.eval (P.node j.succ) := by
    have h1 := congr_arg (Polynomial.eval 1) hr_eq
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.legendre_eval_one, mul_one] at h1
    simpa only [r, Polynomial.eval_comp, eval_cellFromRefPoly, cellAffineFromRef_one] using h1.symm
  rw [hc_eq] at hr_eq
  apply Polynomial.funext; intro x
  have hx := congr_arg (Polynomial.eval (cellAffineToRef P j x)) hr_eq
  simpa only [r, Polynomial.eval_comp, eval_cellFromRefPoly, cellAffineFromRef_toRef,
    Polynomial.eval_mul, Polynomial.eval_C, eval_cellToRefPoly] using hx

/-- Existence for `\eqref{eq:J-1}`: when `w` is integrable on every cell `P.cell j`,
`gaussRadauProj P k w` satisfies `IsGaussRadauProj P k w`. -/
theorem isGaussRadauProj_gaussRadauProj {k : ℕ} {w : ℝ → ℝ}
    (hw : ∀ j : Fin N, IntegrableOn w (P.cell j)) :
    IsGaussRadauProj P k w (gaussRadauProj P k w) := by
  refine ⟨fun j v hv ↦ ?_, leftLim_gaussRadauProj_succ P k w⟩
  rw [cellInner_congr_eqOn P j (eqOn_gaussRadauProj_cell P k w j) (Set.eqOn_refl _ _)]
  exact cellInner_cellGaussRadauPoly_eq P j (hw j) hv
/-- `HasCellTraces` specialization of `isGaussRadauProj_gaussRadauProj`. -/
theorem isGaussRadauProj_gaussRadauProj_of_hasCellTraces {k : ℕ} {w : ℝ → ℝ}
    (hw : HasCellTraces P w) :
    IsGaussRadauProj P k w (gaussRadauProj P k w) :=
  isGaussRadauProj_gaussRadauProj P hw.integrableOn_cell

/-- Uniqueness for `\eqref{eq:J-1}`: any two elements of `dgSpace P k` satisfying
`IsGaussRadauProj P k w` are equal. -/
theorem eq_of_isGaussRadauProj {k : ℕ} {w : ℝ → ℝ} {u₁ u₂ : dgSpace P k}
    (hu₁ : IsGaussRadauProj P k w u₁) (hu₂ : IsGaussRadauProj P k w u₂) :
    u₁ = u₂ := by
  refine (dgSpaceEquivPoly P k).injective ?_
  ext j : 1; apply Subtype.ext; change dgCellPoly P u₁ j = dgCellPoly P u₂ j
  let q : ℝ[X] := dgCellPoly P u₁ j - dgCellPoly P u₂ j
  have hq_deg : q.natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_dgCellPoly_le P u₁ j) (natDegree_dgCellPoly_le P u₂ j))
  have hq_orth : ∀ v : ℝ[X], v.natDegree < k →
      cellInner P j (fun x ↦ q.eval x) (fun x ↦ v.eval x) = 0 := fun v hv ↦ by
    have h1 : IntegrableOn (fun x ↦ (dgCellPoly P u₁ j).eval x * v.eval x) (P.cell j) :=
      (((dgCellPoly P u₁ j).continuous.mul v.continuous).continuousOn.integrableOn_compact
        (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)
    have h2 : IntegrableOn (fun x ↦ (dgCellPoly P u₂ j).eval x * v.eval x) (P.cell j) :=
      (((dgCellPoly P u₂ j).continuous.mul v.continuous).continuousOn.integrableOn_compact
        (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)
    have hsub : (fun x ↦ q.eval x) =
        (fun x ↦ (dgCellPoly P u₁ j).eval x) - fun x ↦ (dgCellPoly P u₂ j).eval x :=
      funext fun _ ↦ Polynomial.eval_sub _ _ _
    rw [hsub, cellInner_sub_left P j h1 h2,
      ← cellInner_congr_eqOn P j (eqOn_dgCellPoly_cell P u₁ j) (Set.eqOn_refl _ _),
      ← cellInner_congr_eqOn P j (eqOn_dgCellPoly_cell P u₂ j) (Set.eqOn_refl _ _),
      hu₁.1 j v hv, hu₂.1 j v hv, sub_self]
  have hq_succ : q.eval (P.node j.succ) = 0 := by
    have hl1 : leftLim u₁.1 (P.node j.succ) = (dgCellPoly P u₁ j).eval (P.node j.succ) := by
      rw [← piecewisePoly_dgCellPoly P u₁, leftLim_piecewisePoly_succ]
    have hl2 : leftLim u₂.1 (P.node j.succ) = (dgCellPoly P u₂ j).eval (P.node j.succ) := by
      rw [← piecewisePoly_dgCellPoly P u₂, leftLim_piecewisePoly_succ]
    dsimp [q]; rw [Polynomial.eval_sub, ← hl1, ← hl2, hu₁.2 j, hu₂.2 j, sub_self]
  have hq0 : q = 0 := by
    rw [eq_C_mul_legendre_comp_of_cellInner_eq_zero P j hq_deg hq_orth, hq_succ, map_zero, zero_mul]
  exact sub_eq_zero.mp hq0

/-- Characterization of `gaussRadauProj` as the unique solution to `IsGaussRadauProj`. -/
theorem eq_gaussRadauProj_of_isGaussRadauProj {k : ℕ} {w : ℝ → ℝ}
    (hw : ∀ j : Fin N, IntegrableOn w (P.cell j)) {u : dgSpace P k}
    (hu : IsGaussRadauProj P k w u) : u = gaussRadauProj P k w :=
  eq_of_isGaussRadauProj P hu (isGaussRadauProj_gaussRadauProj P hw)
/-- Existence and uniqueness (`∃!`) of the Gauss–Radau projection in `dgSpace P k`. -/
theorem existsUnique_isGaussRadauProj (k : ℕ) {w : ℝ → ℝ}
    (hw : ∀ j : Fin N, IntegrableOn w (P.cell j)) :
    ∃! u : dgSpace P k, IsGaussRadauProj P k w u :=
  ⟨gaussRadauProj P k w, isGaussRadauProj_gaussRadauProj P hw,
    fun _ hu ↦ eq_gaussRadauProj_of_isGaussRadauProj P hw hu⟩

end Variational

/-! ### 3. Linearity, Polynomial Reproduction, and Subpartition Compatibility -/

section AlgebraicProperties

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Exact polynomial reproduction of `gaussRadauProj` for `q.natDegree ≤ k`. -/
theorem gaussRadauProj_poly {k : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    (gaussRadauProj P k (fun x ↦ q.eval x) : ℝ → ℝ) = piecewisePoly P (fun _ ↦ q) := by
  have hmem : ∀ _ : Fin N, q ∈ Polynomial.degreeLE ℝ k := fun _ ↦
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq))
  let u : dgSpace P k := ⟨piecewisePoly P (fun _ ↦ q), piecewisePoly_mem_dgSpace P hmem⟩
  have hu : IsGaussRadauProj P k (fun x ↦ q.eval x) u :=
    ⟨fun j _ _ ↦ cellInner_congr_eqOn P j (eqOn_piecewisePoly_cell P (fun _ ↦ q) j)
      (Set.eqOn_refl _ _), fun _ ↦ by
      rw [leftLim_piecewisePoly_succ, leftLim_eq_of_continuous q.continuous]⟩
  have hint : ∀ j : Fin N, IntegrableOn (fun x ↦ q.eval x) (P.cell j) := fun j ↦
    (q.continuous.continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  exact congrArg Subtype.val (eq_gaussRadauProj_of_isGaussRadauProj P hint hu).symm
/-- Exact polynomial reproduction of `cellGaussRadauPoly` for `q.natDegree ≤ k`. -/
theorem cellGaussRadauPoly_poly {k : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ k) (j : Fin N) :
    cellGaussRadauPoly P k (fun x ↦ q.eval x) j = q := by
  have h := gaussRadauProj_poly P hq; rw [gaussRadauProj_coe_def] at h
  exact congr_fun (piecewisePoly_injective P h) j
@[simp, grind =] theorem cellGaussRadauPoly_zero (k : ℕ) (j : Fin N) :
    cellGaussRadauPoly P k 0 j = 0 := by
  simpa [Pi.zero_def] using cellGaussRadauPoly_poly P (k := k) (q := 0) (by simp) j
@[simp, grind =] theorem gaussRadauProj_zero (k : ℕ) : gaussRadauProj P k 0 = 0 :=
  Subtype.ext <| by
    rw [gaussRadauProj_coe_def,
      show cellGaussRadauPoly P k 0 = 0 from funext (cellGaussRadauPoly_zero P k),
      piecewisePoly_zero, Submodule.coe_zero]

private lemma leftLim_of_cell_trace {u gu : ℝ → ℝ} (j : Fin N)
    (hgu_c : ContinuousOn gu (P.closedCell j)) (hgu_eq : Set.EqOn u gu (P.cell j)) :
    leftLim u (P.node j.succ) = gu (P.node j.succ) :=
  (leftLim_congr_Ioo (P.node_castSucc_lt_succ j) (by rwa [← Partition1D.cell_def])).trans
    (leftLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ j)
      (by rwa [← Partition1D.closedCell_def]))

private lemma intervalIntegrable_of_cell_trace {u gu : ℝ → ℝ} (j : Fin N)
    (hgu_c : ContinuousOn gu (P.closedCell j)) (hgu_eq : Set.EqOn u gu (P.cell j)) :
    IntervalIntegrable (fun t ↦ u (cellAffineFromRef P j t)) volume (-1) 1 :=
  intervalIntegrable_ref_of_integrableOn_cell P j
    (((hgu_c.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)).congr_fun (fun _ hx ↦ (hgu_eq hx).symm)
      (P.measurableSet_cell j))

private lemma cellGaussRadauPoly_add_of_cell_trace (k : ℕ) {u v : ℝ → ℝ} (j : Fin N)
    (hu : ∃ gu : ℝ → ℝ, ContinuousOn gu (P.closedCell j) ∧ Set.EqOn u gu (P.cell j))
    (hv : ∃ gv : ℝ → ℝ, ContinuousOn gv (P.closedCell j) ∧ Set.EqOn v gv (P.cell j)) :
    cellGaussRadauPoly P k (u + v) j =
      cellGaussRadauPoly P k u j + cellGaussRadauPoly P k v j := by
  obtain ⟨gu, hgu_c, hgu_eq⟩ := hu; obtain ⟨gv, hgv_c, hgv_eq⟩ := hv
  have hu_int := intervalIntegrable_of_cell_trace P j hgu_c hgu_eq
  have hv_int := intervalIntegrable_of_cell_trace P j hgv_c hgv_eq
  have hp0_add : Approximation.legendreProjIcc (k - 1) (fun t ↦ (u + v) (cellAffineFromRef P j t)) =
      Approximation.legendreProjIcc (k - 1) (fun t ↦ u (cellAffineFromRef P j t)) +
        Approximation.legendreProjIcc (k - 1) (fun t ↦ v (cellAffineFromRef P j t)) := by
    rw [Approximation.legendreProjIcc_def, Approximation.legendreProjIcc_def,
      Approximation.legendreProjIcc_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc : Approximation.legendreCoeffIcc (fun t ↦ (u + v) (cellAffineFromRef P j t)) m =
        Approximation.legendreCoeffIcc (fun t ↦ u (cellAffineFromRef P j t)) m +
          Approximation.legendreCoeffIcc (fun t ↦ v (cellAffineFromRef P j t)) m := by
      simp only [Approximation.legendreCoeffIcc_def, Pi.add_apply, add_mul]
      rw [intervalIntegral.integral_add
        (hu_int.mul_continuousOn (Polynomial.legendre m).continuous.continuousOn)
        (hv_int.mul_continuousOn (Polynomial.legendre m).continuous.continuousOn), mul_add]
    rw [hc, map_add, add_mul]
  have hlim_uv : leftLim (u + v) (P.node j.succ) =
      leftLim u (P.node j.succ) + leftLim v (P.node j.succ) := by
    rw [leftLim_of_cell_trace P (u := u + v) (gu := gu + gv) j (hgu_c.add hgv_c)
      (fun _ hx ↦ congrArg₂ (· + ·) (hgu_eq hx) (hgv_eq hx)), Pi.add_apply,
      leftLim_of_cell_trace P j hgu_c hgu_eq, leftLim_of_cell_trace P j hgv_c hgv_eq]
  apply Polynomial.funext; intro x
  rw [Polynomial.eval_add, eval_cellGaussRadauPoly, eval_cellGaussRadauPoly,
    eval_cellGaussRadauPoly]; dsimp only
  rw [hp0_add, hlim_uv, Polynomial.eval_add, Polynomial.eval_add]; ring

private lemma cellGaussRadauPoly_smul_of_cell_trace (k : ℕ) (c : ℝ) {u : ℝ → ℝ} (j : Fin N)
    (hu : ∃ gu : ℝ → ℝ, ContinuousOn gu (P.closedCell j) ∧ Set.EqOn u gu (P.cell j)) :
    cellGaussRadauPoly P k (c • u) j = c • cellGaussRadauPoly P k u j := by
  obtain ⟨gu, hgu_c, hgu_eq⟩ := hu
  have hp0_smul :
      Approximation.legendreProjIcc (k - 1) (fun t ↦ (c • u) (cellAffineFromRef P j t)) =
        c • Approximation.legendreProjIcc (k - 1) (fun t ↦ u (cellAffineFromRef P j t)) := by
    rw [Approximation.legendreProjIcc_def, Approximation.legendreProjIcc_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc : Approximation.legendreCoeffIcc (fun t ↦ (c • u) (cellAffineFromRef P j t)) m =
        c * Approximation.legendreCoeffIcc (fun t ↦ u (cellAffineFromRef P j t)) m := by
      simp only [Approximation.legendreCoeffIcc_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
        intervalIntegral.integral_const_mul]; ring
    rw [hc, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
  have hlim_cu : leftLim (c • u) (P.node j.succ) = c * leftLim u (P.node j.succ) := by
    rw [leftLim_of_cell_trace P (u := c • u) (gu := c • gu) j (hgu_c.const_smul c)
      (fun _ hx ↦ congrArg (c * ·) (hgu_eq hx)), Pi.smul_apply, smul_eq_mul,
      leftLim_of_cell_trace P j hgu_c hgu_eq]
  apply Polynomial.funext; intro x
  rw [Polynomial.eval_smul, smul_eq_mul, eval_cellGaussRadauPoly, eval_cellGaussRadauPoly]
  dsimp only; rw [hp0_smul, hlim_cu, Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul,
    smul_eq_mul]; ring

/-- Single-cell additivity of `cellGaussRadauPoly` for functions continuous on `P.closedCell j`. -/
theorem cellGaussRadauPoly_add_of_continuousOn (k : ℕ) {u v : ℝ → ℝ} (j : Fin N)
    (hu : ContinuousOn u (P.closedCell j)) (hv : ContinuousOn v (P.closedCell j)) :
    cellGaussRadauPoly P k (u + v) j = cellGaussRadauPoly P k u j + cellGaussRadauPoly P k v j :=
  cellGaussRadauPoly_add_of_cell_trace P k j ⟨u, hu, Set.eqOn_refl _ _⟩ ⟨v, hv, Set.eqOn_refl _ _⟩
/-- Single-cell scalar homogeneity of `cellGaussRadauPoly` for `u` continuous on
`P.closedCell j`. -/
theorem cellGaussRadauPoly_smul_of_continuousOn (k : ℕ) (c : ℝ) {u : ℝ → ℝ} (j : Fin N)
    (hu : ContinuousOn u (P.closedCell j)) :
    cellGaussRadauPoly P k (c • u) j = c • cellGaussRadauPoly P k u j :=
  cellGaussRadauPoly_smul_of_cell_trace P k c j ⟨u, hu, Set.eqOn_refl _ _⟩
/-- Single-cell subtraction linearity of `cellGaussRadauPoly` for functions continuous on
`P.closedCell j`. -/
theorem cellGaussRadauPoly_sub_of_continuousOn (k : ℕ) {u v : ℝ → ℝ} (j : Fin N)
    (hu : ContinuousOn u (P.closedCell j)) (hv : ContinuousOn v (P.closedCell j)) :
    cellGaussRadauPoly P k (u - v) j =
      cellGaussRadauPoly P k u j - cellGaussRadauPoly P k v j := by
  have hneg : -v = (-1 : ℝ) • v := by ext; simp
  rw [sub_eq_add_neg, hneg, cellGaussRadauPoly_add_of_continuousOn P k j hu (hv.const_smul (-1)),
    cellGaussRadauPoly_smul_of_continuousOn P k (-1 : ℝ) j hv, neg_one_smul, ← sub_eq_add_neg]
/-- Additivity of `cellGaussRadauPoly` under `HasCellTraces`. -/
theorem cellGaussRadauPoly_add (k : ℕ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) (j : Fin N) :
    cellGaussRadauPoly P k (u + v) j = cellGaussRadauPoly P k u j + cellGaussRadauPoly P k v j :=
  cellGaussRadauPoly_add_of_cell_trace P k j (hu j) (hv j)
/-- Scalar homogeneity of `cellGaussRadauPoly` under `HasCellTraces`. -/
theorem cellGaussRadauPoly_smul (k : ℕ) (c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin N) :
    cellGaussRadauPoly P k (c • u) j = c • cellGaussRadauPoly P k u j :=
  cellGaussRadauPoly_smul_of_cell_trace P k c j (hu j)
/-- Subtraction linearity of `cellGaussRadauPoly` under `HasCellTraces`. -/
theorem cellGaussRadauPoly_sub (k : ℕ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) (j : Fin N) :
    cellGaussRadauPoly P k (u - v) j = cellGaussRadauPoly P k u j - cellGaussRadauPoly P k v j := by
  have hneg : -v = (-1 : ℝ) • v := by ext; simp
  rw [sub_eq_add_neg, hneg, cellGaussRadauPoly_add P k hu (hv.smul (-1 : ℝ)) j,
    cellGaussRadauPoly_smul P k (-1 : ℝ) hv j, neg_one_smul, ← sub_eq_add_neg]
/-- Additivity of `gaussRadauProj` under `HasCellTraces`. -/
theorem gaussRadauProj_add (k : ℕ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) :
    gaussRadauProj P k (u + v) = gaussRadauProj P k u + gaussRadauProj P k v :=
  Subtype.ext <| by
    rw [Submodule.coe_add, gaussRadauProj_coe_def, gaussRadauProj_coe_def,
      gaussRadauProj_coe_def, ← piecewisePoly_add]
    exact congrArg (piecewisePoly P) (funext (cellGaussRadauPoly_add P k hu hv))
/-- Scalar homogeneity of `gaussRadauProj` under `HasCellTraces`. -/
theorem gaussRadauProj_smul (k : ℕ) (c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) :
    gaussRadauProj P k (c • u) = c • gaussRadauProj P k u :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, gaussRadauProj_coe_def, gaussRadauProj_coe_def, ← piecewisePoly_smul]
    exact congrArg (piecewisePoly P) (funext (cellGaussRadauPoly_smul P k c hu))
/-- Subtraction linearity of `gaussRadauProj` under `HasCellTraces`. -/
theorem gaussRadauProj_sub (k : ℕ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) :
    gaussRadauProj P k (u - v) = gaussRadauProj P k u - gaussRadauProj P k v :=
  Subtype.ext <| by
    rw [Submodule.coe_sub, gaussRadauProj_coe_def, gaussRadauProj_coe_def,
      gaussRadauProj_coe_def, ← piecewisePoly_sub]
    exact congrArg (piecewisePoly P) (funext (cellGaussRadauPoly_sub P k hu hv))
/-- Subpartition compatibility on `coarseSubpartition`: `cellGaussRadauPoly` agrees on `Fin M`. -/
theorem cellGaussRadauPoly_coarseSubpartition (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    (k : ℕ) (w : ℝ → ℝ) (j : Fin M) :
    cellGaussRadauPoly (P.coarseSubpartition M hM₁ hMN) k w j =
      cellGaussRadauPoly P k w ⟨j.val, Nat.lt_trans j.isLt hMN⟩ :=
  Polynomial.funext fun _ ↦ by
    simp [eval_cellGaussRadauPoly, cellAffineFromRef_apply, cellAffineToRef_apply]
/-- Subpartition compatibility on `fineSubpartition`:
`cellGaussRadauPoly` agrees on `Fin (N - M)`. -/
theorem cellGaussRadauPoly_fineSubpartition (M : ℕ) (hMN : M < N)
    (k : ℕ) (w : ℝ → ℝ) (j : Fin (N - M)) :
    cellGaussRadauPoly (P.fineSubpartition M hMN) k w j =
      cellGaussRadauPoly P k w ⟨M + j.val, by omega⟩ :=
  Polynomial.funext fun _ ↦ by
    simp [eval_cellGaussRadauPoly, cellAffineFromRef_apply, cellAffineToRef_apply, Nat.add_assoc]

end AlgebraicProperties

/-! ### 4. `L^∞` Stability and Cellwise Taylor Approximation Error Bounds -/

section StabilityAndError

/-- Explicit mesh-independent `L^∞` stability constant `2k + 1` for `cellGaussRadauPoly`. -/
noncomputable def gaussRadauStabConst (k : ℕ) : ℝ := 2 * (k : ℝ) + 1
/-- Definitional unfolding of `gaussRadauStabConst`. -/
theorem gaussRadauStabConst_def (k : ℕ) : gaussRadauStabConst k = 2 * (k : ℝ) + 1 := by rfl
/-- Positivity `0 < gaussRadauStabConst k` for all `k : ℕ`. -/
theorem gaussRadauStabConst_pos (k : ℕ) : 0 < gaussRadauStabConst k := by
  rw [gaussRadauStabConst_def]; positivity
/-- `L^∞` / `L^2` error constant for `l = 0`: `(1 + gaussRadauStabConst k) / k!`. -/
noncomputable def gaussRadauErrInfConst0 (k : ℕ) : ℝ :=
  (1 + gaussRadauStabConst k) / (k.factorial : ℝ)
/-- Definitional unfolding of `gaussRadauErrInfConst0`. -/
theorem gaussRadauErrInfConst0_def (k : ℕ) :
    gaussRadauErrInfConst0 k = (1 + gaussRadauStabConst k) / (k.factorial : ℝ) := by rfl
/-- Positivity `0 < gaussRadauErrInfConst0 k` for all `k : ℕ`. -/
theorem gaussRadauErrInfConst0_pos (k : ℕ) : 0 < gaussRadauErrInfConst0 k :=
  div_pos (by linarith [gaussRadauStabConst_pos k]) (Nat.cast_pos.mpr (Nat.factorial_pos _))
/-- `W^{1, ∞}` error constant for `l = 1`: `1 / (k - 1)! + 2 k² C_0(k)`. -/
noncomputable def gaussRadauErrInfConst1 (k : ℕ) : ℝ :=
  1 / ((k - 1).factorial : ℝ) + 2 * (k : ℝ) ^ 2 * gaussRadauErrInfConst0 k
/-- Definitional unfolding of `gaussRadauErrInfConst1`. -/
theorem gaussRadauErrInfConst1_def (k : ℕ) :
    gaussRadauErrInfConst1 k =
      1 / ((k - 1).factorial : ℝ) + 2 * (k : ℝ) ^ 2 * gaussRadauErrInfConst0 k := by rfl
/-- Positivity `0 < gaussRadauErrInfConst1 k` for all `k : ℕ`. -/
theorem gaussRadauErrInfConst1_pos (k : ℕ) : 0 < gaussRadauErrInfConst1 k := by
  rw [gaussRadauErrInfConst1_def]; have := (gaussRadauErrInfConst0_pos k).le; positivity
/-- `W^{2, ∞}` error constant for `l = 2`: `1 / (k - 2)! + 4 k⁴ C_0(k)`. -/
noncomputable def gaussRadauErrInfConst2 (k : ℕ) : ℝ :=
  1 / ((k - 2).factorial : ℝ) + 4 * (k : ℝ) ^ 4 * gaussRadauErrInfConst0 k
/-- Definitional unfolding of `gaussRadauErrInfConst2`. -/
theorem gaussRadauErrInfConst2_def (k : ℕ) :
    gaussRadauErrInfConst2 k =
      1 / ((k - 2).factorial : ℝ) + 4 * (k : ℝ) ^ 4 * gaussRadauErrInfConst0 k := by rfl
/-- Positivity `0 < gaussRadauErrInfConst2 k` for all `k : ℕ`. -/
theorem gaussRadauErrInfConst2_pos (k : ℕ) : 0 < gaussRadauErrInfConst2 k := by
  rw [gaussRadauErrInfConst2_def]; have := (gaussRadauErrInfConst0_pos k).le; positivity

private lemma abs_eval_legendreProjIcc_le {p : ℕ} {g : ℝ → ℝ} {M₀ : ℝ}
    (hg_c : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t| ≤ M₀)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |(Approximation.legendreProjIcc p g).eval s| ≤ ((p : ℝ) + 1) * M₀ := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hg_bd s hs)
  have hg1 : IntervalIntegrable g volume (-1) 1 := hg_c.intervalIntegrable_of_Icc (by norm_num)
  have hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume (-1) 1 :=
    (hg_c.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hint_g2 : (∫ t in (-1 : ℝ)..1, (g t) ^ 2) ≤ 2 * M₀ ^ 2 := by
    refine (intervalIntegral.integral_mono_on (by norm_num) hg2
      (intervalIntegrable_const (c := M₀ ^ 2)) fun t ht ↦ ?_).trans_eq ?_
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd t ht) 2
    · rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hsum_sq : ∑ m ∈ Finset.range (p + 1),
        (2 / (2 * (m : ℝ) + 1)) * (Approximation.legendreCoeffIcc g m) ^ 2 ≤ 2 * M₀ ^ 2 :=
    (Approximation.integral_legendreProjIcc_sq p g).symm.trans_le
      ((Approximation.integral_legendreProjIcc_sq_le hg1 hg2 p).trans hint_g2)
  have hsum_w : ∀ n : ℕ, ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) / 2 = (n : ℝ) ^ 2 / 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (p + 1))
    (fun m ↦ Real.sqrt (2 / (2 * (m : ℝ) + 1)) * |Approximation.legendreCoeffIcc g m|)
    (fun m ↦ Real.sqrt ((2 * (m : ℝ) + 1) / 2))
  have hprod : ∀ m ∈ Finset.range (p + 1),
      (Real.sqrt (2 / (2 * (m : ℝ) + 1)) * |Approximation.legendreCoeffIcc g m|) *
        Real.sqrt ((2 * (m : ℝ) + 1) / 2) = |Approximation.legendreCoeffIcc g m| := by
    intro m _; have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [mul_right_comm, ← Real.sqrt_mul (by positivity),
      show 2 / (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) / 2) = 1 by field_simp [hpos.ne'],
      Real.sqrt_one, one_mul]
  have hr1 : ∑ m ∈ Finset.range (p + 1),
        (Real.sqrt (2 / (2 * (m : ℝ) + 1)) * |Approximation.legendreCoeffIcc g m|) ^ 2 =
      ∑ m ∈ Finset.range (p + 1),
        (2 / (2 * (m : ℝ) + 1)) * (Approximation.legendreCoeffIcc g m) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hr2 : ∑ m ∈ Finset.range (p + 1), (Real.sqrt ((2 * (m : ℝ) + 1) / 2)) ^ 2 =
      ((p : ℝ) + 1) ^ 2 / 2 :=
    (Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (by positivity)).trans
      ((hsum_w (p + 1)).trans (by push_cast; ring))
  rw [Finset.sum_congr rfl hprod, hr1, hr2] at hcs
  have hl1 : |(Approximation.legendreProjIcc p g).eval s| ≤
      ∑ m ∈ Finset.range (p + 1), |Approximation.legendreCoeffIcc g m| := by
    rw [Approximation.legendreProjIcc_def, Polynomial.eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Polynomial.abs_legendre_eval_le_one m hs)
      (abs_nonneg _)).trans_eq (mul_one _)
  have hsq : (∑ m ∈ Finset.range (p + 1), |Approximation.legendreCoeffIcc g m|) ^ 2 ≤
      (((p : ℝ) + 1) * M₀) ^ 2 :=
    (hcs.trans (mul_le_mul_of_nonneg_right hsum_sq (by positivity))).trans_eq (by ring)
  exact hl1.trans (le_of_sq_le_sq hsq (by positivity))

section CellEstimates

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- `L^∞` stability of `cellGaussRadauPoly` on `P.closedCell j` with `gaussRadauStabConst k`. -/
theorem abs_eval_cellGaussRadauPoly_le {k : ℕ} (j : Fin N) {w : ℝ → ℝ} {M₀ : ℝ}
    (hw_c : ContinuousOn w (P.closedCell j))
    (hw_bd : ∀ x ∈ P.closedCell j, |w x| ≤ M₀) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |(cellGaussRadauPoly P k w j).eval x| ≤ gaussRadauStabConst k * M₀ := by
  have hlim : leftLim w (P.node j.succ) = w (P.node j.succ) :=
    leftLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ j)
      (by rwa [← Partition1D.closedCell_def])
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heval : (cellGaussRadauPoly P 0 w j).eval x = w (P.node j.succ) := by
      rw [eval_cellGaussRadauPoly]; dsimp only
      rw [Nat.zero_sub, Approximation.legendreProjIcc_def, Finset.sum_range_one,
        Polynomial.legendre_zero, mul_one, Polynomial.eval_C, Polynomial.eval_C,
        Polynomial.eval_one, hlim]; ring
    rw [heval, gaussRadauStabConst_def, Nat.cast_zero, mul_zero, zero_add, one_mul]
    exact hw_bd _ (P.right_mem_closedCell j)
  · let g : ℝ → ℝ := fun t ↦ w (cellAffineFromRef P j t)
    have haff : Continuous (cellAffineFromRef P j) := by
      rw [cellAffineFromRef_def]; exact continuous_const.add (continuous_const.mul continuous_id)
    have hg_c : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
      hw_c.comp haff.continuousOn fun _ ht ↦ cellAffineFromRef_mem_closedCell P j ht
    have hg_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t| ≤ M₀ := fun _ ht ↦
      hw_bd _ (cellAffineFromRef_mem_closedCell P j ht)
    have ht : cellAffineToRef P j x ∈ Set.Icc (-1 : ℝ) 1 := cellAffineToRef_mem_Icc P j hx
    have hp0_t := abs_eval_legendreProjIcc_le (p := k - 1) hg_c hg_bd ht
    have hp0_1 := abs_eval_legendreProjIcc_le (p := k - 1) hg_c hg_bd
      (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    rw [hk_cast] at hp0_t hp0_1
    have hw_succ : |w (P.node j.succ)| ≤ M₀ := hw_bd _ (P.right_mem_closedCell j)
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans hw_succ
    have h2 : |(w (P.node j.succ) - (Approximation.legendreProjIcc (k - 1) g).eval 1) *
          (Polynomial.legendre k).eval (cellAffineToRef P j x)| ≤ M₀ + (k : ℝ) * M₀ := by
      rw [abs_mul]
      exact (mul_le_mul ((abs_sub _ _).trans (add_le_add hw_succ hp0_1))
        (Polynomial.abs_legendre_eval_le_one k ht) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    rw [eval_cellGaussRadauPoly]; dsimp only; rw [hlim, gaussRadauStabConst_def]
    exact ((abs_add_le _ _).trans (add_le_add hp0_t h2)).trans_eq (by ring)

private lemma abs_sub_cellGaussRadauPoly_le_L1 (k : ℕ) (j : Fin N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |w x - (cellGaussRadauPoly P k w j).eval x| ≤
      gaussRadauErrInfConst0 k * (P.cellLen j) ^ k *
        ∫ y in P.cell j, |iteratedDeriv (k + 1) w y| := by
  obtain ⟨T, hT_deg, hT0, _, _⟩ := exists_cellTaylorPoly_L1 P j k hw
  have hrep : cellGaussRadauPoly P k w j - T =
      cellGaussRadauPoly P k (fun y ↦ w y - T.eval y) j := by
    rw [show (fun y ↦ w y - T.eval y) = w - fun y ↦ T.eval y from rfl,
      cellGaussRadauPoly_sub_of_continuousOn P k j hw.continuous.continuousOn
        T.continuous.continuousOn, cellGaussRadauPoly_poly P hT_deg]
  have hsplit : w x - (cellGaussRadauPoly P k w j).eval x =
      (w x - T.eval x) - (cellGaussRadauPoly P k (fun y ↦ w y - T.eval y) j).eval x := by
    rw [← hrep, Polynomial.eval_sub]; ring
  rw [hsplit, gaussRadauErrInfConst0_def]
  exact ((abs_sub _ _).trans (add_le_add (hT0 x hx)
    (abs_eval_cellGaussRadauPoly_le P j (hw.continuous.sub T.continuous).continuousOn hT0
      hx))).trans_eq (by ring)

private lemma integrableOn_sub_sq (k : ℕ) (j : Fin N) {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun x ↦ (w x - (cellGaussRadauPoly P k w j).eval x) ^ 2) (P.cell j) :=
  (((hw.sub (cellGaussRadauPoly P k w j).continuous).pow 2).continuousOn.integrableOn_compact
    (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)

/-- Cellwise `L^∞` Taylor error bound `|w(x) - (P_h w)_j(x)| ≤ C_0 h_j^{k+1} M` on `closedCell`. -/
theorem abs_sub_cellGaussRadauPoly_le (k : ℕ) (j : Fin N) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |w x - (cellGaussRadauPoly P k w j).eval x| ≤
      gaussRadauErrInfConst0 k * (P.cellLen j) ^ (k + 1) * M := by
  have hh_pos := P.cellLen_pos j; have hc0 := (gaussRadauErrInfConst0_pos k).le
  exact (abs_sub_cellGaussRadauPoly_le_L1 P k j hw hx).trans <|
    (mul_le_mul_of_nonneg_left
      (integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM)
      (by positivity)).trans_eq (by rw [pow_succ]; ring)
/-- Natural-power squared cellwise `L^2` error bound:
`cellNormSq P j (w - P_h w) ≤ (gaussRadauErrInfConst0 k)² * h_j^{2k + 3} * M²`. -/
theorem cellNormSq_sub_gaussRadauProj_le (k : ℕ) (j : Fin N) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M) :
    cellNormSq P j (w - (gaussRadauProj P k w).1) ≤
      (gaussRadauErrInfConst0 k) ^ 2 * (P.cellLen j) ^ (2 * k + 3) * M ^ 2 := by
  rw [cellNormSq_congr_eqOn P j (v := fun x ↦ w x - (cellGaussRadauPoly P k w j).eval x)
    fun x hx ↦ by dsimp only [Pi.sub_apply]; rw [eqOn_gaussRadauProj_cell P k w j hx]]
  refine (cellNormSq_le_cellLen_mul_sq P j (integrableOn_sub_sq P k j hw.continuous) fun x hx ↦
    abs_sub_cellGaussRadauPoly_le P k j hw hM (P.cell_subset_closedCell j hx)).trans_eq ?_
  rw [show 2 * k + 3 = 1 + (k + 1) + (k + 1) by omega, pow_add, pow_add, pow_one]; ring
/-- Cellwise `L^2` Taylor error bound in `W^{k+1, ∞}`:
`cellNorm P j (w - P_h w) ≤ gaussRadauErrInfConst0 k * h_j^{k + 3/2} * M`. -/
theorem cellNorm_sub_gaussRadauProj_le (k : ℕ) (j : Fin N) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M) :
    cellNorm P j (w - (gaussRadauProj P k w).1) ≤
      gaussRadauErrInfConst0 k * (P.cellLen j) ^ ((k : ℝ) + 3 / 2) * M := by
  have hh_pos := P.cellLen_pos j; have hc0 := (gaussRadauErrInfConst0_pos k).le
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM _ (P.cellMid_mem_closedCell j))
  have hrpow_sq : ((P.cellLen j) ^ ((k : ℝ) + 3 / 2)) ^ 2 = (P.cellLen j) ^ (2 * k + 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh_pos.le,
      show ((k : ℝ) + 3 / 2) * ((2 : ℕ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hrhs_nn : 0 ≤ gaussRadauErrInfConst0 k * (P.cellLen j) ^ ((k : ℝ) + 3 / 2) * M :=
    mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg hh_pos.le _)) hM_nn
  rw [cellNorm_def, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt
    ((cellNormSq_sub_gaussRadauProj_le P k j hw hM).trans_eq (by rw [mul_pow, mul_pow, hrpow_sq]))
/-- Cellwise `L^2`-in-`L^2` error bound:
`cellNorm P j (w - P_h w) ≤ gaussRadauErrInfConst0 k * h_j^{k+1} * cellNorm P j w^{(k+1)}`. -/
theorem cellNorm_sub_gaussRadauProj_le_cellNorm (k : ℕ) (j : Fin N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) :
    cellNorm P j (w - (gaussRadauProj P k w).1) ≤
      gaussRadauErrInfConst0 k * (P.cellLen j) ^ (k + 1) *
        cellNorm P j (iteratedDeriv (k + 1) w) := by
  have hh_pos := P.cellLen_pos j; have hc0 := (gaussRadauErrInfConst0_pos k).le
  have hI1_nn : 0 ≤ ∫ y in P.cell j, |iteratedDeriv (k + 1) w y| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [cellNorm_congr_eqOn P j (v := fun x ↦ w x - (cellGaussRadauPoly P k w j).eval x)
      fun x hx ↦ by dsimp only [Pi.sub_apply]; rw [eqOn_gaussRadauProj_cell P k w j hx],
    cellNorm_def]
  refine (Real.sqrt_le_sqrt (cellNormSq_le_cellLen_mul_sq P j
    (integrableOn_sub_sq P k j hw.continuous) fun x hx ↦
      abs_sub_cellGaussRadauPoly_le_L1 P k j hw (P.cell_subset_closedCell j hx))).trans ?_
  rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]
  have hcs := integral_abs_cell_le_sqrt_cellLen_mul_cellNorm P j
    (hw.continuous_iteratedDeriv (k + 1) le_rfl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [pow_succ]; linear_combination (gaussRadauErrInfConst0 k * (P.cellLen j) ^ k *
    cellNorm P j (iteratedDeriv (k + 1) w)) * Real.mul_self_sqrt hh_pos.le

private lemma abs_eval_cellGaussRadauPoly_sub_taylor_le (k : ℕ) (j : Fin N)
    {w : ℝ → ℝ} {T : ℝ[X]} {M : ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w) (hT_deg : T.natDegree ≤ k)
    (hT0 : ∀ z ∈ P.closedCell j, |w z - T.eval z| ≤
      (P.cellLen j) ^ k / (k.factorial : ℝ) * ∫ y in P.cell j, |iteratedDeriv (k + 1) w y|)
    (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {y : ℝ} (hy : y ∈ P.closedCell j) :
    |(cellGaussRadauPoly P k w j - T).eval y| ≤
      gaussRadauErrInfConst0 k * (P.cellLen j) ^ (k + 1) * M := by
  have hh_pos := P.cellLen_pos j; have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM _ hy)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc_nn := (gaussRadauStabConst_pos k).le
  have hI_le := integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM
  have hrep : cellGaussRadauPoly P k w j - T =
      cellGaussRadauPoly P k (fun z ↦ w z - T.eval z) j := by
    rw [show (fun z ↦ w z - T.eval z) = w - fun z ↦ T.eval z from rfl,
      cellGaussRadauPoly_sub_of_continuousOn P k j hw.continuous.continuousOn
        T.continuous.continuousOn, cellGaussRadauPoly_poly P hT_deg]
  rw [hrep]
  refine (abs_eval_cellGaussRadauPoly_le P j (hw.continuous.sub T.continuous).continuousOn
    hT0 hy).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_le (by positivity))
    hc_nn).trans ?_)
  rw [gaussRadauErrInfConst0_def, pow_succ,
    show gaussRadauStabConst k * ((P.cellLen j) ^ k / (k.factorial : ℝ) * (P.cellLen j * M)) =
      (gaussRadauStabConst k / (k.factorial : ℝ)) * ((P.cellLen j) ^ k * P.cellLen j) * M by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) hfac_pos.le) (by positivity)) hM_nn

/-- Cellwise `W^{1, ∞}` Taylor error bound (`1 ≤ k`):
`|w'(x) - (P_h w)_j'(x)| ≤ gaussRadauErrInfConst1 k * h_j^k * M` on `P.closedCell j`. -/
theorem abs_deriv_sub_cellGaussRadauPoly_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv w x - (cellGaussRadauPoly P k w j).derivative.eval x| ≤
      gaussRadauErrInfConst1 k * (P.cellLen j) ^ k * M := by
  have hh_pos := P.cellLen_pos j
  obtain ⟨T, hT_deg, hT0, hT1, _⟩ := exists_cellTaylorPoly_L1 P j k hw
  set r : ℝ[X] := cellGaussRadauPoly P k w j - T
  have hr_deg : r.natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_cellGaussRadauPoly_le P k w j) hT_deg)
  have hI_le := integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM
  have hr_d1 := abs_eval_derivative_le_cell P j hr_deg
    (fun _ hy ↦ abs_eval_cellGaussRadauPoly_sub_taylor_le P k j hw hT_deg hT0 hM hy) hx
  have hT1_bd : |deriv w x - T.derivative.eval x| ≤
      1 / ((k - 1).factorial : ℝ) * (P.cellLen j) ^ k * M := by
    refine (hT1 hk x hx).trans ((mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq ?_)
    have hpow : (P.cellLen j) ^ k = (P.cellLen j) ^ (k - 1) * P.cellLen j := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hpow]; ring
  have hsplit : deriv w x - (cellGaussRadauPoly P k w j).derivative.eval x =
      (deriv w x - T.derivative.eval x) - r.derivative.eval x := by
    dsimp [r]; rw [Polynomial.derivative_sub, Polynomial.eval_sub]; ring
  rw [hsplit]; refine ((abs_sub _ _).trans (add_le_add hT1_bd hr_d1)).trans_eq ?_
  rw [gaussRadauErrInfConst1_def, pow_succ]; field_simp [hh_pos.ne']; ring
/-- Cellwise `W^{2, ∞}` Taylor error bound (`2 ≤ k`):
`|w''(x) - (P_h w)_j''(x)| ≤ gaussRadauErrInfConst2 k * h_j^{k - 1} * M` on `P.closedCell j`. -/
theorem abs_deriv_deriv_sub_cellGaussRadauPoly_le {k : ℕ} (hk : 2 ≤ k) (j : Fin N)
    {w : ℝ → ℝ} {M : ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv (deriv w) x - (cellGaussRadauPoly P k w j).derivative.derivative.eval x| ≤
      gaussRadauErrInfConst2 k * (P.cellLen j) ^ (k - 1) * M := by
  have hh_pos := P.cellLen_pos j
  obtain ⟨T, hT_deg, hT0, _, hT2⟩ := exists_cellTaylorPoly_L1 P j k hw
  set r : ℝ[X] := cellGaussRadauPoly P k w j - T
  have hr_deg : r.natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_cellGaussRadauPoly_le P k w j) hT_deg)
  have hI_le := integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM
  have hr_d1 : ∀ y ∈ P.closedCell j, |r.derivative.eval y| ≤
      (2 * (k : ℝ) ^ 2 / P.cellLen j) * (gaussRadauErrInfConst0 k * (P.cellLen j) ^ (k + 1) * M) :=
    fun _ hy ↦ abs_eval_derivative_le_cell P j hr_deg
      (fun _ hz ↦ abs_eval_cellGaussRadauPoly_sub_taylor_le P k j hw hT_deg hT0 hM hz) hy
  have hr_d2 := abs_eval_derivative_le_cell P j
    ((Polynomial.natDegree_derivative_le r).trans ((Nat.sub_le _ _).trans hr_deg)) hr_d1 hx
  have hT2_bd : |deriv (deriv w) x - T.derivative.derivative.eval x| ≤
      1 / ((k - 2).factorial : ℝ) * (P.cellLen j) ^ (k - 1) * M := by
    refine (hT2 hk x hx).trans ((mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq ?_)
    have hpow : (P.cellLen j) ^ (k - 1) = (P.cellLen j) ^ (k - 2) * P.cellLen j := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have hsplit : deriv (deriv w) x - (cellGaussRadauPoly P k w j).derivative.derivative.eval x =
      (deriv (deriv w) x - T.derivative.derivative.eval x) - r.derivative.derivative.eval x := by
    dsimp [r]; rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.eval_sub]; ring
  rw [hsplit]; refine ((abs_sub _ _).trans (add_le_add hT2_bd hr_d2)).trans_eq ?_
  have hpow2 : (P.cellLen j) ^ (k + 1) = (P.cellLen j) ^ (k - 1) * (P.cellLen j) ^ 2 := by
    conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
  rw [gaussRadauErrInfConst2_def, hpow2]; field_simp [hh_pos.ne']; ring

end CellEstimates
end StabilityAndError
end Papers.arxiv_2402_08912
