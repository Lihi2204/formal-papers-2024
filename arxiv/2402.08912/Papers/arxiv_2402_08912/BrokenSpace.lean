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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2402_08912.Mesh
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Broken Sobolev Spaces, Interface Traces, and Discontinuous Finite Element Spaces

This module formalizes the functional-analytic and finite-element spaces on a one-dimensional
partition `Partition1D a b N` for `arXiv:2402.08912v1`: cellwise $L^2$ inner products and norms
(`cellInner`, `cellNormSq`, `cellNorm`), broken Sobolev membership `MemBrokenH` over `TauCeti.Wkp`
with broken seminorms/norms (`brokenSeminormSq`, `brokenNormSq`), one-sided traces (`rightLim`,
`leftLim`), interface jumps and averages (`nodeJump`, `nodeAvg`) on `HasCellTraces` functions,
elementwise integration by parts, and the degree-`k` DG space `dgSpace P k`.

## Main declarations

- `Papers.arxiv_2402_08912.cellInner`, `cellNormSq`, `cellNorm`: cellwise $L^2(I_j)$ inner
  product, squared norm, and norm, with Cauchy–Schwarz and Minkowski inequalities.
- `Papers.arxiv_2402_08912.MemBrokenH`, `brokenSeminormSq`, `brokenNormSq`: broken Sobolev space
  $H^m(\Theta, \mathcal{T}_N)$ over `TauCeti.Wkp` and broken $H^m$ seminorm/norm squares.
- `Papers.arxiv_2402_08912.rightLim`, `leftLim`, `nodeJump`, `nodeAvg`, `HasCellTraces`:
  one-sided traces $v(x_j^\pm)$, jumps $[v]_j$, averages $\{v\}_j$, linearity on
  `cellTracesSubmodule`, and elementwise integration by parts
  (`sum_cell_boundary_mul_eq_neg_sum_nodeJump`, `sum_cell_integration_by_parts_continuous_left`).
- `Papers.arxiv_2402_08912.piecewisePoly`, `dgSpace`, `dgSpaceEquivPoly`: discontinuous
  piecewise-polynomial space $V_h$ of degree at most $k$, linear isomorphism with
  `Fin N → Polynomial.degreeLE ℝ k`, and `Module.finrank ℝ (dgSpace P k) = N * (k + 1)`.

## Source correspondence

- Section 3.1 (`lines 265–272`): broken Sobolev space $H^m(\Theta, \mathcal{T}_N)$, cellwise
  $L^2(I_j)$ inner product $(\cdot, \cdot)_{I_j}$ and norm $\Vert \cdot \Vert_{I_j}$, and broken
  norm/seminorm $\Vert v \Vert_{m, \mathcal{T}_N}$, $|v|_{m, \mathcal{T}_N}$.
- Section 3.1 (`\label{eq:VN}`, `lines 273–277`): discontinuous finite element space $V_h$ of
  cellwise polynomials in $\mathbb{P}_k(I_j)$.
- Section 3.1 (`lines 279–284`): interior and boundary jumps $[v]_j$ and averages $\{v\}_j$, plus
  elementwise integration-by-parts identities underlying Section 3.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ENNReal ContDiff

/-! ### 1. Cellwise $L^2$ Inner Product, Norm, and Broken Sobolev Space -/

section BrokenSobolev

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

private instance instFactOneLeTwoENNReal : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Every open mesh cell `P.cell j` is Borel measurable. -/
theorem Partition1D.measurableSet_cell (j : Fin N) : MeasurableSet (P.cell j) :=
  (P.isOpen_cell j).measurableSet

/-- Every `P.halfOpenCell j` is Borel measurable. -/
theorem Partition1D.measurableSet_halfOpenCell (j : Fin N) : MeasurableSet (P.halfOpenCell j) := by
  rw [Partition1D.halfOpenCell_def]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

/-- Union of open mesh cells `⋃ j, P.cell j` equals `(a, b)` up to Lebesgue measure zero. -/
theorem iUnion_cell_ae_eq_Ioo : (⋃ j : Fin N, P.cell j : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
  have hsub : (⋃ j : Fin N, P.cell j) ⊆ Set.Ioo a b :=
    Set.iUnion_subset fun j ↦ P.cell_subset_Ioo j
  refine ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ (hx2 (hsub hx1)).elim) measure_empty,
    measure_mono_null P.Ioo_diff_iUnion_cell_subset_range_node
      ((Set.finite_range P.node).measure_zero volume)⟩

/-- Restricted Lebesgue measure on `⋃ j, P.cell j` coincides with `volume.restrict (Ioo a b)`. -/
theorem restrict_iUnion_cell_eq_restrict_Ioo :
    volume.restrict (⋃ j : Fin N, P.cell j) = volume.restrict (Set.Ioo a b) :=
  Measure.restrict_congr_set (iUnion_cell_ae_eq_Ioo P)

/-- Integral over `(a, b)` decomposes as the sum of integrals over `P.cell j` for any integrable
function. -/
theorem integral_Ioo_eq_sum_cell {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo a b)) :
    (∫ x in Set.Ioo a b, f x) = ∑ j : Fin N, ∫ x in P.cell j, f x := by
  rw [← restrict_iUnion_cell_eq_restrict_Ioo P,
    integral_iUnion_fintype P.measurableSet_cell (fun _ _ hij ↦ P.disjoint_cell hij)
      (fun j ↦ hf.mono_set (P.cell_subset_Ioo j))]

/-- Membership in $L^p(a, b)$ is equivalent to cellwise membership in $L^p(I_j)$ for all cells. -/
theorem memLp_Ioo_iff_forall_cell {p : ℝ≥0∞} {v : ℝ → ℝ} :
    MemLp v p (volume.restrict (Set.Ioo a b)) ↔
      ∀ j : Fin N, MemLp v p (volume.restrict (P.cell j)) := by
  rw [← restrict_iUnion_cell_eq_restrict_Ioo P]
  constructor
  · intro hv j
    have h := hv.restrict (P.cell j)
    rwa [Measure.restrict_restrict (P.measurableSet_cell j),
      Set.inter_eq_self_of_subset_left (Set.subset_iUnion P.cell j)] at h
  · intro hv
    have hind : ∀ j : Fin N, MemLp ((P.cell j).indicator v) p volume := fun j ↦
      (memLp_indicator_iff_restrict (P.measurableSet_cell j).nullMeasurableSet).mpr (hv j)
    have hsum_s : ∀ s : Finset (Fin N), MemLp (∑ j ∈ s, (P.cell j).indicator v) p volume := by
      classical
      refine Finset.induction ?_ fun j t hjt ih ↦ ?_
      · rw [Finset.sum_empty]
        exact MemLp.zero
      · rw [Finset.sum_insert hjt]
        exact (hind j).add ih
    refine ((hsum_s Finset.univ).restrict (⋃ j : Fin N, P.cell j)).ae_eq ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.iUnion P.measurableSet_cell)] with x hx
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hx
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j₀, Set.indicator_of_mem hj₀]
    · intro k _ hkj
      exact Set.indicator_of_notMem
        (fun hxk ↦ Set.disjoint_left.mp (P.disjoint_cell hkj) hxk hj₀) _
    · exact fun h ↦ (h (Finset.mem_univ j₀)).elim

/-- Cellwise $L^2(I_j)$ inner product `(u, v)_{I_j} = ∫_{I_j} u(x) v(x) dx`. -/
noncomputable def cellInner (j : Fin N) (u v : ℝ → ℝ) : ℝ := ∫ x in P.cell j, u x * v x

/-- Unfolded definition of `cellInner`. -/
theorem cellInner_def (j : Fin N) (u v : ℝ → ℝ) :
    cellInner P j u v = ∫ x in P.cell j, u x * v x := rfl

/-- Interval-integral representation `(u, v)_{I_j} = ∫_{x_{j-1}}^{x_j} u(x) v(x) dx`. -/
theorem cellInner_eq_intervalIntegral (j : Fin N) (u v : ℝ → ℝ) :
    cellInner P j u v = ∫ x in P.node j.castSucc..P.node j.succ, u x * v x := by
  rw [cellInner_def, Partition1D.cell_def,
    intervalIntegral.integral_of_le (P.node_castSucc_le_succ j), integral_Ioc_eq_integral_Ioo]

/-- Symmetry `(u, v)_{I_j} = (v, u)_{I_j}`. -/
theorem cellInner_comm (j : Fin N) (u v : ℝ → ℝ) : cellInner P j u v = cellInner P j v u := by
  simp only [cellInner_def, mul_comm]

@[simp, grind =] theorem cellInner_zero_left (j : Fin N) (v : ℝ → ℝ) : cellInner P j 0 v = 0 := by
  simp [cellInner_def]
@[simp, grind =] theorem cellInner_zero_right (j : Fin N) (u : ℝ → ℝ) : cellInner P j u 0 = 0 := by
  simp [cellInner_def]
@[simp, grind =] theorem cellInner_neg_left (j : Fin N) (u v : ℝ → ℝ) :
    cellInner P j (-u) v = -cellInner P j u v := by simp [cellInner_def, integral_neg]
@[simp, grind =] theorem cellInner_neg_right (j : Fin N) (u v : ℝ → ℝ) :
    cellInner P j u (-v) = -cellInner P j u v := by simp [cellInner_def, integral_neg]

/-- Left scalar linearity of `cellInner`. -/
theorem cellInner_smul_left (j : Fin N) (c : ℝ) (u v : ℝ → ℝ) :
    cellInner P j (c • u) v = c * cellInner P j u v := by
  simp only [cellInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar linearity of `cellInner`. -/
theorem cellInner_smul_right (j : Fin N) (c : ℝ) (u v : ℝ → ℝ) :
    cellInner P j u (c • v) = c * cellInner P j u v := by
  rw [cellInner_comm, cellInner_smul_left, cellInner_comm]

/-- Left additivity of `cellInner` for integrable products. -/
theorem cellInner_add_left (j : Fin N) {u₁ u₂ v : ℝ → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u₁ x * v x) (P.cell j))
    (h₂ : IntegrableOn (fun x ↦ u₂ x * v x) (P.cell j)) :
    cellInner P j (u₁ + u₂) v = cellInner P j u₁ v + cellInner P j u₂ v := by
  simp only [cellInner_def, Pi.add_apply, add_mul]; exact integral_add h₁ h₂

/-- Right additivity of `cellInner` for integrable products. -/
theorem cellInner_add_right (j : Fin N) {u v₁ v₂ : ℝ → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u x * v₁ x) (P.cell j))
    (h₂ : IntegrableOn (fun x ↦ u x * v₂ x) (P.cell j)) :
    cellInner P j u (v₁ + v₂) = cellInner P j u v₁ + cellInner P j u v₂ := by
  simp only [cellInner_def, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

/-- Left subtraction linearity of `cellInner` for integrable products. -/
theorem cellInner_sub_left (j : Fin N) {u₁ u₂ v : ℝ → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u₁ x * v x) (P.cell j))
    (h₂ : IntegrableOn (fun x ↦ u₂ x * v x) (P.cell j)) :
    cellInner P j (u₁ - u₂) v = cellInner P j u₁ v - cellInner P j u₂ v := by
  simp only [cellInner_def, Pi.sub_apply, sub_mul]; exact integral_sub h₁ h₂

/-- Right subtraction linearity of `cellInner` for integrable products. -/
theorem cellInner_sub_right (j : Fin N) {u v₁ v₂ : ℝ → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u x * v₁ x) (P.cell j))
    (h₂ : IntegrableOn (fun x ↦ u x * v₂ x) (P.cell j)) :
    cellInner P j u (v₁ - v₂) = cellInner P j u v₁ - cellInner P j u v₂ := by
  simp only [cellInner_def, Pi.sub_apply, mul_sub]; exact integral_sub h₁ h₂

/-- Congruence of `cellInner` under pointwise equality on `P.cell j`. -/
theorem cellInner_congr_eqOn (j : Fin N) {u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (hu : Set.EqOn u₁ u₂ (P.cell j)) (hv : Set.EqOn v₁ v₂ (P.cell j)) :
    cellInner P j u₁ v₁ = cellInner P j u₂ v₂ :=
  setIntegral_congr_fun (P.measurableSet_cell j) fun x hx ↦ by rw [hu hx, hv hx]

/-- Squared cellwise $L^2$ norm `‖v‖²_{I_j} = ∫_{I_j} v(x)² dx`. -/
noncomputable def cellNormSq (j : Fin N) (v : ℝ → ℝ) : ℝ := ∫ x in P.cell j, (v x) ^ 2

/-- Unfolded definition of `cellNormSq`. -/
theorem cellNormSq_def (j : Fin N) (v : ℝ → ℝ) :
    cellNormSq P j v = ∫ x in P.cell j, (v x) ^ 2 := rfl

/-- Relation `‖v‖²_{I_j} = (v, v)_{I_j}`. -/
theorem cellNormSq_eq_cellInner_self (j : Fin N) (v : ℝ → ℝ) :
    cellNormSq P j v = cellInner P j v v := by simp only [cellNormSq_def, cellInner_def, sq]

/-- Interval-integral representation `‖v‖²_{I_j} = ∫_{x_{j-1}}^{x_j} v(x)² dx`. -/
theorem cellNormSq_eq_intervalIntegral (j : Fin N) (v : ℝ → ℝ) :
    cellNormSq P j v = ∫ x in P.node j.castSucc..P.node j.succ, (v x) ^ 2 := by
  rw [cellNormSq_def, Partition1D.cell_def,
    intervalIntegral.integral_of_le (P.node_castSucc_le_succ j), integral_Ioc_eq_integral_Ioo]

/-- Nonnegativity `0 ≤ cellNormSq P j v`. -/
theorem cellNormSq_nonneg (j : Fin N) (v : ℝ → ℝ) : 0 ≤ cellNormSq P j v :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =] theorem cellNormSq_zero (j : Fin N) : cellNormSq P j 0 = 0 := by
  simp [cellNormSq_def]
@[simp, grind =] theorem cellNormSq_neg (j : Fin N) (v : ℝ → ℝ) :
    cellNormSq P j (-v) = cellNormSq P j v := by simp [cellNormSq_def]

/-- Scalar homogeneity `cellNormSq P j (c • v) = c² * cellNormSq P j v`. -/
theorem cellNormSq_smul (j : Fin N) (c : ℝ) (v : ℝ → ℝ) :
    cellNormSq P j (c • v) = c ^ 2 * cellNormSq P j v := by
  simp only [cellNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

/-- Congruence of `cellNormSq` under pointwise equality on `P.cell j`. -/
theorem cellNormSq_congr_eqOn (j : Fin N) {u v : ℝ → ℝ} (h : Set.EqOn u v (P.cell j)) :
    cellNormSq P j u = cellNormSq P j v :=
  setIntegral_congr_fun (P.measurableSet_cell j) fun x hx ↦ by rw [h hx]

/-- Pointwise bound `|v(x)| ≤ M` on `P.cell j` yields `cellNormSq P j v ≤ h_j M²`. -/
theorem cellNormSq_le_cellLen_mul_sq (j : Fin N) {v : ℝ → ℝ} {M : ℝ}
    (hv : IntegrableOn (fun x ↦ (v x) ^ 2) (P.cell j))
    (hbound : ∀ x ∈ P.cell j, |v x| ≤ M) :
    cellNormSq P j v ≤ P.cellLen j * M ^ 2 := by
  rw [cellNormSq_def]
  have hconst : IntegrableOn (fun _ : ℝ ↦ M ^ 2) (P.cell j) := by
    rw [Partition1D.cell_def]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  calc
    (∫ x in P.cell j, (v x) ^ 2) ≤ ∫ _ in P.cell j, M ^ 2 :=
      setIntegral_mono_on hv hconst (P.measurableSet_cell j) fun x hx ↦ by
        nlinarith [abs_le.mp (hbound x hx), abs_nonneg (v x)]
    _ = P.cellLen j * M ^ 2 := by
      rw [Partition1D.cell_def, setIntegral_const,
        Real.volume_real_Ioo_of_le (P.node_castSucc_le_succ j), smul_eq_mul,
        ← Partition1D.cellLen_def]

/-- Cellwise $L^2$ norm `‖v‖_{I_j} = √(∫_{I_j} v(x)² dx)`. -/
noncomputable def cellNorm (j : Fin N) (v : ℝ → ℝ) : ℝ := Real.sqrt (cellNormSq P j v)

/-- Unfolded definition of `cellNorm`. -/
theorem cellNorm_def (j : Fin N) (v : ℝ → ℝ) :
    cellNorm P j v = Real.sqrt (cellNormSq P j v) := rfl

/-- Nonnegativity `0 ≤ cellNorm P j v`. -/
theorem cellNorm_nonneg (j : Fin N) (v : ℝ → ℝ) : 0 ≤ cellNorm P j v := Real.sqrt_nonneg _

@[simp, grind =] theorem cellNorm_sq (j : Fin N) (v : ℝ → ℝ) :
    (cellNorm P j v) ^ 2 = cellNormSq P j v := Real.sq_sqrt (cellNormSq_nonneg P j v)
@[simp, grind =] theorem cellNorm_zero (j : Fin N) : cellNorm P j 0 = 0 := by simp [cellNorm_def]
@[simp, grind =] theorem cellNorm_neg (j : Fin N) (v : ℝ → ℝ) :
    cellNorm P j (-v) = cellNorm P j v := by simp [cellNorm_def]

/-- Positive homogeneity `cellNorm P j (c • v) = |c| * cellNorm P j v`. -/
theorem cellNorm_smul (j : Fin N) (c : ℝ) (v : ℝ → ℝ) :
    cellNorm P j (c • v) = |c| * cellNorm P j v := by
  rw [cellNorm_def, cellNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← cellNorm_def]

/-- Congruence of `cellNorm` under pointwise equality on `P.cell j`. -/
theorem cellNorm_congr_eqOn (j : Fin N) {u v : ℝ → ℝ} (h : Set.EqOn u v (P.cell j)) :
    cellNorm P j u = cellNorm P j v := by
  rw [cellNorm_def, cellNormSq_congr_eqOn P j h, ← cellNorm_def]

private lemma inner_toLp_eq_cellInner (j : Fin N) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (P.cell j))) (hv : MemLp v 2 (volume.restrict (P.cell j))) :
    inner ℝ (hu.toLp u) (hv.toLp v) = cellInner P j u v := by
  rw [L2.inner_def, cellInner_def]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx; simp [hux, hvx, mul_comm]

private lemma norm_toLp_eq_cellNorm (j : Fin N) {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (P.cell j))) : ‖hv.toLp v‖ = cellNorm P j v := by
  have hsq : ‖hv.toLp v‖ ^ 2 = cellNormSq P j v := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_cellInner P j hv hv,
      cellNormSq_eq_cellInner_self]
  rw [cellNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Cellwise Cauchy–Schwarz inequality `|(u, v)_{I_j}| ≤ ‖u‖_{I_j} ‖v‖_{I_j}` on $L^2(I_j)$. -/
theorem abs_cellInner_le_cellNorm_mul (j : Fin N) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (P.cell j))) (hv : MemLp v 2 (volume.restrict (P.cell j))) :
    |cellInner P j u v| ≤ cellNorm P j u * cellNorm P j v := by
  rw [← inner_toLp_eq_cellInner P j hu hv, ← norm_toLp_eq_cellNorm P j hu,
    ← norm_toLp_eq_cellNorm P j hv]
  exact abs_real_inner_le_norm (hu.toLp u) (hv.toLp v)

/-- Cellwise Cauchy–Schwarz inequality for square-integrable functions on `P.cell j`. -/
theorem abs_cellInner_le_cellNorm_mul_of_integrableOn (j : Fin N) {u v : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (P.cell j)))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (P.cell j)))
    (hu : IntegrableOn (fun x ↦ (u x) ^ 2) (P.cell j))
    (hv : IntegrableOn (fun x ↦ (v x) ^ 2) (P.cell j)) :
    |cellInner P j u v| ≤ cellNorm P j u * cellNorm P j v :=
  abs_cellInner_le_cellNorm_mul P j
    ((memLp_two_iff_integrable_sq hu_meas).mpr hu) ((memLp_two_iff_integrable_sq hv_meas).mpr hv)

/-- Cellwise Minkowski triangle inequality `‖u + v‖_{I_j} ≤ ‖u‖_{I_j} + ‖v‖_{I_j}` on $L^2(I_j)$. -/
theorem cellNorm_add_le (j : Fin N) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (P.cell j))) (hv : MemLp v 2 (volume.restrict (P.cell j))) :
    cellNorm P j (u + v) ≤ cellNorm P j u + cellNorm P j v := by
  have huv : MemLp (u + v) 2 (volume.restrict (P.cell j)) := hu.add hv
  rw [← norm_toLp_eq_cellNorm P j huv, ← norm_toLp_eq_cellNorm P j hu,
    ← norm_toLp_eq_cellNorm P j hv, MemLp.toLp_add hu hv]
  exact norm_add_le _ _

/-- Cellwise difference triangle inequality `‖u - v‖_{I_j} ≤ ‖u‖_{I_j} + ‖v‖_{I_j}`. -/
theorem cellNorm_sub_le (j : Fin N) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (P.cell j))) (hv : MemLp v 2 (volume.restrict (P.cell j))) :
    cellNorm P j (u - v) ≤ cellNorm P j u + cellNorm P j v := by
  simpa [sub_eq_add_neg] using cellNorm_add_le P j hu hv.neg

/-! #### Canonical Broken Sobolev Space `MemBrokenH` and Broken Norms -/

/-- Canonical membership in the broken Sobolev space $H^m(\Theta, \mathcal{T}_N)$:
`v ∈ L²(a, b)` and for every cell `I_j`, `v|_{I_j}` is represented almost everywhere by a weak
Sobolev element `w : TauCeti.Wkp volume ⟨P.cell j, P.isOpen_cell j⟩ 2 m`. -/
def MemBrokenH (m : ℕ) (v : ℝ → ℝ) : Prop :=
  MemLp v 2 (volume.restrict (Set.Ioo a b)) ∧
    ∀ j : Fin N, ∃ w : TauCeti.Wkp volume ⟨P.cell j, P.isOpen_cell j⟩ 2 m,
      (TauCeti.Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (P.cell j)] v

/-- Unfolded definition of `MemBrokenH`. -/
theorem memBrokenH_def (m : ℕ) (v : ℝ → ℝ) :
    MemBrokenH P m v ↔
      MemLp v 2 (volume.restrict (Set.Ioo a b)) ∧
        ∀ j : Fin N, ∃ w : TauCeti.Wkp volume ⟨P.cell j, P.isOpen_cell j⟩ 2 m,
          (TauCeti.Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (P.cell j)] v := Iff.rfl

/-- Order-zero broken Sobolev membership coincides with $L^2(a, b)$ membership. -/
@[simp, grind =] theorem memBrokenH_zero_iff {v : ℝ → ℝ} :
    MemBrokenH P 0 v ↔ MemLp v 2 (volume.restrict (Set.Ioo a b)) := by
  rw [memBrokenH_def]; refine ⟨And.left, fun hv ↦ ⟨hv, fun j ↦ ?_⟩⟩
  have hvj : MemLp v 2 (volume.restrict (P.cell j)) := (memLp_Ioo_iff_forall_cell P).mp hv j
  refine ⟨hvj.toLp v, ?_⟩; rw [TauCeti.Wkp.value_zero]; exact hvj.coeFn_toLp

/-- Zero function belongs to `MemBrokenH P m` for every order `m`. -/
@[simp] theorem memBrokenH_zero (m : ℕ) : MemBrokenH P m 0 := by
  refine ⟨MemLp.zero, fun j ↦ ⟨0, ?_⟩⟩
  rw [← TauCeti.Wkp.valueL_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 _

/-- Every `C^m` function on `ℝ` belongs to `MemBrokenH P m`. -/
theorem memBrokenH_of_contDiff (m : ℕ) {v : ℝ → ℝ} (hv : ContDiff ℝ m v) :
    MemBrokenH P m v := by
  refine ⟨hv.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self 2, fun j ↦ ?_⟩
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ⟨P.cell j, P.isOpen_cell j⟩) (p := 2) m isOpen_univ hv.contDiffOn
    (P.isCompact_closedCell j) (P.cell_subset_closedCell j) (Set.subset_univ _)

/-- Squared broken $H^m$ seminorm `|v|²_{m, 𝒯_N} = ∑_{j=1}^N ∫_{I_j} (v^{(m)}(x))² dx`. -/
noncomputable def brokenSeminormSq (m : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, ∫ x in P.cell j, (iteratedDeriv m v x) ^ 2

/-- Unfolded definition of `brokenSeminormSq`. -/
theorem brokenSeminormSq_def (m : ℕ) (v : ℝ → ℝ) :
    brokenSeminormSq P m v = ∑ j : Fin N, ∫ x in P.cell j, (iteratedDeriv m v x) ^ 2 := rfl

/-- Expression of `brokenSeminormSq` as sum of `cellNormSq` of `iteratedDeriv m v`. -/
theorem brokenSeminormSq_eq_sum_cellNormSq (m : ℕ) (v : ℝ → ℝ) :
    brokenSeminormSq P m v = ∑ j : Fin N, cellNormSq P j (iteratedDeriv m v) := rfl

/-- Nonnegativity `0 ≤ brokenSeminormSq P m v`. -/
theorem brokenSeminormSq_nonneg (m : ℕ) (v : ℝ → ℝ) : 0 ≤ brokenSeminormSq P m v :=
  Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg P j (iteratedDeriv m v)

@[simp, grind =] theorem brokenSeminormSq_zero_order (v : ℝ → ℝ) :
    brokenSeminormSq P 0 v = ∑ j : Fin N, cellNormSq P j v := by
  simp [brokenSeminormSq_eq_sum_cellNormSq]

/-- First-order broken seminorm square `|v|²_{1, 𝒯_N} = ∑_{j=1}^N ‖v'‖²_{I_j}`. -/
theorem brokenSeminormSq_one_order (v : ℝ → ℝ) :
    brokenSeminormSq P 1 v = ∑ j : Fin N, cellNormSq P j (deriv v) := by
  simp [brokenSeminormSq_eq_sum_cellNormSq]

/-- Squared broken $H^m$ norm `‖v‖²_{m, 𝒯_N} = ∑_{r=0}^m |v|²_{r, 𝒯_N}`. -/
noncomputable def brokenNormSq (m : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), brokenSeminormSq P r v

/-- Unfolded definition of `brokenNormSq`. -/
theorem brokenNormSq_def (m : ℕ) (v : ℝ → ℝ) :
    brokenNormSq P m v = ∑ r ∈ Finset.range (m + 1), brokenSeminormSq P r v := rfl

/-- Nonnegativity `0 ≤ brokenNormSq P m v`. -/
theorem brokenNormSq_nonneg (m : ℕ) (v : ℝ → ℝ) : 0 ≤ brokenNormSq P m v :=
  Finset.sum_nonneg fun r _ ↦ brokenSeminormSq_nonneg P r v

@[simp, grind =] theorem brokenNormSq_zero_order (v : ℝ → ℝ) :
    brokenNormSq P 0 v = brokenSeminormSq P 0 v := by simp [brokenNormSq_def]

/-- Every order-`r` broken seminorm square (`r ≤ m`) is bounded by `brokenNormSq P m v`. -/
theorem brokenSeminormSq_le_brokenNormSq {r m : ℕ} (hr : r ≤ m) (v : ℝ → ℝ) :
    brokenSeminormSq P r v ≤ brokenNormSq P m v :=
  Finset.single_le_sum (fun i _ ↦ brokenSeminormSq_nonneg P i v)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

end BrokenSobolev

section MemBrokenHClosure

variable {a b : ℝ} {N : ℕ} {P : Partition1D a b N}

/-- Every `v` satisfying `MemBrokenH P m v` belongs to $L^2(a, b)$. -/
theorem MemBrokenH.memLp {m : ℕ} {v : ℝ → ℝ} (hv : MemBrokenH P m v) :
    MemLp v 2 (volume.restrict (Set.Ioo a b)) := hv.1

/-- Every `v` satisfying `MemBrokenH P m v` belongs to $L^2(I_j)$ on each cell `j`. -/
theorem MemBrokenH.memLp_cell {m : ℕ} {v : ℝ → ℝ} (hv : MemBrokenH P m v) (j : Fin N) :
    MemLp v 2 (volume.restrict (P.cell j)) := (memLp_Ioo_iff_forall_cell P).mp hv.1 j

/-- Closure of `MemBrokenH P m` under addition. -/
theorem MemBrokenH.add {m : ℕ} {u v : ℝ → ℝ} (hu : MemBrokenH P m u) (hv : MemBrokenH P m v) :
    MemBrokenH P m (u + v) := by
  refine ⟨hu.1.add hv.1, fun j ↦ ?_⟩
  obtain ⟨wu, hwu⟩ := hu.2 j
  obtain ⟨wv, hwv⟩ := hv.2 j
  refine ⟨wu + wv, ?_⟩
  rw [TauCeti.Wkp.value_add]
  exact (Lp.coeFn_add _ _).trans (hwu.add hwv)

/-- Closure of `MemBrokenH P m` under scalar multiplication. -/
theorem MemBrokenH.smul {m : ℕ} {v : ℝ → ℝ} (c : ℝ) (hv : MemBrokenH P m v) :
    MemBrokenH P m (c • v) := by
  refine ⟨hv.1.const_smul c, fun j ↦ ?_⟩
  obtain ⟨w, hw⟩ := hv.2 j
  refine ⟨c • w, ?_⟩
  rw [TauCeti.Wkp.value_smul]
  exact (Lp.coeFn_smul c _).trans (hw.const_smul c)

/-- Closure of `MemBrokenH P m` under negation. -/
theorem MemBrokenH.neg {m : ℕ} {v : ℝ → ℝ} (hv : MemBrokenH P m v) : MemBrokenH P m (-v) := by
  simpa using hv.smul (-1 : ℝ)

/-- Closure of `MemBrokenH P m` under subtraction. -/
theorem MemBrokenH.sub {m : ℕ} {u v : ℝ → ℝ} (hu : MemBrokenH P m u) (hv : MemBrokenH P m v) :
    MemBrokenH P m (u - v) := by simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Monotonicity of `MemBrokenH` in the Sobolev order (`m₁ ≤ m₂`). -/
theorem MemBrokenH.mono {m₁ m₂ : ℕ} {v : ℝ → ℝ} (hm : m₁ ≤ m₂) (hv : MemBrokenH P m₂ v) :
    MemBrokenH P m₁ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact hv
  | succ d ih =>
    refine ih (Nat.le_add_right m₁ d) ⟨hv.1, fun j ↦ ?_⟩
    obtain ⟨w, hw⟩ := hv.2 j
    refine ⟨TauCeti.Wkp.lowerOrder (m₁ + d) w, ?_⟩
    rwa [← TauCeti.Wkp.value_succ]

end MemBrokenHClosure

/-! ### 2. One-Sided Traces, Jumps `[v]_j`, Averages `{v}_j`, and Integration by Parts -/

section TracesAndJumps

private lemma contDiff_eval_poly {n : WithTop ℕ∞} (p : ℝ[X]) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  have heq : (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    ext x
    exact p.eval_eq_sum_range x
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

/-- Right-hand limit `v(c⁺) = lim_{x → c⁺} v(x)`. -/
noncomputable def rightLim (v : ℝ → ℝ) (c : ℝ) : ℝ :=
  limUnder (nhdsWithin c (Set.Ioi c)) v

/-- Left-hand limit `v(c⁻) = lim_{x → c⁻} v(x)`. -/
noncomputable def leftLim (v : ℝ → ℝ) (c : ℝ) : ℝ :=
  limUnder (nhdsWithin c (Set.Iio c)) v

/-- Unfolded definition of `rightLim`. -/
theorem rightLim_def (v : ℝ → ℝ) (c : ℝ) :
    rightLim v c = limUnder (nhdsWithin c (Set.Ioi c)) v := rfl

/-- Unfolded definition of `leftLim`. -/
theorem leftLim_def (v : ℝ → ℝ) (c : ℝ) :
    leftLim v c = limUnder (nhdsWithin c (Set.Iio c)) v := rfl

/-- Evaluation of `rightLim` from right-sided filter convergence. -/
theorem rightLim_eq_of_tendsto {v : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto v (nhdsWithin c (Set.Ioi c)) (nhds L)) : rightLim v c = L :=
  h.limUnder_eq

/-- Evaluation of `leftLim` from left-sided filter convergence. -/
theorem leftLim_eq_of_tendsto {v : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto v (nhdsWithin c (Set.Iio c)) (nhds L)) : leftLim v c = L :=
  h.limUnder_eq

@[simp] theorem rightLim_const (y c : ℝ) : rightLim (fun _ ↦ y) c = y :=
  rightLim_eq_of_tendsto tendsto_const_nhds
@[simp] theorem leftLim_const (y c : ℝ) : leftLim (fun _ ↦ y) c = y :=
  leftLim_eq_of_tendsto tendsto_const_nhds

/-- Right-continuous functions on `[c, ∞)` satisfy `rightLim v c = v c`. -/
theorem rightLim_eq_of_continuousWithinAt {v : ℝ → ℝ} {c : ℝ}
    (hv : ContinuousWithinAt v (Set.Ici c) c) : rightLim v c = v c :=
  rightLim_eq_of_tendsto (hv.mono Set.Ioi_subset_Ici_self)

/-- Left-continuous functions on `(-∞, d]` satisfy `leftLim v d = v d`. -/
theorem leftLim_eq_of_continuousWithinAt {v : ℝ → ℝ} {d : ℝ}
    (hv : ContinuousWithinAt v (Set.Iic d) d) : leftLim v d = v d :=
  leftLim_eq_of_tendsto (hv.mono Set.Iio_subset_Iic_self)

/-- Continuous functions on `[c, d]` (`c < d`) satisfy `rightLim v c = v c`. -/
theorem rightLim_eq_of_continuousOn_Icc {v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hv : ContinuousOn v (Set.Icc c d)) : rightLim v c = v c :=
  rightLim_eq_of_tendsto ((hv c (Set.left_mem_Icc.mpr hcd.le)).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hcd) Set.Ioo_subset_Icc_self)))

/-- Continuous functions on `[c, d]` (`c < d`) satisfy `leftLim v d = v d`. -/
theorem leftLim_eq_of_continuousOn_Icc {v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hv : ContinuousOn v (Set.Icc c d)) : leftLim v d = v d :=
  leftLim_eq_of_tendsto ((hv d (Set.right_mem_Icc.mpr hcd.le)).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hcd) Set.Ioo_subset_Icc_self)))

/-- Globally continuous functions satisfy `rightLim v c = v c`. -/
theorem rightLim_eq_of_continuous {v : ℝ → ℝ} (hv : Continuous v) (c : ℝ) :
    rightLim v c = v c := rightLim_eq_of_continuousWithinAt hv.continuousWithinAt

/-- Globally continuous functions satisfy `leftLim v c = v c`. -/
theorem leftLim_eq_of_continuous {v : ℝ → ℝ} (hv : Continuous v) (c : ℝ) :
    leftLim v c = v c := leftLim_eq_of_continuousWithinAt hv.continuousWithinAt

/-- Equality on `(c, d)` transfers to equality of classical first derivatives on `(c, d)`. -/
theorem eqOn_deriv_of_eqOn_Ioo {u v : ℝ → ℝ} {c d : ℝ} (h : Set.EqOn u v (Set.Ioo c d)) :
    Set.EqOn (deriv u) (deriv v) (Set.Ioo c d) := fun _ hx ↦
  (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) h).deriv_eq

/-- Equality on `(c, d)` transfers to equality of iterated derivatives on `(c, d)`. -/
theorem eqOn_iteratedDeriv_of_eqOn_Ioo {u v : ℝ → ℝ} {c d : ℝ} (m : ℕ)
    (h : Set.EqOn u v (Set.Ioo c d)) :
    Set.EqOn (iteratedDeriv m u) (iteratedDeriv m v) (Set.Ioo c d) := by
  induction m with
  | zero => simpa using h
  | succ m ih => simpa only [iteratedDeriv_succ] using eqOn_deriv_of_eqOn_Ioo ih

/-- Right-hand trace at `c` depends only on values on `(c, d)` (`c < d`). -/
theorem rightLim_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) : rightLim u c = rightLim v c := by
  rw [rightLim_def, rightLim_def, limUnder, limUnder,
    Filter.map_congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hcd) h)]

/-- Left-hand trace at `d` depends only on values on `(c, d)` (`c < d`). -/
theorem leftLim_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) : leftLim u d = leftLim v d := by
  rw [leftLim_def, leftLim_def, limUnder, limUnder,
    Filter.map_congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hcd) h)]

/-- Right-hand derivative trace at `c` depends only on values on `(c, d)` (`c < d`). -/
theorem rightLim_deriv_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) : rightLim (deriv u) c = rightLim (deriv v) c :=
  rightLim_congr_Ioo hcd (eqOn_deriv_of_eqOn_Ioo h)

/-- Left-hand derivative trace at `d` depends only on values on `(c, d)` (`c < d`). -/
theorem leftLim_deriv_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) : leftLim (deriv u) d = leftLim (deriv v) d :=
  leftLim_congr_Ioo hcd (eqOn_deriv_of_eqOn_Ioo h)

/-- Right-hand second-derivative trace at `c` depends only on values on `(c, d)` (`c < d`). -/
theorem rightLim_deriv_deriv_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) :
    rightLim (deriv (deriv u)) c = rightLim (deriv (deriv v)) c :=
  rightLim_congr_Ioo hcd (eqOn_deriv_of_eqOn_Ioo (eqOn_deriv_of_eqOn_Ioo h))

/-- Left-hand second-derivative trace at `d` depends only on values on `(c, d)` (`c < d`). -/
theorem leftLim_deriv_deriv_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) :
    leftLim (deriv (deriv u)) d = leftLim (deriv (deriv v)) d :=
  leftLim_congr_Ioo hcd (eqOn_deriv_of_eqOn_Ioo (eqOn_deriv_of_eqOn_Ioo h))

/-- Right-hand `m`-th derivative trace at `c` depends only on values on `(c, d)` (`c < d`). -/
theorem rightLim_iteratedDeriv_congr_Ioo (m : ℕ) {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) :
    rightLim (iteratedDeriv m u) c = rightLim (iteratedDeriv m v) c :=
  rightLim_congr_Ioo hcd (eqOn_iteratedDeriv_of_eqOn_Ioo m h)

/-- Left-hand `m`-th derivative trace at `d` depends only on values on `(c, d)` (`c < d`). -/
theorem leftLim_iteratedDeriv_congr_Ioo (m : ℕ) {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn u v (Set.Ioo c d)) :
    leftLim (iteratedDeriv m u) d = leftLim (iteratedDeriv m v) d :=
  leftLim_congr_Ioo hcd (eqOn_iteratedDeriv_of_eqOn_Ioo m h)

/-- For `v` agreeing with polynomial `p` on `(c, d)` (`c < d`), `rightLim v c = p.eval c`. -/
theorem rightLim_eq_eval_of_eqOn_Ioo {v : ℝ → ℝ} {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn v (fun x ↦ p.eval x) (Set.Ioo c d)) : rightLim v c = p.eval c := by
  rw [rightLim_congr_Ioo hcd h, rightLim_eq_of_continuous p.continuous]

/-- For `v` agreeing with polynomial `p` on `(c, d)` (`c < d`), `leftLim v d = p.eval d`. -/
theorem leftLim_eq_eval_of_eqOn_Ioo {v : ℝ → ℝ} {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn v (fun x ↦ p.eval x) (Set.Ioo c d)) : leftLim v d = p.eval d := by
  rw [leftLim_congr_Ioo hcd h, leftLim_eq_of_continuous p.continuous]

/-- For `v` agreeing with polynomial `p` on `(c, d)` (`c < d`),
`rightLim (deriv v) c = p.derivative.eval c`. -/
theorem rightLim_deriv_eq_eval_of_eqOn_Ioo {v : ℝ → ℝ} {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn v (fun x ↦ p.eval x) (Set.Ioo c d)) :
    rightLim (deriv v) c = p.derivative.eval c :=
  rightLim_eq_eval_of_eqOn_Ioo hcd ((eqOn_deriv_of_eqOn_Ioo h).trans fun _ _ ↦ p.deriv)

/-- For `v` agreeing with polynomial `p` on `(c, d)` (`c < d`),
`leftLim (deriv v) d = p.derivative.eval d`. -/
theorem leftLim_deriv_eq_eval_of_eqOn_Ioo {v : ℝ → ℝ} {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn v (fun x ↦ p.eval x) (Set.Ioo c d)) :
    leftLim (deriv v) d = p.derivative.eval d :=
  leftLim_eq_eval_of_eqOn_Ioo hcd ((eqOn_deriv_of_eqOn_Ioo h).trans fun _ _ ↦ p.deriv)

/-- For `v` agreeing with polynomial `p` on `(c, d)` (`c < d`),
`rightLim (deriv (deriv v)) c = p.derivative.derivative.eval c`. -/
theorem rightLim_deriv_deriv_eq_eval_of_eqOn_Ioo {v : ℝ → ℝ} {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn v (fun x ↦ p.eval x) (Set.Ioo c d)) :
    rightLim (deriv (deriv v)) c = p.derivative.derivative.eval c :=
  rightLim_deriv_eq_eval_of_eqOn_Ioo hcd ((eqOn_deriv_of_eqOn_Ioo h).trans fun _ _ ↦ p.deriv)

/-- For `v` agreeing with polynomial `p` on `(c, d)` (`c < d`),
`leftLim (deriv (deriv v)) d = p.derivative.derivative.eval d`. -/
theorem leftLim_deriv_deriv_eq_eval_of_eqOn_Ioo {v : ℝ → ℝ} {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (h : Set.EqOn v (fun x ↦ p.eval x) (Set.Ioo c d)) :
    leftLim (deriv (deriv v)) d = p.derivative.derivative.eval d :=
  leftLim_deriv_eq_eval_of_eqOn_Ioo hcd ((eqOn_deriv_of_eqOn_Ioo h).trans fun _ _ ↦ p.deriv)

/-! #### Interface and Boundary Jumps `[v]_j` and Averages `{v}_j` -/

section NodeJumpAndAvg

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Mesh jump `[v]_j` at node `x_j`: `v(x_0⁺)` at `j = 0`, `-v(x_N⁻)` at `j = N`, and
`v(x_j⁺) - v(x_j⁻)` at interior nodes `0 < j < N`. -/
noncomputable def nodeJump (v : ℝ → ℝ) (j : Fin (N + 1)) : ℝ :=
  if j.val = 0 then rightLim v (P.node j)
  else if j.val = N then -leftLim v (P.node j)
  else rightLim v (P.node j) - leftLim v (P.node j)

/-- Unfolded definition of `nodeJump`. -/
theorem nodeJump_def (v : ℝ → ℝ) (j : Fin (N + 1)) :
    nodeJump P v j =
      if j.val = 0 then rightLim v (P.node j)
      else if j.val = N then -leftLim v (P.node j)
      else rightLim v (P.node j) - leftLim v (P.node j) := rfl

@[simp, grind =] theorem nodeJump_zero (v : ℝ → ℝ) : nodeJump P v 0 = rightLim v a := by
  simp [nodeJump_def]
@[simp, grind =] theorem nodeJump_last (v : ℝ → ℝ) : nodeJump P v (Fin.last N) = -leftLim v b := by
  have hne : N ≠ 0 := P.ne_zero_N
  simp [nodeJump_def, hne]

/-- Jump formula at interior nodes `0 < j < N`: `[v]_j = v(x_j⁺) - v(x_j⁻)`. -/
theorem nodeJump_interior (v : ℝ → ℝ) {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    nodeJump P v j = rightLim v (P.node j) - leftLim v (P.node j) := by
  have h0 : j.val ≠ 0 := by omega
  have hN : j.val ≠ N := by omega
  simp [nodeJump_def, h0, hN]

/-- Mesh average `{v}_j` at node `x_j`: `v(x_0⁺)` at `j = 0`, `v(x_N⁻)` at `j = N`, and
`(v(x_j⁺) + v(x_j⁻)) / 2` at interior nodes `0 < j < N`. -/
noncomputable def nodeAvg (v : ℝ → ℝ) (j : Fin (N + 1)) : ℝ :=
  if j.val = 0 then rightLim v (P.node j)
  else if j.val = N then leftLim v (P.node j)
  else (rightLim v (P.node j) + leftLim v (P.node j)) / 2

/-- Unfolded definition of `nodeAvg`. -/
theorem nodeAvg_def (v : ℝ → ℝ) (j : Fin (N + 1)) :
    nodeAvg P v j =
      if j.val = 0 then rightLim v (P.node j)
      else if j.val = N then leftLim v (P.node j)
      else (rightLim v (P.node j) + leftLim v (P.node j)) / 2 := rfl

@[simp, grind =] theorem nodeAvg_zero (v : ℝ → ℝ) : nodeAvg P v 0 = rightLim v a := by
  simp [nodeAvg_def]
@[simp, grind =] theorem nodeAvg_last (v : ℝ → ℝ) : nodeAvg P v (Fin.last N) = leftLim v b := by
  have hne : N ≠ 0 := P.ne_zero_N
  simp [nodeAvg_def, hne]

/-- Average formula at interior nodes `0 < j < N`: `{v}_j = (v(x_j⁺) + v(x_j⁻)) / 2`. -/
theorem nodeAvg_interior (v : ℝ → ℝ) {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    nodeAvg P v j = (rightLim v (P.node j) + leftLim v (P.node j)) / 2 := by
  have h0 : j.val ≠ 0 := by omega
  have hN : j.val ≠ N := by omega
  simp [nodeAvg_def, h0, hN]

/-- Piecewise continuous-trace property on `P`: on each open cell `I_j`, `v` agrees with a
function continuous up to `[x_{j-1}, x_j]`. -/
def HasCellTraces (v : ℝ → ℝ) : Prop :=
  ∀ j : Fin N, ∃ g : ℝ → ℝ, ContinuousOn g (P.closedCell j) ∧ Set.EqOn v g (P.cell j)

/-- Unfolded definition of `HasCellTraces`. -/
theorem hasCellTraces_def (v : ℝ → ℝ) :
    HasCellTraces P v ↔
      ∀ j : Fin N, ∃ g : ℝ → ℝ, ContinuousOn g (P.closedCell j) ∧ Set.EqOn v g (P.cell j) :=
  Iff.rfl

/-- Zero function satisfies `HasCellTraces`. -/
@[simp] theorem hasCellTraces_zero : HasCellTraces P 0 := fun _ ↦
  ⟨0, continuousOn_const, Set.eqOn_refl _ _⟩

/-- Constant functions satisfy `HasCellTraces`. -/
theorem hasCellTraces_const (c : ℝ) : HasCellTraces P (fun _ ↦ c) := fun _ ↦
  ⟨fun _ ↦ c, continuousOn_const, Set.eqOn_refl _ _⟩

/-- Every function continuous on `[a, b]` satisfies `HasCellTraces P`. -/
theorem hasCellTraces_of_continuousOn_Icc {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) :
    HasCellTraces P w := fun j ↦ ⟨w, hw.mono (P.closedCell_subset_Icc j), Set.eqOn_refl _ _⟩

end NodeJumpAndAvg

section HasCellTracesClosure

variable {a b : ℝ} {N : ℕ} {P : Partition1D a b N}

/-- Closure of `HasCellTraces` under addition. -/
theorem HasCellTraces.add {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v) :
    HasCellTraces P (u + v) := fun j ↦ by
  obtain ⟨gu, hgu_c, hgu_eq⟩ := hu j
  obtain ⟨gv, hgv_c, hgv_eq⟩ := hv j
  exact ⟨gu + gv, hgu_c.add hgv_c, fun x hx ↦ congrArg₂ (· + ·) (hgu_eq hx) (hgv_eq hx)⟩

/-- Closure of `HasCellTraces` under scalar multiplication. -/
theorem HasCellTraces.smul {v : ℝ → ℝ} (c : ℝ) (hv : HasCellTraces P v) :
    HasCellTraces P (c • v) := fun j ↦ by
  obtain ⟨g, hg_c, hg_eq⟩ := hv j
  exact ⟨c • g, continuousOn_const.smul hg_c, fun x hx ↦ congrArg (c * ·) (hg_eq hx)⟩

/-- Closure of `HasCellTraces` under negation. -/
theorem HasCellTraces.neg {v : ℝ → ℝ} (hv : HasCellTraces P v) : HasCellTraces P (-v) := by
  simpa using hv.smul (-1 : ℝ)

/-- Closure of `HasCellTraces` under subtraction. -/
theorem HasCellTraces.sub {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v) :
    HasCellTraces P (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Every `HasCellTraces` function converges from the right at `P.node j` for `j < N`. -/
theorem HasCellTraces.tendsto_rightLim {v : ℝ → ℝ} (hv : HasCellTraces P v) {j : Fin (N + 1)}
    (hj : j.val < N) :
    Tendsto v (nhdsWithin (P.node j) (Set.Ioi (P.node j))) (nhds (rightLim v (P.node j))) := by
  let k : Fin N := ⟨j.val, hj⟩
  have hjk : k.castSucc = j := Fin.ext rfl
  obtain ⟨g, hg_c, hg_eq⟩ := hv k
  rw [Partition1D.closedCell_def] at hg_c
  rw [Partition1D.cell_def] at hg_eq
  have hlim_g : rightLim v (P.node k.castSucc) = g (P.node k.castSucc) := by
    rw [rightLim_congr_Ioo (P.node_castSucc_lt_succ k) hg_eq]
    exact rightLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ k) hg_c
  have ht_g : Tendsto g (nhdsWithin (P.node k.castSucc) (Set.Ioi (P.node k.castSucc)))
      (nhds (g (P.node k.castSucc))) :=
    (hg_c _ (Set.left_mem_Icc.mpr (P.node_castSucc_le_succ k))).tendsto.mono_left
      (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (P.node_castSucc_lt_succ k))
          Set.Ioo_subset_Icc_self))
  have ht_v : Tendsto v (nhdsWithin (P.node k.castSucc) (Set.Ioi (P.node k.castSucc)))
      (nhds (rightLim v (P.node k.castSucc))) := by
    rw [hlim_g]
    exact ht_g.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (P.node_castSucc_lt_succ k))
      hg_eq.symm)
  simpa [hjk] using ht_v

/-- Every `HasCellTraces` function converges from the left at `P.node j` for `0 < j`. -/
theorem HasCellTraces.tendsto_leftLim {v : ℝ → ℝ} (hv : HasCellTraces P v) {j : Fin (N + 1)}
    (hj : 0 < j.val) :
    Tendsto v (nhdsWithin (P.node j) (Set.Iio (P.node j))) (nhds (leftLim v (P.node j))) := by
  let k : Fin N := ⟨j.val - 1, by omega⟩
  have hjk : k.succ = j := by ext; simp [k]; omega
  obtain ⟨g, hg_c, hg_eq⟩ := hv k
  rw [Partition1D.closedCell_def] at hg_c
  rw [Partition1D.cell_def] at hg_eq
  have hlim_g : leftLim v (P.node k.succ) = g (P.node k.succ) := by
    rw [leftLim_congr_Ioo (P.node_castSucc_lt_succ k) hg_eq]
    exact leftLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ k) hg_c
  have ht_g : Tendsto g (nhdsWithin (P.node k.succ) (Set.Iio (P.node k.succ)))
      (nhds (g (P.node k.succ))) :=
    (hg_c _ (Set.right_mem_Icc.mpr (P.node_castSucc_le_succ k))).tendsto.mono_left
      (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (P.node_castSucc_lt_succ k))
          Set.Ioo_subset_Icc_self))
  have ht_v : Tendsto v (nhdsWithin (P.node k.succ) (Set.Iio (P.node k.succ)))
      (nhds (leftLim v (P.node k.succ))) := by
    rw [hlim_g]
    exact ht_g.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (P.node_castSucc_lt_succ k))
      hg_eq.symm)
  simpa [hjk] using ht_v

/-- Additivity of `rightLim` at `P.node j` (`j < N`) under `HasCellTraces`. -/
theorem HasCellTraces.rightLim_add {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v)
    {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (u + v) (P.node j) = rightLim u (P.node j) + rightLim v (P.node j) :=
  rightLim_eq_of_tendsto ((hu.tendsto_rightLim hj).add (hv.tendsto_rightLim hj))

/-- Additivity of `leftLim` at `P.node j` (`0 < j`) under `HasCellTraces`. -/
theorem HasCellTraces.leftLim_add {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v)
    {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim (u + v) (P.node j) = leftLim u (P.node j) + leftLim v (P.node j) :=
  leftLim_eq_of_tendsto ((hu.tendsto_leftLim hj).add (hv.tendsto_leftLim hj))

/-- Scalar linearity of `rightLim` at `P.node j` (`j < N`) under `HasCellTraces`. -/
theorem HasCellTraces.rightLim_smul (c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u)
    {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (c • u) (P.node j) = c * rightLim u (P.node j) :=
  rightLim_eq_of_tendsto ((hu.tendsto_rightLim hj).const_mul c)

/-- Scalar linearity of `leftLim` at `P.node j` (`0 < j`) under `HasCellTraces`. -/
theorem HasCellTraces.leftLim_smul (c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u)
    {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim (c • u) (P.node j) = c * leftLim u (P.node j) :=
  leftLim_eq_of_tendsto ((hu.tendsto_leftLim hj).const_mul c)

end HasCellTracesClosure

section JumpLinearityAndIBP

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Submodule of functions on `ℝ` admitting continuous traces on every cell of `P`. -/
def cellTracesSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | HasCellTraces P v}
  zero_mem' := hasCellTraces_zero P
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hv := hv.smul c

@[simp, grind =] theorem mem_cellTracesSubmodule {v : ℝ → ℝ} :
    v ∈ cellTracesSubmodule P ↔ HasCellTraces P v := Iff.rfl

@[simp, grind =] theorem nodeJump_zero_fn (j : Fin (N + 1)) : nodeJump P 0 j = 0 := by
  rw [nodeJump_def]
  change (if j.val = 0 then rightLim (fun _ ↦ (0 : ℝ)) (P.node j)
    else if j.val = N then -leftLim (fun _ ↦ (0 : ℝ)) (P.node j)
    else rightLim (fun _ ↦ (0 : ℝ)) (P.node j) - leftLim (fun _ ↦ (0 : ℝ)) (P.node j)) = 0
  split_ifs <;> simp

@[simp, grind =] theorem nodeAvg_zero_fn (j : Fin (N + 1)) : nodeAvg P 0 j = 0 := by
  rw [nodeAvg_def]
  change (if j.val = 0 then rightLim (fun _ ↦ (0 : ℝ)) (P.node j)
    else if j.val = N then leftLim (fun _ ↦ (0 : ℝ)) (P.node j)
    else (rightLim (fun _ ↦ (0 : ℝ)) (P.node j) + leftLim (fun _ ↦ (0 : ℝ)) (P.node j)) / 2) = 0
  split_ifs <;> simp

/-- Additivity of `nodeJump` on `HasCellTraces` functions. -/
theorem nodeJump_add {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v)
    (j : Fin (N + 1)) : nodeJump P (u + v) j = nodeJump P u j + nodeJump P v j := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeJump_zero, nodeJump_zero, nodeJump_zero, ← P.node_zero_eq]
    exact hu.rightLim_add hv P.pos_N
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeJump_last, nodeJump_last, nodeJump_last,
        ← P.node_last_eq, hu.leftLim_add hv (by simp [P.pos_N])]
      ring
    · have hpos : 0 < j.val := by omega
      have hlt : j.val < N := by omega
      rw [nodeJump_interior P _ hpos hlt, nodeJump_interior P _ hpos hlt,
        nodeJump_interior P _ hpos hlt, hu.rightLim_add hv hlt, hu.leftLim_add hv hpos]; ring

/-- Scalar linearity of `nodeJump` on `HasCellTraces` functions. -/
theorem nodeJump_smul (c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin (N + 1)) :
    nodeJump P (c • u) j = c * nodeJump P u j := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeJump_zero, nodeJump_zero, ← P.node_zero_eq]
    exact hu.rightLim_smul c P.pos_N
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeJump_last, nodeJump_last, ← P.node_last_eq,
        hu.leftLim_smul c (by simp [P.pos_N])]; ring
    · have hpos : 0 < j.val := by omega
      have hlt : j.val < N := by omega
      rw [nodeJump_interior P _ hpos hlt, nodeJump_interior P _ hpos hlt,
        hu.rightLim_smul c hlt, hu.leftLim_smul c hpos]; ring

/-- Negation linearity of `nodeJump` on `HasCellTraces` functions. -/
theorem nodeJump_neg {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin (N + 1)) :
    nodeJump P (-u) j = -nodeJump P u j := by simpa using nodeJump_smul P (-1 : ℝ) hu j

/-- Subtraction linearity of `nodeJump` on `HasCellTraces` functions. -/
theorem nodeJump_sub {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v)
    (j : Fin (N + 1)) : nodeJump P (u - v) j = nodeJump P u j - nodeJump P v j := by
  rw [sub_eq_add_neg, nodeJump_add P hu hv.neg, nodeJump_neg P hv, sub_eq_add_neg]

/-- Additivity of `nodeAvg` on `HasCellTraces` functions. -/
theorem nodeAvg_add {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v)
    (j : Fin (N + 1)) : nodeAvg P (u + v) j = nodeAvg P u j + nodeAvg P v j := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeAvg_zero, nodeAvg_zero, nodeAvg_zero, ← P.node_zero_eq]
    exact hu.rightLim_add hv P.pos_N
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeAvg_last, nodeAvg_last, nodeAvg_last,
        ← P.node_last_eq]
      exact hu.leftLim_add hv (by simp [P.pos_N])
    · have hpos : 0 < j.val := by omega
      have hlt : j.val < N := by omega
      rw [nodeAvg_interior P _ hpos hlt, nodeAvg_interior P _ hpos hlt,
        nodeAvg_interior P _ hpos hlt, hu.rightLim_add hv hlt, hu.leftLim_add hv hpos]; ring

/-- Scalar linearity of `nodeAvg` on `HasCellTraces` functions. -/
theorem nodeAvg_smul (c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin (N + 1)) :
    nodeAvg P (c • u) j = c * nodeAvg P u j := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeAvg_zero, nodeAvg_zero, ← P.node_zero_eq]
    exact hu.rightLim_smul c P.pos_N
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeAvg_last, nodeAvg_last, ← P.node_last_eq]
      exact hu.leftLim_smul c (by simp [P.pos_N])
    · have hpos : 0 < j.val := by omega
      have hlt : j.val < N := by omega
      rw [nodeAvg_interior P _ hpos hlt, nodeAvg_interior P _ hpos hlt,
        hu.rightLim_smul c hlt, hu.leftLim_smul c hpos]; ring

/-- Negation linearity of `nodeAvg` on `HasCellTraces` functions. -/
theorem nodeAvg_neg {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin (N + 1)) :
    nodeAvg P (-u) j = -nodeAvg P u j := by simpa using nodeAvg_smul P (-1 : ℝ) hu j

/-- Subtraction linearity of `nodeAvg` on `HasCellTraces` functions. -/
theorem nodeAvg_sub {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v)
    (j : Fin (N + 1)) : nodeAvg P (u - v) j = nodeAvg P u j - nodeAvg P v j := by
  rw [sub_eq_add_neg, nodeAvg_add P hu hv.neg, nodeAvg_neg P hv, sub_eq_add_neg]

/-- For `w` continuous on `[a, b]`, interior node jumps vanish (`0 < j < N`). -/
theorem nodeJump_of_continuousOn_Icc_interior {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b))
    {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) : nodeJump P w j = 0 := by
  rw [nodeJump_interior P w hj0 hjN]
  have hlt_b : P.node j < b := (P.strictMono_node (by simp [Fin.lt_def, hjN])).trans_eq P.node_last
  have hlt_a : a < P.node j :=
    P.node_zero.symm.trans_lt (P.strictMono_node (by simp [Fin.lt_def, hj0]))
  rw [rightLim_eq_of_continuousOn_Icc hlt_b (hw.mono (Set.Icc_subset_Icc_left (P.left_le_node j))),
    leftLim_eq_of_continuousOn_Icc hlt_a (hw.mono (Set.Icc_subset_Icc_right (P.node_le_right j))),
    sub_self]

/-- For `w` continuous on `[a, b]`, the left-boundary jump is `w a`. -/
theorem nodeJump_zero_of_continuousOn_Icc {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) :
    nodeJump P w 0 = w a := by
  rw [nodeJump_zero, rightLim_eq_of_continuousOn_Icc P.lt_endpoints hw]

/-- For `w` continuous on `[a, b]`, the right-boundary jump is `-w b`. -/
theorem nodeJump_last_of_continuousOn_Icc {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) :
    nodeJump P w (Fin.last N) = -w b := by
  rw [nodeJump_last, leftLim_eq_of_continuousOn_Icc P.lt_endpoints hw]

/-- For `w` continuous on `[a, b]`, `{w}_j = w(x_j)` at every node `0 ≤ j ≤ N`. -/
theorem nodeAvg_of_continuousOn_Icc {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b))
    (j : Fin (N + 1)) : nodeAvg P w j = w (P.node j) := by
  by_cases hj0 : j.val = 0
  · have hjeq : j = 0 := Fin.ext hj0
    rw [hjeq, nodeAvg_zero, P.node_zero_eq, rightLim_eq_of_continuousOn_Icc P.lt_endpoints hw]
  · by_cases hjN : j.val = N
    · have hjeq : j = Fin.last N := Fin.ext hjN
      rw [hjeq, nodeAvg_last, P.node_last_eq, leftLim_eq_of_continuousOn_Icc P.lt_endpoints hw]
    · have hpos : 0 < j.val := by omega
      have hlt : j.val < N := by omega
      have hlt_b : P.node j < b :=
        (P.strictMono_node (by simp [Fin.lt_def, hlt])).trans_eq P.node_last
      have hlt_a : a < P.node j :=
        P.node_zero.symm.trans_lt (P.strictMono_node (by simp [Fin.lt_def, hpos]))
      rw [nodeAvg_interior P w hpos hlt,
        rightLim_eq_of_continuousOn_Icc hlt_b
          (hw.mono (Set.Icc_subset_Icc_left (P.left_le_node j))),
        leftLim_eq_of_continuousOn_Icc hlt_a
          (hw.mono (Set.Icc_subset_Icc_right (P.node_le_right j)))]
      ring

/-! #### Telescoping Boundary-to-Interface Sums and Elementwise Integration by Parts -/

/-- Master boundary-to-node reindexing identity converting cell endpoint differences
`∑_{j=1}^N (L(j) - R(j - 1))` into a sum over all mesh nodes `i = 0, …, N`. -/
theorem sum_cell_boundary_eq_sum_nodes (P : Partition1D a b N) (L R : Fin (N + 1) → ℝ) :
    (∑ j : Fin N, (L j.succ - R j.castSucc)) =
      ∑ i : Fin (N + 1),
        (if i.val = 0 then -R i else if i.val = N then L i else L i - R i) := by
  have hL : (∑ i : Fin (N + 1), if i.val = 0 then (0 : ℝ) else L i) = ∑ j : Fin N, L j.succ := by
    rw [Fin.sum_univ_succ]
    simp
  have hR : (∑ i : Fin (N + 1), if i.val = N then (0 : ℝ) else R i) =
      ∑ j : Fin N, R j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.ne_of_lt j.isLt]
  rw [Finset.sum_sub_distrib, ← hL, ← hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hN_ne : N ≠ 0 := P.ne_zero_N
  by_cases hi0 : i.val = 0
  · simp only [hi0, hN_ne.symm, ↓reduceIte, zero_sub]
  · by_cases hiN : i.val = N
    · simp only [hiN, hN_ne, ↓reduceIte, sub_zero]
    · simp only [hi0, hiN, ↓reduceIte]

/-- Fundamental DG interface-sum identity for single-valued node weights `w`:
`∑_{j=1}^N (w_j v(x_j⁻) - w_{j-1} v(x_{j-1}⁺)) = - ∑_{j=0}^N w_j [v]_j`. -/
theorem sum_cell_boundary_mul_eq_neg_sum_nodeJump (w : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    (∑ j : Fin N,
        (w j.succ * leftLim v (P.node j.succ) - w j.castSucc * rightLim v (P.node j.castSucc))) =
      -∑ j : Fin (N + 1), w j * nodeJump P v j := by
  have hN_ne : N ≠ 0 := P.ne_zero_N
  rw [sum_cell_boundary_eq_sum_nodes P (fun i ↦ w i * leftLim v (P.node i))
    (fun i ↦ w i * rightLim v (P.node i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi0 : i.val = 0
  · simp only [nodeJump_def, hi0, ↓reduceIte]
  · by_cases hiN : i.val = N
    · simp only [nodeJump_def, hiN, hN_ne, ↓reduceIte, mul_neg, neg_neg]
    · simp only [nodeJump_def, hi0, hiN, ↓reduceIte]
      ring

/-- Two-sided DG interface jump-average product identity across all cells and boundaries. -/
theorem sum_cell_product_boundary_eq_jumps (u v : ℝ → ℝ) :
    (∑ j : Fin N,
        (leftLim u (P.node j.succ) * leftLim v (P.node j.succ) -
          rightLim u (P.node j.castSucc) * rightLim v (P.node j.castSucc))) =
      -(∑ i : Fin (N + 1),
        if i.val = 0 ∨ i.val = N then nodeAvg P u i * nodeJump P v i
        else nodeAvg P u i * nodeJump P v i + nodeJump P u i * nodeAvg P v i) := by
  have hN_ne : N ≠ 0 := P.ne_zero_N
  rw [sum_cell_boundary_eq_sum_nodes P (fun i ↦ leftLim u (P.node i) * leftLim v (P.node i))
    (fun i ↦ rightLim u (P.node i) * rightLim v (P.node i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi0 : i.val = 0
  · simp only [hi0, true_or, ↓reduceIte, nodeAvg_def, nodeJump_def]
  · by_cases hiN : i.val = N
    · simp only [hiN, hN_ne, or_true, ↓reduceIte, nodeAvg_def, nodeJump_def, mul_neg, neg_neg]
    · simp only [hi0, hiN, or_self, ↓reduceIte, nodeAvg_def, nodeJump_def]
      ring

/-- Cellwise integration by parts on `P.cell j` for functions agreeing on `P.cell j` with `C¹`
functions on `P.closedCell j`. -/
theorem cell_integration_by_parts (j : Fin N) {u v gu gv : ℝ → ℝ}
    (hgu : ContDiffOn ℝ 1 gu (P.closedCell j)) (hgv : ContDiffOn ℝ 1 gv (P.closedCell j))
    (hu : Set.EqOn u gu (P.cell j)) (hv : Set.EqOn v gv (P.cell j)) :
    cellInner P j (deriv u) v + cellInner P j u (deriv v) =
      leftLim u (P.node j.succ) * leftLim v (P.node j.succ) -
        rightLim u (P.node j.castSucc) * rightLim v (P.node j.castSucc) := by
  have hlt := P.node_castSucc_lt_succ j
  have hle := P.node_castSucc_le_succ j
  have hu_ioo : Set.EqOn u gu (Set.Ioo (P.node j.castSucc) (P.node j.succ)) := by
    rwa [← Partition1D.cell_def]
  have hv_ioo : Set.EqOn v gv (Set.Ioo (P.node j.castSucc) (P.node j.succ)) := by
    rwa [← Partition1D.cell_def]
  have hdu : Set.EqOn (deriv u) (derivWithin gu (P.closedCell j)) (P.cell j) := fun x hx ↦ by
    have hx_ioo : x ∈ Set.Ioo (P.node j.castSucc) (P.node j.succ) := by
      rwa [← Partition1D.cell_def]
    exact (eqOn_deriv_of_eqOn_Ioo hu_ioo hx_ioo).trans (derivWithin_of_mem_nhds
      (Filter.mem_of_superset ((P.isOpen_cell j).mem_nhds hx) (P.cell_subset_closedCell j))).symm
  have hdv : Set.EqOn (deriv v) (derivWithin gv (P.closedCell j)) (P.cell j) := fun x hx ↦ by
    have hx_ioo : x ∈ Set.Ioo (P.node j.castSucc) (P.node j.succ) := by
      rwa [← Partition1D.cell_def]
    exact (eqOn_deriv_of_eqOn_Ioo hv_ioo hx_ioo).trans (derivWithin_of_mem_nhds
      (Filter.mem_of_superset ((P.isOpen_cell j).mem_nhds hx) (P.cell_subset_closedCell j))).symm
  rw [cellInner_congr_eqOn P j hdu hv, cellInner_congr_eqOn P j hu hdv]
  have hgu_c : ContinuousOn gu (P.closedCell j) := hgu.continuousOn
  have hgv_c : ContinuousOn gv (P.closedCell j) := hgv.continuousOn
  have hdu_c : ContinuousOn (derivWithin gu (P.closedCell j)) (P.closedCell j) := by
    rw [Partition1D.closedCell_def] at hgu ⊢
    exact hgu.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hdv_c : ContinuousOn (derivWithin gv (P.closedCell j)) (P.closedCell j) := by
    rw [Partition1D.closedCell_def] at hgv ⊢
    exact hgv.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hint1 : IntegrableOn (fun x ↦ derivWithin gu (P.closedCell j) x * gv x) (P.cell j) :=
    ((hdu_c.mul hgv_c).integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  have hint2 : IntegrableOn (fun x ↦ gu x * derivWithin gv (P.closedCell j) x) (P.cell j) :=
    ((hgu_c.mul hdv_c).integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  have hint_ivl : IntervalIntegrable
      (fun x ↦ derivWithin gu (P.closedCell j) x * gv x + gu x * derivWithin gv (P.closedCell j) x)
      volume (P.node j.castSucc) (P.node j.succ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle, ← Partition1D.cell_def]
    exact hint1.add hint2
  rw [cellInner_def, cellInner_def, ← integral_add hint1 hint2, Partition1D.cell_def,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hftc :
      (∫ x in P.node j.castSucc..P.node j.succ,
          (derivWithin gu (P.closedCell j) x * gv x +
            gu x * derivWithin gv (P.closedCell j) x)) =
        gu (P.node j.succ) * gv (P.node j.succ) -
          gu (P.node j.castSucc) * gv (P.node j.castSucc) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (by rw [← Partition1D.closedCell_def]; exact hgu_c.mul hgv_c) (fun x hx ↦ ?_) hint_ivl
    have hx_cell : x ∈ P.cell j := by rwa [Partition1D.cell_def]
    have hx_closed : x ∈ P.closedCell j := P.cell_subset_closedCell j hx_cell
    have hnhds : P.closedCell j ∈ nhds x :=
      Filter.mem_of_superset ((P.isOpen_cell j).mem_nhds hx_cell) (P.cell_subset_closedCell j)
    have hgu_d : HasDerivAt gu (derivWithin gu (P.closedCell j) x) x :=
      ((hgu.differentiableOn one_ne_zero x hx_closed).hasDerivWithinAt).hasDerivAt hnhds
    have hgv_d : HasDerivAt gv (derivWithin gv (P.closedCell j) x) x :=
      ((hgv.differentiableOn one_ne_zero x hx_closed).hasDerivWithinAt).hasDerivAt hnhds
    exact hgu_d.mul hgv_d
  rw [hftc, leftLim_congr_Ioo hlt hu_ioo, leftLim_congr_Ioo hlt hv_ioo,
    rightLim_congr_Ioo hlt hu_ioo, rightLim_congr_Ioo hlt hv_ioo,
    leftLim_eq_of_continuousOn_Icc hlt (by rwa [← Partition1D.closedCell_def]),
    leftLim_eq_of_continuousOn_Icc hlt (by rwa [← Partition1D.closedCell_def]),
    rightLim_eq_of_continuousOn_Icc hlt (by rwa [← Partition1D.closedCell_def]),
    rightLim_eq_of_continuousOn_Icc hlt (by rwa [← Partition1D.closedCell_def])]

/-- Summed elementwise integration by parts when `u` is `C¹` on `[a, b]` and `v` is cellwise `C¹`:
`∑_{j=1}^N ((u', v)_{I_j} + (u, v')_{I_j}) = - ∑_{j=0}^N u(x_j) [v]_j`. -/
theorem sum_cell_integration_by_parts_continuous_left {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc a b))
    (hv : ∀ j : Fin N,
      ∃ gv : ℝ → ℝ, ContDiffOn ℝ 1 gv (P.closedCell j) ∧ Set.EqOn v gv (P.cell j)) :
    (∑ j : Fin N, (cellInner P j (deriv u) v + cellInner P j u (deriv v))) =
      -∑ j : Fin (N + 1), u (P.node j) * nodeJump P v j := by
  have hcell : ∀ j : Fin N,
      cellInner P j (deriv u) v + cellInner P j u (deriv v) =
        u (P.node j.succ) * leftLim v (P.node j.succ) -
          u (P.node j.castSucc) * rightLim v (P.node j.castSucc) := fun j ↦ by
    obtain ⟨gv, hgv_c, hgv_eq⟩ := hv j
    have hgu : ContDiffOn ℝ 1 u (P.closedCell j) := hu.mono (P.closedCell_subset_Icc j)
    rw [cell_integration_by_parts P j hgu hgv_c (Set.eqOn_refl _ _) hgv_eq]
    have hlt := P.node_castSucc_lt_succ j
    have hgu_cont : ContinuousOn u (Set.Icc (P.node j.castSucc) (P.node j.succ)) := by
      rw [← Partition1D.closedCell_def]
      exact hgu.continuousOn
    rw [leftLim_eq_of_continuousOn_Icc hlt hgu_cont, rightLim_eq_of_continuousOn_Icc hlt hgu_cont]
  simp_rw [hcell]
  exact sum_cell_boundary_mul_eq_neg_sum_nodeJump P (fun i ↦ u (P.node i)) v

end JumpLinearityAndIBP

end TracesAndJumps

/-! ### 3. Discontinuous Finite Element Space `dgSpace P k` -/

section DGSpace

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Piecewise polynomial function on `ℝ` associated to `p : Fin N → ℝ[X]`, equal to `(p j).eval x`
on the unique `P.halfOpenCell j` containing `x ∈ [a, b]`, and `0` outside `[a, b]`. -/
noncomputable def piecewisePoly (p : Fin N → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ j : Fin N, (P.halfOpenCell j).indicator (fun y ↦ (p j).eval y) x

/-- Unfolded definition of `piecewisePoly`. -/
theorem piecewisePoly_def (p : Fin N → ℝ[X]) (x : ℝ) :
    piecewisePoly P p x = ∑ j : Fin N, (P.halfOpenCell j).indicator (fun y ↦ (p j).eval y) x := rfl

/-- Evaluation of `piecewisePoly P p` on `P.halfOpenCell j` equals `(p j).eval x`. -/
theorem piecewisePoly_of_mem_halfOpenCell (p : Fin N → ℝ[X]) {j : Fin N} {x : ℝ}
    (hx : x ∈ P.halfOpenCell j) : piecewisePoly P p x = (p j).eval x := by
  rw [piecewisePoly_def, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k _ hkj
    exact Set.indicator_of_notMem
      (fun hxk ↦ Set.disjoint_left.mp (P.disjoint_halfOpenCell hkj) hxk hx) _
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Evaluation of `piecewisePoly P p` on `P.cell j` equals `(p j).eval x`. -/
theorem piecewisePoly_of_mem_cell (p : Fin N → ℝ[X]) {j : Fin N} {x : ℝ}
    (hx : x ∈ P.cell j) : piecewisePoly P p x = (p j).eval x :=
  piecewisePoly_of_mem_halfOpenCell P p (P.cell_subset_halfOpenCell j hx)

/-- Pointwise agreement of `piecewisePoly P p` with `(p j).eval` on `P.cell j`. -/
theorem eqOn_piecewisePoly_cell (p : Fin N → ℝ[X]) (j : Fin N) :
    Set.EqOn (piecewisePoly P p) (fun x ↦ (p j).eval x) (P.cell j) := fun _ hx ↦
  piecewisePoly_of_mem_cell P p hx

/-- Outside `[a, b]`, `piecewisePoly P p` vanishes identically. -/
theorem piecewisePoly_of_notMem_Icc (p : Fin N → ℝ[X]) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    piecewisePoly P p x = 0 := by
  rw [piecewisePoly_def]
  exact Finset.sum_eq_zero fun j _ ↦
    Set.indicator_of_notMem (fun hxj ↦ hx (P.halfOpenCell_subset_Icc j hxj)) _

@[simp, grind =] theorem piecewisePoly_zero : piecewisePoly P 0 = 0 := by
  ext x; simp [piecewisePoly_def]

@[simp, grind =] theorem piecewisePoly_add (p q : Fin N → ℝ[X]) :
    piecewisePoly P (p + q) = piecewisePoly P p + piecewisePoly P q := by
  ext x
  simp only [piecewisePoly_def, Pi.add_apply, Polynomial.eval_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ P.halfOpenCell j <;> simp [hx]

@[simp, grind =] theorem piecewisePoly_smul (c : ℝ) (p : Fin N → ℝ[X]) :
    piecewisePoly P (c • p) = c • piecewisePoly P p := by
  ext x
  simp only [piecewisePoly_def, Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ P.halfOpenCell j <;> simp [hx]

@[simp, grind =] theorem piecewisePoly_neg (p : Fin N → ℝ[X]) :
    piecewisePoly P (-p) = -piecewisePoly P p := by simpa using piecewisePoly_smul P (-1 : ℝ) p

@[simp, grind =] theorem piecewisePoly_sub (p q : Fin N → ℝ[X]) :
    piecewisePoly P (p - q) = piecewisePoly P p - piecewisePoly P q := by
  rw [sub_eq_add_neg, piecewisePoly_add, piecewisePoly_neg, sub_eq_add_neg]

/-- `ℝ`-linear map bundling `piecewisePoly P`. -/
noncomputable def piecewisePolyLinearMap : (Fin N → ℝ[X]) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := piecewisePoly P
  map_add' := piecewisePoly_add P
  map_smul' := piecewisePoly_smul P

@[simp, grind =] theorem piecewisePolyLinearMap_apply (p : Fin N → ℝ[X]) :
    piecewisePolyLinearMap P p = piecewisePoly P p := rfl

private lemma poly_eq_zero_of_eqOn_cell {r : ℝ[X]} (j : Fin N)
    (hr : Set.EqOn (fun x ↦ r.eval x) 0 (P.cell j)) : r = 0 := by
  have hinf : (P.cell j).Infinite := by
    rw [Partition1D.cell_def]; exact Set.Ioo_infinite (P.node_castSucc_lt_succ j)
  exact Polynomial.eq_of_infinite_eval_eq r 0 (hinf.mono fun x hx ↦ by simpa using hr hx)

/-- `cellNormSq P j (piecewisePoly P p) = 0` if and only if `p j = 0`. -/
@[simp, grind =] theorem cellNormSq_piecewisePoly_eq_zero_iff (p : Fin N → ℝ[X]) (j : Fin N) :
    cellNormSq P j (piecewisePoly P p) = 0 ↔ p j = 0 := by
  rw [cellNormSq_congr_eqOn P j (eqOn_piecewisePoly_cell P p j), cellNormSq_def]
  constructor
  · intro h0
    have hcont : Continuous fun x : ℝ ↦ ((p j).eval x) ^ 2 := (p j).continuous.pow 2
    have hint : IntegrableOn (fun x ↦ ((p j).eval x) ^ 2) (P.cell j) :=
      (hcont.continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
        (P.cell_subset_closedCell j)
    have hae : (fun x ↦ ((p j).eval x) ^ 2) =ᵐ[volume.restrict (P.cell j)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp h0
    have heq : Set.EqOn (fun x ↦ ((p j).eval x) ^ 2) 0 (P.cell j) :=
      Measure.eqOn_open_of_ae_eq hae (P.isOpen_cell j) hcont.continuousOn continuousOn_const
    exact poly_eq_zero_of_eqOn_cell P j fun x hx ↦ sq_eq_zero_iff.mp (heq hx)
  · intro hp0; simp [hp0]

/-- Injectivity of `piecewisePoly P`. -/
theorem piecewisePoly_injective : Function.Injective (piecewisePoly P) := fun p q hpq ↦ by
  have hsub : piecewisePoly P (p - q) = 0 := by rw [piecewisePoly_sub, hpq, sub_self]
  ext j : 1
  refine sub_eq_zero.mp ((cellNormSq_piecewisePoly_eq_zero_iff P (p - q) j).mp ?_)
  rw [hsub, cellNormSq_zero]

/-- On `P.cell j`, `deriv (piecewisePoly P p)` agrees with `(p j).derivative.eval`. -/
theorem eqOn_deriv_piecewisePoly_cell (p : Fin N → ℝ[X]) (j : Fin N) :
    Set.EqOn (deriv (piecewisePoly P p)) (fun x ↦ (p j).derivative.eval x) (P.cell j) := by
  have h := eqOn_piecewisePoly_cell P p j
  rw [Partition1D.cell_def] at h ⊢
  exact (eqOn_deriv_of_eqOn_Ioo h).trans fun _ _ ↦ (p j).deriv

/-- On `P.cell j`, `deriv (deriv (piecewisePoly P p))` agrees with
`(p j).derivative.derivative.eval`. -/
theorem eqOn_deriv_deriv_piecewisePoly_cell (p : Fin N → ℝ[X]) (j : Fin N) :
    Set.EqOn (deriv (deriv (piecewisePoly P p)))
      (fun x ↦ (p j).derivative.derivative.eval x) (P.cell j) := by
  have h := eqOn_deriv_piecewisePoly_cell P p j
  rw [Partition1D.cell_def] at h ⊢
  exact (eqOn_deriv_of_eqOn_Ioo h).trans fun _ _ ↦ (p j).derivative.deriv

/-- Every `piecewisePoly P p` has continuous cell traces (`HasCellTraces`). -/
theorem hasCellTraces_piecewisePoly (p : Fin N → ℝ[X]) : HasCellTraces P (piecewisePoly P p) :=
  fun j ↦ ⟨fun x ↦ (p j).eval x, (p j).continuous.continuousOn, eqOn_piecewisePoly_cell P p j⟩

/-- First classical derivative `deriv (piecewisePoly P p)` has `HasCellTraces`. -/
theorem hasCellTraces_deriv_piecewisePoly (p : Fin N → ℝ[X]) :
    HasCellTraces P (deriv (piecewisePoly P p)) := fun j ↦
  ⟨fun x ↦ (p j).derivative.eval x, (p j).derivative.continuous.continuousOn,
    eqOn_deriv_piecewisePoly_cell P p j⟩

/-- Second classical derivative `deriv (deriv (piecewisePoly P p))` has `HasCellTraces`. -/
theorem hasCellTraces_deriv_deriv_piecewisePoly (p : Fin N → ℝ[X]) :
    HasCellTraces P (deriv (deriv (piecewisePoly P p))) := fun j ↦
  ⟨fun x ↦ (p j).derivative.derivative.eval x,
    (p j).derivative.derivative.continuous.continuousOn, eqOn_deriv_deriv_piecewisePoly_cell P p j⟩

@[simp, grind =] theorem rightLim_piecewisePoly_castSucc (p : Fin N → ℝ[X]) (j : Fin N) :
    rightLim (piecewisePoly P p) (P.node j.castSucc) = (p j).eval (P.node j.castSucc) :=
  rightLim_eq_eval_of_eqOn_Ioo (P.node_castSucc_lt_succ j)
    (by rw [← Partition1D.cell_def]; exact eqOn_piecewisePoly_cell P p j)

@[simp, grind =] theorem leftLim_piecewisePoly_succ (p : Fin N → ℝ[X]) (j : Fin N) :
    leftLim (piecewisePoly P p) (P.node j.succ) = (p j).eval (P.node j.succ) :=
  leftLim_eq_eval_of_eqOn_Ioo (P.node_castSucc_lt_succ j)
    (by rw [← Partition1D.cell_def]; exact eqOn_piecewisePoly_cell P p j)

@[simp, grind =] theorem rightLim_deriv_piecewisePoly_castSucc (p : Fin N → ℝ[X]) (j : Fin N) :
    rightLim (deriv (piecewisePoly P p)) (P.node j.castSucc) =
      (p j).derivative.eval (P.node j.castSucc) :=
  rightLim_deriv_eq_eval_of_eqOn_Ioo (P.node_castSucc_lt_succ j)
    (by rw [← Partition1D.cell_def]; exact eqOn_piecewisePoly_cell P p j)

@[simp, grind =] theorem leftLim_deriv_piecewisePoly_succ (p : Fin N → ℝ[X]) (j : Fin N) :
    leftLim (deriv (piecewisePoly P p)) (P.node j.succ) = (p j).derivative.eval (P.node j.succ) :=
  leftLim_deriv_eq_eval_of_eqOn_Ioo (P.node_castSucc_lt_succ j)
    (by rw [← Partition1D.cell_def]; exact eqOn_piecewisePoly_cell P p j)

@[simp, grind =] theorem rightLim_deriv_deriv_piecewisePoly_castSucc (p : Fin N → ℝ[X])
    (j : Fin N) : rightLim (deriv (deriv (piecewisePoly P p))) (P.node j.castSucc) =
      (p j).derivative.derivative.eval (P.node j.castSucc) :=
  rightLim_deriv_deriv_eq_eval_of_eqOn_Ioo (P.node_castSucc_lt_succ j)
    (by rw [← Partition1D.cell_def]; exact eqOn_piecewisePoly_cell P p j)

@[simp, grind =] theorem leftLim_deriv_deriv_piecewisePoly_succ (p : Fin N → ℝ[X]) (j : Fin N) :
    leftLim (deriv (deriv (piecewisePoly P p))) (P.node j.succ) =
      (p j).derivative.derivative.eval (P.node j.succ) :=
  leftLim_deriv_deriv_eq_eval_of_eqOn_Ioo (P.node_castSucc_lt_succ j)
    (by rw [← Partition1D.cell_def]; exact eqOn_piecewisePoly_cell P p j)

/-- Every `piecewisePoly P p` belongs to the broken Sobolev space `MemBrokenH P m` of every order
`m : ℕ`. -/
theorem memBrokenH_piecewisePoly (p : Fin N → ℝ[X]) (m : ℕ) :
    MemBrokenH P m (piecewisePoly P p) := by
  have hcell_lp : ∀ j : Fin N,
      MemLp (piecewisePoly P p) 2 (volume.restrict (P.cell j)) := fun j ↦ by
    have hgp : MemLp (fun x ↦ (p j).eval x) 2 (volume.restrict (P.cell j)) :=
      (p j).continuous.continuousOn.memLp_restrict_of_subset_isCompact (P.isCompact_closedCell j)
        (P.measurableSet_cell j) (P.cell_subset_closedCell j) 2
    refine hgp.ae_eq ?_
    filter_upwards [ae_restrict_mem (P.measurableSet_cell j)] with x hx
    exact (piecewisePoly_of_mem_cell P p hx).symm
  refine ⟨(memLp_Ioo_iff_forall_cell P).mpr hcell_lp, fun j ↦ ?_⟩
  obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ⟨P.cell j, P.isOpen_cell j⟩) (p := 2) m isOpen_univ
    (contDiff_eval_poly (p j)).contDiffOn (P.isCompact_closedCell j)
    (P.cell_subset_closedCell j) (Set.subset_univ _)
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [ae_restrict_mem (P.measurableSet_cell j)] with x hx
  exact (piecewisePoly_of_mem_cell P p hx).symm

/-! #### `dgSpace P k`, `dgSpaceEquivPoly`, Dimension, and Vanishing Criterion -/

/-- Embedding `(Fin N → Polynomial.degreeLE ℝ k) →ₗ[ℝ] (ℝ → ℝ)` sending a tuple of degree-`≤ k`
cell polynomials to its `piecewisePoly` function. -/
noncomputable def dgEmbedLinearMap (k : ℕ) :
    (Fin N → Polynomial.degreeLE ℝ k) →ₗ[ℝ] (ℝ → ℝ) :=
  (piecewisePolyLinearMap P).comp
    (LinearMap.pi fun j ↦ (Polynomial.degreeLE ℝ k).subtype.comp (LinearMap.proj j))

@[simp, grind =] theorem dgEmbedLinearMap_apply (k : ℕ) (q : Fin N → Polynomial.degreeLE ℝ k) :
    dgEmbedLinearMap P k q = piecewisePoly P (fun j ↦ (q j).1) := rfl

/-- Injectivity of `dgEmbedLinearMap P k`. -/
theorem dgEmbedLinearMap_injective (k : ℕ) :
    Function.Injective (dgEmbedLinearMap P k) := fun _ _ hq ↦ by
  have hp := piecewisePoly_injective P hq
  ext j : 1
  exact Subtype.ext (congr_fun hp j)

/-- Discontinuous Galerkin finite element space `V_h` of degree at most `k` on partition `P`,
realized as a `Submodule ℝ (ℝ → ℝ)`. -/
noncomputable def dgSpace (k : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  LinearMap.range (dgEmbedLinearMap P k)

/-- Membership characterization for `dgSpace P k`. -/
theorem mem_dgSpace_iff {k : ℕ} {v : ℝ → ℝ} :
    v ∈ dgSpace P k ↔
      ∃ p : Fin N → ℝ[X],
        (∀ j : Fin N, p j ∈ Polynomial.degreeLE ℝ k) ∧ piecewisePoly P p = v := by
  rw [dgSpace, LinearMap.mem_range]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨fun j ↦ (q j).1, fun j ↦ (q j).2, hq⟩,
    fun ⟨p, hp, hq⟩ ↦ ⟨fun j ↦ ⟨p j, hp j⟩, hq⟩⟩

/-- `piecewisePoly P p` belongs to `dgSpace P k` whenever `∀ j, p j ∈ Polynomial.degreeLE ℝ k`. -/
theorem piecewisePoly_mem_dgSpace {k : ℕ} {p : Fin N → ℝ[X]}
    (hp : ∀ j : Fin N, p j ∈ Polynomial.degreeLE ℝ k) :
    piecewisePoly P p ∈ dgSpace P k :=
  (mem_dgSpace_iff P).mpr ⟨p, hp, rfl⟩

/-- Canonical `ℝ`-linear equivalence `dgSpace P k ≃ₗ[ℝ] (Fin N → Polynomial.degreeLE ℝ k)`. -/
noncomputable def dgSpaceEquivPoly (k : ℕ) :
    dgSpace P k ≃ₗ[ℝ] (Fin N → Polynomial.degreeLE ℝ k) :=
  (LinearEquiv.ofInjective (dgEmbedLinearMap P k) (dgEmbedLinearMap_injective P k)).symm

@[simp, grind =] theorem dgSpaceEquivPoly_symm_coe (k : ℕ) (q : Fin N → Polynomial.degreeLE ℝ k) :
    ((dgSpaceEquivPoly P k).symm q : ℝ → ℝ) = piecewisePoly P (fun j ↦ (q j).1) := rfl

@[simp] theorem piecewisePoly_dgSpaceEquivPoly {k : ℕ} (v : dgSpace P k) :
    piecewisePoly P (fun j ↦ ((dgSpaceEquivPoly P k v) j).1) = v.1 :=
  congrArg Subtype.val ((dgSpaceEquivPoly P k).symm_apply_apply v)

@[simp] theorem dgSpaceEquivPoly_piecewisePoly {k : ℕ} (q : Fin N → Polynomial.degreeLE ℝ k) :
    dgSpaceEquivPoly P k ⟨piecewisePoly P (fun j ↦ (q j).1),
      piecewisePoly_mem_dgSpace P (fun j ↦ (q j).2)⟩ = q :=
  (dgSpaceEquivPoly P k).apply_symm_apply q

/-- Cell polynomial `(dgSpaceEquivPoly P k v j).1 : ℝ[X]` representing `v ∈ dgSpace P k` on
`P.cell j`. -/
noncomputable def dgCellPoly {k : ℕ} (v : dgSpace P k) (j : Fin N) : ℝ[X] :=
  ((dgSpaceEquivPoly P k v) j).1

/-- Unfolded definition of `dgCellPoly`. -/
theorem dgCellPoly_def {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    dgCellPoly P v j = ((dgSpaceEquivPoly P k v) j).1 := rfl

/-- Degree bound `dgCellPoly P v j ∈ Polynomial.degreeLE ℝ k`. -/
theorem dgCellPoly_mem_degreeLE {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    dgCellPoly P v j ∈ Polynomial.degreeLE ℝ k := ((dgSpaceEquivPoly P k v) j).2

/-- Natural-degree bound `(dgCellPoly P v j).natDegree ≤ k`. -/
theorem natDegree_dgCellPoly_le {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    (dgCellPoly P v j).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (dgCellPoly_mem_degreeLE P v j))

@[simp] theorem piecewisePoly_dgCellPoly {k : ℕ} (v : dgSpace P k) :
    piecewisePoly P (dgCellPoly P v) = v.1 := piecewisePoly_dgSpaceEquivPoly P v

/-- On `P.cell j`, `v.1` agrees pointwise with `(dgCellPoly P v j).eval`. -/
theorem eqOn_dgCellPoly_cell {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    Set.EqOn v.1 (fun x ↦ (dgCellPoly P v j).eval x) (P.cell j) := by
  rw [← piecewisePoly_dgCellPoly P v]
  exact eqOn_piecewisePoly_cell P (dgCellPoly P v) j

/-- Every `v : dgSpace P k` has `HasCellTraces`. -/
theorem hasCellTraces_dgSpace {k : ℕ} (v : dgSpace P k) : HasCellTraces P v.1 := by
  rw [← piecewisePoly_dgCellPoly P v]
  exact hasCellTraces_piecewisePoly P _

/-- Every `v : dgSpace P k` has `HasCellTraces` for `deriv v.1`. -/
theorem hasCellTraces_deriv_dgSpace {k : ℕ} (v : dgSpace P k) : HasCellTraces P (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v]
  exact hasCellTraces_deriv_piecewisePoly P _

/-- Every `v : dgSpace P k` has `HasCellTraces` for `deriv (deriv v.1)`. -/
theorem hasCellTraces_deriv_deriv_dgSpace {k : ℕ} (v : dgSpace P k) :
    HasCellTraces P (deriv (deriv v.1)) := by
  rw [← piecewisePoly_dgCellPoly P v]
  exact hasCellTraces_deriv_deriv_piecewisePoly P _

/-- Every `v : dgSpace P k` is cellwise `C¹` on each closed cell, matching the hypothesis of
`sum_cell_integration_by_parts_continuous_left`. -/
theorem exists_contDiffOn_closedCell_dgSpace {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (P.closedCell j) ∧ Set.EqOn v.1 g (P.cell j) :=
  ⟨fun x ↦ (dgCellPoly P v j).eval x, (contDiff_eval_poly (dgCellPoly P v j)).contDiffOn,
    eqOn_dgCellPoly_cell P v j⟩

/-- Every `v : dgSpace P k` belongs to `MemBrokenH P m` for all orders `m : ℕ`. -/
theorem memBrokenH_dgSpace {k : ℕ} (v : dgSpace P k) (m : ℕ) : MemBrokenH P m v.1 := by
  rw [← piecewisePoly_dgCellPoly P v]
  exact memBrokenH_piecewisePoly P _ m

/-- Every `v : dgSpace P k` belongs to $L^2(a, b)$. -/
theorem memLp_dgSpace {k : ℕ} (v : dgSpace P k) :
    MemLp v.1 2 (volume.restrict (Set.Ioo a b)) := (memBrokenH_dgSpace P v 0).memLp

/-- Finite-dimensionality (`Module.Finite ℝ`) of `dgSpace P k`. -/
instance instModuleFiniteDgSpace (k : ℕ) : Module.Finite ℝ (dgSpace P k) := by
  let e1 : Polynomial.degreeLE ℝ k ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    (LinearEquiv.ofEq _ _ (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm).trans
      (Polynomial.degreeLTEquiv ℝ (k + 1))
  let e2 := (dgSpaceEquivPoly P k).trans (LinearEquiv.piCongrRight fun _ ↦ e1)
  exact Module.Finite.equiv e2.symm

/-- Exact dimension formula `Module.finrank ℝ (dgSpace P k) = N * (k + 1)`. -/
@[simp] theorem finrank_dgSpace (k : ℕ) : Module.finrank ℝ (dgSpace P k) = N * (k + 1) := by
  let e1 : Polynomial.degreeLE ℝ k ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    (LinearEquiv.ofEq _ _ (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm).trans
      (Polynomial.degreeLTEquiv ℝ (k + 1))
  let e2 := (dgSpaceEquivPoly P k).trans (LinearEquiv.piCongrRight fun _ ↦ e1)
  rw [e2.finrank_eq, Module.finrank_pi_fintype]; simp

/-- An element `v : dgSpace P k` is zero if and only if its squared $L^2$ norm vanishes on every
mesh cell `P.cell j`. -/
theorem dgSpace_eq_zero_iff_forall_cellNormSq {k : ℕ} (v : dgSpace P k) :
    v = 0 ↔ ∀ j : Fin N, cellNormSq P j v.1 = 0 := by
  refine ⟨by rintro rfl j; exact cellNormSq_zero P j, fun h ↦ (dgSpaceEquivPoly P k).injective ?_⟩
  rw [map_zero]; ext j : 1; apply Subtype.ext
  simp only [Pi.zero_apply, Submodule.coe_zero, ← dgCellPoly_def]
  rw [← cellNormSq_piecewisePoly_eq_zero_iff P (dgCellPoly P v) j, piecewisePoly_dgCellPoly P v]
  exact h j

end DGSpace

end Papers.arxiv_2402_08912
