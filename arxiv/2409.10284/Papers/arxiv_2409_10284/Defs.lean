module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Order.Interval.Subdivision

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Foundations for One-Dimensional PI-TFPONet Interface Problems

Foundational geometric, Sobolev, interpolation, neural-network, loss, and discrete error
definitions for one-dimensional elliptic and singularly perturbed interface problems on a strictly
ordered interval subdivision `x : Fin (M + 1) → ℝ` of `[a, b]`.

## Main declarations

* **Mesh & interface geometry**: `cellInterval`, `cellWidth`, `meshSize`, `interiorNode`,
  `interiorLeftCell`, `interiorRightCell`, `interfaceSupNorm`.
* **Broken $H^2_*(\Omega)$ space, traces, jumps & calculus**: `BrokenH2`, `cellRep`,
  `cellDerivRep`, `leftTrace`, `rightTrace`, `leftDerivTrace`, `rightDerivTrace`, `interiorJump`,
  `interiorDerivJump`, `leftBdyTrace`, `rightBdyTrace`, `norm_continuousLinearMap_real`,
  `norm_iteratedGradient_one_sq_eq_integral`, `integral_cell_value_sq_eq`,
  `integral_cell_gradient_sq_eq`, `integral_cellRep_mul_secondDeriv_eq_sub`,
  `integral_cellRep_mul_gradient_eq_sub`, `integral_cellRep_mul_gradient_eq`,
  `integral_cell_gradient_eq_sub`.
* **Broken norms**: `brokenL2NormSq`, `brokenH1SemiNormSq`, `brokenH2SemiNormSq`, `brokenH1NormSq`,
  `brokenH2NormSq`, `brokenH2Norm`, `brokenEpsNormSq`, `brokenEpsNorm`.
* **Transform & interpolation**: `coordTransform`, `cellLinearCoeff`, `cellLinearCoeff_bounds`,
  `abs_sub_endpointLinearInterp_le`.
* **FNN parameterization, losses & discrete metrics**: `IsOneDimTFPONetArch`, `evalCoeffFNN`,
  `lossC`, `lossB`, `lossJ`, `totalLoss`, `dataLoss`, `discreteRelativeL2Error`,
  `discreteRelativeLinfError`.

## Source correspondence

Formalizes the definitions and auxiliary bounds from Du, Xu, Kong, Li, and Huang,
*Physics-Informed Tailored Finite Point Operator Network for Parametric Interface Problems*
(`arXiv:2409.10284`, 2024-09-16):

* Section 2 (Preliminary): coordinate transform (`\label{eq3-1}`–`\label{eq3-2}`), jump operator
  (`\label{equ:jump definition}`), and piecewise linear coefficient $c_h$ (`\label{eq3-4}`).
* Section 3 (Methods): ReLU FNN coefficient mapping, unsupervised interface/continuity/boundary
  losses `\label{eq3-6}`–`\label{eq3-7}`, and supervised data-assimilation loss.
* Section 4 (Theoretical Results) and Appendix B: broken Sobolev norms $\|u\|_{2,\Omega}^*$ and
  $\|u\|_{\varepsilon,\Omega}^*$, and $O(h^2)$ linear interpolation estimate for $c - c_h$.
* Section 5 (Computational Results): discrete relative $L^2$ and $L^\infty$ error metrics.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Interval Topology

namespace Papers.arxiv_2409_10284

/-! ### Section 1: Mesh and Interface Geometry -/

section MeshGeometry

/-- The `j`-th open sub-interval `(x_j, x_{j+1})` of a mesh `x : Fin (M + 1) → ℝ`. -/
abbrev cellInterval {M : ℕ} (x : Fin (M + 1) → ℝ) (j : Fin M) : Opens ℝ :=
  ⟨Set.Ioo (x j.castSucc) (x j.succ), isOpen_Ioo⟩

theorem cellInterval_def {M : ℕ} (x : Fin (M + 1) → ℝ) (j : Fin M) :
    cellInterval x j = ⟨Set.Ioo (x j.castSucc) (x j.succ), isOpen_Ioo⟩ := rfl
theorem coe_cellInterval {M : ℕ} (x : Fin (M + 1) → ℝ) (j : Fin M) :
    (cellInterval x j : Set ℝ) = Set.Ioo (x j.castSucc) (x j.succ) := rfl

/-- Open sub-intervals of a strict interval subdivision are pairwise disjoint. -/
theorem pairwiseDisjoint_cellInterval {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (fun j : Fin M ↦ (cellInterval x j : Set ℝ)) :=
  Order.pairwiseDisjoint_Ioo_castSucc_succ hx.isIntervalSubdivision.monotone

/-- Width `x_{j+1} - x_j` of the `j`-th mesh cell. -/
def cellWidth {M : ℕ} (x : Fin (M + 1) → ℝ) (j : Fin M) : ℝ := x j.succ - x j.castSucc

theorem cellWidth_def {M : ℕ} (x : Fin (M + 1) → ℝ) (j : Fin M) :
    cellWidth x j = x j.succ - x j.castSucc := rfl

/-- Every cell width of a strict interval subdivision is strictly positive. -/
theorem cellWidth_pos {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (j : Fin M) : 0 < cellWidth x j :=
  sub_pos.mpr (hx.apply_castSucc_lt_succ j)

/-- Every cell width of an interval subdivision is nonnegative. -/
theorem cellWidth_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsIntervalSubdivision x a b) (j : Fin M) : 0 ≤ cellWidth x j :=
  sub_nonneg.mpr (hx.apply_castSucc_le_succ j)

/-- The cell widths of a strict interval subdivision of `[a, b]` sum to `b - a`. -/
theorem sum_cellWidth_eq {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) : ∑ j : Fin M, cellWidth x j = b - a := by
  simp_rw [cellWidth_def]
  exact Order.sum_sub_apply_of_endpoints id hx.isIntervalSubdivision.apply_zero
    hx.isIntervalSubdivision.apply_last

/-- Maximum cell width `h = max_j (x_{j+1} - x_j)` of a nonempty mesh (`0 < M`). -/
def meshSize {M : ℕ} (hM : 0 < M) (x : Fin (M + 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (cellWidth x)

theorem meshSize_def {M : ℕ} (hM : 0 < M) (x : Fin (M + 1) → ℝ) :
    meshSize hM x = Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (cellWidth x) := rfl

/-- Every cell width is bounded above by the mesh size. -/
theorem cellWidth_le_meshSize {M : ℕ} (hM : 0 < M) (x : Fin (M + 1) → ℝ) (j : Fin M) :
    cellWidth x j ≤ meshSize hM x := Finset.le_sup' (cellWidth x) (Finset.mem_univ j)

/-- Upper-bound characterization of the mesh size across all cells. -/
theorem meshSize_le_iff {M : ℕ} (hM : 0 < M) (x : Fin (M + 1) → ℝ) {r : ℝ} :
    meshSize hM x ≤ r ↔ ∀ j : Fin M, cellWidth x j ≤ r :=
  ⟨fun h j ↦ (cellWidth_le_meshSize hM x j).trans h, fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

/-- For a strict interval subdivision with `0 < M`, the mesh size is strictly positive. -/
theorem meshSize_pos {M : ℕ} {a b : ℝ} (hM : 0 < M) {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) : 0 < meshSize hM x :=
  (cellWidth_pos hx ⟨0, hM⟩).trans_le (cellWidth_le_meshSize hM x ⟨0, hM⟩)

/-- The mesh size of a strict interval subdivision of `[a, b]` is at most `b - a`. -/
theorem meshSize_le_totalLength {M : ℕ} {a b : ℝ} (hM : 0 < M) {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) : meshSize hM x ≤ b - a := by
  rw [meshSize_le_iff]
  intro j
  rw [← sum_cellWidth_eq hx]
  exact Finset.single_le_sum (fun k _ ↦ (cellWidth_pos hx k).le) (Finset.mem_univ j)

/-- The `i`-th interior mesh node `x_{i+1}` (`i : Fin (M - 1)`). -/
def interiorNode {M : ℕ} (x : Fin (M + 1) → ℝ) (i : Fin (M - 1)) : ℝ :=
  x ⟨i.val + 1, by omega⟩

theorem interiorNode_def {M : ℕ} (x : Fin (M + 1) → ℝ) (i : Fin (M - 1)) :
    interiorNode x i = x ⟨i.val + 1, by omega⟩ := rfl

/-- Cell index immediately to the left of the `i`-th interior node `x_{i+1}`. -/
def interiorLeftCell {M : ℕ} (i : Fin (M - 1)) : Fin M := ⟨i.val, by omega⟩

theorem interiorLeftCell_def {M : ℕ} (i : Fin (M - 1)) :
    interiorLeftCell i = ⟨i.val, by omega⟩ := rfl

/-- Cell index immediately to the right of the `i`-th interior node `x_{i+1}`. -/
def interiorRightCell {M : ℕ} (i : Fin (M - 1)) : Fin M := ⟨i.val + 1, by omega⟩

theorem interiorRightCell_def {M : ℕ} (i : Fin (M - 1)) :
    interiorRightCell i = ⟨i.val + 1, by omega⟩ := rfl
@[simp, grind =] theorem interiorLeftCell_succ {M : ℕ} (i : Fin (M - 1)) :
    (interiorLeftCell i).succ = ⟨i.val + 1, by omega⟩ := rfl
@[simp, grind =] theorem interiorRightCell_castSucc {M : ℕ} (i : Fin (M - 1)) :
    (interiorRightCell i).castSucc = ⟨i.val + 1, by omega⟩ := rfl

/-- Interior nodes of a strict interval subdivision are strictly increasing in `i`. -/
theorem strictMono_interiorNode {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) : StrictMono (interiorNode x) := by
  intro i j hij
  apply hx.strictMono
  exact Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij)

/-- Every interior node of a strict interval subdivision of `[a, b]` lies in `(a, b)`. -/
theorem interiorNode_mem_Ioo {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin (M - 1)) :
    interiorNode x i ∈ Set.Ioo a b := by
  rw [interiorNode_def]
  have hlt0 : (0 : Fin (M + 1)) < ⟨i.val + 1, by omega⟩ := by rw [Fin.lt_def]; simp
  have hltM : (⟨i.val + 1, by omega⟩ : Fin (M + 1)) < Fin.last M := by
    rw [Fin.lt_def]; simp only [Fin.val_last]; omega
  exact ⟨by simpa only [hx.isIntervalSubdivision.apply_zero] using hx.strictMono hlt0,
    by simpa only [hx.isIntervalSubdivision.apply_last] using hx.strictMono hltM⟩

/-- Discrete supremum norm `‖g‖_{∞, Γ} = sup_{i ∈ Γ} |g(x_{i+1})|` over interface node indices
`Γ : Finset (Fin (M - 1))`, returning `0` when `Γ = ∅`. -/
def interfaceSupNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (Γ : Finset (Fin (M - 1))) (g : ℝ → ℝ) : ℝ :=
  if h : Γ.Nonempty then Γ.sup' h (fun i ↦ |g (interiorNode x i)|) else 0

theorem interfaceSupNorm_def {M : ℕ} (x : Fin (M + 1) → ℝ) (Γ : Finset (Fin (M - 1)))
    (g : ℝ → ℝ) :
    interfaceSupNorm x Γ g =
      if h : Γ.Nonempty then Γ.sup' h (fun i ↦ |g (interiorNode x i)|) else 0 := rfl

/-- The interface supremum norm is always nonnegative. -/
theorem interfaceSupNorm_nonneg {M : ℕ} (x : Fin (M + 1) → ℝ) (Γ : Finset (Fin (M - 1)))
    (g : ℝ → ℝ) : 0 ≤ interfaceSupNorm x Γ g := by
  rw [interfaceSupNorm_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |g (interiorNode x j)|) hi)
  · exact le_rfl

/-- Pointwise bound `|g(x_{i+1})| ≤ ‖g‖_{∞, Γ}` for every interface index `i ∈ Γ`. -/
theorem abs_le_interfaceSupNorm {M : ℕ} {x : Fin (M + 1) → ℝ} {Γ : Finset (Fin (M - 1))}
    (g : ℝ → ℝ) {i : Fin (M - 1)} (hi : i ∈ Γ) :
    |g (interiorNode x i)| ≤ interfaceSupNorm x Γ g := by
  have hne : Γ.Nonempty := ⟨i, hi⟩
  simp only [interfaceSupNorm_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |g (interiorNode x j)|) hi

@[simp, grind =] theorem interfaceSupNorm_empty {M : ℕ} (x : Fin (M + 1) → ℝ) (g : ℝ → ℝ) :
    interfaceSupNorm x ∅ g = 0 := by simp [interfaceSupNorm_def]

/-- Upper-bound characterization of `interfaceSupNorm` for nonnegative `r`. -/
theorem interfaceSupNorm_le_iff {M : ℕ} {x : Fin (M + 1) → ℝ} {Γ : Finset (Fin (M - 1))}
    {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    interfaceSupNorm x Γ g ≤ r ↔ ∀ i ∈ Γ, |g (interiorNode x i)| ≤ r := by
  rw [interfaceSupNorm_def]
  split_ifs with h
  · exact Finset.sup'_le_iff h _
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hr]

end MeshGeometry

/-! ### Section 2: Broken $H^2_*(\Omega)$ Space, Traces, Jumps, and Cell Calculus -/

section BrokenSobolev

/-- Broken Sobolev space `H^2_*(Ω)` on a mesh `x : Fin (M + 1) → ℝ`, consisting of cellwise
elements of `W^{2,2}(x_j, x_{j+1})`. -/
abbrev BrokenH2 {M : ℕ} (x : Fin (M + 1) → ℝ) : Type :=
  (j : Fin M) → TauCeti.Wkp volume (cellInterval x j) 2 2

section TracesAndJumps

variable {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)

/-- Continuous representative on `ℝ` (extended constantly outside `[x_j, x_{j+1}]`) of the `j`-th
cell component of `u : BrokenH2 x`. -/
def cellRep (u : BrokenH2 x) (j : Fin M) (t : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
    (TauCeti.Wkp.lowerOrder 1 (u j))
    (Set.projIcc (x j.castSucc) (x j.succ) (hx.apply_castSucc_lt_succ j).le t)

theorem cellRep_def (u : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellRep hx u j t =
      TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
        (TauCeti.Wkp.lowerOrder 1 (u j))
        (Set.projIcc (x j.castSucc) (x j.succ) (hx.apply_castSucc_lt_succ j).le t) := rfl

@[simp] theorem cellRep_zero (j : Fin M) (t : ℝ) : cellRep hx (0 : BrokenH2 x) j t = 0 := by
  rw [cellRep_def, Pi.zero_apply, ← TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.firstOrderL_apply,
    map_zero, map_zero]; rfl
@[simp] theorem cellRep_add (u v : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellRep hx (u + v) j t = cellRep hx u j t + cellRep hx v j t := by
  simp only [cellRep_def, Pi.add_apply]
  rw [← TauCeti.Wkp.firstOrder_one (u j + v j), ← TauCeti.Wkp.firstOrderL_apply 1 (u j + v j),
    map_add, map_add, ContinuousMap.add_apply, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
@[simp] theorem cellRep_neg (u : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellRep hx (-u) j t = -cellRep hx u j t := by
  simp only [cellRep_def, Pi.neg_apply]
  rw [← TauCeti.Wkp.firstOrder_one (-u j), ← TauCeti.Wkp.firstOrderL_apply 1 (-u j),
    map_neg, map_neg, ContinuousMap.neg_apply, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.firstOrder_one]
@[simp] theorem cellRep_sub (u v : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellRep hx (u - v) j t = cellRep hx u j t - cellRep hx v j t := by
  rw [sub_eq_add_neg, cellRep_add, cellRep_neg, sub_eq_add_neg]
@[simp] theorem cellRep_smul (c : ℝ) (u : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellRep hx (c • u) j t = c * cellRep hx u j t := by
  simp only [cellRep_def, Pi.smul_apply]
  rw [← TauCeti.Wkp.firstOrder_one (c • u j), ← TauCeti.Wkp.firstOrderL_apply 1 (c • u j),
    map_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.firstOrder_one]

/-- The cell representative `cellRep hx u j` is continuous on `ℝ`. -/
theorem continuous_cellRep (u : BrokenH2 x) (j : Fin M) : Continuous (cellRep hx u j) :=
  (TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
    (TauCeti.Wkp.lowerOrder 1 (u j))).continuous.comp continuous_projIcc

/-- Almost everywhere on `(x_j, x_{j+1})`, `Wkp.value 2 (u j)` agrees with `cellRep hx u j`. -/
theorem cellRep_ae_eq_value (u : BrokenH2 x) (j : Fin M) :
    (TauCeti.Wkp.value 2 (u j) : ℝ → ℝ) =ᵐ[volume.restrict (cellInterval x j)] cellRep hx u j := by
  rw [← TauCeti.Wkp.value_lowerOrder_one (u j)]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
    (TauCeti.Wkp.lowerOrder 1 (u j))

/-- Continuous representative on `ℝ` (extended constantly outside `[x_j, x_{j+1}]`) of the weak
first derivative on the `j`-th cell of `u : BrokenH2 x`. -/
def cellDerivRep (u : BrokenH2 x) (j : Fin M) (t : ℝ) : ℝ :=
  TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)
    (Set.projIcc (x j.castSucc) (x j.succ) (hx.apply_castSucc_lt_succ j).le t)

theorem cellDerivRep_def (u : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellDerivRep hx u j t =
      TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)
        (Set.projIcc (x j.castSucc) (x j.succ) (hx.apply_castSucc_lt_succ j).le t) := rfl

@[simp] theorem cellDerivRep_zero (j : Fin M) (t : ℝ) :
    cellDerivRep hx (0 : BrokenH2 x) j t = 0 := by
  rw [cellDerivRep_def, Pi.zero_apply, map_zero]; rfl
@[simp] theorem cellDerivRep_add (u v : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellDerivRep hx (u + v) j t = cellDerivRep hx u j t + cellDerivRep hx v j t := by
  simp only [cellDerivRep_def, Pi.add_apply, map_add, ContinuousMap.add_apply]
@[simp] theorem cellDerivRep_neg (u : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellDerivRep hx (-u) j t = -cellDerivRep hx u j t := by
  simp only [cellDerivRep_def, Pi.neg_apply, map_neg, ContinuousMap.neg_apply]
@[simp] theorem cellDerivRep_sub (u v : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellDerivRep hx (u - v) j t = cellDerivRep hx u j t - cellDerivRep hx v j t := by
  rw [sub_eq_add_neg, cellDerivRep_add, cellDerivRep_neg, sub_eq_add_neg]
@[simp] theorem cellDerivRep_smul (c : ℝ) (u : BrokenH2 x) (j : Fin M) (t : ℝ) :
    cellDerivRep hx (c • u) j t = c * cellDerivRep hx u j t := by
  simp only [cellDerivRep_def, Pi.smul_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul]

/-- The cell derivative representative `cellDerivRep hx u j` is continuous on `ℝ`. -/
theorem continuous_cellDerivRep (u : BrokenH2 x) (j : Fin M) : Continuous (cellDerivRep hx u j) :=
  (TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j)
    (u j)).continuous.comp continuous_projIcc

/-- Almost everywhere on `(x_j, x_{j+1})`, the weak first derivative of `u j` agrees with
`cellDerivRep hx u j`. -/
theorem cellDerivRep_ae_eq_gradient (u : BrokenH2 x) (j : Fin M) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) : ℝ → ℝ) =ᵐ[
      volume.restrict (cellInterval x j)] cellDerivRep hx u j :=
  TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
    (hx.apply_castSucc_lt_succ j) (u j)

/-- Classical differentiability of `cellRep hx u j` on the open cell `(x_j, x_{j+1})` with
derivative `cellDerivRep hx u j`. -/
theorem hasDerivAt_cellRep (u : BrokenH2 x) (j : Fin M) {t : ℝ}
    (ht : t ∈ Set.Ioo (x j.castSucc) (x j.succ)) :
    HasDerivAt (cellRep hx u j) (cellDerivRep hx u j t) t := by
  have h := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j) ht
  have heq : cellRep hx u j = fun s ↦
      TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
        (TauCeti.Wkp.lowerOrder 1 (u j))
        (Set.projIcc (x j.castSucc) (x j.succ) (hx.apply_castSucc_lt_succ j).le s) := rfl
  rw [heq, cellDerivRep_def,
    Set.projIcc_of_mem (hx.apply_castSucc_lt_succ j).le (Set.Ioo_subset_Icc_self ht)]
  exact h

/-- The cell representative `cellRep hx u j` is `C¹` on `(x_j, x_{j+1})`. -/
theorem contDiffOn_cellRep (u : BrokenH2 x) (j : Fin M) :
    ContDiffOn ℝ 1 (cellRep hx u j) (Set.Ioo (x j.castSucc) (x j.succ)) :=
  TauCeti.Wkp.contDiffOn_intervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)

/-- Left endpoint trace `u_j(x_j^+)` of the `j`-th cell component of `u : BrokenH2 x`. -/
def leftTrace (u : BrokenH2 x) (j : Fin M) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
    (TauCeti.Wkp.lowerOrder 1 (u j))
    ⟨x j.castSucc, Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩

theorem leftTrace_def (u : BrokenH2 x) (j : Fin M) :
    leftTrace hx u j =
      TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
        (TauCeti.Wkp.lowerOrder 1 (u j))
        ⟨x j.castSucc, Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩ := rfl
@[simp] theorem cellRep_left (u : BrokenH2 x) (j : Fin M) :
    cellRep hx u j (x j.castSucc) = leftTrace hx u j := by
  rw [cellRep_def, Set.projIcc_of_mem (hx.apply_castSucc_lt_succ j).le
    (Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le), leftTrace_def]
@[simp] theorem leftTrace_zero (j : Fin M) : leftTrace hx (0 : BrokenH2 x) j = 0 := by
  rw [← cellRep_left hx 0 j, cellRep_zero]
@[simp] theorem leftTrace_add (u v : BrokenH2 x) (j : Fin M) :
    leftTrace hx (u + v) j = leftTrace hx u j + leftTrace hx v j := by
  rw [← cellRep_left hx (u + v) j, cellRep_add, cellRep_left, cellRep_left]
@[simp] theorem leftTrace_neg (u : BrokenH2 x) (j : Fin M) :
    leftTrace hx (-u) j = -leftTrace hx u j := by
  rw [← cellRep_left hx (-u) j, cellRep_neg, cellRep_left]
@[simp] theorem leftTrace_sub (u v : BrokenH2 x) (j : Fin M) :
    leftTrace hx (u - v) j = leftTrace hx u j - leftTrace hx v j := by
  rw [← cellRep_left hx (u - v) j, cellRep_sub, cellRep_left, cellRep_left]
@[simp] theorem leftTrace_smul (c : ℝ) (u : BrokenH2 x) (j : Fin M) :
    leftTrace hx (c • u) j = c * leftTrace hx u j := by
  rw [← cellRep_left hx (c • u) j, cellRep_smul, cellRep_left]

/-- Right endpoint trace `u_j(x_{j+1}^-)` of the `j`-th cell component of `u : BrokenH2 x`. -/
def rightTrace (u : BrokenH2 x) (j : Fin M) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
    (TauCeti.Wkp.lowerOrder 1 (u j))
    ⟨x j.succ, Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩

theorem rightTrace_def (u : BrokenH2 x) (j : Fin M) :
    rightTrace hx u j =
      TauCeti.W1p.intervalRepresentativeL (hx.apply_castSucc_lt_succ j)
        (TauCeti.Wkp.lowerOrder 1 (u j))
        ⟨x j.succ, Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩ := rfl
@[simp] theorem cellRep_right (u : BrokenH2 x) (j : Fin M) :
    cellRep hx u j (x j.succ) = rightTrace hx u j := by
  rw [cellRep_def, Set.projIcc_of_mem (hx.apply_castSucc_lt_succ j).le
    (Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le), rightTrace_def]
@[simp] theorem rightTrace_zero (j : Fin M) : rightTrace hx (0 : BrokenH2 x) j = 0 := by
  rw [← cellRep_right hx 0 j, cellRep_zero]
@[simp] theorem rightTrace_add (u v : BrokenH2 x) (j : Fin M) :
    rightTrace hx (u + v) j = rightTrace hx u j + rightTrace hx v j := by
  rw [← cellRep_right hx (u + v) j, cellRep_add, cellRep_right, cellRep_right]
@[simp] theorem rightTrace_neg (u : BrokenH2 x) (j : Fin M) :
    rightTrace hx (-u) j = -rightTrace hx u j := by
  rw [← cellRep_right hx (-u) j, cellRep_neg, cellRep_right]
@[simp] theorem rightTrace_sub (u v : BrokenH2 x) (j : Fin M) :
    rightTrace hx (u - v) j = rightTrace hx u j - rightTrace hx v j := by
  rw [← cellRep_right hx (u - v) j, cellRep_sub, cellRep_right, cellRep_right]
@[simp] theorem rightTrace_smul (c : ℝ) (u : BrokenH2 x) (j : Fin M) :
    rightTrace hx (c • u) j = c * rightTrace hx u j := by
  rw [← cellRep_right hx (c • u) j, cellRep_smul, cellRep_right]

/-- Left endpoint derivative trace `u'_j(x_j^+)` of the `j`-th cell component of `u`. -/
def leftDerivTrace (u : BrokenH2 x) (j : Fin M) : ℝ :=
  TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)
    ⟨x j.castSucc, Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩

theorem leftDerivTrace_def (u : BrokenH2 x) (j : Fin M) :
    leftDerivTrace hx u j =
      TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)
        ⟨x j.castSucc, Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩ := rfl
@[simp] theorem cellDerivRep_left (u : BrokenH2 x) (j : Fin M) :
    cellDerivRep hx u j (x j.castSucc) = leftDerivTrace hx u j := by
  rw [cellDerivRep_def, Set.projIcc_of_mem (hx.apply_castSucc_lt_succ j).le
    (Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le), leftDerivTrace_def]
@[simp] theorem leftDerivTrace_zero (j : Fin M) : leftDerivTrace hx (0 : BrokenH2 x) j = 0 := by
  rw [← cellDerivRep_left hx 0 j, cellDerivRep_zero]
@[simp] theorem leftDerivTrace_add (u v : BrokenH2 x) (j : Fin M) :
    leftDerivTrace hx (u + v) j = leftDerivTrace hx u j + leftDerivTrace hx v j := by
  rw [← cellDerivRep_left hx (u + v) j, cellDerivRep_add, cellDerivRep_left, cellDerivRep_left]
@[simp] theorem leftDerivTrace_neg (u : BrokenH2 x) (j : Fin M) :
    leftDerivTrace hx (-u) j = -leftDerivTrace hx u j := by
  rw [← cellDerivRep_left hx (-u) j, cellDerivRep_neg, cellDerivRep_left]
@[simp] theorem leftDerivTrace_sub (u v : BrokenH2 x) (j : Fin M) :
    leftDerivTrace hx (u - v) j = leftDerivTrace hx u j - leftDerivTrace hx v j := by
  rw [← cellDerivRep_left hx (u - v) j, cellDerivRep_sub, cellDerivRep_left, cellDerivRep_left]
@[simp] theorem leftDerivTrace_smul (c : ℝ) (u : BrokenH2 x) (j : Fin M) :
    leftDerivTrace hx (c • u) j = c * leftDerivTrace hx u j := by
  rw [← cellDerivRep_left hx (c • u) j, cellDerivRep_smul, cellDerivRep_left]

/-- Right endpoint derivative trace `u'_j(x_{j+1}^-)` of the `j`-th cell component of `u`. -/
def rightDerivTrace (u : BrokenH2 x) (j : Fin M) : ℝ :=
  TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)
    ⟨x j.succ, Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩

theorem rightDerivTrace_def (u : BrokenH2 x) (j : Fin M) :
    rightDerivTrace hx u j =
      TauCeti.Wkp.derivIntervalRepresentativeL (hx.apply_castSucc_lt_succ j) (u j)
        ⟨x j.succ, Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩ := rfl
@[simp] theorem cellDerivRep_right (u : BrokenH2 x) (j : Fin M) :
    cellDerivRep hx u j (x j.succ) = rightDerivTrace hx u j := by
  rw [cellDerivRep_def, Set.projIcc_of_mem (hx.apply_castSucc_lt_succ j).le
    (Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le), rightDerivTrace_def]
@[simp] theorem rightDerivTrace_zero (j : Fin M) : rightDerivTrace hx (0 : BrokenH2 x) j = 0 := by
  rw [← cellDerivRep_right hx 0 j, cellDerivRep_zero]
@[simp] theorem rightDerivTrace_add (u v : BrokenH2 x) (j : Fin M) :
    rightDerivTrace hx (u + v) j = rightDerivTrace hx u j + rightDerivTrace hx v j := by
  rw [← cellDerivRep_right hx (u + v) j, cellDerivRep_add, cellDerivRep_right, cellDerivRep_right]
@[simp] theorem rightDerivTrace_neg (u : BrokenH2 x) (j : Fin M) :
    rightDerivTrace hx (-u) j = -rightDerivTrace hx u j := by
  rw [← cellDerivRep_right hx (-u) j, cellDerivRep_neg, cellDerivRep_right]
@[simp] theorem rightDerivTrace_sub (u v : BrokenH2 x) (j : Fin M) :
    rightDerivTrace hx (u - v) j = rightDerivTrace hx u j - rightDerivTrace hx v j := by
  rw [← cellDerivRep_right hx (u - v) j, cellDerivRep_sub, cellDerivRep_right, cellDerivRep_right]
@[simp] theorem rightDerivTrace_smul (c : ℝ) (u : BrokenH2 x) (j : Fin M) :
    rightDerivTrace hx (c • u) j = c * rightDerivTrace hx u j := by
  rw [← cellDerivRep_right hx (c • u) j, cellDerivRep_smul, cellDerivRep_right]

/-- Jump `[u]|_{x_{i+1}} = u(x_{i+1}^+) - u(x_{i+1}^-)` across the `i`-th interior mesh node. -/
def interiorJump (u : BrokenH2 x) (i : Fin (M - 1)) : ℝ :=
  leftTrace hx u (interiorRightCell i) - rightTrace hx u (interiorLeftCell i)

theorem interiorJump_def (u : BrokenH2 x) (i : Fin (M - 1)) :
    interiorJump hx u i =
      leftTrace hx u (interiorRightCell i) - rightTrace hx u (interiorLeftCell i) := rfl
@[simp] theorem interiorJump_zero (i : Fin (M - 1)) :
    interiorJump hx (0 : BrokenH2 x) i = 0 := by simp [interiorJump_def]
@[simp] theorem interiorJump_add (u v : BrokenH2 x) (i : Fin (M - 1)) :
    interiorJump hx (u + v) i = interiorJump hx u i + interiorJump hx v i := by
  simp only [interiorJump_def, leftTrace_add, rightTrace_add]; ring
@[simp] theorem interiorJump_neg (u : BrokenH2 x) (i : Fin (M - 1)) :
    interiorJump hx (-u) i = -interiorJump hx u i := by
  simp only [interiorJump_def, leftTrace_neg, rightTrace_neg]; ring
@[simp] theorem interiorJump_sub (u v : BrokenH2 x) (i : Fin (M - 1)) :
    interiorJump hx (u - v) i = interiorJump hx u i - interiorJump hx v i := by
  simp only [interiorJump_def, leftTrace_sub, rightTrace_sub]; ring
@[simp] theorem interiorJump_smul (c : ℝ) (u : BrokenH2 x) (i : Fin (M - 1)) :
    interiorJump hx (c • u) i = c * interiorJump hx u i := by
  simp only [interiorJump_def, leftTrace_smul, rightTrace_smul]; ring

/-- Derivative jump `[u']|_{x_{i+1}} = u'(x_{i+1}^+) - u'(x_{i+1}^-)` across the `i`-th interior
mesh node. -/
def interiorDerivJump (u : BrokenH2 x) (i : Fin (M - 1)) : ℝ :=
  leftDerivTrace hx u (interiorRightCell i) - rightDerivTrace hx u (interiorLeftCell i)

theorem interiorDerivJump_def (u : BrokenH2 x) (i : Fin (M - 1)) :
    interiorDerivJump hx u i =
      leftDerivTrace hx u (interiorRightCell i) - rightDerivTrace hx u (interiorLeftCell i) := rfl
@[simp] theorem interiorDerivJump_zero (i : Fin (M - 1)) :
    interiorDerivJump hx (0 : BrokenH2 x) i = 0 := by simp [interiorDerivJump_def]
@[simp] theorem interiorDerivJump_add (u v : BrokenH2 x) (i : Fin (M - 1)) :
    interiorDerivJump hx (u + v) i = interiorDerivJump hx u i + interiorDerivJump hx v i := by
  simp only [interiorDerivJump_def, leftDerivTrace_add, rightDerivTrace_add]; ring
@[simp] theorem interiorDerivJump_neg (u : BrokenH2 x) (i : Fin (M - 1)) :
    interiorDerivJump hx (-u) i = -interiorDerivJump hx u i := by
  simp only [interiorDerivJump_def, leftDerivTrace_neg, rightDerivTrace_neg]; ring
@[simp] theorem interiorDerivJump_sub (u v : BrokenH2 x) (i : Fin (M - 1)) :
    interiorDerivJump hx (u - v) i = interiorDerivJump hx u i - interiorDerivJump hx v i := by
  simp only [interiorDerivJump_def, leftDerivTrace_sub, rightDerivTrace_sub]; ring
@[simp] theorem interiorDerivJump_smul (c : ℝ) (u : BrokenH2 x) (i : Fin (M - 1)) :
    interiorDerivJump hx (c • u) i = c * interiorDerivJump hx u i := by
  simp only [interiorDerivJump_def, leftDerivTrace_smul, rightDerivTrace_smul]; ring

/-- Left domain boundary trace `u(x_0^+)` when `0 < M`. -/
def leftBdyTrace (hM : 0 < M) (u : BrokenH2 x) : ℝ := leftTrace hx u ⟨0, hM⟩

theorem leftBdyTrace_def (hM : 0 < M) (u : BrokenH2 x) :
    leftBdyTrace hx hM u = leftTrace hx u ⟨0, hM⟩ := rfl
@[simp] theorem leftBdyTrace_zero (hM : 0 < M) :
    leftBdyTrace hx hM (0 : BrokenH2 x) = 0 := by simp [leftBdyTrace_def]
@[simp] theorem leftBdyTrace_add (hM : 0 < M) (u v : BrokenH2 x) :
    leftBdyTrace hx hM (u + v) = leftBdyTrace hx hM u + leftBdyTrace hx hM v := by
  simp [leftBdyTrace_def]
@[simp] theorem leftBdyTrace_neg (hM : 0 < M) (u : BrokenH2 x) :
    leftBdyTrace hx hM (-u) = -leftBdyTrace hx hM u := by simp [leftBdyTrace_def]
@[simp] theorem leftBdyTrace_sub (hM : 0 < M) (u v : BrokenH2 x) :
    leftBdyTrace hx hM (u - v) = leftBdyTrace hx hM u - leftBdyTrace hx hM v := by
  simp [leftBdyTrace_def]
@[simp] theorem leftBdyTrace_smul (hM : 0 < M) (c : ℝ) (u : BrokenH2 x) :
    leftBdyTrace hx hM (c • u) = c * leftBdyTrace hx hM u := by simp [leftBdyTrace_def]

/-- Right domain boundary trace `u(x_M^-)` when `0 < M`. -/
def rightBdyTrace (hM : 0 < M) (u : BrokenH2 x) : ℝ :=
  rightTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩

theorem rightBdyTrace_def (hM : 0 < M) (u : BrokenH2 x) :
    rightBdyTrace hx hM u = rightTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := rfl
@[simp] theorem rightBdyTrace_zero (hM : 0 < M) :
    rightBdyTrace hx hM (0 : BrokenH2 x) = 0 := by simp [rightBdyTrace_def]
@[simp] theorem rightBdyTrace_add (hM : 0 < M) (u v : BrokenH2 x) :
    rightBdyTrace hx hM (u + v) = rightBdyTrace hx hM u + rightBdyTrace hx hM v := by
  simp [rightBdyTrace_def]
@[simp] theorem rightBdyTrace_neg (hM : 0 < M) (u : BrokenH2 x) :
    rightBdyTrace hx hM (-u) = -rightBdyTrace hx hM u := by simp [rightBdyTrace_def]
@[simp] theorem rightBdyTrace_sub (hM : 0 < M) (u v : BrokenH2 x) :
    rightBdyTrace hx hM (u - v) = rightBdyTrace hx hM u - rightBdyTrace hx hM v := by
  simp [rightBdyTrace_def]
@[simp] theorem rightBdyTrace_smul (hM : 0 < M) (c : ℝ) (u : BrokenH2 x) :
    rightBdyTrace hx hM (c • u) = c * rightBdyTrace hx hM u := by simp [rightBdyTrace_def]

end TracesAndJumps

/-! #### 1D Cell Calculus Identities -/

section CellCalculus

/-- The operator norm of a continuous linear endomorphism `L : ℝ →L[ℝ] ℝ` equals `|L 1|`. -/
theorem norm_continuousLinearMap_real (L : ℝ →L[ℝ] ℝ) : ‖L‖ = |L 1| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (abs_nonneg (L 1)) fun v ↦ ?_
    have hv : L v = v * L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul v (1 : ℝ)
    rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  · simpa only [Real.norm_eq_abs, norm_one, mul_one] using L.le_opNorm (1 : ℝ)

variable {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}

private lemma setIntegral_cell_eq_intervalIntegral
    (hx : Order.IsStrictIntervalSubdivision x a b) (j : Fin M) (f : ℝ → ℝ) :
    ∫ t in (cellInterval x j : Set ℝ), f t = ∫ t in (x j.castSucc)..(x j.succ), f t := by
  rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc,
    intervalIntegral.integral_of_le (hx.apply_castSucc_lt_succ j).le]

/-- Squared $L^2$ norm of the weak second derivative on the `j`-th cell equals the interval
integral of `(u'' t 1)^2`. -/
theorem norm_iteratedGradient_one_sq_eq_integral
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ‖TauCeti.Wkp.iteratedGradient 1 (u j)‖ ^ 2 =
      ∫ t in (x j.castSucc)..(x j.succ), (TauCeti.Wkp.iteratedGradient 1 (u j) t 1) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 1 (u j)),
    setIntegral_cell_eq_intervalIntegral hx j]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_continuousLinearMap_real, sq_abs]

/-- Squared $L^2$ norm of `TauCeti.Wkp.value 2 (u j)` equals the interval integral of
`(TauCeti.Wkp.value 2 (u j) t)^2`. -/
theorem integral_cell_value_sq_eq
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 =
      ∫ t in (x j.castSucc)..(x j.succ), (TauCeti.Wkp.value 2 (u j) t) ^ 2 := by
  rw [← TauCeti.Wkp.value_lowerOrder_one (u j),
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (TauCeti.Wkp.lowerOrder 1 (u j)),
    setIntegral_cell_eq_intervalIntegral hx j]

/-- Squared $L^2$ norm of the weak first derivative on the `j`-th cell equals the interval
integral of its square. -/
theorem integral_cell_gradient_sq_eq
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 =
      ∫ t in (x j.castSucc)..(x j.succ),
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t) ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (TauCeti.Wkp.lowerOrder 1 (u j)),
    setIntegral_cell_eq_intervalIntegral hx j]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Second-order integration by parts on the `j`-th mesh cell for `u, v : BrokenH2 x`. -/
theorem integral_cellRep_mul_secondDeriv_eq_sub
    (hx : Order.IsStrictIntervalSubdivision x a b) (u v : BrokenH2 x) (j : Fin M) :
    ∫ t in (x j.castSucc)..(x j.succ),
        cellRep hx u j t * TauCeti.Wkp.iteratedGradient 1 (v j) t 1 =
      rightTrace hx u j * rightDerivTrace hx v j - leftTrace hx u j * leftDerivTrace hx v j -
        ∫ t in (x j.castSucc)..(x j.succ),
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t * cellDerivRep hx v j t := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hlt
    (TauCeti.Wkp.firstOrder 1 (u j)) (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (v j))
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
    TauCeti.Wkp.firstOrder_one] at hibp
  have hae : (fun t ↦ cellRep hx u j t * TauCeti.Wkp.iteratedGradient 1 (v j) t 1) =ᵐ[
      volume.restrict (Set.Ioc (x j.castSucc) (x j.succ))]
      fun t ↦ TauCeti.W1p.intervalRepresentativeL hlt (TauCeti.Wkp.lowerOrder 1 (u j))
          (Set.projIcc (x j.castSucc) (x j.succ) hlt.le t) *
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (v j)) t := by
    have hgrad := TauCeti.Wkp.gradient_derivW1pL_ae (a := x j.castSucc) (b := x j.succ) (p := 2)
      (v j)
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hgrad] with t ht
    change cellRep hx u j t * TauCeti.Wkp.iteratedGradient 1 (v j) t 1 =
      cellRep hx u j t *
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (v j)) t
    rw [ht]
  have hint :
      ∫ t in (x j.castSucc)..(x j.succ),
        cellRep hx u j t * TauCeti.Wkp.iteratedGradient 1 (v j) t 1 =
      ∫ t in (x j.castSucc)..(x j.succ),
        TauCeti.W1p.intervalRepresentativeL hlt (TauCeti.Wkp.lowerOrder 1 (u j))
          (Set.projIcc (x j.castSucc) (x j.succ) hlt.le t) *
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (v j)) t := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
    exact integral_congr_ae hae
  rw [hint, hibp]
  simp only [← TauCeti.Wkp.derivIntervalRepresentativeL_def hlt (v j), cellDerivRep_def,
    leftTrace_def, rightTrace_def, leftDerivTrace_def, rightDerivTrace_def]

/-- First-order integration by parts on the `j`-th mesh cell for `u, v : BrokenH2 x`. -/
theorem integral_cellRep_mul_gradient_eq_sub
    (hx : Order.IsStrictIntervalSubdivision x a b) (u v : BrokenH2 x) (j : Fin M) :
    ∫ t in (x j.castSucc)..(x j.succ),
        cellRep hx u j t * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (v j)) t =
      rightTrace hx u j * rightTrace hx v j - leftTrace hx u j * leftTrace hx v j -
        ∫ t in (x j.castSucc)..(x j.succ),
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t * cellRep hx v j t := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    (hx.apply_castSucc_lt_succ j) (TauCeti.Wkp.firstOrder 1 (u j))
    (TauCeti.Wkp.firstOrder 1 (v j))
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
    TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.firstOrder_one] at hibp
  simpa only [cellRep_def, leftTrace_def, rightTrace_def] using hibp

/-- Self-pairing identity `2 ∫_{x_j}^{x_{j+1}} u u' = u(x_{j+1}^-)^2 - u(x_j^+)^2`. -/
theorem integral_cellRep_mul_gradient_eq
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    2 * ∫ t in (x j.castSucc)..(x j.succ),
        cellRep hx u j t * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t =
      rightTrace hx u j ^ 2 - leftTrace hx u j ^ 2 := by
  have h := integral_cellRep_mul_gradient_eq_sub hx u u j
  have hcomm :
      ∫ t in (x j.castSucc)..(x j.succ),
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t * cellRep hx u j t =
      ∫ t in (x j.castSucc)..(x j.succ),
        cellRep hx u j t * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  linarith

/-- Fundamental theorem of calculus on the `j`-th mesh cell:
`∫_{x_j}^{x_{j+1}} u'(t) dt = u(x_{j+1}^-) - u(x_j^+)`. -/
theorem integral_cell_gradient_eq_sub
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ∫ t in (x j.castSucc)..(x j.succ),
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t =
      rightTrace hx u j - leftTrace hx u j :=
  TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (hx.apply_castSucc_lt_succ j)
    (TauCeti.Wkp.lowerOrder 1 (u j))
    ⟨x j.castSucc, Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩
    ⟨x j.succ, Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le⟩

end CellCalculus

end BrokenSobolev

/-! ### Section 3: Broken Sobolev and Singular-Perturbation Norms -/

section BrokenNorms

private lemma sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] {f g h : ι → ℝ}
    (hh : ∀ i, 0 ≤ h i) (hle : ∀ i, h i ≤ f i + g i) :
    Real.sqrt (∑ i : ι, h i ^ 2) ≤
      Real.sqrt (∑ i : ι, f i ^ 2) + Real.sqrt (∑ i : ι, g i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hfg : ∑ i : ι, f i * g i ≤
      Real.sqrt (∑ i : ι, f i ^ 2) * Real.sqrt (∑ i : ι, g i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i))]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : ∑ i : ι, h i ^ 2 ≤
      (Real.sqrt (∑ i : ι, f i ^ 2) + Real.sqrt (∑ i : ι, g i ^ 2)) ^ 2 := by
    calc ∑ i : ι, h i ^ 2
        ≤ ∑ i : ι, (f i + g i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hh i) (hle i) 2
      _ = ∑ i : ι, f i ^ 2 + 2 * ∑ i : ι, f i * g i + ∑ i : ι, g i ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : ι, f i ^ 2 +
            2 * (Real.sqrt (∑ i : ι, f i ^ 2) * Real.sqrt (∑ i : ι, g i ^ 2)) +
            ∑ i : ι, g i ^ 2 := by gcongr
      _ = (Real.sqrt (∑ i : ι, f i ^ 2) + Real.sqrt (∑ i : ι, g i ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i)),
            Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i))]
          ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

variable {M : ℕ} {x : Fin (M + 1) → ℝ}

/-- Squared broken $L^2(\Omega)$ norm `∑_j ‖u_j‖_{L^2(x_j, x_{j+1})}^2`. -/
def brokenL2NormSq (u : BrokenH2 x) : ℝ := ∑ j : Fin M, ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2

theorem brokenL2NormSq_def (u : BrokenH2 x) :
    brokenL2NormSq u = ∑ j : Fin M, ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := rfl
theorem brokenL2NormSq_nonneg (u : BrokenH2 x) : 0 ≤ brokenL2NormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] theorem brokenL2NormSq_zero : brokenL2NormSq (0 : BrokenH2 x) = 0 := by
  simp [brokenL2NormSq_def, ← TauCeti.Wkp.valueL_apply]
@[simp] theorem brokenL2NormSq_neg (u : BrokenH2 x) : brokenL2NormSq (-u) = brokenL2NormSq u := by
  simp only [brokenL2NormSq_def, Pi.neg_apply, ← TauCeti.Wkp.valueL_apply, map_neg, norm_neg]
@[simp] theorem brokenL2NormSq_smul (c : ℝ) (u : BrokenH2 x) :
    brokenL2NormSq (c • u) = c ^ 2 * brokenL2NormSq u := by
  simp only [brokenL2NormSq_def, Pi.smul_apply, ← TauCeti.Wkp.valueL_apply, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-- Squared broken $H^1(\Omega)$ seminorm `∑_j ‖u'_j‖_{L^2(x_j, x_{j+1})}^2`. -/
def brokenH1SemiNormSq (u : BrokenH2 x) : ℝ :=
  ∑ j : Fin M, ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2

theorem brokenH1SemiNormSq_def (u : BrokenH2 x) :
    brokenH1SemiNormSq u =
      ∑ j : Fin M, ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := rfl
theorem brokenH1SemiNormSq_nonneg (u : BrokenH2 x) : 0 ≤ brokenH1SemiNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] theorem brokenH1SemiNormSq_zero : brokenH1SemiNormSq (0 : BrokenH2 x) = 0 := by
  simp only [brokenH1SemiNormSq_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.firstOrderL_apply, map_zero,
    ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero, sq_eq_zero_iff]
@[simp] theorem brokenH1SemiNormSq_neg (u : BrokenH2 x) :
    brokenH1SemiNormSq (-u) = brokenH1SemiNormSq u := by
  simp only [brokenH1SemiNormSq_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.Wkp.firstOrder_one (-u j), ← TauCeti.Wkp.firstOrderL_apply 1 (-u j), map_neg,
    ← TauCeti.W1p.gradientL_apply, map_neg, norm_neg, TauCeti.W1p.gradientL_apply,
    TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
@[simp] theorem brokenH1SemiNormSq_smul (c : ℝ) (u : BrokenH2 x) :
    brokenH1SemiNormSq (c • u) = c ^ 2 * brokenH1SemiNormSq u := by
  simp only [brokenH1SemiNormSq_def, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.Wkp.firstOrder_one (c • u j), ← TauCeti.Wkp.firstOrderL_apply 1 (c • u j),
    map_smul, ← TauCeti.W1p.gradientL_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, TauCeti.W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]

/-- Squared broken $H^2(\Omega)$ seminorm `∑_j ‖u''_j‖_{L^2(x_j, x_{j+1})}^2`. -/
def brokenH2SemiNormSq (u : BrokenH2 x) : ℝ :=
  ∑ j : Fin M, ‖TauCeti.Wkp.iteratedGradient 1 (u j)‖ ^ 2

theorem brokenH2SemiNormSq_def (u : BrokenH2 x) :
    brokenH2SemiNormSq u = ∑ j : Fin M, ‖TauCeti.Wkp.iteratedGradient 1 (u j)‖ ^ 2 := rfl
theorem brokenH2SemiNormSq_nonneg (u : BrokenH2 x) : 0 ≤ brokenH2SemiNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] theorem brokenH2SemiNormSq_zero : brokenH2SemiNormSq (0 : BrokenH2 x) = 0 := by
  simp only [brokenH2SemiNormSq_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← TauCeti.Wkp.iteratedGradientL_apply, map_zero, norm_zero, sq_eq_zero_iff]
@[simp] theorem brokenH2SemiNormSq_neg (u : BrokenH2 x) :
    brokenH2SemiNormSq (-u) = brokenH2SemiNormSq u := by
  simp only [brokenH2SemiNormSq_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.Wkp.iteratedGradientL_apply 1 (-u j), map_neg, norm_neg,
    TauCeti.Wkp.iteratedGradientL_apply]
@[simp] theorem brokenH2SemiNormSq_smul (c : ℝ) (u : BrokenH2 x) :
    brokenH2SemiNormSq (c • u) = c ^ 2 * brokenH2SemiNormSq u := by
  simp only [brokenH2SemiNormSq_def, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.Wkp.iteratedGradientL_apply 1 (c • u j), map_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, TauCeti.Wkp.iteratedGradientL_apply]

/-- Squared broken $H^1_*(\Omega)$ norm `(|u|_{0,*}^2 + |u|_{1,*}^2)`. -/
def brokenH1NormSq (u : BrokenH2 x) : ℝ := brokenL2NormSq u + brokenH1SemiNormSq u

theorem brokenH1NormSq_def (u : BrokenH2 x) :
    brokenH1NormSq u = brokenL2NormSq u + brokenH1SemiNormSq u := rfl
theorem brokenH1NormSq_nonneg (u : BrokenH2 x) : 0 ≤ brokenH1NormSq u :=
  add_nonneg (brokenL2NormSq_nonneg u) (brokenH1SemiNormSq_nonneg u)
@[simp] theorem brokenH1NormSq_zero :
    brokenH1NormSq (0 : BrokenH2 x) = 0 := by simp [brokenH1NormSq_def]
@[simp] theorem brokenH1NormSq_neg (u : BrokenH2 x) :
    brokenH1NormSq (-u) = brokenH1NormSq u := by simp [brokenH1NormSq_def]
@[simp] theorem brokenH1NormSq_smul (c : ℝ) (u : BrokenH2 x) :
    brokenH1NormSq (c • u) = c ^ 2 * brokenH1NormSq u := by
  simp only [brokenH1NormSq_def, brokenL2NormSq_smul, brokenH1SemiNormSq_smul, mul_add]

/-- Identification of `brokenH1NormSq u` with the sum of squared `W^{1,2}` cell norms. -/
theorem brokenH1NormSq_eq_sum_norm_sq (u : BrokenH2 x) :
    brokenH1NormSq u = ∑ j : Fin M, ‖TauCeti.Wkp.lowerOrder 1 (u j)‖ ^ 2 := by
  rw [brokenH1NormSq_def, brokenL2NormSq_def, brokenH1SemiNormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.Wkp.value_lowerOrder_one (u j), ← TauCeti.Wkp.firstOrder_one (u j)]
  exact (TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (TauCeti.Wkp.firstOrder 1 (u j))).symm

/-- Squared broken $H^2_*(\Omega)$ norm `(|u|_{0,*}^2 + |u|_{1,*}^2 + |u|_{2,*}^2)`. -/
def brokenH2NormSq (u : BrokenH2 x) : ℝ :=
  brokenL2NormSq u + brokenH1SemiNormSq u + brokenH2SemiNormSq u

theorem brokenH2NormSq_def (u : BrokenH2 x) :
    brokenH2NormSq u = brokenL2NormSq u + brokenH1SemiNormSq u + brokenH2SemiNormSq u := rfl
theorem brokenH2NormSq_nonneg (u : BrokenH2 x) : 0 ≤ brokenH2NormSq u :=
  add_nonneg (brokenH1NormSq_nonneg u) (brokenH2SemiNormSq_nonneg u)
@[simp] theorem brokenH2NormSq_zero :
    brokenH2NormSq (0 : BrokenH2 x) = 0 := by simp [brokenH2NormSq_def]
@[simp] theorem brokenH2NormSq_neg (u : BrokenH2 x) :
    brokenH2NormSq (-u) = brokenH2NormSq u := by simp [brokenH2NormSq_def]
@[simp] theorem brokenH2NormSq_smul (c : ℝ) (u : BrokenH2 x) :
    brokenH2NormSq (c • u) = c ^ 2 * brokenH2NormSq u := by
  simp only [brokenH2NormSq_def, brokenL2NormSq_smul, brokenH1SemiNormSq_smul,
    brokenH2SemiNormSq_smul, mul_add]

/-- Identification of `brokenH2NormSq u` with the sum of squared `W^{2,2}` cell norms. -/
theorem brokenH2NormSq_eq_sum_norm_sq (u : BrokenH2 x) :
    brokenH2NormSq u = ∑ j : Fin M, ‖u j‖ ^ 2 := by
  rw [brokenH2NormSq_def, ← brokenH1NormSq_def, brokenH1NormSq_eq_sum_norm_sq,
    brokenH2SemiNormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 (u j)).symm

/-- Monotonicity: `brokenL2NormSq u ≤ brokenH1NormSq u`. -/
theorem brokenL2NormSq_le_brokenH1NormSq (u : BrokenH2 x) :
    brokenL2NormSq u ≤ brokenH1NormSq u := le_add_of_nonneg_right (brokenH1SemiNormSq_nonneg u)

/-- Monotonicity: `brokenH1NormSq u ≤ brokenH2NormSq u`. -/
theorem brokenH1NormSq_le_brokenH2NormSq (u : BrokenH2 x) :
    brokenH1NormSq u ≤ brokenH2NormSq u := le_add_of_nonneg_right (brokenH2SemiNormSq_nonneg u)

/-- Monotonicity: `brokenL2NormSq u ≤ brokenH2NormSq u`. -/
theorem brokenL2NormSq_le_brokenH2NormSq (u : BrokenH2 x) :
    brokenL2NormSq u ≤ brokenH2NormSq u :=
  (brokenL2NormSq_le_brokenH1NormSq u).trans (brokenH1NormSq_le_brokenH2NormSq u)

/-- Definiteness of `brokenH2NormSq`: it vanishes if and only if `u = 0`. -/
theorem brokenH2NormSq_eq_zero_iff (u : BrokenH2 x) : brokenH2NormSq u = 0 ↔ u = 0 := by
  rw [brokenH2NormSq_eq_sum_norm_sq, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- Broken $H^2_*(\Omega)$ norm `‖u‖_{2,\Omega}^* = √(brokenH2NormSq u)`. -/
def brokenH2Norm (u : BrokenH2 x) : ℝ := Real.sqrt (brokenH2NormSq u)

theorem brokenH2Norm_def (u : BrokenH2 x) :
    brokenH2Norm u = Real.sqrt (brokenH2NormSq u) := rfl
theorem brokenH2Norm_nonneg (u : BrokenH2 x) : 0 ≤ brokenH2Norm u := Real.sqrt_nonneg _
@[simp] theorem brokenH2Norm_sq (u : BrokenH2 x) :
    brokenH2Norm u ^ 2 = brokenH2NormSq u := Real.sq_sqrt (brokenH2NormSq_nonneg u)
@[simp] theorem brokenH2Norm_zero : brokenH2Norm (0 : BrokenH2 x) = 0 := by simp [brokenH2Norm_def]
@[simp] theorem brokenH2Norm_neg (u : BrokenH2 x) :
    brokenH2Norm (-u) = brokenH2Norm u := by simp [brokenH2Norm_def]
@[simp] theorem brokenH2Norm_smul (c : ℝ) (u : BrokenH2 x) :
    brokenH2Norm (c • u) = |c| * brokenH2Norm u := by
  rw [brokenH2Norm_def, brokenH2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← brokenH2Norm_def]

/-- Definiteness of `brokenH2Norm`: it vanishes if and only if `u = 0`. -/
theorem brokenH2Norm_eq_zero_iff (u : BrokenH2 x) : brokenH2Norm u = 0 ↔ u = 0 := by
  rw [brokenH2Norm_def, Real.sqrt_eq_zero (brokenH2NormSq_nonneg u), brokenH2NormSq_eq_zero_iff]

/-- Triangle inequality for the broken $H^2_*(\Omega)$ norm. -/
theorem brokenH2Norm_add_le (u v : BrokenH2 x) :
    brokenH2Norm (u + v) ≤ brokenH2Norm u + brokenH2Norm v := by
  rw [brokenH2Norm_def, brokenH2Norm_def, brokenH2Norm_def, brokenH2NormSq_eq_sum_norm_sq,
    brokenH2NormSq_eq_sum_norm_sq, brokenH2NormSq_eq_sum_norm_sq]
  exact sqrt_sum_sq_add_le (fun j ↦ norm_nonneg ((u + v) j)) (fun j ↦ norm_add_le (u j) (v j))

/-- Squared singular-perturbation broken norm `ε (‖u‖_{1,*}^2) + ‖u‖_{0,*}^2`. -/
def brokenEpsNormSq (eps : ℝ) (u : BrokenH2 x) : ℝ := eps * brokenH1NormSq u + brokenL2NormSq u

theorem brokenEpsNormSq_def (eps : ℝ) (u : BrokenH2 x) :
    brokenEpsNormSq eps u = eps * brokenH1NormSq u + brokenL2NormSq u := rfl
theorem brokenEpsNormSq_nonneg {eps : ℝ} (heps : 0 ≤ eps) (u : BrokenH2 x) :
    0 ≤ brokenEpsNormSq eps u :=
  add_nonneg (mul_nonneg heps (brokenH1NormSq_nonneg u)) (brokenL2NormSq_nonneg u)
@[simp] theorem brokenEpsNormSq_zero (eps : ℝ) :
    brokenEpsNormSq eps (0 : BrokenH2 x) = 0 := by simp [brokenEpsNormSq_def]
@[simp] theorem brokenEpsNormSq_neg (eps : ℝ) (u : BrokenH2 x) :
    brokenEpsNormSq eps (-u) = brokenEpsNormSq eps u := by simp [brokenEpsNormSq_def]
@[simp] theorem brokenEpsNormSq_smul (eps c : ℝ) (u : BrokenH2 x) :
    brokenEpsNormSq eps (c • u) = c ^ 2 * brokenEpsNormSq eps u := by
  simp only [brokenEpsNormSq_def, brokenH1NormSq_smul, brokenL2NormSq_smul]; ring

/-- When `0 ≤ eps`, `brokenL2NormSq u ≤ brokenEpsNormSq eps u`. -/
theorem brokenL2NormSq_le_brokenEpsNormSq {eps : ℝ} (heps : 0 ≤ eps) (u : BrokenH2 x) :
    brokenL2NormSq u ≤ brokenEpsNormSq eps u :=
  le_add_of_nonneg_left (mul_nonneg heps (brokenH1NormSq_nonneg u))

/-- Singular-perturbation broken norm `‖u‖_{ε, Ω}^* = √(ε (‖u‖_{1,*}^2) + ‖u‖_{0,*}^2)`. -/
def brokenEpsNorm (eps : ℝ) (u : BrokenH2 x) : ℝ := Real.sqrt (brokenEpsNormSq eps u)

theorem brokenEpsNorm_def (eps : ℝ) (u : BrokenH2 x) :
    brokenEpsNorm eps u = Real.sqrt (brokenEpsNormSq eps u) := rfl
theorem brokenEpsNorm_nonneg (eps : ℝ) (u : BrokenH2 x) : 0 ≤ brokenEpsNorm eps u :=
  Real.sqrt_nonneg _
theorem brokenEpsNorm_sq {eps : ℝ} (heps : 0 ≤ eps) (u : BrokenH2 x) :
    brokenEpsNorm eps u ^ 2 = brokenEpsNormSq eps u := Real.sq_sqrt (brokenEpsNormSq_nonneg heps u)
@[simp] theorem brokenEpsNorm_zero (eps : ℝ) :
    brokenEpsNorm eps (0 : BrokenH2 x) = 0 := by simp [brokenEpsNorm_def]
@[simp] theorem brokenEpsNorm_neg (eps : ℝ) (u : BrokenH2 x) :
    brokenEpsNorm eps (-u) = brokenEpsNorm eps u := by simp [brokenEpsNorm_def]
@[simp] theorem brokenEpsNorm_smul (eps c : ℝ) (u : BrokenH2 x) :
    brokenEpsNorm eps (c • u) = |c| * brokenEpsNorm eps u := by
  rw [brokenEpsNorm_def, brokenEpsNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← brokenEpsNorm_def]

/-- Definiteness of `brokenEpsNorm` for `0 ≤ eps`: it vanishes if and only if `u = 0`. -/
theorem brokenEpsNorm_eq_zero_iff {eps : ℝ} (heps : 0 ≤ eps) (u : BrokenH2 x) :
    brokenEpsNorm eps u = 0 ↔ u = 0 := by
  rw [brokenEpsNorm_def, Real.sqrt_eq_zero (brokenEpsNormSq_nonneg heps u)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, brokenEpsNormSq_zero]⟩
  have hl2 : brokenL2NormSq u = 0 :=
    le_antisymm (h ▸ brokenL2NormSq_le_brokenEpsNormSq heps u) (brokenL2NormSq_nonneg u)
  rw [brokenL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at hl2
  ext j
  have hval : TauCeti.Wkp.value 2 (u j) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hl2 j (Finset.mem_univ j)))
  refine TauCeti.Wkp.ext 2 ?_
  rw [hval, Pi.zero_apply, ← TauCeti.Wkp.valueL_apply, map_zero]

private def epsTerm {M : ℕ} {x : Fin (M + 1) → ℝ} (eps : ℝ) (w : BrokenH2 x)
    (p : Fin 3 × Fin M) : ℝ :=
  match p.1 with
  | 0 => Real.sqrt eps * ‖TauCeti.Wkp.value 2 (w p.2)‖
  | 1 => Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w p.2))‖
  | 2 => ‖TauCeti.Wkp.value 2 (w p.2)‖

private lemma sum_sq_epsTerm_eq {M : ℕ} {x : Fin (M + 1) → ℝ} {eps : ℝ} (heps : 0 ≤ eps)
    (w : BrokenH2 x) :
    ∑ p : Fin 3 × Fin M, epsTerm eps w p ^ 2 = brokenEpsNormSq eps w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [epsTerm, mul_pow, Real.sq_sqrt heps, ← Finset.mul_sum,
    ← brokenL2NormSq_def, ← brokenH1SemiNormSq_def, brokenEpsNormSq_def, brokenH1NormSq_def]
  ring

/-- Triangle inequality for the singular-perturbation broken norm when `0 ≤ eps`. -/
theorem brokenEpsNorm_add_le {eps : ℝ} (heps : 0 ≤ eps) (u v : BrokenH2 x) :
    brokenEpsNorm eps (u + v) ≤ brokenEpsNorm eps u + brokenEpsNorm eps v := by
  rw [brokenEpsNorm_def, brokenEpsNorm_def, brokenEpsNorm_def,
    ← sum_sq_epsTerm_eq heps (u + v), ← sum_sq_epsTerm_eq heps u, ← sum_sq_epsTerm_eq heps v]
  refine sqrt_sum_sq_add_le (fun p ↦ ?_) (fun p ↦ ?_)
  · rcases p with ⟨k, j⟩; fin_cases k <;> dsimp only [epsTerm] <;> positivity
  · rcases p with ⟨k, j⟩
    fin_cases k <;> dsimp only [epsTerm]
    · simp only [Pi.add_apply, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg eps)
      rw [← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
      exact norm_add_le _ _
    · simp only [Pi.add_apply, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg eps)
      rw [← TauCeti.Wkp.firstOrder_one (u j + v j),
        ← TauCeti.Wkp.firstOrderL_apply 1 (u j + v j), map_add,
        ← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply,
        TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.firstOrder_one]
      exact norm_add_le _ _
    · simp only [Pi.add_apply]
      rw [← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
      exact norm_add_le _ _

end BrokenNorms

/-! ### Section 4: Coordinate Transform, Piecewise Linear $c_h$, and $O(h^2)$ Interpolation -/

section TransformAndInterpolation

/-- One-dimensional coordinate transformation `y(t) = ∫_{x₀}^t (a(s))⁻¹ ds` reducing
`-(a u')' + b u = f` to `-u'' + c u = F`. -/
def coordTransform (a : ℝ → ℝ) (x₀ t : ℝ) : ℝ := ∫ s in x₀..t, (a s)⁻¹

theorem coordTransform_def (a : ℝ → ℝ) (x₀ t : ℝ) :
    coordTransform a x₀ t = ∫ s in x₀..t, (a s)⁻¹ := rfl
@[simp] theorem coordTransform_self (a : ℝ → ℝ) (x₀ : ℝ) :
    coordTransform a x₀ x₀ = 0 := intervalIntegral.integral_same

/-- Fundamental theorem of calculus for `coordTransform` on an interval `[α, β]` where `a` is
continuous and nonvanishing. -/
theorem hasDerivAt_coordTransform_of_continuousOn {a : ℝ → ℝ} {α β x₀ t : ℝ}
    (haCont : ContinuousOn a (Set.Icc α β)) (haNe : ∀ s ∈ Set.Icc α β, a s ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc α β) (ht : t ∈ Set.Ioo α β) :
    HasDerivAt (coordTransform a x₀) (a t)⁻¹ t := by
  have hinvCont : ContinuousOn (fun s ↦ (a s)⁻¹) (Set.Icc α β) := haCont.inv₀ haNe
  have hint : IntervalIntegrable (fun s ↦ (a s)⁻¹) volume x₀ t :=
    (hinvCont.mono (Set.uIcc_subset_Icc hx₀ (Set.Ioo_subset_Icc_self ht))).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ (a s)⁻¹) (𝓝 t) volume :=
    (hinvCont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hcat : ContinuousAt (fun s ↦ (a s)⁻¹) t :=
    (hinvCont.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcat

/-- Global fundamental theorem of calculus for `coordTransform` when `a` is continuous and
everywhere nonvanishing. -/
theorem hasDerivAt_coordTransform {a : ℝ → ℝ} (haCont : Continuous a) (haNe : ∀ s : ℝ, a s ≠ 0)
    (x₀ t : ℝ) : HasDerivAt (coordTransform a x₀) (a t)⁻¹ t := by
  have hinvCont : Continuous (fun s ↦ (a s)⁻¹) := haCont.inv₀ haNe
  exact intervalIntegral.integral_hasDerivAt_right (hinvCont.intervalIntegrable x₀ t)
    hinvCont.aestronglyMeasurable.stronglyMeasurableAtFilter hinvCont.continuousAt

/-- When `a` is continuous and strictly positive on `[α, β]`, `coordTransform a x₀` is strictly
increasing on `[α, β]`. -/
theorem strictMonoOn_coordTransform {a : ℝ → ℝ} {α β x₀ : ℝ}
    (haCont : ContinuousOn a (Set.Icc α β)) (haPos : ∀ s ∈ Set.Icc α β, 0 < a s)
    (hx₀ : x₀ ∈ Set.Icc α β) : StrictMonoOn (coordTransform a x₀) (Set.Icc α β) := by
  have hinvCont : ContinuousOn (fun s ↦ (a s)⁻¹) (Set.Icc α β) :=
    haCont.inv₀ fun s hs ↦ (haPos s hs).ne'
  intro s hs t ht hst
  have hint_xs : IntervalIntegrable (fun r ↦ (a r)⁻¹) volume x₀ s :=
    (hinvCont.mono (Set.uIcc_subset_Icc hx₀ hs)).intervalIntegrable
  have hint_st : IntervalIntegrable (fun r ↦ (a r)⁻¹) volume s t :=
    (hinvCont.mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable
  have hsub : coordTransform a x₀ t - coordTransform a x₀ s = ∫ r in s..t, (a r)⁻¹ := by
    rw [coordTransform_def, coordTransform_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint_xs hint_st]
    ring
  have hpos : 0 < ∫ r in s..t, (a r)⁻¹ :=
    intervalIntegral.integral_pos hst (hinvCont.mono (Set.Icc_subset_Icc hs.1 ht.2))
      (fun r hr ↦ inv_nonneg.2 (haPos r (Set.Icc_subset_Icc hs.1 ht.2
        (Set.Ioc_subset_Icc_self hr))).le)
      ⟨(s + t) / 2, ⟨by linarith, by linarith⟩,
        inv_pos.2 (haPos _ ⟨by linarith [hs.1], by linarith [ht.2]⟩)⟩
  linarith

/-- Piecewise linear coefficient `c_h` on the `j`-th cell `[x_j, x_{j+1}]`, interpolating
`cCell j` at the endpoints `x_j` and `x_{j+1}`. -/
def cellLinearCoeff {M : ℕ} (x : Fin (M + 1) → ℝ) (cCell : Fin M → ℝ → ℝ) (j : Fin M) :
    ℝ → ℝ :=
  Real.endpointLinearInterp (x j.castSucc) (x j.succ) (cCell j)

theorem cellLinearCoeff_def {M : ℕ} (x : Fin (M + 1) → ℝ) (cCell : Fin M → ℝ → ℝ) (j : Fin M)
    (t : ℝ) :
    cellLinearCoeff x cCell j t =
      Real.endpointLinearInterp (x j.castSucc) (x j.succ) (cCell j) t := rfl
@[simp] theorem cellLinearCoeff_left {M : ℕ} (x : Fin (M + 1) → ℝ) (cCell : Fin M → ℝ → ℝ)
    (j : Fin M) :
    cellLinearCoeff x cCell j (x j.castSucc) = cCell j (x j.castSucc) :=
  Real.endpointLinearInterp_left _ _ _
/-- Right-endpoint evaluation `cellLinearCoeff x cCell j (x j.succ) = cCell j (x j.succ)`. -/
theorem cellLinearCoeff_right {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (cCell : Fin M → ℝ → ℝ) (j : Fin M) :
    cellLinearCoeff x cCell j (x j.succ) = cCell j (x j.succ) :=
  Real.endpointLinearInterp_right (hx.apply_castSucc_lt_succ j).ne _

/-- Each cell interpolant `cellLinearCoeff x cCell j` is continuous on `ℝ`. -/
theorem continuous_cellLinearCoeff {M : ℕ} (x : Fin (M + 1) → ℝ) (cCell : Fin M → ℝ → ℝ)
    (j : Fin M) : Continuous (cellLinearCoeff x cCell j) :=
  Real.continuous_endpointLinearInterp _ _ _

/-- Convexity bound: if the endpoint values of `cCell j` lie in `[c₀, C₀]`, then the linear
interpolant `cellLinearCoeff x cCell j` remains in `[c₀, C₀]` throughout `[x_j, x_{j+1}]`. -/
theorem cellLinearCoeff_bounds {M : ℕ} {x : Fin (M + 1) → ℝ} {cCell : Fin M → ℝ → ℝ}
    {j : Fin M} {c₀ C₀ : ℝ} (hj : x j.castSucc < x j.succ)
    (hL : c₀ ≤ cCell j (x j.castSucc) ∧ cCell j (x j.castSucc) ≤ C₀)
    (hR : c₀ ≤ cCell j (x j.succ) ∧ cCell j (x j.succ) ≤ C₀) :
    ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      c₀ ≤ cellLinearCoeff x cCell j t ∧ cellLinearCoeff x cCell j t ≤ C₀ := by
  intro t ht
  have hwidth : 0 < x j.succ - x j.castSucc := sub_pos.2 hj
  have hθ0 : 0 ≤ (t - x j.castSucc) / (x j.succ - x j.castSucc) :=
    div_nonneg (sub_nonneg.2 ht.1) hwidth.le
  have hθ1 : (t - x j.castSucc) / (x j.succ - x j.castSucc) ≤ 1 :=
    (div_le_one hwidth).2 (sub_le_sub_right ht.2 _)
  set θ : ℝ := (t - x j.castSucc) / (x j.succ - x j.castSucc)
  have hval : cellLinearCoeff x cCell j t =
      (1 - θ) * cCell j (x j.castSucc) + θ * cCell j (x j.succ) := by
    rw [cellLinearCoeff_def, Real.endpointLinearInterp_def]
    dsimp only [θ]
    ring
  rw [hval]
  exact ⟨by nlinarith [hL.1, hR.1], by nlinarith [hL.2, hR.2]⟩

/-- Sharp $O(h^2)$ $L^\infty$ linear interpolation error bound: if `g` is continuous on `[a, b]`
with `a < b` and twice differentiable on `(a, b)` with `|g''(t)| ≤ K₂` for all `t ∈ (a, b)`,
then `|g(t) - I_{[a,b]} g(t)| ≤ (K₂ / 8) * (b - a)^2` for all `t ∈ [a, b]`. -/
theorem abs_sub_endpointLinearInterp_le {a b K₂ : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hgCont : ContinuousOn g (Set.Icc a b))
    (hgDiff : ∀ t ∈ Set.Ioo a b,
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧ |deriv (deriv g) t| ≤ K₂) :
    ∀ t ∈ Set.Icc a b, |g t - Real.endpointLinearInterp a b g t| ≤ (K₂ / 8) * (b - a) ^ 2 := by
  have hmidMem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans (hgDiff _ hmidMem).2.2
  set e : ℝ → ℝ := fun s ↦ g s - Real.endpointLinearInterp a b g s
  have hea : e a = 0 := by simp [e]
  have heb : e b = 0 := by simp [e, Real.endpointLinearInterp_right hab.ne]
  have heCont : ContinuousOn e (Set.Icc a b) :=
    hgCont.sub (Real.continuous_endpointLinearInterp a b g).continuousOn
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hta | hat
  · rw [← hta, show g a - Real.endpointLinearInterp a b g a = e a from rfl, hea, abs_zero]
    positivity
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · rw [htb_eq, show g b - Real.endpointLinearInterp a b g b = e b from rfl, heb, abs_zero]
    positivity
  set denom : ℝ := (t - a) * (b - t)
  have hdenom_pos : 0 < denom := mul_pos (sub_pos.2 hat) (sub_pos.2 htb)
  set C₀ : ℝ := e t / denom
  set φ : ℝ → ℝ := fun s ↦ e s - C₀ * ((s - a) * (b - s))
  set φ' : ℝ → ℝ := fun s ↦ deriv g s - (g b - g a) / (b - a) - C₀ * (a + b - 2 * s)
  have hφCont : ContinuousOn φ (Set.Icc a b) :=
    heCont.sub ((continuous_const.mul ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id))).continuousOn)
  have hφa : φ a = 0 := by simp [φ, hea]
  have hφb : φ b = 0 := by simp [φ, heb]
  have hφt : φ t = 0 := by
    simp only [φ]
    rw [div_mul_cancel₀ _ hdenom_pos.ne', sub_self]
  have hφDeriv : ∀ s ∈ Set.Ioo a b, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hge : HasDerivAt e (deriv g s - (g b - g a) / (b - a)) s :=
      (hgDiff s hs).1.hasDerivAt.sub (Real.hasDerivAt_endpointLinearInterp a b g s)
    have hq : HasDerivAt (fun r : ℝ ↦ (r - a) * (b - r)) (a + b - 2 * s) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r - a) 1 s := (hasDerivAt_id s).sub_const a
      have h2 : HasDerivAt (fun r : ℝ ↦ b - r) (-1) s := (hasDerivAt_id s).const_sub b
      convert h1.mul h2 using 1
      ring
    exact hge.sub (hq.const_mul C₀)
  obtain ⟨ξ₁, hξ₁, hφ'ξ₁⟩ := exists_hasDerivAt_eq_zero hat
    (hφCont.mono (Set.Icc_subset_Icc_right htb.le)) (hφa.trans hφt.symm)
    fun s hs ↦ hφDeriv s ⟨hs.1, hs.2.trans htb⟩
  obtain ⟨ξ₂, hξ₂, hφ'ξ₂⟩ := exists_hasDerivAt_eq_zero htb
    (hφCont.mono (Set.Icc_subset_Icc_left hat.le)) (hφt.trans hφb.symm)
    fun s hs ↦ hφDeriv s ⟨hat.trans hs.1, hs.2⟩
  have hξ₁₂ : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hIccSub : Set.Icc ξ₁ ξ₂ ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hξ₁.1 hξ₂.2
  have hφ'Cont : ContinuousOn φ' (Set.Icc ξ₁ ξ₂) := by
    intro s hs
    have hdg : ContinuousAt (deriv g) s := (hgDiff s (hIccSub hs)).2.1.continuousAt
    have hc : ContinuousAt (fun r : ℝ ↦
        deriv g r - (g b - g a) / (b - a) - C₀ * (a + b - 2 * r)) s :=
      (hdg.sub continuousAt_const).sub
        (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
    exact hc.continuousWithinAt
  have hφ''Deriv : ∀ s ∈ Set.Ioo ξ₁ ξ₂,
      HasDerivAt φ' (deriv (deriv g) s + 2 * C₀) s := fun s hs ↦ by
    have hdg2 : HasDerivAt (deriv g) (deriv (deriv g) s) s :=
      (hgDiff s (hIccSub (Set.Ioo_subset_Icc_self hs))).2.1.hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ a + b - 2 * r) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub (a + b)
    convert (hdg2.sub_const ((g b - g a) / (b - a))).sub (hlin.const_mul C₀) using 1
    ring
  obtain ⟨η, hη, hη0⟩ := exists_hasDerivAt_eq_zero hξ₁₂ hφ'Cont (hφ'ξ₁.trans hφ'ξ₂.symm) hφ''Deriv
  have hηIoo : η ∈ Set.Ioo a b := hIccSub (Set.Ioo_subset_Icc_self hη)
  have hC₀_eq : C₀ = -deriv (deriv g) η / 2 := by linarith
  have hC₀_abs : |C₀| ≤ K₂ / 2 := by
    rw [hC₀_eq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hgDiff η hηIoo).2.2 (by norm_num)
  have hdenom_le : denom ≤ (b - a) ^ 2 / 4 := by
    dsimp only [denom]; nlinarith [sq_nonneg ((t - a) - (b - t))]
  have het_eq : |e t| = |C₀| * denom := by
    rw [show e t = C₀ * denom by rw [div_mul_cancel₀ _ hdenom_pos.ne'], abs_mul,
      abs_of_pos hdenom_pos]
  calc |g t - Real.endpointLinearInterp a b g t|
      = |e t| := rfl
    _ = |C₀| * denom := het_eq
    _ ≤ (K₂ / 2) * ((b - a) ^ 2 / 4) :=
        mul_le_mul hC₀_abs hdenom_le hdenom_pos.le (by positivity)
    _ = (K₂ / 8) * (b - a) ^ 2 := by ring

end TransformAndInterpolation

/-! ### Section 5: 1D FNN Coefficient Network, Losses, and Discrete Error Metrics -/

section NetworkLossAndMetrics

/-- Predicate identifying the 1D PI-TFPONet FNN architecture: `Ns` input sensors, `2 * M`
cellwise coefficient outputs `(α_j, β_j)_{j=0}^{M-1}`, and 4 hidden layers of 64 neurons. -/
def IsOneDimTFPONetArch (Φ : NeuralNetwork.ANN) (Ns M : ℕ) : Prop :=
  Φ.inDim = Ns ∧ Φ.outDim = 2 * M ∧ Φ.hiddenDim = [64, 64, 64, 64]

theorem isOneDimTFPONetArch_def (Φ : NeuralNetwork.ANN) (Ns M : ℕ) :
    IsOneDimTFPONetArch Φ Ns M =
      (Φ.inDim = Ns ∧ Φ.outDim = 2 * M ∧ Φ.hiddenDim = [64, 64, 64, 64]) := rfl
@[simp, grind =] theorem isOneDimTFPONetArch_iff (Φ : NeuralNetwork.ANN) (Ns M : ℕ) :
    IsOneDimTFPONetArch Φ Ns M ↔
      Φ.inDim = Ns ∧ Φ.outDim = 2 * M ∧ Φ.hiddenDim = [64, 64, 64, 64] := Iff.rfl

/-- Non-vacuity witness: for every `Ns` and `M`, there exists an `ANN` satisfying
`IsOneDimTFPONetArch`. -/
theorem exists_isOneDimTFPONetArch (Ns M : ℕ) :
    ∃ Φ : NeuralNetwork.ANN, IsOneDimTFPONetArch Φ Ns M := by
  let L₁ : NeuralNetwork.AffineLayer Ns 64 := ⟨0, 0⟩
  let L₂ : NeuralNetwork.AffineLayer 64 64 := ⟨0, 0⟩
  let L₃ : NeuralNetwork.AffineLayer 64 64 := ⟨0, 0⟩
  let L₄ : NeuralNetwork.AffineLayer 64 64 := ⟨0, 0⟩
  let L₅ : NeuralNetwork.AffineLayer 64 (2 * M) := ⟨0, 0⟩
  let ch : NeuralNetwork.ANNChain Ns (2 * M) :=
    NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.cons L₂
      (NeuralNetwork.ANNChain.cons L₃ (NeuralNetwork.ANNChain.cons L₄
        (NeuralNetwork.ANNChain.single L₅))))
  refine ⟨⟨Ns, 2 * M, ch⟩, rfl, rfl, rfl⟩

/-- Evaluate a ReLU-activated feedforward neural network `Φ` on sensor values `[f(sensors i)]`
to produce the `M` cell coefficient pairs `(α_j, β_j)`. -/
def evalCoeffFNN {Ns M : ℕ} (Φ : NeuralNetwork.ANN) (hIn : Φ.inDim = Ns)
    (hOut : Φ.outDim = 2 * M) (sensors : Fin Ns → ℝ) (f : ℝ → ℝ) : Fin M → ℝ × ℝ :=
  fun j ↦
    let out := Φ.realizeAt NeuralNetwork.relu hIn hOut (fun i ↦ f (sensors i))
    (out ⟨2 * j.val, by omega⟩, out ⟨2 * j.val + 1, by omega⟩)

theorem evalCoeffFNN_def {Ns M : ℕ} (Φ : NeuralNetwork.ANN) (hIn : Φ.inDim = Ns)
    (hOut : Φ.outDim = 2 * M) (sensors : Fin Ns → ℝ) (f : ℝ → ℝ) (j : Fin M) :
    evalCoeffFNN Φ hIn hOut sensors f j =
      let out := Φ.realizeAt NeuralNetwork.relu hIn hOut (fun i ↦ f (sensors i))
      (out ⟨2 * j.val, by omega⟩, out ⟨2 * j.val + 1, by omega⟩) := rfl

/-- Continuity of the ReLU FNN coefficient map as a function of the sampled input vector. -/
theorem continuous_evalCoeffFNN {Ns M : ℕ} (Φ : NeuralNetwork.ANN) (hIn : Φ.inDim = Ns)
    (hOut : Φ.outDim = 2 * M) (j : Fin M) :
    Continuous (fun v : Fin Ns → ℝ ↦
      let out := Φ.realizeAt NeuralNetwork.relu hIn hOut v
      (out ⟨2 * j.val, by omega⟩, out ⟨2 * j.val + 1, by omega⟩)) := by
  have hreal : Continuous (Φ.realizeAt NeuralNetwork.relu hIn hOut) :=
    Φ.continuous_realizeAt NeuralNetwork.continuous_relu hIn hOut
  exact ((continuous_apply _).comp hreal).prodMk ((continuous_apply _).comp hreal)

/-- Continuity-edge loss `ℒ_C` over non-interface interior nodes `XC`, penalizing jumps in the
solution and its first derivative. -/
def lossC {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (u : BrokenH2 x) : ℝ :=
  ∑ i ∈ XC, (interiorJump hx u i ^ 2 + interiorDerivJump hx u i ^ 2)

theorem lossC_def {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (u : BrokenH2 x) :
    lossC hx XC u = ∑ i ∈ XC, (interiorJump hx u i ^ 2 + interiorDerivJump hx u i ^ 2) := rfl
theorem lossC_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (u : BrokenH2 x) : 0 ≤ lossC hx XC u :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
@[simp] theorem lossC_zero {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1))) :
    lossC hx XC (0 : BrokenH2 x) = 0 := by simp [lossC_def]

/-- `lossC` vanishes if and only if both solution and derivative jumps vanish at every `i ∈ XC`. -/
theorem lossC_eq_zero_iff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (u : BrokenH2 x) :
    lossC hx XC u = 0 ↔
      ∀ i ∈ XC, interiorJump hx u i = 0 ∧ interiorDerivJump hx u i = 0 := by
  rw [lossC_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- Boundary loss `ℒ_B = u(x_0^+)^2 + u(x_M^-)^2` penalizing Dirichlet boundary values on
`[a, b]`. -/
def lossB {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x) : ℝ :=
  leftBdyTrace hx hM u ^ 2 + rightBdyTrace hx hM u ^ 2

theorem lossB_def {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x) :
    lossB hx hM u = leftBdyTrace hx hM u ^ 2 + rightBdyTrace hx hM u ^ 2 := rfl
theorem lossB_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x) :
    0 ≤ lossB hx hM u := add_nonneg (sq_nonneg _) (sq_nonneg _)
@[simp] theorem lossB_zero {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) :
    lossB hx hM (0 : BrokenH2 x) = 0 := by simp [lossB_def]

/-- `lossB` vanishes if and only if both endpoint boundary traces vanish. -/
theorem lossB_eq_zero_iff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x) :
    lossB hx hM u = 0 ↔ leftBdyTrace hx hM u = 0 ∧ rightBdyTrace hx hM u = 0 := by
  rw [lossB_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
    sq_eq_zero_iff]

/-- Interface jump loss `ℒ_J` over interface nodes `XJ`, penalizing residuals against prescribed
Dirichlet and Neumann jump data `gD` and `gN`. -/
def lossJ {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XJ : Finset (Fin (M - 1)))
    (gD gN : ℝ → ℝ) (u : BrokenH2 x) : ℝ :=
  (∑ i ∈ XJ, (interiorJump hx u i - gD (interiorNode x i)) ^ 2) +
    (∑ i ∈ XJ, (interiorDerivJump hx u i - gN (interiorNode x i)) ^ 2)

theorem lossJ_def {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XJ : Finset (Fin (M - 1)))
    (gD gN : ℝ → ℝ) (u : BrokenH2 x) :
    lossJ hx XJ gD gN u =
      (∑ i ∈ XJ, (interiorJump hx u i - gD (interiorNode x i)) ^ 2) +
        (∑ i ∈ XJ, (interiorDerivJump hx u i - gN (interiorNode x i)) ^ 2) := rfl
theorem lossJ_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XJ : Finset (Fin (M - 1)))
    (gD gN : ℝ → ℝ) (u : BrokenH2 x) : 0 ≤ lossJ hx XJ gD gN u :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `lossJ` vanishes if and only if the prescribed jump conditions hold at every `i ∈ XJ`. -/
theorem lossJ_eq_zero_iff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XJ : Finset (Fin (M - 1)))
    (gD gN : ℝ → ℝ) (u : BrokenH2 x) :
    lossJ hx XJ gD gN u = 0 ↔
      ∀ i ∈ XJ, interiorJump hx u i = gD (interiorNode x i) ∧
        interiorDerivJump hx u i = gN (interiorNode x i) := by
  rw [lossJ_def, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩

/-- Total unsupervised PI-TFPONet loss `ℒ = γ_C ℒ_C + γ_B ℒ_B + γ_J ℒ_J`. -/
def totalLoss {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC XJ : Finset (Fin (M - 1))) (gD gN : ℝ → ℝ) (γC γB γJ : ℝ) (u : BrokenH2 x) : ℝ :=
  γC * lossC hx XC u + γB * lossB hx hM u + γJ * lossJ hx XJ gD gN u

theorem totalLoss_def {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC XJ : Finset (Fin (M - 1))) (gD gN : ℝ → ℝ) (γC γB γJ : ℝ) (u : BrokenH2 x) :
    totalLoss hx hM XC XJ gD gN γC γB γJ u =
      γC * lossC hx XC u + γB * lossB hx hM u + γJ * lossJ hx XJ gD gN u := rfl

/-- `totalLoss` is nonnegative whenever the penalty weights `γC, γB, γJ` are nonnegative. -/
theorem totalLoss_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC XJ : Finset (Fin (M - 1))) (gD gN : ℝ → ℝ) {γC γB γJ : ℝ}
    (hγC : 0 ≤ γC) (hγB : 0 ≤ γB) (hγJ : 0 ≤ γJ) (u : BrokenH2 x) :
    0 ≤ totalLoss hx hM XC XJ gD gN γC γB γJ u := by
  rw [totalLoss_def]
  exact add_nonneg (add_nonneg (mul_nonneg hγC (lossC_nonneg hx XC u))
      (mul_nonneg hγB (lossB_nonneg hx hM u)))
    (mul_nonneg hγJ (lossJ_nonneg hx XJ gD gN u))

/-- When `0 < γC`, `0 < γB`, and `0 < γJ`, `totalLoss` vanishes if and only if each of `lossC`,
`lossB`, and `lossJ` vanishes. -/
theorem totalLoss_eq_zero_iff_losses {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC XJ : Finset (Fin (M - 1))) (gD gN : ℝ → ℝ) {γC γB γJ : ℝ}
    (hγC : 0 < γC) (hγB : 0 < γB) (hγJ : 0 < γJ) (u : BrokenH2 x) :
    totalLoss hx hM XC XJ gD gN γC γB γJ u = 0 ↔
      lossC hx XC u = 0 ∧ lossB hx hM u = 0 ∧ lossJ hx XJ gD gN u = 0 := by
  have h1 : 0 ≤ γC * lossC hx XC u := mul_nonneg hγC.le (lossC_nonneg hx XC u)
  have h2 : 0 ≤ γB * lossB hx hM u := mul_nonneg hγB.le (lossB_nonneg hx hM u)
  have h3 : 0 ≤ γJ * lossJ hx XJ gD gN u := mul_nonneg hγJ.le (lossJ_nonneg hx XJ gD gN u)
  rw [totalLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hγC.ne', or_iff_right hγB.ne', or_iff_right hγJ.ne', and_assoc]

/-- When `0 < γC`, `0 < γB`, and `0 < γJ`, `totalLoss` vanishes if and only if all continuity,
boundary, and interface jump conditions hold at the collocation sets `XC` and `XJ`. -/
theorem totalLoss_eq_zero_iff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC XJ : Finset (Fin (M - 1))) (gD gN : ℝ → ℝ) {γC γB γJ : ℝ}
    (hγC : 0 < γC) (hγB : 0 < γB) (hγJ : 0 < γJ) (u : BrokenH2 x) :
    totalLoss hx hM XC XJ gD gN γC γB γJ u = 0 ↔
      (∀ i ∈ XC, interiorJump hx u i = 0 ∧ interiorDerivJump hx u i = 0) ∧
        (leftBdyTrace hx hM u = 0 ∧ rightBdyTrace hx hM u = 0) ∧
        (∀ i ∈ XJ, interiorJump hx u i = gD (interiorNode x i) ∧
          interiorDerivJump hx u i = gN (interiorNode x i)) := by
  rw [totalLoss_eq_zero_iff_losses hx hM XC XJ gD gN hγC hγB hγJ u,
    lossC_eq_zero_iff, lossB_eq_zero_iff, lossJ_eq_zero_iff]

/-- Supervised data-assimilation loss `ℒ_D = (1 / N₀) ∑_{k=0}^{N₀-1} |uApprox k - uExact k|^2`
(returning `0` if `N₀ = 0`). -/
def dataLoss {N₀ : ℕ} (uApprox uExact : Fin N₀ → ℝ) : ℝ :=
  (∑ k : Fin N₀, (uApprox k - uExact k) ^ 2) / (N₀ : ℝ)

theorem dataLoss_def {N₀ : ℕ} (uApprox uExact : Fin N₀ → ℝ) :
    dataLoss uApprox uExact = (∑ k : Fin N₀, (uApprox k - uExact k) ^ 2) / (N₀ : ℝ) := rfl
theorem dataLoss_nonneg {N₀ : ℕ} (uApprox uExact : Fin N₀ → ℝ) : 0 ≤ dataLoss uApprox uExact :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N₀)
@[simp] theorem dataLoss_self {N₀ : ℕ} (u : Fin N₀ → ℝ) :
    dataLoss u u = 0 := by simp [dataLoss_def]

/-- `dataLoss` equals the squared root mean square error on `Fin N₀`. -/
theorem dataLoss_eq_rootMeanSquareError_sq {N₀ : ℕ} (uApprox uExact : Fin N₀ → ℝ) :
    dataLoss uApprox uExact = NumericalAnalysis.rootMeanSquareError uApprox uExact ^ 2 := by
  rw [dataLoss_def, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin]

/-- For `0 < N₀`, `dataLoss uApprox uExact = 0` if and only if `uApprox = uExact`. -/
theorem dataLoss_eq_zero_iff {N₀ : ℕ} (hN₀ : 0 < N₀) (uApprox uExact : Fin N₀ → ℝ) :
    dataLoss uApprox uExact = 0 ↔ uApprox = uExact := by
  have hpos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  rw [dataLoss_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩

/-- Discrete relative $L^2$ error `√(∑ |uApprox i - uExact i|^2 / ∑ |uExact i|^2)` on `Fin Nr`
(totalizing to `0` when `uExact = 0`). -/
def discreteRelativeL2Error {Nr : ℕ} (uExact uApprox : Fin Nr → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error uExact uApprox

theorem discreteRelativeL2Error_def {Nr : ℕ} (uExact uApprox : Fin Nr → ℝ) :
    discreteRelativeL2Error uExact uApprox = NumericalAnalysis.relativeL2Error uExact uApprox := rfl
theorem discreteRelativeL2Error_nonneg {Nr : ℕ} (uExact uApprox : Fin Nr → ℝ) :
    0 ≤ discreteRelativeL2Error uExact uApprox :=
  NumericalAnalysis.relativeL2Error_nonneg uExact uApprox
@[simp] theorem discreteRelativeL2Error_self {Nr : ℕ} (uExact : Fin Nr → ℝ) :
    discreteRelativeL2Error uExact uExact = 0 :=
  NumericalAnalysis.relativeL2Error_self uExact

/-- On a nonzero reference vector `uExact ≠ 0`, `discreteRelativeL2Error` vanishes if and only if
`uApprox = uExact`. -/
theorem discreteRelativeL2Error_eq_zero_iff {Nr : ℕ} {uExact uApprox : Fin Nr → ℝ}
    (hu : uExact ≠ 0) : discreteRelativeL2Error uExact uApprox = 0 ↔ uApprox = uExact :=
  NumericalAnalysis.relativeL2Error_eq_zero_iff hu

/-- Explicit ratio-of-sums square-root formula for `discreteRelativeL2Error`. -/
theorem discreteRelativeL2Error_eq_sqrt_div {Nr : ℕ} (uExact uApprox : Fin Nr → ℝ) :
    discreteRelativeL2Error uExact uApprox =
      Real.sqrt ((∑ i : Fin Nr, (uApprox i - uExact i) ^ 2) /
        (∑ i : Fin Nr, (uExact i) ^ 2)) := by
  rw [discreteRelativeL2Error_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- Discrete relative $L^\infty$ error `(max_i |uApprox i - uExact i|) / (max_i |uExact i|)` for
`0 < Nr` (totalizing to `0` when `uExact = 0`). -/
def discreteRelativeLinfError {Nr : ℕ} (hNr : 0 < Nr) (uExact uApprox : Fin Nr → ℝ) : ℝ :=
  let hne : (Finset.univ : Finset (Fin Nr)).Nonempty := ⟨⟨0, hNr⟩, Finset.mem_univ _⟩
  (Finset.univ.sup' hne (fun i ↦ |uApprox i - uExact i|)) /
    (Finset.univ.sup' hne (fun i ↦ |uExact i|))

theorem discreteRelativeLinfError_def {Nr : ℕ} (hNr : 0 < Nr) (uExact uApprox : Fin Nr → ℝ) :
    discreteRelativeLinfError hNr uExact uApprox =
      (Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ |uApprox i - uExact i|)) /
        (Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ |uExact i|)) := rfl

/-- `discreteRelativeLinfError` is always nonnegative. -/
theorem discreteRelativeLinfError_nonneg {Nr : ℕ} (hNr : 0 < Nr) (uExact uApprox : Fin Nr → ℝ) :
    0 ≤ discreteRelativeLinfError hNr uExact uApprox := by
  rw [discreteRelativeLinfError_def]
  exact div_nonneg
    ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |uApprox i - uExact i|)
      (Finset.mem_univ ⟨0, hNr⟩)))
    ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |uExact i|) (Finset.mem_univ ⟨0, hNr⟩)))

@[simp] theorem discreteRelativeLinfError_self {Nr : ℕ} (hNr : 0 < Nr) (uExact : Fin Nr → ℝ) :
    discreteRelativeLinfError hNr uExact uExact = 0 := by
  rw [discreteRelativeLinfError_def]
  have hnum : Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ |uExact i - uExact i|) =
      0 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp)
      ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |uExact i - uExact i|)
        (Finset.mem_univ ⟨0, hNr⟩)))
  rw [hnum, zero_div]

/-- On a nonzero reference vector `uExact ≠ 0`, `discreteRelativeLinfError` vanishes if and only if
`uApprox = uExact`. -/
theorem discreteRelativeLinfError_eq_zero_iff {Nr : ℕ} (hNr : 0 < Nr)
    {uExact uApprox : Fin Nr → ℝ} (hu : uExact ≠ 0) :
    discreteRelativeLinfError hNr uExact uApprox = 0 ↔ uApprox = uExact := by
  have hne_idx : ∃ i₀ : Fin Nr, uExact i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hne_idx
  have hden_pos :
      0 < Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ |uExact i|) :=
    (abs_pos.mpr hi₀).trans_le (Finset.le_sup' (fun i ↦ |uExact i|) (Finset.mem_univ i₀))
  rw [discreteRelativeLinfError_def, div_eq_zero_iff, or_iff_left hden_pos.ne']
  constructor
  · intro hsup
    ext i
    have hi : |uApprox i - uExact i| ≤ 0 :=
      hsup ▸ Finset.le_sup' (fun j ↦ |uApprox j - uExact j|) (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  · intro h
    rw [h]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp)
      ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |uExact i - uExact i|)
        (Finset.mem_univ ⟨0, hNr⟩)))

end NetworkLossAndMetrics

end Papers.arxiv_2409_10284

end
