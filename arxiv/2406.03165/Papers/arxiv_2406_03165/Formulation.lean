module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic

/-!
# Feasibility-Seeking Formulation of Fixed-Outline Floorplanning with I/O Assignment

Formalizes the FSP floorplanning model with I/O pin assignment, half-perimeter wirelength
(HPWL), MAP projection/relaxation operators, Lyapunov stability, sequential MAP trajectories,
and the common fixed-point lemma under standard Lean axioms (`arXiv:2406.03165v1`, Sec. II–IV).
Main declarations: `CoordSpace`, `RelPos`, `Floorplan`, `boundaryXSet`, `boundaryYSet`,
`pairBoundarySet`, `nonOverlapLeftSet`, `nonOverlapBelowSet`, `nonOverlapRelSet`,
`nonOverlapSet`, `ioPinSideSet`, `pairConstraintPiece`, `pairConstraintSet`,
`basicFeasibleSet`, `ioFeasibleSet`, `netHpwl`, `hpwl`, `metricProjSet`, `relaxedProjSet`,
`setValuedFixedPoints`, `IsLyapunovStable`, `IsSweepOrder`, `IsSequentialMapTraj`, and
`iInter_setValuedFixedPoints_relaxedProjSet`. Source discrepancies: None.
-/

namespace Papers.arxiv_2406_03165
open Metric Set

@[expose] public section

/-- Euclidean coordinate space `ℝ^(2N)` stacking `x`-coordinates before `y`-coordinates. -/
abbrev CoordSpace (N : ℕ) := EuclideanSpace ℝ (Fin (2 * N))
/-- Relative non-overlap position (or die boundary side): left, right, below, or above. -/
inductive RelPos | L | R | B | A deriving DecidableEq, Repr
/-- Finiteness instance for `RelPos`. -/
instance instFintypeRelPos : Fintype RelPos where
  elems := {.L, .R, .B, .A}
  complete x := by cases x <;> simp

/-- Fixed-outline floorplanning instance with `numModules` modules and `numIO` I/O pins. -/
@[ext] structure Floorplan where
  /-- Number of movable modules. -/
  numModules : ℕ
  /-- Number of I/O pins on the die boundary. -/
  numIO : ℕ
  /-- Die outline width `W`. -/
  dieWidth : ℝ
  /-- Die outline height `H`. -/
  dieHeight : ℝ
  /-- Module widths `w_i`. -/
  width : Fin numModules → ℝ
  /-- Module heights `h_i`. -/
  height : Fin numModules → ℝ

/-- Total number of planar objects (modules plus I/O pins). -/
def Floorplan.totalDim (fp : Floorplan) : ℕ := fp.numModules + fp.numIO
/-- Coordinate index of module `i`'s `x`-coordinate. -/
def xModIdx (fp : Floorplan) (i : Fin fp.numModules) : Fin (2 * fp.totalDim) :=
  ⟨i.1, by have := i.isLt; change i.1 < 2 * (fp.numModules + fp.numIO); omega⟩
/-- Coordinate index of module `i`'s `y`-coordinate. -/
def yModIdx (fp : Floorplan) (i : Fin fp.numModules) : Fin (2 * fp.totalDim) :=
  ⟨fp.totalDim + i.1, by have h : fp.totalDim = _ + _ := rfl; have := i.isLt; omega⟩
/-- Coordinate index of I/O pin `p`'s `x`-coordinate. -/
def xIOIdx (fp : Floorplan) (p : Fin fp.numIO) : Fin (2 * fp.totalDim) :=
  ⟨fp.numModules + p.1, by have := p.isLt; change _ < 2 * (fp.numModules + fp.numIO); omega⟩
/-- Coordinate index of I/O pin `p`'s `y`-coordinate. -/
def yIOIdx (fp : Floorplan) (p : Fin fp.numIO) : Fin (2 * fp.totalDim) :=
  ⟨fp.totalDim + fp.numModules + p.1, by
    have h : fp.totalDim = _ + _ := rfl; have := p.isLt; omega⟩
/-- Bottom-left `x`-coordinate of module `i` at coordinate vector `z`. -/
def xMod (fp : Floorplan) (z : CoordSpace fp.totalDim) (i : Fin fp.numModules) : ℝ :=
  z (xModIdx fp i)
/-- Bottom-left `y`-coordinate of module `i` at coordinate vector `z`. -/
def yMod (fp : Floorplan) (z : CoordSpace fp.totalDim) (i : Fin fp.numModules) : ℝ :=
  z (yModIdx fp i)
/-- The `x`-coordinate of I/O pin `p` at coordinate vector `z`. -/
def xIO (fp : Floorplan) (z : CoordSpace fp.totalDim) (p : Fin fp.numIO) : ℝ := z (xIOIdx fp p)
/-- The `y`-coordinate of I/O pin `p` at coordinate vector `z`. -/
def yIO (fp : Floorplan) (z : CoordSpace fp.totalDim) (p : Fin fp.numIO) : ℝ := z (yIOIdx fp p)
/-- Construct a vector in `CoordSpace N` by stacking `x` over `y`. -/
def mkCoord {N : ℕ} (x y : Fin N → ℝ) : CoordSpace N :=
  WithLp.toLp 2 fun k : Fin (2 * N) ↦ if hk : k.1 < N then x ⟨k.1, hk⟩ else y ⟨k.1 - N, by omega⟩
/-- Ordered pair of distinct module indices `(i, j)` with `i < j`. -/
abbrev PairIdx (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
/-- Reference to a pin, either at offset `(dx, dy)` on a module or at an I/O pin. -/
abbrev PinRef (N_m N_io : ℕ) := (Fin N_m × ℝ × ℝ) ⊕ Fin N_io

end

public section

section FloorplanCoord
variable (fp : Floorplan)

/-- Positivity of die dimensions and all module dimensions. -/
def Floorplan.IsPositive : Prop :=
  0 < fp.dieWidth ∧ 0 < fp.dieHeight ∧ (∀ i, 0 < fp.width i) ∧ (∀ i, 0 < fp.height i)
theorem Floorplan.isPositive_def : fp.IsPositive ↔
    0 < fp.dieWidth ∧ 0 < fp.dieHeight ∧ (∀ i, 0 < fp.width i) ∧ (∀ i, 0 < fp.height i) := Iff.rfl
@[simp, grind =] theorem Floorplan.isPositive_iff : fp.IsPositive ↔
    0 < fp.dieWidth ∧ 0 < fp.dieHeight ∧ (∀ i, 0 < fp.width i) ∧ (∀ i, 0 < fp.height i) := Iff.rfl
/-- Well-posedness: positive dimensions and every module fits individually in the die. -/
def Floorplan.IsWellPosed : Prop :=
  fp.IsPositive ∧ ∀ i, fp.width i ≤ fp.dieWidth ∧ fp.height i ≤ fp.dieHeight
theorem Floorplan.isWellPosed_def : fp.IsWellPosed ↔
    fp.IsPositive ∧ ∀ i, fp.width i ≤ fp.dieWidth ∧ fp.height i ≤ fp.dieHeight := Iff.rfl
@[simp, grind =] theorem Floorplan.isWellPosed_iff : fp.IsWellPosed ↔
    (0 < fp.dieWidth ∧ 0 < fp.dieHeight ∧ (∀ i, 0 < fp.width i) ∧ (∀ i, 0 < fp.height i)) ∧
    ∀ i, fp.width i ≤ fp.dieWidth ∧ fp.height i ≤ fp.dieHeight := Iff.rfl

private theorem mkCoord_lt {N : ℕ} (x y : Fin N → ℝ) {k : Fin (2 * N)} (hk : k.1 < N) :
    mkCoord x y k = x ⟨k.1, hk⟩ := by
  change (if h : k.1 < N then x ⟨k.1, h⟩ else _) = _; exact dite_eq_left hk
private theorem mkCoord_ge {N : ℕ} (x y : Fin N → ℝ) {k : Fin (2 * N)} (hk : ¬ k.1 < N) :
    mkCoord x y k = y ⟨k.1 - N, by omega⟩ := by
  change (if h : k.1 < N then _ else y ⟨k.1 - N, _⟩) = _; exact dite_eq_right hk
theorem Floorplan.totalDim_def : fp.totalDim = fp.numModules + fp.numIO := by rfl
theorem xModIdx_val (i : Fin fp.numModules) : (xModIdx fp i).1 = i.1 := by rfl
theorem yModIdx_val (i : Fin fp.numModules) : (yModIdx fp i).1 = fp.totalDim + i.1 := by rfl
theorem xIOIdx_val (p : Fin fp.numIO) : (xIOIdx fp p).1 = fp.numModules + p.1 := by rfl
theorem yIOIdx_val (p : Fin fp.numIO) :
    (yIOIdx fp p).1 = fp.totalDim + fp.numModules + p.1 := by rfl
@[simp] theorem xMod_mkCoord (x y : Fin fp.totalDim → ℝ) (i : Fin fp.numModules) :
    xMod fp (mkCoord x y) i = x (Fin.castAdd fp.numIO i) := by
  rw [xMod, mkCoord_lt _ _ (by have := i.isLt; change i.1 < fp.numModules + fp.numIO; omega)]; rfl
@[simp] theorem yMod_mkCoord (x y : Fin fp.totalDim → ℝ) (i : Fin fp.numModules) :
    yMod fp (mkCoord x y) i = y (Fin.castAdd fp.numIO i) := by
  rw [yMod, mkCoord_ge _ _ (by change ¬ fp.totalDim + i.1 < fp.totalDim; omega)]
  exact congrArg y (Fin.ext (by simp [yModIdx]))
@[simp] theorem xIO_mkCoord (x y : Fin fp.totalDim → ℝ) (p : Fin fp.numIO) :
    xIO fp (mkCoord x y) p = x (Fin.natAdd fp.numModules p) := by
  rw [xIO, mkCoord_lt _ _ (by
    have := p.isLt; change fp.numModules + p.1 < fp.numModules + fp.numIO; omega)]; rfl
@[simp] theorem yIO_mkCoord (x y : Fin fp.totalDim → ℝ) (p : Fin fp.numIO) :
    yIO fp (mkCoord x y) p = y (Fin.natAdd fp.numModules p) := by
  rw [yIO, mkCoord_ge _ _ (by change ¬ fp.totalDim + fp.numModules + p.1 < fp.totalDim; omega)]
  exact congrArg y (Fin.ext (by simp [yIOIdx]; omega))

/-- Continuous linear map extracting module `i`'s `x`-coordinate. -/
noncomputable def xModCLM (i : Fin fp.numModules) : CoordSpace fp.totalDim →L[ℝ] ℝ :=
  EuclideanSpace.proj (xModIdx fp i)
theorem xModCLM_def (i) : xModCLM fp i = EuclideanSpace.proj (xModIdx fp i) := by rfl
@[simp] theorem xModCLM_apply (i) (z) : xModCLM fp i z = xMod fp z i := by rfl
/-- Continuous linear map extracting module `i`'s `y`-coordinate. -/
noncomputable def yModCLM (i : Fin fp.numModules) : CoordSpace fp.totalDim →L[ℝ] ℝ :=
  EuclideanSpace.proj (yModIdx fp i)
theorem yModCLM_def (i) : yModCLM fp i = EuclideanSpace.proj (yModIdx fp i) := by rfl
@[simp] theorem yModCLM_apply (i) (z) : yModCLM fp i z = yMod fp z i := by rfl
/-- Continuous linear map extracting I/O pin `p`'s `x`-coordinate. -/
noncomputable def xIOCLM (p : Fin fp.numIO) : CoordSpace fp.totalDim →L[ℝ] ℝ :=
  EuclideanSpace.proj (xIOIdx fp p)
theorem xIOCLM_def (p) : xIOCLM fp p = EuclideanSpace.proj (xIOIdx fp p) := by rfl
@[simp] theorem xIOCLM_apply (p) (z) : xIOCLM fp p z = xIO fp z p := by rfl
/-- Continuous linear map extracting I/O pin `p`'s `y`-coordinate. -/
noncomputable def yIOCLM (p : Fin fp.numIO) : CoordSpace fp.totalDim →L[ℝ] ℝ :=
  EuclideanSpace.proj (yIOIdx fp p)
theorem yIOCLM_def (p) : yIOCLM fp p = EuclideanSpace.proj (yIOIdx fp p) := by rfl
@[simp] theorem yIOCLM_apply (p) (z) : yIOCLM fp p z = yIO fp z p := by rfl

/-- Continuity of module `x`-coordinate projection. -/
theorem continuous_xMod (i : Fin fp.numModules) : Continuous (xMod fp · i) :=
  (xModCLM fp i).continuous
/-- Continuity of module `y`-coordinate projection. -/
theorem continuous_yMod (i : Fin fp.numModules) : Continuous (yMod fp · i) :=
  (yModCLM fp i).continuous
/-- Continuity of I/O pin `x`-coordinate projection. -/
theorem continuous_xIO (p : Fin fp.numIO) : Continuous (xIO fp · p) := (xIOCLM fp p).continuous
/-- Continuity of I/O pin `y`-coordinate projection. -/
theorem continuous_yIO (p : Fin fp.numIO) : Continuous (yIO fp · p) := (yIOCLM fp p).continuous

private def coordEquiv :
    (Fin fp.numModules ⊕ Fin fp.numIO) ⊕ (Fin fp.numModules ⊕ Fin fp.numIO) ≃
      Fin (2 * fp.totalDim) :=
  (finSumFinEquiv.sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (two_mul fp.totalDim).symm))

/-- Squared Euclidean norm expressed as the sum of squared module and I/O coordinates. -/
theorem norm_sq_eq_sum (z : CoordSpace fp.totalDim) : ‖z‖ ^ 2 =
    (∑ i : Fin fp.numModules, xMod fp z i ^ 2) + (∑ p : Fin fp.numIO, xIO fp z p ^ 2) +
    (∑ i : Fin fp.numModules, yMod fp z i ^ 2) + (∑ p : Fin fp.numIO, yIO fp z p ^ 2) := by
  have hrr (p) : coordEquiv fp (.inr (.inr p)) = yIOIdx fp p := Fin.ext (add_assoc _ _ _).symm
  rw [EuclideanSpace.real_norm_sq_eq, ← (coordEquiv fp).sum_comp (fun k ↦ z k ^ 2)]
  simp only [Fintype.sum_sum_type, hrr]
  change (∑ i, xMod fp z i ^ 2 + ∑ p, xIO fp z p ^ 2) +
    (∑ i, yMod fp z i ^ 2 + ∑ p, yIO fp z p ^ 2) = _
  ring
/-- Squared Euclidean distance expressed as the sum of squared coordinate differences. -/
theorem dist_sq_eq_sum (z₁ z₂ : CoordSpace fp.totalDim) : dist z₁ z₂ ^ 2 =
    (∑ i : Fin fp.numModules, (xMod fp z₁ i - xMod fp z₂ i) ^ 2) +
    (∑ p : Fin fp.numIO, (xIO fp z₁ p - xIO fp z₂ p) ^ 2) +
    (∑ i : Fin fp.numModules, (yMod fp z₁ i - yMod fp z₂ i) ^ 2) +
    (∑ p : Fin fp.numIO, (yIO fp z₁ p - yIO fp z₂ p) ^ 2) := by
  rw [dist_eq_norm, norm_sq_eq_sum fp (z₁ - z₂)]; rfl

end FloorplanCoord

/-! ### Condition 1: Die-boundary constraints -/
section Cond1
variable (fp : Floorplan)

/-- Horizontal die-boundary constraint set `B_i^x` for module `i`. -/
def boundaryXSet (i : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  {z | 0 ≤ xMod fp z i ∧ xMod fp z i ≤ fp.dieWidth - fp.width i}
theorem boundaryXSet_def (i : Fin fp.numModules) : boundaryXSet fp i =
    {z | 0 ≤ xMod fp z i ∧ xMod fp z i ≤ fp.dieWidth - fp.width i} := by rfl
/-- Vertical die-boundary constraint set `B_i^y` for module `i`. -/
def boundaryYSet (i : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  {z | 0 ≤ yMod fp z i ∧ yMod fp z i ≤ fp.dieHeight - fp.height i}
theorem boundaryYSet_def (i : Fin fp.numModules) : boundaryYSet fp i =
    {z | 0 ≤ yMod fp z i ∧ yMod fp z i ≤ fp.dieHeight - fp.height i} := by rfl
/-- Pairwise die-boundary constraint set `B_{i,j}` for modules `i` and `j`. -/
def pairBoundarySet (i j : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  boundaryXSet fp i ∩ boundaryYSet fp i ∩ boundaryXSet fp j ∩ boundaryYSet fp j
theorem pairBoundarySet_def (i j : Fin fp.numModules) : pairBoundarySet fp i j =
    boundaryXSet fp i ∩ boundaryYSet fp i ∩ boundaryXSet fp j ∩ boundaryYSet fp j := by rfl
/-- `boundaryXSet fp i` is closed. -/
theorem isClosed_boundaryXSet (i : Fin fp.numModules) : IsClosed (boundaryXSet fp i) :=
  isClosed_Icc.preimage (xModCLM fp i).continuous
/-- `boundaryYSet fp i` is closed. -/
theorem isClosed_boundaryYSet (i : Fin fp.numModules) : IsClosed (boundaryYSet fp i) :=
  isClosed_Icc.preimage (yModCLM fp i).continuous
/-- `pairBoundarySet fp i j` is closed. -/
theorem isClosed_pairBoundarySet (i j : Fin fp.numModules) :
    IsClosed (pairBoundarySet fp i j) :=
  pairBoundarySet_def fp i j ▸ (((isClosed_boundaryXSet fp i).inter
    (isClosed_boundaryYSet fp i)).inter (isClosed_boundaryXSet fp j)).inter
      (isClosed_boundaryYSet fp j)
/-- `boundaryXSet fp i` is convex. -/
theorem convex_boundaryXSet (i : Fin fp.numModules) : Convex ℝ (boundaryXSet fp i) :=
  (convex_Icc 0 (fp.dieWidth - fp.width i)).linear_preimage (xModCLM fp i).toLinearMap
/-- `boundaryYSet fp i` is convex. -/
theorem convex_boundaryYSet (i : Fin fp.numModules) : Convex ℝ (boundaryYSet fp i) :=
  (convex_Icc 0 (fp.dieHeight - fp.height i)).linear_preimage (yModCLM fp i).toLinearMap
/-- `pairBoundarySet fp i j` is convex. -/
theorem convex_pairBoundarySet (i j : Fin fp.numModules) : Convex ℝ (pairBoundarySet fp i j) :=
  pairBoundarySet_def fp i j ▸ (((convex_boundaryXSet fp i).inter
    (convex_boundaryYSet fp i)).inter (convex_boundaryXSet fp j)).inter
      (convex_boundaryYSet fp j)
end Cond1

section Cond1Implicit
variable {fp : Floorplan}
@[simp, grind =] theorem mem_boundaryXSet_iff {i : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} :
    z ∈ boundaryXSet fp i ↔ 0 ≤ xMod fp z i ∧ xMod fp z i ≤ fp.dieWidth - fp.width i := Iff.rfl
@[simp, grind =] theorem mem_boundaryYSet_iff {i : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} :
    z ∈ boundaryYSet fp i ↔ 0 ≤ yMod fp z i ∧ yMod fp z i ≤ fp.dieHeight - fp.height i := Iff.rfl
@[simp, grind =] theorem mem_pairBoundarySet_iff {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} : z ∈ pairBoundarySet fp i j ↔
      z ∈ boundaryXSet fp i ∧ z ∈ boundaryYSet fp i ∧
      z ∈ boundaryXSet fp j ∧ z ∈ boundaryYSet fp j := by
  simp only [pairBoundarySet_def, mem_inter_iff, and_assoc]
/-- `pairBoundarySet fp i j` is nonempty for any well-posed floorplan. -/
theorem nonempty_pairBoundarySet (hfp : fp.IsWellPosed) (i j : Fin fp.numModules) :
    (pairBoundarySet fp i j).Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_pairBoundarySet_iff, mem_boundaryXSet_iff, mem_boundaryYSet_iff,
    xMod, yMod, PiLp.zero_apply, le_refl, sub_nonneg, true_and]
  exact ⟨(hfp.2 i).1, (hfp.2 i).2, (hfp.2 j).1, (hfp.2 j).2⟩
end Cond1Implicit

/-! ### Condition 2: Pairwise non-overlap constraints -/
section Cond2
variable (fp : Floorplan)

/-- Horizontal non-overlap set `O_{i,j}^x` requiring module `i` to lie to the left of `j`. -/
def nonOverlapLeftSet (i j : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  {z | xMod fp z i + fp.width i ≤ xMod fp z j}
theorem nonOverlapLeftSet_def (i j : Fin fp.numModules) :
    nonOverlapLeftSet fp i j = {z | xMod fp z i + fp.width i ≤ xMod fp z j} := by rfl
/-- Vertical non-overlap set `O_{i,j}^y` requiring module `i` to lie below `j`. -/
def nonOverlapBelowSet (i j : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  {z | yMod fp z i + fp.height i ≤ yMod fp z j}
theorem nonOverlapBelowSet_def (i j : Fin fp.numModules) :
    nonOverlapBelowSet fp i j = {z | yMod fp z i + fp.height i ≤ yMod fp z j} := by rfl
/-- Directional non-overlap set indexed by `RelPos`. -/
def nonOverlapRelSet (i j : Fin fp.numModules) : RelPos → Set (CoordSpace fp.totalDim)
  | .L => nonOverlapLeftSet fp i j | .R => nonOverlapLeftSet fp j i
  | .B => nonOverlapBelowSet fp i j | .A => nonOverlapBelowSet fp j i
theorem nonOverlapRelSet_def (i j : Fin fp.numModules) (k : RelPos) :
    nonOverlapRelSet fp i j k = match k with
      | .L => nonOverlapLeftSet fp i j | .R => nonOverlapLeftSet fp j i
      | .B => nonOverlapBelowSet fp i j | .A => nonOverlapBelowSet fp j i := by cases k <;> rfl
/-- Full pairwise non-overlap constraint set `O_{i,j}`. -/
def nonOverlapSet (i j : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  ⋃ k : RelPos, nonOverlapRelSet fp i j k
theorem nonOverlapSet_def (i j : Fin fp.numModules) :
    nonOverlapSet fp i j = ⋃ k : RelPos, nonOverlapRelSet fp i j k := by rfl

private theorem nonOverlapLeftSet_eq_preimage (i j : Fin fp.numModules) :
    nonOverlapLeftSet fp i j = (xModCLM fp j - xModCLM fp i) ⁻¹' Ici (fp.width i) := by
  ext z; simp only [nonOverlapLeftSet, mem_ofPred_eq, mem_preimage, mem_Ici, sub_apply,
    xModCLM_apply, le_sub_iff_add_le']
private theorem nonOverlapBelowSet_eq_preimage (i j : Fin fp.numModules) :
    nonOverlapBelowSet fp i j = (yModCLM fp j - yModCLM fp i) ⁻¹' Ici (fp.height i) := by
  ext z; simp only [nonOverlapBelowSet, mem_ofPred_eq, mem_preimage, mem_Ici, sub_apply,
    yModCLM_apply, le_sub_iff_add_le']

/-- `nonOverlapLeftSet fp i j` is closed. -/
theorem isClosed_nonOverlapLeftSet (i j : Fin fp.numModules) :
    IsClosed (nonOverlapLeftSet fp i j) :=
  nonOverlapLeftSet_eq_preimage fp i j ▸
    isClosed_Ici.preimage (xModCLM fp j - xModCLM fp i).continuous
/-- `nonOverlapBelowSet fp i j` is closed. -/
theorem isClosed_nonOverlapBelowSet (i j : Fin fp.numModules) :
    IsClosed (nonOverlapBelowSet fp i j) :=
  nonOverlapBelowSet_eq_preimage fp i j ▸
    isClosed_Ici.preimage (yModCLM fp j - yModCLM fp i).continuous
/-- Each directional piece `nonOverlapRelSet fp i j k` is closed. -/
theorem isClosed_nonOverlapRelSet (i j : Fin fp.numModules) (k : RelPos) :
    IsClosed (nonOverlapRelSet fp i j k) := by
  rw [nonOverlapRelSet_def]; cases k
  exacts [isClosed_nonOverlapLeftSet fp i j, isClosed_nonOverlapLeftSet fp j i,
    isClosed_nonOverlapBelowSet fp i j, isClosed_nonOverlapBelowSet fp j i]
/-- `nonOverlapSet fp i j` is closed. -/
theorem isClosed_nonOverlapSet (i j : Fin fp.numModules) : IsClosed (nonOverlapSet fp i j) :=
  nonOverlapSet_def fp i j ▸ isClosed_iUnion_of_finite (isClosed_nonOverlapRelSet fp i j)
/-- `nonOverlapLeftSet fp i j` is convex. -/
theorem convex_nonOverlapLeftSet (i j : Fin fp.numModules) :
    Convex ℝ (nonOverlapLeftSet fp i j) :=
  nonOverlapLeftSet_eq_preimage fp i j ▸
    (convex_Ici (fp.width i)).linear_preimage (xModCLM fp j - xModCLM fp i).toLinearMap
/-- `nonOverlapBelowSet fp i j` is convex. -/
theorem convex_nonOverlapBelowSet (i j : Fin fp.numModules) :
    Convex ℝ (nonOverlapBelowSet fp i j) :=
  nonOverlapBelowSet_eq_preimage fp i j ▸
    (convex_Ici (fp.height i)).linear_preimage (yModCLM fp j - yModCLM fp i).toLinearMap
/-- Each directional piece `nonOverlapRelSet fp i j k` is convex. -/
theorem convex_nonOverlapRelSet (i j : Fin fp.numModules) (k : RelPos) :
    Convex ℝ (nonOverlapRelSet fp i j k) := by
  rw [nonOverlapRelSet_def]; cases k
  exacts [convex_nonOverlapLeftSet fp i j, convex_nonOverlapLeftSet fp j i,
    convex_nonOverlapBelowSet fp i j, convex_nonOverlapBelowSet fp j i]
end Cond2

section Cond2Implicit
variable {fp : Floorplan}
@[simp, grind =] theorem mem_nonOverlapLeftSet_iff {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} :
    z ∈ nonOverlapLeftSet fp i j ↔ xMod fp z i + fp.width i ≤ xMod fp z j := Iff.rfl
@[simp, grind =] theorem mem_nonOverlapBelowSet_iff {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} :
    z ∈ nonOverlapBelowSet fp i j ↔ yMod fp z i + fp.height i ≤ yMod fp z j := Iff.rfl
@[simp, grind =] theorem mem_nonOverlapRelSet_iff {i j : Fin fp.numModules} {k : RelPos}
    {z : CoordSpace fp.totalDim} : z ∈ nonOverlapRelSet fp i j k ↔ match k with
      | .L => xMod fp z i + fp.width i ≤ xMod fp z j
      | .R => xMod fp z j + fp.width j ≤ xMod fp z i
      | .B => yMod fp z i + fp.height i ≤ yMod fp z j
      | .A => yMod fp z j + fp.height j ≤ yMod fp z i := by cases k <;> rfl
@[simp, grind =] theorem mem_nonOverlapSet_iff {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} :
    z ∈ nonOverlapSet fp i j ↔ ∃ k : RelPos, z ∈ nonOverlapRelSet fp i j k := by
  rw [nonOverlapSet_def, mem_iUnion]
/-- Explicit four-case disjunction characterization for `nonOverlapSet`. -/
theorem mem_nonOverlapSet_iff_or {i j : Fin fp.numModules} {z : CoordSpace fp.totalDim} :
    z ∈ nonOverlapSet fp i j ↔
      xMod fp z i + fp.width i ≤ xMod fp z j ∨ xMod fp z j + fp.width j ≤ xMod fp z i ∨
      yMod fp z i + fp.height i ≤ yMod fp z j ∨ yMod fp z j + fp.height j ≤ yMod fp z i := by
  rw [mem_nonOverlapSet_iff]; refine ⟨fun ⟨k, hk⟩ ↦ by cases k <;> simp_all, fun h ↦ ?_⟩
  rcases h with h | h | h | h; exacts [⟨.L, h⟩, ⟨.R, h⟩, ⟨.B, h⟩, ⟨.A, h⟩]
/-- Opposite horizontal non-overlap pieces `L` and `R` are disjoint when `0 < w_i + w_j`. -/
theorem disjoint_nonOverlapRelSet_L_R {i j : Fin fp.numModules}
    (hw : 0 < fp.width i + fp.width j) :
    Disjoint (nonOverlapRelSet fp i j .L) (nonOverlapRelSet fp i j .R) := by
  rw [Set.disjoint_left]; intro z hL hR; simp only [mem_nonOverlapRelSet_iff] at hL hR; linarith
/-- Opposite vertical non-overlap pieces `B` and `A` are disjoint when `0 < h_i + h_j`. -/
theorem disjoint_nonOverlapRelSet_B_A {i j : Fin fp.numModules}
    (hh : 0 < fp.height i + fp.height j) :
    Disjoint (nonOverlapRelSet fp i j .B) (nonOverlapRelSet fp i j .A) := by
  rw [Set.disjoint_left]; intro z hB hA; simp only [mem_nonOverlapRelSet_iff] at hB hA; linarith
end Cond2Implicit

/-! ### Condition 3: I/O pin assignment constraints -/
section Cond3
variable (fp : Floorplan)

/-- Boundary-side constraint set `D_p^k` placing I/O pin `p` on side `k` of the die. -/
def ioPinSideSet (p : Fin fp.numIO) : RelPos → Set (CoordSpace fp.totalDim)
  | .L => {z | xIO fp z p = 0 ∧ 0 ≤ yIO fp z p ∧ yIO fp z p ≤ fp.dieHeight}
  | .R => {z | xIO fp z p = fp.dieWidth ∧ 0 ≤ yIO fp z p ∧ yIO fp z p ≤ fp.dieHeight}
  | .B => {z | 0 ≤ xIO fp z p ∧ xIO fp z p ≤ fp.dieWidth ∧ yIO fp z p = 0}
  | .A => {z | 0 ≤ xIO fp z p ∧ xIO fp z p ≤ fp.dieWidth ∧ yIO fp z p = fp.dieHeight}
theorem ioPinSideSet_def (p : Fin fp.numIO) (k : RelPos) : ioPinSideSet fp p k = match k with
    | .L => {z | xIO fp z p = 0 ∧ 0 ≤ yIO fp z p ∧ yIO fp z p ≤ fp.dieHeight}
    | .R => {z | xIO fp z p = fp.dieWidth ∧ 0 ≤ yIO fp z p ∧ yIO fp z p ≤ fp.dieHeight}
    | .B => {z | 0 ≤ xIO fp z p ∧ xIO fp z p ≤ fp.dieWidth ∧ yIO fp z p = 0}
    | .A => {z | 0 ≤ xIO fp z p ∧ xIO fp z p ≤ fp.dieWidth ∧ yIO fp z p = fp.dieHeight} := by
  cases k <;> rfl

private theorem ioPinSideSet_eq_inter (p : Fin fp.numIO) (k : RelPos) :
    ioPinSideSet fp p k = match k with
      | .L => (xIOCLM fp p) ⁻¹' {0} ∩ (yIOCLM fp p) ⁻¹' Icc 0 fp.dieHeight
      | .R => (xIOCLM fp p) ⁻¹' {fp.dieWidth} ∩ (yIOCLM fp p) ⁻¹' Icc 0 fp.dieHeight
      | .B => (xIOCLM fp p) ⁻¹' Icc 0 fp.dieWidth ∩ (yIOCLM fp p) ⁻¹' {0}
      | .A => (xIOCLM fp p) ⁻¹' Icc 0 fp.dieWidth ∩ (yIOCLM fp p) ⁻¹' {fp.dieHeight} := by
  cases k <;> ext z <;> simp only [ioPinSideSet, mem_ofPred_eq, mem_inter_iff, mem_preimage,
    mem_singleton_iff, mem_Icc, xIOCLM_apply, yIOCLM_apply] <;> tauto
/-- Every I/O boundary-side constraint set `ioPinSideSet fp p k` is closed. -/
theorem isClosed_ioPinSideSet (p : Fin fp.numIO) (k : RelPos) :
    IsClosed (ioPinSideSet fp p k) := by
  rw [ioPinSideSet_eq_inter]; cases k <;> first
    | exact (isClosed_singleton.preimage (xIOCLM fp p).continuous).inter
        (isClosed_Icc.preimage (yIOCLM fp p).continuous)
    | exact (isClosed_Icc.preimage (xIOCLM fp p).continuous).inter
        (isClosed_singleton.preimage (yIOCLM fp p).continuous)
/-- Every I/O boundary-side constraint set `ioPinSideSet fp p k` is convex. -/
theorem convex_ioPinSideSet (p : Fin fp.numIO) (k : RelPos) : Convex ℝ (ioPinSideSet fp p k) := by
  rw [ioPinSideSet_eq_inter]; cases k
  · exact ((convex_singleton 0).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  · exact ((convex_singleton _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  · exact ((convex_Icc _ _).linear_preimage _).inter ((convex_singleton 0).linear_preimage _)
  · exact ((convex_Icc _ _).linear_preimage _).inter ((convex_singleton _).linear_preimage _)
end Cond3

section Cond3Implicit
variable {fp : Floorplan}
@[simp, grind =] theorem mem_ioPinSideSet_iff {p : Fin fp.numIO} {k : RelPos}
    {z : CoordSpace fp.totalDim} : z ∈ ioPinSideSet fp p k ↔ match k with
      | .L => xIO fp z p = 0 ∧ 0 ≤ yIO fp z p ∧ yIO fp z p ≤ fp.dieHeight
      | .R => xIO fp z p = fp.dieWidth ∧ 0 ≤ yIO fp z p ∧ yIO fp z p ≤ fp.dieHeight
      | .B => 0 ≤ xIO fp z p ∧ xIO fp z p ≤ fp.dieWidth ∧ yIO fp z p = 0
      | .A => 0 ≤ xIO fp z p ∧ xIO fp z p ≤ fp.dieWidth ∧ yIO fp z p = fp.dieHeight := by
  cases k <;> rfl
/-- Every I/O boundary-side set is nonempty when `0 ≤ fp.dieWidth` and `0 ≤ fp.dieHeight`. -/
theorem nonempty_ioPinSideSet (hW : 0 ≤ fp.dieWidth) (hH : 0 ≤ fp.dieHeight)
    (p : Fin fp.numIO) (k : RelPos) : (ioPinSideSet fp p k).Nonempty := by
  refine ⟨mkCoord (fun r ↦ if r.1 = fp.numModules + p.1 ∧ k = .R then fp.dieWidth else 0)
    (fun r ↦ if r.1 = fp.numModules + p.1 ∧ k = .A then fp.dieHeight else 0), ?_⟩
  cases k <;> simp [hW, hH]
end Cond3Implicit

/-! ### Combined constraints, FSP models, and HPWL -/
section CombinedFSP
variable (fp : Floorplan)
/-- Directional combined constraint piece `C_{i,j,k} = O_{i,j,k} ∩ B_{i,j}`. -/
def pairConstraintPiece (i j : Fin fp.numModules) (k : RelPos) : Set (CoordSpace fp.totalDim) :=
  nonOverlapRelSet fp i j k ∩ pairBoundarySet fp i j
theorem pairConstraintPiece_def (i j : Fin fp.numModules) (k : RelPos) :
    pairConstraintPiece fp i j k = nonOverlapRelSet fp i j k ∩ pairBoundarySet fp i j := by rfl
/-- Combined pairwise legality constraint `C_{i,j} = ⋃ k, C_{i,j,k}`. -/
def pairConstraintSet (i j : Fin fp.numModules) : Set (CoordSpace fp.totalDim) :=
  ⋃ k : RelPos, pairConstraintPiece fp i j k
theorem pairConstraintSet_def (i j : Fin fp.numModules) :
    pairConstraintSet fp i j = ⋃ k : RelPos, pairConstraintPiece fp i j k := by rfl
/-- Distributivity identity `C_{i,j} = O_{i,j} ∩ B_{i,j}`. -/
theorem pairConstraintSet_eq_nonOverlapSet_inter_pairBoundarySet (i j : Fin fp.numModules) :
    pairConstraintSet fp i j = nonOverlapSet fp i j ∩ pairBoundarySet fp i j := by
  simp only [pairConstraintSet_def, pairConstraintPiece_def, nonOverlapSet_def, Set.iUnion_inter]
/-- Each directional piece `C_{i,j,k}` is closed. -/
theorem isClosed_pairConstraintPiece (i j : Fin fp.numModules) (k : RelPos) :
    IsClosed (pairConstraintPiece fp i j k) :=
  pairConstraintPiece_def fp i j k ▸
    (isClosed_nonOverlapRelSet fp i j k).inter (isClosed_pairBoundarySet fp i j)
/-- Each directional piece `C_{i,j,k}` is convex. -/
theorem convex_pairConstraintPiece (i j : Fin fp.numModules) (k : RelPos) :
    Convex ℝ (pairConstraintPiece fp i j k) :=
  pairConstraintPiece_def fp i j k ▸
    (convex_nonOverlapRelSet fp i j k).inter (convex_pairBoundarySet fp i j)
/-- Each combined pairwise constraint set `C_{i,j}` is closed. -/
theorem isClosed_pairConstraintSet (i j : Fin fp.numModules) :
    IsClosed (pairConstraintSet fp i j) :=
  pairConstraintSet_def fp i j ▸ isClosed_iUnion_of_finite (isClosed_pairConstraintPiece fp i j)
/-- Basic floorplanning FSP feasible set `⋂_{i < j} C_{i,j}`. -/
def basicFeasibleSet : Set (CoordSpace fp.totalDim) :=
  ⋂ idx : PairIdx fp.numModules, pairConstraintSet fp idx.1.1 idx.1.2
theorem basicFeasibleSet_def : basicFeasibleSet fp =
    ⋂ idx : PairIdx fp.numModules, pairConstraintSet fp idx.1.1 idx.1.2 := by rfl
/-- Floorplanning FSP feasible set with I/O pin assignment `(⋂_{i < j} C_{i,j}) ∩ (⋂_p D_p)`. -/
def ioFeasibleSet (ioSide : Fin fp.numIO → RelPos) : Set (CoordSpace fp.totalDim) :=
  basicFeasibleSet fp ∩ ⋂ p : Fin fp.numIO, ioPinSideSet fp p (ioSide p)
theorem ioFeasibleSet_def (ioSide : Fin fp.numIO → RelPos) : ioFeasibleSet fp ioSide =
    basicFeasibleSet fp ∩ ⋂ p : Fin fp.numIO, ioPinSideSet fp p (ioSide p) := by rfl
/-- `basicFeasibleSet fp` is closed. -/
theorem isClosed_basicFeasibleSet : IsClosed (basicFeasibleSet fp) :=
  basicFeasibleSet_def fp ▸
    isClosed_iInter fun idx ↦ isClosed_pairConstraintSet fp idx.1.1 idx.1.2
/-- `ioFeasibleSet fp ioSide` is closed. -/
theorem isClosed_ioFeasibleSet (ioSide : Fin fp.numIO → RelPos) :
    IsClosed (ioFeasibleSet fp ioSide) :=
  ioFeasibleSet_def fp ioSide ▸ (isClosed_basicFeasibleSet fp).inter
    (isClosed_iInter fun p ↦ isClosed_ioPinSideSet fp p (ioSide p))
end CombinedFSP

section CombinedFSPImplicit
variable {fp : Floorplan}
@[simp, grind =] theorem mem_pairConstraintPiece_iff {i j : Fin fp.numModules} {k : RelPos}
    {z : CoordSpace fp.totalDim} : z ∈ pairConstraintPiece fp i j k ↔
      z ∈ nonOverlapRelSet fp i j k ∧ z ∈ pairBoundarySet fp i j := Iff.rfl
@[simp, grind =] theorem mem_pairConstraintSet_iff {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} :
    z ∈ pairConstraintSet fp i j ↔ ∃ k : RelPos, z ∈ pairConstraintPiece fp i j k := by
  rw [pairConstraintSet_def, mem_iUnion]
@[simp, grind =] theorem mem_basicFeasibleSet_iff {z : CoordSpace fp.totalDim} :
    z ∈ basicFeasibleSet fp ↔
      ∀ i j : Fin fp.numModules, i < j → z ∈ pairConstraintSet fp i j := by
  simp only [basicFeasibleSet_def, mem_iInter]
  exact ⟨fun h i j hij ↦ h ⟨(i, j), hij⟩, fun h idx ↦ h idx.1.1 idx.1.2 idx.2⟩
@[simp, grind =] theorem mem_ioFeasibleSet_iff {ioSide : Fin fp.numIO → RelPos}
    {z : CoordSpace fp.totalDim} : z ∈ ioFeasibleSet fp ioSide ↔
      z ∈ basicFeasibleSet fp ∧ ∀ p : Fin fp.numIO, z ∈ ioPinSideSet fp p (ioSide p) := by
  simp only [ioFeasibleSet_def, mem_inter_iff, mem_iInter]
/-- Opposite horizontal pieces `C_{i,j,L}` and `C_{i,j,R}` are disjoint when `0 < w_i + w_j`. -/
theorem disjoint_pairConstraintPiece_L_R {i j : Fin fp.numModules}
    (hw : 0 < fp.width i + fp.width j) :
    Disjoint (pairConstraintPiece fp i j .L) (pairConstraintPiece fp i j .R) :=
  pairConstraintPiece_def fp i j .L ▸ pairConstraintPiece_def fp i j .R ▸
    (disjoint_nonOverlapRelSet_L_R hw).mono inter_subset_left inter_subset_left
/-- Opposite vertical pieces `C_{i,j,B}` and `C_{i,j,A}` are disjoint when `0 < h_i + h_j`. -/
theorem disjoint_pairConstraintPiece_B_A {i j : Fin fp.numModules}
    (hh : 0 < fp.height i + fp.height j) :
    Disjoint (pairConstraintPiece fp i j .B) (pairConstraintPiece fp i j .A) :=
  pairConstraintPiece_def fp i j .B ▸ pairConstraintPiece_def fp i j .A ▸
    (disjoint_nonOverlapRelSet_B_A hh).mono inter_subset_left inter_subset_left
/-- Equivalence of `basicFeasibleSet fp` with direct pairwise non-overlap and individual boundary
constraints when there are at least two modules. -/
theorem basicFeasibleSet_eq_nonOverlap_inter_boundary (hN : 2 ≤ fp.numModules) :
    basicFeasibleSet fp = (⋂ idx : PairIdx fp.numModules, nonOverlapSet fp idx.1.1 idx.1.2) ∩
      (⋂ i : Fin fp.numModules, boundaryXSet fp i ∩ boundaryYSet fp i) := by
  ext z; simp only [mem_basicFeasibleSet_iff, mem_inter_iff, mem_iInter,
    pairConstraintSet_eq_nonOverlapSet_inter_pairBoundarySet, mem_pairBoundarySet_iff]
  constructor
  · intro h; refine ⟨fun idx ↦ (h idx.1.1 idx.1.2 idx.2).1, fun i ↦ ?_⟩
    by_cases h0 : i = ⟨0, by omega⟩
    · have hb := (h i ⟨1, by omega⟩ (by subst h0; exact Fin.mk_lt_mk.mpr (by omega))).2
      exact ⟨hb.1, hb.2.1⟩
    · have hb := (h ⟨0, by omega⟩ i (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦
        h0 (Fin.ext h)))).2
      exact ⟨hb.2.2.1, hb.2.2.2⟩
  · rintro ⟨hno, hb⟩ i j hij
    exact ⟨hno ⟨(i, j), hij⟩, (hb i).1, (hb i).2, (hb j).1, (hb j).2⟩
end CombinedFSPImplicit

section HPWL
variable (fp : Floorplan)
/-- The `x`-coordinate of a pin reference at coordinate vector `z`. -/
noncomputable def pinX (z : CoordSpace fp.totalDim) : PinRef fp.numModules fp.numIO → ℝ
  | .inl (i, dx, _) => xMod fp z i + dx | .inr p => xIO fp z p
/-- The `y`-coordinate of a pin reference at coordinate vector `z`. -/
noncomputable def pinY (z : CoordSpace fp.totalDim) : PinRef fp.numModules fp.numIO → ℝ
  | .inl (i, _, dy) => yMod fp z i + dy | .inr p => yIO fp z p
theorem pinX_def (z : CoordSpace fp.totalDim) (r : PinRef fp.numModules fp.numIO) :
    pinX fp z r = match r with | .inl (i, dx, _) => xMod fp z i + dx | .inr p => xIO fp z p := by
  rcases r with ⟨i, dx, dy⟩ | p <;> rfl
theorem pinY_def (z : CoordSpace fp.totalDim) (r : PinRef fp.numModules fp.numIO) :
    pinY fp z r = match r with | .inl (i, _, dy) => yMod fp z i + dy | .inr p => yIO fp z p := by
  rcases r with ⟨i, dx, dy⟩ | p <;> rfl
/-- Half-perimeter wirelength of a single net `e` (zero if `e` is empty). -/
noncomputable def netHpwl (e : Finset (PinRef fp.numModules fp.numIO))
    (z : CoordSpace fp.totalDim) : ℝ :=
  if he : (e ×ˢ e).Nonempty then
    (e ×ˢ e).sup' he (fun pq ↦ |pinX fp z pq.1 - pinX fp z pq.2|) +
      (e ×ˢ e).sup' he (fun pq ↦ |pinY fp z pq.1 - pinY fp z pq.2|) else 0
theorem netHpwl_def (e : Finset (PinRef fp.numModules fp.numIO)) (z : CoordSpace fp.totalDim) :
    netHpwl fp e z = if he : (e ×ˢ e).Nonempty then
      (e ×ˢ e).sup' he (fun pq ↦ |pinX fp z pq.1 - pinX fp z pq.2|) +
        (e ×ˢ e).sup' he (fun pq ↦ |pinY fp z pq.1 - pinY fp z pq.2|) else 0 := by rfl
/-- Total half-perimeter wirelength (`HPWL`) across a list of nets. -/
noncomputable def hpwl (nets : List (Finset (PinRef fp.numModules fp.numIO)))
    (z : CoordSpace fp.totalDim) : ℝ := (nets.map fun e ↦ netHpwl fp e z).sum
theorem hpwl_def (nets) (z) : hpwl fp nets z = (nets.map fun e ↦ netHpwl fp e z).sum := by rfl
/-- Single-net HPWL is nonnegative. -/
theorem nonneg_netHpwl (e : Finset (PinRef fp.numModules fp.numIO))
    (z : CoordSpace fp.totalDim) : 0 ≤ netHpwl fp e z := by
  rw [netHpwl_def]; split_ifs with he
  · exact add_nonneg ((abs_nonneg _).trans (Finset.le_sup' (fun pq ↦ |pinX fp z pq.1 - _|)
      he.choose_spec)) ((abs_nonneg _).trans (Finset.le_sup' (fun pq ↦ |pinY fp z pq.1 - _|)
        he.choose_spec))
  · exact le_rfl
/-- Total HPWL is nonnegative. -/
theorem nonneg_hpwl (nets : List (Finset (PinRef fp.numModules fp.numIO)))
    (z : CoordSpace fp.totalDim) : 0 ≤ hpwl fp nets z :=
  hpwl_def fp nets z ▸ List.sum_nonneg fun x hx ↦ by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; exact nonneg_netHpwl fp e z
private theorem sup'_abs_sub_eq_sup'_sub_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) :
    (s ×ˢ s).sup' (hs.product hs) (fun pq ↦ |f pq.1 - f pq.2|) = s.sup' hs f - s.inf' hs f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun pq hpq ↦ ?_
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have := Finset.inf'_le f hp; have := Finset.le_sup' f hp
    have := Finset.inf'_le f hq; have := Finset.le_sup' f hq
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨pmax, hpmax, hmax⟩ := s.exists_mem_eq_sup' hs f
    obtain ⟨qmin, hqmin, hmin⟩ := s.exists_mem_eq_inf' hs f
    have hmem : (pmax, qmin) ∈ s ×ˢ s := Finset.mem_product.mpr ⟨hpmax, hqmin⟩
    have hle := Finset.le_sup' (fun pq ↦ |f pq.1 - f pq.2|) hmem
    dsimp at hle; rw [← hmax, ← hmin] at hle; exact (le_abs_self _).trans hle
/-- Bounding-box equivalence for single-net HPWL: `(max x - min x) + (max y - min y)`. -/
theorem netHpwl_eq_sup'_sub_inf' {e : Finset (PinRef fp.numModules fp.numIO)} (he : e.Nonempty)
    (z : CoordSpace fp.totalDim) : netHpwl fp e z =
      (e.sup' he (pinX fp z) - e.inf' he (pinX fp z)) +
      (e.sup' he (pinY fp z) - e.inf' he (pinY fp z)) := by
  rw [netHpwl_def, dite_eq_left (he.product he),
    sup'_abs_sub_eq_sup'_sub_inf' e he (pinX fp z),
    sup'_abs_sub_eq_sup'_sub_inf' e he (pinY fp z)]
end HPWL

/-! ### MAP operators, fixed-point sets, Lyapunov stability, and common fixed-point lemma -/
section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]
/-- Set-valued metric projection `P_C(z)` onto a subset `C`. -/
def metricProjSet (C : Set X) (z : X) : Set X := NormedSpace.metricProjSet C z
theorem metricProjSet_def (C : Set X) (z : X) :
    metricProjSet C z = NormedSpace.metricProjSet C z := by rfl
@[simp, grind =] theorem mem_metricProjSet_iff {C : Set X} {z c : X} :
    c ∈ metricProjSet C z ↔ c ∈ C ∧ dist z c = infDist z C :=
  metricProjSet_def C z ▸ NormedSpace.mem_metricProjSet_iff
/-- Guarded best-approximation characterization for a nonempty set `C`. -/
theorem mem_metricProjSet_iff_forall_dist_le {C : Set X} (hC : C.Nonempty) {z c : X} :
    c ∈ metricProjSet C z ↔ c ∈ C ∧ ∀ y ∈ C, dist z c ≤ dist z y :=
  metricProjSet_def C z ▸ NormedSpace.mem_metricProjSet_iff_forall_dist_le hC
/-- Every element of `metricProjSet C z` lies in `C`. -/
theorem metricProjSet_subset (C : Set X) (z : X) : metricProjSet C z ⊆ C :=
  metricProjSet_def C z ▸ NormedSpace.metricProjSet_subset C z
/-- Any point `z ∈ C` belongs to its own metric projection set `metricProjSet C z`. -/
theorem self_mem_metricProjSet {C : Set X} {z : X} (hz : z ∈ C) : z ∈ metricProjSet C z :=
  metricProjSet_def C z ▸ NormedSpace.self_mem_metricProjSet hz
end PseudoMetric

/-- Fixed-point set `F(T) = {z | z ∈ T z}` of a set-valued operator `T`. -/
def setValuedFixedPoints {E : Type*} (T : E → Set E) : Set E := {z | z ∈ T z}
theorem setValuedFixedPoints_def {E : Type*} (T : E → Set E) :
    setValuedFixedPoints T = {z | z ∈ T z} := by rfl
@[simp, grind =] theorem mem_setValuedFixedPoints_iff {E : Type*} {T : E → Set E} {z : E} :
    z ∈ setValuedFixedPoints T ↔ z ∈ T z := Iff.rfl
/-- Lyapunov stability of a steady state `z_star` for a set-valued dynamical system `T`. -/
def IsLyapunovStable {E : Type*} [PseudoMetricSpace E] (T : E → Set E) (z_star : E) : Prop :=
  z_star ∈ setValuedFixedPoints T ∧ ∀ ε > 0, ∃ δ > 0, ∀ z : ℕ → E,
    z 0 ∈ ball z_star δ → (∀ n, z (n + 1) ∈ T (z n)) → ∀ n ≥ 1, z n ∈ ball z_star ε
theorem isLyapunovStable_def {E : Type*} [PseudoMetricSpace E] (T : E → Set E) (z_star : E) :
    IsLyapunovStable T z_star ↔ z_star ∈ setValuedFixedPoints T ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ z : ℕ → E, z 0 ∈ ball z_star δ → (∀ n, z (n + 1) ∈ T (z n)) →
        ∀ n ≥ 1, z n ∈ ball z_star ε := Iff.rfl
theorem isLyapunovStable_iff {E : Type*} [PseudoMetricSpace E] {T : E → Set E} {z_star : E} :
    IsLyapunovStable T z_star ↔ z_star ∈ setValuedFixedPoints T ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ z : ℕ → E, z 0 ∈ ball z_star δ → (∀ n, z (n + 1) ∈ T (z n)) →
        ∀ n ≥ 1, z n ∈ ball z_star ε := Iff.rfl
/-- Cyclic sweep condition: each block of length `M` visits every index in `Fin M`. -/
def IsSweepOrder (M : ℕ) (t : ℕ → Fin M) : Prop :=
  ∀ k : ℕ, (Finset.univ.image (fun j : Fin M ↦ t (k * M + j.1))) = Finset.univ
theorem isSweepOrder_def (M : ℕ) (t : ℕ → Fin M) : IsSweepOrder M t ↔
    ∀ k : ℕ, (Finset.univ.image (fun j : Fin M ↦ t (k * M + j.1))) = Finset.univ := Iff.rfl
theorem isSweepOrder_iff {M : ℕ} {t : ℕ → Fin M} : IsSweepOrder M t ↔
    ∀ k : ℕ, (Finset.univ.image (fun j : Fin M ↦ t (k * M + j.1))) = Finset.univ := Iff.rfl

section MAP
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- Set-valued relaxed projection `T_C(z; λ) = z + λ • (P_C(z) - z)`. -/
def relaxedProjSet (C : Set E) (lam : ℝ) (z : E) : Set E :=
  {w | ∃ c ∈ NormedSpace.metricProjSet C z, w = z + lam • (c - z)}
theorem relaxedProjSet_def (C : Set E) (lam : ℝ) (z : E) : relaxedProjSet C lam z =
    {w | ∃ c ∈ NormedSpace.metricProjSet C z, w = z + lam • (c - z)} := by rfl
@[simp, grind =] theorem mem_relaxedProjSet_iff {C : Set E} {lam : ℝ} {z w : E} :
    w ∈ relaxedProjSet C lam z ↔ ∃ c ∈ metricProjSet C z, w = z + lam • (c - z) := by
  rw [relaxedProjSet_def, metricProjSet_def]; rfl
/-- Unrelaxed projection (`λ = 1`) recovers `metricProjSet`. -/
@[simp] theorem relaxedProjSet_one (C : Set E) (z : E) :
    relaxedProjSet C 1 z = metricProjSet C z := by
  ext w; simp only [mem_relaxedProjSet_iff, one_smul, add_sub_cancel]
  exact ⟨fun ⟨c, hc, hwc⟩ ↦ hwc ▸ hc, fun hw ↦ ⟨w, hw, rfl⟩⟩
/-- Any point `z ∈ C` belongs to `relaxedProjSet C lam z`. -/
theorem self_mem_relaxedProjSet {C : Set E} (lam : ℝ) {z : E} (hz : z ∈ C) :
    z ∈ relaxedProjSet C lam z := by
  rw [mem_relaxedProjSet_iff]; exact ⟨z, self_mem_metricProjSet hz, by simp⟩
/-- Sequential MAP trajectory under constraint family `C`, relaxation `lam`, and schedule `t`. -/
def IsSequentialMapTraj {ι : Type*} (C : ι → Set E) (lam : ℕ → ℝ) (t : ℕ → ι)
    (z : ℕ → E) : Prop := ∀ n, z (n + 1) ∈ relaxedProjSet (C (t n)) (lam n) (z n)
theorem isSequentialMapTraj_def {ι : Type*} (C : ι → Set E) (lam : ℕ → ℝ) (t : ℕ → ι)
    (z : ℕ → E) : IsSequentialMapTraj C lam t z ↔
      ∀ n, z (n + 1) ∈ relaxedProjSet (C (t n)) (lam n) (z n) := Iff.rfl
theorem isSequentialMapTraj_iff {ι : Type*} {C : ι → Set E} {lam : ℕ → ℝ} {t : ℕ → ι}
    {z : ℕ → E} : IsSequentialMapTraj C lam t z ↔
      ∀ n, z (n + 1) ∈ relaxedProjSet (C (t n)) (lam n) (z n) := Iff.rfl
/-- Fixed-point characterization for a single relaxed projection when `lam ≠ 0`. -/
theorem mem_setValuedFixedPoints_relaxedProjSet_iff {C : Set E} {lam : ℝ} (hlam : lam ≠ 0)
    {z : E} : z ∈ setValuedFixedPoints (relaxedProjSet C lam) ↔ z ∈ C := by
  rw [mem_setValuedFixedPoints_iff, mem_relaxedProjSet_iff]; constructor
  · rintro ⟨c, hc, hzc⟩
    rcases smul_eq_zero.mp (add_left_cancel
      (show z + lam • (c - z) = z + 0 by simpa using hzc.symm)) with rfl | hcz
    · exact absurd rfl hlam
    · rw [sub_eq_zero.mp hcz] at hc; exact metricProjSet_subset C z hc
  · intro hz; exact ⟨z, self_mem_metricProjSet hz, by simp⟩
/-- Set equality between fixed points of `relaxedProjSet C lam` and `C` when `lam ≠ 0`. -/
theorem setValuedFixedPoints_relaxedProjSet_eq (C : Set E) {lam : ℝ} (hlam : lam ≠ 0) :
    setValuedFixedPoints (relaxedProjSet C lam) = C := by
  ext z; exact mem_setValuedFixedPoints_relaxedProjSet_iff hlam
/-- Common fixed points of nonzero-relaxed projections equal the constraint intersection. -/
theorem iInter_setValuedFixedPoints_relaxedProjSet {ι : Type*} (C : ι → Set E) (lam : ι → ℝ)
    (hlam : ∀ i, lam i ≠ 0) :
    (⋂ i, setValuedFixedPoints (relaxedProjSet (C i) (lam i))) = ⋂ i, C i := by
  ext z; simp only [mem_iInter]
  exact forall_congr' fun i ↦ mem_setValuedFixedPoints_relaxedProjSet_iff (hlam i)
end MAP

end
end Papers.arxiv_2406_03165
