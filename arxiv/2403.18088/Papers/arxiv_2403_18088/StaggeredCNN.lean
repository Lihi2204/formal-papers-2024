module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18088.StaggeredGrid
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered-Grid Convolutional Neural Network Closure Architecture

This module formalizes periodic stencil boxes, staggered-to-collocated velocity-pressure
interpolations, multi-layer periodic convolutional neural networks on staggered Cartesian grids,
parameter counts, receptive-field bounds, and non-divergence-freeness under standard Lean axioms
from Syver Døving Agdestein and Benjamin Sanderse, *Discretize first, filter next: learning
divergence-consistent closure models for large-eddy simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **Stencils and staggered collocation/decollocation**:
  `stencilOffsets`, `card_stencilOffsets`, `stencilOffsets_add_subset`,
  `StaggeredGrid.multiShift`, `StaggeredGrid.collocate`, `StaggeredGrid.decollocate`,
  `uniform_decollocate_apply`.
- **Staggered convolutional neural networks**:
  `ConvLayer`, `ConvLayer.eval`, `ConvLayer.paramCount`, `ConvLayer.eval_multiShift`,
  `ConvChain`, `StaggeredConvNet`, `StaggeredConvNet.eval`,
  `StaggeredConvNet.uniform_eval_multiShift`, `table4ConvNet`, `table4ConvNet_paramCount_2d`,
  `table4ConvNet_paramCount_3d`, `DependsWithinRadius`, `dependsWithinRadius_comp`,
  `dependsWithinRadius_convChain_constRadius`, `dependsWithinRadius_staggeredConvNet`,
  `exists_divOp_staggeredConvNet_ne_zero_uniform`, `exists_divOp_staggeredConvNet_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 4.2: `exists_divOp_staggeredConvNet_ne_zero_uniform`,
    `exists_divOp_staggeredConvNet_ne_zero`.
  - Section 4.4.2 (`\label{sec:cnn}`), Appendix B.3 (`\label{sec:architecture}`,
    `\label{tab:cnn}`), and Appendix G.2 (`\label{sec:les3D}`):
    `stencilOffsets`, `card_stencilOffsets`, `StaggeredGrid.collocate`,
    `StaggeredGrid.decollocate`, `ConvLayer`, `ConvLayer.eval`, `ConvLayer.paramCount`,
    `ConvChain`, `StaggeredConvNet`, `table4ConvNet`, `table4ConvNet_paramCount_2d`,
    `table4ConvNet_paramCount_3d`, `DependsWithinRadius`,
    `dependsWithinRadius_convChain_constRadius`, `dependsWithinRadius_staggeredConvNet`.

## Formalization notes

- Statement discrepancy in `\label{tab:cnn}` (Appendix B.3): the Table 4 caption states a total
  radius of `8` ($J \in [-8, 8]^2$), whereas the five listed `Conv` layers of radius $r = 2$
  compose to convolutional radius $5 \times 2 = 10$ (and radius $10 + 1 = 11$ when combined with
  the unit-offset `collocate` and `decollocate` linear interpolations).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_18088

open scoped BigOperators

private abbrev grid4 {h : ℝ} (hh : 0 < h) : StaggeredGrid 2 :=
  StaggeredGrid.uniform 2 (fun _ ↦ 4) (fun _ ↦ by decide) (fun _ ↦ h) (fun _ ↦ hh)

/-! ### Stencil boxes, periodic multi-shifts, and staggered-grid interpolation -/

section StencilAndCollocation
variable {d : ℕ}

/-- Symmetric hypercubic integer stencil box $\{-r, \dots, r\}^d \subset \mathbb{Z}^d$. -/
def stencilOffsets (d r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)
lemma stencilOffsets_def (d r : ℕ) :
    stencilOffsets d r = Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ) := rfl
@[simp, grind =] lemma mem_stencilOffsets (d r : ℕ) (J : Fin d → ℤ) :
    J ∈ stencilOffsets d r ↔ ∀ α : Fin d, -(r : ℤ) ≤ J α ∧ J α ≤ r := by
  simp [stencilOffsets, Fintype.mem_piFinset, Finset.mem_Icc]
/-- The cardinality of the $d$-dimensional stencil box of radius $r$ is $(2 r + 1)^d$. -/
@[simp] theorem card_stencilOffsets (d r : ℕ) :
    (stencilOffsets d r).card = (2 * r + 1) ^ d := by
  rw [stencilOffsets_def, Fintype.card_piFinset]
  have h1 : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp [h1]
lemma zero_mem_stencilOffsets (d r : ℕ) : (0 : Fin d → ℤ) ∈ stencilOffsets d r := by
  rw [mem_stencilOffsets]; intro α; simp
lemma add_mem_stencilOffsets {r₁ r₂ : ℕ} {J₁ J₂ : Fin d → ℤ}
    (h₁ : J₁ ∈ stencilOffsets d r₁) (h₂ : J₂ ∈ stencilOffsets d r₂) :
    J₁ + J₂ ∈ stencilOffsets d (r₁ + r₂) := by
  rw [mem_stencilOffsets] at h₁ h₂ ⊢
  intro α; obtain ⟨a₁, b₁⟩ := h₁ α; obtain ⟨a₂, b₂⟩ := h₂ α
  dsimp only [Pi.add_apply]; push_cast; exact ⟨by linarith, by linarith⟩
lemma stencilOffsets_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    stencilOffsets d r₁ ⊆ stencilOffsets d r₂ := by
  intro J hJ; rw [mem_stencilOffsets] at hJ ⊢
  intro α; obtain ⟨a, b⟩ := hJ α; have hr : (r₁ : ℤ) ≤ (r₂ : ℤ) := Int.ofNat_le.mpr h
  exact ⟨by linarith, by linarith⟩
/-- Sumset inclusion for stencil boxes: adding offsets of radii $r_1$ and $r_2$ lands inside
`stencilOffsets d (r₁ + r₂)`. -/
lemma stencilOffsets_add_subset (d r₁ r₂ : ℕ) :
    (stencilOffsets d r₁).image₂ (· + ·) (stencilOffsets d r₂) ⊆ stencilOffsets d (r₁ + r₂) := by
  intro J hJ; rcases Finset.mem_image₂.mp hJ with ⟨J₁, h₁, J₂, h₂, rfl⟩
  exact add_mem_stencilOffsets h₁ h₂

/-- Periodic multi-axis cell shift $I \mapsto I + J$ on a staggered Cartesian grid for
$J \in \mathbb{Z}^d$. -/
def StaggeredGrid.multiShift (G : StaggeredGrid d) (J : Fin d → ℤ) (I : G.CellIdx) :
    G.CellIdx := fun α ↦ I α + (J α : ZMod (G.size α))
lemma StaggeredGrid.multiShift_def (G : StaggeredGrid d) (J : Fin d → ℤ) (I : G.CellIdx) :
    G.multiShift J I = fun α ↦ I α + (J α : ZMod (G.size α)) := rfl
@[simp, grind =] lemma StaggeredGrid.multiShift_apply (G : StaggeredGrid d) (J : Fin d → ℤ)
    (I : G.CellIdx) (α : Fin d) :
    G.multiShift J I α = I α + (J α : ZMod (G.size α)) := rfl
@[simp, grind =] lemma StaggeredGrid.multiShift_zero (G : StaggeredGrid d) (I : G.CellIdx) :
    G.multiShift 0 I = I := by ext α; simp
@[simp, grind =] lemma StaggeredGrid.multiShift_add (G : StaggeredGrid d) (J₁ J₂ : Fin d → ℤ)
    (I : G.CellIdx) :
    G.multiShift J₁ (G.multiShift J₂ I) = G.multiShift (J₁ + J₂) I := by
  ext α; simp only [StaggeredGrid.multiShift_apply, Pi.add_apply, Int.cast_add]; ring
lemma StaggeredGrid.multiShift_comm (G : StaggeredGrid d) (J₁ J₂ : Fin d → ℤ) (I : G.CellIdx) :
    G.multiShift J₁ (G.multiShift J₂ I) = G.multiShift J₂ (G.multiShift J₁ I) := by
  rw [G.multiShift_add, G.multiShift_add, add_comm]
@[simp, grind =] lemma StaggeredGrid.multiShift_single_eq_shift (G : StaggeredGrid d) (α : Fin d)
    (k : ℤ) (I : G.CellIdx) : G.multiShift (Pi.single α k) I = G.shift α k I := by
  ext β; by_cases hβα : β = α
  · subst hβα; simp
  · simp [hβα]
lemma StaggeredGrid.multiShift_single_one_eq_shiftPos (G : StaggeredGrid d) (α : Fin d)
    (I : G.CellIdx) : G.multiShift (Pi.single α 1) I = G.shiftPos α I := by
  rw [G.multiShift_single_eq_shift, G.shiftPos_def]
lemma StaggeredGrid.multiShift_single_neg_one_eq_shiftNeg (G : StaggeredGrid d) (α : Fin d)
    (I : G.CellIdx) : G.multiShift (Pi.single α (-1)) I = G.shiftNeg α I := by
  rw [G.multiShift_single_eq_shift, G.shiftNeg_def]
private lemma single_one_mem_stencilOffsets {r : ℕ} (hr : 1 ≤ r) (α : Fin d) :
    (Pi.single α (1 : ℤ) : Fin d → ℤ) ∈ stencilOffsets d r := by
  rw [mem_stencilOffsets]; intro β; by_cases hβα : β = α
  · subst hβα; simp; omega
  · simp [hβα]
private lemma single_neg_one_mem_stencilOffsets {r : ℕ} (hr : 1 ≤ r) (α : Fin d) :
    (Pi.single α (-1 : ℤ) : Fin d → ℤ) ∈ stencilOffsets d r := by
  rw [mem_stencilOffsets]; intro β; by_cases hβα : β = α
  · subst hβα; simp; omega
  · simp [hβα]

/-- Staggered-to-collocated linear interpolation `Interpolate_{u → p}` mapping face-staggered
velocities $u^\alpha_{I + h_\alpha}$ to cell centers $I$. -/
def StaggeredGrid.collocate (G : StaggeredGrid d) (u : G.VelocityField) :
    Fin d → G.CellIdx → ℝ := fun α I ↦ (u α (G.shiftNeg α I) + u α I) / 2
lemma StaggeredGrid.collocate_def (G : StaggeredGrid d) (u : G.VelocityField) :
    G.collocate u = fun α I ↦ (u α (G.shiftNeg α I) + u α I) / 2 := rfl
@[simp, grind =] lemma StaggeredGrid.collocate_apply (G : StaggeredGrid d) (u : G.VelocityField)
    (α : Fin d) (I : G.CellIdx) :
    G.collocate u α I = (u α (G.shiftNeg α I) + u α I) / 2 := rfl
@[simp] lemma StaggeredGrid.collocate_const (G : StaggeredGrid d) (c : Fin d → ℝ) :
    G.collocate (fun α _ ↦ c α) = fun α _ ↦ c α := by ext α I; simp
/-- `StaggeredGrid.collocate` commutes with arbitrary periodic multi-axis shifts. -/
theorem StaggeredGrid.collocate_multiShift (G : StaggeredGrid d) (u : G.VelocityField)
    (K : Fin d → ℤ) (α : Fin d) (I : G.CellIdx) :
    G.collocate (fun β J ↦ u β (G.multiShift K J)) α I =
      G.collocate u α (G.multiShift K I) := by
  simp only [StaggeredGrid.collocate_apply]
  rw [← G.multiShift_single_neg_one_eq_shiftNeg α I,
    ← G.multiShift_single_neg_one_eq_shiftNeg α (G.multiShift K I), G.multiShift_comm]

/-- Collocated-to-staggered linear interpolation `Interpolate_{p → u}` mapping cell-centered
fields $q^\alpha_I$ back to staggered $\alpha$-faces $I + h_\alpha$. -/
def StaggeredGrid.decollocate (G : StaggeredGrid d) (q : Fin d → G.CellIdx → ℝ) :
    G.VelocityField :=
  fun α I ↦
    (G.cellWidth α (I α + 1) * q α I + G.cellWidth α (I α) * q α (G.shiftPos α I)) /
      (2 * G.dualWidth α (I α))
lemma StaggeredGrid.decollocate_def (G : StaggeredGrid d) (q : Fin d → G.CellIdx → ℝ) :
    G.decollocate q = fun α I ↦
      (G.cellWidth α (I α + 1) * q α I + G.cellWidth α (I α) * q α (G.shiftPos α I)) /
        (2 * G.dualWidth α (I α)) := rfl
@[simp, grind =] lemma StaggeredGrid.decollocate_apply (G : StaggeredGrid d)
    (q : Fin d → G.CellIdx → ℝ) (α : Fin d) (I : G.CellIdx) :
    G.decollocate q α I =
      (G.cellWidth α (I α + 1) * q α I + G.cellWidth α (I α) * q α (G.shiftPos α I)) /
        (2 * G.dualWidth α (I α)) := rfl
@[simp] lemma StaggeredGrid.decollocate_const (G : StaggeredGrid d) (c : Fin d → ℝ) :
    G.decollocate (fun α _ ↦ c α) = fun α _ ↦ c α := by
  ext α I; rw [G.decollocate_apply, G.dualWidth_def]
  have hw0 := G.cellWidth_pos α (I α); have hw1 := G.cellWidth_pos α (I α + 1)
  have hsum : G.cellWidth α (I α) + G.cellWidth α (I α + 1) ≠ 0 := by linarith
  field_simp [hsum]; ring
/-- On any uniform staggered Cartesian grid, `decollocate` reduces to $\frac{1}{2}(q^\alpha_I +
q^\alpha_{I + 2 h_\alpha})$. -/
theorem uniform_decollocate_apply (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α)
    (q : Fin d → (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx → ℝ)
    (α : Fin d) (I : (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx) :
    let G := StaggeredGrid.uniform d n hn Δ hΔ
    G.decollocate q α I = (q α I + q α (G.shiftPos α I)) / 2 := by
  intro G
  rw [G.decollocate_apply, StaggeredGrid.uniform_cellWidth, StaggeredGrid.uniform_cellWidth,
    StaggeredGrid.uniform_dualWidth]
  have hΔα : Δ α ≠ 0 := (hΔ α).ne'; field_simp
/-- On any uniform staggered Cartesian grid, `decollocate` commutes with arbitrary periodic
multi-axis shifts. -/
theorem uniform_decollocate_multiShift (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α)
    (q : Fin d → (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx → ℝ) (K : Fin d → ℤ)
    (α : Fin d) (I : (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx) :
    let G := StaggeredGrid.uniform d n hn Δ hΔ
    G.decollocate (fun β J ↦ q β (G.multiShift K J)) α I =
      G.decollocate q α (G.multiShift K I) := by
  intro G; rw [uniform_decollocate_apply, uniform_decollocate_apply]
  rw [← G.multiShift_single_one_eq_shiftPos α I,
    ← G.multiShift_single_one_eq_shiftPos α (G.multiShift K I), G.multiShift_comm]

end StencilAndCollocation

/-! ### Staggered-grid convolutional neural networks -/

section StaggeredCNN

/-- Periodic multi-channel convolutional layer of stencil radius `r` mapping `inChan` cell-centered
channels to `outChan` cell-centered channels on a `d`-dimensional staggered Cartesian grid. -/
@[ext]
structure ConvLayer (d r inChan outChan : ℕ) where
  /-- Convolutional kernel weights $K^n_J$ for output `o`, input `n`, and offset `J`. -/
  kernel : Fin outChan → Fin inChan → (Fin d → ℤ) → ℝ
  /-- Output-channel biases $b_o$ (ignored when `useBias = false`). -/
  bias : Fin outChan → ℝ
  /-- Whether learnable channel biases are included in the affine pre-activation. -/
  useBias : Bool
  /-- Pointwise scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  activation : ℝ → ℝ

/-- Evaluate a periodic convolutional layer `L` on cell-centered input channels `u`. -/
def ConvLayer.eval {d r inChan outChan : ℕ} (L : ConvLayer d r inChan outChan)
    (G : StaggeredGrid d) (u : Fin inChan → G.CellIdx → ℝ) : Fin outChan → G.CellIdx → ℝ :=
  fun o I ↦
    L.activation ((if L.useBias then L.bias o else 0) +
      ∑ n : Fin inChan, ∑ J ∈ stencilOffsets d r, L.kernel o n J * u n (G.multiShift J I))
@[simp, grind =] lemma ConvLayer.eval_apply {d r inChan outChan : ℕ}
    (L : ConvLayer d r inChan outChan) (G : StaggeredGrid d)
    (u : Fin inChan → G.CellIdx → ℝ) (o : Fin outChan) (I : G.CellIdx) :
    L.eval G u o I =
      L.activation ((if L.useBias then L.bias o else 0) +
        ∑ n : Fin inChan, ∑ J ∈ stencilOffsets d r, L.kernel o n J * u n (G.multiShift J I)) :=
  rfl
/-- Number of learnable parameters `(2 * r + 1)^d * inChan * outChan + (if useBias then outChan
else 0)` of a periodic convolutional layer. -/
def ConvLayer.paramCount (d r inChan outChan : ℕ) (useBias : Bool) : ℕ :=
  (2 * r + 1) ^ d * inChan * outChan + (if useBias then outChan else 0)
/-- Exact periodic translation equivariance of `ConvLayer.eval` under `G.multiShift K`. -/
theorem ConvLayer.eval_multiShift {d r inChan outChan : ℕ}
    (L : ConvLayer d r inChan outChan) (G : StaggeredGrid d)
    (u : Fin inChan → G.CellIdx → ℝ) (K : Fin d → ℤ) (o : Fin outChan) (I : G.CellIdx) :
    L.eval G (fun n J ↦ u n (G.multiShift K J)) o I = L.eval G u o (G.multiShift K I) := by
  simp only [ConvLayer.eval_apply]; congr 2
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [G.multiShift_comm K J I]

/-- Sequential composition chain of compatible periodic convolutional layers on a `d`-dimensional
grid mapping `inChan` cell-centered channels to `outChan` cell-centered channels. -/
inductive ConvChain (d : ℕ) : ℕ → ℕ → Type where
  /-- Empty identity chain on `c` channels. -/
  | nil (c : ℕ) : ConvChain d c c
  /-- Prepend a convolutional layer `head : ConvLayer d r inChan midChan` before `tail`. -/
  | cons {r inChan midChan outChan : ℕ} (head : ConvLayer d r inChan midChan)
      (tail : ConvChain d midChan outChan) : ConvChain d inChan outChan

/-- Forward evaluation of a convolutional layer chain on cell-centered input channels `u`. -/
def ConvChain.eval {d inChan outChan : ℕ} (C : ConvChain d inChan outChan)
    (G : StaggeredGrid d) (u : Fin inChan → G.CellIdx → ℝ) : Fin outChan → G.CellIdx → ℝ :=
  match C with
  | .nil _ => u
  | .cons head tail => tail.eval G (head.eval G u)
@[simp, grind =] lemma ConvChain.eval_nil {d c : ℕ} (G : StaggeredGrid d)
    (u : Fin c → G.CellIdx → ℝ) : (ConvChain.nil c : ConvChain d c c).eval G u = u := rfl
@[simp, grind =] lemma ConvChain.eval_cons {d r inChan midChan outChan : ℕ}
    (head : ConvLayer d r inChan midChan) (tail : ConvChain d midChan outChan)
    (G : StaggeredGrid d) (u : Fin inChan → G.CellIdx → ℝ) :
    (ConvChain.cons head tail).eval G u = tail.eval G (head.eval G u) := rfl
/-- Total number of learnable parameters summed over all layers in a convolutional chain. -/
def ConvChain.paramCount {d inChan outChan : ℕ} (C : ConvChain d inChan outChan) : ℕ :=
  match C with
  | .nil _ => 0
  | .cons (r := r) (inChan := i) (midChan := m) head tail =>
      ConvLayer.paramCount d r i m head.useBias + tail.paramCount
@[simp] lemma ConvChain.paramCount_nil {d c : ℕ} :
    (ConvChain.nil c : ConvChain d c c).paramCount = 0 := rfl
@[simp] lemma ConvChain.paramCount_cons {d r inChan midChan outChan : ℕ}
    (head : ConvLayer d r inChan midChan) (tail : ConvChain d midChan outChan) :
    (ConvChain.cons head tail).paramCount =
      ConvLayer.paramCount d r inChan midChan head.useBias + tail.paramCount := rfl
/-- Number of convolutional layers in a `ConvChain`. -/
def ConvChain.depth {d inChan outChan : ℕ} : ConvChain d inChan outChan → ℕ
  | .nil _ => 0
  | .cons _ tail => 1 + tail.depth
/-- Sum of kernel radii along a `ConvChain`. -/
def ConvChain.convRadius {d inChan outChan : ℕ} : ConvChain d inChan outChan → ℕ
  | .nil _ => 0
  | .cons (r := r) _ tail => r + tail.convRadius
@[simp] lemma ConvChain.convRadius_nil {d c : ℕ} :
    (ConvChain.nil c : ConvChain d c c).convRadius = 0 := rfl
@[simp] lemma ConvChain.convRadius_cons {d r inChan midChan outChan : ℕ}
    (head : ConvLayer d r inChan midChan) (tail : ConvChain d midChan outChan) :
    (ConvChain.cons head tail).convRadius = r + tail.convRadius := rfl
/-- Exact periodic translation equivariance of `ConvChain.eval` under multi-axis shifts. -/
theorem ConvChain.eval_multiShift {d inChan outChan : ℕ} (C : ConvChain d inChan outChan)
    (G : StaggeredGrid d) (u : Fin inChan → G.CellIdx → ℝ) (K : Fin d → ℤ)
    (o : Fin outChan) (I : G.CellIdx) :
    C.eval G (fun n J ↦ u n (G.multiShift K J)) o I = C.eval G u o (G.multiShift K I) := by
  induction C with
  | nil c => rfl
  | cons head tail ih =>
      simp only [ConvChain.eval_cons]
      have hhead : head.eval G (fun n J ↦ u n (G.multiShift K J)) =
          fun m J ↦ head.eval G u m (G.multiShift K J) := by
        ext m J; exact head.eval_multiShift G u K m J
      rw [hhead, ih (head.eval G u)]

/-- Staggered-grid convolutional neural network closure
$m_{\mathrm{CNN}} = \mathrm{decollocate} \circ \mathrm{conv}_L \circ \cdots \circ
\mathrm{conv}_1 \circ \mathrm{collocate}$. -/
@[ext]
structure StaggeredConvNet (d : ℕ) where
  /-- Inner sequence of periodic cell-centered convolutional layers (`d → d`). -/
  chain : ConvChain d d d
/-- Evaluate a staggered-grid CNN closure on a staggered velocity field `u`. -/
def StaggeredConvNet.eval {d : ℕ} (net : StaggeredConvNet d) (G : StaggeredGrid d)
    (u : G.VelocityField) : G.VelocityField := G.decollocate (net.chain.eval G (G.collocate u))
lemma StaggeredConvNet.eval_def {d : ℕ} (net : StaggeredConvNet d) (G : StaggeredGrid d)
    (u : G.VelocityField) : net.eval G u = G.decollocate (net.chain.eval G (G.collocate u)) := rfl
/-- Total learnable parameter count of a staggered-grid CNN closure. -/
def StaggeredConvNet.paramCount {d : ℕ} (net : StaggeredConvNet d) : ℕ := net.chain.paramCount
/-- Number of convolutional layers in a staggered-grid CNN closure. -/
def StaggeredConvNet.depth {d : ℕ} (net : StaggeredConvNet d) : ℕ := net.chain.depth
/-- Sum of convolutional kernel radii in a staggered-grid CNN closure. -/
def StaggeredConvNet.convRadius {d : ℕ} (net : StaggeredConvNet d) : ℕ := net.chain.convRadius

/-- Periodic translation equivariance of `StaggeredConvNet.eval` on any uniform staggered grid. -/
theorem StaggeredConvNet.uniform_eval_multiShift {d : ℕ} (net : StaggeredConvNet d)
    (n : Fin d → ℕ) (hn : ∀ α, 0 < n α) (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α)
    (u : (StaggeredGrid.uniform d n hn Δ hΔ).VelocityField) (K : Fin d → ℤ)
    (α : Fin d) (I : (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx) :
    let G := StaggeredGrid.uniform d n hn Δ hΔ
    net.eval G (fun β J ↦ u β (G.multiShift K J)) α I = net.eval G u α (G.multiShift K I) := by
  intro G; rw [StaggeredConvNet.eval_def, StaggeredConvNet.eval_def]
  have hcol : G.collocate (fun β J ↦ u β (G.multiShift K J)) =
      fun β J ↦ G.collocate u β (G.multiShift K J) := by
    ext β J; exact G.collocate_multiShift u K β J
  have hchain : net.chain.eval G (G.collocate (fun β J ↦ u β (G.multiShift K J))) =
      fun β J ↦ net.chain.eval G (G.collocate u) β (G.multiShift K J) := by
    rw [hcol]; ext β J; exact net.chain.eval_multiShift G (G.collocate u) K β J
  rw [hchain]
  exact uniform_decollocate_multiShift n hn Δ hΔ (net.chain.eval G (G.collocate u)) K α I

/-- Concrete five-layer CNN closure architecture matching Table 4 of `arXiv:2403.18088`. -/
def table4ConvNet (d hiddenChan : ℕ)
    (k₁ : Fin hiddenChan → Fin d → (Fin d → ℤ) → ℝ) (b₁ : Fin hiddenChan → ℝ)
    (k₂ k₃ k₄ : Fin hiddenChan → Fin hiddenChan → (Fin d → ℤ) → ℝ)
    (b₂ b₃ b₄ : Fin hiddenChan → ℝ) (k₅ : Fin d → Fin hiddenChan → (Fin d → ℤ) → ℝ) :
    StaggeredConvNet d where
  chain :=
    .cons (r := 2) { kernel := k₁, bias := b₁, useBias := true, activation := Real.tanh } <|
    .cons (r := 2) { kernel := k₂, bias := b₂, useBias := true, activation := Real.tanh } <|
    .cons (r := 2) { kernel := k₃, bias := b₃, useBias := true, activation := Real.tanh } <|
    .cons (r := 2) { kernel := k₄, bias := b₄, useBias := true, activation := Real.tanh } <|
    .cons (r := 2) { kernel := k₅, bias := 0, useBias := false, activation := id } <|
    .nil d

/-- Table 4 layer-by-layer and total parameter counts in 2D (`1224 + 3 * 14424 + 1200 = 45696`). -/
theorem table4ConvNet_paramCount_2d
    (k₁ : Fin 24 → Fin 2 → (Fin 2 → ℤ) → ℝ) (b₁ : Fin 24 → ℝ)
    (k₂ k₃ k₄ : Fin 24 → Fin 24 → (Fin 2 → ℤ) → ℝ) (b₂ b₃ b₄ : Fin 24 → ℝ)
    (k₅ : Fin 2 → Fin 24 → (Fin 2 → ℤ) → ℝ) :
    ConvLayer.paramCount 2 2 2 24 true = 1224 ∧ ConvLayer.paramCount 2 2 24 24 true = 14424 ∧
    ConvLayer.paramCount 2 2 24 2 false = 1200 ∧
    (table4ConvNet 2 24 k₁ b₁ k₂ k₃ k₄ b₂ b₃ b₄ k₅).paramCount = 45696 := by
  refine ⟨by norm_num [ConvLayer.paramCount], by norm_num [ConvLayer.paramCount],
    by norm_num [ConvLayer.paramCount], ?_⟩
  simp [table4ConvNet, StaggeredConvNet.paramCount]; norm_num [ConvLayer.paramCount]

/-- Exact 3D five-layer parameter count reported for 3D forced turbulence (`234096`). -/
theorem table4ConvNet_paramCount_3d
    (k₁ : Fin 24 → Fin 3 → (Fin 3 → ℤ) → ℝ) (b₁ : Fin 24 → ℝ)
    (k₂ k₃ k₄ : Fin 24 → Fin 24 → (Fin 3 → ℤ) → ℝ) (b₂ b₃ b₄ : Fin 24 → ℝ)
    (k₅ : Fin 3 → Fin 24 → (Fin 3 → ℤ) → ℝ) :
    ConvLayer.paramCount 3 2 3 24 true = 9024 ∧ ConvLayer.paramCount 3 2 24 24 true = 72024 ∧
    ConvLayer.paramCount 3 2 24 3 false = 9000 ∧
    (table4ConvNet 3 24 k₁ b₁ k₂ k₃ k₄ b₂ b₃ b₄ k₅).paramCount = 234096 := by
  refine ⟨by norm_num [ConvLayer.paramCount], by norm_num [ConvLayer.paramCount],
    by norm_num [ConvLayer.paramCount], ?_⟩
  simp [table4ConvNet, StaggeredConvNet.paramCount]; norm_num [ConvLayer.paramCount]

lemma table4ConvNet_depth (d hiddenChan : ℕ)
    (k₁ : Fin hiddenChan → Fin d → (Fin d → ℤ) → ℝ) (b₁ : Fin hiddenChan → ℝ)
    (k₂ k₃ k₄ : Fin hiddenChan → Fin hiddenChan → (Fin d → ℤ) → ℝ)
    (b₂ b₃ b₄ : Fin hiddenChan → ℝ) (k₅ : Fin d → Fin hiddenChan → (Fin d → ℤ) → ℝ) :
    (table4ConvNet d hiddenChan k₁ b₁ k₂ k₃ k₄ b₂ b₃ b₄ k₅).depth = 5 := by
  simp [table4ConvNet, StaggeredConvNet.depth, ConvChain.depth]
lemma table4ConvNet_convRadius (d hiddenChan : ℕ)
    (k₁ : Fin hiddenChan → Fin d → (Fin d → ℤ) → ℝ) (b₁ : Fin hiddenChan → ℝ)
    (k₂ k₃ k₄ : Fin hiddenChan → Fin hiddenChan → (Fin d → ℤ) → ℝ)
    (b₂ b₃ b₄ : Fin hiddenChan → ℝ) (k₅ : Fin d → Fin hiddenChan → (Fin d → ℤ) → ℝ) :
    (table4ConvNet d hiddenChan k₁ b₁ k₂ k₃ k₄ b₂ b₃ b₄ k₅).convRadius = 10 := by
  simp [table4ConvNet, StaggeredConvNet.convRadius]

/-- Spatial locality predicate: `f` depends only on input values within stencil radius `R`. -/
def DependsWithinRadius {d c₁ c₂ : ℕ} (G : StaggeredGrid d) (R : ℕ)
    (f : (Fin c₁ → G.CellIdx → ℝ) → (Fin c₂ → G.CellIdx → ℝ)) : Prop :=
  ∀ (u₁ u₂ : Fin c₁ → G.CellIdx → ℝ) (I : G.CellIdx),
    (∀ (n : Fin c₁) (J : Fin d → ℤ), J ∈ stencilOffsets d R →
      u₁ n (G.multiShift J I) = u₂ n (G.multiShift J I)) →
    ∀ o : Fin c₂, f u₁ o I = f u₂ o I
lemma dependsWithinRadius_mono {d c₁ c₂ : ℕ} {G : StaggeredGrid d} {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) {f : (Fin c₁ → G.CellIdx → ℝ) → (Fin c₂ → G.CellIdx → ℝ)}
    (hf : DependsWithinRadius G R₁ f) : DependsWithinRadius G R₂ f :=
  fun u₁ u₂ I hagree o ↦ hf u₁ u₂ I (fun n J hJ ↦ hagree n J (stencilOffsets_mono hR hJ)) o
/-- Receptive-field radius additivity under operator composition. -/
theorem dependsWithinRadius_comp {d c₁ c₂ c₃ : ℕ} {G : StaggeredGrid d} {R₁ R₂ : ℕ}
    {f₁ : (Fin c₁ → G.CellIdx → ℝ) → (Fin c₂ → G.CellIdx → ℝ)}
    {f₂ : (Fin c₂ → G.CellIdx → ℝ) → (Fin c₃ → G.CellIdx → ℝ)}
    (hf₁ : DependsWithinRadius G R₁ f₁) (hf₂ : DependsWithinRadius G R₂ f₂) :
    DependsWithinRadius G (R₁ + R₂) (fun u ↦ f₂ (f₁ u)) := by
  intro u₁ u₂ I hagree o
  refine hf₂ (f₁ u₁) (f₁ u₂) I (fun m J₂ hJ₂ ↦ ?_) o
  refine hf₁ u₁ u₂ (G.multiShift J₂ I) (fun n J₁ hJ₁ ↦ ?_) m
  rw [G.multiShift_add]
  exact hagree n (J₁ + J₂) (stencilOffsets_add_subset d R₁ R₂ (Finset.mem_image₂_of_mem hJ₁ hJ₂))
/-- A single convolutional layer of radius `r` depends only on input values within radius `r`. -/
theorem dependsWithinRadius_convLayer {d r inChan outChan : ℕ}
    (L : ConvLayer d r inChan outChan) (G : StaggeredGrid d) :
    DependsWithinRadius G r (L.eval G) := by
  intro u₁ u₂ I hagree o; simp only [ConvLayer.eval_apply]; congr 2
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun J hJ ↦ ?_; rw [hagree n J hJ]

/-- A convolutional chain depends only on input values within its total radius `C.convRadius`. -/
theorem dependsWithinRadius_convChain {d inChan outChan : ℕ}
    (C : ConvChain d inChan outChan) (G : StaggeredGrid d) :
    DependsWithinRadius G C.convRadius (C.eval G) := by
  induction C with
  | nil c => intro u₁ u₂ I hagree o; simpa using hagree o 0 (zero_mem_stencilOffsets d 0)
  | cons head tail ih =>
      exact dependsWithinRadius_comp (f₁ := head.eval G) (f₂ := tail.eval G)
        (dependsWithinRadius_convLayer head G) ih

/-- Every convolutional layer in a `ConvChain` has stencil radius `r`. -/
def ConvChain.HasLayerRadius {d : ℕ} (r : ℕ) :
    ∀ {inChan outChan : ℕ}, ConvChain d inChan outChan → Prop
  | _, _, .nil _ => True
  | _, _, .cons (r := r') _ tail => r' = r ∧ tail.HasLayerRadius r
lemma ConvChain.convRadius_eq_depth_mul {d r inChan outChan : ℕ}
    {C : ConvChain d inChan outChan} (h : C.HasLayerRadius r) : C.convRadius = C.depth * r := by
  induction C with
  | nil c => simp [ConvChain.depth]
  | cons head tail ih =>
      rcases h with ⟨rfl, htail⟩; rw [ConvChain.convRadius_cons, ConvChain.depth, ih htail]; ring
/-- If every layer in a `ConvChain` has kernel radius `r`, then the chain depends only on
stencil radius `C.depth * r`. -/
theorem dependsWithinRadius_convChain_constRadius {d r inChan outChan : ℕ}
    {C : ConvChain d inChan outChan} (h : C.HasLayerRadius r) (G : StaggeredGrid d) :
    DependsWithinRadius G (C.depth * r) (C.eval G) := by
  rw [← ConvChain.convRadius_eq_depth_mul h]; exact dependsWithinRadius_convChain C G
/-- `StaggeredGrid.collocate` depends only on input values within stencil radius `1`. -/
theorem dependsWithinRadius_collocate {d : ℕ} (G : StaggeredGrid d) :
    DependsWithinRadius G 1 G.collocate := by
  intro u₁ u₂ I hagree α; simp only [StaggeredGrid.collocate_apply]
  have h0 := hagree α 0 (zero_mem_stencilOffsets d 1)
  have hm := hagree α (Pi.single α (-1)) (single_neg_one_mem_stencilOffsets le_rfl α)
  rw [G.multiShift_zero] at h0; rw [G.multiShift_single_neg_one_eq_shiftNeg] at hm; rw [h0, hm]
/-- `StaggeredGrid.decollocate` depends only on input values within stencil radius `1`. -/
theorem dependsWithinRadius_decollocate {d : ℕ} (G : StaggeredGrid d) :
    DependsWithinRadius G 1 G.decollocate := by
  intro q₁ q₂ I hagree α; simp only [StaggeredGrid.decollocate_apply]
  have h0 := hagree α 0 (zero_mem_stencilOffsets d 1)
  have hp := hagree α (Pi.single α 1) (single_one_mem_stencilOffsets le_rfl α)
  rw [G.multiShift_zero] at h0; rw [G.multiShift_single_one_eq_shiftPos] at hp; rw [h0, hp]
/-- Receptive-field radius bound for `StaggeredConvNet.eval`: composition with `collocate` and
`decollocate` yields radius `net.convRadius + 1`. -/
theorem dependsWithinRadius_staggeredConvNet {d : ℕ} (net : StaggeredConvNet d)
    (G : StaggeredGrid d) : DependsWithinRadius G (net.convRadius + 1) (net.eval G) := by
  intro u₁ u₂ I hagree α; rw [StaggeredConvNet.eval_def, StaggeredConvNet.eval_def]
  simp only [StaggeredGrid.decollocate_apply]
  have hpt : ∀ (J₂ : Fin d → ℤ), J₂ = 0 ∨ J₂ = Pi.single α 1 →
      net.chain.eval G (G.collocate u₁) α (G.multiShift J₂ I) =
        net.chain.eval G (G.collocate u₂) α (G.multiShift J₂ I) := by
    intro J₂ hJ₂
    refine dependsWithinRadius_convChain net.chain G (G.collocate u₁) (G.collocate u₂)
      (G.multiShift J₂ I) (fun β J_c hJc ↦ ?_) α
    simp only [StaggeredGrid.collocate_apply]
    have hshift : ∀ (J₁ : Fin d → ℤ), (J₁ = 0 ∨ J₁ = Pi.single β (-1)) →
        u₁ β (G.multiShift J₁ (G.multiShift J_c (G.multiShift J₂ I))) =
          u₂ β (G.multiShift J₁ (G.multiShift J_c (G.multiShift J₂ I))) := by
      intro J₁ hJ₁; rw [G.multiShift_add, G.multiShift_add]
      have hsum1 : J₁ + J₂ ∈ stencilOffsets d 1 := by
        rw [mem_stencilOffsets]; intro γ
        rcases hJ₁ with rfl | rfl <;> rcases hJ₂ with rfl | rfl <;>
          simp [Pi.single_apply] <;> split_ifs <;> omega
      have hsum : J₁ + (J_c + J₂) ∈ stencilOffsets d (net.convRadius + 1) := by
        rw [show J₁ + (J_c + J₂) = J_c + (J₁ + J₂) by abel]
        exact add_mem_stencilOffsets hJc hsum1
      rw [add_assoc]; exact hagree β (J₁ + (J_c + J₂)) hsum
    have hA := hshift 0 (Or.inl rfl); have hB := hshift (Pi.single β (-1)) (Or.inr rfl)
    rw [G.multiShift_zero] at hA; rw [G.multiShift_single_neg_one_eq_shiftNeg] at hB; rw [hA, hB]
  have h0 := hpt 0 (Or.inl rfl); have hp := hpt (Pi.single α 1) (Or.inr rfl)
  rw [G.multiShift_zero] at h0; rw [G.multiShift_single_one_eq_shiftPos] at hp; rw [h0, hp]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))

private lemma convLayer_point_eval {r inChan outChan : ℕ} [NeZero inChan]
    (G : StaggeredGrid 2) (o₀ : Fin outChan) (useBias : Bool) (σ : ℝ → ℝ) (hσ0 : σ 0 = 0)
    (q : Fin inChan → G.CellIdx → ℝ) (a : ℝ)
    (hq0 : ∀ I : G.CellIdx, q 0 I = if I 1 = 0 then a else 0) :
    let L : ConvLayer 2 r inChan outChan :=
      { kernel := fun o n J ↦ if o = o₀ ∧ n = 0 ∧ J = 0 then 1 else 0
        bias := 0, useBias := useBias, activation := σ }
    ∀ (o : Fin outChan) (I : G.CellIdx), L.eval G q o I = if o = o₀ ∧ I 1 = 0 then σ a else 0 := by
  intro L o I; rw [ConvLayer.eval_apply]
  have hb : (if L.useBias then L.bias o else 0) = 0 := by simp [L]
  rw [hb, zero_add]
  by_cases ho : o = o₀
  · subst ho
    have hsum_n : (∑ n : Fin inChan, ∑ J ∈ stencilOffsets 2 r,
        L.kernel o n J * q n (G.multiShift J I)) = q 0 I := by
      rw [Finset.sum_eq_single (0 : Fin inChan)]
      · rw [Finset.sum_eq_single (0 : Fin 2 → ℤ)]
        · simp [L]
        · intro J _ hJ0; simp [L, hJ0]
        · intro hmem; exact absurd (zero_mem_stencilOffsets 2 r) hmem
      · intro n _ hn0; simp [L, hn0]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    rw [hsum_n, hq0 I]; change σ (if I 1 = 0 then a else 0) = _
    by_cases hI1 : I 1 = 0
    · simp [hI1]
    · simp [hI1, hσ0]
  · change σ (∑ n : Fin inChan, ∑ J ∈ stencilOffsets 2 r,
      L.kernel o n J * q n (G.multiShift J I)) = _
    have hz : (∑ n : Fin inChan, ∑ J ∈ stencilOffsets 2 r,
        L.kernel o n J * q n (G.multiShift J I)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [L, ho]
    rw [hz, hσ0]; simp [ho]

/-- Non-divergence-freeness of staggered-grid CNN closures: on any $4 \times 4$ uniform 2D
staggered grid, there exist a five-layer `table4ConvNet` CNN closure `net` and a discretely
divergence-free velocity field `u` (`G.divOp u = 0`) such that `G.divOp (net.eval G u) ≠ 0`. -/
theorem exists_divOp_staggeredConvNet_ne_zero_uniform {h : ℝ} (hh : 0 < h) :
    let G := StaggeredGrid.uniform 2 (fun _ ↦ 4) (fun _ ↦ by decide) (fun _ ↦ h) (fun _ ↦ hh)
    ∃ (net : StaggeredConvNet 2) (u : G.VelocityField),
      G.divOp u = 0 ∧ G.divOp (net.eval G u) ≠ 0 := by
  change ∃ (net : StaggeredConvNet 2) (u : (grid4 hh).VelocityField),
    (grid4 hh).divOp u = 0 ∧ (grid4 hh).divOp (net.eval (grid4 hh) u) ≠ 0
  let k₁ : Fin 24 → Fin 2 → (Fin 2 → ℤ) → ℝ := fun o n J ↦ if o = 0 ∧ n = 0 ∧ J = 0 then 1 else 0
  let k₂ : Fin 24 → Fin 24 → (Fin 2 → ℤ) → ℝ := fun o n J ↦ if o = 0 ∧ n = 0 ∧ J = 0 then 1 else 0
  let k₅ : Fin 2 → Fin 24 → (Fin 2 → ℤ) → ℝ := fun o n J ↦ if o = 1 ∧ n = 0 ∧ J = 0 then 1 else 0
  let net := table4ConvNet 2 24 k₁ 0 k₂ k₂ k₂ 0 0 0 k₅
  let u : (grid4 hh).VelocityField := fun α I ↦ if α = 0 ∧ I 1 = 0 then 1 else 0
  refine ⟨net, u, ?_, ?_⟩
  · ext I; rw [StaggeredGrid.divOp_apply, Fin.sum_univ_two]
    have h01 : (grid4 hh).shiftNeg 0 I 1 = I 1 := (grid4 hh).shiftNeg_apply_of_ne (by decide) I
    simp only [u, h01, Pi.zero_apply, sub_self, zero_div, show (1 : Fin 2) ≠ 0 by decide,
      false_and, ite_false, add_zero]
  · have hq0 : ∀ I : (grid4 hh).CellIdx, (grid4 hh).collocate u 0 I =
        if I 1 = 0 then 1 else 0 := fun I ↦ by
      rw [StaggeredGrid.collocate_apply]
      have h01 : (grid4 hh).shiftNeg 0 I 1 = I 1 := (grid4 hh).shiftNeg_apply_of_ne (by decide) I
      simp only [u, h01, true_and]; split_ifs <;> norm_num
    let L₁ : ConvLayer 2 2 2 24 :=
      { kernel := k₁, bias := 0, useBias := true, activation := Real.tanh }
    let L₂ : ConvLayer 2 2 24 24 :=
      { kernel := k₂, bias := 0, useBias := true, activation := Real.tanh }
    let L₅ : ConvLayer 2 2 24 2 :=
      { kernel := k₅, bias := 0, useBias := false, activation := id }
    let q₁ := L₁.eval (grid4 hh) ((grid4 hh).collocate u); let q₂ := L₂.eval (grid4 hh) q₁
    let q₃ := L₂.eval (grid4 hh) q₂; let q₄ := L₂.eval (grid4 hh) q₃
    let c₁ := Real.tanh 1; let c₂ := Real.tanh c₁
    let c₃ := Real.tanh c₂; let c₄ := Real.tanh c₃
    have hc4_pos : 0 < c₄ :=
      tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos zero_lt_one)))
    have hq1 : ∀ I : (grid4 hh).CellIdx, q₁ 0 I = if I 1 = 0 then c₁ else 0 := fun I ↦ by
      simpa only [q₁, L₁, c₁, true_and] using
        convLayer_point_eval (grid4 hh) (0 : Fin 24) true Real.tanh Real.tanh_zero
          ((grid4 hh).collocate u) 1 hq0 0 I
    have hq2 : ∀ I : (grid4 hh).CellIdx, q₂ 0 I = if I 1 = 0 then c₂ else 0 := fun I ↦ by
      simpa only [q₂, L₂, c₂, true_and] using
        convLayer_point_eval (grid4 hh) (0 : Fin 24) true Real.tanh Real.tanh_zero q₁ c₁ hq1 0 I
    have hq3 : ∀ I : (grid4 hh).CellIdx, q₃ 0 I = if I 1 = 0 then c₃ else 0 := fun I ↦ by
      simpa only [q₃, L₂, c₃, true_and] using
        convLayer_point_eval (grid4 hh) (0 : Fin 24) true Real.tanh Real.tanh_zero q₂ c₂ hq2 0 I
    have hq4 : ∀ I : (grid4 hh).CellIdx, q₄ 0 I = if I 1 = 0 then c₄ else 0 := fun I ↦ by
      simpa only [q₄, L₂, c₄, true_and] using
        convLayer_point_eval (grid4 hh) (0 : Fin 24) true Real.tanh Real.tanh_zero q₃ c₃ hq3 0 I
    have hL5 : ∀ (o : Fin 2) (I : (grid4 hh).CellIdx),
        net.chain.eval (grid4 hh) ((grid4 hh).collocate u) o I =
          if o = 1 ∧ I 1 = 0 then c₄ else 0 := fun o I ↦ by
      change L₅.eval (grid4 hh) q₄ o I = _
      exact convLayer_point_eval (grid4 hh) (1 : Fin 2) false id rfl q₄ c₄ hq4 o I
    let I₀ : (grid4 hh).CellIdx := fun α ↦ if α = 0 then 0 else 1
    intro hdiv0
    have hpt : (grid4 hh).divOp (net.eval (grid4 hh) u) I₀ = 0 := by rw [hdiv0]; rfl
    have hw0 : (grid4 hh).cellWidth 0 (I₀ 0) = h := StaggeredGrid.uniform_cellWidth _ _ _ _ _ 0 _
    have hw1 : (grid4 hh).cellWidth 1 (I₀ 1) = h := StaggeredGrid.uniform_cellWidth _ _ _ _ _ 1 _
    rw [StaggeredGrid.divOp_apply, Fin.sum_univ_two, hw0, hw1] at hpt
    have hm0a : net.eval (grid4 hh) u 0 I₀ = 0 := by
      rw [StaggeredConvNet.eval_def, uniform_decollocate_apply]; simp [hL5]
    have hm0b : net.eval (grid4 hh) u 0 ((grid4 hh).shiftNeg 0 I₀) = 0 := by
      rw [StaggeredConvNet.eval_def, uniform_decollocate_apply]; simp [hL5]
    have hm1a : net.eval (grid4 hh) u 1 I₀ = 0 := by
      rw [StaggeredConvNet.eval_def, uniform_decollocate_apply, hL5, hL5]
      have hI1 : I₀ 1 = 1 := rfl
      have hIp1 : (grid4 hh).shiftPos 1 I₀ 1 = 2 := by
        rw [StaggeredGrid.shiftPos_apply_self, hI1]; change (1 + 1 : ZMod 4) = 2; decide
      rw [hI1, hIp1]
      change ((if (1 : Fin 2) = 1 ∧ (1 : ZMod 4) = 0 then c₄ else 0) +
        if (1 : Fin 2) = 1 ∧ (2 : ZMod 4) = 0 then c₄ else 0) / 2 = 0
      have h10 : (1 : ZMod 4) ≠ 0 := by decide
      have h20 : (2 : ZMod 4) ≠ 0 := by decide
      simp [h10, h20]
    have hm1b : net.eval (grid4 hh) u 1 ((grid4 hh).shiftNeg 1 I₀) = c₄ / 2 := by
      rw [StaggeredConvNet.eval_def, uniform_decollocate_apply, hL5, hL5]
      have hm1 : (grid4 hh).shiftNeg 1 I₀ 1 = 0 := by
        rw [StaggeredGrid.shiftNeg_apply_self]; change (1 - 1 : ZMod 4) = 0; decide
      have hmp : (grid4 hh).shiftPos 1 ((grid4 hh).shiftNeg 1 I₀) 1 = 1 := by
        rw [StaggeredGrid.shiftPos_shiftNeg]; rfl
      rw [hm1, hmp]
      change ((if (1 : Fin 2) = 1 ∧ (0 : ZMod 4) = 0 then c₄ else 0) +
        if (1 : Fin 2) = 1 ∧ (1 : ZMod 4) = 0 then c₄ else 0) / 2 = c₄ / 2
      have h10 : (1 : ZMod 4) ≠ 0 := by decide
      simp [h10]
    rw [hm0a, hm0b, hm1a, hm1b] at hpt
    have hneg : -(c₄ / 2) / h = 0 := by
      calc -(c₄ / 2) / h = (0 - 0) / h + (0 - c₄ / 2) / h := by ring
      _ = 0 := hpt
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero hc4_pos.ne' two_ne_zero)) hh.ne' hneg

/-- Non-divergence-freeness of staggered-grid CNN closures on `unitUniformGrid2D 4`. -/
theorem exists_divOp_staggeredConvNet_ne_zero :
    let G := unitUniformGrid2D 4 (by decide)
    ∃ (net : StaggeredConvNet 2) (u : G.VelocityField),
      G.divOp u = 0 ∧ G.divOp (net.eval G u) ≠ 0 :=
  exists_divOp_staggeredConvNet_ne_zero_uniform (by norm_num)

end StaggeredCNN

end Papers.arxiv_2403_18088
