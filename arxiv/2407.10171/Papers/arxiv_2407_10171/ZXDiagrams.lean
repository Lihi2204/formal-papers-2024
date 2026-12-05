module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_10171.GraphWidths

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ZX-Calculus Semantics, Diagram Signatures, 2D Layouts, and Theorem 2

This module formalizes Sections 2.1 and 4.1 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`):

1. **ZX-calculus spider semantics (`main.tex:125-182`)**: exact complex linear maps
   (`zSpiderMatrix`, `xSpiderMatrix`, `hadamardTensor`) on `n`-qubit computational basis states
   `Fin n → Bool`, with complete proofs of the identity rules (`main.tex:167-169`), Hadamard
   color-change rules (`main.tex:172-177`), and sequential spider fusion rules (`main.tex:154-160`).
2. **Combinatorial ZX-diagrams and signatures (`main.tex:400-413`)**: `ZXDiagram`, its loopless
   multigraph `signatureMultiGraph`, underlying simple graph `signatureGraph`, merged-boundary
   multigraph `mergedSignatureGraph`, and pathwidth parameters `ZXDiagram.pathwidth` and
   `ZXDiagram.pathDecompWidth`.
3. **2D no-vertical-wire layouts and Theorem 2 (`\label{thm:cutwidth_equivalence}`,
   `main.tex:472-499`)**: `ZXLayout D` models planar layouts where spiders occupy columns
   `1 ≤ x < width`, inputs lie at `0`, outputs lie at `width`, and wires follow arbitrary
   non-vertical piecewise-horizontal polylines. We prove unalignment of vertically aligned spiders
   (`exists_strictOrder_layout_le`), wire straightening (`straighten_maxVerticalCut_le`), and the
   exact equivalence (`cutwidth_equivalence`) with `fixedEndverticesMultiCutwidth` of the merged
   signature multigraph `G'_D`.

## Main definitions

* `Papers.arxiv_2407_10171.zSpiderMatrix`, `Papers.arxiv_2407_10171.xSpiderMatrix`,
  `Papers.arxiv_2407_10171.hadamardTensor`.
* `Papers.arxiv_2407_10171.SpiderColor`, `Papers.arxiv_2407_10171.WireKind`,
  `Papers.arxiv_2407_10171.ZXNode`, `Papers.arxiv_2407_10171.ZXDiagram`.
* `Papers.arxiv_2407_10171.ZXDiagram.signatureMultiGraph`,
  `Papers.arxiv_2407_10171.ZXDiagram.signatureGraph`,
  `Papers.arxiv_2407_10171.ZXDiagram.mergedSignatureGraph`,
  `Papers.arxiv_2407_10171.ZXDiagram.pathwidth`.
* `Papers.arxiv_2407_10171.ZXLayout`, `Papers.arxiv_2407_10171.ZXLayout.maxVerticalCut`.

## Main results

* `Papers.arxiv_2407_10171.zSpiderMatrix_identity`, `xSpiderMatrix_identity`,
  `zSpiderMatrix_fusion`, `xSpiderMatrix_fusion`, `hadamard_colorChange_z`,
  `hadamard_colorChange_x`.
* `Papers.arxiv_2407_10171.cutwidth_equivalence`: Theorem 2 (`main.tex:472-476`).
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### ZX-calculus linear-algebraic semantics (`main.tex:125-182`) -/

section ZXSemantics

/-- Matrix of an `n`-input, `m`-output **Z-spider** with phase `α ∈ ℝ` in the computational basis
`Fin k → Bool`: `|0…0⟩⟨0…0| + e^{iα} |1…1⟩⟨1…1|` (`main.tex:137-139`). -/
noncomputable def zSpiderMatrix (n m : ℕ) (α : ℝ) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    (if y = (fun _ ↦ false) ∧ x = (fun _ ↦ false) then (1 : ℂ) else 0) +
    (if y = (fun _ ↦ true) ∧ x = (fun _ ↦ true) then Complex.exp (Complex.I * α) else 0)

/-- Tensor power `H^{⊗ n}` of the single-qubit Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]`
(`main.tex:141-143`). -/
noncomputable def hadamardTensor (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    ((Real.sqrt 2 : ℂ)⁻¹ ^ n) * ∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1

/-- Matrix of an `n`-input, `m`-output **X-spider** with phase `α ∈ ℝ`, obtained from the Z-spider
by conjugating every wire by Hadamard gates (`main.tex:140-143, 172-177`). -/
noncomputable def xSpiderMatrix (n m : ℕ) (α : ℝ) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  hadamardTensor m * zSpiderMatrix n m α * hadamardTensor n

/-- Unitarity / self-inverse property of `H^{⊗ n}`: `H^{⊗ n} · H^{⊗ n} = I`. -/
theorem hadamardTensor_mul_self (n : ℕ) : hadamardTensor n * hadamardTensor n = 1 := by
  ext y x
  simp only [Matrix.mul_apply, hadamardTensor, Matrix.of_apply, Matrix.one_apply]
  have hfactor : ∀ z : Fin n → Bool,
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ i : Fin n, if y i && z i then (-1 : ℂ) else 1) *
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ i : Fin n, if z i && x i then (-1 : ℂ) else 1) =
      (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) ^ n) *
        ∏ i : Fin n, ((if y i && z i then (-1 : ℂ) else 1) *
          (if z i && x i then (-1 : ℂ) else 1)) := by
    intro z
    rw [Finset.prod_mul_distrib, mul_pow]
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have hsum_prod : (∑ z : Fin n → Bool, ∏ i : Fin n,
        ((if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1))) =
      ∏ i : Fin n, ∑ b : Bool,
        ((if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1)) :=
    (Fintype.prod_sum fun i b ↦
      (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1)).symm
  rw [hsum_prod]
  have hterm : ∀ i : Fin n,
      (∑ b : Bool, ((if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1))) =
        if y i = x i then (2 : ℂ) else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases y i <;> cases x i <;> norm_num
  simp_rw [hterm]
  have hsqrt : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  rw [hsqrt]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
    norm_num
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ x i := Function.ne_iff.mp hyx
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod0 : (∏ i : Fin n, if y i = x i then (2 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0, mul_zero]

/-- **Identity rule for Z-spiders** (`main.tex:167-169`): a 1-to-1 phaseless Z-spider is the
single-qubit identity matrix. -/
theorem zSpiderMatrix_identity : zSpiderMatrix 1 1 0 = 1 := by
  ext y x
  simp only [zSpiderMatrix, Matrix.of_apply, Matrix.one_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  have hy : y = (fun _ ↦ y 0) := funext fun i ↦ congrArg y (Subsingleton.elim i 0)
  have hx : x = (fun _ ↦ x 0) := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
  rw [hy, hx]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp [funext_iff]

/-- **Identity rule for X-spiders** (`main.tex:167-169`): a 1-to-1 phaseless X-spider is the
single-qubit identity matrix. -/
theorem xSpiderMatrix_identity : xSpiderMatrix 1 1 0 = 1 := by
  rw [xSpiderMatrix, zSpiderMatrix_identity, Matrix.mul_one, hadamardTensor_mul_self]

/-- **Hadamard color-change rule (Z to X)** (`main.tex:172-177`). -/
theorem hadamard_colorChange_z (n m : ℕ) (α : ℝ) :
    hadamardTensor m * zSpiderMatrix n m α * hadamardTensor n = xSpiderMatrix n m α := by
  unfold xSpiderMatrix; rfl

/-- **Hadamard color-change rule (X to Z)** (`main.tex:172-177`). -/
theorem hadamard_colorChange_x (n m : ℕ) (α : ℝ) :
    hadamardTensor m * xSpiderMatrix n m α * hadamardTensor n = zSpiderMatrix n m α := by
  rw [xSpiderMatrix, Matrix.mul_assoc, Matrix.mul_assoc, hadamardTensor_mul_self, Matrix.mul_one,
    ← Matrix.mul_assoc, hadamardTensor_mul_self, Matrix.one_mul]

/-- **Spider fusion rule for Z-spiders** (`main.tex:154-160`): composing a Z-spider of phase `α`
and a Z-spider of phase `β` along `k ≥ 1` connecting wires fuses them into a single Z-spider of
phase `α + β`. -/
theorem zSpiderMatrix_fusion {n k m : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    zSpiderMatrix k m β * zSpiderMatrix n k α = zSpiderMatrix n m (α + β) := by
  ext y x
  simp only [Matrix.mul_apply, zSpiderMatrix, Matrix.of_apply]
  have hne : (fun _ : Fin k ↦ false) ≠ (fun _ : Fin k ↦ true) := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; exact Bool.noConfusion this
  have hsum : (∑ z : Fin k → Bool,
      ((if y = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then (1 : ℂ) else 0) +
       (if y = (fun _ ↦ true) ∧ z = (fun _ ↦ true) then Complex.exp (Complex.I * β) else 0)) *
      ((if z = (fun _ ↦ false) ∧ x = (fun _ ↦ false) then (1 : ℂ) else 0) +
       (if z = (fun _ ↦ true) ∧ x = (fun _ ↦ true) then Complex.exp (Complex.I * α) else 0))) =
      (if y = (fun _ ↦ false) ∧ x = (fun _ ↦ false) then (1 : ℂ) else 0) +
      (if y = (fun _ ↦ true) ∧ x = (fun _ ↦ true) then
        Complex.exp (Complex.I * β) * Complex.exp (Complex.I * α) else 0) := by
    have hsplit : ∀ z : Fin k → Bool,
        ((if y = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then (1 : ℂ) else 0) +
         (if y = (fun _ ↦ true) ∧ z = (fun _ ↦ true) then Complex.exp (Complex.I * β) else 0)) *
        ((if z = (fun _ ↦ false) ∧ x = (fun _ ↦ false) then (1 : ℂ) else 0) +
         (if z = (fun _ ↦ true) ∧ x = (fun _ ↦ true) then Complex.exp (Complex.I * α) else 0)) =
        (if z = (fun _ ↦ false) then
          (if y = (fun _ ↦ false) ∧ x = (fun _ ↦ false) then (1 : ℂ) else 0) else 0) +
        (if z = (fun _ ↦ true) then
          (if y = (fun _ ↦ true) ∧ x = (fun _ ↦ true) then
            Complex.exp (Complex.I * β) * Complex.exp (Complex.I * α) else 0) else 0) := by
      intro z
      by_cases hzf : z = (fun _ ↦ false)
      · subst hzf
        simp only [hne, and_false, ↓reduceIte, add_zero, and_true, true_and]
        by_cases hy : y = (fun _ ↦ false) <;> by_cases hx : x = (fun _ ↦ false) <;> simp [hy, hx]
      · by_cases hzt : z = (fun _ ↦ true)
        · subst hzt
          simp only [hne.symm, and_false, ↓reduceIte, zero_add, and_true, true_and]
          by_cases hy : y = (fun _ ↦ true) <;> by_cases hx : x = (fun _ ↦ true) <;> simp [hy, hx]
        · simp [hzf, hzt]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hexp : Complex.exp (Complex.I * β) * Complex.exp (Complex.I * α) =
      Complex.exp (Complex.I * ↑(α + β)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsum, hexp]

/-- **Spider fusion rule for X-spiders** (`main.tex:154-160`): composing an X-spider of phase `α`
and an X-spider of phase `β` along `k ≥ 1` connecting wires fuses them into a single X-spider of
phase `α + β`. -/
theorem xSpiderMatrix_fusion {n k m : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    xSpiderMatrix k m β * xSpiderMatrix n k α = xSpiderMatrix n m (α + β) := by
  unfold xSpiderMatrix
  calc hadamardTensor m * zSpiderMatrix k m β * hadamardTensor k *
        (hadamardTensor k * zSpiderMatrix n k α * hadamardTensor n)
      = hadamardTensor m * zSpiderMatrix k m β * (hadamardTensor k * hadamardTensor k) *
        zSpiderMatrix n k α * hadamardTensor n := by simp [Matrix.mul_assoc]
    _ = hadamardTensor m * (zSpiderMatrix k m β * zSpiderMatrix n k α) * hadamardTensor n := by
        rw [hadamardTensor_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = hadamardTensor m * zSpiderMatrix n m (α + β) * hadamardTensor n := by
        rw [zSpiderMatrix_fusion hk α β]

end ZXSemantics

/-! ### Combinatorial ZX-diagrams and signatures (`main.tex:400-413`) -/

/-- Color of a ZX-diagram spider: green Z-spider or red X-spider (`main.tex:128-136`). -/
inductive SpiderColor where
  /-- Green Z-spider. -/
  | Z
  /-- Red X-spider. -/
  | X
  deriving DecidableEq, Repr

/-- Type of a wire in a ZX-diagram: regular wire or dashed-blue Hadamard wire
(`main.tex:172-182`). -/
inductive WireKind where
  /-- Standard wire. -/
  | regular
  /-- Hadamard (dashed-blue) edge. -/
  | hadamard
  deriving DecidableEq, Repr

/-- Nodes of a finite ZX-diagram: open input boundary ports, internal spiders, and open output
boundary ports (`main.tex:400-413`). -/
inductive ZXNode (nIn nSpiders nOut : ℕ) where
  /-- Input wire boundary node `i ∈ I`. -/
  | input (i : Fin nIn)
  /-- Internal spider node `s`. -/
  | spider (s : Fin nSpiders)
  /-- Output wire boundary node `o ∈ O`. -/
  | output (o : Fin nOut)
  deriving DecidableEq, Repr

instance instFintypeZXNode (nIn nSpiders nOut : ℕ) : Fintype (ZXNode nIn nSpiders nOut) :=
  Fintype.ofEquiv (Fin nIn ⊕ Fin nSpiders ⊕ Fin nOut)
    { toFun := fun
        | Sum.inl i => .input i
        | Sum.inr (Sum.inl s) => .spider s
        | Sum.inr (Sum.inr o) => .output o
      invFun := fun
        | .input i => Sum.inl i
        | .spider s => Sum.inr (Sum.inl s)
        | .output o => Sum.inr (Sum.inr o)
      left_inv := by rintro (i | s | o) <;> rfl
      right_inv := by rintro (i | s | o) <;> rfl }

/-- A finite ZX-diagram `D` with `numIn` open input wires, `numSpiders` colored phase-labeled
spiders, `numOut` open output wires, and `numWires` regular or Hadamard wires (`main.tex:125-186,
400-413`). Each input and output boundary port has degree `1`, and no wire joins two inputs or two
outputs directly. -/
structure ZXDiagram where
  /-- Number of open input wires `|I|`. -/
  numIn : ℕ
  /-- Number of internal spiders. -/
  numSpiders : ℕ
  /-- Number of open output wires `|O|`. -/
  numOut : ℕ
  /-- Number of wires in the diagram. -/
  numWires : ℕ
  /-- Color (`Z` or `X`) of each spider. -/
  color : Fin numSpiders → SpiderColor
  /-- Real phase angle `α ∈ ℝ` of each spider. -/
  phase : Fin numSpiders → ℝ
  /-- Wire kind (`regular` or `hadamard`) of each wire. -/
  wireKind : Fin numWires → WireKind
  /-- First endpoint of each wire. -/
  src : Fin numWires → ZXNode numIn numSpiders numOut
  /-- Second endpoint of each wire. -/
  tgt : Fin numWires → ZXNode numIn numSpiders numOut
  /-- Wires are loopless. -/
  loopless : ∀ e, src e ≠ tgt e
  /-- Every open input port has exactly one incident wire. -/
  input_deg_one : ∀ i : Fin numIn, ∃! e : Fin numWires, src e = .input i ∨ tgt e = .input i
  /-- Every open output port has exactly one incident wire. -/
  output_deg_one : ∀ o : Fin numOut, ∃! e : Fin numWires, src e = .output o ∨ tgt e = .output o
  /-- No wire connects two input ports directly. -/
  no_in_in : ∀ e i₁ i₂, ¬ (src e = .input i₁ ∧ tgt e = .input i₂)
  /-- No wire connects two output ports directly. -/
  no_out_out : ∀ e o₁ o₂, ¬ (src e = .output o₁ ∧ tgt e = .output o₂)

namespace ZXDiagram

/-- The finite vertex type of the signature graph `G_D`. -/
abbrev Node (D : ZXDiagram) : Type := ZXNode D.numIn D.numSpiders D.numOut

/-- Input node set `I ⊆ V(G_D)` (`main.tex:405-406`). -/
def inputNodes (D : ZXDiagram) : Set D.Node := {v | ∃ i, v = .input i}

/-- Membership characterization of `inputNodes`. -/
theorem mem_inputNodes_iff (D : ZXDiagram) (v : D.Node) :
    v ∈ D.inputNodes ↔ ∃ i, v = .input i := Iff.rfl

/-- Output node set `O ⊆ V(G_D)` (`main.tex:406-407`). -/
def outputNodes (D : ZXDiagram) : Set D.Node := {v | ∃ o, v = .output o}

/-- Membership characterization of `outputNodes`. -/
theorem mem_outputNodes_iff (D : ZXDiagram) (v : D.Node) :
    v ∈ D.outputNodes ↔ ∃ o, v = .output o := Iff.rfl

/-- The input and output node sets of a ZX-diagram are disjoint. -/
theorem disjoint_inputNodes_outputNodes (D : ZXDiagram) :
    Disjoint D.inputNodes D.outputNodes := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨o, h⟩
  cases h

/-- Signature multigraph of `D` preserving parallel wire multiplicities (`main.tex:400-413`). -/
def signatureMultiGraph (D : ZXDiagram) : MultiGraph D.Node (Fin D.numWires) where
  src := D.src
  tgt := D.tgt
  loopless := D.loopless

/-- Underlying simple signature graph `G_D` of a ZX-diagram `D` (Definition (ZX-diagram
signature), `main.tex:400-413`). -/
def signatureGraph (D : ZXDiagram) : SimpleGraph D.Node :=
  D.signatureMultiGraph.toSimpleGraph

/-- Adjacency characterization of `signatureGraph`. -/
theorem signatureGraph_adj_iff (D : ZXDiagram) (u v : D.Node) :
    D.signatureGraph.Adj u v ↔
      ∃ e : Fin D.numWires, (D.src e = u ∧ D.tgt e = v) ∨ (D.src e = v ∧ D.tgt e = u) :=
  MultiGraph.toSimpleGraph_adj_iff D.signatureMultiGraph u v

/-- Vertex type of the boundary-merged signature multigraph `G'_D` (`main.tex:473-475`):
`u = inputMerged` merges all of `I`, `w = outputMerged` merges all of `O`, and internal spiders
stay distinct. -/
inductive MergedNode (nSpiders : ℕ) where
  /-- Single vertex `u` obtained by merging all input ports `I`. -/
  | inputMerged
  /-- Internal spider node. -/
  | spider (s : Fin nSpiders)
  /-- Single vertex `w` obtained by merging all output ports `O`. -/
  | outputMerged
  deriving DecidableEq, Repr

instance instFintypeMergedNode (nSpiders : ℕ) : Fintype (MergedNode nSpiders) :=
  Fintype.ofEquiv (Unit ⊕ Fin nSpiders ⊕ Unit)
    { toFun := fun
        | Sum.inl () => .inputMerged
        | Sum.inr (Sum.inl s) => .spider s
        | Sum.inr (Sum.inr ()) => .outputMerged
      invFun := fun
        | .inputMerged => Sum.inl ()
        | .spider s => Sum.inr (Sum.inl s)
        | .outputMerged => Sum.inr (Sum.inr ())
      left_inv := by rintro (⟨⟩ | s | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | s | _) <;> rfl }

/-- Map projecting each node of `D` to its vertex in the merged signature multigraph `G'_D`. -/
def mergeNode {D : ZXDiagram} : D.Node → MergedNode D.numSpiders
  | .input _ => .inputMerged
  | .spider s => .spider s
  | .output _ => .outputMerged

/-- Projection of an input node into `MergedNode`. -/
theorem mergeNode_input (D : ZXDiagram) (i : Fin D.numIn) :
    D.mergeNode (.input i) = .inputMerged := by rfl

/-- Projection of a spider node into `MergedNode`. -/
theorem mergeNode_spider (D : ZXDiagram) (s : Fin D.numSpiders) :
    D.mergeNode (.spider s) = .spider s := by rfl

/-- Projection of an output node into `MergedNode`. -/
theorem mergeNode_output (D : ZXDiagram) (o : Fin D.numOut) :
    D.mergeNode (.output o) = .outputMerged := by rfl

/-- Merged signature multigraph `G'_D` (`main.tex:473-475`), obtained from `G_D` by merging all
input vertices `I` into `u = .inputMerged` and all output vertices `O` into `w = .outputMerged`
while preserving wire multiplicities. -/
def mergedSignatureGraph (D : ZXDiagram) :
    MultiGraph (MergedNode D.numSpiders) (Fin D.numWires) where
  src := fun e ↦ D.mergeNode (D.src e)
  tgt := fun e ↦ D.mergeNode (D.tgt e)
  loopless := by
    intro e heq
    cases hs : D.src e <;> cases ht : D.tgt e
    · exact D.no_in_in e _ _ ⟨hs, ht⟩
    · simp [mergeNode, hs, ht] at heq
    · simp [mergeNode, hs, ht] at heq
    · simp [mergeNode, hs, ht] at heq
    · simp only [mergeNode, hs, ht, MergedNode.spider.injEq] at heq
      exact D.loopless e (by rw [hs, ht, heq])
    · simp [mergeNode, hs, ht] at heq
    · simp [mergeNode, hs, ht] at heq
    · simp [mergeNode, hs, ht] at heq
    · exact D.no_out_out e _ _ ⟨hs, ht⟩

/-- Source endpoint of a wire in `mergedSignatureGraph`. -/
theorem mergedSignatureGraph_src (D : ZXDiagram) (e : Fin D.numWires) :
    D.mergedSignatureGraph.src e = D.mergeNode (D.src e) := by rfl

/-- Target endpoint of a wire in `mergedSignatureGraph`. -/
theorem mergedSignatureGraph_tgt (D : ZXDiagram) (e : Fin D.numWires) :
    D.mergedSignatureGraph.tgt e = D.mergeNode (D.tgt e) := by rfl

/-- The pathwidth `pw(D)` of a ZX-diagram `D`: fixed-endbags pathwidth of `G_D` with fixed first
bag `I` and fixed last bag `O` (`main.tex:608`). -/
noncomputable def pathwidth (D : ZXDiagram) : ℕ :=
  fixedEndbagsPathwidth D.signatureGraph D.inputNodes D.outputNodes

/-- Equational characterization of `ZXDiagram.pathwidth`. -/
theorem pathwidth_eq (D : ZXDiagram) :
    D.pathwidth = fixedEndbagsPathwidth D.signatureGraph D.inputNodes D.outputNodes := by rfl

/-- Symmetric fixed-endbags path-decomposition width `pd(D)` of `D` (`main.tex:588-597`). -/
noncomputable def pathDecompWidth (D : ZXDiagram) : ℕ :=
  fixedEndbagsPathDecompWidth D.signatureGraph D.inputNodes D.outputNodes

/-- Equational characterization of `ZXDiagram.pathDecompWidth`. -/
theorem pathDecompWidth_eq (D : ZXDiagram) :
    D.pathDecompWidth =
      fixedEndbagsPathDecompWidth D.signatureGraph D.inputNodes D.outputNodes := by rfl

/-- Predicate stating that `D` has no wire connecting two spiders of the same color
(`main.tex:612, 632, 775`). -/
def HasNoAdjacentSameColor (D : ZXDiagram) : Prop :=
  ∀ e : Fin D.numWires, ∀ s₁ s₂ : Fin D.numSpiders,
    (D.src e = .spider s₁ ∧ D.tgt e = .spider s₂) ∨
      (D.src e = .spider s₂ ∧ D.tgt e = .spider s₁) →
    D.wireKind e = .regular → D.color s₁ ≠ D.color s₂

/-- Pointwise characterization of `HasNoAdjacentSameColor`. -/
theorem hasNoAdjacentSameColor_iff (D : ZXDiagram) :
    D.HasNoAdjacentSameColor ↔
      ∀ e : Fin D.numWires, ∀ s₁ s₂ : Fin D.numSpiders,
        (D.src e = .spider s₁ ∧ D.tgt e = .spider s₂) ∨
          (D.src e = .spider s₂ ∧ D.tgt e = .spider s₁) →
        D.wireKind e = .regular → D.color s₁ ≠ D.color s₂ :=
  Iff.rfl

end ZXDiagram

/-! ### 2D No-Vertical-Wire Layouts and Theorem 2 (`main.tex:472-499`) -/

/-- Number of segments of a piecewise-horizontal polyline `p = [x₀, …, x_k]` crossing the
vertical cut at half-integer position `c + 1/2`. -/
def segCrossCount : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | x :: y :: rest, c =>
    (if min x y ≤ c ∧ c < max x y then 1 else 0) + segCrossCount (y :: rest) c

/-- Evaluation of `segCrossCount` on a single straight segment `[x, y]`. -/
theorem segCrossCount_pair (x y c : ℕ) :
    segCrossCount [x, y] c = if min x y ≤ c ∧ c < max x y then 1 else 0 := by
  simp [segCrossCount]

/-- Discrete intermediate value theorem for polylines: every polyline from `a` to `b` crosses
every half-integer cut `c + 1/2` strictly between `min a b` and `max a b` at least once. -/
theorem segCrossCount_ge_one_of_between {p : List ℕ} {a b c : ℕ}
    (hhead : p.head? = some a) (hlast : p.getLast? = some b)
    (hlo : min a b ≤ c) (hhi : c < max a b) :
    1 ≤ segCrossCount p c := by
  induction p generalizing a with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; omega
    | cons y rest' =>
      rw [segCrossCount]
      by_cases hxy : min x y ≤ c ∧ c < max x y
      · simp [hxy]
      · have hlast' : (y :: rest').getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hlast
        have hside : (x ≤ c ∧ y ≤ c) ∨ (c < x ∧ c < y) := by omega
        rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hb : c < b := by omega
          have h1 := ih (a := y) rfl hlast' (by omega) (by omega)
          omega
        · have hb : b ≤ c := by omega
          have h1 := ih (a := y) rfl hlast' (by omega) (by omega)
          omega

/-- A genuine 2D no-vertical-wire layout of a ZX-diagram `D` (`main.tex:185-186, 472-499`):
inputs lie at `x = 0`, internal spiders lie at `0 < x < width`, outputs lie at `x = width`, and
every wire follows a non-vertical piecewise-horizontal polyline connecting its endpoints (allowing
arbitrary bends, cups, and caps). -/
structure ZXLayout (D : ZXDiagram) where
  /-- Horizontal width `L ≥ 1` of the diagram grid (`inputs` at `0`, `outputs` at `L`). -/
  width : ℕ
  /-- Output boundary lies strictly right of input boundary (`1 ≤ width`). -/
  width_pos : 1 ≤ width
  /-- Horizontal coordinate of every node. -/
  xCoord : D.Node → ℕ
  /-- All open inputs lie on the left boundary `x = 0`. -/
  input_x : ∀ i, xCoord (.input i) = 0
  /-- All open outputs lie on the right boundary `x = width`. -/
  output_x : ∀ o, xCoord (.output o) = width
  /-- Every internal spider lies strictly right of the inputs. -/
  spider_x_pos : ∀ s, 0 < xCoord (.spider s)
  /-- Every internal spider lies strictly left of the outputs. -/
  spider_x_lt : ∀ s, xCoord (.spider s) < width
  /-- Piecewise-horizontal x-coordinate turning points `[x₀, …, x_k]` of each wire. -/
  wirePath : Fin D.numWires → List ℕ
  /-- Every wire has at least two points (start and end). -/
  wirePath_len : ∀ e, 2 ≤ (wirePath e).length
  /-- Each wire starts at its source node's horizontal coordinate. -/
  wirePath_head : ∀ e, (wirePath e).head? = some (xCoord (D.src e))
  /-- Each wire ends at its target node's horizontal coordinate. -/
  wirePath_last : ∀ e, (wirePath e).getLast? = some (xCoord (D.tgt e))
  /-- All wire turning points stay within `[0, width]`. -/
  wirePath_bounds : ∀ e, ∀ x ∈ wirePath e, x ≤ width
  /-- **No vertical wire** (`main.tex:475`): consecutive polyline vertices have distinct x-coords.
  -/
  no_vertical_wire : ∀ e (k : ℕ) (hk : k + 1 < (wirePath e).length),
    (wirePath e)[k] ≠ (wirePath e)[k + 1]

namespace ZXLayout

variable {D : ZXDiagram}

/-- Total number of wire crossings across the vertical cut at half-integer position `c + 1/2`. -/
def verticalCutCount (L : ZXLayout D) (c : ℕ) : ℕ :=
  ∑ e : Fin D.numWires, segCrossCount (L.wirePath e) c

/-- Sum characterization of `ZXLayout.verticalCutCount`. -/
theorem verticalCutCount_eq_sum (L : ZXLayout D) (c : ℕ) :
    L.verticalCutCount c = ∑ e : Fin D.numWires, segCrossCount (L.wirePath e) c := by rfl

/-- Maximum number of wires in any vertical cut of `L` (`main.tex:475`). -/
def maxVerticalCut (L : ZXLayout D) : ℕ :=
  (Finset.range L.width).sup L.verticalCutCount

theorem verticalCutCount_le_maxVerticalCut (L : ZXLayout D) {c : ℕ} (hc : c < L.width) :
    L.verticalCutCount c ≤ L.maxVerticalCut :=
  Finset.le_sup (f := L.verticalCutCount) (Finset.mem_range.mpr hc)

theorem maxVerticalCut_le_iff (L : ZXLayout D) {k : ℕ} :
    L.maxVerticalCut ≤ k ↔ ∀ c < L.width, L.verticalCutCount c ≤ k := by
  simp [maxVerticalCut, Finset.sup_le_iff]

/-- Every layout `L` whose spiders have strictly distinct x-coordinates can be straightened
(replacing every wire polyline by the straight segment `[x(src e), x(tgt e)]`) without increasing
any vertical cut (`main.tex:497`). -/
def straighten (L : ZXLayout D)
    (hinj : Function.Injective fun s : Fin D.numSpiders ↦ L.xCoord (.spider s)) : ZXLayout D where
  width := L.width
  width_pos := L.width_pos
  xCoord := L.xCoord
  input_x := L.input_x
  output_x := L.output_x
  spider_x_pos := L.spider_x_pos
  spider_x_lt := L.spider_x_lt
  wirePath := fun e ↦ [L.xCoord (D.src e), L.xCoord (D.tgt e)]
  wirePath_len := fun _ ↦ le_rfl
  wirePath_head := fun _ ↦ rfl
  wirePath_last := fun _ ↦ rfl
  wirePath_bounds := fun e x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases hs : D.src e
      · rw [L.input_x]; omega
      · exact (L.spider_x_lt _).le
      · rw [L.output_x]
    · cases ht : D.tgt e
      · rw [L.input_x]; omega
      · exact (L.spider_x_lt _).le
      · rw [L.output_x]
  no_vertical_wire := fun e k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    intro heq
    cases hs : D.src e <;> cases ht : D.tgt e
    · exact D.no_in_in e _ _ ⟨hs, ht⟩
    · rw [hs, ht, L.input_x] at heq; have := L.spider_x_pos ‹_›; omega
    · rw [hs, ht, L.input_x, L.output_x] at heq; have := L.width_pos; omega
    · rw [hs, ht, L.input_x] at heq; have := L.spider_x_pos ‹_›; omega
    · rw [hs, ht] at heq; exact D.loopless e (by rw [hs, ht, hinj heq])
    · rw [hs, ht, L.output_x] at heq; have := L.spider_x_lt ‹_›; omega
    · rw [hs, ht, L.input_x, L.output_x] at heq; have := L.width_pos; omega
    · rw [hs, ht, L.output_x] at heq; have := L.spider_x_lt ‹_›; omega
    · exact D.no_out_out e _ _ ⟨hs, ht⟩

/-- Straightening wires never increases `maxVerticalCut` (`main.tex:497`). -/
theorem straighten_maxVerticalCut_le (L : ZXLayout D)
    (hinj : Function.Injective fun s : Fin D.numSpiders ↦ L.xCoord (.spider s)) :
    (L.straighten hinj).maxVerticalCut ≤ L.maxVerticalCut := by
  rw [maxVerticalCut_le_iff]
  intro c hc
  refine le_trans ?_ (L.verticalCutCount_le_maxVerticalCut hc)
  unfold verticalCutCount
  refine Finset.sum_le_sum fun e _ ↦ ?_
  change segCrossCount [L.xCoord (D.src e), L.xCoord (D.tgt e)] c ≤ segCrossCount (L.wirePath e) c
  rw [segCrossCount, segCrossCount, Nat.add_zero]
  split_ifs with h
  · exact segCrossCount_ge_one_of_between (L.wirePath_head e) (L.wirePath_last e) h.1 h.2
  · exact Nat.zero_le _

/-- Shift a single x-coordinate when splitting column `x₀` into `(x₀, x₀ + 1)`: coordinates `< x₀`
stay unchanged, coordinates `> x₀` increment by `1`, and `x₀` goes to `x₀` if `stayLeft` else
`x₀ + 1`. -/
private def shiftVal (x₀ : ℕ) (stayLeft : Bool) (x : ℕ) : ℕ :=
  if x < x₀ then x else if x > x₀ then x + 1 else if stayLeft then x₀ else x₀ + 1

private theorem shiftVal_le {x₀ w x : ℕ} (hx₀ : x₀ < w) (hx : x ≤ w) (m : Bool) :
    shiftVal x₀ m x ≤ w + 1 := by
  unfold shiftVal; cases m <;> split_ifs <;> omega

private theorem shiftVal_ne {x₀ a b : ℕ} (hab : a ≠ b) (m₁ m₂ : Bool) :
    shiftVal x₀ m₁ a ≠ shiftVal x₀ m₂ b := by
  unfold shiftVal; cases m₁ <;> cases m₂ <;> split_ifs <;> omega

private theorem shiftVal_cross_lt {x₀ c a b : ℕ} (hc : c < x₀) (m₁ m₂ : Bool) :
    (min (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b) ≤ c ∧
      c < max (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b)) ↔
    (min a b ≤ c ∧ c < max a b) := by
  unfold shiftVal; cases m₁ <;> cases m₂ <;> split_ifs <;> omega

private theorem shiftVal_cross_gt {x₀ c a b : ℕ} (hc : x₀ < c) (m₁ m₂ : Bool) :
    (min (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b) ≤ c ∧
      c < max (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b)) ↔
    (min a b ≤ c - 1 ∧ c - 1 < max a b) := by
  unfold shiftVal; cases m₁ <;> cases m₂ <;> split_ifs <;> omega

private theorem shiftVal_cross_eq_left {x₀ a b : ℕ} (hx₀ : 0 < x₀) (hab : a ≠ b) (m₁ m₂ : Bool) :
    (if min (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b) ≤ x₀ ∧
        x₀ < max (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b) then 1 else 0) +
    (if m₁ = true ∧ a = x₀ ∧ b < x₀ then 1 else 0) +
    (if m₂ = true ∧ b = x₀ ∧ a < x₀ then 1 else 0) =
    (if min a b ≤ x₀ - 1 ∧ x₀ - 1 < max a b then 1 else 0) +
    (if m₁ = true ∧ a = x₀ ∧ x₀ < b then 1 else 0) +
    (if m₂ = true ∧ b = x₀ ∧ x₀ < a then 1 else 0) := by
  rcases lt_trichotomy a x₀ with ha | ha | ha <;> rcases lt_trichotomy b x₀ with hb | hb | hb
  · simp [shiftVal, ha, hb, show ¬ a > x₀ by omega, show ¬ b > x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]; omega
  · rw [hb]; cases m₂ <;> simp [shiftVal, ha, show ¬ a > x₀ by omega, show a ≠ x₀ by omega]
    · split_ifs <;> omega
    · omega
  · simp [shiftVal, ha, hb, show ¬ a > x₀ by omega, show ¬ b < x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]; split_ifs <;> omega
  · rw [ha]; cases m₁ <;> simp [shiftVal, hb, show ¬ b > x₀ by omega, show b ≠ x₀ by omega]
    · split_ifs <;> omega
    · omega
  · exact absurd (ha.trans hb.symm) hab
  · rw [ha]; cases m₁ <;> simp [shiftVal, hb, show ¬ b < x₀ by omega, show b ≠ x₀ by omega]
    · omega
    · split_ifs <;> omega
  · simp [shiftVal, ha, hb, show ¬ a < x₀ by omega, show ¬ b > x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]; split_ifs <;> omega
  · rw [hb]; cases m₂ <;> simp [shiftVal, ha, show ¬ a < x₀ by omega, show a ≠ x₀ by omega]
    · omega
    · split_ifs <;> omega
  · simp [shiftVal, ha, hb, show ¬ a < x₀ by omega, show ¬ b < x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]; omega

private theorem shiftVal_cross_eq_right (x₀ : ℕ) {a b : ℕ} (hab : a ≠ b) (m₁ m₂ : Bool) :
    (if min (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b) ≤ x₀ ∧
        x₀ < max (shiftVal x₀ m₁ a) (shiftVal x₀ m₂ b) then 1 else 0) +
    (if m₁ = false ∧ a = x₀ ∧ x₀ < b then 1 else 0) +
    (if m₂ = false ∧ b = x₀ ∧ x₀ < a then 1 else 0) =
    (if min a b ≤ x₀ ∧ x₀ < max a b then 1 else 0) +
    (if m₁ = false ∧ a = x₀ ∧ b < x₀ then 1 else 0) +
    (if m₂ = false ∧ b = x₀ ∧ a < x₀ then 1 else 0) := by
  rcases lt_trichotomy a x₀ with ha | ha | ha <;> rcases lt_trichotomy b x₀ with hb | hb | hb
  · simp [shiftVal, ha, hb, show ¬ a > x₀ by omega, show ¬ b > x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]
  · rw [hb]; cases m₂ <;> simp [shiftVal, ha, show ¬ a > x₀ by omega, show a ≠ x₀ by omega]
  · simp [shiftVal, ha, hb, show ¬ a > x₀ by omega, show ¬ b < x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]; split_ifs <;> omega
  · rw [ha]; cases m₁ <;> simp [shiftVal, hb, show ¬ b > x₀ by omega, show b ≠ x₀ by omega]
  · exact absurd (ha.trans hb.symm) hab
  · rw [ha]; cases m₁ <;> simp [shiftVal, hb, show ¬ b < x₀ by omega, show b ≠ x₀ by omega]
  · simp [shiftVal, ha, hb, show ¬ a < x₀ by omega, show ¬ b > x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]; split_ifs <;> omega
  · rw [hb]; cases m₂ <;> simp [shiftVal, ha, show ¬ a < x₀ by omega, show a ≠ x₀ by omega]
  · simp [shiftVal, ha, hb, show ¬ a < x₀ by omega, show ¬ b < x₀ by omega,
      show a ≠ x₀ by omega, show b ≠ x₀ by omega]

/-- Every wire polyline `p` of length `≥ 2` is mapped by inserting an extra column at `x₀`:
start/end/interior points at `x₀` go to `x₀` or `x₀ + 1` according to `ms`/`me`/`mi`. -/
private def shiftPolyline (x₀ : ℕ) (ms me mi : Bool) (p : List ℕ) : List ℕ :=
  p.mapIdx fun idx x ↦
    shiftVal x₀ (if idx = 0 then ms else if idx + 1 = p.length then me else mi) x

private theorem shiftPolyline_length (x₀ : ℕ) (ms me mi : Bool) (p : List ℕ) :
    (shiftPolyline x₀ ms me mi p).length = p.length := by
  simp [shiftPolyline]

private theorem segCrossCount_eq_sum (l : List ℕ) (c : ℕ) :
    segCrossCount l c =
      ∑ k ∈ Finset.range (l.length - 1),
        if min (l.getD k 0) (l.getD (k + 1) 0) ≤ c ∧ c < max (l.getD k 0) (l.getD (k + 1) 0)
        then 1 else 0 := by
  induction l with
  | nil => simp [segCrossCount]
  | cons x rest ih =>
    cases rest with
    | nil => simp [segCrossCount]
    | cons y rest' =>
      rw [segCrossCount, ih]
      have hlen : (x :: y :: rest').length - 1 = ((y :: rest').length - 1) + 1 := by simp
      rw [hlen, Finset.sum_range_succ']
      have h0 : (x :: y :: rest').getD 0 0 = x := rfl
      have h1 : (x :: y :: rest').getD 1 0 = y := rfl
      rw [h0, h1, Nat.add_comm]
      congr 1

private theorem shiftPolyline_getD {x₀ : ℕ} {ms me mi : Bool} {p : List ℕ} {k : ℕ}
    (hk : k < p.length) :
    (shiftPolyline x₀ ms me mi p).getD k 0 =
      shiftVal x₀ (if k = 0 then ms else if k + 1 = p.length then me else mi) (p.getD k 0) := by
  have hk' : k < (shiftPolyline x₀ ms me mi p).length := by rw [shiftPolyline_length]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [shiftPolyline, List.getElem_mapIdx]

private theorem segCrossCount_shift_lt {x₀ : ℕ} (ms me mi : Bool) (p : List ℕ) {c : ℕ}
    (hc : c < x₀) :
    segCrossCount (shiftPolyline x₀ ms me mi p) c = segCrossCount p c := by
  rw [segCrossCount_eq_sum, segCrossCount_eq_sum, shiftPolyline_length]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k + 1 < p.length := by have := Finset.mem_range.mp hk; omega
  rw [shiftPolyline_getD (by omega), shiftPolyline_getD hk']
  congr 1
  exact propext (shiftVal_cross_lt hc _ _)

private theorem segCrossCount_shift_gt {x₀ : ℕ} (ms me mi : Bool) (p : List ℕ) {c : ℕ}
    (hc : x₀ < c) :
    segCrossCount (shiftPolyline x₀ ms me mi p) c = segCrossCount p (c - 1) := by
  rw [segCrossCount_eq_sum, segCrossCount_eq_sum, shiftPolyline_length]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k + 1 < p.length := by have := Finset.mem_range.mp hk; omega
  rw [shiftPolyline_getD (by omega), shiftPolyline_getD hk']
  congr 1
  exact propext (shiftVal_cross_gt hc _ _)

/-- Exact cut-`x₀` balance when moving selected endpoints left to `x₀` (`mi = false`). -/
private theorem segCrossCount_shift_left {x₀ : ℕ} (hx₀ : 0 < x₀) (ms me : Bool) (p : List ℕ)
    (hplen2 : 2 ≤ p.length)
    (hnv : ∀ k (hk : k + 1 < p.length), p[k] ≠ p[k + 1]) :
    segCrossCount (shiftPolyline x₀ ms me false p) x₀ +
      (if ms && decide (p.head?.getD 0 = x₀) && decide (p.getD 1 0 < x₀) then 1 else 0) +
      (if me && decide (p.getLast?.getD 0 = x₀) && decide (p.getD (p.length - 2) 0 < x₀)
        then 1 else 0) =
    segCrossCount p (x₀ - 1) +
      (if ms && decide (p.head?.getD 0 = x₀) && decide (x₀ < p.getD 1 0) then 1 else 0) +
      (if me && decide (p.getLast?.getD 0 = x₀) && decide (x₀ < p.getD (p.length - 2) 0)
        then 1 else 0) := by
  rw [segCrossCount_eq_sum, segCrossCount_eq_sum, shiftPolyline_length]
  have hhd : p.head?.getD 0 = p.getD 0 0 := by cases p <;> rfl
  have hlast : p.getLast?.getD 0 = p.getD (p.length - 1) 0 := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  rw [hhd, hlast]
  have hseg_bal : ∀ k ∈ Finset.range (p.length - 1),
      (if min ((shiftPolyline x₀ ms me false p).getD k 0)
            ((shiftPolyline x₀ ms me false p).getD (k + 1) 0) ≤ x₀ ∧
          x₀ < max ((shiftPolyline x₀ ms me false p).getD k 0)
            ((shiftPolyline x₀ ms me false p).getD (k + 1) 0) then 1 else 0) +
      (if k = 0 ∧ ms = true ∧ p.getD 0 0 = x₀ ∧ p.getD 1 0 < x₀ then 1 else 0) +
      (if k + 2 = p.length ∧ me = true ∧ p.getD (p.length - 1) 0 = x₀ ∧
          p.getD (p.length - 2) 0 < x₀ then 1 else 0) =
      (if min (p.getD k 0) (p.getD (k + 1) 0) ≤ x₀ - 1 ∧
          x₀ - 1 < max (p.getD k 0) (p.getD (k + 1) 0) then 1 else 0) +
      (if k = 0 ∧ ms = true ∧ p.getD 0 0 = x₀ ∧ x₀ < p.getD 1 0 then 1 else 0) +
      (if k + 2 = p.length ∧ me = true ∧ p.getD (p.length - 1) 0 = x₀ ∧
          x₀ < p.getD (p.length - 2) 0 then 1 else 0) := by
    intro k hk
    have hk' : k + 1 < p.length := by have := Finset.mem_range.mp hk; omega
    have hne : p.getD k 0 ≠ p.getD (k + 1) 0 := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < p.length),
        List.getElem?_eq_getElem hk'] using hnv k hk'
    rw [shiftPolyline_getD (by omega), shiftPolyline_getD hk']
    set m₁ : Bool := if k = 0 then ms else if k + 1 = p.length then me else false
    set m₂ : Bool := if k + 1 = 0 then ms else if k + 1 + 1 = p.length then me else false
    have hm1 : m₁ = true ↔ k = 0 ∧ ms = true := by
      simp only [m₁, show k + 1 ≠ p.length by omega, ↓reduceIte]
      by_cases hk0 : k = 0 <;> simp [hk0]
    have hm2 : m₂ = true ↔ k + 2 = p.length ∧ me = true := by
      simp only [m₂, show k + 1 ≠ 0 by omega, show k + 1 + 1 = k + 2 by omega, ↓reduceIte]
      by_cases hkl : k + 2 = p.length <;> simp [hkl]
    have hbal := shiftVal_cross_eq_left hx₀ hne m₁ m₂
    have heq1 : (m₁ = true ∧ p.getD k 0 = x₀ ∧ p.getD (k + 1) 0 < x₀) ↔
        (k = 0 ∧ ms = true ∧ p.getD 0 0 = x₀ ∧ p.getD 1 0 < x₀) := by
      rw [hm1]; constructor
      · rintro ⟨⟨rfl, hms⟩, h1, h2⟩; exact ⟨rfl, hms, h1, h2⟩
      · rintro ⟨rfl, hms, h1, h2⟩; exact ⟨⟨rfl, hms⟩, h1, h2⟩
    have heq2 : (m₂ = true ∧ p.getD (k + 1) 0 = x₀ ∧ p.getD k 0 < x₀) ↔
        (k + 2 = p.length ∧ me = true ∧ p.getD (p.length - 1) 0 = x₀ ∧
          p.getD (p.length - 2) 0 < x₀) := by
      rw [hm2]; constructor
      · rintro ⟨⟨hkl, hme⟩, h1, h2⟩
        refine ⟨hkl, hme, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega]
        · rwa [show p.length - 2 = k by omega]
      · rintro ⟨hkl, hme, h1, h2⟩
        refine ⟨⟨hkl, hme⟩, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega] at h1
        · rwa [show p.length - 2 = k by omega] at h2
    have heq3 : (m₁ = true ∧ p.getD k 0 = x₀ ∧ x₀ < p.getD (k + 1) 0) ↔
        (k = 0 ∧ ms = true ∧ p.getD 0 0 = x₀ ∧ x₀ < p.getD 1 0) := by
      rw [hm1]; constructor
      · rintro ⟨⟨rfl, hms⟩, h1, h2⟩; exact ⟨rfl, hms, h1, h2⟩
      · rintro ⟨rfl, hms, h1, h2⟩; exact ⟨⟨rfl, hms⟩, h1, h2⟩
    have heq4 : (m₂ = true ∧ p.getD (k + 1) 0 = x₀ ∧ x₀ < p.getD k 0) ↔
        (k + 2 = p.length ∧ me = true ∧ p.getD (p.length - 1) 0 = x₀ ∧
          x₀ < p.getD (p.length - 2) 0) := by
      rw [hm2]; constructor
      · rintro ⟨⟨hkl, hme⟩, h1, h2⟩
        refine ⟨hkl, hme, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega]
        · rwa [show p.length - 2 = k by omega]
      · rintro ⟨hkl, hme, h1, h2⟩
        refine ⟨⟨hkl, hme⟩, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega] at h1
        · rwa [show p.length - 2 = k by omega] at h2
    simpa only [heq1, heq2, heq3, heq4] using hbal
  have htot := Finset.sum_congr rfl hseg_bal
  simp only [Finset.sum_add_distrib] at htot
  have hsum_0 : ∀ (P : Prop) [Decidable P],
      (∑ k ∈ Finset.range (p.length - 1), if k = 0 ∧ P then 1 else 0) =
        if P then 1 else 0 := by
    intro P _; rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hsum_last : ∀ (P : Prop) [Decidable P],
      (∑ k ∈ Finset.range (p.length - 1), if k + 2 = p.length ∧ P then 1 else 0) =
        if P then 1 else 0 := by
    intro P _; rw [Finset.sum_eq_single (p.length - 2)]
    · simp [show p.length - 2 + 2 = p.length by omega]
    · intro k _ hkl; simp [show ¬ k + 2 = p.length by omega]
    · intro hl; exact absurd (Finset.mem_range.mpr (by omega)) hl
  rw [hsum_0, hsum_last, hsum_0, hsum_last] at htot
  convert htot using 2 <;> simp [Bool.and_eq_true, and_assoc]

/-- Exact cut-`x₀` balance when moving selected endpoints right to `x₀ + 1` (`mi = true`). -/
private theorem segCrossCount_shift_right (x₀ : ℕ) (ms me : Bool) (p : List ℕ)
    (hplen2 : 2 ≤ p.length)
    (hnv : ∀ k (hk : k + 1 < p.length), p[k] ≠ p[k + 1]) :
    segCrossCount (shiftPolyline x₀ ms me true p) x₀ +
      (if !ms && decide (p.head?.getD 0 = x₀) && decide (x₀ < p.getD 1 0) then 1 else 0) +
      (if !me && decide (p.getLast?.getD 0 = x₀) && decide (x₀ < p.getD (p.length - 2) 0)
        then 1 else 0) =
    segCrossCount p x₀ +
      (if !ms && decide (p.head?.getD 0 = x₀) && decide (p.getD 1 0 < x₀) then 1 else 0) +
      (if !me && decide (p.getLast?.getD 0 = x₀) && decide (p.getD (p.length - 2) 0 < x₀)
        then 1 else 0) := by
  rw [segCrossCount_eq_sum, segCrossCount_eq_sum, shiftPolyline_length]
  have hhd : p.head?.getD 0 = p.getD 0 0 := by cases p <;> rfl
  have hlast : p.getLast?.getD 0 = p.getD (p.length - 1) 0 := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  rw [hhd, hlast]
  have hseg_bal : ∀ k ∈ Finset.range (p.length - 1),
      (if min ((shiftPolyline x₀ ms me true p).getD k 0)
            ((shiftPolyline x₀ ms me true p).getD (k + 1) 0) ≤ x₀ ∧
          x₀ < max ((shiftPolyline x₀ ms me true p).getD k 0)
            ((shiftPolyline x₀ ms me true p).getD (k + 1) 0) then 1 else 0) +
      (if k = 0 ∧ ms = false ∧ p.getD 0 0 = x₀ ∧ x₀ < p.getD 1 0 then 1 else 0) +
      (if k + 2 = p.length ∧ me = false ∧ p.getD (p.length - 1) 0 = x₀ ∧
          x₀ < p.getD (p.length - 2) 0 then 1 else 0) =
      (if min (p.getD k 0) (p.getD (k + 1) 0) ≤ x₀ ∧
          x₀ < max (p.getD k 0) (p.getD (k + 1) 0) then 1 else 0) +
      (if k = 0 ∧ ms = false ∧ p.getD 0 0 = x₀ ∧ p.getD 1 0 < x₀ then 1 else 0) +
      (if k + 2 = p.length ∧ me = false ∧ p.getD (p.length - 1) 0 = x₀ ∧
          p.getD (p.length - 2) 0 < x₀ then 1 else 0) := by
    intro k hk
    have hk' : k + 1 < p.length := by have := Finset.mem_range.mp hk; omega
    have hne : p.getD k 0 ≠ p.getD (k + 1) 0 := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < p.length),
        List.getElem?_eq_getElem hk'] using hnv k hk'
    rw [shiftPolyline_getD (by omega), shiftPolyline_getD hk']
    set m₁ : Bool := if k = 0 then ms else if k + 1 = p.length then me else true
    set m₂ : Bool := if k + 1 = 0 then ms else if k + 1 + 1 = p.length then me else true
    have hm1 : m₁ = false ↔ k = 0 ∧ ms = false := by
      simp only [m₁, show k + 1 ≠ p.length by omega, ↓reduceIte]
      by_cases hk0 : k = 0 <;> simp [hk0]
    have hm2 : m₂ = false ↔ k + 2 = p.length ∧ me = false := by
      simp only [m₂, show k + 1 ≠ 0 by omega, show k + 1 + 1 = k + 2 by omega, ↓reduceIte]
      by_cases hkl : k + 2 = p.length <;> simp [hkl]
    have hbal := shiftVal_cross_eq_right x₀ hne m₁ m₂
    have heq1 : (m₁ = false ∧ p.getD k 0 = x₀ ∧ x₀ < p.getD (k + 1) 0) ↔
        (k = 0 ∧ ms = false ∧ p.getD 0 0 = x₀ ∧ x₀ < p.getD 1 0) := by
      rw [hm1]; constructor
      · rintro ⟨⟨rfl, hms⟩, h1, h2⟩; exact ⟨rfl, hms, h1, h2⟩
      · rintro ⟨rfl, hms, h1, h2⟩; exact ⟨⟨rfl, hms⟩, h1, h2⟩
    have heq2 : (m₂ = false ∧ p.getD (k + 1) 0 = x₀ ∧ x₀ < p.getD k 0) ↔
        (k + 2 = p.length ∧ me = false ∧ p.getD (p.length - 1) 0 = x₀ ∧
          x₀ < p.getD (p.length - 2) 0) := by
      rw [hm2]; constructor
      · rintro ⟨⟨hkl, hme⟩, h1, h2⟩
        refine ⟨hkl, hme, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega]
        · rwa [show p.length - 2 = k by omega]
      · rintro ⟨hkl, hme, h1, h2⟩
        refine ⟨⟨hkl, hme⟩, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega] at h1
        · rwa [show p.length - 2 = k by omega] at h2
    have heq3 : (m₁ = false ∧ p.getD k 0 = x₀ ∧ p.getD (k + 1) 0 < x₀) ↔
        (k = 0 ∧ ms = false ∧ p.getD 0 0 = x₀ ∧ p.getD 1 0 < x₀) := by
      rw [hm1]; constructor
      · rintro ⟨⟨rfl, hms⟩, h1, h2⟩; exact ⟨rfl, hms, h1, h2⟩
      · rintro ⟨rfl, hms, h1, h2⟩; exact ⟨⟨rfl, hms⟩, h1, h2⟩
    have heq4 : (m₂ = false ∧ p.getD (k + 1) 0 = x₀ ∧ p.getD k 0 < x₀) ↔
        (k + 2 = p.length ∧ me = false ∧ p.getD (p.length - 1) 0 = x₀ ∧
          p.getD (p.length - 2) 0 < x₀) := by
      rw [hm2]; constructor
      · rintro ⟨⟨hkl, hme⟩, h1, h2⟩
        refine ⟨hkl, hme, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega]
        · rwa [show p.length - 2 = k by omega]
      · rintro ⟨hkl, hme, h1, h2⟩
        refine ⟨⟨hkl, hme⟩, ?_, ?_⟩
        · rwa [show p.length - 1 = k + 1 by omega] at h1
        · rwa [show p.length - 2 = k by omega] at h2
    simpa only [heq1, heq2, heq3, heq4] using hbal
  have htot := Finset.sum_congr rfl hseg_bal
  simp only [Finset.sum_add_distrib] at htot
  have hsum_0 : ∀ (P : Prop) [Decidable P],
      (∑ k ∈ Finset.range (p.length - 1), if k = 0 ∧ P then 1 else 0) =
        if P then 1 else 0 := by
    intro P _; rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hsum_last : ∀ (P : Prop) [Decidable P],
      (∑ k ∈ Finset.range (p.length - 1), if k + 2 = p.length ∧ P then 1 else 0) =
        if P then 1 else 0 := by
    intro P _; rw [Finset.sum_eq_single (p.length - 2)]
    · simp [show p.length - 2 + 2 = p.length by omega]
    · intro k _ hkl; simp [show ¬ k + 2 = p.length by omega]
    · intro hl; exact absurd (Finset.mem_range.mpr (by omega)) hl
  rw [hsum_0, hsum_last, hsum_0, hsum_last] at htot
  convert htot using 2 <;> simp [Bool.and_eq_true, and_assoc]

/-- **Unaligning vertically aligned spiders** (`main.tex:486-496`): every 2D no-vertical-wire
layout `L` of `D` can be transformed into a layout `L'` in which no two spiders are vertically
aligned (`xCoord` injective on spiders) without increasing `maxVerticalCut`. -/
theorem exists_strictOrder_layout_le (L : ZXLayout D) :
    ∃ L' : ZXLayout D,
      Function.Injective (fun s : Fin D.numSpiders ↦ L'.xCoord (.spider s)) ∧
      L'.maxVerticalCut ≤ L.maxVerticalCut := by
  classical
  let colPairs : ZXLayout D → ℕ := fun M ↦
    (Finset.univ.filter fun p : Fin D.numSpiders × Fin D.numSpiders ↦
      p.1 ≠ p.2 ∧ M.xCoord (.spider p.1) = M.xCoord (.spider p.2)).card
  suffices ∀ n : ℕ, ∀ M : ZXLayout D, colPairs M = n →
      ∃ M' : ZXLayout D,
        Function.Injective (fun s : Fin D.numSpiders ↦ M'.xCoord (.spider s)) ∧
        M'.maxVerticalCut ≤ M.maxVerticalCut from this (colPairs L) L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hcol
    by_cases hn0 : n = 0
    · refine ⟨M, fun s₁ s₂ heq ↦ ?_, le_rfl⟩
      by_contra hne
      have hpos : 0 < colPairs M :=
        Finset.card_pos.mpr ⟨(s₁, s₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, heq⟩⟩
      omega
    · obtain ⟨⟨s₀, s₁⟩, hp⟩ := Finset.card_pos.mp (by omega : 0 < colPairs M)
      obtain ⟨hsne, hseq⟩ := (Finset.mem_filter.mp hp).2
      let x₀ := M.xCoord (.spider s₀)
      have hx₀_pos : 0 < x₀ := M.spider_x_pos s₀
      have hx₀_lt : x₀ < M.width := M.spider_x_lt s₀
      let dLeft : ℕ :=
        (∑ e : Fin D.numWires,
          if decide (D.src e = .spider s₀) && decide ((M.wirePath e).getD 1 0 < x₀) then 1 else 0) +
        (∑ e : Fin D.numWires,
          if decide (D.tgt e = .spider s₀) &&
              decide ((M.wirePath e).getD ((M.wirePath e).length - 2) 0 < x₀) then 1 else 0)
      let dRight : ℕ :=
        (∑ e : Fin D.numWires,
          if decide (D.src e = .spider s₀) && decide (x₀ < (M.wirePath e).getD 1 0) then 1 else 0) +
        (∑ e : Fin D.numWires,
          if decide (D.tgt e = .spider s₀) &&
              decide (x₀ < (M.wirePath e).getD ((M.wirePath e).length - 2) 0) then 1 else 0)
      -- Helper to build the shifted layout `M₁` for either `goLeft = true` (`s₀` at `x₀`, rest at
      -- `x₀ + 1`) or `goLeft = false` (`s₀` at `x₀ + 1`, rest at `x₀`)
      let mkShifted : Bool → ZXLayout D := fun goLeft ↦
        let putAtLeft : D.Node → Bool := fun v ↦
          if goLeft then decide (v = .spider s₀) else decide (v ≠ .spider s₀)
        { width := M.width + 1
          width_pos := by have := M.width_pos; omega
          xCoord := fun v ↦ shiftVal x₀ (putAtLeft v) (M.xCoord v)
          input_x := fun i ↦ by unfold shiftVal; simp [M.input_x i, hx₀_pos]
          output_x := fun o ↦ by
            unfold shiftVal; rw [M.output_x o]; split_ifs <;> omega
          spider_x_pos := fun s ↦ by
            have := M.spider_x_pos s; unfold shiftVal; split_ifs <;> omega
          spider_x_lt := fun s ↦ by
            have := M.spider_x_lt s; unfold shiftVal; split_ifs <;> omega
          wirePath := fun e ↦
            shiftPolyline x₀ (putAtLeft (D.src e)) (putAtLeft (D.tgt e)) (!goLeft) (M.wirePath e)
          wirePath_len := fun e ↦ by rw [shiftPolyline_length]; exact M.wirePath_len e
          wirePath_head := fun e ↦ by
            have hlen := M.wirePath_len e
            have hhd := M.wirePath_head e
            cases hp : M.wirePath e with
            | nil => simp [hp] at hlen
            | cons a rest =>
              simp only [hp, List.head?_cons, Option.some.injEq] at hhd
              subst hhd
              simp [shiftPolyline, List.mapIdx_cons]
          wirePath_last := fun e ↦ by
            have hlen := M.wirePath_len e
            have hlast := M.wirePath_last e
            have hlt : (M.wirePath e).length - 1 < (M.wirePath e).length := by omega
            have hlast_eq : (M.wirePath e)[(M.wirePath e).length - 1] = M.xCoord (D.tgt e) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt,
                Option.some.injEq] at hlast
              exact hlast
            rw [List.getLast?_eq_getElem?, shiftPolyline_length,
              List.getElem?_eq_getElem (by rw [shiftPolyline_length]; omega)]
            simp only [shiftPolyline, List.getElem_mapIdx, hlast_eq,
              show (M.wirePath e).length - 1 ≠ 0 by omega,
              show (M.wirePath e).length - 1 + 1 = (M.wirePath e).length by omega, ↓reduceIte]
          wirePath_bounds := fun e x hx ↦ by
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            rw [shiftPolyline_length] at hidx
            have hbd := M.wirePath_bounds e (M.wirePath e)[idx] (List.getElem_mem hidx)
            simp only [shiftPolyline, List.getElem_mapIdx]
            exact shiftVal_le hx₀_lt hbd _
          no_vertical_wire := fun e k hk ↦ by
            rw [shiftPolyline_length] at hk
            have hne := M.no_vertical_wire e k hk
            simp only [shiftPolyline, List.getElem_mapIdx]
            exact shiftVal_ne hne _ _ }
      -- Show `colPairs (mkShifted goLeft) < colPairs M`
      have hcol_lt : ∀ goLeft : Bool, colPairs (mkShifted goLeft) < colPairs M := by
        intro goLeft
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          have h := hp.2
          dsimp only [mkShifted] at h
          unfold shiftVal at h
          split_ifs at h <;> omega
        · intro heq
          have hmem : (s₀, s₁) ∈ Finset.univ.filter fun p : Fin D.numSpiders × Fin D.numSpiders ↦
              p.1 ≠ p.2 ∧ (mkShifted goLeft).xCoord (.spider p.1) =
                (mkShifted goLeft).xCoord (.spider p.2) := heq ▸ hp
          have h := (Finset.mem_filter.mp hmem).2.2
          dsimp only [mkShifted] at h
          have h1 : M.xCoord (.spider s₀) = x₀ := rfl
          have h2 : M.xCoord (.spider s₁) = x₀ := hseq.symm
          rw [h1, h2] at h
          unfold shiftVal at h
          cases goLeft <;> simp [hsne.symm] at h
      -- Choose `goLeft := decide (dRight ≤ dLeft)` and bound `maxVerticalCut`!
      by_cases hdir : dRight ≤ dLeft
      · let M₁ := mkShifted true
        have hcut_le : M₁.maxVerticalCut ≤ M.maxVerticalCut := by
          rw [maxVerticalCut_le_iff]
          intro c hc
          change c < M.width + 1 at hc
          by_cases hlt : c < x₀
          · have heq : M₁.verticalCutCount c = M.verticalCutCount c :=
              Finset.sum_congr rfl fun e _ ↦ segCrossCount_shift_lt _ _ _ (M.wirePath e) hlt
            rw [heq]; exact M.verticalCutCount_le_maxVerticalCut (by omega)
          · by_cases hgt : x₀ < c
            · have heq : M₁.verticalCutCount c = M.verticalCutCount (c - 1) :=
                Finset.sum_congr rfl fun e _ ↦ segCrossCount_shift_gt _ _ _ (M.wirePath e) hgt
              rw [heq]; exact M.verticalCutCount_le_maxVerticalCut (by omega)
            · have hc_eq : c = x₀ := by omega
              subst hc_eq
              have hbal :
                  M₁.verticalCutCount x₀ + dLeft = M.verticalCutCount (x₀ - 1) + dRight := by
                have hsum := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦
                  segCrossCount_shift_left hx₀_pos
                    (decide (D.src e = .spider s₀)) (decide (D.tgt e = .spider s₀))
                    (M.wirePath e) (M.wirePath_len e) (M.no_vertical_wire e)
                simp only [Finset.sum_add_distrib] at hsum
                have hhd_eq : ∀ e, (M.wirePath e).head?.getD 0 = M.xCoord (D.src e) := fun e ↦ by
                  rw [M.wirePath_head e]; rfl
                have hlast_eq : ∀ e, (M.wirePath e).getLast?.getD 0 = M.xCoord (D.tgt e) :=
                  fun e ↦ by rw [M.wirePath_last e]; rfl
                have h1 : ∀ e, (decide (D.src e = .spider s₀) &&
                    decide ((M.wirePath e).head?.getD 0 = x₀)) = decide (D.src e = .spider s₀) := by
                  intro e; rw [hhd_eq e]
                  by_cases h : D.src e = .spider s₀ <;> simp [h, x₀]
                have h2 : ∀ e, (decide (D.tgt e = .spider s₀) &&
                    decide ((M.wirePath e).getLast?.getD 0 = x₀)) =
                      decide (D.tgt e = .spider s₀) := by
                  intro e; rw [hlast_eq e]
                  by_cases h : D.tgt e = .spider s₀ <;> simp [h, x₀]
                simp_rw [h1, h2] at hsum
                change _ + (_ + _) = _ + (_ + _)
                have hsum' : M₁.verticalCutCount x₀ +
                    (∑ e : Fin D.numWires,
                      if decide (D.src e = .spider s₀) && decide ((M.wirePath e).getD 1 0 < x₀)
                      then 1 else 0) +
                    (∑ e : Fin D.numWires,
                      if decide (D.tgt e = .spider s₀) &&
                        decide ((M.wirePath e).getD ((M.wirePath e).length - 2) 0 < x₀)
                      then 1 else 0) =
                    M.verticalCutCount (x₀ - 1) +
                    (∑ e : Fin D.numWires,
                      if decide (D.src e = .spider s₀) && decide (x₀ < (M.wirePath e).getD 1 0)
                      then 1 else 0) +
                    (∑ e : Fin D.numWires,
                      if decide (D.tgt e = .spider s₀) &&
                        decide (x₀ < (M.wirePath e).getD ((M.wirePath e).length - 2) 0)
                      then 1 else 0) := hsum
                omega
              have hle := M.verticalCutCount_le_maxVerticalCut (c := x₀ - 1) (by omega)
              omega
        obtain ⟨M', hinj', hle'⟩ := ih (colPairs M₁) (by rw [← hcol]; exact hcol_lt true) M₁ rfl
        exact ⟨M', hinj', hle'.trans hcut_le⟩
      · let M₁ := mkShifted false
        have hcut_le : M₁.maxVerticalCut ≤ M.maxVerticalCut := by
          rw [maxVerticalCut_le_iff]
          intro c hc
          change c < M.width + 1 at hc
          by_cases hlt : c < x₀
          · have heq : M₁.verticalCutCount c = M.verticalCutCount c :=
              Finset.sum_congr rfl fun e _ ↦ segCrossCount_shift_lt _ _ _ (M.wirePath e) hlt
            rw [heq]; exact M.verticalCutCount_le_maxVerticalCut (by omega)
          · by_cases hgt : x₀ < c
            · have heq : M₁.verticalCutCount c = M.verticalCutCount (c - 1) :=
                Finset.sum_congr rfl fun e _ ↦ segCrossCount_shift_gt _ _ _ (M.wirePath e) hgt
              rw [heq]; exact M.verticalCutCount_le_maxVerticalCut (by omega)
            · have hc_eq : c = x₀ := by omega
              subst hc_eq
              have hbal : M₁.verticalCutCount x₀ + dRight = M.verticalCutCount x₀ + dLeft := by
                have hsum := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦
                  segCrossCount_shift_right x₀
                    (decide (D.src e ≠ .spider s₀)) (decide (D.tgt e ≠ .spider s₀))
                    (M.wirePath e) (M.wirePath_len e) (M.no_vertical_wire e)
                simp only [Finset.sum_add_distrib] at hsum
                have hhd_eq : ∀ e, (M.wirePath e).head?.getD 0 = M.xCoord (D.src e) := fun e ↦ by
                  rw [M.wirePath_head e]; rfl
                have hlast_eq : ∀ e, (M.wirePath e).getLast?.getD 0 = M.xCoord (D.tgt e) :=
                  fun e ↦ by rw [M.wirePath_last e]; rfl
                have h1 : ∀ e, (!decide (D.src e ≠ .spider s₀) &&
                    decide ((M.wirePath e).head?.getD 0 = x₀)) = decide (D.src e = .spider s₀) := by
                  intro e; rw [hhd_eq e]
                  by_cases h : D.src e = .spider s₀ <;> simp [h, x₀]
                have h2 : ∀ e, (!decide (D.tgt e ≠ .spider s₀) &&
                    decide ((M.wirePath e).getLast?.getD 0 = x₀)) =
                      decide (D.tgt e = .spider s₀) := by
                  intro e; rw [hlast_eq e]
                  by_cases h : D.tgt e = .spider s₀ <;> simp [h, x₀]
                simp_rw [h1, h2] at hsum
                change _ + (_ + _) = _ + (_ + _)
                have hsum' : M₁.verticalCutCount x₀ +
                    (∑ e : Fin D.numWires,
                      if decide (D.src e = .spider s₀) && decide (x₀ < (M.wirePath e).getD 1 0)
                      then 1 else 0) +
                    (∑ e : Fin D.numWires,
                      if decide (D.tgt e = .spider s₀) &&
                        decide (x₀ < (M.wirePath e).getD ((M.wirePath e).length - 2) 0)
                      then 1 else 0) =
                    M.verticalCutCount x₀ +
                    (∑ e : Fin D.numWires,
                      if decide (D.src e = .spider s₀) && decide ((M.wirePath e).getD 1 0 < x₀)
                      then 1 else 0) +
                    (∑ e : Fin D.numWires,
                      if decide (D.tgt e = .spider s₀) &&
                        decide ((M.wirePath e).getD ((M.wirePath e).length - 2) 0 < x₀)
                      then 1 else 0) := hsum
                omega
              have hle := M.verticalCutCount_le_maxVerticalCut (c := x₀) hx₀_lt
              omega
        obtain ⟨M', hinj', hle'⟩ := ih (colPairs M₁) (by rw [← hcol]; exact hcol_lt false) M₁ rfl
        exact ⟨M', hinj', hle'.trans hcut_le⟩

private theorem card_mergedNode (n : ℕ) :
    Fintype.card (ZXDiagram.MergedNode n) = n + 2 := by
  have he : ZXDiagram.MergedNode n ≃ Unit ⊕ Fin n ⊕ Unit :=
    { toFun := fun
        | .inputMerged => Sum.inl ()
        | .spider s => Sum.inr (Sum.inl s)
        | .outputMerged => Sum.inr (Sum.inr ())
      invFun := fun
        | Sum.inl () => .inputMerged
        | Sum.inr (Sum.inl s) => .spider s
        | Sum.inr (Sum.inr ()) => .outputMerged
      left_inv := by rintro (_ | s | _) <;> rfl
      right_inv := by rintro (⟨⟩ | s | ⟨⟩) <;> rfl }
  rw [Fintype.card_congr he]
  simp; omega

/-- Straight-wire layout constructed from any fixed-endvertices ordering `f` of `G'_D`
(`main.tex:481-483`). -/
def ofFixedEndverticesOrdering (D : ZXDiagram)
    (f : VertexOrdering (ZXDiagram.MergedNode D.numSpiders))
    (hfix : IsFixedEndverticesOrdering .inputMerged .outputMerged f) : ZXLayout D :=
  have hcard : Fintype.card (ZXDiagram.MergedNode D.numSpiders) = D.numSpiders + 2 :=
    card_mergedNode D.numSpiders
  have hfix' := isFixedEndverticesOrdering_iff.mp hfix
  have hfu0 : (f .inputMerged).1 = 0 := by
    have h0 := (hfix' (f.symm ⟨0, by omega⟩)).1
    rw [Equiv.apply_symm_apply] at h0
    have h0' : (f .inputMerged).1 ≤ 0 := h0
    omega
  have hfw : (f .outputMerged).1 = D.numSpiders + 1 := by
    have h1 := (hfix' (f.symm ⟨D.numSpiders + 1, by omega⟩)).2
    rw [Equiv.apply_symm_apply] at h1
    have h1' : D.numSpiders + 1 ≤ (f .outputMerged).1 := h1
    have hlt := (f .outputMerged).isLt; omega
  { width := D.numSpiders + 1
    width_pos := by omega
    xCoord := fun v ↦ (f (D.mergeNode v)).1
    input_x := fun _ ↦ hfu0
    output_x := fun _ ↦ hfw
    spider_x_pos := fun s ↦ by
      dsimp only [ZXDiagram.mergeNode]
      have hne : f (.spider s) ≠ f .inputMerged := f.injective.ne (fun h ↦ by cases h)
      have hv : (f (.spider s)).1 ≠ 0 := fun h ↦ hne (Fin.ext (h.trans hfu0.symm))
      omega
    spider_x_lt := fun s ↦ by
      dsimp only [ZXDiagram.mergeNode]
      have hne : f (.spider s) ≠ f .outputMerged := f.injective.ne (fun h ↦ by cases h)
      have hlt : (f (.spider s)).1 < D.numSpiders + 2 := by
        have := (f (.spider s)).isLt; omega
      have hv : (f (.spider s)).1 ≠ D.numSpiders + 1 := fun h ↦ hne (Fin.ext (h.trans hfw.symm))
      omega
    wirePath := fun e ↦ [(f (D.mergeNode (D.src e))).1, (f (D.mergeNode (D.tgt e))).1]
    wirePath_len := fun _ ↦ le_rfl
    wirePath_head := fun _ ↦ rfl
    wirePath_last := fun _ ↦ rfl
    wirePath_bounds := fun e x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have := (f (D.mergeNode (D.src e))).isLt; omega
      · have := (f (D.mergeNode (D.tgt e))).isLt; omega
    no_vertical_wire := fun e k hk ↦ by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      intro heq
      exact D.mergedSignatureGraph.loopless e (f.injective (Fin.ext heq)) }

/-- The straight-wire layout built from a fixed-endvertices ordering `f` of `G'_D` has
`maxVerticalCut` equal to `multiCutwidthOfOrdering D.mergedSignatureGraph f`
(`main.tex:483`). -/
theorem ofFixedEndverticesOrdering_maxVerticalCut (D : ZXDiagram)
    (f : VertexOrdering (ZXDiagram.MergedNode D.numSpiders))
    (hfix : IsFixedEndverticesOrdering .inputMerged .outputMerged f) :
    (ofFixedEndverticesOrdering D f hfix).maxVerticalCut =
      multiCutwidthOfOrdering D.mergedSignatureGraph f := by
  classical
  have hcard : Fintype.card (ZXDiagram.MergedNode D.numSpiders) = D.numSpiders + 2 :=
    card_mergedNode D.numSpiders
  have hcut_at : ∀ (c : ℕ) (hc : c < D.numSpiders + 1),
      (ofFixedEndverticesOrdering D f hfix).verticalCutCount c =
        multiCutwidthAt D.mergedSignatureGraph f (f.symm ⟨c, by omega⟩) := by
    intro c hc
    rw [verticalCutCount, multiCutwidthAt_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change segCrossCount [(f (D.mergeNode (D.src e))).1, (f (D.mergeNode (D.tgt e))).1] c =
      if D.mergedSignatureGraph.edgeCrosses f (f.symm ⟨c, by omega⟩) e then 1 else 0
    rw [segCrossCount, segCrossCount, Nat.add_zero]
    congr 1
    apply propext
    simp only [MultiGraph.edgeCrosses_iff, ZXDiagram.mergedSignatureGraph, Equiv.apply_symm_apply]
    change (min (f (D.mergeNode (D.src e))).1 (f (D.mergeNode (D.tgt e))).1 ≤ c ∧
      c < max (f (D.mergeNode (D.src e))).1 (f (D.mergeNode (D.tgt e))).1) ↔
      ((f (D.mergeNode (D.src e))).1 ≤ c ∧ c < (f (D.mergeNode (D.tgt e))).1) ∨
      ((f (D.mergeNode (D.tgt e))).1 ≤ c ∧ c < (f (D.mergeNode (D.src e))).1)
    omega
  apply le_antisymm
  · rw [maxVerticalCut_le_iff]
    intro c hc
    change c < D.numSpiders + 1 at hc
    rw [hcut_at c hc]
    exact multiCutwidthAt_le_multiCutwidthOfOrdering _ _ _
  · rw [multiCutwidthOfOrdering_le_iff]
    intro v
    by_cases hv : (f v).1 < D.numSpiders + 1
    · have hv_eq : f.symm ⟨(f v).1, by omega⟩ = v := by
        apply f.injective; rw [Equiv.apply_symm_apply]
      rw [← hv_eq, ← hcut_at (f v).1 hv]
      exact (ofFixedEndverticesOrdering D f hfix).verticalCutCount_le_maxVerticalCut hv
    · have hzero : multiCutwidthAt D.mergedSignatureGraph f v = 0 := by
        rw [multiCutwidthAt_eq_sum]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hnot : ¬ D.mergedSignatureGraph.edgeCrosses f v e := by
          rw [MultiGraph.edgeCrosses_iff]
          intro hcross
          have hlt := (f v).isLt
          rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩
          · have h2' := Fin.lt_def.mp h2
            have := (f (D.mergedSignatureGraph.tgt e)).isLt; omega
          · have h2' := Fin.lt_def.mp h2
            have := (f (D.mergedSignatureGraph.src e)).isLt; omega
        simp [hnot]
      rw [hzero]; exact Nat.zero_le _

/-- Every 2D no-vertical-wire layout `L` of `D` yields a fixed-endvertices ordering `f` of
`G'_D` whose multigraph cutwidth is at most `L.maxVerticalCut` (`main.tex:485-498`). -/
theorem exists_fixedEndverticesOrdering_le_maxVerticalCut (L : ZXLayout D) :
    ∃ f : VertexOrdering (ZXDiagram.MergedNode D.numSpiders),
      IsFixedEndverticesOrdering .inputMerged .outputMerged f ∧
      multiCutwidthOfOrdering D.mergedSignatureGraph f ≤ L.maxVerticalCut := by
  classical
  obtain ⟨L₁, hinj, hle₁⟩ := L.exists_strictOrder_layout_le
  let L₂ := L₁.straighten hinj
  have hle₂ : L₂.maxVerticalCut ≤ L.maxVerticalCut :=
    (L₁.straighten_maxVerticalCut_le hinj).trans hle₁
  let key : ZXDiagram.MergedNode D.numSpiders → ℕ := fun
    | .inputMerged => 0
    | .spider s => L₂.xCoord (.spider s)
    | .outputMerged => L₂.width
  have hkey_node : ∀ v : D.Node, key (D.mergeNode v) = L₂.xCoord v := by
    intro v; cases v with
    | input i => exact (L₂.input_x i).symm
    | spider s => rfl
    | output o => exact (L₂.output_x o).symm
  have hkey_inj : Function.Injective key := by
    intro a b heq
    cases a <;> cases b
    · rfl
    · have := L₂.spider_x_pos ‹_›; dsimp [key] at heq; omega
    · have := L₂.width_pos; dsimp [key] at heq; omega
    · have := L₂.spider_x_pos ‹_›; dsimp [key] at heq; omega
    · exact congrArg ZXDiagram.MergedNode.spider (hinj heq)
    · have := L₂.spider_x_lt ‹_›; dsimp [key] at heq; omega
    · have := L₂.width_pos; dsimp [key] at heq; omega
    · have := L₂.spider_x_lt ‹_›; dsimp [key] at heq; omega
    · rfl
  obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone key
  have hf_lt_iff : ∀ a b, f a < f b ↔ key a < key b := by
    intro a b
    constructor
    · intro hlt
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
      · exact not_lt_of_gt hlt (hf_mono b a hgt)
      · exact lt_irrefl _ (hkey_inj heq ▸ hlt)
    · exact fun hlt ↦ hf_mono a b hlt
  have hf_le_iff : ∀ a b, f a ≤ f b ↔ key a ≤ key b := fun a b ↦ by
    rw [← not_lt, ← not_lt, hf_lt_iff]
  have hfix : IsFixedEndverticesOrdering .inputMerged .outputMerged f := by
    rw [isFixedEndverticesOrdering_iff]
    intro v
    constructor
    · rw [hf_le_iff]; exact Nat.zero_le _
    · rw [hf_le_iff]
      cases v with
      | inputMerged => exact Nat.zero_le _
      | spider s => exact (L₂.spider_x_lt s).le
      | outputMerged => exact le_rfl
  refine ⟨f, hfix, le_trans ?_ hle₂⟩
  rw [multiCutwidthOfOrdering_le_iff]
  intro v
  cases v with
  | outputMerged =>
    have hzero : multiCutwidthAt D.mergedSignatureGraph f .outputMerged = 0 := by
      rw [multiCutwidthAt_eq_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot : ¬ D.mergedSignatureGraph.edgeCrosses f .outputMerged e := by
        rw [MultiGraph.edgeCrosses_iff]
        intro hcross
        have hfix' := isFixedEndverticesOrdering_iff.mp hfix
        rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact not_lt_of_ge (hfix' _).2 h2
        · exact not_lt_of_ge (hfix' _).2 h2
      simp [hnot]
    rw [hzero]; exact Nat.zero_le _
  | inputMerged =>
    have h0lt : 0 < L₂.width := L₂.width_pos
    refine le_trans ?_ (L₂.verticalCutCount_le_maxVerticalCut h0lt)
    rw [multiCutwidthAt_eq_sum, verticalCutCount]
    refine le_of_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
    change (if D.mergedSignatureGraph.edgeCrosses f .inputMerged e then 1 else 0) =
      segCrossCount [L₂.xCoord (D.src e), L₂.xCoord (D.tgt e)] 0
    rw [segCrossCount, segCrossCount, Nat.add_zero]
    congr 1
    apply propext
    simp only [MultiGraph.edgeCrosses_iff, ZXDiagram.mergedSignatureGraph, hf_le_iff, hf_lt_iff,
      hkey_node, key]
    omega
  | spider s =>
    have hslt : L₂.xCoord (.spider s) < L₂.width := L₂.spider_x_lt s
    refine le_trans ?_ (L₂.verticalCutCount_le_maxVerticalCut hslt)
    rw [multiCutwidthAt_eq_sum, verticalCutCount]
    refine le_of_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
    change (if D.mergedSignatureGraph.edgeCrosses f (.spider s) e then 1 else 0) =
      segCrossCount [L₂.xCoord (D.src e), L₂.xCoord (D.tgt e)] (L₂.xCoord (.spider s))
    rw [segCrossCount, segCrossCount, Nat.add_zero]
    congr 1
    apply propext
    simp only [MultiGraph.edgeCrosses_iff, ZXDiagram.mergedSignatureGraph, hf_le_iff, hf_lt_iff,
      hkey_node, key]
    omega

end ZXLayout

/-- Minimum maximum vertical cut over all 2D no-vertical-wire layouts of a ZX-diagram `D`
(`main.tex:475`). -/
noncomputable def minLayoutVerticalCut (D : ZXDiagram) : ℕ :=
  sInf {k : ℕ | ∃ L : ZXLayout D, L.maxVerticalCut ≤ k}

/-- **Theorem 2 (`\label{thm:cutwidth_equivalence}`, `main.tex:472-499`)**:
For every ZX-diagram `D`, the fixed-endvertices cutwidth of its boundary-merged signature
multigraph `G'_D` (with merged input `u` and merged output `w`) equals the minimum maximum number
of wires in any vertical cut over all no-vertical-wire 2D layouts of `D`. -/
theorem cutwidth_equivalence (D : ZXDiagram) :
    fixedEndverticesMultiCutwidth D.mergedSignatureGraph .inputMerged .outputMerged =
      minLayoutVerticalCut D := by
  have hne : (ZXDiagram.MergedNode.inputMerged : ZXDiagram.MergedNode D.numSpiders) ≠
      .outputMerged := fun h ↦ by cases h
  apply le_antisymm
  · obtain ⟨f₀, hfix₀⟩ := exists_fixedEndverticesOrdering hne
    have hLne : {k : ℕ | ∃ L : ZXLayout D, L.maxVerticalCut ≤ k}.Nonempty :=
      ⟨(ZXLayout.ofFixedEndverticesOrdering D f₀ hfix₀).maxVerticalCut,
        ZXLayout.ofFixedEndverticesOrdering D f₀ hfix₀, le_rfl⟩
    obtain ⟨L, hL⟩ := Nat.sInf_mem hLne
    obtain ⟨f, hfix, hcw⟩ := L.exists_fixedEndverticesOrdering_le_maxVerticalCut
    exact (fixedEndverticesMultiCutwidth_le_iff (M := D.mergedSignatureGraph) hne).mpr
      ⟨f, hfix, hcw.trans hL⟩
  · obtain ⟨f, hfix, hcw⟩ := exists_fixedEndverticesMultiCutwidth_eq
      (M := D.mergedSignatureGraph) hne
    refine Nat.sInf_le ⟨ZXLayout.ofFixedEndverticesOrdering D f hfix, ?_⟩
    rw [ZXLayout.ofFixedEndverticesOrdering_maxVerticalCut, hcw]

end Papers.arxiv_2407_10171
