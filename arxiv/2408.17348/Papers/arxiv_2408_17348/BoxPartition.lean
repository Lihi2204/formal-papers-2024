module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Heinlein, Sankaranarayanan
   Subramanian, Sergio Lucia, "Robust Model Predictive Control Exploiting Monotonicity
   Properties", arXiv:2408.17348 (v1), https://arxiv.org/abs/2408.17348, DOI:
   https://doi.org/10.1109/TAC.2025.3558137. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Hyperrectangle Partition Constraints, Binary Split Trees, and Grid Partitions

Formalizes the reachable-set partitioning constraints `h(x_k^{[1:μ_s]±}) ≤ 0` of Section III of
Heinlein, Subramanian, and Lucia (`arXiv:2408.17348v1`):

## Main declarations

1. **Subregion index endpoints and admissibility**: `Papers.arxiv_2408_17348.sFirst`,
   `Papers.arxiv_2408_17348.sLast`, `Papers.arxiv_2408_17348.IsBoxPartitionConstraint`,
   `Papers.arxiv_2408_17348.isBoxPartitionConstraint_fin1`,
   `Papers.arxiv_2408_17348.isBoxPartitionConstraint_zero_fin1`, and
   `Papers.arxiv_2408_17348.not_isBoxPartitionConstraint_zero_fin1`.
2. **Search-tree-like box partitions (Figure 2b)**: `Papers.arxiv_2408_17348.BoxSplitTree`,
   `Papers.arxiv_2408_17348.BoxSplitTree.evalBoxes`,
   `Papers.arxiv_2408_17348.BoxSplitTree.constraintFun`,
   `Papers.arxiv_2408_17348.BoxSplitTree.continuous_constraintFun`,
   `Papers.arxiv_2408_17348.BoxSplitTree.constraintFun_add`,
   `Papers.arxiv_2408_17348.BoxSplitTree.constraintFun_smul`,
   `Papers.arxiv_2408_17348.BoxSplitTree.constraintFun_evalBoxes_nonpos`, and
   `Papers.arxiv_2408_17348.isBoxPartitionConstraint_boxSplitTree`.
3. **Figure 1 four-subregion partition and Figure 2a grid-like partitions**:
   `Papers.arxiv_2408_17348.fig1PartitionTree`,
   `Papers.arxiv_2408_17348.SatisfiesFig1Constraints`,
   `Papers.arxiv_2408_17348.fig1PartitionTree_iff_satisfiesFig1Constraints`,
   `Papers.arxiv_2408_17348.slabSplitTree`, `Papers.arxiv_2408_17348.cartesianGridTree`, and
   `Papers.arxiv_2408_17348.cartesianGridTree_leafCount`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.17348v1`), Section III:
eq. (5h), Figure 1, Figure 2a, Figure 2b, and the explicit 4-subregion partition equations on
lines 951–955.
-/

public section

namespace Papers.arxiv_2408_17348

section BoxPartitions

/-- First subregion index `0 : Fin μ_s` when `μ_s ≠ 0`. -/
@[expose] def sFirst (μ_s : ℕ) [NeZero μ_s] : Fin μ_s := 0

/-- Last subregion index `⟨μ_s - 1, _⟩ : Fin μ_s` when `μ_s ≠ 0`. -/
@[expose] def sLast (μ_s : ℕ) [NeZero μ_s] : Fin μ_s := ⟨μ_s - 1, Nat.pred_lt (NeZero.ne μ_s)⟩

/-- Definitional unfolding of `sFirst`. -/
theorem sFirst_def (μ_s : ℕ) [NeZero μ_s] : sFirst μ_s = 0 := rfl

/-- Definitional unfolding of `sLast`. -/
theorem sLast_def (μ_s : ℕ) [NeZero μ_s] :
    sLast μ_s = ⟨μ_s - 1, Nat.pred_lt (NeZero.ne μ_s)⟩ := rfl

/-- Underlying natural-number value of `sFirst μ_s`. -/
@[simp, grind =] lemma val_sFirst (μ_s : ℕ) [NeZero μ_s] : (sFirst μ_s).val = 0 := rfl

/-- Underlying natural-number value of `sLast μ_s`. -/
@[simp, grind =] lemma val_sLast (μ_s : ℕ) [NeZero μ_s] : (sLast μ_s).val = μ_s - 1 := rfl

/-- Every index `s : Fin μ_s` satisfies `sFirst μ_s ≤ s`. -/
lemma sFirst_le (μ_s : ℕ) [NeZero μ_s] (s : Fin μ_s) : sFirst μ_s ≤ s := Fin.zero_le s

/-- Every index `s : Fin μ_s` satisfies `s ≤ sLast μ_s`. -/
lemma le_sLast (μ_s : ℕ) [NeZero μ_s] (s : Fin μ_s) : s ≤ sLast μ_s :=
  Nat.le_pred_of_lt s.isLt

/-- `sFirst μ_s ≤ sLast μ_s` holds for every nonzero `μ_s`. -/
lemma sFirst_le_sLast (μ_s : ℕ) [NeZero μ_s] : sFirst μ_s ≤ sLast μ_s :=
  sFirst_le μ_s (sLast μ_s)

/-- Admissible box-partition inequality constraint `h` on `μ_s` hyperrectangles: `h boxes ≤ 0`
implies `x^{s-} ≤ x^{s+}` and `[x^{1-}, x^{\mu_s+}] = ⋃ s, [x^{s-}, x^{s+}]`, and degenerate point
partitions `(x₀, x₀)` satisfy `h (fun _ ↦ (x₀, x₀)) ≤ 0`. -/
def IsBoxPartitionConstraint {n_x μ_s n_h : ℕ} [NeZero μ_s]
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) : Prop :=
  (∀ boxes, h boxes ≤ 0 → (∀ s, (boxes s).1 ≤ (boxes s).2) ∧
    Set.Icc (boxes (sFirst μ_s)).1 (boxes (sLast μ_s)).2 =
      ⋃ s, Set.Icc (boxes s).1 (boxes s).2) ∧
  ∀ x₀ : Fin n_x → ℝ, h (fun _ ↦ (x₀, x₀)) ≤ 0

/-- Definitional unfolding of `IsBoxPartitionConstraint`. -/
theorem isBoxPartitionConstraint_def {n_x μ_s n_h : ℕ} [NeZero μ_s]
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) :
    IsBoxPartitionConstraint h =
      ((∀ boxes, h boxes ≤ 0 → (∀ s, (boxes s).1 ≤ (boxes s).2) ∧
        Set.Icc (boxes (sFirst μ_s)).1 (boxes (sLast μ_s)).2 =
          ⋃ s, Set.Icc (boxes s).1 (boxes s).2) ∧
      ∀ x₀ : Fin n_x → ℝ, h (fun _ ↦ (x₀, x₀)) ≤ 0) := by rfl

/-- Characterization of `IsBoxPartitionConstraint`. -/
@[simp, grind =] theorem isBoxPartitionConstraint_iff {n_x μ_s n_h : ℕ} [NeZero μ_s]
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) :
    IsBoxPartitionConstraint h ↔
      (∀ boxes, h boxes ≤ 0 → (∀ s, (boxes s).1 ≤ (boxes s).2) ∧
        Set.Icc (boxes (sFirst μ_s)).1 (boxes (sLast μ_s)).2 =
          ⋃ s, Set.Icc (boxes s).1 (boxes s).2) ∧
      ∀ x₀ : Fin n_x → ℝ, h (fun _ ↦ (x₀, x₀)) ≤ 0 := Iff.rfl

section BoxPartitionProps
variable {n_x μ_s n_h : ℕ} [NeZero μ_s]
  {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}

/-- Subbox ordering projection from `IsBoxPartitionConstraint`. -/
theorem IsBoxPartitionConstraint.sub_le (hh : IsBoxPartitionConstraint h)
    {boxes : Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)} (hbox : h boxes ≤ 0) (s : Fin μ_s) :
    (boxes s).1 ≤ (boxes s).2 := (hh.1 boxes hbox).1 s

/-- Outer hyperrectangle covering identity from `IsBoxPartitionConstraint`. -/
theorem IsBoxPartitionConstraint.outer_cover (hh : IsBoxPartitionConstraint h)
    {boxes : Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)} (hbox : h boxes ≤ 0) :
    Set.Icc (boxes (sFirst μ_s)).1 (boxes (sLast μ_s)).2 =
      ⋃ s, Set.Icc (boxes s).1 (boxes s).2 := (hh.1 boxes hbox).2

/-- Degenerate point-partition feasibility from `IsBoxPartitionConstraint`. -/
theorem IsBoxPartitionConstraint.const_feasible (hh : IsBoxPartitionConstraint h)
    (x₀ : Fin n_x → ℝ) : h (fun _ ↦ (x₀, x₀)) ≤ 0 := hh.2 x₀

/-- Subregion membership witness from `IsBoxPartitionConstraint`. -/
theorem IsBoxPartitionConstraint.exists_mem_Icc (hh : IsBoxPartitionConstraint h)
    {boxes : Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)} (hbox : h boxes ≤ 0)
    {x : Fin n_x → ℝ} (hx : x ∈ Set.Icc (boxes (sFirst μ_s)).1 (boxes (sLast μ_s)).2) :
    ∃ s, x ∈ Set.Icc (boxes s).1 (boxes s).2 :=
  Set.mem_iUnion.mp ((hh.outer_cover hbox) ▸ hx)

/-- Each subregion `[x^{s-}, x^{s+}]` lies in `[x^{1-}, x^{\mu_s+}]` whenever `h boxes ≤ 0`. -/
theorem IsBoxPartitionConstraint.subbox_subset_outer (hh : IsBoxPartitionConstraint h)
    {boxes : Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)} (hbox : h boxes ≤ 0) (s : Fin μ_s) :
    Set.Icc (boxes s).1 (boxes s).2 ⊆ Set.Icc (boxes (sFirst μ_s)).1 (boxes (sLast μ_s)).2 := by
  rw [hh.outer_cover hbox]; exact Set.subset_iUnion (fun s ↦ Set.Icc (boxes s).1 (boxes s).2) s

/-- Outer endpoint ordering `(boxes (sFirst μ_s)).1 ≤ (boxes (sLast μ_s)).2` from `h boxes ≤ 0`. -/
theorem IsBoxPartitionConstraint.outer_le (hh : IsBoxPartitionConstraint h)
    {boxes : Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)} (hbox : h boxes ≤ 0) :
    (boxes (sFirst μ_s)).1 ≤ (boxes (sLast μ_s)).2 :=
  have hmem := hh.subbox_subset_outer hbox (sFirst μ_s)
    (Set.left_mem_Icc.mpr (hh.sub_le hbox (sFirst μ_s)))
  hmem.1.trans hmem.2

end BoxPartitionProps

/-- Canonical single-region (`μ_s = 1`) box-partition constraint `x^{0-} - x^{0+} ≤ 0`. -/
theorem isBoxPartitionConstraint_fin1 {n_x : ℕ} :
    IsBoxPartitionConstraint (fun boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ) ↦
      (boxes (sFirst 1)).1 - (boxes (sLast 1)).2) := by
  refine ⟨fun boxes hbox ↦ ⟨fun s ↦ ?_, ?_⟩, fun x₀ ↦ by simp⟩
  · rw [Subsingleton.elim s (sFirst 1)]; intro i; exact sub_nonpos.mp (hbox i)
  · ext x; simp [sFirst_def, sLast_def]

/-- For `μ_s = 1` and `n_x = 0`, `fun _ ↦ (0 : Fin 1 → ℝ)` satisfies `IsBoxPartitionConstraint`. -/
theorem isBoxPartitionConstraint_zero_fin1 :
    IsBoxPartitionConstraint (n_x := 0) (μ_s := 1) (n_h := 1) (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ ⟨fun _ i ↦ i.elim0, by ext x; simp⟩, fun _ ↦ le_rfl⟩

/-- Whenever `n_x ≠ 0`, `fun _ ↦ (0 : Fin 1 → ℝ)` fails `IsBoxPartitionConstraint`. -/
theorem not_isBoxPartitionConstraint_zero_fin1 {n_x : ℕ} [NeZero n_x] :
    ¬ IsBoxPartitionConstraint (n_x := n_x) (μ_s := 1) (n_h := 1) (fun _ ↦ 0) := by
  intro hh
  have hle := hh.sub_le (boxes := fun _ ↦ (fun _ ↦ 1, fun _ ↦ 0)) le_rfl (sFirst 1) 0
  norm_num at hle

/-- Recursive binary search-tree (k-d tree) partition of a hyperrectangle in `ℝ^{n_x}`
(Figure 2b). -/
inductive BoxSplitTree (n_x : ℕ) : Type
  | leaf : BoxSplitTree n_x
  | node (coord : Fin n_x) (left right : BoxSplitTree n_x) : BoxSplitTree n_x

/-- Number of leaf hyperrectangles in a `BoxSplitTree`. -/
@[expose] def BoxSplitTree.leafCount {n_x : ℕ} : BoxSplitTree n_x → ℕ
  | .leaf => 1
  | .node _ left right => left.leafCount + right.leafCount

/-- Leaf count of `BoxSplitTree.leaf`. -/
@[simp, grind =] lemma BoxSplitTree.leafCount_leaf {n_x : ℕ} :
    (BoxSplitTree.leaf : BoxSplitTree n_x).leafCount = 1 := rfl

/-- Leaf count of `BoxSplitTree.node`. -/
@[simp, grind =] lemma BoxSplitTree.leafCount_node {n_x : ℕ}
    (j : Fin n_x) (left right : BoxSplitTree n_x) :
    (BoxSplitTree.node j left right).leafCount = left.leafCount + right.leafCount := rfl

/-- Every `BoxSplitTree` has at least one leaf. -/
lemma BoxSplitTree.leafCount_pos {n_x : ℕ} (t : BoxSplitTree n_x) : 0 < t.leafCount := by
  induction t with | leaf => exact Nat.one_pos | node _ _ _ ihl _ => exact Nat.add_pos_left ihl _

/-- `NeZero` instance for `t.leafCount`. -/
instance BoxSplitTree.instNeZeroLeafCount {n_x : ℕ} (t : BoxSplitTree n_x) :
    NeZero t.leafCount := ⟨Nat.pos_iff_ne_zero.mp t.leafCount_pos⟩

/-- Midpoint recursive box evaluation of `t : BoxSplitTree n_x` on `[xL, xU]`. -/
noncomputable def BoxSplitTree.evalBoxes {n_x : ℕ} :
    (t : BoxSplitTree n_x) → (Fin n_x → ℝ) → (Fin n_x → ℝ) →
      Fin t.leafCount → (Fin n_x → ℝ) × (Fin n_x → ℝ)
  | .leaf, xL, xU => fun _ ↦ (xL, xU)
  | .node j left right, xL, xU =>
      let mid := (xL j + xU j) / 2
      Fin.addCases (motive := fun _ ↦ (Fin n_x → ℝ) × (Fin n_x → ℝ))
        (left.evalBoxes xL (Function.update xU j mid))
        (right.evalBoxes (Function.update xL j mid) xU)

/-- Evaluation of `BoxSplitTree.leaf`. -/
@[simp, grind =] lemma BoxSplitTree.evalBoxes_leaf {n_x : ℕ} (xL xU : Fin n_x → ℝ) :
    (BoxSplitTree.leaf : BoxSplitTree n_x).evalBoxes xL xU = fun _ ↦ (xL, xU) := by rfl

/-- Evaluation of `BoxSplitTree.node`. -/
@[simp, grind =] lemma BoxSplitTree.evalBoxes_node {n_x : ℕ}
    (j : Fin n_x) (left right : BoxSplitTree n_x) (xL xU : Fin n_x → ℝ) :
    (BoxSplitTree.node j left right).evalBoxes xL xU =
      Fin.addCases (motive := fun _ ↦ (Fin n_x → ℝ) × (Fin n_x → ℝ))
        (left.evalBoxes xL (Function.update xU j ((xL j + xU j) / 2)))
        (right.evalBoxes (Function.update xL j ((xL j + xU j) / 2)) xU) := by rfl

private lemma castAdd_sFirst {m n : ℕ} [NeZero m] [NeZero (m + n)] :
    Fin.castAdd n (sFirst m) = sFirst (m + n) := by ext; rfl

private lemma natAdd_sLast {m n : ℕ} [NeZero n] [NeZero (m + n)] :
    Fin.natAdd m (sLast n) = sLast (m + n) := by
  ext; simp only [Fin.val_natAdd, val_sLast]; have hn : 0 < n := NeZero.pos n; omega

/-- Lower corner of the first leaf of `t.evalBoxes xL xU` equals `xL`. -/
lemma BoxSplitTree.evalBoxes_first_fst {n_x : ℕ} (t : BoxSplitTree n_x) (xL xU : Fin n_x → ℝ) :
    (t.evalBoxes xL xU (sFirst t.leafCount)).1 = xL := by
  induction t generalizing xL xU with
  | leaf => rfl
  | node j left right ihl _ =>
      rw [evalBoxes_node]
      change (Fin.addCases (motive := fun _ ↦ (Fin n_x → ℝ) × (Fin n_x → ℝ))
        (left.evalBoxes xL (Function.update xU j ((xL j + xU j) / 2)))
        (right.evalBoxes (Function.update xL j ((xL j + xU j) / 2)) xU)
        (sFirst (left.leafCount + right.leafCount))).1 = xL
      rw [← castAdd_sFirst, Fin.addCases_left]
      exact ihl xL _

/-- Upper corner of the last leaf of `t.evalBoxes xL xU` equals `xU`. -/
lemma BoxSplitTree.evalBoxes_last_snd {n_x : ℕ} (t : BoxSplitTree n_x) (xL xU : Fin n_x → ℝ) :
    (t.evalBoxes xL xU (sLast t.leafCount)).2 = xU := by
  induction t generalizing xL xU with
  | leaf => rfl
  | node j left right _ ihr =>
      rw [evalBoxes_node]
      change (Fin.addCases (motive := fun _ ↦ (Fin n_x → ℝ) × (Fin n_x → ℝ))
        (left.evalBoxes xL (Function.update xU j ((xL j + xU j) / 2)))
        (right.evalBoxes (Function.update xL j ((xL j + xU j) / 2)) xU)
        (sLast (left.leafCount + right.leafCount))).2 = xU
      rw [← natAdd_sLast, Fin.addCases_right]
      exact ihr _ xU

/-- Number of scalar affine inequality constraints generated by a `BoxSplitTree`. -/
@[expose] def BoxSplitTree.constraintDim {n_x : ℕ} : BoxSplitTree n_x → ℕ
  | .leaf => n_x
  | .node _ left right =>
      left.constraintDim + right.constraintDim + 2 + n_x + n_x + n_x + n_x

/-- Constraint dimension of `BoxSplitTree.leaf`. -/
@[simp, grind =] lemma BoxSplitTree.constraintDim_leaf {n_x : ℕ} :
    (BoxSplitTree.leaf : BoxSplitTree n_x).constraintDim = n_x := rfl

/-- Constraint dimension of `BoxSplitTree.node`. -/
@[simp, grind =] lemma BoxSplitTree.constraintDim_node {n_x : ℕ}
    (j : Fin n_x) (left right : BoxSplitTree n_x) :
    (BoxSplitTree.node j left right).constraintDim =
      left.constraintDim + right.constraintDim + 2 + n_x + n_x + n_x + n_x := rfl

/-- Explicit affine inequality constraint map `t.constraintFun` for a binary split tree `t`. -/
def BoxSplitTree.constraintFun {n_x : ℕ} :
    (t : BoxSplitTree n_x) →
      (Fin t.leafCount → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin t.constraintDim → ℝ)
  | .leaf, boxes => fun i ↦ (boxes (sFirst 1)).1 i - (boxes (sFirst 1)).2 i
  | .node j left right, boxes =>
      let L := left.leafCount; let R := right.leafCount
      let lB : Fin L → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.castAdd R s)
      let rB : Fin R → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.natAdd L s)
      let aL := (lB (sFirst L)).1; let bL := (lB (sLast L)).2
      let aR := (rB (sFirst R)).1; let bR := (rB (sLast R)).2
      let addC {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) : Fin (a + b) → ℝ :=
        fun k ↦ Fin.addCases (motive := fun _ ↦ ℝ) u v k
      addC (addC (addC (addC (addC (addC (left.constraintFun lB) (right.constraintFun rB))
        (![bL j - aR j, aR j - bL j] : Fin 2 → ℝ))
        (fun i ↦ if i = j then 0 else aL i - aR i))
        (fun i ↦ if i = j then 0 else aR i - aL i))
        (fun i ↦ if i = j then 0 else bL i - bR i))
        (fun i ↦ if i = j then 0 else bR i - bL i)

/-- Constraint evaluation on `BoxSplitTree.leaf`. -/
@[simp, grind =] lemma BoxSplitTree.constraintFun_leaf {n_x : ℕ}
    (boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ)) :
    (BoxSplitTree.leaf : BoxSplitTree n_x).constraintFun boxes =
      fun i ↦ (boxes (sFirst 1)).1 i - (boxes (sFirst 1)).2 i := by rfl

/-- Constraint evaluation on `BoxSplitTree.node`. -/
@[simp, grind =] lemma BoxSplitTree.constraintFun_node {n_x : ℕ}
    (j : Fin n_x) (left right : BoxSplitTree n_x)
    (boxes : Fin (BoxSplitTree.node j left right).leafCount → (Fin n_x → ℝ) × (Fin n_x → ℝ)) :
    (BoxSplitTree.node j left right).constraintFun boxes =
      let L := left.leafCount; let R := right.leafCount
      let lB : Fin L → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.castAdd R s)
      let rB : Fin R → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.natAdd L s)
      let aL := (lB (sFirst L)).1; let bL := (lB (sLast L)).2
      let aR := (rB (sFirst R)).1; let bR := (rB (sLast R)).2
      let addC {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) : Fin (a + b) → ℝ :=
        fun k ↦ Fin.addCases (motive := fun _ ↦ ℝ) u v k
      addC (addC (addC (addC (addC (addC (left.constraintFun lB) (right.constraintFun rB))
        (![bL j - aR j, aR j - bL j] : Fin 2 → ℝ))
        (fun i ↦ if i = j then 0 else aL i - aR i))
        (fun i ↦ if i = j then 0 else aR i - aL i))
        (fun i ↦ if i = j then 0 else bL i - bR i))
        (fun i ↦ if i = j then 0 else bR i - bL i) := by rfl

private lemma continuous_addCases {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {f : X → Fin a → ℝ} {g : X → Fin b → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x k ↦ Fin.addCases (motive := fun _ ↦ ℝ) (f x) (g x) k) := by
  have h1 : ∀ i, Continuous fun x ↦ f x i := fun i ↦ (continuous_apply i).comp hf
  have h2 : ∀ j, Continuous fun x ↦ g x j := fun j ↦ (continuous_apply j).comp hg
  refine continuous_pi fun k ↦ Fin.addCases (motive := fun k ↦
      Continuous (fun x ↦ Fin.addCases (motive := fun _ ↦ ℝ) (f x) (g x) k))
    (fun i ↦ by simpa only [Fin.addCases_left] using h1 i)
    (fun j ↦ by simpa only [Fin.addCases_right] using h2 j) k

private lemma continuous_boxFst {m n : ℕ} (s : Fin m) (i : Fin n) :
    Continuous (fun a : Fin m → (Fin n → ℝ) × (Fin n → ℝ) ↦ (a s).1 i) :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_apply s))

private lemma continuous_boxSnd {m n : ℕ} (s : Fin m) (i : Fin n) :
    Continuous (fun a : Fin m → (Fin n → ℝ) × (Fin n → ℝ) ↦ (a s).2 i) :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_apply s))

/-- Continuity of `BoxSplitTree.constraintFun`. -/
theorem BoxSplitTree.continuous_constraintFun {n_x : ℕ} (t : BoxSplitTree n_x) :
    Continuous t.constraintFun := by
  induction t with
  | leaf =>
      refine continuous_pi fun i ↦ ?_
      dsimp only [BoxSplitTree.constraintFun]
      exact (continuous_boxFst (sFirst 1) i).sub (continuous_boxSnd (sLast 1) i)
  | node j left right ihl ihr =>
      rw [funext (constraintFun_node j left right)]; dsimp only
      refine continuous_addCases (continuous_addCases (continuous_addCases (continuous_addCases
        (continuous_addCases (continuous_addCases
          (ihl.comp (continuous_pi fun _ ↦ continuous_apply _))
          (ihr.comp (continuous_pi fun _ ↦ continuous_apply _)))
        (continuous_pi fun k : Fin 2 ↦ by
          fin_cases k
          · exact (continuous_boxSnd _ j).sub (continuous_boxFst _ j)
          · exact (continuous_boxFst _ j).sub (continuous_boxSnd _ j)))
        (continuous_pi fun i : Fin n_x ↦ by
          by_cases h : i = j <;> simp only [h, ↓reduceIte]
          · exact continuous_const
          · exact (continuous_boxFst _ i).sub (continuous_boxFst _ i)))
        (continuous_pi fun i : Fin n_x ↦ by
          by_cases h : i = j <;> simp only [h, ↓reduceIte]
          · exact continuous_const
          · exact (continuous_boxFst _ i).sub (continuous_boxFst _ i)))
        (continuous_pi fun i : Fin n_x ↦ by
          by_cases h : i = j <;> simp only [h, ↓reduceIte]
          · exact continuous_const
          · exact (continuous_boxSnd _ i).sub (continuous_boxSnd _ i)))
        (continuous_pi fun i : Fin n_x ↦ by
          by_cases h : i = j <;> simp only [h, ↓reduceIte]
          · exact continuous_const
          · exact (continuous_boxSnd _ i).sub (continuous_boxSnd _ i))

/-- Additivity (linearity) of `BoxSplitTree.constraintFun`. -/
theorem BoxSplitTree.constraintFun_add {n_x : ℕ} (t : BoxSplitTree n_x)
    (b₁ b₂ : Fin t.leafCount → (Fin n_x → ℝ) × (Fin n_x → ℝ)) :
    t.constraintFun (b₁ + b₂) = t.constraintFun b₁ + t.constraintFun b₂ := by
  induction t with
  | leaf =>
      ext i
      change ((b₁ (sFirst 1)).1 i + (b₂ (sFirst 1)).1 i) -
        ((b₁ (sFirst 1)).2 i + (b₂ (sFirst 1)).2 i) =
        ((b₁ (sFirst 1)).1 i - (b₁ (sFirst 1)).2 i) +
        ((b₂ (sFirst 1)).1 i - (b₂ (sFirst 1)).2 i)
      ring
  | node j left right ihl ihr =>
      ext k
      change (BoxSplitTree.node j left right).constraintFun (b₁ + b₂) k =
        (BoxSplitTree.node j left right).constraintFun b₁ k +
        (BoxSplitTree.node j left right).constraintFun b₂ k
      rw [constraintFun_node, constraintFun_node, constraintFun_node]
      have hl : (fun s ↦ (b₁ + b₂) (Fin.castAdd right.leafCount s)) =
          (fun s ↦ b₁ (Fin.castAdd right.leafCount s)) +
          (fun s ↦ b₂ (Fin.castAdd right.leafCount s)) := rfl
      have hr : (fun s ↦ (b₁ + b₂) (Fin.natAdd left.leafCount s)) =
          (fun s ↦ b₁ (Fin.natAdd left.leafCount s)) +
          (fun s ↦ b₂ (Fin.natAdd left.leafCount s)) := rfl
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_right]; split_ifs <;> [simp; exact add_sub_add_comm _ _ _ _]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs <;> [simp; exact add_sub_add_comm _ _ _ _]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs <;> [simp; exact add_sub_add_comm _ _ _ _]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs <;> [simp; exact add_sub_add_comm _ _ _ _]) k
      refine Fin.addCases (fun k ↦ ?_) (fun m ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        fin_cases m <;> exact add_sub_add_comm _ _ _ _) k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [Fin.addCases_left, hl, ihl]; rfl
      · simp only [Fin.addCases_left, Fin.addCases_right]; rw [hr, ihr]; rfl

/-- Scalar homogeneity (linearity) of `BoxSplitTree.constraintFun`. -/
theorem BoxSplitTree.constraintFun_smul {n_x : ℕ} (t : BoxSplitTree n_x) (c : ℝ)
    (b : Fin t.leafCount → (Fin n_x → ℝ) × (Fin n_x → ℝ)) :
    t.constraintFun (c • b) = c • t.constraintFun b := by
  induction t with
  | leaf =>
      ext i
      change (c * (b (sFirst 1)).1 i) - (c * (b (sFirst 1)).2 i) =
        c * ((b (sFirst 1)).1 i - (b (sFirst 1)).2 i)
      ring
  | node j left right ihl ihr =>
      ext k
      change (BoxSplitTree.node j left right).constraintFun (c • b) k =
        c * (BoxSplitTree.node j left right).constraintFun b k
      rw [constraintFun_node, constraintFun_node]
      have hl : (fun s ↦ (c • b) (Fin.castAdd right.leafCount s)) =
          c • (fun s ↦ b (Fin.castAdd right.leafCount s)) := rfl
      have hr : (fun s ↦ (c • b) (Fin.natAdd left.leafCount s)) =
          c • (fun s ↦ b (Fin.natAdd left.leafCount s)) := rfl
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_right]; split_ifs <;> [simp; exact (mul_sub c _ _).symm]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs <;> [simp; exact (mul_sub c _ _).symm]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs <;> [simp; exact (mul_sub c _ _).symm]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs <;> [simp; exact (mul_sub c _ _).symm]) k
      refine Fin.addCases (fun k ↦ ?_) (fun m ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        fin_cases m <;> exact (mul_sub c _ _).symm) k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [Fin.addCases_left, hl, ihl]; rfl
      · simp only [Fin.addCases_left, Fin.addCases_right]; rw [hr, ihr]; rfl

/-- Recursive midpoint evaluation `t.evalBoxes xL xU` satisfies `t.constraintFun ≤ 0` whenever
`xL ≤ xU`. -/
theorem BoxSplitTree.constraintFun_evalBoxes_nonpos {n_x : ℕ} (t : BoxSplitTree n_x)
    {xL xU : Fin n_x → ℝ} (hx : xL ≤ xU) : t.constraintFun (t.evalBoxes xL xU) ≤ 0 := by
  induction t generalizing xL xU with
  | leaf => intro i; exact sub_nonpos.mpr (hx i)
  | node j left right ihl ihr =>
      set mid := (xL j + xU j) / 2
      have hxL : xL ≤ Function.update xU j mid := fun i ↦ by
        rcases eq_or_ne i j with rfl | hi
        · simp only [Function.update_self, mid]; linarith [hx i]
        · simp only [Function.update_of_ne hi]; exact hx i
      have hxU : Function.update xL j mid ≤ xU := fun i ↦ by
        rcases eq_or_ne i j with rfl | hi
        · simp only [Function.update_self, mid]; linarith [hx i]
        · simp only [Function.update_of_ne hi]; exact hx i
      have hL : (fun s ↦ (BoxSplitTree.node j left right).evalBoxes xL xU (Fin.castAdd _ s)) =
          left.evalBoxes xL (Function.update xU j mid) := by ext s <;> simp [mid]
      have hR : (fun s ↦ (BoxSplitTree.node j left right).evalBoxes xL xU (Fin.natAdd _ s)) =
          right.evalBoxes (Function.update xL j mid) xU := by ext s <;> simp [mid]
      have h1 : ((BoxSplitTree.node j left right).evalBoxes xL xU
          (Fin.castAdd right.leafCount (sFirst left.leafCount))).1 = xL := by
        rw [castAdd_sFirst]; exact (BoxSplitTree.node j left right).evalBoxes_first_fst xL xU
      have h2 : ((BoxSplitTree.node j left right).evalBoxes xL xU
          (Fin.natAdd left.leafCount (sLast right.leafCount))).2 = xU := by
        rw [natAdd_sLast]; exact (BoxSplitTree.node j left right).evalBoxes_last_snd xL xU
      have h3 : ((BoxSplitTree.node j left right).evalBoxes xL xU
          (Fin.castAdd right.leafCount (sLast left.leafCount))).2 =
          Function.update xU j mid := by
        rw [congr_arg Prod.snd (congr_fun hL (sLast left.leafCount))]
        exact left.evalBoxes_last_snd xL _
      have h4 : ((BoxSplitTree.node j left right).evalBoxes xL xU
          (Fin.natAdd left.leafCount (sFirst right.leafCount))).1 =
          Function.update xL j mid := by
        rw [congr_arg Prod.fst (congr_fun hR (sFirst right.leafCount))]
        exact right.evalBoxes_first_fst _ xU
      intro k; rw [Pi.zero_apply, constraintFun_node]; dsimp only; rw [h1, h2, h3, h4, hL, hR]
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_right]
        split_ifs with hi <;> [simp; simp [Function.update_of_ne hi]]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs with hi <;> [simp; simp [Function.update_of_ne hi]]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs with hi <;> [simp; simp [Function.update_of_ne hi]]) k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]
        split_ifs with hi <;> [simp; simp [Function.update_of_ne hi]]) k
      refine Fin.addCases (fun k ↦ ?_) (fun m ↦ by
        simp only [Fin.addCases_left, Fin.addCases_right]; fin_cases m <;> simp [mid]) k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [Fin.addCases_left]; exact ihl hxL i
      · simp only [Fin.addCases_left, Fin.addCases_right]; exact ihr hxU i

private lemma Icc_union_Icc_of_split {n_x : ℕ} {aL bL aR bR : Fin n_x → ℝ} (j : Fin n_x)
    (hL : aL ≤ bL) (hR : aR ≤ bR) (hj : bL j = aR j)
    (hface : ∀ i ≠ j, aL i = aR i ∧ bL i = bR i) :
    Set.Icc aL bR = Set.Icc aL bL ∪ Set.Icc aR bR := by
  ext x; simp only [Set.mem_Icc, Set.mem_union]; constructor
  · rintro ⟨hax, hxb⟩
    rcases le_total (x j) (bL j) with hxj | hxj
    · refine Or.inl ⟨hax, fun i ↦ ?_⟩
      by_cases hi : i = j
      · exact hi ▸ hxj
      · exact (hface i hi).2 ▸ hxb i
    · refine Or.inr ⟨fun i ↦ ?_, hxb⟩
      by_cases hi : i = j
      · exact hi ▸ (hj ▸ hxj)
      · exact (hface i hi).1 ▸ hax i
  · rintro (⟨hax, hxb⟩ | ⟨hax, hxb⟩)
    · refine ⟨hax, fun i ↦ ?_⟩
      by_cases hi : i = j
      · exact hi ▸ ((hxb j).trans (hj ▸ hR j))
      · exact (hface i hi).2 ▸ hxb i
    · refine ⟨fun i ↦ ?_, hxb⟩
      by_cases hi : i = j
      · exact hi ▸ ((hL j).trans (hj ▸ hax j))
      · exact (hface i hi).1 ▸ hax i

private lemma constraintFun_node_nonpos_iff {n_x : ℕ} (j : Fin n_x)
    (left right : BoxSplitTree n_x)
    (boxes : Fin (BoxSplitTree.node j left right).leafCount → (Fin n_x → ℝ) × (Fin n_x → ℝ)) :
    (BoxSplitTree.node j left right).constraintFun boxes ≤ 0 ↔
      let L := left.leafCount; let R := right.leafCount
      let lB : Fin L → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.castAdd R s)
      let rB : Fin R → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.natAdd L s)
      left.constraintFun lB ≤ 0 ∧ right.constraintFun rB ≤ 0 ∧
        (lB (sLast L)).2 j = (rB (sFirst R)).1 j ∧
        ∀ i ≠ j, (lB (sFirst L)).1 i = (rB (sFirst R)).1 i ∧
          (lB (sLast L)).2 i = (rB (sLast R)).2 i := by
  set L := left.leafCount; set R := right.leafCount
  let lB : Fin L → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.castAdd R s)
  let rB : Fin R → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.natAdd L s)
  constructor
  · intro hbox
    have hbox' : ∀ k, (BoxSplitTree.node j left right).constraintFun boxes k ≤ 0 := hbox
    simp_rw [BoxSplitTree.constraintFun_node] at hbox'
    have hLc : left.constraintFun lB ≤ 0 := fun i ↦ by
      simpa [lB] using hbox' (Fin.castAdd n_x (Fin.castAdd n_x (Fin.castAdd n_x
        (Fin.castAdd n_x (Fin.castAdd 2 (Fin.castAdd right.constraintDim i))))))
    have hRc : right.constraintFun rB ≤ 0 := fun i ↦ by
      simpa [rB] using hbox' (Fin.castAdd n_x (Fin.castAdd n_x (Fin.castAdd n_x
        (Fin.castAdd n_x (Fin.castAdd 2 (Fin.natAdd left.constraintDim i))))))
    have hj : (lB (sLast L)).2 j = (rB (sFirst R)).1 j := by
      have h0 := hbox' (Fin.castAdd n_x (Fin.castAdd n_x (Fin.castAdd n_x
        (Fin.castAdd n_x (Fin.natAdd (left.constraintDim + right.constraintDim) 0)))))
      have h1 := hbox' (Fin.castAdd n_x (Fin.castAdd n_x (Fin.castAdd n_x
        (Fin.castAdd n_x (Fin.natAdd (left.constraintDim + right.constraintDim) 1)))))
      simp only [Fin.addCases_right, Fin.addCases_left] at h0 h1
      change (lB (sLast L)).2 j - (rB (sFirst R)).1 j ≤ 0 at h0
      change (rB (sFirst R)).1 j - (lB (sLast L)).2 j ≤ 0 at h1
      linarith
    have hface : ∀ i ≠ j, (lB (sFirst L)).1 i = (rB (sFirst R)).1 i ∧
        (lB (sLast L)).2 i = (rB (sLast R)).2 i := fun i hij ↦ by
      have ha1 := hbox' (Fin.castAdd n_x (Fin.castAdd n_x (Fin.castAdd n_x
        (Fin.natAdd (left.constraintDim + right.constraintDim + 2) i))))
      have ha2 := hbox' (Fin.castAdd n_x (Fin.castAdd n_x
        (Fin.natAdd (left.constraintDim + right.constraintDim + 2 + n_x) i)))
      have hb1 := hbox' (Fin.castAdd n_x
        (Fin.natAdd (left.constraintDim + right.constraintDim + 2 + n_x + n_x) i))
      have hb2 := hbox'
        (Fin.natAdd (left.constraintDim + right.constraintDim + 2 + n_x + n_x + n_x) i)
      simp only [Fin.addCases_right, Fin.addCases_left, ite_eq_right hij] at ha1 ha2 hb1 hb2
      change (lB (sFirst L)).1 i - (rB (sFirst R)).1 i ≤ 0 at ha1
      change (rB (sFirst R)).1 i - (lB (sFirst L)).1 i ≤ 0 at ha2
      change (lB (sLast L)).2 i - (rB (sLast R)).2 i ≤ 0 at hb1
      change (rB (sLast R)).2 i - (lB (sLast L)).2 i ≤ 0 at hb2
      exact ⟨by linarith, by linarith⟩
    exact ⟨hLc, hRc, hj, hface⟩
  · rintro ⟨hLc, hRc, hj, hface⟩ k
    rw [Pi.zero_apply, BoxSplitTree.constraintFun_node]
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
      simp only [Fin.addCases_right]; split_ifs with hi
      · exact le_rfl
      · change (rB (sLast R)).2 i - (lB (sLast L)).2 i ≤ 0; linarith [(hface i hi).2]) k
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
      simp only [Fin.addCases_left, Fin.addCases_right]; split_ifs with hi
      · exact le_rfl
      · change (lB (sLast L)).2 i - (rB (sLast R)).2 i ≤ 0; linarith [(hface i hi).2]) k
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
      simp only [Fin.addCases_left, Fin.addCases_right]; split_ifs with hi
      · exact le_rfl
      · change (rB (sFirst R)).1 i - (lB (sFirst L)).1 i ≤ 0; linarith [(hface i hi).1]) k
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ by
      simp only [Fin.addCases_left, Fin.addCases_right]; split_ifs with hi
      · exact le_rfl
      · change (lB (sFirst L)).1 i - (rB (sFirst R)).1 i ≤ 0; linarith [(hface i hi).1]) k
    refine Fin.addCases (fun k ↦ ?_) (fun m ↦ by
      simp only [Fin.addCases_left, Fin.addCases_right]
      fin_cases m
      · change (lB (sLast L)).2 j - (rB (sFirst R)).1 j ≤ 0; linarith
      · change (rB (sFirst R)).1 j - (lB (sLast L)).2 j ≤ 0; linarith) k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [Fin.addCases_left]; exact hLc i
    · simp only [Fin.addCases_left, Fin.addCases_right]; exact hRc i

/-- Every recursive binary search-tree constraint `t.constraintFun` is an admissible
box-partition constraint. -/
theorem isBoxPartitionConstraint_boxSplitTree {n_x : ℕ} (t : BoxSplitTree n_x) :
    IsBoxPartitionConstraint t.constraintFun := by
  induction t with
  | leaf =>
      dsimp only [BoxSplitTree.constraintFun]
      have h1 : sFirst 1 = sLast 1 := rfl
      rw [h1]
      exact isBoxPartitionConstraint_fin1
  | node j left right ihl ihr =>
      set L := left.leafCount; set R := right.leafCount
      refine ⟨fun boxes hbox ↦ ?_, fun x₀ ↦ ?_⟩
      · obtain ⟨hLc, hRc, hj, hface⟩ := (constraintFun_node_nonpos_iff j left right boxes).mp hbox
        let lB : Fin L → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.castAdd R s)
        let rB : Fin R → (Fin n_x → ℝ) × (Fin n_x → ℝ) := fun s ↦ boxes (Fin.natAdd L s)
        refine ⟨(Fin.forall_fin_add (P := fun s ↦ (boxes s).1 ≤ (boxes s).2)).mpr
          ⟨ihl.sub_le hLc, ihr.sub_le hRc⟩, ?_⟩
        have hLastEq : (boxes (sLast (BoxSplitTree.node j left right).leafCount)).2 =
            (rB (sLast R)).2 := by
          congr 2; exact (natAdd_sLast (m := L) (n := R)).symm
        rw [show (boxes (sFirst (BoxSplitTree.node j left right).leafCount)).1 =
            (lB (sFirst L)).1 from rfl, hLastEq,
          Icc_union_Icc_of_split j (ihl.outer_le hLc) (ihr.outer_le hRc) hj hface,
          ihl.outer_cover hLc, ihr.outer_cover hRc]
        ext x; simp only [Set.mem_union, Set.mem_iUnion]; constructor
        · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
          · exact ⟨Fin.castAdd R s, hs⟩
          · exact ⟨Fin.natAdd L s, hs⟩
        · rintro ⟨s, hs⟩
          exact Fin.addCases (fun i hi ↦ Or.inl ⟨i, hi⟩) (fun j hj ↦ Or.inr ⟨j, hj⟩) s hs
      · exact (constraintFun_node_nonpos_iff j left right _).mpr
          ⟨ihl.const_feasible x₀, ihr.const_feasible x₀, rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-! ### Figure 1 Four-Subregion Partition and Figure 2a Grid-Like Partitions -/

/-- Binary search-tree representation of the 2D four-subregion partition in Figure 1: split
along coordinate 0 (`x_{k,1}`), then split both halves independently along coordinate 1
(`x_{k,2}`). -/
@[expose] def fig1PartitionTree : BoxSplitTree 2 :=
  .node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)

/-- The explicit 2D four-subregion equality and ordering constraints of Section III (Figure 1,
lines 951–955), together with subregion lower-to-upper ordering `x^{s-} ≤ x^{s+}`:
subregions `0, 1, 2, 3` correspond to `s = 1, 2, 3, 4` in the paper. -/
def SatisfiesFig1Constraints (boxes : Fin 4 → (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  (boxes 0).1 1 = (boxes 2).1 1 ∧ (boxes 3).2 1 = (boxes 1).2 1 ∧
  (boxes 0).1 0 = (boxes 1).1 0 ∧ (boxes 0).2 1 = (boxes 1).1 1 ∧
  (boxes 0).2 0 = (boxes 1).2 0 ∧ (boxes 0).2 0 = (boxes 2).1 0 ∧
  (boxes 2).1 0 = (boxes 3).1 0 ∧ (boxes 2).2 1 = (boxes 3).1 1 ∧
  (boxes 2).2 0 = (boxes 3).2 0 ∧
  (∀ s : Fin 4, (boxes s).1 ≤ (boxes s).2) ∧
  (∀ s : Fin 4, (boxes 0).1 ≤ (boxes s).1 ∧ (boxes 0).1 ≤ (boxes s).2) ∧
  (∀ s : Fin 4, (boxes s).1 ≤ (boxes 3).2 ∧ (boxes s).2 ≤ (boxes 3).2)

/-- Definitional unfolding of `SatisfiesFig1Constraints`. -/
theorem satisfiesFig1Constraints_def (boxes : Fin 4 → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    SatisfiesFig1Constraints boxes =
      ((boxes 0).1 1 = (boxes 2).1 1 ∧ (boxes 3).2 1 = (boxes 1).2 1 ∧
        (boxes 0).1 0 = (boxes 1).1 0 ∧ (boxes 0).2 1 = (boxes 1).1 1 ∧
        (boxes 0).2 0 = (boxes 1).2 0 ∧ (boxes 0).2 0 = (boxes 2).1 0 ∧
        (boxes 2).1 0 = (boxes 3).1 0 ∧ (boxes 2).2 1 = (boxes 3).1 1 ∧
        (boxes 2).2 0 = (boxes 3).2 0 ∧
        (∀ s : Fin 4, (boxes s).1 ≤ (boxes s).2) ∧
        (∀ s : Fin 4, (boxes 0).1 ≤ (boxes s).1 ∧ (boxes 0).1 ≤ (boxes s).2) ∧
        (∀ s : Fin 4, (boxes s).1 ≤ (boxes 3).2 ∧ (boxes s).2 ≤ (boxes 3).2)) := by rfl

/-- Exact equivalence between `fig1PartitionTree.constraintFun boxes ≤ 0` and the explicit 2D
four-subregion constraints `SatisfiesFig1Constraints boxes` from Section III (Figure 1). -/
theorem fig1PartitionTree_iff_satisfiesFig1Constraints
    (boxes : Fin 4 → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fig1PartitionTree.constraintFun boxes ≤ 0 ↔ SatisfiesFig1Constraints boxes := by
  let half : BoxSplitTree 2 := .node 1 .leaf .leaf
  have hiff := constraintFun_node_nonpos_iff (0 : Fin 2) half half boxes
  have hL := constraintFun_node_nonpos_iff (1 : Fin 2) .leaf .leaf
    (fun s ↦ boxes (Fin.castAdd half.leafCount s))
  have hR := constraintFun_node_nonpos_iff (1 : Fin 2) .leaf .leaf
    (fun s ↦ boxes (Fin.natAdd half.leafCount s))
  have hleaf : ∀ (b : Fin 1 → (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      (BoxSplitTree.leaf : BoxSplitTree 2).constraintFun b ≤ 0 ↔ (b 0).1 ≤ (b 0).2 := fun b ↦
    ⟨fun h i ↦ sub_nonpos.mp (h i), fun h i ↦ sub_nonpos.mpr (h i)⟩
  constructor
  · intro hbox
    obtain ⟨hLc, hRc, h12x, h02y⟩ := hiff.mp hbox
    obtain ⟨h0c, h1c, h01y, h01x⟩ := hL.mp hLc
    obtain ⟨h2c, h3c, h23y, h23x⟩ := hR.mp hRc
    have h0 : (boxes 0).1 ≤ (boxes 0).2 := (hleaf _).mp h0c
    have h1 : (boxes 1).1 ≤ (boxes 1).2 := (hleaf _).mp h1c
    have h2 : (boxes 2).1 ≤ (boxes 2).2 := (hleaf _).mp h2c
    have h3 : (boxes 3).1 ≤ (boxes 3).2 := (hleaf _).mp h3c
    have h01x0 : (boxes 0).1 0 = (boxes 1).1 0 ∧ (boxes 0).2 0 = (boxes 1).2 0 :=
      h01x 0 (by decide)
    have h23x0 : (boxes 2).1 0 = (boxes 3).1 0 ∧ (boxes 2).2 0 = (boxes 3).2 0 :=
      h23x 0 (by decide)
    have h02y1 : (boxes 0).1 1 = (boxes 2).1 1 ∧ (boxes 1).2 1 = (boxes 3).2 1 :=
      h02y 1 (by decide)
    change (boxes 0).2 1 = (boxes 1).1 1 at h01y
    change (boxes 2).2 1 = (boxes 3).1 1 at h23y
    change (boxes 1).2 0 = (boxes 2).1 0 at h12x
    have hsub : ∀ s : Fin 4, (boxes s).1 ≤ (boxes s).2 := fun s ↦ by
      fin_cases s <;> assumption
    have hpart := isBoxPartitionConstraint_boxSplitTree fig1PartitionTree
    have h0le : ∀ s : Fin 4, (boxes 0).1 ≤ (boxes s).1 ∧ (boxes 0).1 ≤ (boxes s).2 := fun s ↦
      ⟨(hpart.subbox_subset_outer hbox s (Set.left_mem_Icc.mpr (hsub s))).1,
       (hpart.subbox_subset_outer hbox s (Set.right_mem_Icc.mpr (hsub s))).1⟩
    have hle3 : ∀ s : Fin 4, (boxes s).1 ≤ (boxes 3).2 ∧ (boxes s).2 ≤ (boxes 3).2 := fun s ↦
      ⟨(hpart.subbox_subset_outer hbox s (Set.left_mem_Icc.mpr (hsub s))).2,
       (hpart.subbox_subset_outer hbox s (Set.right_mem_Icc.mpr (hsub s))).2⟩
    exact ⟨h02y1.1, h02y1.2.symm, h01x0.1, h01y, h01x0.2, h01x0.2.trans h12x, h23x0.1, h23y,
      h23x0.2, hsub, h0le, hle3⟩
  · rintro ⟨h02y, h31y, h01xL, h01y, h01xU, h02x, h23xL, h23y, h23xU, hsub, _, _⟩
    refine hiff.mpr ⟨hL.mpr ⟨(hleaf _).mpr (hsub 0), (hleaf _).mpr (hsub 1), h01y, fun i hi ↦ ?_⟩,
      hR.mpr ⟨(hleaf _).mpr (hsub 2), (hleaf _).mpr (hsub 3), h23y, fun i hi ↦ ?_⟩,
      h01xU.symm.trans h02x, fun i hi ↦ ?_⟩
    · fin_cases i
      · exact ⟨h01xL, h01xU⟩
      · exact absurd rfl hi
    · fin_cases i
      · exact ⟨h23xL, h23xU⟩
      · exact absurd rfl hi
    · fin_cases i
      · exact absurd rfl hi
      · exact ⟨h02y, h31y.symm⟩

/-- Iterated splitting along a single coordinate `j` into `k + 1` slabs, with each slab further
subdivided by `sub`. -/
@[expose] def slabSplitTree {n_x : ℕ} (j : Fin n_x) (sub : BoxSplitTree n_x) : ℕ → BoxSplitTree n_x
  | 0 => sub
  | k + 1 => .node j sub (slabSplitTree j sub k)

/-- Leaf count of `slabSplitTree j sub k` equals `(k + 1) * sub.leafCount`. -/
theorem slabSplitTree_leafCount {n_x : ℕ} (j : Fin n_x) (sub : BoxSplitTree n_x) (k : ℕ) :
    (slabSplitTree j sub k).leafCount = (k + 1) * sub.leafCount := by
  induction k with
  | zero => simp [slabSplitTree]
  | succ k ih =>
      simp only [slabSplitTree, BoxSplitTree.leafCount_node, ih]
      ring

private def liftTree {m : ℕ} : BoxSplitTree m → BoxSplitTree (m + 1)
  | .leaf => .leaf
  | .node j l r => .node j.succ (liftTree l) (liftTree r)

/-- Cartesian grid-like partition tree (Figure 2a): recursively splits each coordinate `i` into
`counts i + 1` slabs, showing that grid-like partitions are a special case of `BoxSplitTree`. -/
def cartesianGridTree : ∀ {n_x : ℕ}, (Fin n_x → ℕ) → BoxSplitTree n_x
  | 0, _ => .leaf
  | _ + 1, counts =>
      slabSplitTree 0 (liftTree (cartesianGridTree (fun j ↦ counts j.succ))) (counts 0)

private lemma liftTree_leafCount {m : ℕ} (t : BoxSplitTree m) :
    (liftTree t).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node j l r ihl ihr => simp [liftTree, ihl, ihr]

/-- Total number of subregions in `cartesianGridTree counts` equals `∏ i, (counts i + 1)`. -/
theorem cartesianGridTree_leafCount {n_x : ℕ} (counts : Fin n_x → ℕ) :
    (cartesianGridTree counts).leafCount = ∏ i : Fin n_x, (counts i + 1) := by
  induction n_x with
  | zero => simp [cartesianGridTree]
  | succ m ih =>
      simp only [cartesianGridTree, slabSplitTree_leafCount, liftTree_leafCount,
        ih (fun j ↦ counts j.succ), Fin.prod_univ_succ]

end BoxPartitions

end Papers.arxiv_2408_17348
