module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20212.Defs
public import Papers.arxiv_2409_20212.DirectedGASM
public import Papers.arxiv_2409_20212.IsomorphicAccuracy
public import Papers.arxiv_2409_20212.StructuralQuality
public import Papers.arxiv_2409_20212.UndirectedGASM

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indeterminacy Resolution, Attribute Propagation, and Symmetry-Breaking Examples

This module formalizes the exact five-vertex directed branched-graph examples from Section 4.1
(`main.tex:385-454`) of Raphaël Candelier, *Graph matching based on similarities in structure and
attributes* (`arXiv:2409.20212v1`).

In zero-based indexing `Fin 5`, vertex `0` is the root (labelled `1` in the paper) with two
symmetric directed branches `0 → 1 → 3` (paper's `1 → 2 → 4`) and `0 → 2 → 4` (paper's
`1 → 3 → 5`).

## Main results

* `branchedDigraph_noiseless_degeneracy`: without attributes or noise, `X_2` has global optimal
  LAP set `branchedDigraphOptimalPerms` (score `48`) over all 120 permutations in
  `Equiv.Perm (Fin 5)`, of which 2 have `q_S = 1` and 2 have `q_S = 1 / 2`, with average accuracy
  `3 / 5 = 0.6` (`main.tex:399, 412`).
* `branchedDigraph_attribute_propagation`: placing a distinguishing categorical attribute on
  vertex `1` (paper's vertex `2`) propagates through `X_1 → X_2` so that `(3, 3)` and `(4, 4)`
  score `3` while `(3, 4)` and `(4, 3)` score `1`, making `id` (`q_S = 1`, `γ = 1`) the unique
  global optimal LAP matching over all 120 permutations (`main.tex:421-432`).
* `branchedDigraph_incompatible_attribute` and
  `branchedDigraph_incompatible_attribute_noise_breaking`: incompatible single-vertex attribute
  lowers `X_1` symmetrically and preserves global LAP optimality of `branchedDigraphOptimalPerms`
  at score `38`, so small noise isolates a `q_S = 1` isomorphism (`main.tex:434-454`).
* `branchedDigraph_branch_gap_recurrence`, `branchedDigraph_branch_gap_eventually`, and
  `branchedDigraph_noise_symmetry_breaking`: exact linear recurrence
  `(δ₁₂', δ₃₄') = (2 δ₁₂ + δ₃₄, δ₁₂ + δ₃₄)` and global `IsOptimalLAP` uniqueness over all 120
  permutations under small noise `|H u v| ≤ 1 / 100` (`main.tex:412`).
-/

public section

namespace Papers.arxiv_2409_20212

open Matrix

/-- The 5-vertex directed branched graph of Section 4.1 (`0 → 1 → 3` and `0 → 2 → 4`,
labelled `1 → 2 → 4` and `1 → 3 → 5` in `main.tex:397-450`). -/
@[expose] def branchedDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4)

instance instDecidableRelBranchedDigraph : DecidableRel branchedDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4)))

/-- Outgoing-branch contrast `δ₁₂(X) = (X₁₁ + X₂₂) - (X₁₂ + X₂₁)` on vertices `{1, 2}`
(paper's `{2, 3}`). -/
def branchGapMid (X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  (X 1 1 + X 2 2) - (X 1 2 + X 2 1)

/-- Leaf-branch contrast `δ₃₄(X) = (X₃₃ + X₄₄) - (X₃₄ + X₄₃)` on vertices `{3, 4}`
(paper's `{4, 5}`). -/
def branchGapLeaf (X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  (X 3 3 + X 4 4) - (X 3 4 + X 4 3)

/-- The four branch-preserving permutations of the 5-vertex branched digraph:
identity, full branch swap `swap 1 2 * swap 3 4`, middle-level swap `swap 1 2`, and
leaf-level swap `swap 3 4`. -/
def branchedDigraphOptimalPerms : Finset (Equiv.Perm (Fin 5)) :=
  {Equiv.refl (Fin 5), Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.swap 1 2, Equiv.swap 3 4}

theorem branchedDigraphOptimalPerms_card : branchedDigraphOptimalPerms.card = 4 := by
  decide

private theorem mem_branchedDigraphOptimalPerms_iff (σ : Equiv.Perm (Fin 5)) :
    σ ∈ branchedDigraphOptimalPerms ↔
      σ 0 = 0 ∧ (σ 1 = 1 ∨ σ 1 = 2) ∧ (σ 2 = 1 ∨ σ 2 = 2) := by
  constructor
  · intro h
    simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨h0, h1, h2⟩
    have h34_of_ne : ∀ {x : Fin 5}, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3 ∨ x = 4 := by decide
    have h12 : σ 1 ≠ σ 2 := fun heq ↦ absurd (σ.injective heq) (by decide)
    have h34 : σ 3 ≠ σ 4 := fun heq ↦ absurd (σ.injective heq) (by decide)
    have hmem34 : ∀ i : Fin 5, i = 3 ∨ i = 4 → σ i = 3 ∨ σ i = 4 := by
      intro i hi
      have hne0 : σ i ≠ 0 := fun heq ↦ absurd (σ.injective (heq.trans h0.symm)) (by
        rcases hi with rfl | rfl <;> decide)
      have hne1' : σ i ≠ σ 1 := fun heq ↦ absurd (σ.injective heq) (by
        rcases hi with rfl | rfl <;> decide)
      have hne2' : σ i ≠ σ 2 := fun heq ↦ absurd (σ.injective heq) (by
        rcases hi with rfl | rfl <;> decide)
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) h12
      · exact h34_of_ne hne0 (h1' ▸ hne1') (h2' ▸ hne2')
      · exact h34_of_ne hne0 (h2' ▸ hne2') (h1' ▸ hne1')
      · exact absurd (h1'.trans h2'.symm) h12
    have h3 := hmem34 3 (Or.inl rfl)
    have h4 := hmem34 4 (Or.inr rfl)
    simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    all_goals try exact absurd (h1.trans h2.symm) h12
    all_goals try exact absurd (h3.trans h4.symm) h34
    · left; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
    · right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4, Equiv.swap_apply_def]
    · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4, Equiv.swap_apply_def]
    · right; left; ext x; fin_cases x <;>
        simp [h0, h1, h2, h3, h4, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

private theorem branchedDigraph_edgeCount : directedEdgeCount branchedDigraph = 4 := by
  rw [directedEdgeCount_eq_card]
  have hset :
      directedEdgeFinset branchedDigraph = {(0, 1), (0, 2), (1, 3), (2, 4)} := by
    ext ⟨u, v⟩
    rw [mem_directedEdgeFinset_iff]
    fin_cases u <;> fin_cases v <;> simp [branchedDigraph]
  rw [hset]
  decide

private theorem branchedDigraph_outDegree_val (u : Fin 5) :
    directedOutDegree branchedDigraph u =
      match u with | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 := by
  rw [directedOutDegree_eq_card]
  fin_cases u <;> decide

private theorem branchedDigraph_inDegree_val (u : Fin 5) :
    directedInDegree branchedDigraph u =
      match u with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 := by
  rw [directedInDegree_eq_card]
  fin_cases u <;> decide

private theorem branchedDigraph_step_expand (X : Matrix (Fin 5) (Fin 5) ℝ) :
    let Dout := Matrix.diagonal fun u : Fin 5 ↦ (directedOutDegree branchedDigraph u : ℝ)
    let Din := Matrix.diagonal fun u : Fin 5 ↦ (directedInDegree branchedDigraph u : ℝ)
    let Λ := directedAdjMatrix branchedDigraph
    dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph X) =
      Dout * X * Dout + Λ * X * Λᵀ + Λᵀ * X * Λ + Din * X * Din := by
  intro Dout Din Λ
  rw [dgMatrixStepX_eq, dgMatrixStepY_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 :
      sourceMatrix branchedDigraph *
          ((sourceMatrix branchedDigraph)ᵀ *
            (X * (sourceMatrix branchedDigraph * (sourceMatrix branchedDigraph)ᵀ))) =
        Dout * X * Dout := by
    rw [← Matrix.mul_assoc (sourceMatrix branchedDigraph) (sourceMatrix branchedDigraph)ᵀ,
      sourceMatrix_mul_sourceMatrix_transpose, Matrix.mul_assoc]
  have h2 :
      sourceMatrix branchedDigraph *
          ((terminusMatrix branchedDigraph)ᵀ *
            (X * (terminusMatrix branchedDigraph * (sourceMatrix branchedDigraph)ᵀ))) =
        Λ * X * Λᵀ := by
    rw [← Matrix.mul_assoc (sourceMatrix branchedDigraph) (terminusMatrix branchedDigraph)ᵀ,
      sourceMatrix_mul_terminusMatrix_transpose, terminusMatrix_mul_sourceMatrix_transpose,
      Matrix.mul_assoc]
  have h3 :
      terminusMatrix branchedDigraph *
          ((sourceMatrix branchedDigraph)ᵀ *
            (X * (sourceMatrix branchedDigraph * (terminusMatrix branchedDigraph)ᵀ))) =
        Λᵀ * X * Λ := by
    rw [← Matrix.mul_assoc (terminusMatrix branchedDigraph) (sourceMatrix branchedDigraph)ᵀ,
      terminusMatrix_mul_sourceMatrix_transpose, sourceMatrix_mul_terminusMatrix_transpose,
      Matrix.mul_assoc]
  have h4 :
      terminusMatrix branchedDigraph *
          ((terminusMatrix branchedDigraph)ᵀ *
            (X * (terminusMatrix branchedDigraph * (terminusMatrix branchedDigraph)ᵀ))) =
        Din * X * Din := by
    rw [← Matrix.mul_assoc (terminusMatrix branchedDigraph) (terminusMatrix branchedDigraph)ᵀ,
      terminusMatrix_mul_terminusMatrix_transpose, Matrix.mul_assoc]
  rw [h1, h2, h3, h4]
  simp only [Matrix.mul_assoc]
  abel

private theorem branchedDigraph_step_apply (X : Matrix (Fin 5) (Fin 5) ℝ) (u v : Fin 5) :
    dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph X) u v =
      (directedOutDegree branchedDigraph u : ℝ) * X u v *
        (directedOutDegree branchedDigraph v : ℝ) +
      (directedInDegree branchedDigraph u : ℝ) * X u v *
        (directedInDegree branchedDigraph v : ℝ) +
      (∑ a : Fin 5, ∑ b : Fin 5,
        directedAdjMatrix branchedDigraph u a * X a b *
          directedAdjMatrix branchedDigraph v b) +
      (∑ a : Fin 5, ∑ b : Fin 5,
        directedAdjMatrix branchedDigraph a u * X a b *
          directedAdjMatrix branchedDigraph b v) := by
  have hexp := branchedDigraph_step_expand X
  dsimp only at hexp
  change (dgMatrixStepX branchedDigraph branchedDigraph
    (dgMatrixStepY branchedDigraph branchedDigraph X)) u v = _
  rw [hexp]
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hA1 :
      (directedAdjMatrix branchedDigraph * X * (directedAdjMatrix branchedDigraph)ᵀ) u v =
        ∑ a : Fin 5, ∑ b : Fin 5,
          directedAdjMatrix branchedDigraph u a * X a b *
            directedAdjMatrix branchedDigraph v b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hA2 :
      ((directedAdjMatrix branchedDigraph)ᵀ * X * directedAdjMatrix branchedDigraph) u v =
        ∑ a : Fin 5, ∑ b : Fin 5,
          directedAdjMatrix branchedDigraph a u * X a b *
            directedAdjMatrix branchedDigraph b v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hA1, hA2]
  ring

private theorem branchedDigraph_step_entries (X : Matrix (Fin 5) (Fin 5) ℝ) :
    let X' := dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph X)
    X' 0 0 = 4 * X 0 0 + X 1 1 + X 1 2 + X 2 1 + X 2 2 ∧
    X' 1 1 = 2 * X 1 1 + X 3 3 + X 0 0 ∧
    X' 1 2 = 2 * X 1 2 + X 3 4 + X 0 0 ∧
    X' 2 1 = 2 * X 2 1 + X 4 3 + X 0 0 ∧
    X' 2 2 = 2 * X 2 2 + X 4 4 + X 0 0 ∧
    X' 3 3 = X 3 3 + X 1 1 ∧
    X' 3 4 = X 3 4 + X 1 2 ∧
    X' 4 3 = X 4 3 + X 2 1 ∧
    X' 4 4 = X 4 4 + X 2 2 := by
  intro X'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [X']
    rw [branchedDigraph_step_apply]
    simp only [branchedDigraph_outDegree_val, branchedDigraph_inDegree_val, Fin.sum_univ_five,
      directedAdjMatrix_apply]
    simp only [branchedDigraph]
    norm_num
  all_goals ring

private theorem branchedDigraph_step_mono {X₁ X₂ : Matrix (Fin 5) (Fin 5) ℝ}
    (h : ∀ u v : Fin 5, X₁ u v ≤ X₂ u v) (u v : Fin 5) :
    dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph X₁) u v ≤
      dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph X₂) u v := by
  rw [branchedDigraph_step_apply, branchedDigraph_step_apply]
  have hadj : ∀ x y : Fin 5, 0 ≤ directedAdjMatrix branchedDigraph x y := fun x y ↦ by
    rw [directedAdjMatrix_apply]; split_ifs <;> norm_num
  have mul3 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcd : c ≤ d) : a * c * b ≤ a * d * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcd ha) hb
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul3 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h u v)
  · exact mul3 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h u v)
  · exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      mul3 (hadj u a) (hadj v b) (h a b)
  · exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      mul3 (hadj a u) (hadj b v) (h a b)

private theorem branchedDigraph_step_smul (c : ℝ) (X : Matrix (Fin 5) (Fin 5) ℝ) (u v : Fin 5) :
    dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph (c • X)) u v =
      c * dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph X) u v := by
  rw [branchedDigraph_step_apply, branchedDigraph_step_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  simp only [mul_left_comm _ c, ← Finset.mul_sum]
  ring

private theorem branchedDigraph_noiseless_sandwich
    (H : Matrix (Fin 5) (Fin 5) ℝ) {η : ℝ} (hH : ∀ u v : Fin 5, |H u v| ≤ η) (t : ℕ)
    (u v : Fin 5) :
    let V := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X₀ := dgMatrixX branchedDigraph branchedDigraph V 0 E t
    let X := dgMatrixX branchedDigraph branchedDigraph V H E t
    (1 - η) * X₀ u v ≤ X u v ∧ X u v ≤ (1 + η) * X₀ u v := by
  intro V E
  dsimp only
  induction t generalizing u v with
  | zero =>
    rw [dgMatrixX_zero, dgMatrixX_zero]
    rw [dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply]
    simp only [V, allOnesMatrix_apply, Matrix.zero_apply, add_zero]
    have hdeg :
        0 ≤ ((directedOutDegree branchedDigraph u : ℝ) *
            (directedOutDegree branchedDigraph v : ℝ) +
          (directedInDegree branchedDigraph u : ℝ) *
            (directedInDegree branchedDigraph v : ℝ)) := by
      positivity
    have hbound := abs_le.mp (hH u v)
    constructor <;> nlinarith
  | succ t ih =>
    rw [dgMatrixX_succ, dgMatrixX_succ]
    have hlo : ∀ x y : Fin 5,
        ((1 - η) • dgMatrixX branchedDigraph branchedDigraph V 0 E t) x y ≤
          dgMatrixX branchedDigraph branchedDigraph V H E t x y := fun x y ↦ by
      simpa [Matrix.smul_apply, smul_eq_mul] using (ih x y).1
    have hhi : ∀ x y : Fin 5,
        dgMatrixX branchedDigraph branchedDigraph V H E t x y ≤
          ((1 + η) • dgMatrixX branchedDigraph branchedDigraph V 0 E t) x y := fun x y ↦ by
      simpa [Matrix.smul_apply, smul_eq_mul] using (ih x y).2
    have h1 := branchedDigraph_step_mono hlo u v
    have h2 := branchedDigraph_step_mono hhi u v
    rw [branchedDigraph_step_smul] at h1 h2
    exact ⟨h1, h2⟩

private def bdSeq : ℕ → ℝ × ℝ × ℝ
  | 0 => (4, 2, 1)
  | t + 1 =>
    let p := bdSeq t
    (4 * p.1 + 4 * p.2.1, p.1 + 2 * p.2.1 + p.2.2, p.2.1 + p.2.2)

private def bdOff : ℕ → ℝ × ℝ
  | 0 => (2, 1)
  | t + 1 =>
    let p := bdOff t
    (2 * p.1 + 2 * p.2, p.1 + p.2)

private def bdC (t : ℕ) : ℝ := (bdSeq t).1
private def bdA (t : ℕ) : ℝ := (bdSeq t).2.1
private def bdB (t : ℕ) : ℝ := (bdSeq t).2.2
private def bdD (t : ℕ) : ℝ := (bdOff t).1
private def bdE (t : ℕ) : ℝ := (bdOff t).2

private theorem bdSeq_zero : bdC 0 = 4 ∧ bdA 0 = 2 ∧ bdB 0 = 1 := by
  simp [bdC, bdA, bdB, bdSeq]

private theorem bdOff_zero : bdD 0 = 2 ∧ bdE 0 = 1 := by
  simp [bdD, bdE, bdOff]

private theorem bdSeq_succ (t : ℕ) :
    bdC (t + 1) = 4 * bdC t + 4 * bdA t ∧
    bdA (t + 1) = bdC t + 2 * bdA t + bdB t ∧
    bdB (t + 1) = bdA t + bdB t := by
  simp [bdC, bdA, bdB, bdSeq]

private theorem bdOff_succ (t : ℕ) :
    bdD (t + 1) = 2 * bdD t + 2 * bdE t ∧
    bdE (t + 1) = bdD t + bdE t := by
  simp [bdD, bdE, bdOff]

private theorem bd_ineq (t : ℕ) :
    0 < bdB t ∧ 0 < bdE t ∧ bdB t ≤ bdA t ∧ 2 * bdA t ≤ bdC t ∧
      bdD t = 2 * bdE t ∧ bdD t ≤ bdA t ∧ bdE t ≤ bdB t := by
  induction t with
  | zero =>
    rcases bdSeq_zero with ⟨hc, ha, hb⟩
    rcases bdOff_zero with ⟨hd, he⟩
    rw [hc, ha, hb, hd, he]
    norm_num
  | succ t ih =>
    rcases ih with ⟨hb0, he0, hba, hac, hde, hda, heb⟩
    rcases bdSeq_succ t with ⟨hc, ha, hb⟩
    rcases bdOff_succ t with ⟨hd, he⟩
    rw [hc, ha, hb, hd, he]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by ring, by linarith, by linarith⟩

private theorem bd_ineq_succ (t : ℕ) :
    bdC (t + 1) ≤ 6 * bdA (t + 1) ∧ 2 * bdE (t + 1) ≤ bdA (t + 1) := by
  rcases bd_ineq t with ⟨hb0, he0, hba, hac, hde, hda, heb⟩
  rcases bd_ineq (t + 1) with ⟨_, _, _, _, hde', hda', _⟩
  rcases bdSeq_succ t with ⟨hc, ha, _⟩
  constructor
  · rw [hc, ha]; linarith
  · linarith

private theorem branchedDigraph_noiseless_entries (t : ℕ) (u v : Fin 5) :
    dgMatrixX branchedDigraph branchedDigraph (allOnesMatrix (Fin 5) (Fin 5)) 0
        (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) t u v =
      if u = 0 then
        if v = 0 then bdC t else if v = 1 ∨ v = 2 then bdD t else 0
      else if u = 1 ∨ u = 2 then
        if v = 0 then bdD t else if v = 1 ∨ v = 2 then bdA t else bdE t
      else
        if v = 0 then 0 else if v = 1 ∨ v = 2 then bdE t else bdB t := by
  induction t generalizing u v with
  | zero =>
    rw [dgMatrixX_zero, dgInitMatrix_allOnes_E_apply]
    simp only [allOnesMatrix_apply]
    rcases bdSeq_zero with ⟨hc, ha, hb⟩
    rcases bdOff_zero with ⟨hd, he⟩
    fin_cases u <;> fin_cases v <;>
      simp [branchedDigraph_outDegree_val, branchedDigraph_inDegree_val, hc, ha, hb, hd, he] <;>
      norm_num
  | succ t ih =>
    rw [dgMatrixX_succ, branchedDigraph_step_apply]
    rcases bdSeq_succ t with ⟨hc, ha, hb⟩
    rcases bdOff_succ t with ⟨hd, he⟩
    simp only [Fin.sum_univ_five, directedAdjMatrix_apply, ih,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]
    fin_cases u <;> fin_cases v <;>
      norm_num [branchedDigraph] <;>
      first
      | (rw [hc]; ring)
      | (rw [ha]; ring)
      | (rw [hb]; ring)
      | (rw [hd]; ring)
      | (rw [he]; ring)

private theorem branchedDigraph_noiseless_lapScore (t : ℕ) (σ : Equiv.Perm (Fin 5)) :
    let V := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X₀ := dgMatrixX branchedDigraph branchedDigraph V 0 E (t + 1)
    (σ ∈ branchedDigraphOptimalPerms →
      lapScoreBijection X₀ σ = bdC (t + 1) + 2 * bdA (t + 1) + 2 * bdB (t + 1)) ∧
    (σ ∉ branchedDigraphOptimalPerms →
      lapScoreBijection X₀ σ ≤ bdD (t + 1) + 2 * bdA (t + 1) + 2 * bdB (t + 1) ∨
      lapScoreBijection X₀ σ ≤
        bdC (t + 1) + bdA (t + 1) + bdE (t + 1) + 2 * bdB (t + 1)) := by
  intro V E X₀
  have hval : ∀ u v : Fin 5, X₀ u v =
      if u = 0 then
        if v = 0 then bdC (t + 1) else if v = 1 ∨ v = 2 then bdD (t + 1) else 0
      else if u = 1 ∨ u = 2 then
        if v = 0 then bdD (t + 1) else if v = 1 ∨ v = 2 then bdA (t + 1) else bdE (t + 1)
      else
        if v = 0 then 0 else if v = 1 ∨ v = 2 then bdE (t + 1) else bdB (t + 1) :=
    branchedDigraph_noiseless_entries (t + 1)
  rcases bd_ineq (t + 1) with ⟨hb0, he0, hba, hac, hde, hda, heb⟩
  have hrow0_ne : ∀ {v : Fin 5}, v ≠ 0 → X₀ 0 v ≤ bdD (t + 1) := by
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · simp only [hval]; norm_num
    · simp only [hval]; norm_num
    · simp only [hval]; norm_num; linarith
    · simp only [hval]; norm_num; linarith
  have hrow12 : ∀ u v : Fin 5, u = 1 ∨ u = 2 → X₀ u v ≤ bdA (t + 1) := by
    intro u v hu
    rcases hu with rfl | rfl <;> fin_cases v <;> simp only [hval] <;> norm_num <;> linarith
  have hrow34 : ∀ u v : Fin 5, u = 3 ∨ u = 4 → X₀ u v ≤ bdB (t + 1) := by
    intro u v hu
    rcases hu with rfl | rfl <;> fin_cases v <;> simp only [hval] <;> norm_num <;> linarith
  have hlap :
      lapScoreBijection X₀ σ =
        X₀ 0 (σ 0) + X₀ 1 (σ 1) + X₀ 2 (σ 2) + X₀ 3 (σ 3) + X₀ 4 (σ 4) := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five]
  constructor
  · intro hmem
    simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hlap]
    rcases hmem with rfl | rfl | rfl | rfl
    · simp only [hval, Equiv.refl_apply]; norm_num; ring
    · simp only [hval, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; norm_num; ring
    · simp only [hval, Equiv.swap_apply_def]; norm_num; ring
    · simp only [hval, Equiv.swap_apply_def]; norm_num; ring
  · intro hnot
    rw [mem_branchedDigraphOptimalPerms_iff] at hnot
    by_cases h0 : σ 0 = 0
    · right
      have h12 : ¬ (σ 1 = 1 ∨ σ 1 = 2) ∨ ¬ (σ 2 = 1 ∨ σ 2 = 2) := by
        by_contra hcon
        push Not at hcon
        exact hnot ⟨h0, hcon.1, hcon.2⟩
      have h0_val : X₀ 0 (σ 0) = bdC (t + 1) := by simp [hval, h0]
      have h3_val : X₀ 3 (σ 3) ≤ bdB (t + 1) := hrow34 3 (σ 3) (Or.inl rfl)
      have h4_val : X₀ 4 (σ 4) ≤ bdB (t + 1) := hrow34 4 (σ 4) (Or.inr rfl)
      have hnot1 : ∀ {i : Fin 5}, (i = 1 ∨ i = 2) → σ i ≠ 0 →
          ¬ (σ i = 1 ∨ σ i = 2) → X₀ i (σ i) = bdE (t + 1) := by
        intro i hi hne0 hne12
        have hfin : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
        have h34 : σ i = 3 ∨ σ i = 4 := by
          rcases hfin (σ i) with hk | hk | hk | hk | hk
          · exact absurd hk hne0
          · exact absurd (Or.inl hk) hne12
          · exact absurd (Or.inr hk) hne12
          · exact Or.inl hk
          · exact Or.inr hk
        rcases hi with rfl | rfl <;> rcases h34 with h34 | h34 <;> simp [hval, h34]
      have h1ne0 : σ 1 ≠ 0 := fun heq ↦ absurd (σ.injective (heq.trans h0.symm)) (by decide)
      have h2ne0 : σ 2 ≠ 0 := fun heq ↦ absurd (σ.injective (heq.trans h0.symm)) (by decide)
      rw [hlap, h0_val]
      rcases h12 with h1 | h2
      · have hx1 := hnot1 (Or.inl rfl) h1ne0 h1
        have hx2 := hrow12 2 (σ 2) (Or.inr rfl)
        linarith
      · have hx1 := hrow12 1 (σ 1) (Or.inl rfl)
        have hx2 := hnot1 (Or.inr rfl) h2ne0 h2
        linarith
    · left
      rw [hlap]
      have hx0 := hrow0_ne h0
      have hx1 := hrow12 1 (σ 1) (Or.inl rfl)
      have hx2 := hrow12 2 (σ 2) (Or.inr rfl)
      have hx3 := hrow34 3 (σ 3) (Or.inl rfl)
      have hx4 := hrow34 4 (σ 4) (Or.inr rfl)
      linarith

private theorem branchedDigraph_perturb_sandwich
    (V H : Matrix (Fin 5) (Fin 5) ℝ) {η : ℝ} (hH : ∀ u v : Fin 5, |H u v| ≤ η) (t : ℕ)
    (u v : Fin 5) :
    let J := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X₀ := dgMatrixX branchedDigraph branchedDigraph V 0 E t
    let X₁ := dgMatrixX branchedDigraph branchedDigraph J 0 E t
    let X := dgMatrixX branchedDigraph branchedDigraph V H E t
    X₀ u v - η * X₁ u v ≤ X u v ∧ X u v ≤ X₀ u v + η * X₁ u v := by
  intro J E
  dsimp only
  induction t generalizing u v with
  | zero =>
    rw [dgMatrixX_zero, dgMatrixX_zero, dgMatrixX_zero]
    rw [dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply]
    simp only [J, allOnesMatrix_apply, Matrix.zero_apply, add_zero]
    have hdeg :
        0 ≤ ((directedOutDegree branchedDigraph u : ℝ) *
            (directedOutDegree branchedDigraph v : ℝ) +
          (directedInDegree branchedDigraph u : ℝ) *
            (directedInDegree branchedDigraph v : ℝ)) := by
      positivity
    have hbound := abs_le.mp (hH u v)
    constructor <;> nlinarith
  | succ t ih =>
    rw [dgMatrixX_succ, dgMatrixX_succ, dgMatrixX_succ]
    have hadd : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ) (x y : Fin 5),
        dgMatrixStepX branchedDigraph branchedDigraph
            (dgMatrixStepY branchedDigraph branchedDigraph (A + B)) x y =
          dgMatrixStepX branchedDigraph branchedDigraph
            (dgMatrixStepY branchedDigraph branchedDigraph A) x y +
          dgMatrixStepX branchedDigraph branchedDigraph
            (dgMatrixStepY branchedDigraph branchedDigraph B) x y := by
      intro A B x y
      simp only [branchedDigraph_step_apply, Matrix.add_apply]
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      ring
    have hlo : ∀ x y : Fin 5,
        (dgMatrixX branchedDigraph branchedDigraph V 0 E t +
            (-η) • dgMatrixX branchedDigraph branchedDigraph J 0 E t) x y ≤
          dgMatrixX branchedDigraph branchedDigraph V H E t x y := fun x y ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith [(ih x y).1]
    have hhi : ∀ x y : Fin 5,
        dgMatrixX branchedDigraph branchedDigraph V H E t x y ≤
          (dgMatrixX branchedDigraph branchedDigraph V 0 E t +
            η • dgMatrixX branchedDigraph branchedDigraph J 0 E t) x y := fun x y ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith [(ih x y).2]
    have h1 := branchedDigraph_step_mono hlo u v
    have h2 := branchedDigraph_step_mono hhi u v
    rw [hadd, branchedDigraph_step_smul] at h1 h2
    exact ⟨by linarith, by linarith⟩

private theorem branchedDigraph_noisy_nonopt_lt
    (H : Matrix (Fin 5) (Fin 5) ℝ) (hH : ∀ u v : Fin 5, |H u v| ≤ 1 / 100)
    (t : ℕ) {σ τ : Equiv.Perm (Fin 5)}
    (hσ : σ ∉ branchedDigraphOptimalPerms) (hτ : τ ∈ branchedDigraphOptimalPerms) :
    let V := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
    lapScoreBijection X σ < lapScoreBijection X τ := by
  intro V E X
  have hs := branchedDigraph_noiseless_sandwich H hH (t + 1)
  have hscore_le : ∀ ρ : Equiv.Perm (Fin 5),
      (1 - (1 / 100 : ℝ)) *
          lapScoreBijection (dgMatrixX branchedDigraph branchedDigraph V 0 E (t + 1)) ρ ≤
        lapScoreBijection X ρ ∧
      lapScoreBijection X ρ ≤
        (1 + (1 / 100 : ℝ)) *
          lapScoreBijection (dgMatrixX branchedDigraph branchedDigraph V 0 E (t + 1)) ρ := by
    intro ρ
    simp only [lapScoreBijection_eq, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun u _ ↦ (hs u (ρ u)).1
    · exact Finset.sum_le_sum fun u _ ↦ (hs u (ρ u)).2
  have hτ0 := (branchedDigraph_noiseless_lapScore t τ).1 hτ
  have hσ0 := (branchedDigraph_noiseless_lapScore t σ).2 hσ
  have hτ_lo : (99 / 100 : ℝ) * (bdC (t + 1) + 2 * bdA (t + 1) + 2 * bdB (t + 1)) ≤
      lapScoreBijection X τ := by
    have h1 := (hscore_le τ).1
    rw [hτ0] at h1
    linarith
  have hσ_hi : lapScoreBijection X σ ≤
      (101 / 100 : ℝ) *
        lapScoreBijection (dgMatrixX branchedDigraph branchedDigraph V 0 E (t + 1)) σ := by
    have h2 := (hscore_le σ).2
    linarith
  rcases bd_ineq (t + 1) with ⟨hb0, he0, hba, hac, hde, hda, heb⟩
  rcases bd_ineq_succ t with ⟨hca, hea⟩
  rcases hσ0 with hcase1 | hcase2 <;> nlinarith

/-- Exact linear recurrence for branch contrasts on the 5-vertex branched digraph
(Section 4.1.1, `main.tex:412`):
`δ₁₂(X_{t+2}) = 2 δ₁₂(X_{t+1}) + δ₃₄(X_{t+1})` and
`δ₃₄(X_{t+2}) = δ₁₂(X_{t+1}) + δ₃₄(X_{t+1})`. -/
theorem branchedDigraph_branch_gap_recurrence (X : Matrix (Fin 5) (Fin 5) ℝ) :
    let X' := dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph X)
    branchGapMid X' = 2 * branchGapMid X + branchGapLeaf X ∧
    branchGapLeaf X' = branchGapMid X + branchGapLeaf X := by
  intro X'
  rcases branchedDigraph_step_entries X with ⟨_, h11, h12, h21, h22, h33, h34, h43, h44⟩
  dsimp only [X']
  constructor
  · simp only [branchGapMid, branchGapLeaf, h11, h12, h21, h22]
    ring
  · simp only [branchGapMid, branchGapLeaf, h33, h34, h43, h44]
    ring

private theorem branchedDigraph_branch_gap_diffs (X : Matrix (Fin 5) (Fin 5) ℝ) :
    lapScoreBijection X (Equiv.refl (Fin 5)) - lapScoreBijection X (Equiv.swap (1 : Fin 5) 2) =
      branchGapMid X ∧
    lapScoreBijection X (Equiv.refl (Fin 5)) - lapScoreBijection X (Equiv.swap (3 : Fin 5) 4) =
      branchGapLeaf X ∧
    lapScoreBijection X (Equiv.refl (Fin 5)) -
        lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) =
      branchGapMid X + branchGapLeaf X := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.swap_apply_def,
      branchGapMid]
    norm_num; ring
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.swap_apply_def,
      branchGapLeaf]
    norm_num; ring
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, branchGapMid, branchGapLeaf]
    norm_num; ring

private theorem branch_gap_pos_eventually_aux {u v : ℕ → ℝ}
    (hu : ∀ t, u (t + 1) = 2 * u t + v t) (hv : ∀ t, v (t + 1) = u t + v t)
    (hinit : 0 < ((1 + Real.sqrt 5) / 2) * u 0 + v 0) :
    ∃ T : ℕ, ∀ t ≥ T, 0 < u t ∧ 0 < v t := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt2 : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]; ring_nf; rw [hsq5]; ring
  have hψ_sq : ψ ^ 2 = ψ + 1 := by
    dsimp only [ψ]; ring_nf; rw [hsq5]; ring
  have hφ_cube : 2 * φ + 1 = φ ^ 2 * φ := by
    rw [hφ_sq]; ring_nf; rw [hφ_sq]; ring
  have hψ_cube : 2 * ψ + 1 = ψ ^ 2 * ψ := by
    rw [hψ_sq]; ring_nf; rw [hψ_sq]; ring
  have hφ_sub_ψ : 0 < φ - ψ := by
    dsimp only [φ, ψ]; linarith
  have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
  have hnegψ_pos : 0 < -ψ := by dsimp only [ψ]; linarith
  have hφ2_pos : 0 < φ ^ 2 := by positivity
  have hψ2_nonneg : 0 ≤ ψ ^ 2 := sq_nonneg ψ
  have hr_lt : ψ ^ 2 / φ ^ 2 < 1 := by
    have hlt : ψ ^ 2 < φ ^ 2 := by
      dsimp only [φ, ψ]
      nlinarith [hsqrt_gt2]
    exact (div_lt_one hφ2_pos).mpr hlt
  have hr_nonneg : 0 ≤ ψ ^ 2 / φ ^ 2 := div_nonneg hψ2_nonneg hφ2_pos.le
  have hform : ∀ t : ℕ,
      φ * u t + v t = (φ ^ 2) ^ t * (φ * u 0 + v 0) ∧
      ψ * u t + v t = (ψ ^ 2) ^ t * (ψ * u 0 + v 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rcases ih with ⟨ih1, ih2⟩
      constructor
      · rw [hu t, hv t]
        have h1 : φ * (2 * u t + v t) + (u t + v t) = (2 * φ + 1) * u t + (φ + 1) * v t := by
          ring
        rw [h1, hφ_cube, ← hφ_sq]
        calc
          φ ^ 2 * φ * u t + φ ^ 2 * v t = φ ^ 2 * (φ * u t + v t) := by ring
          _ = φ ^ 2 * ((φ ^ 2) ^ t * (φ * u 0 + v 0)) := by rw [ih1]
          _ = (φ ^ 2) ^ (t + 1) * (φ * u 0 + v 0) := by rw [pow_succ']; ring
      · rw [hu t, hv t]
        have h2 : ψ * (2 * u t + v t) + (u t + v t) = (2 * ψ + 1) * u t + (ψ + 1) * v t := by
          ring
        rw [h2, hψ_cube, ← hψ_sq]
        calc
          ψ ^ 2 * ψ * u t + ψ ^ 2 * v t = ψ ^ 2 * (ψ * u t + v t) := by ring
          _ = ψ ^ 2 * ((ψ ^ 2) ^ t * (ψ * u 0 + v 0)) := by rw [ih2]
          _ = (ψ ^ 2) ^ (t + 1) * (ψ * u 0 + v 0) := by rw [pow_succ']; ring
  set A : ℝ := φ * u 0 + v 0
  set B : ℝ := ψ * u 0 + v 0
  have hA : 0 < A := hinit
  set r : ℝ := ψ ^ 2 / φ ^ 2
  set ε : ℝ := min (A / (2 * (|B| + 1))) ((-ψ * A) / (2 * φ * (|B| + 1)))
  have hε : 0 < ε := by
    refine lt_min ?_ ?_
    · positivity
    · exact div_pos (mul_pos hnegψ_pos hA) (by positivity)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hε hr_lt
  refine ⟨T, fun t ht ↦ ?_⟩
  have hrt : r ^ t < ε := lt_of_le_of_lt (pow_le_pow_of_le_one hr_nonneg hr_lt.le ht) hT
  have hr_pow : (ψ ^ 2) ^ t = (φ ^ 2) ^ t * r ^ t := by
    dsimp only [r]
    rw [← mul_pow, mul_comm (φ ^ 2), div_mul_cancel₀ _ hφ2_pos.ne']
  obtain ⟨hf1, hf2⟩ := hform t
  have hB1 : r ^ t * |B| < A := by
    have hlt1 : r ^ t < A / (2 * (|B| + 1)) := lt_of_lt_of_le hrt (min_le_left _ _)
    have hmul : r ^ t * (|B| + 1) < (A / (2 * (|B| + 1))) * (|B| + 1) :=
      mul_lt_mul_of_pos_right hlt1 (by positivity)
    have hsimp : (A / (2 * (|B| + 1))) * (|B| + 1) = A / 2 := by field_simp
    have hle : r ^ t * |B| ≤ r ^ t * (|B| + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr_nonneg t)
    linarith
  have hB2 : φ * (r ^ t * |B|) < -ψ * A := by
    have hlt2 : r ^ t < (-ψ * A) / (2 * φ * (|B| + 1)) := lt_of_lt_of_le hrt (min_le_right _ _)
    have hmul : r ^ t * (2 * φ * (|B| + 1)) < ((-ψ * A) / (2 * φ * (|B| + 1))) *
        (2 * φ * (|B| + 1)) :=
      mul_lt_mul_of_pos_right hlt2 (by positivity)
    have hsimp : ((-ψ * A) / (2 * φ * (|B| + 1))) * (2 * φ * (|B| + 1)) = -ψ * A := by
      field_simp
    have hle : φ * (r ^ t * |B|) ≤ r ^ t * (2 * φ * (|B| + 1)) := by
      have h1 : r ^ t * (φ * |B|) ≤ r ^ t * (2 * φ * (|B| + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg B]) (pow_nonneg hr_nonneg t)
      linarith
    linarith
  have hrb_abs : |r ^ t * B| = r ^ t * |B| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr_nonneg t)]
  have hrb_bounds := abs_lt.mp (hrb_abs ▸ hB1)
  have hφrb_bounds : -(-ψ * A) < φ * (r ^ t * B) ∧ φ * (r ^ t * B) < -ψ * A := by
    apply abs_lt.mp
    rw [abs_mul, abs_of_pos hφ_pos, hrb_abs]
    exact hB2
  have hu_pos : 0 < (φ - ψ) * u t := by
    have heq : (φ - ψ) * u t = (φ * u t + v t) - (ψ * u t + v t) := by ring
    rw [heq, hf1, hf2, hr_pow]
    have hfac : (φ ^ 2) ^ t * A - (φ ^ 2) ^ t * r ^ t * B =
        (φ ^ 2) ^ t * (A - r ^ t * B) := by ring
    rw [hfac]
    exact mul_pos (pow_pos hφ2_pos t) (by linarith [hrb_bounds.2])
  have hv_pos : 0 < (φ - ψ) * v t := by
    have heq : (φ - ψ) * v t = φ * (ψ * u t + v t) - ψ * (φ * u t + v t) := by ring
    rw [heq, hf1, hf2, hr_pow]
    have hfac : φ * ((φ ^ 2) ^ t * r ^ t * B) - ψ * ((φ ^ 2) ^ t * A) =
        (φ ^ 2) ^ t * (-ψ * A + φ * (r ^ t * B)) := by ring
    rw [hfac]
    exact mul_pos (pow_pos hφ2_pos t) (by linarith [hφrb_bounds.1])
  exact ⟨pos_of_mul_pos_right hu_pos hφ_sub_ψ.le, pos_of_mul_pos_right hv_pos hφ_sub_ψ.le⟩

/-- Eventual symmetry-breaking theorem for arbitrary initial scores `(V, H, E)` on the 5-vertex
branched digraph (Section 4.1.1, `main.tex:412`): without assuming non-conflicting signs on
`δ₁₂(X_1)` and `δ₃₄(X_1)`, whenever `φ δ₁₂(X_1) + δ₃₄(X_1) ≠ 0` (where `φ = (1 + √5) / 2`),
there is a threshold iteration `T` after which both branch gaps share the sign of
`φ δ₁₂(X_1) + δ₃₄(X_1)` and isolate one of the two `q_S = 1` isomorphisms among all 4
branch-preserving matchings. -/
theorem branchedDigraph_branch_gap_eventually
    (V H : Matrix (Fin 5) (Fin 5) ℝ)
    (E : Matrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph) ℝ) :
    let X1 := dgMatrixX branchedDigraph branchedDigraph V H E 0
    (0 < ((1 + Real.sqrt 5) / 2) * branchGapMid X1 + branchGapLeaf X1 →
      ∃ T : ℕ, ∀ t ≥ T,
        let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
        0 < branchGapMid X ∧ 0 < branchGapLeaf X ∧
        lapScoreBijection X (Equiv.swap (1 : Fin 5) 2) <
          lapScoreBijection X (Equiv.refl (Fin 5)) ∧
        lapScoreBijection X (Equiv.swap (3 : Fin 5) 4) <
          lapScoreBijection X (Equiv.refl (Fin 5)) ∧
        lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) <
          lapScoreBijection X (Equiv.refl (Fin 5))) ∧
    (((1 + Real.sqrt 5) / 2) * branchGapMid X1 + branchGapLeaf X1 < 0 →
      ∃ T : ℕ, ∀ t ≥ T,
        let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
        branchGapMid X < 0 ∧ branchGapLeaf X < 0 ∧
        lapScoreBijection X (Equiv.refl (Fin 5)) <
          lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) ∧
        lapScoreBijection X (Equiv.swap (1 : Fin 5) 2) <
          lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) ∧
        lapScoreBijection X (Equiv.swap (3 : Fin 5) 4) <
          lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4)) := by
  intro X1
  have hrec : ∀ t : ℕ,
      branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)) =
        2 * branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E t) +
          branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E t) ∧
      branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)) =
        branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E t) +
          branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E t) := by
    intro t
    rw [dgMatrixX_succ]
    exact branchedDigraph_branch_gap_recurrence _
  constructor
  · intro hpos
    dsimp only [X1] at hpos
    obtain ⟨T, hT⟩ := branch_gap_pos_eventually_aux
      (u := fun t ↦ branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E t))
      (v := fun t ↦ branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E t))
      (fun t ↦ (hrec t).1) (fun t ↦ (hrec t).2) hpos
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨hm, hl⟩ := hT (t + 1) (by omega)
    rcases branchedDigraph_branch_gap_diffs
        (dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)) with ⟨d12, d34, dboth⟩
    exact ⟨hm, hl, by linarith, by linarith, by linarith⟩
  · intro hneg
    have hpos' :
        0 < ((1 + Real.sqrt 5) / 2) *
          (-branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E 0)) +
          (-branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E 0)) := by
      dsimp only [X1] at hneg
      linarith
    obtain ⟨T, hT⟩ := branch_gap_pos_eventually_aux
      (u := fun t ↦ -branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E t))
      (v := fun t ↦ -branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E t))
      (fun t ↦ by rw [(hrec t).1]; ring)
      (fun t ↦ by rw [(hrec t).2]; ring)
      hpos'
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨hm, hl⟩ := hT (t + 1) (by omega)
    have hm' : branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)) < 0 := by
      linarith
    have hl' : branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)) < 0 := by
      linarith
    rcases branchedDigraph_branch_gap_diffs
        (dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)) with ⟨d12, d34, dboth⟩
    exact ⟨hm', hl', by linarith, by linarith, by linarith⟩

private theorem branchedDigraph_opt_id_of_nonopt_lt (X : Matrix (Fin 5) (Fin 5) ℝ)
    (hm : 0 < branchGapMid X) (hl : 0 < branchGapLeaf X)
    (hnonopt : ∀ {σ : Equiv.Perm (Fin 5)}, σ ∉ branchedDigraphOptimalPerms →
      lapScoreBijection X σ < lapScoreBijection X (Equiv.refl (Fin 5)))
    (σ : Equiv.Perm (Fin 5)) :
    IsOptimalLAP X σ ↔ σ = Equiv.refl (Fin 5) := by
  rw [isOptimalLAP_iff]
  rcases branchedDigraph_branch_gap_diffs X with ⟨d12, d34, dboth⟩
  constructor
  · intro hopt
    by_contra hne
    by_cases hmem : σ ∈ branchedDigraphOptimalPerms
    · simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hlt : lapScoreBijection X σ < lapScoreBijection X (Equiv.refl (Fin 5)) := by
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · linarith
        · linarith
        · linarith
      exact absurd (hopt (Equiv.refl (Fin 5))) (not_le_of_gt hlt)
    · exact absurd (hopt (Equiv.refl (Fin 5))) (not_le_of_gt (hnonopt hmem))
  · rintro rfl σ'
    by_cases hmem : σ' ∈ branchedDigraphOptimalPerms
    · simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
    · exact (hnonopt hmem).le

private theorem branchedDigraph_opt_iso_of_nonopt_lt (X : Matrix (Fin 5) (Fin 5) ℝ)
    (hm : branchGapMid X < 0) (hl : branchGapLeaf X < 0)
    (hnonopt : ∀ {σ : Equiv.Perm (Fin 5)}, σ ∉ branchedDigraphOptimalPerms →
      lapScoreBijection X σ < lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4))
    (σ : Equiv.Perm (Fin 5)) :
    IsOptimalLAP X σ ↔ σ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4 := by
  rw [isOptimalLAP_iff]
  set σ_iso : Equiv.Perm (Fin 5) := Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4
  rcases branchedDigraph_branch_gap_diffs X with ⟨d12, d34, dboth⟩
  constructor
  · intro hopt
    by_contra hne
    by_cases hmem : σ ∈ branchedDigraphOptimalPerms
    · simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hlt : lapScoreBijection X σ < lapScoreBijection X σ_iso := by
        rcases hmem with rfl | rfl | rfl | rfl
        · linarith
        · exact absurd rfl hne
        · linarith
        · linarith
      exact absurd (hopt σ_iso) (not_le_of_gt hlt)
    · exact absurd (hopt σ_iso) (not_le_of_gt (hnonopt hmem))
  · rintro rfl σ'
    by_cases hmem : σ' ∈ branchedDigraphOptimalPerms
    · simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
    · exact (hnonopt hmem).le

/-- Global noise symmetry-breaking theorem on the 5-vertex branched digraph (Section 4.1.1,
`main.tex:412`, `fig:ex_undet_1`): for `V = J`, `E = J`, and any small initial noise `H` with
`|H u v| ≤ 1 / 100` (covering `η = 10^-2` and `η = 10^-10`):
1. Without assuming non-conflicting signs on `δ₁₂(X_1)` and `δ₃₄(X_1)`, whenever
   `φ δ₁₂(X_1) + δ₃₄(X_1) ≠ 0` (`φ = (1 + √5) / 2`), eventually for all `t ≥ T` a unique
   `q_S = 1` isomorphism (`id` if `> 0`, `swap 1 2 * swap 3 4` if `< 0`) is globally optimal
   (`IsOptimalLAP`) over all 120 permutations in `Equiv.Perm (Fin 5)`.
2. Whenever the `X_2` gaps share sign (`2 δ₁₂(X_1) + δ₃₄(X_1)` and `δ₁₂(X_1) + δ₃₄(X_1)` both
   `> 0` or both `< 0`), global `IsOptimalLAP` uniqueness holds immediately for EVERY `t ≥ 0`
   (starting at `X_2`). -/
theorem branchedDigraph_noise_symmetry_breaking
    (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hH : ∀ u v : Fin 5, |H u v| ≤ 1 / 100) :
    let V := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X1 := dgMatrixX branchedDigraph branchedDigraph V H E 0
    (0 < ((1 + Real.sqrt 5) / 2) * branchGapMid X1 + branchGapLeaf X1 →
      ∃ T : ℕ, ∀ t ≥ T,
        let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
        0 < branchGapMid X ∧ 0 < branchGapLeaf X ∧
        (∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X σ ↔ σ = Equiv.refl (Fin 5))) ∧
    (((1 + Real.sqrt 5) / 2) * branchGapMid X1 + branchGapLeaf X1 < 0 →
      ∃ T : ℕ, ∀ t ≥ T,
        let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
        branchGapMid X < 0 ∧ branchGapLeaf X < 0 ∧
        (∀ σ : Equiv.Perm (Fin 5),
          IsOptimalLAP X σ ↔ σ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4)) ∧
    (0 < 2 * branchGapMid X1 + branchGapLeaf X1 →
      0 < branchGapMid X1 + branchGapLeaf X1 →
      ∀ t : ℕ,
        let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
        0 < branchGapMid X ∧ 0 < branchGapLeaf X ∧
        (∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X σ ↔ σ = Equiv.refl (Fin 5))) ∧
    (2 * branchGapMid X1 + branchGapLeaf X1 < 0 →
      branchGapMid X1 + branchGapLeaf X1 < 0 →
      ∀ t : ℕ,
        let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
        branchGapMid X < 0 ∧ branchGapLeaf X < 0 ∧
        (∀ σ : Equiv.Perm (Fin 5),
          IsOptimalLAP X σ ↔ σ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4)) := by
  intro V E X1
  obtain ⟨hev_pos, hev_neg⟩ := branchedDigraph_branch_gap_eventually V H E
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    obtain ⟨T, hT⟩ := hev_pos hpos
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨hm, hl, _⟩ := hT t ht
    exact ⟨hm, hl, branchedDigraph_opt_id_of_nonopt_lt _ hm hl
      (fun hσ ↦ branchedDigraph_noisy_nonopt_lt H hH t hσ (by decide))⟩
  · intro hneg
    obtain ⟨T, hT⟩ := hev_neg hneg
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨hm, hl, _⟩ := hT t ht
    exact ⟨hm, hl, branchedDigraph_opt_iso_of_nonopt_lt _ hm hl
      (fun hσ ↦ branchedDigraph_noisy_nonopt_lt H hH t hσ (by decide))⟩
  · intro h1 h2 t
    have hgap : ∀ s : ℕ,
        0 < branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) ∧
        0 < branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) := by
      intro s
      induction s with
      | zero =>
        rw [dgMatrixX_succ]
        rcases branchedDigraph_branch_gap_recurrence _ with ⟨hrm, hrl⟩
        dsimp only [X1] at h1 h2; exact ⟨by linarith, by linarith⟩
      | succ s ih =>
        rw [dgMatrixX_succ]
        rcases branchedDigraph_branch_gap_recurrence _ with ⟨hrm, hrl⟩
        exact ⟨by linarith, by linarith⟩
    obtain ⟨hm, hl⟩ := hgap t
    exact ⟨hm, hl, branchedDigraph_opt_id_of_nonopt_lt _ hm hl
      (fun hσ ↦ branchedDigraph_noisy_nonopt_lt H hH t hσ (by decide))⟩
  · intro h1 h2 t
    have hgap : ∀ s : ℕ,
        branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) < 0 ∧
        branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) < 0 := by
      intro s
      induction s with
      | zero =>
        rw [dgMatrixX_succ]
        rcases branchedDigraph_branch_gap_recurrence _ with ⟨hrm, hrl⟩
        dsimp only [X1] at h1 h2; exact ⟨by linarith, by linarith⟩
      | succ s ih =>
        rw [dgMatrixX_succ]
        rcases branchedDigraph_branch_gap_recurrence _ with ⟨hrm, hrl⟩
        exact ⟨by linarith, by linarith⟩
    obtain ⟨hm, hl⟩ := hgap t
    exact ⟨hm, hl, branchedDigraph_opt_iso_of_nonopt_lt _ hm hl
      (fun hσ ↦ branchedDigraph_noisy_nonopt_lt H hH t hσ (by decide))⟩

private theorem branchedDigraph_init_allOnes_E (V : Matrix (Fin 5) (Fin 5) ℝ) (u v : Fin 5) :
    dgInitMatrix branchedDigraph branchedDigraph V 0
        (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) u v =
      V u v *
        ((directedOutDegree branchedDigraph u : ℝ) * (directedOutDegree branchedDigraph v : ℝ) +
          (directedInDegree branchedDigraph u : ℝ) *
            (directedInDegree branchedDigraph v : ℝ)) := by
  rw [dgInitMatrix_allOnes_E_apply]
  simp

private theorem branchedDigraph_X2_eq (V : Matrix (Fin 5) (Fin 5) ℝ)
    (E : Matrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph) ℝ) :
    dgMatrixX branchedDigraph branchedDigraph V 0 E 1 =
      dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph
          (dgInitMatrix branchedDigraph branchedDigraph V 0 E)) := by
  rw [dgMatrixX_succ, dgMatrixX_zero]

/-- Noiseless structural degeneracy on the 5-vertex branched digraph (Section 4.1.1,
`main.tex:399, 412`): with `V = J`, `H = 0`, `E = J`, at iteration
`k = 2` (`t = 1`), the exact set of globally optimal LAP permutations over all 120 permutations in
`Equiv.Perm (Fin 5)` is `branchedDigraphOptimalPerms` (score `48`); two
(`id` and `swap 1 2 * swap 3 4`) have `q_S = 1`, two (`swap 1 2` and `swap 3 4`) have
`q_S = 1 / 2`, and the average accuracy of both the 4-solution set and the 2-solution set is
`3 / 5 = 0.6`. -/
theorem branchedDigraph_noiseless_degeneracy :
    let V := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X2 := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
    let σ_id : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)
    let σ_iso : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
    let σ_m1 : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    let σ_m2 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    lapScoreBijection X2 σ_id = 48 ∧
    lapScoreBijection X2 σ_iso = 48 ∧
    lapScoreBijection X2 σ_m1 = 48 ∧
    lapScoreBijection X2 σ_m2 = 48 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_id) = 1 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_iso) = 1 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m1) = 1 / 2 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m2) = 1 / 2 ∧
    (matchingAccuracy σ_id σ_id + matchingAccuracy σ_iso σ_id +
      matchingAccuracy σ_m1 σ_id + matchingAccuracy σ_m2 σ_id) / 4 = 3 / 5 ∧
    (matchingAccuracy σ_id σ_id + matchingAccuracy σ_iso σ_id) / 2 = 3 / 5 ∧
    (∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ ∈ branchedDigraphOptimalPerms) := by
  intro V E X2 σ_id σ_iso σ_m1 σ_m2
  have h48 : bdC 1 + 2 * bdA 1 + 2 * bdB 1 = 48 := by simp [bdC, bdA, bdB, bdSeq]; norm_num
  have hmem48 : ∀ ρ ∈ branchedDigraphOptimalPerms, lapScoreBijection X2 ρ = 48 := fun ρ hρ ↦
    ((branchedDigraph_noiseless_lapScore 0 ρ).1 hρ).trans h48
  have hl_id : lapScoreBijection X2 σ_id = 48 := hmem48 σ_id (by decide)
  have hl_iso : lapScoreBijection X2 σ_iso = 48 := hmem48 σ_iso (by decide)
  have hl_m1 : lapScoreBijection X2 σ_m1 = 48 := hmem48 σ_m1 (by decide)
  have hl_m2 : lapScoreBijection X2 σ_m2 = 48 := hmem48 σ_m2 (by decide)
  have hq_id :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_id) =
        1 := by
    rw [directedStructuralQuality_equiv_eq_one_iff branchedDigraph branchedDigraph (by
      rw [branchedDigraph_edgeCount]; norm_num)]
    intro u v; rfl
  have hq_iso :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_iso) =
        1 := by
    rw [directedStructuralQuality_equiv_eq_one_iff branchedDigraph branchedDigraph (by
      rw [branchedDigraph_edgeCount]; norm_num)]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hq_m1 :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m1) =
        1 / 2 := by
    rw [directedStructuralQuality_eq, branchedDigraph_edgeCount]
    simp only [OfNat.ofNat_ne_zero, and_self, ↓reduceIte, trace_transpose_mul_eq_sum_sq,
      discrepancyMatrix_eq, Matrix.sub_apply, Matrix.mul_apply, directedAdjMatrix_apply,
      equivMatchingMatrix_apply, Fin.sum_univ_five, σ_m1, Equiv.swap_apply_def]
    norm_num [branchedDigraph]
  have hq_m2 :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m2) =
        1 / 2 := by
    rw [directedStructuralQuality_eq, branchedDigraph_edgeCount]
    simp only [OfNat.ofNat_ne_zero, and_self, ↓reduceIte, trace_transpose_mul_eq_sum_sq,
      discrepancyMatrix_eq, Matrix.sub_apply, Matrix.mul_apply, directedAdjMatrix_apply,
      equivMatchingMatrix_apply, Fin.sum_univ_five, σ_m2, Equiv.swap_apply_def]
    norm_num [branchedDigraph]
  have hacc : ∀ ρ : Equiv.Perm (Fin 5), ∀ c : ℕ,
      (Finset.univ.filter fun v : Fin 5 ↦ ρ v = σ_id v).card = c →
      matchingAccuracy ρ σ_id = (c : ℝ) / 5 := fun ρ c hc ↦ by
    rw [matchingAccuracy_eq, hc, Fintype.card_fin]; norm_num
  have hacc_id : matchingAccuracy σ_id σ_id = 1 := by
    rw [hacc σ_id 5 (by decide)]; norm_num
  have hacc_iso : matchingAccuracy σ_iso σ_id = 1 / 5 := by
    simpa using hacc σ_iso 1 (by decide)
  have hacc_m1 : matchingAccuracy σ_m1 σ_id = 3 / 5 := hacc σ_m1 3 (by decide)
  have hacc_m2 : matchingAccuracy σ_m2 σ_id = 3 / 5 := hacc σ_m2 3 (by decide)
  have hopt_iff :
      ∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ ∈ branchedDigraphOptimalPerms := by
    have hbd1 : bdD 1 + 2 * bdA 1 + 2 * bdB 1 = 30 := by
      simp [bdD, bdA, bdB, bdSeq, bdOff]; norm_num
    have hbd2 : bdC 1 + bdA 1 + bdE 1 + 2 * bdB 1 = 42 := by
      simp [bdC, bdA, bdB, bdE, bdSeq, bdOff]; norm_num
    have hlt : ∀ {σ}, σ ∉ branchedDigraphOptimalPerms → lapScoreBijection X2 σ < 48 := by
      intro σ hnot
      rcases (branchedDigraph_noiseless_lapScore 0 σ).2 hnot with h1 | h2 <;> linarith
    intro σ
    rw [isOptimalLAP_iff]
    refine ⟨fun hopt ↦ ?_, fun hmem σ' ↦ ?_⟩
    · by_contra hnot
      exact absurd (hopt σ_id) (not_le_of_gt (by linarith [hlt hnot, hl_id]))
    · by_cases hmem' : σ' ∈ branchedDigraphOptimalPerms
      · linarith [hmem48 σ hmem, hmem48 σ' hmem']
      · linarith [hmem48 σ hmem, hlt hmem']
  refine ⟨hl_id, hl_iso, hl_m1, hl_m2, hq_id, hq_iso, hq_m1, hq_m2, ?_, ?_, hopt_iff⟩
  · rw [hacc_id, hacc_iso, hacc_m1, hacc_m2]; norm_num
  · rw [hacc_id, hacc_iso]; norm_num

/-- Attribute propagation theorem on the 5-vertex branched digraph (Section 4.1.2,
`main.tex:421-432`): distinguishing vertex `1` (paper's vertex `2`) with
a categorical attribute propagates across the branch `1 → 3` in GASM so that at `k = 2` (`t = 1`),
`X_2(3, 3) = X_2(4, 4) = 3` while `X_2(3, 4) = X_2(4, 3) = 1`, strictly lifting the degeneracy
between vertices `3` and `4` (paper's `4` and `5`) and making `id` the unique global optimal LAP
matching (`q_S = 1`, `γ = 1`) over all 120 permutations in `Equiv.Perm (Fin 5)`. -/
theorem branchedDigraph_attribute_propagation :
    let attr : Fin 5 → Bool := fun v ↦ v == 1
    let V := categoricalAttrMatrixNoError attr attr
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X2 := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
    X2 3 3 = 3 ∧ X2 4 4 = 3 ∧ X2 3 4 = 1 ∧ X2 4 3 = 1 ∧
    lapScoreBijection X2 (Equiv.swap (3 : Fin 5) 4) <
      lapScoreBijection X2 (Equiv.refl (Fin 5)) ∧
    lapScoreBijection X2 (Equiv.swap (1 : Fin 5) 2) <
      lapScoreBijection X2 (Equiv.refl (Fin 5)) ∧
    lapScoreBijection X2 (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) <
      lapScoreBijection X2 (Equiv.refl (Fin 5)) ∧
    (∀ σ : Equiv.Perm (Fin 5), σ ≠ Equiv.refl (Fin 5) →
      lapScoreBijection X2 σ < lapScoreBijection X2 (Equiv.refl (Fin 5))) ∧
    (∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ = Equiv.refl (Fin 5)) := by
  intro attr V E X2
  have hX2_eq : X2 = dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph
        (dgInitMatrix branchedDigraph branchedDigraph V 0 E)) :=
    branchedDigraph_X2_eq V E
  have hEntry : ∀ u v : Fin 5,
      X2 u v =
        match u, v with
        | 0, 0 => 20 | 0, 1 => 1 | 0, 2 => 5 | 0, 3 => 0 | 0, 4 => 0
        | 1, 0 => 1 | 1, 1 => 9 | 1, 2 => 5 | 1, 3 => 0 | 1, 4 => 2
        | 2, 0 => 5 | 2, 1 => 5 | 2, 2 => 9 | 2, 3 => 1 | 2, 4 => 3
        | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 3 | 3, 4 => 1
        | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 3 := by
    intro u v
    rw [hX2_eq, branchedDigraph_step_apply]
    simp only [Fin.sum_univ_five, E, branchedDigraph_init_allOnes_E, V,
      categoricalAttrMatrixNoError_apply, attr, branchedDigraph_outDegree_val,
      branchedDigraph_inDegree_val, directedAdjMatrix_apply]
    fin_cases u <;> fin_cases v <;> simp [branchedDigraph] <;> norm_num
  have h33' : X2 3 3 = 3 := hEntry 3 3
  have h44' : X2 4 4 = 3 := hEntry 4 4
  have h34' : X2 3 4 = 1 := hEntry 3 4
  have h43' : X2 4 3 = 1 := hEntry 4 3
  have hrefl : lapScoreBijection X2 (Equiv.refl (Fin 5)) = 44 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, hEntry]
    norm_num
  have hfin : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  have hstrict : ∀ σ : Equiv.Perm (Fin 5), σ ≠ Equiv.refl (Fin 5) →
      lapScoreBijection X2 σ < lapScoreBijection X2 (Equiv.refl (Fin 5)) := by
    intro σ hne
    have hrow0 : X2 0 (σ 0) ≤ 20 ∧ (σ 0 ≠ 0 → X2 0 (σ 0) ≤ 5) := by
      rcases hfin (σ 0) with h | h | h | h | h <;> simp [hEntry, h]; norm_num
    have hrow1 : X2 1 (σ 1) ≤ 9 ∧ (σ 1 ≠ 1 → X2 1 (σ 1) ≤ 5) := by
      rcases hfin (σ 1) with h | h | h | h | h <;> simp [hEntry, h] <;> norm_num
    have hrow2 : X2 2 (σ 2) ≤ 9 ∧ (σ 2 ≠ 2 → X2 2 (σ 2) ≤ 5) := by
      rcases hfin (σ 2) with h | h | h | h | h <;> simp [hEntry, h] <;> norm_num
    have hrow3 : X2 3 (σ 3) ≤ 3 ∧ (σ 3 ≠ 3 → X2 3 (σ 3) ≤ 1) := by
      rcases hfin (σ 3) with h | h | h | h | h <;> simp [hEntry, h]
    have hrow4 : X2 4 (σ 4) ≤ 3 := by
      rcases hfin (σ 4) with h | h | h | h | h <;> simp [hEntry, h]; norm_num
    have hfix : σ 0 ≠ 0 ∨ σ 1 ≠ 1 ∨ σ 2 ≠ 2 ∨ σ 3 ≠ 3 := by
      by_contra hall
      push Not at hall
      apply hne; apply Equiv.Perm.ext; intro x; fin_cases x
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2
      · rcases hfin (σ 4) with h | h | h | h | h
        · exact absurd (σ.injective (h.trans hall.1.symm)) (by decide)
        · exact absurd (σ.injective (h.trans hall.2.1.symm)) (by decide)
        · exact absurd (σ.injective (h.trans hall.2.2.1.symm)) (by decide)
        · exact absurd (σ.injective (h.trans hall.2.2.2.symm)) (by decide)
        · exact h
    rw [hrefl, lapScoreBijection_eq, Fin.sum_univ_five]
    rcases hfix with h0 | h1 | h2 | h3
    · have := hrow0.2 h0; linarith [hrow1.1, hrow2.1, hrow3.1, hrow4]
    · have := hrow1.2 h1; linarith [hrow0.1, hrow2.1, hrow3.1, hrow4]
    · have := hrow2.2 h2; linarith [hrow0.1, hrow1.1, hrow3.1, hrow4]
    · have := hrow3.2 h3; linarith [hrow0.1, hrow1.1, hrow2.1, hrow4]
  have hopt_iff : ∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ = Equiv.refl (Fin 5) := by
    intro σ
    rw [isOptimalLAP_iff]
    constructor
    · intro hopt
      by_contra hne
      exact absurd (hopt (Equiv.refl (Fin 5))) (not_le_of_gt (hstrict σ hne))
    · rintro rfl σ'
      by_cases hne : σ' = Equiv.refl (Fin 5)
      · rw [hne]
      · exact (hstrict σ' hne).le
  exact ⟨h33', h44', h34', h43',
    hstrict _ (by decide), hstrict _ (by decide), hstrict _ (by decide), hstrict, hopt_iff⟩

private theorem branchedDigraph_incompat_X2_entry (u v : Fin 5) :
    dgMatrixX branchedDigraph branchedDigraph
        (categoricalAttrMatrixNoError (fun _ ↦ false) (fun w ↦ w == 1)) 0
        (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) 1 u v =
      match u, v with
      | 0, 0 => 20 | 0, 1 => 2 | 0, 2 => 6 | 0, 3 => 0 | 0, 4 => 0
      | 1, 0 => 5 | 1, 1 => 5 | 1, 2 => 9 | 1, 3 => 1 | 1, 4 => 3
      | 2, 0 => 5 | 2, 1 => 5 | 2, 2 => 9 | 2, 3 => 1 | 2, 4 => 3
      | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 1 | 3, 4 => 3
      | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 3 := by
  rw [branchedDigraph_X2_eq, branchedDigraph_step_apply]
  simp only [Fin.sum_univ_five, branchedDigraph_init_allOnes_E,
    categoricalAttrMatrixNoError_apply, branchedDigraph_outDegree_val,
    branchedDigraph_inDegree_val, directedAdjMatrix_apply]
  fin_cases u <;> fin_cases v <;> simp [branchedDigraph] <;> norm_num

private theorem branchedDigraph_incompat_X2_nonopt_le {σ : Equiv.Perm (Fin 5)}
    (hnot : σ ∉ branchedDigraphOptimalPerms) :
    lapScoreBijection (dgMatrixX branchedDigraph branchedDigraph
      (categoricalAttrMatrixNoError (fun _ ↦ false) (fun w ↦ w == 1)) 0
      (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) 1) σ ≤ 35 := by
  set X2 := dgMatrixX branchedDigraph branchedDigraph
    (categoricalAttrMatrixNoError (fun _ ↦ false) (fun w ↦ w == 1)) 0
    (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) 1
  have hEntry : ∀ u v : Fin 5, X2 u v =
      match u, v with
      | 0, 0 => 20 | 0, 1 => 2 | 0, 2 => 6 | 0, 3 => 0 | 0, 4 => 0
      | 1, 0 => 5 | 1, 1 => 5 | 1, 2 => 9 | 1, 3 => 1 | 1, 4 => 3
      | 2, 0 => 5 | 2, 1 => 5 | 2, 2 => 9 | 2, 3 => 1 | 2, 4 => 3
      | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 1 | 3, 4 => 3
      | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 3 :=
    branchedDigraph_incompat_X2_entry
  rw [mem_branchedDigraphOptimalPerms_iff] at hnot
  have hfin : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  by_cases h0 : σ 0 = 0
  · have h12 : ¬ (σ 1 = 1 ∨ σ 1 = 2) ∨ ¬ (σ 2 = 1 ∨ σ 2 = 2) := by
      by_contra hcon; push Not at hcon; exact hnot ⟨h0, hcon.1, hcon.2⟩
    have hsum3 : X2 3 (σ 1) + X2 3 (σ 2) + X2 3 (σ 3) + X2 3 (σ 4) = 9 := by
      have hcomp : ∑ i : Fin 5, X2 3 (σ i) = ∑ j : Fin 5, X2 3 j :=
        Equiv.sum_comp σ (fun j ↦ X2 3 j)
      rw [Fin.sum_univ_five, Fin.sum_univ_five, h0] at hcomp
      simp only [hEntry] at hcomp ⊢
      linarith
    have hrow2 : ∀ j : Fin 5, X2 2 j = X2 1 j := fun j ↦ by fin_cases j <;> simp [hEntry]
    have hrow4 : ∀ j : Fin 5, X2 4 j = X2 3 j := fun j ↦ by fin_cases j <;> simp [hEntry]
    have hdiff_le : ∀ j : Fin 5, j ≠ 0 →
        X2 1 j - X2 3 j ≤ (if j = 2 then (6 : ℝ) else if j = 1 then 3 else 0) := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [hEntry]; norm_num
      · simp [hEntry]; norm_num
      · simp [hEntry]
      · simp [hEntry]
    have h1ne0 : σ 1 ≠ 0 := fun heq ↦ absurd (σ.injective (heq.trans h0.symm)) (by decide)
    have h2ne0 : σ 2 ≠ 0 := fun heq ↦ absurd (σ.injective (heq.trans h0.symm)) (by decide)
    have hd1 := hdiff_le (σ 1) h1ne0
    have hd2 := hdiff_le (σ 2) h2ne0
    have hpair : (X2 1 (σ 1) - X2 3 (σ 1)) + (X2 1 (σ 2) - X2 3 (σ 2)) ≤ 6 := by
      rcases h12 with h1 | h2
      · have : ¬ (σ 1 = 1) ∧ ¬ (σ 1 = 2) := not_or.mp h1
        have hd1' : X2 1 (σ 1) - X2 3 (σ 1) ≤ 0 := by simpa [this.1, this.2] using hd1
        have hd2' : X2 1 (σ 2) - X2 3 (σ 2) ≤ 6 := by split_ifs at hd2 <;> linarith
        linarith
      · have : ¬ (σ 2 = 1) ∧ ¬ (σ 2 = 2) := not_or.mp h2
        have hd2' : X2 1 (σ 2) - X2 3 (σ 2) ≤ 0 := by simpa [this.1, this.2] using hd2
        have hd1' : X2 1 (σ 1) - X2 3 (σ 1) ≤ 6 := by split_ifs at hd1 <;> linarith
        linarith
    rw [lapScoreBijection_eq, Fin.sum_univ_five, h0, hrow2, hrow4]
    have hx00 : X2 0 0 = 20 := hEntry 0 0
    linarith
  · have h0_le : X2 0 (σ 0) ≤ 6 := by
      rcases hfin (σ 0) with h | h | h | h | h
      · exact absurd h h0
      all_goals norm_num [hEntry, h]
    have h1_le : X2 1 (σ 1) ≤ 9 := by
      rcases hfin (σ 1) with h | h | h | h | h <;> simp [hEntry, h] <;> norm_num
    have h2_le : X2 2 (σ 2) ≤ 9 := by
      rcases hfin (σ 2) with h | h | h | h | h <;> simp [hEntry, h] <;> norm_num
    have h3_le : X2 3 (σ 3) ≤ 3 := by
      rcases hfin (σ 3) with h | h | h | h | h <;> simp [hEntry, h]; norm_num
    have h4_le : X2 4 (σ 4) ≤ 3 := by
      rcases hfin (σ 4) with h | h | h | h | h <;> simp [hEntry, h]; norm_num
    rw [lapScoreBijection_eq, Fin.sum_univ_five]
    linarith

/-- Incompatible single-vertex attribute theorem on the 5-vertex branched digraph (Section
4.1.3, `main.tex:434-454`): when all
vertices of `G_A` share attribute `false` while vertex `1` (paper's vertex `2`) of `G_B` has
incompatible attribute `true`, GASM modifies `X_1` symmetrically (`δ₁₂(X_1) = 0`, `δ₃₄(X_1) = 0`)
and yields `X_2` scores `X_2(0,0) = 20`, `X_2(1,1) = X_2(2,1) = 5`, `X_2(1,2) = X_2(2,2) = 9`,
`X_2(3,3) = X_2(4,3) = 1`, `X_2(3,4) = X_2(4,4) = 3`, so the exact global optimal LAP set over all
120 permutations in `Equiv.Perm (Fin 5)` is `branchedDigraphOptimalPerms` (at LAP score `38`),
preserving the structural preference over mismatched levels. -/
theorem branchedDigraph_incompatible_attribute :
    let attrA : Fin 5 → Bool := fun _ ↦ false
    let attrB : Fin 5 → Bool := fun v ↦ v == 1
    let V := categoricalAttrMatrixNoError attrA attrB
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X1 := dgMatrixX branchedDigraph branchedDigraph V 0 E 0
    let X2 := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
    let σ_id : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)
    let σ_iso : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
    branchGapMid X1 = 0 ∧ branchGapLeaf X1 = 0 ∧
    X2 0 0 = 20 ∧ X2 1 1 = 5 ∧ X2 2 1 = 5 ∧ X2 1 2 = 9 ∧ X2 2 2 = 9 ∧
    X2 3 3 = 1 ∧ X2 4 3 = 1 ∧ X2 3 4 = 3 ∧ X2 4 4 = 3 ∧
    lapScoreBijection X2 σ_id = 38 ∧ lapScoreBijection X2 σ_iso = 38 ∧
    lapScoreBijection X2 (Equiv.swap (1 : Fin 5) 2) = 38 ∧
    lapScoreBijection X2 (Equiv.swap (3 : Fin 5) 4) = 38 ∧
    (∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ ∈ branchedDigraphOptimalPerms) := by
  intro attrA attrB V E X1 X2 σ_id σ_iso
  have hEntry := branchedDigraph_incompat_X2_entry
  have hgap1 : branchGapMid X1 = 0 := by
    dsimp only [X1, V, E]; rw [dgMatrixX_zero]
    simp only [branchGapMid, branchedDigraph_init_allOnes_E, categoricalAttrMatrixNoError_apply,
      attrA, attrB, branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have hgap2 : branchGapLeaf X1 = 0 := by
    dsimp only [X1, V, E]; rw [dgMatrixX_zero]
    simp only [branchGapLeaf, branchedDigraph_init_allOnes_E, categoricalAttrMatrixNoError_apply,
      attrA, attrB, branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have hl_id : lapScoreBijection X2 σ_id = 38 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_id, Equiv.refl_apply, X2, V, E, attrA,
      attrB, hEntry]; norm_num
  have hl_iso : lapScoreBijection X2 σ_iso = 38 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_iso, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, X2, V, E, attrA, attrB, hEntry]; norm_num
  have hl_m1 : lapScoreBijection X2 (Equiv.swap (1 : Fin 5) 2) = 38 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.swap_apply_def, X2, V, E, attrA,
      attrB, hEntry]; norm_num
  have hl_m2 : lapScoreBijection X2 (Equiv.swap (3 : Fin 5) 4) = 38 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.swap_apply_def, X2, V, E, attrA,
      attrB, hEntry]; norm_num
  have hmem38 : ∀ {σ : Equiv.Perm (Fin 5)},
      σ ∈ branchedDigraphOptimalPerms → lapScoreBijection X2 σ = 38 := fun {σ} hmem ↦ by
    simp only [branchedDigraphOptimalPerms, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> assumption
  have hopt_iff :
      ∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ ∈ branchedDigraphOptimalPerms := by
    intro σ
    rw [isOptimalLAP_iff]
    constructor
    · intro hopt
      by_contra hnot
      have hle : lapScoreBijection X2 σ ≤ 35 := branchedDigraph_incompat_X2_nonopt_le hnot
      have hge := hopt σ_id
      linarith
    · intro hmem σ'
      have hσ := hmem38 hmem
      by_cases hmem' : σ' ∈ branchedDigraphOptimalPerms
      · linarith [hmem38 hmem']
      · have hle : lapScoreBijection X2 σ' ≤ 35 := branchedDigraph_incompat_X2_nonopt_le hmem'
        linarith
  exact ⟨hgap1, hgap2, hEntry 0 0, hEntry 1 1, hEntry 2 1, hEntry 1 2, hEntry 2 2,
    hEntry 3 3, hEntry 4 3, hEntry 3 4, hEntry 4 4, hl_id, hl_iso, hl_m1, hl_m2, hopt_iff⟩

/-- Noise-induced global symmetry breaking for the incompatible-attribute branched digraph at
`X_2` (Section 4.1.3, `fig:ex_undet_3-d,e`, `main.tex:444-445, 453`): adding small initial noise
`H` with `|H u v| ≤ 1 / 100` breaks the 4-way tie at score `38` and uniquely isolates one of the
two `q_S = 1` isomorphisms over all 120 permutations in `Equiv.Perm (Fin 5)`. -/
theorem branchedDigraph_incompatible_attribute_noise_breaking
    (H : Matrix (Fin 5) (Fin 5) ℝ) (hH : ∀ u v : Fin 5, |H u v| ≤ 1 / 100) :
    let attrA : Fin 5 → Bool := fun _ ↦ false
    let attrB : Fin 5 → Bool := fun v ↦ v == 1
    let V := categoricalAttrMatrixNoError attrA attrB
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X1 := dgMatrixX branchedDigraph branchedDigraph V H E 0
    let X2 := dgMatrixX branchedDigraph branchedDigraph V H E 1
    (0 < 2 * branchGapMid X1 + branchGapLeaf X1 →
      0 < branchGapMid X1 + branchGapLeaf X1 →
      ∀ σ : Equiv.Perm (Fin 5), IsOptimalLAP X2 σ ↔ σ = Equiv.refl (Fin 5)) ∧
    (2 * branchGapMid X1 + branchGapLeaf X1 < 0 →
      branchGapMid X1 + branchGapLeaf X1 < 0 →
      ∀ σ : Equiv.Perm (Fin 5),
        IsOptimalLAP X2 σ ↔ σ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) := by
  intro attrA attrB V E X1 X2
  let J := allOnesMatrix (Fin 5) (Fin 5)
  let X2₀ := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
  let X2J := dgMatrixX branchedDigraph branchedDigraph J 0 E 1
  have hpert : ∀ ρ : Equiv.Perm (Fin 5),
      lapScoreBijection X2₀ ρ - (1 / 100 : ℝ) * lapScoreBijection X2J ρ ≤
        lapScoreBijection X2 ρ ∧
      lapScoreBijection X2 ρ ≤
        lapScoreBijection X2₀ ρ + (1 / 100 : ℝ) * lapScoreBijection X2J ρ := by
    intro ρ
    have hs := branchedDigraph_perturb_sandwich V H hH 1
    simp only [lapScoreBijection_eq, Finset.mul_sum]
    constructor
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun u _ ↦ (hs u (ρ u)).1
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ ↦ (hs u (ρ u)).2
  have hJ_le : ∀ ρ : Equiv.Perm (Fin 5), lapScoreBijection X2J ρ ≤ 48 := by
    intro ρ
    have h48 : bdC 1 + 2 * bdA 1 + 2 * bdB 1 = 48 := by simp [bdC, bdA, bdB, bdSeq]; norm_num
    have hbd1 : bdD 1 + 2 * bdA 1 + 2 * bdB 1 = 30 := by
      simp [bdD, bdA, bdB, bdSeq, bdOff]; norm_num
    have hbd2 : bdC 1 + bdA 1 + bdE 1 + 2 * bdB 1 = 42 := by
      simp [bdC, bdA, bdB, bdE, bdSeq, bdOff]; norm_num
    by_cases hmem : ρ ∈ branchedDigraphOptimalPerms
    · exact (((branchedDigraph_noiseless_lapScore 0 ρ).1 hmem).trans h48).le
    · rcases (branchedDigraph_noiseless_lapScore 0 ρ).2 hmem with h1 | h2 <;> linarith
  have hnonopt : ∀ {σ τ : Equiv.Perm (Fin 5)},
      σ ∉ branchedDigraphOptimalPerms → τ ∈ branchedDigraphOptimalPerms →
      lapScoreBijection X2 σ < lapScoreBijection X2 τ := by
    intro σ τ hσ hτ
    have hopt_iff := branchedDigraph_incompatible_attribute.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hopt_id : IsOptimalLAP X2₀ (Equiv.refl (Fin 5)) :=
      (hopt_iff (Equiv.refl (Fin 5))).mpr (by decide)
    have hopt_τ : IsOptimalLAP X2₀ τ := (hopt_iff τ).mpr hτ
    rw [isOptimalLAP_iff] at hopt_id hopt_τ
    have hmax := hopt_τ (Equiv.refl (Fin 5))
    have hmin := hopt_id τ
    have hτ_score : lapScoreBijection X2₀ τ = 38 := by
      linarith [branchedDigraph_incompatible_attribute.2.2.2.2.2.2.2.2.2.2.2.1]
    have hσ_score : lapScoreBijection X2₀ σ ≤ 35 := branchedDigraph_incompat_X2_nonopt_le hσ
    have hσ_hi := (hpert σ).2
    have hτ_lo := (hpert τ).1
    have hJσ := hJ_le σ
    have hJτ := hJ_le τ
    linarith
  have hrec : branchGapMid X2 = 2 * branchGapMid X1 + branchGapLeaf X1 ∧
      branchGapLeaf X2 = branchGapMid X1 + branchGapLeaf X1 := by
    dsimp only [X2, X1]; rw [dgMatrixX_succ]; exact branchedDigraph_branch_gap_recurrence _
  constructor
  · intro h1 h2
    exact branchedDigraph_opt_id_of_nonopt_lt X2 (by linarith) (by linarith)
      (fun hσ ↦ hnonopt hσ (by decide))
  · intro h1 h2
    exact branchedDigraph_opt_iso_of_nonopt_lt X2 (by linarith) (by linarith)
      (fun hσ ↦ hnonopt hσ (by decide))

/-- Unconditional non-vacuity witness for the directed and undirected GASM spectral convergence
theorems (`dgScoreX_normalized_tendsto`, `ugScoreX_normalized_tendsto`), the global noise
symmetry-breaking theorem (`branchedDigraph_noise_symmetry_breaking`), and the incompatible
noise theorem (`branchedDigraph_incompatible_attribute_noise_breaking`). -/
theorem gasm_convergence_and_symmetry_nonvacuity :
    (dgMatrixX branchedDigraph branchedDigraph (allOnesMatrix (Fin 5) (Fin 5)) 0
      (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) 1 ≠ 0) ∧
    (ugMatrixX path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
      (allOnesMatrix path4Graph.Edge path4Graph.Edge) 1 ≠ 0) ∧
    (let H₀ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun u v ↦ if u = 1 ∧ v = 1 then 1 / 100 else 0
     let V := allOnesMatrix (Fin 5) (Fin 5)
     let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
     let X1 := dgMatrixX branchedDigraph branchedDigraph V H₀ E 0
     (∀ u v : Fin 5, |H₀ u v| ≤ 1 / 100) ∧
     0 < ((1 + Real.sqrt 5) / 2) * branchGapMid X1 + branchGapLeaf X1 ∧
     0 < 2 * branchGapMid X1 + branchGapLeaf X1 ∧
     0 < branchGapMid X1 + branchGapLeaf X1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h48 := branchedDigraph_noiseless_degeneracy.1
    rw [h0] at h48
    simp only [lapScoreBijection_eq, Matrix.zero_apply, Finset.sum_const_zero] at h48
    norm_num at h48
  · intro h0
    let init := ugInitMatrix path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
      (allOnesMatrix path4Graph.Edge path4Graph.Edge)
    let I := path4Graph.incidenceMatrix
    let E := allOnesMatrix path4Graph.Edge path4Graph.Edge
    let e₀ : path4Graph.Edge := ⟨s(0, 1), by
      rw [UndirectedGraph.hasEdge_mk, path4Graph_adj_iff]; simp [SimpleGraph.pathGraph_adj]⟩
    have hinc_nn : ∀ u e, 0 ≤ I u e := fun u e ↦ by
      simp only [I, UndirectedGraph.incidenceMatrix_apply]; split_ifs <;> norm_num
    have hinc_pos : 0 < I 0 e₀ := by simp [I, UndirectedGraph.incidenceMatrix_apply, e₀]
    have hsand_nn : ∀ {α β : Type} [Fintype α] [Fintype β]
        (B : Matrix α β ℝ) (C : Matrix β β ℝ),
        (∀ x y, 0 ≤ B x y) → (∀ x y, 0 ≤ C x y) → ∀ x y, 0 ≤ (B * C * Bᵀ) x y := by
      intro α β _ _ B C hB hC x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun b _ ↦ mul_nonneg
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hB x a) (hC a b)) (hB y b)
    have hsand_pos : ∀ {α β : Type} [Fintype α] [Fintype β]
        (B : Matrix α β ℝ) (C : Matrix β β ℝ) (i : α) (j : β),
        (∀ x y, 0 ≤ B x y) → (∀ x y, 0 ≤ C x y) →
        0 < B i j → 0 < C j j → 0 < (B * C * Bᵀ) i i := by
      intro α β _ _ B C i j hB hC hBij hCjj
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ ↦ mul_nonneg
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hB i a) (hC a b)) (hB i b)) (Finset.mem_univ j))
      refine lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun a _ ↦ mul_nonneg (hB i a) (hC a j)) (Finset.mem_univ j))
        (hB i j))
    have hinit_eq : init = I * E * Iᵀ := by
      ext u v
      simp [init, ugInitMatrix_eq, Matrix.hadamard_apply, allOnesMatrix_apply, I, E]
    have hinit_nn : ∀ u v, 0 ≤ init u v := by
      rw [hinit_eq]; exact hsand_nn I E hinc_nn (fun _ _ ↦ by simp [E, allOnesMatrix_apply])
    have hinit_pos : 0 < init 0 0 := by
      rw [hinit_eq]
      exact hsand_pos I E 0 e₀ hinc_nn (fun _ _ ↦ by simp [E, allOnesMatrix_apply])
        hinc_pos (by simp [E, allOnesMatrix_apply])
    have hY_nn : ∀ a b, 0 ≤ (Iᵀ * init * I) a b :=
      hsand_nn Iᵀ init (fun x y ↦ hinc_nn y x) hinit_nn
    have hY_pos : 0 < (Iᵀ * init * I) e₀ e₀ :=
      hsand_pos Iᵀ init e₀ 0 (fun x y ↦ hinc_nn y x) hinit_nn hinc_pos hinit_pos
    have hpos : 0 < ugMatrixX path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0 E 1 0 0 := by
      rw [ugMatrixX_succ, ugMatrixX_zero, ugMatrixStepX_eq, ugMatrixStepY_eq]
      exact hsand_pos I (Iᵀ * init * I) 0 e₀ hinc_nn hY_nn hinc_pos hY_pos
    rw [h0, Matrix.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  · intro H₀ V E X1
    have hH₀ : ∀ u v : Fin 5, |H₀ u v| ≤ 1 / 100 := fun u v ↦ by
      dsimp only [H₀]; rw [Matrix.of_apply]; split_ifs <;> norm_num
    have hmid : branchGapMid X1 = 1 / 50 := by
      dsimp only [branchGapMid, X1, E]
      rw [dgMatrixX_zero, dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply,
        dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply]
      simp only [V, H₀, allOnesMatrix_apply, Matrix.of_apply, branchedDigraph_outDegree_val,
        branchedDigraph_inDegree_val]
      norm_num
    have hleaf : branchGapLeaf X1 = 0 := by
      dsimp only [branchGapLeaf, X1, E]
      rw [dgMatrixX_zero, dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply,
        dgInitMatrix_allOnes_E_apply, dgInitMatrix_allOnes_E_apply]
      simp only [V, H₀, allOnesMatrix_apply, Matrix.of_apply, branchedDigraph_outDegree_val,
        branchedDigraph_inDegree_val]
      norm_num
    have hsqrt : 0 < (1 + Real.sqrt 5) / 2 := by positivity
    refine ⟨hH₀, ?_, by linarith, by linarith⟩
    rw [hmid, hleaf]; nlinarith

end Papers.arxiv_2409_20212
