module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson,
   P. N. Smith, C. C. Pain, "Coarsening and parallelism with reduction multigrids for hyperbolic
   Boltzmann transport", arXiv:2408.08262, https://arxiv.org/abs/2408.08262. Original paper
   UK Ministry of Defence © Crown owned copyright 2024/AWE, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parallel Two-Pass CF Splitting: PMISR and Diagonal Dominance Cleanup (DDC)

This module formalizes the two-pass coarse/fine (CF) splitting algorithm introduced in Section 4
of Dargaville, Smedley-Stevenson, Smith, and Pain (`arXiv:2408.08262`) for reduction multigrids
applied to hyperbolic Boltzmann transport problems:

1. **Strength of connection and symmetrized SoC graph**: `offDiagMaxNorm`,
   `strongDepSet` ($S_i$), `strongInfSet` ($S_i^{\mathrm{T}}$), and `symmSocGraph`, together with
   antitonicity in the strength threshold $\alpha$, exact off-diagonal support characterization at
   $\alpha = 0$, emptiness for $\alpha > 1$, and nonemptiness on rows with nonzero off-diagonal
   couplings for $0 \le \alpha \le 1$.
2. **Heuristics H1R and H2R**: `IsH1RSplitting` (independence in the symmetrized SoC graph),
   `diagDomRatio` ($\theta_i$), and `IsH2RSplitting` (row-wise diagonal dominance bound
   $\theta_i \le \alpha_{\mathrm{diag}}$ on the fine-fine block $A_{\mathrm{ff}}$), together with
   off-diagonal entry bounds and exact diagonality of $A_{\mathrm{ff}}$ at $\alpha = 0$.
3. **Pass 1 — PMISR**: `pmisrWeight`, `pmisrInit`, `pmisrCandidates`,
   `pmisrStep`, and `pmisr`. We prove initialization isolation (`pmisrInit_spec`), loop invariant
   preservation (`pmisrStep_invariant`), unconditional CF partitioning and **H1R** satisfaction for
   any loop cap `maxLoops` (`pmisr_isPartition`, `pmisr_isIndepSet`), maximality of the resulting
   independent set after $|V|$ iterations under edge-distinct weights
   (`pmisr_maximal_of_edge_distinct`), and an explicit `Fin 4` separation witness against PMIS
   "swap" (`pmisr_ne_pmisSwap_witness`).
4. **Pass 2 — Diagonal Dominance Cleanup and two-pass PMISR DDC**:
   `ddcDrop`, `ddcStep`, and `pmisrDDC`. We prove partition preservation, **H1R** preservation,
   monotonic decrease of retained row dominance ratios (`diagDomRatio_ddcStep_le`), unconditional
   **H2R** satisfaction (`isH2RSplitting_ddcStep`), strict row diagonal dominance and invertibility
   (`IsUnit`) of the principal submatrix $A_{\mathrm{ff}}$ via Levy–Desplanques and Varah's
   $\ell_\infty$ inverse bound when $\alpha_{\mathrm{diag}} < 1$, invariance on diagonal blocks
   (`ddcStep_eq_self_of_isDiag`), and the uniform $B$-bin histogram threshold approximation bound
   $M / B$ (`binnedThreshold_approx_bound`).

## Main declarations

- `Papers.arxiv_2408_08262.offDiagMaxNorm`, `Papers.arxiv_2408_08262.strongDepSet`,
  `Papers.arxiv_2408_08262.strongInfSet`, `Papers.arxiv_2408_08262.symmSocGraph`,
  `Papers.arxiv_2408_08262.strongDepSet_anti`, `Papers.arxiv_2408_08262.symmSocGraph_anti`,
  `Papers.arxiv_2408_08262.mem_strongDepSet_zero_iff`,
  `Papers.arxiv_2408_08262.symmSocGraph_zero_adj`,
  `Papers.arxiv_2408_08262.strongDepSet_eq_empty_of_one_lt`,
  `Papers.arxiv_2408_08262.strongDepSet_nonempty_of_exists_ne_zero`.
- `Papers.arxiv_2408_08262.IsH1RSplitting`, `Papers.arxiv_2408_08262.diagDomRatio`,
  `Papers.arxiv_2408_08262.IsH2RSplitting`,
  `Papers.arxiv_2408_08262.norm_lt_of_isH1RSplitting`,
  `Papers.arxiv_2408_08262.isDiag_submatrix_of_isH1RSplitting_zero`.
- `Papers.arxiv_2408_08262.pmisrWeight`, `Papers.arxiv_2408_08262.pmisrInit`,
  `Papers.arxiv_2408_08262.pmisrCandidates`, `Papers.arxiv_2408_08262.pmisrStep`,
  `Papers.arxiv_2408_08262.pmisr`, `Papers.arxiv_2408_08262.pmisrInit_spec`,
  `Papers.arxiv_2408_08262.pmisrStep_invariant`, `Papers.arxiv_2408_08262.pmisr_isPartition`,
  `Papers.arxiv_2408_08262.pmisr_isIndepSet`,
  `Papers.arxiv_2408_08262.pmisr_maximal_of_edge_distinct`,
  `Papers.arxiv_2408_08262.pmisr_ne_pmisSwap_witness`,
  `Papers.arxiv_2408_08262.pmisrLiteralLoopGuard_nonterminating`,
  `Papers.arxiv_2408_08262.pmisrLiteral_not_maximal_witness`.
- `Papers.arxiv_2408_08262.ddcDrop`, `Papers.arxiv_2408_08262.ddcStep`,
  `Papers.arxiv_2408_08262.pmisrDDC`, `Papers.arxiv_2408_08262.ddcStep_isPartition`,
  `Papers.arxiv_2408_08262.ddcStep_subset`, `Papers.arxiv_2408_08262.isH1RSplitting_ddcStep`,
  `Papers.arxiv_2408_08262.diagDomRatio_ddcStep_le`,
  `Papers.arxiv_2408_08262.isH2RSplitting_ddcStep`,
  `Papers.arxiv_2408_08262.isStrictlyRowDiagDominant_submatrix_ddcStep`,
  `Papers.arxiv_2408_08262.isUnit_submatrix_ddcStep`,
  `Papers.arxiv_2408_08262.norm_inv_mulVec_le_submatrix_ddcStep`,
  `Papers.arxiv_2408_08262.ddcStep_eq_self_of_isDiag`,
  `Papers.arxiv_2408_08262.binnedThreshold_approx_bound`.

## Source correspondence

Corresponds to `paper.tex`, Section 4:

- : `offDiagMaxNorm`, `strongDepSet`, `strongInfSet`, `symmSocGraph`.
- Heuristics **H1R** and **H2R**: `IsH1RSplitting`, `diagDomRatio`, `IsH2RSplitting`.
- Algorithm 1: `pmisrWeight`, `pmisrInit`, `pmisrCandidates`, `pmisrStep`,
  `pmisr`.
- Section 4.1.2: `pmisSwapCandidates`, `pmisSwapStep`,
  `pmisSwap`, `pmisr_ne_pmisSwap_witness`.
- Algorithm 2: `ddcDrop`, `ddcStep`, `pmisrDDC`,
  `binnedThreshold_approx_bound`.

## Formalization Notes

Two discrepancies in the literal pseudocode of Algorithm 1 (, lines 328–329 of
`paper.tex`, `arXiv:2408.08262`) are formalized with explicit
counterexamples:

1. **Inverted loop termination inequality (line 328)**: Algorithm 1 writes
   `\While{$n_\textrm{loops} > n_\textrm{loops}^\textrm{max}$ or there are nodes not in $F$ or $C$}`
   with `n_loops = 1` initially. Once `n_loops > n_loops^max` (or immediately on entry when
   `n_loops^max = 0`), the guard remains `True` on every subsequent iteration even when all
   vertices are assigned (`U = ∅`), causing non-termination
   (`pmisrLiteralLoopGuard_nonterminating`).
2. **Unrestricted neighbor quantifier in candidate selection (line 329)**: Algorithm 1 writes
   `D = {i : w_i < w_j, ∀ j ∈ S_i ∪ S_i^T}` without restricting `i` and `j` to unassigned
   vertices `U = V \ (F ∪ C)`. Once a neighbor `j` with `w_j < w_i` enters `C`, vertex `i` can
   never satisfy the universal quantifier over all `j ∈ S_i ∪ S_i^T`, so `i` remains unassigned
   until the post-loop cleanup assigns it to `C` even when all its neighbors are in `C`, producing
   a non-maximal independent set (`pmisrLiteral_not_maximal_witness` on `Fin 6`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08262

/-! ### Strength of Connection and Symmetrized SoC Graph -/

section StrengthOfConnection

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Maximum norm of off-diagonal entries in row `i` of `A`, returning `0` when `V` has at most
one element. -/
noncomputable def offDiagMaxNorm [Norm R] (A : Matrix V V R) (i : V) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).sup' h (fun k ↦ ‖A i k‖) else 0

/-- Definitional expansion of `offDiagMaxNorm`. -/
theorem offDiagMaxNorm_def [Norm R] (A : Matrix V V R) (i : V) :
    offDiagMaxNorm A i =
      if h : (Finset.univ.erase i).Nonempty then
        (Finset.univ.erase i).sup' h (fun k ↦ ‖A i k‖)
      else 0 := rfl

/-- The maximum off-diagonal row norm is nonnegative. -/
theorem offDiagMaxNorm_nonneg [SeminormedAddCommGroup R] (A : Matrix V V R) (i : V) :
    0 ≤ offDiagMaxNorm A i := by
  rw [offDiagMaxNorm_def]; split_ifs with h
  · exact (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖A i k‖) h.choose_spec)
  · exact le_rfl

/-- Every off-diagonal entry norm in row `i` is bounded above by `offDiagMaxNorm A i`. -/
theorem norm_le_offDiagMaxNorm [Norm R] (A : Matrix V V R) {i j : V} (hij : j ≠ i) :
    ‖A i j‖ ≤ offDiagMaxNorm A i := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  rw [offDiagMaxNorm_def]; split_ifs with h
  · exact Finset.le_sup' (fun k ↦ ‖A i k‖) hj
  · exact absurd ⟨j, hj⟩ h

/-- When row `i` has at least one off-diagonal index, some off-diagonal entry attains
`offDiagMaxNorm A i`. -/
theorem exists_norm_eq_offDiagMaxNorm [Norm R] (A : Matrix V V R) {i j : V} (hij : j ≠ i) :
    ∃ k ≠ i, ‖A i k‖ = offDiagMaxNorm A i := by
  have h : (Finset.univ.erase i).Nonempty := ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩⟩
  rw [offDiagMaxNorm_def]; split_ifs
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' h (fun k ↦ ‖A i k‖)
  exact ⟨k, (Finset.mem_erase.mp hk).1, hmax.symm⟩

/-- Over a normed group, `offDiagMaxNorm A i` is positive if and only if row `i` has a nonzero
off-diagonal entry. -/
theorem offDiagMaxNorm_pos_iff [NormedAddCommGroup R] (A : Matrix V V R) (i : V) :
    0 < offDiagMaxNorm A i ↔ ∃ j ≠ i, A i j ≠ 0 := by
  constructor
  · intro hpos; by_contra hno; push Not at hno; rw [offDiagMaxNorm_def] at hpos
    split_ifs at hpos with h
    · have hle : (Finset.univ.erase i).sup' h (fun k ↦ ‖A i k‖) ≤ 0 :=
        Finset.sup'_le _ _ fun k hk ↦ by rw [hno k (Finset.mem_erase.mp hk).1, norm_zero]
      linarith
    · exact lt_irrefl 0 hpos
  · rintro ⟨j, hij, hne⟩; exact (norm_pos_iff.mpr hne).trans_le (norm_le_offDiagMaxNorm A hij)

/-- Strong dependence set `S_i` of node `i` with threshold `α`: off-diagonal nonzero entries
`j ≠ i` satisfying `α * max_{k ≠ i} ‖A i k‖ ≤ ‖A i j‖`. Following sparse-matrix AMG convention,
only nonzero entries `A i j ≠ 0` are included so that `α = 0` yields the matrix adjacency
graph and rows with no nonzero off-diagonal entries have empty `S_i`. -/
noncomputable def strongDepSet [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i : V) : Finset V := by
  classical
  exact (Finset.univ.erase i).filter (fun j ↦ A i j ≠ 0 ∧ α * offDiagMaxNorm A i ≤ ‖A i j‖)

/-- Definitional expansion of `strongDepSet`. -/
theorem strongDepSet_def [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i : V) :
    strongDepSet A α i = by
      classical
      exact (Finset.univ.erase i).filter
        (fun j ↦ A i j ≠ 0 ∧ α * offDiagMaxNorm A i ≤ ‖A i j‖) := rfl

/-- Membership characterization for `strongDepSet`. -/
@[simp, grind =]
theorem mem_strongDepSet_iff [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i j : V) :
    j ∈ strongDepSet A α i ↔ j ≠ i ∧ A i j ≠ 0 ∧ α * offDiagMaxNorm A i ≤ ‖A i j‖ := by
  classical
  simp [strongDepSet]

/-- When `0 < α` and row `i` has a nonzero off-diagonal entry, the nonzero guard `A i j ≠ 0`
in `strongDepSet` is automatic. -/
theorem strongDepSet_eq_filter_of_pos [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (hα : 0 < α) {i : V} (hne : ∃ k ≠ i, A i k ≠ 0) :
    strongDepSet A α i =
      by
        classical
        exact (Finset.univ.erase i).filter (fun j ↦ α * offDiagMaxNorm A i ≤ ‖A i j‖) := by
  classical
  ext j
  simp only [mem_strongDepSet_iff, Finset.mem_filter, Finset.mem_erase, ne_eq,
    Finset.mem_univ, and_true]
  refine ⟨fun ⟨hij, _, hle⟩ ↦ ⟨hij, hle⟩, fun ⟨hij, hle⟩ ↦ ?_⟩
  have hpos : 0 < α * offDiagMaxNorm A i := mul_pos hα ((offDiagMaxNorm_pos_iff A i).mpr hne)
  exact ⟨hij, norm_pos_iff.mp (hpos.trans_le hle), hle⟩

/-- `strongDepSet` is monotone decreasing (antitone) in the strength threshold `α`. -/
theorem strongDepSet_anti [SeminormedAddCommGroup R] (A : Matrix V V R) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (i : V) :
    strongDepSet A α₂ i ⊆ strongDepSet A α₁ i := fun j hj ↦ by
  simp only [mem_strongDepSet_iff] at hj ⊢
  exact ⟨hj.1, hj.2.1, (mul_le_mul_of_nonneg_right hα (offDiagMaxNorm_nonneg A i)).trans hj.2.2⟩

/-- At `α = 0` over a normed group (in particular any normed division ring), `strongDepSet A 0 i`
is the exact off-diagonal support `{j ≠ i | A i j ≠ 0}`. -/
theorem mem_strongDepSet_zero_iff [NormedAddCommGroup R] (A : Matrix V V R) (i j : V) :
    j ∈ strongDepSet A 0 i ↔ j ≠ i ∧ A i j ≠ 0 := by simp [norm_nonneg]

/-- For `1 < α`, `strongDepSet A α i` is empty. -/
theorem strongDepSet_eq_empty_of_one_lt [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (hα : 1 < α) (i : V) :
    strongDepSet A α i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
  simp only [mem_strongDepSet_iff] at hj
  have hlt := lt_mul_of_one_lt_left
    ((norm_pos_iff.mpr hj.2.1).trans_le (norm_le_offDiagMaxNorm A hj.1)) hα
  linarith [norm_le_offDiagMaxNorm A hj.1]

/-- For `0 ≤ α ≤ 1`, if row `i` has at least one nonzero off-diagonal entry, then
`strongDepSet A α i` is nonempty. -/
theorem strongDepSet_nonempty_of_exists_ne_zero [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (_ : 0 ≤ α) (hα1 : α ≤ 1) {i : V} (hne : ∃ j ≠ i, A i j ≠ 0) :
    (strongDepSet A α i).Nonempty := by
  obtain ⟨j, hij, hjne⟩ := hne
  obtain ⟨k, hki, hkmax⟩ := exists_norm_eq_offDiagMaxNorm A hij
  have hpos : 0 < offDiagMaxNorm A i :=
    (norm_pos_iff.mpr hjne).trans_le (norm_le_offDiagMaxNorm A hij)
  refine ⟨k, (mem_strongDepSet_iff A α i k).mpr ⟨hki, norm_pos_iff.mp (hkmax.symm ▸ hpos), ?_⟩⟩
  rw [hkmax]; exact mul_le_of_le_one_left (offDiagMaxNorm_nonneg A i) hα1

/-- Strong influence set `S_i^T` of node `i`: nodes `j` that strongly depend on `i`. -/
noncomputable def strongInfSet [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j ↦ i ∈ strongDepSet A α j)

/-- Definitional expansion of `strongInfSet`. -/
theorem strongInfSet_def [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i : V) :
    strongInfSet A α i =
      by classical exact Finset.univ.filter (fun j ↦ i ∈ strongDepSet A α j) := rfl

/-- Membership characterization for `strongInfSet`. -/
@[simp, grind =]
theorem mem_strongInfSet_iff [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i j : V) :
    j ∈ strongInfSet A α i ↔ i ∈ strongDepSet A α j := by classical simp [strongInfSet]

/-- `strongInfSet` is monotone decreasing (antitone) in the strength threshold `α`. -/
theorem strongInfSet_anti [SeminormedAddCommGroup R] (A : Matrix V V R) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (i : V) :
    strongInfSet A α₂ i ⊆ strongInfSet A α₁ i := fun _ hj ↦
  (mem_strongInfSet_iff A α₁ i _).mpr
    (strongDepSet_anti A hα _ ((mem_strongInfSet_iff A α₂ i _).mp hj))

/-- At `α = 0` over a normed group, `strongInfSet A 0 i` is `{j ≠ i | A j i ≠ 0}`. -/
theorem mem_strongInfSet_zero_iff [NormedAddCommGroup R] (A : Matrix V V R) (i j : V) :
    j ∈ strongInfSet A 0 i ↔ i ≠ j ∧ A j i ≠ 0 := by
  rw [mem_strongInfSet_iff, mem_strongDepSet_zero_iff]

/-- For `1 < α`, `strongInfSet A α i` is empty. -/
theorem strongInfSet_eq_empty_of_one_lt [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (hα : 1 < α) (i : V) :
    strongInfSet A α i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
  rw [mem_strongInfSet_iff, strongDepSet_eq_empty_of_one_lt A hα j] at hj; simp at hj

/-- Symmetrized strength-of-connection graph: `i` and `j` are adjacent iff `j ∈ S_i` or
`i ∈ S_j` (equivalently `j ∈ S_i ∪ S_i^T`). -/
def symmSocGraph [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) : SimpleGraph V where
  Adj i j := j ∈ strongDepSet A α i ∨ i ∈ strongDepSet A α j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    rcases h with h | h <;> exact (mem_strongDepSet_iff A α i i).mp h |>.1 rfl⟩

/-- Adjacency characterization for `symmSocGraph`. -/
@[simp, grind =]
theorem symmSocGraph_adj [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i j : V) :
    (symmSocGraph A α).Adj i j ↔ j ∈ strongDepSet A α i ∨ i ∈ strongDepSet A α j := Iff.rfl

/-- Adjacency in `symmSocGraph` expressed via `S_i ∪ S_i^T`. -/
theorem symmSocGraph_adj_iff_strongInf [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (i j : V) :
    (symmSocGraph A α).Adj i j ↔ j ∈ strongDepSet A α i ∨ j ∈ strongInfSet A α i := by
  simp [symmSocGraph_adj]

/-- `symmSocGraph` is monotone decreasing (antitone) in the strength threshold `α`. -/
theorem symmSocGraph_anti [SeminormedAddCommGroup R] (A : Matrix V V R) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) :
    symmSocGraph A α₂ ≤ symmSocGraph A α₁ := fun _ _ hij ↦
  hij.imp (fun h ↦ strongDepSet_anti A hα _ h) (fun h ↦ strongDepSet_anti A hα _ h)

/-- At `α = 0` over a normed group (in particular any normed division ring), `symmSocGraph A 0`
is the symmetrized off-diagonal support graph of `A`. -/
theorem symmSocGraph_zero_adj [NormedAddCommGroup R] (A : Matrix V V R) (i j : V) :
    (symmSocGraph A 0).Adj i j ↔ (j ≠ i ∧ A i j ≠ 0) ∨ (i ≠ j ∧ A j i ≠ 0) := by
  simp [symmSocGraph_adj]

/-- For `1 < α`, `symmSocGraph A α` has no edges (`⊥`). -/
theorem symmSocGraph_eq_bot_of_one_lt [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (hα : 1 < α) :
    symmSocGraph A α = ⊥ := by
  ext i j; simp [symmSocGraph_adj, strongDepSet_eq_empty_of_one_lt A hα]

end StrengthOfConnection

/-! ### Heuristics H1R and H2R -/

section Heuristics

section H1R

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Heuristic **H1R**: no F-point strongly depends on or strongly influences another F-point, i.e.,
`F` is an independent set in `symmSocGraph A α`. -/
def IsH1RSplitting [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (F : Finset V) : Prop :=
  (symmSocGraph A α).IsIndepSet (F : Set V)

/-- Definitional expansion of `IsH1RSplitting`. -/
theorem isH1RSplitting_def [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (F : Finset V) :
    IsH1RSplitting A α F ↔ (symmSocGraph A α).IsIndepSet (F : Set V) := Iff.rfl

/-- Elementwise characterization of `IsH1RSplitting`. -/
@[simp, grind =]
theorem isH1RSplitting_iff [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (F : Finset V) :
    IsH1RSplitting A α F ↔
      ∀ ⦃i⦄, i ∈ F → ∀ ⦃j⦄, j ∈ F → i ≠ j → ¬ (symmSocGraph A α).Adj i j := Iff.rfl

/-- Raising the strength threshold `α` preserves `IsH1RSplitting`. -/
theorem isH1RSplitting_mono_alpha [SeminormedAddCommGroup R] (A : Matrix V V R) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) {F : Finset V} (hF : IsH1RSplitting A α₁ F) :
    IsH1RSplitting A α₂ F :=
  fun _ hi _ hj hij hadj ↦ hF hi hj hij (symmSocGraph_anti A hα hadj)

/-- Passing to a subset of F-points preserves `IsH1RSplitting`. -/
theorem isH1RSplitting_subset [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) {F₁ F₂ : Finset V}
    (hsub : F₁ ⊆ F₂) (hF₂ : IsH1RSplitting A α F₂) :
    IsH1RSplitting A α F₁ :=
  fun _ hi _ hj hij ↦ hF₂ (hsub hi) (hsub hj) hij

/-- Under `IsH1RSplitting A α F`, any nonzero off-diagonal entry `A i j` with `i, j ∈ F` and
`i ≠ j` satisfies `‖A i j‖ < α * offDiagMaxNorm A i`. -/
theorem norm_lt_of_isH1RSplitting_of_ne_zero [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ)
    {F : Finset V} (hF : IsH1RSplitting A α F) {i j : V} (hi : i ∈ F) (hj : j ∈ F)
    (hij : i ≠ j) (hne : A i j ≠ 0) :
    ‖A i j‖ < α * offDiagMaxNorm A i := by
  have hnotmem : j ∉ strongDepSet A α i := fun h ↦ hF hi hj hij (Or.inl h)
  rw [mem_strongDepSet_iff] at hnotmem; push Not at hnotmem
  exact hnotmem hij.symm hne

/-- Under `IsH1RSplitting A α F` with `0 < α` and a nonzero off-diagonal entry in row `i`, every
off-diagonal entry `A i j` (`i, j ∈ F`, `i ≠ j`) satisfies `‖A i j‖ < α * offDiagMaxNorm A i`. -/
theorem norm_lt_of_isH1RSplitting [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (hα : 0 < α) {F : Finset V} (hF : IsH1RSplitting A α F) {i j : V} (hi : i ∈ F)
    (hj : j ∈ F) (hij : i ≠ j) (hrow : ∃ k ≠ i, A i k ≠ 0) :
    ‖A i j‖ < α * offDiagMaxNorm A i := by
  by_cases hne : A i j = 0
  · rw [hne, norm_zero]; exact mul_pos hα ((offDiagMaxNorm_pos_iff A i).mpr hrow)
  · exact norm_lt_of_isH1RSplitting_of_ne_zero A α hF hi hj hij hne

/-- Under `IsH1RSplitting A α F` with `0 ≤ α`, every off-diagonal entry `A i j` (`i, j ∈ F`,
`i ≠ j`) satisfies `‖A i j‖ ≤ α * offDiagMaxNorm A i`. -/
theorem norm_le_of_isH1RSplitting [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ}
    (hα : 0 ≤ α) {F : Finset V} (hF : IsH1RSplitting A α F) {i j : V} (hi : i ∈ F)
    (hj : j ∈ F) (hij : i ≠ j) :
    ‖A i j‖ ≤ α * offDiagMaxNorm A i := by
  by_cases hne : A i j = 0
  · rw [hne, norm_zero]; exact mul_nonneg hα (offDiagMaxNorm_nonneg A i)
  · exact (norm_lt_of_isH1RSplitting_of_ne_zero A α hF hi hj hij hne).le

/-- Under `IsH1RSplitting A 0 F` over a normed group (in particular any normed division ring),
every off-diagonal entry of the principal submatrix `A_FF` vanishes. -/
theorem isDiag_submatrix_of_isH1RSplitting_zero [NormedAddCommGroup R] (A : Matrix V V R)
    {F : Finset V} (hF : IsH1RSplitting A 0 F) :
    ∀ i ∈ F, ∀ j ∈ F, i ≠ j → A i j = 0 := by
  intro i hi j hj hij; by_contra hne
  have hlt := norm_lt_of_isH1RSplitting_of_ne_zero A 0 hF hi hj hij hne
  rw [zero_mul] at hlt; exact (norm_nonneg _).not_gt hlt

/-- Under `IsH1RSplitting A 0 F`, the principal submatrix `A_FF` equals `Matrix.diagonal`. -/
theorem submatrix_eq_diagonal_of_isH1RSplitting_zero [NormedAddCommGroup R] (A : Matrix V V R)
    {F : Finset V} (hF : IsH1RSplitting A 0 F) :
    A.submatrix (Subtype.val : F → V) Subtype.val = Matrix.diagonal (fun i : F ↦ A i.1 i.1) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij,
      isDiag_submatrix_of_isH1RSplitting_zero A hF i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij)]

end H1R

section H2R

variable {V R : Type*} [DecidableEq V]

/-- Row-wise diagonal dominance ratio `θ_i = (∑ j ∈ F \ {i}, ‖A i j‖) / ‖A i i‖` of row `i` in
the fine-fine block `A_FF`. -/
noncomputable def diagDomRatio [Norm R] (A : Matrix V V R) (F : Finset V) (i : V) : ℝ :=
  (∑ j ∈ F.erase i, ‖A i j‖) / ‖A i i‖

/-- Definitional expansion of `diagDomRatio`. -/
theorem diagDomRatio_def [Norm R] (A : Matrix V V R) (F : Finset V) (i : V) :
    diagDomRatio A F i = (∑ j ∈ F.erase i, ‖A i j‖) / ‖A i i‖ := rfl

/-- `diagDomRatio A F i` is always nonnegative. -/
theorem diagDomRatio_nonneg [SeminormedAddCommGroup R] (A : Matrix V V R) (F : Finset V) (i : V) :
    0 ≤ diagDomRatio A F i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

/-- For `i ∈ F`, `diagDomRatio A F i` equals the off-diagonal row sum of the principal submatrix
`A_FF` divided by `‖A i i‖`. -/
theorem diagDomRatio_eq_offDiagRowSum_submatrix [Norm R] (A : Matrix V V R) (F : Finset V)
    {i : V} (hi : i ∈ F) :
    diagDomRatio A F i =
      (A.submatrix (Subtype.val : F → V) Subtype.val).offDiagRowSum ⟨i, hi⟩ / ‖A i i‖ := by
  rw [diagDomRatio_def, Matrix.offDiagRowSum_def]; congr 1
  refine (Finset.sum_bij (fun (j : F) _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    (fun _ _ ↦ rfl)).symm
  · exact fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩
  · intro b hb; rcases Finset.mem_erase.mp hb with ⟨hbi, hbF⟩
    exact ⟨⟨b, hbF⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ hbi (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩

/-- Heuristic **H2R**: every F-point row in `A_FF` has diagonal dominance ratio at most `αDiag`. -/
def IsH2RSplitting [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) : Prop :=
  ∀ i ∈ F, diagDomRatio A F i ≤ αDiag

/-- Definitional expansion of `IsH2RSplitting`. -/
theorem isH2RSplitting_def [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) :
    IsH2RSplitting A F αDiag ↔ ∀ i ∈ F, diagDomRatio A F i ≤ αDiag := Iff.rfl

/-- Elementwise characterization of `IsH2RSplitting`. -/
@[simp, grind =]
theorem isH2RSplitting_iff [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) :
    IsH2RSplitting A F αDiag ↔ ∀ i ∈ F, diagDomRatio A F i ≤ αDiag := Iff.rfl

end H2R

/-- Under `IsH1RSplitting A α F` with `0 ≤ α`, the diagonal dominance ratio of row `i ∈ F` is
bounded by `((F.erase i).card : ℝ) * α * offDiagMaxNorm A i / ‖A i i‖`. -/
theorem diagDomRatio_le_of_isH1RSplitting {V R : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (A : Matrix V V R) {α : ℝ} (hα : 0 ≤ α) {F : Finset V}
    (hF : IsH1RSplitting A α F) {i : V} (hi : i ∈ F) :
    diagDomRatio A F i ≤ ((F.erase i).card : ℝ) * α * offDiagMaxNorm A i / ‖A i i‖ := by
  rw [diagDomRatio_def]; refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hsum : ∑ j ∈ F.erase i, ‖A i j‖ ≤ ∑ _j ∈ F.erase i, α * offDiagMaxNorm A i :=
    Finset.sum_le_sum fun j hj ↦ norm_le_of_isH1RSplitting A hα hF hi
      (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
  simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum

end Heuristics

/-! ### Algorithm 1: PMISR -/

section PMISR

variable {V R : Type*} [Fintype V]

/-- Node weight `w_i = |S_i| + |S_i^T| + r_i` used in PMISR. -/
noncomputable def pmisrWeight [DecidableEq V] [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ)
    (r : V → ℝ) (i : V) : ℝ :=
  ((strongDepSet A α i).card : ℝ) + ((strongInfSet A α i).card : ℝ) + r i

/-- Definitional expansion of `pmisrWeight`. -/
theorem pmisrWeight_def [DecidableEq V] [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ)
    (r : V → ℝ) (i : V) :
    pmisrWeight A α r i =
      ((strongDepSet A α i).card : ℝ) + ((strongInfSet A α i).card : ℝ) + r i := rfl

/-- Initial `(F, C)` state of PMISR: `F = {i | w_i < 1}`, `C = ∅`. -/
noncomputable def pmisrInit (w : V → ℝ) : Finset V × Finset V := by
  classical exact (Finset.univ.filter (fun i ↦ w i < 1), ∅)

/-- Definitional expansion of `pmisrInit`. -/
theorem pmisrInit_def (w : V → ℝ) :
    pmisrInit w = (by classical exact Finset.univ.filter (fun i ↦ w i < 1), (∅ : Finset V)) := rfl

/-- Membership in the initial F-point set of `pmisrInit`. -/
@[simp, grind =]
theorem mem_pmisrInit_fst (w : V → ℝ) (i : V) : i ∈ (pmisrInit w).1 ↔ w i < 1 := by
  classical simp [pmisrInit]

/-- The initial C-point set of `pmisrInit` is empty. -/
@[simp, grind =]
theorem pmisrInit_snd (w : V → ℝ) : (pmisrInit w).2 = ∅ := rfl

/-- Candidate F-points `D` selected in one PMISR iteration: unassigned nodes `i ∈ U` whose
weight `w_i` is strictly smaller than `w_j` for every unassigned neighbor `j ∈ U`. -/
noncomputable def pmisrCandidates [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (F C : Finset V) : Finset V := by
  classical
  let U := Finset.univ \ (F ∪ C)
  exact U.filter (fun i ↦ ∀ j ∈ U, G.Adj i j → w i < w j)

/-- Definitional expansion of `pmisrCandidates`. -/
theorem pmisrCandidates_def [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) :
    pmisrCandidates G w F C = by
      classical
      let U := Finset.univ \ (F ∪ C)
      exact U.filter (fun i ↦ ∀ j ∈ U, G.Adj i j → w i < w j) := rfl

/-- Membership characterization for `pmisrCandidates`. -/
@[simp, grind =]
theorem mem_pmisrCandidates [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V)
    (i : V) :
    i ∈ pmisrCandidates G w F C ↔
      i ∉ F ∧ i ∉ C ∧ ∀ j, j ∉ F → j ∉ C → G.Adj i j → w i < w j := by
  classical simp [pmisrCandidates, Finset.mem_sdiff, Finset.mem_union, and_assoc]

/-- One loop iteration of PMISR: add candidate set `D = pmisrCandidates G w F C` to `F` and
add all neighbors of `D` to `C`. -/
noncomputable def pmisrStep [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    Finset V × Finset V → Finset V × Finset V
  | (F, C) => by
    classical
    let D := pmisrCandidates G w F C
    exact (F ∪ D, C ∪ D.biUnion (fun v ↦ G.neighborFinset v))

/-- Definitional expansion of `pmisrStep`. -/
theorem pmisrStep_def [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) :
    pmisrStep G w (F, C) = by
      classical
      let D := pmisrCandidates G w F C
      exact (F ∪ D, C ∪ D.biUnion (fun v ↦ G.neighborFinset v)) := rfl

/-- First projection of `pmisrStep`. -/
@[simp, grind =]
theorem pmisrStep_fst [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (p : Finset V × Finset V) :
    (pmisrStep G w p).1 = p.1 ∪ pmisrCandidates G w p.1 p.2 := by rcases p with ⟨F, C⟩; rfl

/-- Membership in the second projection of `pmisrStep`. -/
@[simp, grind =]
theorem mem_pmisrStep_snd [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (p : Finset V × Finset V) (v : V) :
    v ∈ (pmisrStep G w p).2 ↔ v ∈ p.2 ∨ ∃ d ∈ pmisrCandidates G w p.1 p.2, G.Adj d v := by
  rcases p with ⟨F, C⟩
  classical
  simp [pmisrStep]

/-- Full PMISR pass: run `maxLoops` iterations of `pmisrStep` starting from `pmisrInit w`, then
place any remaining unassigned nodes into `C`. -/
noncomputable def pmisr [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (maxLoops : ℕ) :
    Finset V × Finset V :=
  let p := (pmisrStep G w)^[maxLoops] (pmisrInit w)
  (p.1, p.2 ∪ (Finset.univ \ (p.1 ∪ p.2)))

/-- Definitional expansion of `pmisr`. -/
theorem pmisr_def [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (maxLoops : ℕ) :
    pmisr G w maxLoops =
      let p := (pmisrStep G w)^[maxLoops] (pmisrInit w)
      (p.1, p.2 ∪ (Finset.univ \ (p.1 ∪ p.2))) := rfl

private lemma pmisrInit_isolated_of_nonneg [DecidableEq V] [NormedAddCommGroup R]
    (A : Matrix V V R) (α : ℝ) {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ∀ i, pmisrWeight A α r i < 1 → ∀ j, ¬ (symmSocGraph A α).Adj i j := by
  intro i hi j hadj
  change ((strongDepSet A α i).card : ℝ) + ((strongInfSet A α i).card : ℝ) + r i < 1 at hi
  have hlt :
      (((strongDepSet A α i).card + (strongInfSet A α i).card : ℕ) : ℝ) < ((1 : ℕ) : ℝ) := by
    push_cast; linarith [hr i]
  have hsum0 : (strongDepSet A α i).card + (strongInfSet A α i).card = 0 :=
    Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt)
  have hS0 : strongDepSet A α i = ∅ := Finset.card_eq_zero.mp (by omega)
  have hST0 : strongInfSet A α i = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [symmSocGraph_adj_iff_strongInf, hS0, hST0] at hadj; simp at hadj

/-- Specification of `pmisrInit` for `w = pmisrWeight A α r` with `∀ i, 0 ≤ r i`: every initial
F-point has empty neighborhood in `symmSocGraph A α`, the initial sets `(F, C)` are disjoint, and
the initial `F` is an independent set of `symmSocGraph A α`. -/
theorem pmisrInit_spec [DecidableEq V] [NormedAddCommGroup R] (A : Matrix V V R) (α : ℝ)
    {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) [DecidableRel (symmSocGraph A α).Adj] :
    let w := pmisrWeight A α r
    (∀ i ∈ (pmisrInit w).1, (symmSocGraph A α).neighborFinset i = ∅) ∧
      Disjoint (pmisrInit w).1 (pmisrInit w).2 ∧
      (symmSocGraph A α).IsIndepSet ((pmisrInit w).1 : Set V) := by
  intro w
  have hisol := pmisrInit_isolated_of_nonneg A α hr
  refine ⟨fun i hi ↦ ?_, by simp,
    fun i hi j _ _ hadj ↦ hisol i ((mem_pmisrInit_fst w i).mp hi) j hadj⟩
  rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
  exact hisol i ((mem_pmisrInit_fst w i).mp hi) j ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)

private lemma pmisrCandidates_isIndepSet [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (F C : Finset V) :
    G.IsIndepSet (pmisrCandidates G w F C : Set V) := by
  intro i hi j hj _ hadj
  rw [Finset.mem_coe, mem_pmisrCandidates] at hi hj
  exact lt_asymm (hi.2.2 j hj.1 hj.2.1 hadj) (hj.2.2 i hi.1 hi.2.1 hadj.symm)

/-- Loop invariant preserved by `pmisrStep`: disjointness `Disjoint F C`, independence
`G.IsIndepSet F`, neighbor closure `∀ i ∈ F, G.neighborFinset i ⊆ C`, and C-point domination
`∀ v ∈ C, ∃ u ∈ F, G.Adj u v`. -/
theorem pmisrStep_invariant [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {F C : Finset V} (hdisj : Disjoint F C) (hind : G.IsIndepSet (F : Set V))
    (hclosed : ∀ i ∈ F, G.neighborFinset i ⊆ C) (hdom : ∀ v ∈ C, ∃ u ∈ F, G.Adj u v) :
    let p := pmisrStep G w (F, C)
    Disjoint p.1 p.2 ∧ G.IsIndepSet (p.1 : Set V) ∧
      (∀ i ∈ p.1, G.neighborFinset i ⊆ p.2) ∧ (∀ v ∈ p.2, ∃ u ∈ p.1, G.Adj u v) := by
  intro p
  have hp1 : p.1 = F ∪ pmisrCandidates G w F C := pmisrStep_fst G w (F, C)
  have hFD : ∀ x ∈ F, ∀ y ∈ pmisrCandidates G w F C, ¬ G.Adj x y := fun x hx y hy hxy ↦
    (mem_pmisrCandidates G w F C y).mp hy |>.2.1
      (hclosed x hx ((G.mem_neighborFinset x y).mpr hxy))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left, hp1]; intro x hx1 hx2; rw [mem_pmisrStep_snd] at hx2
    rcases Finset.mem_union.mp hx1 with hxF | hxD <;> rcases hx2 with hxC | ⟨d, hd, hdx⟩
    · exact Finset.disjoint_left.mp hdisj hxF hxC
    · exact hFD x hxF d hd hdx.symm
    · exact (mem_pmisrCandidates G w F C x).mp hxD |>.2.1 hxC
    · exact pmisrCandidates_isIndepSet G w F C hd hxD hdx.ne hdx
  · rw [hp1]; intro x hx y hy hxy hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxF | hxD <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyF | hyD
    · exact hind hxF hyF hxy hadj
    · exact hFD x hxF y hyD hadj
    · exact hFD y hyF x hxD hadj.symm
    · exact pmisrCandidates_isIndepSet G w F C hxD hyD hxy hadj
  · rw [hp1]; intro i hi j hj; rw [G.mem_neighborFinset] at hj; rw [mem_pmisrStep_snd]
    rcases Finset.mem_union.mp hi with hiF | hiD
    · exact Or.inl (hclosed i hiF ((G.mem_neighborFinset i j).mpr hj))
    · exact Or.inr ⟨i, hiD, hj⟩
  · rw [hp1]; intro v hv; rw [mem_pmisrStep_snd] at hv
    rcases hv with hvC | ⟨d, hd, hdv⟩
    · obtain ⟨u, huF, huv⟩ := hdom v hvC; exact ⟨u, Finset.mem_union_left _ huF, huv⟩
    · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩

private lemma pmisr_iterate_invariant [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (hinit : ∀ i, w i < 1 → ∀ j, ¬ G.Adj i j) (k : ℕ) :
    let p := (pmisrStep G w)^[k] (pmisrInit w)
    Disjoint p.1 p.2 ∧ G.IsIndepSet (p.1 : Set V) ∧
      (∀ i ∈ p.1, ∀ j, G.Adj i j → j ∈ p.2) ∧ (∀ v ∈ p.2, ∃ u ∈ p.1, G.Adj u v) := by
  classical
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨by simp, fun i hi j _ _ hadj ↦ hinit i ((mem_pmisrInit_fst w i).mp hi) j hadj,
      fun i hi j hadj ↦ False.elim (hinit i ((mem_pmisrInit_fst w i).mp hi) j hadj),
      fun v hv ↦ by simp at hv⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hdisj, hind, hclosed, hdom⟩ := ih
    obtain ⟨h1, h2, h3, h4⟩ := pmisrStep_invariant G w hdisj hind
      (fun i hi j hj ↦ hclosed i hi j ((G.mem_neighborFinset i j).mp hj)) hdom
    exact ⟨h1, h2, fun i hi j hj ↦ h3 i hi ((G.mem_neighborFinset i j).mpr hj), h4⟩

/-- For any `maxLoops` (including `maxLoops = 3`) and initial isolated-seed weight condition,
`pmisr G w maxLoops` produces a disjoint partition `F ∪ C = Finset.univ`. -/
theorem pmisr_isPartition_of_init [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (hinit : ∀ i, w i < 1 → ∀ j, ¬ G.Adj i j) (maxLoops : ℕ) :
    let res := pmisr G w maxLoops
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = Finset.univ := by
  obtain ⟨hdisj, _, _, _⟩ := pmisr_iterate_invariant G w hinit maxLoops
  refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_union.mp hx2).elim
    (Finset.disjoint_left.mp hdisj hx1) fun h ↦ (Finset.mem_sdiff.mp h).2
    (Finset.mem_union_left _ hx1), ?_⟩
  ext x; simp only [pmisr, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
    iff_true]; tauto

/-- For any `maxLoops` and initial isolated-seed weight condition, `pmisr G w maxLoops` outputs
an independent set `F` of `G`. -/
theorem pmisr_isIndepSet_of_init [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (hinit : ∀ i, w i < 1 → ∀ j, ¬ G.Adj i j) (maxLoops : ℕ) :
    G.IsIndepSet ((pmisr G w maxLoops).1 : Set V) :=
  (pmisr_iterate_invariant G w hinit maxLoops).2.1

/-- For `w = pmisrWeight A α r` with `∀ i, 0 ≤ r i`, `pmisr` produces a disjoint partition
`F ∪ C = Finset.univ` for any `maxLoops`. -/
theorem pmisr_isPartition [DecidableEq V] [NormedAddCommGroup R] (A : Matrix V V R) (α : ℝ)
    {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (maxLoops : ℕ) :
    let res := pmisr (symmSocGraph A α) (pmisrWeight A α r) maxLoops
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = Finset.univ :=
  pmisr_isPartition_of_init (symmSocGraph A α) (pmisrWeight A α r)
    (pmisrInit_isolated_of_nonneg A α hr) maxLoops

/-- For `w = pmisrWeight A α r` with `∀ i, 0 ≤ r i`, `pmisr` outputs an independent set of
`symmSocGraph A α` (**H1R** holds unconditionally for any `maxLoops`). -/
theorem pmisr_isIndepSet [DecidableEq V] [NormedAddCommGroup R] (A : Matrix V V R) (α : ℝ)
    {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (maxLoops : ℕ) :
    IsH1RSplitting A α (pmisr (symmSocGraph A α) (pmisrWeight A α r) maxLoops).1 :=
  pmisr_isIndepSet_of_init (symmSocGraph A α) (pmisrWeight A α r)
    (pmisrInit_isolated_of_nonneg A α hr) maxLoops

/-- Whenever edge-adjacent vertices have distinct weights (`∀ i j, G.Adj i j → w i ≠ w j`) and the
initial isolated-seed condition holds, running `Fintype.card V` steps of `pmisrStep` leaves no
unassigned vertices and yields a maximal independent set (`Maximal G.IsIndepSet`). -/
theorem pmisr_maximal_of_edge_distinct [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (hinit : ∀ i, w i < 1 → ∀ j, ¬ G.Adj i j)
    (hdist : ∀ i j, G.Adj i j → w i ≠ w j) :
    let p := (pmisrStep G w)^[Fintype.card V] (pmisrInit w)
    Finset.univ \ (p.1 ∪ p.2) = ∅ ∧
      Maximal G.IsIndepSet ((pmisr G w (Fintype.card V)).1 : Set V) := by
  let U : ℕ → Finset V := fun k ↦
    let q := (pmisrStep G w)^[k] (pmisrInit w)
    Finset.univ \ (q.1 ∪ q.2)
  have hUsub : ∀ k, U (k + 1) ⊆ U k := fun k x hx ↦ by
    dsimp only [U] at hx ⊢; rw [Function.iterate_succ_apply'] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hx ⊢
    exact ⟨fun h ↦ hx.1 (by simp [h]), fun h ↦ hx.2 (by rw [mem_pmisrStep_snd]; exact Or.inl h)⟩
  have hUcard : ∀ k, (U k).card ≤ Fintype.card V - k := by
    intro k; induction k with
    | zero => simpa using Finset.card_le_univ (U 0)
    | succ k ih =>
      by_cases hempty : U k = ∅
      · simp [Finset.subset_empty.mp (hempty ▸ hUsub k)]
      · obtain ⟨i, hiU, himin⟩ :=
          Finset.exists_min_image (U k) w (Finset.nonempty_iff_ne_empty.mpr hempty)
        have hiU' : i ∉ ((pmisrStep G w)^[k] (pmisrInit w)).1 ∧
            i ∉ ((pmisrStep G w)^[k] (pmisrInit w)).2 := by
          simpa [U, not_or] using hiU
        have hiCand : i ∈ pmisrCandidates G w ((pmisrStep G w)^[k] (pmisrInit w)).1
            ((pmisrStep G w)^[k] (pmisrInit w)).2 :=
          (mem_pmisrCandidates _ _ _ _ _).mpr ⟨hiU'.1, hiU'.2, fun j hj1 hj2 hij ↦
            lt_of_le_of_ne (himin j (by simp [U, hj1, hj2])) (hdist i j hij)⟩
        have hlt : (U (k + 1)).card < (U k).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hUsub k)).mpr
            ⟨i, hiU, by simp [U, Function.iterate_succ_apply', pmisrStep_fst, hiCand]⟩)
        omega
  have hUend : U (Fintype.card V) = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp (by simpa using hUcard (Fintype.card V)))
  refine ⟨hUend, ?_⟩
  obtain ⟨_, hind, _, hdom⟩ := pmisr_iterate_invariant G w hinit (Fintype.card V)
  rw [SimpleGraph.maximal_isIndepSet_coe_iff]
  refine ⟨hind, fun v hvF ↦ ?_⟩
  have hvU : v ∉ U (Fintype.card V) := hUend ▸ Finset.notMem_empty v
  simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or,
    not_and, not_not] at hvU
  exact hdom v (hvU hvF)

/-- Matrix specialization of `pmisr_maximal_of_edge_distinct` for `symmSocGraph A α` and
`w = pmisrWeight A α r`. -/
theorem pmisr_maximal_of_edge_distinct_matrix [DecidableEq V] [NormedAddCommGroup R]
    (A : Matrix V V R) (α : ℝ) {r : V → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hdist : ∀ i j, (symmSocGraph A α).Adj i j → pmisrWeight A α r i ≠ pmisrWeight A α r j) :
    Maximal (symmSocGraph A α).IsIndepSet
      ((pmisr (symmSocGraph A α) (pmisrWeight A α r) (Fintype.card V)).1 : Set V) :=
  (pmisr_maximal_of_edge_distinct (symmSocGraph A α) (pmisrWeight A α r)
    (pmisrInit_isolated_of_nonneg A α hr) hdist).2

end PMISR

/-! ### Comparison with PMIS "Swap" and Literal Algorithm 1 Errata -/

section ComparisonAndErrata

/-- Candidate set for PMIS "swap": selects unassigned local maxima of `w` into `F`. -/
noncomputable def pmisSwapCandidates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) : Finset V := by
  classical
  let U := Finset.univ \ (F ∪ C)
  exact U.filter (fun i ↦ ∀ j ∈ U, G.Adj i j → w j < w i)

/-- Definitional expansion of `pmisSwapCandidates`. -/
theorem pmisSwapCandidates_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) :
    pmisSwapCandidates G w F C = by
      classical
      let U := Finset.univ \ (F ∪ C)
      exact U.filter (fun i ↦ ∀ j ∈ U, G.Adj i j → w j < w i) := rfl

/-- Membership characterization for `pmisSwapCandidates`. -/
@[simp, grind =]
theorem mem_pmisSwapCandidates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) (i : V) :
    i ∈ pmisSwapCandidates G w F C ↔
      i ∉ F ∧ i ∉ C ∧ ∀ j, j ∉ F → j ∉ C → G.Adj i j → w j < w i := by
  classical simp [pmisSwapCandidates, Finset.mem_sdiff, Finset.mem_union, and_assoc]

/-- One step of PMIS "swap": adds local maxima `pmisSwapCandidates` to `F` and their neighbors
to `C`. -/
noncomputable def pmisSwapStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) : Finset V × Finset V → Finset V × Finset V
  | (F, C) => by
    classical
    let D := pmisSwapCandidates G w F C
    exact (F ∪ D, C ∪ D.biUnion (fun v ↦ G.neighborFinset v))

/-- Definitional expansion of `pmisSwapStep`. -/
theorem pmisSwapStep_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) :
    pmisSwapStep G w (F, C) = by
      classical
      let D := pmisSwapCandidates G w F C
      exact (F ∪ D, C ∪ D.biUnion (fun v ↦ G.neighborFinset v)) := rfl

/-- First projection of `pmisSwapStep`. -/
@[simp, grind =]
theorem pmisSwapStep_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : Finset V × Finset V) :
    (pmisSwapStep G w p).1 = p.1 ∪ pmisSwapCandidates G w p.1 p.2 := by
  rcases p with ⟨F, C⟩; rfl

/-- Membership in the second projection of `pmisSwapStep`. -/
@[simp, grind =]
theorem mem_pmisSwapStep_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : Finset V × Finset V) (v : V) :
    v ∈ (pmisSwapStep G w p).2 ↔ v ∈ p.2 ∨ ∃ d ∈ pmisSwapCandidates G w p.1 p.2, G.Adj d v := by
  rcases p with ⟨F, C⟩; classical simp [pmisSwapStep]

/-- Full PMIS "swap" pass for `maxLoops` steps starting from `pmisrInit w`. -/
noncomputable def pmisSwap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (maxLoops : ℕ) : Finset V × Finset V :=
  let p := (pmisSwapStep G w)^[maxLoops] (pmisrInit w)
  (p.1, p.2 ∪ (Finset.univ \ (p.1 ∪ p.2)))

/-- Definitional expansion of `pmisSwap`. -/
theorem pmisSwap_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (maxLoops : ℕ) :
    pmisSwap G w maxLoops =
      let p := (pmisSwapStep G w)^[maxLoops] (pmisrInit w)
      (p.1, p.2 ∪ (Finset.univ \ (p.1 ∪ p.2))) := rfl

private lemma offDiagMaxNorm_eq_of_le {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (i : Fin (n + 2)) (M : ℝ) (hle : ∀ k ≠ i, ‖A i k‖ ≤ M) (hex : ∃ k ≠ i, ‖A i k‖ = M) :
    offDiagMaxNorm A i = M := by
  obtain ⟨k₀, hk₀, hmax⟩ := hex
  have hne : (Finset.univ.erase i).Nonempty := ⟨k₀, Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩⟩
  rw [offDiagMaxNorm_def]; split_ifs
  exact le_antisymm (Finset.sup'_le _ _ fun k hk ↦ hle k (Finset.mem_erase.mp hk).1)
    (hmax ▸ Finset.le_sup' (fun k ↦ ‖A i k‖) (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩))

/-- `4 × 4` witness matrix separating PMISR from PMIS "swap": strong path `0 — 1 — 2 — 3` of
weight `4` with a weak coupling `3 / 2` between `1` and `3`. -/
noncomputable def pmisSwapWitnessMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 4, 0, 0], ![4, 1, 4, 3 / 2], ![0, 4, 1, 4], ![0, 3 / 2, 4, 1]]

private def pmisSwapWitnessGraph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp_all⟩

private noncomputable def pmisSwapWitnessWeight : Fin 4 → ℝ := ![9 / 4, 19 / 4, 9 / 2, 9 / 4]

private lemma strongInfSet_eq_filter {V R : Type*} [Fintype V] [DecidableEq V] [Zero R] [Norm R]
    (A : Matrix V V R) (α : ℝ) (i : V) (p : V → Prop) [DecidablePred p]
    (hp : ∀ j, i ∈ strongDepSet A α j ↔ p j) :
    strongInfSet A α i = Finset.univ.filter p := by
  classical exact Finset.filter_congr fun j _ ↦ hp j

private lemma strongDepSet_pmisSwapWitness (i : Fin 4) :
    strongDepSet pmisSwapWitnessMatrix (1 / 2) i =
      (![{1}, {0, 2}, {1, 3}, {2}] : Fin 4 → Finset (Fin 4)) i := by
  have hoff : ∀ x : Fin 4, offDiagMaxNorm pmisSwapWitnessMatrix x = 4 := fun x ↦ by
    refine offDiagMaxNorm_eq_of_le pmisSwapWitnessMatrix x 4 (fun k hk ↦ ?_) ?_
    · fin_cases x <;> fin_cases k <;> simp [pmisSwapWitnessMatrix] at hk ⊢ <;> norm_num
    · fin_cases x
      · exact ⟨1, by decide, by simp [pmisSwapWitnessMatrix]⟩
      · exact ⟨0, by decide, by simp [pmisSwapWitnessMatrix]⟩
      · exact ⟨1, by decide, by simp [pmisSwapWitnessMatrix]⟩
      · exact ⟨2, by decide, by simp [pmisSwapWitnessMatrix]⟩
  fin_cases i <;>
    · ext j; rw [mem_strongDepSet_iff, hoff]
      fin_cases j <;> simp [pmisSwapWitnessMatrix] <;> norm_num

private lemma symmSocGraph_pmisSwapWitness :
    symmSocGraph pmisSwapWitnessMatrix (1 / 2) = pmisSwapWitnessGraph := by
  ext i j; rw [symmSocGraph_adj, strongDepSet_pmisSwapWitness, strongDepSet_pmisSwapWitness]
  fin_cases i <;> fin_cases j <;> simp [pmisSwapWitnessGraph]

private lemma pmisrWeight_pmisSwapWitness :
    pmisrWeight pmisSwapWitnessMatrix (1 / 2) ![1 / 4, 3 / 4, 1 / 2, 1 / 4] =
      pmisSwapWitnessWeight := by
  ext i
  let S : Fin 4 → Finset (Fin 4) := ![{1}, {0, 2}, {1, 3}, {2}]
  have hinf : ∀ x : Fin 4,
      strongInfSet pmisSwapWitnessMatrix (1 / 2) x = Finset.univ.filter (fun j ↦ x ∈ S j) :=
    fun x ↦ strongInfSet_eq_filter _ _ x _ (fun j ↦ by rw [strongDepSet_pmisSwapWitness])
  have hcard : ∀ x : Fin 4,
      (Finset.univ.filter (fun j ↦ x ∈ S j)).card = (![1, 2, 2, 1] : Fin 4 → ℕ) x := by decide
  rw [pmisrWeight_def, strongDepSet_pmisSwapWitness, hinf, hcard]
  fin_cases i <;> simp [pmisSwapWitnessWeight] <;> norm_num

private lemma pmisrStep_eq_of_cand {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) {F C F' C' : Finset V} (D : Finset V) (hc : pmisrCandidates G w F C = D)
    (hF : F ∪ D = F') (hC : ∀ v, (v ∈ C ∨ ∃ d ∈ D, G.Adj d v) ↔ v ∈ C') :
    pmisrStep G w (F, C) = (F', C') :=
  Prod.ext (by simp [pmisrStep_fst, hc, hF]) (by ext v; simp [mem_pmisrStep_snd, hc, hC v])

private lemma pmisSwapStep_eq_of_cand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {F C F' C' : Finset V} (D : Finset V)
    (hc : pmisSwapCandidates G w F C = D) (hF : F ∪ D = F')
    (hC : ∀ v, (v ∈ C ∨ ∃ d ∈ D, G.Adj d v) ↔ v ∈ C') :
    pmisSwapStep G w (F, C) = (F', C') :=
  Prod.ext (by simp [pmisSwapStep_fst, hc, hF]) (by ext v; simp [mem_pmisSwapStep_snd, hc, hC v])

/-- Explicit concrete witness on `Fin 4` where PMISR produces a different CF splitting (`{0, 3}`)
than PMIS "swap" (`{1, 3}`), achieving strictly smaller off-diagonal norm on `A_FF` (`0 < 3`). -/
theorem pmisr_ne_pmisSwap_witness :
    let A := pmisSwapWitnessMatrix
    let α : ℝ := 1 / 2
    let r : Fin 4 → ℝ := ![1 / 4, 3 / 4, 1 / 2, 1 / 4]
    let w := pmisrWeight A α r
    let F_pmisr := (pmisr (symmSocGraph A α) w 2).1
    let F_swap := (pmisSwap (symmSocGraph A α) w 2).1
    F_pmisr ≠ F_swap ∧
      (∑ i ∈ F_pmisr, ∑ j ∈ F_pmisr.erase i, ‖A i j‖) <
        (∑ i ∈ F_swap, ∑ j ∈ F_swap.erase i, ‖A i j‖) := by
  intro A α r w F_pmisr F_swap
  have hG : symmSocGraph A α = pmisSwapWitnessGraph := symmSocGraph_pmisSwapWitness
  have hw : w = pmisrWeight A α r := rfl
  rw [pmisrWeight_pmisSwapWitness] at hw
  have hinit : pmisrInit pmisSwapWitnessWeight = (∅, ∅) :=
    Prod.ext (by ext i; fin_cases i <;> simp [pmisSwapWitnessWeight] <;> norm_num) rfl
  have hp1 : pmisrStep pmisSwapWitnessGraph pmisSwapWitnessWeight (∅, ∅) = ({0, 3}, {1, 2}) :=
    pmisrStep_eq_of_cand _ _ {0, 3}
      (by ext i; fin_cases i <;> simp [pmisSwapWitnessGraph, pmisSwapWitnessWeight] <;> norm_num)
      (by decide) (fun v ↦ by fin_cases v <;> simp [pmisSwapWitnessGraph])
  have hp2 : pmisrStep pmisSwapWitnessGraph pmisSwapWitnessWeight ({0, 3}, {1, 2}) =
      ({0, 3}, {1, 2}) :=
    pmisrStep_eq_of_cand _ _ ∅ (by ext i; fin_cases i <;> simp) (by decide)
      (fun v ↦ by fin_cases v <;> simp)
  have hF1 : F_pmisr = {0, 3} := by
    change ((pmisrStep (symmSocGraph A α) w)^[2] (pmisrInit w)).1 = {0, 3}
    rw [hG, hw, hinit, Function.iterate_succ_apply, Function.iterate_one, hp1, hp2]
  have hs1 : pmisSwapStep pmisSwapWitnessGraph pmisSwapWitnessWeight (∅, ∅) = ({1}, {0, 2}) :=
    pmisSwapStep_eq_of_cand _ _ {1}
      (by ext i; fin_cases i <;> simp [pmisSwapWitnessGraph, pmisSwapWitnessWeight] <;> norm_num)
      (by decide) (fun v ↦ by fin_cases v <;> simp [pmisSwapWitnessGraph])
  have hs2 : pmisSwapStep pmisSwapWitnessGraph pmisSwapWitnessWeight ({1}, {0, 2}) =
      ({1, 3}, {0, 2}) :=
    pmisSwapStep_eq_of_cand _ _ {3}
      (by ext i; fin_cases i <;> simp_all [pmisSwapWitnessGraph, pmisSwapWitnessWeight])
      (by decide) (fun v ↦ by fin_cases v <;> simp [pmisSwapWitnessGraph])
  have hF2 : F_swap = {1, 3} := by
    change ((pmisSwapStep (symmSocGraph A α) w)^[2] (pmisrInit w)).1 = {1, 3}
    rw [hG, hw, hinit, Function.iterate_succ_apply, Function.iterate_one, hs1, hs2]
  rw [hF1, hF2]; refine ⟨by decide, ?_⟩
  have hsum1 : (∑ i ∈ ({0, 3} : Finset (Fin 4)),
      ∑ j ∈ ({0, 3} : Finset (Fin 4)).erase i, ‖A i j‖) = 0 := by
    simp [A, pmisSwapWitnessMatrix]
  have hsum2 : (∑ i ∈ ({1, 3} : Finset (Fin 4)),
      ∑ j ∈ ({1, 3} : Finset (Fin 4)).erase i, ‖A i j‖) = 3 := by
    rw [Finset.sum_pair (by decide), show ({1, 3} : Finset (Fin 4)).erase 1 = {3} by decide,
      show ({1, 3} : Finset (Fin 4)).erase 3 = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton]
    simp [A, pmisSwapWitnessMatrix]
  linarith

/-- Literal Algorithm 1 loop guard from line 328: `nLoops > maxLoops ∨ U.Nonempty`. -/
def pmisrLiteralLoopGuard {V : Type*} (maxLoops nLoops : ℕ) (U : Finset V) : Prop :=
  nLoops > maxLoops ∨ U.Nonempty

/-- Definitional expansion of `pmisrLiteralLoopGuard`. -/
theorem pmisrLiteralLoopGuard_def {V : Type*} (maxLoops nLoops : ℕ) (U : Finset V) :
    pmisrLiteralLoopGuard maxLoops nLoops U ↔ nLoops > maxLoops ∨ U.Nonempty := Iff.rfl

/-- Once `nLoops > maxLoops` (for example `maxLoops = 0` with initial `nLoops = 1`, or after
`maxLoops + 1` iterations), the literal loop guard remains `True` forever even when `U = ∅`. -/
theorem pmisrLiteralLoopGuard_nonterminating {V : Type*} (maxLoops nLoops : ℕ)
    (hlt : maxLoops < nLoops) (k : ℕ) :
    pmisrLiteralLoopGuard maxLoops (nLoops + k) (∅ : Finset V) := Or.inl (by omega)

/-- Literal Algorithm 1 candidate selection from line 329: quantifies over all neighbors
`j ∈ G.neighborFinset i` rather than unassigned neighbors `j ∈ U`. -/
noncomputable def pmisrLiteralCandidates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) : Finset V := by
  classical
  let U := Finset.univ \ (F ∪ C)
  exact U.filter (fun i ↦ ∀ j ∈ G.neighborFinset i, w i < w j)

/-- Definitional expansion of `pmisrLiteralCandidates`. -/
theorem pmisrLiteralCandidates_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) :
    pmisrLiteralCandidates G w F C = by
      classical
      let U := Finset.univ \ (F ∪ C)
      exact U.filter (fun i ↦ ∀ j ∈ G.neighborFinset i, w i < w j) := rfl

/-- Membership characterization for `pmisrLiteralCandidates`. -/
@[simp, grind =]
theorem mem_pmisrLiteralCandidates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) (i : V) :
    i ∈ pmisrLiteralCandidates G w F C ↔
      i ∉ F ∧ i ∉ C ∧ ∀ j, G.Adj i j → w i < w j := by
  classical simp [pmisrLiteralCandidates, Finset.mem_sdiff, Finset.mem_union, and_assoc]

/-- One step of literal Algorithm 1 using `pmisrLiteralCandidates`. -/
noncomputable def pmisrLiteralStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) : Finset V × Finset V → Finset V × Finset V
  | (F, C) => by
    classical
    let D := pmisrLiteralCandidates G w F C
    exact (F ∪ D, C ∪ D.biUnion (fun v ↦ G.neighborFinset v))

/-- Definitional expansion of `pmisrLiteralStep`. -/
theorem pmisrLiteralStep_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (F C : Finset V) :
    pmisrLiteralStep G w (F, C) = by
      classical
      let D := pmisrLiteralCandidates G w F C
      exact (F ∪ D, C ∪ D.biUnion (fun v ↦ G.neighborFinset v)) := rfl

/-- First projection of `pmisrLiteralStep`. -/
@[simp, grind =]
theorem pmisrLiteralStep_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : Finset V × Finset V) :
    (pmisrLiteralStep G w p).1 = p.1 ∪ pmisrLiteralCandidates G w p.1 p.2 := by
  rcases p with ⟨F, C⟩; rfl

/-- Membership in the second projection of `pmisrLiteralStep`. -/
@[simp, grind =]
theorem mem_pmisrLiteralStep_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : Finset V × Finset V) (v : V) :
    v ∈ (pmisrLiteralStep G w p).2 ↔
      v ∈ p.2 ∨ ∃ d ∈ pmisrLiteralCandidates G w p.1 p.2, G.Adj d v := by
  rcases p with ⟨F, C⟩; classical simp [pmisrLiteralStep]

/-- Full literal Algorithm 1 pass for `maxLoops` iterations. -/
noncomputable def pmisrLiteral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (maxLoops : ℕ) : Finset V × Finset V :=
  let p := (pmisrLiteralStep G w)^[maxLoops] (pmisrInit w)
  (p.1, p.2 ∪ (Finset.univ \ (p.1 ∪ p.2)))

/-- Definitional expansion of `pmisrLiteral`. -/
theorem pmisrLiteral_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (maxLoops : ℕ) :
    pmisrLiteral G w maxLoops =
      let p := (pmisrLiteralStep G w)^[maxLoops] (pmisrInit w)
      (p.1, p.2 ∪ (Finset.univ \ (p.1 ∪ p.2))) := rfl

private lemma pmisrLiteralStep_eq_of_cand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {F C F' C' : Finset V} (D : Finset V)
    (hc : pmisrLiteralCandidates G w F C = D) (hF : F ∪ D = F')
    (hC : ∀ v, (v ∈ C ∨ ∃ d ∈ D, G.Adj d v) ↔ v ∈ C') :
    pmisrLiteralStep G w (F, C) = (F', C') :=
  Prod.ext (by simp [pmisrLiteralStep_fst, hc, hF])
    (by ext v; simp [mem_pmisrLiteralStep_snd, hc, hC v])

/-- `6 × 6` witness matrix for literal Algorithm 1 line 329: path `0 — 1 — 2 — 3` with leaves
`4, 5` attached to `3`. -/
noncomputable def pmisrLiteralWitnessMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 0],
    ![0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1]]

private def pmisrLiteralWitnessGraph : SimpleGraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
    (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp_all⟩

private noncomputable def pmisrLiteralWitnessWeight : Fin 6 → ℝ :=
  ![9 / 4, 17 / 4, 9 / 2, 13 / 2, 9 / 4, 11 / 4]

private lemma strongDepSet_pmisrLiteralWitness (i : Fin 6) :
    strongDepSet pmisrLiteralWitnessMatrix (1 / 2) i =
      (![{1}, {0, 2}, {1, 3}, {2, 4, 5}, {3}, {3}] : Fin 6 → Finset (Fin 6)) i := by
  have hoff : ∀ x : Fin 6, offDiagMaxNorm pmisrLiteralWitnessMatrix x = 1 := fun x ↦
    offDiagMaxNorm_eq_of_le pmisrLiteralWitnessMatrix x 1
      (fun k hk ↦ by fin_cases x <;> fin_cases k <;> simp [pmisrLiteralWitnessMatrix] at hk ⊢)
      (by fin_cases x
          · exact ⟨1, by decide, by simp [pmisrLiteralWitnessMatrix]⟩
          · exact ⟨0, by decide, by simp [pmisrLiteralWitnessMatrix]⟩
          · exact ⟨1, by decide, by simp [pmisrLiteralWitnessMatrix]⟩
          · exact ⟨2, by decide, by simp [pmisrLiteralWitnessMatrix]⟩
          · exact ⟨3, by decide, by simp [pmisrLiteralWitnessMatrix]⟩
          · exact ⟨3, by decide, by simp [pmisrLiteralWitnessMatrix]⟩)
  fin_cases i <;>
    · ext j; rw [mem_strongDepSet_iff, hoff]
      fin_cases j <;> simp [pmisrLiteralWitnessMatrix] <;> norm_num

private lemma symmSocGraph_pmisrLiteralWitness :
    symmSocGraph pmisrLiteralWitnessMatrix (1 / 2) = pmisrLiteralWitnessGraph := by
  ext i j; rw [symmSocGraph_adj, strongDepSet_pmisrLiteralWitness, strongDepSet_pmisrLiteralWitness]
  fin_cases i <;> fin_cases j <;> simp [pmisrLiteralWitnessGraph]

private lemma pmisrWeight_pmisrLiteralWitness :
    pmisrWeight pmisrLiteralWitnessMatrix (1 / 2)
        ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 4, 3 / 4] = pmisrLiteralWitnessWeight := by
  ext i
  let S : Fin 6 → Finset (Fin 6) := ![{1}, {0, 2}, {1, 3}, {2, 4, 5}, {3}, {3}]
  have hinf : ∀ x : Fin 6,
      strongInfSet pmisrLiteralWitnessMatrix (1 / 2) x = Finset.univ.filter (fun j ↦ x ∈ S j) :=
    fun x ↦ strongInfSet_eq_filter _ _ x _ (fun j ↦ by rw [strongDepSet_pmisrLiteralWitness])
  have hcard : ∀ x : Fin 6,
      (Finset.univ.filter (fun j ↦ x ∈ S j)).card = (![1, 2, 2, 3, 1, 1] : Fin 6 → ℕ) x := by
    decide
  rw [pmisrWeight_def, strongDepSet_pmisrLiteralWitness, hinf, hcard]
  fin_cases i <;> simp [pmisrLiteralWitnessWeight] <;> norm_num

private lemma pmisrLiteralWitness_init : pmisrInit pmisrLiteralWitnessWeight = (∅, ∅) :=
  Prod.ext (by ext i; fin_cases i <;> simp [pmisrLiteralWitnessWeight] <;> norm_num) rfl

private lemma pmisrLiteralWitness_pmisr :
    (pmisr pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight 6).1 = {0, 2, 4, 5} := by
  have hp1 : pmisrStep pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight (∅, ∅) =
      ({0, 4, 5}, {1, 3}) :=
    pmisrStep_eq_of_cand _ _ {0, 4, 5}
      (by ext i; fin_cases i <;>
            simp [pmisrLiteralWitnessGraph, pmisrLiteralWitnessWeight] <;> norm_num)
      (by decide) (fun v ↦ by fin_cases v <;> simp [pmisrLiteralWitnessGraph])
  have hp2 : pmisrStep pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight
      ({0, 4, 5}, {1, 3}) = ({0, 2, 4, 5}, {1, 3}) :=
    pmisrStep_eq_of_cand _ _ {2}
      (by ext i; fin_cases i <;>
            simp_all [pmisrLiteralWitnessGraph, pmisrLiteralWitnessWeight])
      (by decide) (fun v ↦ by fin_cases v <;> simp [pmisrLiteralWitnessGraph])
  have hp3 : pmisrStep pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight
      ({0, 2, 4, 5}, {1, 3}) = ({0, 2, 4, 5}, {1, 3}) :=
    pmisrStep_eq_of_cand _ _ ∅ (by ext i; fin_cases i <;> simp) (by decide)
      (fun v ↦ by fin_cases v <;> simp)
  change ((pmisrStep pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight)^[6]
    (pmisrInit pmisrLiteralWitnessWeight)).1 = {0, 2, 4, 5}
  rw [pmisrLiteralWitness_init, Function.iterate_succ_apply, hp1, Function.iterate_succ_apply, hp2,
    Function.iterate_fixed hp3]

/-- Counterexample to literal Algorithm 1 line 329 on `Fin 6`: with `α = 1 / 2` and random offsets
`r` in `(0, 1)`, `w = pmisrWeight A (1 / 2) r` is edge-distinct, yet iterating `pmisrLiteralStep`
for 6 steps leaves vertex `2` unassigned with all of its neighbors (`1` and `3`) already in `C`,
outputting the non-maximal independent set `{0, 4, 5}`, whereas `pmisr` outputs the maximal
independent set `{0, 2, 4, 5}`. -/
theorem pmisrLiteral_not_maximal_witness :
    let A := pmisrLiteralWitnessMatrix
    let α : ℝ := 1 / 2
    let r : Fin 6 → ℝ := ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 4, 3 / 4]
    let G := symmSocGraph A α
    let w := pmisrWeight A α r
    let pLit := (pmisrLiteralStep G w)^[6] (pmisrInit w)
    (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ i j, G.Adj i j → w i ≠ w j) ∧
      (2 ∈ Finset.univ \ (pLit.1 ∪ pLit.2)) ∧
      (∀ j, G.Adj 2 j → j ∈ pLit.2) ∧
      ¬ Maximal G.IsIndepSet ((pmisrLiteral G w 6).1 : Set (Fin 6)) ∧
      Maximal G.IsIndepSet ((pmisr G w 6).1 : Set (Fin 6)) := by
  intro A α r G w pLit
  have hG : G = pmisrLiteralWitnessGraph := symmSocGraph_pmisrLiteralWitness
  have hw : w = pmisrWeight A α r := rfl
  rw [pmisrWeight_pmisrLiteralWitness] at hw
  have hl1 : pmisrLiteralStep pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight (∅, ∅) =
      ({0, 4, 5}, {1, 3}) :=
    pmisrLiteralStep_eq_of_cand _ _ {0, 4, 5}
      (by ext i; fin_cases i <;>
            simp [pmisrLiteralWitnessGraph, pmisrLiteralWitnessWeight] <;> norm_num)
      (by decide) (fun v ↦ by fin_cases v <;> simp [pmisrLiteralWitnessGraph])
  have hl2 : pmisrLiteralStep pmisrLiteralWitnessGraph pmisrLiteralWitnessWeight
      ({0, 4, 5}, {1, 3}) = ({0, 4, 5}, {1, 3}) :=
    pmisrLiteralStep_eq_of_cand _ _ ∅
      (by ext i; fin_cases i <;>
            simp [pmisrLiteralWitnessGraph, pmisrLiteralWitnessWeight]; norm_num)
      (by decide) (fun v ↦ by fin_cases v <;> simp)
  have hpLit_eq : pLit = ({0, 4, 5}, {1, 3}) := by
    change (pmisrLiteralStep G w)^[6] (pmisrInit w) = ({0, 4, 5}, {1, 3})
    rw [hG, hw, pmisrLiteralWitness_init, Function.iterate_succ_apply, hl1,
      Function.iterate_fixed hl2]
  refine ⟨fun i ↦ by fin_cases i <;> simp [r] <;> norm_num, fun i j hij ↦ by
      rw [hG] at hij; rw [hw]; fin_cases i <;> fin_cases j <;>
        simp [pmisrLiteralWitnessGraph, pmisrLiteralWitnessWeight] at hij ⊢ <;> norm_num,
    by rw [hpLit_eq]; decide, fun j hij ↦ by
      rw [hG] at hij; rw [hpLit_eq]; fin_cases j <;> simp [pmisrLiteralWitnessGraph] at hij ⊢,
    ?_, ?_⟩
  · have hlitF : (pmisrLiteral G w 6).1 = {0, 4, 5} := by
      change pLit.1 = {0, 4, 5}; rw [hpLit_eq]
    rw [hlitF, hG, SimpleGraph.maximal_isIndepSet_coe_iff]; push Not; intro _
    refine ⟨2, by decide, fun u hu hadj ↦ ?_⟩
    fin_cases u <;> simp [pmisrLiteralWitnessGraph] at hu hadj
  · rw [hG, hw, pmisrLiteralWitness_pmisr, SimpleGraph.maximal_isIndepSet_coe_iff]
    exact ⟨fun i hi j hj _ hadj ↦ by
        fin_cases i <;> fin_cases j <;> simp [pmisrLiteralWitnessGraph] at hi hj hadj,
      fun v hv ↦ by fin_cases v <;> first
        | exact False.elim (hv (by decide))
        | exact ⟨2, by decide, by simp [pmisrLiteralWitnessGraph]⟩⟩

end ComparisonAndErrata

/-! ### Algorithm 2: Diagonal Dominance Cleanup (DDC) and Two-Pass PMISR DDC -/

section DDC

variable {V R : Type*} [DecidableEq V]

/-- F-points converted to C-points by Diagonal Dominance Cleanup (DDC): those `i ∈ F` with
`diagDomRatio A F i > αDiag` and `diagDomRatio A F i ≠ 0`. -/
noncomputable def ddcDrop [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) : Finset V := by
  classical exact F.filter (fun i ↦ diagDomRatio A F i > αDiag ∧ diagDomRatio A F i ≠ 0)

/-- Definitional expansion of `ddcDrop`. -/
theorem ddcDrop_def [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) :
    ddcDrop A F αDiag = by
      classical exact F.filter (fun i ↦ diagDomRatio A F i > αDiag ∧ diagDomRatio A F i ≠ 0) := rfl

/-- Membership characterization for `ddcDrop`. -/
@[simp, grind =]
theorem mem_ddcDrop_iff [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) (i : V) :
    i ∈ ddcDrop A F αDiag ↔ i ∈ F ∧ αDiag < diagDomRatio A F i ∧ diagDomRatio A F i ≠ 0 := by
  classical simp [ddcDrop, gt_iff_lt]

/-- `ddcDrop A F αDiag` is a subset of `F`. -/
theorem ddcDrop_subset [Norm R] (A : Matrix V V R) (F : Finset V) (αDiag : ℝ) :
    ddcDrop A F αDiag ⊆ F := by classical exact Finset.filter_subset _ F

/-- One pass of Diagonal Dominance Cleanup (DDC): moves `ddcDrop A F αDiag` from `F` to `C`. -/
noncomputable def ddcStep [Norm R] (A : Matrix V V R) (F C : Finset V) (αDiag : ℝ) :
    Finset V × Finset V := (F \ ddcDrop A F αDiag, C ∪ ddcDrop A F αDiag)

/-- Definitional expansion of `ddcStep`. -/
theorem ddcStep_def [Norm R] (A : Matrix V V R) (F C : Finset V) (αDiag : ℝ) :
    ddcStep A F C αDiag = (F \ ddcDrop A F αDiag, C ∪ ddcDrop A F αDiag) := rfl

/-- First projection of `ddcStep`. -/
@[simp, grind =]
theorem ddcStep_fst [Norm R] (A : Matrix V V R) (F C : Finset V) (αDiag : ℝ) :
    (ddcStep A F C αDiag).1 = F \ ddcDrop A F αDiag := rfl

/-- Second projection of `ddcStep`. -/
@[simp, grind =]
theorem ddcStep_snd [Norm R] (A : Matrix V V R) (F C : Finset V) (αDiag : ℝ) :
    (ddcStep A F C αDiag).2 = C ∪ ddcDrop A F αDiag := rfl

/-- Full two-pass CF splitting **PMISR DDC**: one pass of PMISR followed by one pass of DDC. -/
noncomputable def pmisrDDC [Fintype V] [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (r : V → ℝ)
    (maxLoops : ℕ) (αDiag : ℝ) : Finset V × Finset V :=
  let p := pmisr (symmSocGraph A α) (pmisrWeight A α r) maxLoops; ddcStep A p.1 p.2 αDiag

/-- Definitional expansion of `pmisrDDC`. -/
theorem pmisrDDC_def [Fintype V] [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ) (r : V → ℝ)
    (maxLoops : ℕ) (αDiag : ℝ) :
    pmisrDDC A α r maxLoops αDiag =
      let p := pmisr (symmSocGraph A α) (pmisrWeight A α r) maxLoops; ddcStep A p.1 p.2 αDiag := rfl

/-- Subset and union invariants of `ddcStep`: `F' ⊆ F`, `C ⊆ C'`, and `F' ∪ C' = F ∪ C`. -/
theorem ddcStep_subset [Norm R] (A : Matrix V V R) (F C : Finset V) (αDiag : ℝ) :
    (ddcStep A F C αDiag).1 ⊆ F ∧ C ⊆ (ddcStep A F C αDiag).2 ∧
      (ddcStep A F C αDiag).1 ∪ (ddcStep A F C αDiag).2 = F ∪ C := by
  refine ⟨Finset.sdiff_subset, Finset.subset_union_left, ?_⟩
  ext x; simp only [ddcStep_fst, ddcStep_snd, Finset.mem_union, Finset.mem_sdiff]
  have hsub := ddcDrop_subset A F αDiag; tauto

/-- `ddcStep` preserves disjoint partitions of `Finset.univ`. -/
theorem ddcStep_isPartition [Fintype V] [Norm R] (A : Matrix V V R) {F C : Finset V}
    (hdisj : Disjoint F C) (huniv : F ∪ C = Finset.univ) (αDiag : ℝ) :
    Disjoint (ddcStep A F C αDiag).1 (ddcStep A F C αDiag).2 ∧
      (ddcStep A F C αDiag).1 ∪ (ddcStep A F C αDiag).2 = Finset.univ :=
  ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [ddcStep_fst, Finset.mem_sdiff] at hx1; rw [ddcStep_snd, Finset.mem_union] at hx2
    exact hx2.elim (Finset.disjoint_left.mp hdisj hx1.1) hx1.2,
  (ddcStep_subset A F C αDiag).2.2.trans huniv⟩

/-- `pmisrDDC` produces a disjoint partition `F ∪ C = Finset.univ` whenever `∀ i, 0 ≤ r i`. -/
theorem pmisrDDC_isPartition [Fintype V] [NormedAddCommGroup R] (A : Matrix V V R) (α : ℝ)
    {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (maxLoops : ℕ) (αDiag : ℝ) :
    let res := pmisrDDC A α r maxLoops αDiag
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = Finset.univ :=
  ddcStep_isPartition A (pmisr_isPartition A α hr maxLoops).1
    (pmisr_isPartition A α hr maxLoops).2 αDiag

/-- `ddcStep` preserves **H1R** (`IsH1RSplitting`). -/
theorem isH1RSplitting_ddcStep [Fintype V] [Zero R] [Norm R] (A : Matrix V V R) (α : ℝ)
    {F : Finset V} (hF : IsH1RSplitting A α F) (C : Finset V) (αDiag : ℝ) :
    IsH1RSplitting A α (ddcStep A F C αDiag).1 :=
  isH1RSplitting_subset A α (ddcStep_subset A F C αDiag).1 hF

/-- `pmisrDDC` satisfies **H1R** unconditionally for any `maxLoops` and `αDiag` when
`∀ i, 0 ≤ r i`. -/
theorem isH1RSplitting_pmisrDDC [Fintype V] [NormedAddCommGroup R] (A : Matrix V V R) (α : ℝ)
    {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (maxLoops : ℕ) (αDiag : ℝ) :
    IsH1RSplitting A α (pmisrDDC A α r maxLoops αDiag).1 :=
  isH1RSplitting_ddcStep A α (pmisr_isIndepSet A α hr maxLoops) _ αDiag

/-- Dropping F-points in `ddcStep` can only decrease (or keep equal) the row-wise diagonal
dominance ratio of every retained F-point. -/
theorem diagDomRatio_ddcStep_le [SeminormedAddCommGroup R] (A : Matrix V V R) (F C : Finset V)
    (αDiag : ℝ) {i : V} (_ : i ∈ (ddcStep A F C αDiag).1) :
    diagDomRatio A (ddcStep A F C αDiag).1 i ≤ diagDomRatio A F i :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase i (ddcStep_subset A F C αDiag).1) (fun _ _ _ ↦ norm_nonneg _))
    (norm_nonneg _)

/-- For any `0 ≤ αDiag`, `ddcStep` produces an **H2R** splitting (`IsH2RSplitting`). -/
theorem isH2RSplitting_ddcStep [SeminormedAddCommGroup R] (A : Matrix V V R) (F C : Finset V)
    {αDiag : ℝ} (hα : 0 ≤ αDiag) :
    IsH2RSplitting A (ddcStep A F C αDiag).1 αDiag := fun i hi ↦ by
  have hinot := (Finset.mem_sdiff.mp hi).2
  rw [mem_ddcDrop_iff] at hinot; push Not at hinot
  have hle := diagDomRatio_ddcStep_le A F C αDiag hi
  by_cases hgt : αDiag < diagDomRatio A F i
  · rw [hinot ((ddcStep_subset A F C αDiag).1 hi) hgt] at hle; exact hle.trans hα
  · exact hle.trans (not_lt.mp hgt)

/-- Two-pass `pmisrDDC` satisfies **H2R** whenever `0 ≤ αDiag`. -/
theorem isH2RSplitting_pmisrDDC [Fintype V] [SeminormedAddCommGroup R] (A : Matrix V V R) (α : ℝ)
    (r : V → ℝ) (maxLoops : ℕ) {αDiag : ℝ} (hα : 0 ≤ αDiag) :
    IsH2RSplitting A (pmisrDDC A α r maxLoops αDiag).1 αDiag :=
  isH2RSplitting_ddcStep A _ _ hα

/-- When `0 ≤ αDiag < 1` and every retained F-point has nonzero diagonal entry `A i i ≠ 0`,
the principal submatrix `A_FF` after `ddcStep` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_submatrix_ddcStep [NormedAddCommGroup R] (A : Matrix V V R)
    (F C : Finset V) {αDiag : ℝ} (hα0 : 0 ≤ αDiag) (hα1 : αDiag < 1)
    (hdiag : ∀ i ∈ (ddcStep A F C αDiag).1, A i i ≠ 0) :
    (A.submatrix (Subtype.val : (ddcStep A F C αDiag).1 → V)
      Subtype.val).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]; intro i
  have hθ := isH2RSplitting_ddcStep A F C hα0 i.1 i.2
  rw [diagDomRatio_eq_offDiagRowSum_submatrix A (ddcStep A F C αDiag).1 i.2] at hθ
  exact (div_lt_one (norm_pos_iff.mpr (hdiag i.1 i.2))).mp (hθ.trans_lt hα1)

/-- Two-pass `pmisrDDC` yields a strictly row diagonally dominant `A_FF` block when `0 ≤ αDiag < 1`
and retained F-points have nonzero diagonal entries. -/
theorem isStrictlyRowDiagDominant_submatrix_pmisrDDC [Fintype V] [NormedAddCommGroup R]
    (A : Matrix V V R) (α : ℝ) (r : V → ℝ) (maxLoops : ℕ) {αDiag : ℝ} (hα0 : 0 ≤ αDiag)
    (hα1 : αDiag < 1) (hdiag : ∀ i ∈ (pmisrDDC A α r maxLoops αDiag).1, A i i ≠ 0) :
    (A.submatrix (Subtype.val : (pmisrDDC A α r maxLoops αDiag).1 → V)
      Subtype.val).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_submatrix_ddcStep A _ _ hα0 hα1 hdiag

/-- Over a normed field, when `0 ≤ αDiag < 1` and every retained F-point has nonzero diagonal
entry `A i i ≠ 0`, the principal submatrix `A_FF` after `ddcStep` is invertible (`IsUnit`). -/
theorem isUnit_submatrix_ddcStep {K : Type*} [NormedField K] (A : Matrix V V K)
    (F C : Finset V) {αDiag : ℝ} (hα0 : 0 ≤ αDiag) (hα1 : αDiag < 1)
    (hdiag : ∀ i ∈ (ddcStep A F C αDiag).1, A i i ≠ 0) :
    IsUnit (A.submatrix (fun i : (ddcStep A F C αDiag).1 ↦ (i : V))
      (fun j : (ddcStep A F C αDiag).1 ↦ (j : V))) :=
  (isStrictlyRowDiagDominant_submatrix_ddcStep A F C hα0 hα1 hdiag).isUnit

/-- Over a normed field, two-pass `pmisrDDC` produces an invertible `A_FF` block (`IsUnit`) when
`0 ≤ αDiag < 1` and retained F-points have nonzero diagonal entries. -/
theorem isUnit_submatrix_pmisrDDC {K : Type*} [Fintype V] [NormedField K] (A : Matrix V V K)
    (α : ℝ) (r : V → ℝ) (maxLoops : ℕ) {αDiag : ℝ} (hα0 : 0 ≤ αDiag) (hα1 : αDiag < 1)
    (hdiag : ∀ i ∈ (pmisrDDC A α r maxLoops αDiag).1, A i i ≠ 0) :
    IsUnit (A.submatrix (fun i : (pmisrDDC A α r maxLoops αDiag).1 ↦ (i : V))
      (fun j : (pmisrDDC A α r maxLoops αDiag).1 ↦ (j : V))) :=
  isUnit_submatrix_ddcStep A _ _ hα0 hα1 hdiag

/-- **Varah's inverse `ℓ_∞` bound for DDC**: if `0 ≤ αDiag < 1` and every retained F-point
satisfies `0 < dMin ≤ ‖A i i‖`, then for every vector `y`,
`‖A_FF⁻¹ *ᵥ y‖ ≤ ((1 - αDiag) * dMin)⁻¹ * ‖y‖`. -/
theorem norm_inv_mulVec_le_submatrix_ddcStep {K : Type*} [NormedField K] (A : Matrix V V K)
    (F C : Finset V) {αDiag dMin : ℝ} (hα0 : 0 ≤ αDiag) (hα1 : αDiag < 1) (hd : 0 < dMin)
    (hdiag : ∀ i ∈ (ddcStep A F C αDiag).1, dMin ≤ ‖A i i‖)
    (y : (ddcStep A F C αDiag).1 → K) :
    ‖Matrix.mulVec (A.submatrix (fun i : (ddcStep A F C αDiag).1 ↦ (i : V))
      (fun j : (ddcStep A F C αDiag).1 ↦ (j : V)))⁻¹ y‖ ≤
      ((1 - αDiag) * dMin)⁻¹ * ‖y‖ := by
  refine Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (mul_pos (sub_pos.mpr hα1) hd)
    (fun i ↦ ?_) y
  have hdi : dMin ≤ ‖A i.1 i.1‖ := hdiag i.1 i.2
  have hθ := isH2RSplitting_ddcStep A F C hα0 i.1 i.2
  rw [diagDomRatio_eq_offDiagRowSum_submatrix A (ddcStep A F C αDiag).1 i.2] at hθ
  have hoff := (div_le_iff₀ (hd.trans_le hdi)).mp hθ
  rw [Matrix.rowDomMargin_def, Matrix.submatrix_apply]
  exact (mul_le_mul_of_nonneg_left hdi (sub_nonneg.mpr hα1.le)).trans
    (by rw [one_sub_mul]; exact sub_le_sub_left hoff _)

/-- When `A_FF` is diagonal (`∀ i ∈ F, ∀ j ∈ F, i ≠ j → A i j = 0`, for instance after PMISR
with `α = 0`), `ddcStep` leaves `(F, C)` unchanged. -/
theorem ddcStep_eq_self_of_isDiag [NormedAddCommGroup R] (A : Matrix V V R) {F C : Finset V}
    (hdiag : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → A i j = 0) (αDiag : ℝ) :
    ddcStep A F C αDiag = (F, C) := by
  have hdrop : ddcDrop A F αDiag = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
    rw [mem_ddcDrop_iff] at hi
    have hsum0 : ∑ j ∈ F.erase i, ‖A i j‖ = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hdiag i hi.1 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm, norm_zero]
    exact hi.2.2 (by rw [diagDomRatio_def, hsum0, zero_div])
  simp [ddcStep_def, hdrop]

/-- Two-pass `pmisrDDC` at `α = 0` coincides with single-pass `pmisr` whenever `∀ i, 0 ≤ r i`. -/
theorem pmisrDDC_zero_eq_pmisr [Fintype V] [NormedAddCommGroup R] (A : Matrix V V R) {r : V → ℝ}
    (hr : ∀ i, 0 ≤ r i) (maxLoops : ℕ) (αDiag : ℝ) :
    pmisrDDC A 0 r maxLoops αDiag = pmisr (symmSocGraph A 0) (pmisrWeight A 0 r) maxLoops :=
  ddcStep_eq_self_of_isDiag A
    (isDiag_submatrix_of_isH1RSplitting_zero A (pmisr_isIndepSet A 0 hr maxLoops)) αDiag

end DDC

/-! ### Uniform Histogram Threshold Approximation -/

section HistogramBinning

/-- `k`-th boundary `(k : ℝ) * (M / B)` of a uniform `B`-bin partition of `[0, M]`. -/
noncomputable def binBoundary (M : ℝ) (B k : ℕ) : ℝ := (k : ℝ) * (M / B)

/-- Definitional expansion of `binBoundary`. -/
theorem binBoundary_def (M : ℝ) (B k : ℕ) : binBoundary M B k = (k : ℝ) * (M / B) := rfl

private lemma binBoundary_succ_sub (M : ℝ) (B k : ℕ) :
    binBoundary M B (k + 1) - binBoundary M B k = M / B := by
  simp only [binBoundary_def]; push_cast; ring

/-- Uniform `B`-bin index `min ⌊θ * B / M⌋ (B - 1)` for `θ ∈ [0, M]`. -/
noncomputable def binIndex (M : ℝ) (B : ℕ) (θ : ℝ) : ℕ := min (Nat.floor (θ * B / M)) (B - 1)

/-- Definitional expansion of `binIndex`. -/
theorem binIndex_def (M : ℝ) (B : ℕ) (θ : ℝ) :
    binIndex M B θ = min (Nat.floor (θ * B / M)) (B - 1) := rfl

/-- For `0 < B`, `binIndex M B θ < B`. -/
theorem binIndex_lt (M : ℝ) {B : ℕ} (hB : 0 < B) (θ : ℝ) : binIndex M B θ < B :=
  (min_le_right _ _).trans_lt (Nat.sub_lt hB Nat.one_pos)

/-- Closest bin boundary of a uniform `B`-bin histogram on `[0, M]` to `θ`. -/
noncomputable def closestBinBoundary (M : ℝ) (B : ℕ) (θ : ℝ) : ℝ :=
  let k := binIndex M B θ
  if θ - binBoundary M B k ≤ binBoundary M B (k + 1) - θ then
    binBoundary M B k else binBoundary M B (k + 1)

/-- Definitional expansion of `closestBinBoundary`. -/
theorem closestBinBoundary_def (M : ℝ) (B : ℕ) (θ : ℝ) :
    closestBinBoundary M B θ =
      let k := binIndex M B θ
      if θ - binBoundary M B k ≤ binBoundary M B (k + 1) - θ then
        binBoundary M B k else binBoundary M B (k + 1) := rfl

/-- Upper bin boundary `binBoundary M B (binIndex M B θ + 1)` containing `θ ∈ [0, M]`. -/
noncomputable def upperBinBoundary (M : ℝ) (B : ℕ) (θ : ℝ) : ℝ :=
  binBoundary M B (binIndex M B θ + 1)

/-- Definitional expansion of `upperBinBoundary`. -/
theorem upperBinBoundary_def (M : ℝ) (B : ℕ) (θ : ℝ) :
    upperBinBoundary M B θ = binBoundary M B (binIndex M B θ + 1) := rfl

/-- Any `θ ∈ [0, M]` lies in the bin `[binBoundary M B k, binBoundary M B (k + 1)]` for
`k = binIndex M B θ` whenever `0 ≤ M` and `0 < B`. -/
theorem mem_bin_interval {M : ℝ} (hM : 0 ≤ M) {B : ℕ} (hB : 0 < B) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθM : θ ≤ M) :
    binBoundary M B (binIndex M B θ) ≤ θ ∧ θ ≤ binBoundary M B (binIndex M B θ + 1) := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · simp [binBoundary_def, le_antisymm hθM hθ0]
  · have hstep : 0 < M / B := div_pos hMpos (Nat.cast_pos.mpr hB)
    refine ⟨?_, ?_⟩
    · rw [binBoundary_def, ← le_div_iff₀ hstep, div_div_eq_mul_div]
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (div_nonneg (mul_nonneg hθ0 (Nat.cast_nonneg B)) hMpos.le))
    · by_cases hle : Nat.floor (θ * B / M) ≤ B - 1
      · rw [binBoundary_def, binIndex_def, min_eq_left hle, ← div_le_iff₀ hstep,
          div_div_eq_mul_div]; push_cast; exact (Nat.lt_floor_add_one _).le
      · rw [binBoundary_def, show binIndex M B θ + 1 = B by
            rw [binIndex_def, min_eq_right (le_of_not_ge hle)]; omega,
          show (B : ℝ) * (M / B) = M by field_simp]; exact hθM

/-- Half-bin error bound: for any `θ ∈ [0, M]`, the closest boundary of a uniform `B`-bin
histogram lies within `M / (2 * B)` of `θ`. -/
theorem abs_sub_closestBinBoundary_le_half {M : ℝ} (hM : 0 ≤ M) {B : ℕ} (hB : 0 < B) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθM : θ ≤ M) :
    |θ - closestBinBoundary M B θ| ≤ M / (2 * B) := by
  obtain ⟨hlow, hhigh⟩ := mem_bin_interval hM hB hθ0 hθM
  have hwidth := binBoundary_succ_sub M B (binIndex M B θ)
  have h2 : 2 * (M / (2 * (B : ℝ))) = M / B := by ring
  rw [closestBinBoundary_def]; dsimp only
  split_ifs
  · rw [abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhigh)]; linarith

/-- Uniform `B`-bin histogram threshold approximation bound: for `0 ≤ θ ≤ M` and `0 < B`, the
closest bin boundary approximates `θ` within `M / B`. -/
theorem binnedThreshold_approx_bound {M : ℝ} (hM : 0 ≤ M) {B : ℕ} (hB : 0 < B) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθM : θ ≤ M) :
    |θ - closestBinBoundary M B θ| ≤ M / B :=
  (abs_sub_closestBinBoundary_le_half hM hB hθ0 hθM).trans
    ((div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hB)).mpr (by nlinarith))

/-- Choosing the upper bin boundary `upperBinBoundary M B θ` yields a conservative threshold
`θ ≤ upperBinBoundary M B θ ≤ θ + M / B` and enforces **H2R** with bound `θ + M / B`. -/
theorem isH2RSplitting_ddcStep_upperBinBoundary {V R : Type*} [DecidableEq V]
    [SeminormedAddCommGroup R] (A : Matrix V V R) (F C : Finset V) {M : ℝ} (hM : 0 ≤ M)
    {B : ℕ} (hB : 0 < B) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθM : θ ≤ M) :
    IsH2RSplitting A (ddcStep A F C (upperBinBoundary M B θ)).1 (θ + M / B) := by
  obtain ⟨hlow, hhigh⟩ := mem_bin_interval hM hB hθ0 hθM
  have hwidth := binBoundary_succ_sub M B (binIndex M B θ)
  have hle : upperBinBoundary M B θ ≤ θ + M / B := by rw [upperBinBoundary_def]; linarith
  exact fun i hi ↦ (isH2RSplitting_ddcStep A F C (hθ0.trans hhigh) i hi).trans hle

end HistogramBinning

end Papers.arxiv_2408_08262
