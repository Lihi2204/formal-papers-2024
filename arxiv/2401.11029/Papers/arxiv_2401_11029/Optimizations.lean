module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Muravev, "Optimization of the
   Context-Free Language Reachability Matrix-Based Algorithm", arXiv:2401.11029,
   https://arxiv.org/abs/2401.11029. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11029.MatrixAlgorithm
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Matrix-Based CFL-Reachability Optimizations 1–4 (Section 3, `arXiv:2401.11029`)

This module formalizes Optimizations 1, 2, 3, and 4 from Section 3 (`main.tex:111-121`) of Ilia
Muravev, *Optimization of the Context-Free Language Reachability Matrix-Based Algorithm*
(`arXiv:2401.11029`), proving that each optimization preserves exact CFL-reachability semantics.

## Main definitions

* `Papers.arxiv_2401_11029.deltaStep`, `deltaIter`: Optimization 1 (`main.tex:115`), semi-naive
  delta matrix multiplication `(M_old · ΔM) ∪ (ΔM · M)`.
* `Papers.arxiv_2401_11029.leftActiveNT`, `rightActiveNT`, `filterNT`, `deltaStepFiltered`,
  `deltaFilteredIter`: Optimization 2 (`main.tex:116`), filtering inactive nonterminals from the
  column-major (`M_old`) and row-major (`M`) copies, together with row-by-row (`rowByRowMul`) and
  column-by-column (`colByColMul`) Boolean matrix multiplication.
* `Papers.arxiv_2401_11029.nnz`, `bucketUnion`, `BucketInvLit`, `BucketInvStrict`, `mergeStep`:
  Optimization 3 (`main.tex:117-118`), bucketed sparse matrix set `M̃` with geometric `nnz`
  invariant and iterative union-merging.
* `Papers.arxiv_2401_11029.boolMatMul`, `horizBlock`, `vertBlock`, `diagBlock`: Optimization 4
  (`main.tex:119`), horizontal/vertical/diagonal Boolean block matrices for indexed nonterminals.

## Main results

* `Papers.arxiv_2401_11029.delta_mul_decomposition`, `deltaIter_snd_eq_closureIter`,
  `delta_empty_iff_fixed`, `delta_cflr_correct`: Optimization 1 identity, exact step-by-step
  equivalence with Algorithm 1, and CFL-reachability correctness.
* `Papers.arxiv_2401_11029.reachMatMul_filterNT_left`, `reachMatMul_filterNT_right`,
  `deltaStepFiltered_eq_deltaStep`, `deltaFilteredIter_snd_eq_closureIter`,
  `rowByRowMul_eq_boolMatMul`, `colByColMul_eq_boolMatMul`: Optimization 2 invariance and sparse
  multiplication equivalences.
* `Papers.arxiv_2401_11029.mergeStep_card_lt`, `bucketUnion_mergeStep`,
  `exists_bucketMerge_lit`, `exists_bucketMerge_strict`, `bucket_card_exponential_bound`,
  `reachMatMul_bucketUnion_left`, `reachMatMul_bucketUnion_right`: Optimization 3 termination,
  union preservation, geometric cardinality bound, and distributivity over `·_{R_{Gr}}`.
* `Papers.arxiv_2401_11029.boolMatMul_horizBlock`, `boolMatMul_vertBlock`,
  `boolMatMul_horizBlock_vertBlock`, `boolMatMul_diagBlock`,
  `mem_reachMatMul_iff_exists_boolMatMul`: Optimization 4 block-matrix compression theorems.
-/

public section

namespace Papers.arxiv_2401_11029

open Cslib

section Optimization1

variable {V T : Type*}

/-- One iteration of Optimization 1 (`main.tex:115`): given `(M_old, M)`, set `ΔM = M \ M_old` and
return `(M, M ∪ (M_old · ΔM) ∪ (ΔM · M))`. -/
def deltaStep (g : ContextFreeGrammar T) (M_old M : Matrix V V (Set g.NT)) :
    Matrix V V (Set g.NT) × Matrix V V (Set g.NT) :=
  let dM := matDiff M M_old
  (M, matUnion M (matUnion (reachMatMul g M_old dM) (reachMatMul g dM M)))

/-- The `k`-th state `(M_old, M)` of Optimization 1 starting from `(∅, M₀)`. -/
def deltaIter (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) :
    ℕ → Matrix V V (Set g.NT) × Matrix V V (Set g.NT)
  | 0 => (matEmpty, M₀)
  | k + 1 => deltaStep g (deltaIter g M₀ k).1 (deltaIter g M₀ k).2

@[simp]
theorem deltaIter_zero (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) :
    deltaIter g M₀ 0 = (matEmpty, M₀) := by rfl

@[simp]
theorem deltaIter_succ (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) (k : ℕ) :
    deltaIter g M₀ (k + 1) = deltaStep g (deltaIter g M₀ k).1 (deltaIter g M₀ k).2 := by rfl

/-- Core algebraic identity of Optimization 1 (`main.tex:115`): whenever `M_old ⊆ M` and
`ΔM = M \ M_old`,
`(M_old · ΔM) ∪ (ΔM · M) ∪ (M_old · M_old) = M · M`. -/
theorem delta_mul_decomposition (g : ContextFreeGrammar T)
    {M_old M : Matrix V V (Set g.NT)} (hsub : matSub M_old M) :
    matUnion
      (matUnion (reachMatMul g M_old (matDiff M M_old)) (reachMatMul g (matDiff M M_old) M))
      (reachMatMul g M_old M_old) =
    reachMatMul g M M := by
  have hM : matUnion M_old (matDiff M M_old) = M := matUnion_diff_of_sub hsub
  calc
    matUnion
        (matUnion (reachMatMul g M_old (matDiff M M_old)) (reachMatMul g (matDiff M M_old) M))
        (reachMatMul g M_old M_old)
      = matUnion
          (matUnion (reachMatMul g M_old M_old) (reachMatMul g M_old (matDiff M M_old)))
          (reachMatMul g (matDiff M M_old) M) := by
            ext i j x
            simp only [matUnion_apply, Set.mem_union]
            tauto
    _ = matUnion (reachMatMul g M_old (matUnion M_old (matDiff M M_old)))
          (reachMatMul g (matDiff M M_old) M) := by
            rw [← reachMatMul_union_right]
    _ = matUnion (reachMatMul g M_old M) (reachMatMul g (matDiff M M_old) M) := by
            rw [hM]
    _ = reachMatMul g (matUnion M_old (matDiff M M_old)) M := by
            rw [← reachMatMul_union_left]
    _ = reachMatMul g M M := by
            rw [hM]

/-- Loop invariant for Optimization 1: at every step `k`, `M_old ⊆ M`, `M_old · M_old ⊆ M`, and
the current matrix `M` equals `closureIter g M₀ k`. -/
theorem deltaIter_invariant (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) (k : ℕ) :
    matSub (deltaIter g M₀ k).1 (deltaIter g M₀ k).2 ∧
    matSub (reachMatMul g (deltaIter g M₀ k).1 (deltaIter g M₀ k).1) (deltaIter g M₀ k).2 ∧
    (deltaIter g M₀ k).2 = closureIter g M₀ k := by
  induction k with
  | zero =>
    refine ⟨matEmpty_sub M₀, ?_, by rw [deltaIter_zero, closureIter_zero]⟩
    rw [deltaIter_zero, reachMatMul_empty_left]
    exact matEmpty_sub M₀
  | succ k ih =>
    rcases ih with ⟨hsub, hsq, heq⟩
    set M_old := (deltaIter g M₀ k).1
    set M := (deltaIter g M₀ k).2
    have hstep :
        matUnion M (matUnion (reachMatMul g M_old (matDiff M M_old))
          (reachMatMul g (matDiff M M_old) M)) =
        closureStep g M := by
      have habs : matUnion M (reachMatMul g M_old M_old) = M := matUnion_eq_left_of_sub hsq
      calc
        matUnion M (matUnion (reachMatMul g M_old (matDiff M M_old))
            (reachMatMul g (matDiff M M_old) M))
          = matUnion (matUnion M (reachMatMul g M_old M_old))
              (matUnion (reachMatMul g M_old (matDiff M M_old))
                (reachMatMul g (matDiff M M_old) M)) := by rw [habs]
        _ = matUnion M (matUnion
              (matUnion (reachMatMul g M_old (matDiff M M_old))
                (reachMatMul g (matDiff M M_old) M))
              (reachMatMul g M_old M_old)) := by
                ext i j x
                simp only [matUnion_apply, Set.mem_union]
                tauto
        _ = matUnion M (reachMatMul g M M) := by
                rw [delta_mul_decomposition g hsub]
        _ = closureStep g M := (closureStep_eq g M).symm
    refine ⟨?_, ?_, ?_⟩
    · change matSub M (deltaStep g M_old M).2
      rw [deltaStep]
      exact matSub_union_left M _
    · change matSub (reachMatMul g M M) (deltaStep g M_old M).2
      have h2 : (deltaStep g M_old M).2 = closureStep g M := hstep
      rw [h2, closureStep_eq]
      exact matSub_union_right M (reachMatMul g M M)
    · rw [deltaIter_succ, closureIter_succ, ← heq]
      exact hstep

/-- Exact step-by-step equivalence of Optimization 1 (`ma₁`) with Algorithm 1 (`ma`):
for every iteration `k`, the matrix computed by `deltaIter` equals `closureIter`. -/
theorem deltaIter_snd_eq_closureIter (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT))
    (k : ℕ) :
    (deltaIter g M₀ k).2 = closureIter g M₀ k :=
  (deltaIter_invariant g M₀ k).2.2

/-- After step `k + 1`, the delta matrix `ΔM = M \ M_old` is empty iff Algorithm 1 has reached a
fixed point at step `k`. -/
theorem delta_empty_iff_fixed (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) (k : ℕ) :
    matDiff (deltaIter g M₀ (k + 1)).2 (deltaIter g M₀ (k + 1)).1 = matEmpty ↔
      closureStep g (closureIter g M₀ k) = closureIter g M₀ k := by
  have h1 : (deltaIter g M₀ (k + 1)).1 = closureIter g M₀ k := by
    change (deltaIter g M₀ k).2 = closureIter g M₀ k
    exact deltaIter_snd_eq_closureIter g M₀ k
  have h2 : (deltaIter g M₀ (k + 1)).2 = closureStep g (closureIter g M₀ k) := by
    rw [← closureIter_succ]
    exact deltaIter_snd_eq_closureIter g M₀ (k + 1)
  rw [h1, h2, matDiff_eq_empty_iff]
  constructor
  · intro hsub
    exact matSub_antisymm hsub (matSub_closureStep g _)
  · intro heq
    rw [heq]
    exact matSub_refl _

/-- End-to-end correctness of Optimization 1 (`ma₁`): the limit of `deltaIter` equals
`cflReachable g G` for every WCNF grammar `g` and edge-labeled graph `G`. -/
theorem delta_cflr_correct {g : ContextFreeGrammar T} (hg : IsWCNF g) (G : Cslib.LTS V T) :
    (fun i j ↦ ⋃ k : ℕ, (deltaIter g (initMatrix g G) k).2 i j) = cflReachable g G := by
  have heq : (fun i j ↦ ⋃ k : ℕ, (deltaIter g (initMatrix g G) k).2 i j) =
      closureLimit g (initMatrix g G) := by
    ext i j A
    simp only [mem_closureLimit_iff, Set.mem_iUnion, deltaIter_snd_eq_closureIter]
  rw [heq]
  exact matrix_cflr_correct hg G

end Optimization1

section Optimization2

variable {V T N : Type*}

/-- Nonterminals appearing as the left factor `a` of at least one binary rule `c → a b`
(`main.tex:116`). Only these nonterminals need to be stored in the column-major copy `M_old`. -/
def leftActiveNT (g : ContextFreeGrammar T) : Set g.NT :=
  { a | ∃ c b : g.NT, ⟨c, [.nonterminal a, .nonterminal b]⟩ ∈ g.rules }

/-- Nonterminals appearing as the right factor `b` of at least one binary rule `c → a b`
(`main.tex:116`). Only these nonterminals need to be stored in the row-major copy `M`. -/
def rightActiveNT (g : ContextFreeGrammar T) : Set g.NT :=
  { b | ∃ c a : g.NT, ⟨c, [.nonterminal a, .nonterminal b]⟩ ∈ g.rules }

/-- Restrict every entry of a matrix over `Set N` to a subset `S ⊆ N`. -/
def filterNT (S : Set N) (M : Matrix V V (Set N)) : Matrix V V (Set N) :=
  fun i j ↦ M i j ∩ S

@[simp]
theorem filterNT_apply (S : Set N) (M : Matrix V V (Set N)) (i j : V) :
    filterNT S M i j = M i j ∩ S := by rfl

/-- Optimization 2 left-filtering invariance (`main.tex:116`): discarding nonterminals outside
`leftActiveNT g` from the left operand of `reachMatMul` does not change the product. -/
theorem reachMatMul_filterNT_left (g : ContextFreeGrammar T)
    (A B : Matrix V V (Set g.NT)) :
    reachMatMul g (filterNT (leftActiveNT g) A) B = reachMatMul g A B := by
  ext i j c
  simp only [mem_reachMatMul_iff, filterNT_apply, Set.mem_inter_iff]
  constructor
  · rintro ⟨k, a, ⟨ha, -⟩, b, hb, hr⟩
    exact ⟨k, a, ha, b, hb, hr⟩
  · rintro ⟨k, a, ha, b, hb, hr⟩
    exact ⟨k, a, ⟨ha, ⟨c, b, hr⟩⟩, b, hb, hr⟩

/-- Optimization 2 right-filtering invariance (`main.tex:116`): discarding nonterminals outside
`rightActiveNT g` from the right operand of `reachMatMul` does not change the product. -/
theorem reachMatMul_filterNT_right (g : ContextFreeGrammar T)
    (A B : Matrix V V (Set g.NT)) :
    reachMatMul g A (filterNT (rightActiveNT g) B) = reachMatMul g A B := by
  ext i j c
  simp only [mem_reachMatMul_iff, filterNT_apply, Set.mem_inter_iff]
  constructor
  · rintro ⟨k, a, ha, b, ⟨hb, -⟩, hr⟩
    exact ⟨k, a, ha, b, hb, hr⟩
  · rintro ⟨k, a, ha, b, hb, hr⟩
    exact ⟨k, a, ha, b, ⟨hb, ⟨c, a, hr⟩⟩, hr⟩

/-- Combined Optimization 1 + 2 step (`main.tex:115-116`): `M_old` is filtered to `leftActiveNT g`
for the column-major product `M_old · ΔM`, and `M` is filtered to `rightActiveNT g` for the
row-major product `ΔM · M`. -/
def deltaStepFiltered (g : ContextFreeGrammar T) (M_old M : Matrix V V (Set g.NT)) :
    Matrix V V (Set g.NT) × Matrix V V (Set g.NT) :=
  let dM := matDiff M M_old
  (M, matUnion M (matUnion
    (reachMatMul g (filterNT (leftActiveNT g) M_old) dM)
    (reachMatMul g dM (filterNT (rightActiveNT g) M))))

/-- Iterated Optimization 1 + 2 state sequence. -/
def deltaFilteredIter (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) :
    ℕ → Matrix V V (Set g.NT) × Matrix V V (Set g.NT)
  | 0 => (matEmpty, M₀)
  | k + 1 => deltaStepFiltered g (deltaFilteredIter g M₀ k).1 (deltaFilteredIter g M₀ k).2

/-- Filtering inactive nonterminals in `deltaStepFiltered` produces the exact same step as
`deltaStep`. -/
theorem deltaStepFiltered_eq_deltaStep (g : ContextFreeGrammar T)
    (M_old M : Matrix V V (Set g.NT)) :
    deltaStepFiltered g M_old M = deltaStep g M_old M := by
  simp only [deltaStepFiltered, deltaStep, reachMatMul_filterNT_left, reachMatMul_filterNT_right]

/-- Exact step-by-step equivalence of `deltaFilteredIter` (`ma₁₂`) with Algorithm 1 (`ma`). -/
theorem deltaFilteredIter_snd_eq_closureIter (g : ContextFreeGrammar T)
    (M₀ : Matrix V V (Set g.NT)) (k : ℕ) :
    (deltaFilteredIter g M₀ k).2 = closureIter g M₀ k := by
  have heq : deltaFilteredIter g M₀ k = deltaIter g M₀ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [deltaFilteredIter, deltaIter, ih, deltaStepFiltered_eq_deltaStep]
  rw [heq]
  exact deltaIter_snd_eq_closureIter g M₀ k

end Optimization2

section BooleanMatricesAndOptimization4

variable {m k n ι V T N : Type*}

/-- Boolean matrix multiplication over `(Bool, ||, &&, false)`:
`(A ⬝_B B)_{ij} = true` iff there exists `r : k` with `A i r = true` and `B r j = true`. -/
def boolMatMul [Fintype k] (A : Matrix m k Bool) (B : Matrix k n Bool) : Matrix m n Bool :=
  fun i j ↦ decide (∃ r : k, A i r = true ∧ B r j = true)

/-- Characterization of `boolMatMul A B i j = true`. -/
theorem boolMatMul_eq_true_iff [Fintype k] {A : Matrix m k Bool} {B : Matrix k n Bool}
    {i : m} {j : n} :
    boolMatMul A B i j = true ↔ ∃ r : k, A i r = true ∧ B r j = true := by
  simp [boolMatMul]

/-- Row-by-row sparse Boolean matrix multiplication (`main.tex:116`): for each row `i`, scans the
active column indices `r` with `A i r = true` and accumulates row `B r ·`. -/
def rowByRowMul [Fintype k] (A : Matrix m k Bool) (B : Matrix k n Bool) : Matrix m n Bool :=
  fun i j ↦
    decide (((Finset.univ.filter fun r : k ↦ A i r = true).filter fun r ↦ B r j = true).Nonempty)

/-- Column-by-column sparse Boolean matrix multiplication (`main.tex:116`): for each column `j`,
scans the active row indices `r` with `B r j = true` and accumulates column `A · r`. -/
def colByColMul [Fintype k] (A : Matrix m k Bool) (B : Matrix k n Bool) : Matrix m n Bool :=
  fun i j ↦
    decide (((Finset.univ.filter fun r : k ↦ B r j = true).filter fun r ↦ A i r = true).Nonempty)

/-- Row-by-row sparse multiplication equals standard Boolean matrix multiplication. -/
theorem rowByRowMul_eq_boolMatMul [Fintype k] (A : Matrix m k Bool) (B : Matrix k n Bool) :
    rowByRowMul A B = boolMatMul A B := by
  ext i j
  simp only [rowByRowMul, boolMatMul]
  refine decide_eq_decide.mpr ?_
  simp [Finset.Nonempty]

/-- Column-by-column sparse multiplication equals standard Boolean matrix multiplication. -/
theorem colByColMul_eq_boolMatMul [Fintype k] (A : Matrix m k Bool) (B : Matrix k n Bool) :
    colByColMul A B = boolMatMul A B := by
  ext i j
  simp only [colByColMul, boolMatMul]
  refine decide_eq_decide.mpr ?_
  simp [Finset.Nonempty, and_comm]

/-- Horizontal block matrix `[F_1 | F_2 | ... | F_q]` of an `ι`-indexed family of `V × V` Boolean
matrices (Optimization 4, `main.tex:119`). -/
def horizBlock (F : ι → Matrix V V Bool) : Matrix V (ι × V) Bool :=
  fun u p ↦ F p.1 u p.2

/-- Vertical block matrix `[F_1; F_2; ...; F_q]` of an `ι`-indexed family of `V × V` Boolean
matrices (Optimization 4, `main.tex:119`). -/
def vertBlock (F : ι → Matrix V V Bool) : Matrix (ι × V) V Bool :=
  fun p v ↦ F p.1 p.2 v

/-- Block-diagonal Boolean matrix `diag(F_1, ..., F_q)` of an `ι`-indexed family of `V × V` Boolean
matrices (Optimization 4, `main.tex:119`, for rules of shape `C_i → A_i B_i`). -/
def diagBlock [DecidableEq ι] (F : ι → Matrix V V Bool) : Matrix (ι × V) (ι × V) Bool :=
  fun p q ↦ if p.1 = q.1 then F p.1 p.2 q.2 else false

@[simp]
theorem horizBlock_apply (F : ι → Matrix V V Bool) (u : V) (i : ι) (v : V) :
    horizBlock F u (i, v) = F i u v := by rfl

@[simp]
theorem vertBlock_apply (F : ι → Matrix V V Bool) (i : ι) (u v : V) :
    vertBlock F (i, u) v = F i u v := by rfl

@[simp]
theorem diagBlock_apply [DecidableEq ι] (F : ι → Matrix V V Bool) (i j : ι) (u v : V) :
    diagBlock F (i, u) (j, v) = if i = j then F i u v else false := by rfl

/-- Optimization 4 right-indexed compression (`main.tex:119`, e.g. `∀ i, AR_i → A ret_i`):
multiplying `A` on the left by the horizontal block matrix `horizBlock B` simultaneously computes
all `|ι|` products `A ⬝_B B i` in a single Boolean matrix multiplication. -/
theorem boolMatMul_horizBlock [Fintype V] (A : Matrix V V Bool) (B : ι → Matrix V V Bool) :
    boolMatMul A (horizBlock B) = horizBlock (fun i ↦ boolMatMul A (B i)) := by
  ext u ⟨i, v⟩
  rfl

/-- Optimization 4 left-indexed compression (`main.tex:119`, e.g. `∀ i, FV_i → f̄_i V`):
multiplying the vertical block matrix `vertBlock A` on the right by `B` simultaneously computes all
`|ι|` products `A i ⬝_B B` in a single Boolean matrix multiplication. -/
theorem boolMatMul_vertBlock [Fintype V] (A : ι → Matrix V V Bool) (B : Matrix V V Bool) :
    boolMatMul (vertBlock A) B = vertBlock (fun i ↦ boolMatMul (A i) B) := by
  ext ⟨i, u⟩ v
  rfl

/-- Optimization 4 contracted-index compression (`main.tex:119`, e.g. `∀ i, AH → call_i AR_i`):
multiplying `horizBlock A` by `vertBlock B` computes the union `⋁_i (A i ⬝_B B i)` across all
indices `i : ι` in a single Boolean matrix multiplication. -/
theorem boolMatMul_horizBlock_vertBlock [Fintype ι] [Fintype V]
    (A B : ι → Matrix V V Bool) (u v : V) :
    boolMatMul (horizBlock A) (vertBlock B) u v =
      decide (∃ i : ι, boolMatMul (A i) (B i) u v = true) := by
  simp only [boolMatMul, horizBlock, vertBlock, decide_eq_true_eq]
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨⟨i, w⟩, hA, hB⟩
    exact ⟨i, w, hA, hB⟩
  · rintro ⟨i, w, hA, hB⟩
    exact ⟨(i, w), hA, hB⟩

/-- Optimization 4 aligned-index compression (`main.tex:119`, e.g. `∀ i, LPFS_i → LP_i FS_i`):
multiplying `diagBlock A` by `diagBlock B` simultaneously computes all `|ι|` products
`A i ⬝_B B i` on the diagonal blocks with zeros off-diagonal. -/
theorem boolMatMul_diagBlock [Fintype ι] [DecidableEq ι] [Fintype V]
    (A B : ι → Matrix V V Bool) :
    boolMatMul (diagBlock A) (diagBlock B) = diagBlock (fun i ↦ boolMatMul (A i) (B i)) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp only [boolMatMul, diagBlock, ↓reduceIte]
    refine decide_eq_decide.mpr ?_
    constructor
    · rintro ⟨⟨k, w⟩, hA, hB⟩
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte] at hA hB
        exact ⟨w, hA, hB⟩
      · simp [hik] at hA
    · rintro ⟨w, hA, hB⟩
      exact ⟨(i, w), by simp [hA], by simp [hB]⟩
  · simp only [boolMatMul, diagBlock, hij, ↓reduceIte, decide_eq_false_iff_not, not_exists,
      not_and]
    intro ⟨k, w⟩ hA hB
    by_cases hik : i = k
    · subst hik
      simp [hij] at hB
    · simp [hik] at hA

/-- Boolean slice decomposition of a `Finset`-valued matrix (`main.tex:99`, "Stored as `|N|`
Boolean matrices"). -/
def finMatSlice [DecidableEq N] (M : Matrix V V (Finset N)) (a : N) : Matrix V V Bool :=
  fun i j ↦ decide (a ∈ M i j)

/-- Embed a `Finset`-valued matrix into a `Set`-valued matrix over `R_{Gr}`. -/
def finMatToSet (M : Matrix V V (Finset N)) : Matrix V V (Set N) :=
  fun i j ↦ (M i j : Set N)

@[simp]
theorem finMatToSet_apply (M : Matrix V V (Finset N)) (i j : V) :
    finMatToSet M i j = (M i j : Set N) := by rfl

/-- Exact correspondence between semiring matrix multiplication `reachMatMul` and Boolean matrix
multiplication across binary productions (`main.tex:99, 119`). -/
theorem mem_reachMatMul_iff_exists_boolMatMul [Fintype V] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A B : Matrix V V (Finset g.NT)) (i j : V) (c : g.NT) :
    c ∈ reachMatMul g (finMatToSet A) (finMatToSet B) i j ↔
      ∃ a b : g.NT,
        ⟨c, [.nonterminal a, .nonterminal b]⟩ ∈ g.rules ∧
        boolMatMul (finMatSlice A a) (finMatSlice B b) i j = true := by
  simp only [mem_reachMatMul_iff, finMatToSet_apply, Finset.mem_coe, boolMatMul_eq_true_iff,
    finMatSlice, decide_eq_true_eq]
  constructor
  · rintro ⟨k, a, ha, b, hb, hr⟩
    exact ⟨a, b, hr, k, ha, hb⟩
  · rintro ⟨a, b, hr, k, ha, hb⟩
    exact ⟨k, a, ha, b, hb, hr⟩

end BooleanMatricesAndOptimization4

section Optimization3

variable {V N T : Type*}

/-- Entrywise union of two `Finset`-valued matrices. -/
def finMatUnion [DecidableEq N] (A B : Matrix V V (Finset N)) : Matrix V V (Finset N) :=
  fun i j ↦ A i j ∪ B i j

@[simp]
theorem finMatUnion_apply [DecidableEq N] (A B : Matrix V V (Finset N)) (i j : V) :
    finMatUnion A B i j = A i j ∪ B i j := by rfl

/-- `finMatToSet` sends `finMatUnion` to `matUnion`. -/
theorem finMatToSet_union [DecidableEq N] (A B : Matrix V V (Finset N)) :
    finMatToSet (finMatUnion A B) = matUnion (finMatToSet A) (finMatToSet B) := by
  ext i j x
  simp

/-- Number of non-zero Boolean entries `nnz(X)` of a matrix `X` stored as `|N|` Boolean matrices
(`main.tex:99, 117`). -/
def nnz [Fintype V] (M : Matrix V V (Finset N)) : ℕ :=
  ∑ i : V, ∑ j : V, (M i j).card

/-- `nnz M` equals the sum of entry cardinalities over all vertex pairs `V × V`. -/
theorem nnz_eq_sum_prod [Fintype V] (M : Matrix V V (Finset N)) :
    nnz M = ∑ p : V × V, (M p.1 p.2).card :=
  (Fintype.sum_prod_type (fun p : V × V ↦ (M p.1 p.2).card)).symm

/-- `nnz M = 0` iff every entry of `M` is empty. -/
theorem nnz_eq_zero_iff [Fintype V] (M : Matrix V V (Finset N)) :
    nnz M = 0 ↔ ∀ i j : V, M i j = ∅ := by
  simp [nnz, Finset.sum_eq_zero_iff]

/-- `nnz` is monotone with respect to entrywise inclusion. -/
theorem nnz_mono [Fintype V] {A B : Matrix V V (Finset N)} (h : ∀ i j, A i j ⊆ B i j) :
    nnz A ≤ nnz B :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.card_le_card (h i j)

/-- `nnz` is subadditive under `finMatUnion`. -/
theorem nnz_union_le [Fintype V] [DecidableEq N] (A B : Matrix V V (Finset N)) :
    nnz (finMatUnion A B) ≤ nnz A + nnz B := by
  calc
    nnz (finMatUnion A B)
      = ∑ i : V, ∑ j : V, (A i j ∪ B i j).card := rfl
    _ ≤ ∑ i : V, ∑ j : V, ((A i j).card + (B i j).card) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.card_union_le _ _
    _ = nnz A + nnz B := by
        simp [nnz, Finset.sum_add_distrib]

/-- Union `⋃ M̃` of a finite bucket set of matrices `S` (`main.tex:117`). -/
def bucketUnion [DecidableEq N] (S : Finset (Matrix V V (Finset N))) : Matrix V V (Finset N) :=
  fun i j ↦ S.biUnion (fun M ↦ M i j)

@[simp]
theorem bucketUnion_apply [DecidableEq N] (S : Finset (Matrix V V (Finset N))) (i j : V) :
    bucketUnion S i j = S.biUnion (fun M ↦ M i j) := by rfl

/-- Inserting a matrix `ΔM` into `S` unions `ΔM` into `bucketUnion S`. -/
theorem bucketUnion_insert [DecidableEq N] [DecidableEq (Matrix V V (Finset N))]
    (S : Finset (Matrix V V (Finset N))) (M : Matrix V V (Finset N)) :
    bucketUnion (insert M S) = finMatUnion M (bucketUnion S) := by
  ext i j x
  simp [bucketUnion, finMatUnion]

/-- Every member `A ∈ S` has entrywise support contained in `bucketUnion S`. -/
theorem subset_bucketUnion [DecidableEq N] {S : Finset (Matrix V V (Finset N))}
    {A : Matrix V V (Finset N)} (hA : A ∈ S) (i j : V) :
    A i j ⊆ bucketUnion S i j :=
  Finset.subset_biUnion_of_mem (fun M ↦ M i j) hA

/-- Every member `A ∈ S` satisfies `nnz A ≤ nnz (bucketUnion S)`. -/
theorem nnz_le_bucketUnion [Fintype V] [DecidableEq N] {S : Finset (Matrix V V (Finset N))}
    {A : Matrix V V (Finset N)} (hA : A ∈ S) :
    nnz A ≤ nnz (bucketUnion S) :=
  nnz_mono (subset_bucketUnion hA)

/-- Literal bucket invariant from Optimization 3 (`main.tex:117`):
`∀ A, B ∈ M̃, nnz(A) < nnz(B) → b · nnz(A) < nnz(B)`. -/
def BucketInvLit [Fintype V] (b : ℝ) (S : Finset (Matrix V V (Finset N))) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, nnz A < nnz B → b * (nnz A : ℝ) < (nnz B : ℝ)

/-- Characterization of `BucketInvLit`. -/
theorem bucketInvLit_iff [Fintype V] {b : ℝ} {S : Finset (Matrix V V (Finset N))} :
    BucketInvLit b S ↔ ∀ A ∈ S, ∀ B ∈ S, nnz A < nnz B → b * (nnz A : ℝ) < (nnz B : ℝ) := by
  rfl

/-- Strengthened bucket invariant also prohibiting distinct matrices of equal `nnz`:
`∀ A, B ∈ M̃, A ≠ B → nnz(A) ≤ nnz(B) → b · nnz(A) < nnz(B)`. -/
def BucketInvStrict [Fintype V] (b : ℝ) (S : Finset (Matrix V V (Finset N))) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → nnz A ≤ nnz B → b * (nnz A : ℝ) < (nnz B : ℝ)

/-- Characterization of `BucketInvStrict`. -/
theorem bucketInvStrict_iff [Fintype V] {b : ℝ} {S : Finset (Matrix V V (Finset N))} :
    BucketInvStrict b S ↔
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → nnz A ≤ nnz B → b * (nnz A : ℝ) < (nnz B : ℝ) := by
  rfl

/-- `BucketInvStrict` implies `BucketInvLit`. -/
theorem BucketInvStrict.to_lit [Fintype V] {b : ℝ} {S : Finset (Matrix V V (Finset N))}
    (h : BucketInvStrict b S) : BucketInvLit b S := by
  intro A hA B hB hlt
  have hne : A ≠ B := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  exact h A hA B hB hne (le_of_lt hlt)

/-- One bucket-merging step (`main.tex:118`): replace `{A, B}` in `S` with `A ∪ B`, i.e.,
`(S \ {A, B}) ∪ {A ∪ B}`. -/
def mergeStep [DecidableEq N] [DecidableEq (Matrix V V (Finset N))]
    (S : Finset (Matrix V V (Finset N))) (A B : Matrix V V (Finset N)) :
    Finset (Matrix V V (Finset N)) :=
  insert (finMatUnion A B) ((S.erase A).erase B)

/-- Merging two distinct elements of `S` strictly decreases the number of buckets `|S|`. -/
theorem mergeStep_card_lt [DecidableEq N] [DecidableEq (Matrix V V (Finset N))]
    {S : Finset (Matrix V V (Finset N))} {A B : Matrix V V (Finset N)}
    (hA : A ∈ S) (hB : B ∈ S) (hne : A ≠ B) :
    (mergeStep S A B).card < S.card := by
  have hB_in : B ∈ S.erase A := Finset.mem_erase.mpr ⟨hne.symm, hB⟩
  have hc1 : (S.erase A).card = S.card - 1 := Finset.card_erase_of_mem hA
  have hc2 : ((S.erase A).erase B).card = (S.erase A).card - 1 := Finset.card_erase_of_mem hB_in
  have hge2 : 2 ≤ S.card := by
    have hsub : ({A, B} : Finset _) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({A, B} : Finset _).card = 2 := Finset.card_pair hne
    linarith [Finset.card_le_card hsub]
  have hins : (insert (finMatUnion A B) ((S.erase A).erase B)).card ≤
      ((S.erase A).erase B).card + 1 := Finset.card_insert_le _ _
  change (insert (finMatUnion A B) ((S.erase A).erase B)).card < S.card
  omega

/-- Merging any two members `A, B ∈ S` preserves the union `⋃ S` identically (`main.tex:118`). -/
theorem bucketUnion_mergeStep [DecidableEq N] [DecidableEq (Matrix V V (Finset N))]
    {S : Finset (Matrix V V (Finset N))} {A B : Matrix V V (Finset N)}
    (hA : A ∈ S) (hB : B ∈ S) :
    bucketUnion (mergeStep S A B) = bucketUnion S := by
  ext i j x
  simp only [mergeStep, bucketUnion_apply, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨M, rfl | ⟨_, _, hM⟩, hx⟩
    · rw [finMatUnion_apply, Finset.mem_union] at hx
      rcases hx with hxA | hxB
      · exact ⟨A, hA, hxA⟩
      · exact ⟨B, hB, hxB⟩
    · exact ⟨M, hM, hx⟩
  · rintro ⟨M, hM, hx⟩
    by_cases hMB : M = B
    · subst hMB
      refine ⟨finMatUnion A M, Or.inl rfl, ?_⟩
      rw [finMatUnion_apply, Finset.mem_union]
      exact Or.inr hx
    · by_cases hMA : M = A
      · subst hMA
        refine ⟨finMatUnion M B, Or.inl rfl, ?_⟩
        rw [finMatUnion_apply, Finset.mem_union]
        exact Or.inl hx
      · exact ⟨M, Or.inr ⟨hMB, hMA, hM⟩, hx⟩

/-- Reachability by zero or more `mergeStep` reductions on a bucket set. -/
inductive MergeReach [DecidableEq N] [DecidableEq (Matrix V V (Finset N))] :
    Finset (Matrix V V (Finset N)) → Finset (Matrix V V (Finset N)) → Prop
  | refl (S : Finset (Matrix V V (Finset N))) : MergeReach S S
  | step {S S' : Finset (Matrix V V (Finset N))} {A B : Matrix V V (Finset N)}
      (hA : A ∈ S) (hB : B ∈ S) (hne : A ≠ B)
      (hrest : MergeReach (mergeStep S A B) S') :
      MergeReach S S'

/-- Any `MergeReach` sequence preserves `bucketUnion`. -/
theorem MergeReach.bucketUnion_eq [DecidableEq N] [DecidableEq (Matrix V V (Finset N))]
    {S S' : Finset (Matrix V V (Finset N))} (h : MergeReach S S') :
    bucketUnion S' = bucketUnion S := by
  induction h with
  | refl _ => rfl
  | step hA hB _ _ ih =>
    rw [ih, bucketUnion_mergeStep hA hB]

/-- Optimization 3 termination and union preservation (literal invariant, `main.tex:117-118`):
inserting `ΔM` into `S` and repeatedly merging pairs violating `BucketInvLit b` terminates at a
valid bucket set `S'` whose union equals `(⋃ S) ∪ ΔM`. -/
theorem exists_bucketMerge_lit [Fintype V] [DecidableEq N]
    [DecidableEq (Matrix V V (Finset N))] (b : ℝ)
    (S : Finset (Matrix V V (Finset N))) (dM : Matrix V V (Finset N)) :
    ∃ S', MergeReach (insert dM S) S' ∧
      BucketInvLit b S' ∧
      bucketUnion S' = finMatUnion dM (bucketUnion S) := by
  have haux : ∀ n : ℕ, ∀ T : Finset (Matrix V V (Finset N)), T.card = n →
      ∃ T', MergeReach T T' ∧ BucketInvLit b T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard
      by_cases hinv : BucketInvLit b T
      · exact ⟨T, .refl T, hinv⟩
      · simp only [BucketInvLit, not_forall, not_lt] at hinv
        obtain ⟨A, hA, B, hB, hlt, _⟩ := hinv
        have hne : A ≠ B := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
        have hclt : (mergeStep T A B).card < n := by
          rw [← hcard]
          exact mergeStep_card_lt hA hB hne
        obtain ⟨T', hreach, hT'⟩ := ih _ hclt (mergeStep T A B) rfl
        exact ⟨T', .step hA hB hne hreach, hT'⟩
  obtain ⟨S', hreach, hinv⟩ := haux (insert dM S).card (insert dM S) rfl
  refine ⟨S', hreach, hinv, ?_⟩
  rw [hreach.bucketUnion_eq, bucketUnion_insert]

/-- Optimization 3 termination and union preservation (strengthened distinct-`nnz` invariant):
inserting `ΔM` into `S` and repeatedly merging pairs violating `BucketInvStrict b` terminates at a
valid bucket set `S'` whose union equals `(⋃ S) ∪ ΔM`. -/
theorem exists_bucketMerge_strict [Fintype V] [DecidableEq N]
    [DecidableEq (Matrix V V (Finset N))] (b : ℝ)
    (S : Finset (Matrix V V (Finset N))) (dM : Matrix V V (Finset N)) :
    ∃ S', MergeReach (insert dM S) S' ∧
      BucketInvStrict b S' ∧
      bucketUnion S' = finMatUnion dM (bucketUnion S) := by
  have haux : ∀ n : ℕ, ∀ T : Finset (Matrix V V (Finset N)), T.card = n →
      ∃ T', MergeReach T T' ∧ BucketInvStrict b T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard
      by_cases hinv : BucketInvStrict b T
      · exact ⟨T, .refl T, hinv⟩
      · simp only [BucketInvStrict, not_forall, not_lt] at hinv
        obtain ⟨A, hA, B, hB, hne, _, _⟩ := hinv
        have hclt : (mergeStep T A B).card < n := by
          rw [← hcard]
          exact mergeStep_card_lt hA hB hne
        obtain ⟨T', hreach, hT'⟩ := ih _ hclt (mergeStep T A B) rfl
        exact ⟨T', .step hA hB hne hreach, hT'⟩
  obtain ⟨S', hreach, hinv⟩ := haux (insert dM S).card (insert dM S) rfl
  refine ⟨S', hreach, hinv, ?_⟩
  rw [hreach.bucketUnion_eq, bucketUnion_insert]

private theorem finset_nat_geometric_bound {b : ℝ} (hb : 1 < b) :
    ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n → (hT : T.Nonempty) →
      (∀ x ∈ T, 1 ≤ x) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → b * (x : ℝ) < (y : ℝ)) →
      b ^ (n - 1) ≤ (T.max' hT : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro T hcard hT
    exact absurd (Finset.card_pos.mpr hT) (by omega)
  | succ k ih =>
    intro T hcard hT hpos hgap
    cases k with
    | zero =>
      rw [Nat.sub_self, pow_zero]
      have h1 : 1 ≤ T.max' hT := hpos _ (Finset.max'_mem T hT)
      exact_mod_cast h1
    | succ m =>
      let mx := T.max' hT
      have hmx_mem : mx ∈ T := Finset.max'_mem T hT
      let T' := T.erase mx
      have hT'_card : T'.card = m + 1 := by
        rw [Finset.card_erase_of_mem hmx_mem, hcard]
        omega
      have hT'_ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hT'_sub : T' ⊆ T := Finset.erase_subset mx T
      have hih : b ^ m ≤ (T'.max' hT'_ne : ℝ) := by
        have := ih T' hT'_card hT'_ne (fun x hx ↦ hpos x (hT'_sub hx))
          (fun x hx y hy hxy ↦ hgap x (hT'_sub hx) y (hT'_sub hy) hxy)
        simpa using this
      let mx' := T'.max' hT'_ne
      have hmx'_mem' : mx' ∈ T' := Finset.max'_mem T' hT'_ne
      have hmx'_mem : mx' ∈ T := hT'_sub hmx'_mem'
      have hmx'_ne : mx' ≠ mx := (Finset.mem_erase.mp hmx'_mem').1
      have hmx'_le : mx' ≤ mx := Finset.le_max' T mx' hmx'_mem
      have hmx'_lt : mx' < mx := lt_of_le_of_ne hmx'_le hmx'_ne
      have hstep : b * (mx' : ℝ) < (mx : ℝ) := hgap mx' hmx'_mem mx hmx_mem hmx'_lt
      have hb0 : 0 ≤ b := by linarith
      have hmul : b * b ^ m ≤ b * (mx' : ℝ) := mul_le_mul_of_nonneg_left hih hb0
      calc
        b ^ (m + 1 + 1 - 1) = b * b ^ m := by
          simp only [Nat.add_sub_cancel]
          rw [pow_succ']
        _ ≤ b * (mx' : ℝ) := hmul
        _ ≤ (mx : ℝ) := le_of_lt hstep

/-- Logarithmic bucket count bound for `BucketInvStrict`: if `1 < b`, every bucket in `S` is
nonempty (`0 < nnz A`), and `BucketInvStrict b S` holds, then `b ^ (|S| - 1) ≤ nnz (⋃ S)`. -/
theorem bucket_card_exponential_bound [Fintype V] [DecidableEq N] {b : ℝ} (hb : 1 < b)
    {S : Finset (Matrix V V (Finset N))} (hS : S.Nonempty)
    (hpos : ∀ A ∈ S, 0 < nnz A) (hinv : BucketInvStrict b S) :
    b ^ (S.card - 1) ≤ (nnz (bucketUnion S) : ℝ) := by
  have hinj : Set.InjOn nnz (S : Set (Matrix V V (Finset N))) := by
    intro A hA B hB heq
    by_contra hne
    have hlt := hinv A hA B hB hne (le_of_eq heq)
    rw [heq] at hlt
    have hBpos : (0 : ℝ) < (nnz B : ℝ) := by exact_mod_cast hpos B hB
    nlinarith
  let T : Finset ℕ := S.image nnz
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hinj
  have hT_ne : T.Nonempty := hS.image nnz
  have hT_pos : ∀ x ∈ T, 1 ≤ x := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    exact hpos A hA
  have hT_gap : ∀ x ∈ T, ∀ y ∈ T, x < y → b * (x : ℝ) < (y : ℝ) := by
    intro x hx y hy hxy
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy
    exact hinv.to_lit A hA B hB hxy
  have hbound : b ^ (S.card - 1) ≤ (T.max' hT_ne : ℝ) :=
    finset_nat_geometric_bound hb S.card T hT_card hT_ne hT_pos hT_gap
  have hmax_le : T.max' hT_ne ≤ nnz (bucketUnion S) := by
    obtain ⟨A, hA, hAeq⟩ := Finset.mem_image.mp (Finset.max'_mem T hT_ne)
    rw [← hAeq]
    exact nnz_le_bucketUnion hA
  exact hbound.trans (by exact_mod_cast hmax_le)

/-- Distributivity of `reachMatMul` on the left over a bucketed matrix set `S`:
multiplying `⋃ S` on the right by `B` equals the union of `A · B` over `A ∈ S`. -/
theorem reachMatMul_bucketUnion_left (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (S : Finset (Matrix V V (Finset g.NT))) (B : Matrix V V (Set g.NT)) (i j : V) :
    reachMatMul g (finMatToSet (bucketUnion S)) B i j =
      ⋃ A ∈ S, reachMatMul g (finMatToSet A) B i j := by
  ext c
  simp only [mem_reachMatMul_iff, finMatToSet_apply, bucketUnion_apply, Finset.coe_biUnion,
    Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨k, a, ⟨A, hA, ha⟩, b, hb, hr⟩
    exact ⟨A, hA, k, a, ha, b, hb, hr⟩
  · rintro ⟨A, hA, k, a, ha, b, hb, hr⟩
    exact ⟨k, a, ⟨A, hA, ha⟩, b, hb, hr⟩

/-- Distributivity of `reachMatMul` on the right over a bucketed matrix set `S`:
multiplying `A` on the right by `⋃ S` equals the union of `A · B` over `B ∈ S`. -/
theorem reachMatMul_bucketUnion_right (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : Matrix V V (Set g.NT)) (S : Finset (Matrix V V (Finset g.NT))) (i j : V) :
    reachMatMul g A (finMatToSet (bucketUnion S)) i j =
      ⋃ B ∈ S, reachMatMul g A (finMatToSet B) i j := by
  ext c
  simp only [mem_reachMatMul_iff, finMatToSet_apply, bucketUnion_apply, Finset.coe_biUnion,
    Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨k, a, ha, b, ⟨B, hB, hb⟩, hr⟩
    exact ⟨B, hB, k, a, ha, b, hb, hr⟩
  · rintro ⟨B, hB, k, a, ha, b, hb, hr⟩
    exact ⟨k, a, ha, b, ⟨B, hB, hb⟩, hr⟩

/-- Non-degenerate witness for Optimization 3 showing `BucketInvStrict` holds with `b = 2` on a
2-bucket family of `Fin 2 × Fin 2` matrices with `nnz = 1` and `nnz = 3`, achieving the exact
exponential bound `2 ^ (2 - 1) = 2 ≤ 4 = nnz (bucketUnion S)`. -/
theorem optimization3_nonvacuity_witness :
    ∃ S : Finset (Matrix (Fin 2) (Fin 2) (Finset (Fin 2))),
      S.card = 2 ∧
      (∀ A ∈ S, 0 < nnz A) ∧
      BucketInvStrict (2 : ℝ) S ∧
      (2 : ℝ) ^ (S.card - 1) ≤ (nnz (bucketUnion S) : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) (Finset (Fin 2)) :=
    fun i j ↦ if i = 0 ∧ j = 0 then {0} else ∅
  let B : Matrix (Fin 2) (Fin 2) (Finset (Fin 2)) :=
    fun i j ↦ if i = 1 ∧ j = 1 then {0, 1} else if i = 0 ∧ j = 1 then {0} else ∅
  have hA_nnz : nnz A = 1 := by decide
  have hB_nnz : nnz B = 3 := by decide
  have hne : A ≠ B := by
    intro h
    have := congrArg nnz h
    omega
  let S : Finset (Matrix (Fin 2) (Fin 2) (Finset (Fin 2))) := {A, B}
  have hcard : S.card = 2 := Finset.card_pair hne
  have hpos : ∀ X ∈ S, 0 < nnz X := by
    intro X hX
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> omega
  have hinv : BucketInvStrict (2 : ℝ) S := by
    intro X hX Y hY hXY hle
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hXY
    · rw [hA_nnz, hB_nnz]; norm_num
    · rw [hB_nnz, hA_nnz] at hle; omega
    · exact absurd rfl hXY
  refine ⟨S, hcard, hpos, hinv, ?_⟩
  exact bucket_card_exponential_bound (by norm_num : (1 : ℝ) < 2)
    ⟨A, Finset.mem_insert_self A {B}⟩ hpos hinv

end Optimization3

end Papers.arxiv_2401_11029
