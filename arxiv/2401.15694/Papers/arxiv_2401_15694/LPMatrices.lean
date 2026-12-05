module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# State-Space Storage Mappings and Block Matrices for the CMDP Occupancy LP

This module formalizes the state-space dimensions, bijective storage mappings $i : \mathcal{X} \to
\{0, \dots, d_{\le n} - 1\}$, block occupancy conservation matrix $\boldsymbol{A}$, initial state
vector $\boldsymbol{b}$, and objective/constraint reward vectors $\boldsymbol{r}$ for the
occupancy linear program in Section 3.2 of `arXiv:2401.15694v1`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.numNonTerminalStates`, `Papers.arxiv_2401_15694.numTerminalStates`,
  `Papers.arxiv_2401_15694.numStates`, `Papers.arxiv_2401_15694.numLPCols`: State-space and
  state-action column dimensions $d_{<n}$, $d_n$, $d_{\le n}$, and $d = 2 d_{<n} + d_n$.
* `Papers.arxiv_2401_15694.StorageMap`, `Papers.arxiv_2401_15694.canonicalStorageMap`:
  Bijective state storage mappings sending $\mathcal{X}_{<n}$ onto $\{0, \dots, d_{<n} - 1\}$.
* `Papers.arxiv_2401_15694.lpTransitionMatrix`,
  `Papers.arxiv_2401_15694.lpConservationMatrix`, `Papers.arxiv_2401_15694.lpInitialVec`,
  `Papers.arxiv_2401_15694.lpRewardVec`, `Papers.arxiv_2401_15694.lpRewardVecLiteral`,
  `Papers.arxiv_2401_15694.stateRowOccupancy`: Predictive transition matrices, conservation matrix
  $\boldsymbol{A}$, initial vector $\boldsymbol{b}$, and repaired vs. literal LP reward vectors.
* `Papers.arxiv_2401_15694.lpConservationMatrix_mulVec_apply`,
  `Papers.arxiv_2401_15694.dotProduct_lpRewardVec`,
  `Papers.arxiv_2401_15694.lpRewardVecLiteral_eq_lpRewardVec_of_terminal_zero`: Row-wise matrix
  action, dot-product expansion, and agreement of the literal formula when terminal rewards vanish.

## Source correspondence

* Section 3.2 (`CMDP_for_RA_binary_arxiv.tex`, lines 508–530): `numNonTerminalStates`,
  `numTerminalStates`, `numStates`, `numLPCols`, `StorageMap`, `canonicalStorageMap`,
  `lpTransitionMatrix`, `lpConservationMatrix`, `lpInitialVec`, `lpRewardVec`,
  `lpRewardVecLiteral`.

## Formalization Notes

* In Section 3.2 (line 521 of `arXiv:2401.15694v1`), the literal LP reward vector formula sums
  $\mathbb{I}(j = i(\boldsymbol{x}))$ over all $\boldsymbol{x} \in \mathcal{X}$ rather than
  $\boldsymbol{x} \in \mathcal{X}_{<n}$, causing terminal state indices $i(\boldsymbol{x}) \ge
  d_{<n}$ to collide with block-2 and block-3 columns $i(\boldsymbol{x}') + d_{<n}$.
  `lpRewardVecLiteral_eq_lpRewardVec_of_terminal_zero` establishes exact agreement when
  $r(\boldsymbol{x}, p) = 0$ on $\mathcal{X}_n$; a genuine-carrier counterexample is proved in
  `Papers.arxiv_2401_15694.lpRewardVecLiteral_not_optimal_counterexample`.
-/

public section

namespace Papers.arxiv_2401_15694

open scoped Matrix

/-! ### 1. State-Space Dimensions and Storage Mappings -/

/-- The initial state $\boldsymbol{X}_0$ belongs to $\mathcal{X}$ for every horizon $n$. -/
theorem initialCounts_mem_stateSpace (n : ℕ) : initialCounts ∈ stateSpace n := by
  rw [mem_stateSpace]; simp

/-- Number of non-terminal states $d_{<n} = |\mathcal{X}_{<n}|$. -/
def numNonTerminalStates (n : ℕ) : ℕ := (nonTerminalStateSpace n).card

theorem numNonTerminalStates_def (n : ℕ) :
    numNonTerminalStates n = (nonTerminalStateSpace n).card := by rfl

/-- Number of terminal states $d_n = |\mathcal{X}_n|$. -/
def numTerminalStates (n : ℕ) : ℕ := (stateSpaceAt n).card

theorem numTerminalStates_def (n : ℕ) : numTerminalStates n = (stateSpaceAt n).card := by rfl

/-- Total number of states $d_{\le n} = |\mathcal{X}|$ up to horizon $n$. -/
def numStates (n : ℕ) : ℕ := (stateSpace n).card

theorem numStates_def (n : ℕ) : numStates n = (stateSpace n).card := by rfl

/-- Number of state-action columns $d = 2 d_{<n} + d_n$ in the occupancy LP. -/
def numLPCols (n : ℕ) : ℕ := 2 * numNonTerminalStates n + numTerminalStates n

theorem numLPCols_def (n : ℕ) :
    numLPCols n = 2 * numNonTerminalStates n + numTerminalStates n := by rfl

/-- Total states decompose into non-terminal plus terminal states: $d_{\le n} = d_{<n} + d_n$. -/
theorem numStates_eq_add (n : ℕ) :
    numStates n = numNonTerminalStates n + numTerminalStates n := by
  rw [numStates_def, numNonTerminalStates_def, numTerminalStates_def, stateSpace_eq_union]
  exact Finset.card_union_of_disjoint (disjoint_nonTerminalStateSpace_stateSpaceAt n)

/-- State-action column count satisfies $d = d_{<n} + d_{\le n}$. -/
theorem numLPCols_eq_add (n : ℕ) :
    numLPCols n = numNonTerminalStates n + numStates n := by
  have := numLPCols_def n; have := numStates_eq_add n; omega

/-- Every state in $\mathcal{X}$ belongs to $\mathcal{X}_{t}$ at epoch $t = n_{\mathrm{C}} +
n_{\mathrm{D}}$. -/
theorem mem_stateSpaceAt_totalAllocations {n : ℕ} {x : ArmCounts} (hx : x ∈ stateSpace n) :
    x ∈ stateSpaceAt x.totalAllocations := by
  rw [mem_stateSpace] at hx; rw [mem_stateSpaceAt, ArmCounts.totalAllocations_def]
  exact ⟨hx.1, hx.2.1, rfl⟩

/-- Non-terminal states $\mathcal{X}_{<n}$ belong to $\mathcal{X}$. -/
theorem mem_stateSpace_of_mem_nonTerminalStateSpace {n : ℕ} {x : ArmCounts}
    (hx : x ∈ nonTerminalStateSpace n) : x ∈ stateSpace n := by
  rw [stateSpace_eq_union]; exact Finset.mem_union_left _ hx

/-- Terminal states $\mathcal{X}_n$ belong to $\mathcal{X}$. -/
theorem mem_stateSpace_of_mem_stateSpaceAt {n : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt n) : x ∈ stateSpace n := by
  rw [stateSpace_eq_union]; exact Finset.mem_union_right _ hx

/-- Storage mapping $i : \mathcal{X} \xrightarrow{\sim} \{0, \dots, d_{\le n} - 1\}$ placing all
non-terminal states $\mathcal{X}_{<n}$ in the initial segment $\{0, \dots, d_{<n} - 1\}$. -/
structure StorageMap (n : ℕ) where
  /-- Bijection between $\mathcal{X}$ and `Fin (numStates n)`. -/
  toEquiv : {x : ArmCounts // x ∈ stateSpace n} ≃ Fin (numStates n)
  /-- Non-terminal states map onto indices strictly below `numNonTerminalStates n`. -/
  mem_nonTerminal_iff :
    ∀ (x : ArmCounts) (hx : x ∈ stateSpace n),
      (toEquiv ⟨x, hx⟩).val < numNonTerminalStates n ↔ x ∈ nonTerminalStateSpace n

/-- State in $\mathcal{X}$ corresponding to row index `r : Fin (numStates n)`. -/
def StorageMap.stateOf {n : ℕ} (idx : StorageMap n) (r : Fin (numStates n)) : ArmCounts :=
  (idx.toEquiv.symm r).1

theorem StorageMap.stateOf_def {n : ℕ} (idx : StorageMap n) (r : Fin (numStates n)) :
    idx.stateOf r = (idx.toEquiv.symm r).1 := by rfl

/-- Every decoded state `idx.stateOf r` belongs to `stateSpace n`. -/
theorem StorageMap.stateOf_mem {n : ℕ} (idx : StorageMap n) (r : Fin (numStates n)) :
    idx.stateOf r ∈ stateSpace n := (idx.toEquiv.symm r).2

@[simp]
theorem StorageMap.stateOf_toEquiv {n : ℕ} (idx : StorageMap n)
    (x : {x : ArmCounts // x ∈ stateSpace n}) : idx.stateOf (idx.toEquiv x) = x.1 := by
  simp [StorageMap.stateOf_def]

@[simp]
theorem StorageMap.toEquiv_stateOf {n : ℕ} (idx : StorageMap n)
    (r : Fin (numStates n)) : idx.toEquiv ⟨idx.stateOf r, idx.stateOf_mem r⟩ = r := by
  have h : (⟨idx.stateOf r, idx.stateOf_mem r⟩ : {x // x ∈ stateSpace n}) =
      idx.toEquiv.symm r := Subtype.ext (StorageMap.stateOf_def idx r)
  rw [h, Equiv.apply_symm_apply]

/-- Row-to-state decoding `idx.stateOf` is injective. -/
theorem StorageMap.stateOf_injective {n : ℕ} (idx : StorageMap n) :
    Function.Injective idx.stateOf := fun r₁ r₂ h ↦ by
  simpa using congrArg idx.toEquiv
    (Subtype.ext h : (⟨idx.stateOf r₁, idx.stateOf_mem r₁⟩ : {x // x ∈ stateSpace n}) =
      ⟨idx.stateOf r₂, idx.stateOf_mem r₂⟩)

/-- A state in $\mathcal{X}$ is terminal ($\in \mathcal{X}_n$) if and only if its storage index
satisfies $d_{<n} \le i(\boldsymbol{x})$. -/
theorem StorageMap.mem_stateSpaceAt_iff {n : ℕ} (idx : StorageMap n)
    (x : ArmCounts) (hx : x ∈ stateSpace n) :
    numNonTerminalStates n ≤ (idx.toEquiv ⟨x, hx⟩).val ↔ x ∈ stateSpaceAt n := by
  rw [← not_lt, idx.mem_nonTerminal_iff x hx]
  have hdisj := Finset.disjoint_left.mp (disjoint_nonTerminalStateSpace_stateSpaceAt n)
  rw [stateSpace_eq_union, Finset.mem_union] at hx
  exact ⟨fun hnot ↦ hx.resolve_left hnot, fun hterm hnt ↦ hdisj hnt hterm⟩

theorem StorageMap.stateOf_mem_nonTerminal_iff {n : ℕ} (idx : StorageMap n)
    (r : Fin (numStates n)) :
    idx.stateOf r ∈ nonTerminalStateSpace n ↔ r.val < numNonTerminalStates n := by
  simpa using (idx.mem_nonTerminal_iff (idx.stateOf r) (idx.stateOf_mem r)).symm

theorem StorageMap.stateOf_mem_stateSpaceAt_iff {n : ℕ} (idx : StorageMap n)
    (r : Fin (numStates n)) :
    idx.stateOf r ∈ stateSpaceAt n ↔ numNonTerminalStates n ≤ r.val := by
  simpa using (idx.mem_stateSpaceAt_iff (idx.stateOf r) (idx.stateOf_mem r)).symm

/-- Canonical storage mapping gluing `Finset.equivFin` on $\mathcal{X}_{<n}$ and $\mathcal{X}_n$
via `finSumFinEquiv`. -/
noncomputable def canonicalStorageMap (n : ℕ) : StorageMap n := by
  classical
  let splitEquiv : {x : ArmCounts // x ∈ stateSpace n} ≃
      {x : ArmCounts // x ∈ nonTerminalStateSpace n} ⊕
      {x : ArmCounts // x ∈ stateSpaceAt n} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hnt : x ∈ nonTerminalStateSpace n then Sum.inl ⟨x, hnt⟩
        else Sum.inr ⟨x, by
          rw [stateSpace_eq_union, Finset.mem_union] at hx; exact hx.resolve_left hnt⟩
      invFun := Sum.elim
        (fun ⟨x, hx⟩ ↦ ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩)
        (fun ⟨x, hx⟩ ↦ ⟨x, mem_stateSpace_of_mem_stateSpaceAt hx⟩)
      left_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [Finset.disjoint_right.mp (disjoint_nonTerminalStateSpace_stateSpaceAt n) hx] }
  let e1 := (nonTerminalStateSpace n).equivFin
  let e2 := (stateSpaceAt n).equivFin
  refine { toEquiv := splitEquiv.trans ((Equiv.sumCongr e1 e2).trans
             (finSumFinEquiv.trans (finCongr (numStates_eq_add n).symm)))
           mem_nonTerminal_iff := fun x hx ↦ ?_ }
  by_cases hnt : x ∈ nonTerminalStateSpace n
  · simp only [splitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hnt, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, iff_true]
    exact (e1 ⟨x, hnt⟩).isLt
  · simp only [splitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hnt, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, iff_false, not_lt]
    exact Nat.le_add_right _ _

/-! ### 2. Block LP Matrices, Reward Vectors, and Row/Dot-Product Identities -/

/-- Block-1 column index $i(\boldsymbol{x}) \in \{0, \dots, d - 1\}$ for state row `r`. -/
def lpColP (n : ℕ) (r : Fin (numStates n)) : Fin (numLPCols n) :=
  ⟨r.val, by have := r.isLt; have := numLPCols_eq_add n; omega⟩

theorem lpColP_def (n : ℕ) (r : Fin (numStates n)) :
    lpColP n r = ⟨r.val, by have := r.isLt; have := numLPCols_eq_add n; omega⟩ := by rfl

@[simp] theorem val_lpColP (n : ℕ) (r : Fin (numStates n)) : (lpColP n r).val = r.val := by rfl

/-- Block-1 column indexing `lpColP n` is injective. -/
theorem lpColP_injective (n : ℕ) : Function.Injective (lpColP n) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val h)

/-- Shifted column index $i(\boldsymbol{x}) + d_{<n}$ for state row `r`. -/
def lpColD (n : ℕ) (r : Fin (numStates n)) : Fin (numLPCols n) :=
  ⟨r.val + numNonTerminalStates n, by have := r.isLt; have := numLPCols_eq_add n; omega⟩

theorem lpColD_def (n : ℕ) (r : Fin (numStates n)) :
    lpColD n r =
      ⟨r.val + numNonTerminalStates n, by have := r.isLt; have := numLPCols_eq_add n; omega⟩ := by
  rfl

@[simp]
theorem val_lpColD (n : ℕ) (r : Fin (numStates n)) :
    (lpColD n r).val = r.val + numNonTerminalStates n := by rfl

/-- Shifted column indexing `lpColD n` is injective. -/
theorem lpColD_injective (n : ℕ) : Function.Injective (lpColD n) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- For any non-terminal index `r₁` and any row `r₂`, `lpColP n r₁ ≠ lpColD n r₂`. -/
theorem lpColP_ne_lpColD {n : ℕ} {r₁ : Fin (numStates n)}
    (hr₁ : r₁.val < numNonTerminalStates n) (r₂ : Fin (numStates n)) :
    lpColP n r₁ ≠ lpColD n r₂ := fun h ↦ by
  have := congrArg Fin.val h
  simp only [val_lpColP, val_lpColD] at this
  omega

/-- Lift a non-terminal state index `j : Fin (numNonTerminalStates n)` to `Fin (numStates n)`. -/
def nonTerminalToStateFin (n : ℕ) (j : Fin (numNonTerminalStates n)) : Fin (numStates n) :=
  ⟨j.val, by have := j.isLt; have := numStates_eq_add n; omega⟩

@[simp]
theorem val_nonTerminalToStateFin (n : ℕ) (j : Fin (numNonTerminalStates n)) :
    (nonTerminalToStateFin n j).val = j.val := by rfl

/-- One-step predictive transition matrix $\boldsymbol{P}_\delta \in \mathbb{R}^{d_{\le n} \times
d_{<n}}$ ($\boldsymbol{P}_{\mathrm{C}}$ for $\delta = p$, $\boldsymbol{P}_{\mathrm{D}}$ for
$\delta = 1 - p$). -/
noncomputable def lpTransitionMatrix (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ) (δ : ℝ) :
    Matrix (Fin (numStates n)) (Fin (numNonTerminalStates n)) ℝ :=
  Matrix.of fun r j ↦
    marginalPredictiveTransition q (idx.stateOf r) (idx.stateOf (nonTerminalToStateFin n j)) δ

theorem lpTransitionMatrix_def (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ) (δ : ℝ) :
    lpTransitionMatrix n idx q δ = Matrix.of fun r j ↦
      marginalPredictiveTransition q (idx.stateOf r)
        (idx.stateOf (nonTerminalToStateFin n j)) δ := by rfl

@[simp]
theorem lpTransitionMatrix_apply (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (δ : ℝ) (r : Fin (numStates n)) (j : Fin (numNonTerminalStates n)) :
    lpTransitionMatrix n idx q δ r j =
      marginalPredictiveTransition q (idx.stateOf r)
        (idx.stateOf (nonTerminalToStateFin n j)) δ := by rfl

/-- Block occupancy conservation matrix $\boldsymbol{A} \in \mathbb{R}^{d_{\le n} \times d}$. -/
noncomputable def lpConservationMatrix (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (p : ℝ) : Matrix (Fin (numStates n)) (Fin (numLPCols n)) ℝ :=
  Matrix.of fun r j ↦
    if h1 : j.val < numNonTerminalStates n then
      (if r.val = j.val then (1 : ℝ) else 0) - lpTransitionMatrix n idx q p r ⟨j.val, h1⟩
    else if h2 : j.val < 2 * numNonTerminalStates n then
      (if r.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0) -
        lpTransitionMatrix n idx q (1 - p) r ⟨j.val - numNonTerminalStates n, by omega⟩
    else if r.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0

theorem lpConservationMatrix_def (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ) (p : ℝ) :
    lpConservationMatrix n idx q p = Matrix.of fun r j ↦
      if h1 : j.val < numNonTerminalStates n then
        (if r.val = j.val then (1 : ℝ) else 0) - lpTransitionMatrix n idx q p r ⟨j.val, h1⟩
      else if h2 : j.val < 2 * numNonTerminalStates n then
        (if r.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0) -
          lpTransitionMatrix n idx q (1 - p) r ⟨j.val - numNonTerminalStates n, by omega⟩
      else if r.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0 := by rfl

@[simp]
theorem lpConservationMatrix_apply (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (p : ℝ) (r : Fin (numStates n)) (j : Fin (numLPCols n)) :
    lpConservationMatrix n idx q p r j =
      if h1 : j.val < numNonTerminalStates n then
        (if r.val = j.val then (1 : ℝ) else 0) - lpTransitionMatrix n idx q p r ⟨j.val, h1⟩
      else if h2 : j.val < 2 * numNonTerminalStates n then
        (if r.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0) -
          lpTransitionMatrix n idx q (1 - p) r ⟨j.val - numNonTerminalStates n, by omega⟩
      else if r.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0 := by rfl

/-- Initial state distribution vector $\boldsymbol{b} \in \mathbb{R}^{d_{\le n}}$ with
$b_r = \mathbb{I}(r = i(\boldsymbol{X}_0))$. -/
def lpInitialVec (n : ℕ) (idx : StorageMap n) (r : Fin (numStates n)) : ℝ :=
  if idx.stateOf r = initialCounts then 1 else 0

theorem lpInitialVec_def (n : ℕ) (idx : StorageMap n) :
    lpInitialVec n idx = fun r ↦ if idx.stateOf r = initialCounts then 1 else 0 := by rfl

@[simp]
theorem lpInitialVec_apply (n : ℕ) (idx : StorageMap n) (r : Fin (numStates n)) :
    lpInitialVec n idx r = if idx.stateOf r = initialCounts then 1 else 0 := by rfl

/-- Every entry of the initial distribution vector `lpInitialVec` is nonnegative. -/
theorem lpInitialVec_nonneg (n : ℕ) (idx : StorageMap n) (r : Fin (numStates n)) :
    0 ≤ lpInitialVec n idx r := by rw [lpInitialVec_apply]; split_ifs <;> norm_num

/-- Repaired LP reward vector $\boldsymbol{r} \in \mathbb{R}^d$ restricting the action-$p$
indicator sum to non-terminal states $\mathcal{X}_{<n}$. -/
noncomputable def lpRewardVec (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) (j : Fin (numLPCols n)) : ℝ :=
  (∑ x : {x // x ∈ stateSpace n},
    if x.1 ∈ nonTerminalStateSpace n ∧ j.val = (idx.toEquiv x).val then r x.1 p else 0) +
  (∑ x : {x // x ∈ stateSpace n},
    if j.val = (idx.toEquiv x).val + numNonTerminalStates n then r x.1 (1 - p) else 0)

theorem lpRewardVec_def (n : ℕ) (idx : StorageMap n) (p : ℝ) (r : ArmCounts → ℝ → ℝ) :
    lpRewardVec n idx p r = fun j ↦
      (∑ x : {x // x ∈ stateSpace n},
        if x.1 ∈ nonTerminalStateSpace n ∧ j.val = (idx.toEquiv x).val then r x.1 p else 0) +
      (∑ x : {x // x ∈ stateSpace n},
        if j.val = (idx.toEquiv x).val + numNonTerminalStates n then r x.1 (1 - p) else 0) := by
  rfl

@[simp]
theorem lpRewardVec_apply (n : ℕ) (idx : StorageMap n) (p : ℝ) (r : ArmCounts → ℝ → ℝ)
    (j : Fin (numLPCols n)) :
    lpRewardVec n idx p r j =
      (∑ x : {x // x ∈ stateSpace n},
        if x.1 ∈ nonTerminalStateSpace n ∧ j.val = (idx.toEquiv x).val then r x.1 p else 0) +
      (∑ x : {x // x ∈ stateSpace n},
        if j.val = (idx.toEquiv x).val + numNonTerminalStates n then r x.1 (1 - p) else 0) := by
  rfl

/-- Literal LP reward vector from the source text, summing both indicators over $\mathcal{X}$. -/
noncomputable def lpRewardVecLiteral (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) (j : Fin (numLPCols n)) : ℝ :=
  ∑ x : {x // x ∈ stateSpace n},
    ((if j.val = (idx.toEquiv x).val then r x.1 p else 0) +
     (if j.val = (idx.toEquiv x).val + numNonTerminalStates n then r x.1 (1 - p) else 0))

theorem lpRewardVecLiteral_def (n : ℕ) (idx : StorageMap n) (p : ℝ) (r : ArmCounts → ℝ → ℝ) :
    lpRewardVecLiteral n idx p r = fun j ↦
      ∑ x : {x // x ∈ stateSpace n},
        ((if j.val = (idx.toEquiv x).val then r x.1 p else 0) +
         (if j.val = (idx.toEquiv x).val + numNonTerminalStates n then
           r x.1 (1 - p) else 0)) := by rfl

@[simp]
theorem lpRewardVecLiteral_apply (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) (j : Fin (numLPCols n)) :
    lpRewardVecLiteral n idx p r j =
      ∑ x : {x // x ∈ stateSpace n},
        ((if j.val = (idx.toEquiv x).val then r x.1 p else 0) +
         (if j.val = (idx.toEquiv x).val + numNonTerminalStates n then
           r x.1 (1 - p) else 0)) := by rfl

/-- When $r(\boldsymbol{x}, p) = 0$ on all $\boldsymbol{x} \in \mathcal{X}_n$,
`lpRewardVecLiteral` equals `lpRewardVec`. -/
theorem lpRewardVecLiteral_eq_lpRewardVec_of_terminal_zero (n : ℕ) (idx : StorageMap n) (p : ℝ)
    {r : ArmCounts → ℝ → ℝ} (hterm : ∀ x ∈ stateSpaceAt n, r x p = 0) :
    lpRewardVecLiteral n idx p r = lpRewardVec n idx p r := by
  ext j; rw [lpRewardVecLiteral_apply, lpRewardVec_apply, Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases hnt : x.1 ∈ nonTerminalStateSpace n
  · simp [hnt]
  · have hx : x.1 ∈ nonTerminalStateSpace n ∪ stateSpaceAt n := stateSpace_eq_union n ▸ x.2
    have hrx : r x.1 p = 0 := hterm x.1 ((Finset.mem_union.mp hx).resolve_left hnt)
    simp [hnt, hrx]

/-- Decomposition of sums over `Fin (numLPCols n)` into block-1 (`lpColP`) and shifted
(`lpColD`) columns. -/
theorem sum_fin_numLPCols (n : ℕ) (f : Fin (numLPCols n) → ℝ) :
    ∑ j : Fin (numLPCols n), f j =
      (∑ k : Fin (numNonTerminalStates n), f (lpColP n (nonTerminalToStateFin n k))) +
      (∑ r : Fin (numStates n), f (lpColD n r)) := by
  let e := finSumFinEquiv.trans (finCongr (numLPCols_eq_add n).symm)
  rw [← e.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ?_) (Finset.sum_congr rfl fun _ _ ↦ ?_)
  · congr 1
  · congr 1; ext; simp [e]; omega

/-- Decompose a sum over `stateSpace n` by epoch $t \le n$. -/
theorem sum_stateSpace (n : ℕ) (F : ArmCounts → ℝ) :
    ∑ x ∈ stateSpace n, F x = ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, F x := by
  rw [stateSpace_def, Finset.sum_biUnion (fun _ _ _ _ h ↦ disjoint_stateSpaceAt h)]

/-- Decompose a sum over `nonTerminalStateSpace n` by epoch $t < n$. -/
theorem sum_nonTerminalStateSpace (n : ℕ) (F : ArmCounts → ℝ) :
    ∑ x ∈ nonTerminalStateSpace n, F x = ∑ t ∈ Finset.range n, ∑ x ∈ stateSpaceAt t, F x := by
  rw [nonTerminalStateSpace_def, Finset.sum_biUnion (fun _ _ _ _ h ↦ disjoint_stateSpaceAt h)]

/-- Reindex a sum over storage rows `r : Fin (numStates n)` to `stateSpace n`. -/
theorem sum_stateOf (n : ℕ) (idx : StorageMap n) (F : ArmCounts → ℝ) :
    ∑ r : Fin (numStates n), F (idx.stateOf r) = ∑ x ∈ stateSpace n, F x := by
  rw [← idx.toEquiv.sum_comp]; simp only [StorageMap.stateOf_toEquiv]
  exact Finset.sum_coe_sort (stateSpace n) F

/-- Reindex a sum over non-terminal storage indices `k : Fin (numNonTerminalStates n)` to
`nonTerminalStateSpace n`. -/
theorem sum_nonTerminalToStateFin (n : ℕ) (idx : StorageMap n) (F : ArmCounts → ℝ) :
    ∑ k : Fin (numNonTerminalStates n), F (idx.stateOf (nonTerminalToStateFin n k)) =
      ∑ x ∈ nonTerminalStateSpace n, F x := by
  refine Finset.sum_bij (fun (k : Fin (numNonTerminalStates n)) _ ↦
    idx.stateOf (nonTerminalToStateFin n k)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _; exact (idx.stateOf_mem_nonTerminal_iff _).mpr k.isLt
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val (idx.stateOf_injective h))
  · intro x hx; have hxs := mem_stateSpace_of_mem_nonTerminalStateSpace hx
    let r := idx.toEquiv ⟨x, hxs⟩
    have hr : r.val < numNonTerminalStates n := (idx.mem_nonTerminal_iff x hxs).mpr hx
    refine ⟨⟨r.val, hr⟩, Finset.mem_univ _, ?_⟩
    rw [show nonTerminalToStateFin n ⟨r.val, hr⟩ = r from Fin.ext rfl]; simp [r]

/-- Total occupancy assigned to state row `r` by an LP vector `μ`. -/
def stateRowOccupancy (n : ℕ) (μ : Fin (numLPCols n) → ℝ) (r : Fin (numStates n)) : ℝ :=
  if r.val < numNonTerminalStates n then μ (lpColP n r) + μ (lpColD n r) else μ (lpColD n r)

theorem stateRowOccupancy_def (n : ℕ) (μ : Fin (numLPCols n) → ℝ) (r : Fin (numStates n)) :
    stateRowOccupancy n μ r =
      if r.val < numNonTerminalStates n then μ (lpColP n r) + μ (lpColD n r)
      else μ (lpColD n r) := by rfl

/-- Explicit row formula for `(lpConservationMatrix n idx q p *ᵥ μ) r`. -/
theorem lpConservationMatrix_mulVec_apply (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (p : ℝ) (μ : Fin (numLPCols n) → ℝ) (r : Fin (numStates n)) :
    (lpConservationMatrix n idx q p *ᵥ μ) r =
      stateRowOccupancy n μ r -
        ∑ k : Fin (numNonTerminalStates n),
          (lpTransitionMatrix n idx q p r k * μ (lpColP n (nonTerminalToStateFin n k)) +
           lpTransitionMatrix n idx q (1 - p) r k * μ (lpColD n (nonTerminalToStateFin n k))) := by
  rw [Matrix.mulVec, dotProduct, sum_fin_numLPCols]
  have hB1 : ∑ k : Fin (numNonTerminalStates n),
      lpConservationMatrix n idx q p r (lpColP n (nonTerminalToStateFin n k)) *
        μ (lpColP n (nonTerminalToStateFin n k)) =
      (if r.val < numNonTerminalStates n then μ (lpColP n r) else 0) -
        ∑ k : Fin (numNonTerminalStates n),
          lpTransitionMatrix n idx q p r k * μ (lpColP n (nonTerminalToStateFin n k)) := by
    have hcongr : ∀ k : Fin (numNonTerminalStates n),
        lpConservationMatrix n idx q p r (lpColP n (nonTerminalToStateFin n k)) *
          μ (lpColP n (nonTerminalToStateFin n k)) =
        (if r.val = k.val then μ (lpColP n r) else 0) -
          lpTransitionMatrix n idx q p r k * μ (lpColP n (nonTerminalToStateFin n k)) := by
      intro k; rw [lpConservationMatrix_apply]
      simp only [val_lpColP, val_nonTerminalToStateFin, k.isLt, ↓reduceDIte, sub_mul]; congr 1
      split_ifs with hrk
      · rw [one_mul]; congr 2; ext; exact hrk.symm
      · ring
    simp_rw [hcongr, Finset.sum_sub_distrib]; congr 1
    by_cases hr : r.val < numNonTerminalStates n
    · simp only [hr, ↓reduceIte]
      have h1 : ∀ k : Fin (numNonTerminalStates n),
          (if r.val = k.val then μ (lpColP n r) else 0) =
            if k = ⟨r.val, hr⟩ then μ (lpColP n r) else 0 := fun k ↦ by
        simp [show (r.val = k.val) ↔ (k = ⟨r.val, hr⟩) from
          ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩]
      simp_rw [h1]; simp
    · simp only [hr, ↓reduceIte]; refine Finset.sum_eq_zero (fun k _ ↦ ?_)
      simp [show r.val ≠ k.val by have := k.isLt; omega]
  have hB23 : ∑ s : Fin (numStates n),
      lpConservationMatrix n idx q p r (lpColD n s) * μ (lpColD n s) =
      μ (lpColD n r) -
        ∑ k : Fin (numNonTerminalStates n),
          lpTransitionMatrix n idx q (1 - p) r k * μ (lpColD n (nonTerminalToStateFin n k)) := by
    let g : Fin (numStates n) → ℝ := fun s ↦
      if hs : s.val < numNonTerminalStates n then
        marginalPredictiveTransition q (idx.stateOf r)
          (idx.stateOf (nonTerminalToStateFin n ⟨s.val, hs⟩)) (1 - p) * μ (lpColD n s)
      else 0
    have hsplit : ∀ s : Fin (numStates n),
        lpConservationMatrix n idx q p r (lpColD n s) * μ (lpColD n s) =
          (if r = s then μ (lpColD n r) else 0) - g s := by
      intro s; rw [lpConservationMatrix_apply]
      have hnot1 : ¬ s.val + numNonTerminalStates n < numNonTerminalStates n := by omega
      simp only [val_lpColD, hnot1, ↓reduceDIte, Nat.add_sub_cancel, Fin.ext_iff.symm,
        lpTransitionMatrix_apply]
      by_cases hs : s.val < numNonTerminalStates n
      · have h2 : s.val + numNonTerminalStates n < 2 * numNonTerminalStates n := by omega
        simp only [g, h2, hs, ↓reduceDIte, sub_mul]; by_cases hrs : r = s <;> simp [hrs]
      · have hnot2 : ¬ s.val + numNonTerminalStates n < 2 * numNonTerminalStates n := by omega
        simp only [g, hnot2, hs, ↓reduceDIte, sub_zero]; by_cases hrs : r = s <;> simp [hrs]
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    let emb : Fin (numNonTerminalStates n) ↪ Fin (numStates n) :=
      ⟨nonTerminalToStateFin n, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : ∑ s : Fin (numStates n), g s = ∑ s ∈ Finset.univ.map emb, g s := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) (fun s _ hsnot ↦ ?_)
      have hsge : ¬ s.val < numNonTerminalStates n := fun hslt ↦
        hsnot (Finset.mem_map.mpr ⟨⟨s.val, hslt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [g, hsge]
    rw [hsub, Finset.sum_map]; refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hemb : emb k = nonTerminalToStateFin n k := rfl
    simp only [g, hemb, val_nonTerminalToStateFin, k.isLt, ↓reduceDIte, lpTransitionMatrix_apply]
  rw [hB1, hB23, stateRowOccupancy_def, Finset.sum_add_distrib]; split_ifs <;> ring

/-- Explicit dot-product formula for `μ ⬝ᵥ lpRewardVec n idx p r`. -/
theorem dotProduct_lpRewardVec (n : ℕ) (idx : StorageMap n) (p : ℝ) (r : ArmCounts → ℝ → ℝ)
    (μ : Fin (numLPCols n) → ℝ) :
    μ ⬝ᵥ lpRewardVec n idx p r =
      (∑ x : {x // x ∈ stateSpace n},
        if x.1 ∈ nonTerminalStateSpace n then μ (lpColP n (idx.toEquiv x)) * r x.1 p else 0) +
      (∑ x : {x // x ∈ stateSpace n}, μ (lpColD n (idx.toEquiv x)) * r x.1 (1 - p)) := by
  rw [dotProduct]; simp_rw [lpRewardVec_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    by_cases hnt : x.1 ∈ nonTerminalStateSpace n
    · simp only [hnt, true_and, ↓reduceIte]
      have h1 : ∀ j : Fin (numLPCols n),
          μ j * (if j.val = (idx.toEquiv x).val then r x.1 p else 0) =
            if j = lpColP n (idx.toEquiv x) then μ j * r x.1 p else 0 := fun j ↦ by
        have heq : (j.val = (idx.toEquiv x).val) ↔ (j = lpColP n (idx.toEquiv x)) :=
          ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        by_cases hj : j = lpColP n (idx.toEquiv x) <;> simp [heq, hj]
      simp_rw [h1]; simp
    · simp [hnt]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have h1 : ∀ j : Fin (numLPCols n),
        μ j * (if j.val = (idx.toEquiv x).val + numNonTerminalStates n then
            r x.1 (1 - p) else 0) =
          if j = lpColD n (idx.toEquiv x) then μ j * r x.1 (1 - p) else 0 := fun j ↦ by
      have heq : (j.val = (idx.toEquiv x).val + numNonTerminalStates n) ↔
          (j = lpColD n (idx.toEquiv x)) :=
        ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      by_cases hj : j = lpColD n (idx.toEquiv x) <;> simp [heq, hj]
    simp_rw [h1]; simp

end Papers.arxiv_2401_15694
