module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.RealRAM

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `O(d^3)` Gauss-Jordan Linear Algebra in `RealRAM`

Implements reduced row echelon form (`rRREF`) and three verified `O(d^3)` linear-algebra
subroutines in `RealRAM`:

## Main definitions

- `rRREF`: exact Gauss-Jordan elimination over `ℝ` in `O(m n^2)` real-RAM steps.
- `rSolveSquare`: exact solver for full-rank `d × d` linear systems in `O(d^3)` steps.
- `rLineOfSystem`: exact parametric line solver for full-rank `(d - 1) × d` linear systems.
- `rHyperplaneOfPoints`: exact unit-normal `HyperplaneRep d` computation from `d` affinely
  independent points in `O(d^3)` steps.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### `O(d^3)` Exact Gauss-Jordan Elimination in `RealRAM` -/

/-- Solution predicate for a linear system `M x = b`. -/
public def LinearSolves {m n : ℕ} (M : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ r : Fin m, ∑ j : Fin n, M r j * x j = b r

public theorem linearSolves_iff {m n : ℕ} {M : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    LinearSolves M b x ↔ ∀ r : Fin m, ∑ j : Fin n, M r j * x j = b r :=
  Iff.rfl

/-- Linear independence of the rows of `M : Fin m → Fin n → ℝ`. -/
public def RowsLinearIndependent {m n : ℕ} (M : Fin m → Fin n → ℝ) : Prop :=
  ∀ c : Fin m → ℝ, (∀ j : Fin n, ∑ r : Fin m, c r * M r j = 0) → c = 0

public theorem rowsLinearIndependent_iff {m n : ℕ} {M : Fin m → Fin n → ℝ} :
    RowsLinearIndependent M ↔
      ∀ c : Fin m → ℝ, (∀ j : Fin n, ∑ r : Fin m, c r * M r j = 0) → c = 0 :=
  Iff.rfl

/-- State carried by `rRREF`: reduced matrix `M`, transformed RHS `b`, and list of pivot columns
`(pivRow, pivCol)` with `pivRow = 0, 1, ..., rank - 1`. -/
public structure RREFState (m n : ℕ) : Type where
  /-- Current row-reduced `m × n` coefficient matrix. -/
  mat : Fin m → Fin n → ℝ
  /-- Current transformed `m`-dimensional right-hand side vector. -/
  rhs : Fin m → ℝ
  /-- Pivot columns discovered in row order `0, 1, ..., rank - 1`. -/
  pivCols : List (Fin n)

private def rFindPivotRow {m n : ℕ} (M : Fin m → Fin n → ℝ) (col : Fin n) (startRow : ℕ) :
    (k : ℕ) → (hk : k ≤ m) → RealRAM (Option (Fin m))
  | 0, _ => pure none
  | k + 1, hk => do
    let prev ← rFindPivotRow M col startRow k (Nat.le_of_succ_le hk)
    match prev with
    | some r => pure (some r)
    | none =>
      if startRow ≤ k then do
        let isZ ← rEq (M ⟨k, hk⟩ col) 0
        if isZ then pure none else pure (some ⟨k, hk⟩)
      else
        pure none

private lemma ramSteps_rFindPivotRow_le {m n : ℕ} (M : Fin m → Fin n → ℝ) (col : Fin n)
    (startRow : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), ramSteps (rFindPivotRow M col startRow k hk) ≤ 2 * k
  | 0, _ => by simp [rFindPivotRow]
  | k + 1, hk => by
      simp only [rFindPivotRow, ramSteps_bind]
      have hprev := ramSteps_rFindPivotRow_le M col startRow k (Nat.le_of_succ_le hk)
      cases ramEval (rFindPivotRow M col startRow k (Nat.le_of_succ_le hk)) with
      | some r => simp; omega
      | none =>
        split_ifs
        · simp only [ramSteps_bind, ramSteps_rEq]
          split_ifs <;> simp <;> omega
        · simp; omega

private lemma ramEval_rFindPivotRow_spec {m n : ℕ} (M : Fin m → Fin n → ℝ) (col : Fin n)
    (startRow : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      match ramEval (rFindPivotRow M col startRow k hk) with
      | some r => startRow ≤ r.1 ∧ r.1 < k ∧ M r col ≠ 0
      | none => ∀ r : Fin m, startRow ≤ r.1 → r.1 < k → M r col = 0
  | 0, _ => by
      simp only [rFindPivotRow, ramEval_pure]
      intro r _ hlt; omega
  | k + 1, hk => by
      have ih := ramEval_rFindPivotRow_spec M col startRow k (Nat.le_of_succ_le hk)
      simp only [rFindPivotRow, ramEval_bind]
      cases hprev : ramEval (rFindPivotRow M col startRow k (Nat.le_of_succ_le hk)) with
      | some r =>
        rw [hprev] at ih
        simp only [ramEval_pure]
        exact ⟨ih.1, Nat.lt_succ_of_lt ih.2.1, ih.2.2⟩
      | none =>
        rw [hprev] at ih
        split_ifs with hge
        · simp only [ramEval_bind]
          cases heq : ramEval (rEq (M ⟨k, hk⟩ col) 0) with
          | true =>
            simp only [↓reduceIte, ramEval_pure]
            intro r hr1 hr2
            by_cases hlt : r.1 < k
            · exact ih r hr1 hlt
            · have hrk : r = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
              rw [hrk]
              exact (ramEval_rEq_eq_true _ _).mp heq
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ramEval_pure]
            exact ⟨hge, Nat.lt_succ_self k, (ramEval_rEq_eq_false _ _).mp heq⟩
        · simp only [ramEval_pure]
          intro r hr1 hr2
          exact ih r hr1 (by omega)

/-- Elementary row-swap, row-scale, and column-elimination step at column `col`. -/
private def rRREFColStep {m n : ℕ} (st : RREFState m n) (col : Fin n) :
    RealRAM (RREFState m n) := do
  let rank := st.pivCols.length
  if hrank : rank < m then
    let pivOpt ← rFindPivotRow st.mat col rank m le_rfl
    match pivOpt with
    | none => pure st
    | some pivR =>
      let targetR : Fin m := ⟨rank, hrank⟩
      -- Swap rows `targetR` and `pivR`.
      let mat1 : Fin m → Fin n → ℝ := fun r =>
        if r = targetR then st.mat pivR else if r = pivR then st.mat targetR else st.mat r
      let rhs1 : Fin m → ℝ := fun r =>
        if r = targetR then st.rhs pivR else if r = pivR then st.rhs targetR else st.rhs r
      -- Normalize row `targetR`.
      let pivVal := mat1 targetR col
      let invPiv ← rDiv 1 pivVal
      let normRow ← rTabulate n (fun j => rMul (mat1 targetR j) invPiv)
      let normRhs ← rMul (rhs1 targetR) invPiv
      let mat2 : Fin m → Fin n → ℝ := fun r => if r = targetR then normRow else mat1 r
      let rhs2 : Fin m → ℝ := fun r => if r = targetR then normRhs else rhs1 r
      -- Eliminate column `col` in all rows `r ≠ targetR`.
      let mat3 ← rTabulate m (fun r =>
        if r = targetR then pure (mat2 r)
        else
          let factor := mat2 r col
          rTabulate n (fun j => do
            let prod ← rMul factor (mat2 targetR j)
            rSub (mat2 r j) prod))
      let rhs3 ← rTabulate m (fun r =>
        if r = targetR then pure (rhs2 r)
        else do
          let prod ← rMul (mat2 r col) (rhs2 targetR)
          rSub (rhs2 r) prod)
      pure ⟨mat3, rhs3, st.pivCols ++ [col]⟩
  else
    pure st

private lemma ramSteps_rRREFColStep_le {m n : ℕ} (st : RREFState m n) (col : Fin n) :
    ramSteps (rRREFColStep st col) ≤ 2 * m * n + 5 * m + n + 2 := by
  simp only [rRREFColStep]
  split_ifs with hrank
  · simp only [ramSteps_bind]
    have hfind := ramSteps_rFindPivotRow_le st.mat col st.pivCols.length m le_rfl
    cases ramEval (rFindPivotRow st.mat col st.pivCols.length m le_rfl) with
    | none => simp; omega
    | some pivR =>
      simp only [ramSteps_bind, ramSteps_pure, add_zero,
        ramSteps_rDiv, ramSteps_rMul]
      have hnorm : ∀ (v : Fin n → ℝ) (inv : ℝ),
          ramSteps (rTabulate n (fun j => rMul (v j) inv)) ≤ n * 1 :=
        fun _ _ => ramSteps_rTabulate_le (c := 1) fun _ => by simp [ramSteps_rMul]
      have hmat3 : ∀ (f : Fin m → Fin n → ℝ) (g : Fin n → ℝ) (targetR : Fin m),
          ramSteps (rTabulate m (fun r =>
            if r = targetR then pure g
            else rTabulate n (fun j => do
              let prod ← rMul (f r col) (g j)
              rSub (f r j) prod))) ≤ m * (n * 2) := by
        intro f g targetR
        apply ramSteps_rTabulate_le
        intro r
        split_ifs
        · simp
        · exact ramSteps_rTabulate_le (c := 2) fun _ => by simp [ramSteps_rMul, ramSteps_rSub]
      have hrhs3 : ∀ (f : Fin m → Fin n → ℝ) (r0 : Fin m → ℝ) (g0 : ℝ) (targetR : Fin m),
          ramSteps (rTabulate m (fun r =>
            if r = targetR then pure g0
            else do
              let prod ← rMul (f r col) g0
              rSub (r0 r) prod)) ≤ m * 2 := by
        intro f r0 g0 targetR
        apply ramSteps_rTabulate_le
        intro r
        split_ifs
        · simp
        · simp [ramSteps_rMul, ramSteps_rSub]
      set targetR : Fin m := ⟨st.pivCols.length, hrank⟩
      have h1 := hnorm (st.mat pivR) (ramEval (rDiv 1 (st.mat pivR col)))
      have h3 := hmat3 (fun r => if r = pivR then st.mat targetR else st.mat r)
        (ramEval (rTabulate n fun j => rMul (st.mat pivR j) (ramEval (rDiv 1 (st.mat pivR col)))))
        targetR
      have h4 := hrhs3 (fun r => if r = pivR then st.mat targetR else st.mat r)
        (fun r => if r = pivR then st.rhs targetR else st.rhs r)
        (ramEval (rMul (st.rhs pivR) (ramEval (rDiv 1 (st.mat pivR col))))) targetR
      have hmn : m * (n * 2) = 2 * m * n := by ring
      omega
  · simp

/-- RREF loop over the first `k ≤ n` columns. -/
private def rRREFAux {m n : ℕ} (st : RREFState m n) : (k : ℕ) → (hk : k ≤ n) →
    RealRAM (RREFState m n)
  | 0, _ => pure st
  | k + 1, hk => do
    let st' ← rRREFAux st k (Nat.le_of_succ_le hk)
    rRREFColStep st' ⟨k, hk⟩

/-- Exact Gauss-Jordan reduced row echelon form in `RealRAM` (`O(m n^2)` steps). -/
public def rRREF {m n : ℕ} (M : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    RealRAM (RREFState m n) :=
  rRREFAux ⟨M, b, []⟩ n le_rfl

private lemma ramSteps_rRREFAux_le {m n : ℕ} (st : RREFState m n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ramSteps (rRREFAux st k hk) ≤ k * (2 * m * n + 5 * m + n + 2)
  | 0, _ => by simp [rRREFAux]
  | k + 1, hk => by
      simp only [rRREFAux, ramSteps_bind]
      have h1 := ramSteps_rRREFAux_le st k (Nat.le_of_succ_le hk)
      have h2 := ramSteps_rRREFColStep_le (ramEval (rRREFAux st k (Nat.le_of_succ_le hk))) ⟨k, hk⟩
      calc
        ramSteps (rRREFAux st k (Nat.le_of_succ_le hk)) +
          ramSteps (rRREFColStep (ramEval (rRREFAux st k (Nat.le_of_succ_le hk))) ⟨k, hk⟩)
            ≤ k * (2 * m * n + 5 * m + n + 2) + (2 * m * n + 5 * m + n + 2) :=
              Nat.add_le_add h1 h2
        _ = (k + 1) * (2 * m * n + 5 * m + n + 2) := by ring

public theorem ramSteps_rRREF_le {m n : ℕ} (M : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    ramSteps (rRREF M b) ≤ n * (2 * m * n + 5 * m + n + 2) :=
  ramSteps_rRREFAux_le ⟨M, b, []⟩ n le_rfl

/-- Loop invariant of `rRREF` after processing the first `k` columns. -/
private structure RREFInv {m n : ℕ} (M₀ : Fin m → Fin n → ℝ) (b₀ : Fin m → ℝ)
    (k : ℕ) (st : RREFState m n) : Prop where
  len_le : st.pivCols.length ≤ m
  nodup : st.pivCols.Nodup
  piv_lt : ∀ c ∈ st.pivCols, c.1 < k
  piv_entry : ∀ (r : Fin m) (hr : r.1 < st.pivCols.length),
    st.mat r (st.pivCols[r.1]'hr) = 1
  piv_zero_other : ∀ (r r' : Fin m) (hr : r.1 < st.pivCols.length),
    r' ≠ r → st.mat r' (st.pivCols[r.1]'hr) = 0
  below_zero : ∀ (r : Fin m) (j : Fin n),
    st.pivCols.length ≤ r.1 → j.1 < k → st.mat r j = 0
  solves_iff : ∀ x : Fin n → ℝ, LinearSolves st.mat st.rhs x ↔ LinearSolves M₀ b₀ x
  rows_indep : RowsLinearIndependent M₀ → RowsLinearIndependent st.mat

private lemma rRREFColStep_preserves {m n : ℕ} {M₀ : Fin m → Fin n → ℝ} {b₀ : Fin m → ℝ}
    {k : ℕ} (hk : k < n) {st : RREFState m n} (hinv : RREFInv M₀ b₀ k st) :
    RREFInv M₀ b₀ (k + 1) (ramEval (rRREFColStep st ⟨k, hk⟩)) := by
  simp only [rRREFColStep]
  split_ifs with hrank
  · simp only [ramEval_bind]
    have hfind := ramEval_rFindPivotRow_spec st.mat ⟨k, hk⟩ st.pivCols.length m le_rfl
    cases hopt : ramEval (rFindPivotRow st.mat ⟨k, hk⟩ st.pivCols.length m le_rfl) with
    | none =>
      rw [hopt] at hfind
      simp only [ramEval_pure]
      refine ⟨hinv.len_le, hinv.nodup, fun c hc => Nat.lt_succ_of_lt (hinv.piv_lt c hc),
        hinv.piv_entry, hinv.piv_zero_other, ?_, hinv.solves_iff, hinv.rows_indep⟩
      intro r j hr hj
      by_cases hlt : j.1 < k
      · exact hinv.below_zero r j hr hlt
      · have hjk : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hjk]
        exact hfind r hr r.2
    | some pivR =>
      rw [hopt] at hfind
      obtain ⟨hpiv_ge, _, hpiv_ne⟩ := hfind
      set targetR : Fin m := ⟨st.pivCols.length, hrank⟩
      let mat1 : Fin m → Fin n → ℝ := fun r =>
        if r = targetR then st.mat pivR else if r = pivR then st.mat targetR else st.mat r
      let rhs1 : Fin m → ℝ := fun r =>
        if r = targetR then st.rhs pivR else if r = pivR then st.rhs targetR else st.rhs r
      have hmat1_target : mat1 targetR = st.mat pivR := by simp [mat1]
      have hpivVal_ne : mat1 targetR ⟨k, hk⟩ ≠ 0 := by rwa [hmat1_target]
      let invPiv : ℝ := 1 / mat1 targetR ⟨k, hk⟩
      let normRow : Fin n → ℝ := fun j => mat1 targetR j * invPiv
      let normRhs : ℝ := rhs1 targetR * invPiv
      let mat2 : Fin m → Fin n → ℝ := fun r => if r = targetR then normRow else mat1 r
      let rhs2 : Fin m → ℝ := fun r => if r = targetR then normRhs else rhs1 r
      let mat3 : Fin m → Fin n → ℝ := fun r =>
        if r = targetR then mat2 r
        else fun j => mat2 r j - mat2 r ⟨k, hk⟩ * mat2 targetR j
      let rhs3 : Fin m → ℝ := fun r =>
        if r = targetR then rhs2 r
        else rhs2 r - mat2 r ⟨k, hk⟩ * rhs2 targetR
      suffices hgoal : RREFInv M₀ b₀ (k + 1) ⟨mat3, rhs3, st.pivCols ++ [(⟨k, hk⟩ : Fin n)]⟩ by
        simp only [ramEval_bind, ramEval_pure, ramEval_rDiv, ramEval_rMul, ramEval_rTabulate,
          ramEval_ite, ramEval_rSub]
        have heq : RREFState.mk
            (fun i =>
              if i = targetR then fun j => st.mat pivR j * (1 / st.mat pivR ⟨k, hk⟩)
              else fun j =>
                (if i = pivR then st.mat targetR else st.mat i) j -
                  (if i = pivR then st.mat targetR else st.mat i) ⟨k, hk⟩ *
                    (st.mat pivR j * (1 / st.mat pivR ⟨k, hk⟩)))
            (fun i =>
              if i = targetR then st.rhs pivR * (1 / st.mat pivR ⟨k, hk⟩)
              else (if i = pivR then st.rhs targetR else st.rhs i) -
                (if i = pivR then st.mat targetR else st.mat i) ⟨k, hk⟩ *
                  (st.rhs pivR * (1 / st.mat pivR ⟨k, hk⟩)))
            (st.pivCols ++ [(⟨k, hk⟩ : Fin n)]) =
            ⟨mat3, rhs3, st.pivCols ++ [(⟨k, hk⟩ : Fin n)]⟩ := by
          congr 1
          · funext r
            by_cases h1 : r = targetR
            · subst h1; simp [mat3, mat2, mat1, normRow, invPiv]
            · simp [mat3, mat2, mat1, normRow, invPiv, h1]
          · funext r
            by_cases h1 : r = targetR
            · subst h1; simp [rhs3, rhs2, rhs1, normRhs, invPiv, mat2, mat1]
            · simp [rhs3, rhs2, rhs1, normRhs, invPiv, mat2, mat1, h1]
        rwa [heq]
      -- Verify each component of `RREFInv`.
      have hlen_le : (st.pivCols ++ [(⟨k, hk⟩ : Fin n)]).length ≤ m := by simp; omega
      have hnodup : (st.pivCols ++ [(⟨k, hk⟩ : Fin n)]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.nodup, List.nodup_singleton _, ?_⟩
        intro c hc c' hc' hEq
        rw [List.mem_singleton] at hc'
        subst hc'; subst hEq
        exact Nat.lt_irrefl k (hinv.piv_lt ⟨k, hk⟩ hc)
      have hpiv_lt : ∀ c ∈ st.pivCols ++ [(⟨k, hk⟩ : Fin n)], c.1 < k + 1 := by
        intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact Nat.lt_succ_of_lt (hinv.piv_lt c hc)
        · exact Nat.lt_succ_self k
      -- Row `r < rank` was untouched by the swap `targetR ↔ pivR`.
      have hmat1_lt : ∀ r : Fin m, r.1 < st.pivCols.length → mat1 r = st.mat r := by
        intro r hr
        have h1 : r ≠ targetR := fun h => by
          have := congrArg Fin.val h; dsimp [targetR] at this; omega
        have h2 : r ≠ pivR := fun h => by have := congrArg Fin.val h; omega
        simp [mat1, h1, h2]
      have hmat1_piv_zero : ∀ (r : Fin m) (hr : r.1 < st.pivCols.length) (j : Fin n),
          j = st.pivCols[r.1]'hr → ∀ r' : Fin m, r' ≠ r → mat1 r' j = 0 := by
        intro r hr j rfl r' hr'
        dsimp [mat1]
        split_ifs with h1 h2
        · exact hinv.piv_zero_other r pivR hr (fun h => by
            have := congrArg Fin.val h; omega)
        · exact hinv.piv_zero_other r targetR hr (fun h => by
            have := congrArg Fin.val h; dsimp [targetR] at this; omega)
        · exact hinv.piv_zero_other r r' hr hr'
      have hmat2_target_k : mat2 targetR ⟨k, hk⟩ = 1 := by
        simp only [mat2, ↓reduceIte, normRow, invPiv]
        field_simp [hpivVal_ne]
      have hmat2_target_lt : ∀ j : Fin n, j.1 < k → mat2 targetR j = 0 := by
        intro j hj
        simp only [mat2, ↓reduceIte, normRow, mat1, hinv.below_zero pivR j hpiv_ge hj, zero_mul]
      have hmat2_ge_lt : ∀ (r : Fin m) (j : Fin n),
          st.pivCols.length ≤ r.1 → j.1 < k → mat2 r j = 0 := by
        intro r j hr hj
        dsimp [mat2]
        split_ifs with h1
        · simpa [mat2] using hmat2_target_lt j hj
        · dsimp [mat1]
          split_ifs with h2
          · exact hinv.below_zero targetR j le_rfl hj
          · exact hinv.below_zero r j hr hj
      have hpiv_entry : ∀ (r : Fin m) (hr : r.1 < (st.pivCols ++ [(⟨k, hk⟩ : Fin n)]).length),
          mat3 r ((st.pivCols ++ [(⟨k, hk⟩ : Fin n)])[r.1]'hr) = 1 := by
        intro r hr
        by_cases hlt : r.1 < st.pivCols.length
        · have hget : (st.pivCols ++ [⟨k, hk⟩])[r.1]'hr = st.pivCols[r.1]'hlt :=
            List.getElem_append_left hlt
          rw [hget]
          have hne : r ≠ targetR := fun h => by
            have := congrArg Fin.val h; dsimp [targetR] at this; omega
          have hcol_lt : (st.pivCols[r.1]'hlt).1 < k := hinv.piv_lt _ (List.getElem_mem hlt)
          simp only [mat3, hne, ↓reduceIte]
          rw [hmat2_target_lt _ hcol_lt]
          simp only [mul_zero, sub_zero, mat2, hne, ↓reduceIte, hmat1_lt r hlt,
            hinv.piv_entry r hlt]
        · have hr_eq : r = targetR := Fin.ext (by simp at hr; dsimp [targetR]; omega)
          have hget : (st.pivCols ++ [(⟨k, hk⟩ : Fin n)])[r.1]'hr = ⟨k, hk⟩ := by
            have h1 : r.1 = st.pivCols.length := by simp at hr; omega
            simp [h1]
          rw [hget, hr_eq]
          simp [mat3, hmat2_target_k]
      have hpiv_zero_other :
          ∀ (r r' : Fin m) (hr : r.1 < (st.pivCols ++ [(⟨k, hk⟩ : Fin n)]).length),
          r' ≠ r → mat3 r' ((st.pivCols ++ [(⟨k, hk⟩ : Fin n)])[r.1]'hr) = 0 := by
        intro r r' hr hne
        by_cases hlt : r.1 < st.pivCols.length
        · have hget : (st.pivCols ++ [(⟨k, hk⟩ : Fin n)])[r.1]'hr = st.pivCols[r.1]'hlt :=
            List.getElem_append_left hlt
          rw [hget]
          have hcol_lt : (st.pivCols[r.1]'hlt).1 < k := hinv.piv_lt _ (List.getElem_mem hlt)
          dsimp [mat3]
          split_ifs with hr't
          · rw [hr't]; exact hmat2_target_lt _ hcol_lt
          · dsimp only
            rw [hmat2_target_lt _ hcol_lt, mul_zero, sub_zero]
            simp only [mat2, hr't, ↓reduceIte]
            exact hmat1_piv_zero r hlt _ rfl r' hne
        · have hr_eq : r = targetR := Fin.ext (by simp at hr; dsimp [targetR]; omega)
          have hget : (st.pivCols ++ [(⟨k, hk⟩ : Fin n)])[r.1]'hr = ⟨k, hk⟩ := by
            have h1 : r.1 = st.pivCols.length := by simp at hr; omega
            simp [h1]
          rw [hget]
          have hr'ne : r' ≠ targetR := hr_eq ▸ hne
          simp [mat3, hr'ne, hmat2_target_k]
      have hbelow_zero : ∀ (r : Fin m) (j : Fin n),
          (st.pivCols ++ [(⟨k, hk⟩ : Fin n)]).length ≤ r.1 → j.1 < k + 1 → mat3 r j = 0 := by
        intro r j hr hj
        simp only [List.length_append, List.length_singleton] at hr
        have hne : r ≠ targetR := fun h => by
          have := congrArg Fin.val h; dsimp [targetR] at this; omega
        simp only [mat3, hne, ↓reduceIte]
        by_cases hlt : j.1 < k
        · rw [hmat2_ge_lt r j (by omega) hlt, hmat2_target_lt j hlt, mul_zero, sub_zero]
        · have hjk : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [hjk, hmat2_target_k, mul_one, sub_self]
      -- Elementary row ops preserve `LinearSolves` and `RowsLinearIndependent`.
      have hsol1 : ∀ x, LinearSolves mat1 rhs1 x ↔ LinearSolves st.mat st.rhs x := by
        intro x
        constructor
        · intro h r
          by_cases h1 : r = targetR
          · subst h1
            have := h pivR
            by_cases htp : pivR = targetR
            · simpa [mat1, rhs1, htp] using this
            · simpa [mat1, rhs1, htp] using this
          · by_cases h2 : r = pivR
            · subst h2; simpa [mat1, rhs1] using h targetR
            · simpa [mat1, rhs1, h1, h2] using h r
        · intro h r
          dsimp [mat1, rhs1]
          split_ifs
          · exact h pivR
          · exact h targetR
          · exact h r
      have hsol2 : ∀ x, LinearSolves mat2 rhs2 x ↔ LinearSolves mat1 rhs1 x := by
        intro x
        have hinv_ne : invPiv ≠ 0 := div_ne_zero one_ne_zero hpivVal_ne
        constructor
        · intro h r
          by_cases h1 : r = targetR
          · subst h1
            have h0 := h targetR
            simp only [mat2, rhs2, ↓reduceIte, normRow, normRhs] at h0
            have hmul : (∑ j : Fin n, mat1 targetR j * x j) * invPiv = rhs1 targetR * invPiv := by
              rw [Finset.sum_mul]
              convert h0 using 2 with j
              ring
            exact mul_right_cancel₀ hinv_ne hmul
          · simpa [mat2, rhs2, h1] using h r
        · intro h r
          dsimp [mat2, rhs2]
          split_ifs with h1
          · subst h1
            dsimp [normRow, normRhs]
            rw [← h targetR, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _; ring
          · exact h r
      have hsol3 : ∀ x, LinearSolves mat3 rhs3 x ↔ LinearSolves mat2 rhs2 x := by
        intro x
        constructor
        · intro h r
          have ht := h targetR
          simp only [mat3, rhs3, ↓reduceIte] at ht
          by_cases h1 : r = targetR
          · rwa [h1]
          · have hr := h r
            simp only [mat3, rhs3, h1, ↓reduceIte] at hr
            have hexp :
                ∑ j : Fin n, (mat2 r j - mat2 r ⟨k, hk⟩ * mat2 targetR j) * x j =
                (∑ j : Fin n, mat2 r j * x j) -
                  mat2 r ⟨k, hk⟩ * (∑ j : Fin n, mat2 targetR j * x j) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hexp, ht] at hr
            linarith
        · intro h r
          dsimp [mat3, rhs3]
          split_ifs with h1
          · exact h r
          · have hexp :
                ∑ j : Fin n, (mat2 r j - mat2 r ⟨k, hk⟩ * mat2 targetR j) * x j =
                (∑ j : Fin n, mat2 r j * x j) -
                  mat2 r ⟨k, hk⟩ * (∑ j : Fin n, mat2 targetR j * x j) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hexp, h r, h targetR]
      have hsol_all : ∀ x, LinearSolves mat3 rhs3 x ↔ LinearSolves M₀ b₀ x :=
        fun x => (hsol3 x).trans ((hsol2 x).trans ((hsol1 x).trans (hinv.solves_iff x)))
      have hind1 : RowsLinearIndependent st.mat → RowsLinearIndependent mat1 := by
        intro hind c hc
        let c' : Fin m → ℝ := fun r =>
          if r = targetR then c pivR else if r = pivR then c targetR else c r
        have hc'0 : c' = 0 := by
          apply hind c'
          intro j
          rw [← hc j]
          let e : Fin m ≃ Fin m := Equiv.swap targetR pivR
          rw [← Equiv.sum_comp e (fun r => c r * mat1 r j)]
          apply Finset.sum_congr rfl
          intro r _
          by_cases h1 : r = targetR
          · subst h1
            by_cases htp : targetR = pivR
            · simp [e, c', mat1, htp]
            · simp [e, c', mat1, Ne.symm htp]
          · by_cases h2 : r = pivR
            · subst h2
              simp [e, c', mat1, h1]
            · simp [e, c', mat1, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
        funext r
        by_cases h1 : r = targetR
        · subst h1
          by_cases htp : pivR = targetR
          · simpa [c', htp] using congrFun hc'0 targetR
          · simpa [c', htp] using congrFun hc'0 pivR
        · by_cases h2 : r = pivR
          · subst h2; simpa [c'] using congrFun hc'0 targetR
          · simpa [c', h1, h2] using congrFun hc'0 r
      have hind2 : RowsLinearIndependent mat1 → RowsLinearIndependent mat2 := by
        intro hind c hc
        have hinv_ne : invPiv ≠ 0 := div_ne_zero one_ne_zero hpivVal_ne
        let c' : Fin m → ℝ := fun r => if r = targetR then c r * invPiv else c r
        have hc'0 : c' = 0 := by
          apply hind c'
          intro j
          rw [← hc j]
          apply Finset.sum_congr rfl
          intro r _
          dsimp [c', mat2, normRow]
          by_cases hr : r = targetR
          · subst hr; simp only [↓reduceIte]; ring
          · simp only [hr, ↓reduceIte]
        funext r
        have hr0 := congrFun hc'0 r
        dsimp [c'] at hr0
        split_ifs at hr0 with h1
        · exact (mul_eq_zero.mp hr0).resolve_right hinv_ne
        · exact hr0
      have hind3 : RowsLinearIndependent mat2 → RowsLinearIndependent mat3 := by
        intro hind c hc
        let c' : Fin m → ℝ := fun r =>
          if r = targetR then
            c targetR - ∑ r' ∈ Finset.univ.erase targetR, c r' * mat2 r' ⟨k, hk⟩
          else c r
        have hc'0 : c' = 0 := by
          apply hind c'
          intro j
          rw [← hc j]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ targetR),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ targetR)]
          have h1 : c' targetR * mat2 targetR j =
              c targetR * mat2 targetR j -
                ∑ r' ∈ Finset.univ.erase targetR, c r' * mat2 r' ⟨k, hk⟩ * mat2 targetR j := by
            simp only [c', ↓reduceIte, sub_mul, Finset.sum_mul]
          have h2 : ∑ r ∈ Finset.univ.erase targetR, c' r * mat2 r j =
              ∑ r ∈ Finset.univ.erase targetR, c r * mat2 r j := by
            apply Finset.sum_congr rfl
            intro r hr
            have hne : r ≠ targetR := (Finset.mem_erase.mp hr).1
            simp [c', hne]
          have h3 : ∑ r ∈ Finset.univ.erase targetR, c r * mat3 r j =
              (∑ r ∈ Finset.univ.erase targetR, c r * mat2 r j) -
                ∑ r ∈ Finset.univ.erase targetR, c r * mat2 r ⟨k, hk⟩ * mat2 targetR j := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r hr
            have hne : r ≠ targetR := (Finset.mem_erase.mp hr).1
            simp only [mat3, hne, ↓reduceIte]
            ring
          simp only [mat3, ↓reduceIte]
          linarith
        funext r
        by_cases h1 : r = targetR
        · subst h1
          have htr := congrFun hc'0 targetR
          have hother : ∀ r' ∈ Finset.univ.erase targetR, c r' = 0 := by
            intro r' hr'
            have hne : r' ≠ targetR := (Finset.mem_erase.mp hr').1
            simpa [c', hne] using congrFun hc'0 r'
          simp only [c', ↓reduceIte] at htr
          have hsum0 : ∑ r' ∈ Finset.univ.erase targetR, c r' * mat2 r' ⟨k, hk⟩ = 0 :=
            Finset.sum_eq_zero fun r' hr' => by rw [hother r' hr', zero_mul]
          linarith
        · simpa [c', h1] using congrFun hc'0 r
      exact ⟨hlen_le, hnodup, hpiv_lt, hpiv_entry, hpiv_zero_other, hbelow_zero, hsol_all,
        fun h => hind3 (hind2 (hind1 (hinv.rows_indep h)))⟩
  · simp only [ramEval_pure]
    refine ⟨hinv.len_le, hinv.nodup, fun c hc => Nat.lt_succ_of_lt (hinv.piv_lt c hc),
      hinv.piv_entry, hinv.piv_zero_other, ?_, hinv.solves_iff, hinv.rows_indep⟩
    intro r j hr _
    omega

private lemma rRREFAux_inv {m n : ℕ} (M₀ : Fin m → Fin n → ℝ) (b₀ : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n), RREFInv M₀ b₀ k (ramEval (rRREFAux ⟨M₀, b₀, []⟩ k hk))
  | 0, _ => by
      simp only [rRREFAux, ramEval_pure]
      refine ⟨Nat.zero_le m, List.nodup_nil, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ _ h => by simp at h,
        fun _ _ _ h => by omega, fun _ => Iff.rfl, id⟩
  | k + 1, hk => by
      simp only [rRREFAux, ramEval_bind]
      exact rRREFColStep_preserves hk (rRREFAux_inv M₀ b₀ k (Nat.le_of_succ_le hk))

/-- Every full-row-rank `m × n` system attains `pivCols.length = m` in `rRREF`. -/
private lemma rRREF_rank_eq_of_rowsIndep {m n : ℕ} {M₀ : Fin m → Fin n → ℝ} {b₀ : Fin m → ℝ}
    (hind : RowsLinearIndependent M₀) :
    (ramEval (rRREF M₀ b₀)).pivCols.length = m := by
  have hinv := rRREFAux_inv M₀ b₀ n le_rfl
  by_contra hne
  have hlt : (ramEval (rRREF M₀ b₀)).pivCols.length < m :=
    lt_of_le_of_ne hinv.len_le hne
  let r0 : Fin m := ⟨(ramEval (rRREF M₀ b₀)).pivCols.length, hlt⟩
  let c : Fin m → ℝ := fun r => if r = r0 then 1 else 0
  have hc0 : c = 0 := by
    apply hinv.rows_indep hind c
    intro j
    rw [Finset.sum_eq_single r0]
    · simp only [c, ↓reduceIte, one_mul]
      exact hinv.below_zero r0 j le_rfl j.2
    · intro r _ hr; simp [c, hr]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have h1 := congrFun hc0 r0
  simp [c] at h1

/-! ### Three `O(d^3)` Linear-Algebra Subroutines Built on `rRREF` -/

/-- Find the row index `r` whose pivot column equals `col` in `st.pivCols` (pure list lookup). -/
private def findPivRowIdx {n : ℕ} (pivCols : List (Fin n)) (col : Fin n) : Option ℕ :=
  pivCols.findIdx? (fun c => c == col)

/-- Solve a square `d × d` linear system `M x = b` in `RealRAM` (`O(d^3)` steps). -/
public def rSolveSquare {d : ℕ} (M : Fin d → Fin d → ℝ) (b : Fin d → ℝ) :
    RealRAM (Option (Point d)) := do
  let st ← rRREF M b
  if st.pivCols.length = d then
    let _ ← rStep
    pure (some (WithLp.toLp 2 (fun j : Fin d =>
      match findPivRowIdx st.pivCols j with
      | some r => if hr : r < d then st.rhs ⟨r, hr⟩ else 0
      | none => 0)))
  else
    pure none

public theorem ramSteps_rSolveSquare_le {d : ℕ} (M : Fin d → Fin d → ℝ) (b : Fin d → ℝ) :
    ramSteps (rSolveSquare M b) ≤ d * (2 * d * d + 6 * d + 2) + 1 := by
  simp only [rSolveSquare, ramSteps_bind, ramSteps_ite, ramSteps_pure, ramSteps_rStep]
  have h1 := ramSteps_rRREF_le M b
  split_ifs <;> nlinarith

public theorem ramEval_rSolveSquare_of_rowsIndep {d : ℕ} {M : Fin d → Fin d → ℝ}
    {b : Fin d → ℝ} (hind : RowsLinearIndependent M) :
    ∃ x : Point d,
      ramEval (rSolveSquare M b) = some x ∧
      ∀ r : Fin d, ∑ j : Fin d, M r j * x j = b r := by
  set st := ramEval (rRREF M b)
  have hinv : RREFInv M b d st := rRREFAux_inv M b d le_rfl
  have hrank : st.pivCols.length = d := rRREF_rank_eq_of_rowsIndep hind
  let x : Point d := WithLp.toLp 2 (fun j : Fin d =>
    match findPivRowIdx st.pivCols j with
    | some r => if hr : r < d then st.rhs ⟨r, hr⟩ else 0
    | none => 0)
  refine ⟨x, ?_, ?_⟩
  · simp only [rSolveSquare, ramEval_bind, ramEval_ite, ramEval_pure]
    change (if st.pivCols.length = d then some x else none) = some x
    simp [hrank]
  · rw [show (∀ r : Fin d, ∑ j : Fin d, M r j * x j = b r) ↔ LinearSolves M b x from Iff.rfl,
      ← hinv.solves_iff]
    -- Every column `j : Fin d` appears in `st.pivCols` at a unique index `r`.
    have hmem_all : ∀ j : Fin d, j ∈ st.pivCols := by
      have hcard : st.pivCols.toFinset.card = d := by
        rw [List.toFinset_card_of_nodup hinv.nodup, hrank]
      have heq : st.pivCols.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
      intro j
      exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ j)
    have hx_piv : ∀ r : Fin d, x (st.pivCols[r.1]'(by omega)) = st.rhs r := by
      intro r
      have hr_lt : r.1 < st.pivCols.length := by omega
      let j := st.pivCols[r.1]'hr_lt
      have hfind : findPivRowIdx st.pivCols j = some r.1 := by
        simp only [findPivRowIdx]
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨hr_lt, by simp [j], ?_⟩
        intro k hk
        simp only [beq_iff_eq]
        intro hEq
        have := (List.Nodup.getElem_inj_iff hinv.nodup).mp hEq
        omega
      change (match findPivRowIdx st.pivCols j with
        | some r' => if hr' : r' < d then st.rhs ⟨r', hr'⟩ else 0
        | none => 0) = st.rhs r
      rw [hfind]
      simp [r.2]
    intro r
    have hr_lt : r.1 < st.pivCols.length := by omega
    rw [Finset.sum_eq_single (st.pivCols[r.1]'hr_lt)]
    · rw [hinv.piv_entry r hr_lt, one_mul, hx_piv r]
    · intro j _ hne
      obtain ⟨r', hr', hj_eq⟩ := List.mem_iff_getElem.mp (hmem_all j)
      have hr'd : r' < d := by omega
      have hrr' : r ≠ ⟨r', hr'd⟩ := fun h => hne (by
        have := congrArg Fin.val h; dsimp at this; subst this; exact hj_eq.symm)
      rw [← hj_eq, hinv.piv_zero_other ⟨r', hr'd⟩ r hr' hrr', zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Find the unique free column in `Fin d` not present in `pivCols` (of length `d - 1`). -/
private def findFreeCol {d : ℕ} (pivCols : List (Fin d)) : Option (Fin d) :=
  (List.finRange d).find? (fun j => !pivCols.contains j)

/-- Compute a parametric line `(p₀, v)` solving a `(d - 1) × d` linear system `M x = b`
(`∀ t, M (p₀ + t • v) = b`, `v ≠ 0`, and every solution has the form `p₀ + t • v`) in `O(d^3)`
Real-RAM steps. -/
public def rLineOfSystem {d : ℕ} (M : Fin (d - 1) → Fin d → ℝ) (b : Fin (d - 1) → ℝ) :
    RealRAM (Option (Point d × Point d)) := do
  let st ← rRREF M b
  if st.pivCols.length = d - 1 then
    match findFreeCol st.pivCols with
    | none => pure none
    | some freeCol =>
      let _ ← rStep
      let p₀ : Point d := WithLp.toLp 2 (fun j : Fin d =>
        if j = freeCol then 0
        else match findPivRowIdx st.pivCols j with
          | some r => if hr : r < d - 1 then st.rhs ⟨r, hr⟩ else 0
          | none => 0)
      let v : Point d := WithLp.toLp 2 (fun j : Fin d =>
        if j = freeCol then 1
        else match findPivRowIdx st.pivCols j with
          | some r => if hr : r < d - 1 then -(st.mat ⟨r, hr⟩ freeCol) else 0
          | none => 0)
      pure (some (p₀, v))
  else
    pure none

public theorem ramSteps_rLineOfSystem_le {d : ℕ} (M : Fin (d - 1) → Fin d → ℝ)
    (b : Fin (d - 1) → ℝ) :
    ramSteps (rLineOfSystem M b) ≤ d * (2 * d * d + 6 * d + 2) + 1 := by
  simp only [rLineOfSystem, ramSteps_bind]
  have h1 := ramSteps_rRREF_le M b
  have hsub : d - 1 ≤ d := Nat.sub_le d 1
  have h1' : ramSteps (rRREF M b) ≤ d * (2 * d * d + 6 * d + 2) := by
    calc
      ramSteps (rRREF M b) ≤ d * (2 * (d - 1) * d + 5 * (d - 1) + d + 2) := h1
      _ ≤ d * (2 * d * d + 6 * d + 2) := Nat.mul_le_mul_left d (by nlinarith)
  split_ifs
  · cases findFreeCol _ with
    | none => simp; omega
    | some _ => simp [ramSteps_rStep]; omega
  · simp; omega

public theorem ramEval_rLineOfSystem_of_rowsIndep {d : ℕ} (hd : 1 ≤ d)
    {M : Fin (d - 1) → Fin d → ℝ} {b : Fin (d - 1) → ℝ} (hind : RowsLinearIndependent M) :
    ∃ p₀ v : Point d,
      ramEval (rLineOfSystem M b) = some (p₀, v) ∧
      v ≠ 0 ∧
      ∀ x : Point d,
        (∀ r : Fin (d - 1), ∑ j : Fin d, M r j * x j = b r) ↔ ∃ t : ℝ, x = p₀ + t • v := by
  set st := ramEval (rRREF M b)
  have hinv : RREFInv M b d st := rRREFAux_inv M b d le_rfl
  have hrank : st.pivCols.length = d - 1 := rRREF_rank_eq_of_rowsIndep hind
  -- Since `st.pivCols` has `d - 1` distinct elements in `Fin d`, there is a unique free column.
  have hfree_ex : ∃ f : Fin d, findFreeCol st.pivCols = some f ∧ f ∉ st.pivCols := by
    have hex : ∃ j ∈ List.finRange d, (!st.pivCols.contains j) = true := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ : Finset (Fin d)) ⊆ st.pivCols.toFinset := by
        intro j _
        have hmem := hnone j (List.mem_finRange j)
        have hcont : st.pivCols.contains j = true := by
          cases hc : st.pivCols.contains j
          · rw [hc] at hmem; simp at hmem
          · rfl
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hcont)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hinv.nodup, hrank] at hcard
      omega
    have hisSome : (findFreeCol st.pivCols).isSome := List.find?_isSome.mpr hex
    obtain ⟨f, hf_eq⟩ := Option.ne_none_iff_exists'.mp (Option.isSome_iff_ne_none.mp hisSome)
    have hf_prop : (!st.pivCols.contains f) = true := by
      unfold findFreeCol at hf_eq
      exact List.find?_some (p := fun j => !st.pivCols.contains j) hf_eq
    have hf_not : f ∉ st.pivCols := by
      intro hmem
      have hcont : st.pivCols.contains f = true := List.contains_iff_mem.mpr hmem
      rw [hcont] at hf_prop
      simp at hf_prop
    exact ⟨f, hf_eq, hf_not⟩
  obtain ⟨freeCol, hfree_eq, hfree_notMem⟩ := hfree_ex
  have hmem_or_free : ∀ j : Fin d, j = freeCol ∨ j ∈ st.pivCols := by
    have hcard_ins : (insert freeCol st.pivCols.toFinset).card = d := by
      rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]),
        List.toFinset_card_of_nodup hinv.nodup, hrank]
      omega
    have heq : insert freeCol st.pivCols.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard_ins, Fintype.card_fin])
    intro j
    have hm : j ∈ insert freeCol st.pivCols.toFinset := heq ▸ Finset.mem_univ j
    rw [Finset.mem_insert, List.mem_toFinset] at hm
    exact hm
  let p₀ : Point d := WithLp.toLp 2 (fun j : Fin d =>
    if j = freeCol then 0
    else match findPivRowIdx st.pivCols j with
      | some r => if hr : r < d - 1 then st.rhs ⟨r, hr⟩ else 0
      | none => 0)
  let v : Point d := WithLp.toLp 2 (fun j : Fin d =>
    if j = freeCol then 1
    else match findPivRowIdx st.pivCols j with
      | some r => if hr : r < d - 1 then -(st.mat ⟨r, hr⟩ freeCol) else 0
      | none => 0)
  have hv_free : v freeCol = 1 := by simp [v]
  have hp₀_free : p₀ freeCol = 0 := by simp [p₀]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrArg (fun x : Point d => x freeCol) h0
    simp [hv_free] at this
  have hpiv_idx : ∀ r : Fin (d - 1),
      findPivRowIdx st.pivCols (st.pivCols[r.1]'(by omega)) = some r.1 := by
    intro r
    have hr_lt : r.1 < st.pivCols.length := by omega
    simp only [findPivRowIdx]
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hr_lt, by simp, ?_⟩
    intro k hk
    simp only [beq_iff_eq]
    intro hEq
    have := (List.Nodup.getElem_inj_iff hinv.nodup).mp hEq
    omega
  have hp₀_piv : ∀ r : Fin (d - 1), p₀ (st.pivCols[r.1]'(by omega)) = st.rhs r := by
    intro r
    have hr_lt : r.1 < st.pivCols.length := by omega
    have hne : st.pivCols[r.1]'hr_lt ≠ freeCol := fun h =>
      hfree_notMem (h ▸ List.getElem_mem hr_lt)
    change (if st.pivCols[r.1]'hr_lt = freeCol then 0
      else match findPivRowIdx st.pivCols (st.pivCols[r.1]'hr_lt) with
        | some r' => if hr' : r' < d - 1 then st.rhs ⟨r', hr'⟩ else 0
        | none => 0) = st.rhs r
    simp only [hne, ↓reduceIte, hpiv_idx r, r.2, ↓reduceDIte]
  have hv_piv : ∀ r : Fin (d - 1),
      v (st.pivCols[r.1]'(by omega)) = -(st.mat r freeCol) := by
    intro r
    have hr_lt : r.1 < st.pivCols.length := by omega
    have hne : st.pivCols[r.1]'hr_lt ≠ freeCol := fun h =>
      hfree_notMem (h ▸ List.getElem_mem hr_lt)
    change (if st.pivCols[r.1]'hr_lt = freeCol then 1
      else match findPivRowIdx st.pivCols (st.pivCols[r.1]'hr_lt) with
        | some r' => if hr' : r' < d - 1 then -(st.mat ⟨r', hr'⟩ freeCol) else 0
        | none => 0) = -(st.mat r freeCol)
    simp only [hne, ↓reduceIte, hpiv_idx r, r.2, ↓reduceDIte]
  have hrow_sum : ∀ (r : Fin (d - 1)) (x : Point d),
      ∑ j : Fin d, st.mat r j * x j =
        x (st.pivCols[r.1]'(by omega)) + st.mat r freeCol * x freeCol := by
    intro r x
    have hr_lt : r.1 < st.pivCols.length := by omega
    have hne : st.pivCols[r.1]'hr_lt ≠ freeCol := fun h =>
      hfree_notMem (h ▸ List.getElem_mem hr_lt)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (st.pivCols[r.1]'hr_lt)),
      hinv.piv_entry r hr_lt, one_mul]
    congr 1
    rw [Finset.sum_eq_single freeCol]
    · intro j hj hne_f
      have hne_p : j ≠ st.pivCols[r.1]'hr_lt := (Finset.mem_erase.mp hj).1
      have hj_mem : j ∈ st.pivCols := (hmem_or_free j).resolve_left hne_f
      obtain ⟨r', hr', hj_eq⟩ := List.mem_iff_getElem.mp hj_mem
      have hr'd : r' < d - 1 := by omega
      have hrr' : r ≠ ⟨r', hr'd⟩ := fun h => hne_p (by
        have := congrArg Fin.val h; dsimp at this; subst this; exact hj_eq.symm)
      rw [← hj_eq, hinv.piv_zero_other ⟨r', hr'd⟩ r hr' hrr', zero_mul]
    · intro h
      exact (h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)).elim
  refine ⟨p₀, v, ?_, hv_ne, ?_⟩
  · simp only [rLineOfSystem, ramEval_bind, ramEval_ite, ramEval_pure]
    change (if st.pivCols.length = d - 1 then
      ramEval (match findFreeCol st.pivCols with
        | none => pure none
        | some freeCol' => do
          let _ ← rStep
          pure (some (WithLp.toLp 2 (fun j : Fin d =>
            if j = freeCol' then (0 : ℝ)
            else match findPivRowIdx st.pivCols j with
              | some r => if hr : r < d - 1 then st.rhs ⟨r, hr⟩ else 0
              | none => 0),
            WithLp.toLp 2 (fun j : Fin d =>
              if j = freeCol' then (1 : ℝ)
              else match findPivRowIdx st.pivCols j with
                | some r => if hr : r < d - 1 then -(st.mat ⟨r, hr⟩ freeCol') else 0
                | none => 0))))
      else none) = some (p₀, v)
    simp [hrank, hfree_eq, p₀, v]
  · intro x
    rw [show (∀ r : Fin (d - 1), ∑ j : Fin d, M r j * x j = b r) ↔ LinearSolves M b x from Iff.rfl,
      ← hinv.solves_iff]
    constructor
    · intro hsol
      refine ⟨x freeCol, ?_⟩
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases hmem_or_free j with rfl | hj_mem
      · rw [hp₀_free, hv_free]; ring
      · obtain ⟨r', hr', rfl⟩ := List.mem_iff_getElem.mp hj_mem
        have hr'd : r' < d - 1 := by omega
        have hr := hsol ⟨r', hr'd⟩
        rw [hrow_sum ⟨r', hr'd⟩ x] at hr
        rw [hp₀_piv ⟨r', hr'd⟩, hv_piv ⟨r', hr'd⟩]
        linarith
    · rintro ⟨t, rfl⟩ r
      rw [hrow_sum r]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp₀_piv r, hv_piv r, hp₀_free,
        hv_free]
      ring

/-- Compute a unit-normal `HyperplaneRep d` passing through `d` points `pts : Fin d → Point d`
(`1 ≤ d`) in `O(d^3)` Real-RAM steps (returning `none` iff the points are affinely dependent). -/
public noncomputable def rHyperplaneOfPoints {d : ℕ} (hd : 1 ≤ d) (pts : Fin d → Point d) :
    RealRAM (Option (HyperplaneRep d)) := do
  let p0 := pts ⟨0, hd⟩
  let M ← rTabulate (d - 1) (fun r =>
    rTabulate d (fun j => rSub (pts ⟨r.1 + 1, by omega⟩ j) (p0 j)))
  let lineOpt ← rLineOfSystem M (fun _ => 0)
  match lineOpt with
  | none => pure none
  | some (_, v) =>
    let normV ← rNorm v
    let isZ ← rEq normV 0
    if isZ then
      pure none
    else do
      let uFun ← rTabulate d (fun j => rDiv (v j) normV)
      let u : Point d := WithLp.toLp 2 uFun
      let c ← rDot u p0
      let _ ← rStep
      pure (if h : ‖u‖ = 1 then some ⟨u, h, c⟩ else none)

public theorem ramSteps_rHyperplaneOfPoints_le {d : ℕ} (hd : 1 ≤ d) (pts : Fin d → Point d) :
    ramSteps (rHyperplaneOfPoints hd pts) ≤ d * (2 * d * d + 7 * d + 8) + 5 := by
  have hd1 : d - 1 ≤ d := Nat.sub_le d 1
  simp only [rHyperplaneOfPoints, ramSteps_bind]
  have hM : ramSteps (rTabulate (d - 1) (fun r =>
      rTabulate d (fun j => rSub (pts ⟨r.1 + 1, by omega⟩ j) (pts ⟨0, hd⟩ j)))) ≤
      (d - 1) * (d * 1) := by
    apply ramSteps_rTabulate_le
    intro r
    exact ramSteps_rTabulate_le (c := 1) fun _ => by simp [ramSteps_rSub]
  have hL := ramSteps_rLineOfSystem_le (ramEval (rTabulate (d - 1) (fun r =>
    rTabulate d (fun j => rSub (pts ⟨r.1 + 1, by omega⟩ j) (pts ⟨0, hd⟩ j))))) (fun _ => 0)
  cases ramEval (rLineOfSystem _ (fun _ => 0)) with
  | none => simp; nlinarith
  | some pv =>
    simp only [ramSteps_bind, ramSteps_ite, ramSteps_pure, ramSteps_rNorm, ramSteps_rEq,
      ramSteps_rDot, ramSteps_rStep]
    split_ifs
    · nlinarith
    · have hu : ramSteps (rTabulate d (fun j => rDiv (pv.2 j) (ramEval (rNorm pv.2)))) ≤ d * 1 :=
        ramSteps_rTabulate_le (c := 1) fun _ => by simp [ramSteps_rDiv]
      nlinarith

public theorem ramEval_rHyperplaneOfPoints_of_indep {d : ℕ} (hd : 1 ≤ d)
    {pts : Fin d → Point d} (hind : AffineIndependent ℝ pts) :
    ∃ rep : HyperplaneRep d,
      ramEval (rHyperplaneOfPoints hd pts) = some rep ∧
      rep.toAffineSubspace = affineSpan ℝ (Set.range pts) := by
  let p0 := pts ⟨0, hd⟩
  let M : Fin (d - 1) → Fin d → ℝ := fun r j => pts ⟨r.1 + 1, by omega⟩ j - p0 j
  have hrows : RowsLinearIndependent M := by
    intro c hc
    have hind_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ pts ⟨0, hd⟩).mp hind
    rw [Fintype.linearIndependent_iff] at hind_vsub
    let g : {i : Fin d // i ≠ ⟨0, hd⟩} → ℝ := fun i => c ⟨i.1.1 - 1, by
      have hne : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h)
      omega⟩
    have hg0 : ∑ i : {i : Fin d // i ≠ ⟨0, hd⟩}, g i • (pts i.1 -ᵥ p0) = 0 := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, ← hc j]
      let e : {i : Fin d // i ≠ ⟨0, hd⟩} ≃ Fin (d - 1) :=
        { toFun := fun i => ⟨i.1.1 - 1, by
            have hne : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h); omega⟩
          invFun := fun r => ⟨⟨r.1 + 1, by omega⟩, fun h => by
            have := congrArg Fin.val h; dsimp at this; omega⟩
          left_inv := fun ⟨⟨k, hk⟩, hne⟩ => by
            apply Subtype.ext; apply Fin.ext
            have hne' : k ≠ 0 := fun h => hne (Fin.ext h); dsimp; omega
          right_inv := fun ⟨r, hr⟩ => by apply Fin.ext; dsimp }
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl
      intro r _
      simp only [e, g, vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, M,
        Equiv.coe_fn_symm_mk]
      have hidx : r.1 + 1 - 1 = r.1 := Nat.add_sub_cancel r.1 1
      simp [hidx]
    funext r
    have := hind_vsub g hg0 ⟨⟨r.1 + 1, by omega⟩, fun h => by
      have := congrArg Fin.val h; dsimp at this; omega⟩
    simpa [g] using this
  obtain ⟨p₀, v, hline, hv_ne, hline_spec⟩ :=
    ramEval_rLineOfSystem_of_rowsIndep hd (b := fun _ => 0) hrows
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hnorm_ne : ‖v‖ ≠ 0 := ne_of_gt hnorm_pos
  let u : Point d := WithLp.toLp 2 (fun j => v j / ‖v‖)
  have hu_eq : u = ‖v‖⁻¹ • v := by
    ext j; simp [u, div_eq_inv_mul]
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_ne]
  let rep : HyperplaneRep d := ⟨u, hu_norm, inner ℝ u p0⟩
  have hM_eval : ramEval (rTabulate (d - 1) (fun r =>
      rTabulate d (fun j => rSub (pts ⟨r.1 + 1, by omega⟩ j) (pts ⟨0, hd⟩ j)))) = M := by
    simp only [ramEval_rTabulate, ramEval_rSub, M, p0]
  have hrep_eval : ramEval (rHyperplaneOfPoints hd pts) = some rep := by
    unfold rHyperplaneOfPoints
    simp only [ramEval_bind]
    rw [hM_eval, hline]
    simp only [ramEval_bind, ramEval_rNorm]
    have hnotZ : ramEval (rEq ‖v‖ 0) = false := (ramEval_rEq_eq_false _ _).mpr hnorm_ne
    rw [hnotZ]
    simp only [Bool.false_eq_true, ↓reduceIte, ramEval_bind, ramEval_pure,
      ramEval_rTabulate, ramEval_rDiv, hu_norm, ↓reduceDIte, rep, u, p0]
    congr 1
    apply HyperplaneRep.ext
    · rfl
    · exact ramEval_rDot_inner u (pts ⟨0, hd⟩)
  refine ⟨rep, hrep_eval, ?_⟩
  have hv_sol : ∀ r : Fin (d - 1), ∑ j : Fin d, M r j * v j = 0 := by
    have h1 := (hline_spec (p₀ + (1 : ℝ) • v)).mpr ⟨1, rfl⟩
    have h0 := (hline_spec (p₀ + (0 : ℝ) • v)).mpr ⟨0, rfl⟩
    intro r
    have hr1 := h1 r
    have hr0 := h0 r
    have hdiff : ∑ j : Fin d, M r j * (p₀ + (1 : ℝ) • v) j -
        ∑ j : Fin d, M r j * (p₀ + (0 : ℝ) • v) j = 0 := by
      rw [hr1, hr0, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpts_in : ∀ i : Fin d, pts i ∈ rep.toAffineSubspace := by
    intro i
    rw [HyperplaneRep.mem_toAffineSubspace_iff]
    change inner ℝ u (pts i) = inner ℝ u p0
    by_cases hi0 : i.1 = 0
    · have : i = ⟨0, hd⟩ := Fin.ext hi0
      rw [this]
    · let r : Fin (d - 1) := ⟨i.1 - 1, by omega⟩
      have hi_eq : (⟨r.1 + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp [r]; omega)
      have hsub : inner ℝ u (pts i - p0) = 0 := by
        rw [hu_eq, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply]
        have hsum : ∑ j : Fin d, inner ℝ (v j) ((pts i - p0) j) = 0 := by
          have := hv_sol r
          rw [← this]
          apply Finset.sum_congr rfl
          intro j _
          simp only [M, hi_eq, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        rw [hsum, mul_zero]
      rw [inner_sub_right, sub_eq_zero] at hsub
      exact hsub
  have hle : affineSpan ℝ (Set.range pts) ≤ rep.toAffineSubspace :=
    affineSpan_le.mpr (by rintro _ ⟨i, rfl⟩; exact hpts_in i)
  have hdim1 : Module.finrank ℝ (affineSpan ℝ (Set.range pts)).direction = d - 1 := by
    rw [direction_affineSpan]
    exact hind.finrank_vectorSpan (by rw [Fintype.card_fin]; omega)
  have hdim2 : Module.finrank ℝ rep.toAffineSubspace.direction = d - 1 := rep.finrank_direction
  have hdir_eq : (affineSpan ℝ (Set.range pts)).direction = rep.toAffineSubspace.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hdim1, hdim2])
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
    ⟨p0, subset_affineSpan ℝ _ ⟨⟨0, hd⟩, rfl⟩⟩ hle).symm

end Papers.arxiv_2411_06114
