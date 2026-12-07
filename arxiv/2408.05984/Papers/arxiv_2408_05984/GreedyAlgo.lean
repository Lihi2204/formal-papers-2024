module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Dun Qiu, "On a family of
   universal cycles for multi-dimensional permutations", arXiv:2408.05984,
   https://arxiv.org/abs/2408.05984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05984.Extension
import Mathlib.Tactic.FinCases

/-!
# Greedy Construction of Universal Words for Multi-Dimensional Permutations

This module formalizes the greedy algorithm constructing the universal word $U'_{d;n}$ and its
termination characterization from Section 2 of Sergey Kitaev and Dun Qiu, *"On a family of
universal cycles for multi-dimensional permutations"* (`arXiv:2408.05984`), under standard Lean
axioms:

1. **Column and permutation reindexing**:
   `reindexCols` and `reindexPerm` transport $(d - 1) \times m$ word matrices and $d$-dimensional
   $m$-permutations along propositional length equalities $m = m'$ (such as $(n - 1) + 1 = n$ for
   $n \ge 2$), commuting with row-wise reduced form (`reindexCols_red`) and preserving the
   identity permutation (`reindexPerm_identity`).
2. **Greedy algorithm state transition**:
   `greedyInit` initializes $U'_{d;n,0} := I_{d;n-1}$; `greedyStepOpt` selects the lexicographically
   smallest extension index $i \in \{0, \dots, n^{d-1} - 1\}$ of the $(n - 1)$-column suffix
   $\Pi_{k+1} \cdots \Pi_{k+n-1}$ whose reduced form does not yet appear among the $k$ existing
   length-$n$ reduced windows of $U'_{d;n,k}$, appending its last column $B$ via
   $C_B(\Pi_1 \cdots \Pi_{k+n-1}) B$; and `greedyState`, `greedyActive`, `greedyMat`, and
   `greedyTerminatesAt` package the iterated construction and termination condition.
3. **Window invariants and termination criterion**:
   `sigma`, `sigmaPrime`, and `occCountJ` formalize $\sigma_k$, $\sigma'_k$, and the occurrence
   count $J_k = |\{0 \le j \le k : \sigma'_j = \sigma'_k\}|$. We prove row distinctness
   (`greedyMat_hasDistinctRows`), stability of reduced forms of earlier windows under right
   extension (`greedyMat_window_stabilizes`), pairwise distinctness of length-$n$ reduced windows
   (`sigma_injOn`), the exact prefix invariant that extensions `< J_k - 1` have already been used
   (`greedy_occCountJ_invariant`), the termination characterizations
   `greedy_terminatesAt_iff_occCountJ` ($J_k = n^{d-1} + 1$) and
   `greedy_terminatesAt_iff_sigma_eq_identity` ($\sigma_k = I_{d;n}$), existence and uniqueness
   of the termination step (`exists_unique_greedyTerminatesAt`), and the concrete counterexample
   `errata_termination_occCountJ_fin2_fin2` at $d = n = 2$.

## Main declarations

- `reindexCols`, `reindexPerm`, `reindexCols_red`, `reindexPerm_identity`
- `greedyInit`, `greedyStepOpt`, `greedyState`, `greedyActive`, `greedyMat`, `greedyTerminatesAt`
- `sigma`, `sigmaPrime`, `occCountJ`
- `greedyMat_hasDistinctRows`, `greedyMat_window_stabilizes`, `sigma_injOn`,
  `greedy_occCountJ_invariant`
- `greedy_terminatesAt_iff_occCountJ`, `greedy_terminatesAt_iff_sigma_eq_identity`,
  `exists_unique_greedyTerminatesAt`, `errata_termination_occCountJ_fin2_fin2`
-/

public section

namespace Papers.arxiv_2408_05984

open Finset

section Reindexing

/-- Reindex the columns of an $r \times m$ word matrix along a length equality `h : m = m'`. -/
@[expose] def reindexCols {r m m' : ℕ} (h : m = m') (M : WordMatrix r m ℕ) : WordMatrix r m' ℕ :=
  fun j i ↦ M j (i.cast h.symm)

lemma reindexCols_def {r m m' : ℕ} (h : m = m') (M : WordMatrix r m ℕ) :
    reindexCols h M = fun j i ↦ M j (i.cast h.symm) := by rfl

@[simp, grind =]
theorem reindexCols_apply {r m m' : ℕ} (h : m = m') (M : WordMatrix r m ℕ)
    (j : Fin r) (i : Fin m') :
    reindexCols h M j i = M j (i.cast h.symm) := by rfl

/-- Reindex the entries and indices of a $d$-dimensional $m$-permutation along `h : m = m'`. -/
def reindexPerm {d m m' : ℕ} (h : m = m') (P : MultiDimPerm d m) : MultiDimPerm d m' :=
  fun j ↦ (finCongr h).permCongr (P j)

lemma reindexPerm_def {d m m' : ℕ} (h : m = m') (P : MultiDimPerm d m) :
    reindexPerm h P = fun j ↦ (finCongr h).permCongr (P j) := by rfl

@[simp, grind =]
theorem reindexPerm_apply {d m m' : ℕ} (h : m = m') (P : MultiDimPerm d m)
    (j : Fin (d - 1)) (i : Fin m') :
    reindexPerm h P j i = (P j (i.cast h.symm)).cast h := by rfl

@[simp]
theorem reindexPerm_symm_apply {d m m' : ℕ} (h : m = m') (P : MultiDimPerm d m) :
    reindexPerm h.symm (reindexPerm h P) = P := by
  funext j
  apply Equiv.Perm.ext
  intro i
  simp

theorem reindexPerm_injective {d m m' : ℕ} (h : m = m') :
    Function.Injective (@reindexPerm d m m' h) := by
  intro P₁ P₂ hp
  rw [← reindexPerm_symm_apply h P₁, ← reindexPerm_symm_apply h P₂, hp]

/-- Row-wise reduced form commutes with column reindexing along `h : m = m'`. -/
theorem reindexCols_red {d m m' : ℕ} (h : m = m') (M : WordMatrix (d - 1) m ℕ) :
    (reindexCols h M).red = reindexPerm h M.red := by
  symm
  apply WordMatrix.eq_red_of_lt_iff
  intro j i₁ i₂
  simp only [reindexPerm_apply, reindexCols_apply]
  exact WordMatrix.red_apply_lt_iff M j (i₁.cast h.symm) (i₂.cast h.symm)

/-- Reindexing the identity $d$-dimensional permutation along `h : m = m'` yields the identity
$d$-dimensional $m'$-permutation. -/
@[simp]
theorem reindexPerm_identity (d : ℕ) {m m' : ℕ} (h : m = m') :
    reindexPerm h (MultiDimPerm.identity d m) = MultiDimPerm.identity d m' := by
  funext j
  apply Equiv.Perm.ext
  intro i
  simp

theorem reindexCols_hasDistinctRows {r m m' : ℕ} (h : m = m') {M : WordMatrix r m ℕ}
    (hM : M.HasDistinctRows) :
    (reindexCols h M).HasDistinctRows := by
  intro j i₁ i₂ heq
  have hcast := hM j heq
  exact Fin.ext (by simpa [Fin.ext_iff] using hcast)

end Reindexing

section GreedyAlgorithmDefinitions

/-- Initial $(d - 1) \times (0 + (n - 1))$ word matrix $U'_{d;n,0} := I_{d;n-1}$ of the greedy
algorithm. -/
@[expose] def greedyInit (d n : ℕ) : WordMatrix (d - 1) (0 + (n - 1)) ℕ :=
  reindexCols (Nat.zero_add (n - 1)).symm (MultiDimPerm.identity d (n - 1)).toWordMatrix

lemma greedyInit_def (d n : ℕ) :
    greedyInit d n =
      reindexCols (Nat.zero_add (n - 1)).symm (MultiDimPerm.identity d (n - 1)).toWordMatrix := by
  rfl

theorem greedyInit_hasDistinctRows (d n : ℕ) : (greedyInit d n).HasDistinctRows := by
  exact reindexCols_hasDistinctRows _ (MultiDimPerm.identity d (n - 1)).hasDistinctRows_toWordMatrix

/-- Single greedy step attempting to extend a $(d - 1) \times (k + (n - 1))$ matrix `M` by the
lexicographically first extension of its $(n - 1)$-column suffix whose reduced form does not yet
appear among the $k$ length-$n$ reduced windows of `M`. Returns `none` at termination. -/
@[expose] noncomputable def greedyStepOpt (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (M : WordMatrix (d - 1) (k + (n - 1)) ℕ) :
    Option (WordMatrix (d - 1) (k + 1 + (n - 1)) ℕ) :=
  let suffix : WordMatrix (d - 1) (n - 1) ℕ := M.window k (n - 1) (by omega)
  let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
  let valid : Finset (Fin (n ^ (d - 1))) :=
    Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
      ∀ j : Fin k,
        (M.window j.1 n (by omega)).red ≠ reindexPerm (by omega) (suffix.extend (eIdx idx)).red
  if hne : valid.Nonempty then
    let idx₀ := valid.min' hne
    some (reindexCols (by omega) (M.extendWith (suffix.extendCol (eIdx idx₀))))
  else
    none

/-- Combined `(active, matrix)` state of the greedy algorithm at step `k`. -/
@[expose] noncomputable def greedyState (d n : ℕ) (hn : 2 ≤ n) :
    (k : ℕ) → Bool × WordMatrix (d - 1) (k + (n - 1)) ℕ
  | 0 => (true, greedyInit d n)
  | k + 1 =>
    let prev := greedyState d n hn k
    if prev.1 then
      match greedyStepOpt d n hn k prev.2 with
      | some M' => (true, M')
      | none => (false, reindexCols (by omega) (prev.2.extendWith (fun _ ↦ 0)))
    else
      (false, reindexCols (by omega) (prev.2.extendWith (fun _ ↦ 0)))

/-- Boolean flag indicating whether the greedy algorithm has reached step `k` without
terminating earlier. -/
@[expose] noncomputable def greedyActive (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) : Bool :=
  (greedyState d n hn k).1

/-- Matrix $U'_{d;n,k}$ maintained by the greedy algorithm at step `k`. -/
@[expose] noncomputable def greedyMat (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    WordMatrix (d - 1) (k + (n - 1)) ℕ :=
  (greedyState d n hn k).2

/-- Predicate asserting that the greedy algorithm reaches step `k` and terminates at step `k`. -/
@[expose] def greedyTerminatesAt (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) : Prop :=
  greedyActive d n hn k = true ∧ greedyStepOpt d n hn k (greedyMat d n hn k) = none

@[simp]
theorem greedyActive_zero (d n : ℕ) (hn : 2 ≤ n) : greedyActive d n hn 0 = true := by rfl

@[simp]
theorem greedyMat_zero (d n : ℕ) (hn : 2 ≤ n) : greedyMat d n hn 0 = greedyInit d n := by rfl

private lemma greedyState_succ (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    greedyState d n hn (k + 1) =
      if greedyActive d n hn k then
        match greedyStepOpt d n hn k (greedyMat d n hn k) with
        | some M' => (true, M')
        | none => (false, reindexCols (by omega) ((greedyMat d n hn k).extendWith (fun _ ↦ 0)))
      else
        (false, reindexCols (by omega) ((greedyMat d n hn k).extendWith (fun _ ↦ 0))) := rfl

private lemma greedyActive_of_succ {d n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    (hact : greedyActive d n hn (k + 1) = true) :
    greedyActive d n hn k = true := by
  have hact' : (greedyState d n hn (k + 1)).1 = true := hact
  rw [greedyState_succ] at hact'
  by_cases hk : greedyActive d n hn k = true
  · exact hk
  · simp [hk] at hact'

private lemma greedyActive_of_le {d n : ℕ} {hn : 2 ≤ n} {j k : ℕ} (hjk : j ≤ k)
    (hact : greedyActive d n hn k = true) :
    greedyActive d n hn j = true := by
  induction hjk with
  | refl => exact hact
  | step _ ih => exact ih (greedyActive_of_succ hact)

private lemma greedyStepOpt_eq_some_of_active_succ {d n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    (hact : greedyActive d n hn (k + 1) = true) :
    greedyStepOpt d n hn k (greedyMat d n hn k) = some (greedyMat d n hn (k + 1)) := by
  have hk := greedyActive_of_succ hact
  have hact' : (greedyState d n hn (k + 1)).1 = true := hact
  rw [greedyState_succ] at hact'
  simp only [hk, ↓reduceIte] at hact'
  cases hstep : greedyStepOpt d n hn k (greedyMat d n hn k) with
  | none =>
    rw [hstep] at hact'
    simp at hact'
  | some M' =>
    have hmat : greedyMat d n hn (k + 1) = M' := by
      change (greedyState d n hn (k + 1)).2 = M'
      rw [greedyState_succ]
      simp [hk, hstep]
    exact congrArg some hmat.symm

private lemma greedyState_succ_of_step_some {d n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    (hk : greedyActive d n hn k = true) {M' : WordMatrix (d - 1) (k + 1 + (n - 1)) ℕ}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = some M') :
    greedyActive d n hn (k + 1) = true ∧ greedyMat d n hn (k + 1) = M' := by
  unfold greedyActive greedyMat
  rw [greedyState_succ]
  simp [hk, hstep]

private lemma greedyActive_succ_false_of_step_none {d n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = none) :
    greedyActive d n hn (k + 1) = false := by
  unfold greedyActive
  rw [greedyState_succ]
  by_cases hk : greedyActive d n hn k = true
  · simp [hk, hstep]
  · simp [hk]

/-- The $k$-th length-$n$ reduced window $\sigma_k := \mathrm{red}(\Pi_k \cdots \Pi_{k+n-1})$
($1 \le k$). -/
@[expose] noncomputable def sigma (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) : MultiDimPerm d n :=
  ((greedyMat d n hn k).window (k - 1) n (by omega)).red

lemma sigma_def (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    sigma d n hn k hk = ((greedyMat d n hn k).window (k - 1) n (by omega)).red := by rfl

/-- The $(n - 1)$-column suffix reduced form
$\sigma'_k := \mathrm{red}(\Pi_{k+1} \cdots \Pi_{k+n-1})$ ($0 \le k$). -/
@[expose] noncomputable def sigmaPrime (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) : MultiDimPerm d (n - 1) :=
  ((greedyMat d n hn k).window k (n - 1) (by omega)).red

lemma sigmaPrime_def (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    sigmaPrime d n hn k = ((greedyMat d n hn k).window k (n - 1) (by omega)).red := by rfl

/-- The occurrence count $J_k := |\{0 \le j \le k : \sigma'_j = \sigma'_k\}|$. -/
noncomputable def occCountJ (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) : ℕ :=
  #{j ∈ Finset.range (k + 1) | sigmaPrime d n hn j = sigmaPrime d n hn k}

lemma occCountJ_def (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    occCountJ d n hn k =
      #{j ∈ Finset.range (k + 1) | sigmaPrime d n hn j = sigmaPrime d n hn k} := by rfl

end GreedyAlgorithmDefinitions

section WindowStabilizationAndStepAnalysis

private theorem WordMatrix.red_window_extendWith {r m : ℕ} (M : WordMatrix r m ℕ)
    (B : Fin r → ℕ) (j w : ℕ) (hjw : j + w ≤ m) :
    ((M.extendWith B).window j w (by omega)).red = (M.window j w hjw).red := by
  have hwin : (M.extendWith B).window j w (by omega) =
      fun r' i ↦ rowBump (B r') (M.window j w hjw r' i) := by
    funext r' i
    have hi : (⟨j + i.1, by omega⟩ : Fin (m + 1)) = (⟨j + i.1, by omega⟩ : Fin m).castSucc :=
      rfl
    simp only [WordMatrix.window_apply, hi, WordMatrix.extendWith_apply_castSucc]
  rw [hwin]
  apply WordMatrix.red_eq_red_of_lt_iff
  intro r' i₁ i₂
  exact (strictMono_rowBump (B r')).lt_iff_lt

private theorem WordMatrix.red_window_reindexCols_extendWith {r m m' : ℕ} (hm : m + 1 = m')
    (M : WordMatrix r m ℕ) (B : Fin r → ℕ) (j w : ℕ) (hjw : j + w ≤ m) :
    ((reindexCols hm (M.extendWith B)).window j w (by omega)).red = (M.window j w hjw).red := by
  have hwin : (reindexCols hm (M.extendWith B)).window j w (by omega) =
      (M.extendWith B).window j w (by omega) := by
    funext r' i
    rfl
  rw [hwin, WordMatrix.red_window_extendWith M B j w hjw]

private lemma greedyStepOpt_some_iff {d n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    {M : WordMatrix (d - 1) (k + (n - 1)) ℕ} :
    (greedyStepOpt d n hn k M).isSome ↔
      ∃ idx : Fin (n ^ (d - 1)),
        ∀ j : Fin k,
          (M.window j.1 n (by omega)).red ≠
            reindexPerm (by omega)
              ((M.window k (n - 1) (by omega)).extend
                (finCongr (by congr 1; omega) idx)).red := by
  dsimp only [greedyStepOpt]
  split_ifs with hne
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨idx, hidx⟩ := hne
    rw [Finset.mem_filter] at hidx
    exact ⟨idx, hidx.2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨idx, hidx⟩
    exact hne ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩⟩

private lemma greedyStepOpt_eq_some_structure {d n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    {M : WordMatrix (d - 1) (k + (n - 1)) ℕ}
    {M' : WordMatrix (d - 1) (k + 1 + (n - 1)) ℕ}
    (hstep : greedyStepOpt d n hn k M = some M') :
    let suffix := M.window k (n - 1) (by omega)
    let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
    let valid := Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
      ∀ j : Fin k,
        (M.window j.1 n (by omega)).red ≠ reindexPerm (by omega) (suffix.extend (eIdx idx)).red
    ∃ hne : valid.Nonempty,
      M' = reindexCols (by omega) (M.extendWith (suffix.extendCol (eIdx (valid.min' hne)))) := by
  dsimp only [greedyStepOpt] at hstep
  split_ifs at hstep with hne
  · cases hstep
    exact ⟨hne, rfl⟩

/-- Every matrix $U'_{d;n,k}$ reached by the greedy algorithm has distinct elements in each row. -/
theorem greedyMat_hasDistinctRows (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hact : greedyActive d n hn k = true) :
    (greedyMat d n hn k).HasDistinctRows := by
  induction k with
  | zero => exact greedyInit_hasDistinctRows d n
  | succ k ih =>
    have hk := greedyActive_of_succ hact
    have hstep := greedyStepOpt_eq_some_of_active_succ hact
    obtain ⟨_, hM'⟩ := greedyStepOpt_eq_some_structure hstep
    rw [hM']
    exact reindexCols_hasDistinctRows _ (WordMatrix.hasDistinctRows_extendWith (ih hk) _)

/-- Extending $U'_{d;n,k}$ to $U'_{d;n,k+1}$ preserves the row-wise reduced form of every
previously constructed window of width `w` (`j + w ≤ k + (n - 1)`). -/
theorem greedyMat_window_stabilizes_width (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hact : greedyActive d n hn (k + 1) = true) (j w : ℕ) (hjw : j + w ≤ k + (n - 1)) :
    ((greedyMat d n hn (k + 1)).window j w (by omega)).red =
      ((greedyMat d n hn k).window j w hjw).red := by
  have hstep := greedyStepOpt_eq_some_of_active_succ hact
  obtain ⟨_, hM'⟩ := greedyStepOpt_eq_some_structure hstep
  rw [hM']
  exact WordMatrix.red_window_reindexCols_extendWith _ _ _ j w hjw

/-- Extending $U'_{d;n,k}$ to $U'_{d;n,k+1}$ preserves the row-wise reduced form of every earlier
length-$n$ window (`j + n ≤ k + (n - 1)`). -/
theorem greedyMat_window_stabilizes (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hact : greedyActive d n hn (k + 1) = true) (j : ℕ) (hj : j + n ≤ k + (n - 1)) :
    ((greedyMat d n hn (k + 1)).window j n (by omega)).red =
      ((greedyMat d n hn k).window j n hj).red :=
  greedyMat_window_stabilizes_width d n hn k hact j n hj

private theorem greedyMat_window_stabilizes_le (d n : ℕ) (hn : 2 ≤ n) {m k : ℕ} (hmk : m ≤ k)
    (hact : greedyActive d n hn k = true) (j w : ℕ) (hjw : j + w ≤ m + (n - 1)) :
    ((greedyMat d n hn k).window j w (by omega)).red =
      ((greedyMat d n hn m).window j w hjw).red := by
  induction hmk with
  | refl => rfl
  | step hle ih =>
    rename_i k'
    have hk' : m ≤ k' := hle
    have hprev := greedyActive_of_succ hact
    rw [greedyMat_window_stabilizes_width d n hn k' hact j w (by omega), ih hprev]

private theorem greedyMat_sigma_eq_window {d n : ℕ} {hn : 2 ≤ n} {j k : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hact : greedyActive d n hn k = true) :
    ((greedyMat d n hn k).window (j - 1) n (by omega)).red = sigma d n hn j hj1 :=
  greedyMat_window_stabilizes_le d n hn hjk hact (j - 1) n (by omega)

private theorem greedyMat_sigmaPrime_eq_window {d n : ℕ} {hn : 2 ≤ n} {j k : ℕ} (hjk : j ≤ k)
    (hact : greedyActive d n hn k = true) :
    ((greedyMat d n hn k).window j (n - 1) (by omega)).red = sigmaPrime d n hn j :=
  greedyMat_window_stabilizes_le d n hn hjk hact j (n - 1) (by omega)

private theorem greedyMat_new_window_eq_extend (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    {M' : WordMatrix (d - 1) (k + 1 + (n - 1)) ℕ}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = some M') :
    let suffix := (greedyMat d n hn k).window k (n - 1) (by omega)
    let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
    let valid := Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
      ∀ j : Fin k,
        ((greedyMat d n hn k).window j.1 n (by omega)).red ≠
          reindexPerm (by omega) (suffix.extend (eIdx idx)).red
    ∃ hne : valid.Nonempty,
      M'.window k n (by omega) =
        reindexCols (by omega) (suffix.extend (eIdx (valid.min' hne))) := by
  obtain ⟨hne, hM'⟩ := greedyStepOpt_eq_some_structure hstep
  refine ⟨hne, ?_⟩
  funext r i
  have hi_lt : i.1 < n := i.2
  rw [hM']
  simp only [WordMatrix.window_apply, reindexCols_apply]
  by_cases hi : i.1 < n - 1
  · have hidx1 : Fin.cast (by omega : k + 1 + (n - 1) = k + (n - 1) + 1) ⟨k + i.1, by omega⟩ =
        (⟨k + i.1, by omega⟩ : Fin (k + (n - 1))).castSucc := by
      ext
      simp only [Fin.val_cast, Fin.val_castSucc]
    have hidx2 : i.cast (by omega : n = (n - 1) + 1) = (⟨i.1, hi⟩ : Fin (n - 1)).castSucc := by
      ext
      simp only [Fin.val_cast, Fin.val_castSucc]
    rw [hidx1, hidx2, WordMatrix.extendWith_apply_castSucc, WordMatrix.extend_apply_castSucc,
      WordMatrix.window_apply]
  · have hidx1 : Fin.cast (by omega : k + 1 + (n - 1) = k + (n - 1) + 1) ⟨k + i.1, by omega⟩ =
        Fin.last (k + (n - 1)) := by
      ext
      simp only [Fin.val_cast, Fin.val_last]
      omega
    have hidx2 : i.cast (by omega : n = (n - 1) + 1) = Fin.last (n - 1) := by
      ext
      simp only [Fin.val_cast, Fin.val_last]
      omega
    rw [hidx1, hidx2, WordMatrix.extendWith_apply_last, WordMatrix.extend_apply_last]

end WindowStabilizationAndStepAnalysis

section InvariantsAndLemma23

private noncomputable def usedExts (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (P : MultiDimPerm d (n - 1)) : Finset (Fin (n ^ (d - 1))) :=
  Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
    ∃ j : Fin k,
      ((greedyMat d n hn k).window j.1 n (by omega)).red =
        reindexPerm (by omega) (P.extend (finCongr (by congr 1; omega) idx))

private noncomputable def occBefore (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (P : MultiDimPerm d (n - 1)) : ℕ :=
  #{j ∈ Finset.range k | sigmaPrime d n hn j = P}

private lemma occCountJ_eq_occBefore_succ (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    occCountJ d n hn k = occBefore d n hn k (sigmaPrime d n hn k) + 1 := by
  rw [occCountJ_def, occBefore, Finset.range_add_one, Finset.filter_insert]
  simp

private lemma occBefore_succ_eq (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) (P : MultiDimPerm d (n - 1)) :
    occBefore d n hn (k + 1) P =
      occBefore d n hn k P + if sigmaPrime d n hn k = P then 1 else 0 := by
  rw [occBefore, occBefore, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma min'_filter_ge_of_lt {B c : ℕ} (hc : c < B) :
    (Finset.univ.filter (fun idx : Fin B ↦ c ≤ idx.1)).min'
        ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ =
      ⟨c, hc⟩ := by
  let S := Finset.univ.filter (fun idx : Fin B ↦ c ≤ idx.1)
  have hne : S.Nonempty := ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  apply le_antisymm
  · exact Finset.min'_le S ⟨c, hc⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  · apply Finset.le_min' S
    intro idx hidx
    exact (Finset.mem_filter.mp hidx).2

private theorem greedy_usedExts_and_inj_invariant (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hact : greedyActive d n hn k = true) :
    Set.InjOn
        (fun j : ℕ ↦
          if hj : j < k then ((greedyMat d n hn k).window j n (by omega)).red
          else MultiDimPerm.identity d n)
        (Set.Iio k) ∧
      ∀ P : MultiDimPerm d (n - 1),
        occBefore d n hn k P ≤ n ^ (d - 1) ∧
          usedExts d n hn k P =
            Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦ idx.1 < occBefore d n hn k P) := by
  induction k with
  | zero =>
    refine ⟨?_, fun P ↦ ⟨Nat.zero_le _, ?_⟩⟩
    · intro j hj
      simp at hj
    · ext idx
      simp [usedExts, occBefore]
  | succ k ih =>
    have hk := greedyActive_of_succ hact
    obtain ⟨hinj_k, hused_k⟩ := ih hk
    have hstep := greedyStepOpt_eq_some_of_active_succ hact
    obtain ⟨hne, hwin_new⟩ := greedyMat_new_window_eq_extend d n hn k hstep
    let suffix := (greedyMat d n hn k).window k (n - 1) (by omega)
    let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
    let P₀ : MultiDimPerm d (n - 1) := sigmaPrime d n hn k
    have hP₀_eq : suffix.red = P₀ := rfl
    have hdist_suffix : suffix.HasDistinctRows := by
      intro r i₁ i₂ heq
      have hrow := greedyMat_hasDistinctRows d n hn k hk r heq
      exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
    let valid := Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
      ∀ j : Fin k,
        ((greedyMat d n hn k).window j.1 n (by omega)).red ≠
          reindexPerm (by omega) (suffix.extend (eIdx idx)).red
    have hvalid_eq : valid =
        Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦ occBefore d n hn k P₀ ≤ idx.1) := by
      ext idx
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnotmem : idx ∉ usedExts d n hn k P₀ ↔ occBefore d n hn k P₀ ≤ idx.1 := by
        rw [(hused_k P₀).2]
        simp
      rw [← hnotmem, usedExts]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      refine ⟨fun hall j heq ↦ hall j ?_, fun hall j heq ↦ hall j ?_⟩
      · rw [heq, WordMatrix.red_extend_eq_red_extend hdist_suffix, hP₀_eq, MultiDimPerm.extend_def]
      · rw [heq, ← hP₀_eq, MultiDimPerm.extend_def,
          ← WordMatrix.red_extend_eq_red_extend hdist_suffix]
    let idx₀ : Fin (n ^ (d - 1)) := valid.min' hne
    have hidx₀_mem : idx₀ ∈ valid := Finset.min'_mem valid hne
    have hocc_lt : occBefore d n hn k P₀ < n ^ (d - 1) := by
      rw [hvalid_eq] at hidx₀_mem
      have hle : occBefore d n hn k P₀ ≤ idx₀.1 := (Finset.mem_filter.mp hidx₀_mem).2
      exact lt_of_le_of_lt hle idx₀.2
    have hidx₀_val : idx₀.1 = occBefore d n hn k P₀ := by
      have hmin_eq : valid.min' hne =
          (Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦ occBefore d n hn k P₀ ≤ idx.1)).min'
            ⟨⟨occBefore d n hn k P₀, hocc_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ := by
        simp_rw [hvalid_eq]
      change (valid.min' hne).1 = _
      rw [hmin_eq, min'_filter_ge_of_lt hocc_lt]
    have hwin_new' : (greedyMat d n hn (k + 1)).window k n (by omega) =
        reindexCols (by omega) (suffix.extend (eIdx idx₀)) := hwin_new
    have hnew_red : ((greedyMat d n hn (k + 1)).window k n (by omega)).red =
        reindexPerm (by omega) (P₀.extend (eIdx idx₀)) := by
      rw [hwin_new', reindexCols_red, WordMatrix.red_extend_eq_red_extend hdist_suffix, hP₀_eq]
      rfl
    have hnot_prev : ∀ j : Fin k,
        ((greedyMat d n hn k).window j.1 n (by omega)).red ≠
          reindexPerm (by omega) (P₀.extend (eIdx idx₀)) := by
      intro j heq
      have hmem := (Finset.mem_filter.mp hidx₀_mem).2 j
      apply hmem
      rw [heq, WordMatrix.red_extend_eq_red_extend hdist_suffix, hP₀_eq, MultiDimPerm.extend_def]
    refine ⟨?_, ?_⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Set.mem_Iio] at hj₁ hj₂
      simp only [hj₁, hj₂, ↓reduceDIte] at heq
      rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · by_cases hj₂k : j₂ = k
        · subst j₂
          rw [greedyMat_window_stabilizes d n hn k hact j₁ (by omega), hnew_red] at heq
          exact absurd heq (hnot_prev ⟨j₁, hlt⟩)
        · have hj₁' : j₁ < k := by omega
          have hj₂' : j₂ < k := by omega
          rw [greedyMat_window_stabilizes d n hn k hact j₁ (by omega),
            greedyMat_window_stabilizes d n hn k hact j₂ (by omega)] at heq
          exact hinj_k hj₁' hj₂' (by simp only [hj₁', hj₂', ↓reduceDIte]; exact heq)
      · rfl
      · by_cases hj₁k : j₁ = k
        · subst j₁
          rw [greedyMat_window_stabilizes d n hn k hact j₂ (by omega), hnew_red] at heq
          exact absurd heq.symm (hnot_prev ⟨j₂, hgt⟩)
        · have hj₁' : j₁ < k := by omega
          have hj₂' : j₂ < k := by omega
          rw [greedyMat_window_stabilizes d n hn k hact j₁ (by omega),
            greedyMat_window_stabilizes d n hn k hact j₂ (by omega)] at heq
          exact hinj_k hj₁' hj₂' (by simp only [hj₁', hj₂', ↓reduceDIte]; exact heq)
    · intro P
      rw [occBefore_succ_eq]
      by_cases hPP₀ : P = P₀
      · subst P
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        refine ⟨by omega, ?_⟩
        ext idx
        simp only [usedExts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj⟩
          by_cases hjk : j.1 < k
          · rw [greedyMat_window_stabilizes d n hn k hact j.1 (by omega)] at hj
            have hmem : idx ∈ usedExts d n hn k P₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.1, hjk⟩, hj⟩
            rw [(hused_k P₀).2] at hmem
            have hlt := (Finset.mem_filter.mp hmem).2
            omega
          · have hjeq : j.1 = k := by omega
            have hwin_eq : ((greedyMat d n hn (k + 1)).window j.1 n (by omega)).red =
                ((greedyMat d n hn (k + 1)).window k n (by omega)).red := by
              congr 1
              funext r i
              simp [WordMatrix.window_apply, hjeq]
            rw [hwin_eq, hnew_red] at hj
            have hext := P₀.extend_injective (reindexPerm_injective _ hj)
            have hidx_eq : idx = idx₀ := (eIdx.injective hext).symm
            rw [hidx_eq, hidx₀_val]
            omega
        · intro hlt
          by_cases hlt_prev : idx.1 < occBefore d n hn k P₀
          · have hmem : idx ∈ Finset.univ.filter
                (fun i : Fin (n ^ (d - 1)) ↦ i.1 < occBefore d n hn k P₀) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_prev⟩
            rw [← (hused_k P₀).2] at hmem
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hmem).2
            refine ⟨⟨j.1, by omega⟩, ?_⟩
            rw [greedyMat_window_stabilizes d n hn k hact j.1 (by omega)]
            exact hj
          · have hidx_eq : idx = idx₀ := Fin.ext (by omega)
            subst idx
            exact ⟨⟨k, Nat.lt_succ_self k⟩, hnew_red⟩
      · have hne_symm : P₀ ≠ P := Ne.symm hPP₀
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_symm), add_zero]
        refine ⟨(hused_k P).1, ?_⟩
        rw [← (hused_k P).2]
        ext idx
        simp only [usedExts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj⟩
          by_cases hjk : j.1 < k
          · rw [greedyMat_window_stabilizes d n hn k hact j.1 (by omega)] at hj
            exact ⟨⟨j.1, hjk⟩, hj⟩
          · have hjeq : j.1 = k := by omega
            have hwin_eq : ((greedyMat d n hn (k + 1)).window j.1 n (by omega)).red =
                ((greedyMat d n hn (k + 1)).window k n (by omega)).red := by
              congr 1
              funext r i
              simp [WordMatrix.window_apply, hjeq]
            rw [hwin_eq, hnew_red] at hj
            have hext := reindexPerm_injective _ hj
            have hpref0 := congrArg
              (fun Q : MultiDimPerm d ((n - 1) + 1) ↦
                (Q.toWordMatrix.window 0 (n - 1) (by omega)).red) hext
            rw [MultiDimPerm.red_window_zero_extend, MultiDimPerm.red_window_zero_extend] at hpref0
            exact absurd hpref0 hne_symm
        · rintro ⟨j, hj⟩
          refine ⟨⟨j.1, by omega⟩, ?_⟩
          rw [greedyMat_window_stabilizes d n hn k hact j.1 (by omega)]
          exact hj

/-- All $k$ reduced windows of $n$ consecutive columns in $U'_{d;n,k}$ are pairwise distinct. -/
theorem sigma_injOn (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hact : greedyActive d n hn k = true) :
    Set.InjOn
      (fun j : ℕ ↦
        if hj : j < k then ((greedyMat d n hn k).window j n (by omega)).red
        else MultiDimPerm.identity d n)
      (Set.Iio k) :=
  (greedy_usedExts_and_inj_invariant d n hn k hact).1

/-- Core invariant for the occurrence count $J_k$: at every active step `k`,
$1 \le J_k \le n^{d-1} + 1$, the used extensions of $\sigma'_k$ in $U'_{d;n,k}$ are precisely those
with index $< J_k - 1$, and whenever $J_k \le n^{d-1}$ the algorithm advances to $k + 1$ with
$\sigma_{k+1}$ equal to the $(J_k - 1)$-st extension of $\sigma'_k$. -/
theorem greedy_occCountJ_invariant (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hact : greedyActive d n hn k = true) :
    (1 ≤ occCountJ d n hn k ∧ occCountJ d n hn k ≤ n ^ (d - 1) + 1) ∧
      (Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
        ∃ j : Fin k,
          ((greedyMat d n hn k).window j.1 n (by omega)).red =
            reindexPerm (by omega)
              ((sigmaPrime d n hn k).extend (finCongr (by congr 1; omega) idx))) =
        (Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦ idx.1 < occCountJ d n hn k - 1) ∧
      (∀ hle : occCountJ d n hn k ≤ n ^ (d - 1),
        greedyActive d n hn (k + 1) = true ∧
          sigma d n hn (k + 1) (by omega) =
            reindexPerm (by omega)
              ((sigmaPrime d n hn k).extend
                (finCongr (by congr 1; omega)
                  ⟨occCountJ d n hn k - 1,
                    (by
                      have := Nat.one_le_pow (d - 1) n (by omega)
                      omega : occCountJ d n hn k - 1 < n ^ (d - 1))⟩))) := by
  obtain ⟨hocc_le, hused_eq⟩ :=
    (greedy_usedExts_and_inj_invariant d n hn k hact).2 (sigmaPrime d n hn k)
  refine ⟨?_, ?_, ?_⟩
  · rw [occCountJ_eq_occBefore_succ]
    omega
  · rw [occCountJ_eq_occBefore_succ, Nat.add_sub_cancel]
    exact hused_eq
  · intro hle
    have hocc_eq := occCountJ_eq_occBefore_succ d n hn k
    have hlt : occBefore d n hn k (sigmaPrime d n hn k) < n ^ (d - 1) := by omega
    let idxCand : Fin (n ^ (d - 1)) := ⟨occBefore d n hn k (sigmaPrime d n hn k), hlt⟩
    let suffix := (greedyMat d n hn k).window k (n - 1) (by omega)
    let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
    have hdist_suffix : suffix.HasDistinctRows := by
      intro r i₁ i₂ heq
      have hrow := greedyMat_hasDistinctRows d n hn k hact r heq
      exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
    have hnot_used : idxCand ∉ usedExts d n hn k (sigmaPrime d n hn k) := by
      rw [hused_eq]
      simp [idxCand]
    have hvalid_cand : ∀ j : Fin k,
        ((greedyMat d n hn k).window j.1 n (by omega)).red ≠
          reindexPerm (by omega) (suffix.extend (eIdx idxCand)).red := by
      intro j heq
      apply hnot_used
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, ?_⟩⟩
      rw [heq, WordMatrix.red_extend_eq_red_extend hdist_suffix]
      rfl
    have hsome : (greedyStepOpt d n hn k (greedyMat d n hn k)).isSome :=
      greedyStepOpt_some_iff.mpr ⟨idxCand, hvalid_cand⟩
    obtain ⟨M', hstep⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hact_succ, hmat_succ⟩ := greedyState_succ_of_step_some hact hstep
    obtain ⟨hne, hwin_new⟩ := greedyMat_new_window_eq_extend d n hn k hstep
    let valid := Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
      ∀ j : Fin k,
        ((greedyMat d n hn k).window j.1 n (by omega)).red ≠
          reindexPerm (by omega) (suffix.extend (eIdx idx)).red
    have hvalid_eq : valid =
        Finset.univ.filter
          (fun idx : Fin (n ^ (d - 1)) ↦ occBefore d n hn k (sigmaPrime d n hn k) ≤ idx.1) := by
      ext idx
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnotmem : idx ∉ usedExts d n hn k (sigmaPrime d n hn k) ↔
          occBefore d n hn k (sigmaPrime d n hn k) ≤ idx.1 := by
        rw [hused_eq]
        simp
      rw [← hnotmem, usedExts]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      refine ⟨fun hall j heq ↦ hall j ?_, fun hall j heq ↦ hall j ?_⟩
      · rw [heq, WordMatrix.red_extend_eq_red_extend hdist_suffix]
        rfl
      · rw [heq]
        exact congrArg (reindexPerm _) (WordMatrix.red_extend_eq_red_extend hdist_suffix (eIdx idx))
    have hmin_eq : valid.min' hne = idxCand := by
      have hmin_eq' : valid.min' hne =
          (Finset.univ.filter
            (fun idx : Fin (n ^ (d - 1)) ↦ occBefore d n hn k (sigmaPrime d n hn k) ≤ idx.1)).min'
              ⟨idxCand, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ := by
        simp_rw [hvalid_eq]
      rw [hmin_eq', min'_filter_ge_of_lt hlt]
    refine ⟨hact_succ, ?_⟩
    have hwin_sub : ((greedyMat d n hn (k + 1)).window (k + 1 - 1) n (by omega)).red =
        ((greedyMat d n hn (k + 1)).window k n (by omega)).red := by
      congr 1
    rw [sigma_def, hwin_sub, hmat_succ, hwin_new, hmin_eq,
      reindexCols_red, WordMatrix.red_extend_eq_red_extend hdist_suffix]
    have hfin_eq :
        (⟨occCountJ d n hn k - 1,
          (by
            have := Nat.one_le_pow (d - 1) n (by omega)
            omega : occCountJ d n hn k - 1 < n ^ (d - 1))⟩ : Fin (n ^ (d - 1))) = idxCand := by
      ext
      simp [idxCand, hocc_eq]
    rw [hfin_eq]
    rfl

/-- **Termination count criterion**: the greedy algorithm terminates at step `k` if and only if
$J_k = n^{d-1} + 1$. -/
theorem greedy_terminatesAt_iff_occCountJ (d n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hact : greedyActive d n hn k = true) :
    greedyTerminatesAt d n hn k ↔ occCountJ d n hn k = n ^ (d - 1) + 1 := by
  obtain ⟨⟨_, hle⟩, hused_eq, hstep_of_le⟩ := greedy_occCountJ_invariant d n hn k hact
  refine ⟨fun hterm ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    have hle' : occCountJ d n hn k ≤ n ^ (d - 1) := by omega
    have hsome : (greedyStepOpt d n hn k (greedyMat d n hn k)).isSome := by
      obtain ⟨hact_succ, _⟩ := hstep_of_le hle'
      rw [greedyStepOpt_eq_some_of_active_succ hact_succ]
      rfl
    rw [hterm.2] at hsome
    simp at hsome
  · refine ⟨hact, ?_⟩
    by_contra hne
    obtain ⟨M', hstep⟩ := Option.ne_none_iff_exists'.mp hne
    have hsome : (greedyStepOpt d n hn k (greedyMat d n hn k)).isSome := by
      rw [hstep]
      rfl
    obtain ⟨idx, hidx⟩ := greedyStepOpt_some_iff.mp hsome
    let suffix := (greedyMat d n hn k).window k (n - 1) (by omega)
    have hdist_suffix : suffix.HasDistinctRows := by
      intro r i₁ i₂ heq
      have hrow := greedyMat_hasDistinctRows d n hn k hact r heq
      exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
    have hnotmem : idx ∉ Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦
        ∃ j : Fin k,
          ((greedyMat d n hn k).window j.1 n (by omega)).red =
            reindexPerm (by omega)
              ((sigmaPrime d n hn k).extend (finCongr (by congr 1; omega) idx))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro j hwin
      apply hidx j
      rw [hwin, WordMatrix.red_extend_eq_red_extend hdist_suffix]
      rfl
    rw [hused_eq] at hnotmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq] at hnotmem
    have hlt := idx.2
    omega

private lemma sigmaPrime_zero (d n : ℕ) (hn : 2 ≤ n) :
    sigmaPrime d n hn 0 = MultiDimPerm.identity d (n - 1) := by
  rw [sigmaPrime_def, greedyMat_zero, greedyInit_def]
  have hwin : (reindexCols (Nat.zero_add (n - 1)).symm
      (MultiDimPerm.identity d (n - 1)).toWordMatrix).window 0 (n - 1) (by omega) =
      (MultiDimPerm.identity d (n - 1)).toWordMatrix := by
    funext r i
    simp [WordMatrix.window_apply, reindexCols_apply]
  rw [hwin, MultiDimPerm.red_toWordMatrix]

private lemma sigmaPrime_succ_of_sigma_eq_identity {d n : ℕ} {hn : 2 ≤ n} {k' : ℕ}
    (hact : greedyActive d n hn (k' + 1) = true)
    (hsig : sigma d n hn (k' + 1) (by omega) = MultiDimPerm.identity d n) :
    sigmaPrime d n hn (k' + 1) = MultiDimPerm.identity d (n - 1) := by
  have hwin : (greedyMat d n hn (k' + 1)).window (k' + 1) (n - 1) (by omega) =
      ((greedyMat d n hn (k' + 1)).window k' n (by omega)).window 1 (n - 1) (by omega) := by
    funext r i
    simp only [WordMatrix.window_apply]
    congr 1
    ext
    dsimp only
    omega
  rw [sigmaPrime_def, hwin, ← (MultiDimPerm.identity d (n - 1)).red_toWordMatrix]
  apply WordMatrix.red_eq_red_of_lt_iff
  intro r i₁ i₂
  have hdist : ((greedyMat d n hn (k' + 1)).window k' n (by omega)).HasDistinctRows := by
    intro r' a b heq
    have hrow := greedyMat_hasDistinctRows d n hn (k' + 1) hact r' heq
    exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
  have hred_lt : ((greedyMat d n hn (k' + 1)).window k' n (by omega)).red r ⟨1 + i₁.1, by omega⟩ <
      ((greedyMat d n hn (k' + 1)).window k' n (by omega)).red r ⟨1 + i₂.1, by omega⟩ ↔
      ((greedyMat d n hn (k' + 1)).window k' n (by omega)) r ⟨1 + i₁.1, by omega⟩ <
        ((greedyMat d n hn (k' + 1)).window k' n (by omega)) r ⟨1 + i₂.1, by omega⟩ :=
    WordMatrix.red_apply_lt_iff_of_injective (hdist r) _ _
  simp only [WordMatrix.window_apply] at hred_lt ⊢
  rw [← hred_lt]
  have hsig' : ((greedyMat d n hn (k' + 1)).window k' n (by omega)).red =
      MultiDimPerm.identity d n := by
    simpa [sigma_def] using hsig
  rw [hsig']
  simp

private lemma sigmaPrime_of_sigma_eq_identity {d n : ℕ} {hn : 2 ≤ n} {k' : ℕ}
    (hact : greedyActive d n hn (k' + 1) = true)
    (hsig : sigma d n hn (k' + 1) (by omega) = MultiDimPerm.identity d n) :
    sigmaPrime d n hn k' = MultiDimPerm.identity d (n - 1) := by
  have hk' := greedyActive_of_succ hact
  obtain ⟨⟨_, hle_k'⟩, _, hstep_k'⟩ := greedy_occCountJ_invariant d n hn k' hk'
  have hocc_le : occCountJ d n hn k' ≤ n ^ (d - 1) := by
    by_contra hgt
    have heq : occCountJ d n hn k' = n ^ (d - 1) + 1 := by omega
    have hterm := (greedy_terminatesAt_iff_occCountJ d n hn k' hk').mpr heq
    have hfalse := greedyActive_succ_false_of_step_none hterm.2
    rw [hfalse] at hact
    simp at hact
  obtain ⟨_, hsig_ext⟩ := hstep_k' hocc_le
  rw [hsig] at hsig_ext
  have hext_eq := @reindexPerm_injective d ((n - 1) + 1) n (by omega)
    (MultiDimPerm.identity d ((n - 1) + 1)) _
    ((reindexPerm_identity d (by omega : (n - 1) + 1 = n)).symm.trans hsig_ext)
  have hpref := congrArg
    (fun Q : MultiDimPerm d ((n - 1) + 1) ↦
      (Q.toWordMatrix.window 0 (n - 1) (by omega)).red) hext_eq
  rw [MultiDimPerm.red_window_zero_extend] at hpref
  have hid0 :
      ((MultiDimPerm.identity d ((n - 1) + 1)).toWordMatrix.window 0 (n - 1) (by omega)).red =
        MultiDimPerm.identity d (n - 1) := by
    symm
    apply WordMatrix.eq_red_of_lt_iff
    intro r i₁ i₂
    simp [WordMatrix.window_apply]
  rw [hid0] at hpref
  exact hpref.symm

private lemma sigma_eq_identity_implies_terminatesAt {d n : ℕ} {hn : 2 ≤ n} {k : ℕ} (hk : 1 ≤ k)
    (hact : greedyActive d n hn k = true)
    (hsig : sigma d n hn k hk = MultiDimPerm.identity d n) :
    greedyTerminatesAt d n hn k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk' := greedyActive_of_succ hact
  have hsp_k' := sigmaPrime_of_sigma_eq_identity hact hsig
  have hsp_succ := sigmaPrime_succ_of_sigma_eq_identity hact hsig
  obtain ⟨⟨_, hle_k'⟩, _, hstep_k'⟩ := greedy_occCountJ_invariant d n hn k' hk'
  have hocc_le : occCountJ d n hn k' ≤ n ^ (d - 1) := by
    by_contra hgt
    have heq : occCountJ d n hn k' = n ^ (d - 1) + 1 := by omega
    have hterm := (greedy_terminatesAt_iff_occCountJ d n hn k' hk').mpr heq
    have hfalse := greedyActive_succ_false_of_step_none hterm.2
    rw [hfalse] at hact
    simp at hact
  obtain ⟨_, hsig_ext⟩ := hstep_k' hocc_le
  rw [hsig, hsp_k'] at hsig_ext
  have hext_eq := @reindexPerm_injective d ((n - 1) + 1) n (by omega)
    (MultiDimPerm.identity d ((n - 1) + 1)) _
    ((reindexPerm_identity d (by omega : (n - 1) + 1 = n)).symm.trans hsig_ext)
  rw [← MultiDimPerm.extend_identity_last d (n - 1)] at hext_eq
  have hidx_eq := (MultiDimPerm.extend_injective _) hext_eq
  have hval_eq : occCountJ d n hn k' - 1 = n ^ (d - 1) - 1 := by
    have h1 := congrArg Fin.val hidx_eq
    simp only [finCongr_apply, Fin.val_cast] at h1
    have hpow_eq : (n - 1 + 1) ^ (d - 1) = n ^ (d - 1) := by
      congr 1
      omega
    omega
  have hpow_pos : 1 ≤ n ^ (d - 1) := Nat.one_le_pow (d - 1) n (by omega)
  have hocc_k' : occCountJ d n hn k' = n ^ (d - 1) := by omega
  have hocc_succ : occCountJ d n hn (k' + 1) = n ^ (d - 1) + 1 := by
    rw [occCountJ_eq_occBefore_succ, occBefore_succ_eq, hsp_succ, hsp_k']
    simp only [↓reduceIte]
    rw [occCountJ_eq_occBefore_succ, hsp_k'] at hocc_k'
    omega
  exact (greedy_terminatesAt_iff_occCountJ d n hn (k' + 1) hact).mpr hocc_succ

private lemma perm_card_lt_eq_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    #{a : Fin n | σ a < x} = x.1 := by
  have h1 : (Finset.univ.filter fun a : Fin n ↦ σ a < x) =
      Finset.univ.image (fun t : Fin x.1 ↦ σ.symm ⟨t.1, by omega⟩) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hlt ↦ ⟨⟨(σ a).1, hlt⟩, σ.symm_apply_apply a⟩, ?_⟩
    rintro ⟨t, rfl⟩
    simp only [Equiv.apply_symm_apply]
    exact t.2
  rw [h1, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by
    have h' := σ.symm.injective h
    exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h')),
    Finset.card_univ, Fintype.card_fin]

private lemma perm_zero_lt_iff_card_le {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (i' : Fin (n - 1)) :
    σ ⟨0, by omega⟩ < σ ⟨1 + i'.1, by omega⟩ ↔
      (σ ⟨0, by omega⟩).1 ≤
        #{a' : Fin (n - 1) | σ ⟨1 + a'.1, by omega⟩ < σ ⟨1 + i'.1, by omega⟩} := by
  let c := σ ⟨0, by omega⟩
  let y := σ ⟨1 + i'.1, by omega⟩
  have hcy : c ≠ y := σ.injective.ne (Fin.ne_of_val_ne (by dsimp only; omega))
  have hcy_val : c.1 ≠ y.1 := Fin.val_ne_of_ne hcy
  let S₀ : Finset (Fin n) := if c < y then {⟨0, by omega⟩} else ∅
  let S₁ : Finset (Fin n) :=
    (Finset.univ.filter fun a' : Fin (n - 1) ↦ σ ⟨1 + a'.1, by omega⟩ < y).image
      (fun a' : Fin (n - 1) ↦ (⟨1 + a'.1, by omega⟩ : Fin n))
  have hpart : (Finset.univ.filter fun a : Fin n ↦ σ a < y) = S₀ ∪ S₁ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₀, S₁,
      Finset.mem_image]
    by_cases ha0 : a.1 = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha_eq]
      split_ifs with hlt <;> simp [hlt, c, Fin.ext_iff]
    · let a' : Fin (n - 1) := ⟨a.1 - 1, by omega⟩
      have ha_eq : a = ⟨1 + a'.1, by omega⟩ := Fin.ext (by simp [a']; omega)
      have hnot0 : a ∉ (if c < y then ({⟨0, by omega⟩} : Finset (Fin n)) else ∅) := by
        split_ifs <;> simp [Fin.ext_iff, ha0]
      rw [or_iff_right hnot0]
      refine ⟨fun hlt ↦ ⟨a', by rw [← ha_eq]; exact hlt, ha_eq.symm⟩, ?_⟩
      rintro ⟨b', hlt, rfl⟩
      exact hlt
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    rcases Finset.mem_image.mp ha1 with ⟨b', _, rfl⟩
    dsimp only [S₀] at ha0
    split_ifs at ha0 <;> simp [Fin.ext_iff] at ha0
  have hS₁_card : S₁.card = #{a' : Fin (n - 1) | σ ⟨1 + a'.1, by omega⟩ < y} :=
    Finset.card_image_of_injective _ (fun a b h ↦ by
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact Fin.ext (by omega))
  have hval : y.1 =
      (if c < y then 1 else 0) + #{a' : Fin (n - 1) | σ ⟨1 + a'.1, by omega⟩ < y} := by
    rw [← perm_card_lt_eq_val σ y, hpart, Finset.card_union_of_disjoint hdisj, hS₁_card]
    dsimp only [S₀]
    split_ifs <;> simp
  dsimp only [c, y] at hcy_val hval ⊢
  split_ifs at hval with hlt
  · exact iff_of_true hlt (by omega)
  · exact iff_of_false hlt (by omega)

private lemma perm_suffix_firstCol_injective {d n : ℕ} (hn : 2 ≤ n)
    (P : MultiDimPerm d (n - 1)) {Q₁ Q₂ : MultiDimPerm d n}
    (hQ₁ : (Q₁.toWordMatrix.window 1 (n - 1) (by omega)).red = P)
    (hQ₂ : (Q₂.toWordMatrix.window 1 (n - 1) (by omega)).red = P)
    (hcol0 : (fun r : Fin (d - 1) ↦ Q₁ r ⟨0, by omega⟩) =
      (fun r : Fin (d - 1) ↦ Q₂ r ⟨0, by omega⟩)) :
    Q₁ = Q₂ := by
  funext r
  apply Equiv.Perm.ext
  intro i
  have h0 : Q₁ r ⟨0, by omega⟩ = Q₂ r ⟨0, by omega⟩ := congrFun hcol0 r
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    exact h0
  · let i' : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
    have hi_eq : i = ⟨1 + i'.1, by omega⟩ := Fin.ext (by simp [i']; omega)
    have hlt_iff : ∀ a' : Fin (n - 1),
        Q₁ r ⟨1 + a'.1, by omega⟩ < Q₁ r ⟨1 + i'.1, by omega⟩ ↔
          Q₂ r ⟨1 + a'.1, by omega⟩ < Q₂ r ⟨1 + i'.1, by omega⟩ := by
      intro a'
      have hd₁ : (Q₁.toWordMatrix.window 1 (n - 1) (by omega)).HasDistinctRows := by
        intro r' x y heq
        simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply] at heq
        have hc := (Q₁ r').injective (Fin.ext heq)
        exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hc)
      have hd₂ : (Q₂.toWordMatrix.window 1 (n - 1) (by omega)).HasDistinctRows := by
        intro r' x y heq
        simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply] at heq
        have hc := (Q₂ r').injective (Fin.ext heq)
        exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hc)
      have h1 := WordMatrix.red_apply_lt_iff_of_injective (hd₁ r) a' i'
      have h2 := WordMatrix.red_apply_lt_iff_of_injective (hd₂ r) a' i'
      rw [hQ₁] at h1
      rw [hQ₂] at h2
      simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, Fin.val_fin_lt] at h1 h2
      exact h1.symm.trans h2
    have hsub_card :
        #{a' : Fin (n - 1) | Q₁ r ⟨1 + a'.1, by omega⟩ < Q₁ r ⟨1 + i'.1, by omega⟩} =
          #{a' : Fin (n - 1) | Q₂ r ⟨1 + a'.1, by omega⟩ < Q₂ r ⟨1 + i'.1, by omega⟩} := by
      congr 1
      ext a'
      simp [hlt_iff a']
    have hzero_lt_iff :
        Q₁ r ⟨0, by omega⟩ < Q₁ r ⟨1 + i'.1, by omega⟩ ↔
          Q₂ r ⟨0, by omega⟩ < Q₂ r ⟨1 + i'.1, by omega⟩ := by
      rw [perm_zero_lt_iff_card_le hn (Q₁ r) i', perm_zero_lt_iff_card_le hn (Q₂ r) i',
        h0, hsub_card]
    have hcard_eq : #{a : Fin n | Q₁ r a < Q₁ r i} = #{a : Fin n | Q₂ r a < Q₂ r i} := by
      refine Finset.card_bij (fun a _ ↦ a) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        by_cases ha0 : a.1 = 0
        · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
          rw [ha_eq, hi_eq] at ha ⊢
          exact hzero_lt_iff.mp ha
        · let a' : Fin (n - 1) := ⟨a.1 - 1, by omega⟩
          have ha_eq : a = ⟨1 + a'.1, by omega⟩ := Fin.ext (by simp [a']; omega)
          rw [ha_eq, hi_eq] at ha ⊢
          exact (hlt_iff a').mp ha
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨a, ?_, rfl⟩
        by_cases ha0 : a.1 = 0
        · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
          rw [ha_eq, hi_eq] at ha ⊢
          exact hzero_lt_iff.mpr ha
        · let a' : Fin (n - 1) := ⟨a.1 - 1, by omega⟩
          have ha_eq : a = ⟨1 + a'.1, by omega⟩ := Fin.ext (by simp [a']; omega)
          rw [ha_eq, hi_eq] at ha ⊢
          exact (hlt_iff a').mpr ha
    ext
    rw [← perm_card_lt_eq_val (Q₁ r) (Q₁ r i), ← perm_card_lt_eq_val (Q₂ r) (Q₂ r i)]
    exact hcard_eq

private lemma sigma_suffix_eq_sigmaPrime {d n : ℕ} {hn : 2 ≤ n} {j : ℕ} (hj1 : 1 ≤ j)
    (hact : greedyActive d n hn j = true) :
    ((sigma d n hn j hj1).toWordMatrix.window 1 (n - 1) (by omega)).red = sigmaPrime d n hn j := by
  have hdist : ((greedyMat d n hn j).window (j - 1) n (by omega)).HasDistinctRows := by
    intro r a b heq
    have hrow := greedyMat_hasDistinctRows d n hn j hact r heq
    exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
  have hwin : (greedyMat d n hn j).window j (n - 1) (by omega) =
      ((greedyMat d n hn j).window (j - 1) n (by omega)).window 1 (n - 1) (by omega) := by
    funext r i
    simp only [WordMatrix.window_apply]
    congr 1
    ext
    dsimp only
    omega
  rw [sigmaPrime_def, hwin]
  apply WordMatrix.red_eq_red_of_lt_iff
  intro r i₁ i₂
  simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, Fin.val_fin_lt]
  have hlt := WordMatrix.red_apply_lt_iff_of_injective (hdist r)
    ⟨1 + i₁.1, by omega⟩ ⟨1 + i₂.1, by omega⟩
  simpa [sigma_def, WordMatrix.window_apply] using hlt

/-- **Lemma 2.3**: the greedy algorithm terminates at step `k` ($k \ge 1$) if and
only if $\sigma_k = I_{d;n}$. -/
theorem greedy_terminatesAt_iff_sigma_eq_identity (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k)
    (hact : greedyActive d n hn k = true) :
    greedyTerminatesAt d n hn k ↔ sigma d n hn k hk = MultiDimPerm.identity d n := by
  refine ⟨fun hterm ↦ ?_, sigma_eq_identity_implies_terminatesAt hk hact⟩
  by_contra hne_id
  have hno_id : ∀ j : ℕ, (hj1 : 1 ≤ j) → j ≤ k →
      sigma d n hn j hj1 ≠ MultiDimPerm.identity d n := by
    intro j hj1 hjk hsigj
    by_cases hjk_eq : j = k
    · subst hjk_eq
      exact hne_id hsigj
    · have hact_j := greedyActive_of_le hjk hact
      have hterm_j := sigma_eq_identity_implies_terminatesAt hj1 hact_j hsigj
      have hfalse := greedyActive_succ_false_of_step_none hterm_j.2
      have hact_succ := greedyActive_of_le (by omega : j + 1 ≤ k) hact
      rw [hfalse] at hact_succ
      simp at hact_succ
  have hocc := (greedy_terminatesAt_iff_occCountJ d n hn k hact).mp hterm
  rw [occCountJ_def] at hocc
  let P := sigmaPrime d n hn k
  let S := (Finset.range (k + 1)).filter (fun j ↦ sigmaPrime d n hn j = P)
  let S' := S.erase 0
  let firstCol : ℕ → (Fin (d - 1) → Fin n) := fun j r ↦
    if hj1 : 1 ≤ j then sigma d n hn j hj1 r ⟨0, by omega⟩ else ⟨0, by omega⟩
  have hfirstCol_inj : Set.InjOn firstCol (S' : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hcol
    have hj₁_mem := Finset.mem_erase.mp hj₁
    have hj₂_mem := Finset.mem_erase.mp hj₂
    have hj₁_range := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_mem.2).1
    have hj₂_range := Finset.mem_range.mp (Finset.mem_filter.mp hj₂_mem.2).1
    have hj₁_sp : sigmaPrime d n hn j₁ = P := (Finset.mem_filter.mp hj₁_mem.2).2
    have hj₂_sp : sigmaPrime d n hn j₂ = P := (Finset.mem_filter.mp hj₂_mem.2).2
    have hj₁_pos : 1 ≤ j₁ := by omega
    have hj₂_pos : 1 ≤ j₂ := by omega
    have hact₁ := greedyActive_of_le (by omega : j₁ ≤ k) hact
    have hact₂ := greedyActive_of_le (by omega : j₂ ≤ k) hact
    simp only [firstCol, hj₁_pos, hj₂_pos, ↓reduceDIte] at hcol
    have hsig_eq : sigma d n hn j₁ hj₁_pos = sigma d n hn j₂ hj₂_pos :=
      perm_suffix_firstCol_injective hn P
        ((sigma_suffix_eq_sigmaPrime hj₁_pos hact₁).trans hj₁_sp)
        ((sigma_suffix_eq_sigmaPrime hj₂_pos hact₂).trans hj₂_sp)
        hcol
    rw [← greedyMat_sigma_eq_window hj₁_pos (by omega) hact,
      ← greedyMat_sigma_eq_window hj₂_pos (by omega) hact] at hsig_eq
    have hj₁_lt : j₁ - 1 < k := by omega
    have hj₂_lt : j₂ - 1 < k := by omega
    have hpred := sigma_injOn d n hn k hact hj₁_lt hj₂_lt
      (by simp only [hj₁_lt, hj₂_lt, ↓reduceDIte]; exact hsig_eq)
    omega
  by_cases hP_id : P = MultiDimPerm.identity d (n - 1)
  · have hS'_card : n ^ (d - 1) ≤ S'.card := by
      have hcard_ge : S.card - 1 ≤ S'.card := by
        dsimp only [S']
        by_cases h0 : (0 : ℕ) ∈ S
        · rw [Finset.card_erase_of_mem h0]
        · rw [Finset.erase_eq_of_notMem h0]
          omega
      change S.card = n ^ (d - 1) + 1 at hocc
      omega
    have hno_zero : ∀ j ∈ S', firstCol j ≠ fun _ ↦ ⟨0, by omega⟩ := by
      intro j hj hcol0
      have hj_mem := Finset.mem_erase.mp hj
      have hj_range := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem.2).1
      have hj_sp : sigmaPrime d n hn j = P := (Finset.mem_filter.mp hj_mem.2).2
      have hj_pos : 1 ≤ j := by omega
      have hact_j := greedyActive_of_le (by omega : j ≤ k) hact
      simp only [firstCol, hj_pos, ↓reduceDIte] at hcol0
      have hid_suff : ((MultiDimPerm.identity d n).toWordMatrix.window 1 (n - 1) (by omega)).red =
          MultiDimPerm.identity d (n - 1) := by
        symm
        apply WordMatrix.eq_red_of_lt_iff
        intro r i₁ i₂
        simp [WordMatrix.window_apply]
      have hsig_id : sigma d n hn j hj_pos = MultiDimPerm.identity d n :=
        perm_suffix_firstCol_injective hn P
          ((sigma_suffix_eq_sigmaPrime hj_pos hact_j).trans hj_sp)
          (hid_suff.trans hP_id.symm)
          hcol0
      exact hno_id j hj_pos (by omega) hsig_id
    have himg_sub : S'.image firstCol ⊆
        Finset.univ.erase (fun _ : Fin (d - 1) ↦ (⟨0, by omega⟩ : Fin n)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨hno_zero j hj, Finset.mem_univ _⟩
    have hcard_le := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn hfirstCol_inj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard_le
    have hpow_pos : 1 ≤ n ^ (d - 1) := Nat.one_le_pow (d - 1) n (by omega)
    omega
  · have hzero_not_mem : 0 ∉ S := by
      intro h0
      have hsp0 := (Finset.mem_filter.mp h0).2
      rw [sigmaPrime_zero d n hn] at hsp0
      exact hP_id hsp0.symm
    have hS'_eq : S' = S := Finset.erase_eq_of_notMem hzero_not_mem
    have hS'_card : S'.card = n ^ (d - 1) + 1 := by
      rw [hS'_eq]
      exact hocc
    have himg_sub : S'.image firstCol ⊆ Finset.univ := Finset.subset_univ _
    have hcard_le := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn hfirstCol_inj, hS'_card, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard_le
    omega

end InvariantsAndLemma23

section TerminationExistenceAndErrataExample

/-- Any termination step `k` of the greedy algorithm satisfies $1 \le k \le (n!)^{d-1}$. -/
theorem greedyTerminatesAt_bounds (d n : ℕ) (hn : 2 ≤ n) {k : ℕ}
    (hterm : greedyTerminatesAt d n hn k) :
    1 ≤ k ∧ k ≤ (n.factorial) ^ (d - 1) := by
  refine ⟨?_, ?_⟩
  · by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hocc0 := (greedy_terminatesAt_iff_occCountJ d n hn 0 hterm.1).mp hterm
    rw [occCountJ_def] at hocc0
    simp only [Nat.zero_add] at hocc0
    have hle1 : #{j ∈ Finset.range 1 | sigmaPrime d n hn j = sigmaPrime d n hn 0} ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hpow_pos : 1 ≤ n ^ (d - 1) := Nat.one_le_pow (d - 1) n (by omega)
    omega
  · by_contra hgt
    let N := (n.factorial) ^ (d - 1)
    have hN_pos : 1 ≤ N := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
    have hact_N : greedyActive d n hn N = true := greedyActive_of_le (by omega) hterm.1
    let f : Fin N → MultiDimPerm d n := fun j ↦
      ((greedyMat d n hn N).window j.1 n (by have := j.2; omega)).red
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have hj₁ : j₁.1 < N := j₁.2
      have hj₂ : j₂.1 < N := j₂.2
      exact Fin.ext (sigma_injOn d n hn N hact_N hj₁ hj₂
        (by simp only [hj₁, hj₂, ↓reduceDIte]; exact heq))
    have hcard_eq : Fintype.card (Fin N) = Fintype.card (MultiDimPerm d n) := by
      rw [Fintype.card_fin, MultiDimPerm.card]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    obtain ⟨j₀, hj₀⟩ := hf_bij.2 (MultiDimPerm.identity d n)
    let k₁ := j₀.1 + 1
    have hk₁_le : k₁ ≤ N := j₀.2
    have hact_k₁ : greedyActive d n hn k₁ = true := greedyActive_of_le hk₁_le hact_N
    have hsig_k₁ : sigma d n hn k₁ (by omega) = MultiDimPerm.identity d n := by
      rw [← hj₀]
      exact (greedyMat_sigma_eq_window (by omega : 1 ≤ k₁) hk₁_le hact_N).symm
    have hterm_k₁ := (greedy_terminatesAt_iff_sigma_eq_identity d n hn k₁ (by omega) hact_k₁).mpr
      hsig_k₁
    have hfalse := greedyActive_succ_false_of_step_none hterm_k₁.2
    have hact_succ := greedyActive_of_le (by omega : k₁ + 1 ≤ k) hterm.1
    rw [hfalse] at hact_succ
    simp at hact_succ

/-- **Existence and uniqueness of termination**: for all $d$ and $n \ge 2$, the greedy algorithm
terminates at a unique step $k^*$ satisfying $1 \le k^* \le (n!)^{d-1}$. -/
theorem exists_unique_greedyTerminatesAt (d n : ℕ) (hn : 2 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧ k ≤ (n.factorial) ^ (d - 1) ∧ greedyTerminatesAt d n hn k := by
  let N := (n.factorial) ^ (d - 1)
  have hN_pos : 1 ≤ N := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
  have hunique : ∀ k₁ k₂ : ℕ,
      greedyTerminatesAt d n hn k₁ → greedyTerminatesAt d n hn k₂ → k₁ = k₂ := by
    intro k₁ k₂ ht₁ ht₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hfalse := greedyActive_succ_false_of_step_none ht₁.2
      have hact := greedyActive_of_le (by omega : k₁ + 1 ≤ k₂) ht₂.1
      rw [hfalse] at hact
      simp at hact
    · rfl
    · have hfalse := greedyActive_succ_false_of_step_none ht₂.2
      have hact := greedyActive_of_le (by omega : k₂ + 1 ≤ k₁) ht₁.1
      rw [hfalse] at hact
      simp at hact
  by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ greedyTerminatesAt d n hn k
  · obtain ⟨k, hk1, hkN, hterm⟩ := hex
    exact ⟨k, ⟨hk1, hkN, hterm⟩, fun k' ⟨_, _, hterm'⟩ ↦ hunique k' k hterm' hterm⟩
  · exfalso
    have hact_all : ∀ k : ℕ, k ≤ N → greedyActive d n hn k = true := by
      intro k hkN
      induction k with
      | zero => exact greedyActive_zero d n hn
      | succ k ih =>
        have hact_k := ih (by omega)
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨_, _, hstep0⟩ := greedy_occCountJ_invariant d n hn 0 hact_k
          have hocc0 : occCountJ d n hn 0 ≤ n ^ (d - 1) := by
            rw [occCountJ_def]
            simp only [Nat.zero_add]
            have hle1 : #{j ∈ Finset.range 1 | sigmaPrime d n hn j = sigmaPrime d n hn 0} ≤ 1 :=
              (Finset.card_filter_le _ _).trans (by simp)
            have hpow_pos : 1 ≤ n ^ (d - 1) := Nat.one_le_pow (d - 1) n (by omega)
            omega
          exact (hstep0 hocc0).1
        · have hnot_term : ¬ greedyTerminatesAt d n hn k :=
            fun hterm ↦ hex ⟨k, by omega, by omega, hterm⟩
          have hne_none : greedyStepOpt d n hn k (greedyMat d n hn k) ≠ none :=
            fun hnone ↦ hnot_term ⟨hact_k, hnone⟩
          obtain ⟨M', hstep⟩ := Option.ne_none_iff_exists'.mp hne_none
          exact (greedyState_succ_of_step_some hact_k hstep).1
    have hact_N : greedyActive d n hn N = true := hact_all N le_rfl
    let f : Fin N → MultiDimPerm d n := fun j ↦
      ((greedyMat d n hn N).window j.1 n (by have := j.2; omega)).red
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have hj₁ : j₁.1 < N := j₁.2
      have hj₂ : j₂.1 < N := j₂.2
      exact Fin.ext (sigma_injOn d n hn N hact_N hj₁ hj₂
        (by simp only [hj₁, hj₂, ↓reduceDIte]; exact heq))
    have hcard_eq : Fintype.card (Fin N) = Fintype.card (MultiDimPerm d n) := by
      rw [Fintype.card_fin, MultiDimPerm.card]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    obtain ⟨j₀, hj₀⟩ := hf_bij.2 (MultiDimPerm.identity d n)
    let k₁ := j₀.1 + 1
    have hk₁_le : k₁ ≤ N := j₀.2
    have hact_k₁ : greedyActive d n hn k₁ = true := hact_all k₁ hk₁_le
    have hsig_k₁ : sigma d n hn k₁ (by omega) = MultiDimPerm.identity d n := by
      rw [← hj₀]
      exact (greedyMat_sigma_eq_window (by omega : 1 ≤ k₁) hk₁_le hact_N).symm
    have hterm_k₁ := (greedy_terminatesAt_iff_sigma_eq_identity d n hn k₁ (by omega) hact_k₁).mpr
      hsig_k₁
    exact hex ⟨k₁, by omega, hk₁_le, hterm_k₁⟩

/-- **Concrete erratum witness for $d = 2, n = 2$**: at step $k = 1$, $J_1 = 2 = n^{d-1}$ yet the
greedy algorithm does not terminate (`idx = 1` remains unused); termination occurs at step $k = 2$
where $J_2 = 3 = n^{d-1} + 1$. -/
theorem errata_termination_occCountJ_fin2_fin2 :
    occCountJ 2 2 (by decide) 1 = 2 ∧
      ¬ greedyTerminatesAt 2 2 (by decide) 1 ∧
      occCountJ 2 2 (by decide) 2 = 3 ∧
      greedyTerminatesAt 2 2 (by decide) 2 := by
  have hsub : Subsingleton (MultiDimPerm 2 1) := by
    refine ⟨fun P Q ↦ ?_⟩
    funext j
    apply Equiv.Perm.ext
    intro i
    fin_cases j
    fin_cases i
    apply Fin.ext
    omega
  have hocc_eq : ∀ k : ℕ, occCountJ 2 2 (by decide) k = k + 1 := by
    intro k
    rw [occCountJ_def]
    have huniv : (Finset.range (k + 1)).filter
        (fun j ↦ sigmaPrime 2 2 (by decide) j = sigmaPrime 2 2 (by decide) k) =
        Finset.range (k + 1) := by
      ext j
      simp [Subsingleton.elim (sigmaPrime 2 2 (by decide) j) (sigmaPrime 2 2 (by decide) k)]
    rw [huniv, Finset.card_range]
  have hact0 : greedyActive 2 2 (by decide) 0 = true := greedyActive_zero 2 2 (by decide)
  have hocc0 : occCountJ 2 2 (by decide) 0 = 1 := hocc_eq 0
  have hact1 : greedyActive 2 2 (by decide) 1 = true :=
    ((greedy_occCountJ_invariant 2 2 (by decide) 0 hact0).2.2 (by omega)).1
  have hocc1 : occCountJ 2 2 (by decide) 1 = 2 := hocc_eq 1
  have hnot_term1 : ¬ greedyTerminatesAt 2 2 (by decide) 1 := by
    rw [greedy_terminatesAt_iff_occCountJ 2 2 (by decide) 1 hact1, hocc1]
    decide
  have hact2 : greedyActive 2 2 (by decide) 2 = true :=
    ((greedy_occCountJ_invariant 2 2 (by decide) 1 hact1).2.2 (by omega)).1
  have hocc2 : occCountJ 2 2 (by decide) 2 = 3 := hocc_eq 2
  have hterm2 : greedyTerminatesAt 2 2 (by decide) 2 :=
    (greedy_terminatesAt_iff_occCountJ 2 2 (by decide) 2 hact2).mpr hocc2
  exact ⟨hocc1, hnot_term1, hocc2, hterm2⟩

end TerminationExistenceAndErrataExample

end Papers.arxiv_2408_05984
