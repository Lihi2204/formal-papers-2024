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

public import Papers.arxiv_2408_05984.GreedyUniversalWord

/-!
# Greedy Universal Cycles for Multi-Dimensional Permutations

This module establishes the universal cycle theorem for the greedy construction of $U_{d;n}$ and
its $d = 2$ and $(d, n) = (3, 2)$ specializations from Section 2 (Theorem 2.6) and Section 1.5
of Sergey Kitaev and Dun Qiu, *"On a family of universal cycles for multi-dimensional
permutations"* (`arXiv:2408.05984`), under standard Lean axioms:

1. **Universal cycle theorem (Section 2, Theorem 2.6)**:
   Dropping the last $n - 1$ columns of $U'_{d;n}$ (`greedyWord d n hn`) and taking the row-wise
   reduced form yields `greedyCycle d n hn`. Analyzing the initial $n - 1$ columns and final
   $n - 1$ length-$n$ windows of $U'_{d;n}$ establishes that every cyclic $n$-window of
   $U_{d;n}$ is row-wise strictly order-isomorphic to the corresponding linear $n$-window of
   $U'_{d;n}$, proving `greedyCycle_isMultiDimPermUniversalCycle`.
2. **Specializations (Section 1.5)**:
   Specializing to $d = 2$ recovers the Gao–Kitaev–Steiner–Zhang universal word $U'_n$ and
   universal cycle $U_n$ for ordinary $n$-permutations (`gksz_perm_uword_and_ucycle`), alongside
   the concrete check for $d = 3, n = 2$ (`greedyCycle_three_two_is_ucycle`).

## Main declarations

- `greedyCycle`, `greedyCycle_hasDistinctRows`, `greedyCycle_red_eq`,
  `greedyCycle_isMultiDimPermUniversalCycle`
- `gksz_perm_uword_and_ucycle`, `greedyCycle_three_two_is_ucycle`
-/

public section

namespace Papers.arxiv_2408_05984

open Finset

section ActiveAndWindowHelpers

private lemma greedyState_succ_eq (d n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    greedyState d n hn (k + 1) =
      if greedyActive d n hn k then
        match greedyStepOpt d n hn k (greedyMat d n hn k) with
        | some M' => (true, M')
        | none => (false, reindexCols (by omega) ((greedyMat d n hn k).extendWith (fun _ ↦ 0)))
      else
        (false, reindexCols (by omega) ((greedyMat d n hn k).extendWith (fun _ ↦ 0))) := rfl

private lemma greedyActive_of_succ' {d n k : ℕ} {hn : 2 ≤ n}
    (hact : greedyActive d n hn (k + 1) = true) : greedyActive d n hn k = true := by
  by_cases hk : greedyActive d n hn k = true
  · exact hk
  · exfalso
    have hfalse : greedyActive d n hn (k + 1) = false := by
      change (greedyState d n hn (k + 1)).1 = false; rw [greedyState_succ_eq]; simp [hk]
    rw [hfalse] at hact; simp at hact

private lemma greedyActive_of_le' {d n j k : ℕ} {hn : 2 ≤ n} (hjk : j ≤ k)
    (hact : greedyActive d n hn k = true) : greedyActive d n hn j = true := by
  induction hjk with
  | refl => exact hact
  | step _ ih => exact ih (greedyActive_of_succ' hact)

private lemma greedyActive_succ_false_of_step_none' {d n k : ℕ} {hn : 2 ≤ n}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = none) :
    greedyActive d n hn (k + 1) = false := by
  change (greedyState d n hn (k + 1)).1 = false; rw [greedyState_succ_eq]
  by_cases hk : greedyActive d n hn k = true <;> simp [hk, hstep]

private lemma greedyStepOpt_ne_none_of_active_succ {d n k : ℕ} {hn : 2 ≤ n}
    (hact : greedyActive d n hn (k + 1) = true) :
    greedyStepOpt d n hn k (greedyMat d n hn k) ≠ none := by
  intro hnone; have hfalse := greedyActive_succ_false_of_step_none' hnone
  rw [hfalse] at hact; simp at hact

private lemma greedyState_succ_of_step_some' {d n k : ℕ} {hn : 2 ≤ n}
    (hk : greedyActive d n hn k = true) {M' : WordMatrix (d - 1) (k + 1 + (n - 1)) ℕ}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = some M') :
    greedyMat d n hn (k + 1) = M' := by
  change (greedyState d n hn (k + 1)).2 = M'; rw [greedyState_succ_eq]; simp [hk, hstep]

private lemma greedyStepOpt_eq_some_unpack {d n k : ℕ} {hn : 2 ≤ n}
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
  change (let suffix : WordMatrix (d - 1) (n - 1) ℕ := M.window k (n - 1) (by omega)
    let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
    let valid : Finset (Fin (n ^ (d - 1))) :=
      Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
        ∀ j : Fin k,
          (M.window j.1 n (by omega)).red ≠ reindexPerm (by omega) (suffix.extend (eIdx idx)).red
    if hne : valid.Nonempty then
      let idx₀ := valid.min' hne
      some (reindexCols (by omega) (M.extendWith (suffix.extendCol (eIdx idx₀))))
    else
      none) = some M' at hstep
  dsimp only at hstep
  split_ifs at hstep with hne
  cases hstep; exact ⟨hne, rfl⟩

private lemma greedyMat_window_stabilizes_width_le {d n m k : ℕ} {hn : 2 ≤ n} (hmk : m ≤ k)
    (hact : greedyActive d n hn k = true) (j w : ℕ) (hjw : j + w ≤ m + (n - 1)) :
    ((greedyMat d n hn k).window j w (by omega)).red =
      ((greedyMat d n hn m).window j w hjw).red := by
  induction hmk with
  | refl => rfl
  | @step k' hle ih =>
    have hm_le : m ≤ k' := hle
    have hprev := greedyActive_of_succ' hact
    rw [greedyMat_window_stabilizes_width d n hn k' hact j w (by omega), ih hprev]

private lemma window_hasDistinctRows {r m w : ℕ} {M : WordMatrix r m ℕ}
    (hM : M.HasDistinctRows) (j : ℕ) (hjw : j + w ≤ m) :
    (M.window j w hjw).HasDistinctRows := by
  intro row a b heq
  have hrow := hM row (by simpa [WordMatrix.window_apply] using heq)
  exact Fin.ext (by simpa [Fin.ext_iff] using hrow)

private lemma le_factorial_pow {d : ℕ} (n : ℕ) (hd : 2 ≤ d) : n ≤ (n.factorial) ^ (d - 1) := by
  calc n ≤ n.factorial := Nat.self_le_factorial n
    _ = (n.factorial) ^ 1 := (pow_one _).symm
    _ ≤ (n.factorial) ^ (d - 1) := Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)

private lemma red_subwindow_zero_of_distinct {d n : ℕ} (hn : 2 ≤ n)
    {M : WordMatrix (d - 1) n ℕ} (hM : M.HasDistinctRows) :
    (M.window 0 (n - 1) (by omega)).red =
      ((MultiDimPerm.toWordMatrix M.red).window 0 (n - 1) (by omega)).red := by
  apply WordMatrix.red_eq_red_of_lt_iff
  intro r a b
  simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, Fin.val_fin_lt]
  exact (WordMatrix.red_apply_lt_iff_of_injective (hM r) _ _).symm

private lemma red_window_zero_reindexPerm {d n : ℕ} (hn : 2 ≤ n)
    (Q : MultiDimPerm d ((n - 1) + 1)) :
    ((MultiDimPerm.toWordMatrix (reindexPerm (by omega : (n - 1) + 1 = n) Q)).window 0 (n - 1)
      (by omega)).red =
      ((MultiDimPerm.toWordMatrix Q).window 0 (n - 1) (by omega)).red := by
  apply WordMatrix.red_eq_red_of_lt_iff
  intro r a b
  simp [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, reindexPerm_apply]

private noncomputable def largestExt {d m : ℕ} (Q : MultiDimPerm d m) : MultiDimPerm d (m + 1) :=
  Q.extend ⟨(m + 1) ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (Nat.succ_pos m)) Nat.one_pos⟩

private lemma perm_card_lt_eq_val' {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    #{a : Fin n | σ a < x} = x.1 := by
  have h1 : (Finset.univ.filter fun a : Fin n ↦ σ a < x) =
      Finset.univ.image (fun t : Fin x.1 ↦ σ.symm ⟨t.1, by omega⟩) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hlt ↦ ⟨⟨(σ a).1, hlt⟩, σ.symm_apply_apply a⟩, ?_⟩
    rintro ⟨t, rfl⟩; simp only [Equiv.apply_symm_apply]; exact t.2
  rw [h1, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (σ.symm.injective h))),
    Finset.card_univ, Fintype.card_fin]

end ActiveAndWindowHelpers

section Theorem26UniversalCycle

/-- The universal cycle $U_{d;n}$ of dimensions $(d - 1) \times (n!)^{d-1}$, obtained by dropping
the last $n - 1$ columns of $U'_{d;n}$ and taking the row-wise reduced form. -/
noncomputable def greedyCycle (d n : ℕ) (hn : 2 ≤ n) :
    WordMatrix (d - 1) ((n.factorial) ^ (d - 1)) ℕ :=
  MultiDimPerm.toWordMatrix (((greedyWord d n hn).window 0 ((n.factorial) ^ (d - 1))
    (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red)

/-- Every row of $U_{d;n}$ consists of distinct elements. -/
theorem greedyCycle_hasDistinctRows (d n : ℕ) (hn : 2 ≤ n) :
    (greedyCycle d n hn).HasDistinctRows := by
  dsimp only [greedyCycle]
  exact MultiDimPerm.hasDistinctRows_toWordMatrix _

/-- The row-wise reduced form of $U_{d;n}$ coincides with that of the first $(n!)^{d-1}$ columns
of $U'_{d;n}$. -/
theorem greedyCycle_red_eq (d n : ℕ) (hn : 2 ≤ n) :
    (greedyCycle d n hn).red =
      ((greedyWord d n hn).window 0 ((n.factorial) ^ (d - 1))
        (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red := by
  let P : MultiDimPerm d ((n.factorial) ^ (d - 1)) :=
    ((greedyWord d n hn).window 0 ((n.factorial) ^ (d - 1))
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red
  change (MultiDimPerm.toWordMatrix P).red = P
  exact MultiDimPerm.red_toWordMatrix P

private lemma greedyMat_succ_eq_extendWith {d n k : ℕ} {hn : 2 ≤ n}
    (hact : greedyActive d n hn (k + 1) = true) :
    ∃ idx₀ : Fin (n ^ (d - 1)),
      greedyMat d n hn (k + 1) =
        reindexCols (by omega)
          ((greedyMat d n hn k).extendWith
            (((greedyMat d n hn k).window k (n - 1) (by omega)).extendCol
              (finCongr (by congr 1; omega) idx₀))) ∧
      sigma d n hn (k + 1) (by omega) =
        reindexPerm (by omega)
          ((sigmaPrime d n hn k).extend (finCongr (by congr 1; omega) idx₀)) := by
  have hk : greedyActive d n hn k = true := greedyActive_of_succ' hact
  obtain ⟨M', hstep⟩ := Option.ne_none_iff_exists'.mp (greedyStepOpt_ne_none_of_active_succ hact)
  have hmat_succ := greedyState_succ_of_step_some' hk hstep
  obtain ⟨hne, hM'⟩ := greedyStepOpt_eq_some_unpack hstep
  let suffix := (greedyMat d n hn k).window k (n - 1) (by omega)
  let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
  let valid := Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
    ∀ j : Fin k,
      ((greedyMat d n hn k).window j.1 n (by omega)).red ≠
        reindexPerm (by omega) (suffix.extend (eIdx idx)).red
  let idx₀ : Fin (n ^ (d - 1)) := valid.min' hne
  have hmat_eq : greedyMat d n hn (k + 1) =
      reindexCols (by omega)
        ((greedyMat d n hn k).extendWith (suffix.extendCol (eIdx idx₀))) :=
    hmat_succ.trans hM'
  have hdist_suffix : suffix.HasDistinctRows :=
    window_hasDistinctRows (greedyMat_hasDistinctRows d n hn k hk) k (by omega)
  have hwin_eq : (greedyMat d n hn (k + 1)).window k n (by omega) =
      reindexCols (by omega) (suffix.extend (eIdx idx₀)) := by
    funext r i
    rw [hmat_eq]
    simp only [WordMatrix.window_apply, reindexCols_apply]
    by_cases hi : i.1 < n - 1
    · have h1 : (⟨k + i.1, by omega⟩ : Fin (k + 1 + (n - 1))).cast
          (by omega : k + 1 + (n - 1) = k + (n - 1) + 1) =
          (⟨k + i.1, by omega⟩ : Fin (k + (n - 1))).castSucc := rfl
      have h2 : i.cast (by omega : n = (n - 1) + 1) = (⟨i.1, hi⟩ : Fin (n - 1)).castSucc := rfl
      rw [h1, h2, WordMatrix.extendWith_apply_castSucc, WordMatrix.extend_apply_castSucc]
      rfl
    · have h1 : (⟨k + i.1, by omega⟩ : Fin (k + 1 + (n - 1))).cast
          (by omega : k + 1 + (n - 1) = k + (n - 1) + 1) = Fin.last (k + (n - 1)) := by
        ext; simp only [Fin.val_cast, Fin.val_last]; omega
      have h2 : i.cast (by omega : n = (n - 1) + 1) = Fin.last (n - 1) := by
        ext; simp only [Fin.val_cast, Fin.val_last]; omega
      rw [h1, h2, WordMatrix.extendWith_apply_last, WordMatrix.extend_apply_last]
  refine ⟨idx₀, hmat_eq, ?_⟩
  have hsub : ((greedyMat d n hn (k + 1)).window (k + 1 - 1) n (by omega)).red =
      ((greedyMat d n hn (k + 1)).window k n (by omega)).red := by congr 1
  rw [sigma_def, hsub, hwin_eq, reindexCols_red,
    WordMatrix.red_extend_eq_red_extend hdist_suffix]
  rfl

private lemma rowInsertVal_zero_of_exists_zero {m : ℕ} (row : Fin m → ℕ)
    (h0 : ∃ i : Fin m, row i = 0) :
    rowInsertVal row ⟨0, Nat.succ_pos m⟩ = 0 := by
  obtain ⟨i, hi⟩ := h0
  by_cases hm : 0 < m
  · rw [rowInsertVal_lt row ⟨0, Nat.succ_pos m⟩ hm]
    have hle : row (Tuple.sort row ⟨0, hm⟩) ≤ row (Tuple.sort row ((Tuple.sort row).symm i)) :=
      Tuple.monotone_sort row (Nat.zero_le _)
    simp only [Equiv.apply_symm_apply, hi] at hle
    exact Nat.eq_zero_of_le_zero hle
  · exact absurd i.2 (by omega)

private lemma greedyMat_prefix_formula {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {m : ℕ}
    (hm : m ≤ n - 1) :
    greedyActive d n hn m = true ∧
      ∀ (r : Fin (d - 1)) (c : Fin (m + (n - 1))),
        greedyMat d n hn m r c = if c.1 < n - 1 then m + c.1 else m + (n - 2) - c.1 := by
  induction m with
  | zero =>
    refine ⟨greedyActive_zero d n hn, fun r c ↦ ?_⟩
    have hc : c.1 < n - 1 := by have := c.2; omega
    simp [greedyMat_zero, greedyInit_def, reindexCols_apply, MultiDimPerm.toWordMatrix_apply, hc]
  | succ m ih =>
    obtain ⟨hact_m, hform_m⟩ := ih (by omega)
    have hsp_val : ∀ j : ℕ, j ≤ m →
        (sigmaPrime d n hn j ⟨0, by omega⟩ ⟨0, by omega⟩).1 = j := by
      intro j hjm
      have hstab : ((greedyMat d n hn m).window j (n - 1) (by omega)).red =
          sigmaPrime d n hn j :=
        greedyMat_window_stabilizes_width_le hjm hact_m j (n - 1) (by omega)
      have hdist_w : ((greedyMat d n hn m).window j (n - 1) (by omega)).HasDistinctRows :=
        window_hasDistinctRows (greedyMat_hasDistinctRows d n hn m hact_m) j (by omega)
      rw [← perm_card_lt_eq_val' (sigmaPrime d n hn j ⟨0, by omega⟩)
        (sigmaPrime d n hn j ⟨0, by omega⟩ ⟨0, by omega⟩), ← hstab]
      have hfilt : (Finset.univ.filter fun i : Fin (n - 1) ↦
          ((greedyMat d n hn m).window j (n - 1) (by omega)).red ⟨0, by omega⟩ i <
            ((greedyMat d n hn m).window j (n - 1) (by omega)).red ⟨0, by omega⟩ ⟨0, by omega⟩) =
          Finset.univ.filter (fun i : Fin (n - 1) ↦ (n - 1) - j ≤ i.1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [WordMatrix.red_apply_lt_iff_of_injective (hdist_w ⟨0, by omega⟩)]
        simp only [WordMatrix.window_apply, Nat.add_zero]
        rw [hform_m ⟨0, by omega⟩ ⟨j + i.1, by omega⟩, hform_m ⟨0, by omega⟩ ⟨j, by omega⟩]
        have hj_lt : j < n - 1 := by omega
        simp only [hj_lt, ↓reduceIte]
        split_ifs with hji <;> omega
      rw [hfilt]
      have hbij : #{i : Fin (n - 1) | (n - 1) - j ≤ i.1} =
          (Finset.univ : Finset (Fin j)).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1 - ((n - 1) - j), by
          have h1 := (Finset.mem_filter.mp hi).2; have h2 := i.2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hv : i₁.1 - ((n - 1) - j) = i₂.1 - ((n - 1) - j) := congrArg Fin.val heq
            omega))
          (fun t _ ↦ ⟨⟨(n - 1) - j + t.1, by have := t.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hocc1 : occCountJ d n hn m = 1 := by
      rw [occCountJ_def]
      have hfilt : (Finset.range (m + 1)).filter
          (fun j ↦ sigmaPrime d n hn j = sigmaPrime d n hn m) = {m} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨_, hsp⟩ ↦ ?_, fun hj_eq ↦ ⟨by omega, by rw [hj_eq]⟩⟩
        have hv := congrArg (fun P : MultiDimPerm d (n - 1) ↦ (P ⟨0, by omega⟩ ⟨0, by omega⟩).1) hsp
        rw [hsp_val j (by omega), hsp_val m le_rfl] at hv
        exact hv
      rw [hfilt, Finset.card_singleton]
    have hpow_pos : 1 ≤ n ^ (d - 1) := Nat.one_le_pow (d - 1) n (by omega)
    obtain ⟨hact_succ, hsig_succ⟩ :=
      (greedy_occCountJ_invariant d n hn m hact_m).2.2 (by omega : occCountJ d n hn m ≤ n ^ (d - 1))
    obtain ⟨idx₀, hmat_succ, hsig_succ'⟩ := greedyMat_succ_eq_extendWith hact_succ
    have hidx₀_zero : idx₀ = ⟨0, hpow_pos⟩ := by
      rw [hsig_succ] at hsig_succ'
      have hext := (finCongr (by congr 1; omega)).injective
        ((MultiDimPerm.extend_injective (sigmaPrime d n hn m)) (reindexPerm_injective _ hsig_succ'))
      have hv0 := congrArg Fin.val hext
      dsimp only at hv0
      exact Fin.ext (by dsimp only; omega)
    refine ⟨hact_succ, fun r c ↦ ?_⟩
    rw [hmat_succ, hidx₀_zero, reindexCols_apply]
    let suffix := (greedyMat d n hn m).window m (n - 1) (by omega)
    have hB_zero : suffix.extendCol (finCongr (by congr 1; omega) ⟨0, hpow_pos⟩) r = 0 := by
      rw [WordMatrix.extendCol_apply]
      have hcast0 : finCongr (by congr 1; omega) ⟨0, hpow_pos⟩ =
          (0 : Fin ((n - 1 + 1) ^ (d - 1))) := rfl
      rw [hcast0, lexTupleEquiv_zero]
      apply rowInsertVal_zero_of_exists_zero
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [suffix, WordMatrix.window_apply, Nat.add_zero, hform_m r ⟨0, by omega⟩,
          show 0 < n - 1 by omega, ↓reduceIte]
      · refine ⟨⟨n - 2, by omega⟩, ?_⟩
        simp only [suffix, WordMatrix.window_apply, hform_m r ⟨m + (n - 2), by omega⟩,
          show ¬ (m + (n - 2) < n - 1) by omega, ↓reduceIte]
        omega
    by_cases hclast : c.1 < m + (n - 1)
    · have hcast_c : (c.cast (by omega : m + 1 + (n - 1) = m + (n - 1) + 1)) =
          (⟨c.1, hclast⟩ : Fin (m + (n - 1))).castSucc := rfl
      rw [hcast_c, WordMatrix.extendWith_apply_castSucc, hB_zero,
        rowBump_of_ge (Nat.zero_le _), hform_m r ⟨c.1, hclast⟩]
      by_cases hc_lt : c.1 < n - 1 <;> simp only [hc_lt, ↓reduceIte] <;> omega
    · have hcast_c : (c.cast (by omega : m + 1 + (n - 1) = m + (n - 1) + 1)) =
          Fin.last (m + (n - 1)) := by
        ext; simp only [Fin.val_cast, Fin.val_last]; have := c.2; omega
      rw [hcast_c, WordMatrix.extendWith_apply_last, hB_zero]
      have hnotlt : ¬ (c.1 < n - 1) := by omega
      simp only [hnotlt, ↓reduceIte]; have := c.2; omega

private lemma greedyMat_initial_order_of_ge {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {m : ℕ}
    (hm : n - 1 ≤ m) (hact : greedyActive d n hn m = true) :
    ∀ r : Fin (d - 1),
      (∀ c₁ c₂ : Fin (m + (n - 1)), c₁.1 < c₂.1 → c₂.1 < n - 1 →
        greedyMat d n hn m r c₁ < greedyMat d n hn m r c₂) ∧
      (∀ c : Fin (m + (n - 1)), n - 1 ≤ c.1 →
        greedyMat d n hn m r c < greedyMat d n hn m r ⟨0, by omega⟩) := by
  induction hm with
  | refl =>
    obtain ⟨_, hform⟩ := greedyMat_prefix_formula hd hn (le_rfl : n - 1 ≤ n - 1)
    intro r
    refine ⟨fun c₁ c₂ h12 hc₂ ↦ ?_, fun c hc ↦ ?_⟩
    · rw [hform r c₁, hform r c₂]
      simp only [show c₁.1 < n - 1 by omega, hc₂, ↓reduceIte]; omega
    · rw [hform r c, hform r ⟨0, by omega⟩]
      have hc2 := c.2
      simp only [show ¬ (c.1 < n - 1) by omega, show 0 < n - 1 by omega, ↓reduceIte]; omega
  | @step m hm_ge ih =>
    have hm_ge' : n - 1 ≤ m := hm_ge
    have hm_act : greedyActive d n hn m = true := greedyActive_of_succ' hact
    obtain ⟨idx₀, hmat_succ, _⟩ := greedyMat_succ_eq_extendWith hact
    let suffix := (greedyMat d n hn m).window m (n - 1) (by omega)
    let eIdx : Fin (n ^ (d - 1)) ≃ Fin ((n - 1 + 1) ^ (d - 1)) := finCongr (by congr 1; omega)
    let B : Fin (d - 1) → ℕ := suffix.extendCol (eIdx idx₀)
    intro r
    obtain ⟨hinc_m, hlt0_m⟩ := ih hm_act r
    have hB_le : B r ≤ greedyMat d n hn m r ⟨0, by omega⟩ := by
      dsimp only [B, suffix]
      rw [WordMatrix.extendCol_apply]
      let row : Fin (n - 1) → ℕ := (greedyMat d n hn m).window m (n - 1) (by omega) r
      set rank := lexTupleEquiv (d - 1) (n - 1) (eIdx idx₀) r
      by_cases hr : rank.1 < n - 1
      · rw [rowInsertVal_lt row rank hr]
        have hsort_lt := (Tuple.sort row ⟨rank.1, hr⟩).2
        exact Nat.le_of_lt (hlt0_m ⟨m + (Tuple.sort row ⟨rank.1, hr⟩).1, by omega⟩
          (by dsimp only; omega))
      · have hrank_last : rank = Fin.last (n - 1) := by
          ext; have := rank.2; simp only [Fin.val_last]; omega
        rw [hrank_last, rowInsertVal_last (by omega : 0 < n - 1)]
        change (Finset.univ.image row).max'
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image row) + 1 ≤
          greedyMat d n hn m r ⟨0, by omega⟩
        have hmax_le : (Finset.univ.image row).max'
            ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image row) ≤
            greedyMat d n hn m r ⟨0, by omega⟩ - 1 := by
          apply Finset.max'_le
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          have hi_lt : i.1 < n - 1 := i.2
          have hlt := hlt0_m ⟨m + i.1, by omega⟩ (by dsimp only; omega)
          dsimp only [row, WordMatrix.window_apply]; omega
        have hpos0 : 1 ≤ greedyMat d n hn m r ⟨0, by omega⟩ := by
          have hlt := hlt0_m ⟨n - 1, by omega⟩ (by dsimp only; omega); omega
        omega
    have hbump_small : ∀ c : Fin (m + (n - 1)), c.1 < n - 1 →
        greedyMat d n hn (m + 1) r ⟨c.1, by omega⟩ = greedyMat d n hn m r c + 1 := by
      intro c hc
      rw [hmat_succ, reindexCols_apply]
      have hcast_c : (⟨c.1, by omega⟩ : Fin (m + 1 + (n - 1))).cast
          (by omega : m + 1 + (n - 1) = m + (n - 1) + 1) = c.castSucc := rfl
      rw [hcast_c, WordMatrix.extendWith_apply_castSucc]
      have hge_B : B r ≤ greedyMat d n hn m r c := by
        by_cases hc0 : c.1 = 0
        · rw [show c = ⟨0, by omega⟩ from Fin.ext hc0]; exact hB_le
        · exact le_trans hB_le (Nat.le_of_lt (hinc_m ⟨0, by omega⟩ c (by dsimp only; omega) hc))
      exact rowBump_of_ge hge_B
    refine ⟨fun c₁ c₂ h12 hc₂ ↦ ?_, fun c hc ↦ ?_⟩
    · rw [hbump_small ⟨c₁.1, by omega⟩ (by dsimp only; omega), hbump_small ⟨c₂.1, by omega⟩ hc₂]
      exact Nat.succ_lt_succ (hinc_m ⟨c₁.1, by omega⟩ ⟨c₂.1, by omega⟩ h12 hc₂)
    · rw [hbump_small ⟨0, by omega⟩ (by dsimp only; omega), hmat_succ, reindexCols_apply]
      by_cases hclast : c.1 < m + (n - 1)
      · have hcast_c : c.cast (by omega : m + 1 + (n - 1) = m + (n - 1) + 1) =
            (⟨c.1, hclast⟩ : Fin (m + (n - 1))).castSucc := rfl
        rw [hcast_c, WordMatrix.extendWith_apply_castSucc, rowBump_def]
        have hlt0 := hlt0_m ⟨c.1, hclast⟩ hc
        split_ifs <;> omega
      · have hcast_c : c.cast (by omega : m + 1 + (n - 1) = m + (n - 1) + 1) =
            Fin.last (m + (n - 1)) := by
          ext; simp only [Fin.val_cast, Fin.val_last]; have := c.2; omega
        rw [hcast_c, WordMatrix.extendWith_apply_last]
        change B r < greedyMat d n hn m r ⟨0, by omega⟩ + 1; omega

private lemma greedyWord_initial_order {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∀ r : Fin (d - 1),
      (∀ c₁ c₂ : Fin ((n.factorial) ^ (d - 1) + n - 1), c₁.1 < c₂.1 → c₂.1 < n - 1 →
        greedyWord d n hn r c₁ < greedyWord d n hn r c₂) ∧
      (∀ c : Fin ((n.factorial) ^ (d - 1) + n - 1), n - 1 ≤ c.1 →
        greedyWord d n hn r c < greedyWord d n hn r ⟨0, by
          have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega⟩) := by
  have hk_eq := greedyStopStep_eq_card d n hn
  have hN_ge_n := le_factorial_pow n hd
  intro r
  obtain ⟨hinc, hlt0⟩ := greedyMat_initial_order_of_ge hd hn
    (by omega : n - 1 ≤ greedyStopStep d n hn) (greedyActive_greedyStopStep d n hn) r
  have hgw : ∀ c : Fin ((n.factorial) ^ (d - 1) + n - 1),
      greedyWord d n hn r c = greedyMat d n hn (greedyStopStep d n hn) r (c.cast (by omega)) := by
    intro c
    rw [greedyWord_def, greedyWordRaw_def]
    rfl
  refine ⟨fun c₁ c₂ h12 hc₂ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hgw, hgw]; exact hinc (c₁.cast (by omega)) (c₂.cast (by omega)) h12 hc₂
  · rw [hgw, hgw]; exact hlt0 (c.cast (by omega)) hc

private lemma greedyWord_window_sigmaPrime {d n j : ℕ} {hn : 2 ≤ n}
    (hj : j ≤ (n.factorial) ^ (d - 1)) :
    ((greedyWord d n hn).window j (n - 1)
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red =
      sigmaPrime d n hn j := by
  have hk_eq := greedyStopStep_eq_card d n hn
  have hwin : (greedyWord d n hn).window j (n - 1)
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega) =
      (greedyWordRaw d n hn).window j (n - 1) (by omega) := by
    funext r i
    simp only [WordMatrix.window_apply, greedyWord_def]
    rfl
  rw [hwin]; exact greedyWordRaw_window_sigmaPrime (by omega)

private lemma greedyWord_window_sigma {d n j : ℕ} {hn : 2 ≤ n} (hj1 : 1 ≤ j)
    (hj : j ≤ (n.factorial) ^ (d - 1)) :
    ((greedyWord d n hn).window (j - 1) n
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red =
      sigma d n hn j hj1 := by
  have hk_eq := greedyStopStep_eq_card d n hn
  have hwin : (greedyWord d n hn).window (j - 1) n
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega) =
      (greedyWordRaw d n hn).window (j - 1) n (by omega) := by
    funext r i
    simp only [WordMatrix.window_apply, greedyWord_def]
    rfl
  rw [hwin]; exact greedyWordRaw_window_sigma hj1 (by omega)

private lemma greedyWord_congr_col {d n : ℕ} {hn : 2 ≤ n} (r : Fin (d - 1))
    {a b : ℕ} (ha : a < (n.factorial) ^ (d - 1) + n - 1)
    (hb : b < (n.factorial) ^ (d - 1) + n - 1) (hab : a = b) :
    greedyWord d n hn r ⟨a, ha⟩ = greedyWord d n hn r ⟨b, hb⟩ := by
  subst hab; rfl

private noncomputable def gwEntry (d n : ℕ) (hn : 2 ≤ n) (r : Fin (d - 1)) (c : ℕ) : ℕ :=
  if hc : c < (n.factorial) ^ (d - 1) + n - 1 then greedyWord d n hn r ⟨c, hc⟩ else 0

private lemma gwEntry_of_lt {d n : ℕ} {hn : 2 ≤ n} {r : Fin (d - 1)} {c : ℕ}
    (hc : c < (n.factorial) ^ (d - 1) + n - 1) :
    gwEntry d n hn r c = greedyWord d n hn r ⟨c, hc⟩ := by
  simp only [gwEntry, hc, ↓reduceDIte]

private lemma greedyWord_N_chain {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∀ (r : Fin (d - 1)) (a b : ℕ)
      (ha : a < (n.factorial) ^ (d - 1) + n - 1)
      (hb : b < (n.factorial) ^ (d - 1) + n - 1),
      (n.factorial) ^ (d - 1) - 1 ≤ a → a < b → b ≤ (n.factorial) ^ (d - 1) + n - 2 →
        greedyWord d n hn r ⟨a, ha⟩ < greedyWord d n hn r ⟨b, hb⟩ := by
  have hN_ge_n := le_factorial_pow n hd
  have hdist_U' : (greedyWord d n hn).HasDistinctRows := greedyWord_hasDistinctRows d n hn
  have hlast_id : ((greedyWord d n hn).window ((n.factorial) ^ (d - 1) - 1) n (by omega)).red =
      MultiDimPerm.identity d n := by
    rw [greedyWord_window_eq_raw d n hn ⟨(n.factorial) ^ (d - 1) - 1, by omega⟩]
    have hk_eq := greedyStopStep_eq_card d n hn
    have hwin_eq : (greedyWordRaw d n hn).window ((n.factorial) ^ (d - 1) - 1) n
        (by have := greedyStopStep_eq_card d n hn; omega) =
        (greedyWordRaw d n hn).window (greedyStopStep d n hn - 1) n
          (by have := greedyStopStep_pos d n hn; omega) := by
      funext r' x; simp only [WordMatrix.window_apply]; congr 1; ext; dsimp only; omega
    rw [hwin_eq, greedyWordRaw_last_window_red d n hn]
  intro r a b ha hb ha_lo hab hb_hi
  have hdist_w : ((greedyWord d n hn).window ((n.factorial) ^ (d - 1) - 1) n
      (by omega)).HasDistinctRows :=
    window_hasDistinctRows hdist_U' ((n.factorial) ^ (d - 1) - 1) (by omega)
  let x : Fin n := ⟨a - ((n.factorial) ^ (d - 1) - 1), by omega⟩
  let y : Fin n := ⟨b - ((n.factorial) ^ (d - 1) - 1), by omega⟩
  rw [greedyWord_congr_col r (a := a) (b := ((n.factorial) ^ (d - 1) - 1) + x.1) ha (by omega)
        (by dsimp only [x]; omega),
      greedyWord_congr_col r (a := b) (b := ((n.factorial) ^ (d - 1) - 1) + y.1) hb (by omega)
        (by dsimp only [y]; omega)]
  change ((greedyWord d n hn).window ((n.factorial) ^ (d - 1) - 1) n (by omega)) r x <
    ((greedyWord d n hn).window ((n.factorial) ^ (d - 1) - 1) n (by omega)) r y
  rw [← WordMatrix.red_apply_lt_iff_of_injective (hdist_w r), hlast_id]
  simp only [MultiDimPerm.identity_apply, Equiv.Perm.coe_one, id_eq, Fin.lt_def, x, y]; omega

private lemma greedyWord_not_last_implies_covered_later {d n i : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (_hi_lo : (n.factorial) ^ (d - 1) - n + 1 ≤ i) (hi_hi : i ≤ (n.factorial) ^ (d - 1) - 1)
    {r : Fin (d - 1)}
    (hnot_last : ((greedyWord d n hn).window i n
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red
        r ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    ∃ j : ℕ, i + 1 ≤ j ∧ j ≤ (n.factorial) ^ (d - 1) - 1 ∧
      sigmaPrime d n hn i = sigmaPrime d n hn j := by
  have hN_ge_n := le_factorial_pow n hd
  have hk_eq := greedyStopStep_eq_card d n hn
  let Q : MultiDimPerm d n := ((greedyWord d n hn).window i n (by omega)).red
  have hQ_eq_sigma : Q = sigma d n hn (i + 1) (by omega) := by
    have hsub : ((greedyWord d n hn).window (i + 1 - 1) n (by omega)).red = Q := by congr 1
    rw [← hsub]; exact greedyWord_window_sigma (by omega) (by omega)
  let target : MultiDimPerm d n :=
    reindexPerm (by omega : (n - 1) + 1 = n) (largestExt (sigmaPrime d n hn i))
  obtain ⟨j_raw, hj_raw⟩ := greedyWordRaw_covers_all d n hn target
  let j : Fin ((n.factorial) ^ (d - 1)) := j_raw.cast hk_eq
  have hj_win : ((greedyWord d n hn).window j.1 n (by omega)).red = target := by
    rw [greedyWord_window_eq_raw d n hn j]; exact hj_raw
  have htarget_last : target r ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    dsimp only [target, largestExt]; rw [reindexPerm_apply]
    have hcast_last : (⟨n - 1, by omega⟩ : Fin n).cast (by omega : n = (n - 1) + 1) =
        Fin.last (n - 1) := by ext; simp only [Fin.val_cast, Fin.val_last]
    rw [hcast_last, MultiDimPerm.extend_last_apply_last]
    ext; simp only [Fin.val_cast, Fin.val_last]
  have hj_ne_i : j.1 ≠ i := by
    intro hji
    have hwin_ji : (greedyWord d n hn).window j.1 n (by omega) =
        (greedyWord d n hn).window i n (by omega) := by
      funext r1 x'; simp only [WordMatrix.window_apply, hji]
    apply hnot_last; change Q r ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩
    rw [← show target = Q by rw [← hj_win, hwin_ji]]; exact htarget_last
  let idxLast : Fin (n ^ (d - 1)) :=
    ⟨n ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (by omega : 0 < n)) Nat.one_pos⟩
  have hfin_last : finCongr (by congr 1; omega) idxLast =
      (⟨((n - 1) + 1) ^ (d - 1) - 1,
        Nat.sub_lt (Nat.pow_pos (Nat.succ_pos (n - 1))) Nat.one_pos⟩ :
        Fin (((n - 1) + 1) ^ (d - 1))) := by
    ext; simp only [finCongr_apply, Fin.val_cast, idxLast]
    have hpow : (n - 1 + 1) ^ (d - 1) = n ^ (d - 1) := by congr 1; omega
    omega
  have hj_not_lt : ¬ (j.1 < i) := by
    intro hj_lt
    have hact_i : greedyActive d n hn i = true :=
      greedyActive_of_le' (by omega) (greedyActive_greedyStopStep d n hn)
    obtain ⟨_, hused_i, hstep_i⟩ := greedy_occCountJ_invariant d n hn i hact_i
    have hocc_le : occCountJ d n hn i ≤ n ^ (d - 1) := by
      by_contra hgt_pow
      have heq_pow : occCountJ d n hn i = n ^ (d - 1) + 1 := by omega
      have hterm_i := (greedy_terminatesAt_iff_occCountJ d n hn i hact_i).mpr heq_pow
      have hfalse := greedyActive_succ_false_of_step_none' hterm_i.2
      have hact_isucc := greedyActive_of_le' (by omega : i + 1 ≤ greedyStopStep d n hn)
        (greedyActive_greedyStopStep d n hn)
      rw [hfalse] at hact_isucc; simp at hact_isucc
    obtain ⟨_, hsig_isucc⟩ := hstep_i hocc_le
    have hocc_lt_pow : occCountJ d n hn i < n ^ (d - 1) := by
      by_contra hge_pow
      have heq_pow : occCountJ d n hn i = n ^ (d - 1) := by omega
      apply hnot_last; change Q r ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩
      rw [hQ_eq_sigma, hsig_isucc]
      have hidx_eq : (⟨occCountJ d n hn i - 1, by
          rw [heq_pow]; exact Nat.sub_lt (Nat.pow_pos (by omega : 0 < n)) Nat.one_pos⟩ :
          Fin (n ^ (d - 1))) = idxLast := by ext; simp [idxLast, heq_pow]
      rw [hidx_eq, hfin_last]; exact htarget_last
    have hmem_used : idxLast ∈ Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦
        ∃ j' : Fin i,
          ((greedyMat d n hn i).window j'.1 n (by omega)).red =
            reindexPerm (by omega)
              ((sigmaPrime d n hn i).extend (finCongr (by congr 1; omega) idx))) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨j.1, hj_lt⟩, ?_⟩⟩
      have hstab_j : ((greedyMat d n hn i).window j.1 n (by omega)).red =
          ((greedyWordRaw d n hn).window j.1 n (by omega)).red := by
        rw [greedyWordRaw_def]
        exact (greedyMat_window_stabilizes_width_le (by omega : i ≤ greedyStopStep d n hn)
          (greedyActive_greedyStopStep d n hn) j.1 n (by omega)).symm
      rw [hstab_j, show ((greedyWordRaw d n hn).window j.1 n (by omega)).red =
        ((greedyWordRaw d n hn).window j_raw.1 n (by omega)).red from rfl, hj_raw]
      dsimp only [target, largestExt]; rw [hfin_last]
    rw [hused_i] at hmem_used
    have hlt_bad := (Finset.mem_filter.mp hmem_used).2; dsimp only [idxLast] at hlt_bad; omega
  refine ⟨j.1, by omega, by have := j.2; omega, ?_⟩
  have hdist_j : ((greedyWord d n hn).window j.1 n (by omega)).HasDistinctRows :=
    window_hasDistinctRows (greedyWord_hasDistinctRows d n hn) j.1 (by omega)
  have hwin_j : (greedyWord d n hn).window j.1 (n - 1) (by omega) =
      ((greedyWord d n hn).window j.1 n (by omega)).window 0 (n - 1) (by omega) := by
    funext r1 x'; simp [WordMatrix.window_apply]
  rw [← greedyWord_window_sigmaPrime (by have := j.2; omega : j.1 ≤ (n.factorial) ^ (d - 1)),
    hwin_j, red_subwindow_zero_of_distinct hn hdist_j, hj_win]
  dsimp only [target, largestExt]
  rw [red_window_zero_reindexPerm hn, MultiDimPerm.red_window_zero_extend]

private lemma greedyWord_shift_chain_of_sigmaPrime_eq {d n i j : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hi_lo : (n.factorial) ^ (d - 1) - n + 1 ≤ i) (hij : i + 1 ≤ j)
    (hj_hi : j ≤ (n.factorial) ^ (d - 1) - 1)
    (hsp : sigmaPrime d n hn i = sigmaPrime d n hn j) :
    ∀ (r : Fin (d - 1)) (a b : ℕ)
      (ha : a < (n.factorial) ^ (d - 1) + n - 1)
      (hb : b < (n.factorial) ^ (d - 1) + n - 1),
      i ≤ a → a < b → b ≤ (n.factorial) ^ (d - 1) + n - 2 →
        greedyWord d n hn r ⟨a, ha⟩ < greedyWord d n hn r ⟨b, hb⟩ := by
  have hN_ge_n := le_factorial_pow n hd
  have hdist_U' : (greedyWord d n hn).HasDistinctRows := greedyWord_hasDistinctRows d n hn
  have hN_chain : ∀ (r : Fin (d - 1)) (a b : ℕ),
      (n.factorial) ^ (d - 1) - 1 ≤ a → a < b → b ≤ (n.factorial) ^ (d - 1) + n - 2 →
        gwEntry d n hn r a < gwEntry d n hn r b := by
    intro r a b ha_lo hab hb_hi
    have ha : a < (n.factorial) ^ (d - 1) + n - 1 := by omega
    have hb : b < (n.factorial) ^ (d - 1) + n - 1 := by omega
    rw [gwEntry_of_lt ha, gwEntry_of_lt hb]
    exact greedyWord_N_chain hd hn r a b ha hb ha_lo hab hb_hi
  have hshift_lt : ∀ (r : Fin (d - 1)) (u v : ℕ), u < n - 1 → v < n - 1 →
      (gwEntry d n hn r (i + u) < gwEntry d n hn r (i + v) ↔
        gwEntry d n hn r (j + u) < gwEntry d n hn r (j + v)) := by
    intro r u v hu_lt hv_lt
    have hu : i + u < (n.factorial) ^ (d - 1) + n - 1 := by omega
    have hv : i + v < (n.factorial) ^ (d - 1) + n - 1 := by omega
    have hju : j + u < (n.factorial) ^ (d - 1) + n - 1 := by omega
    have hjv : j + v < (n.factorial) ^ (d - 1) + n - 1 := by omega
    rw [gwEntry_of_lt hu, gwEntry_of_lt hv, gwEntry_of_lt hju, gwEntry_of_lt hjv]
    have h1 := WordMatrix.red_apply_lt_iff_of_injective
      (window_hasDistinctRows hdist_U' i (by omega) r) ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
    have h2 := WordMatrix.red_apply_lt_iff_of_injective
      (window_hasDistinctRows hdist_U' j (by omega) r) ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
    rw [greedyWord_window_sigmaPrime (by omega : i ≤ (n.factorial) ^ (d - 1)), hsp,
      ← greedyWord_window_sigmaPrime (by omega : j ≤ (n.factorial) ^ (d - 1))] at h1
    simpa [WordMatrix.window_apply] using h1.symm.trans h2
  let δ := j - i
  have hδ_pos : 1 ≤ δ := by omega
  intro r
  have hiter : ∀ (m a b : ℕ), max i ((n.factorial) ^ (d - 1) - 1 - m * δ) ≤ a →
      a < b → b ≤ (n.factorial) ^ (d - 1) + n - 2 → gwEntry d n hn r a < gwEntry d n hn r b := by
    intro m; induction m with
    | zero =>
      intro a b ha_lo hab hb_hi; simp only [Nat.zero_mul, Nat.sub_zero] at ha_lo
      exact hN_chain r a b (le_trans (le_max_right _ _) ha_lo) hab hb_hi
    | succ m ih_m =>
      intro a b ha_lo hab hb_hi
      have h1 := le_trans (le_max_left _ _) ha_lo; have h2 := le_trans (le_max_right _ _) ha_lo
      have hmul : (m + 1) * δ = m * δ + δ := Nat.succ_mul m δ
      have hbound_a : max i ((n.factorial) ^ (d - 1) - 1 - m * δ) ≤ a + δ := by omega
      by_cases hb_le : b ≤ i + n - 2
      · have hIH_ab := ih_m (a + δ) (b + δ) hbound_a (by omega) (by omega)
        have hsh := hshift_lt r (a - i) (b - i) (by omega) (by omega)
        rw [← congrArg (gwEntry d n hn r) (by omega : i + (a - i) = a),
            ← congrArg (gwEntry d n hn r) (by omega : i + (b - i) = b)]
        apply hsh.mpr
        rw [congrArg (gwEntry d n hn r) (by dsimp only [δ]; omega : j + (a - i) = a + δ),
            congrArg (gwEntry d n hn r) (by dsimp only [δ]; omega : j + (b - i) = b + δ)]
        exact hIH_ab
      · have hmid_lo : max i ((n.factorial) ^ (d - 1) - 1 - m * δ) ≤ i + n - 2 :=
          max_le (by omega) (by omega)
        by_cases ha_ge_mid : i + n - 2 ≤ a
        · exact ih_m a b (le_trans hmid_lo ha_ge_mid) hab hb_hi
        · have hIH_amid := ih_m (a + δ) ((i + n - 2) + δ) hbound_a (by omega) (by omega)
          have hsh := hshift_lt r (a - i) (n - 2) (by omega) (by omega)
          have hstep1 : gwEntry d n hn r a < gwEntry d n hn r (i + n - 2) := by
            rw [← congrArg (gwEntry d n hn r) (by omega : i + (a - i) = a),
                ← congrArg (gwEntry d n hn r) (by have := hn; omega : i + (n - 2) = i + n - 2)]
            apply hsh.mpr
            rw [congrArg (gwEntry d n hn r) (by dsimp only [δ]; omega : j + (a - i) = a + δ),
                congrArg (gwEntry d n hn r)
                  (by dsimp only [δ]; omega : j + (n - 2) = (i + n - 2) + δ)]
            exact hIH_amid
          exact hstep1.trans (ih_m (i + n - 2) b hmid_lo (by omega) hb_hi)
  intro a b ha hb hia hab hb_hi; rw [← gwEntry_of_lt ha, ← gwEntry_of_lt hb]
  have hmul_ge : n ≤ n * δ := Nat.le_mul_of_pos_right n hδ_pos
  exact hiter n a b (max_le hia (by omega)) hab hb_hi

private lemma greedyWord_suffix_ends_largest {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {i : ℕ} (hi_lo : (n.factorial) ^ (d - 1) - n + 1 ≤ i)
    (hi_hi : i ≤ (n.factorial) ^ (d - 1) - 1)
    (r : Fin (d - 1)) (x : ℕ) (hx : x < (n.factorial) ^ (d - 1) + n - 1)
    (hend : i + n - 1 < (n.factorial) ^ (d - 1) + n - 1)
    (hix : i ≤ x) (hx_lt : x < i + n - 1) :
    greedyWord d n hn r ⟨x, hx⟩ < greedyWord d n hn r ⟨i + n - 1, hend⟩ := by
  have hN_ge_n := le_factorial_pow n hd
  have hdist_U' : (greedyWord d n hn).HasDistinctRows := greedyWord_hasDistinctRows d n hn
  by_contra hnot_lt
  have hnot_last : ((greedyWord d n hn).window i n (by omega)).red r ⟨n - 1, by omega⟩ ≠
      ⟨n - 1, by omega⟩ := by
    intro hlast_eq
    have hne_x : greedyWord d n hn r ⟨x, hx⟩ ≠ greedyWord d n hn r ⟨i + n - 1, hend⟩ :=
      fun heq ↦ by
        have hv := congrArg Fin.val (hdist_U' r heq); dsimp only at hv; omega
    have hgt_x : greedyWord d n hn r ⟨i + n - 1, hend⟩ < greedyWord d n hn r ⟨x, hx⟩ :=
      lt_of_le_of_ne (Nat.not_lt.mp hnot_lt) hne_x.symm
    have hdist_Q : ((greedyWord d n hn).window i n (by omega)).HasDistinctRows :=
      window_hasDistinctRows hdist_U' i (by omega)
    have hlt_perm : ((greedyWord d n hn).window i n (by omega)).red r ⟨n - 1, by omega⟩ <
        ((greedyWord d n hn).window i n (by omega)).red r ⟨x - i, by omega⟩ := by
      rw [WordMatrix.red_apply_lt_iff_of_injective (hdist_Q r)]
      have h1 : (⟨i + (⟨n - 1, by omega⟩ : Fin n).1, by omega⟩ :
          Fin ((n.factorial) ^ (d - 1) + n - 1)) = ⟨i + n - 1, hend⟩ := by
        ext; dsimp only; omega
      have h2 : (⟨i + (⟨x - i, by omega⟩ : Fin n).1, by omega⟩ :
          Fin ((n.factorial) ^ (d - 1) + n - 1)) = ⟨x, hx⟩ := by
        ext; dsimp only; omega
      simpa [WordMatrix.window_apply, h1, h2] using hgt_x
    rw [hlast_eq] at hlt_perm
    have hle : (((greedyWord d n hn).window i n (by omega)).red r ⟨x - i, by omega⟩).1 ≤ n - 1 := by
      have hlt_n := (((greedyWord d n hn).window i n (by omega)).red r ⟨x - i, by omega⟩).2
      omega
    exact not_lt_of_ge hle hlt_perm
  obtain ⟨j, hij, hj_hi, hsp⟩ :=
    greedyWord_not_last_implies_covered_later hd hn hi_lo hi_hi hnot_last
  exact hnot_lt (greedyWord_shift_chain_of_sigmaPrime_eq hd hn hi_lo hij hj_hi hsp
    r x (i + n - 1) hx hend hix hx_lt (by omega))

private lemma greedyWord_suffix_order {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    let N := (n.factorial) ^ (d - 1)
    ∀ (r : Fin (d - 1)),
      (∀ (c : ℕ) (hc : c < N + n - 1), N - n + 1 ≤ c → c ≤ N - 1 →
        greedyWord d n hn r ⟨c, hc⟩ < greedyWord d n hn r ⟨N, by
          have hN_ge_n := le_factorial_pow n hd; omega⟩) ∧
      (∀ (a b : ℕ) (ha : a < N + n - 1) (hb : b < N + n - 1),
        N ≤ a → a < b → b ≤ N + n - 2 →
          greedyWord d n hn r ⟨a, ha⟩ < greedyWord d n hn r ⟨b, hb⟩) := by
  intro N
  have hN_ge_n := le_factorial_pow n hd
  intro r
  refine ⟨fun c hc hc_lo hc_hi ↦ ?_, fun a b ha hb ha_lo hab hb_hi ↦ ?_⟩
  · have hidx : (⟨(N - n + 1) + n - 1, by omega⟩ : Fin (N + n - 1)) = ⟨N, by omega⟩ := by
      ext; dsimp only; omega
    have h1 := @greedyWord_suffix_ends_largest d n hd hn (N - n + 1) le_rfl (by omega)
      r c hc (by omega) hc_lo (by omega)
    rw [hidx] at h1; exact h1
  · have hidx : (⟨(b - (n - 1)) + n - 1, by omega⟩ : Fin (N + n - 1)) = ⟨b, hb⟩ := by
      ext; dsimp only; omega
    have h1 := @greedyWord_suffix_ends_largest d n hd hn (b - (n - 1)) (by omega) (by omega)
      r a ha (by omega) (by omega) (by omega)
    rw [hidx] at h1; exact h1

private lemma two_mul_le_factorial_add_two {n : ℕ} (hn : 2 ≤ n) :
    2 * n ≤ n.factorial + 2 := by
  induction hn with
  | refl => decide
  | @step m hm ih =>
    have hm' : 2 ≤ m := hm
    rcases eq_or_lt_of_le hm' with rfl | hm3
    · decide
    · have hfac6 : 6 ≤ m.factorial := by
        calc 6 = (3).factorial := rfl
          _ ≤ m.factorial := Nat.factorial_le (by omega)
      rw [Nat.factorial_succ]; nlinarith

/-- **Theorem 2.6**: $U_{d;n}$ is a universal cycle for
$d$-dimensional $n$-permutations. -/
theorem greedyCycle_isMultiDimPermUniversalCycle (d n : ℕ) (hn : 2 ≤ n) :
    IsMultiDimPermUniversalCycle d n (greedyCycle d n hn) := by
  let N := (n.factorial) ^ (d - 1)
  have hN_pos : 0 < N := Nat.pow_pos (Nat.factorial_pos n)
  refine IsMultiDimPermUniversalCycle.of_orderIso_uWord
    (greedyWord_isMultiDimPermUniversalWord d n hn) rfl ?_
  intro k r i₁ i₂
  by_cases hd : d ≤ 1
  · exfalso; have := r.2; omega
  · push Not at hd
    have hN_ge_n := le_factorial_pow n hd
    have h2n_le : 2 * n ≤ N + 2 := by
      calc 2 * n ≤ n.factorial + 2 := two_mul_le_factorial_add_two hn
        _ = (n.factorial) ^ 1 + 2 := by rw [pow_one]
        _ ≤ N + 2 := Nat.add_le_add_right
          (Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)) 2
    have hdist_pref : ((greedyWord d n hn).window 0 N (by omega)).HasDistinctRows :=
      window_hasDistinctRows (greedyWord_hasDistinctRows d n hn) 0 (by omega)
    have hcyc_lt : ∀ a b : Fin N,
        greedyCycle d n hn r a < greedyCycle d n hn r b ↔
          greedyWord d n hn r ⟨a.1, by omega⟩ < greedyWord d n hn r ⟨b.1, by omega⟩ := by
      intro a b
      dsimp only [greedyCycle]
      simpa only [MultiDimPerm.toWordMatrix_apply, WordMatrix.window_apply, Nat.zero_add,
        Fin.val_fin_lt] using WordMatrix.red_apply_lt_iff_of_injective (hdist_pref r) a b
    simp only [WordMatrix.cyclicWindow_apply, WordMatrix.window_apply, hcyc_lt]
    by_cases hk_nonwrap : k.1 + n ≤ N
    · have hm1 : (⟨(k.1 + i₁.1) % N, by have := Nat.mod_lt (k.1 + i₁.1) hN_pos; omega⟩ :
          Fin (N + n - 1)) = ⟨k.1 + i₁.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm2 : (⟨(k.1 + i₂.1) % N, by have := Nat.mod_lt (k.1 + i₂.1) hN_pos; omega⟩ :
          Fin (N + n - 1)) = ⟨k.1 + i₂.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hm1, hm2]
    · obtain ⟨hinit_inc, hinit_lt0⟩ := greedyWord_initial_order hd hn r
      obtain ⟨hsuf_ltN, hsuf_inc⟩ := greedyWord_suffix_order hd hn r
      let idxCyc (i : Fin n) : Fin (N + n - 1) :=
        if h : k.1 + i.1 < N then ⟨k.1 + i.1, by omega⟩ else ⟨k.1 + i.1 - N, by omega⟩
      have hmod_eq : ∀ i : Fin n,
          (⟨(k.1 + i.1) % N, by have := Nat.mod_lt (k.1 + i.1) hN_pos; omega⟩ :
            Fin (N + n - 1)) = idxCyc i := by
        intro i
        dsimp only [idxCyc]
        split_ifs with h
        · exact Fin.ext (Nat.mod_eq_of_lt h)
        · ext
          calc (k.1 + i.1) % N = ((k.1 + i.1 - N) + N) % N := by congr 1; omega
            _ = (k.1 + i.1 - N) % N := Nat.add_mod_right _ _
            _ = k.1 + i.1 - N := Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq i₁, hmod_eq i₂]
      have hcross : ∀ u v : Fin n, k.1 + u.1 < N → ¬ (k.1 + v.1 < N) →
          greedyWord d n hn r (idxCyc u) < greedyWord d n hn r (idxCyc v) ∧
          greedyWord d n hn r ⟨k.1 + u.1, by omega⟩ <
            greedyWord d n hn r ⟨k.1 + v.1, by omega⟩ := by
        intro u v hu hv
        simp only [idxCyc, hu, hv, ↓reduceDIte]
        refine ⟨?_, ?_⟩
        · have hlt0 := hinit_lt0 ⟨k.1 + u.1, by omega⟩ (by dsimp only; omega)
          by_cases hz : k.1 + v.1 - N = 0
          · have hidx0 : (⟨k.1 + v.1 - N, by omega⟩ : Fin (N + n - 1)) = ⟨0, by omega⟩ :=
              Fin.ext hz
            rw [hidx0]; exact hlt0
          · exact hlt0.trans (hinit_inc ⟨0, by omega⟩ ⟨k.1 + v.1 - N, by omega⟩
              (by dsimp only; omega) (by dsimp only; omega))
        · have hltN := hsuf_ltN (k.1 + u.1) (by omega) (by omega) (by omega)
          by_cases heqN : k.1 + v.1 = N
          · have hidxN : (⟨k.1 + v.1, by omega⟩ : Fin (N + n - 1)) = ⟨N, by omega⟩ :=
              Fin.ext heqN
            rw [hidxN]; exact hltN
          · exact hltN.trans (hsuf_inc N (k.1 + v.1) (by omega) (by omega)
              le_rfl (by omega) (by omega))
      by_cases h1 : k.1 + i₁.1 < N <;> by_cases h2 : k.1 + i₂.1 < N
      · simp only [idxCyc, h1, h2, ↓reduceDIte]
      · obtain ⟨hL, hR⟩ := hcross i₁ i₂ h1 h2
        exact iff_of_true hL hR
      · obtain ⟨hL, hR⟩ := hcross i₂ i₁ h2 h1
        exact iff_of_false (lt_asymm hL) (lt_asymm hR)
      · simp only [idxCyc, h1, h2, ↓reduceDIte]
        let fL : Fin (n - 1) → ℕ := fun t ↦ greedyWord d n hn r ⟨t.1, by omega⟩
        let fR : Fin (n - 1) → ℕ := fun t ↦ greedyWord d n hn r ⟨N + t.1, by omega⟩
        have hfL : StrictMono fL := fun a b hab ↦
          hinit_inc ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab b.2
        have hfR : StrictMono fR := fun a b hab ↦
          hsuf_inc (N + a.1) (N + b.1) (by omega) (by omega) (by omega) (by omega) (by omega)
        let t₁ : Fin (n - 1) := ⟨k.1 + i₁.1 - N, by omega⟩
        let t₂ : Fin (n - 1) := ⟨k.1 + i₂.1 - N, by omega⟩
        have hR1 : greedyWord d n hn r ⟨k.1 + i₁.1, by omega⟩ = fR t₁ :=
          greedyWord_congr_col r (by omega) (by omega) (by dsimp only [t₁]; omega)
        have hR2 : greedyWord d n hn r ⟨k.1 + i₂.1, by omega⟩ = fR t₂ :=
          greedyWord_congr_col r (by omega) (by omega) (by dsimp only [t₂]; omega)
        rw [hR1, hR2]
        exact (hfL.lt_iff_lt (a := t₁) (b := t₂)).trans
          (hfR.lt_iff_lt (a := t₁) (b := t₂)).symm

end Theorem26UniversalCycle

section SpecializationsAndExamples

/-- **Section 1.5 specialization ($d = 2$)**: for every $n \ge 2$, the greedy algorithm produces
the Gao–Kitaev–Steiner–Zhang universal word $U'_n$ and universal cycle $U_n$ for ordinary
$n$-permutations. -/
theorem gksz_perm_uword_and_ucycle {n : ℕ} (hn : 2 ≤ n) :
    IsMultiDimPermUniversalWord 2 n (greedyWord 2 n hn) ∧
      IsMultiDimPermUniversalCycle 2 n (greedyCycle 2 n hn) :=
  ⟨greedyWord_isMultiDimPermUniversalWord 2 n hn,
   greedyCycle_isMultiDimPermUniversalCycle 2 n hn⟩

/-- **Concrete specialization ($d = 3, n = 2$)**: the greedy universal cycle `greedyCycle 3 2`
is a universal cycle for $3$-dimensional $2$-permutations. -/
theorem greedyCycle_three_two_is_ucycle :
    IsMultiDimPermUniversalCycle 3 2 (greedyCycle 3 2 (by decide)) :=
  greedyCycle_isMultiDimPermUniversalCycle 3 2 (by decide)

end SpecializationsAndExamples

end Papers.arxiv_2408_05984
