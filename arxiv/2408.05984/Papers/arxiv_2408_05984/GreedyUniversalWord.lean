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

public import Papers.arxiv_2408_05984.GreedyAlgo

/-!
# Greedy Universal Words for Multi-Dimensional Permutations

This module establishes the termination step, coverage property, and universal word theorem for
the greedy construction of $U'_{d;n}$ for $d$-dimensional $n$-permutations from Section 2 of
Sergey Kitaev and Dun Qiu, *"On a family of universal cycles for multi-dimensional permutations"*
(`arXiv:2408.05984`), under standard Lean axioms:

1. **Termination step and raw greedy output**:
   `greedyStopStep d n hn` extracts the unique termination step $k^*$ of the greedy algorithm
   (`greedyTerminatesAt_greedyStopStep`, `greedyStopStep_eq_of_terminatesAt`,
   `greedyStopStep_pos`, `greedyActive_greedyStopStep`), and `greedyWordRaw d n hn` packages the
   terminated matrix $U'_{d;n,k^*}$ along with its window-reduction invariants
   (`greedyWordRaw_last_window_red`, `greedyWordRaw_window_sigmaPrime`,
   `greedyWordRaw_window_sigma`).
2. **Coverage of all $d$-dimensional $n$-permutations (Section 2, Lemma 2.4)**:
   `greedyWordRaw_covers_all` proves by contradiction and repeated application of the largest
   right extension that every $d$-dimensional $n$-permutation occurs as the row-wise reduced form
   of some $n$ consecutive columns of $U'_{d;n,k^*}$.
3. **Universal word theorem (Section 2, Theorem 2.5)**:
   Combining pairwise distinctness of length-$n$ reduced windows with coverage yields
   $k^* = (n!)^{d-1}$ (`greedyStopStep_eq_card`) and shows that the reindexed matrix
   `greedyWord d n hn` is a universal word for $d$-dimensional $n$-permutations
   (`greedyWord_isMultiDimPermUniversalWord`).

## Main declarations

- `greedyStopStep`, `greedyTerminatesAt_greedyStopStep`, `greedyStopStep_pos`,
  `greedyActive_greedyStopStep`, `greedyStopStep_eq_of_terminatesAt`
- `greedyWordRaw`, `greedyWordRaw_last_window_red`, `greedyWordRaw_window_sigmaPrime`,
  `greedyWordRaw_window_sigma`
- `greedyWordRaw_covers_all`
- `greedyStopStep_eq_card`, `greedyWord`, `greedyWord_hasDistinctRows`,
  `greedyWord_window_eq_raw`, `greedyWord_isMultiDimPermUniversalWord`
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
    (hact : greedyActive d n hn (k + 1) = true) :
    greedyActive d n hn k = true := by
  by_cases hk : greedyActive d n hn k = true
  · exact hk
  · exfalso
    have hfalse : greedyActive d n hn (k + 1) = false := by
      change (greedyState d n hn (k + 1)).1 = false
      rw [greedyState_succ_eq]; simp [hk]
    rw [hfalse] at hact; simp at hact

private lemma greedyActive_of_le' {d n j k : ℕ} {hn : 2 ≤ n} (hjk : j ≤ k)
    (hact : greedyActive d n hn k = true) :
    greedyActive d n hn j = true := by
  induction hjk with
  | refl => exact hact
  | step _ ih => exact ih (greedyActive_of_succ' hact)

private lemma greedyActive_succ_false_of_step_none' {d n k : ℕ} {hn : 2 ≤ n}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = none) :
    greedyActive d n hn (k + 1) = false := by
  change (greedyState d n hn (k + 1)).1 = false
  rw [greedyState_succ_eq]
  by_cases hk : greedyActive d n hn k = true <;> simp [hk, hstep]

private lemma greedyStepOpt_ne_none_of_active_succ {d n k : ℕ} {hn : 2 ≤ n}
    (hact : greedyActive d n hn (k + 1) = true) :
    greedyStepOpt d n hn k (greedyMat d n hn k) ≠ none := by
  intro hnone
  have hfalse := greedyActive_succ_false_of_step_none' hnone
  rw [hfalse] at hact; simp at hact

private lemma greedyState_succ_of_step_some' {d n k : ℕ} {hn : 2 ≤ n}
    (hk : greedyActive d n hn k = true) {M' : WordMatrix (d - 1) (k + 1 + (n - 1)) ℕ}
    (hstep : greedyStepOpt d n hn k (greedyMat d n hn k) = some M') :
    greedyMat d n hn (k + 1) = M' := by
  change (greedyState d n hn (k + 1)).2 = M'
  rw [greedyState_succ_eq]; simp [hk, hstep]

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
  cases hstep
  exact ⟨hne, rfl⟩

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

private lemma le_factorial_pow {d : ℕ} (n : ℕ) (hd : 2 ≤ d) :
    n ≤ (n.factorial) ^ (d - 1) := by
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

private lemma red_subwindow_one_of_distinct {d n : ℕ} (hn : 2 ≤ n)
    {M : WordMatrix (d - 1) n ℕ} (hM : M.HasDistinctRows) :
    (M.window 1 (n - 1) (by omega)).red =
      ((MultiDimPerm.toWordMatrix M.red).window 1 (n - 1) (by omega)).red := by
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

end ActiveAndWindowHelpers

section TerminationStepAndRawWord

/-- The unique termination step $k^*$ of the greedy algorithm constructing $U'_{d;n}$. -/
noncomputable def greedyStopStep (d n : ℕ) (hn : 2 ≤ n) : ℕ :=
  Classical.choose (exists_unique_greedyTerminatesAt d n hn).exists

/-- The greedy algorithm terminates at `greedyStopStep d n hn`. -/
theorem greedyTerminatesAt_greedyStopStep (d n : ℕ) (hn : 2 ≤ n) :
    greedyTerminatesAt d n hn (greedyStopStep d n hn) :=
  (Classical.choose_spec (exists_unique_greedyTerminatesAt d n hn).exists).2.2

/-- The termination step `greedyStopStep d n hn` is at least `1`. -/
theorem greedyStopStep_pos (d n : ℕ) (hn : 2 ≤ n) :
    1 ≤ greedyStopStep d n hn :=
  (Classical.choose_spec (exists_unique_greedyTerminatesAt d n hn).exists).1

/-- The greedy algorithm is active at its termination step `greedyStopStep d n hn`. -/
theorem greedyActive_greedyStopStep (d n : ℕ) (hn : 2 ≤ n) :
    greedyActive d n hn (greedyStopStep d n hn) = true :=
  (greedyTerminatesAt_greedyStopStep d n hn).1

/-- Any step `k` at which the greedy algorithm terminates equals `greedyStopStep d n hn`. -/
theorem greedyStopStep_eq_of_terminatesAt {d n k : ℕ} (hn : 2 ≤ n)
    (hk : greedyTerminatesAt d n hn k) :
    greedyStopStep d n hn = k := by
  have hb := greedyTerminatesAt_bounds d n hn hk
  exact (exists_unique_greedyTerminatesAt d n hn).unique
    (Classical.choose_spec (exists_unique_greedyTerminatesAt d n hn).exists)
    ⟨hb.1, hb.2, hk⟩

/-- Raw output matrix $U'_{d;n,k^*}$ of the greedy algorithm at its termination step
$k^* = \text{greedyStopStep } d\ n\ hn$. -/
noncomputable def greedyWordRaw (d n : ℕ) (hn : 2 ≤ n) :
    WordMatrix (d - 1) (greedyStopStep d n hn + (n - 1)) ℕ :=
  greedyMat d n hn (greedyStopStep d n hn)

/-- Definitional equation for `greedyWordRaw`. -/
lemma greedyWordRaw_def (d n : ℕ) (hn : 2 ≤ n) :
    greedyWordRaw d n hn = greedyMat d n hn (greedyStopStep d n hn) := by
  rfl

private lemma greedyWordRaw_hasDistinctRows (d n : ℕ) (hn : 2 ≤ n) :
    (greedyWordRaw d n hn).HasDistinctRows :=
  greedyMat_hasDistinctRows d n hn (greedyStopStep d n hn) (greedyActive_greedyStopStep d n hn)

/-- The final window of $n$ consecutive columns of $U'_{d;n,k^*}$ reduces to the
$d$-dimensional identity permutation. -/
theorem greedyWordRaw_last_window_red (d n : ℕ) (hn : 2 ≤ n) :
    ((greedyWordRaw d n hn).window (greedyStopStep d n hn - 1) n
      (by have := greedyStopStep_pos d n hn; omega)).red =
      MultiDimPerm.identity d n := by
  have hpos := greedyStopStep_pos d n hn
  have hterm := greedyTerminatesAt_greedyStopStep d n hn
  have hact := greedyActive_greedyStopStep d n hn
  exact (greedy_terminatesAt_iff_sigma_eq_identity d n hn
    (greedyStopStep d n hn) hpos hact).mp hterm

/-- For every $j \le k^*$, the $(n - 1)$-column window of $U'_{d;n,k^*}$ starting at column
$j$ has reduced form `sigmaPrime d n hn j`. -/
theorem greedyWordRaw_window_sigmaPrime {d n j : ℕ} {hn : 2 ≤ n}
    (hj : j ≤ greedyStopStep d n hn) :
    ((greedyWordRaw d n hn).window j (n - 1) (by omega)).red = sigmaPrime d n hn j :=
  greedyMat_window_stabilizes_width_le hj (greedyActive_greedyStopStep d n hn) j (n - 1) (by omega)

/-- For every $1 \le j \le k^*$, the $n$-column window of $U'_{d;n,k^*}$ starting at column
$j - 1$ has reduced form `sigma d n hn j hj1`. -/
theorem greedyWordRaw_window_sigma {d n j : ℕ} {hn : 2 ≤ n} (hj1 : 1 ≤ j)
    (hj : j ≤ greedyStopStep d n hn) :
    ((greedyWordRaw d n hn).window (j - 1) n (by omega)).red = sigma d n hn j hj1 :=
  greedyMat_window_stabilizes_width_le hj (greedyActive_greedyStopStep d n hn) (j - 1) n (by omega)

private lemma sigmaPrime_greedyStopStep_eq_identity (d n : ℕ) (hn : 2 ≤ n) :
    sigmaPrime d n hn (greedyStopStep d n hn) = MultiDimPerm.identity d (n - 1) := by
  let k := greedyStopStep d n hn
  have hpos : 1 ≤ k := greedyStopStep_pos d n hn
  have hact : greedyActive d n hn k = true := greedyActive_greedyStopStep d n hn
  have hlast : ((greedyMat d n hn k).window (k - 1) n (by omega)).red =
      MultiDimPerm.identity d n :=
    greedyWordRaw_last_window_red d n hn
  have hdist : ((greedyMat d n hn k).window (k - 1) n (by omega)).HasDistinctRows := by
    intro r a b heq
    have hrow := greedyMat_hasDistinctRows d n hn k hact r heq
    exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
  have hwin : (greedyMat d n hn k).window k (n - 1) (by omega) =
      ((greedyMat d n hn k).window (k - 1) n (by omega)).window 1 (n - 1) (by omega) := by
    funext r i
    simp only [WordMatrix.window_apply]
    congr 1; ext; dsimp only; omega
  rw [sigmaPrime_def, hwin, red_subwindow_one_of_distinct hn hdist, hlast]
  symm
  apply WordMatrix.eq_red_of_lt_iff
  intro r i₁ i₂
  simp [WordMatrix.window_apply]

end TerminationStepAndRawWord

section Lemma24Coverage

private noncomputable def largestExt {d m : ℕ} (Q : MultiDimPerm d m) : MultiDimPerm d (m + 1) :=
  Q.extend ⟨(m + 1) ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (Nat.succ_pos m)) Nat.one_pos⟩

private noncomputable def stepLargest {d n : ℕ} (hn : 2 ≤ n) (P : MultiDimPerm d n) :
    MultiDimPerm d n :=
  reindexPerm (by omega : (n - 1) + 1 = n)
    (largestExt (P.toWordMatrix.window 1 (n - 1) (by omega)).red)

private lemma perm_card_lt_eq_val' {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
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

private lemma stepLargest_iter_eq_self_of_ge {d n : ℕ} (hn : 2 ≤ n) (P : MultiDimPerm d n)
    {m : ℕ} (hm : m ≤ n) :
    ∀ (r : Fin (d - 1)) (i : Fin n), n - m ≤ i.1 →
      ((stepLargest hn)^[m] P) r i = i := by
  induction m with
  | zero =>
    intro r i hi
    have hi2 := i.2
    omega
  | succ m ih =>
    intro r i hi
    rw [Function.iterate_succ_apply']
    let R := (stepLargest hn)^[m] P
    have hR : ∀ (r' : Fin (d - 1)) (b : Fin n), n - m ≤ b.1 → R r' b = b := ih (by omega)
    let W : WordMatrix (d - 1) (n - 1) ℕ := R.toWordMatrix.window 1 (n - 1) (by omega)
    have hW_dist : W.HasDistinctRows := by
      intro r' a b heq
      simp only [W, WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply] at heq
      have hc := (R r').injective (Fin.ext heq)
      exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hc)
    let Q' : MultiDimPerm d (n - 1) := W.red
    have hQ' : ∀ (a : Fin (n - 1)), (n - 1) - m ≤ a.1 → Q' r a = a := by
      intro a ha
      ext
      rw [← perm_card_lt_eq_val' (Q' r) (Q' r a)]
      have hfilt : (Finset.univ.filter fun k : Fin (n - 1) ↦ Q' r k < Q' r a) =
          Finset.Iio a := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Q']
        rw [WordMatrix.red_apply_lt_iff_of_injective (hW_dist r)]
        simp only [W, WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, Fin.val_fin_lt]
        have ha_lt : a.1 < n - 1 := a.2
        have hk_lt : k.1 < n - 1 := k.2
        have hRa : R r ⟨1 + a.1, by omega⟩ = ⟨1 + a.1, by omega⟩ :=
          hR r ⟨1 + a.1, by omega⟩ (by dsimp only; omega)
        rw [hRa]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
        · by_contra hge
          have hRk : R r ⟨1 + k.1, by omega⟩ = ⟨1 + k.1, by omega⟩ :=
            hR r ⟨1 + k.1, by omega⟩ (by dsimp only; omega)
          rw [hRk] at hlt
          have hlt' : 1 + k.1 < 1 + a.1 := hlt
          omega
        · by_cases hk_hi : n - m ≤ 1 + k.1
          · have hRk : R r ⟨1 + k.1, by omega⟩ = ⟨1 + k.1, by omega⟩ :=
              hR r ⟨1 + k.1, by omega⟩ (by dsimp only; omega)
            rw [hRk]
            exact Fin.lt_def.mpr (by dsimp only; omega)
          · by_contra hge
            have hge' : ¬ ((R r ⟨1 + k.1, by omega⟩).1 < 1 + a.1) := fun hlt2 ↦
              hge (Fin.lt_def.mpr hlt2)
            have hle : n - m ≤ (R r ⟨1 + k.1, by omega⟩).1 := by omega
            have hfix := hR r (R r ⟨1 + k.1, by omega⟩) hle
            have hinj := (R r).injective hfix
            have hval := congrArg Fin.val hinj
            dsimp only at hval
            omega
      rw [hfilt, Fin.card_Iio]
    dsimp only [stepLargest, R, Q']
    rw [reindexPerm_apply]
    by_cases hilast : i.1 = n - 1
    · have hcast : i.cast (by omega : n = (n - 1) + 1) = Fin.last (n - 1) := by
        ext; simp [hilast]
      rw [hcast]
      dsimp only [largestExt]
      rw [MultiDimPerm.extend_last_apply_last]
      ext; simp [hilast]
    · let a : Fin (n - 1) := ⟨i.1, by omega⟩
      have hcast : i.cast (by omega : n = (n - 1) + 1) = a.castSucc := by
        ext; simp [a]
      rw [hcast]
      dsimp only [largestExt]
      rw [MultiDimPerm.extend_last_apply_castSucc, hQ' a (by simp [a]; omega)]
      ext; simp [a]

private lemma stepLargest_iter_n_eq_identity {d n : ℕ} (hn : 2 ≤ n) (P : MultiDimPerm d n) :
    (stepLargest hn)^[n] P = MultiDimPerm.identity d n := by
  funext r
  apply Equiv.Perm.ext
  intro i
  rw [stepLargest_iter_eq_self_of_ge hn P le_rfl r i (by simp)]
  rfl

private lemma card_suffix_eq_occBefore (d n : ℕ) (hn : 2 ≤ n) (Q' : MultiDimPerm d (n - 1)) :
    #{i : Fin (greedyStopStep d n hn) | sigmaPrime d n hn (i.1 + 1) = Q'} =
      #{j ∈ Finset.range (greedyStopStep d n hn) | sigmaPrime d n hn j = Q'} := by
  let k := greedyStopStep d n hn
  have hpos : 1 ≤ k := greedyStopStep_pos d n hn
  have hsp_k : sigmaPrime d n hn k = MultiDimPerm.identity d (n - 1) :=
    sigmaPrime_greedyStopStep_eq_identity d n hn
  have hsp_0 : sigmaPrime d n hn 0 = MultiDimPerm.identity d (n - 1) := by
    rw [sigmaPrime_def, greedyMat_zero, greedyInit_def]
    have hwin : (reindexCols (Nat.zero_add (n - 1)).symm
        (MultiDimPerm.identity d (n - 1)).toWordMatrix).window 0 (n - 1) (by omega) =
        (MultiDimPerm.identity d (n - 1)).toWordMatrix := by
      funext r i
      simp [WordMatrix.window_apply, reindexCols_apply]
    rw [hwin, MultiDimPerm.red_toWordMatrix]
  let S₁ := Finset.univ.filter fun i : Fin k ↦ sigmaPrime d n hn (i.1 + 1) = Q'
  refine Finset.card_bij
    (fun (i : Fin k) (_ : i ∈ S₁) ↦ if i.1 + 1 = k then 0 else i.1 + 1) ?_ ?_ ?_
  · intro i hi
    have hsp : sigmaPrime d n hn (i.1 + 1) = Q' := (Finset.mem_filter.mp hi).2
    split_ifs with hlast
    · rw [hlast, hsp_k] at hsp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, hsp_0.trans hsp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsp⟩
  · intro i₁ _ i₂ _ heq
    split_ifs at heq <;> exact Fin.ext (by omega)
  · intro j hj
    have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_sp : sigmaPrime d n hn j = Q' := (Finset.mem_filter.mp hj).2
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsub : k - 1 + 1 = k := by omega
        rw [hsub, hsp_k, ← hsp_0, hj_sp]
      · simp [show k - 1 + 1 = k by omega]
    · refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsub : j - 1 + 1 = j := by omega
        rw [hsub, hj_sp]
      · dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        omega

private lemma perm_entry_succ_of_suffix {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin (n - 1)))
    (hτ : ∀ a' b' : Fin (n - 1), τ a' < τ b' ↔ σ ⟨1 + a'.1, by omega⟩ < σ ⟨1 + b'.1, by omega⟩)
    (i' : Fin (n - 1)) :
    (σ ⟨1 + i'.1, by omega⟩).1 =
      if (σ ⟨0, by omega⟩).1 ≤ (τ i').1 then (τ i').1 + 1 else (τ i').1 := by
  let c := σ ⟨0, by omega⟩
  let y := σ ⟨1 + i'.1, by omega⟩
  have hcy : c ≠ y := σ.injective.ne (Fin.ne_of_val_ne (by dsimp only; omega))
  have hcy_val : c.1 ≠ y.1 := Fin.val_ne_of_ne hcy
  have hτ_val : (τ i').1 = #{a' : Fin (n - 1) | σ ⟨1 + a'.1, by omega⟩ < y} := by
    rw [← perm_card_lt_eq_val' τ (τ i')]
    congr 1; ext a'; simp [hτ a' i', y]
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
  have hy_val : y.1 = (if c < y then 1 else 0) + (τ i').1 := by
    rw [← perm_card_lt_eq_val' σ y, hpart, Finset.card_union_of_disjoint hdisj, hS₁_card, hτ_val]
    dsimp only [S₀]
    split_ifs <;> simp
  dsimp only [c, y] at hcy_val hy_val ⊢
  split_ifs at hy_val ⊢ with hlt hle hle <;> omega

private lemma perm_suffix_firstCol_inj {d n : ℕ} (hn : 2 ≤ n)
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
    rw [hi_eq]; exact h0
  · let i' : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
    have hi_eq : i = ⟨1 + i'.1, by omega⟩ := Fin.ext (by simp [i']; omega)
    have hτ₁ : ∀ a' b' : Fin (n - 1),
        P r a' < P r b' ↔ Q₁ r ⟨1 + a'.1, by omega⟩ < Q₁ r ⟨1 + b'.1, by omega⟩ := by
      intro a' b'
      have hd₁ : (Q₁.toWordMatrix.window 1 (n - 1) (by omega)).HasDistinctRows := by
        intro r' x y heq
        simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply] at heq
        have hc := (Q₁ r').injective (Fin.ext heq)
        exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hc)
      rw [← hQ₁, WordMatrix.red_apply_lt_iff_of_injective (hd₁ r)]
      rfl
    have hτ₂ : ∀ a' b' : Fin (n - 1),
        P r a' < P r b' ↔ Q₂ r ⟨1 + a'.1, by omega⟩ < Q₂ r ⟨1 + b'.1, by omega⟩ := by
      intro a' b'
      have hd₂ : (Q₂.toWordMatrix.window 1 (n - 1) (by omega)).HasDistinctRows := by
        intro r' x y heq
        simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply] at heq
        have hc := (Q₂ r').injective (Fin.ext heq)
        exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hc)
      rw [← hQ₂, WordMatrix.red_apply_lt_iff_of_injective (hd₂ r)]
      rfl
    rw [hi_eq]
    ext
    rw [perm_entry_succ_of_suffix hn (Q₁ r) (P r) hτ₁ i',
      perm_entry_succ_of_suffix hn (Q₂ r) (P r) hτ₂ i', h0]

private lemma greedyWordRaw_window_prefix_eq_sigmaPrime {d n : ℕ} (hn : 2 ≤ n)
    (i : Fin (greedyStopStep d n hn)) :
    ((MultiDimPerm.toWordMatrix
        (((greedyWordRaw d n hn).window i.1 n (by omega)).red)).window 0 (n - 1) (by omega)).red =
      sigmaPrime d n hn i.1 := by
  have hdist : ((greedyWordRaw d n hn).window i.1 n (by omega)).HasDistinctRows := by
    intro r a b heq
    have hrow := greedyWordRaw_hasDistinctRows d n hn r heq
    exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
  have hwin : (greedyWordRaw d n hn).window i.1 (n - 1) (by omega) =
      ((greedyWordRaw d n hn).window i.1 n (by omega)).window 0 (n - 1) (by omega) := by
    funext r a; simp [WordMatrix.window_apply]
  rw [← greedyWordRaw_window_sigmaPrime (Nat.le_of_lt i.2), hwin,
    red_subwindow_zero_of_distinct hn hdist]

private lemma greedyWordRaw_window_suffix_eq_sigmaPrime {d n : ℕ} (hn : 2 ≤ n)
    (i : Fin (greedyStopStep d n hn)) :
    ((MultiDimPerm.toWordMatrix
        (((greedyWordRaw d n hn).window i.1 n (by omega)).red)).window 1 (n - 1) (by omega)).red =
      sigmaPrime d n hn (i.1 + 1) := by
  have hdist : ((greedyWordRaw d n hn).window i.1 n (by omega)).HasDistinctRows := by
    intro r a b heq
    have hrow := greedyWordRaw_hasDistinctRows d n hn r heq
    exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
  have hwin : (greedyWordRaw d n hn).window (i.1 + 1) (n - 1) (by omega) =
      ((greedyWordRaw d n hn).window i.1 n (by omega)).window 1 (n - 1) (by omega) := by
    funext r a; simp only [WordMatrix.window_apply]; congr 1; ext; dsimp only; omega
  rw [← greedyWordRaw_window_sigmaPrime i.2, hwin, red_subwindow_one_of_distinct hn hdist]

private lemma used_idx_lt_occCountJ {d n : ℕ} (hn : 2 ≤ n)
    (i : Fin (greedyStopStep d n hn)) (idx : Fin (n ^ (d - 1)))
    (hi : ((greedyWordRaw d n hn).window i.1 n (by omega)).red =
      reindexPerm (by omega)
        ((sigmaPrime d n hn i.1).extend (finCongr (by congr 1; omega) idx))) :
    idx.1 < occCountJ d n hn i.1 := by
  have hact_i : greedyActive d n hn i.1 = true :=
    greedyActive_of_le' (Nat.le_of_lt i.2) (greedyActive_greedyStopStep d n hn)
  obtain ⟨_, _, hstep_i⟩ := greedy_occCountJ_invariant d n hn i.1 hact_i
  have hocc_le : occCountJ d n hn i.1 ≤ n ^ (d - 1) := by
    by_contra hgt
    have heq : occCountJ d n hn i.1 = n ^ (d - 1) + 1 := by omega
    have hterm := (greedy_terminatesAt_iff_occCountJ d n hn i.1 hact_i).mpr heq
    have hfalse := greedyActive_succ_false_of_step_none' hterm.2
    have hact_succ := greedyActive_of_le' (i.2 : i.1 + 1 ≤ greedyStopStep d n hn)
      (greedyActive_greedyStopStep d n hn)
    rw [hfalse] at hact_succ
    simp at hact_succ
  obtain ⟨_, hsig_succ⟩ := hstep_i hocc_le
  have hwin_eq : ((greedyWordRaw d n hn).window i.1 n (by omega)).red =
      sigma d n hn (i.1 + 1) (by omega) :=
    greedyWordRaw_window_sigma (by omega) i.2
  rw [hwin_eq, hsig_succ] at hi
  have hext := (finCongr (by congr 1; omega)).injective
    ((MultiDimPerm.extend_injective (sigmaPrime d n hn i.1)) (reindexPerm_injective _ hi))
  have hv : idx.1 = occCountJ d n hn i.1 - 1 := (congrArg Fin.val hext).symm
  omega

private lemma not_covered_stepLargest {d n : ℕ} (hn : 2 ≤ n) (P : MultiDimPerm d n)
    (hnot : ∀ j : Fin (greedyStopStep d n hn),
      ((greedyWordRaw d n hn).window j.1 n (by omega)).red ≠ P) :
    ∀ j : Fin (greedyStopStep d n hn),
      ((greedyWordRaw d n hn).window j.1 n (by omega)).red ≠ stepLargest hn P := by
  intro j hj
  let k := greedyStopStep d n hn
  have hact : greedyActive d n hn k = true := greedyActive_greedyStopStep d n hn
  let Q' : MultiDimPerm d (n - 1) := (P.toWordMatrix.window 1 (n - 1) (by omega)).red
  have hsp_j : sigmaPrime d n hn j.1 = Q' := by
    rw [← greedyWordRaw_window_prefix_eq_sigmaPrime hn j, hj]
    dsimp only [stepLargest, largestExt]
    rw [red_window_zero_reindexPerm hn, MultiDimPerm.red_window_zero_extend]
  let idxLast : Fin (n ^ (d - 1)) :=
    ⟨n ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (by omega)) Nat.one_pos⟩
  have hused_last : idxLast ∈ Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦
      ∃ i : Fin k,
        ((greedyWordRaw d n hn).window i.1 n (by omega)).red =
          reindexPerm (by omega) (Q'.extend (finCongr (by congr 1; omega) idx))) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, ?_⟩⟩
    have hidx_eq : finCongr (by congr 1; omega) idxLast =
        (⟨((n - 1) + 1) ^ (d - 1) - 1,
          Nat.sub_lt (Nat.pow_pos (Nat.succ_pos (n - 1))) Nat.one_pos⟩ :
          Fin (((n - 1) + 1) ^ (d - 1))) := by
      ext
      simp only [finCongr_apply, Fin.val_cast]
      dsimp only [idxLast]
      have hpow : (n - 1 + 1) ^ (d - 1) = n ^ (d - 1) := by congr 1; omega
      omega
    rw [hidx_eq]
    exact hj
  have hsub : (Finset.univ.filter fun idx : Fin (n ^ (d - 1)) ↦
      ∃ i : Fin k,
        ((greedyWordRaw d n hn).window i.1 n (by omega)).red =
          reindexPerm (by omega) (Q'.extend (finCongr (by congr 1; omega) idx))) ⊆
      Finset.univ.filter (fun idx : Fin (n ^ (d - 1)) ↦
        idx.1 < #{i ∈ Finset.range k | sigmaPrime d n hn i = Q'}) := by
    intro idx hidx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hidx).2
    have hsp_i : sigmaPrime d n hn i.1 = Q' := by
      rw [← greedyWordRaw_window_prefix_eq_sigmaPrime hn i, hi,
        red_window_zero_reindexPerm hn, MultiDimPerm.red_window_zero_extend]
    have hocc_i_le : occCountJ d n hn i.1 ≤
        #{m ∈ Finset.range k | sigmaPrime d n hn m = Q'} := by
      rw [occCountJ_def, hsp_i]
      exact Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (by have := i.2; omega)))
    have hidx_lt : idx.1 < occCountJ d n hn i.1 :=
      used_idx_lt_occCountJ hn i idx (by rw [hsp_i]; exact hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hidx_lt hocc_i_le⟩
  have hlt_occ : n ^ (d - 1) - 1 < #{i ∈ Finset.range k | sigmaPrime d n hn i = Q'} :=
    (Finset.mem_filter.mp (hsub hused_last)).2
  let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ sigmaPrime d n hn (i.1 + 1) = Q'
  have hT_card : T.card = #{i ∈ Finset.range k | sigmaPrime d n hn i = Q'} :=
    card_suffix_eq_occBefore d n hn Q'
  let S_suf : Finset (MultiDimPerm d n) := Finset.univ.filter
    fun R : MultiDimPerm d n ↦ (R.toWordMatrix.window 1 (n - 1) (by omega)).red = Q'
  have hS_suf_card : S_suf.card ≤ n ^ (d - 1) := by
    have hinj : Set.InjOn (fun R : MultiDimPerm d n ↦ fun r : Fin (d - 1) ↦ R r ⟨0, by omega⟩)
        (S_suf : Set (MultiDimPerm d n)) := by
      intro R₁ hR₁ R₂ hR₂ hcol0
      exact perm_suffix_firstCol_inj hn Q'
        (Finset.mem_filter.mp hR₁).2 (Finset.mem_filter.mp hR₂).2 hcol0
    have hle := Finset.card_image_of_injOn hinj
    have hcard_le := Finset.card_le_card (Finset.subset_univ
      (S_suf.image (fun R : MultiDimPerm d n ↦ fun r : Fin (d - 1) ↦ R r ⟨0, by omega⟩)))
    rw [hle, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard_le
    exact hcard_le
  let w : Fin k → MultiDimPerm d n := fun i ↦
    ((greedyWordRaw d n hn).window i.1 n (by omega)).red
  have hw_img_sub : T.image w ⊆ S_suf := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨i, hi, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [greedyWordRaw_window_suffix_eq_sigmaPrime hn i]
    exact (Finset.mem_filter.mp hi).2
  have hw_inj : Set.InjOn w (T : Set (Fin k)) := by
    intro i₁ _ i₂ _ heq
    have hi₁ : i₁.1 < k := i₁.2
    have hi₂ : i₂.1 < k := i₂.2
    exact Fin.ext (sigma_injOn d n hn k hact hi₁ hi₂
      (by simp only [hi₁, hi₂, ↓reduceDIte]; exact heq))
  have hT_le_pow : T.card ≤ n ^ (d - 1) := by
    calc T.card = (T.image w).card := (Finset.card_image_of_injOn hw_inj).symm
      _ ≤ S_suf.card := Finset.card_le_card hw_img_sub
      _ ≤ n ^ (d - 1) := hS_suf_card
  have hw_eq : T.image w = S_suf :=
    Finset.eq_of_subset_of_card_le hw_img_sub (by
      rw [Finset.card_image_of_injOn hw_inj, hT_card]
      have hpow_pos : 1 ≤ n ^ (d - 1) := Nat.one_le_pow (d - 1) n (by omega)
      omega)
  have hP_mem : P ∈ S_suf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [← hw_eq] at hP_mem
  rcases Finset.mem_image.mp hP_mem with ⟨i, _, hiP⟩
  exact hnot i hiP

/-- **Lemma 2.4**: the raw greedy matrix $U'_{d;n,k^*}$ covers every
$d$-dimensional $n$-permutation as the row-wise reduced form of at least one window of $n$
consecutive columns. -/
theorem greedyWordRaw_covers_all (d n : ℕ) (hn : 2 ≤ n) (P : MultiDimPerm d n) :
    ∃ j : Fin (greedyStopStep d n hn),
      ((greedyWordRaw d n hn).window j.1 n (by omega)).red = P := by
  by_contra hnot
  push Not at hnot
  have hnot_iter : ∀ m : ℕ, ∀ j : Fin (greedyStopStep d n hn),
      ((greedyWordRaw d n hn).window j.1 n (by omega)).red ≠ (stepLargest hn)^[m] P := by
    intro m
    induction m with
    | zero => exact hnot
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact not_covered_stepLargest hn ((stepLargest hn)^[m] P) ih
  have hnot_id := hnot_iter n ⟨greedyStopStep d n hn - 1,
    Nat.sub_lt (greedyStopStep_pos d n hn) Nat.one_pos⟩
  rw [stepLargest_iter_n_eq_identity hn P] at hnot_id
  exact hnot_id (greedyWordRaw_last_window_red d n hn)

end Lemma24Coverage

section Theorem25UniversalWord

/-- **Theorem 2.5 (Termination step count)**: the greedy algorithm terminates at step
$k^* = (n!)^{d-1}$. -/
theorem greedyStopStep_eq_card (d n : ℕ) (hn : 2 ≤ n) :
    greedyStopStep d n hn = (n.factorial) ^ (d - 1) := by
  let k := greedyStopStep d n hn
  let f : Fin k → MultiDimPerm d n := fun j ↦
    ((greedyWordRaw d n hn).window j.1 n (by omega)).red
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have hj₁ : j₁.1 < k := j₁.2
    have hj₂ : j₂.1 < k := j₂.2
    exact Fin.ext (sigma_injOn d n hn k (greedyActive_greedyStopStep d n hn) hj₁ hj₂
      (by simp only [hj₁, hj₂, ↓reduceDIte]; exact heq))
  have hf_bij : Function.Bijective f := ⟨hf_inj, greedyWordRaw_covers_all d n hn⟩
  have hcard := (Fintype.bijective_iff_injective_and_card f).mp hf_bij
  rw [Fintype.card_fin, MultiDimPerm.card] at hcard
  exact hcard.2

/-- The universal word $U'_{d;n}$ of dimensions $(d - 1) \times ((n!)^{d-1} + n - 1)$ produced by
the greedy algorithm. -/
noncomputable def greedyWord (d n : ℕ) (hn : 2 ≤ n) :
    WordMatrix (d - 1) ((n.factorial) ^ (d - 1) + n - 1) ℕ :=
  reindexCols (by have := greedyStopStep_eq_card d n hn; omega) (greedyWordRaw d n hn)

/-- Definitional equation for `greedyWord`. -/
lemma greedyWord_def (d n : ℕ) (hn : 2 ≤ n) :
    greedyWord d n hn =
      reindexCols (by have := greedyStopStep_eq_card d n hn; omega) (greedyWordRaw d n hn) := by
  rfl

/-- Every row of the universal word $U'_{d;n}$ consists of pairwise distinct entries. -/
theorem greedyWord_hasDistinctRows (d n : ℕ) (hn : 2 ≤ n) :
    (greedyWord d n hn).HasDistinctRows :=
  reindexCols_hasDistinctRows _ (greedyWordRaw_hasDistinctRows d n hn)

/-- Every $n$-column window of $U'_{d;n}$ agrees entrywise with the corresponding window of
the raw terminated matrix $U'_{d;n,k^*}$. -/
theorem greedyWord_window_eq_raw (d n : ℕ) (hn : 2 ≤ n)
    (k : Fin ((n.factorial) ^ (d - 1))) :
    (greedyWord d n hn).window k.1 n
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega) =
      (greedyWordRaw d n hn).window k.1 n
        (by have := greedyStopStep_eq_card d n hn; have := k.2; omega) := by
  funext r i; rfl

/-- **Theorem 2.5**: $U'_{d;n}$ is a universal word for $d$-dimensional
$n$-permutations. -/
theorem greedyWord_isMultiDimPermUniversalWord (d n : ℕ) (hn : 2 ≤ n) :
    IsMultiDimPermUniversalWord d n (greedyWord d n hn) := by
  refine ⟨rfl, fun k ↦ window_hasDistinctRows (greedyWord_hasDistinctRows d n hn) k.1 _, ?_⟩
  let N := (n.factorial) ^ (d - 1)
  let e : Fin N ≃ Fin (greedyStopStep d n hn) := finCongr (greedyStopStep_eq_card d n hn).symm
  let f : Fin (greedyStopStep d n hn) → MultiDimPerm d n := fun j ↦
    ((greedyWordRaw d n hn).window j.1 n (by omega)).red
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have hj₁ : j₁.1 < greedyStopStep d n hn := j₁.2
    have hj₂ : j₂.1 < greedyStopStep d n hn := j₂.2
    exact Fin.ext (sigma_injOn d n hn (greedyStopStep d n hn)
      (greedyActive_greedyStopStep d n hn) hj₁ hj₂
      (by simp only [hj₁, hj₂, ↓reduceDIte]; exact heq))
  have hf_bij : Function.Bijective f := ⟨hf_inj, greedyWordRaw_covers_all d n hn⟩
  have hfun : (fun k : Fin N ↦ ((greedyWord d n hn).window k.1 n
      (by have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n); omega)).red) =
      f ∘ e := by
    funext k
    simp only [Function.comp_apply, e, f]
    rw [greedyWord_window_eq_raw d n hn k]
    rfl
  rw [hfun]
  exact hf_bij.comp e.bijective

end Theorem25UniversalWord

end Papers.arxiv_2408_05984
