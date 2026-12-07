module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v2),
   https://arxiv.org/abs/2408.05378v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05378.TraceSymmetry

/-!
# Theorem 3.10, Figure 3 Case Analysis, and Fertility Numbers for $213$ and $231$

Formalizes Theorem 3.10, Figure 3, the $\sigma = 231$
complement corollary (`proofs.tex:18`), and the small fertility witnesses (`proofs.tex:219`)
for $\mathrm{SC}_{213}$ and $\mathrm{SC}_{231}$ in Jurgis Kemeklis (`arXiv:2408.05378v2`).

## Main declarations

- `baseSeq`, `preimage213Special`, `preimage213Family`, `preimage213Family_injective`,
  `preimage213Special_ne_preimage213Family`, `scMap_preimage213Special`,
  `croCount_preimage213Special`, `scMap_preimage213Family`, `croCount_preimage213Family`.
- `croCount_targetPerm213_mem`, `eq_preimage213Special_of_croCount`,
  `exists_preimage213Family_of_croCount`, `scMap_eq_targetPerm213_iff`, `fig3_targetPerm213_cases`,
  `fig3_branch_counts_counterexample`, `fig3_branch_counts_forall`.
- `theorem5_fertility_perm213`, `fertility_targetPerm231`, `fertility_4321_perm213`,
  `fertility_1243_perm213`, `perm13524`, `fertility_13524_perm213`, `fertility_1234_perm213`,
  `isFertilityNumber_perm213`, `isFertilityNumber_perm231`.

## Source correspondence

- `proofs.tex:16-19, 145-216`: `preimage213Special`,
  `preimage213Family`, `scMap_eq_targetPerm213_iff`, `fig3_targetPerm213_cases`,
  `fig3_branch_counts_counterexample`, `fig3_branch_counts_forall`, `theorem5_fertility_perm213`,
  `fertility_targetPerm231`.
- `proofs.tex:219`: `fertility_4321_perm213`, `fertility_1243_perm213`, `fertility_13524_perm213`,
  `fertility_1234_perm213`, `isFertilityNumber_perm213`, `isFertilityNumber_perm231`.

## Formalization Notes

- **Figure 3 (`proofs.tex:171-215`)**: For every `n ≥ 6`, the case tree
  labels the branch `j > i → l > i → k > i` with `1` preimage and the branch
  `j > i → l > i → k < i → l > j → k < j` with `n - 2` preimages, omitting `k < i → l < j`.
  Actually, `preimage213Special n hn` satisfies `j > i ∧ l > i ∧ k < i ∧ l < j` (on the
  omitted branch), `preimage213Family n hn ⟨n - 3, _⟩` is the `1` preimage on
  `j > i ∧ l > i ∧ k < i ∧ l > j ∧ k < j`, and the `n - 3 ≥ 3` preimages
  `preimage213Family n hn p` with `p < n - 3` lie on `j > i ∧ l > i ∧ k > i`.
  `fig3_targetPerm213_cases` formalizes the exact preimage index relations, and
  `fig3_branch_counts_counterexample` (`n = 6`) together with `fig3_branch_counts_forall`
  (`n ≥ 6`) witness the Figure 3 branch-count discrepancy.
-/

public section

namespace Papers.arxiv_2408_05378

/-! ### 1. Explicit preimage constructions for `targetPerm213` (`6 ≤ n`) -/

private lemma val_targetPerm213 {n : ℕ} (hn : 4 ≤ n) (i : Fin (n + 1)) :
    (targetPerm213 n hn i).val =
      if i.val = n - 4 then n - 3 else if i.val = n - 3 then n - 4 else i.val := by
  rw [targetPerm213_def, Equiv.swap_apply_def]
  by_cases h1 : i.val = n - 4
  · simp [show i = ⟨n - 4, by omega⟩ from Fin.ext h1]
  · by_cases h2 : i.val = n - 3
    · have hne : (⟨n - 3, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 4, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      simp [show i = ⟨n - 3, by omega⟩ from Fin.ext h2, hne]; omega
    · simp [h1, h2, show i ≠ ⟨n - 4, by omega⟩ from fun h ↦ h1 (by simpa using congrArg Fin.val h),
        show i ≠ ⟨n - 3, by omega⟩ from fun h ↦ h2 (by simpa using congrArg Fin.val h)]

private lemma targetPerm213_at_sub4 {n : ℕ} (hn : 6 ≤ n) :
    targetPerm213 n (by omega) ⟨n - 4, by omega⟩ = ⟨n - 3, by omega⟩ := by
  ext; rw [val_targetPerm213]; simp

private lemma targetPerm213_at_sub3 {n : ℕ} (hn : 6 ≤ n) :
    targetPerm213 n (by omega) ⟨n - 3, by omega⟩ = ⟨n - 4, by omega⟩ := by
  ext; rw [val_targetPerm213]; simp

private lemma targetPerm213_at_sub2 {n : ℕ} (hn : 6 ≤ n) :
    targetPerm213 n (by omega) ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ := by
  ext; simp only [val_targetPerm213]; split_ifs <;> omega

private lemma first_eq_n_of_scMap_targetPerm213 {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)) :
    τ 0 = ⟨n, by omega⟩ := by
  rw [lemma5_first_eq_last (σ := PatternPerm.perm213) (by decide) hπ]
  ext; simp only [val_targetPerm213, Fin.val_last]; split_ifs <;> omega

/-- Strictly increasing base sequence `[0, 1, ..., n - 5, n - 3]` (`proofs.tex:157-168`). -/
def baseSeq (n : ℕ) (hn : 6 ≤ n) (t : Fin (n - 3)) : Fin (n + 1) :=
  if t.val < n - 4 then ⟨t.val, by omega⟩ else ⟨n - 3, by omega⟩

theorem baseSeq_def (n : ℕ) (hn : 6 ≤ n) (t : Fin (n - 3)) :
    baseSeq n hn t = if t.val < n - 4 then ⟨t.val, by omega⟩ else ⟨n - 3, by omega⟩ := by rfl

@[simp] theorem val_baseSeq (n : ℕ) (hn : 6 ≤ n) (t : Fin (n - 3)) :
    (baseSeq n hn t).val = if t.val < n - 4 then t.val else n - 3 := by
  rw [baseSeq_def]; split_ifs <;> rfl

private lemma baseSeq_eq_targetPerm213 {n : ℕ} (hn : 6 ≤ n) (t : Fin (n - 3)) :
    baseSeq n hn t = targetPerm213 n (by omega) ⟨t.val, by have := t.isLt; omega⟩ := by
  ext; have := t.isLt; simp only [val_baseSeq, val_targetPerm213]; split_ifs <;> omega

private lemma strictMono_baseSeq (n : ℕ) (hn : 6 ≤ n) : StrictMono (baseSeq n hn) :=
  fun a b hab ↦ by
    have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab
    rw [Fin.lt_def, val_baseSeq, val_baseSeq]; split_ifs <;> omega

private def specialFwdVal (n j : ℕ) : ℕ :=
  if j = 0 then n else if j ≤ n - 4 then j - 1 else if j = n - 3 then n - 3
  else if j = n - 2 then n - 1 else if j = n - 1 then n - 4 else n - 2

private def specialInvVal (n x : ℕ) : ℕ :=
  if x < n - 4 then x + 1 else if x = n - 4 then n - 1 else if x = n - 3 then n - 3
  else if x = n - 2 then n else if x = n - 1 then n - 2 else 0

/-- The unique preimage $(n+1)12\cdots(n-4)(n-2)n(n-3)(n-1) \in S_{n+1}$ of
`targetPerm213 n (by omega)` with $\mathrm{CRO} = n - 2$ (`proofs.tex:158`). -/
def preimage213Special (n : ℕ) (hn : 6 ≤ n) : Equiv.Perm (Fin (n + 1)) where
  toFun j := ⟨specialFwdVal n j.val, by dsimp [specialFwdVal]; split_ifs <;> omega⟩
  invFun x := ⟨specialInvVal n x.val, by dsimp [specialInvVal]; split_ifs <;> omega⟩
  left_inv j := by
    ext; have := j.isLt; dsimp only [specialFwdVal]
    split_ifs <;> (dsimp only [specialInvVal]; split_ifs <;> first | contradiction | omega)
  right_inv x := by
    ext; have := x.isLt; dsimp only [specialInvVal]
    split_ifs <;> (dsimp only [specialFwdVal]; split_ifs <;> first | contradiction | omega)

@[simp] theorem val_preimage213Special_apply (n : ℕ) (hn : 6 ≤ n) (j : Fin (n + 1)) :
    (preimage213Special n hn j).val =
      if j.val = 0 then n else if j.val ≤ n - 4 then j.val - 1 else if j.val = n - 3 then n - 3
      else if j.val = n - 2 then n - 1 else if j.val = n - 1 then n - 4 else n - 2 := by rfl

@[simp] theorem val_permInd_preimage213Special (n : ℕ) (hn : 6 ≤ n) (x : Fin (n + 1)) :
    (permInd (preimage213Special n hn) x).val =
      if x.val < n - 4 then x.val + 1 else if x.val = n - 4 then n - 1
      else if x.val = n - 3 then n - 3 else if x.val = n - 2 then n
      else if x.val = n - 1 then n - 2 else 0 := by rfl

private def familyFwdVal (n p j : ℕ) : ℕ :=
  if j = 0 then n else if j ≤ p then (if j - 1 < n - 4 then j - 1 else n - 3)
  else if j = p + 1 then n - 1 else if j ≤ n - 2 then (if j - 2 < n - 4 then j - 2 else n - 3)
  else if j = n - 1 then n - 2 else n - 4

private def familyInvVal (n p x : ℕ) : ℕ :=
  if x < n - 4 then (if x < p then x + 1 else x + 2) else if x = n - 4 then n
  else if x = n - 3 then (if n - 4 < p then n - 3 else n - 2)
  else if x = n - 2 then n - 1 else if x = n - 1 then p + 1 else 0

/-- The family of `n - 2` preimages of `targetPerm213 n (by omega)` with $\mathrm{CRO} = n - 3$
(`proofs.tex:159-168`), placing `n - 1` (`1`-indexed $n$) at `0`-indexed position `p.val + 1`. -/
def preimage213Family (n : ℕ) (hn : 6 ≤ n) (p : Fin (n - 2)) : Equiv.Perm (Fin (n + 1)) where
  toFun j := ⟨familyFwdVal n p.val j.val, by
    have := p.isLt; dsimp [familyFwdVal]; split_ifs <;> omega⟩
  invFun x := ⟨familyInvVal n p.val x.val, by
    have := p.isLt; dsimp [familyInvVal]; split_ifs <;> omega⟩
  left_inv j := by
    ext; have := j.isLt; have := p.isLt; dsimp only [familyFwdVal]
    split_ifs <;> (dsimp only [familyInvVal]; split_ifs <;> first | contradiction | omega)
  right_inv x := by
    ext; have := x.isLt; have := p.isLt; dsimp only [familyInvVal]
    split_ifs <;> (dsimp only [familyFwdVal]; split_ifs <;> first | contradiction | omega)

@[simp] theorem val_preimage213Family_apply (n : ℕ) (hn : 6 ≤ n) (p : Fin (n - 2))
    (j : Fin (n + 1)) :
    (preimage213Family n hn p j).val =
      if j.val = 0 then n
      else if j.val ≤ p.val then (if j.val - 1 < n - 4 then j.val - 1 else n - 3)
      else if j.val = p.val + 1 then n - 1
      else if j.val ≤ n - 2 then (if j.val - 2 < n - 4 then j.val - 2 else n - 3)
      else if j.val = n - 1 then n - 2 else n - 4 := by rfl

theorem preimage213Family_apply (n : ℕ) (hn : 6 ≤ n) (p : Fin (n - 2)) (j : Fin (n + 1)) :
    preimage213Family n hn p j =
      if h0 : j.val = 0 then ⟨n, by omega⟩
      else if h1 : j.val ≤ p.val then baseSeq n hn ⟨j.val - 1, by have := p.isLt; omega⟩
      else if h2 : j.val = p.val + 1 then ⟨n - 1, by omega⟩
      else if h3 : j.val ≤ n - 2 then baseSeq n hn ⟨j.val - 2, by omega⟩
      else if h4 : j.val = n - 1 then ⟨n - 2, by omega⟩ else ⟨n - 4, by omega⟩ := by
  ext; rw [val_preimage213Family_apply]; split_ifs <;> simp [val_baseSeq, *]

@[simp] theorem val_permInd_preimage213Family (n : ℕ) (hn : 6 ≤ n) (p : Fin (n - 2))
    (x : Fin (n + 1)) :
    (permInd (preimage213Family n hn p) x).val =
      if x.val < n - 4 then (if x.val < p.val then x.val + 1 else x.val + 2)
      else if x.val = n - 4 then n
      else if x.val = n - 3 then (if n - 4 < p.val then n - 3 else n - 2)
      else if x.val = n - 2 then n - 1 else if x.val = n - 1 then p.val + 1 else 0 := by rfl

/-- Distinct insertion indices `p : Fin (n - 2)` yield distinct preimages. -/
theorem preimage213Family_injective (n : ℕ) (hn : 6 ≤ n) :
    Function.Injective (preimage213Family n hn) := fun _ _ h ↦ by
  have hval := congrArg (fun τ ↦ (permInd τ ⟨n - 1, by omega⟩).val) h
  simp only [val_permInd_preimage213Family] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

/-- `preimage213Special n hn` is distinct from every member of `preimage213Family n hn`. -/
theorem preimage213Special_ne_preimage213Family (n : ℕ) (hn : 6 ≤ n) (p : Fin (n - 2)) :
    preimage213Special n hn ≠ preimage213Family n hn p := fun h ↦ by
  have := p.isLt; have hlast := congrArg (fun τ ↦ (τ (Fin.last n)).val) h
  simp only [val_preimage213Special_apply, val_preimage213Family_apply, Fin.val_last] at hlast
  split_ifs at hlast <;> omega

/-! ### 2. Forward evaluation of `scMap` and `croCount` on all `n - 1` preimages -/

private lemma not_hasConsecutiveTop_perm213_of_lt {α : Type*} [LinearOrder α] {u b : α}
    (s : List α) (h : u < b) : ¬ List.HasConsecutiveTop PatternPerm.perm213 u (b :: s) := by
  cases s with
  | nil => exact List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm213])
  | cons _ _ => rw [List.hasConsecutiveTop_perm213_iff]; exact fun ⟨hbu, _⟩ ↦ lt_asymm h hbu

private lemma asc_block_perm213 {α : Type*} [LinearOrder α] {init : List α} {last b : α}
    (s rest outRev : List α) (hpw : List.Pairwise (· < ·) (init ++ [last]))
    (hlt : ∀ u ∈ init ++ [last], u < b) :
    runState PatternPerm.perm213 ((init ++ [last]) ++ rest) (b :: s) outRev =
      runState PatternPerm.perm213 rest (last :: b :: s) (init.reverse ++ outRev) ∧
    croAux PatternPerm.perm213 ((init ++ [last]) ++ rest) (b :: s) =
      init.length + croAux PatternPerm.perm213 rest (last :: b :: s) := by
  induction init generalizing outRev with
  | nil =>
    simp only [List.nil_append, List.singleton_append, List.reverse_nil, List.length_nil,
      Nat.zero_add]
    have hnot := not_hasConsecutiveTop_perm213_of_lt s (hlt last List.mem_cons_self)
    exact ⟨runState_cons_cons_neg _ hnot, croAux_cons_cons_neg _ hnot⟩
  | cons a init' ih =>
    simp only [List.cons_append] at hpw hlt ⊢
    obtain ⟨ha_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hlt' : ∀ u ∈ init' ++ [last], u < b := fun u hu ↦ hlt u (List.mem_cons_of_mem a hu)
    have hnot_a := not_hasConsecutiveTop_perm213_of_lt s (hlt a List.mem_cons_self)
    rw [runState_cons_cons_neg _ hnot_a, croAux_cons_cons_neg _ hnot_a]
    cases htail : init' ++ [last] with
    | nil => exact absurd htail (List.append_ne_nil_of_right_ne_nil init' (by simp))
    | cons x xs =>
      have hx_mem : x ∈ init' ++ [last] := by rw [htail]; exact List.mem_cons_self
      have hpos : List.HasConsecutiveTop PatternPerm.perm213 x (a :: b :: s) :=
        (List.hasConsecutiveTop_perm213_iff x a b s).mpr ⟨ha_lt x hx_mem, hlt' x hx_mem⟩
      rw [List.cons_append, runState_cons_cons_pos _ hpos, croAux_cons_cons_pos _ hpos,
        show x :: (xs ++ rest) = (init' ++ [last]) ++ rest by simp [htail]]
      obtain ⟨ih1, ih2⟩ := ih (a :: outRev) hpw' hlt'
      exact ⟨by simpa [List.append_assoc] using ih1, by simp only [List.length_cons]; omega⟩

private lemma baseSeq_sublist_block {n : ℕ} (hn : 6 ≤ n) {L : List (Fin (n + 1))}
    {last b : Fin (n + 1)} (hsub : L.Sublist (List.ofFn (baseSeq n hn)))
    (hlast : n - 3 < last.val) (hb : last < b) :
    List.Pairwise (· < ·) (L ++ [last]) ∧ ∀ u ∈ L ++ [last], u < b := by
  have hmem : ∀ u ∈ L, u.val ≤ n - 3 := fun u hu ↦ by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (hsub.subset hu); rw [val_baseSeq]; split_ifs <;> omega
  refine ⟨List.pairwise_append.mpr ⟨(List.pairwise_ofFn.mpr (strictMono_baseSeq n hn)).sublist hsub,
    List.pairwise_singleton _ _, fun u hu v hv ↦ ?_⟩, fun u hu ↦ ?_⟩
  · rw [List.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by have := hmem u hu; omega)
  · rcases List.mem_append.mp hu with hu | hu
    · exact (Fin.lt_def.mpr (by have := hmem u hu; omega)).trans hb
    · rwa [List.mem_singleton.mp hu]

private lemma getElem_toWord {m : ℕ} (ω : Equiv.Perm (Fin m)) (k : ℕ) (hk : k < ω.toWord.length) :
    ω.toWord[k] = ω ⟨k, by simpa using hk⟩ := by simp [Equiv.Perm.toWord_def]

private lemma toWord_targetPerm213 {n : ℕ} (hn : 6 ≤ n) :
    (targetPerm213 n (by omega)).toWord = List.ofFn (baseSeq n hn) ++
      [⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨n, by omega⟩] := by
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hk_lt : k < n + 1 := by simpa using hk1
  rw [getElem_toWord]
  simp only [List.getElem_append, List.getElem_cons, List.getElem_ofFn, List.length_ofFn]
  split_ifs <;> (ext; simp only [val_targetPerm213, val_baseSeq]; split_ifs <;> omega)

private lemma toWord_preimage213Special {n : ℕ} (hn : 6 ≤ n) :
    (preimage213Special n hn).toWord =
      ⟨n, by omega⟩ :: ((List.ofFn (baseSeq n hn) ++ [⟨n - 1, by omega⟩]) ++
        ([⟨n - 4, by omega⟩] ++ [⟨n - 2, by omega⟩])) := by
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hk_lt : k < n + 1 := by simpa using hk1
  rw [getElem_toWord]
  simp only [List.append_assoc, List.singleton_append, List.getElem_cons, List.getElem_append,
    List.getElem_ofFn, List.length_ofFn]
  split_ifs <;> (ext; simp only [val_preimage213Special_apply, val_baseSeq]; split_ifs <;> omega)

private lemma eval_preimage213Special {n : ℕ} (hn : 6 ≤ n) :
    scMap PatternPerm.perm213 (preimage213Special n hn) = targetPerm213 n (by omega) ∧
      croCount PatternPerm.perm213 (preimage213Special n hn) = n - 2 := by
  obtain ⟨hpw1, hlt1⟩ := baseSeq_sublist_block hn (List.Sublist.refl _)
    (last := ⟨n - 1, by omega⟩) (b := ⟨n, by omega⟩) (by dsimp only; omega)
    (Fin.mk_lt_mk.mpr (by omega))
  have hpw2 : List.Pairwise (· < ·) ([⟨n - 4, by omega⟩] ++ [(⟨n - 2, by omega⟩ : Fin (n + 1))]) :=
    List.pairwise_pair.mpr (Fin.mk_lt_mk.mpr (by omega))
  have hlt2 : ∀ u ∈ [⟨n - 4, by omega⟩] ++ [(⟨n - 2, by omega⟩ : Fin (n + 1))],
      u < (⟨n - 1, by omega⟩ : Fin (n + 1)) := fun u hu ↦ by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Fin.mk_lt_mk.mpr (by omega)
    · rw [List.mem_singleton.mp hu]; exact Fin.mk_lt_mk.mpr (by omega)
  have hrest : [⟨n - 4, by omega⟩] ++ [(⟨n - 2, by omega⟩ : Fin (n + 1))] =
      ([⟨n - 4, by omega⟩] ++ [⟨n - 2, by omega⟩]) ++ [] := by simp
  refine ⟨Equiv.Perm.toWord_injective ?_, ?_⟩
  · rw [toWord_scMap, ← runState_init, toWord_preimage213Special hn, runState_cons_nil,
      (asc_block_perm213 [] _ [] hpw1 hlt1).1, hrest,
      (asc_block_perm213 [⟨n, by omega⟩] [] _ hpw2 hlt2).1, runState_nil, toWord_targetPerm213 hn]
    simp [List.append_assoc]
  · rw [croCount_def, listCroCount_def, toWord_preimage213Special hn, croAux_cons_nil,
      (asc_block_perm213 [] _ [] hpw1 hlt1).2, hrest,
      (asc_block_perm213 [⟨n, by omega⟩] [] [] hpw2 hlt2).2, croAux_nil]
    simp; omega

/-- Forward evaluation on `preimage213Special n hn`. -/
theorem scMap_preimage213Special {n : ℕ} (hn : 6 ≤ n) :
    scMap PatternPerm.perm213 (preimage213Special n hn) = targetPerm213 n (by omega) :=
  (eval_preimage213Special hn).1

/-- `CRO` count of `preimage213Special n hn`: $\mathrm{CRO}(\mathrm{SC}_{213}(\tau)) = n - 2$. -/
theorem croCount_preimage213Special {n : ℕ} (hn : 6 ≤ n) :
    croCount PatternPerm.perm213 (preimage213Special n hn) = n - 2 :=
  (eval_preimage213Special hn).2

private lemma toWord_preimage213Family {n : ℕ} (hn : 6 ≤ n) (p : Fin (n - 2)) :
    (preimage213Family n hn p).toWord =
      ⟨n, by omega⟩ :: (((List.ofFn (baseSeq n hn)).take p.val ++ [⟨n - 1, by omega⟩]) ++
        (((List.ofFn (baseSeq n hn)).drop p.val ++ [⟨n - 2, by omega⟩]) ++
          (([] : List (Fin (n + 1))) ++ [⟨n - 4, by omega⟩]) ++ [])) := by
  have hp := p.isLt
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hk_lt : k < n + 1 := by simpa using hk1
  rw [getElem_toWord]
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.singleton_append,
    List.getElem_cons, List.getElem_append, List.getElem_take, List.getElem_drop,
    List.getElem_ofFn, List.length_take, List.length_drop, List.length_ofFn,
    Nat.min_eq_left (show p.val ≤ n - 3 by omega)]
  split_ifs <;> (ext; simp only [val_preimage213Family_apply, val_baseSeq]; split_ifs <;> omega)

private lemma eval_preimage213Family {n : ℕ} (hn : 6 ≤ n) (p : Fin (n - 2)) :
    scMap PatternPerm.perm213 (preimage213Family n hn p) = targetPerm213 n (by omega) ∧
      croCount PatternPerm.perm213 (preimage213Family n hn p) = n - 3 := by
  have hp := p.isLt; set B := List.ofFn (baseSeq n hn)
  obtain ⟨hpw1, hlt1⟩ := baseSeq_sublist_block hn (List.take_sublist p.val B)
    (last := ⟨n - 1, by omega⟩) (b := ⟨n, by omega⟩) (by dsimp only; omega)
    (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨hpw2, hlt2⟩ := baseSeq_sublist_block hn (List.drop_sublist p.val B)
    (last := ⟨n - 2, by omega⟩) (b := ⟨n - 1, by omega⟩) (by dsimp only; omega)
    (Fin.mk_lt_mk.mpr (by omega))
  have hpw3 : List.Pairwise (· < ·) (([] : List (Fin (n + 1))) ++ [⟨n - 4, by omega⟩]) :=
    List.pairwise_singleton _ _
  have hlt3 : ∀ u ∈ ([] : List (Fin (n + 1))) ++ [⟨n - 4, by omega⟩],
      u < (⟨n - 2, by omega⟩ : Fin (n + 1)) := fun u hu ↦ by
    rw [List.mem_singleton.mp hu]; exact Fin.mk_lt_mk.mpr (by omega)
  have hassoc : (B.drop p.val ++ [⟨n - 2, by omega⟩]) ++
      (([] : List (Fin (n + 1))) ++ [⟨n - 4, by omega⟩]) ++ [] =
      (B.drop p.val ++ [⟨n - 2, by omega⟩]) ++
        ((([] : List (Fin (n + 1))) ++ [⟨n - 4, by omega⟩]) ++ []) := by simp
  refine ⟨Equiv.Perm.toWord_injective ?_, ?_⟩
  · rw [toWord_scMap, ← runState_init, toWord_preimage213Family hn p, runState_cons_nil,
      (asc_block_perm213 [] _ [] hpw1 hlt1).1, hassoc,
      (asc_block_perm213 [⟨n, by omega⟩] _ _ hpw2 hlt2).1,
      (asc_block_perm213 [⟨n - 1, by omega⟩, ⟨n, by omega⟩] [] _ hpw3 hlt3).1, runState_nil,
      toWord_targetPerm213 hn]
    simp [← List.reverse_append, List.take_append_drop p.val B, B]
  · rw [croCount_def, listCroCount_def, toWord_preimage213Family hn p, croAux_cons_nil,
      (asc_block_perm213 [] _ [] hpw1 hlt1).2, hassoc,
      (asc_block_perm213 [⟨n, by omega⟩] _ [] hpw2 hlt2).2,
      (asc_block_perm213 [⟨n - 1, by omega⟩, ⟨n, by omega⟩] [] [] hpw3 hlt3).2, croAux_nil]
    simp [B]; omega

/-- Forward evaluation on `preimage213Family n hn p`. -/
theorem scMap_preimage213Family {n : ℕ} (hn : 6 ≤ n) (p : Fin (n - 2)) :
    scMap PatternPerm.perm213 (preimage213Family n hn p) = targetPerm213 n (by omega) :=
  (eval_preimage213Family hn p).1

/-- `CRO` count of `preimage213Family n hn p`: $\mathrm{CRO}(\mathrm{SC}_{213}(\tau_p)) = n - 3$. -/
theorem croCount_preimage213Family {n : ℕ} (hn : 6 ≤ n) (p : Fin (n - 2)) :
    croCount PatternPerm.perm213 (preimage213Family n hn p) = n - 3 :=
  (eval_preimage213Family hn p).2

/-! ### 3. Preimage classification and Figure 3 -/

private lemma avoidsConsecutivePattern_pushAll_of_croAux_eq_zero {α : Type*} [LinearOrder α]
    {σ : PatternPerm} (h2 : 2 ≤ σ.size) :
    ∀ (inp stack : List α), stack.AvoidsConsecutivePattern σ → croAux σ inp stack = 0 →
      (inp.reverse ++ stack).AvoidsConsecutivePattern σ
  | [], stack, hst, _ => by simpa using hst
  | x :: xs, [], _, h0 => by
    rw [croAux_cons_nil] at h0
    simpa using avoidsConsecutivePattern_pushAll_of_croAux_eq_zero h2 xs [x]
      (List.avoidsConsecutivePattern_of_length_lt (by simp; omega)) h0
  | x :: xs, a :: s, hst, h0 => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [croAux_cons_cons_pos σ h] at h0; omega
    · rw [croAux_cons_cons_neg σ h] at h0
      simpa [List.append_assoc] using avoidsConsecutivePattern_pushAll_of_croAux_eq_zero h2 xs
        (x :: a :: s) (List.avoidsConsecutivePattern_cons_of_not_hasConsecutiveTop h2 hst h) h0

private lemma avoidsConsecutivePattern_drop_croCount {σ : PatternPerm} (h2 : 2 ≤ σ.size) {m : ℕ}
    (τ : Equiv.Perm (Fin m)) :
    ((scMap σ τ).toWord.drop (croCount σ τ)).AvoidsConsecutivePattern σ := by
  set k := croCount σ τ
  obtain ⟨t, ht⟩ := exists_aux_eq_stateAfterPops σ k τ.toWord [] []
  set st := stateAfterPops σ k τ.toWord [] []
  have hst_av : st.2.1.AvoidsConsecutivePattern σ := by
    rw [← ht]
    exact List.avoidsConsecutivePattern_stack_consecutiveStackSortAux (Finset.mem_singleton_self σ)
      h2 t (List.avoidsConsecutivePattern_nil σ)
  obtain ⟨hcro, _⟩ := croAux_stateAfterPops σ (k := k) (inp := τ.toWord) (stack := []) [] le_rfl
  have h0 : croAux σ st.1 st.2.1 = 0 := by
    change croAux σ st.1 st.2.1 + k = croCount σ τ at hcro; omega
  rw [lemma2_drop_croCount σ τ, show (stackCombination st.2.1 st.1).reverse =
    st.1.reverse ++ st.2.1 by simp [stackCombination_def]]
  exact avoidsConsecutivePattern_pushAll_of_croAux_eq_zero h2 st.1 st.2.1 hst_av h0

private lemma avoidsConsecutivePattern_drop {α : Type*} [LinearOrder α] {σ : PatternPerm} :
    ∀ (d : ℕ) {l : List α}, l.AvoidsConsecutivePattern σ → (l.drop d).AvoidsConsecutivePattern σ
  | 0, _, h => h
  | _ + 1, [], h => h
  | d + 1, _ :: _xs, h => avoidsConsecutivePattern_drop d h.tail

private lemma croCount_ge_sub_three {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)) :
    n - 3 ≤ croCount PatternPerm.perm213 τ := by
  by_contra hlt; set m := croCount PatternPerm.perm213 τ
  have hav := avoidsConsecutivePattern_drop (n - 4 - m)
    (avoidsConsecutivePattern_drop_croCount (σ := PatternPerm.perm213) (by decide) τ)
  rw [hπ, List.drop_drop, show m + (n - 4 - m) = n - 4 by omega] at hav
  have hdrop : (targetPerm213 n (by omega)).toWord.drop (n - 4) =
      ⟨n - 3, by omega⟩ :: ⟨n - 4, by omega⟩ :: ⟨n - 2, by omega⟩ ::
        [⟨n - 1, by omega⟩, ⟨n, by omega⟩] := by
    rw [toWord_targetPerm213 hn, List.drop_append_of_le_length (by simp; omega)]
    have h1 : (List.ofFn (baseSeq n hn)).drop (n - 4) = [⟨n - 3, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) fun k _ hk2 ↦ ?_
      have hk0 : k = 0 := by simp at hk2; omega
      subst hk0; ext; simp
    simp [h1]
  rw [hdrop, List.avoidsConsecutivePattern_iff, List.containsConsecutivePattern_def] at hav
  obtain ⟨_, hlen, hiso⟩ := (List.hasConsecutiveTop_def _ _ _).mp <|
    (List.hasConsecutiveTop_perm213_iff (⟨n - 3, by omega⟩ : Fin (n + 1)) ⟨n - 4, by omega⟩
      ⟨n - 2, by omega⟩ [⟨n - 1, by omega⟩, ⟨n, by omega⟩]).mpr
      ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
  exact hav ⟨0, by simp at hlen ⊢, by simpa [Nat.zero_add] using hiso⟩

private lemma stepB_croPop_sub4 {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)) :
    ∃ (x z : Fin (n + 1)) (xs s' outRev' : List (Fin (n + 1))),
      (x.val = n - 2 ∨ x.val = n - 1) ∧ permInd τ ⟨n - 3, by omega⟩ < permInd τ x ∧
        permInd τ x < permInd τ ⟨n - 4, by omega⟩ ∧
        stateAfterPops PatternPerm.perm213 (n - 3) τ.toWord [] [] =
          (x :: xs, z :: s', outRev') := by
  set σ := PatternPerm.perm213; set st := stateAfterPops σ (n - 4) τ.toWord [] []
  have hm : n - 3 ≤ croAux σ τ.toWord [] := by
    simpa [croCount_def, listCroCount_def] using croCount_ge_sub_three hn hπ
  obtain ⟨hcro, _⟩ := croAux_stateAfterPops σ (k := n - 4) (inp := τ.toWord) (stack := []) []
    (by omega)
  have hpos : 0 < croAux σ st.1 st.2.1 := by
    change croAux σ st.1 st.2.1 + (n - 4) = croAux σ τ.toWord [] at hcro; omega
  obtain ⟨pushed, x, y, z, xs, s', hinp, hst_comb, htop, hst1⟩ :=
    exists_one_croPop_step (σ := σ) (by decide) st.2.2 hpos
  have hyz : y < x ∧ x < z := (List.hasConsecutiveTop_perm213_iff x y z s').mp htop
  have hy_eq : y = ⟨n - 3, by omega⟩ := by
    have hp := next_pop_outRev_eq σ τ ⟨n - 4, by omega⟩
    dsimp only at hp; rw [hst1, hπ, targetPerm213_at_sub4 hn] at hp; exact (List.cons.inj hp).1
  have hx_cases : x.val = n - 2 ∨ x.val = n - 1 := by
    have h1 := hyz.1; rw [hy_eq, Fin.lt_def] at h1; dsimp only at h1
    have h2 := Fin.lt_def.mp hyz.2; have h3 := z.isLt; omega
  have hst_n3 : stateAfterPops σ (n - 3) τ.toWord [] [] = (x :: xs, z :: s', y :: st.2.2) := by
    rw [show n - 3 = (n - 4) + 1 by omega, stateAfterPops_add σ (n - 4) 1, hst1]
  have hnd1 : (([] ++ x :: (z :: s')).reverse ++ xs).Nodup := by
    have hsub1 := sublist_stackCombination_stateAfterPops σ (n - 3) τ.toWord [] []
    dsimp only at hsub1; rw [hst_n3] at hsub1
    have heq : ([] ++ x :: (z :: s')).reverse ++ xs = stackCombination (z :: s') (x :: xs) := by
      simp [stackCombination_def, List.append_assoc]
    exact heq ▸ hsub1.nodup (by simpa [stackCombination_def] using τ.nodup_toWord)
  have hbar := not_mem_below_next_pop σ (inp := xs) (above := []) (below := z :: s') x
    (y :: st.2.2) hnd1
  have hp_n4 : scMap σ τ ⟨n - 3, by omega⟩ = ⟨n - 4, by omega⟩ := by
    rw [hπ, targetPerm213_at_sub3 hn]
  have hp2 : (stateAfterPops σ 1 xs ([] ++ x :: (z :: s')) (y :: st.2.2)).2.2 =
      ⟨n - 4, by omega⟩ :: y :: st.2.2 := by
    have hnext := next_pop_outRev_eq σ τ ⟨n - 3, by omega⟩; dsimp only at hnext
    have hnot2 := not_hasConsecutiveTop_perm213_of_lt s' hyz.2
    rw [hst_n3, stateAfterPops_succ_cons_cons_neg σ 0 hnot2, hp_n4] at hnext
    simpa using hnext
  have hmem_comb : (⟨n - 4, by omega⟩ : Fin (n + 1)) ∈ stackCombination (z :: s') (x :: xs) := by
    have hperm := perm_stackCombination_drop σ (l := τ.toWord) (k := n - 3) (by simp; omega)
    dsimp only at hperm; rw [hst_n3, ← toWord_scMap] at hperm; refine hperm.mem_iff.mpr ?_
    have h0 : 0 < ((scMap σ τ).toWord.drop (n - 3)).length := by simp
    simpa [Equiv.Perm.toWord_def, hp_n4] using List.getElem_mem h0
  have hmem_xs : (⟨n - 4, by omega⟩ : Fin (n + 1)) ∈ xs := by
    rw [stackCombination_def, List.mem_append, List.mem_reverse] at hmem_comb
    rcases List.mem_cons.mp (hmem_comb.resolve_left (fun hm' ↦ hbar _ hm' hp2)) with hxeq | hxs
    · exfalso; have := congrArg Fin.val hxeq; simp at this; omega
    · exact hxs
  have hsub_a := sublist_stackCombination_stateAfterPops σ (n - 4) τ.toWord [] []
  dsimp only at hsub_a
  have hcomb_a : stackCombination st.2.1 st.1 = (s'.reverse ++ [z]) ++ y :: (x :: xs) := by
    have h1 : st.2.1.reverse ++ pushed = (pushed.reverse ++ st.2.1).reverse := by simp
    rw [stackCombination_def, hinp, ← List.append_assoc, h1, hst_comb]; simp [List.append_assoc]
  rw [hcomb_a, stackCombination_nil_left, hy_eq] at hsub_a
  have hsub_x :
      ((s'.reverse ++ [z] ++ [(⟨n - 3, by omega⟩ : Fin (n + 1))]) ++ x :: xs).Sublist τ.toWord := by
    simpa [List.append_assoc] using hsub_a
  exact ⟨x, z, xs, s', y :: st.2.2, hx_cases,
    permInd_lt_of_sublist_toWord hsub_a List.mem_cons_self,
    permInd_lt_of_sublist_toWord hsub_x hmem_xs, hst_n3⟩

private lemma strictMono_nat_pin {M a : ℕ} {g : Fin M → ℕ} (hsm : StrictMono g)
    (hlo : ∀ i : Fin M, a ≤ g i) (hhi : ∀ i : Fin M, g i < a + M) :
    ∀ i : Fin M, g i = a + i.val := by
  have hge : ∀ (k : ℕ) (hk : k < M), a + k ≤ g ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro hk; simpa using hlo ⟨0, hk⟩
    | succ k ih =>
      intro hk; have := ih (by omega)
      have : g ⟨k, by omega⟩ < g ⟨k + 1, hk⟩ := hsm (Fin.mk_lt_mk.mpr (by omega)); omega
  have hle : ∀ (d k : ℕ) (hk : k < M), M - 1 - k = d → g ⟨k, hk⟩ ≤ a + k := fun d ↦ by
    induction d with
    | zero => intro k hk _; have := hhi ⟨k, hk⟩; omega
    | succ d ih =>
      intro k hk _; have hk1 : k + 1 < M := by omega
      have := ih (k + 1) hk1 (by omega)
      have : g ⟨k, hk⟩ < g ⟨k + 1, hk1⟩ := hsm (Fin.mk_lt_mk.mpr (by omega)); omega
  intro i
  have : a + i.val ≤ g i := hge i.val i.isLt
  have : g i ≤ a + i.val := hle (M - 1 - i.val) i.val i.isLt rfl
  omega

private lemma eq_of_permInd_eq {m : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin m)}
    (h : ∀ x, permInd τ₁ x = permInd τ₂ x) : τ₁ = τ₂ := by
  ext j; rw [← perm_apply_permInd τ₁ (τ₂ j), h, permInd_perm_apply]

/-- Every preimage of `targetPerm213 n (by omega)` (`6 ≤ n`) under $\mathrm{SC}_{213}$ has
`croCount` equal to either `n - 2` or `n - 3`. -/
theorem croCount_targetPerm213_mem {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)) :
    croCount PatternPerm.perm213 τ = n - 2 ∨ croCount PatternPerm.perm213 τ = n - 3 := by
  have hge := croCount_ge_sub_three hn hπ
  have hle := croCount_le_pred (σ := PatternPerm.perm213) (by decide) (by omega) τ
  by_cases hm : croCount PatternPerm.perm213 τ = n - 1
  · exfalso; have h0 := first_eq_n_of_scMap_targetPerm213 hn hπ
    let g : Fin n → ℕ := fun i ↦
      (permInd τ (targetPerm213 n (by omega) ⟨i.val, by have := i.isLt; omega⟩)).val
    have hg_sm : StrictMono g := fun i j hij ↦ by
      have := j.isLt
      have hlt := cro_permInd_lt_perm213 τ (a := i.val) (b := j.val) (Fin.lt_def.mp hij)
        (by omega) (by omega)
      rw [hπ] at hlt; exact Fin.lt_def.mp hlt
    have hg_lo : ∀ i : Fin n, 1 ≤ g i := fun i ↦ by
      have hi := i.isLt; by_contra h0'
      have hgi0 : permInd τ (targetPerm213 n (by omega) ⟨i.val, by omega⟩) = 0 :=
        Fin.ext (by simp only [g, Fin.val_zero] at h0' ⊢; omega)
      have hv := congrArg Fin.val ((permInd_eq_iff _ _ _).mp hgi0 |>.symm.trans h0).symm
      rw [val_targetPerm213] at hv; dsimp only at hv; split_ifs at hv <;> omega
    have hpin := strictMono_nat_pin hg_sm hg_lo (fun i ↦ by
      have := (permInd τ (targetPerm213 n (by omega) ⟨i.val, by have := i.isLt; omega⟩)).isLt
      dsimp [g]; omega)
    have hp_sub3 : (permInd τ ⟨n - 3, by omega⟩).val = n - 3 := by
      have hp := hpin ⟨n - 4, by omega⟩; dsimp [g] at hp; rw [targetPerm213_at_sub4 hn] at hp; omega
    have hp_sub4 : (permInd τ ⟨n - 4, by omega⟩).val = n - 2 := by
      have hp := hpin ⟨n - 3, by omega⟩; dsimp [g] at hp; rw [targetPerm213_at_sub3 hn] at hp; omega
    obtain ⟨x, _, _, _, _, _, hlt1, hlt2, _⟩ := stepB_croPop_sub4 hn hπ
    have := Fin.lt_def.mp hlt1; have := Fin.lt_def.mp hlt2; omega
  · omega

/-- Uniqueness in the `CRO = n - 2` subcase (`proofs.tex:156-158`). -/
theorem eq_preimage213Special_of_croCount {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega))
    (hm : croCount PatternPerm.perm213 τ = n - 2) :
    τ = preimage213Special n hn := by
  have h0 := first_eq_n_of_scMap_targetPerm213 hn hπ
  have h_n4_lt_n2 : permInd τ ⟨n - 4, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ := by
    have hc := cro_permInd_lt_perm213 τ (a := n - 3) (b := n - 2) (by omega) (by omega) (by omega)
    rwa [hπ, targetPerm213_at_sub3 hn, targetPerm213_at_sub2 hn] at hc
  obtain ⟨x, _, _, _, _, hx_cases, h_n3_lt_x, h_x_lt_n4, _⟩ := stepB_croPop_sub4 hn hπ
  have hx_eq : x = ⟨n - 1, by omega⟩ := by
    rcases hx_cases with hx2 | hx1
    · exfalso; rw [show x = ⟨n - 2, by omega⟩ from Fin.ext hx2] at h_x_lt_n4
      exact lt_asymm h_x_lt_n4 h_n4_lt_n2
    · exact Fin.ext hx1
  rw [hx_eq] at h_n3_lt_x h_x_lt_n4
  set σ₀ := preimage213Special n hn
  have hs_eval : ∀ (idx v : ℕ) (hi : idx < n + 1) (hv : v < n + 1),
      (if idx = 0 then n else if idx ≤ n - 4 then idx - 1 else if idx = n - 3 then n - 3
        else if idx = n - 2 then n - 1 else if idx = n - 1 then n - 4 else n - 2) = v →
      σ₀ ⟨idx, hi⟩ = ⟨v, hv⟩ := fun idx v _ _ he ↦ by ext; simpa [σ₀] using he
  have hstep : ∀ (k : ℕ) (_ : k < n),
      permInd τ (σ₀ ⟨k, by omega⟩) < permInd τ (σ₀ ⟨k + 1, by omega⟩) := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      rw [hs_eval 0 n (by omega) (by omega) rfl, hs_eval 1 0 (by omega) (by omega)
        (by split_ifs <;> first | contradiction | omega), (permInd_eq_iff _ _ _).mpr h0]
      by_contra hle
      have heq0 : permInd τ ⟨0, by omega⟩ = 0 := Fin.ext (by simpa using Fin.not_lt.mp hle)
      have hv := congrArg Fin.val ((permInd_eq_iff _ _ _).mp heq0 |>.symm.trans h0)
      dsimp only at hv; omega
    · by_cases hk_base : k ≤ n - 4
      · have hs_k : σ₀ ⟨k, by omega⟩ = targetPerm213 n (by omega) ⟨k - 1, by omega⟩ := by
          ext; simp only [σ₀, val_preimage213Special_apply, val_targetPerm213]; split_ifs <;> omega
        have hs_k1 : σ₀ ⟨k + 1, by omega⟩ = targetPerm213 n (by omega) ⟨k, by omega⟩ := by
          ext; simp only [σ₀, val_preimage213Special_apply, val_targetPerm213]
          split_ifs <;> first | contradiction | omega
        rw [hs_k, hs_k1, ← hπ]
        exact cro_permInd_lt_perm213 τ (a := k - 1) (b := k) (by omega) (by omega) (by omega)
      · rcases (show k = n - 3 ∨ k = n - 2 ∨ k = n - 1 by omega) with rfl | rfl | rfl
        · rwa [hs_eval (n - 3) (n - 3) (by omega) (by omega) (by split_ifs <;> omega),
            hs_eval (n - 3 + 1) (n - 1) (by omega) (by omega)
              (by split_ifs <;> first | contradiction | omega)]
        · rwa [hs_eval (n - 2) (n - 1) (by omega) (by omega) (by split_ifs <;> omega),
            hs_eval (n - 2 + 1) (n - 4) (by omega) (by omega)
              (by split_ifs <;> first | contradiction | omega)]
        · rwa [hs_eval (n - 1) (n - 4) (by omega) (by omega) (by split_ifs <;> omega),
            hs_eval (n - 1 + 1) (n - 2) (by omega) (by omega)
              (by split_ifs <;> first | contradiction | omega)]
  have hsm : StrictMono (fun j : Fin (n + 1) ↦ (permInd τ (σ₀ j)).val) :=
    Fin.strictMono_iff_lt_succ.mpr fun j : Fin n ↦ Fin.lt_def.mp (hstep j.val j.isLt)
  have hpin := strictMono_nat_pin (M := n + 1) (a := 0) hsm (fun _ ↦ Nat.zero_le _)
    (fun j ↦ by have := (permInd τ (σ₀ j)).isLt; omega)
  ext j; rw [(permInd_eq_iff _ _ _).mp (Fin.ext (by simpa using hpin j))]

private lemma exists_prefix_stateAfterPops {α : Type*} [LinearOrder α] (σ : PatternPerm) :
    ∀ (f k : ℕ) (inp stack outRev : List α), 2 * inp.length + stack.length ≤ f →
      ∃ pre : List α, inp = pre ++ (stateAfterPops σ k inp stack outRev).1
  | _, 0, _, _, _, _ => ⟨[], by simp⟩
  | 0, _ + 1, inp, stack, _, hf => by
    rw [List.eq_nil_of_length_eq_zero (show inp.length = 0 by omega),
      List.eq_nil_of_length_eq_zero (show stack.length = 0 by omega)]
    exact ⟨[], by simp⟩
  | _ + 1, _ + 1, [], [], _, _ => ⟨[], by simp⟩
  | f + 1, k + 1, [], a :: s, outRev, hf => by
    rw [stateAfterPops_succ_nil_cons]
    exact exists_prefix_stateAfterPops σ f k [] s (a :: outRev) (by simp at hf ⊢; omega)
  | f + 1, k + 1, x :: xs, [], outRev, hf => by
    rw [stateAfterPops_succ_cons_nil]
    obtain ⟨pre, hpre⟩ := exists_prefix_stateAfterPops σ f (k + 1) xs [x] outRev
      (by simp at hf ⊢; omega)
    exact ⟨x :: pre, by rw [List.cons_append, ← hpre]⟩
  | f + 1, k + 1, x :: xs, a :: s, outRev, hf => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [stateAfterPops_succ_cons_cons_pos σ k h]
      exact exists_prefix_stateAfterPops σ f k (x :: xs) s (a :: outRev) (by simp at hf ⊢; omega)
    · rw [stateAfterPops_succ_cons_cons_neg σ k h]
      obtain ⟨pre, hpre⟩ := exists_prefix_stateAfterPops σ f (k + 1) xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega)
      exact ⟨x :: pre, by rw [List.cons_append, ← hpre]⟩

/-- Classification in the `CRO = n - 3` subcase (`proofs.tex:156-168`). -/
theorem exists_preimage213Family_of_croCount {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega))
    (hm : croCount PatternPerm.perm213 τ = n - 3) :
    ∃ p : Fin (n - 2), τ = preimage213Family n hn p := by
  have h0 := first_eq_n_of_scMap_targetPerm213 hn hπ
  obtain ⟨x, z, xs, s', outRev', _, _, _, hst_n3⟩ := stepB_croPop_sub4 hn hπ
  have hcomb_eq : (s'.reverse ++ [z]) ++ (x :: xs) =
      [⟨n, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 4, by omega⟩] := by
    have hl2 := lemma2_drop_croCount PatternPerm.perm213 τ
    dsimp only at hl2; rw [hπ, hm, hst_n3] at hl2
    have hdrop : (targetPerm213 n (by omega)).toWord.drop (n - 3) =
        [⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨n, by omega⟩] := by
      rw [toWord_targetPerm213 hn, List.drop_append_of_le_length (by simp)]; simp
    rw [hdrop] at hl2
    simpa [stackCombination_def, List.append_assoc] using congrArg List.reverse hl2.symm
  have htail_two : ∃ mid : List (Fin (n + 1)),
      x :: xs = mid ++ [⟨n - 2, by omega⟩, ⟨n - 4, by omega⟩] := by
    rcases hL : s'.reverse ++ [z] with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, L''⟩⟩⟩⟩
    · exact absurd hL (List.append_ne_nil_of_right_ne_nil _ (by simp))
    · rw [hL] at hcomb_eq; simp only [List.singleton_append, List.cons.injEq] at hcomb_eq
      exact ⟨[⟨n - 1, by omega⟩], by simp [hcomb_eq.2]⟩
    · rw [hL] at hcomb_eq
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcomb_eq
      exact ⟨[], by simp [hcomb_eq.2.2]⟩
    · rw [hL] at hcomb_eq
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcomb_eq
      exfalso; have hx4 := congrArg Fin.val hcomb_eq.2.2.2.1; dsimp only at hx4; omega
    · rw [hL] at hcomb_eq; exfalso; have hlen := congrArg List.length hcomb_eq; simp at hlen
  obtain ⟨mid, hmid⟩ := htail_two
  obtain ⟨pre, hpre⟩ := exists_prefix_stateAfterPops PatternPerm.perm213
    (2 * τ.toWord.length) (n - 3) τ.toWord [] [] (by simp)
  rw [hst_n3] at hpre; dsimp only at hpre; rw [hmid, ← List.append_assoc] at hpre
  set initPre := pre ++ mid
  have hinit_len : initPre.length = n - 1 := by
    have hlen := congrArg List.length hpre; simp at hlen; omega
  have hτ_n1 : τ ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
    have hg := congrArg (fun w : List (Fin (n + 1)) ↦ w[n - 1]?) hpre
    rw [List.getElem?_append_right (by omega)] at hg
    simpa [hinit_len, Equiv.Perm.toWord_def] using hg
  have hτ_n : τ ⟨n, by omega⟩ = ⟨n - 4, by omega⟩ := by
    have hg := congrArg (fun w : List (Fin (n + 1)) ↦ w[n]?) hpre
    rw [List.getElem?_append_right (by omega), show n - initPre.length = 1 by omega] at hg
    simpa [Equiv.Perm.toWord_def] using hg
  have hnot_end : ∀ u : Fin (n + 1), u.val ≠ n → u.val ≠ n - 2 → u.val ≠ n - 4 →
      1 ≤ (permInd τ u).val ∧ (permInd τ u).val ≤ n - 2 := fun u hun hun2 hun4 ↦ by
    have h0' : (permInd τ u).val ≠ 0 := fun h ↦ hun <| by
      simpa using congrArg Fin.val ((permInd_eq_iff _ _ _).mp (Fin.ext h) |>.symm.trans h0)
    have hn1' : (permInd τ u).val ≠ n - 1 := fun h ↦ hun2 <| by
      simpa using congrArg Fin.val ((permInd_eq_iff _ _ _).mp (Fin.ext h) |>.symm.trans hτ_n1)
    have hn' : (permInd τ u).val ≠ n := fun h ↦ hun4 <| by
      simpa using congrArg Fin.val ((permInd_eq_iff _ _ _).mp (Fin.ext h) |>.symm.trans hτ_n)
    have := (permInd τ u).isLt; omega
  have hidx := hnot_end ⟨n - 1, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
  let p : Fin (n - 2) := ⟨(permInd τ ⟨n - 1, by omega⟩).val - 1, by omega⟩
  have hτ_p : τ ⟨p.val + 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
    (permInd_eq_iff _ _ _).mp (Fin.ext (by dsimp [p]; omega))
  have hb_pos : ∀ t : Fin (n - 3),
      let k := (permInd τ (baseSeq n hn t)).val
      1 ≤ k ∧ k ≤ n - 2 ∧ k ≠ p.val + 1 := fun t ↦ by
    have hbt : (baseSeq n hn t).val ≤ n - 3 ∧ (baseSeq n hn t).val ≠ n - 4 := by
      have := t.isLt; rw [val_baseSeq]; split_ifs <;> omega
    obtain ⟨ha, hb⟩ := hnot_end (baseSeq n hn t) (by omega) (by omega) hbt.2
    refine ⟨ha, hb, fun h ↦ ?_⟩
    have hv := congrArg Fin.val ((permInd_eq_iff _ _ _).mp (Fin.ext h) |>.symm.trans hτ_p)
    dsimp only at hv; omega
  let g : Fin (n - 3) → ℕ := fun t ↦
    let k := (permInd τ (baseSeq n hn t)).val; if k ≤ p.val then k - 1 else k - 2
  have hg_sm : StrictMono g := fun t₁ t₂ ht ↦ by
    have := t₂.isLt
    have hc := cro_permInd_lt_perm213 τ (a := t₁.val) (b := t₂.val) (Fin.lt_def.mp ht)
      (by omega) (by omega)
    rw [hπ, ← baseSeq_eq_targetPerm213 hn t₁, ← baseSeq_eq_targetPerm213 hn t₂] at hc
    have := Fin.lt_def.mp hc; obtain ⟨_, _, _⟩ := hb_pos t₁; obtain ⟨_, _, _⟩ := hb_pos t₂
    dsimp only [g] at *; split_ifs <;> omega
  have hpin := strictMono_nat_pin hg_sm (fun _ ↦ Nat.zero_le _) (fun t ↦ by
    obtain ⟨_, _, _⟩ := hb_pos t; dsimp only [g] at *; split_ifs <;> omega)
  have hτ_base : ∀ t : Fin (n - 3), (permInd τ (baseSeq n hn t)).val =
      if t.val < p.val then t.val + 1 else t.val + 2 := fun t ↦ by
    have hgt := hpin t; obtain ⟨ha, hb, hc⟩ := hb_pos t
    dsimp only [g] at hgt ha hb hc; split_ifs at hgt ⊢ <;> omega
  refine ⟨p, eq_of_permInd_eq fun x ↦ Fin.ext ?_⟩
  have hx_lt := x.isLt; have hp_lt := p.isLt
  rw [val_permInd_preimage213Family]
  by_cases c1 : x.val < n - 4
  · have hbx : x = baseSeq n hn ⟨x.val, by omega⟩ := by ext; simp [val_baseSeq, c1]
    simp only [c1, ↓reduceIte]; simpa [← hbx] using hτ_base ⟨x.val, by omega⟩
  · by_cases c2 : x.val = n - 4
    · rw [show x = ⟨n - 4, by omega⟩ from Fin.ext c2, (permInd_eq_iff _ _ _).mpr hτ_n]
      dsimp only; split_ifs <;> omega
    · by_cases c3 : x.val = n - 3
      · have hbx : x = baseSeq n hn ⟨n - 4, by omega⟩ := by ext; simp [val_baseSeq, c3]
        rw [c3, hbx, hτ_base ⟨n - 4, by omega⟩]; dsimp only; split_ifs <;> omega
      · rcases (show x.val = n - 2 ∨ x.val = n - 1 ∨ x.val = n by omega) with c4 | c5 | c6
        · rw [show x = ⟨n - 2, by omega⟩ from Fin.ext c4, (permInd_eq_iff _ _ _).mpr hτ_n1]
          dsimp only; split_ifs <;> omega
        · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext c5, (permInd_eq_iff _ _ _).mpr hτ_p]
          dsimp only; split_ifs <;> omega
        · rw [show x = ⟨n, by omega⟩ from Fin.ext c6, (permInd_eq_iff _ _ _).mpr h0, Fin.val_zero]
          dsimp only; split_ifs <;> omega

/-- Complete characterization of $\mathrm{SC}_{213}^{-1}(\pi)$ for `targetPerm213 n (by omega)`
(`6 ≤ n`, `proofs.tex:157-168`). -/
theorem scMap_eq_targetPerm213_iff {n : ℕ} (hn : 6 ≤ n) (τ : Equiv.Perm (Fin (n + 1))) :
    scMap PatternPerm.perm213 τ = targetPerm213 n (by omega) ↔
      τ = preimage213Special n hn ∨ ∃ p : Fin (n - 2), τ = preimage213Family n hn p := by
  refine ⟨fun hπ ↦ (croCount_targetPerm213_mem hn hπ).elim
    (fun hm2 ↦ Or.inl (eq_preimage213Special_of_croCount hn hπ hm2))
    (fun hm3 ↦ Or.inr (exists_preimage213Family_of_croCount hn hπ hm3)), ?_⟩
  rintro (rfl | ⟨p, rfl⟩)
  · exact scMap_preimage213Special hn
  · exact scMap_preimage213Family hn p

/-- **Repaired Figure 3 Case Theorem** (`proofs.tex:149-216`): classifies the
exact relative index orderings of `i = ind(n)`, `j = ind(n - 1)`, `k = ind(n - 2)`, and
`l = ind(n - 3)` across all preimages of `targetPerm213 n` (with the omitted `k < i ∧ l < j`
branch for `preimage213Special` rather than Figure 3's swapped `k > i` vs `k < i` counts). -/
theorem fig3_targetPerm213_cases {n : ℕ} (hn : 6 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)) :
    let i := permInd τ ⟨n - 1, by omega⟩
    let j := permInd τ ⟨n - 2, by omega⟩
    let k := permInd τ ⟨n - 3, by omega⟩
    let l := permInd τ ⟨n - 4, by omega⟩
    i < j ∧
      ((i < l ∧ l < j ∧ k < i ∧ τ = preimage213Special n hn) ∨
        (j < l ∧ k < j ∧ ∃ p : Fin (n - 2), τ = preimage213Family n hn p)) := by
  dsimp only
  rcases (scMap_eq_targetPerm213_iff hn τ).mp hπ with rfl | ⟨p, rfl⟩
  · refine ⟨?_, Or.inl ⟨?_, ?_, ?_, rfl⟩⟩ <;>
      (rw [Fin.lt_def]; simp only [val_permInd_preimage213Special]; split_ifs <;> omega)
  · have := p.isLt
    refine ⟨?_, Or.inr ⟨?_, ?_, ⟨p, rfl⟩⟩⟩ <;>
      (rw [Fin.lt_def]; simp only [val_permInd_preimage213Family]; split_ifs <;> omega)

/-! ### 4. Theorem 3.10, $\sigma = 231$ corollary, and small fertility witnesses -/

/-- **Theorem 3.10** (`proofs.tex:145-147`): for $\sigma = 213$ and $n \ge 6$,
the fertility of $\pi = 12\cdots(n-4)(n-2)(n-3)(n-1)n(n+1) \in S_{n+1}$ is $n - 1$. -/
theorem theorem5_fertility_perm213 {n : ℕ} (hn : 6 ≤ n) :
    fertility PatternPerm.perm213 (targetPerm213 n (by omega)) = n - 1 := by
  rw [fertility_eq_card_filter]
  have hset : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)) =
      insert (preimage213Special n hn) (Finset.univ.image (preimage213Family n hn)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      scMap_eq_targetPerm213_iff hn]
    exact or_congr Iff.rfl ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩
  have hnot_mem : preimage213Special n hn ∉ Finset.univ.image (preimage213Family n hn) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun p hp ↦ preimage213Special_ne_preimage213Family n hn p hp.symm
  rw [hset, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_image_of_injective _ (preimage213Family_injective n hn), Finset.card_univ,
    Fintype.card_fin]
  omega

private lemma permInd_preimage213Special_ijkl {n : ℕ} (hn : 6 ≤ n) :
    (permInd (preimage213Special n hn) ⟨n - 1, by omega⟩).val = n - 2 ∧
      (permInd (preimage213Special n hn) ⟨n - 2, by omega⟩).val = n ∧
      (permInd (preimage213Special n hn) ⟨n - 3, by omega⟩).val = n - 3 ∧
      (permInd (preimage213Special n hn) ⟨n - 4, by omega⟩).val = n - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [val_permInd_preimage213Special]; dsimp only; split_ifs <;> omega)

private lemma permInd_preimage213Family_ijkl {n : ℕ} (hn : 6 ≤ n) (p : Fin (n - 2)) :
    (permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩).val = p.val + 1 ∧
      (permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩).val = n - 1 ∧
      (permInd (preimage213Family n hn p) ⟨n - 3, by omega⟩).val =
        (if n - 4 < p.val then n - 3 else n - 2) ∧
      (permInd (preimage213Family n hn p) ⟨n - 4, by omega⟩).val = n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [val_permInd_preimage213Family]; dsimp only; split_ifs <;> omega)

/-- Universal counterexample for every `n ≥ 6` to Figure 3's branch labeling
(`proofs.tex:171-215`): writing `i = ind(n)`, `j = ind(n - 1)`,
`k = ind(n - 2)`, `l = ind(n - 3)`, under `i < j ∧ i < l`:
- the branch `i < k` (`k > i`) contains the `n - 3 ≥ 3` preimages `preimage213Family n hn p`
  with `p.val < n - 3` (rather than `1`),
- the branch `k < i ∧ j < l ∧ k < j` contains only `preimage213Family n hn ⟨n - 3, _⟩`
  (cardinality `1`, rather than `n - 2`), and
- `preimage213Special n hn` lies on the omitted branch `k < i ∧ l < j`. -/
theorem fig3_branch_counts_forall {n : ℕ} (hn : 6 ≤ n) :
    let fiber := Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)
    let branchKI := fiber.filter fun τ ↦
      permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 3, by omega⟩
    let branchLJ := fiber.filter fun τ ↦
      permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 1, by omega⟩ ∧
        permInd τ ⟨n - 2, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 2, by omega⟩
    let branchOmitted := fiber.filter fun τ ↦
      permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 1, by omega⟩ ∧
        permInd τ ⟨n - 4, by omega⟩ < permInd τ ⟨n - 2, by omega⟩
    3 ≤ branchKI.card ∧ branchKI.card = n - 3 ∧
      branchLJ.card = 1 ∧ branchLJ.card ≠ n - 2 ∧
      branchOmitted = {preimage213Special n hn} := by
  dsimp only
  have hfiber : ∀ τ, scMap PatternPerm.perm213 τ = targetPerm213 n (by omega) ↔
      τ = preimage213Special n hn ∨ ∃ p : Fin (n - 2), τ = preimage213Family n hn p :=
    scMap_eq_targetPerm213_iff hn
  obtain ⟨hsp_i, hsp_j, hsp_k, hsp_l⟩ := permInd_preimage213Special_ijkl hn
  have hsp_ki : ¬ (permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 2, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 4, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 3, by omega⟩) := fun h ↦ by
    have hki := Fin.lt_def.mp h.2.2
    rw [hsp_i, hsp_k] at hki; omega
  have hsp_lj : ¬ (permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 2, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 4, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 3, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 2, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 4, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 3, by omega⟩ <
      permInd (preimage213Special n hn) ⟨n - 2, by omega⟩) := fun h ↦ by
    have hjl := Fin.lt_def.mp h.2.2.2.1
    rw [hsp_j, hsp_l] at hjl; omega
  have hsp_om : permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
        permInd (preimage213Special n hn) ⟨n - 2, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ <
        permInd (preimage213Special n hn) ⟨n - 4, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 3, by omega⟩ <
        permInd (preimage213Special n hn) ⟨n - 1, by omega⟩ ∧
      permInd (preimage213Special n hn) ⟨n - 4, by omega⟩ <
        permInd (preimage213Special n hn) ⟨n - 2, by omega⟩ :=
    ⟨Fin.lt_def.mpr (by rw [hsp_i, hsp_j]; omega),
      Fin.lt_def.mpr (by rw [hsp_i, hsp_l]; omega),
      Fin.lt_def.mpr (by rw [hsp_k, hsp_i]; omega),
      Fin.lt_def.mpr (by rw [hsp_l, hsp_j]; omega)⟩
  have hfam_ki : ∀ p : Fin (n - 2),
      (permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 4, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 3, by omega⟩) ↔ p.val < n - 3 := fun p ↦ by
    obtain ⟨hi, hj, hk, hl⟩ := permInd_preimage213Family_ijkl hn p
    simp only [Fin.lt_def, hi, hj, hk, hl]; have := p.isLt; split_ifs <;> omega
  have hfam_lj : ∀ p : Fin (n - 2),
      (permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 4, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 3, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 4, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 3, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩) ↔ p.val = n - 3 := fun p ↦ by
    obtain ⟨hi, hj, hk, hl⟩ := permInd_preimage213Family_ijkl hn p
    simp only [Fin.lt_def, hi, hj, hk, hl]; have := p.isLt; split_ifs <;> omega
  have hfam_om : ∀ p : Fin (n - 2),
      ¬ (permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 4, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 3, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 1, by omega⟩ ∧
        permInd (preimage213Family n hn p) ⟨n - 4, by omega⟩ <
          permInd (preimage213Family n hn p) ⟨n - 2, by omega⟩) := fun p h ↦ by
    obtain ⟨_, hj, _, hl⟩ := permInd_preimage213Family_ijkl hn p
    have hlj := Fin.lt_def.mp h.2.2.2
    rw [hl, hj] at hlj; omega
  have hki_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)).filter
      (fun τ ↦ permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 3, by omega⟩) =
      (Finset.univ : Finset (Fin (n - 3))).image
        (fun q ↦ preimage213Family n hn ⟨q.val, by have := q.isLt; omega⟩) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hfiber]
    constructor
    · rintro ⟨rfl | ⟨p, rfl⟩, hki⟩
      · exact absurd hki hsp_ki
      · have hp : p.val < n - 3 := (hfam_ki p).mp hki
        exact ⟨⟨p.val, hp⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      have hq : q.val < n - 3 := q.isLt
      exact ⟨Or.inr ⟨⟨q.val, by omega⟩, rfl⟩, (hfam_ki ⟨q.val, by omega⟩).mpr hq⟩
  have hinj_q : Function.Injective
      (fun q : Fin (n - 3) ↦ preimage213Family n hn ⟨q.val, by have := q.isLt; omega⟩) :=
    fun q₁ q₂ hq ↦ by
      have h := preimage213Family_injective n hn hq
      exact Fin.ext (Fin.mk.inj h)
  have hcard_ki : ((Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)).filter
      (fun τ ↦ permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 3, by omega⟩)).card = n - 3 := by
    rw [hki_eq, Finset.card_image_of_injective _ hinj_q, Finset.card_univ, Fintype.card_fin]
  have hlj_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)).filter
      (fun τ ↦ permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 1, by omega⟩ ∧
        permInd τ ⟨n - 2, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 2, by omega⟩) =
      {preimage213Family n hn ⟨n - 3, by omega⟩} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hfiber]
    constructor
    · rintro ⟨rfl | ⟨p, rfl⟩, hlj⟩
      · exact absurd hlj hsp_lj
      · have hp : p.val = n - 3 := (hfam_lj p).mp hlj
        rw [show p = ⟨n - 3, by omega⟩ from Fin.ext hp]
    · rintro rfl
      exact ⟨Or.inr ⟨⟨n - 3, by omega⟩, rfl⟩, (hfam_lj ⟨n - 3, by omega⟩).mpr rfl⟩
  have hcard_lj : ((Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)).filter
      (fun τ ↦ permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 1, by omega⟩ ∧
        permInd τ ⟨n - 2, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 2, by omega⟩)).card = 1 := by
    rw [hlj_eq, Finset.card_singleton]
  have hom_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 n (by omega)).filter
      (fun τ ↦ permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 2, by omega⟩ ∧
        permInd τ ⟨n - 1, by omega⟩ < permInd τ ⟨n - 4, by omega⟩ ∧
        permInd τ ⟨n - 3, by omega⟩ < permInd τ ⟨n - 1, by omega⟩ ∧
        permInd τ ⟨n - 4, by omega⟩ < permInd τ ⟨n - 2, by omega⟩) =
      {preimage213Special n hn} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hfiber]
    constructor
    · rintro ⟨rfl | ⟨p, rfl⟩, hom⟩
      · rfl
      · exact absurd hom (hfam_om p)
    · rintro rfl
      exact ⟨Or.inl rfl, hsp_om⟩
  exact ⟨by omega, hcard_ki, hcard_lj, by omega, hom_eq⟩

/-- Concrete `n = 6` counterexample disproving the branch counts in Figure 3
(`proofs.tex:171-215`): among the `5` preimages of `targetPerm213 6` (`1243567`) under
`SC_{213}`,
`j > i ∧ l > i ∧ k > i` contains `3 ≠ 1` preimages (`preimage213Family 6 p` for `p ∈ {0, 1, 2}`),
`j > i ∧ l > i ∧ k < i ∧ l > j ∧ k < j` contains `1 ≠ 4` preimage (`p = 3`), and
`preimage213Special 6` lies on the omitted branch `j > i ∧ l > i ∧ k < i ∧ l < j`. -/
theorem fig3_branch_counts_counterexample :
    let target := targetPerm213 6 (by decide)
    let fiber :=
      Finset.univ.filter fun τ : Equiv.Perm (Fin 7) ↦ scMap PatternPerm.perm213 τ = target
    let branchKI : Finset (Equiv.Perm (Fin 7)) := fiber.filter fun τ ↦
      permInd τ ⟨5, by decide⟩ < permInd τ ⟨4, by decide⟩ ∧
        permInd τ ⟨5, by decide⟩ < permInd τ ⟨2, by decide⟩ ∧
        permInd τ ⟨5, by decide⟩ < permInd τ ⟨3, by decide⟩
    let branchLJ : Finset (Equiv.Perm (Fin 7)) := fiber.filter fun τ ↦
      permInd τ ⟨5, by decide⟩ < permInd τ ⟨4, by decide⟩ ∧
        permInd τ ⟨5, by decide⟩ < permInd τ ⟨2, by decide⟩ ∧
        permInd τ ⟨3, by decide⟩ < permInd τ ⟨5, by decide⟩ ∧
        permInd τ ⟨4, by decide⟩ < permInd τ ⟨2, by decide⟩ ∧
        permInd τ ⟨3, by decide⟩ < permInd τ ⟨4, by decide⟩
    let branchOmitted : Finset (Equiv.Perm (Fin 7)) := fiber.filter fun τ ↦
      permInd τ ⟨5, by decide⟩ < permInd τ ⟨4, by decide⟩ ∧
        permInd τ ⟨5, by decide⟩ < permInd τ ⟨2, by decide⟩ ∧
        permInd τ ⟨3, by decide⟩ < permInd τ ⟨5, by decide⟩ ∧
        permInd τ ⟨2, by decide⟩ < permInd τ ⟨4, by decide⟩
    fiber.card = 5 ∧
      branchKI.card = 3 ∧ branchKI.card ≠ 1 ∧
      branchLJ.card = 1 ∧ branchLJ.card ≠ 4 ∧
      branchOmitted = {preimage213Special 6 (by decide)} := by
  dsimp only
  have h5 : (Finset.univ.filter fun τ : Equiv.Perm (Fin 7) ↦
      scMap PatternPerm.perm213 τ = targetPerm213 6 (by decide)).card = 5 := by
    rw [← fertility_eq_card_filter]; exact theorem5_fertility_perm213 (n := 6) (by decide)
  obtain ⟨_, hki, hlj, _, hom⟩ := fig3_branch_counts_forall (n := 6) (by decide)
  exact ⟨h5, hki, by rw [hki]; decide, hlj, by rw [hlj]; decide, hom⟩

/-- **Complement Corollary to Theorem 3.10** (`proofs.tex:18, 72`): for $\sigma = 231$ and
$n \ge 6$, the fertility of $\mathrm{comp}(\pi) = (n+1)n(n-1)\cdots 645321 \in S_{n+1}$ is
$n - 1$. -/
theorem fertility_targetPerm231 {n : ℕ} (hn : 6 ≤ n) :
    fertility PatternPerm.perm231 (targetPerm231 n (by omega)) = n - 1 := by
  rw [targetPerm231_def, ← PatternPerm.complement_perm213]
  exact cor1_fertility_permComp (theorem5_fertility_perm213 hn)

/-- Small fertility witness `f = 1` (`proofs.tex:219`): $|\mathrm{SC}_{213}^{-1}(4321)| = 1$. -/
theorem fertility_4321_perm213 :
    fertility PatternPerm.perm213 (permRev (1 : Equiv.Perm (Fin 4))) = 1 := by decide

/-- Small fertility witness `f = 2` (`proofs.tex:219`): $|\mathrm{SC}_{213}^{-1}(1243)| = 2$. -/
theorem fertility_1243_perm213 :
    fertility PatternPerm.perm213 PatternPerm.perm1243.perm = 2 :=
  fertility_1243_perm213_example

/-- Concrete permutation $13524 \in S_5$ (`0`-indexed `[0, 2, 4, 1, 3]`) witnessing fertility `3`
under $\mathrm{SC}_{213}$ (`proofs.tex:219`). -/
def perm13524 : Equiv.Perm (Fin 5) := Equiv.Perm.ofWord [0, 2, 4, 1, 3] (by decide)

theorem perm13524_def :
    perm13524 = Equiv.Perm.ofWord [0, 2, 4, 1, 3] (by decide) := by rfl

@[simp] theorem toWord_perm13524 : perm13524.toWord = [0, 2, 4, 1, 3] := by
  rw [perm13524_def, Equiv.Perm.toWord_ofWord]

/-- Small fertility witness `f = 3` (`proofs.tex:219`): $|\mathrm{SC}_{213}^{-1}(13524)| = 3$. -/
theorem fertility_13524_perm213 : fertility PatternPerm.perm213 perm13524 = 3 := by
  rw [perm13524_def]; decide

/-- Small fertility witness `f = 4` (`proofs.tex:219`): $|\mathrm{SC}_{213}^{-1}(1234)| = 4$. -/
theorem fertility_1234_perm213 :
    fertility PatternPerm.perm213 (1 : Equiv.Perm (Fin 4)) = 4 := by decide

/-- Every positive integer $f \ge 1$ is a fertility number for $\mathrm{SC}_{213}$
(`proofs.tex:145-147, 219`). -/
theorem isFertilityNumber_perm213 {f : ℕ} (hf : 1 ≤ f) :
    IsFertilityNumber PatternPerm.perm213 f := by
  rw [isFertilityNumber_iff]
  by_cases h5 : 5 ≤ f
  · exact ⟨f + 2, by omega, targetPerm213 (f + 1) (by omega),
      by rw [theorem5_fertility_perm213 (by omega)]; omega⟩
  · rcases (show f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨4, by omega, permRev 1, fertility_4321_perm213⟩
    · exact ⟨PatternPerm.perm1243.size, PatternPerm.perm1243.size_pos, PatternPerm.perm1243.perm,
        fertility_1243_perm213⟩
    · exact ⟨5, by omega, perm13524, fertility_13524_perm213⟩
    · exact ⟨4, by omega, 1, fertility_1234_perm213⟩

/-- Every positive integer $f \ge 1$ is a fertility number for $\mathrm{SC}_{231}$
(`proofs.tex:18, 72, 219`). -/
theorem isFertilityNumber_perm231 {f : ℕ} (hf : 1 ≤ f) :
    IsFertilityNumber PatternPerm.perm231 f := by
  rw [← PatternPerm.complement_perm213]
  exact isFertilityNumber_complement (isFertilityNumber_perm213 hf)

end Papers.arxiv_2408_05378
