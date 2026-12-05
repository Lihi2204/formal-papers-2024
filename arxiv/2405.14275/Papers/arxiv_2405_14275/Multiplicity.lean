module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "A Language-Theoretic
   Approach to the Heapability of Signed Permutations", arXiv:2405.14275,
   https://arxiv.org/abs/2405.14275v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14275.Language
import Mathlib.Data.List.Nodup

/-!
# Computing the Formal Power Series of the Signed Hammersley Process

This module formalizes Section 4 of Gabriel Istrate, *"A Language-Theoretic Approach to the
Heapability of Signed Permutations"*, `arXiv:2405.14275v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `firstPosPolIdx`, `decFirstPreimages`: duplicate-free enumeration of all one-step suffix
  preimages under `decFirstOfPol`.
* `multiplicityByPred`, `multiplicity`, `multiplicityWeakDom`: recursive time-reversal
  computation of word multiplicities in $H_k^{\mathrm{sign}}$, together with executable variants.
* `multiplicity_eq_signedHammersleySeries`, `multiplicityWeakDom_eq_signedHammersleySeries`:
  correctness of the repaired `Multiplicity` algorithm, proving equality with
  `signedHammersleySeries k w` for all $k \ge 1$ and $w \in \Gamma_k^*$.
* `literalFigure3Multiplicity`, `figure3ProducesOutOfAlphabet`: faithful transcription of the
  published Figure 3 pseudocode and its three concrete genuine-carrier counterexamples.

## Source correspondence

* `combheap.tex:413-472` (Section 4, Figure 3 `\label{algo}`): `firstPosPolIdx`,
  `decFirstPreimages`, `multiplicityByPred`, `multiplicity`, `multiplicityWeakDom`,
  `figure3ProducesOutOfAlphabet`, `literalFigure3Candidates`, `literalFigure3Multiplicity`.
* `combheap.tex:474-490` (Section 4, Theorem `\label{foo4}`):
  `nodup_decFirstPreimages`, `decFirstOfPol_eq_of_mem_decFirstPreimages`,
  `mem_decFirstPreimages_iff`, `multiplicity_eq_signedHammersleySeries`,
  `multiplicityWeakDom_eq_signedHammersleySeries`.

## Formalization Notes

In `arXiv:2405.14275v1`, `combheap.tex:431-464` (Figure 3, Algorithm `Multiplicity(k, w)`), the
printed pseudocode has three boundary/indexing discrepancies relative to the proof of Theorem
`\label{foo4}` (`combheap.tex:481-490`): (1) the top-letter guard $w_r \neq k^\mp$ is placed on
the $0^\mp \mapsto 1^\mp$ loop instead of the $w_r \mapsto w_r + 1$ branch (`combheap.tex:436,
444-446, 450, 456-458`, `figure3_misplaced_guard_counterexample_k1`); (2) the deletion branch on
`combheap.tex:459-462` omits the guard $r = n + 1$ (`figure3_unguarded_erase_counterexample_k2`);
and (3) `for j in 1:r-1` on `combheap.tex:438, 452` starts at $1$ instead of $i + 1$
(`figure3_left_zero_loop_counterexample_k1`). All three are repaired in `decFirstPreimages` and
`multiplicity`.
-/

public section

namespace Papers.arxiv_2405_14275

/-- Decidable membership in `signedHammersleyLanguage k` via formal power series positivity. -/
instance instDecidableMemSignedHammersleyLanguage (k : ℕ) (w : List (SignedLetter k)) :
    Decidable (w ∈ signedHammersleyLanguage k) :=
  decidable_of_iff (0 < signedHammersleySeries k w)
    (mem_signedHammersleyLanguage_iff_series_pos k w).symm

/-! ### Suffix preimage enumeration for `decFirstOfPol` -/

/-- Index of the leftmost letter of polarity `opp` and strictly positive value in `v'`, or
`v'.length` when no such letter exists. -/
def firstPosPolIdx (k : ℕ) (opp : Bool) (v' : List (SignedLetter k)) : ℕ :=
  v'.findIdx fun a ↦ a.2 == opp && decide (0 < a.1.val)
theorem firstPosPolIdx_def (k : ℕ) (opp : Bool) : firstPosPolIdx k opp =
    fun v' : List (SignedLetter k) ↦ v'.findIdx fun a ↦ a.2 == opp && decide (0 < a.1.val) := by
  rfl
@[simp, grind =] theorem firstPosPolIdx_apply (k : ℕ) (opp : Bool) (v' : List (SignedLetter k)) :
    firstPosPolIdx k opp v' = v'.findIdx fun a ↦ a.2 == opp && decide (0 < a.1.val) := by rfl
theorem firstPosPolIdx_le_length (k : ℕ) (opp : Bool) (v' : List (SignedLetter k)) :
    firstPosPolIdx k opp v' ≤ v'.length := List.findIdx_le_length

private theorem firstPosPolIdx_eq_length_iff {k : ℕ} {opp : Bool} {v' : List (SignedLetter k)} :
    firstPosPolIdx k opp v' = v'.length ↔ ∀ a ∈ v', a.2 = opp → a.1.val = 0 := by
  rw [firstPosPolIdx_apply, List.findIdx_eq_length]
  refine ⟨fun h a ha hopp ↦ ?_, fun h a ha ↦ ?_⟩
  · have hfa := h a ha; by_contra hne; simp [hopp, Nat.pos_of_ne_zero hne] at hfa
  · by_cases hopp : a.2 = opp <;> simp [hopp, h a ha]
private theorem val_eq_zero_of_lt_firstPosPolIdx {k : ℕ} {opp : Bool} {v' : List (SignedLetter k)}
    {t : ℕ} (ht : t < firstPosPolIdx k opp v') (htlen : t < v'.length)
    (hopp : (v'[t]).2 = opp) : (v'[t]).1.val = 0 := by
  rw [firstPosPolIdx_apply] at ht; have hfalse := List.not_of_lt_findIdx ht
  by_contra hne; simp [hopp, Nat.pos_of_ne_zero hne] at hfalse
private theorem val_eq_zero_of_mem_take_firstPosPolIdx {k : ℕ} {opp : Bool}
    {v' : List (SignedLetter k)} {m : ℕ} (hm : m ≤ firstPosPolIdx k opp v')
    (hmlen : m ≤ v'.length) : ∀ a ∈ v'.take m, a.2 = opp → a.1.val = 0 := by
  intro a ha hopp; rcases List.mem_iff_getElem.mp ha with ⟨t, ht, rfl⟩
  have htm : t < m := by simpa [Nat.min_eq_left hmlen] using ht
  rw [List.getElem_take] at hopp ⊢
  exact val_eq_zero_of_lt_firstPosPolIdx (Nat.lt_of_lt_of_le htm hm)
    (Nat.lt_of_lt_of_le htm hmlen) hopp
private theorem getElem_firstPosPolIdx {k : ℕ} {opp : Bool} {v' : List (SignedLetter k)}
    (hr : firstPosPolIdx k opp v' < v'.length) :
    (v'[firstPosPolIdx k opp v']).2 = opp ∧ 0 < (v'[firstPosPolIdx k opp v']).1.val := by
  have htrue := List.findIdx_getElem (xs := v')
    (p := fun a : SignedLetter k ↦ a.2 == opp && decide (0 < a.1.val)) (w := hr)
  simpa [firstPosPolIdx_apply] using htrue
private theorem firstPosPolIdx_append_cons_pos {k : ℕ} {opp : Bool}
    {v₁ v₂ : List (SignedLetter k)} (hv₁ : ∀ a ∈ v₁, a.2 = opp → a.1.val = 0)
    {c : Fin (k + 1)} (hc : 0 < c.val) :
    firstPosPolIdx k opp (v₁ ++ (c, opp) :: v₂) = v₁.length := by
  induction v₁ with
  | nil =>
    have hcne : c ≠ 0 := fun h ↦ by simp [h] at hc
    simp [firstPosPolIdx_apply, List.findIdx_cons, hcne]
  | cons a v₁ ih =>
    have ha : (a.2 == opp && decide (0 < a.1.val)) = false := by
      by_cases hopp : a.2 = opp <;> simp [hopp, hv₁ a List.mem_cons_self]
    rw [List.cons_append, firstPosPolIdx_apply, List.findIdx_cons, ha]
    have hEq := ih (fun b hb ↦ hv₁ b (List.mem_cons_of_mem a hb))
    simp only [Bool.false_eq_true, ↓reduceIte, ← firstPosPolIdx_apply, hEq, List.length_cons]
private theorem lt_firstPosPolIdx_append_cons_zero {k : ℕ} {opp : Bool}
    {v₁ : List (SignedLetter k)} (v₂ : List (SignedLetter k))
    (hv₁ : ∀ a ∈ v₁, a.2 = opp → a.1.val = 0) {c : Fin (k + 1)} (hc : c.val = 0) :
    v₁.length < firstPosPolIdx k opp (v₁ ++ (c, opp) :: v₂) := by
  induction v₁ with
  | nil => have hcz : c = 0 := Fin.ext hc; subst hcz; simp [firstPosPolIdx_apply, List.findIdx_cons]
  | cons a v₁ ih =>
    have ha : (a.2 == opp && decide (0 < a.1.val)) = false := by
      by_cases hopp : a.2 = opp <;> simp [hopp, hv₁ a List.mem_cons_self]
    rw [List.cons_append, firstPosPolIdx_apply, List.findIdx_cons, ha]
    have hlt := ih (fun b hb ↦ hv₁ b (List.mem_cons_of_mem a hb))
    simp only [Bool.false_eq_true, ↓reduceIte, ← firstPosPolIdx_apply, List.length_cons]; omega
private theorem set_eq_take_cons_drop {α : Type*} (l : List α) {m : ℕ} (hm : m < l.length)
    (x : α) : l.set m x = l.take m ++ x :: l.drop (m + 1) := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a l ih => cases m with
    | zero => simp
    | succ m => simp [ih (Nat.lt_of_succ_lt_succ hm)]
private theorem eq_take_cons_drop {α : Type*} (l : List α) {m : ℕ} (hm : m < l.length) :
    l = l.take m ++ l[m] :: l.drop (m + 1) := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a l ih => cases m with
    | zero => simp
    | succ m => exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ hm))
private theorem nodup_map_of_inj_on {α β : Type*} {l : List α} (hl : l.Nodup) {f : α → β}
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_,
      ih hxs fun a ha b hb ↦ hf a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx (hf y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy ▸ hy)

/-- Enumerates all suffixes `v` over $\Gamma_k$ satisfying `decFirstOfPol k opp v = v'`. -/
def decFirstPreimages (k : ℕ) (opp : Bool) (v' : List (SignedLetter k)) :
    List (List (SignedLetter k)) :=
  let r := firstPosPolIdx k opp v'
  (if hk : 1 ≤ k then
    ((List.finRange v'.length).filter fun j : Fin v'.length ↦
      decide (j.val < r ∧ v'[j] = (0, opp))).map fun j ↦ v'.set j.val (⟨1, by omega⟩, opp)
  else []) ++
  (if hr : r < v'.length then
    if hlt : (v'[r]).1.val < k then [v'.set r (⟨(v'[r]).1.val + 1, by omega⟩, opp)] else []
  else []) ++
  (if r = v'.length then [v'] else [])
theorem decFirstPreimages_def (k : ℕ) (opp : Bool) : decFirstPreimages k opp = fun v' ↦
    let r := firstPosPolIdx k opp v'
    (if hk : 1 ≤ k then
      ((List.finRange v'.length).filter fun j : Fin v'.length ↦
        decide (j.val < r ∧ v'[j] = (0, opp))).map fun j ↦ v'.set j.val (⟨1, by omega⟩, opp)
    else []) ++
    (if hr : r < v'.length then
      if hlt : (v'[r]).1.val < k then [v'.set r (⟨(v'[r]).1.val + 1, by omega⟩, opp)] else []
    else []) ++
    (if r = v'.length then [v'] else []) := by rfl
@[grind =] theorem decFirstPreimages_apply (k : ℕ) (opp : Bool) (v' : List (SignedLetter k)) :
    decFirstPreimages k opp v' =
      let r := firstPosPolIdx k opp v'
      (if hk : 1 ≤ k then
        ((List.finRange v'.length).filter fun j : Fin v'.length ↦
          decide (j.val < r ∧ v'[j] = (0, opp))).map fun j ↦ v'.set j.val (⟨1, by omega⟩, opp)
      else []) ++
      (if hr : r < v'.length then
        if hlt : (v'[r]).1.val < k then [v'.set r (⟨(v'[r]).1.val + 1, by omega⟩, opp)] else []
      else []) ++
      (if r = v'.length then [v'] else []) := by rfl
theorem length_of_mem_decFirstPreimages {k : ℕ} {opp : Bool} {v' v : List (SignedLetter k)}
    (hv : v ∈ decFirstPreimages k opp v') : v.length = v'.length := by
  rw [decFirstPreimages_apply] at hv; dsimp only at hv
  rcases List.mem_append.mp hv with hAB | hC
  · rcases List.mem_append.mp hAB with hA | hB
    · split_ifs at hA with hk
      · rcases List.mem_map.mp hA with ⟨_, _, rfl⟩; exact List.length_set
      · simp at hA
    · split_ifs at hB with hr hlt <;> simp only [List.mem_singleton, List.not_mem_nil] at hB
      subst hB; exact List.length_set
  · split_ifs at hC <;> simp only [List.mem_singleton, List.not_mem_nil] at hC; subst hC; rfl

private theorem set_one_ne_self_of_getElem_zero {k : ℕ} {opp : Bool}
    {v' : List (SignedLetter k)} (h1 : 1 < k + 1) (j : Fin v'.length) (hj : v'[j] = (0, opp)) :
    v'.set j.val (⟨1, h1⟩, opp) ≠ v' := by
  intro hEq; have hget := congrArg (fun u : List (SignedLetter k) ↦ u[j.val]?) hEq
  rw [List.getElem?_set_self j.isLt, List.getElem?_eq_getElem j.isLt,
    show v'[j.val] = (0, opp) from hj] at hget
  simpa using congrArg (fun o : Option (SignedLetter k) ↦ o.map fun p ↦ p.1.val) hget
private theorem set_one_ne_set_of_ne {k : ℕ} {opp : Bool} {v' : List (SignedLetter k)}
    (h1 : 1 < k + 1) (j : Fin v'.length) (hj : v'[j] = (0, opp)) {m : ℕ} (hm : j.val ≠ m)
    (x : SignedLetter k) : v'.set j.val (⟨1, h1⟩, opp) ≠ v'.set m x := by
  intro hEq; have hget := congrArg (fun u : List (SignedLetter k) ↦ u[j.val]?) hEq
  rw [List.getElem?_set_self j.isLt, List.getElem?_set_ne hm.symm,
    List.getElem?_eq_getElem j.isLt, show v'[j.val] = (0, opp) from hj] at hget
  simpa using congrArg (fun o : Option (SignedLetter k) ↦ o.map fun p ↦ p.1.val) hget

/-- `decFirstPreimages` produces no duplicate preimage suffixes. -/
theorem nodup_decFirstPreimages (k : ℕ) (opp : Bool) (v' : List (SignedLetter k)) :
    (decFirstPreimages k opp v').Nodup := by
  rw [decFirstPreimages_apply]; dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, by split_ifs <;> simp,
    fun u huA w hwB hEq ↦ ?_⟩, by split_ifs <;> simp, fun u huAB w hwC hEq ↦ ?_⟩
  · split_ifs with hk
    · refine nodup_map_of_inj_on ((List.nodup_finRange v'.length).filter _) fun j₁ hj₁ j₂ hj₂ h ↦ ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hj₁ hj₂; by_contra hne
      exact set_one_ne_set_of_ne (by omega) j₁ hj₁.2.2 (Fin.val_ne_of_ne hne) _ h
    · exact List.nodup_nil
  · split_ifs at huA with hk
    · split_ifs at hwB with hr hlt <;> simp only [List.mem_singleton, List.not_mem_nil] at hwB
      rcases List.mem_map.mp huA with ⟨j, hj, hju⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hj
      exact set_one_ne_set_of_ne (by omega) j hj.2.2 (Nat.ne_of_lt hj.2.1) _
        (hju.trans (hEq.trans hwB))
    · simp at huA
  · split_ifs at hwC with hrEq <;> simp only [List.mem_singleton, List.not_mem_nil] at hwC
    rcases List.mem_append.mp huAB with huA | huB
    · split_ifs at huA with hk
      · rcases List.mem_map.mp huA with ⟨j, hj, hju⟩
        simp only [List.mem_filter, decide_eq_true_eq] at hj
        exact set_one_ne_self_of_getElem_zero (by omega) j hj.2.2 (hju.trans (hEq.trans hwC))
      · simp at huA
    · split_ifs at huB with hr hlt <;> [omega; simp at huB; simp at huB]

/-- Every suffix returned by `decFirstPreimages k opp v'` maps to `v'` under `decFirstOfPol`. -/
theorem decFirstOfPol_eq_of_mem_decFirstPreimages {k : ℕ} {opp : Bool}
    {v' v : List (SignedLetter k)} (hv : v ∈ decFirstPreimages k opp v') :
    decFirstOfPol k opp v = v' := by
  rw [decFirstPreimages_apply] at hv; dsimp only at hv
  rcases List.mem_append.mp hv with hvAB | hvC
  · rcases List.mem_append.mp hvAB with hvA | hvB
    · split_ifs at hvA with hk
      · rcases List.mem_map.mp hvA with ⟨j, hj, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq] at hj
        have htake := val_eq_zero_of_mem_take_firstPosPolIdx
          (Nat.le_of_lt hj.2.1) (Nat.le_of_lt j.isLt)
        have hpos1 : 0 < (⟨1, by omega⟩ : Fin (k + 1)).val := by simp
        rw [set_eq_take_cons_drop v' j.isLt, decFirstOfPol_append_cons_of_forall htake hpos1]
        have h0 : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp
        rw [h0, ← show v'[j.val] = (0, opp) from hj.2.2, ← eq_take_cons_drop v' j.isLt]
      · simp at hvA
    · split_ifs at hvB with hr hlt
      · simp only [List.mem_singleton] at hvB; subst hvB
        rcases getElem_firstPosPolIdx hr with ⟨hrpol, _⟩
        have htake := val_eq_zero_of_mem_take_firstPosPolIdx le_rfl (Nat.le_of_lt hr)
        have hposr : 0 <
            (⟨(v'[firstPosPolIdx k opp v']).1.val + 1, by omega⟩ : Fin (k + 1)).val := by simp
        rw [set_eq_take_cons_drop v' hr, decFirstOfPol_append_cons_of_forall htake hposr]
        have hvr : (⟨(v'[firstPosPolIdx k opp v']).1.val + 1 - 1, by omega⟩, opp) =
            v'[firstPosPolIdx k opp v'] := by ext; exacts [by simp, hrpol.symm]
        rw [hvr, ← eq_take_cons_drop v' hr]
      · simp at hvB
      · simp at hvB
  · split_ifs at hvC with hrEq
    · simp only [List.mem_singleton] at hvC; subst hvC
      exact decFirstOfPol_eq_self_iff.mpr (firstPosPolIdx_eq_length_iff.mp hrEq)
    · simp at hvC

/-- Exact characterization of `decFirstPreimages` when $k \ge 1$. -/
theorem mem_decFirstPreimages_iff {k : ℕ} (hk : 1 ≤ k) (opp : Bool)
    (v' v : List (SignedLetter k)) :
    v ∈ decFirstPreimages k opp v' ↔ decFirstOfPol k opp v = v' := by
  refine ⟨decFirstOfPol_eq_of_mem_decFirstPreimages, fun hdec ↦ ?_⟩
  rcases decFirstOfPol_cases k opp v with ⟨h0, heq⟩ | ⟨v₁, v₂, c, hc, hv₁, rfl, hdec'⟩
  · rw [heq] at hdec; subst hdec
    have hr : firstPosPolIdx k opp v = v.length := firstPosPolIdx_eq_length_iff.mpr h0
    rw [decFirstPreimages_apply]; dsimp only
    exact List.mem_append_right _ (by split_ifs; simp_all)
  · rw [hdec'] at hdec; subst hdec
    set v' := v₁ ++ (⟨c.val - 1, by omega⟩, opp) :: v₂
    have hm : v₁.length < v'.length := by simp [v']
    have hset : v₁ ++ (c, opp) :: v₂ = v'.set v₁.length (c, opp) := by
      simp [v', List.set_append_right]
    by_cases hc1 : c.val = 1
    · have hc_eq : c = ⟨1, by omega⟩ := Fin.ext hc1
      have hc0 : (⟨c.val - 1, by omega⟩ : Fin (k + 1)).val = 0 := by simp [hc1]
      have hlt_r := lt_firstPosPolIdx_append_cons_zero v₂ hv₁ hc0
      have hv'get : v'[v₁.length] = (0, opp) := by
        simp only [v', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          Prod.mk.injEq, and_true]; ext; exact hc0
      rw [decFirstPreimages_apply]; dsimp only
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      split_ifs
      refine List.mem_map.mpr ⟨⟨v₁.length, hm⟩, ?_, by rw [← hc_eq, ← hset]⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hlt_r, hv'get⟩
    · have hcpos : 0 < (⟨c.val - 1, by omega⟩ : Fin (k + 1)).val := by simp; omega
      have hr_eq : firstPosPolIdx k opp v' = v₁.length := firstPosPolIdx_append_cons_pos hv₁ hcpos
      have hv'get : v'[v₁.length] = (⟨c.val - 1, by omega⟩, opp) := by simp [v']
      have hlt_k : (v'[firstPosPolIdx k opp v']'(hr_eq ▸ hm)).1.val < k := by
        simp only [hr_eq, hv'get]; omega
      rw [decFirstPreimages_apply]; dsimp only
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      split_ifs with hr
      · rw [List.mem_singleton]
        have hfin : (⟨(v'[firstPosPolIdx k opp v']).1.val + 1, by omega⟩ : Fin (k + 1)) = c := by
          ext; simp only [hr_eq, hv'get]; omega
        rw [hfin]; simpa only [hr_eq] using hset
      · exact absurd (hr_eq ▸ hm) hr

/-! ### Repaired `Multiplicity` algorithm and formal power series equality -/

private theorem sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) (g : α → ℕ) : (L.map g).sum = ∑ x ∈ L.toFinset, g x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.mp ha), ih hnd']

private theorem sum_map_finRange (n : ℕ) (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  rw [sum_map_eq_sum_toFinset (List.nodup_finRange n)]; congr 1; ext i; simp

private def multiplicityByPredAux (k : ℕ) (inLang : List (SignedLetter k) → Bool) :
    ℕ → List (SignedLetter k) → ℕ
  | 0, _ => 0
  | fuel + 1, w =>
    if !inLang w then 0
    else if w = [topPos k] ∨ w = [topNeg k] then 1
    else ((List.finRange w.length).map fun i ↦
      if (w[i]).1 = Fin.last k then
        let pol := (w[i]).2; let u := w.take i.val; let v' := w.drop (i.val + 1)
        ((decFirstPreimages k (!pol) v').map fun v ↦
          multiplicityByPredAux k inLang fuel (u ++ v)).sum
      else 0).sum

private theorem multiplicityByPredAux_eq_of_lt (k : ℕ) (inLang : List (SignedLetter k) → Bool) :
    ∀ {f₁ f₂ : ℕ} {w : List (SignedLetter k)}, w.length < f₁ → w.length < f₂ →
      multiplicityByPredAux k inLang f₁ w = multiplicityByPredAux k inLang f₂ w
  | 0, _, _, h₁, _ => by omega
  | _, 0, _, _, h₂ => by omega
  | f₁ + 1, f₂ + 1, w, h₁, h₂ => by
    simp only [multiplicityByPredAux]; split_ifs
    · rfl
    · rfl
    · refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_); split_ifs
      · refine congrArg List.sum (List.map_congr_left fun v hv ↦ ?_)
        have hvlen := length_of_mem_decFirstPreimages hv; have hi := i.isLt
        have hlen : (w.take i.val ++ v).length = w.length - 1 := by
          simp [List.length_take, List.length_drop, hvlen]; omega
        refine multiplicityByPredAux_eq_of_lt k inLang ?_ ?_ <;> omega
      · rfl

/-- Parameterized executable variant of `multiplicity` taking an explicit membership predicate. -/
def multiplicityByPred (k : ℕ) (inLang : List (SignedLetter k) → Bool)
    (w : List (SignedLetter k)) : ℕ := multiplicityByPredAux k inLang (w.length + 1) w

/-- Unfolding equation for `multiplicityByPred`. -/
theorem multiplicityByPred_eq_ite (k : ℕ) (inLang : List (SignedLetter k) → Bool)
    (w : List (SignedLetter k)) :
    multiplicityByPred k inLang w =
      if !inLang w then 0
      else if w = [topPos k] ∨ w = [topNeg k] then 1
      else ((List.finRange w.length).map fun i ↦
        if (w[i]).1 = Fin.last k then
          let pol := (w[i]).2; let u := w.take i.val; let v' := w.drop (i.val + 1)
          ((decFirstPreimages k (!pol) v').map fun v ↦ multiplicityByPred k inLang (u ++ v)).sum
        else 0).sum := by
  conv_lhs => rw [multiplicityByPred, multiplicityByPredAux]
  split_ifs
  · rfl
  · rfl
  · refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_); split_ifs
    · refine congrArg List.sum (List.map_congr_left fun v hv ↦ ?_)
      have hvlen := length_of_mem_decFirstPreimages hv; have hi := i.isLt
      have hlen : (w.take i.val ++ v).length = w.length - 1 := by
        simp [List.length_take, List.length_drop, hvlen]; omega
      rw [multiplicityByPred]; refine multiplicityByPredAux_eq_of_lt k inLang ?_ ?_ <;> omega
    · rfl

/-- Repaired recursive time-reversal multiplicity algorithm for the signed Hammersley process. -/
def multiplicity (k : ℕ) (w : List (SignedLetter k)) : ℕ :=
  multiplicityByPred k (fun z ↦ decide (z ∈ signedHammersleyLanguage k)) w

/-- Unfolding equation for `multiplicity` with the `w ∉ signedHammersleyLanguage k` base test. -/
theorem multiplicity_eq_ite (k : ℕ) (w : List (SignedLetter k)) :
    multiplicity k w =
      if w ∉ signedHammersleyLanguage k then 0
      else if w = [topPos k] ∨ w = [topNeg k] then 1
      else ((List.finRange w.length).map fun i ↦
        if (w[i]).1 = Fin.last k then
          let pol := (w[i]).2; let u := w.take i.val; let v' := w.drop (i.val + 1)
          ((decFirstPreimages k (!pol) v').map fun v ↦ multiplicity k (u ++ v)).sum
        else 0).sum := by
  conv_lhs => rw [multiplicity, multiplicityByPred_eq_ite]
  by_cases hw : w ∉ signedHammersleyLanguage k
  · simp [hw]
  · push Not at hw
    simp only [hw, not_true_eq_false, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      multiplicity]

@[simp, grind =] theorem multiplicity_of_not_mem {k : ℕ} {w : List (SignedLetter k)}
    (hw : w ∉ signedHammersleyLanguage k) : multiplicity k w = 0 := by
  rw [multiplicity_eq_ite]; exact ite_eq_left_iff.mpr fun h ↦ absurd hw h
@[grind =] theorem multiplicity_nil (k : ℕ) : multiplicity k [] = 0 :=
  multiplicity_of_not_mem (by simp)
@[simp, grind =] theorem multiplicity_singleton_top (k : ℕ) (pol : Bool) :
    multiplicity k [topLetter k pol] = 1 := by
  have hmem : [topLetter k pol] ∈ signedHammersleyLanguage k := by
    rw [mem_signedHammersleyLanguage_iff]; exact InSignedHammersleyProcess.single pol
  rw [multiplicity_eq_ite]; cases pol <;> simp [hmem]

/-- Executable multiplicity algorithm using weak prefix-$k$-dominance as membership test. -/
def multiplicityWeakDom (k : ℕ) (w : List (SignedLetter k)) : ℕ :=
  multiplicityByPred k (fun z ↦ decide (IsPrefixWeakKDominant k z)) w
theorem multiplicityWeakDom_def (k : ℕ) : multiplicityWeakDom k =
    multiplicityByPred k (fun z ↦ decide (IsPrefixWeakKDominant k z)) := by rfl
@[simp, grind =] theorem multiplicityWeakDom_apply (k : ℕ) (w : List (SignedLetter k)) :
    multiplicityWeakDom k w =
      multiplicityByPred k (fun z ↦ decide (IsPrefixWeakKDominant k z)) w := by rfl
theorem multiplicityWeakDom_eq_multiplicity (k : ℕ) (w : List (SignedLetter k)) :
    multiplicityWeakDom k w = multiplicity k w := by
  have hEq : (fun z ↦ decide (IsPrefixWeakKDominant k z)) =
      fun z ↦ decide (z ∈ signedHammersleyLanguage k) :=
    funext fun z ↦
      decide_eq_decide.mpr (mem_signedHammersleyLanguage_iff_isPrefixWeakKDominant k z).symm
  rw [multiplicityWeakDom_apply, multiplicity, hEq]

theorem multiplicity_eq_multiplicityByPred_series (k : ℕ) (w : List (SignedLetter k)) :
    multiplicity k w =
      multiplicityByPred k (fun z ↦ decide (0 < signedHammersleySeries k z)) w := by
  have hEq : (fun z ↦ decide (z ∈ signedHammersleyLanguage k)) =
      fun z ↦ decide (0 < signedHammersleySeries k z) :=
    funext fun z ↦ decide_eq_decide.mpr (mem_signedHammersleyLanguage_iff_series_pos k z)
  rw [multiplicity, hEq]

private theorem signedHammersleyStep_eq_iff {k : ℕ} {z w : List (SignedLetter k)}
    (hz : z.length = w.length - 1) (i : Fin w.length) (pol : Bool) :
    signedHammersleyStep k z ⟨i.val, by omega⟩ pol = w ↔
      w[i.val] = topLetter k pol ∧ z.take i.val = w.take i.val ∧
        decFirstOfPol k (!pol) (z.drop i.val) = w.drop (i.val + 1) := by
  set pos : Fin (z.length + 1) := ⟨i.val, by omega⟩
  refine ⟨fun h ↦ ?_, fun ⟨hwi, htake, hdrop⟩ ↦ ?_⟩
  · have hget : (signedHammersleyStep k z pos pol)[pos.val]'(by simp) = w[i.val] := by simp [h, pos]
    rw [getElem_signedHammersleyStep_pos] at hget
    have htake := congrArg (List.take i.val) h
    rw [show i.val = pos.val from rfl, take_signedHammersleyStep] at htake
    have hdrop := congrArg (List.drop (i.val + 1)) h
    rw [show i.val + 1 = pos.val + 1 from rfl, drop_succ_signedHammersleyStep] at hdrop
    exact ⟨hget.symm, htake, hdrop⟩
  · rw [signedHammersleyStep_apply, show pos.val = i.val from rfl, htake, hdrop, ← hwi,
      List.append_assoc, List.singleton_append, ← eq_take_cons_drop w i.isLt]

private theorem preimage_fiber_sum_eq {k : ℕ} (hk : 1 ≤ k) {w : List (SignedLetter k)}
    (hw2 : 2 ≤ w.length) (i : Fin w.length) :
    (∑ c : SignedHammersleyStepChoice (w.length - 1),
      if c.1.val = i.val then
        ∑ f : Fin (w.length - 1) → SignedLetter k,
          if signedHammersleyStep k (List.ofFn f) (c.1.cast (by simp)) c.2 = w
          then signedHammersleySeries k (List.ofFn f) else 0
      else 0) =
      if (w[i]).1 = Fin.last k then
        ((decFirstPreimages k (!(w[i]).2) (w.drop (i.val + 1))).map fun v ↦
          signedHammersleySeries k (w.take i.val ++ v)).sum
      else 0 := by
  have him : i.val < (w.length - 1) + 1 := by omega
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨i.val, him⟩
    (fun pos _ hne ↦ by simp [Fin.val_ne_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have hcast (f : Fin (w.length - 1) → SignedLetter k) :
      (⟨i.val, him⟩ : Fin ((w.length - 1) + 1)).cast (by simp) =
        (⟨i.val, by simp; omega⟩ : Fin ((List.ofFn f).length + 1)) := by ext; rfl
  by_cases hlast : (w[i]).1 = Fin.last k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
    set pol := (w[i]).2
    rw [Fintype.sum_eq_single pol fun b hb ↦ by
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      rw [hcast, ite_eq_right_iff]; intro hstep
      have hwi := ((signedHammersleyStep_eq_iff List.length_ofFn i b).mp hstep).1
      exact absurd (by simpa [pol] using (congrArg Prod.snd hwi).symm) hb]
    have hwi_top : w[i.val] = topLetter k pol := Prod.ext (by simpa using hlast) rfl
    have hrew (f : Fin (w.length - 1) → SignedLetter k) :
        (signedHammersleyStep k (List.ofFn f)
          ((⟨i.val, him⟩ : Fin ((w.length - 1) + 1)).cast (by simp)) pol = w) ↔
          ((List.ofFn f).take i.val = w.take i.val ∧
            decFirstOfPol k (!pol) ((List.ofFn f).drop i.val) = w.drop (i.val + 1)) := by
      rw [hcast, signedHammersleyStep_eq_iff List.length_ofFn i pol]; simp [hwi_top]
    simp only [hrew, ← Finset.sum_filter]
    set L := decFirstPreimages k (!pol) (w.drop (i.val + 1))
    rw [sum_map_eq_sum_toFinset (nodup_decFirstPreimages k (!pol) (w.drop (i.val + 1)))]; symm
    have hulen : (w.take i.val).length = i.val := List.length_take_of_le (Nat.le_of_lt i.isLt)
    have hcat_len {v : List (SignedLetter k)} (hv : v ∈ L.toFinset) :
        (w.take i.val ++ v).length = w.length - 1 := by
      have hvlen := length_of_mem_decFirstPreimages (List.mem_toFinset.mp hv)
      rw [List.length_append, hulen, hvlen, List.length_drop]; omega
    let toFn (v : List (SignedLetter k)) (hv : v ∈ L.toFinset) :
        Fin (w.length - 1) → SignedLetter k :=
      fun t ↦ (w.take i.val ++ v)[t.val]'(by rw [hcat_len hv]; exact t.isLt)
    have hofFn {v : List (SignedLetter k)} (hv : v ∈ L.toFinset) :
        List.ofFn (toFn v hv) = w.take i.val ++ v :=
      List.ext_getElem (by simp [hcat_len hv]) fun t _ _ ↦ by simp [toFn]
    refine Finset.sum_bij (fun v hv ↦ toFn v hv) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_)
      (fun f hf ↦ ?_) (fun v hv ↦ by rw [hofFn hv])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hofFn hv]
      rw [List.take_left' hulen, List.drop_left' hulen]
      exact ⟨rfl, decFirstOfPol_eq_of_mem_decFirstPreimages (List.mem_toFinset.mp hv)⟩
    · exact List.append_cancel_left (by rw [← hofFn hv₁, ← hofFn hv₂, hEq])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hvmem : (List.ofFn f).drop i.val ∈ L.toFinset := by
        rw [List.mem_toFinset]; exact (mem_decFirstPreimages_iff hk (!pol) _ _).mpr hf.2
      exact ⟨(List.ofFn f).drop i.val, hvmem,
        List.ofFn_injective (by rw [hofFn hvmem, ← hf.1, List.take_append_drop])⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun f _ ↦ ?_
    rw [hcast, ite_eq_right_iff]; intro hstep
    have hwi := ((signedHammersleyStep_eq_iff List.length_ofFn i b).mp hstep).1
    exact absurd (by simpa using congrArg Prod.fst hwi) hlast

private theorem multiplicityByPred_ne_nil_eq_series {k : ℕ} (hk : 1 ≤ k)
    (w : List (SignedLetter k)) :
    multiplicityByPred k (fun z ↦ !z.isEmpty) w = signedHammersleySeries k w := by
  suffices ∀ n (z : List (SignedLetter k)), z.length = n →
      multiplicityByPred k (fun u ↦ !u.isEmpty) z = signedHammersleySeries k z from
    this w.length w rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hlen; rw [multiplicityByPred_eq_ite, Bool.not_not]
    by_cases hnil : z = []
    · subst hnil; simp
    · have hne : z.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
      rw [hne, ite_eq_right_iff.mpr Bool.noConfusion]
      by_cases htop : z = [topPos k] ∨ z = [topNeg k]
      · rcases htop with rfl | rfl <;> simp
      · simp only [htop, ↓reduceIte]
        by_cases hz1 : z.length = 1
        · rcases List.length_eq_one_iff.mp hz1 with ⟨a, rfl⟩
          have ha_not_last : a.1 ≠ Fin.last k := by
            intro ha1; apply htop; rcases a with ⟨j, _ | _⟩ <;>
              [exact Or.inl (congrArg List.singleton (Prod.ext ha1 rfl));
               exact Or.inr (congrArg List.singleton (Prod.ext ha1 rfl))]
          have hnot_in : ¬ InSignedHammersleyProcess k [a] := by
            intro hp; generalize hEq : ([a] : List (SignedLetter k)) = u at hp
            cases hp with
            | single pol => apply htop; injection hEq with ha; subst ha; cases pol <;> simp
            | step hw' _ _ =>
              have h1 := List.length_pos_iff.mpr hw'.ne_nil
              have h2 := congrArg List.length hEq
              rw [length_signedHammersleyStep] at h2; dsimp at h2; omega
          have hser0 : signedHammersleySeries k [a] = 0 := by
            have := (signedHammersleySeries_pos_iff_inSignedHammersleyProcess k [a]).not.mpr hnot_in
            omega
          simp [List.finRange_succ, ha_not_last, hser0]
        · have hz2 : 2 ≤ z.length := by have := List.length_pos_iff.mpr hnil; omega
          have hfib (i : Fin z.length) :
              (if (z[i]).1 = Fin.last k then
                ((decFirstPreimages k (!(z[i]).2) (z.drop (i.val + 1))).map fun v ↦
                  multiplicityByPred k (fun u ↦ !u.isEmpty) (z.take i.val ++ v)).sum
              else 0) =
              ∑ c : SignedHammersleyStepChoice (z.length - 1),
                if c.1.val = i.val then
                  ∑ f : Fin (z.length - 1) → SignedLetter k,
                    if signedHammersleyStep k (List.ofFn f) (c.1.cast (by simp)) c.2 = z
                    then signedHammersleySeries k (List.ofFn f) else 0
                else 0 := by
            refine Eq.trans ?_ (preimage_fiber_sum_eq hk hz2 i).symm; split_ifs
            · refine congrArg List.sum (List.map_congr_left fun v hv ↦ ?_)
              have hvlen := length_of_mem_decFirstPreimages hv
              exact ih (z.take i.val ++ v).length
                (by simp [List.length_take, List.length_drop, hvlen, ← hlen]; omega) _ rfl
            · rfl
          rw [sum_map_finRange, signedHammersleySeries_eq_sum_preimages k hz2, Finset.sum_comm]
          simp only [hfib]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hc : c.1.val < z.length := by have := c.1.isLt; omega
          rw [Finset.sum_eq_single ⟨c.1.val, hc⟩
            (fun i _ hne ↦ by simp [show c.1.val ≠ i.val from fun h ↦ hne (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp

/-- Algorithm `multiplicity` computes the formal power series $F_k$ for all $k \ge 1$. -/
theorem multiplicity_eq_signedHammersleySeries {k : ℕ} (hk : 1 ≤ k)
    (w : List (SignedLetter k)) : multiplicity k w = signedHammersleySeries k w := by
  suffices ∀ n (z : List (SignedLetter k)), z.length = n →
      multiplicity k z = signedHammersleySeries k z from this w.length w rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hlen
    by_cases hmem : z ∉ signedHammersleyLanguage k
    · rw [multiplicity_of_not_mem hmem]
      rw [mem_signedHammersleyLanguage_iff_series_pos] at hmem; omega
    · push Not at hmem
      have hne : z.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr ((mem_signedHammersleyLanguage_iff k z).mp hmem).ne_nil
      rw [← multiplicityByPred_ne_nil_eq_series hk z, multiplicity_eq_ite,
        multiplicityByPred_eq_ite, Bool.not_not, hne]
      simp only [hmem, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases htop : z = [topPos k] ∨ z = [topNeg k]
      · simp [htop]
      · simp only [htop, ↓reduceIte]
        refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_); split_ifs
        · refine congrArg List.sum (List.map_congr_left fun v hv ↦ ?_)
          have hvlen := length_of_mem_decFirstPreimages hv
          exact (ih (z.take i.val ++ v).length
            (by simp [List.length_take, List.length_drop, hvlen, ← hlen]; omega) _ rfl).trans
            (multiplicityByPred_ne_nil_eq_series hk _).symm
        · rfl

/-- Executable weak-dominance `Multiplicity` computes $F_k(w)$ for all $k \ge 1$. -/
theorem multiplicityWeakDom_eq_signedHammersleySeries {k : ℕ} (hk : 1 ≤ k)
    (w : List (SignedLetter k)) : multiplicityWeakDom k w = signedHammersleySeries k w :=
  (multiplicityWeakDom_eq_multiplicity k w).trans (multiplicity_eq_signedHammersleySeries hk w)

/-! ### Literal published pseudocode and concrete errata counterexamples -/

/-- Boolean test recording whether the literal published pseudocode loop on `w` attempts to form an
out-of-alphabet letter $(k + 1)^-$ or $(k + 1)^+ \notin \Gamma_k$. -/
def figure3ProducesOutOfAlphabet (k : ℕ) (w : List (SignedLetter k)) : Bool :=
  !decide (w = [topPos k] ∨ w = [topNeg k]) &&
    (List.finRange w.length).any fun i ↦
      ([false, true] : List Bool).any fun pol ↦
        let opp := !pol
        decide (w[i] = topLetter k pol) && (w.drop (i.val + 1)).any (fun a ↦ a.2 == opp) &&
          let r := i.val + 1 + firstPosPolIdx k opp (w.drop (i.val + 1))
          if hr : r < w.length then decide ((w[r]).1 = Fin.last k) else false
theorem figure3ProducesOutOfAlphabet_def (k : ℕ) : figure3ProducesOutOfAlphabet k = fun w ↦
    !decide (w = [topPos k] ∨ w = [topNeg k]) &&
      (List.finRange w.length).any fun i ↦
        ([false, true] : List Bool).any fun pol ↦
          let opp := !pol
          decide (w[i] = topLetter k pol) && (w.drop (i.val + 1)).any (fun a ↦ a.2 == opp) &&
            let r := i.val + 1 + firstPosPolIdx k opp (w.drop (i.val + 1))
            if hr : r < w.length then decide ((w[r]).1 = Fin.last k) else false := by rfl
@[grind =] theorem figure3ProducesOutOfAlphabet_apply (k : ℕ) (w : List (SignedLetter k)) :
    figure3ProducesOutOfAlphabet k w =
      (!decide (w = [topPos k] ∨ w = [topNeg k]) &&
        (List.finRange w.length).any fun i ↦
          ([false, true] : List Bool).any fun pol ↦
            let opp := !pol
            decide (w[i] = topLetter k pol) && (w.drop (i.val + 1)).any (fun a ↦ a.2 == opp) &&
              let r := i.val + 1 + firstPosPolIdx k opp (w.drop (i.val + 1))
              if hr : r < w.length then decide ((w[r]).1 = Fin.last k) else false) := by rfl

private def fig3GuardA (k : ℕ) (w : List (SignedLetter k)) (r : ℕ) (opp : Bool) : Bool :=
  if r = w.length then true
  else if hlt : r < w.length then decide (w[r] ≠ topLetter k opp) else false

private def literalFigure3BranchPol (k : ℕ) (w : List (SignedLetter k)) (i : Fin w.length)
    (pol : Bool) : List (List (SignedLetter k)) :=
  let opp := !pol
  if w[i] = topLetter k pol ∧ (w.drop (i.val + 1)).any (fun a ↦ a.2 == opp) then
    let r := i.val + 1 + firstPosPolIdx k opp (w.drop (i.val + 1))
    (if hk : fig3GuardA k w r opp = true ∧ 1 ≤ k then
      ((List.finRange w.length).filter fun j : Fin w.length ↦
        decide (j.val < r ∧ j.val ≠ i.val ∧ w[j] = (0, opp))).map fun j ↦
          w.set j.val (⟨1, by omega⟩, opp)
    else []) ++
    (if hr : r < w.length then
      if hlt : (w[r]).1.val < k then [w.set r (⟨(w[r]).1.val + 1, by omega⟩, opp)] else []
    else [])
  else []

/-- One-step candidate words over $\Gamma_k$ generated at index `i` by the literal published
pseudocode. -/
def literalFigure3Candidates (k : ℕ) (w : List (SignedLetter k)) (i : Fin w.length) :
    List (List (SignedLetter k)) :=
  ((literalFigure3BranchPol k w i false ++ literalFigure3BranchPol k w i true) ++
    if w[i] = topPos k ∨ w[i] = topNeg k then [w] else []).map fun u ↦ u.eraseIdx i.val

theorem length_of_mem_literalFigure3Candidates {k : ℕ} {w : List (SignedLetter k)}
    {i : Fin w.length} {z : List (SignedLetter k)}
    (hz : z ∈ literalFigure3Candidates k w i) : z.length = w.length - 1 := by
  simp only [literalFigure3Candidates, List.mem_map] at hz
  rcases hz with ⟨u, hu, rfl⟩
  suffices hulen : u.length = w.length by
    rw [List.length_eraseIdx_of_lt (by rw [hulen]; exact i.isLt), hulen]
  have hpol (pol : Bool) {x : List (SignedLetter k)}
      (hx : x ∈ literalFigure3BranchPol k w i pol) : x.length = w.length := by
    unfold literalFigure3BranchPol at hx; dsimp only at hx
    by_cases houter : w[i] = topLetter k pol ∧ (w.drop (i.val + 1)).any (fun a ↦ a.2 == !pol)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd houter h] at hx
      rcases List.mem_append.mp hx with hxA | hxB
      · split_ifs at hxA
        · rcases List.mem_map.mp hxA with ⟨_, _, rfl⟩; exact List.length_set
        · simp at hxA
      · split_ifs at hxB <;> simp only [List.mem_singleton, List.not_mem_nil] at hxB
        subst hxB; exact List.length_set
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h houter] at hx; simp at hx
  rcases List.mem_append.mp hu with huAB | huC
  · rcases List.mem_append.mp huAB with huF | huT <;> [exact hpol false huF; exact hpol true huT]
  · split_ifs at huC <;> [simp only [List.mem_singleton] at huC; simp at huC]; subst huC; rfl

private def literalFigure3Aux (k : ℕ) (inLang : List (SignedLetter k) → Bool) :
    ℕ → List (SignedLetter k) → ℕ
  | 0, _ => 0
  | fuel + 1, w =>
    if !inLang w then 0
    else if w = [topPos k] ∨ w = [topNeg k] then 1
    else ((List.finRange w.length).map fun i ↦
      ((literalFigure3Candidates k w i).map fun z ↦ literalFigure3Aux k inLang fuel z).sum).sum

private theorem literalFigure3Aux_eq_of_lt (k : ℕ) (inLang : List (SignedLetter k) → Bool) :
    ∀ {f₁ f₂ : ℕ} {w : List (SignedLetter k)}, w.length < f₁ → w.length < f₂ →
      literalFigure3Aux k inLang f₁ w = literalFigure3Aux k inLang f₂ w
  | 0, _, _, h₁, _ => by omega
  | _, 0, _, _, h₂ => by omega
  | f₁ + 1, f₂ + 1, w, h₁, h₂ => by
    simp only [literalFigure3Aux]; split_ifs
    · rfl
    · rfl
    · refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
      refine congrArg List.sum (List.map_congr_left fun z hz ↦ ?_)
      have hi := i.isLt; have hzlen := length_of_mem_literalFigure3Candidates hz
      refine literalFigure3Aux_eq_of_lt k inLang ?_ ?_ <;> omega

/-- Faithful transcription of the literal published multiplicity pseudocode over $\Gamma_k$. -/
def literalFigure3Multiplicity (k : ℕ) (inLang : List (SignedLetter k) → Bool)
    (w : List (SignedLetter k)) : ℕ := literalFigure3Aux k inLang (w.length + 1) w

/-- Unfolding equation for `literalFigure3Multiplicity`. -/
theorem literalFigure3Multiplicity_eq_ite (k : ℕ) (inLang : List (SignedLetter k) → Bool)
    (w : List (SignedLetter k)) :
    literalFigure3Multiplicity k inLang w =
      if !inLang w then 0
      else if w = [topPos k] ∨ w = [topNeg k] then 1
      else ((List.finRange w.length).map fun i ↦
        ((literalFigure3Candidates k w i).map fun z ↦
          literalFigure3Multiplicity k inLang z).sum).sum := by
  conv_lhs => rw [literalFigure3Multiplicity, literalFigure3Aux]
  split_ifs
  · rfl
  · rfl
  · refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun z hz ↦ ?_)
    have hi := i.isLt; have hzlen := length_of_mem_literalFigure3Candidates hz
    rw [literalFigure3Multiplicity]; refine literalFigure3Aux_eq_of_lt k inLang ?_ ?_ <;> omega

private theorem decide_series_pos_eq_ne_nil_mult {k : ℕ} (hk : 1 ≤ k) :
    (fun z : List (SignedLetter k) ↦ decide (0 < signedHammersleySeries k z)) =
      fun z ↦ decide (0 < multiplicityByPred k (fun u ↦ !u.isEmpty) z) := by
  funext z; rw [multiplicityByPred_ne_nil_eq_series hk z]

/-- Counterexample for $k = 1$ ($w = 1^+ 0^- 1^-$) showing that the misplaced guard $w_r \neq k^-$
skips valid $0^- \mapsto 1^-$ preimages while attempting to form the out-of-alphabet letter
$2^- \notin \Gamma_1$, returning $1 \neq 3 = F_1(w)$. -/
theorem figure3_misplaced_guard_counterexample_k1 :
    let w : List (SignedLetter 1) := [topPos 1, negLetter 1 0, topNeg 1]
    w ∈ signedHammersleyLanguage 1 ∧ signedHammersleySeries 1 w = 3 ∧ multiplicity 1 w = 3 ∧
      figure3ProducesOutOfAlphabet 1 w = true ∧
      literalFigure3Multiplicity 1 (fun z ↦ decide (0 < signedHammersleySeries 1 z)) w = 1 ∧
      literalFigure3Multiplicity 1 (fun z ↦ decide (0 < signedHammersleySeries 1 z)) w ≠
        signedHammersleySeries 1 w := by
  dsimp only; have hk : 1 ≤ 1 := le_rfl
  rw [mem_signedHammersleyLanguage_iff_series_pos, multiplicity_eq_signedHammersleySeries hk,
    ← multiplicityByPred_ne_nil_eq_series hk, decide_series_pos_eq_ne_nil_mult hk]
  decide

/-- Counterexample for $k = 2$ ($w = 2^- 2^+ 1^-$) showing that the unguarded deletion branch
overcounts by erasing $2^-$ despite a nonzero opposite-polarity letter $2^+$ to its right,
returning $3 \neq 2 = F_2(w)$. -/
theorem figure3_unguarded_erase_counterexample_k2 :
    let w : List (SignedLetter 2) := [topNeg 2, topPos 2, negLetter 2 ⟨1, by decide⟩]
    w ∈ signedHammersleyLanguage 2 ∧ signedHammersleySeries 2 w = 2 ∧ multiplicity 2 w = 2 ∧
      literalFigure3Multiplicity 2 (fun z ↦ decide (0 < signedHammersleySeries 2 z)) w = 3 ∧
      literalFigure3Multiplicity 2 (fun z ↦ decide (0 < signedHammersleySeries 2 z)) w ≠
        signedHammersleySeries 2 w := by
  dsimp only; have hk : 1 ≤ 2 := by decide
  rw [mem_signedHammersleyLanguage_iff_series_pos, multiplicity_eq_signedHammersleySeries hk,
    ← multiplicityByPred_ne_nil_eq_series hk, decide_series_pos_eq_ne_nil_mult hk]
  decide

/-- Counterexample for $k = 1$ ($w = 1^+ 1^+ 0^- 1^+ 0^-$) showing that starting the zero-increment
loop at the left end of the word spuriously increments $0^-$ to the left of $1^+$ into the
non-preimage word $1^+ 1^+ 1^- 0^- \in L(H_1^{\mathrm{sign}})$, returning $70 \neq 38 = F_1(w)$. -/
theorem figure3_left_zero_loop_counterexample_k1 :
    let w : List (SignedLetter 1) := [topPos 1, topPos 1, negLetter 1 0, topPos 1, negLetter 1 0]
    let zLeft : List (SignedLetter 1) := [topPos 1, topPos 1, topNeg 1, negLetter 1 0]
    w ∈ signedHammersleyLanguage 1 ∧ signedHammersleySeries 1 w = 38 ∧ multiplicity 1 w = 38 ∧
      (zLeft ∈ literalFigure3Candidates 1 w ⟨3, by decide⟩ ∧ zLeft ∈ signedHammersleyLanguage 1 ∧
        ∀ (pos : Fin 5) (pol : Bool), signedHammersleyStep 1 zLeft pos pol ≠ w) ∧
      literalFigure3Multiplicity 1 (fun z ↦ decide (0 < signedHammersleySeries 1 z)) w = 70 ∧
      literalFigure3Multiplicity 1 (fun z ↦ decide (0 < signedHammersleySeries 1 z)) w ≠
        signedHammersleySeries 1 w := by
  dsimp only; have hk : 1 ≤ 1 := le_rfl
  have hnot_step : ∀ (pos : Fin 5) (pol : Bool),
      signedHammersleyStep 1 [topPos 1, topPos 1, topNeg 1, negLetter 1 0] pos pol ≠
        [topPos 1, topPos 1, negLetter 1 0, topPos 1, negLetter 1 0] := by
    rintro ⟨_ | _ | _ | _ | _ | _, _⟩ (_ | _) <;> simp [signedHammersleyStep_apply]
  rw [mem_signedHammersleyLanguage_iff_series_pos, mem_signedHammersleyLanguage_iff_series_pos,
    multiplicity_eq_signedHammersleySeries hk, ← multiplicityByPred_ne_nil_eq_series hk,
    ← multiplicityByPred_ne_nil_eq_series hk, decide_series_pos_eq_ne_nil_mult hk]
  exact ⟨by decide, by decide, by decide, ⟨by decide, by decide, hnot_step⟩, by decide, by decide⟩

end Papers.arxiv_2405_14275
