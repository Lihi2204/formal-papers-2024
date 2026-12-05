module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16401.BianeForward

/-!
# Inverse Map of Biane's Bijection and Right-Inverse Property

This module constructs the sequential state machine `bianeRun` inverting Biane's forward map
`toWeightedMotzkinPath : Perm (Fin n) → WeightedMotzkinPath n`, proves its loop invariant
`bianeRun_inv`, defines `ofWeightedMotzkinPath : WeightedMotzkinPath n → Perm (Fin n)`, and
establishes the right-inverse identity `toWeightedMotzkinPath (ofWeightedMotzkinPath μ) = μ`.

## Main declarations

* `BianeState`, `bianeStepRun`, `bianeRun`, `BianeInv`, `bianeRun_inv`: sequential reconstruction
  state maintaining open excedance positions, open deficiency values, and assigned pairs, together
  with its inductive invariants.
* `ofWeightedMotzkinPath`: explicit inverse mapping `WeightedMotzkinPath n → Perm (Fin n)`.
* `toWeightedMotzkinPath_ofWeightedMotzkinPath`: right-inverse identity
  `toWeightedMotzkinPath (ofWeightedMotzkinPath μ) = μ`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex`
  (`arXiv:2406.16401v1`, Section 1):
  - Theorem 1.1, lines 175–182: inverse construction
    for $\Psi : \mathfrak{S}_n \to \mathcal{W}_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16401

open Combinatorics
open Equiv (Perm)

/-! ### Sequential state machine and loop invariants -/

section BianeInverseState

@[expose] public section
/-- Sequential state used by `bianeRun` to reconstruct a permutation from a weighted Motzkin path.
-/
structure BianeState (n : ℕ) where
  /-- Active open domain positions `< k` whose image `σ j` is `≥ k`, sorted by `σ j`. -/
  openPos : List (Fin n)
  /-- Active open target values `< k` whose preimage `σ⁻¹ v` is `≥ k`. -/
  openVal : Finset (Fin n)
  /-- Partial assignment of closed permutation entries determined before step `k`. -/
  assigned : Fin n → Option (Fin n)
end

/-- Insert `a` at index `idx` into `l`. -/
def listInsertAt {α : Type*} (l : List α) (idx : ℕ) (a : α) : List α :=
  l.take idx ++ a :: l.drop idx

theorem listInsertAt_def {α : Type*} (l : List α) (idx : ℕ) (a : α) :
    listInsertAt l idx a = l.take idx ++ a :: l.drop idx := by rfl

lemma length_listInsertAt {α : Type*} (l : List α) (idx : ℕ) (a : α)
    (hidx : idx ≤ l.length) : (listInsertAt l idx a).length = l.length + 1 := by
  simp only [listInsertAt, List.length_append, List.length_take, List.length_cons,
    List.length_drop]
  omega

lemma mem_listInsertAt {α : Type*} {l : List α} {idx : ℕ} {a x : α} :
    x ∈ listInsertAt l idx a ↔ x = a ∨ x ∈ l := by
  have htd : l = l.take idx ++ l.drop idx := (List.take_append_drop idx l).symm
  simp only [listInsertAt, List.mem_append, List.mem_cons]
  conv_rhs => rw [htd]
  simp only [List.mem_append]
  tauto

lemma nodup_listInsertAt {α : Type*} {l : List α} {idx : ℕ} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (listInsertAt l idx a).Nodup := by
  have htd : (l.take idx ++ l.drop idx).Nodup := by rwa [List.take_append_drop]
  rw [List.nodup_append] at htd
  rw [listInsertAt, List.nodup_append, List.nodup_cons]
  refine ⟨htd.1, ⟨fun hmem ↦ ha (List.mem_of_mem_drop hmem), htd.2.1⟩, fun x hx y hy ↦ ?_⟩
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy'
  · rintro rfl; exact ha (List.mem_of_mem_take hx)
  · exact htd.2.2 x hx y hy'

/-- The `r`-th smallest element of `S` (with fallback `dflt`). -/
def nthVal {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (dflt : Fin n) : Fin n :=
  (S.sort (· ≤ ·)).getD r dflt

theorem nthVal_def {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (dflt : Fin n) :
    nthVal S r dflt = (S.sort (· ≤ ·)).getD r dflt := by rfl

lemma nthVal_eq_getElem {n : ℕ} {S : Finset (Fin n)} {r : ℕ} {dflt : Fin n}
    (hr : r < (S.sort (· ≤ ·)).length) : nthVal S r dflt = (S.sort (· ≤ ·))[r] := by
  simp [nthVal, List.getD, List.getElem?_eq_getElem hr]

lemma nthVal_mem {n : ℕ} {S : Finset (Fin n)} {r : ℕ} {dflt : Fin n}
    (hr : r < S.card) : nthVal S r dflt ∈ S := by
  have hr' : r < (S.sort (· ≤ ·)).length := by simpa [Finset.length_sort] using hr
  rw [nthVal_eq_getElem hr', ← Finset.mem_sort (r := (· ≤ ·))]
  exact List.getElem_mem hr'

lemma card_filter_lt_nthVal {n : ℕ} {S : Finset (Fin n)} {r : ℕ} {dflt : Fin n}
    (hr : r < S.card) : (S.filter fun v ↦ v < nthVal S r dflt).card = r := by
  set L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := Finset.length_sort _
  have hr' : r < L.length := hlen ▸ hr
  have hv : nthVal S r dflt = L[r] := nthVal_eq_getElem hr'
  have hnodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have heq : S.filter (fun v ↦ v < nthVal S r dflt) = (L.take r).toFinset := by
    ext v
    rw [hv, Finset.mem_filter, ← Finset.mem_sort (r := (· ≤ ·)), List.mem_toFinset]
    constructor
    · rintro ⟨hvL, hlt⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvL
      refine List.mem_take_iff_getElem.mpr ⟨k, ?_, rfl⟩
      have hkr : k < r := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hrk
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (List.Pairwise.rel_get_of_lt hsorted hrk)
      exact Nat.lt_min.mpr ⟨hkr, hk⟩
    · intro hvtake
      obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hvtake
      have hkr : k < r := (Nat.lt_min.mp hk).1
      have hkl : k < L.length := (Nat.lt_min.mp hk).2
      exact ⟨List.getElem_mem hkl, List.Pairwise.rel_get_of_lt hsorted hkr⟩
  rw [heq, List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist r L)),
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hr')]

/-- Single transition step of `bianeRun` at index `i` with step `s` and label `r`. -/
def bianeStepRun {n : ℕ} (i : Fin n) (s : ColoredMotzkinStep) (r : ℕ)
    (st : BianeState n) : BianeState n :=
  match s with
  | .up =>
    { openPos := listInsertAt st.openPos (st.openPos.length - r) i
      openVal := insert i st.openVal
      assigned := st.assigned }
  | .down =>
    let jStar := st.openPos.headD i
    let vStar := nthVal st.openVal r i
    { openPos := st.openPos.tail
      openVal := st.openVal.erase vStar
      assigned := Function.update (Function.update st.assigned jStar (some i)) i (some vStar) }
  | .horiz1 =>
    let jStar := st.openPos.headD i
    let pos' := st.openPos.tail
    { openPos := listInsertAt pos' (pos'.length - r) i
      openVal := st.openVal
      assigned := Function.update st.assigned jStar (some i) }
  | .horiz2 =>
    let vStar := nthVal st.openVal r i
    { openPos := st.openPos
      openVal := insert i (st.openVal.erase vStar)
      assigned := Function.update st.assigned i (some vStar) }
  | .horiz3 =>
    { openPos := st.openPos
      openVal := st.openVal
      assigned := Function.update st.assigned i (some i) }

@[simp] theorem bianeStepRun_up {n : ℕ} (i : Fin n) (r : ℕ) (st : BianeState n) :
    bianeStepRun i .up r st =
      { openPos := listInsertAt st.openPos (st.openPos.length - r) i
        openVal := insert i st.openVal
        assigned := st.assigned } := by rfl

@[simp] theorem bianeStepRun_down {n : ℕ} (i : Fin n) (r : ℕ) (st : BianeState n) :
    bianeStepRun i .down r st =
      { openPos := st.openPos.tail
        openVal := st.openVal.erase (nthVal st.openVal r i)
        assigned := Function.update
          (Function.update st.assigned (st.openPos.headD i) (some i))
          i (some (nthVal st.openVal r i)) } := by rfl

@[simp] theorem bianeStepRun_horiz1 {n : ℕ} (i : Fin n) (r : ℕ) (st : BianeState n) :
    bianeStepRun i .horiz1 r st =
      { openPos := listInsertAt st.openPos.tail (st.openPos.tail.length - r) i
        openVal := st.openVal
        assigned := Function.update st.assigned (st.openPos.headD i) (some i) } := by rfl

@[simp] theorem bianeStepRun_horiz2 {n : ℕ} (i : Fin n) (r : ℕ) (st : BianeState n) :
    bianeStepRun i .horiz2 r st =
      { openPos := st.openPos
        openVal := insert i (st.openVal.erase (nthVal st.openVal r i))
        assigned := Function.update st.assigned i (some (nthVal st.openVal r i)) } := by rfl

@[simp] theorem bianeStepRun_horiz3 {n : ℕ} (i : Fin n) (r : ℕ) (st : BianeState n) :
    bianeStepRun i .horiz3 r st =
      { openPos := st.openPos
        openVal := st.openVal
        assigned := Function.update st.assigned i (some i) } := by rfl

/-- Prefix run of the inverse Biane automaton through the first `k` steps of `μ`. -/
def bianeRun {n : ℕ} (μ : WeightedMotzkinPath n) : (k : ℕ) → k ≤ n → BianeState n
  | 0, _ => ⟨[], ∅, fun _ ↦ none⟩
  | k + 1, hk =>
    let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    bianeStepRun i (μ.step i) (μ.label i).val (bianeRun μ k (Nat.le_of_succ_le hk))

@[simp] theorem bianeRun_zero {n : ℕ} (μ : WeightedMotzkinPath n) (hk : 0 ≤ n) :
    bianeRun μ 0 hk = ⟨[], ∅, fun _ ↦ none⟩ := by rfl

theorem bianeRun_succ {n : ℕ} (μ : WeightedMotzkinPath n) (k : ℕ) (hk : k + 1 ≤ n) :
    bianeRun μ (k + 1) hk =
      let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      bianeStepRun i (μ.step i) (μ.label i).val (bianeRun μ k (Nat.le_of_succ_le hk)) := by rfl

/-- Inductive invariants maintained by `bianeRun μ k hk`. -/
structure BianeInv {n : ℕ} (μ : WeightedMotzkinPath n) (k : ℕ) (hk : k ≤ n)
    (st : BianeState n) : Prop where
  pos_len : st.openPos.length = μ.height ⟨k, Nat.lt_succ_of_le hk⟩
  val_card : st.openVal.card = μ.height ⟨k, Nat.lt_succ_of_le hk⟩
  pos_nodup : st.openPos.Nodup
  pos_lt : ∀ j ∈ st.openPos, j.val < k
  val_lt : ∀ v ∈ st.openVal, v.val < k
  assigned_isSome : ∀ j : Fin n, (st.assigned j).isSome ↔ j.val < k ∧ j ∉ st.openPos
  assigned_val_range : ∀ v : Fin n,
    (∃ j : Fin n, st.assigned j = some v) ↔ v.val < k ∧ v ∉ st.openVal
  assigned_inj : ∀ j₁ j₂ v : Fin n,
    st.assigned j₁ = some v → st.assigned j₂ = some v → j₁ = j₂

lemma bianeRun_inv {n : ℕ} (μ : WeightedMotzkinPath n) (k : ℕ) (hk : k ≤ n) :
    BianeInv μ k hk (bianeRun μ k hk) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [bianeRun] using μ.height_zero.symm
    · simpa [bianeRun] using μ.height_zero.symm
    · intro j hj; simp [bianeRun] at hj
    · intro v hv; simp [bianeRun] at hv
    · intro j; simp [bianeRun]
    · intro v; simp [bianeRun]
    · intro j₁ j₂ v h₁; simp [bianeRun] at h₁
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hlt : k < n := Nat.lt_of_succ_le hk
    let i : Fin n := ⟨k, hlt⟩
    have hinv := ih hk'
    have hstep := μ.height_step i
    have hlbl := (μ.label i).isLt
    change (μ.step i).nextHeight? (μ.height ⟨k, Nat.lt_succ_of_le hk'⟩) =
      some (μ.height ⟨k + 1, Nat.lt_succ_of_le hk⟩) at hstep
    have hi_not_pos : i ∉ (bianeRun μ k hk').openPos :=
      fun hmem ↦ Nat.lt_irrefl k (hinv.pos_lt i hmem)
    have hi_not_val : i ∉ (bianeRun μ k hk').openVal :=
      fun hmem ↦ Nat.lt_irrefl k (hinv.val_lt i hmem)
    have hi_none : (bianeRun μ k hk').assigned i = none := by
      rw [← Option.not_isSome_iff_eq_none, hinv.assigned_isSome]
      exact fun h ↦ Nat.lt_irrefl k h.1
    cases hs : μ.step i
    · have hlbl' : (μ.label i).val <
          ColoredMotzkinStep.labelBound (μ.height i.castSucc) .up := by
        rw [← hs]; exact hlbl
      rw [hs, ColoredMotzkinStep.nextHeight?_up, Option.some.injEq] at hstep
      rw [ColoredMotzkinStep.labelBound_up] at hlbl'
      have heqh : μ.height i.castSucc = μ.height ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
      have hr_le : (μ.label i).val ≤ (bianeRun μ k hk').openPos.length := by
        rw [hinv.pos_len, ← heqh]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs]
        rw [length_listInsertAt _ _ _ (Nat.sub_le _ _), hinv.pos_len, ← hstep]
      · simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs]
        rw [Finset.card_insert_of_notMem hi_not_val, hinv.val_card, ← hstep]
      · simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs]
        exact nodup_listInsertAt hinv.pos_nodup hi_not_pos
      · intro j hj
        simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs,
          mem_listInsertAt] at hj
        rcases hj with rfl | hj
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hinv.pos_lt j hj)
      · intro v hv
        simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs,
          Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hinv.val_lt v hv)
      · intro j
        simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs,
          mem_listInsertAt, not_or]
        rw [hinv.assigned_isSome]
        constructor
        · rintro ⟨hjk, hjpos⟩
          exact ⟨Nat.lt_succ_of_lt hjk, fun hji ↦ hjk.ne (congrArg Fin.val hji), hjpos⟩
        · rintro ⟨hjk1, hji, hjpos⟩
          refine ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1) fun hval ↦ hji (Fin.ext hval), hjpos⟩
      · intro v
        simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs,
          Finset.mem_insert, not_or]
        rw [hinv.assigned_val_range]
        constructor
        · rintro ⟨hvk, hvval⟩
          exact ⟨Nat.lt_succ_of_lt hvk, fun hvi ↦ hvk.ne (congrArg Fin.val hvi), hvval⟩
        · rintro ⟨hvk1, hvi, hvval⟩
          refine ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) fun hval ↦ hvi (Fin.ext hval), hvval⟩
      · intro j₁ j₂ v h₁ h₂
        simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .up from hs] at h₁ h₂
        exact hinv.assigned_inj j₁ j₂ v h₁ h₂
    · have hlbl' : (μ.label i).val <
          ColoredMotzkinStep.labelBound (μ.height i.castSucc) .down := by
        rw [← hs]; exact hlbl
      have hs' : μ.step ⟨k, hlt⟩ = .down := hs
      cases hy : μ.height ⟨k, Nat.lt_succ_of_le hk'⟩ with
      | zero => simp [hs, hy] at hstep
      | succ c =>
        rw [hs, hy, ColoredMotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hstep
        rw [ColoredMotzkinStep.labelBound_down] at hlbl'
        have hpos_ne : (bianeRun μ k hk').openPos ≠ [] := by
          intro hemp
          have := hinv.pos_len
          rw [hemp, List.length_nil, hy] at this
          omega
        have hhead_mem : (bianeRun μ k hk').openPos.headD i ∈ (bianeRun μ k hk').openPos := by
          cases hlist : (bianeRun μ k hk').openPos with
          | nil => exact absurd hlist hpos_ne
          | cons a t => simp
        have hhead_lt : ((bianeRun μ k hk').openPos.headD i).val < k :=
          hinv.pos_lt _ hhead_mem
        have hv_lt_card : (μ.label i).val < (bianeRun μ k hk').openVal.card := by
          rw [hinv.val_card]; exact hlbl'
        have hv_mem : nthVal (bianeRun μ k hk').openVal (μ.label i).val i ∈
            (bianeRun μ k hk').openVal := nthVal_mem hv_lt_card
        have hv_val_lt : (nthVal (bianeRun μ k hk').openVal (μ.label i).val i).val < k :=
          hinv.val_lt _ hv_mem
        have hhead_ne_i : (bianeRun μ k hk').openPos.headD i ≠ i :=
          fun h ↦ hhead_lt.ne (congrArg Fin.val h)
        have hv_ne_i : nthVal (bianeRun μ k hk').openVal (μ.label i).val i ≠ i :=
          fun h ↦ hv_val_lt.ne (congrArg Fin.val h)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [bianeRun, bianeStepRun, hs', List.length_tail, hinv.pos_len, hy, ← hstep]
          omega
        · simp only [bianeRun, bianeStepRun, hs']
          rw [Finset.card_erase_of_mem hv_mem, hinv.val_card, hy, ← hstep]
          omega
        · simp only [bianeRun, bianeStepRun, hs']
          exact hinv.pos_nodup.tail
        · intro j hj
          simp only [bianeRun, bianeStepRun, hs'] at hj
          exact Nat.lt_succ_of_lt (hinv.pos_lt j (List.mem_of_mem_tail hj))
        · intro v hv
          simp only [bianeRun, bianeStepRun, hs', Finset.mem_erase] at hv
          exact Nat.lt_succ_of_lt (hinv.val_lt v hv.2)
        · intro j
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply]
          by_cases hji : j = i
          · rw [hji]
            simp only [show i = ⟨k, hlt⟩ from rfl, ↓reduceIte, Option.isSome_some, true_iff]
            refine ⟨Nat.lt_succ_self k, fun hmem ↦ hi_not_pos (List.mem_of_mem_tail hmem)⟩
          · rw [ite_eq_right hji]
            by_cases hjh : j = (bianeRun μ k hk').openPos.headD i
            · rw [hjh]
              simp only [show i = ⟨k, hlt⟩ from rfl, ↓reduceIte, Option.isSome_some, true_iff]
              refine ⟨Nat.lt_succ_of_lt hhead_lt, ?_⟩
              cases hlist : (bianeRun μ k hk').openPos with
              | nil => exact absurd hlist hpos_ne
              | cons a t =>
                have hnd := hinv.pos_nodup
                rw [hlist, List.nodup_cons] at hnd
                simpa using hnd.1
            · rw [ite_eq_right hjh, hinv.assigned_isSome]
              cases hlist : (bianeRun μ k hk').openPos with
              | nil => exact absurd hlist hpos_ne
              | cons a t =>
                rw [hlist, List.headD_cons] at hjh
                simp only [List.tail_cons, List.mem_cons, not_or]
                refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2.2⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1)
                    (fun hval ↦ hji (Fin.ext hval)), ⟨hjh, h2⟩⟩⟩
        · intro v
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨j, hj⟩
            by_cases hji : j = i
            · rw [hji, ite_eq_left rfl, Option.some.injEq] at hj; subst hj
              exact ⟨Nat.lt_succ_of_lt hv_val_lt, fun h ↦ absurd rfl h⟩
            · rw [ite_eq_right hji] at hj
              by_cases hjh : j = (bianeRun μ k hk').openPos.headD i
              · rw [hjh, ite_eq_left rfl, Option.some.injEq] at hj; subst hj
                exact ⟨Nat.lt_succ_self k, fun _ hmem ↦ hi_not_val hmem⟩
              · rw [ite_eq_right hjh] at hj
                obtain ⟨hvk, hv_not⟩ := (hinv.assigned_val_range v).mp ⟨j, hj⟩
                exact ⟨Nat.lt_succ_of_lt hvk, fun _ hmem ↦ hv_not hmem⟩
          · rintro ⟨hvk1, hv_not⟩
            by_cases hvi : v = i
            · subst hvi
              exact ⟨(bianeRun μ k hk').openPos.headD i, by
                rw [ite_eq_right hhead_ne_i, ite_eq_left rfl]⟩
            · have hvk : v.val < k :=
                Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) fun hval ↦ hvi (Fin.ext hval)
              by_cases hv_eq : v = nthVal (bianeRun μ k hk').openVal (μ.label i).val i
              · subst hv_eq; exact ⟨i, by rw [ite_eq_left rfl]⟩
              · have hv_not_old : v ∉ (bianeRun μ k hk').openVal := fun hmem ↦ hv_not hv_eq hmem
                obtain ⟨j, hj⟩ := (hinv.assigned_val_range v).mpr ⟨hvk, hv_not_old⟩
                have hji : j ≠ i := fun h ↦ by subst h; simp [hi_none] at hj
                have hjh : j ≠ (bianeRun μ k hk').openPos.headD i := by
                  intro h; subst h
                  have := (hinv.assigned_isSome ((bianeRun μ k hk').openPos.headD i)).mp
                    (by rw [hj]; rfl)
                  exact this.2 hhead_mem
                exact ⟨j, by rw [ite_eq_right hji, ite_eq_right hjh]; exact hj⟩
        · intro j₁ j₂ v h₁ h₂
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply] at h₁ h₂
          have h_no_i : ∀ j, (bianeRun μ k hk').assigned j ≠ some i := fun j hj ↦ by
            obtain ⟨hik, _⟩ := (hinv.assigned_val_range i).mp ⟨j, hj⟩
            exact Nat.lt_irrefl k hik
          have h_no_v : ∀ j, (bianeRun μ k hk').assigned j ≠
              some (nthVal (bianeRun μ k hk').openVal (μ.label i).val i) := fun j hj ↦ by
            obtain ⟨_, hvnot⟩ := (hinv.assigned_val_range _).mp ⟨j, hj⟩
            exact hvnot hv_mem
          split_ifs at h₁ h₂ with h1i h2i h2h h1h h2i' h2h'
          · exact h1i.trans h2i.symm
          · exfalso; rw [Option.some.injEq] at h₁ h₂; exact hv_ne_i (h₁.trans h₂.symm)
          · exfalso; rw [Option.some.injEq] at h₁; subst h₁; exact h_no_v j₂ h₂
          · exfalso; rw [Option.some.injEq] at h₁ h₂; exact hv_ne_i (h₂.trans h₁.symm)
          · exact h1h.trans h2h'.symm
          · exfalso; rw [Option.some.injEq] at h₁; subst h₁; exact h_no_i j₂ h₂
          · exfalso; rw [Option.some.injEq] at h₂; subst h₂; exact h_no_v j₁ h₁
          · exfalso; rw [Option.some.injEq] at h₂; subst h₂; exact h_no_i j₁ h₁
          · exact hinv.assigned_inj j₁ j₂ v h₁ h₂
    · have hlbl' : (μ.label i).val <
          ColoredMotzkinStep.labelBound (μ.height i.castSucc) .horiz1 := by
        rw [← hs]; exact hlbl
      have hs' : μ.step ⟨k, hlt⟩ = .horiz1 := hs
      cases hy : μ.height ⟨k, Nat.lt_succ_of_le hk'⟩ with
      | zero => simp [hs, hy] at hstep
      | succ c =>
        rw [hs, hy, ColoredMotzkinStep.nextHeight?_horiz1_succ, Option.some.injEq] at hstep
        rw [ColoredMotzkinStep.labelBound_horiz1] at hlbl'
        have hpos_ne : (bianeRun μ k hk').openPos ≠ [] := by
          intro hemp
          have := hinv.pos_len
          rw [hemp, List.length_nil, hy] at this
          omega
        have hhead_mem : (bianeRun μ k hk').openPos.headD i ∈ (bianeRun μ k hk').openPos := by
          cases hlist : (bianeRun μ k hk').openPos with
          | nil => exact absurd hlist hpos_ne
          | cons a t => simp
        have hhead_lt : ((bianeRun μ k hk').openPos.headD i).val < k := hinv.pos_lt _ hhead_mem
        have htail_len : (bianeRun μ k hk').openPos.tail.length = c := by
          have := hinv.pos_len; rw [List.length_tail, this, hy]; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [bianeRun, bianeStepRun, hs']
          rw [length_listInsertAt _ _ _ (Nat.sub_le _ _), htail_len, ← hstep]
        · simp only [bianeRun, bianeStepRun, hs', hinv.val_card, hy, ← hstep]
        · simp only [bianeRun, bianeStepRun, hs']
          exact nodup_listInsertAt hinv.pos_nodup.tail
            (fun hm ↦ hi_not_pos (List.mem_of_mem_tail hm))
        · intro j hj
          simp only [bianeRun, bianeStepRun, hs', mem_listInsertAt] at hj
          rcases hj with rfl | hj
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hinv.pos_lt j (List.mem_of_mem_tail hj))
        · intro v hv
          simp only [bianeRun, bianeStepRun, hs'] at hv
          exact Nat.lt_succ_of_lt (hinv.val_lt v hv)
        · intro j
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply, mem_listInsertAt, not_or]
          by_cases hjh : j = (bianeRun μ k hk').openPos.headD i
          · rw [hjh, ite_eq_left rfl]
            simp only [Option.isSome_some, true_iff]
            refine ⟨Nat.lt_succ_of_lt hhead_lt, fun hji ↦ hhead_lt.ne (congrArg Fin.val hji), ?_⟩
            cases hlist : (bianeRun μ k hk').openPos with
            | nil => exact absurd hlist hpos_ne
            | cons a t =>
              have hnd := hinv.pos_nodup; rw [hlist, List.nodup_cons] at hnd; simpa using hnd.1
          · rw [ite_eq_right hjh, hinv.assigned_isSome]
            cases hlist : (bianeRun μ k hk').openPos with
            | nil => exact absurd hlist hpos_ne
            | cons a t =>
              rw [hlist, List.headD_cons] at hjh
              simp only [List.tail_cons, List.mem_cons, not_or]
              refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1,
                fun hji ↦ h1.ne (congrArg Fin.val hji), h2.2⟩,
                fun ⟨h1, hji, h2⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1)
                  (fun hval ↦ hji (Fin.ext hval)), ⟨hjh, h2⟩⟩⟩
        · intro v
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply]
          constructor
          · rintro ⟨j, hj⟩
            by_cases hjh : j = (bianeRun μ k hk').openPos.headD i
            · rw [hjh, ite_eq_left rfl, Option.some.injEq] at hj; subst hj
              exact ⟨Nat.lt_succ_self k, hi_not_val⟩
            · rw [ite_eq_right hjh] at hj
              obtain ⟨hvk, hv_not⟩ := (hinv.assigned_val_range v).mp ⟨j, hj⟩
              exact ⟨Nat.lt_succ_of_lt hvk, hv_not⟩
          · rintro ⟨hvk1, hv_not⟩
            by_cases hvi : v = i
            · subst hvi; exact ⟨(bianeRun μ k hk').openPos.headD i, by rw [ite_eq_left rfl]⟩
            · have hvk : v.val < k :=
                Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) fun hval ↦ hvi (Fin.ext hval)
              obtain ⟨j, hj⟩ := (hinv.assigned_val_range v).mpr ⟨hvk, hv_not⟩
              have hjh : j ≠ (bianeRun μ k hk').openPos.headD i := by
                intro h; subst h
                exact ((hinv.assigned_isSome _).mp (by rw [hj]; rfl)).2 hhead_mem
              exact ⟨j, by rw [ite_eq_right hjh]; exact hj⟩
        · intro j₁ j₂ v h₁ h₂
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply] at h₁ h₂
          have h_no_i : ∀ j, (bianeRun μ k hk').assigned j ≠ some i := fun j hj ↦ by
            obtain ⟨hik, _⟩ := (hinv.assigned_val_range i).mp ⟨j, hj⟩
            exact Nat.lt_irrefl k hik
          split_ifs at h₁ h₂ with h1h h2h
          · exact h1h.trans h2h.symm
          · exfalso; rw [Option.some.injEq] at h₁; subst h₁; exact h_no_i j₂ h₂
          · exfalso; rw [Option.some.injEq] at h₂; subst h₂; exact h_no_i j₁ h₁
          · exact hinv.assigned_inj j₁ j₂ v h₁ h₂
    · have hlbl' : (μ.label i).val <
          ColoredMotzkinStep.labelBound (μ.height i.castSucc) .horiz2 := by
        rw [← hs]; exact hlbl
      have hs' : μ.step ⟨k, hlt⟩ = .horiz2 := hs
      cases hy : μ.height ⟨k, Nat.lt_succ_of_le hk'⟩ with
      | zero => simp [hs, hy] at hstep
      | succ c =>
        rw [hs, hy, ColoredMotzkinStep.nextHeight?_horiz2_succ, Option.some.injEq] at hstep
        rw [ColoredMotzkinStep.labelBound_horiz2] at hlbl'
        have hv_lt_card : (μ.label i).val < (bianeRun μ k hk').openVal.card := by
          rw [hinv.val_card]; exact hlbl'
        have hv_mem : nthVal (bianeRun μ k hk').openVal (μ.label i).val i ∈
            (bianeRun μ k hk').openVal := nthVal_mem hv_lt_card
        have hv_val_lt : (nthVal (bianeRun μ k hk').openVal (μ.label i).val i).val < k :=
          hinv.val_lt _ hv_mem
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [bianeRun, bianeStepRun, hs', hinv.pos_len, hy, ← hstep]
        · simp only [bianeRun, bianeStepRun, hs']
          rw [Finset.card_insert_of_notMem (fun hm ↦ hi_not_val (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_of_mem hv_mem, hinv.val_card, hy, ← hstep]
          omega
        · simp only [bianeRun, bianeStepRun, hs']
          exact hinv.pos_nodup
        · intro j hj
          simp only [bianeRun, bianeStepRun, hs'] at hj
          exact Nat.lt_succ_of_lt (hinv.pos_lt j hj)
        · intro v hv
          simp only [bianeRun, bianeStepRun, hs', Finset.mem_insert, Finset.mem_erase] at hv
          rcases hv with rfl | ⟨_, hv⟩
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hinv.val_lt v hv)
        · intro j
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply]
          by_cases hji : j = i
          · rw [hji, ite_eq_left rfl]
            exact ⟨fun _ ↦ ⟨Nat.lt_succ_self k, hi_not_pos⟩, fun _ ↦ rfl⟩
          · rw [ite_eq_right hji, hinv.assigned_isSome]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1)
                (fun hval ↦ hji (Fin.ext hval)), h2⟩⟩
        · intro v
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply, Finset.mem_insert,
            Finset.mem_erase, not_or, not_and]
          constructor
          · rintro ⟨j, hj⟩
            by_cases hji : j = i
            · rw [hji, ite_eq_left rfl, Option.some.injEq] at hj; subst hj
              exact ⟨Nat.lt_succ_of_lt hv_val_lt, fun h ↦ hv_val_lt.ne (congrArg Fin.val h),
                fun h _ ↦ absurd rfl h⟩
            · rw [ite_eq_right hji] at hj
              obtain ⟨hvk, hv_not⟩ := (hinv.assigned_val_range v).mp ⟨j, hj⟩
              exact ⟨Nat.lt_succ_of_lt hvk, fun h ↦ hvk.ne (congrArg Fin.val h),
                fun _ hmem ↦ hv_not hmem⟩
          · rintro ⟨hvk1, hvi, hv_not⟩
            have hvk : v.val < k :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) fun hval ↦ hvi (Fin.ext hval)
            by_cases hv_eq : v = nthVal (bianeRun μ k hk').openVal (μ.label i).val i
            · subst hv_eq; exact ⟨i, by rw [ite_eq_left rfl]⟩
            · obtain ⟨j, hj⟩ := (hinv.assigned_val_range v).mpr ⟨hvk, fun hm ↦ hv_not hv_eq hm⟩
              have hji : j ≠ i := fun h ↦ by subst h; simp [hi_none] at hj
              exact ⟨j, by rw [ite_eq_right hji]; exact hj⟩
        · intro j₁ j₂ v h₁ h₂
          simp only [bianeRun, bianeStepRun, hs', Function.update_apply] at h₁ h₂
          have h_no_v : ∀ j, (bianeRun μ k hk').assigned j ≠
              some (nthVal (bianeRun μ k hk').openVal (μ.label i).val i) := fun j hj ↦ by
            obtain ⟨_, hvnot⟩ := (hinv.assigned_val_range _).mp ⟨j, hj⟩
            exact hvnot hv_mem
          split_ifs at h₁ h₂ with h1i h2i
          · exact h1i.trans h2i.symm
          · exfalso; rw [Option.some.injEq] at h₁; subst h₁; exact h_no_v j₂ h₂
          · exfalso; rw [Option.some.injEq] at h₂; subst h₂; exact h_no_v j₁ h₁
          · exact hinv.assigned_inj j₁ j₂ v h₁ h₂
    · rw [hs, ColoredMotzkinStep.nextHeight?_horiz3, Option.some.injEq] at hstep
      simp only [bianeRun, bianeStepRun, show μ.step ⟨k, hlt⟩ = .horiz3 from hs]
      refine ⟨?_, ?_, hinv.pos_nodup, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hinv.pos_len, ← hstep]
      · rw [hinv.val_card, ← hstep]
      · intro j hj
        exact Nat.lt_succ_of_lt (hinv.pos_lt j hj)
      · intro v hv
        exact Nat.lt_succ_of_lt (hinv.val_lt v hv)
      · intro j
        simp only [Function.update_apply]
        by_cases hji : j = i
        · rw [hji, ite_eq_left rfl]
          exact ⟨fun _ ↦ ⟨Nat.lt_succ_self k, hi_not_pos⟩, fun _ ↦ rfl⟩
        · rw [ite_eq_right hji, hinv.assigned_isSome]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1)
              (fun hval ↦ hji (Fin.ext hval)), h2⟩⟩
      · intro v
        simp only [Function.update_apply]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hji : j = i
          · rw [hji, ite_eq_left rfl, Option.some.injEq] at hj; subst hj
            exact ⟨Nat.lt_succ_self k, hi_not_val⟩
          · rw [ite_eq_right hji] at hj
            obtain ⟨hvk, hv_not⟩ := (hinv.assigned_val_range v).mp ⟨j, hj⟩
            exact ⟨Nat.lt_succ_of_lt hvk, hv_not⟩
        · rintro ⟨hvk1, hv_not⟩
          by_cases hvi : v = i
          · subst hvi; exact ⟨i, by rw [ite_eq_left rfl]⟩
          · have hvk : v.val < k :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) fun hval ↦ hvi (Fin.ext hval)
            obtain ⟨j, hj⟩ := (hinv.assigned_val_range v).mpr ⟨hvk, hv_not⟩
            have hji : j ≠ i := fun h ↦ by subst h; simp [hi_none] at hj
            exact ⟨j, by rw [ite_eq_right hji]; exact hj⟩
      · intro j₁ j₂ v h₁ h₂
        simp only [Function.update_apply] at h₁ h₂
        have h_no_i : ∀ j, (bianeRun μ k hk').assigned j ≠ some i := fun j hj ↦ by
          obtain ⟨hik, _⟩ := (hinv.assigned_val_range i).mp ⟨j, hj⟩
          exact Nat.lt_irrefl k hik
        split_ifs at h₁ h₂ with h1i h2i
        · exact h1i.trans h2i.symm
        · exfalso; rw [Option.some.injEq] at h₁; subst h₁; exact h_no_i j₂ h₂
        · exfalso; rw [Option.some.injEq] at h₂; subst h₂; exact h_no_i j₁ h₁
        · exact hinv.assigned_inj j₁ j₂ v h₁ h₂

end BianeInverseState

/-! ### Definition of `ofWeightedMotzkinPath` and right-inverse proof -/

section RightInverse

/-- Underlying function `Fin n → Fin n` extracted from `bianeRun μ n le_rfl`. -/
def ofWeightedMotzkinPathFun {n : ℕ} (μ : WeightedMotzkinPath n) (j : Fin n) : Fin n :=
  ((bianeRun μ n le_rfl).assigned j).get (by
    have hinv := bianeRun_inv μ n le_rfl
    have hemp : (bianeRun μ n le_rfl).openPos = [] := by
      rw [← List.length_eq_zero_iff, hinv.pos_len]
      exact μ.height_last
    rw [hinv.assigned_isSome, hemp]
    exact ⟨j.isLt, List.not_mem_nil⟩)

lemma ofWeightedMotzkinPathFun_injective {n : ℕ} (μ : WeightedMotzkinPath n) :
    Function.Injective (ofWeightedMotzkinPathFun μ) := by
  intro j₁ j₂ heq
  have hinv := bianeRun_inv μ n le_rfl
  have h1 : (bianeRun μ n le_rfl).assigned j₁ = some (ofWeightedMotzkinPathFun μ j₁) := by
    simp [ofWeightedMotzkinPathFun]
  have h2 : (bianeRun μ n le_rfl).assigned j₂ = some (ofWeightedMotzkinPathFun μ j₁) := by
    rw [heq]; simp [ofWeightedMotzkinPathFun]
  exact hinv.assigned_inj j₁ j₂ _ h1 h2

/-- Inverse map of Biane's bijection reconstructing a permutation in `Perm (Fin n)` from a
3-colored weighted Motzkin path `μ : WeightedMotzkinPath n`. -/
noncomputable def ofWeightedMotzkinPath {n : ℕ} (μ : WeightedMotzkinPath n) : Perm (Fin n) :=
  Equiv.ofBijective (ofWeightedMotzkinPathFun μ)
    ((Finite.injective_iff_bijective).mp (ofWeightedMotzkinPathFun_injective μ))

@[simp] theorem assigned_bianeRun_last_eq_some {n : ℕ} (μ : WeightedMotzkinPath n) (j : Fin n) :
    (bianeRun μ n le_rfl).assigned j = some (ofWeightedMotzkinPath μ j) := by
  simp [ofWeightedMotzkinPath, ofWeightedMotzkinPathFun]

lemma bianeRun_assigned_stable {n : ℕ} (μ : WeightedMotzkinPath n)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) {j v : Fin n}
    (h : (bianeRun μ k₁ (hk₁.trans hk₂)).assigned j = some v) :
    (bianeRun μ k₂ hk₂).assigned j = some v := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero hk₁
    exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk₁ with rfl | hlt
    · exact h
    · have ih' := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂) h
      have hinv := bianeRun_inv μ k (Nat.le_of_succ_le hk₂)
      let i : Fin n := ⟨k, Nat.lt_of_succ_le hk₂⟩
      have hji : j ≠ i := fun heq ↦ by
        subst heq
        have hlt_k := ((hinv.assigned_isSome i).mp (by rw [ih']; rfl)).1
        exact Nat.lt_irrefl k hlt_k
      have hj_not_pos : j ∉ (bianeRun μ k (Nat.le_of_succ_le hk₂)).openPos :=
        ((hinv.assigned_isSome j).mp (by rw [ih']; rfl)).2
      have hjh : j ≠ (bianeRun μ k (Nat.le_of_succ_le hk₂)).openPos.headD i := by
        intro heq
        cases hlist : (bianeRun μ k (Nat.le_of_succ_le hk₂)).openPos with
        | nil => rw [hlist, List.headD_nil] at heq; exact hji heq
        | cons a t =>
          rw [hlist, List.headD_cons] at heq
          subst heq
          rw [hlist] at hj_not_pos
          exact hj_not_pos (List.mem_cons_self ..)
      rw [bianeRun_succ]
      dsimp only
      rw [show (⟨k, Nat.lt_of_succ_le hk₂⟩ : Fin n) = i from rfl]
      generalize (μ.label i).val = r
      cases hs : μ.step i
      · simp only [bianeStepRun_up, ih']
      · simp only [bianeStepRun_down, Function.update_apply, ite_eq_right hji, ite_eq_right hjh,
          ih']
      · simp only [bianeStepRun_horiz1, Function.update_apply, ite_eq_right hjh, ih']
      · simp only [bianeStepRun_horiz2, Function.update_apply, ite_eq_right hji, ih']
      · simp only [bianeStepRun_horiz3, Function.update_apply, ite_eq_right hji, ih']

lemma ofWeightedMotzkinPath_of_assigned {n : ℕ} (μ : WeightedMotzkinPath n)
    {k : ℕ} (hk : k ≤ n) {j v : Fin n}
    (h : (bianeRun μ k hk).assigned j = some v) :
    ofWeightedMotzkinPath μ j = v := by
  have hst := bianeRun_assigned_stable μ hk le_rfl h
  rw [assigned_bianeRun_last_eq_some, Option.some.injEq] at hst
  exact hst

lemma le_assigned_of_mem_openPos {n : ℕ} (μ : WeightedMotzkinPath n) (k : ℕ) :
    ∀ (m : ℕ) (hkm : k + m ≤ n) {j v : Fin n},
      j ∈ (bianeRun μ k (Nat.le_add_right k m |>.trans hkm)).openPos →
      (bianeRun μ (k + m) hkm).assigned j = some v →
      k ≤ v.val
  | 0, hkm, j, v, hj, hass => by
    have hinv := bianeRun_inv μ k hkm
    have hass0 : (bianeRun μ k hkm).assigned j = some v := hass
    have hnot := ((hinv.assigned_isSome j).mp (by rw [hass0]; rfl)).2
    exact absurd hj hnot
  | m + 1, hkm, j, v, hj, hass => by
    have hkm' : k + m ≤ n := Nat.le_of_succ_le hkm
    have hk_le : k ≤ n := (Nat.le_add_right k m).trans hkm'
    have hinv := bianeRun_inv μ (k + m) hkm'
    have hinv1 := bianeRun_inv μ (k + (m + 1)) hkm
    let i : Fin n := ⟨k + m, Nat.lt_of_succ_le hkm⟩
    have hrun : bianeRun μ (k + (m + 1)) hkm =
        bianeStepRun i (μ.step i) (μ.label i).val (bianeRun μ (k + m) hkm') :=
      bianeRun_succ μ (k + m) hkm
    generalize (μ.label i).val = r at hrun
    by_cases hj_open : j ∈ (bianeRun μ (k + m) hkm').openPos
    · cases hs : μ.step i
      · have hj_stay : j ∈ (bianeRun μ (k + (m + 1)) hkm).openPos := by
          rw [hrun, hs]; simp [mem_listInsertAt, hj_open]
        exact absurd hj_stay ((hinv1.assigned_isSome j).mp (by rw [hass]; rfl)).2
      · by_cases hjh : j = (bianeRun μ (k + m) hkm').openPos.headD i
        · have hji : j ≠ i := fun heq ↦ by
            subst heq; exact Nat.lt_irrefl _ (hinv.pos_lt _ hj_open)
          rw [hrun, hs] at hass
          simp only [bianeStepRun_down, Function.update_apply, ite_eq_right hji, ite_eq_left hjh,
            Option.some.injEq] at hass
          subst hass; simp [i]
        · have hj_stay : j ∈ (bianeRun μ (k + (m + 1)) hkm).openPos := by
            rw [hrun, hs, bianeStepRun_down]
            cases hlist : (bianeRun μ (k + m) hkm').openPos with
            | nil => rw [hlist] at hj_open; simp at hj_open
            | cons a t =>
              rw [hlist, List.headD_cons] at hjh
              rw [hlist, List.mem_cons] at hj_open
              rcases hj_open with rfl | hj_t
              · exact absurd rfl hjh
              · exact hj_t
          exact absurd hj_stay ((hinv1.assigned_isSome j).mp (by rw [hass]; rfl)).2
      · by_cases hjh : j = (bianeRun μ (k + m) hkm').openPos.headD i
        · rw [hrun, hs] at hass
          simp only [bianeStepRun_horiz1, Function.update_apply, ite_eq_left hjh,
            Option.some.injEq] at hass
          subst hass; simp [i]
        · have hj_stay : j ∈ (bianeRun μ (k + (m + 1)) hkm).openPos := by
            rw [hrun, hs, bianeStepRun_horiz1, mem_listInsertAt]
            right
            cases hlist : (bianeRun μ (k + m) hkm').openPos with
            | nil => rw [hlist] at hj_open; simp at hj_open
            | cons a t =>
              rw [hlist, List.headD_cons] at hjh
              rw [hlist, List.mem_cons] at hj_open
              rcases hj_open with rfl | hj_t
              · exact absurd rfl hjh
              · exact hj_t
          exact absurd hj_stay ((hinv1.assigned_isSome j).mp (by rw [hass]; rfl)).2
      · have hj_stay : j ∈ (bianeRun μ (k + (m + 1)) hkm).openPos := by
          rw [hrun, hs]; exact hj_open
        exact absurd hj_stay ((hinv1.assigned_isSome j).mp (by rw [hass]; rfl)).2
      · have hj_stay : j ∈ (bianeRun μ (k + (m + 1)) hkm).openPos := by
          rw [hrun, hs]; exact hj_open
        exact absurd hj_stay ((hinv1.assigned_isSome j).mp (by rw [hass]; rfl)).2
    · have hjk : j.val < k + m :=
        Nat.lt_of_lt_of_le ((bianeRun_inv μ k hk_le).pos_lt j hj) (Nat.le_add_right k m)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((hinv.assigned_isSome j).mpr ⟨hjk, hj_open⟩)
      have hw_eq : w = v := Option.some.inj
        ((bianeRun_assigned_stable μ (Nat.le_succ (k + m)) hkm hw).symm.trans hass)
      subst hw_eq
      exact le_assigned_of_mem_openPos μ k m hkm' hj hw

lemma lt_ofWeightedMotzkinPath_of_mem_openPos {n : ℕ} (μ : WeightedMotzkinPath n)
    {k : ℕ} (hk : k ≤ n) {j : Fin n} (hj : j ∈ (bianeRun μ k hk).openPos) :
    k ≤ (ofWeightedMotzkinPath μ j).val := by
  have hass : (bianeRun μ n le_rfl).assigned j = some (ofWeightedMotzkinPath μ j) :=
    assigned_bianeRun_last_eq_some μ j
  have hnk : k + (n - k) = n := Nat.add_sub_of_le hk
  have hass' : (bianeRun μ (k + (n - k)) (le_of_eq hnk)).assigned j =
      some (ofWeightedMotzkinPath μ j) := by
    simp [hnk]
  exact le_assigned_of_mem_openPos μ k (n - k) (le_of_eq hnk) hj hass'

lemma listInsertAt_pairwise {α : Type*} {r : α → α → Prop} {l : List α} {idx : ℕ} {a : α}
    (h : (listInsertAt l idx a).Pairwise r) : l.Pairwise r := by
  have hsub : l.Sublist (listInsertAt l idx a) := by
    conv_lhs => rw [← List.take_append_drop idx l]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self a (l.drop idx))
  exact h.sublist hsub

lemma bianeRun_pos_pairwise {n : ℕ} (μ : WeightedMotzkinPath n) :
    ∀ (m k : ℕ) (_hmk : k + m = n) (hk : k ≤ n),
      (bianeRun μ k hk).openPos.Pairwise
        (fun j₁ j₂ ↦ ofWeightedMotzkinPath μ j₁ < ofWeightedMotzkinPath μ j₂)
  | 0, k, _hmk, hk => by
    obtain rfl : k = n := by omega
    have hinv := bianeRun_inv μ k hk
    have hemp : (bianeRun μ k hk).openPos = [] := by
      rw [← List.length_eq_zero_iff, hinv.pos_len]; exact μ.height_last
    rw [hemp]; exact List.Pairwise.nil
  | m + 1, k, _hmk, hk => by
    have hk1 : k + 1 ≤ n := by omega
    have ih := bianeRun_pos_pairwise μ m (k + 1) (by omega) hk1
    let i : Fin n := ⟨k, by omega⟩
    have hinv := bianeRun_inv μ k hk
    have hstep := μ.height_step i
    change (μ.step i).nextHeight? (μ.height ⟨k, Nat.lt_succ_of_le hk⟩) =
      some (μ.height ⟨k + 1, Nat.lt_succ_of_le hk1⟩) at hstep
    cases hs : μ.step i
    · simp only [bianeRun, bianeStepRun, show μ.step ⟨k, by omega⟩ = .up from hs] at ih
      exact listInsertAt_pairwise ih
    · have hs' : μ.step ⟨k, by omega⟩ = .down := hs
      cases hy : μ.height ⟨k, Nat.lt_succ_of_le hk⟩ with
      | zero => simp [hs, hy] at hstep
      | succ c =>
        have hpos_ne : (bianeRun μ k hk).openPos ≠ [] := fun hemp ↦ by
          have := hinv.pos_len; rw [hemp, List.length_nil, hy] at this; omega
        cases hlist : (bianeRun μ k hk).openPos with
        | nil => exact absurd hlist hpos_ne
        | cons a t =>
          simp only [bianeRun, bianeStepRun, hs', hlist, List.tail_cons] at ih
          rw [List.pairwise_cons]
          refine ⟨fun j hj ↦ ?_, ih⟩
          have ha_ne : a ≠ ⟨k, by omega⟩ := by
            have hlt_a := hinv.pos_lt a (by simp [hlist])
            exact fun h ↦ hlt_a.ne (congrArg Fin.val h)
          have ha_eq : ofWeightedMotzkinPath μ a = i :=
            ofWeightedMotzkinPath_of_assigned μ hk1 (by
              simp [bianeRun_succ, hs', hlist, ha_ne]; rfl)
          have hj_mem : j ∈ (bianeRun μ (k + 1) hk1).openPos := by
            simp only [bianeRun, bianeStepRun, hs', hlist, List.tail_cons]
            exact hj
          have hj_ge := lt_ofWeightedMotzkinPath_of_mem_openPos μ hk1 hj_mem
          rw [ha_eq]; exact hj_ge
    · have hs' : μ.step ⟨k, by omega⟩ = .horiz1 := hs
      cases hy : μ.height ⟨k, Nat.lt_succ_of_le hk⟩ with
      | zero => simp [hs, hy] at hstep
      | succ c =>
        have hpos_ne : (bianeRun μ k hk).openPos ≠ [] := fun hemp ↦ by
          have := hinv.pos_len; rw [hemp, List.length_nil, hy] at this; omega
        cases hlist : (bianeRun μ k hk).openPos with
        | nil => exact absurd hlist hpos_ne
        | cons a t =>
          simp only [bianeRun, bianeStepRun, hs', hlist, List.tail_cons] at ih
          have ht_pw := listInsertAt_pairwise ih
          rw [List.pairwise_cons]
          refine ⟨fun j hj ↦ ?_, ht_pw⟩
          have ha_eq : ofWeightedMotzkinPath μ a = i :=
            ofWeightedMotzkinPath_of_assigned μ hk1 (by
              simp [bianeRun_succ, hs', hlist]; rfl)
          have hj_mem : j ∈ (bianeRun μ (k + 1) hk1).openPos := by
            simp only [bianeRun, bianeStepRun, hs', hlist, List.tail_cons, mem_listInsertAt]
            exact Or.inr hj
          have hj_ge := lt_ofWeightedMotzkinPath_of_mem_openPos μ hk1 hj_mem
          rw [ha_eq]; exact hj_ge
    · simp only [bianeRun, bianeStepRun, show μ.step ⟨k, by omega⟩ = .horiz2 from hs] at ih
      exact ih
    · simp only [bianeRun, bianeStepRun, show μ.step ⟨k, by omega⟩ = .horiz3 from hs] at ih
      exact ih

lemma card_leftInv_insert {n : ℕ} (μ : WeightedMotzkinPath n) {k : ℕ} (hk : k < n)
    (l : List (Fin n)) (r : ℕ) (hr : r ≤ l.length)
    (hi_open : ⟨k, hk⟩ ∈ (bianeRun μ (k + 1) hk).openPos)
    (hmem_iff : ∀ j : Fin n, j ∈ l ↔ j.val < k ∧ k + 1 ≤ (ofWeightedMotzkinPath μ j).val)
    (hpw : (listInsertAt l (l.length - r) ⟨k, hk⟩).Pairwise
      (fun j₁ j₂ ↦ ofWeightedMotzkinPath μ j₁ < ofWeightedMotzkinPath μ j₂)) :
    leftInv (ofWeightedMotzkinPath μ) ⟨k, hk⟩ = r := by
  let σ := ofWeightedMotzkinPath μ
  let i : Fin n := ⟨k, hk⟩
  have hi_gt_k : i < σ i := by
    have hge_k1 : k + 1 ≤ (σ i).val := lt_ofWeightedMotzkinPath_of_mem_openPos μ hk hi_open
    exact Fin.lt_def.mpr hge_k1
  have hfilter :
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ i < σ j) =
        (l.drop (l.length - r)).toFinset := by
    ext j
    rw [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨_, hji, hσ⟩
      have hjk : j.val < k := Fin.lt_def.mp hji
      have hk1σ : k + 1 ≤ (σ j).val := Nat.succ_le_of_lt (lt_trans hi_gt_k hσ)
      have hjl : j ∈ l := (hmem_iff j).mpr ⟨hjk, hk1σ⟩
      have htd : j ∈ l.take (l.length - r) ++ l.drop (l.length - r) := by
        rwa [List.take_append_drop]
      rcases List.mem_append.mp htd with htake | hdrop
      · exfalso
        have hrel := List.pairwise_append.mp hpw
        have hlt := hrel.2.2 j htake ⟨k, hk⟩ (List.mem_cons_self ..)
        exact lt_asymm hσ hlt
      · exact hdrop
    · intro hdrop
      have hjl : j ∈ l := List.mem_of_mem_drop hdrop
      have hrel := List.pairwise_append.mp hpw
      have hgt := (List.pairwise_cons.mp hrel.2.1).1 j hdrop
      exact ⟨Finset.mem_univ _, ((hmem_iff j).mp hjl).1, hgt⟩
  have hnodup_l : l.Nodup := (listInsertAt_pairwise hpw).nodup
  rw [leftInv_def, hfilter, List.toFinset_card_of_nodup (hnodup_l.sublist (List.drop_sublist _ _)),
    List.length_drop]
  omega

private lemma mem_bianeRun_openPos_iff {n : ℕ} (μ : WeightedMotzkinPath n) {k : ℕ} (hk : k ≤ n)
    (j : Fin n) :
    j ∈ (bianeRun μ k hk).openPos ↔ j.val < k ∧ k ≤ (ofWeightedMotzkinPath μ j).val := by
  have hinv := bianeRun_inv μ k hk
  constructor
  · intro hj
    exact ⟨hinv.pos_lt j hj, lt_ofWeightedMotzkinPath_of_mem_openPos μ hk hj⟩
  · rintro ⟨hjk, hge⟩
    by_contra hnot
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hinv.assigned_isSome j).mpr ⟨hjk, hnot⟩)
    have hv_lt : v.val < k := ((hinv.assigned_val_range v).mp ⟨j, hv⟩).1
    have hσj : ofWeightedMotzkinPath μ j = v := ofWeightedMotzkinPath_of_assigned μ hk hv
    rw [hσj] at hge; omega

private lemma mem_bianeRun_openVal_iff {n : ℕ} (μ : WeightedMotzkinPath n) {k : ℕ} (hk : k ≤ n)
    (v : Fin n) :
    v ∈ (bianeRun μ k hk).openVal ↔ v.val < k ∧ k ≤ ((ofWeightedMotzkinPath μ)⁻¹ v).val := by
  let σ := ofWeightedMotzkinPath μ
  have hinv := bianeRun_inv μ k hk
  constructor
  · intro hv
    refine ⟨hinv.val_lt v hv, ?_⟩
    by_contra hlt
    have hinv_lt : (σ⁻¹ v).val < k := Nat.lt_of_not_ge hlt
    have hass : (bianeRun μ n le_rfl).assigned (σ⁻¹ v) = some v := by
      simp [σ]
    by_cases hjpos : σ⁻¹ v ∈ (bianeRun μ k hk).openPos
    · have hle_v := lt_ofWeightedMotzkinPath_of_mem_openPos μ hk hjpos
      have hle_v' : k ≤ v.val := by simpa [σ] using hle_v
      have hv_lt_k := hinv.val_lt v hv
      omega
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
        ((hinv.assigned_isSome (σ⁻¹ v)).mpr ⟨hinv_lt, hjpos⟩)
      have hw_eq : v = w := Option.some.inj
        (hass.symm.trans (bianeRun_assigned_stable μ hk le_rfl hw))
      subst hw_eq
      exact ((hinv.assigned_val_range v).mp ⟨σ⁻¹ v, hw⟩).2 hv
  · rintro ⟨hvk, hge⟩
    by_contra hnot
    obtain ⟨j, hj⟩ := (hinv.assigned_val_range v).mpr ⟨hvk, hnot⟩
    have hσj : σ j = v := ofWeightedMotzkinPath_of_assigned μ hk hj
    have hjeq : j = σ⁻¹ v :=
      σ.injective (by simp [hσj, σ])
    rw [← hjeq] at hge
    have hjk : j.val < k := ((hinv.assigned_isSome j).mp (by rw [hj]; rfl)).1
    omega

/-- Right inverse of Biane's bijection: `toWeightedMotzkinPath (ofWeightedMotzkinPath μ) = μ`. -/
theorem toWeightedMotzkinPath_ofWeightedMotzkinPath {n : ℕ} (μ : WeightedMotzkinPath n) :
    toWeightedMotzkinPath (ofWeightedMotzkinPath μ) = μ := by
  let σ := ofWeightedMotzkinPath μ
  have hstep : bianeStep σ = μ.step := by
    funext i
    have hk : i.val < n := i.isLt
    have hk' : i.val ≤ n := Nat.le_of_lt hk
    have hk1 : i.val + 1 ≤ n := hk
    have hi_eq : (⟨i.val, hk⟩ : Fin n) = i := Fin.ext rfl
    have hinv := bianeRun_inv μ i.val hk'
    have hstep_m := μ.height_step i
    change (μ.step i).nextHeight? (μ.height ⟨i.val, Nat.lt_succ_of_le hk'⟩) =
      some (μ.height ⟨i.val + 1, Nat.lt_succ_of_le hk1⟩) at hstep_m
    have hlbl_i := (μ.label i).isLt
    cases hs : μ.step i
    · have hi_mem : i ∈ (bianeRun μ (i.val + 1) hk1).openPos := by
        simp [bianeRun_succ, hi_eq, hs, mem_listInsertAt]
      have h1 : i < σ i := Fin.lt_def.mpr ((mem_bianeRun_openPos_iff μ hk1 i).mp hi_mem).2
      have hi_val : i ∈ (bianeRun μ (i.val + 1) hk1).openVal := by
        simp [bianeRun_succ, hi_eq, hs]
      have h2 : i < σ⁻¹ i := Fin.lt_def.mpr ((mem_bianeRun_openVal_iff μ hk1 i).mp hi_val).2
      rw [(bianeStep_eq_up_iff σ i).mpr ⟨h1, h2⟩]
    · cases hy : μ.height ⟨i.val, Nat.lt_succ_of_le hk'⟩ with
      | zero => simp [hs, hy] at hstep_m
      | succ c =>
        have hpos_ne : (bianeRun μ i.val hk').openPos ≠ [] := fun hemp ↦ by
          have := hinv.pos_len; rw [hemp, List.length_nil, hy] at this; omega
        have hhead_mem :
            (bianeRun μ i.val hk').openPos.headD i ∈ (bianeRun μ i.val hk').openPos := by
          cases hlist : (bianeRun μ i.val hk').openPos with
          | nil => exact absurd hlist hpos_ne
          | cons a t => simp
        have hhead_lt : (bianeRun μ i.val hk').openPos.headD i < i := hinv.pos_lt _ hhead_mem
        have hhead_eq : σ ((bianeRun μ i.val hk').openPos.headD i) = i :=
          ofWeightedMotzkinPath_of_assigned μ hk1 (by
            simp only [bianeRun_succ, hi_eq, hs, bianeStepRun_down, Function.update_apply,
              ite_eq_right hhead_lt.ne, ↓reduceIte])
        have h2 : σ⁻¹ i < i := by
          have : σ⁻¹ i = (bianeRun μ i.val hk').openPos.headD i :=
            σ.injective (by rw [hhead_eq]; simp [σ])
          rwa [this]
        have hv_lt_card : (μ.label i).val < (bianeRun μ i.val hk').openVal.card := by
          rw [hinv.val_card]
          have h' : (μ.label i).val < ColoredMotzkinStep.labelBound (μ.height i.castSucc) .down :=
            hs ▸ hlbl_i
          exact h'
        have hv_mem := nthVal_mem (dflt := i) hv_lt_card
        have h1 : σ i < i := by
          have hσi : σ i = nthVal (bianeRun μ i.val hk').openVal (μ.label i).val i :=
            ofWeightedMotzkinPath_of_assigned μ hk1 (by
              simp [bianeRun_succ, hi_eq, hs])
          rw [hσi]; exact hinv.val_lt _ hv_mem
        rw [(bianeStep_eq_down_iff σ i).mpr ⟨h1, h2⟩]
    · cases hy : μ.height ⟨i.val, Nat.lt_succ_of_le hk'⟩ with
      | zero => simp [hs, hy] at hstep_m
      | succ c =>
        have hpos_ne : (bianeRun μ i.val hk').openPos ≠ [] := fun hemp ↦ by
          have := hinv.pos_len; rw [hemp, List.length_nil, hy] at this; omega
        have hhead_mem :
            (bianeRun μ i.val hk').openPos.headD i ∈ (bianeRun μ i.val hk').openPos := by
          cases hlist : (bianeRun μ i.val hk').openPos with
          | nil => exact absurd hlist hpos_ne
          | cons a t => simp
        have hhead_lt : (bianeRun μ i.val hk').openPos.headD i < i := hinv.pos_lt _ hhead_mem
        have hhead_eq : σ ((bianeRun μ i.val hk').openPos.headD i) = i :=
          ofWeightedMotzkinPath_of_assigned μ hk1 (by
            simp [bianeRun_succ, hi_eq, hs])
        have h2 : σ⁻¹ i < i := by
          have : σ⁻¹ i = (bianeRun μ i.val hk').openPos.headD i :=
            σ.injective (by rw [hhead_eq]; simp [σ])
          rwa [this]
        have hi_mem : i ∈ (bianeRun μ (i.val + 1) hk1).openPos := by
          simp [bianeRun_succ, hi_eq, hs, mem_listInsertAt]
        have h1 : i < σ i := Fin.lt_def.mpr ((mem_bianeRun_openPos_iff μ hk1 i).mp hi_mem).2
        rw [(bianeStep_eq_horiz1_iff σ i).mpr ⟨h1, h2⟩]
    · cases hy : μ.height ⟨i.val, Nat.lt_succ_of_le hk'⟩ with
      | zero => simp [hs, hy] at hstep_m
      | succ c =>
        have hv_lt_card : (μ.label i).val < (bianeRun μ i.val hk').openVal.card := by
          rw [hinv.val_card]
          have h' : (μ.label i).val < ColoredMotzkinStep.labelBound (μ.height i.castSucc) .horiz2 :=
            hs ▸ hlbl_i
          exact h'
        have hv_mem := nthVal_mem (dflt := i) hv_lt_card
        have h1 : σ i < i := by
          have hσi : σ i = nthVal (bianeRun μ i.val hk').openVal (μ.label i).val i :=
            ofWeightedMotzkinPath_of_assigned μ hk1 (by
              simp [bianeRun_succ, hi_eq, hs])
          rw [hσi]; exact hinv.val_lt _ hv_mem
        have hi_val : i ∈ (bianeRun μ (i.val + 1) hk1).openVal := by
          simp [bianeRun_succ, hi_eq, hs]
        have h2 : i < σ⁻¹ i := Fin.lt_def.mpr ((mem_bianeRun_openVal_iff μ hk1 i).mp hi_val).2
        rw [(bianeStep_eq_horiz2_iff σ i).mpr ⟨h1, h2⟩]
    · have hfix : σ i = i :=
        ofWeightedMotzkinPath_of_assigned μ hk1 (by
          simp [bianeRun_succ, hi_eq, hs])
      rw [(bianeStep_eq_horiz3_iff σ i).mpr hfix]
  refine WeightedMotzkinPath.ext hstep fun i ↦ ?_
  rw [val_label_toWeightedMotzkinPath]
  have hsi : bianeStep σ i = μ.step i := congrFun hstep i
  change (match bianeStep σ i with
    | .up => leftInv σ i | .down => rightInv σ i
    | .horiz1 => leftInv σ i | .horiz2 => rightInv σ i | .horiz3 => 0) = (μ.label i).val
  rw [hsi]
  have hk : i.val < n := i.isLt
  have hk' : i.val ≤ n := Nat.le_of_lt hk
  have hk1 : i.val + 1 ≤ n := hk
  have hi_eq : (⟨i.val, hk⟩ : Fin n) = i := Fin.ext rfl
  have hinv := bianeRun_inv μ i.val hk'
  have hmem_pos_iff : ∀ j : Fin n,
      j ∈ (bianeRun μ i.val hk').openPos ↔ j.val < i.val ∧ i.val ≤ (σ j).val :=
    mem_bianeRun_openPos_iff μ hk'
  have hmem_val_iff : ∀ v : Fin n,
      v ∈ (bianeRun μ i.val hk').openVal ↔ v.val < i.val ∧ i.val ≤ (σ⁻¹ v).val :=
    mem_bianeRun_openVal_iff μ hk'
  have hr_lt := (μ.label i).isLt
  generalize hr_def : (μ.label i).val = r at hr_lt ⊢
  have heqh : μ.height i.castSucc = μ.height ⟨i.val, Nat.lt_succ_of_le hk'⟩ := rfl
  cases hs : μ.step i
  · rw [hs, ColoredMotzkinStep.labelBound_up] at hr_lt
    have hup := (bianeStep_eq_up_iff σ i).mp (hsi.trans hs)
    have hlbl : r ≤ (bianeRun μ i.val hk').openPos.length := by
      rw [hinv.pos_len, ← heqh]; omega
    have hi_open : ⟨i.val, hk⟩ ∈ (bianeRun μ (i.val + 1) hk1).openPos := by
      simp [bianeRun_succ, hi_eq, hs, mem_listInsertAt]
    have hmem_up_iff : ∀ j : Fin n,
        j ∈ (bianeRun μ i.val hk').openPos ↔ j.val < i.val ∧ i.val + 1 ≤ (σ j).val := by
      intro j
      rw [hmem_pos_iff]
      refine ⟨fun ⟨hji, hij⟩ ↦ ⟨hji, ?_⟩, fun ⟨hji, hij⟩ ↦ ⟨hji, Nat.le_of_succ_le hij⟩⟩
      have hne : σ j ≠ i := fun heq ↦ by
        have hjeq : j = σ⁻¹ i := σ.injective (by simp [heq, σ])
        have : j.val > i.val := hjeq ▸ hup.2
        omega
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hij fun hval ↦ hne (Fin.ext hval.symm))
    have hpw := bianeRun_pos_pairwise μ (n - (i.val + 1)) (i.val + 1) (by omega) hk1
    simp only [bianeRun_succ, hi_eq, hs, hr_def, bianeStepRun_up] at hpw
    exact card_leftInv_insert μ hk _ _ hlbl hi_open hmem_up_iff hpw
  · rw [hs, ColoredMotzkinStep.labelBound_down] at hr_lt
    have hv_lt_card : r < (bianeRun μ i.val hk').openVal.card := by
      rw [hinv.val_card, ← heqh]; exact hr_lt
    have hσi : σ i = nthVal (bianeRun μ i.val hk').openVal r i :=
      ofWeightedMotzkinPath_of_assigned μ hk1 (by
        simp [bianeRun_succ, hi_eq, hs, hr_def])
    have hfilter :
        (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < σ i) =
          ((bianeRun μ i.val hk').openVal.filter fun v ↦ v < σ i).image (fun v ↦ σ⁻¹ v) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, hik, hσk⟩
        refine ⟨σ k, Finset.mem_filter.mpr ⟨(hmem_val_iff (σ k)).mpr ⟨?_, ?_⟩, hσk⟩,
          by simp [σ]⟩
        · exact lt_trans hσk (hσi ▸ hinv.val_lt _ (nthVal_mem hv_lt_card))
        · simp [Nat.le_of_lt hik, σ]
      · rintro ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        have hge := ((hmem_val_iff v).mp hv.1).2
        have hne : σ⁻¹ v ≠ i := fun heq ↦ by
          have : σ i = v := by rw [← heq]; simp [σ]
          exact lt_irrefl _ (this ▸ hv.2)
        exact ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (lt_of_le_of_ne hge (fun hval ↦ hne (Fin.ext hval.symm))),
          by simpa [σ] using hv.2⟩
    rw [rightInv_def, hfilter, Finset.card_image_of_injective _ σ⁻¹.injective, hσi]
    exact card_filter_lt_nthVal hv_lt_card
  · rw [hs, ColoredMotzkinStep.labelBound_horiz1] at hr_lt
    have hpos_ne : (bianeRun μ i.val hk').openPos ≠ [] := fun hemp ↦ by
      rw [heqh, ← hinv.pos_len, hemp, List.length_nil] at hr_lt
      omega
    have htail_len : (bianeRun μ i.val hk').openPos.tail.length =
        μ.height ⟨i.val, Nat.lt_succ_of_le hk'⟩ - 1 := by
      rw [List.length_tail, hinv.pos_len]
    have hlbl : r ≤ (bianeRun μ i.val hk').openPos.tail.length := by
      rw [htail_len, ← heqh]; omega
    have hi_open : ⟨i.val, hk⟩ ∈ (bianeRun μ (i.val + 1) hk1).openPos := by
      simp [bianeRun_succ, hi_eq, hs, mem_listInsertAt]
    have hhead_eq : σ ((bianeRun μ i.val hk').openPos.headD i) = i :=
      ofWeightedMotzkinPath_of_assigned μ hk1 (by
        simp [bianeRun_succ, hi_eq, hs])
    have hmem_tail_iff : ∀ j : Fin n,
        j ∈ (bianeRun μ i.val hk').openPos.tail ↔ j.val < i.val ∧ i.val + 1 ≤ (σ j).val := by
      intro j
      cases hlist : (bianeRun μ i.val hk').openPos with
      | nil => exact absurd hlist hpos_ne
      | cons a t =>
        rw [List.tail_cons]
        constructor
        · intro hj
          have hj_open1 : j ∈ (bianeRun μ (i.val + 1) hk1).openPos := by
            simp [bianeRun_succ, hi_eq, hs, hlist, mem_listInsertAt, hj]
          exact ⟨((hmem_pos_iff j).mp (by simp [hlist, hj])).1,
            lt_ofWeightedMotzkinPath_of_mem_openPos μ hk1 hj_open1⟩
        · rintro ⟨hji, hij⟩
          have hmem := (hmem_pos_iff j).mpr ⟨hji, Nat.le_of_succ_le hij⟩
          rw [hlist, List.mem_cons] at hmem
          rcases hmem with rfl | hj
          · rw [hlist, List.headD_cons] at hhead_eq
            rw [hhead_eq] at hij
            omega
          · exact hj
    have hpw := bianeRun_pos_pairwise μ (n - (i.val + 1)) (i.val + 1) (by omega) hk1
    simp only [bianeRun_succ, hi_eq, hs, hr_def, bianeStepRun_horiz1] at hpw
    exact card_leftInv_insert μ hk _ _ hlbl hi_open hmem_tail_iff hpw
  · rw [hs, ColoredMotzkinStep.labelBound_horiz2] at hr_lt
    have hv_lt_card : r < (bianeRun μ i.val hk').openVal.card := by
      rw [hinv.val_card, ← heqh]; exact hr_lt
    have hσi : σ i = nthVal (bianeRun μ i.val hk').openVal r i :=
      ofWeightedMotzkinPath_of_assigned μ hk1 (by
        simp [bianeRun_succ, hi_eq, hs, hr_def])
    have hfilter :
        (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < σ i) =
          ((bianeRun μ i.val hk').openVal.filter fun v ↦ v < σ i).image (fun v ↦ σ⁻¹ v) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, hik, hσk⟩
        refine ⟨σ k, Finset.mem_filter.mpr ⟨(hmem_val_iff (σ k)).mpr ⟨?_, ?_⟩, hσk⟩,
          by simp [σ]⟩
        · exact lt_trans hσk (hσi ▸ hinv.val_lt _ (nthVal_mem hv_lt_card))
        · simp [Nat.le_of_lt hik, σ]
      · rintro ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        have hge := ((hmem_val_iff v).mp hv.1).2
        have hne : σ⁻¹ v ≠ i := fun heq ↦ by
          have : σ i = v := by rw [← heq]; simp [σ]
          exact lt_irrefl _ (this ▸ hv.2)
        exact ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (lt_of_le_of_ne hge (fun hval ↦ hne (Fin.ext hval.symm))),
          by simpa [σ] using hv.2⟩
    rw [rightInv_def, hfilter, Finset.card_image_of_injective _ σ⁻¹.injective, hσi]
    exact card_filter_lt_nthVal hv_lt_card
  · rw [hs, ColoredMotzkinStep.labelBound_horiz3] at hr_lt
    dsimp only; omega

end RightInverse

end Papers.arxiv_2406_16401
