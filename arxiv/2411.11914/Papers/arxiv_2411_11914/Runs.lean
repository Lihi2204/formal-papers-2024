module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hansen Shieh, Michael Yang, Ashley Yu,
   "Stack-Sorting with Dotted-Pattern-Avoiding Stacks", arXiv:2411.11914 (v2),
   https://arxiv.org/abs/2411.11914. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import Mathlib.Data.List.TakeWhile
public import Papers.arxiv_2411_11914.Basic

import Mathlib.Data.List.InsertIdx
import TauCeti.Data.Fin.Basic

/-!
# Insertion, Peak and Valley Runs, and Run-Reversal Formulas

Operations (`incWord`, `insPerm`, `insEquiv`, `extendLast`), peak-run and valley-run
decompositions (`peakRuns`, `valleyRuns`), links to left-to-right records
(`Equiv.Perm.IsLeftToRightMaxAt`, `Equiv.Perm.IsLeftToRightMinAt`), and the run-reversal
characterizations of `s_{1\dot{2}}` and `s_{2\dot{1}}` for *Stack-Sorting with
Dotted-Pattern-Avoiding Stacks* (`arXiv:2411.11914v2`).

## Main declarations

- **Insertion and last-entry extension**: `incWord`, `insPerm`, `insEquiv`, `toWord_insPerm`,
  `extendLast`, `toWord_extendLast`, `exists_extendLast_of_apply_last`,
  `insPerm_castSucc_extendLast`.
- **Peak and valley runs**: `peakRuns`, `valleyRuns`, `flatten_peakRuns`, `flatten_valleyRuns`,
  `peakRuns_head_ge`, `valleyRuns_head_le`, `peakRuns_append_of_lt`, `valleyRuns_append_of_gt`,
  `peakRuns_map_strictMono`, `valleyRuns_map_strictMono`, `list_stackSort_map_strictMono`,
  `peakRuns_eq_of_decomp`, `valleyRuns_eq_of_decomp`, `head_mem_peakRuns_iff_lmax`,
  `head_mem_valleyRuns_iff_lmin`.
- **Run-reversal characterizations**: `dottedStackSortList_12_eq_flatten_map_reverse`,
  `toWord_oneDotTwoStackSort` (Proposition 3.1),
  `dottedStackSortList_21_eq_flatten_map_reverse`, `toWord_twoDotOneStackSort`
  (Proposition 3.5), `oneDotTwoStackSort_apply_last`,
  `twoDotOneStackSort_apply_last`, `oneDotTwoStackSort_extendLast`, `stackSort_extendLast`, and
  `oneDotTwoMachine_extendLast`.

## Source correspondence

Corresponds to `nutsandbolts.tex` and `tstacksortable.tex` (`arXiv:2411.11914v2`):
- `nutsandbolts.tex:2`: `incWord`, `insPerm`, `insEquiv`, `toWord_insPerm`.
- `nutsandbolts.tex:4,6`: `peakRuns`, `valleyRuns`, `flatten_peakRuns`, `flatten_valleyRuns`,
  `head_mem_peakRuns_iff_lmax`, `head_mem_valleyRuns_iff_lmin`.
- Proposition 3.1 (`tstacksortable.tex:3-14`): `toWord_oneDotTwoStackSort`.
- Proposition 3.5 (`tstacksortable.tex:63-74`): `toWord_twoDotOneStackSort`.
-/

public section

namespace Papers.arxiv_2411_11914

/-! ### 1. Increment, insertion, and fixing the last entry -/

section InsertionAndExtend

/-- Increment a permutation `ω : Equiv.Perm (Fin n)` by shifting entries into `Fin (n + 1)`
(`0`-indexed counterpart of `inc`). -/
def incWord {n : ℕ} (ω : Equiv.Perm (Fin n)) : List (Fin (n + 1)) :=
  ω.toWord.map Fin.succ

theorem incWord_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    incWord ω = ω.toWord.map Fin.succ := by rw [incWord]

@[simp] theorem length_incWord {n : ℕ} (ω : Equiv.Perm (Fin n)) : (incWord ω).length = n := by
  simp [incWord_def]

/-- `insPerm i ω` inserts the minimum element `0` at position `i : Fin (n + 1)` into the
incremented permutation `Fin.succ ∘ ω` (`0`-indexed counterpart of `\mathrm{ins}_i(\pi)`). -/
def insPerm {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.insertNth i 0 (fun j ↦ (ω j).succ)
  invFun := Fin.cons i (fun y ↦ i.succAbove (ω.symm y))
  left_inv x := by
    refine Fin.succAboveCases i ?_ ?_ x
    · simp
    · intro j; simp
  right_inv y := by
    refine Fin.cases ?_ ?_ y
    · simp
    · intro r; simp

@[simp] theorem insPerm_apply_self {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) :
    insPerm i ω i = 0 := by simp [insPerm]

@[simp] theorem insPerm_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n))
    (j : Fin n) : insPerm i ω (i.succAbove j) = (ω j).succ := by simp [insPerm]

@[simp] theorem insPerm_symm_zero {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) :
    (insPerm i ω).symm 0 = i := by simp [insPerm]

@[simp] theorem insPerm_symm_succ {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n))
    (y : Fin n) : (insPerm i ω).symm y.succ = i.succAbove (ω.symm y) := by simp [insPerm]

private def removeAt {n : ℕ} (i x : Fin (n + 1)) (hx : x ≠ i) : Fin n :=
  if _ : x.val < i.val then
    ⟨x.val, by have := i.isLt; omega⟩
  else
    ⟨x.val - 1, by
      have hxlt := x.isLt
      have hne : x.val ≠ i.val := fun heq ↦ hx (Fin.ext heq)
      omega⟩

private lemma succAbove_removeAt {n : ℕ} (i x : Fin (n + 1)) (hx : x ≠ i) :
    i.succAbove (removeAt i x hx) = x := by
  have hne : x.val ≠ i.val := fun heq ↦ hx (Fin.ext heq)
  ext
  rw [Fin.val_succAbove]
  dsimp only [removeAt]
  by_cases h1 : x.val < i.val
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    split_ifs with h2
    · exfalso; change x.val - 1 < i.val at h2; omega
    · omega

private lemma removeAt_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (hx : i.succAbove j ≠ i := Fin.succAbove_ne i j) :
    removeAt i (i.succAbove j) hx = j := by
  have hval := Fin.val_succAbove i j
  ext
  dsimp only [removeAt]
  split_ifs with h1 <;> dsimp only <;> simp only [hval] at h1 ⊢ <;> split_ifs at h1 ⊢ <;> omega

/-- Canonical equivalence `Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1))`
induced by `(i, ω) ↦ insPerm i ω`. -/
def insEquiv (n : ℕ) : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := insPerm p.1 p.2
  invFun σ :=
    let i := σ.symm 0
    (i,
      { toFun := fun j ↦ (σ (i.succAbove j)).pred (fun h ↦
          Fin.succAbove_ne i j (σ.injective (h.trans (σ.apply_symm_apply 0).symm)))
        invFun := fun y ↦ removeAt i (σ.symm y.succ) (fun h ↦
          Fin.succ_ne_zero y (by simpa [i] using congrArg σ h))
        left_inv := fun j ↦ by
          simp only [Fin.succ_pred, Equiv.symm_apply_apply]
          exact removeAt_succAbove i j
        right_inv := fun y ↦ by
          have hne : σ.symm y.succ ≠ i := fun h ↦
            Fin.succ_ne_zero y (by simpa [i] using congrArg σ h)
          have hsa : i.succAbove (removeAt i (σ.symm y.succ) hne) = σ.symm y.succ :=
            succAbove_removeAt i (σ.symm y.succ) hne
          ext
          simp [hsa] })
  left_inv := fun ⟨i, ω⟩ ↦ by
    ext
    · simp
    · rename_i j
      simp
  right_inv σ := by
    ext x
    let i := σ.symm 0
    refine Fin.succAboveCases i ?_ ?_ x
    · simp [i]
    · intro j
      have hne : σ (i.succAbove j) ≠ 0 := fun h ↦
        Fin.succAbove_ne i j (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
      simp [i, Fin.succ_pred _ hne]

@[simp] theorem insEquiv_apply (n : ℕ) (p : Fin (n + 1) × Equiv.Perm (Fin n)) :
    insEquiv n p = insPerm p.1 p.2 := by simp [insEquiv]

/-- The one-line word of `insPerm i ω` equals `(ω.toWord.map Fin.succ).insertIdx i.val 0`. -/
theorem toWord_insPerm {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) :
    (insPerm i ω).toWord = (ω.toWord.map Fin.succ).insertIdx i.val 0 := by
  have hi_le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hlen : ((ω.toWord.map Fin.succ).insertIdx i.val 0).length = n + 1 := by
    rw [List.length_insertIdx]
    simp [hi_le]
  refine List.ext_getElem (by simpa using hlen.symm) fun k hk _ ↦ ?_
  have hk_n : k < n + 1 := by simpa using hk
  rw [Equiv.Perm.getElem_toWord]
  rcases lt_trichotomy k i.val with hlt | rfl | hgt
  · rw [List.getElem_insertIdx_of_lt (by omega)]
    simp only [List.getElem_map, Equiv.Perm.getElem_toWord]
    have hidx : (⟨k, hk_n⟩ : Fin (n + 1)) = i.succAbove ⟨k, by omega⟩ := by
      ext; rw [Fin.val_succAbove]; simp [hlt]
    rw [hidx, insPerm_apply_succAbove]
  · rw [List.getElem_insertIdx_self (by omega)]
    have hidx : (⟨i.val, hk_n⟩ : Fin (n + 1)) = i := Fin.ext rfl
    rw [hidx, insPerm_apply_self]
  · rw [List.getElem_insertIdx_of_gt hgt]
    simp only [List.getElem_map, Equiv.Perm.getElem_toWord]
    have hidx : (⟨k, hk_n⟩ : Fin (n + 1)) = i.succAbove ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.val_succAbove]
      have hnot : ¬ k - 1 < i.val := by omega
      simp [hnot]; omega
    rw [hidx, insPerm_apply_succAbove]

/-- Extend `ω : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing `Fin.last n`. -/
def extendLast {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j ↦ (ω j).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun j ↦ (ω.symm j).castSucc)
  left_inv x := by refine Fin.lastCases ?_ ?_ x <;> simp
  right_inv y := by refine Fin.lastCases ?_ ?_ y <;> simp

@[simp] theorem extendLast_castSucc {n : ℕ} (ω : Equiv.Perm (Fin n)) (j : Fin n) :
    extendLast ω j.castSucc = (ω j).castSucc := by simp [extendLast]

@[simp] theorem extendLast_last {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    extendLast ω (Fin.last n) = Fin.last n := by simp [extendLast]

@[simp] theorem extendLast_symm_castSucc {n : ℕ} (ω : Equiv.Perm (Fin n)) (j : Fin n) :
    (extendLast ω).symm j.castSucc = (ω.symm j).castSucc := by simp [extendLast]

@[simp] theorem extendLast_symm_last {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (extendLast ω).symm (Fin.last n) = Fin.last n := by simp [extendLast]

@[simp] theorem extendLast_one (n : ℕ) : extendLast (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; refine Fin.lastCases ?_ ?_ x <;> simp

theorem extendLast_injective {n : ℕ} : Function.Injective (extendLast (n := n)) := by
  intro ω₁ ω₂ h
  ext j
  have := congrArg (fun σ ↦ (σ j.castSucc).val) h
  simpa using this

/-- Every permutation fixing `Fin.last n` is of the form `extendLast σ`. -/
theorem exists_extendLast_of_apply_last {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hlast : ω (Fin.last n) = Fin.last n) : ∃ σ : Equiv.Perm (Fin n), ω = extendLast σ := by
  have hsymm : ω.symm (Fin.last n) = Fin.last n := by
    apply ω.injective; simpa using hlast.symm
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ (ω j.castSucc).castPred (fun h ↦
        Fin.castSucc_ne_last j (ω.injective (h.trans hlast.symm)))
      invFun := fun j ↦ (ω.symm j.castSucc).castPred (fun h ↦
        Fin.castSucc_ne_last j (ω.symm.injective (h.trans hsymm.symm)))
      left_inv := fun j ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  refine ⟨σ, ?_⟩
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [hlast]
  · intro j; simp [σ]

theorem toWord_extendLast {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (extendLast ω).toWord = ω.toWord.map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hk_n : k < n + 1 := by simpa using hk
  rw [Equiv.Perm.getElem_toWord]
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp [hkn])]
    simp only [List.getElem_map, Equiv.Perm.getElem_toWord]
    have hidx : (⟨k, hk_n⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).castSucc := rfl
    rw [hidx, extendLast_castSucc]
  · have hkeq : k = n := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, Equiv.Perm.length_toWord, hkeq, Nat.sub_self,
      List.getElem_singleton]
    exact extendLast_last ω

/-- Inserting `0` before the last position commutes with `extendLast`. -/
theorem insPerm_castSucc_extendLast {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) :
    insPerm i.castSucc (extendLast ω) = extendLast (insPerm i ω) := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · have hlast : Fin.last (n + 1) = i.castSucc.succAbove (Fin.last n) := by
      ext
      rw [Fin.val_succAbove]
      split_ifs with hlt
      · exfalso; change n < i.val at hlt; omega
      · rfl
    rw [hlast, insPerm_apply_succAbove, extendLast_last, ← hlast, extendLast_last]
    rfl
  · intro y
    refine Fin.succAboveCases i ?_ ?_ y
    · simp
    · intro j
      have hsa : (i.succAbove j).castSucc = i.castSucc.succAbove j.castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succAbove]
      rw [extendLast_castSucc, insPerm_apply_succAbove, hsa, insPerm_apply_succAbove,
        extendLast_castSucc]
      simp

end InsertionAndExtend

/-! ### 2. Peak runs and valley runs -/

section PeakAndValleyRuns

/-- Partition a list `l : List α` into its left-to-right peak runs `P_1, ..., P_k`. -/
def peakRuns {α : Type*} [LinearOrder α] : List α → List (List α)
  | [] => []
  | x :: xs =>
    (x :: xs.takeWhile (· ≤ x)) :: peakRuns (xs.dropWhile (· ≤ x))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Partition a list `l : List α` into its left-to-right valley runs `V_1, ..., V_k`. -/
def valleyRuns {α : Type*} [LinearOrder α] : List α → List (List α)
  | [] => []
  | x :: xs =>
    (x :: xs.takeWhile (x ≤ ·)) :: valleyRuns (xs.dropWhile (x ≤ ·))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

@[simp] theorem peakRuns_nil {α : Type*} [LinearOrder α] :
    peakRuns ([] : List α) = [] := by
  rw [peakRuns]

@[simp] theorem valleyRuns_nil {α : Type*} [LinearOrder α] :
    valleyRuns ([] : List α) = [] := by
  rw [valleyRuns]

theorem peakRuns_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    peakRuns (x :: xs) = (x :: xs.takeWhile (· ≤ x)) :: peakRuns (xs.dropWhile (· ≤ x)) := by
  conv_lhs => rw [peakRuns]

theorem valleyRuns_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    valleyRuns (x :: xs) = (x :: xs.takeWhile (x ≤ ·)) :: valleyRuns (xs.dropWhile (x ≤ ·)) := by
  conv_lhs => rw [valleyRuns]

/-- Flattening `peakRuns l` recovers `l`. -/
@[simp] theorem flatten_peakRuns {α : Type*} [LinearOrder α] (l : List α) :
    (peakRuns l).flatten = l := by
  match l with
  | [] => simp
  | x :: xs =>
    rw [peakRuns_cons, List.flatten_cons, flatten_peakRuns]
    simp [List.takeWhile_append_dropWhile]
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Flattening `valleyRuns l` recovers `l`. -/
@[simp] theorem flatten_valleyRuns {α : Type*} [LinearOrder α] (l : List α) :
    (valleyRuns l).flatten = l := by
  match l with
  | [] => simp
  | x :: xs =>
    rw [valleyRuns_cons, List.flatten_cons, flatten_valleyRuns]
    simp [List.takeWhile_append_dropWhile]
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Every peak run in `peakRuns l` is nonempty, begins with its maximum element, and every entry
in the run is at most that head. -/
theorem peakRuns_head_ge {α : Type*} [LinearOrder α] {l : List α} :
    ∀ r ∈ peakRuns l, ∃ p ps, r = p :: ps ∧ ∀ y ∈ ps, y ≤ p := by
  match l with
  | [] => simp
  | x :: xs =>
    intro r hr
    rw [peakRuns_cons, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · refine ⟨x, xs.takeWhile (· ≤ x), rfl, fun y hy ↦ ?_⟩
      exact of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (z ≤ x)) xs y hy)
    · exact peakRuns_head_ge r hr'
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Every valley run in `valleyRuns l` is nonempty, begins with its minimum element, and every
entry in the run is at least that head. -/
theorem valleyRuns_head_le {α : Type*} [LinearOrder α] {l : List α} :
    ∀ r ∈ valleyRuns l, ∃ v vs, r = v :: vs ∧ ∀ y ∈ vs, v ≤ y := by
  match l with
  | [] => simp
  | x :: xs =>
    intro r hr
    rw [valleyRuns_cons, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · refine ⟨x, xs.takeWhile (x ≤ ·), rfl, fun y hy ↦ ?_⟩
      exact of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (x ≤ z)) xs y hy)
    · exact valleyRuns_head_le r hr'
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

theorem peakRuns_ne_nil_of_mem {α : Type*} [LinearOrder α] {l r : List α}
    (hr : r ∈ peakRuns l) : r ≠ [] := by
  obtain ⟨p, ps, rfl, _⟩ := peakRuns_head_ge r hr
  exact List.cons_ne_nil p ps

theorem valleyRuns_ne_nil_of_mem {α : Type*} [LinearOrder α] {l r : List α}
    (hr : r ∈ valleyRuns l) : r ≠ [] := by
  obtain ⟨v, vs, rfl, _⟩ := valleyRuns_head_le r hr
  exact List.cons_ne_nil v vs

private lemma mem_of_takeWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : x ∈ l := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]
  exact List.mem_append_left _ h

private lemma mem_of_dropWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.dropWhile p) : x ∈ l := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]
  exact List.mem_append_right _ h

private lemma head_dropWhile_false {α : Type*} (p : α → Bool) {l : List α} {q : α} {qs : List α}
    (h : l.dropWhile p = q :: qs) : p q = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.dropWhile_cons] at h
    cases hpa : p a
    · simp only [hpa] at h; cases h; exact hpa
    · simp only [hpa] at h; exact ih h

private lemma takeWhile_append_of_false {α : Type*} (p : α → Bool) (a : List α) {y : α}
    (ys : List α) (hy : p y = false) :
    (a ++ y :: ys).takeWhile p = a.takeWhile p := by
  induction a with
  | nil => simp [hy]
  | cons x xs ih =>
    cases hpx : p x
    · simp [hpx]
    · simp [hpx, ih]

private lemma dropWhile_append_of_false {α : Type*} (p : α → Bool) (a : List α) {y : α}
    (ys : List α) (hy : p y = false) :
    (a ++ y :: ys).dropWhile p = a.dropWhile p ++ y :: ys := by
  induction a with
  | nil => simp [hy]
  | cons x xs ih =>
    cases hpx : p x
    · simp [hpx]
    · simp [hpx, ih]

/-- A list whose head is at least all its remaining elements forms a single peak run. -/
theorem peakRuns_single {α : Type*} [LinearOrder α] {x : α} {xs : List α}
    (h : ∀ y ∈ xs, y ≤ x) : peakRuns (x :: xs) = [x :: xs] := by
  have htw : xs.takeWhile (· ≤ x) = xs :=
    List.takeWhile_eq_self_iff.mpr fun y hy ↦ decide_eq_true (h y hy)
  have hdw : xs.dropWhile (· ≤ x) = [] :=
    List.dropWhile_eq_nil_iff.mpr fun y hy ↦ decide_eq_true (h y hy)
  rw [peakRuns_cons, htw, hdw, peakRuns_nil]

/-- A list whose head is at most all its remaining elements forms a single valley run. -/
theorem valleyRuns_single {α : Type*} [LinearOrder α] {x : α} {xs : List α}
    (h : ∀ y ∈ xs, x ≤ y) : valleyRuns (x :: xs) = [x :: xs] := by
  have htw : xs.takeWhile (x ≤ ·) = xs :=
    List.takeWhile_eq_self_iff.mpr fun y hy ↦ decide_eq_true (h y hy)
  have hdw : xs.dropWhile (x ≤ ·) = [] :=
    List.dropWhile_eq_nil_iff.mpr fun y hy ↦ decide_eq_true (h y hy)
  rw [valleyRuns_cons, htw, hdw, valleyRuns_nil]

/-- If `y` exceeds every element of `a`, then `peakRuns` splits at `y :: ys`. -/
theorem peakRuns_append_of_lt {α : Type*} [LinearOrder α] (a : List α) {y : α} (ys : List α)
    (hlt : ∀ x ∈ a, x < y) : peakRuns (a ++ y :: ys) = peakRuns a ++ peakRuns (y :: ys) := by
  match a with
  | [] => simp
  | x :: xs =>
    have hxy : x < y := hlt x List.mem_cons_self
    have hyf : decide (y ≤ x) = false := decide_eq_false (not_le_of_gt hxy)
    rw [List.cons_append, peakRuns_cons, peakRuns_cons,
      takeWhile_append_of_false _ xs ys hyf, dropWhile_append_of_false _ xs ys hyf,
      List.cons_append]
    congr 1
    exact peakRuns_append_of_lt (xs.dropWhile (· ≤ x)) ys fun z hz ↦
      hlt z (List.mem_cons_of_mem x (mem_of_dropWhile hz))
termination_by a.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- If `y` is strictly less than every element of `a`, then `valleyRuns` splits at `y :: ys`. -/
theorem valleyRuns_append_of_gt {α : Type*} [LinearOrder α] (a : List α) {y : α} (ys : List α)
    (hgt : ∀ x ∈ a, y < x) : valleyRuns (a ++ y :: ys) = valleyRuns a ++ valleyRuns (y :: ys) := by
  match a with
  | [] => simp
  | x :: xs =>
    have hyx : y < x := hgt x List.mem_cons_self
    have hyf : decide (x ≤ y) = false := decide_eq_false (not_le_of_gt hyx)
    rw [List.cons_append, valleyRuns_cons, valleyRuns_cons,
      takeWhile_append_of_false _ xs ys hyf, dropWhile_append_of_false _ xs ys hyf,
      List.cons_append]
    congr 1
    exact valleyRuns_append_of_gt (xs.dropWhile (x ≤ ·)) ys fun z hz ↦
      hgt z (List.mem_cons_of_mem x (mem_of_dropWhile hz))
termination_by a.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

theorem peakRuns_append_singleton_of_gt {α : Type*} [LinearOrder α] (a : List α) {y : α}
    (hlt : ∀ x ∈ a, x < y) : peakRuns (a ++ [y]) = peakRuns a ++ [[y]] := by
  simpa [peakRuns_single] using peakRuns_append_of_lt a [] hlt

theorem valleyRuns_append_singleton_of_lt {α : Type*} [LinearOrder α] (a : List α) {y : α}
    (hgt : ∀ x ∈ a, y < x) : valleyRuns (a ++ [y]) = valleyRuns a ++ [[y]] := by
  simpa [valleyRuns_single] using valleyRuns_append_of_gt a [] hgt

private lemma takeWhile_map_strictMono {α β : Type*}
    {f : α → β} (p : α → Bool) (q : β → Bool) (hpq : ∀ a, q (f a) = p a) (l : List α) :
    (l.map f).takeWhile q = (l.takeWhile p).map f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.takeWhile_cons, hpq]
    cases p a <;> simp [ih]

private lemma dropWhile_map_strictMono {α β : Type*}
    {f : α → β} (p : α → Bool) (q : β → Bool) (hpq : ∀ a, q (f a) = p a) (l : List α) :
    (l.map f).dropWhile q = (l.dropWhile p).map f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.dropWhile_cons, hpq]
    cases p a <;> simp [ih]

/-- Applying a strictly monotone map commutes with `peakRuns`. -/
theorem peakRuns_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (l : List α) :
    peakRuns (l.map f) = (peakRuns l).map (List.map f) := by
  match l with
  | [] => simp
  | x :: xs =>
    have hpq : ∀ a, decide (f a ≤ f x) = decide (a ≤ x) := fun a ↦ by simp [hf.le_iff_le]
    rw [List.map_cons, peakRuns_cons, peakRuns_cons, List.map_cons,
      takeWhile_map_strictMono _ _ hpq xs, dropWhile_map_strictMono _ _ hpq xs,
      peakRuns_map_strictMono hf]
    rfl
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Applying a strictly monotone map commutes with `valleyRuns`. -/
theorem valleyRuns_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (l : List α) :
    valleyRuns (l.map f) = (valleyRuns l).map (List.map f) := by
  match l with
  | [] => simp
  | x :: xs =>
    have hpq : ∀ a, decide (f x ≤ f a) = decide (x ≤ a) := fun a ↦ by simp [hf.le_iff_le]
    rw [List.map_cons, valleyRuns_cons, valleyRuns_cons, List.map_cons,
      takeWhile_map_strictMono _ _ hpq xs, dropWhile_map_strictMono _ _ hpq xs,
      valleyRuns_map_strictMono hf]
    rfl
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Applying a strictly monotone map commutes with West's `List.stackSort`. -/
theorem list_stackSort_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (l : List α) :
    (l.map f).stackSort = l.stackSort.map f := by
  match l with
  | [] => simp
  | a :: t =>
    obtain ⟨L, m, R, hsp⟩ := List.splitMax_ne_nil (List.cons_ne_nil a t)
    have hLlen : L.length < (a :: t).length := List.splitMax_left_length_lt hsp
    have hRlen : R.length < (a :: t).length := List.splitMax_right_length_lt hsp
    have hdecomp := List.splitMax_append_eq hsp
    have hmap : (a :: t).map f = L.map f ++ f m :: R.map f := by
      rw [← hdecomp, List.map_append, List.map_cons]
    rw [hmap, List.stackSort_append_max_append (L.map f) (R.map f) (f m)
        (fun x hx ↦ by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hf (List.splitMax_left_lt hsp hu))
        (fun x hx ↦ by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          exact hf.monotone (List.splitMax_right_le hsp hu)),
      List.stackSort_eq_of_splitMax hsp, List.map_append, List.map_append, List.map_singleton,
      list_stackSort_map_strictMono hf L, list_stackSort_map_strictMono hf R]
termination_by l.length
decreasing_by all_goals (simp_wf; simp only [List.length_cons] at hLlen hRlen; omega)

/-- Uniqueness of peak-run decomposition: if nonempty runs `rs` have strictly increasing heads
and each entry in every run is at most its head, then `peakRuns rs.flatten = rs`. -/
theorem peakRuns_eq_of_decomp {α : Type*} [LinearOrder α] (rs : List (List α))
    (hne : ∀ r ∈ rs, r ≠ [])
    (hhead : ∀ (i : ℕ) (hi : i < rs.length) (x : α), x ∈ rs[i] →
      x ≤ rs[i].head (hne _ (List.getElem_mem hi)))
    (hchain : ∀ (i j : ℕ) (hi : i < j) (hj : j < rs.length),
      rs[i].head (hne _ (List.getElem_mem (lt_trans hi hj))) <
        rs[j].head (hne _ (List.getElem_mem hj))) :
    peakRuns rs.flatten = rs := by
  induction rs with
  | nil => simp
  | cons r rs' ih =>
    cases r with
    | nil => exact absurd rfl (hne [] List.mem_cons_self)
    | cons p ps =>
      cases rs' with
      | nil =>
        simpa using peakRuns_single fun y hy ↦
          hhead 0 (by simp) y (List.mem_cons_of_mem p hy)
      | cons r' rs'' =>
        cases r' with
        | nil => exact absurd rfl (hne [] (by simp))
        | cons q qs =>
          have hpq : p < q := hchain 0 1 (by omega) (by simp)
          have hall : ∀ x ∈ p :: ps, x < q := fun x hx ↦
            lt_of_le_of_lt (hhead 0 (by simp) x hx) hpq
          have hfl : ((p :: ps) :: (q :: qs) :: rs'').flatten =
              (p :: ps) ++ q :: (qs ++ rs''.flatten) := by simp
          rw [hfl, peakRuns_append_of_lt (p :: ps) (qs ++ rs''.flatten) hall,
            peakRuns_single fun y hy ↦ hhead 0 (by simp) y (List.mem_cons_of_mem p hy),
            List.singleton_append]
          congr 1
          exact ih (fun r hr ↦ hne r (List.mem_cons_of_mem _ hr))
            (fun i hi x hx ↦ hhead (i + 1) (by simpa using Nat.succ_lt_succ hi) x hx)
            (fun i j hij hj ↦
              hchain (i + 1) (j + 1) (Nat.succ_lt_succ hij) (by simpa using Nat.succ_lt_succ hj))

/-- Uniqueness of valley-run decomposition: if nonempty runs `rs` have strictly decreasing heads
and each entry in every run is at least its head, then `valleyRuns rs.flatten = rs`. -/
theorem valleyRuns_eq_of_decomp {α : Type*} [LinearOrder α] (rs : List (List α))
    (hne : ∀ r ∈ rs, r ≠ [])
    (hhead : ∀ (i : ℕ) (hi : i < rs.length) (x : α), x ∈ rs[i] →
      rs[i].head (hne _ (List.getElem_mem hi)) ≤ x)
    (hchain : ∀ (i j : ℕ) (hi : i < j) (hj : j < rs.length),
      rs[j].head (hne _ (List.getElem_mem hj)) <
        rs[i].head (hne _ (List.getElem_mem (lt_trans hi hj)))) :
    valleyRuns rs.flatten = rs := by
  induction rs with
  | nil => simp
  | cons r rs' ih =>
    cases r with
    | nil => exact absurd rfl (hne [] List.mem_cons_self)
    | cons v vs =>
      cases rs' with
      | nil =>
        simpa using valleyRuns_single fun y hy ↦
          hhead 0 (by simp) y (List.mem_cons_of_mem v hy)
      | cons r' rs'' =>
        cases r' with
        | nil => exact absurd rfl (hne [] (by simp))
        | cons w ws =>
          have hwv : w < v := hchain 0 1 (by omega) (by simp)
          have hall : ∀ x ∈ v :: vs, w < x := fun x hx ↦
            lt_of_lt_of_le hwv (hhead 0 (by simp) x hx)
          have hfl : ((v :: vs) :: (w :: ws) :: rs'').flatten =
              (v :: vs) ++ w :: (ws ++ rs''.flatten) := by simp
          rw [hfl, valleyRuns_append_of_gt (v :: vs) (ws ++ rs''.flatten) hall,
            valleyRuns_single fun y hy ↦ hhead 0 (by simp) y (List.mem_cons_of_mem v hy),
            List.singleton_append]
          congr 1
          exact ih (fun r hr ↦ hne r (List.mem_cons_of_mem _ hr))
            (fun i hi x hx ↦ hhead (i + 1) (by simpa using Nat.succ_lt_succ hi) x hx)
            (fun i j hij hj ↦
              hchain (i + 1) (j + 1) (Nat.succ_lt_succ hij) (by simpa using Nat.succ_lt_succ hj))

private lemma head_mem_peakRuns_iff_lmax_list {α : Type*} [LinearOrder α] (l : List α) (v : α) :
    v ∈ (peakRuns l).filterMap List.head? ↔
      ∃ (k : ℕ) (hk : k < l.length),
        l[k] = v ∧ ∀ (j : ℕ) (hj : j < k), l[j]'(lt_trans hj hk) < v := by
  match l with
  | [] => simp
  | x :: xs =>
    let r := xs.takeWhile (· ≤ x)
    let rest := xs.dropWhile (· ≤ x)
    have hsplit : xs = r ++ rest :=
      (List.takeWhile_append_dropWhile (p := fun z ↦ decide (z ≤ x)) (l := xs)).symm
    have hr_le : ∀ y ∈ r, y ≤ x := fun y hy ↦
      of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (z ≤ x)) xs y hy)
    rw [peakRuns_cons, List.filterMap_cons]
    simp only [List.head?_cons, List.mem_cons]
    rw [head_mem_peakRuns_iff_lmax_list rest v]
    constructor
    · rintro (rfl | ⟨k, hk, hkv, hmax⟩)
      · exact ⟨0, Nat.zero_lt_succ _, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      · have hlen_k : 1 + r.length + k < (x :: xs).length := by
          rw [List.length_cons, hsplit, List.length_append]; omega
        have hxv : x < v := by
          cases hrest : rest with
          | nil => rw [hrest] at hk; exact absurd hk (Nat.not_lt_zero _)
          | cons q qs =>
            have hqx : x < q := lt_of_not_ge (of_decide_eq_false
              (head_dropWhile_false (fun z ↦ decide (z ≤ x)) hrest))
            by_cases hk0 : k = 0
            · subst hk0; simp only [hrest, List.getElem_cons_zero] at hkv; exact hkv ▸ hqx
            · have h0lt : 0 < k := Nat.pos_of_ne_zero hk0
              have hqv : q < v := by
                have := hmax 0 h0lt; simpa [hrest] using this
              exact lt_trans hqx hqv
        refine ⟨1 + r.length + k, hlen_k, ?_, fun j hj ↦ ?_⟩
        · simp only [show 1 + r.length + k = (r.length + k) + 1 by omega, List.getElem_cons_succ,
            hsplit]
          rw [List.getElem_append_right (by omega)]
          simpa [Nat.add_sub_cancel_left] using hkv
        · by_cases hj0 : j = 0
          · subst hj0; simpa using hxv
          · by_cases hjr : j ≤ r.length
            · have hj1 : j - 1 < r.length := by omega
              have hval : (x :: xs)[j]'(lt_trans hj hlen_k) = r[j - 1]'hj1 := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [List.getElem_cons_succ, hsplit]
                exact List.getElem_append_left hj1
              rw [hval]
              exact lt_of_le_of_lt (hr_le _ (List.getElem_mem hj1)) hxv
            · have hj' : j - (1 + r.length) < k := by omega
              have hval : (x :: xs)[j]'(lt_trans hj hlen_k) =
                  rest[j - (1 + r.length)]'(lt_trans hj' hk) := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [List.getElem_cons_succ, hsplit]
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rw [hval]
              exact hmax (j - (1 + r.length)) hj'
    · rintro ⟨k, hk, hkv, hmax⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl hkv.symm
      · by_cases hkr : k ≤ r.length
        · exfalso
          have hk1 : k - 1 < r.length := by omega
          have hval : (x :: xs)[k]'hk = r[k - 1]'hk1 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp only [List.getElem_cons_succ, hsplit]
            exact List.getElem_append_left hk1
          have h0lt : x < v := by simpa using hmax 0 (Nat.pos_of_ne_zero hk0)
          rw [← hkv, hval] at h0lt
          exact not_le_of_gt h0lt (hr_le _ (List.getElem_mem hk1))
        · refine Or.inr ⟨k - (1 + r.length), ?_, ?_, fun j hj ↦ ?_⟩
          · rw [List.length_cons, hsplit, List.length_append] at hk; omega
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp only [List.getElem_cons_succ, hsplit] at hkv
            rw [List.getElem_append_right (by omega)] at hkv
            simpa [show m + 1 - (1 + r.length) = m - r.length by omega] using hkv
          · have hj' : 1 + r.length + j < k := by omega
            have := hmax (1 + r.length + j) hj'
            simp only [show 1 + r.length + j = (r.length + j) + 1 by omega,
              List.getElem_cons_succ, hsplit] at this
            rw [List.getElem_append_right (by omega)] at this
            simpa [Nat.add_sub_cancel_left] using this
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

private lemma head_mem_valleyRuns_iff_lmin_list {α : Type*} [LinearOrder α] (l : List α) (v : α) :
    v ∈ (valleyRuns l).filterMap List.head? ↔
      ∃ (k : ℕ) (hk : k < l.length),
        l[k] = v ∧ ∀ (j : ℕ) (hj : j < k), v < l[j]'(lt_trans hj hk) := by
  match l with
  | [] => simp
  | x :: xs =>
    let r := xs.takeWhile (x ≤ ·)
    let rest := xs.dropWhile (x ≤ ·)
    have hsplit : xs = r ++ rest :=
      (List.takeWhile_append_dropWhile (p := fun z ↦ decide (x ≤ z)) (l := xs)).symm
    have hr_ge : ∀ y ∈ r, x ≤ y := fun y hy ↦
      of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (x ≤ z)) xs y hy)
    rw [valleyRuns_cons, List.filterMap_cons]
    simp only [List.head?_cons, List.mem_cons]
    rw [head_mem_valleyRuns_iff_lmin_list rest v]
    constructor
    · rintro (rfl | ⟨k, hk, hkv, hmin⟩)
      · exact ⟨0, Nat.zero_lt_succ _, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      · have hlen_k : 1 + r.length + k < (x :: xs).length := by
          rw [List.length_cons, hsplit, List.length_append]; omega
        have hvx : v < x := by
          cases hrest : rest with
          | nil => rw [hrest] at hk; exact absurd hk (Nat.not_lt_zero _)
          | cons q qs =>
            have hqx : q < x := lt_of_not_ge (of_decide_eq_false
              (head_dropWhile_false (fun z ↦ decide (x ≤ z)) hrest))
            by_cases hk0 : k = 0
            · subst hk0; simp only [hrest, List.getElem_cons_zero] at hkv; exact hkv ▸ hqx
            · have h0lt : 0 < k := Nat.pos_of_ne_zero hk0
              have hvq : v < q := by
                have := hmin 0 h0lt; simpa [hrest] using this
              exact lt_trans hvq hqx
        refine ⟨1 + r.length + k, hlen_k, ?_, fun j hj ↦ ?_⟩
        · simp only [show 1 + r.length + k = (r.length + k) + 1 by omega, List.getElem_cons_succ,
            hsplit]
          rw [List.getElem_append_right (by omega)]
          simpa [Nat.add_sub_cancel_left] using hkv
        · by_cases hj0 : j = 0
          · subst hj0; simpa using hvx
          · by_cases hjr : j ≤ r.length
            · have hj1 : j - 1 < r.length := by omega
              have hval : (x :: xs)[j]'(lt_trans hj hlen_k) = r[j - 1]'hj1 := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [List.getElem_cons_succ, hsplit]
                exact List.getElem_append_left hj1
              rw [hval]
              exact lt_of_lt_of_le hvx (hr_ge _ (List.getElem_mem hj1))
            · have hj' : j - (1 + r.length) < k := by omega
              have hval : (x :: xs)[j]'(lt_trans hj hlen_k) =
                  rest[j - (1 + r.length)]'(lt_trans hj' hk) := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [List.getElem_cons_succ, hsplit]
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rw [hval]
              exact hmin (j - (1 + r.length)) hj'
    · rintro ⟨k, hk, hkv, hmin⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl hkv.symm
      · by_cases hkr : k ≤ r.length
        · exfalso
          have hk1 : k - 1 < r.length := by omega
          have hval : (x :: xs)[k]'hk = r[k - 1]'hk1 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp only [List.getElem_cons_succ, hsplit]
            exact List.getElem_append_left hk1
          have hvx : v < x := by simpa using hmin 0 (Nat.pos_of_ne_zero hk0)
          rw [← hkv, hval] at hvx
          exact not_le_of_gt hvx (hr_ge _ (List.getElem_mem hk1))
        · refine Or.inr ⟨k - (1 + r.length), ?_, ?_, fun j hj ↦ ?_⟩
          · rw [List.length_cons, hsplit, List.length_append] at hk; omega
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp only [List.getElem_cons_succ, hsplit] at hkv
            rw [List.getElem_append_right (by omega)] at hkv
            simpa [show m + 1 - (1 + r.length) = m - r.length by omega] using hkv
          · have hj' : 1 + r.length + j < k := by omega
            have := hmin (1 + r.length + j) hj'
            simp only [show 1 + r.length + j = (r.length + j) + 1 by omega,
              List.getElem_cons_succ, hsplit] at this
            rw [List.getElem_append_right (by omega)] at this
            simpa [Nat.add_sub_cancel_left] using this
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- The heads of `peakRuns ω.toWord` are precisely the left-to-right maximum values of `ω`. -/
theorem head_mem_peakRuns_iff_lmax {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ (peakRuns ω.toWord).filterMap List.head? ↔
      ∃ i : Fin n, ω.IsLeftToRightMaxAt i ∧ ω i = v := by
  rw [head_mem_peakRuns_iff_lmax_list]
  constructor
  · rintro ⟨k, hk, hkv, hmax⟩
    have hkn : k < n := by simpa using hk
    have hkv' : ω ⟨k, hkn⟩ = v := by simpa [Equiv.Perm.getElem_toWord] using hkv
    refine ⟨⟨k, hkn⟩, fun j hj ↦ ?_, hkv'⟩
    rw [hkv']
    have := hmax j.val hj
    simpa [Equiv.Perm.getElem_toWord] using this
  · rintro ⟨i, hi, hiv⟩
    refine ⟨i.val, by simp, by simpa [Equiv.Perm.getElem_toWord] using hiv, fun j hj ↦ ?_⟩
    have := hi ⟨j, lt_trans hj i.isLt⟩ hj
    simpa [Equiv.Perm.getElem_toWord, hiv] using this

/-- The heads of `valleyRuns ω.toWord` are precisely the left-to-right minimum values of `ω`. -/
theorem head_mem_valleyRuns_iff_lmin {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ (valleyRuns ω.toWord).filterMap List.head? ↔
      ∃ i : Fin n, ω.IsLeftToRightMinAt i ∧ ω i = v := by
  rw [head_mem_valleyRuns_iff_lmin_list]
  constructor
  · rintro ⟨k, hk, hkv, hmin⟩
    have hkn : k < n := by simpa using hk
    have hkv' : ω ⟨k, hkn⟩ = v := by simpa [Equiv.Perm.getElem_toWord] using hkv
    refine ⟨⟨k, hkn⟩, fun j hj ↦ ?_, hkv'⟩
    rw [hkv']
    have := hmin j.val hj
    simpa [Equiv.Perm.getElem_toWord] using this
  · rintro ⟨i, hi, hiv⟩
    refine ⟨i.val, by simp, by simpa [Equiv.Perm.getElem_toWord] using hiv, fun j hj ↦ ?_⟩
    have := hi ⟨j, lt_trans hj i.isLt⟩ hj
    simpa [Equiv.Perm.getElem_toWord, hiv] using this

end PeakAndValleyRuns

/-! ### 3. Run-reversal characterizations (Propositions 3.1 and 3.5) -/

section RunReversalMaps

private lemma listAvoidsDotted_12_append_max {α : Type*} [LinearOrder α]
    {u : List α} {p : α} (hu : u ≠ []) (hlt : ∀ z ∈ u, z < p) :
    listAvoidsDotted dottedPattern1Dot2 (u ++ [p]) := by
  rw [listAvoidsDotted_dottedPattern1Dot2_iff]
  intro i
  have hlen : (u ++ [p]).length = u.length + 1 := by simp
  have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
  by_cases hi : i.val < u.length
  · refine ⟨⟨u.length, by omega⟩, Or.inl ⟨Fin.lt_def.mpr hi, ?_⟩⟩
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_left hi, List.getElem_append_right (le_refl _)]
    simpa using hlt u[i.val] (List.getElem_mem hi)
  · have hieq : i.val = u.length := by have := i.isLt; omega
    refine ⟨⟨0, by omega⟩, Or.inr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_left hupos, List.getElem_append_right (by omega)]
    simpa [hieq] using hlt u[0] (List.getElem_mem hupos)

private lemma listAvoidsDotted_21_append_min {α : Type*} [LinearOrder α]
    {u : List α} {v : α} (hu : u ≠ []) (hgt : ∀ z ∈ u, v < z) :
    listAvoidsDotted dottedPattern2Dot1 (u ++ [v]) := by
  rw [listAvoidsDotted_dottedPattern2Dot1_iff]
  intro i
  have hlen : (u ++ [v]).length = u.length + 1 := by simp
  have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
  by_cases hi : i.val < u.length
  · refine ⟨⟨u.length, by omega⟩, Or.inl ⟨Fin.lt_def.mpr hi, ?_⟩⟩
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_left hi, List.getElem_append_right (le_refl _)]
    simpa using hgt u[i.val] (List.getElem_mem hi)
  · have hieq : i.val = u.length := by have := i.isLt; omega
    refine ⟨⟨0, by omega⟩, Or.inr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_left hupos, List.getElem_append_right (by omega)]
    simpa [hieq] using hgt u[0] (List.getElem_mem hupos)

private lemma dottedStackSortAux_12_push_run {α : Type*} [LinearOrder α]
    (p : α) (rest revPushed inp outRev : List α)
    (hrev : ∀ z ∈ revPushed, z < p) (hrest : ∀ z ∈ rest, z < p) :
    dottedStackSortAux dottedPattern1Dot2 (rest ++ inp) (revPushed ++ [p]) outRev =
      dottedStackSortAux dottedPattern1Dot2 inp (rest.reverse ++ revPushed ++ [p]) outRev := by
  induction rest generalizing revPushed with
  | nil => simp
  | cons a as ih =>
    have ha : a < p := hrest a List.mem_cons_self
    have hav : listAvoidsDotted dottedPattern1Dot2 (a :: (revPushed ++ [p])) := by
      simpa [List.cons_append] using listAvoidsDotted_12_append_max (u := a :: revPushed) (p := p)
        (List.cons_ne_nil _ _) fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hrev z hz'
    cases hstk : revPushed ++ [p] with
    | nil => exact absurd hstk (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | cons y ys =>
      rw [List.cons_append, dottedStackSortAux_cons_cons]
      have hav' : listAvoidsDotted dottedPattern1Dot2 (a :: y :: ys) := hstk ▸ hav
      simp only [hav', ↓reduceIte]
      rw [← hstk]
      have hstep := ih (a :: revPushed)
        (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hrev z hz')
        (fun z hz ↦ hrest z (List.mem_cons_of_mem a hz))
      simpa [List.append_assoc] using hstep

private lemma dottedStackSortAux_12_pop_all {α : Type*} [LinearOrder α]
    (q : α) (inp stk outRev : List α) (hstk : ∀ z ∈ stk, z < q) :
    dottedStackSortAux dottedPattern1Dot2 (q :: inp) stk outRev =
      dottedStackSortAux dottedPattern1Dot2 (q :: inp) [] (stk.reverse ++ outRev) := by
  induction stk generalizing outRev with
  | nil => simp
  | cons y ys ih =>
    have hnot : ¬ listAvoidsDotted dottedPattern1Dot2 (q :: y :: ys) := by
      rw [listAvoidsDotted_dottedPattern1Dot2_iff]
      intro h
      obtain ⟨k, ⟨hkpos, hlt⟩ | ⟨hk, _⟩⟩ := h ⟨0, by simp⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        have hmlt : m < (y :: ys).length := by have := k.isLt; simp at this ⊢; omega
        have hmem : (q :: y :: ys)[k.val]'k.isLt ∈ y :: ys := by simp [hm]
        exact lt_asymm hlt (hstk _ hmem)
      · exact absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _)
    rw [dottedStackSortAux_cons_cons]
    simp only [hnot, ↓reduceIte]
    rw [ih (y :: outRev) (fun z hz ↦ hstk z (List.mem_cons_of_mem y hz))]
    simp [List.append_assoc]

private lemma dottedStackSortAux_21_push_run {α : Type*} [LinearOrder α]
    (v : α) (rest revPushed inp outRev : List α)
    (hrev : ∀ z ∈ revPushed, v < z) (hrest : ∀ z ∈ rest, v < z) :
    dottedStackSortAux dottedPattern2Dot1 (rest ++ inp) (revPushed ++ [v]) outRev =
      dottedStackSortAux dottedPattern2Dot1 inp (rest.reverse ++ revPushed ++ [v]) outRev := by
  induction rest generalizing revPushed with
  | nil => simp
  | cons a as ih =>
    have ha : v < a := hrest a List.mem_cons_self
    have hav : listAvoidsDotted dottedPattern2Dot1 (a :: (revPushed ++ [v])) := by
      simpa [List.cons_append] using listAvoidsDotted_21_append_min (u := a :: revPushed) (v := v)
        (List.cons_ne_nil _ _) fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hrev z hz'
    cases hstk : revPushed ++ [v] with
    | nil => exact absurd hstk (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | cons y ys =>
      rw [List.cons_append, dottedStackSortAux_cons_cons]
      have hav' : listAvoidsDotted dottedPattern2Dot1 (a :: y :: ys) := hstk ▸ hav
      simp only [hav', ↓reduceIte]
      rw [← hstk]
      have hstep := ih (a :: revPushed)
        (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hrev z hz')
        (fun z hz ↦ hrest z (List.mem_cons_of_mem a hz))
      simpa [List.append_assoc] using hstep

private lemma dottedStackSortAux_21_pop_all {α : Type*} [LinearOrder α]
    (w : α) (inp stk outRev : List α) (hstk : ∀ z ∈ stk, w < z) :
    dottedStackSortAux dottedPattern2Dot1 (w :: inp) stk outRev =
      dottedStackSortAux dottedPattern2Dot1 (w :: inp) [] (stk.reverse ++ outRev) := by
  induction stk generalizing outRev with
  | nil => simp
  | cons y ys ih =>
    have hnot : ¬ listAvoidsDotted dottedPattern2Dot1 (w :: y :: ys) := by
      rw [listAvoidsDotted_dottedPattern2Dot1_iff]
      intro h
      obtain ⟨k, ⟨hkpos, hlt⟩ | ⟨hk, _⟩⟩ := h ⟨0, by simp⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        have hmlt : m < (y :: ys).length := by have := k.isLt; simp at this ⊢; omega
        have hmem : (w :: y :: ys)[k.val]'k.isLt ∈ y :: ys := by simp [hm]
        exact lt_asymm hlt (hstk _ hmem)
      · exact absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _)
    rw [dottedStackSortAux_cons_cons]
    simp only [hnot, ↓reduceIte]
    rw [ih (y :: outRev) (fun z hz ↦ hstk z (List.mem_cons_of_mem y hz))]
    simp [List.append_assoc]

/-- List-level `s_{1\dot{2}}` reverses each peak run of a duplicate-free list. -/
theorem dottedStackSortList_12_eq_flatten_map_reverse {α : Type*} [LinearOrder α]
    (l : List α) (hl : l.Nodup) :
    dottedStackSortList dottedPattern1Dot2 l = ((peakRuns l).map List.reverse).flatten := by
  match l with
  | [] => simp
  | p :: xs =>
    let r := xs.takeWhile (· ≤ p)
    let rest := xs.dropWhile (· ≤ p)
    have hsplit : xs = r ++ rest :=
      (List.takeWhile_append_dropWhile (p := fun z ↦ decide (z ≤ p)) (l := xs)).symm
    have hnodup_p : p ∉ xs := (List.nodup_cons.mp hl).1
    have hnodup_rest : rest.Nodup := by
      have hxs : xs.Nodup := (List.nodup_cons.mp hl).2
      rw [hsplit] at hxs
      exact (List.nodup_append.mp hxs).2.1
    have hr_lt : ∀ y ∈ r, y < p := fun y hy ↦ by
      have hle : y ≤ p :=
        of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (z ≤ p)) xs y hy)
      have hne : y ≠ p := fun heq ↦ hnodup_p (heq ▸ mem_of_takeWhile hy)
      exact lt_of_le_of_ne hle hne
    rw [dottedStackSortList_def, peakRuns_cons, List.map_cons, List.flatten_cons,
      dottedStackSortAux_cons_nil]
    conv_lhs => rw [hsplit]
    have hpush := dottedStackSortAux_12_push_run p r [] rest [] (by simp) hr_lt
    simp only [List.nil_append, List.append_nil] at hpush
    rw [hpush]
    cases hrest : rest with
    | nil =>
      have hdw : xs.dropWhile (· ≤ p) = [] := hrest
      simp [r, hdw, List.reverse_cons]
    | cons q qs =>
      have hpq : p < q := lt_of_not_ge (of_decide_eq_false
        (head_dropWhile_false (fun z ↦ decide (z ≤ p)) hrest))
      have hstk_lt : ∀ z ∈ r.reverse ++ [p], z < q := fun z hz ↦ by
        rcases List.mem_append.mp hz with hz' | hz'
        · exact lt_trans (hr_lt z (List.mem_reverse.mp hz')) hpq
        · rw [List.mem_singleton.mp hz']; exact hpq
      rw [dottedStackSortAux_12_pop_all q qs (r.reverse ++ [p]) [] hstk_lt]
      have hfac := dottedStackSortAux_append_outRev dottedPattern1Dot2 (q :: qs) [] []
        (r.reverse ++ [p]).reverse
      simp only [List.nil_append, List.reverse_reverse] at hfac
      rw [List.append_nil, hfac]
      rw [← hrest, ← dottedStackSortList_def,
        dottedStackSortList_12_eq_flatten_map_reverse rest hnodup_rest]
      simp [r, rest, List.reverse_cons]
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Proposition 3.1: `s_{1\dot{2}}(π)` reverses each peak run of `π`. -/
theorem toWord_oneDotTwoStackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (oneDotTwoStackSort ω).toWord = ((peakRuns ω.toWord).map List.reverse).flatten := by
  rw [toWord_oneDotTwoStackSort_eq_list]
  exact dottedStackSortList_12_eq_flatten_map_reverse ω.toWord ω.nodup_toWord

/-- List-level `s_{2\dot{1}}` reverses each valley run of a duplicate-free list. -/
theorem dottedStackSortList_21_eq_flatten_map_reverse {α : Type*} [LinearOrder α]
    (l : List α) (hl : l.Nodup) :
    dottedStackSortList dottedPattern2Dot1 l = ((valleyRuns l).map List.reverse).flatten := by
  match l with
  | [] => simp
  | v :: xs =>
    let r := xs.takeWhile (v ≤ ·)
    let rest := xs.dropWhile (v ≤ ·)
    have hsplit : xs = r ++ rest :=
      (List.takeWhile_append_dropWhile (p := fun z ↦ decide (v ≤ z)) (l := xs)).symm
    have hnodup_v : v ∉ xs := (List.nodup_cons.mp hl).1
    have hnodup_rest : rest.Nodup := by
      have hxs : xs.Nodup := (List.nodup_cons.mp hl).2
      rw [hsplit] at hxs
      exact (List.nodup_append.mp hxs).2.1
    have hr_gt : ∀ y ∈ r, v < y := fun y hy ↦ by
      have hle : v ≤ y :=
        of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (v ≤ z)) xs y hy)
      have hne : v ≠ y := fun heq ↦ hnodup_v (heq.symm ▸ mem_of_takeWhile hy)
      exact lt_of_le_of_ne hle hne
    rw [dottedStackSortList_def, valleyRuns_cons, List.map_cons, List.flatten_cons,
      dottedStackSortAux_cons_nil]
    conv_lhs => rw [hsplit]
    have hpush := dottedStackSortAux_21_push_run v r [] rest [] (by simp) hr_gt
    simp only [List.nil_append, List.append_nil] at hpush
    rw [hpush]
    cases hrest : rest with
    | nil =>
      have hdw : xs.dropWhile (v ≤ ·) = [] := hrest
      simp [r, hdw, List.reverse_cons]
    | cons w ws =>
      have hwv : w < v := lt_of_not_ge (of_decide_eq_false
        (head_dropWhile_false (fun z ↦ decide (v ≤ z)) hrest))
      have hstk_gt : ∀ z ∈ r.reverse ++ [v], w < z := fun z hz ↦ by
        rcases List.mem_append.mp hz with hz' | hz'
        · exact lt_trans hwv (hr_gt z (List.mem_reverse.mp hz'))
        · rw [List.mem_singleton.mp hz']; exact hwv
      rw [dottedStackSortAux_21_pop_all w ws (r.reverse ++ [v]) [] hstk_gt]
      have hfac := dottedStackSortAux_append_outRev dottedPattern2Dot1 (w :: ws) [] []
        (r.reverse ++ [v]).reverse
      simp only [List.nil_append, List.reverse_reverse] at hfac
      rw [List.append_nil, hfac]
      rw [← hrest, ← dottedStackSortList_def,
        dottedStackSortList_21_eq_flatten_map_reverse rest hnodup_rest]
      simp [r, rest, List.reverse_cons]
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Proposition 3.5: `s_{2\dot{1}}(π)` reverses each valley run of `π`. -/
theorem toWord_twoDotOneStackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (twoDotOneStackSort ω).toWord = ((valleyRuns ω.toWord).map List.reverse).flatten := by
  rw [toWord_twoDotOneStackSort_eq_list]
  exact dottedStackSortList_21_eq_flatten_map_reverse ω.toWord ω.nodup_toWord

/-- Under `s_{1\dot{2}}`, the maximum element `Fin.last n` always moves to the last position. -/
theorem oneDotTwoStackSort_apply_last {n : ℕ} (ω : Equiv.Perm (Fin (n + 1))) :
    oneDotTwoStackSort ω (Fin.last n) = Fin.last n := by
  have hsplit : ω.toWord =
      ω.toWord.take (ω.symm (Fin.last n)).val ++
        Fin.last n :: ω.toWord.drop ((ω.symm (Fin.last n)).val + 1) := by
    simpa [Equiv.Perm.toWord_def] using Equiv.Perm.map_finRange_eq_take_append_drop_last ω
  set L := ω.toWord.take (ω.symm (Fin.last n)).val
  set R := ω.toWord.drop ((ω.symm (Fin.last n)).val + 1)
  have hnodup : (L ++ Fin.last n :: R).Nodup := hsplit ▸ ω.nodup_toWord
  have hLlt : ∀ x ∈ L, x < Fin.last n := fun x hx ↦ by
    have hne : x ≠ Fin.last n := fun heq ↦ by
      have hdisj := (List.nodup_append.mp hnodup).2.2 x hx
      exact hdisj (Fin.last n) List.mem_cons_self heq
    exact lt_of_le_of_ne (Fin.le_last x) hne
  have hRle : ∀ x ∈ R, x ≤ Fin.last n := fun x _ ↦ Fin.le_last x
  have hpr : peakRuns ω.toWord = peakRuns L ++ [Fin.last n :: R] := by
    rw [hsplit, peakRuns_append_of_lt L R hLlt, peakRuns_single hRle]
  have hw : (oneDotTwoStackSort ω).toWord =
      ((peakRuns L).map List.reverse).flatten ++ R.reverse ++ [Fin.last n] := by
    rw [toWord_oneDotTwoStackSort, hpr]
    simp [List.reverse_cons, List.append_assoc]
  have hlen : (oneDotTwoStackSort ω).toWord.length = n + 1 := Equiv.Perm.length_toWord _
  have hpref_len : (((peakRuns L).map List.reverse).flatten ++ R.reverse).length = n := by
    have := congrArg List.length hw
    rw [hlen, List.length_append, List.length_singleton] at this
    omega
  have hget : (oneDotTwoStackSort ω).toWord[n]'(by omega) = Fin.last n := by
    conv_lhs => simp only [hw]
    rw [List.getElem_append_right (by omega)]
    simp [hpref_len]
  rw [Equiv.Perm.getElem_toWord] at hget
  exact hget

/-- Under `s_{2\dot{1}}`, the minimum element `0` always moves to the last position. -/
theorem twoDotOneStackSort_apply_last {n : ℕ} (ω : Equiv.Perm (Fin (n + 1))) :
    twoDotOneStackSort ω (Fin.last n) = 0 := by
  have hi : (ω.symm 0).val < ω.toWord.length := by
    rw [Equiv.Perm.length_toWord]; exact (ω.symm 0).isLt
  have hgeti : ω.toWord[(ω.symm 0).val]'hi = 0 := by
    rw [Equiv.Perm.getElem_toWord]; simp
  have hsplit : ω.toWord =
      ω.toWord.take (ω.symm 0).val ++ 0 :: ω.toWord.drop ((ω.symm 0).val + 1) := by
    have h1 := (List.take_append_drop (ω.symm 0).val ω.toWord).symm
    rw [List.drop_eq_getElem_cons hi, hgeti] at h1
    exact h1
  set L := ω.toWord.take (ω.symm 0).val
  set R := ω.toWord.drop ((ω.symm 0).val + 1)
  have hnodup : (L ++ 0 :: R).Nodup := hsplit ▸ ω.nodup_toWord
  have hLgt : ∀ x ∈ L, (0 : Fin (n + 1)) < x := fun x hx ↦ by
    have hne : (0 : Fin (n + 1)) ≠ x := fun heq ↦ by
      have hdisj := (List.nodup_append.mp hnodup).2.2 x hx
      exact hdisj 0 List.mem_cons_self heq.symm
    exact lt_of_le_of_ne (Fin.zero_le x) hne
  have hRge : ∀ x ∈ R, (0 : Fin (n + 1)) ≤ x := fun x _ ↦ Fin.zero_le x
  have hvr : valleyRuns ω.toWord = valleyRuns L ++ [0 :: R] := by
    rw [hsplit, valleyRuns_append_of_gt L R hLgt, valleyRuns_single hRge]
  have hw : (twoDotOneStackSort ω).toWord =
      ((valleyRuns L).map List.reverse).flatten ++ R.reverse ++ [0] := by
    rw [toWord_twoDotOneStackSort, hvr]
    simp [List.reverse_cons, List.append_assoc]
  have hlen : (twoDotOneStackSort ω).toWord.length = n + 1 := Equiv.Perm.length_toWord _
  have hpref_len : (((valleyRuns L).map List.reverse).flatten ++ R.reverse).length = n := by
    have := congrArg List.length hw
    rw [hlen, List.length_append, List.length_singleton] at this
    omega
  have hget : (twoDotOneStackSort ω).toWord[n]'(by omega) = 0 := by
    conv_lhs => simp only [hw]
    rw [List.getElem_append_right (by omega)]
    simp [hpref_len]
  rw [Equiv.Perm.getElem_toWord] at hget
  exact hget

/-- `s_{1\dot{2}}` commutes with `extendLast`. -/
@[simp] theorem oneDotTwoStackSort_extendLast {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort (extendLast ω) = extendLast (oneDotTwoStackSort ω) := by
  apply Equiv.Perm.toWord_injective
  have hlt : ∀ x ∈ ω.toWord.map Fin.castSucc, x < Fin.last n := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact Fin.castSucc_lt_last u
  rw [toWord_oneDotTwoStackSort, toWord_extendLast, toWord_extendLast,
    peakRuns_append_singleton_of_gt _ hlt, peakRuns_map_strictMono Fin.strictMono_castSucc,
    toWord_oneDotTwoStackSort]
  simp only [List.map_append, List.flatten_append, List.map_singleton, List.reverse_singleton,
    List.flatten_singleton, List.map_map]
  congr 1
  rw [List.map_flatten, List.map_map]
  congr 1
  ext r
  simp [Function.comp_def, List.map_reverse]

/-- West's `stackSort` commutes with `extendLast`. -/
@[simp] theorem stackSort_extendLast {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (extendLast ω).stackSort = extendLast ω.stackSort := by
  apply Equiv.Perm.toWord_injective
  have hlt : ∀ x ∈ ω.toWord.map Fin.castSucc, x < Fin.last n := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact Fin.castSucc_lt_last u
  rw [toWord_stackSort, toWord_extendLast, toWord_extendLast, toWord_stackSort]
  simpa [list_stackSort_map_strictMono Fin.strictMono_castSucc] using
    List.stackSort_append_max_append (ω.toWord.map Fin.castSucc) [] (Fin.last n) hlt (by simp)

/-- The `1\dot{2}` machine commutes with `extendLast`. -/
@[simp] theorem oneDotTwoMachine_extendLast {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoMachine (extendLast ω) = extendLast (oneDotTwoMachine ω) := by
  rw [oneDotTwoMachine_def, oneDotTwoStackSort_extendLast, stackSort_extendLast,
    oneDotTwoMachine_def]

@[simp] theorem iterate_oneDotTwoStackSort_extendLast {n : ℕ} (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort^[t] (extendLast ω) = extendLast (oneDotTwoStackSort^[t] ω) := by
  induction t generalizing ω with
  | zero => rfl
  | succ t ih => simp [Function.iterate_succ_apply, ih]

@[simp] theorem iterate_oneDotTwoMachine_extendLast {n : ℕ} (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    oneDotTwoMachine^[t] (extendLast ω) = extendLast (oneDotTwoMachine^[t] ω) := by
  induction t generalizing ω with
  | zero => rfl
  | succ t ih => simp [Function.iterate_succ_apply, ih]

end RunReversalMaps

end Papers.arxiv_2411_11914
