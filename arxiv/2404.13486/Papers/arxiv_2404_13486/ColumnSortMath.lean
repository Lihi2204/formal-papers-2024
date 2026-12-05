module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Correctness of Leighton's ColumnSort via the 0–1 Principle

This module proves the exact array-level correctness of Leighton's 8-step ColumnSort algorithm
(1985) for any `[LinearOrder α]` and any `c, r : ℕ` with `2 ≤ c`, `2 ∣ r`, and `2 * c ^ 2 ≤ r`
(without even requiring `c ∣ r`), powering our deterministic $O_\delta(1)$-round fully-scalable
MPC sorting protocol (`\label{lem:tools_sort}`, `main.tex:337-340`) in `MPCColumnSort.lean`.

## Main definitions

- `sortFn`: unique monotone permutation of `f : Fin N → α`.
- `transposePerm`, `shiftPerm`: exact bijections on `Fin (c * r)` for ColumnSort Steps 2/4 and
  Steps 6/8.
- `colSlice`, `sortCols`, `colSortStep`: column extraction, parallel column sorting, and the
  complete 8-step ColumnSort operator on `Fin (c * r) → α`.

## Main results

- `monotone_iff_threshold_bool`, `comp_sortFn_of_monotone`, `comp_colSortStep_of_monotone`:
  the 0–1 principle for oblivious comparison-based column sorting.
- `colSortStep_bool_monotone`: exact 0–1 correctness of `colSortStep` on `Bool` arrays.
- `colSortStep_eq_sortFn`: exact correctness of `colSortStep` for any `[LinearOrder α]`.
-/

public section

namespace Papers.arxiv_2404_13486

section ArraySortAndZeroOne

variable {α β : Type*}

/-- Sort a function `f : Fin N → α` into its unique monotone permutation via `List.mergeSort`. -/
def sortFn [LinearOrder α] {N : ℕ} (f : Fin N → α) : Fin N → α :=
  let l := (List.ofFn f).mergeSort (fun x y ↦ decide (x ≤ y))
  have hlen : l.length = N := by simp [l]
  fun i ↦ l[i.val]'(hlen.symm ▸ i.isLt)

/-- `List.ofFn (sortFn f)` is the mergeSort of `List.ofFn f`. -/
theorem ofFn_sortFn [LinearOrder α] {N : ℕ} (f : Fin N → α) :
    List.ofFn (sortFn f) = (List.ofFn f).mergeSort (fun x y ↦ decide (x ≤ y)) := by
  apply List.ext_getElem
  · simp [sortFn]
  · intro i h1 h2
    simp [sortFn]

/-- `List.ofFn (sortFn f)` is a permutation of `List.ofFn f`. -/
theorem sortFn_perm [LinearOrder α] {N : ℕ} (f : Fin N → α) :
    (List.ofFn (sortFn f)).Perm (List.ofFn f) := by
  rw [ofFn_sortFn]
  exact List.mergeSort_perm _ _

/-- `sortFn f` is monotone on `Fin N`. -/
theorem sortFn_monotone [LinearOrder α] {N : ℕ} (f : Fin N → α) :
    Monotone (sortFn f) := by
  have hpw : (List.ofFn (sortFn f)).Pairwise (· ≤ ·) := by
    rw [ofFn_sortFn]
    have hs : ((List.ofFn f).mergeSort (fun x y ↦ decide (x ≤ y))).Pairwise
        (fun x y ↦ decide (x ≤ y) = true) := by
      apply List.pairwise_mergeSort
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b
    exact List.Pairwise.imp (fun h ↦ of_decide_eq_true h) hs
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := List.pairwise_iff_getElem.mp hpw i.val j.val (by simp) (by simp) hlt
    simpa using h

/-- Two monotone lists that are permutations of each other are equal. -/
theorem eq_of_perm_pairwise_le [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons x t ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq (by simp)
    | cons y s =>
      rw [List.pairwise_cons] at h1 h2
      have hx : x ∈ y :: s := hp.subset List.mem_cons_self
      have hy : y ∈ x :: t := hp.symm.subset List.mem_cons_self
      have hxy : x = y := by
        rcases List.mem_cons.mp hx with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp hy with rfl | hyt
          · rfl
          · exact le_antisymm (h1.1 y hyt) (h2.1 x hxs)
      subst hxy
      exact congrArg (x :: ·) (ih hp.cons_inv h1.2 h2.2)

/-- Uniqueness of monotone permutation on `Fin N`. -/
theorem eq_sortFn_of_perm_monotone [LinearOrder α] {N : ℕ} {f g : Fin N → α}
    (hp : (List.ofFn g).Perm (List.ofFn f)) (hm : Monotone g) : g = sortFn f := by
  have hg_pw : (List.ofFn g).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
      simp only [List.getElem_ofFn]
      exact hm (Fin.le_def.mpr (le_of_lt hab))
  have hs_pw : (List.ofFn (sortFn f)).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
      simp only [List.getElem_ofFn]
      exact sortFn_monotone f (Fin.le_def.mpr (le_of_lt hab))
  have hlist := eq_of_perm_pairwise_le (hp.trans (sortFn_perm f).symm) hg_pw hs_pw
  funext i
  have hget := congrArg (fun l : List α ↦ l[i.val]?) hlist
  simpa using hget

/-- `sortFn` fixes any already-monotone function. -/
theorem sortFn_of_monotone [LinearOrder α] {N : ℕ} {f : Fin N → α} (hf : Monotone f) :
    sortFn f = f :=
  (eq_sortFn_of_perm_monotone List.Perm.rfl hf).symm

/-- `sortFn` commutes with any monotone map `φ : α → β` (core of the 0–1 principle). -/
theorem comp_sortFn_of_monotone [LinearOrder α] [LinearOrder β] {N : ℕ}
    (φ : α → β) (hφ : Monotone φ) (f : Fin N → α) :
    φ ∘ sortFn f = sortFn (φ ∘ f) := by
  apply eq_sortFn_of_perm_monotone
  · have h1 : List.ofFn (φ ∘ sortFn f) = (List.ofFn (sortFn f)).map φ := by rw [List.map_ofFn]
    have h2 : List.ofFn (φ ∘ f) = (List.ofFn f).map φ := by rw [List.map_ofFn]
    rw [h1, h2]
    exact (sortFn_perm f).map φ
  · exact hφ.comp (sortFn_monotone f)

/-- **0–1 principle criterion**: `f : Fin N → α` is monotone iff every threshold indicator
`(fun x ↦ decide (t < x)) ∘ f : Fin N → Bool` is monotone. -/
theorem monotone_iff_threshold_bool [LinearOrder α] {N : ℕ} (f : Fin N → α) :
    Monotone f ↔ ∀ t : α, Monotone (fun i : Fin N ↦ decide (t < f i)) := by
  constructor
  · intro hf t i j hij
    by_cases h : t < f i
    · have h2 : t < f j := lt_of_lt_of_le h (hf hij)
      simp [h, h2]
    · simp [h]
  · intro hall i j hij
    by_contra hlt
    push Not at hlt
    have hm := hall (f j) hij
    simp only [hlt, lt_irrefl, decide_true, decide_false] at hm
    exact Bool.noConfusion (hm rfl)

end ArraySortAndZeroOne

section ColumnSortCombinatorics

variable {α β : Type*}

private lemma pos_left_of_fin_mul {c r : ℕ} (i : Fin (c * r)) : 0 < c :=
  Nat.pos_of_ne_zero fun h ↦ by
    have hpos : 0 < c * r := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rw [h, zero_mul] at hpos; omega

private lemma pos_right_of_fin_mul {c r : ℕ} (i : Fin (c * r)) : 0 < r :=
  Nat.pos_of_ne_zero fun h ↦ by
    have hpos : 0 < c * r := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rw [h, mul_zero] at hpos; omega

/-- ColumnSort Step-2 transposition bijection on `Fin (c * r)`: maps column-major index `x` to
`(x % c) * r + x / c`. Its inverse (`transposePerm.symm`, Step 4) maps `(k * r + row')` to
row-major index `row' * c + k`. -/
def transposePerm (c r : ℕ) : Equiv.Perm (Fin (c * r)) where
  toFun i :=
    ⟨(i.val % c) * r + i.val / c, by
      have hc : 0 < c := pos_left_of_fin_mul i
      have h1 : i.val % c ≤ c - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt i.val hc)
      have h2 : i.val / c < r := Nat.div_lt_of_lt_mul i.isLt
      have h3 : (i.val % c) * r ≤ (c - 1) * r := Nat.mul_le_mul_right r h1
      have h4 : (c - 1) * r + r = c * r := by
        cases c with | zero => omega | succ c' => simp [Nat.succ_mul]
      omega⟩
  invFun j :=
    ⟨(j.val % r) * c + j.val / r, by
      have hr : 0 < r := pos_right_of_fin_mul j
      have h1 : j.val % r ≤ r - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt j.val hr)
      have h2 : j.val / r < c := Nat.div_lt_of_lt_mul (mul_comm c r ▸ j.isLt)
      have h3 : (j.val % r) * c ≤ (r - 1) * c := Nat.mul_le_mul_right c h1
      have h4 : (r - 1) * c + c = c * r := by
        cases r with | zero => omega | succ r' => simp only [Nat.add_sub_cancel]; ring
      omega⟩
  left_inv i := by
    have hr : 0 < r := pos_right_of_fin_mul i
    have hc : 0 < c := pos_left_of_fin_mul i
    apply Fin.ext; dsimp only
    have hdiv : i.val / c < r := Nat.div_lt_of_lt_mul i.isLt
    have hmod : ((i.val % c) * r + i.val / c) % r = i.val / c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv]
    have hq : ((i.val % c) * r + i.val / c) / r = i.val % c := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hdiv, add_zero]
    rw [hmod, hq, mul_comm, Nat.div_add_mod]
  right_inv j := by
    have hr : 0 < r := pos_right_of_fin_mul j
    have hc : 0 < c := pos_left_of_fin_mul j
    apply Fin.ext; dsimp only
    have hdiv : j.val / r < c := Nat.div_lt_of_lt_mul (mul_comm c r ▸ j.isLt)
    have hmod : ((j.val % r) * c + j.val / r) % c = j.val / r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv]
    have hq : ((j.val % r) * c + j.val / r) / c = j.val % r := by
      rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hdiv, add_zero]
    rw [hmod, hq, mul_comm, Nat.div_add_mod]

/-- Equation lemma for `(transposePerm c r i).val`. -/
theorem transposePerm_val (c r : ℕ) (i : Fin (c * r)) :
    (transposePerm c r i).val = (i.val % c) * r + i.val / c := by rfl

/-- Equation lemma for `((transposePerm c r).symm j).val`. -/
theorem transposePerm_symm_val (c r : ℕ) (j : Fin (c * r)) :
    ((transposePerm c r).symm j).val = (j.val % r) * c + j.val / r := by rfl

/-- ColumnSort Step-6 shift bijection on `Fin (c * r)`: shifts index `x` backward by `h = r / 2`
modulo `c * r`, so shifted column `j < c - 1` receives `[j * r + h, (j + 1) * r + h)` and
column `c - 1` receives `[c * r - h, c * r)` and `[0, h)`. -/
def shiftPerm (c r : ℕ) (hc : 1 ≤ c) : Equiv.Perm (Fin (c * r)) where
  toFun i :=
    let h := r / 2
    ⟨(i.val + (c * r - h)) % (c * r), Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  invFun j :=
    let h := r / 2
    ⟨(j.val + h) % (c * r), Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  left_inv i := by
    have hle : r / 2 ≤ c * r := by
      have : r ≤ c * r := Nat.le_mul_of_pos_left r hc
      omega
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hle, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    have hle : r / 2 ≤ c * r := by
      have : r ≤ c * r := Nat.le_mul_of_pos_left r hc
      omega
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hle, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]

/-- Equation lemma for `(shiftPerm c r hc i).val`. -/
theorem shiftPerm_val (c r : ℕ) (hc : 1 ≤ c) (i : Fin (c * r)) :
    (shiftPerm c r hc i).val = (i.val + (c * r - r / 2)) % (c * r) := by rfl

/-- Equation lemma for `((shiftPerm c r hc).symm j).val`. -/
theorem shiftPerm_symm_val (c r : ℕ) (hc : 1 ≤ c) (j : Fin (c * r)) :
    ((shiftPerm c r hc).symm j).val = (j.val + r / 2) % (c * r) := by rfl

/-- Extract column `q : Fin c` (of height `r`) from `f : Fin (c * r) → α`. -/
def colSlice {c r : ℕ} (f : Fin (c * r) → α) (q : Fin c) : Fin r → α :=
  fun i ↦ f ⟨q.val * r + i.val, by
    have h1 : q.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt q.isLt)
    have h2 : (c - 1) * r + r = c * r := by
      cases c with | zero => exact Fin.elim0 q | succ c' => simp [Nat.succ_mul]
    omega⟩

/-- Evaluation equation for `colSlice`. -/
theorem colSlice_apply {c r : ℕ} (f : Fin (c * r) → α) (q : Fin c) (i : Fin r) :
    colSlice f q i = f ⟨q.val * r + i.val, by
      have h1 : q.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt q.isLt)
      have h2 : (c - 1) * r + r = c * r := by
        cases c with | zero => exact Fin.elim0 q | succ c' => simp [Nat.succ_mul]
      omega⟩ := by rfl

/-- Sort every column `q : Fin c` independently (or only columns satisfying `active q`). -/
def sortCols [LinearOrder α] {c r : ℕ} (active : Fin c → Bool) (f : Fin (c * r) → α) :
    Fin (c * r) → α :=
  fun idx ↦
    have hr : 0 < r := pos_right_of_fin_mul idx
    let q : Fin c := ⟨idx.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ idx.isLt)⟩
    let off : Fin r := ⟨idx.val % r, Nat.mod_lt _ hr⟩
    if active q then sortFn (colSlice f q) off else f idx

/-- Permuting a function via `f ∘ π.symm` produces a permutation of `List.ofFn f`. -/
theorem perm_ofFn_comp_equiv {N : ℕ} (π : Equiv.Perm (Fin N)) (f : Fin N → α) :
    (List.ofFn (f ∘ π.symm)).Perm (List.ofFn f) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have h1 : (List.finRange N).map (f ∘ π.symm) = ((List.finRange N).map π.symm).map f := by
    rw [List.map_map]
  rw [h1]
  refine List.Perm.map f ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange N).map π.symm.injective)
    (List.nodup_finRange N)]
  intro i
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨π i, Equiv.symm_apply_apply π i⟩

/-- Splitting `List.ofFn f` on `Fin (c * r)` as the concatenation of its `c` columns. -/
theorem ofFn_eq_flatMap_colSlice {c r : ℕ} (f : Fin (c * r) → α) :
    List.ofFn f = (List.finRange c).flatMap fun q ↦ List.ofFn (colSlice f q) := by
  have hlen_l : ∀ l : List (Fin c),
      (l.flatMap fun q ↦ List.ofFn (colSlice f q)).length = l.length * r := by
    intro l
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, smul_eq_mul]
  have hlen : ((List.finRange c).flatMap fun q : Fin c ↦ List.ofFn (colSlice f q)).length =
      c * r := by
    rw [hlen_l, List.length_finRange]
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    have haux : ∀ (k : ℕ) (hk : k ≤ c) (j : ℕ) (hj : j < k * r),
        (((List.finRange c).take k).flatMap fun q ↦ List.ofFn (colSlice f q))[j]'(by
          rw [hlen_l, List.length_take, List.length_finRange, Nat.min_eq_left hk]; exact hj) =
        f ⟨j, lt_of_lt_of_le hj (Nat.mul_le_mul_right r hk)⟩ := by
      intro k
      induction k with
      | zero => intro _ j hj; omega
      | succ k ih =>
        intro hk j hj
        have htake : (List.finRange c).take (k + 1) =
            (List.finRange c).take k ++ [⟨k, hk⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp
        have hlen_k : (((List.finRange c).take k).flatMap
            fun q ↦ List.ofFn (colSlice f q)).length = k * r := by
          rw [hlen_l, List.length_take, List.length_finRange, Nat.min_eq_left (by omega)]
        have hconv : ((List.finRange c).take (k + 1)).flatMap (fun q ↦ List.ofFn (colSlice f q)) =
            ((List.finRange c).take k).flatMap (fun q ↦ List.ofFn (colSlice f q)) ++
              List.ofFn (colSlice f ⟨k, hk⟩) := by
          rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hj' : j < k * r + r := by rw [Nat.succ_mul] at hj; exact hj
        have heq_get :
            (((List.finRange c).take (k + 1)).flatMap fun q ↦ List.ofFn (colSlice f q))[j]'(by
              rw [hconv, List.length_append, hlen_k, List.length_ofFn]; exact hj') =
            (((List.finRange c).take k).flatMap (fun q ↦ List.ofFn (colSlice f q)) ++
              List.ofFn (colSlice f ⟨k, hk⟩))[j]'(by
              rw [List.length_append, hlen_k, List.length_ofFn]; exact hj') := by
          congr 1
        rw [heq_get]
        by_cases hjk : j < k * r
        · rw [List.getElem_append_left (hlen_k.symm ▸ hjk)]
          exact ih (by omega) j hjk
        · rw [List.getElem_append_right (hlen_k.symm ▸ le_of_not_gt hjk)]
          simp only [hlen_k, List.getElem_ofFn, colSlice]
          congr 1; apply Fin.ext; dsimp only; omega
    have hfull := haux c le_rfl i h1
    have htake_c : (List.finRange c).take c = List.finRange c :=
      List.take_of_length_le (by simp)
    simp only [htake_c] at hfull
    simp only [List.getElem_ofFn]
    exact hfull.symm

/-- `colSlice (sortCols active f) q` equals `sortFn (colSlice f q)` if `active q`,
else `colSlice f q`. -/
theorem colSlice_sortCols [LinearOrder α] {c r : ℕ} (active : Fin c → Bool)
    (f : Fin (c * r) → α) (q : Fin c) :
    colSlice (sortCols active f) q =
      if active q then sortFn (colSlice f q) else colSlice f q := by
  funext i
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hdiv : (q.val * r + i.val) / r = q.val := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmod : (q.val * r + i.val) % r = i.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  unfold colSlice sortCols
  dsimp only
  have hq : (⟨(q.val * r + i.val) / r,
      Nat.div_lt_of_lt_mul (mul_comm c r ▸ by
        have h1 : q.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt q.isLt)
        have h2 : (c - 1) * r + r = c * r := by
          cases c with | zero => exact Fin.elim0 q | succ c' => simp [Nat.succ_mul]
        omega)⟩ : Fin c) = q := Fin.ext hdiv
  have hi : (⟨(q.val * r + i.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = i := Fin.ext hmod
  simp only [hq, hi]
  by_cases hact : active q = true
  · simp only [hact, ↓reduceIte]; rfl
  · simp only [hact]; rfl

/-- `sortCols` preserves the multiset of elements of `f`. -/
theorem sortCols_perm [LinearOrder α] {c r : ℕ} (active : Fin c → Bool) (f : Fin (c * r) → α) :
    (List.ofFn (sortCols active f)).Perm (List.ofFn f) := by
  rw [ofFn_eq_flatMap_colSlice, ofFn_eq_flatMap_colSlice]
  have haux : ∀ l : List (Fin c),
      (l.flatMap fun q ↦ List.ofFn (colSlice (sortCols active f) q)).Perm
      (l.flatMap fun q ↦ List.ofFn (colSlice f q)) := by
    intro l
    induction l with
    | nil => exact List.Perm.rfl
    | cons q t ih =>
      simp only [List.flatMap_cons]
      refine List.Perm.append ?_ ih
      rw [colSlice_sortCols]
      split_ifs
      · exact sortFn_perm (colSlice f q)
      · exact List.Perm.rfl
  exact haux (List.finRange c)

/-- `sortCols` commutes with any monotone map `φ : α → β`. -/
theorem comp_sortCols_of_monotone [LinearOrder α] [LinearOrder β] {c r : ℕ}
    (active : Fin c → Bool) (φ : α → β) (hφ : Monotone φ) (f : Fin (c * r) → α) :
    φ ∘ sortCols active f = sortCols active (φ ∘ f) := by
  funext idx
  simp only [Function.comp_apply]
  unfold sortCols
  dsimp only
  split_ifs with hact
  · let q : Fin c := ⟨idx.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ idx.isLt)⟩
    have hcomp := comp_sortFn_of_monotone φ hφ (colSlice f q)
    have hslice : φ ∘ colSlice f q = colSlice (φ ∘ f) q := rfl
    rw [hslice] at hcomp
    exact congrFun hcomp _
  · rfl

/-- One full 8-step ColumnSort transformation on `Fin (c * r) → α`. -/
def colSortStep [LinearOrder α] {c r : ℕ} (hc : 1 ≤ c) (f : Fin (c * r) → α) : Fin (c * r) → α :=
  let allCols : Fin c → Bool := fun _ ↦ true
  let shiftCols : Fin c → Bool := fun q ↦ decide (q.val + 1 < c)
  let f1 := sortCols allCols f
  let f2 := f1 ∘ (transposePerm c r).symm
  let f3 := sortCols allCols f2
  let f4 := f3 ∘ transposePerm c r
  let f5 := sortCols allCols f4
  let f6 := f5 ∘ (shiftPerm c r hc).symm
  let f7 := sortCols shiftCols f6
  f7 ∘ shiftPerm c r hc

/-- Explicit 8-stage expansion of `colSortStep`. -/
theorem colSortStep_eq [LinearOrder α] {c r : ℕ} (hc : 1 ≤ c) (f : Fin (c * r) → α) :
    colSortStep hc f =
      (sortCols (fun q : Fin c ↦ decide (q.val + 1 < c))
        ((sortCols (fun _ ↦ true)
          ((sortCols (fun _ ↦ true)
            ((sortCols (fun _ ↦ true) f) ∘ (transposePerm c r).symm)) ∘
            transposePerm c r)) ∘
          (shiftPerm c r hc).symm)) ∘
        shiftPerm c r hc := by rfl

/-- `colSortStep` always outputs a permutation of `f`. -/
theorem colSortStep_perm [LinearOrder α] {c r : ℕ} (hc : 1 ≤ c) (f : Fin (c * r) → α) :
    (List.ofFn (colSortStep hc f)).Perm (List.ofFn f) := by
  unfold colSortStep
  dsimp only
  refine (perm_ofFn_comp_equiv (shiftPerm c r hc).symm _).trans ?_
  refine (sortCols_perm _ _).trans ?_
  refine (perm_ofFn_comp_equiv (shiftPerm c r hc) _).trans ?_
  refine (sortCols_perm _ _).trans ?_
  refine (perm_ofFn_comp_equiv (transposePerm c r).symm _).trans ?_
  refine (sortCols_perm _ _).trans ?_
  refine (perm_ofFn_comp_equiv (transposePerm c r) _).trans ?_
  exact sortCols_perm _ _

/-- `colSortStep` commutes with any monotone map `φ : α → β`. -/
theorem comp_colSortStep_of_monotone [LinearOrder α] [LinearOrder β] {c r : ℕ} (hc : 1 ≤ c)
    (φ : α → β) (hφ : Monotone φ) (f : Fin (c * r) → α) :
    φ ∘ colSortStep hc f = colSortStep hc (φ ∘ f) := by
  unfold colSortStep
  dsimp only
  change (φ ∘ _) ∘ shiftPerm c r hc = _
  rw [comp_sortCols_of_monotone _ φ hφ]
  have h1 : φ ∘ (sortCols (fun _ ↦ true) ((sortCols (fun _ ↦ true)
      ((sortCols (fun _ ↦ true) f) ∘ (transposePerm c r).symm)) ∘ transposePerm c r) ∘
      (shiftPerm c r hc).symm) =
      (φ ∘ sortCols (fun _ ↦ true) ((sortCols (fun _ ↦ true)
      ((sortCols (fun _ ↦ true) f) ∘ (transposePerm c r).symm)) ∘ transposePerm c r)) ∘
      (shiftPerm c r hc).symm := rfl
  rw [h1, comp_sortCols_of_monotone _ φ hφ]
  have h2 : φ ∘ (sortCols (fun _ ↦ true) ((sortCols (fun _ ↦ true) f) ∘
      (transposePerm c r).symm) ∘ transposePerm c r) =
      (φ ∘ sortCols (fun _ ↦ true) ((sortCols (fun _ ↦ true) f) ∘
      (transposePerm c r).symm)) ∘ transposePerm c r := rfl
  rw [h2, comp_sortCols_of_monotone _ φ hφ]
  have h3 : φ ∘ (sortCols (fun _ ↦ true) f ∘ (transposePerm c r).symm) =
      (φ ∘ sortCols (fun _ ↦ true) f) ∘ (transposePerm c r).symm := rfl
  rw [h3, comp_sortCols_of_monotone _ φ hφ]

/-- Helper for 0–1 ColumnSort: count of `false` entries in `g : Fin r → Bool`. -/
private def countFalse {r : ℕ} (g : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ g i = false).card

private lemma countFalse_le {r : ℕ} (g : Fin r → Bool) : countFalse g ≤ r := by
  unfold countFalse
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma sortFn_bool_eq_false_iff {r : ℕ} (g : Fin r → Bool) (i : Fin r) :
    sortFn g i = false ↔ i.val < countFalse g := by
  have hperm := sortFn_perm g
  have hcnt : countFalse (sortFn g) = countFalse g := by
    unfold countFalse
    have hc := hperm.count false
    have hof : ∀ (h : Fin r → Bool),
        (Finset.univ.filter fun x : Fin r ↦ h x = false).card = (List.ofFn h).count false := by
      intro h
      rw [List.count_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
      have hcard : ∀ (p : Fin r → Bool),
          ((List.finRange r).filter p).length =
            (Finset.univ.filter fun x : Fin r ↦ p x = true).card := by
        intro p
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter p)]
        congr 1; ext x; simp
      rw [hcard]
      congr 1
    rw [hof, hof, hc]
  have hmono := sortFn_monotone g
  have hlow : ∀ x y : Fin r, sortFn g y = false → x ≤ y → sortFn g x = false := by
    intro x y hy hxy
    have hle := hmono hxy
    rw [hy] at hle
    exact Bool.eq_false_iff.mpr fun hx ↦ by rw [hx] at hle; exact Bool.noConfusion (hle rfl)
  have hset : (Finset.univ.filter fun x : Fin r ↦ sortFn g x = false) =
      Finset.univ.filter fun x : Fin r ↦ x.val < countFalse g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hfx
      by_contra hge
      push Not at hge
      have hsub : (Finset.univ.filter fun y : Fin r ↦ y.val ≤ x.val) ⊆
          Finset.univ.filter fun y : Fin r ↦ sortFn g y = false := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hlow y x hfx (Fin.le_def.mpr hy)
      have hle := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter fun y : Fin r ↦ y.val ≤ x.val).card = x.val + 1 := by
        have hbij : (Finset.univ.filter fun y : Fin r ↦ y.val ≤ x.val).card =
            (Finset.range (x.val + 1)).card := by
          refine Finset.card_bij (fun y _ ↦ y.val) (fun y hy ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact Finset.mem_range.mpr (by omega)
          · intro b hb
            have hblt : b < x.val + 1 := Finset.mem_range.mp hb
            refine ⟨⟨b, lt_of_le_of_lt (by omega) x.isLt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hbij, Finset.card_range]
      have hcf : (Finset.univ.filter fun y : Fin r ↦ sortFn g y = false).card = countFalse g := hcnt
      omega
    · intro hlt
      by_contra hne
      have htrue : sortFn g x = true := by cases h : sortFn g x <;> simp_all
      have hsub : (Finset.univ.filter fun y : Fin r ↦ sortFn g y = false) ⊆
          Finset.univ.filter fun y : Fin r ↦ y.val < x.val := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        by_contra hge
        push Not at hge
        have hle := hmono (Fin.le_def.mpr hge)
        rw [htrue, hy] at hle
        exact Bool.noConfusion (hle rfl)
      have hle := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter fun y : Fin r ↦ y.val < x.val).card = x.val := by
        have hbij : (Finset.univ.filter fun y : Fin r ↦ y.val < x.val).card =
            (Finset.range x.val).card := by
          refine Finset.card_bij (fun y _ ↦ y.val) (fun y hy ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact Finset.mem_range.mpr hy
          · intro b hb
            have hblt : b < x.val := Finset.mem_range.mp hb
            refine ⟨⟨b, lt_trans hblt x.isLt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hblt
        rw [hbij, Finset.card_range]
      have hcf : (Finset.univ.filter fun y : Fin r ↦ sortFn g y = false).card = countFalse g := hcnt
      omega
  have hmem := Finset.ext_iff.mp hset i
  simpa using hmem

/-- Number of residues `≡ k (mod c)` in an interval `[a, a + z)` lies in `[z / c, z / c + 1]`. -/
private lemma card_mod_interval_bounds (c a z k : ℕ) (hc : 0 < c) :
    let S := (Finset.Ico a (a + z)).filter fun x ↦ x % c = k
    (k < c → z / c ≤ S.card) ∧ S.card ≤ z / c + 1 := by
  have hmod_inj : ∀ (b d₁ d₂ : ℕ), d₁ < c → d₂ < c → (b + d₁) % c = (b + d₂) % c → d₁ = d₂ := by
    intro b d₁ d₂ hd1 hd2 heq
    have hbmod : b % c < c := Nat.mod_lt b hc
    have h1 : (b % c + d₁) % c = (b % c + d₂) % c := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
    have hred : ∀ t : ℕ, t < c → (b % c + t) % c =
        if b % c + t < c then b % c + t else b % c + t - c := by
      intro t ht
      by_cases hlt : b % c + t < c
      · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      · simp only [hlt, ↓reduceIte]
        have hlt2 : b % c + t - c < c := by omega
        have hdec : b % c + t = (b % c + t - c) + c := by omega
        conv_lhs => rw [hdec]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hred d₁ hd1, hred d₂ hd2] at h1
    split_ifs at h1 <;> omega
  have hblock : ∀ (b : ℕ), k < c →
      ((Finset.Ico b (b + c)).filter fun x ↦ x % c = k).card = 1 := by
    intro b hkc
    let off := (k + c - b % c) % c
    have hoff : off < c := Nat.mod_lt _ hc
    have hmod_le : b % c < c := Nat.mod_lt b hc
    have hmem : b + off ∈ (Finset.Ico b (b + c)).filter fun x ↦ x % c = k := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.le_add_right b off, by omega⟩, ?_⟩
      have h1 : (b + off) % c = (b % c + (k + c - b % c)) % c := by
        dsimp only [off]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mod_add_mod]
      rw [h1, show b % c + (k + c - b % c) = k + c by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hkc]
    rw [Finset.card_eq_one]
    refine ⟨b + off, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hbx, hxbc⟩, hxmod⟩
      have hlt1 : x - b < c := by omega
      have h1 : (b + (x - b)) % c = k := by rw [Nat.add_sub_of_le hbx]; exact hxmod
      have h2 : (b + off) % c = k := (Finset.mem_filter.mp hmem).2
      have hoff_eq : x - b = off := hmod_inj b (x - b) off hlt1 hoff (h1.trans h2.symm)
      omega
    · rintro rfl; exact Finset.mem_filter.mp hmem |> fun ⟨h1, h2⟩ ↦ ⟨Finset.mem_Ico.mp h1, h2⟩
  have hmult : ∀ (q : ℕ) (b : ℕ), k < c →
      ((Finset.Ico b (b + q * c)).filter fun x ↦ x % c = k).card = q := by
    intro q
    induction q with
    | zero => intro b _; simp
    | succ q ih =>
      intro b hkc
      have hsplit : Finset.Ico b (b + (q + 1) * c) =
          Finset.Ico b (b + q * c) ∪ Finset.Ico (b + q * c) (b + q * c + c) := by
        rw [Nat.succ_mul, ← add_assoc]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right b (q * c)) (Nat.le_add_right _ c)).symm
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
      · rw [ih b hkc, hblock (b + q * c) hkc]
      · refine Finset.disjoint_filter_filter ?_
        exact Finset.Ico_disjoint_Ico_consecutive b (b + q * c) (b + q * c + c)
  have hrem : ∀ (b rem : ℕ), rem < c →
      ((Finset.Ico b (b + rem)).filter fun x ↦ x % c = k).card ≤ 1 := by
    intro b rem hrem_lt
    by_cases hkc : k < c
    · have hsub : (Finset.Ico b (b + rem)).filter (fun x ↦ x % c = k) ⊆
          (Finset.Ico b (b + c)).filter (fun x ↦ x % c = k) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
      exact le_trans (Finset.card_le_card hsub) (le_of_eq (hblock b hkc))
    · have hemp : (Finset.Ico b (b + rem)).filter (fun x ↦ x % c = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _; have := Nat.mod_lt x hc; omega
      simp [hemp]
  have hdecomp : z = (z / c) * c + z % c := by rw [mul_comm, Nat.div_add_mod]
  have hsplit : Finset.Ico a (a + z) =
      Finset.Ico a (a + (z / c) * c) ∪ Finset.Ico (a + (z / c) * c) (a + z) := by
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a _) (by omega)).symm
  have hdisj : Disjoint ((Finset.Ico a (a + (z / c) * c)).filter fun x ↦ x % c = k)
      ((Finset.Ico (a + (z / c) * c) (a + z)).filter fun x ↦ x % c = k) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a _ _)
  dsimp only
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have htail : a + z = (a + (z / c) * c) + z % c := by omega
  constructor
  · intro hkc
    rw [hmult (z / c) a hkc]
    exact Nat.le_add_right _ _
  · by_cases hkc : k < c
    · rw [hmult (z / c) a hkc, htail]
      exact Nat.add_le_add_left (hrem _ (z % c) (Nat.mod_lt z hc)) _
    · have hemp1 : (Finset.Ico a (a + (z / c) * c)).filter (fun x ↦ x % c = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _; have := Nat.mod_lt x hc; omega
      have hemp2 : (Finset.Ico (a + (z / c) * c) (a + z)).filter (fun x ↦ x % c = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _; have := Nat.mod_lt x hc; omega
      simp [hemp1, hemp2]

/-- **0–1 ColumnSort correctness**: for any `f : Fin (c * r) → Bool` with `2 ≤ c`, `2 ∣ r`, and
`2 * c ^ 2 ≤ r`, `colSortStep` outputs a monotone `Bool` array! -/
theorem colSortStep_bool_monotone {c r : ℕ} (hc : 2 ≤ c) (h2r : 2 ∣ r) (hcr : 2 * c ^ 2 ≤ r)
    (f : Fin (c * r) → Bool) :
    Monotone (colSortStep (by omega : 1 ≤ c) f) := by
  have hc1 : 1 ≤ c := by omega
  have hc0 : 0 < c := by omega
  have h : r / 2 * 2 = r := Nat.div_mul_cancel h2r
  have hh_ge : c ^ 2 ≤ r / 2 := by omega
  have hr0 : 0 < r := by
    have : 2 * 2 ^ 2 ≤ 2 * c ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc 2)
    omega
  have hcr_succ : (c - 1) * r + r = c * r := by
    cases c with | zero => omega | succ c' => simp [Nat.succ_mul]
  unfold colSortStep
  set allCols : Fin c → Bool := fun _ ↦ true
  set shiftCols : Fin c → Bool := fun q ↦ decide (q.val + 1 < c)
  set f1 := sortCols allCols f
  set f2 := f1 ∘ (transposePerm c r).symm
  set f3 := sortCols allCols f2
  set f4 := f3 ∘ transposePerm c r
  set f5 := sortCols allCols f4
  set f6 := f5 ∘ (shiftPerm c r hc1).symm
  set f7 := sortCols shiftCols f6
  set f8 := f7 ∘ shiftPerm c r hc1
  let z : Fin c → ℕ := fun j ↦ countFalse (colSlice f j)
  let Z : Fin c → ℕ := fun k ↦ countFalse (colSlice f2 k)
  let mBase : ℕ := ∑ j : Fin c, z j / c
  have hZ_bounds : ∀ k : Fin c, mBase ≤ Z k ∧ Z k ≤ mBase + c := by
    intro k
    have hZ_card : Z k = ((Finset.univ : Finset (Fin c)).biUnion fun j ↦
        (Finset.Ico (j.val * r) (j.val * r + z j)).filter fun x ↦ x % c = k.val).card := by
      have hcard_eq : Z k = ((Finset.univ.filter fun x : Fin (c * r) ↦
          x.val % c = k.val ∧ f1 x = false)).card := by
        unfold Z countFalse
        refine Finset.card_bij
          (fun i _ ↦ (transposePerm c r).symm ⟨k.val * r + i.val, by
            have h1 : k.val * r ≤ (c - 1) * r :=
              Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt k.isLt)
            omega⟩)
          (fun i hi ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun x hx ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          refine ⟨?_, hi⟩
          rw [transposePerm_symm_val]
          have hmod : (k.val * r + i.val) % r = i.val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          have hdiv : (k.val * r + i.val) / r = k.val := by
            rw [mul_comm, Nat.mul_add_div hr0, Nat.div_eq_of_lt i.isLt, add_zero]
          rw [hmod, hdiv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        · have h1 := (transposePerm c r).symm.injective hab
          have h2 := congrArg Fin.val h1; dsimp only at h2
          exact Fin.ext (by omega)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          let i : Fin r := ⟨x.val / c, Nat.div_lt_of_lt_mul x.isLt⟩
          have heq : (transposePerm c r).symm ⟨k.val * r + i.val, by
              have h1 : k.val * r ≤ (c - 1) * r :=
                Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt k.isLt)
              omega⟩ = x := by
            apply Fin.ext; rw [transposePerm_symm_val]
            have hmod : (k.val * r + i.val) % r = i.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
            have hdiv : (k.val * r + i.val) / r = k.val := by
              rw [mul_comm, Nat.mul_add_div hr0, Nat.div_eq_of_lt i.isLt, add_zero]
            rw [hmod, hdiv, ← hx.1, mul_comm, Nat.div_add_mod]
          refine ⟨i, ?_, heq⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          change f1 ((transposePerm c r).symm ⟨k.val * r + i.val, _⟩) = false
          rw [heq]; exact hx.2
      rw [hcard_eq]
      refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Ico] at hx ⊢
        let j : Fin c := ⟨x.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ x.isLt)⟩
        let off : Fin r := ⟨x.val % r, Nat.mod_lt _ hr0⟩
        have hf1_eq : f1 x = sortFn (colSlice f j) off := by
          have hxEq : x = ⟨j.val * r + off.val, by
              have h1 := Nat.div_add_mod' x.val r; exact h1.symm ▸ x.isLt⟩ := by
            apply Fin.ext; dsimp only [j, off]; exact (Nat.div_add_mod' x.val r).symm
          have hs := congrFun (colSlice_sortCols allCols f j) off
          simp only [allCols, ↓reduceIte, colSlice] at hs
          simpa [f1, ← hxEq] using hs
        rw [hf1_eq, sortFn_bool_eq_false_iff] at hx
        refine ⟨j, ⟨?_, ?_⟩, hx.1⟩
        · exact Nat.div_mul_le_self x.val r
        · have hdm := Nat.div_add_mod' x.val r
          have hoff : x.val % r < z j := hx.2
          dsimp only [j] at hoff ⊢; omega
      · intro n hn
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico] at hn
        rcases hn with ⟨j, ⟨hlo, hhi⟩, hmod⟩
        have hzj : z j ≤ r := countFalse_le (colSlice f j)
        have hn_lt : n < c * r := by
          have h1 : j.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt j.isLt)
          omega
        refine ⟨⟨n, hn_lt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hmod, ?_⟩
        have hrem : n - j.val * r < r := by omega
        have hdec : n = r * j.val + (n - j.val * r) := by rw [mul_comm]; omega
        have hrem_eq : n % r = n - j.val * r := by
          conv_lhs => rw [hdec]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        let off : Fin r := ⟨n % r, Nat.mod_lt _ hr0⟩
        have hs := congrFun (colSlice_sortCols allCols f j) off
        simp only [allCols, ↓reduceIte, colSlice] at hs
        have hfin : (⟨j.val * r + off.val, by
            have h1 : j.val * r ≤ (c - 1) * r :=
              Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt j.isLt)
            omega⟩ : Fin (c * r)) = ⟨n, hn_lt⟩ := by
          apply Fin.ext; dsimp only [off]; rw [hrem_eq]; omega
        rw [hfin] at hs
        rw [show f1 ⟨n, hn_lt⟩ = sortFn (colSlice f j) off from hs, sortFn_bool_eq_false_iff]
        have hoff_lt : off.val < z j := by dsimp only [off]; rw [hrem_eq]; omega
        exact hoff_lt
    rw [hZ_card, Finset.card_biUnion]
    · have hsum_lo : mBase ≤ ∑ j : Fin c,
          ((Finset.Ico (j.val * r) (j.val * r + z j)).filter fun x ↦ x % c = k.val).card := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (card_mod_interval_bounds c (j.val * r) (z j) k.val hc0).1 k.isLt
      have hsum_hi : ∑ j : Fin c,
          ((Finset.Ico (j.val * r) (j.val * r + z j)).filter fun x ↦ x % c = k.val).card ≤
          mBase + c := by
        calc ∑ j : Fin c,
              ((Finset.Ico (j.val * r) (j.val * r + z j)).filter fun x ↦ x % c = k.val).card
            ≤ ∑ j : Fin c, (z j / c + 1) :=
              Finset.sum_le_sum fun j _ ↦ (card_mod_interval_bounds c _ _ _ hc0).2
          _ = (∑ j : Fin c, z j / c) + ∑ _j : Fin c, 1 := Finset.sum_add_distrib
          _ = mBase + c := by simp [mBase]
      exact ⟨hsum_lo, hsum_hi⟩
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      have hz1 : z j₁ ≤ r := countFalse_le (colSlice f j₁)
      have hz2 : z j₂ ≤ r := countFalse_le (colSlice f j₂)
      have hdiv1 : x / r = j₁.val := by
        have hrem : x - j₁.val * r < r := by omega
        have hdec : x = r * j₁.val + (x - j₁.val * r) := by rw [mul_comm]; omega
        rw [hdec, Nat.mul_add_div hr0, Nat.div_eq_of_lt hrem, add_zero]
      have hdiv2 : x / r = j₂.val := by
        have hrem : x - j₂.val * r < r := by omega
        have hdec : x = r * j₂.val + (x - j₂.val * r) := by rw [mul_comm]; omega
        rw [hdec, Nat.mul_add_div hr0, Nat.div_eq_of_lt hrem, add_zero]
      exact hne (Fin.ext (hdiv1.symm.trans hdiv2))
  let mMin : ℕ := mBase
  let mMax : ℕ := min r (mBase + c)
  have hmBase_le_r : mBase ≤ r := le_trans (hZ_bounds ⟨0, hc0⟩).1 (countFalse_le _)
  let L : ℕ := mMin * c
  let R : ℕ := mMax * c
  have hLR_le : L ≤ R := Nat.mul_le_mul_right c (by dsimp only [mMin, mMax]; omega)
  have hR_le : R ≤ c * r := by
    dsimp only [R, mMax]; rw [mul_comm]; exact Nat.mul_le_mul_left c (Nat.min_le_left _ _)
  have hRL_diff : R - L ≤ r / 2 := by
    have h1 : mMax - mMin ≤ c := by dsimp only [mMin, mMax]; omega
    have h2 : R - L = (mMax - mMin) * c := (Nat.sub_mul mMax mMin c).symm
    have h3 : (mMax - mMin) * c ≤ c * c := Nat.mul_le_mul_right c h1
    have h4 : c * c = c ^ 2 := by ring
    omega
  have hf4_low : ∀ x : Fin (c * r), x.val < L → f4 x = false := by
    intro x hx
    let k : Fin c := ⟨x.val % c, Nat.mod_lt _ hc0⟩
    let row : Fin r := ⟨x.val / c, Nat.div_lt_of_lt_mul x.isLt⟩
    have hrow_lt : row.val < mMin := by
      dsimp only [row]; exact Nat.div_lt_of_lt_mul (mul_comm mMin c ▸ hx)
    have htr : transposePerm c r x = ⟨k.val * r + row.val, by
        have h1 : k.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt k.isLt)
        omega⟩ := by apply Fin.ext; rw [transposePerm_val]
    have hs := congrFun (colSlice_sortCols allCols f2 k) row
    simp only [allCols, ↓reduceIte, colSlice] at hs
    change f3 (transposePerm c r x) = false
    rw [htr, show f3 ⟨k.val * r + row.val, _⟩ = sortFn (colSlice f2 k) row from hs,
      sortFn_bool_eq_false_iff]
    exact lt_of_lt_of_le hrow_lt (hZ_bounds k).1
  have hf4_high : ∀ x : Fin (c * r), R ≤ x.val → f4 x = true := by
    intro x hx
    let k : Fin c := ⟨x.val % c, Nat.mod_lt _ hc0⟩
    let row : Fin r := ⟨x.val / c, Nat.div_lt_of_lt_mul x.isLt⟩
    have hrow_ge : mMax ≤ row.val := by
      dsimp only [row]
      exact (Nat.le_div_iff_mul_le hc0).mpr hx
    have htr : transposePerm c r x = ⟨k.val * r + row.val, by
        have h1 : k.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt k.isLt)
        omega⟩ := by apply Fin.ext; rw [transposePerm_val]
    have hs := congrFun (colSlice_sortCols allCols f2 k) row
    simp only [allCols, ↓reduceIte, colSlice] at hs
    change f3 (transposePerm c r x) = true
    rw [htr, show f3 ⟨k.val * r + row.val, _⟩ = sortFn (colSlice f2 k) row from hs]
    by_contra hne
    have hfls : sortFn (colSlice f2 k) row = false := by
      cases hval : sortFn (colSlice f2 k) row <;> simp_all
    rw [sortFn_bool_eq_false_iff] at hfls
    have hZm : countFalse (colSlice f2 k) ≤ mMax := le_min (countFalse_le _) (hZ_bounds k).2
    omega
  have hf5_col_mono : ∀ q : Fin c, Monotone (colSlice f5 q) := by
    intro q; rw [show colSlice f5 q = sortFn (colSlice f4 q) by
      have := colSlice_sortCols allCols f4 q; simpa [allCols] using this]
    exact sortFn_monotone _
  have hf5_col_false_of_lt : ∀ (q : Fin c) (t : ℕ), t ≤ r →
      (∀ off : Fin r, off.val < t → colSlice f4 q off = false) →
      ∀ off : Fin r, off.val < t → colSlice f5 q off = false := by
    intro q t ht hall off hoff
    have hcs : colSlice f5 q = sortFn (colSlice f4 q) := by
      have := colSlice_sortCols allCols f4 q; simpa [allCols] using this
    rw [hcs, sortFn_bool_eq_false_iff]
    have hsub : (Finset.univ.filter fun i : Fin r ↦ i.val < t) ⊆
        Finset.univ.filter fun i : Fin r ↦ colSlice f4 q i = false := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hall i hi
    have hcard : (Finset.univ.filter fun i : Fin r ↦ i.val < t).card = t := by
      have hbij : (Finset.univ.filter fun i : Fin r ↦ i.val < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro b hb
          have hb' := Finset.mem_range.mp hb
          exact ⟨⟨b, lt_of_lt_of_le hb' ht⟩, by simp [hb'], rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact lt_of_lt_of_le hoff hle
  have hf5_col_true_of_ge : ∀ (q : Fin c) (t : ℕ), t ≤ r →
      (∀ off : Fin r, t ≤ off.val → colSlice f4 q off = true) →
      ∀ off : Fin r, t ≤ off.val → colSlice f5 q off = true := by
    intro q t ht hall off hoff
    have hcs : colSlice f5 q = sortFn (colSlice f4 q) := by
      have := colSlice_sortCols allCols f4 q; simpa [allCols] using this
    rw [hcs]
    by_contra hne
    have hfls : sortFn (colSlice f4 q) off = false := by
      cases hval : sortFn (colSlice f4 q) off <;> simp_all
    rw [sortFn_bool_eq_false_iff] at hfls
    have hsub : (Finset.univ.filter fun i : Fin r ↦ colSlice f4 q i = false) ⊆
        Finset.univ.filter fun i : Fin r ↦ i.val < t := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge; push Not at hge
      have htr := hall i hge; rw [hi] at htr; cases htr
    have hcard : (Finset.univ.filter fun i : Fin r ↦ i.val < t).card = t := by
      have hbij : (Finset.univ.filter fun i : Fin r ↦ i.val < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro b hb
          have hb' := Finset.mem_range.mp hb
          exact ⟨⟨b, lt_of_lt_of_le hb' ht⟩, by simp [hb'], rfl⟩
      rw [hbij, Finset.card_range]
    have hle : countFalse (colSlice f4 q) ≤ t := hcard ▸ Finset.card_le_card hsub
    omega
  have hmid_lt : ∀ (q : Fin c), q.val + 1 < c → ∀ (off : Fin r),
      q.val * r + r / 2 + off.val < c * r := by
    intro q hqc off
    have h1 : (q.val + 1) * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (by omega)
    rw [Nat.succ_mul] at h1
    have := off.isLt; omega
  have hf6_col : ∀ (q : Fin c) (hqc : q.val + 1 < c) (off : Fin r),
      colSlice f6 q off = f5 ⟨q.val * r + r / 2 + off.val, hmid_lt q hqc off⟩ := by
    intro q hqc off
    simp only [colSlice, f6, Function.comp_apply]
    congr 1; apply Fin.ext; rw [shiftPerm_symm_val]
    have hlt : q.val * r + off.val + r / 2 < c * r := by have := hmid_lt q hqc off; omega
    rw [Nat.mod_eq_of_lt hlt]; dsimp only; omega
  have hf8_low_fixed : ∀ x : Fin (c * r), x.val < r / 2 → f8 x = f5 x := by
    intro x hx
    simp only [f8, Function.comp_apply]
    have hsh : (shiftPerm c r hc1 x).val = x.val + (c * r - r / 2) := by
      rw [shiftPerm_val]
      have hlt : x.val + (c * r - r / 2) < c * r := by
        have : r ≤ c * r := Nat.le_mul_of_pos_left r hc1; omega
      exact Nat.mod_eq_of_lt hlt
    have hdiv : (shiftPerm c r hc1 x).val / r = c - 1 := by
      rw [hsh]
      have hmul : r * (c - 1) = (c - 1) * r := mul_comm _ _
      have hdec : x.val + (c * r - r / 2) = r * (c - 1) + (x.val + (r - r / 2)) := by omega
      have hrem : x.val + (r - r / 2) < r := by omega
      rw [hdec, Nat.mul_add_div hr0, Nat.div_eq_of_lt hrem, add_zero]
    have hnot : shiftCols ⟨(shiftPerm c r hc1 x).val / r,
        Nat.div_lt_of_lt_mul (mul_comm c r ▸ (shiftPerm c r hc1 x).isLt)⟩ = false := by
      dsimp only [shiftCols]; rw [decide_eq_false_iff_not]; rw [hdiv]; omega
    have h7 : f7 (shiftPerm c r hc1 x) = f6 (shiftPerm c r hc1 x) := by
      unfold f7 sortCols; dsimp only; rw [hnot]; simp
    rw [h7]; simp [f6]
  have hf8_high_fixed : ∀ x : Fin (c * r), c * r - r / 2 ≤ x.val → f8 x = f5 x := by
    intro x hx
    simp only [f8, Function.comp_apply]
    have hsh : (shiftPerm c r hc1 x).val = x.val - r / 2 := by
      rw [shiftPerm_val]
      have : r ≤ c * r := Nat.le_mul_of_pos_left r hc1
      have hdec : x.val + (c * r - r / 2) = (x.val - r / 2) + c * r := by omega
      rw [hdec, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    have hdiv : (shiftPerm c r hc1 x).val / r = c - 1 := by
      rw [hsh]
      have hmul : r * (c - 1) = (c - 1) * r := mul_comm _ _
      have hdec : x.val - r / 2 = r * (c - 1) + (x.val - r / 2 - (c - 1) * r) := by omega
      have hrem : x.val - r / 2 - (c - 1) * r < r := by have := x.isLt; omega
      rw [hdec, Nat.mul_add_div hr0, Nat.div_eq_of_lt hrem, add_zero]
    have hnot : shiftCols ⟨(shiftPerm c r hc1 x).val / r,
        Nat.div_lt_of_lt_mul (mul_comm c r ▸ (shiftPerm c r hc1 x).isLt)⟩ = false := by
      dsimp only [shiftCols]; rw [decide_eq_false_iff_not]; rw [hdiv]; omega
    have h7 : f7 (shiftPerm c r hc1 x) = f6 (shiftPerm c r hc1 x) := by
      unfold f7 sortCols; dsimp only; rw [hnot]; simp
    rw [h7]; simp [f6]
  have hf8_mid : ∀ (q : Fin c) (hqc : q.val + 1 < c) (off : Fin r),
      f8 ⟨q.val * r + r / 2 + off.val, hmid_lt q hqc off⟩ = sortFn (colSlice f6 q) off := by
    intro q hqc off
    simp only [f8, Function.comp_apply]
    have hsh : shiftPerm c r hc1 ⟨q.val * r + r / 2 + off.val, hmid_lt q hqc off⟩ =
        ⟨q.val * r + off.val, by
          have h1 : q.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt q.isLt)
          have := off.isLt; omega⟩ := by
      apply Fin.ext; rw [shiftPerm_val]; dsimp only
      have : r ≤ c * r := Nat.le_mul_of_pos_left r hc1
      have hdec : q.val * r + r / 2 + off.val + (c * r - r / 2) =
        (q.val * r + off.val) + c * r := by
        omega
      have hlt : q.val * r + off.val < c * r := by
        have h1 : q.val * r ≤ (c - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt q.isLt)
        have := off.isLt; omega
      rw [hdec, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hsh]
    have hs := congrFun (colSlice_sortCols shiftCols f6 q) off
    simp only [shiftCols, hqc, decide_true, ↓reduceIte, colSlice] at hs
    exact hs
  let j₀ := L / r
  by_cases hsame : R ≤ (j₀ + 1) * r
  · have hf5_mono : Monotone f5 := by
      intro x y hxy
      let qx : Fin c := ⟨x.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ x.isLt)⟩
      let qy : Fin c := ⟨y.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ y.isLt)⟩
      let ox : Fin r := ⟨x.val % r, Nat.mod_lt _ hr0⟩
      let oy : Fin r := ⟨y.val % r, Nat.mod_lt _ hr0⟩
      have hxq : f5 x = colSlice f5 qx ox := by
        unfold colSlice; congr 1; apply Fin.ext; dsimp only [qx,
          ox]; exact (Nat.div_add_mod' x.val r).symm
      have hyq : f5 y = colSlice f5 qy oy := by
        unfold colSlice; congr 1; apply Fin.ext; dsimp only [qy,
          oy]; exact (Nat.div_add_mod' y.val r).symm
      have hqle : qx.val ≤ qy.val := Nat.div_le_div_right hxy
      by_cases hqeq : qx = qy
      · rw [hxq, hyq, hqeq]
        have hole : ox ≤ oy := by
          have h1 := Nat.div_add_mod' x.val r
          have h2 := Nat.div_add_mod' y.val r
          have h3 : x.val / r = y.val / r := congrArg Fin.val hqeq
          have hle_val : x.val ≤ y.val := hxy
          exact Fin.le_def.mpr (by dsimp only [ox, oy]; rw [h3] at h1; omega)
        exact hf5_col_mono qy hole
      · have hqlt : qx.val < qy.val := lt_of_le_of_ne hqle (fun h ↦ hqeq (Fin.ext h))
        by_cases hxj : qx.val < j₀
        · have hfls : colSlice f5 qx ox = false :=
            hf5_col_false_of_lt qx r le_rfl (fun off _ ↦ hf4_low _ (by
              have h1 : (qx.val + 1) * r ≤ j₀ * r := Nat.mul_le_mul_right r (by omega)
              have h2 : j₀ * r ≤ L := Nat.div_mul_le_self L r
              rw [Nat.succ_mul] at h1; dsimp only; have := off.isLt; omega)) ox ox.isLt
          rw [hxq, hfls]; exact Bool.false_le _
        · have hyj : j₀ + 1 ≤ qy.val := by omega
          have htr : colSlice f5 qy oy = true :=
            hf5_col_true_of_ge qy 0 (Nat.zero_le r) (fun off _ ↦ hf4_high _ (by
              have h1 : (j₀ + 1) * r ≤ qy.val * r := Nat.mul_le_mul_right r hyj
              dsimp only; omega)) oy (Nat.zero_le _)
          rw [hyq, htr]; exact Bool.le_true _
    have hf8_eq : f8 = f5 := by
      funext x
      by_cases h1 : x.val < r / 2
      · exact hf8_low_fixed x h1
      · by_cases h2 : c * r - r / 2 ≤ x.val
        · exact hf8_high_fixed x h2
        · let y := x.val - r / 2
          have hy_lt : y < (c - 1) * r := by omega
          let q : Fin c := ⟨y / r, by
            have : y / r < c - 1 := Nat.div_lt_of_lt_mul (mul_comm (c - 1) r ▸ hy_lt)
            omega⟩
          have hqc : q.val + 1 < c := by
            have : y / r < c - 1 := Nat.div_lt_of_lt_mul (mul_comm (c - 1) r ▸ hy_lt)
            dsimp only [q]; omega
          let off : Fin r := ⟨y % r, Nat.mod_lt _ hr0⟩
          have hxEq : x = ⟨q.val * r + r / 2 + off.val, hmid_lt q hqc off⟩ := by
            apply Fin.ext; dsimp only [q, off]
            have hdm := Nat.div_add_mod' y r; omega
          rw [hxEq, hf8_mid q hqc off]
          have hcol_mono : Monotone (colSlice f6 q) := by
            intro a b hab
            rw [hf6_col q hqc a, hf6_col q hqc b]
            exact hf5_mono (Fin.le_def.mpr (by dsimp only; omega))
          rw [sortFn_of_monotone hcol_mono, hf6_col q hqc off]
    rw [hf8_eq]; exact hf5_mono
  · push Not at hsame
    have hjc : j₀ + 1 < c := by
      by_contra hge; push Not at hge
      have h1 : c * r ≤ (j₀ + 1) * r := Nat.mul_le_mul_right r hge
      omega
    have hj0_lt : j₀ < c := by omega
    have hL_ge : j₀ * r + r / 2 ≤ L := by rw [Nat.succ_mul] at hsame; omega
    have hR_le_mid : R ≤ (j₀ + 1) * r + r / 2 := by
      have hL_lt : L < (j₀ + 1) * r := by
        have := Nat.lt_div_mul_add (a := L) hr0
        dsimp only [j₀]; rw [Nat.succ_mul]; omega
      omega
    have hf5_low : ∀ x : Fin (c * r), x.val < j₀ * r + r / 2 → f5 x = false := by
      intro x hx
      let q : Fin c := ⟨x.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ x.isLt)⟩
      let off : Fin r := ⟨x.val % r, Nat.mod_lt _ hr0⟩
      have hxq : f5 x = colSlice f5 q off := by
        unfold colSlice; congr 1; apply Fin.ext; dsimp only [q,
          off]; exact (Nat.div_add_mod' x.val r).symm
      rw [hxq]
      by_cases hqj : q.val < j₀
      · exact hf5_col_false_of_lt q r le_rfl (fun i _ ↦ hf4_low _ (by
          have h1 : (q.val + 1) * r ≤ j₀ * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.succ_mul] at h1; dsimp only; have := i.isLt; omega)) off off.isLt
      · have hqeq : q.val = j₀ := by
          have : x.val < (j₀ + 1) * r := by rw [Nat.succ_mul]; omega
          have : x.val / r < j₀ + 1 := Nat.div_lt_of_lt_mul (mul_comm (j₀ + 1) r ▸ this)
          dsimp only [q] at hqj ⊢; omega
        have hoff_lt : off.val < r / 2 := by
          have hdm := Nat.div_add_mod' x.val r
          have hdiv : x.val / r = j₀ := hqeq
          dsimp only [off]; rw [hdiv] at hdm; omega
        exact hf5_col_false_of_lt q (r / 2) (Nat.div_le_self r 2) (fun i hi ↦ hf4_low _ (by
          dsimp only; rw [hqeq]; omega)) off hoff_lt
    have hf5_high : ∀ x : Fin (c * r), (j₀ + 1) * r + r / 2 ≤ x.val → f5 x = true := by
      intro x hx
      let q : Fin c := ⟨x.val / r, Nat.div_lt_of_lt_mul (mul_comm c r ▸ x.isLt)⟩
      let off : Fin r := ⟨x.val % r, Nat.mod_lt _ hr0⟩
      have hxq : f5 x = colSlice f5 q off := by
        unfold colSlice; congr 1; apply Fin.ext; dsimp only [q,
          off]; exact (Nat.div_add_mod' x.val r).symm
      rw [hxq]
      by_cases hqj : j₀ + 1 < q.val
      · exact hf5_col_true_of_ge q 0 (Nat.zero_le r) (fun i _ ↦ hf4_high _ (by
          have h1 : (j₀ + 2) * r ≤ q.val * r := Nat.mul_le_mul_right r (by omega)
          rw [show (j₀ + 2) * r = (j₀ + 1) * r + r by ring] at h1; dsimp only; omega)) off
          (Nat.zero_le _)
      · have hqeq : q.val = j₀ + 1 := by
          have h1 : (j₀ + 1) * r ≤ x.val := by omega
          have h2 : j₀ + 1 ≤ x.val / r := (Nat.le_div_iff_mul_le hr0).mpr h1
          dsimp only [q] at hqj ⊢; omega
        have hoff_ge : r / 2 ≤ off.val := by
          have hdm := Nat.div_add_mod' x.val r
          have hdiv : x.val / r = j₀ + 1 := hqeq
          dsimp only [off]; rw [hdiv] at hdm; omega
        exact hf5_col_true_of_ge q (r / 2) (Nat.div_le_self r 2) (fun i hi ↦ hf4_high _ (by
          dsimp only; rw [hqeq]; omega)) off hoff_ge
    have hf8_low : ∀ x : Fin (c * r), x.val < j₀ * r + r / 2 → f8 x = false := by
      intro x hx
      by_cases h1 : x.val < r / 2
      · rw [hf8_low_fixed x h1]; exact hf5_low x hx
      · let y := x.val - r / 2
        have hy_lt : y < j₀ * r := by omega
        let q : Fin c := ⟨y / r, lt_trans (Nat.div_lt_of_lt_mul (mul_comm j₀ r ▸ hy_lt)) hj0_lt⟩
        have hqj : q.val < j₀ := Nat.div_lt_of_lt_mul (mul_comm j₀ r ▸ hy_lt)
        have hqc : q.val + 1 < c := by omega
        let off : Fin r := ⟨y % r, Nat.mod_lt _ hr0⟩
        have hxEq : x = ⟨q.val * r + r / 2 + off.val, hmid_lt q hqc off⟩ := by
          apply Fin.ext; dsimp only [q, off]
          have hdm := Nat.div_add_mod' y r; omega
        rw [hxEq, hf8_mid q hqc off]
        have hall_fls : colSlice f6 q = fun _ ↦ false := by
          funext i; rw [hf6_col q hqc i]; apply hf5_low
          have h1' : (q.val + 1) * r ≤ j₀ * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.succ_mul] at h1'; dsimp only; have := i.isLt; omega
        rw [hall_fls, sortFn_of_monotone (fun _ _ _ ↦ le_rfl)]
    have hf8_high : ∀ x : Fin (c * r), (j₀ + 1) * r + r / 2 ≤ x.val → f8 x = true := by
      intro x hx
      by_cases h2 : c * r - r / 2 ≤ x.val
      · rw [hf8_high_fixed x h2]; exact hf5_high x hx
      · let y := x.val - r / 2
        have hy_lt : y < (c - 1) * r := by omega
        let q : Fin c := ⟨y / r, by
          have : y / r < c - 1 := Nat.div_lt_of_lt_mul (mul_comm (c - 1) r ▸ hy_lt); omega⟩
        have hqc : q.val + 1 < c := by
          have : y / r < c - 1 := Nat.div_lt_of_lt_mul (mul_comm (c - 1) r ▸ hy_lt)
          dsimp only [q]; omega
        have hqj : j₀ + 1 ≤ q.val := (Nat.le_div_iff_mul_le hr0).mpr (by omega)
        let off : Fin r := ⟨y % r, Nat.mod_lt _ hr0⟩
        have hxEq : x = ⟨q.val * r + r / 2 + off.val, hmid_lt q hqc off⟩ := by
          apply Fin.ext; dsimp only [q, off]
          have hdm := Nat.div_add_mod' y r; omega
        rw [hxEq, hf8_mid q hqc off]
        have hall_tr : colSlice f6 q = fun _ ↦ true := by
          funext i; rw [hf6_col q hqc i]; apply hf5_high
          have h1' : (j₀ + 1) * r ≤ q.val * r := Nat.mul_le_mul_right r hqj
          dsimp only; omega
        rw [hall_tr, sortFn_of_monotone (fun _ _ _ ↦ le_rfl)]
    intro x y hxy
    by_cases hx_lo : x.val < j₀ * r + r / 2
    · rw [hf8_low x hx_lo]; exact Bool.false_le _
    · by_cases hy_hi : (j₀ + 1) * r + r / 2 ≤ y.val
      · rw [hf8_high y hy_hi]; exact Bool.le_true _
      · let q₀ : Fin c := ⟨j₀, hj0_lt⟩
        have hq₀c : q₀.val + 1 < c := hjc
        let ox : Fin r := ⟨x.val - (j₀ * r + r / 2), by rw [Nat.succ_mul] at hy_hi; omega⟩
        let oy : Fin r := ⟨y.val - (j₀ * r + r / 2), by rw [Nat.succ_mul] at hy_hi; omega⟩
        have hxEq : x = ⟨q₀.val * r + r / 2 + ox.val, hmid_lt q₀ hq₀c ox⟩ := by
          apply Fin.ext; dsimp only [q₀, ox]; omega
        have hyEq : y = ⟨q₀.val * r + r / 2 + oy.val, hmid_lt q₀ hq₀c oy⟩ := by
          apply Fin.ext; dsimp only [q₀, oy]; omega
        rw [hxEq, hyEq, hf8_mid q₀ hq₀c ox, hf8_mid q₀ hq₀c oy]
        exact sortFn_monotone (colSlice f6 q₀) (Fin.le_def.mpr (by dsimp only [ox, oy]; omega))

/-- **General ColumnSort correctness**: for ANY `[LinearOrder α]`, `2 ≤ c`, `2 ∣ r`, and
`2 * c ^ 2 ≤ r`, `colSortStep` computes `sortFn f`! -/
theorem colSortStep_eq_sortFn [LinearOrder α] {c r : ℕ} (hc : 2 ≤ c) (h2r : 2 ∣ r)
    (hcr : 2 * c ^ 2 ≤ r) (f : Fin (c * r) → α) :
    colSortStep (by omega : 1 ≤ c) f = sortFn f := by
  apply eq_sortFn_of_perm_monotone (colSortStep_perm (by omega) f)
  rw [monotone_iff_threshold_bool]
  intro t
  have hmono_t : Monotone (fun x : α ↦ decide (t < x)) := by
    intro a b hab
    by_cases h : t < a
    · simp [h, lt_of_lt_of_le h hab]
    · simp [h]
  have hcomp := comp_colSortStep_of_monotone (by omega : 1 ≤ c)
    (fun x : α ↦ decide (t < x)) hmono_t f
  have hres := colSortStep_bool_monotone hc h2r hcr ((fun x : α ↦ decide (t < x)) ∘ f)
  rw [← hcomp] at hres
  exact hres

end ColumnSortCombinatorics

end Papers.arxiv_2404_13486
