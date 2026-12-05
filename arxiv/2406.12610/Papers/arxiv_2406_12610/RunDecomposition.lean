module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12610.ModifiedInversion
import PaperLib.Combinatorics.Derangements.MajorIndex
import Mathlib.Tactic.FinCases

/-!
# Rightmost Insertion, Maximal Runs, and Subdiagonal Permutations

This module formalizes the rightmost-insertion maps and maximal increasing/decreasing run
decomposition from the opening of Section 6 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan,
*Modified difference ascent sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 2009–2086), under standard Lean axioms.

## Main declarations

- `liftLastPerm`, `deleteLastPerm`, `liftLastPermEquiv`, `revPerm_mul_liftLastPerm`,
  `liftLastPerm_maxHatPerm`: insertion/deletion at the rightmost position of `Equiv.Perm (Fin n)`
  and compatibility with `maxHatPerm`.
- `maximalRuns`, `breakCount`, `incRuns`, `decRuns`, `incRunCount`, `decRunCount`, `incRunIndex`,
  `decRunIndex`: unique maximal increasing/decreasing run decompositions and 1-based run indices.
- `incRunIndex_eq_sub_prefixAscCount` (`\eqref{eq_indx}`), `decRunIndex_eq_sub_prefixWDesCount`,
  `incRunCount_eq`, `decRunCount_eq`: run-index and run-count formulas via `dAscCount 0` and
  `wDesCount`.
- `IsIRSuperdiagonal`, `IsIRSubdiagonal`, `IsDRSuperdiagonal`, `IsDRSubdiagonal`, and complement
  equivalences `isDRSuperdiagonal_revPerm_mul_iff`, `isIRSuperdiagonal_revPerm_mul_iff`,
  `isDRSubdiagonal_revPerm_mul_iff`, `isIRSubdiagonal_revPerm_mul_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Rightmost insertion `liftLastPerm` and removal `deleteLastPerm` -/

private def predAboveVal {n : ℕ} (a y : Fin (n + 1)) (hy : y ≠ a) : Fin n :=
  ⟨if y.val < a.val then y.val else y.val - 1, by
    have := a.isLt; have := y.isLt; have : y.val ≠ a.val := fun h ↦ hy (Fin.ext h)
    split_ifs <;> omega⟩

private theorem succAbove_predAboveVal {n : ℕ} (a y : Fin (n + 1)) (hy : y ≠ a) :
    a.succAbove (predAboveVal a y hy) = y := by
  have hne : y.val ≠ a.val := fun h ↦ hy (Fin.ext h)
  by_cases hlt : y.val < a.val
  · rw [Fin.succAbove_of_castSucc_lt a _ (Fin.lt_def.mpr (by simp [predAboveVal, hlt]))]
    exact Fin.ext (by simp [predAboveVal, hlt])
  · rw [Fin.succAbove_of_le_castSucc a _ (Fin.le_def.mpr (by simp [predAboveVal, hlt]; omega))]
    exact Fin.ext (by simp [predAboveVal, hlt]; omega)

private theorem predAboveVal_succAbove {n : ℕ} (a : Fin (n + 1)) (x : Fin n) :
    predAboveVal a (a.succAbove x) (Fin.succAbove_ne a x) = x := by
  ext; simp only [predAboveVal]; by_cases hlt : x.castSucc < a
  · have hv : x.val < a.val := Fin.lt_def.mp hlt
    rw [Fin.succAbove_of_castSucc_lt a x hlt]; simp [hv]
  · have hv : a.val ≤ x.val := Fin.le_def.mp (not_lt.mp hlt)
    rw [Fin.succAbove_of_le_castSucc a x (not_lt.mp hlt)]; simp [show ¬ x.val + 1 < a.val by omega]

/-- Insert value `a : Fin (n + 1)` at `Fin.last n` of `π`, incrementing values `≥ a` by `1`. -/
def liftLastPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases a (fun i ↦ a.succAbove (π i))
  invFun y := if hy : y = a then Fin.last n else (π.symm (predAboveVal a y hy)).castSucc
  left_inv := Fin.lastCases (by simp) fun i ↦ by
    simp [Fin.succAbove_ne a (π i), predAboveVal_succAbove]
  right_inv y := by by_cases hy : y = a <;> simp [hy, succAbove_predAboveVal]
theorem liftLastPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    ⇑(liftLastPerm π a) = Fin.lastCases a (fun i ↦ a.succAbove (π i)) := by rfl
@[simp, grind =] theorem liftLastPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    liftLastPerm π a (Fin.last n) = a := by rw [liftLastPerm_def]; simp
@[simp, grind =] theorem liftLastPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : Fin (n + 1)) (i : Fin n) :
    liftLastPerm π a i.castSucc = a.succAbove (π i) := by rw [liftLastPerm_def]; simp

theorem val_liftLastPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1))
    (i : Fin n) :
    (liftLastPerm π a i.castSucc : ℕ) = (π i : ℕ) + if a.val ≤ (π i : ℕ) then 1 else 0 := by
  rw [liftLastPerm_castSucc]; by_cases h : (π i).castSucc < a
  · have hv : (π i : ℕ) < a.val := Fin.lt_def.mp h
    rw [Fin.succAbove_of_castSucc_lt a (π i) h]; simp [show ¬ a.val ≤ (π i : ℕ) by omega]
  · have hv : a.val ≤ (π i : ℕ) := Fin.le_def.mp (not_lt.mp h)
    rw [Fin.succAbove_of_le_castSucc a (π i) (not_lt.mp h)]; simp [hv]

/-- Delete the final entry of `σ : Equiv.Perm (Fin (n + 1))` and standardize onto `Fin n`. -/
def deleteLastPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun i := predAboveVal (σ (Fin.last n)) (σ i.castSucc)
    (fun h ↦ Fin.castSucc_ne_last i (σ.injective h))
  invFun x := let j := σ.symm ((σ (Fin.last n)).succAbove x)
    ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦
      Fin.succAbove_ne (σ (Fin.last n)) x
        (by simpa [j] using congrArg σ (Fin.ext (by simpa using h) : j = Fin.last n))⟩
  left_inv i := Fin.ext (by
    dsimp only; rw [succAbove_predAboveVal, Equiv.symm_apply_apply, Fin.val_castSucc])
  right_inv x := Fin.succAbove_right_injective (p := σ (Fin.last n)) (by
    dsimp only; set j := σ.symm ((σ (Fin.last n)).succAbove x)
    rw [succAbove_predAboveVal, show (⟨j.val, _⟩ : Fin n).castSucc = j from Fin.ext rfl,
      Equiv.apply_symm_apply])

@[simp, grind =] theorem succAbove_deleteLastPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin n) : (σ (Fin.last n)).succAbove (deleteLastPerm σ i) = σ i.castSucc :=
  succAbove_predAboveVal _ _ (fun h ↦ Fin.castSucc_ne_last i (σ.injective h))
@[simp] theorem deleteLastPerm_liftLastPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    deleteLastPerm (liftLastPerm π a) = π := Equiv.ext fun i ↦ Fin.succAbove_right_injective (by
  have h1 := succAbove_deleteLastPerm (liftLastPerm π a) i
  rwa [liftLastPerm_last, liftLastPerm_castSucc] at h1)
@[simp] theorem liftLastPerm_deleteLastPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    liftLastPerm (deleteLastPerm σ) (σ (Fin.last n)) = σ :=
  Equiv.ext (Fin.lastCases (liftLastPerm_last _ _) fun i ↦ by
    rw [liftLastPerm_castSucc, succAbove_deleteLastPerm])

/-- Equivalence `Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1))`. -/
def liftLastPermEquiv (n : ℕ) : Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := liftLastPerm p.1 p.2
  invFun σ := (deleteLastPerm σ, σ (Fin.last n))
  left_inv p := Prod.ext (deleteLastPerm_liftLastPerm p.1 p.2) (liftLastPerm_last p.1 p.2)
  right_inv σ := liftLastPerm_deleteLastPerm σ
@[simp, grind =] theorem liftLastPermEquiv_apply (n : ℕ) (p : Equiv.Perm (Fin n) × Fin (n + 1)) :
    liftLastPermEquiv n p = liftLastPerm p.1 p.2 := by rfl
@[simp, grind =] theorem liftLastPermEquiv_symm_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (liftLastPermEquiv n).symm σ = (deleteLastPerm σ, σ (Fin.last n)) := by rfl

theorem revPerm_mul_liftLastPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    Fin.revPerm * liftLastPerm π a = liftLastPerm (Fin.revPerm * π) a.rev :=
  Equiv.ext fun k ↦ Fin.ext (Fin.lastCases (by simp [Fin.revPerm_apply]) (fun i ↦ by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, val_liftLastPerm_castSucc]
    have := (π i).isLt; have := a.isLt; split_ifs <;> omega) k)

/-- `maxHatPerm` satisfies `liftLastPerm (maxHatPerm β) ⟨a, ha⟩ = maxHatPerm α` when
`invToNatSeq α = snocSeq (invToNatSeq β) a`. -/
theorem liftLastPerm_maxHatPerm {m : ℕ} (α : Combinatorics.InversionSequence (m + 1))
    (β : Combinatorics.InversionSequence m) (a : ℕ) (ha : a < m + 1)
    (hα : invToNatSeq α = snocSeq (invToNatSeq β) a) :
    liftLastPerm (maxHatPerm β) ⟨a, ha⟩ = maxHatPerm α := by
  have hsnoc := maxHat_snocSeq α β a hα
  refine Equiv.ext fun k ↦ Fin.ext (Fin.lastCases ?_ (fun i ↦ ?_) k)
  · have h := congrFun hsnoc (Fin.last m)
    simp only [endToNatSeq_apply, val_maxHat_apply, snocSeq_last] at h
    rw [liftLastPerm_last, Fin.val_mk, val_maxHatPerm_apply, ← h]
  · have h := congrFun hsnoc i.castSucc
    simp only [endToNatSeq_apply, val_maxHat_apply, snocSeq_castSucc, liftGe_apply] at h
    rw [val_liftLastPerm_castSucc, val_maxHatPerm_apply, val_maxHatPerm_apply]; exact h.symm

/-! ### Maximal increasing and decreasing runs, run indices, and subdiagonality -/

/-- Partition a list `l : List α` into maximal contiguous `R`-chains. -/
def maximalRuns {α : Type*} (R : α → α → Bool) : List α → List (List α)
  | [] => [] | [x] => [[x]]
  | x :: y :: rest => match maximalRuns R (y :: rest) with
    | [] => [[x]] | r :: rs => if R x y then (x :: r) :: rs else [x] :: r :: rs
@[simp] theorem maximalRuns_nil {α : Type*} (R : α → α → Bool) : maximalRuns R [] = [] := by rfl
@[simp] theorem maximalRuns_singleton {α : Type*} (R : α → α → Bool) (x : α) :
    maximalRuns R [x] = [[x]] := by rfl
private theorem maximalRuns_cons_cons {α : Type*} (R : α → α → Bool) (x y : α)
    (rest : List α) : maximalRuns R (x :: y :: rest) = match maximalRuns R (y :: rest) with
      | [] => [[x]] | r :: rs => if R x y then (x :: r) :: rs else [x] :: r :: rs := rfl

theorem maximalRuns_ne_nil {α : Type*} (R : α → α → Bool) :
    ∀ {l : List α}, l ≠ [] → maximalRuns R l ≠ []
  | [], h => absurd rfl h | [_], _ => by simp
  | x :: y :: rest, _ => by
    rw [maximalRuns_cons_cons]; cases maximalRuns R (y :: rest) with
    | nil => simp | cons _ _ => split_ifs <;> simp

theorem flatten_maximalRuns {α : Type*} (R : α → α → Bool) :
    ∀ l : List α, (maximalRuns R l).flatten = l
  | [] => rfl | [_] => rfl
  | x :: y :: rest => by
    have ih := flatten_maximalRuns R (y :: rest); rw [maximalRuns_cons_cons]
    cases hm : maximalRuns R (y :: rest) with
    | nil => exact absurd hm (maximalRuns_ne_nil R (List.cons_ne_nil y rest))
    | cons _ _ => rw [hm] at ih; split_ifs <;> simpa using ih

theorem mem_maximalRuns_ne_nil {α : Type*} (R : α → α → Bool) :
    ∀ {l b : List α}, b ∈ maximalRuns R l → b ≠ []
  | [], _, hb => by simp only [maximalRuns_nil, List.not_mem_nil] at hb
  | [_], _, hb => by simp only [maximalRuns_singleton, List.mem_singleton] at hb; subst hb; simp
  | x :: y :: rest, _, hb => by
    rw [maximalRuns_cons_cons] at hb; cases hm : maximalRuns R (y :: rest) with
    | nil => exact absurd hm (maximalRuns_ne_nil R (List.cons_ne_nil y rest))
    | cons r _ =>
      rw [hm] at hb; dsimp only at hb
      split_ifs at hb <;> rcases List.mem_cons.mp hb with rfl | hmem
      exacts [by simp, mem_maximalRuns_ne_nil R (hm ▸ List.mem_cons_of_mem r hmem),
        by simp, mem_maximalRuns_ne_nil R (hm ▸ hmem)]

private theorem maximalRuns_cons_cons_decomp {α : Type*} (R : α → α → Bool) (x y : α)
    (rest : List α) : ∃ zs rs, maximalRuns R (y :: rest) = (y :: zs) :: rs ∧
      maximalRuns R (x :: y :: rest) =
        if R x y then (x :: y :: zs) :: rs else [x] :: (y :: zs) :: rs := by
  cases hm : maximalRuns R (y :: rest) with
  | nil => exact absurd hm (maximalRuns_ne_nil R (List.cons_ne_nil y rest))
  | cons r rs => cases r with
    | nil => exact absurd rfl (mem_maximalRuns_ne_nil R (hm ▸ List.mem_cons_self))
    | cons h' zs =>
      have hfl := flatten_maximalRuns R (y :: rest)
      rw [hm, List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
      rcases hfl with ⟨rfl, _⟩; exact ⟨zs, rs, rfl, by rw [maximalRuns_cons_cons, hm]⟩

theorem isChain_of_mem_maximalRuns {α : Type*} (R : α → α → Bool) :
    ∀ {l b : List α}, b ∈ maximalRuns R l → b.IsChain (fun a c ↦ R a c = true)
  | [], _, hb => by simp only [maximalRuns_nil, List.not_mem_nil] at hb
  | [x], _, hb => by
    simp only [maximalRuns_singleton, List.mem_singleton] at hb; subst hb; exact .singleton x
  | x :: y :: rest, _, hb => by
    rcases maximalRuns_cons_cons_decomp R x y rest with ⟨zs, rs, hm, hm_eq⟩
    rw [hm_eq] at hb; split_ifs at hb with hxy <;> rcases List.mem_cons.mp hb with rfl | hmem
    exacts [.cons_cons hxy (isChain_of_mem_maximalRuns R (hm ▸ List.mem_cons_self)),
      isChain_of_mem_maximalRuns R (hm ▸ List.mem_cons_of_mem (y :: zs) hmem),
      .singleton x, isChain_of_mem_maximalRuns R (hm ▸ hmem)]

private theorem maximalRuns_adj_false_aux {α : Type*} (R : α → α → Bool) :
    ∀ (l : List α) (L : List (List α)), L = maximalRuns R l → (hne : ∀ b ∈ L, b ≠ []) →
      ∀ (j : ℕ) (hj : j + 1 < L.length),
        R (L[j].getLast (hne _ (List.getElem_mem (Nat.lt_of_succ_lt hj))))
          (L[j + 1].head (hne _ (List.getElem_mem hj))) = false
  | [], _, hL, _, _, hj => by subst hL; simp at hj
  | [_], _, hL, _, _, hj => by subst hL; simp at hj
  | x :: y :: rest, L, hL, _, j, hj => by
    rcases maximalRuns_cons_cons_decomp R x y rest with ⟨zs, rs, hm, hm_eq⟩
    rw [hm_eq] at hL; split_ifs at hL with hxy <;> subst hL
    · have ih := maximalRuns_adj_false_aux R (y :: rest) ((y :: zs) :: rs) hm.symm
        (fun _ hb ↦ mem_maximalRuns_ne_nil R (hm ▸ hb)) j hj
      rcases j with _ | _ <;> simpa using ih
    · rcases j with _ | j'
      · simpa using Bool.eq_false_iff.mpr hxy
      · exact maximalRuns_adj_false_aux R (y :: rest) ((y :: zs) :: rs) hm.symm
          (fun _ hb ↦ mem_maximalRuns_ne_nil R (hm ▸ hb)) j' (by simpa using hj)

/-- Adjacent blocks in `maximalRuns R l` cannot be merged across their boundary. -/
theorem maximalRuns_adj_false {α : Type*} (R : α → α → Bool) (l : List α) (j : ℕ)
    (hj : j + 1 < (maximalRuns R l).length) :
    R ((maximalRuns R l)[j].getLast
        (mem_maximalRuns_ne_nil R (List.getElem_mem (Nat.lt_of_succ_lt hj))))
      ((maximalRuns R l)[j + 1].head (mem_maximalRuns_ne_nil R (List.getElem_mem hj))) = false :=
  maximalRuns_adj_false_aux R l (maximalRuns R l) rfl (fun _ ↦ mem_maximalRuns_ne_nil R) j hj

private theorem maximalRuns_append_chain {α : Type*} (R : α → α → Bool) :
    ∀ (b rest : List α) (hb : b ≠ []), b.IsChain (fun a c ↦ R a c = true) →
      (∀ (y : α) (ys : List α), rest = y :: ys → R (b.getLast hb) y = false) →
      maximalRuns R (b ++ rest) = b :: maximalRuns R rest
  | [], _, hb, _, _ => absurd rfl hb | [_], [], _, _, _ => by simp
  | [a], y :: ys, _, _, hbd => by
    rcases maximalRuns_cons_cons_decomp R a y ys with ⟨zs, rs, hm, hm_eq⟩
    have hy := hbd y ys rfl; simp only [List.getLast_singleton] at hy
    change maximalRuns R (a :: y :: ys) = [a] :: maximalRuns R (y :: ys); rw [hm_eq, hm, hy]; simp
  | a :: c :: cs, rest, _, hch, hbd => by
    have hp := List.isChain_cons_cons.mp hch
    have ih := maximalRuns_append_chain R (c :: cs) rest (List.cons_ne_nil c cs) hp.2
      fun y ys hys ↦ by simpa using hbd y ys hys
    change maximalRuns R (a :: c :: (cs ++ rest)) = (a :: c :: cs) :: maximalRuns R rest
    rw [maximalRuns_cons_cons, show c :: (cs ++ rest) = (c :: cs) ++ rest from rfl, ih]
    simp [hp.1]

/-- Uniqueness of maximal contiguous `R`-run decompositions. -/
theorem eq_maximalRuns_of_spec {α : Type*} (R : α → α → Bool) (L : List (List α))
    (hne : ∀ b ∈ L, b ≠ []) (hch : ∀ b ∈ L, b.IsChain (fun a c ↦ R a c = true))
    (hbd : ∀ (j : ℕ) (hj : j + 1 < L.length),
      R (L[j].getLast (hne _ (List.getElem_mem (Nat.lt_of_succ_lt hj))))
        (L[j + 1].head (hne _ (List.getElem_mem hj))) = false) :
    L = maximalRuns R L.flatten := by
  induction L with
  | nil => rfl
  | cons b L' ih =>
    have ih' := ih (fun _ hc ↦ hne _ (List.mem_cons_of_mem b hc))
      (fun _ hc ↦ hch _ (List.mem_cons_of_mem b hc)) (fun j hj ↦ hbd (j + 1) (by simpa using hj))
    rw [List.flatten_cons, maximalRuns_append_chain R b L'.flatten
      (hne b List.mem_cons_self) (hch b List.mem_cons_self)]
    · exact congrArg (b :: ·) ih'
    · rintro y ys hys; cases L' with
      | nil => simp at hys
      | cons b₂ _ => cases b₂ with
        | nil => exact absurd rfl (hne [] (List.mem_cons_of_mem b List.mem_cons_self))
        | cons a _ =>
          have h0 := hbd 0 (by simp); have ha : a = y := by simpa using congrArg List.head? hys
          simpa [ha] using h0

/-- Number of breaks in `l` before position `i`. -/
def breakCount {α : Type*} (R : α → α → Bool) : List α → ℕ → ℕ
  | _, 0 => 0 | [], _ + 1 => 0 | [_], _ + 1 => 0
  | x :: y :: rest, i + 1 => (if R x y then 0 else 1) + breakCount R (y :: rest) i
@[simp] theorem breakCount_zero {α : Type*} (R : α → α → Bool) (l : List α) :
    breakCount R l 0 = 0 := by cases l <;> rfl

private theorem breakCount_lt_length {α : Type*} (R : α → α → Bool) :
    ∀ (l : List α) (i : ℕ), i < l.length → breakCount R l i < (maximalRuns R l).length
  | [], _, hi => by simp at hi | [_], i, _ => by cases i <;> simp [breakCount]
  | _ :: y :: rest, 0, _ => List.length_pos_of_ne_nil (maximalRuns_ne_nil R (by simp))
  | x :: y :: rest, i + 1, hi => by
    have ih := breakCount_lt_length R (y :: rest) i (by simpa using hi)
    rcases maximalRuns_cons_cons_decomp R x y rest with ⟨zs, rs, hm, hm_eq⟩
    rw [hm] at ih; rw [hm_eq]; simp only [breakCount]; split_ifs <;> simp at ih ⊢ <;> omega

/-- Number of blocks in `maximalRuns R l` for a nonempty list `l`. -/
theorem length_maximalRuns_of_ne_nil {α : Type*} (R : α → α → Bool) :
    ∀ (l : List α), l ≠ [] → (maximalRuns R l).length = breakCount R l (l.length - 1) + 1
  | [], h => absurd rfl h | [_], _ => rfl
  | x :: y :: rest, _ => by
    have ih := length_maximalRuns_of_ne_nil R (y :: rest) (List.cons_ne_nil y rest)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rcases maximalRuns_cons_cons_decomp R x y rest with ⟨zs, rs, hm, hm_eq⟩
    rw [hm] at ih; rw [hm_eq]; simp only [breakCount]; split_ifs <;> simp at ih ⊢ <;> omega

private theorem list_getElem_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) {j : ℕ}
    (h1 : j < L₁.length) (h2 : j < L₂.length) : L₁[j]'h1 = L₂[j]'h2 := by subst h; rfl

/-- `z ∈ (maximalRuns R l)[j]` iff `z = l[i]` for some `i` with `breakCount R l i = j`. -/
theorem mem_maximalRuns_getElem_iff {α : Type*} (R : α → α → Bool) :
    ∀ (l : List α) (j : ℕ) (hj : j < (maximalRuns R l).length) (z : α),
      z ∈ (maximalRuns R l)[j] ↔ ∃ (i : ℕ) (hi : i < l.length), breakCount R l i = j ∧ l[i] = z
  | [], _, hj, _ => by simp at hj
  | [x], j, hj, z => by
    simp only [maximalRuns_singleton, List.length_singleton, Nat.lt_one_iff] at hj; subst hj
    exact ⟨fun h ↦ ⟨0, Nat.zero_lt_one, rfl, (List.mem_singleton.mp h).symm⟩,
      fun ⟨_, hi, _, hzi⟩ ↦ by obtain rfl := Nat.lt_one_iff.mp hi; simpa using hzi.symm⟩
  | x :: y :: rest, j, hj, z => by
    rcases maximalRuns_cons_cons_decomp R x y rest with ⟨zs, rs, hm, hm_eq⟩
    by_cases hxy : R x y = true
    · have hm1 : maximalRuns R (x :: y :: rest) = (x :: y :: zs) :: rs := by simp [hm_eq, hxy]
      have hj1 : j < ((x :: y :: zs) :: rs).length := hm1 ▸ hj
      have hj' : j < (maximalRuns R (y :: rest)).length := by rw [hm]; simpa using hj1
      have ih := mem_maximalRuns_getElem_iff R (y :: rest) j hj' z
      rw [list_getElem_eq_of_eq hm hj' (hm ▸ hj')] at ih
      rw [list_getElem_eq_of_eq hm1 hj hj1]
      have hhead : z ∈ ((x :: y :: zs) :: rs)[j]'hj1 ↔
          (j = 0 ∧ z = x) ∨ z ∈ ((y :: zs) :: rs)[j]'(hm ▸ hj') := by
        rcases j with _ | _ <;> simp
      rw [hhead, ih]; refine ⟨?_, fun ⟨i, hi, hbc, hl⟩ ↦ ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨i', hi', hbc, hl⟩)
        exacts [⟨0, by simp, rfl, rfl⟩,
          ⟨i' + 1, by simpa using hi', by simp [breakCount, hxy, hbc], hl⟩]
      · rcases i with _ | i'
        exacts [.inl ⟨hbc.symm, hl.symm⟩,
          .inr ⟨i', by simpa using hi, by simpa [breakCount, hxy] using hbc, hl⟩]
    · have hm1 : maximalRuns R (x :: y :: rest) = [x] :: (y :: zs) :: rs := by simp [hm_eq, hxy]
      have hj1 : j < ([x] :: (y :: zs) :: rs).length := hm1 ▸ hj
      rw [list_getElem_eq_of_eq hm1 hj hj1]
      rcases j with _ | j'
      · exact ⟨fun h ↦ ⟨0, by simp, rfl, (List.mem_singleton.mp h).symm⟩, fun
          | ⟨0, _, _, hl⟩ => List.mem_singleton.mpr hl.symm
          | ⟨_ + 1, _, hbc, _⟩ => by simp [breakCount, hxy] at hbc⟩
      · have hj' : j' < (maximalRuns R (y :: rest)).length := by rw [hm]; simpa using hj1
        have ih := mem_maximalRuns_getElem_iff R (y :: rest) j' hj' z
        rw [list_getElem_eq_of_eq hm hj' (hm ▸ hj')] at ih
        simp only [List.getElem_cons_succ, ih]
        refine ⟨fun ⟨i', hi', hbc, hl⟩ ↦ ⟨i' + 1, by simpa using hi',
            by simp [breakCount, hxy, hbc, Nat.add_comm], hl⟩, fun
          | ⟨0, _, hbc, _⟩ => absurd hbc (by simp [breakCount])
          | ⟨i' + 1, hi, hbc, hl⟩ =>
            ⟨i', by simpa using hi, by simp [breakCount, hxy] at hbc; omega, hl⟩⟩

private theorem breakCount_succ {α : Type*} (R : α → α → Bool) :
    ∀ (l : List α) (k : ℕ) (hk : k + 1 < l.length),
      breakCount R l (k + 1) = breakCount R l k + if R l[k] l[k + 1] then 0 else 1
  | [], _, hk => by simp at hk | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => by simp [breakCount]
  | _ :: y :: rest, k' + 1, hk => by
    have ih := breakCount_succ R (y :: rest) k' (by simpa using hk)
    simp only [breakCount, List.getElem_cons_succ] at ih ⊢; omega

private theorem breakCount_eq_card_filter {n : ℕ} (R : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    breakCount R π.toWord k =
      (Finset.univ.filter fun j : Fin n ↦
        j.val < k ∧ ∃ hj : j.val + 1 < n, R (π j) (π ⟨j.val + 1, hj⟩) = false).card := by
  let P (j : Fin n) := ∃ hj : j.val + 1 < n, R (π j) (π ⟨j.val + 1, hj⟩) = false
  let f (m : ℕ) := Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ P j
  change _ = (f k).card; induction k with
  | zero => simp [f]
  | succ k' ih =>
    have hk' : k' < n := Nat.lt_of_succ_lt hk
    rw [breakCount_succ R π.toWord k' (by rw [Equiv.Perm.length_toWord]; exact hk), ih hk',
      Equiv.Perm.getElem_toWord π k' _, Equiv.Perm.getElem_toWord π (k' + 1) _]
    have heq : f (k' + 1) = if R (π ⟨k', hk'⟩) (π ⟨k' + 1, hk⟩) then f k'
        else insert ⟨k', hk'⟩ (f k') := by
      ext j; have hlt : j.val < k' + 1 ↔ j.val < k' ∨ j = ⟨k', hk'⟩ := by
        rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
      split_ifs with hR <;> simp only [f, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, hlt]
      · exact ⟨fun ⟨h, hP⟩ ↦ ⟨h.resolve_right fun hj ↦
          absurd hR (Bool.eq_false_iff.mp (by subst hj; exact hP.2)), hP⟩,
          fun ⟨h, hP⟩ ↦ ⟨.inl h, hP⟩⟩
      · exact ⟨fun ⟨h, hP⟩ ↦ h.elim (fun h1 ↦ .inr ⟨h1, hP⟩) .inl,
          fun h ↦ h.elim (fun hj ↦ ⟨.inr hj, by subst hj; exact ⟨hk, Bool.eq_false_iff.mpr hR⟩⟩)
            fun ⟨h1, hP⟩ ↦ ⟨.inl h1, hP⟩⟩
    rw [heq]; split_ifs
    · simp
    · rw [Finset.card_insert_of_notMem (by simp [f]), Nat.add_comm]

/-- Unique maximal increasing run decomposition $\pi = B_1 \dots B_k$ of `π`. -/
def incRuns {n : ℕ} (π : Equiv.Perm (Fin n)) : List (List (Fin n)) :=
  maximalRuns (fun a b ↦ decide (a < b)) π.toWord
theorem incRuns_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    incRuns π = maximalRuns (fun a b ↦ decide (a < b)) π.toWord := by rfl
/-- Unique maximal decreasing run decomposition $\pi = C_1 \dots C_k$ of `π`. -/
def decRuns {n : ℕ} (π : Equiv.Perm (Fin n)) : List (List (Fin n)) :=
  maximalRuns (fun a b ↦ decide (b < a)) π.toWord
theorem decRuns_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    decRuns π = maximalRuns (fun a b ↦ decide (b < a)) π.toWord := by rfl
@[simp] theorem flatten_incRuns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (incRuns π).flatten = π.toWord := flatten_maximalRuns _ _
@[simp] theorem flatten_decRuns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (decRuns π).flatten = π.toWord := flatten_maximalRuns _ _
/-- Number of maximal increasing runs of `π : Equiv.Perm (Fin n)`. -/
def incRunCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := (incRuns π).length
theorem incRunCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    incRunCount π = (incRuns π).length := by rfl
/-- Number of maximal decreasing runs of `π : Equiv.Perm (Fin n)`. -/
def decRunCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := (decRuns π).length
theorem decRunCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    decRunCount π = (decRuns π).length := by rfl
/-- 1-based block index $\mathrm{indx}_\pi(p_{i+1})$ of position `i` in `incRuns π`. -/
def incRunIndex {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (π.descentSet.filter (· < i)).card + 1
theorem incRunIndex_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incRunIndex π i = (π.descentSet.filter (· < i)).card + 1 := by rfl
/-- 1-based block index of position `i` in `decRuns π`. -/
def decRunIndex {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (π.ascentSet.filter (· < i)).card + 1
theorem decRunIndex_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decRunIndex π i = (π.ascentSet.filter (· < i)).card + 1 := by rfl
@[simp] theorem decRunIndex_revPerm_mul {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decRunIndex (Fin.revPerm * π) i = incRunIndex π i := by
  rw [decRunIndex_def, incRunIndex_def, Equiv.Perm.ascentSet_revPerm_mul]
@[simp] theorem incRunIndex_revPerm_mul {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incRunIndex (Fin.revPerm * π) i = decRunIndex π i := by
  rw [incRunIndex_def, decRunIndex_def, Equiv.Perm.descentSet_revPerm_mul]

private theorem perm_val_ne_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j.val + 1 < n) : (π j : ℕ) ≠ (π ⟨j.val + 1, hj⟩ : ℕ) := fun h ↦ by
  have hv := congrArg Fin.val (π.injective (Fin.ext h)); dsimp at hv; omega

private theorem breakCount_perm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Fin n → Fin n → Bool)
    (S : Finset (Fin n))
    (hS : ∀ j : Fin n, j ∈ S ↔ ∃ hj : j.val + 1 < n, R (π j) (π ⟨j.val + 1, hj⟩) = false)
    (i : Fin n) : breakCount R π.toWord i.val + 1 = (S.filter (· < i)).card + 1 := by
  rw [breakCount_eq_card_filter _ π i.val i.isLt]; congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS, and_comm, Fin.lt_def]

private theorem breakCount_inc_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    breakCount (fun a b : Fin n ↦ decide (a < b)) π.toWord i.val + 1 = incRunIndex π i :=
  breakCount_perm_eq π _ π.descentSet (fun j ↦ by
    simp only [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff, Fin.lt_def,
      decide_eq_false_iff_not, not_lt]
    exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, le_of_lt h⟩,
      fun ⟨hj, h⟩ ↦ ⟨hj, lt_of_le_of_ne h (perm_val_ne_succ π hj).symm⟩⟩) i

private theorem breakCount_dec_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    breakCount (fun a b : Fin n ↦ decide (b < a)) π.toWord i.val + 1 = decRunIndex π i :=
  breakCount_perm_eq π _ π.ascentSet (fun j ↦ by
    simp only [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff, Fin.lt_def,
      decide_eq_false_iff_not, not_lt]
    exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, le_of_lt h⟩,
      fun ⟨hj, h⟩ ↦ ⟨hj, lt_of_le_of_ne h (perm_val_ne_succ π hj)⟩⟩) i

private theorem mem_runs_iff_runIndex {n : ℕ} (π : Equiv.Perm (Fin n))
    (R : Fin n → Fin n → Bool) (idx : Fin n → ℕ)
    (hbc : ∀ i : Fin n, breakCount R π.toWord i.val + 1 = idx i)
    (j : ℕ) (hj : j < (maximalRuns R π.toWord).length) (i : Fin n) :
    π i ∈ (maximalRuns R π.toWord)[j] ↔ idx i = j + 1 := by
  rw [mem_maximalRuns_getElem_iff]
  refine ⟨fun ⟨k, hk, hbc', hpk⟩ ↦ ?_, fun heq ↦
    ⟨i.val, by rw [Equiv.Perm.length_toWord]; exact i.isLt, by have := hbc i; omega,
      Equiv.Perm.getElem_toWord π i.val _⟩⟩
  have hkn : k < n := by rwa [Equiv.Perm.length_toWord] at hk
  rw [Equiv.Perm.getElem_toWord] at hpk
  obtain rfl : (⟨k, hkn⟩ : Fin n) = i := π.injective hpk; rw [← hbc ⟨k, hkn⟩, hbc']

theorem mem_incRuns_iff_incRunIndex {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (hj : j < (incRuns π).length) (i : Fin n) :
    π i ∈ (incRuns π)[j] ↔ incRunIndex π i = j + 1 :=
  mem_runs_iff_runIndex π _ (incRunIndex π) (breakCount_inc_eq π) j hj i
theorem mem_decRuns_iff_decRunIndex {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (hj : j < (decRuns π).length) (i : Fin n) :
    π i ∈ (decRuns π)[j] ↔ decRunIndex π i = j + 1 :=
  mem_runs_iff_runIndex π _ (decRunIndex π) (breakCount_dec_eq π) j hj i

private theorem card_filter_lt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (· < i)).card = i.val := by
  rw [show Finset.univ.filter (· < i) = Finset.Iio i from by ext; simp, Fin.card_Iio]

theorem incRunIndex_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : 0 < incRunIndex π i :=
  Nat.succ_pos _
theorem decRunIndex_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : 0 < decRunIndex π i :=
  Nat.succ_pos _
theorem incRunIndex_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incRunIndex π i ≤ i.val + 1 :=
  Nat.succ_le_succ ((Finset.card_le_card fun _ hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩).trans_eq
    (card_filter_lt_fin i))
theorem decRunIndex_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decRunIndex π i ≤ i.val + 1 := by rw [← incRunIndex_revPerm_mul]; exact incRunIndex_le _ i
theorem incRunIndex_mono {n : ℕ} (π : Equiv.Perm (Fin n)) : Monotone (incRunIndex π) :=
  fun _ _ hij ↦ Nat.succ_le_succ (Finset.card_le_card fun _ hk ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hk).1, lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩)
theorem decRunIndex_mono {n : ℕ} (π : Equiv.Perm (Fin n)) : Monotone (decRunIndex π) :=
  fun _ _ hij ↦ by
    rw [← incRunIndex_revPerm_mul, ← incRunIndex_revPerm_mul]; exact incRunIndex_mono _ hij

theorem incRunIndex_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    incRunIndex π (Fin.last m) = π.descentCount + 1 := by
  rw [incRunIndex_def, Equiv.Perm.descentCount_def]; congr 2; ext j
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hj ↦ lt_of_le_of_ne (Fin.le_last j) fun h ↦
    Equiv.Perm.not_mem_descentSet_last π (h ▸ hj)
theorem decRunIndex_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    decRunIndex π (Fin.last m) = π.ascentCount + 1 := by
  rw [← incRunIndex_revPerm_mul, incRunIndex_last, Equiv.Perm.descentCount_revPerm_mul]

private theorem dAscCount_prefix_perm_eq_decRunIndex {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin n) :
    dAscCount 0 (prefixSeq (i.val + 1) i.isLt (fun t ↦ (π t : ℕ))) = decRunIndex π i := by
  let γ := prefixSeq (i.val + 1) i.isLt (fun t ↦ (π t : ℕ))
  rw [dAscCount_def, ← Finset.card_erase_add_one (mem_dAscSet_iff.mpr (isDAscentAt_zero 0 γ)),
    decRunIndex_def]; congr 1
  refine Finset.card_bij (fun k _ ↦ ⟨k.val - 1, by omega⟩) (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
      have h1 : k₁.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk₁).1 (Fin.ext h)
      have h2 : k₂.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk₂).1 (Fin.ext h)
      have := congrArg Fin.val heq; dsimp at this; omega))
    (fun j hj ↦ ⟨⟨j.val + 1, by
      have := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; omega⟩, ?_, Fin.ext rfl⟩)
  · rcases Finset.mem_erase.mp hk with ⟨hk0, hkm⟩
    have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    have := k.isLt; have := i.isLt
    have hsucc : k = (⟨k.val - 1, by omega⟩ : Fin i.val).succ := Fin.ext (by simp; omega)
    rw [mem_dAscSet_iff, hsucc, isDAscentAt_zero_d_succ] at hkm
    simp only [γ, prefixSeq_apply, Fin.val_castSucc, Fin.val_succ] at hkm
    have hlt : π ⟨k.val - 1, by omega⟩ < π ⟨k.val - 1 + 1, by omega⟩ :=
      Fin.lt_def.mpr (by simpa only [show k.val - 1 + 1 = k.val by omega] using hkm)
    exact Finset.mem_filter.mpr ⟨(Equiv.Perm.mem_ascentSet_iff _ _).mpr ⟨by dsimp; omega, hlt⟩,
      Fin.lt_def.mpr (by dsimp; omega)⟩
  · rcases Finset.mem_filter.mp hj with ⟨hja, hji⟩
    obtain ⟨_, hlt⟩ := (Equiv.Perm.isAscentAt_iff _ _).mp
      ((Equiv.Perm.mem_ascentSet_iff _ _).mp hja)
    refine Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp), mem_dAscSet_iff.mpr ?_⟩
    rw [show (⟨j.val + 1, by omega⟩ : Fin (i.val + 1)) =
        (⟨j.val, Fin.lt_def.mp hji⟩ : Fin i.val).succ from rfl, isDAscentAt_zero_d_succ]
    simpa [γ, prefixSeq_apply] using Fin.lt_def.mp hlt

private theorem card_filter_lt_descent_add_ascent {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π.descentSet.filter (· < i)).card + (π.ascentSet.filter (· < i)).card = i.val := by
  have hdisj : Disjoint (π.descentSet.filter (· < i)) (π.ascentSet.filter (· < i)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ lt_asymm
      ((Equiv.Perm.isDescentAt_iff _ _).mp
        ((Equiv.Perm.mem_descentSet_iff _ _).mp (Finset.mem_filter.mp h1).1)).2
      ((Equiv.Perm.isAscentAt_iff _ _).mp
        ((Equiv.Perm.mem_ascentSet_iff _ _).mp (Finset.mem_filter.mp h2).1)).2
  have hunion : π.descentSet.filter (· < i) ∪ π.ascentSet.filter (· < i) =
      Finset.univ.filter (· < i) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hji ↦ ?_⟩
    have hj1 : j.val + 1 < n := lt_of_lt_of_le (Nat.succ_lt_succ (Fin.lt_def.mp hji)) i.isLt
    rcases lt_trichotomy (π ⟨j.val + 1, hj1⟩) (π j) with hlt | heq | hgt
    · exact .inl ⟨(Equiv.Perm.mem_descentSet_iff _ _).mpr ⟨hj1, hlt⟩, hji⟩
    · exact absurd (congrArg Fin.val heq) (perm_val_ne_succ π hj1).symm
    · exact .inr ⟨(Equiv.Perm.mem_ascentSet_iff _ _).mpr ⟨hj1, hgt⟩, hji⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_filter_lt_fin]

/-- Equation `\eqref{eq_indx}`:
$\mathrm{indx}_\pi(p_{i+1}) = (i+1) + 1 - \mathrm{asc}(\pi_{i+1})$. -/
theorem incRunIndex_eq_sub_prefixAscCount {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incRunIndex π i =
      i.val + 2 - dAscCount 0 (prefixSeq (i.val + 1) i.isLt (fun t ↦ (π t : ℕ))) := by
  rw [dAscCount_prefix_perm_eq_decRunIndex, incRunIndex_def, decRunIndex_def]
  have := card_filter_lt_descent_add_ascent π i; omega

/-- Decreasing-run index identity: $\mathrm{decIndx}_\pi(p_{i+1}) =
(i + 1) - \mathrm{wdes}(\pi_{i+1})$. -/
theorem decRunIndex_eq_sub_prefixWDesCount {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decRunIndex π i =
      i.val + 1 - wDesCount (prefixSeq (i.val + 1) i.isLt (fun t ↦ (π t : ℕ))) := by
  have := wDesCount_add_dAscCount_zero (prefixSeq (i.val + 1) i.isLt (fun t ↦ (π t : ℕ)))
  rw [dAscCount_prefix_perm_eq_decRunIndex] at this; omega

theorem incRunCount_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    incRunCount π = if n = 0 then 0 else n + 1 - dAscCount 0 (fun t ↦ (π t : ℕ)) := by
  rcases n with _ | m
  · simp [incRunCount_def, incRuns_def, Equiv.Perm.toWord_def]
  · have hbc := breakCount_inc_eq π (Fin.last m); rw [Fin.val_last] at hbc
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), incRunCount_def,
      incRuns_def, length_maximalRuns_of_ne_nil _ _ (by simp [Equiv.Perm.toWord_def]),
      Equiv.Perm.length_toWord, Nat.add_sub_cancel, hbc, incRunIndex_last, dAscCount_zero_d_perm]
    have := Equiv.Perm.descentCount_add_ascentCount π; omega

theorem decRunCount_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    decRunCount π = if n = 0 then 0 else n - wDesCount (fun t ↦ (π t : ℕ)) := by
  rcases n with _ | m
  · simp [decRunCount_def, decRuns_def, Equiv.Perm.toWord_def]
  · have hbc := breakCount_dec_eq π (Fin.last m); rw [Fin.val_last] at hbc
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), decRunCount_def,
      decRuns_def, length_maximalRuns_of_ne_nil _ _ (by simp [Equiv.Perm.toWord_def]),
      Equiv.Perm.length_toWord, Nat.add_sub_cancel, hbc, decRunIndex_last]
    have := wDesCount_add_dAscCount_zero (fun t ↦ (π t : ℕ))
    rw [dAscCount_zero_d_perm] at this; omega

/-- `π : Equiv.Perm (Fin n)` is *ir-superdiagonal* if every $c \in B_i$ satisfies $c \ge i$. -/
def IsIRSuperdiagonal {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, incRunIndex π i ≤ (π i : ℕ) + 1
theorem isIRSuperdiagonal_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSuperdiagonal π ↔ ∀ i : Fin n, incRunIndex π i ≤ (π i : ℕ) + 1 := Iff.rfl
instance instDecidablePredIsIRSuperdiagonal {n : ℕ} :
    DecidablePred (IsIRSuperdiagonal (n := n)) :=
  fun π ↦ decidable_of_iff _ (isIRSuperdiagonal_def π).symm
/-- `π : Equiv.Perm (Fin n)` is *ir-subdiagonal* if every $c \in B_i$ satisfies $c \le n+1-i$. -/
def IsIRSubdiagonal {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (π i : ℕ) + 1 ≤ n + 1 - incRunIndex π i
theorem isIRSubdiagonal_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSubdiagonal π ↔ ∀ i : Fin n, (π i : ℕ) + 1 ≤ n + 1 - incRunIndex π i := Iff.rfl
instance instDecidablePredIsIRSubdiagonal {n : ℕ} : DecidablePred (IsIRSubdiagonal (n := n)) :=
  fun π ↦ decidable_of_iff _ (isIRSubdiagonal_def π).symm
/-- `π : Equiv.Perm (Fin n)` is *dr-superdiagonal* if every $c \in C_i$ satisfies $c \ge i$. -/
def IsDRSuperdiagonal {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, decRunIndex π i ≤ (π i : ℕ) + 1
theorem isDRSuperdiagonal_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSuperdiagonal π ↔ ∀ i : Fin n, decRunIndex π i ≤ (π i : ℕ) + 1 := Iff.rfl
instance instDecidablePredIsDRSuperdiagonal {n : ℕ} :
    DecidablePred (IsDRSuperdiagonal (n := n)) :=
  fun π ↦ decidable_of_iff _ (isDRSuperdiagonal_def π).symm
/-- `π : Equiv.Perm (Fin n)` is *dr-subdiagonal* if every $c \in C_i$ satisfies $c \le n+1-i$. -/
def IsDRSubdiagonal {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (π i : ℕ) + 1 ≤ n + 1 - decRunIndex π i
theorem isDRSubdiagonal_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSubdiagonal π ↔ ∀ i : Fin n, (π i : ℕ) + 1 ≤ n + 1 - decRunIndex π i := Iff.rfl
instance instDecidablePredIsDRSubdiagonal {n : ℕ} : DecidablePred (IsDRSubdiagonal (n := n)) :=
  fun π ↦ decidable_of_iff _ (isDRSubdiagonal_def π).symm

theorem isIRSubdiagonal_iff_add_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSubdiagonal π ↔ ∀ i : Fin n, (π i : ℕ) + incRunIndex π i ≤ n := by
  rw [isIRSubdiagonal_def]; refine forall_congr' fun i ↦ ?_
  have := (incRunIndex_le π i).trans i.isLt; omega

theorem isDRSubdiagonal_iff_add_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSubdiagonal π ↔ ∀ i : Fin n, (π i : ℕ) + decRunIndex π i ≤ n := by
  rw [isDRSubdiagonal_def]; refine forall_congr' fun i ↦ ?_
  have := (decRunIndex_le π i).trans i.isLt; omega

private theorem forall_perm_iff_runs {n : ℕ} (π : Equiv.Perm (Fin n))
    (R : Fin n → Fin n → Bool) (idx : Fin n → ℕ) (P : Fin n → ℕ → Prop)
    (hbc : ∀ i : Fin n, breakCount R π.toWord i.val + 1 = idx i) (hpos : ∀ i : Fin n, 0 < idx i) :
    (∀ i : Fin n, P (π i) (idx i)) ↔
      ∀ (j : ℕ) (hj : j < (maximalRuns R π.toWord).length),
        ∀ c ∈ (maximalRuns R π.toWord)[j], P c (j + 1) := by
  refine ⟨fun h j hj c hc ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := Equiv.surjective π c
    rw [← (mem_runs_iff_runIndex π R idx hbc j hj i).mp hc]; exact h i
  · have hlt : idx i - 1 < (maximalRuns R π.toWord).length := by
      rw [← hbc i, Nat.add_sub_cancel]
      exact breakCount_lt_length _ _ i.val (by rw [Equiv.Perm.length_toWord]; exact i.isLt)
    have hmem := (mem_runs_iff_runIndex π R idx hbc (idx i - 1) hlt i).mpr
      (Nat.sub_add_cancel (hpos i)).symm
    have hres := h (idx i - 1) hlt (π i) hmem; rwa [Nat.sub_add_cancel (hpos i)] at hres

theorem isIRSubdiagonal_iff_incRuns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSubdiagonal π ↔ ∀ (j : ℕ) (hj : j < (incRuns π).length),
      ∀ c ∈ (incRuns π)[j], (c : ℕ) + 1 ≤ n + 1 - (j + 1) :=
  forall_perm_iff_runs π _ (incRunIndex π) (fun c k ↦ (c : ℕ) + 1 ≤ n + 1 - k)
    (breakCount_inc_eq π) (incRunIndex_pos π)
theorem isDRSubdiagonal_iff_decRuns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSubdiagonal π ↔ ∀ (j : ℕ) (hj : j < (decRuns π).length),
      ∀ c ∈ (decRuns π)[j], (c : ℕ) + 1 ≤ n + 1 - (j + 1) :=
  forall_perm_iff_runs π _ (decRunIndex π) (fun c k ↦ (c : ℕ) + 1 ≤ n + 1 - k)
    (breakCount_dec_eq π) (decRunIndex_pos π)
theorem isIRSuperdiagonal_iff_incRuns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSuperdiagonal π ↔ ∀ (j : ℕ) (hj : j < (incRuns π).length),
      ∀ c ∈ (incRuns π)[j], j + 1 ≤ (c : ℕ) + 1 :=
  forall_perm_iff_runs π _ (incRunIndex π) (fun c k ↦ k ≤ (c : ℕ) + 1)
    (breakCount_inc_eq π) (incRunIndex_pos π)
theorem isDRSuperdiagonal_iff_decRuns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSuperdiagonal π ↔ ∀ (j : ℕ) (hj : j < (decRuns π).length),
      ∀ c ∈ (decRuns π)[j], j + 1 ≤ (c : ℕ) + 1 :=
  forall_perm_iff_runs π _ (decRunIndex π) (fun c k ↦ k ≤ (c : ℕ) + 1)
    (breakCount_dec_eq π) (decRunIndex_pos π)

/-- Complement equivalence: `Fin.revPerm * π` is dr-superdiagonal iff `π` is ir-subdiagonal. -/
theorem isDRSuperdiagonal_revPerm_mul_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSuperdiagonal (Fin.revPerm * π) ↔ IsIRSubdiagonal π := by
  rw [isDRSuperdiagonal_def, isIRSubdiagonal_iff_add_le]; refine forall_congr' fun i ↦ ?_
  rw [decRunIndex_revPerm_mul, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  have := (π i).isLt; omega

/-- Complement equivalence: `Fin.revPerm * π` is ir-superdiagonal iff `π` is dr-subdiagonal. -/
theorem isIRSuperdiagonal_revPerm_mul_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSuperdiagonal (Fin.revPerm * π) ↔ IsDRSubdiagonal π := by
  rw [isIRSuperdiagonal_def, isDRSubdiagonal_iff_add_le]; refine forall_congr' fun i ↦ ?_
  rw [incRunIndex_revPerm_mul, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  have := (π i).isLt; omega

private theorem revPerm_mul_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := Equiv.ext fun _ ↦ by simp

/-- Complement equivalence: `Fin.revPerm * π` is dr-subdiagonal iff `π` is ir-superdiagonal. -/
theorem isDRSubdiagonal_revPerm_mul_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDRSubdiagonal (Fin.revPerm * π) ↔ IsIRSuperdiagonal π := by
  have h := (isIRSuperdiagonal_revPerm_mul_iff (Fin.revPerm * π)).symm
  rwa [← mul_assoc, revPerm_mul_revPerm, one_mul] at h

/-- Complement equivalence: `Fin.revPerm * π` is ir-subdiagonal iff `π` is dr-superdiagonal. -/
theorem isIRSubdiagonal_revPerm_mul_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIRSubdiagonal (Fin.revPerm * π) ↔ IsDRSuperdiagonal π := by
  have h := (isDRSuperdiagonal_revPerm_mul_iff (Fin.revPerm * π)).symm
  rwa [← mul_assoc, revPerm_mul_revPerm, one_mul] at h

end Papers.arxiv_2406_12610
