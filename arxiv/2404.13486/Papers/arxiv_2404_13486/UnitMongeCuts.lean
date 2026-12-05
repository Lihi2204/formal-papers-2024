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

public import Papers.arxiv_2404_13486.UnitMongeTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Tree Descent, Demarcation Cuts, Subgrid Intervals, and Bin Packing

This module formalizes the functional $H$-ary tree descent (`main.tex:557-577`), base-$H$ prefix
evaluation, computable reconstruction of `opt` and demarcation-line cuts from `cmpCol`/`cmpRow`
(`main.tex:542`), exact closed-form subgrid intersection and pierced-interval formulas
(`main.tex:627`), and exclusive prefix-sum bin packing (`main.tex:638`) for Jaehyun Koo, *An
Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications to LIS*
(`arXiv:2404.13486`).

## Main definitions

- `firstPos`, `clampFin`, `treeDescendStep`, `treeDescend`, `baseHPrefixDiffSum`: functional
  $F$-ary tree descent and base-$F$ prefix decomposition.
- `optIntLo`, `optIntHi`, `optCutFromCmp`, `optFromCmp`: computable reconstruction of
  demarcation-line cut coordinates and `blockOpt` from the $O(H^2)$ table `cmpCol`/`cmpRow`.

## Main results

- `cmpCol_eq_firstPos`, `cmpRow_eq_firstPos`, `treeDescend_correct`, `baseHPrefixDiffSum_eq`:
  exactness of tree descent and base-$F$ prefix evaluation.
- `lt_optCutFromCmp_col_iff`, `lt_optCutFromCmp_row_iff`, `optFromCmp_col_eq`,
  `optFromCmp_row_eq`, `colJump_iff_eq_cut`, `rowJump_iff_eq_cut`.
- `subgridIntersected_iff_cut`, `rowPiercedInSubgrid_iff_cut`, `colPiercedInSubgrid_iff_rowCut`:
  exact closed-form subgrid intersection and pierced-interval formulas.
- `prefixBinPack_load_lt`: exclusive prefix-sum bin packing guarantees `< 2 * C` load per machine.
-/

public section

namespace Papers.arxiv_2404_13486

section TreeDescentSpec

/-- First index `i ∈ [0..n]` where `0 < f i`, or `n + 1` if none (unifies `cmpCol` and `cmpRow`). -/
def firstPos {n : ℕ} (f : Fin (n + 1) → ℤ) : ℕ :=
  match Fin.find? fun i : Fin (n + 1) ↦ decide (0 < f i) with
  | some i => i.val
  | none => n + 1

/-- Characterization of `firstPos` for any monotone function `f : Fin (n + 1) → ℤ`:
`k < firstPos f ↔ f k ≤ 0`. -/
theorem lt_firstPos_iff {n : ℕ} {f : Fin (n + 1) → ℤ} (hmono : Monotone f) (k : Fin (n + 1)) :
    k.val < firstPos f ↔ f k ≤ 0 := by
  unfold firstPos
  cases hf : Fin.find? (fun i : Fin (n + 1) ↦ decide (0 < f i)) with
  | none =>
    have hnone : ∀ x : Fin (n + 1), ¬ (0 < f x) := by
      intro x hx
      have hne : (Fin.find? fun y : Fin (n + 1) ↦ decide (0 < f y)).isSome :=
        (Fin.isSome_find?_iff).mpr ⟨x, decide_eq_true hx⟩
      rw [hf] at hne; simp at hne
    have h1 : k.val < n + 1 := k.isLt
    have h2 : f k ≤ 0 := not_lt.mp (hnone k)
    simp [h1, h2]
  | some x =>
    have hmem := (Fin.mem_find?_iff).mp hf
    have hx_pos : 0 < f x := of_decide_eq_true hmem.1
    constructor
    · intro hlt
      have hnot := hmem.2 k hlt
      simp only [decide_eq_true_eq, not_lt] at hnot; exact hnot
    · intro hle
      by_contra hge
      push Not at hge
      have := hmono (show x ≤ k from hge)
      omega

/-- Helper: `firstPos f ≤ n + 1`. -/
theorem firstPos_le {n : ℕ} (f : Fin (n + 1) → ℤ) : firstPos f ≤ n + 1 := by
  unfold firstPos
  cases Fin.find? (fun i : Fin (n + 1) ↦ decide (0 < f i)) with
  | none => exact le_rfl
  | some x => exact le_of_lt x.isLt

/-- `cmpCol` equals `firstPos` for `q < r`. -/
theorem cmpCol_eq_firstPos {H B : ℕ} (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (j : Fin (H * B + 1)) {q r : Fin H} (hqr : q < r) :
    cmpCol hB σA σB j q r = firstPos (fun i ↦ blockDelta hB σA σB q r i j) := by
  have hmono : Monotone (fun i : Fin (H * B + 1) ↦ blockDelta hB σA σB q r i j) :=
    fun _ _ h ↦ blockDelta_mono_row hB σA σB hqr h j
  have hiff : ∀ k : Fin (H * B + 1),
      k.val < cmpCol hB σA σB j q r ↔
        k.val < firstPos (fun i ↦ blockDelta hB σA σB q r i j) := fun k ↦ by
    rw [lt_cmpCol_iff hB σA σB j hqr k, lt_firstPos_iff hmono k]
  have hle1 : cmpCol hB σA σB j q r ≤ H * B + 1 := cmpCol_le hB σA σB j q r
  have hle2 : firstPos (fun i ↦ blockDelta hB σA σB q r i j) ≤ H * B + 1 := firstPos_le _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ ((hiff ⟨cmpCol hB σA σB j q r, lt_of_lt_of_le hlt hle2⟩).mpr hlt)
  · exact lt_irrefl _
      ((hiff ⟨firstPos (fun i ↦ blockDelta hB σA σB q r i j), lt_of_lt_of_le hgt hle1⟩).mp hgt)

/-- `cmpRow` equals `firstPos` for `q < r`. -/
theorem cmpRow_eq_firstPos {H B : ℕ} (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) {q r : Fin H} (hqr : q < r) :
    cmpRow hB σA σB i q r = firstPos (fun j ↦ blockDelta hB σA σB q r i j) := by
  have hmono : Monotone (fun j : Fin (H * B + 1) ↦ blockDelta hB σA σB q r i j) :=
    fun _ _ h ↦ blockDelta_mono_col hB σA σB hqr i h
  have hiff : ∀ k : Fin (H * B + 1),
      k.val < cmpRow hB σA σB i q r ↔
        k.val < firstPos (fun j ↦ blockDelta hB σA σB q r i j) := fun k ↦ by
    rw [lt_cmpRow_iff hB σA σB i hqr k, lt_firstPos_iff hmono k]
  have hle1 : cmpRow hB σA σB i q r ≤ H * B + 1 := cmpRow_le hB σA σB i q r
  have hle2 : firstPos (fun j ↦ blockDelta hB σA σB q r i j) ≤ H * B + 1 := firstPos_le _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ ((hiff ⟨cmpRow hB σA σB i q r, lt_of_lt_of_le hlt hle2⟩).mpr hlt)
  · exact lt_irrefl _
      ((hiff ⟨firstPos (fun j ↦ blockDelta hB σA σB q r i j), lt_of_lt_of_le hgt hle1⟩).mp hgt)

/-- One child-selection step of `F`-ary tree descent: given current node `v`, left-endpoint value
`val`, and child increments `diffs` (length `F`), pick the rightmost child `d < F` whose prefix
value `val + ∑_{k < d} diffs[k]` is `≤ 0`. -/
def treeDescendStep (F : ℕ) (diffs : Fin F → ℤ) (v : ℕ) (val : ℤ) : ℕ × ℤ :=
  let pref : ℕ → ℤ := fun d ↦
    val + ∑ k : Fin F, if k.val < d then diffs k else 0
  let step : ℕ × ℤ → Fin F → ℕ × ℤ := fun best d ↦
    if pref d.val ≤ 0 then (v * F + d.val, pref d.val) else best
  (List.finRange F).foldl step (v * F, val)

/-- Clamped `Fin (n + 1)` index `min x n`. -/
def clampFin (n x : ℕ) : Fin (n + 1) :=
  ⟨min x n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Underlying natural value of `clampFin n x`. -/
theorem clampFin_val (n x : ℕ) : (clampFin n x).val = min x n := by rfl

/-- Node-index bound for `treeDescendStep`: if `v < F ^ s`, then `v' < F ^ (s + 1)`. -/
theorem treeDescendStep_fst_lt {F s : ℕ} (hF : 1 ≤ F) (diffs : Fin F → ℤ)
    {v : ℕ} (hv : v < F ^ s) (val : ℤ) :
    (treeDescendStep F diffs v val).1 < F ^ (s + 1) := by
  unfold treeDescendStep
  have haux : ∀ (l : List (Fin F)) (acc : ℕ × ℤ),
      acc.1 < F ^ (s + 1) →
      (l.foldl (fun best d ↦
        if val + ∑ k : Fin F, (if k.val < d.val then diffs k else 0) ≤ 0 then
          (v * F + d.val, val + ∑ k : Fin F, if k.val < d.val then diffs k else 0)
        else best) acc).1 < F ^ (s + 1) := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons d rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs
      · dsimp only []
        have h1 : (v + 1) * F ≤ F ^ s * F := Nat.mul_le_mul_right F hv
        rw [pow_succ]; have hd := d.isLt; nlinarith
      · exact hacc
  refine haux (List.finRange F) (v * F, val) ?_
  rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right hv hF

/-- One-step invariant preservation of `treeDescendStep`. -/
theorem treeDescendStep_inv {F n t : ℕ} (hF : 1 ≤ F) {f : Fin (n + 1) → ℤ} (hmono : Monotone f)
    {v : ℕ} {val : ℤ} {diffs : Fin F → ℤ}
    (hdiffs : ∀ d : Fin F,
      diffs d = f (clampFin n ((v * F + d.val + 1) * F ^ t)) -
        f (clampFin n ((v * F + d.val) * F ^ t)))
    (hval : val = f (clampFin n (v * F ^ (t + 1))))
    (hval_le : val ≤ 0)
    (hright : ∀ k : Fin (n + 1), (v + 1) * F ^ (t + 1) ≤ k.val → 0 < f k) :
    let res := treeDescendStep F diffs v val
    res.2 = f (clampFin n (res.1 * F ^ t)) ∧
    res.2 ≤ 0 ∧
    (∀ k : Fin (n + 1), (res.1 + 1) * F ^ t ≤ k.val → 0 < f k) := by
  let pref : ℕ → ℤ := fun d ↦
    val + ∑ k : Fin F, if k.val < d then diffs k else 0
  have hpref_eq : ∀ d ≤ F, pref d = f (clampFin n ((v * F + d) * F ^ t)) := by
    intro d hd
    induction d with
    | zero =>
      dsimp only [pref]; simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [hval]; congr 1; apply Fin.ext; simp [clampFin, pow_succ', mul_assoc]
    | succ d ih =>
      have hsum : (∑ k : Fin F, if k.val < d + 1 then diffs k else 0) =
          (∑ k : Fin F, if k.val < d then diffs k else 0) + diffs ⟨d, hd⟩ := by
        have h1 : ∀ k : Fin F,
            (if k.val < d + 1 then diffs k else 0) =
            (if k.val < d then diffs k else 0) + (if k = ⟨d, hd⟩ then diffs k else 0) := by
          intro k
          by_cases hk : k = ⟨d, hd⟩
          · subst hk; simp
          · have hne : k.val ≠ d := fun h ↦ hk (Fin.ext h)
            have hlt : (k.val < d + 1) ↔ (k.val < d) := by omega
            simp [hk, hlt]
        simp_rw [h1, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [pref] at ih ⊢
      rw [hsum, ← add_assoc, ih (by omega), hdiffs ⟨d, hd⟩]
      dsimp only
      have hadd : v * F + d + 1 = v * F + (d + 1) := by omega
      rw [hadd]; ring
  let step : ℕ × ℤ → Fin F → ℕ × ℤ := fun best d ↦
    if pref d.val ≤ 0 then (v * F + d.val, pref d.val) else best
  have hfold : ∀ m ≤ F,
      let res := ((List.finRange F).take m).foldl step (v * F, val)
      ∃ dStar : ℕ, dStar < max m 1 ∧ res = (v * F + dStar, pref dStar) ∧
        pref dStar ≤ 0 ∧ (∀ d, dStar < d → d < m → 0 < pref d) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨0, by omega, ?_, ?_, fun d _ hd ↦ by omega⟩
      · simp [pref]
      · simp [pref, hval_le]
    | succ m ih =>
      have htake : (List.finRange F).take (m + 1) = (List.finRange F).take m ++ [⟨m, hm⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rcases ih (by omega) with ⟨dStar, hdStar_lt, hres, hle, hgt⟩
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hres]
      dsimp only [step]
      by_cases hm_le : pref m ≤ 0
      · simp only [hm_le, ↓reduceIte]
        exact ⟨m, by omega, rfl, hm_le, fun d hd1 hd2 ↦ by omega⟩
      · simp only [hm_le, ↓reduceIte]
        have hm_pos : 0 < pref m := lt_of_not_ge hm_le
        refine ⟨dStar, by omega, rfl, hle, fun d hd1 hd2 ↦ ?_⟩
        by_cases hdm : d = m
        · subst hdm; exact hm_pos
        · exact hgt d hd1 (by omega)
  have hfull := hfold F le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  rcases hfull with ⟨dStar, hdStar_lt, hres, hle, hgt⟩
  have hdF : dStar < F := by omega
  dsimp only
  unfold treeDescendStep
  change (let res := (List.finRange F).foldl step (v * F, val);
    res.2 = f (clampFin n (res.1 * F ^ t)) ∧
    res.2 ≤ 0 ∧ (∀ k : Fin (n + 1), (res.1 + 1) * F ^ t ≤ k.val → 0 < f k))
  dsimp only
  rw [hres]
  refine ⟨hpref_eq dStar (le_of_lt hdF), hle, fun k hk ↦ ?_⟩
  by_cases hlast : dStar + 1 < F
  · have hpos : 0 < pref (dStar + 1) := hgt (dStar + 1) (by omega) hlast
    rw [hpref_eq (dStar + 1) (le_of_lt hlast)] at hpos
    have hkle : clampFin n ((v * F + (dStar + 1)) * F ^ t) ≤ k := by
      change min ((v * F + (dStar + 1)) * F ^ t) n ≤ k.val
      have : v * F + dStar + 1 = v * F + (dStar + 1) := by omega
      rw [this] at hk
      exact le_trans (min_le_left _ _) hk
    exact lt_of_lt_of_le hpos (hmono hkle)
  · have hEq : dStar + 1 = F := by omega
    dsimp only at hk
    have hk' : (v + 1) * F ^ (t + 1) ≤ k.val := by
      have : (v * F + dStar + 1) * F ^ t = (v + 1) * F ^ (t + 1) := by
        calc (v * F + dStar + 1) * F ^ t = (v * F + F) * F ^ t := by rw [add_assoc, hEq]
          _ = (v + 1) * F * F ^ t := by ring
          _ = (v + 1) * (F * F ^ t) := by rw [mul_assoc]
          _ = (v + 1) * F ^ (t + 1) := by rw [pow_succ']
      omega
    exact hright k hk'

/-- Iterated `T`-level `F`-ary tree descent starting from `(0, f 0)`. -/
def treeDescend (F : ℕ) (diffAt : ℕ → ℕ → ℤ) (val0 : ℤ) : ℕ → ℕ × ℤ
  | 0 => (0, val0)
  | T + 1 =>
    let (v, val) := treeDescend F diffAt val0 T
    treeDescendStep F (fun d : Fin F ↦ diffAt T (v * F + d.val)) v val

/-- Base step of `treeDescend`. -/
theorem treeDescend_zero (F : ℕ) (diffAt : ℕ → ℕ → ℤ) (val0 : ℤ) :
    treeDescend F diffAt val0 0 = (0, val0) := by rfl

/-- Recursive step of `treeDescend`. -/
theorem treeDescend_succ (F : ℕ) (diffAt : ℕ → ℕ → ℤ) (val0 : ℤ) (s : ℕ) :
    treeDescend F diffAt val0 (s + 1) =
      let res := treeDescend F diffAt val0 s
      treeDescendStep F (fun d : Fin F ↦ diffAt s (res.1 * F + d.val)) res.1 res.2 := by rfl

/-- Inductive node-index and value-range invariants for `treeDescend`. -/
theorem treeDescend_bounds {F n T : ℕ} (hF : 1 ≤ F) (hn : n < F ^ T)
    {f : Fin (n + 1) → ℤ} (hmono : Monotone f) (hf0 : f 0 ≤ 0)
    (hfB : ∀ i : Fin (n + 1), -(n : ℤ) ≤ f i ∧ f i ≤ (n : ℤ))
    (diffAt : ℕ → ℕ → ℤ)
    (hdiff : ∀ (s : ℕ) (_ : s < T) (w : ℕ),
      diffAt s w = f (clampFin n ((w + 1) * F ^ (T - 1 - s))) -
        f (clampFin n (w * F ^ (T - 1 - s)))) :
    ∀ s ≤ T,
      let res := treeDescend F diffAt (f 0) s
      res.1 < F ^ s ∧ -(n : ℤ) ≤ res.2 ∧ res.2 ≤ (n : ℤ) ∧
      res.2 = f (clampFin n (res.1 * F ^ (T - s))) ∧ res.2 ≤ 0 ∧
      (∀ k : Fin (n + 1), (res.1 + 1) * F ^ (T - s) ≤ k.val → 0 < f k) := by
  intro s hs
  induction s with
  | zero =>
    dsimp only [treeDescend]
    have hcl0 : clampFin n (0 * F ^ (T - 0)) = 0 := Fin.ext (by simp [clampFin])
    refine ⟨by simp, (hfB 0).1, (hfB 0).2, by rw [hcl0], hf0, fun k hk ↦ ?_⟩
    simp only [Nat.sub_zero, zero_add, one_mul] at hk
    have := k.isLt; omega
  | succ s ih =>
    rcases ih (by omega) with ⟨hv_lt, _, _, hval, hval_le, hright⟩
    have hTsub : T - s = (T - (s + 1)) + 1 := by omega
    rw [hTsub] at hval hright
    dsimp only [treeDescend]
    have hinv := treeDescendStep_inv hF hmono (t := T - (s + 1))
      (v := (treeDescend F diffAt (f 0) s).1) (val := (treeDescend F diffAt (f 0) s).2)
      (diffs := fun d : Fin F ↦ diffAt s ((treeDescend F diffAt (f 0) s).1 * F + d.val))
      (fun d ↦ by
        have := hdiff s (by omega) ((treeDescend F diffAt (f 0) s).1 * F + d.val)
        have hsub : T - 1 - s = T - (s + 1) := by omega
        simpa [hsub] using this)
      hval hval_le hright
    have hv' := treeDescendStep_fst_lt hF
      (fun d : Fin F ↦ diffAt s ((treeDescend F diffAt (f 0) s).1 * F + d.val))
      hv_lt (treeDescend F diffAt (f 0) s).2
    have hfb' := hfB (clampFin n ((treeDescendStep F
      (fun d : Fin F ↦ diffAt s ((treeDescend F diffAt (f 0) s).1 * F + d.val))
      (treeDescend F diffAt (f 0) s).1 (treeDescend F diffAt (f 0) s).2).1 * F ^ (T - (s + 1))))
    exact ⟨hv', hinv.1 ▸ hfb'.1, hinv.1 ▸ hfb'.2, hinv.1, hinv.2.1, hinv.2.2⟩

/-- Exactness of `T`-level `F`-ary tree descent when `n < F ^ T` and `f 0 ≤ 0`:
if `diffAt s w = f (min ((w + 1) * F^(T - 1 - s)) n) - f (min (w * F^(T - 1 - s)) n)`,
then `min (res.1 + 1) (n + 1) = firstPos f`. -/
theorem treeDescend_correct {F n T : ℕ} (hF : 1 ≤ F) (hn : n < F ^ T)
    {f : Fin (n + 1) → ℤ} (hmono : Monotone f) (hf0 : f 0 ≤ 0)
    (diffAt : ℕ → ℕ → ℤ)
    (hdiff : ∀ (s : ℕ) (_ : s < T) (w : ℕ),
      diffAt s w = f (clampFin n ((w + 1) * F ^ (T - 1 - s))) -
        f (clampFin n (w * F ^ (T - 1 - s)))) :
    let res := treeDescend F diffAt (f 0) T
    min (res.1 + 1) (n + 1) = firstPos f := by
  have hinv : ∀ s ≤ T,
      let res := treeDescend F diffAt (f 0) s
      res.2 = f (clampFin n (res.1 * F ^ (T - s))) ∧
      res.2 ≤ 0 ∧
      (∀ k : Fin (n + 1), (res.1 + 1) * F ^ (T - s) ≤ k.val → 0 < f k) := by
    intro s hs
    induction s with
    | zero =>
      dsimp only [treeDescend]
      refine ⟨?_, hf0, fun k hk ↦ ?_⟩
      · congr 1; apply Fin.ext; simp [clampFin]
      · simp only [Nat.sub_zero, zero_add, one_mul] at hk
        have := k.isLt; omega
    | succ s ih =>
      rcases ih (by omega) with ⟨hval, hval_le, hright⟩
      have hTsub : T - s = (T - (s + 1)) + 1 := by omega
      rw [hTsub] at hval hright
      dsimp only [treeDescend]
      exact treeDescendStep_inv hF hmono
        (t := T - (s + 1))
        (v := (treeDescend F diffAt (f 0) s).1)
        (val := (treeDescend F diffAt (f 0) s).2)
        (diffs := fun d : Fin F ↦ diffAt s ((treeDescend F diffAt (f 0) s).1 * F + d.val))
        (fun d ↦ by
          have := hdiff s (by omega) ((treeDescend F diffAt (f 0) s).1 * F + d.val)
          have hsub : T - 1 - s = T - (s + 1) := by omega
          simpa [hsub] using this)
        hval hval_le hright
  have hfinal := hinv T le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hfinal
  rcases hfinal with ⟨hval, hval_le, hright⟩
  dsimp only
  set v := (treeDescend F diffAt (f 0) T).1
  by_cases hvn : v < n
  · have hmin_eq : min (v + 1) (n + 1) = v + 1 := Nat.min_eq_left (by omega)
    rw [hmin_eq]
    have hfv : f ⟨v, by omega⟩ ≤ 0 := by
      have hcl : clampFin n v = ⟨v, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      rw [← hcl, ← hval]; exact hval_le
    have hfv1 : 0 < f ⟨v + 1, by omega⟩ := hright ⟨v + 1, by omega⟩ le_rfl
    have hlt1 : v < firstPos f := (lt_firstPos_iff hmono ⟨v, by omega⟩).mpr hfv
    have hge1 : ¬ (v + 1 < firstPos f) := by
      rw [lt_firstPos_iff hmono ⟨v + 1, by omega⟩]; omega
    omega
  · have hmin_eq : min (v + 1) (n + 1) = n + 1 := Nat.min_eq_right (by omega)
    rw [hmin_eq]
    have hfn : f ⟨n, Nat.lt_succ_self n⟩ ≤ 0 := by
      have hcl : clampFin n v = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.min_eq_right (by omega))
      rw [← hcl, ← hval]; exact hval_le
    have hlt1 : n < firstPos f := (lt_firstPos_iff hmono ⟨n, Nat.lt_succ_self n⟩).mpr hfn
    have hle1 : firstPos f ≤ n + 1 := firstPos_le f
    omega

/-- Base-`F` prefix decomposition sum evaluating `f ⟨i, hi⟩ - f 0` as a sum of `T * F` tree-level
differences (`main.tex:577`). -/
def baseHPrefixDiffSum (F : ℕ) (diffAtLevel : ℕ → ℕ → ℤ) (T i : ℕ) : ℤ :=
  ∑ t : Fin T, ∑ d : Fin F,
    if d.val < (i / F ^ t.val) % F then
      diffAtLevel t.val ((i / F ^ (t.val + 1)) * F + d.val)
    else 0

/-- Inductive partial-sum identity for `baseHPrefixDiffSum`. -/
theorem baseHPrefixDiffSum_partial {F n T : ℕ} (hF : 1 ≤ F)
    (f : Fin (n + 1) → ℤ) (diffAtLevel : ℕ → ℕ → ℤ)
    (hdiff : ∀ (t : ℕ) (_ : t < T) (w : ℕ),
      diffAtLevel t w = f (clampFin n ((w + 1) * F ^ t)) - f (clampFin n (w * F ^ t)))
    (i : Fin (n + 1)) :
    ∀ t ≤ T,
      (∑ u : Fin t, ∑ d : Fin F,
        if d.val < (i.val / F ^ u.val) % F then
          diffAtLevel u.val ((i.val / F ^ (u.val + 1)) * F + d.val)
        else 0) =
      f (clampFin n i.val) - f (clampFin n ((i.val / F ^ t) * F ^ t)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    set q := i.val / F ^ (t + 1)
    set r := (i.val / F ^ t) % F
    have hdiv_eq : i.val / F ^ t = q * F + r := by
      dsimp only [q, r]
      rw [pow_succ, ← Nat.div_div_eq_div_mul, mul_comm (i.val / F ^ t / F) F]
      exact (Nat.div_add_mod (i.val / F ^ t) F).symm
    have hsum_r : ∀ k ≤ F,
        (∑ d : Fin F, if d.val < k then diffAtLevel t (q * F + d.val) else 0) =
          f (clampFin n ((q * F + k) * F ^ t)) - f (clampFin n ((q * F) * F ^ t)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hsplit : ∀ d : Fin F,
            (if d.val < k + 1 then diffAtLevel t (q * F + d.val) else 0) =
            (if d.val < k then diffAtLevel t (q * F + d.val) else 0) +
              (if d = ⟨k, hk⟩ then diffAtLevel t (q * F + k) else 0) := fun d ↦ by
          by_cases hd : d = ⟨k, hk⟩
          · subst hd; simp
          · have hne : d.val ≠ k := fun h ↦ hd (Fin.ext h)
            have hlt_iff : d.val < k + 1 ↔ d.val < k := by omega
            simp [hd, hlt_iff]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [ihk (by omega), hdiff t (by omega) (q * F + k)]
        have hadd : q * F + k + 1 = q * F + (k + 1) := by omega
        rw [hadd]; ring
    rw [hsum_r r (le_of_lt (Nat.mod_lt _ hF))]
    have hmul1 : (q * F + r) * F ^ t = (i.val / F ^ t) * F ^ t := by rw [hdiv_eq]
    have hmul2 : (q * F) * F ^ t = q * F ^ (t + 1) := by rw [pow_succ]; ring
    rw [hmul1, hmul2]; ring

/-- Exactness of `baseHPrefixDiffSum`: when `i ≤ n < F ^ T` and
`diffAtLevel t w = f (min ((w + 1) * F^t) n) - f (min (w * F^t) n)`,
we have `f 0 + baseHPrefixDiffSum F diffAtLevel T i = f ⟨i, _⟩`. -/
theorem baseHPrefixDiffSum_eq {F n T : ℕ} (hF : 1 ≤ F) (hn : n < F ^ T)
    (f : Fin (n + 1) → ℤ) (diffAtLevel : ℕ → ℕ → ℤ)
    (hdiff : ∀ (t : ℕ) (_ : t < T) (w : ℕ),
      diffAtLevel t w = f (clampFin n ((w + 1) * F ^ t)) - f (clampFin n (w * F ^ t)))
    (i : Fin (n + 1)) :
    f 0 + baseHPrefixDiffSum F diffAtLevel T i.val = f i := by
  have haux : ∀ k ≤ T,
      (∑ t : Fin k, ∑ d : Fin F,
        if d.val < (i.val / F ^ t.val) % F then
          diffAtLevel t.val ((i.val / F ^ (t.val + 1)) * F + d.val)
        else 0) =
      f (clampFin n i.val) - f (clampFin n ((i.val / F ^ k) * F ^ k)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      set q := i.val / F ^ (k + 1)
      set r := (i.val / F ^ k) % F
      have hr_le : r ≤ F := le_of_lt (Nat.mod_lt _ hF)
      have hdiv_eq : i.val / F ^ k = q * F + r := by
        dsimp only [q, r]
        rw [pow_succ, ← Nat.div_div_eq_div_mul, mul_comm]
        exact (Nat.div_add_mod (i.val / F ^ k) F).symm
      have htel : ∀ m ≤ F,
          (∑ d : Fin F, if d.val < m then diffAtLevel k (q * F + d.val) else 0) =
          f (clampFin n ((q * F + m) * F ^ k)) - f (clampFin n ((q * F) * F ^ k)) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          have hsplit : ∀ d : Fin F,
              (if d.val < m + 1 then diffAtLevel k (q * F + d.val) else 0) =
              (if d.val < m then diffAtLevel k (q * F + d.val) else 0) +
                (if d = ⟨m, hm⟩ then diffAtLevel k (q * F + d.val) else 0) := by
            intro d
            by_cases hd : d = ⟨m, hm⟩
            · subst hd; simp
            · have hne : d.val ≠ m := fun h ↦ hd (Fin.ext h)
              have hlt : (d.val < m + 1) ↔ (d.val < m) := by omega
              simp [hd, hlt]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [ihm (by omega), hdiff k (by omega) (q * F + m)]
          have : q * F + m + 1 = q * F + (m + 1) := by omega
          rw [this]; ring
      rw [htel r hr_le, ← hdiv_eq]
      have hpow : q * F * F ^ k = q * F ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
      rw [hpow]; ring
  have hfull := haux T le_rfl
  have hq0 : i.val / F ^ T = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hn)
  have hcl_i : clampFin n i.val = i := Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt))
  have hcl_0 : clampFin n ((i.val / F ^ T) * F ^ T) = 0 := by
    rw [hq0, zero_mul]; exact Fin.ext (Nat.min_eq_left (Nat.zero_le _))
  rw [hcl_i, hcl_0] at hfull
  unfold baseHPrefixDiffSum
  linarith

end TreeDescentSpec

section CutAndBinPacking

variable {H B : ℕ}

/-- Lower endpoint of color-`c` interval from the `cmp` table: `max_{p < c} cmp p c` (0 if none). -/
def optIntLo (H : ℕ) (cmp : Fin H → Fin H → ℕ) (c : Fin H) : ℕ :=
  (List.finRange H).foldl (fun acc p ↦ if p < c then max acc (cmp p c) else acc) 0

/-- Upper endpoint of color-`c` interval from the `cmp` table: `min_{r > c} cmp c r` (`n+1` if
none). -/
def optIntHi (H n : ℕ) (cmp : Fin H → Fin H → ℕ) (c : Fin H) : ℕ :=
  (List.finRange H).foldl (fun acc r ↦ if c < r then min acc (cmp c r) else acc) (n + 1)

/-- Demarcation-line cut coordinate `cut(k)` computed purely from the `H × H` `cmp` table:
`opt ≤ k ↔ idx < optCutFromCmp H n cmp k`. -/
def optCutFromCmp (H n : ℕ) (cmp : Fin H → Fin H → ℕ) (k : Fin H) : ℕ :=
  (List.finRange H).foldl
    (fun acc c ↦
      if c ≤ k ∧ optIntLo H cmp c < optIntHi H n cmp c then
        max acc (optIntHi H n cmp c)
      else acc)
    0

/-- Reconstruct `opt` from `optCutFromCmp`: smallest `k : Fin H` with `i < cut(k)`. -/
def optFromCmp (H n : ℕ) (hH : 0 < H) (cmp : Fin H → Fin H → ℕ) (i : ℕ) : Fin H :=
  match Fin.find? fun k : Fin H ↦ decide (i < optCutFromCmp H n cmp k) with
  | some k => k
  | none => ⟨H - 1, by omega⟩

/-- Helper: foldl-max characterization. -/
private lemma foldl_max_le_iff {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (g : α → ℕ) (init m : ℕ) :
    l.foldl (fun acc x ↦ if P x then max acc (g x) else acc) init ≤ m ↔
      init ≤ m ∧ ∀ x ∈ l, P x → g x ≤ m := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, max_le_iff, true_implies]; tauto
    · simp only [ha, ↓reduceIte, false_implies, true_and]

/-- Helper: foldl-min characterization. -/
private lemma lt_foldl_min_iff {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (g : α → ℕ) (init m : ℕ) :
    m < l.foldl (fun acc x ↦ if P x then min acc (g x) else acc) init ↔
      m < init ∧ ∀ x ∈ l, P x → m < g x := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, lt_min_iff, true_implies]; tauto
    · simp only [ha, ↓reduceIte, false_implies, true_and]

/-- Exact characterization of `optIntLo`: `optIntLo H cmp c ≤ i ↔ ∀ p < c, cmp p c ≤ i`. -/
theorem optIntLo_le_iff (H : ℕ) (cmp : Fin H → Fin H → ℕ) (c : Fin H) (i : ℕ) :
    optIntLo H cmp c ≤ i ↔ ∀ p : Fin H, p < c → cmp p c ≤ i := by
  unfold optIntLo
  rw [foldl_max_le_iff]
  simp

/-- Exact characterization of `optIntHi`:
`i < optIntHi H n cmp c ↔ i < n + 1 ∧ ∀ r > c, i < cmp c r`. -/
theorem lt_optIntHi_iff (H n : ℕ) (cmp : Fin H → Fin H → ℕ) (c : Fin H) (i : ℕ) :
    i < optIntHi H n cmp c ↔ i < n + 1 ∧ ∀ r : Fin H, c < r → i < cmp c r := by
  unfold optIntHi
  rw [lt_foldl_min_iff]
  simp

/-- Helper: `optCutFromCmp H n cmp k ≤ n + 1`. -/
theorem optCutFromCmp_le (H n : ℕ) (cmp : Fin H → Fin H → ℕ) (k : Fin H) :
    optCutFromCmp H n cmp k ≤ n + 1 := by
  unfold optCutFromCmp
  rw [foldl_max_le_iff]
  refine ⟨Nat.zero_le _, fun c _ _ ↦ ?_⟩
  have hle : ∀ l : List (Fin H), ∀ init ≤ n + 1,
      l.foldl (fun acc r ↦ if c < r then min acc (cmp c r) else acc) init ≤ n + 1 := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons a t ih =>
      intro init hi; simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs
      · exact le_trans (min_le_left _ _) hi
      · exact hi
  exact hle _ _ le_rfl

/-- Congruence of `optCutFromCmp`: depends only on `cmp q r` for `q < r`. -/
theorem optCutFromCmp_congr {H n₁ n₂ : ℕ} (hn : n₁ = n₂) (cmp₁ cmp₂ : Fin H → Fin H → ℕ)
    (hcmp : ∀ q r : Fin H, q < r → cmp₁ q r = cmp₂ q r) (k : Fin H) :
    optCutFromCmp H n₁ cmp₁ k = optCutFromCmp H n₂ cmp₂ k := by
  subst hn
  have hlo : ∀ c : Fin H, optIntLo H cmp₁ c = optIntLo H cmp₂ c := fun c ↦ by
    unfold optIntLo
    have hfold : ∀ (l : List (Fin H)) (acc : ℕ),
        l.foldl (fun a p ↦ if p < c then max a (cmp₁ p c) else a) acc =
        l.foldl (fun a p ↦ if p < c then max a (cmp₂ p c) else a) acc := fun l ↦ by
      induction l with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro acc; simp only [List.foldl_cons]
        by_cases hpc : p < c
        · simp only [hpc, ↓reduceIte, hcmp p c hpc]; exact ih _
        · simp only [hpc, ↓reduceIte]; exact ih _
    exact hfold (List.finRange H) 0
  have hhi : ∀ c : Fin H, optIntHi H n₁ cmp₁ c = optIntHi H n₁ cmp₂ c := fun c ↦ by
    unfold optIntHi
    have hfold : ∀ (l : List (Fin H)) (acc : ℕ),
        l.foldl (fun a r ↦ if c < r then min a (cmp₁ c r) else a) acc =
        l.foldl (fun a r ↦ if c < r then min a (cmp₂ c r) else a) acc := fun l ↦ by
      induction l with
      | nil => intro _; rfl
      | cons r rest ih =>
        intro acc; simp only [List.foldl_cons]
        by_cases hcr : c < r
        · simp only [hcr, ↓reduceIte, hcmp c r hcr]; exact ih _
        · simp only [hcr, ↓reduceIte]; exact ih _
    exact hfold (List.finRange H) (n₁ + 1)
  unfold optCutFromCmp
  simp_rw [hlo, hhi]

/-- Exact cut characterization along a vertical line `j`:
`i < optCutFromCmp H (H * B) (cmpCol hB σA σB j) k ↔ blockOpt hH hB σA σB i j ≤ k`. -/
theorem lt_optCutFromCmp_col_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (j : Fin (H * B + 1)) (k : Fin H) (i : Fin (H * B + 1)) :
    i.val < optCutFromCmp H (H * B) (cmpCol hB σA σB j) k ↔
      blockOpt hH hB σA σB i j ≤ k := by
  set cmp := cmpCol hB σA σB j
  have hopt_iff : ∀ (i' : Fin (H * B + 1)) (c : Fin H),
      blockOpt hH hB σA σB i' j = c ↔
        optIntLo H cmp c ≤ i'.val ∧ i'.val < optIntHi H (H * B) cmp c := by
    intro i' c
    rw [blockOpt_eq_iff_cmpCol, optIntLo_le_iff, lt_optIntHi_iff]
    simp [i'.isLt, cmp]
  have hcut_lt_iff : i.val < optCutFromCmp H (H * B) cmp k ↔
      ∃ c : Fin H, c ≤ k ∧ optIntLo H cmp c < optIntHi H (H * B) cmp c ∧
        i.val < optIntHi H (H * B) cmp c := by
    have hnot := (foldl_max_le_iff (List.finRange H)
      (fun c ↦ c ≤ k ∧ optIntLo H cmp c < optIntHi H (H * B) cmp c)
      (fun c ↦ optIntHi H (H * B) cmp c) 0 i.val)
    rw [← not_le]
    unfold optCutFromCmp
    rw [hnot]
    push Not
    simp only [Nat.zero_le, List.mem_finRange, true_and, true_implies]
    constructor
    · rintro ⟨c, ⟨hck, hlo⟩, hlt⟩; exact ⟨c, hck, hlo, hlt⟩
    · rintro ⟨c, hck, hlo, hlt⟩; exact ⟨c, ⟨hck, hlo⟩, hlt⟩
  rw [hcut_lt_iff]
  constructor
  · rintro ⟨c, hck, hne, hlt⟩
    have hlo_lt : optIntLo H cmp c < H * B + 1 := by
      have hhi_le : optIntHi H (H * B) cmp c ≤ H * B + 1 := by
        by_contra hgt; push Not at hgt
        have := (lt_optIntHi_iff H (H * B) cmp c (H * B + 1)).mp hgt; omega
      omega
    by_cases hile : optIntLo H cmp c ≤ i.val
    · have heq := (hopt_iff i c).mpr ⟨hile, hlt⟩
      rw [heq]; exact hck
    · let i0 : Fin (H * B + 1) := ⟨optIntLo H cmp c, hlo_lt⟩
      have heq0 : blockOpt hH hB σA σB i0 j = c := (hopt_iff i0 c).mpr ⟨le_rfl, hne⟩
      have hle_i : i ≤ i0 := by change i.val ≤ optIntLo H cmp c; omega
      exact le_trans (le_trans (blockOpt_mono_row hH hB σA σB hle_i j) (le_of_eq heq0)) hck
  · intro hle
    set c := blockOpt hH hB σA σB i j
    have ⟨hlo, hhi⟩ := (hopt_iff i c).mp rfl
    exact ⟨c, hle, lt_of_le_of_lt hlo hhi, hhi⟩

/-- Exact cut characterization along a horizontal line `i`:
`j < optCutFromCmp H (H * B) (cmpRow hB σA σB i) k ↔ blockOpt hH hB σA σB i j ≤ k`. -/
theorem lt_optCutFromCmp_row_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) (k : Fin H) (j : Fin (H * B + 1)) :
    j.val < optCutFromCmp H (H * B) (cmpRow hB σA σB i) k ↔
      blockOpt hH hB σA σB i j ≤ k := by
  set cmp := cmpRow hB σA σB i
  have hopt_iff : ∀ (j' : Fin (H * B + 1)) (c : Fin H),
      blockOpt hH hB σA σB i j' = c ↔
        optIntLo H cmp c ≤ j'.val ∧ j'.val < optIntHi H (H * B) cmp c := by
    intro j' c
    rw [blockOpt_eq_iff_cmpRow, optIntLo_le_iff, lt_optIntHi_iff]
    simp [j'.isLt, cmp]
  have hcut_lt_iff : j.val < optCutFromCmp H (H * B) cmp k ↔
      ∃ c : Fin H, c ≤ k ∧ optIntLo H cmp c < optIntHi H (H * B) cmp c ∧
        j.val < optIntHi H (H * B) cmp c := by
    have hnot := (foldl_max_le_iff (List.finRange H)
      (fun c ↦ c ≤ k ∧ optIntLo H cmp c < optIntHi H (H * B) cmp c)
      (fun c ↦ optIntHi H (H * B) cmp c) 0 j.val)
    rw [← not_le]
    unfold optCutFromCmp
    rw [hnot]
    push Not
    simp only [Nat.zero_le, List.mem_finRange, true_and, true_implies]
    constructor
    · rintro ⟨c, ⟨hck, hlo⟩, hlt⟩; exact ⟨c, hck, hlo, hlt⟩
    · rintro ⟨c, hck, hlo, hlt⟩; exact ⟨c, ⟨hck, hlo⟩, hlt⟩
  rw [hcut_lt_iff]
  constructor
  · rintro ⟨c, hck, hne, hlt⟩
    have hlo_lt : optIntLo H cmp c < H * B + 1 := by
      have hhi_le : optIntHi H (H * B) cmp c ≤ H * B + 1 := by
        by_contra hgt; push Not at hgt
        have := (lt_optIntHi_iff H (H * B) cmp c (H * B + 1)).mp hgt; omega
      omega
    by_cases hjle : optIntLo H cmp c ≤ j.val
    · have heq := (hopt_iff j c).mpr ⟨hjle, hlt⟩
      rw [heq]; exact hck
    · let j0 : Fin (H * B + 1) := ⟨optIntLo H cmp c, hlo_lt⟩
      have heq0 : blockOpt hH hB σA σB i j0 = c := (hopt_iff j0 c).mpr ⟨le_rfl, hne⟩
      have hle_j : j ≤ j0 := by change j.val ≤ optIntLo H cmp c; omega
      exact le_trans (le_trans (blockOpt_mono_col hH hB σA σB i hle_j) (le_of_eq heq0)) hck
  · intro hle
    set c := blockOpt hH hB σA σB i j
    have ⟨hlo, hhi⟩ := (hopt_iff j c).mp rfl
    exact ⟨c, hle, lt_of_le_of_lt hlo hhi, hhi⟩

/-- `optFromCmp` exactly recovers `blockOpt` along vertical lines. -/
theorem optFromCmp_col_eq (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) :
    optFromCmp H (H * B) hH (cmpCol hB σA σB j) i.val = blockOpt hH hB σA σB i j := by
  unfold optFromCmp
  set o := blockOpt hH hB σA σB i j
  have hex : (Fin.find? fun k : Fin H ↦
      decide (i.val < optCutFromCmp H (H * B) (cmpCol hB σA σB j) k)).isSome := by
    rw [Fin.isSome_find?_iff]
    exact ⟨o, decide_eq_true ((lt_optCutFromCmp_col_iff hH hB σA σB j o i).mpr le_rfl)⟩
  cases hf : Fin.find? (fun k : Fin H ↦
      decide (i.val < optCutFromCmp H (H * B) (cmpCol hB σA σB j) k)) with
  | none => rw [hf] at hex; simp at hex
  | some k =>
    have hmem := (Fin.mem_find?_iff).mp hf
    have hle : o ≤ k := (lt_optCutFromCmp_col_iff hH hB σA σB j k i).mp (of_decide_eq_true hmem.1)
    apply le_antisymm _ hle
    by_contra hlt
    push Not at hlt
    have hnot := hmem.2 o hlt
    simp only [decide_eq_true_eq] at hnot
    exact hnot ((lt_optCutFromCmp_col_iff hH hB σA σB j o i).mpr le_rfl)

/-- `optFromCmp` exactly recovers `blockOpt` along horizontal lines. -/
theorem optFromCmp_row_eq (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) :
    optFromCmp H (H * B) hH (cmpRow hB σA σB i) j.val = blockOpt hH hB σA σB i j := by
  unfold optFromCmp
  set o := blockOpt hH hB σA σB i j
  have hex : (Fin.find? fun k : Fin H ↦
      decide (j.val < optCutFromCmp H (H * B) (cmpRow hB σA σB i) k)).isSome := by
    rw [Fin.isSome_find?_iff]
    exact ⟨o, decide_eq_true ((lt_optCutFromCmp_row_iff hH hB σA σB i o j).mpr le_rfl)⟩
  cases hf : Fin.find? (fun k : Fin H ↦
      decide (j.val < optCutFromCmp H (H * B) (cmpRow hB σA σB i) k)) with
  | none => rw [hf] at hex; simp at hex
  | some k =>
    have hmem := (Fin.mem_find?_iff).mp hf
    have hle : o ≤ k := (lt_optCutFromCmp_row_iff hH hB σA σB i k j).mp (of_decide_eq_true hmem.1)
    apply le_antisymm _ hle
    by_contra hlt
    push Not at hlt
    have hnot := hmem.2 o hlt
    simp only [decide_eq_true_eq] at hnot
    exact hnot ((lt_optCutFromCmp_row_iff hH hB σA σB i o j).mpr le_rfl)

/-- Jump-point uniqueness along a vertical line: `opt(r, j) ≤ k < opt(r + 1, j)` iff
`r + 1 = optCutFromCmp H (H * B) (cmpCol hB σA σB j) k`. -/
theorem colJump_iff_eq_cut (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (j : Fin (H * B + 1)) (r : Fin (H * B)) (k : Fin H) :
    (blockOpt hH hB σA σB r.castSucc j ≤ k ∧ k < blockOpt hH hB σA σB r.succ j) ↔
      r.val + 1 = optCutFromCmp H (H * B) (cmpCol hB σA σB j) k := by
  rw [← lt_optCutFromCmp_col_iff hH hB σA σB j k r.castSucc]
  have hnot : k < blockOpt hH hB σA σB r.succ j ↔
      ¬ (r.succ.val < optCutFromCmp H (H * B) (cmpCol hB σA σB j) k) := by
    rw [lt_optCutFromCmp_col_iff, not_le]
  rw [hnot]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-- Jump-point uniqueness along a horizontal line: `opt(i, c) ≤ k < opt(i, c + 1)` iff
`c + 1 = optCutFromCmp H (H * B) (cmpRow hB σA σB i) k`. -/
theorem rowJump_iff_eq_cut (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) (c : Fin (H * B)) (k : Fin H) :
    (blockOpt hH hB σA σB i c.castSucc ≤ k ∧ k < blockOpt hH hB σA σB i c.succ) ↔
      c.val + 1 = optCutFromCmp H (H * B) (cmpRow hB σA σB i) k := by
  rw [← lt_optCutFromCmp_row_iff hH hB σA σB i k c.castSucc]
  have hnot : k < blockOpt hH hB σA σB i c.succ ↔
      ¬ (c.succ.val < optCutFromCmp H (H * B) (cmpRow hB σA σB i) k) := by
    rw [lt_optCutFromCmp_row_iff, not_le]
  rw [hnot]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-- Helper: exact `subgridBound` value when `k ≤ M` and `M * G = n`. -/
private lemma subgridBound_eq_mul {n G M k : ℕ} (hMG : M * G = n) (hk : k ≤ M) :
    (subgridBound n G k).val = k * G := by
  rw [subgridBound_val]
  exact Nat.min_eq_left (by rw [← hMG]; exact Nat.mul_le_mul_right G hk)

/-- Closed-form subgrid intersection criterion on an exact `M × M` grid (`M * G = H * B`, `G > 0`):
subgrid `(I, J)` (`I, J < M`) is intersected by demarcation line `q` iff
`(cut(J + 1, q) - 1) / G ≤ I ∧ I < (cut(J, q) + G - 1) / G`. -/
theorem subgridIntersected_iff_cut (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {G M : ℕ} (hG : 0 < G) (hMG : M * G = H * B) (q : Fin H) {I J : ℕ} (hI : I < M) (hJ : J < M) :
    let cutL := optCutFromCmp H (H * B) (cmpCol hB σA σB (subgridBound (H * B) G J)) q
    let cutR := optCutFromCmp H (H * B) (cmpCol hB σA σB (subgridBound (H * B) G (J + 1))) q
    SubgridIntersected hH hB σA σB G q I J ↔
      (cutR - 1) / G ≤ I ∧ I < (cutL + G - 1) / G := by
  intro cutL cutR
  rw [subgridIntersected_iff]
  have hI0 := subgridBound_eq_mul hMG (le_of_lt hI)
  have hI1 := subgridBound_eq_mul hMG hI
  have hJ0 := subgridBound_eq_mul hMG (le_of_lt hJ)
  have hJ1 := subgridBound_eq_mul hMG hJ
  have hIlt : I * G < (I + 1) * G := by rw [Nat.succ_mul]; omega
  have hJlt : J * G < (J + 1) * G := by rw [Nat.succ_mul]; omega
  rw [hI0, hI1, hJ0, hJ1]
  simp only [hIlt, hJlt, true_and]
  rw [← lt_optCutFromCmp_col_iff hH hB σA σB (subgridBound (H * B) G J) q
        (subgridBound (H * B) G I)]
  have hnot : q < blockOpt hH hB σA σB (subgridBound (H * B) G (I + 1))
        (subgridBound (H * B) G (J + 1)) ↔
      cutR ≤ (subgridBound (H * B) G (I + 1)).val := by
    rw [← not_le, ← lt_optCutFromCmp_col_iff]; omega
  rw [hnot, hI0, hI1]
  have h1 : cutR ≤ (I + 1) * G ↔ (cutR - 1) / G ≤ I := by
    by_cases h0 : cutR = 0
    · simp [h0]
    · have hdm := Nat.div_add_mod' (cutR - 1) G
      have hmod := Nat.mod_lt (cutR - 1) hG
      constructor
      · intro h
        by_contra hgt; push Not at hgt
        have : (I + 1) * G ≤ ((cutR - 1) / G) * G := Nat.mul_le_mul_right G hgt
        omega
      · intro h
        have : ((cutR - 1) / G) * G ≤ I * G := Nat.mul_le_mul_right G h
        have : (I + 1) * G = I * G + G := Nat.succ_mul I G
        omega
  have h2 : I * G < cutL ↔ I < (cutL + G - 1) / G := by
    by_cases h0 : cutL = 0
    · simp [h0, Nat.div_eq_of_lt (by omega : G - 1 < G)]
    · have hdm := Nat.div_add_mod' (cutL + G - 1) G
      have hmod := Nat.mod_lt (cutL + G - 1) hG
      constructor
      · intro h
        by_contra hge; push Not at hge
        have : ((cutL + G - 1) / G) * G ≤ I * G := Nat.mul_le_mul_right G hge
        omega
      · intro h
        have : (I + 1) * G ≤ ((cutL + G - 1) / G) * G := Nat.mul_le_mul_right G h
        have : (I + 1) * G = I * G + G := Nat.succ_mul I G
        omega
  rw [h1, h2]; exact and_comm

/-- Closed-form pierced-row interval in subgrid `(I, J)` from vertical-line `cut` coordinates. -/
theorem rowPiercedInSubgrid_iff_cut (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {G M : ℕ} (hG : 0 < G) (hMG : M * G = H * B) (q : Fin H) {I J : ℕ} (hJ : J < M)
    (r : Fin (H * B)) :
    let cutL := optCutFromCmp H (H * B) (cmpCol hB σA σB (subgridBound (H * B) G J)) q
    let cutR := optCutFromCmp H (H * B) (cmpCol hB σA σB (subgridBound (H * B) G (J + 1))) q
    RowPiercedInSubgrid hH hB σA σB G q I J r ↔
      max (I * G) (cutR - 1) ≤ r.val ∧ r.val < min ((I + 1) * G) cutL := by
  intro cutL cutR
  rw [rowPiercedInSubgrid_iff]
  have hJ0 := subgridBound_eq_mul hMG (le_of_lt hJ)
  have hJ1 := subgridBound_eq_mul hMG hJ
  have hJlt : J * G < (J + 1) * G := by rw [Nat.succ_mul]; omega
  rw [hJ0, hJ1]
  simp only [hJlt, true_and]
  rw [← lt_optCutFromCmp_col_iff hH hB σA σB (subgridBound (H * B) G J) q r.castSucc]
  have hnot : q < blockOpt hH hB σA σB r.succ (subgridBound (H * B) G (J + 1)) ↔
      cutR ≤ r.succ.val := by
    rw [← not_le, ← lt_optCutFromCmp_col_iff]; omega
  rw [hnot]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-- Closed-form pierced-column interval in subgrid `(I, J)` from horizontal-line `cut` coordinates.
-/
theorem colPiercedInSubgrid_iff_rowCut (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {G M : ℕ} (hG : 0 < G) (hMG : M * G = H * B) (q : Fin H) {I J : ℕ} (hI : I < M)
    (c : Fin (H * B)) :
    let cutT := optCutFromCmp H (H * B) (cmpRow hB σA σB (subgridBound (H * B) G I)) q
    let cutB := optCutFromCmp H (H * B) (cmpRow hB σA σB (subgridBound (H * B) G (I + 1))) q
    ColPiercedInSubgrid hH hB σA σB G q I J c ↔
      max (J * G) (cutB - 1) ≤ c.val ∧ c.val < min ((J + 1) * G) cutT := by
  intro cutT cutB
  rw [colPiercedInSubgrid_iff]
  have hI0 := subgridBound_eq_mul hMG (le_of_lt hI)
  have hI1 := subgridBound_eq_mul hMG hI
  have hIlt : I * G < (I + 1) * G := by rw [Nat.succ_mul]; omega
  rw [hI0, hI1]
  simp only [hIlt, true_and]
  rw [← lt_optCutFromCmp_row_iff hH hB σA σB (subgridBound (H * B) G I) q c.castSucc]
  have hnot : q < blockOpt hH hB σA σB (subgridBound (H * B) G (I + 1)) c.succ ↔
      cutB ≤ c.succ.val := by
    rw [← not_le, ← lt_optCutFromCmp_row_iff]; omega
  rw [hnot]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-- Helper: once `acc ≥ (u + 1) * C`, no entry in `scanListExcl (· + ·) acc l` falls in
bucket `u`. -/
private lemma scanExcl_bucket_eq_zero_of_ge (C : ℕ) (hC : 0 < C) :
    ∀ (l : List ℕ) (acc u : ℕ), (u + 1) * C ≤ acc →
      (((scanListExcl (· + ·) acc l).filter (fun p ↦ p.2 / C = u)).map Prod.fst).sum = 0 := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [scanListExcl_nil]
  | cons w t ih =>
    intro acc u hge
    rw [scanListExcl_cons, List.filter_cons]
    have hne : acc / C ≠ u := by
      intro heq
      have hdm := Nat.div_add_mod' acc C
      have hmod := Nat.mod_lt acc hC
      have hsucc : (u + 1) * C = u * C + C := Nat.succ_mul u C
      rw [heq] at hdm; omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (acc + w) u (by omega)

/-- Helper: exclusive prefix scan sums in a bucket `p.2 / C = u` are bounded by
`((u + 1) * C - acc) + C` once `acc > u * C`, and `< 2 * C` overall. -/
private lemma scanExcl_bucket_sum_le (C : ℕ) (hC : 0 < C) :
    ∀ (l : List ℕ) (acc u : ℕ),
      (∀ w ∈ l, w ≤ C) →
      (((scanListExcl (· + ·) acc l).filter (fun p ↦ p.2 / C = u)).map Prod.fst).sum <
        if u * C < acc then ((u + 1) * C - acc) + C else 2 * C := by
  intro l
  induction l with
  | nil =>
    intro acc u _
    simp only [scanListExcl_nil, List.filter_nil, List.map_nil, List.sum_nil]
    split_ifs <;> omega
  | cons w t ih =>
    intro acc u hle
    have hw : w ≤ C := hle w List.mem_cons_self
    have ht : ∀ x ∈ t, x ≤ C := fun x hx ↦ hle x (List.mem_cons_of_mem w hx)
    rw [scanListExcl_cons, List.filter_cons]
    by_cases hdiv : acc / C = u
    · simp only [hdiv, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have hdm := Nat.div_add_mod' acc C
      have hmod := Nat.mod_lt acc hC
      rw [hdiv] at hdm
      have hsucc : (u + 1) * C = u * C + C := Nat.succ_mul u C
      have hacc_lt : acc < (u + 1) * C := by omega
      have hacc_ge : u * C ≤ acc := by omega
      by_cases hge : (u + 1) * C ≤ acc + w
      · rw [scanExcl_bucket_eq_zero_of_ge C hC t (acc + w) u hge]
        split_ifs <;> omega
      · have hih := ih (acc + w) u ht
        by_cases h1 : u * C < acc + w
        · simp only [h1, ↓reduceIte] at hih
          by_cases h2 : u * C < acc
          · simp only [h2, ↓reduceIte]; omega
          · simp only [h2, ↓reduceIte]; omega
        · have hw0 : w = 0 := by omega
          have ha0 : acc = u * C := by omega
          simp only [h1, ↓reduceIte] at hih
          by_cases h2 : u * C < acc
          · omega
          · simp only [h2, ↓reduceIte]; omega
    · simp only [hdiv, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hih := ih (acc + w) u ht
      have hdm := Nat.div_add_mod' acc C
      have hmod := Nat.mod_lt acc hC
      have hsucc : (u + 1) * C = u * C + C := Nat.succ_mul u C
      by_cases h2 : u * C < acc
      · simp only [h2, ↓reduceIte]
        have h1 : u * C < acc + w := by omega
        simp only [h1, ↓reduceIte] at hih
        omega
      · simp only [h2, ↓reduceIte]
        by_cases h1 : u * C < acc + w
        · simp only [h1, ↓reduceIte] at hih; omega
        · simp only [h1, ↓reduceIte] at hih; exact hih

/-- **Prefix-Sum Bin-Packing Load Bound**:
given a list `ws : List ℕ` of item weights with `∀ w ∈ ws, w ≤ C` and `ws.sum ≤ m * C`
(`0 < C`, `0 < m`), assigning each item `(w, off)` from `scanListExcl (· + ·) 0 ws` to machine
`min (off / C) (m - 1)` guarantees total weight `< 2 * C` on every machine `u : Fin m`. -/
theorem prefixBinPack_load_lt {m C : ℕ} (hm : 0 < m) (hC : 0 < C)
    (ws : List ℕ) (hle : ∀ w ∈ ws, w ≤ C) (hsum : ws.sum ≤ m * C) (u : Fin m) :
    (((scanListExcl (· + ·) 0 ws).filter
      (fun p ↦ min (p.2 / C) (m - 1) = u.val)).map Prod.fst).sum < 2 * C := by
  have hmem_bound : ∀ p ∈ scanListExcl (· + ·) 0 ws, p.1 = 0 ∨ p.2 < m * C := by
    have haux : ∀ (l : List ℕ) (acc : ℕ), acc + l.sum ≤ m * C →
        ∀ p ∈ scanListExcl (· + ·) acc l, p.1 = 0 ∨ p.2 < m * C := by
      intro l
      induction l with
      | nil => intro _ _ _ hp; simp [scanListExcl_nil] at hp
      | cons w t ih =>
        intro acc hacc p hp
        rw [scanListExcl_cons, List.mem_cons] at hp
        simp only [List.sum_cons] at hacc
        rcases hp with rfl | htail
        · by_cases hw : w = 0
          · exact Or.inl hw
          · exact Or.inr (by omega)
        · exact ih (acc + w) (by omega) p htail
    exact haux ws 0 (by simpa using hsum)
  have hsum_le :
      (((scanListExcl (· + ·) 0 ws).filter
        (fun p ↦ min (p.2 / C) (m - 1) = u.val)).map Prod.fst).sum ≤
      (((scanListExcl (· + ·) 0 ws).filter
        (fun p ↦ p.2 / C = u.val)).map Prod.fst).sum := by
    have hgen : ∀ l : List (ℕ × ℕ),
        (∀ p ∈ l, p.1 = 0 ∨ p.2 < m * C) →
        ((l.filter (fun p ↦ min (p.2 / C) (m - 1) = u.val)).map Prod.fst).sum ≤
        ((l.filter (fun p ↦ p.2 / C = u.val)).map Prod.fst).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        have hp := hl p List.mem_cons_self
        have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem p hx)
        simp only [List.filter_cons]
        rcases hp with hp0 | hplt
        · by_cases h1 : min (p.2 / C) (m - 1) = u.val
          · simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hp0, zero_add]
            by_cases h2 : p.2 / C = u.val
            · simp only [h2, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hp0, zero_add]
              exact ht
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ht
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : p.2 / C = u.val
            · simp only [h2, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hp0, zero_add]
              exact ht
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ht
        · have hdiv_lt : p.2 / C < m := Nat.div_lt_of_lt_mul (mul_comm m C ▸ hplt)
          have hmin : min (p.2 / C) (m - 1) = p.2 / C := Nat.min_eq_left (by omega)
          by_cases h2 : p.2 / C = u.val
          · have h1 : min (p.2 / C) (m - 1) = u.val := hmin.trans h2
            simp only [h1, decide_true, ↓reduceIte]
            simp only [h2, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
            omega
          · have h1 : min (p.2 / C) (m - 1) ≠ u.val := by rw [hmin]; exact h2
            simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ht
    exact hgen _ hmem_bound
  have hlt := scanExcl_bucket_sum_le C hC ws 0 u.val hle
  simp only [Nat.not_lt_zero, ↓reduceIte] at hlt
  omega

end CutAndBinPacking

end Papers.arxiv_2404_13486
