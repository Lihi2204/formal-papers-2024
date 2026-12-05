module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Ashofteh, Moharram N. Iradmusa,
   "Derangement Representation of Graphs", arXiv:2404.13424, https://arxiv.org/abs/2404.13424v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Papers.arxiv_2404_13424.Defs
public import Papers.arxiv_2404_13424.GeneralBounds
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.LatinSquare.Completion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Derangement Representation Bounds for `K_n - P_k` and `K_n - C_k`

This module formalizes derangement representation bounds for path-deleted and cycle-deleted
complete graphs under standard Lean axioms: lower and upper bounds for `K_n - P_k` (`5 ≤ k ≤ n`)
and `K_n - C_k` (`4 ≤ k ≤ n`), together with the explicit `8 × 8` benchmark representation array
for `K_8 - P_6`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2404_13424`:

* `isDerangementMatrix_of_fin_checks` and `cycleGraph_adj_val_iff`: finite matrix verification
  criterion and modular adjacency characterization for `SimpleGraph.cycleGraph`.
* `pathFlipMatrix`, `pathFlipMatrix_def`, `isDerangementMatrix_pathFlipMatrix`,
  `derangementRepNum_completeGraphMinus_pathGraph_le`,
  `le_derangementRepNum_completeGraphMinus_pathGraph`,
  `le_and_le_derangementRepNum_completeGraphMinus_pathGraph`, and `exampleK8MinusP6Matrix`:
  flip-modified cyclic Latin-square construction and bounds
  `n - (k + 1) / 2 + 1 ≤ \mathrm{drn}(K_n - P_k) ≤ n` for `5 ≤ k ≤ n`, together with the `8 × 8`
  representation array for `K_8 - P_6`.
* `cycleFlipMatrix`, `cycleFlipMatrix_def`, `isDerangementMatrix_cycleFlipMatrix`,
  `derangementRepNum_completeGraphMinus_cycleGraph_le`,
  `le_derangementRepNum_completeGraphMinus_cycleGraph`, and
  `le_and_le_derangementRepNum_completeGraphMinus_cycleGraph`: bounds
  `n - k / 2 ≤ \mathrm{drn}(K_n - C_k) ≤ n` for `4 ≤ k ≤ n` via cyclic flip changes (`n = k`) and
  Hall Latin-rectangle completions (`n > k` even and odd).

## Source correspondence

* `arXiv:2404.13424v1`, Theorem 18: `pathFlipMatrix`,
  `isDerangementMatrix_pathFlipMatrix`,
  `le_derangementRepNum_completeGraphMinus_pathGraph`,
  `derangementRepNum_completeGraphMinus_pathGraph_le`,
  `le_and_le_derangementRepNum_completeGraphMinus_pathGraph`.
* `arXiv:2404.13424v1`, Example 19: `exampleK8MinusP6Matrix`,
  `isDerangementMatrix_exampleK8MinusP6Matrix`.
* `arXiv:2404.13424v1`, Theorem 20: `cycleFlipMatrix`, `isDerangementMatrix_cycleFlipMatrix`,
  `le_derangementRepNum_completeGraphMinus_cycleGraph`,
  `derangementRepNum_completeGraphMinus_cycleGraph_le`,
  `le_and_le_derangementRepNum_completeGraphMinus_cycleGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13424

/-! ### Finite verification and arithmetic helpers -/

section Helpers

/-- Decides `IsDerangementMatrix G M` on finite `Fin n` / `Fin k` matrices via computable row,
uniqueness, and column-disjointness checks. -/
lemma isDerangementMatrix_of_fin_checks {n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {M : Fin n → Fin k → Fin k}
    (hrow : ((List.finRange n).all fun v ↦ decide (List.ofFn (M v)).Nodup) = true)
    (hinj : (List.ofFn fun v : Fin n ↦ List.ofFn (M v)).Nodup)
    (hadj : ∀ v u : Fin n,
      decide (G.Adj v u) = (List.finRange k).all fun j ↦ M v j != M u j) :
    IsDerangementMatrix G M := by
  rw [isDerangementMatrix_iff]
  refine ⟨fun v ↦ ?_, ?_, fun v u ↦ ?_⟩
  · have hv : decide (List.ofFn (M v)).Nodup = true :=
      (List.all_eq_true.mp hrow) v (List.mem_finRange v)
    exact List.nodup_ofFn.mp (of_decide_eq_true hv)
  · have hfn : Function.Injective fun v : Fin n ↦ List.ofFn (M v) := List.nodup_ofFn.mp hinj
    exact fun v u h ↦ hfn (congrArg List.ofFn h)
  · have hdec := hadj v u
    have hall :
        ((List.finRange k).all fun j ↦ M v j != M u j) = true ↔ ∀ j : Fin k, M v j ≠ M u j := by
      simp [List.all_eq_true, List.mem_finRange]
    rw [← hall, ← hdec, decide_eq_true_eq]

/-- Adjacency in `SimpleGraph.cycleGraph m` (`3 ≤ m`) expressed directly in `ℕ` coordinates. -/
lemma cycleGraph_adj_val_iff {m : ℕ} (hm : 3 ≤ m) {u v : Fin m} :
    (SimpleGraph.cycleGraph m).Adj u v ↔
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = m - 1) ∨ (v.1 = 0 ∧ u.1 = m - 1) := by
  have : NeZero m := ⟨by omega⟩
  have hadd_val : ∀ x : Fin m, (x + 1).1 = if x.1 + 1 = m then 0 else x.1 + 1 := fun x ↦ by
    rcases m with _ | _ | m'
    · omega
    · omega
    · rw [Fin.val_add_one]
      have hx := x.2
      simp only [Fin.ext_iff, Fin.val_last]
      split_ifs <;> omega
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have hv := hadd_val u
      have hu := u.2
      split_ifs at hv <;> omega
    · have hu := hadd_val v
      have hv := v.2
      split_ifs at hu <;> omega
  · intro h
    have h1 : v = u + 1 ∨ u = v + 1 := by
      rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; apply Fin.ext; rw [hadd_val]; have := v.2; split_ifs <;> omega
      · right; apply Fin.ext; rw [hadd_val]; have := u.2; split_ifs <;> omega
      · right; apply Fin.ext; rw [hadd_val]; have := v.2; split_ifs <;> omega
      · left; apply Fin.ext; rw [hadd_val]; have := u.2; split_ifs <;> omega
    rcases h1 with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one hm u
    · exact (TauCeti.cycleGraph_adj_add_one hm v).symm

private lemma kMinusK2_le_derangementRepNum {p : ℕ} (hp : 3 ≤ p) :
    p ≤ derangementRepNum (completeGraphMinus p (⊤ : SimpleGraph (Fin 2))) := by
  by_cases hp4 : 4 ≤ p
  · rw [derangementRepNum_completeGraphMinus_top_two hp4]
  · obtain rfl : p = 3 := by omega
    rw [derangementRepNum_completeGraphMinus_three_top_two]
    omega

/-- Modular wrap `x mod n` for `x < 2 * n`, defined piecewise without `%`. -/
def cyclicModWrap (n x : ℕ) : ℕ :=
  if x < n then x else x - n

/-- Cyclic difference `(j - i) mod n` for `i, j < n`, defined piecewise without `%`. -/
def cyclicSubVal (n i j : ℕ) : ℕ :=
  if i ≤ j then j - i else n + j - i

/-- Column involution swapping `(2 * r) mod n` and `(2 * r + 1) mod n`. -/
def cyclicFlipCol (n r j : ℕ) : ℕ :=
  if j = cyclicModWrap n (2 * r) then cyclicModWrap n (2 * r + 1)
  else if j = cyclicModWrap n (2 * r + 1) then cyclicModWrap n (2 * r)
  else j

private lemma cyclicFlipCol_lt {n r j : ℕ} (hr : r < n) (hj : j < n) :
    cyclicFlipCol n r j < n := by
  dsimp only [cyclicFlipCol, cyclicModWrap]
  split_ifs <;> omega

private lemma cyclicSubVal_lt {n i j : ℕ} (hi : i < n) (hj : j < n) :
    cyclicSubVal n i j < n := by
  dsimp only [cyclicSubVal]
  split_ifs <;> omega

private lemma cyclicFlipCol_involutive {n r j : ℕ} (hn : 2 ≤ n) (_hr : r < n) (hj : j < n) :
    cyclicFlipCol n r (cyclicFlipCol n r j) = j := by
  dsimp only [cyclicFlipCol, cyclicModWrap]
  split_ifs <;> omega

private lemma cyclicSubVal_injective {n i a b : ℕ} (hi : i < n) (ha : a < n) (hb : b < n)
    (h : cyclicSubVal n i a = cyclicSubVal n i b) : a = b := by
  dsimp only [cyclicSubVal] at h
  split_ifs at h <;> omega

private lemma cyclicFlipEntry_rel (n i r j : ℕ) (hi : i < n) (hr : r < n) (hj : j < n) :
    let z := cyclicSubVal n i (cyclicFlipCol n r j)
    (((j = 2 * r ∨ j + n = 2 * r) ∧
        ((z + i = 2 * r + 1 ∨ z + i = n + (2 * r + 1) ∨ z + i + n = 2 * r + 1))) ∨
      ((j = 2 * r + 1 ∨ j + n = 2 * r + 1) ∧
        ((z + i = 2 * r ∨ z + i = n + 2 * r ∨ z + i + n = 2 * r))) ∨
      (j ≠ 2 * r ∧ j + n ≠ 2 * r ∧ j ≠ 2 * r + 1 ∧ j + n ≠ 2 * r + 1 ∧
        (z + i = j ∨ z + i = n + j))) := by
  dsimp only [cyclicSubVal, cyclicFlipCol, cyclicModWrap]
  split_ifs <;> omega

private lemma cyclicPlainEntry_rel (n i j : ℕ) :
    let z := cyclicSubVal n i j
    (i ≤ j ∧ z = j - i) ∨ (j < i ∧ z = n + j - i) := by
  dsimp only [cyclicSubVal]
  split_ifs <;> omega

end Helpers

/-! ### Bounds for `K_n - P_k` (`5 ≤ k ≤ n`) and `K_8 - P_6` benchmark -/

section CompleteGraphMinusPath

/-- Explicit `n × n` derangement representation array for `K_n - P_k` (`5 ≤ k ≤ n`), obtained from
the cyclic Latin square `(i, j) ↦ (j - i) mod n` by applying `k - 2` adjacent-column flip swaps on
rows `1, …, k - 2`. -/
def pathFlipMatrix (n k : ℕ) (i j : Fin n) : Fin n :=
  ⟨cyclicSubVal n i.1
    (if 1 ≤ i.1 ∧ i.1 ≤ k - 2 then cyclicFlipCol n (i.1 - 1) j.1 else j.1), by
    apply cyclicSubVal_lt i.2
    split_ifs with hi
    · exact cyclicFlipCol_lt (by have := i.2; omega) j.2
    · exact j.2⟩

/-- Unfolding equation for `pathFlipMatrix`. -/
theorem pathFlipMatrix_def (n k : ℕ) (i j : Fin n) :
    (pathFlipMatrix n k i j).1 =
      cyclicSubVal n i.1
        (if 1 ≤ i.1 ∧ i.1 ≤ k - 2 then cyclicFlipCol n (i.1 - 1) j.1 else j.1) :=
  rfl

private lemma pathFlipMatrix_rel {n k : ℕ} (i j : Fin n) :
    let z := (pathFlipMatrix n k i j).1
    (1 ≤ i.1 ∧ i.1 ≤ k - 2 ∧
      (((j.1 = 2 * (i.1 - 1) ∨ j.1 + n = 2 * (i.1 - 1)) ∧
          (z + i.1 = 2 * i.1 - 1 ∨ z + i.1 = n + (2 * i.1 - 1) ∨
            z + i.1 + n = 2 * i.1 - 1)) ∨
        ((j.1 = 2 * i.1 - 1 ∨ j.1 + n = 2 * i.1 - 1) ∧
          (z + i.1 = 2 * (i.1 - 1) ∨ z + i.1 = n + 2 * (i.1 - 1) ∨
            z + i.1 + n = 2 * (i.1 - 1))) ∨
        (j.1 ≠ 2 * (i.1 - 1) ∧ j.1 + n ≠ 2 * (i.1 - 1) ∧
          j.1 ≠ 2 * i.1 - 1 ∧ j.1 + n ≠ 2 * i.1 - 1 ∧ (z + i.1 = j.1 ∨ z + i.1 = n + j.1)))) ∨
    (¬ (1 ≤ i.1 ∧ i.1 ≤ k - 2) ∧
      ((i.1 ≤ j.1 ∧ z = j.1 - i.1) ∨ (j.1 < i.1 ∧ z = n + j.1 - i.1))) := by
  by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ k - 2
  · left
    have hrel := cyclicFlipEntry_rel n i.1 (i.1 - 1) j.1 i.2 (by have := i.2; omega) j.2
    have hz : (pathFlipMatrix n k i j).1 = cyclicSubVal n i.1 (cyclicFlipCol n (i.1 - 1) j.1) := by
      simp [pathFlipMatrix_def, hi]
    dsimp only at hrel
    rw [← hz] at hrel
    omega
  · right
    have hrel := cyclicPlainEntry_rel n i.1 j.1
    have hz : (pathFlipMatrix n k i j).1 = cyclicSubVal n i.1 j.1 := by
      simp [pathFlipMatrix_def, hi]
    dsimp only at hrel
    rw [← hz] at hrel
    exact ⟨hi, hrel⟩

/-- For `5 ≤ k ≤ n`, `pathFlipMatrix n k` is a derangement `n`-representation array for
`completeGraphMinus n (SimpleGraph.pathGraph k)`. -/
theorem isDerangementMatrix_pathFlipMatrix {n k : ℕ} (hk : 5 ≤ k) (hkn : k ≤ n) :
    IsDerangementMatrix (completeGraphMinus n (SimpleGraph.pathGraph k)) (pathFlipMatrix n k) := by
  have hadj : ∀ u w : Fin n,
      (completeGraphMinus n (SimpleGraph.pathGraph k)).Adj u w ↔
        ∀ j : Fin n, pathFlipMatrix n k u j ≠ pathFlipMatrix n k w j := by
    intro u w
    rw [completeGraphMinus_adj]
    have hadj_iff : (u ≠ w ∧ ∀ (hu : u.1 < k) (hw : w.1 < k),
        ¬ (SimpleGraph.pathGraph k).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩) ↔
        u.1 ≠ w.1 ∧ ¬ (u.1 < k ∧ w.1 < k ∧ (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1)) := by
      refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (Fin.ext hv), fun ⟨hu, hw, hp⟩ ↦ ?_⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (congrArg Fin.val hv), fun hu hw hp ↦ ?_⟩⟩
      · exact h hu hw ((@SimpleGraph.pathGraph_adj k ⟨u.1, hu⟩ ⟨w.1, hw⟩).mpr hp)
      · exact h ⟨hu, hw, (@SimpleGraph.pathGraph_adj k ⟨u.1, hu⟩ ⟨w.1, hw⟩).mp hp⟩
    rw [hadj_iff]
    have hu := u.2; have hw := w.2
    constructor
    · rintro ⟨hne, hnot⟩ j hEq
      have hv := congrArg Fin.val hEq
      have hj := j.2
      have hru := pathFlipMatrix_rel (k := k) u j
      have hrw := pathFlipMatrix_rel (k := k) w j
      dsimp only at hru hrw
      omega
    · intro hall
      by_contra hbad
      by_cases heq : u.1 = w.1
      · exact hall ⟨0, by omega⟩ (congrArg (fun x ↦ pathFlipMatrix n k x ⟨0, by omega⟩)
          (Fin.ext heq))
      · have hp : u.1 < k ∧ w.1 < k ∧ (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1) := by tauto
        have hstep : ∀ {a b : Fin n}, a.1 + 1 = b.1 → a.1 < k → b.1 < k →
            ∃ j : Fin n, pathFlipMatrix n k a j = pathFlipMatrix n k b j := by
          intro a b hab hak hbk
          by_cases ha0 : a.1 = 0
          · let j0 : Fin n := ⟨0, by omega⟩
            refine ⟨j0, Fin.ext ?_⟩
            have hra := pathFlipMatrix_rel (k := k) a j0
            have hrb := pathFlipMatrix_rel (k := k) b j0
            have hj0 : j0.1 = 0 := rfl
            dsimp only at hra hrb; omega
          · let jw : Fin n := ⟨cyclicModWrap n (2 * a.1 - 1),
              by dsimp [cyclicModWrap]; split_ifs <;> omega⟩
            refine ⟨jw, Fin.ext ?_⟩
            have hra := pathFlipMatrix_rel (k := k) a jw
            have hrb := pathFlipMatrix_rel (k := k) b jw
            have hjw : jw.1 = if 2 * a.1 - 1 < n then 2 * a.1 - 1 else 2 * a.1 - 1 - n := rfl
            dsimp only at hra hrb; split_ifs at hjw <;> omega
        rcases hp with ⟨huk, hwk, huw | hwu⟩
        · obtain ⟨j, hj⟩ := hstep huw huk hwk; exact hall j hj
        · obtain ⟨j, hj⟩ := hstep hwu hwk huk; exact hall j hj.symm
  rw [isDerangementMatrix_iff]
  refine ⟨fun i j₁ j₂ hEq ↦ ?_, fun u w hEq ↦ ?_, hadj⟩
  · have hc : (if 1 ≤ i.1 ∧ i.1 ≤ k - 2 then cyclicFlipCol n (i.1 - 1) j₁.1 else j₁.1) =
        (if 1 ≤ i.1 ∧ i.1 ≤ k - 2 then cyclicFlipCol n (i.1 - 1) j₂.1 else j₂.1) := by
      refine cyclicSubVal_injective i.2 ?_ ?_ (congrArg Fin.val hEq)
      · split_ifs; exacts [cyclicFlipCol_lt (by have := i.2; omega) j₁.2, j₁.2]
      · split_ifs; exacts [cyclicFlipCol_lt (by have := i.2; omega) j₂.2, j₂.2]
    apply Fin.ext
    split_ifs at hc with hi
    · have h1 := cyclicFlipCol_involutive (by omega) (by have := i.2; omega : i.1 - 1 < n) j₁.2
      have h2 := cyclicFlipCol_involutive (by omega) (by have := i.2; omega : i.1 - 1 < n) j₂.2
      rw [← h1, ← h2, hc]
    · exact hc
  · by_contra hne
    have hnot_adj : ¬ (completeGraphMinus n (SimpleGraph.pathGraph k)).Adj u w := fun ha ↦
      (hadj u w).mp ha ⟨0, by omega⟩ (congr_fun hEq ⟨0, by omega⟩)
    rw [completeGraphMinus_adj] at hnot_adj
    push Not at hnot_adj
    obtain ⟨huk, hwk, hp⟩ := hnot_adj hne
    have hstep : ∀ {a b : Fin n}, a.1 + 1 = b.1 → a.1 < k → b.1 < k →
        pathFlipMatrix n k a = pathFlipMatrix n k b → False := by
      intro a b hab hak hbk habEq
      by_cases ha0 : a.1 = 0
      · let j2 : Fin n := ⟨2, by omega⟩
        have h2 := congrArg Fin.val (congr_fun habEq j2)
        have hra := pathFlipMatrix_rel (k := k) a j2
        have hrb := pathFlipMatrix_rel (k := k) b j2
        have hj2 : j2.1 = 2 := rfl
        dsimp only at hra hrb; omega
      · let jd : Fin n := ⟨cyclicModWrap n (2 * a.1 - 2),
          by dsimp [cyclicModWrap]; split_ifs <;> omega⟩
        have hd := congrArg Fin.val (congr_fun habEq jd)
        have hra := pathFlipMatrix_rel (k := k) a jd
        have hrb := pathFlipMatrix_rel (k := k) b jd
        have hjd : jd.1 = if 2 * a.1 - 2 < n then 2 * a.1 - 2 else 2 * a.1 - 2 - n := rfl
        dsimp only at hra hrb; split_ifs at hjd <;> omega
    rcases (@SimpleGraph.pathGraph_adj k ⟨u.1, huk⟩ ⟨w.1, hwk⟩).mp hp with huw | hwu
    · exact hstep huw huk hwk hEq
    · exact hstep hwu hwk huk hEq.symm

/-- Upper bound `\mathrm{drn}(K_n - P_k) ≤ n` for `5 ≤ k ≤ n`. -/
theorem derangementRepNum_completeGraphMinus_pathGraph_le {n k : ℕ} (hk : 5 ≤ k) (hkn : k ≤ n) :
    derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph k)) ≤ n :=
  derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementMatrix_pathFlipMatrix hk hkn).isDerangementRepresentable

/-- Lower bound `n - (k + 1) / 2 + 1 ≤ \mathrm{drn}(K_n - P_k)` for `5 ≤ k ≤ n`. -/
theorem le_derangementRepNum_completeGraphMinus_pathGraph {n k : ℕ} (hk : 5 ≤ k) (hkn : k ≤ n) :
    n - (k + 1) / 2 + 1 ≤ derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph k)) := by
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have ht : 3 ≤ t := by omega
    let p : ℕ := n - t + 1
    have hp4 : 4 ≤ p := by omega
    let fVal (i : ℕ) : ℕ :=
      if i = 0 then 2 * t - 2
      else if i = 1 then 2 * t - 1
      else if i < t + 1 then 2 * (i - 2)
      else i + t - 1
    let f (i : Fin p) : Fin n := ⟨fVal i.1, by have := i.2; dsimp [fVal]; split_ifs <;> omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : fVal i₁.1 = fVal i₂.1 := congrArg Fin.val h
      have hi₁ := i₁.2; have hi₂ := i₂.2
      dsimp only [fVal] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    let emb : completeGraphMinus p (⊤ : SimpleGraph (Fin 2)) ↪g
        completeGraphMinus n (SimpleGraph.pathGraph (2 * t)) :=
      { toEmbedding := ⟨f, hf_inj⟩
        map_rel_iff' := fun {i₁ i₂} ↦ by
          simp only [completeGraphMinus_adj, SimpleGraph.top_adj, SimpleGraph.pathGraph_adj,
            Function.Embedding.coeFn_mk]
          have hi₁ := i₁.2; have hi₂ := i₂.2
          constructor
          · rintro ⟨hne, h⟩
            have hne' : i₁ ≠ i₂ := fun heq ↦ hne (congrArg f heq)
            have hne_val : i₁.1 ≠ i₂.1 := fun hv ↦ hne' (Fin.ext hv)
            refine ⟨hne', fun h1 h2 _ ↦ ?_⟩
            have hu : fVal i₁.1 < 2 * t := by dsimp [fVal]; split_ifs <;> omega
            have hw : fVal i₂.1 < 2 * t := by dsimp [fVal]; split_ifs <;> omega
            refine h hu hw ?_
            change fVal i₁.1 + 1 = fVal i₂.1 ∨ fVal i₂.1 + 1 = fVal i₁.1
            dsimp only [fVal]; split_ifs <;> omega
          · rintro ⟨hne, h⟩
            have hne_val : i₁.1 ≠ i₂.1 := fun hv ↦ hne (Fin.ext hv)
            refine ⟨hf_inj.ne hne, fun h1 h2 hp ↦ ?_⟩
            by_cases hb : i₁.1 < 2 ∧ i₂.1 < 2
            · exact h hb.1 hb.2 (Fin.ne_of_val_ne hne_val)
            · change fVal i₁.1 < 2 * t at h1
              change fVal i₂.1 < 2 * t at h2
              change fVal i₁.1 + 1 = fVal i₂.1 ∨ fVal i₂.1 + 1 = fVal i₁.1 at hp
              dsimp only [fVal] at h1 h2 hp
              split_ifs at h1 h2 hp <;> omega }
    have hle := derangementRepNum_le_of_embedding emb
    rw [derangementRepNum_completeGraphMinus_top_two hp4] at hle
    have hp_eq : n - (2 * t + 1) / 2 + 1 = p := by omega
    rwa [hp_eq]
  · have ht : 2 ≤ t := by omega
    let p : ℕ := n - t
    let fVal (i : ℕ) : ℕ := if i < t + 1 then 2 * i else i + t
    let f (i : Fin p) : Fin n := ⟨fVal i.1, by have := i.2; dsimp [fVal]; split_ifs <;> omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : fVal i₁.1 = fVal i₂.1 := congrArg Fin.val h
      have hi₁ := i₁.2; have hi₂ := i₂.2
      dsimp only [fVal] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    let emb : (⊤ : SimpleGraph (Fin p)) ↪g
        completeGraphMinus n (SimpleGraph.pathGraph (2 * t + 1)) :=
      { toEmbedding := ⟨f, hf_inj⟩
        map_rel_iff' := fun {i₁ i₂} ↦ by
          simp only [completeGraphMinus_adj, SimpleGraph.top_adj, SimpleGraph.pathGraph_adj,
            Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨hne, _⟩ iEq ↦ hne (congrArg f iEq),
            fun hne ↦ ⟨hf_inj.ne hne, fun h1 h2 hp ↦ ?_⟩⟩
          change fVal i₁.1 < 2 * t + 1 at h1
          change fVal i₂.1 < 2 * t + 1 at h2
          change fVal i₁.1 + 1 = fVal i₂.1 ∨ fVal i₂.1 + 1 = fVal i₁.1 at hp
          dsimp only [fVal] at h1 h2 hp
          split_ifs at h1 h2 hp <;> omega }
    have hle := derangementRepNum_le_of_embedding emb
    rw [derangementRepNum_top, Nat.card_fin] at hle
    have hp_eq : n - (2 * t + 1 + 1) / 2 + 1 = p := by omega
    rwa [hp_eq]

/-- Sharp lower and upper bounds on the derangement representation number of `K_n - P_k` for
`5 ≤ k ≤ n`: `n - (k + 1) / 2 + 1 ≤ \mathrm{drn}(K_n - P_k) ≤ n`. -/
theorem le_and_le_derangementRepNum_completeGraphMinus_pathGraph {n k : ℕ}
    (hk : 5 ≤ k) (hkn : k ≤ n) :
    n - (k + 1) / 2 + 1 ≤ derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph k)) ∧
      derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph k)) ≤ n :=
  ⟨le_derangementRepNum_completeGraphMinus_pathGraph hk hkn,
    derangementRepNum_completeGraphMinus_pathGraph_le hk hkn⟩

/-- Explicit `8 × 8` derangement representation array for `K_8 - P_6` (0-indexed). -/
def exampleK8MinusP6Matrix : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 7, 1, 2, 3, 4, 5, 6],
    ![6, 7, 1, 0, 2, 3, 4, 5],
    ![5, 6, 7, 0, 2, 1, 3, 4],
    ![4, 5, 6, 7, 0, 1, 3, 2],
    ![3, 4, 5, 6, 7, 0, 1, 2],
    ![2, 3, 4, 5, 6, 7, 0, 1],
    ![1, 2, 3, 4, 5, 6, 7, 0]]

/-- `exampleK8MinusP6Matrix` is a valid derangement representation array for `K_8 - P_6`. -/
theorem isDerangementMatrix_exampleK8MinusP6Matrix :
    IsDerangementMatrix (completeGraphMinus 8 (SimpleGraph.pathGraph 6))
      exampleK8MinusP6Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

end CompleteGraphMinusPath

/-! ### Bounds for `K_n - C_k` (`4 ≤ k ≤ n`) -/

section CompleteGraphMinusCycle

/-- Explicit `n × n` derangement representation array for `K_n - C_n` (`4 ≤ n`), obtained by
applying cyclic adjacent-column flip swaps across all `n` rows of the cyclic Latin square. -/
def cycleFlipMatrix (n : ℕ) (i j : Fin n) : Fin n :=
  ⟨cyclicSubVal n i.1 (cyclicFlipCol n (if i.1 = 0 then n - 1 else i.1 - 1) j.1), by
    exact cyclicSubVal_lt i.2 (cyclicFlipCol_lt (by have := i.2; split_ifs <;> omega) j.2)⟩

/-- Unfolding equation for `cycleFlipMatrix`. -/
theorem cycleFlipMatrix_def (n : ℕ) (i j : Fin n) :
    (cycleFlipMatrix n i j).1 =
      cyclicSubVal n i.1 (cyclicFlipCol n (if i.1 = 0 then n - 1 else i.1 - 1) j.1) :=
  rfl

private lemma cycleFlipMatrix_rel {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    let z := (cycleFlipMatrix n i j).1
    let r := if i.1 = 0 then n - 1 else i.1 - 1
    (i.1 = 0 ∧ r = n - 1 ∨ 1 ≤ i.1 ∧ r = i.1 - 1) ∧
      (((j.1 = 2 * r ∨ j.1 + n = 2 * r) ∧
          (z + i.1 = 2 * r + 1 ∨ z + i.1 = n + (2 * r + 1) ∨ z + i.1 + n = 2 * r + 1)) ∨
        ((j.1 = 2 * r + 1 ∨ j.1 + n = 2 * r + 1) ∧
          (z + i.1 = 2 * r ∨ z + i.1 = n + 2 * r ∨ z + i.1 + n = 2 * r)) ∨
        (j.1 ≠ 2 * r ∧ j.1 + n ≠ 2 * r ∧ j.1 ≠ 2 * r + 1 ∧ j.1 + n ≠ 2 * r + 1 ∧
          (z + i.1 = j.1 ∨ z + i.1 = n + j.1))) := by
  let r := if i.1 = 0 then n - 1 else i.1 - 1
  have hr_lt : r < n := by have := i.2; dsimp [r]; split_ifs <;> omega
  have hr_def : i.1 = 0 ∧ r = n - 1 ∨ 1 ≤ i.1 ∧ r = i.1 - 1 := by
    dsimp [r]; split_ifs <;> omega
  exact ⟨hr_def, cyclicFlipEntry_rel n i.1 r j.1 i.2 hr_lt j.2⟩

private lemma cycleFlipStep_ne {n a b : ℕ} (hn : 4 ≤ n) (ha : a < n) (hb : b < n)
    (hab : a + 1 = b ∨ (a = n - 1 ∧ b = 0)) :
    ∃ j < n,
      cyclicSubVal n a (cyclicFlipCol n (if a = 0 then n - 1 else a - 1) j) ≠
        cyclicSubVal n b (cyclicFlipCol n (if b = 0 then n - 1 else b - 1) j) := by
  rcases hab with hab | ⟨ha1, hb0⟩
  · by_cases ha0 : a = 0
    · refine ⟨2, by omega, ?_⟩
      subst ha0
      obtain rfl : b = 1 := by omega
      have hrhs : cyclicSubVal n 1 (cyclicFlipCol n (if 1 = 0 then n - 1 else 1 - 1) 2) = 1 := by
        have h0 : 0 < n := by omega
        have h1 : 1 < n := by omega
        simp [cyclicSubVal, cyclicFlipCol, cyclicModWrap, h0, h1]
      have hlhs : 2 ≤ cyclicSubVal n 0 (cyclicFlipCol n (if 0 = 0 then n - 1 else 0 - 1) 2) := by
        simp only [↓reduceIte]
        dsimp only [cyclicSubVal, cyclicFlipCol, cyclicModWrap]
        split_ifs <;> omega
      omega
    · refine ⟨cyclicModWrap n (2 * a - 2), by dsimp [cyclicModWrap]; split_ifs <;> omega, ?_⟩
      have ha_r : (if a = 0 then n - 1 else a - 1) = a - 1 := by simp [ha0]
      have hb_r : (if b = 0 then n - 1 else b - 1) = a := by split_ifs <;> omega
      rw [ha_r, hb_r]
      have hlhs : cyclicSubVal n a (cyclicFlipCol n (a - 1) (cyclicModWrap n (2 * a - 2))) =
          a - 1 := by
        dsimp only [cyclicSubVal, cyclicFlipCol, cyclicModWrap]; split_ifs <;> omega
      have hrhs : cyclicSubVal n b (cyclicFlipCol n a (cyclicModWrap n (2 * a - 2))) ≠ a - 1 := by
        have hcol : cyclicFlipCol n a (cyclicModWrap n (2 * a - 2)) =
            cyclicModWrap n (2 * a - 2) := by
          dsimp only [cyclicFlipCol, cyclicModWrap]; split_ifs <;> omega
        rw [hcol]
        dsimp only [cyclicSubVal, cyclicModWrap]; split_ifs <;> omega
      exact fun h ↦ hrhs (h.symm.trans hlhs)
  · refine ⟨0, by omega, ?_⟩
    subst ha1; subst hb0
    have hrhs : cyclicSubVal n 0 (cyclicFlipCol n (if 0 = 0 then n - 1 else 0 - 1) 0) = 0 := by
      simp only [↓reduceIte]
      dsimp only [cyclicSubVal, cyclicFlipCol, cyclicModWrap]
      split_ifs <;> omega
    have hlhs : 1 ≤ cyclicSubVal n (n - 1)
        (cyclicFlipCol n (if n - 1 = 0 then n - 1 else n - 1 - 1) 0) := by
      have hn1 : n - 1 ≠ 0 := by omega
      simp only [hn1, ↓reduceIte]
      dsimp only [cyclicSubVal, cyclicFlipCol, cyclicModWrap]
      split_ifs <;> omega
    omega

/-- For `4 ≤ n`, `cycleFlipMatrix n` is a derangement `n`-representation array for
`completeGraphMinus n (SimpleGraph.cycleGraph n)`. -/
theorem isDerangementMatrix_cycleFlipMatrix {n : ℕ} (hn : 4 ≤ n) :
    IsDerangementMatrix (completeGraphMinus n (SimpleGraph.cycleGraph n)) (cycleFlipMatrix n) := by
  have hadj : ∀ u w : Fin n,
      (completeGraphMinus n (SimpleGraph.cycleGraph n)).Adj u w ↔
        ∀ j : Fin n, cycleFlipMatrix n u j ≠ cycleFlipMatrix n w j := by
    intro u w
    rw [completeGraphMinus_adj]
    have hadj_iff : (u ≠ w ∧ ∀ (hu : u.1 < n) (hw : w.1 < n),
        ¬ (SimpleGraph.cycleGraph n).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩) ↔
        u.1 ≠ w.1 ∧ ¬ (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
          (u.1 = 0 ∧ w.1 = n - 1) ∨ (w.1 = 0 ∧ u.1 = n - 1)) := by
      refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (Fin.ext hv), fun hc ↦ ?_⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (congrArg Fin.val hv), fun hu hw hc ↦ ?_⟩⟩
      · exact h u.2 w.2 ((cycleGraph_adj_val_iff (by omega)).mpr hc)
      · exact h ((cycleGraph_adj_val_iff (by omega)).mp hc)
    rw [hadj_iff]
    have hu := u.2; have hw := w.2
    constructor
    · rintro ⟨hne, hnot⟩ j hEq
      have hv := congrArg Fin.val hEq
      have hj := j.2
      have hru := cycleFlipMatrix_rel hn u j
      have hrw := cycleFlipMatrix_rel hn w j
      dsimp only at hru hrw
      omega
    · intro hall
      by_contra hbad
      by_cases heq : u.1 = w.1
      · exact hall ⟨0, by omega⟩ (congrArg (fun x ↦ cycleFlipMatrix n x ⟨0, by omega⟩)
          (Fin.ext heq))
      · have hc : u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
            (u.1 = 0 ∧ w.1 = n - 1) ∨ (w.1 = 0 ∧ u.1 = n - 1) := by tauto
        have hstep : ∀ {a b : Fin n}, (a.1 + 1 = b.1 ∨ (a.1 = n - 1 ∧ b.1 = 0)) →
            ∃ j : Fin n, cycleFlipMatrix n a j = cycleFlipMatrix n b j := by
          intro a b hab
          have ha := a.2; have hb := b.2
          rcases hab with hab | ⟨ha1, hb0⟩
          · by_cases ha0 : a.1 = 0
            · let j0 : Fin n := ⟨0, by omega⟩
              refine ⟨j0, Fin.ext ?_⟩
              have hra := cycleFlipMatrix_rel hn a j0
              have hrb := cycleFlipMatrix_rel hn b j0
              have hj0 : j0.1 = 0 := rfl
              dsimp only at hra hrb; omega
            · let jw : Fin n := ⟨cyclicModWrap n (2 * a.1 - 1),
                by dsimp [cyclicModWrap]; split_ifs <;> omega⟩
              refine ⟨jw, Fin.ext ?_⟩
              have hra := cycleFlipMatrix_rel hn a jw
              have hrb := cycleFlipMatrix_rel hn b jw
              have hjw : jw.1 = if 2 * a.1 - 1 < n then 2 * a.1 - 1 else 2 * a.1 - 1 - n := rfl
              dsimp only at hra hrb; split_ifs at hjw <;> omega
          · let jn3 : Fin n := ⟨n - 3, by omega⟩
            refine ⟨jn3, Fin.ext ?_⟩
            have hra := cycleFlipMatrix_rel hn a jn3
            have hrb := cycleFlipMatrix_rel hn b jn3
            have hjn3 : jn3.1 = n - 3 := rfl
            dsimp only at hra hrb; omega
        rcases hc with hc | hc | ⟨hu0, hw1⟩ | ⟨hw0, hu1⟩
        · obtain ⟨j, hj⟩ := hstep (a := u) (b := w) (Or.inl hc); exact hall j hj
        · obtain ⟨j, hj⟩ := hstep (a := w) (b := u) (Or.inl hc); exact hall j hj.symm
        · obtain ⟨j, hj⟩ := hstep (a := w) (b := u) (Or.inr ⟨hw1, hu0⟩); exact hall j hj.symm
        · obtain ⟨j, hj⟩ := hstep (a := u) (b := w) (Or.inr ⟨hu1, hw0⟩); exact hall j hj
  rw [isDerangementMatrix_iff]
  refine ⟨fun i j₁ j₂ hEq ↦ ?_, fun u w hEq ↦ ?_, hadj⟩
  · have hr : (if i.1 = 0 then n - 1 else i.1 - 1) < n := by have := i.2; split_ifs <;> omega
    have hc : cyclicFlipCol n (if i.1 = 0 then n - 1 else i.1 - 1) j₁.1 =
        cyclicFlipCol n (if i.1 = 0 then n - 1 else i.1 - 1) j₂.1 :=
      cyclicSubVal_injective i.2 (cyclicFlipCol_lt hr j₁.2) (cyclicFlipCol_lt hr j₂.2)
        (congrArg Fin.val hEq)
    apply Fin.ext
    have h1 := cyclicFlipCol_involutive (by omega) hr j₁.2
    have h2 := cyclicFlipCol_involutive (by omega) hr j₂.2
    rw [← h1, ← h2, hc]
  · by_contra hne
    have hnot_adj : ¬ (completeGraphMinus n (SimpleGraph.cycleGraph n)).Adj u w := fun ha ↦
      (hadj u w).mp ha ⟨0, by omega⟩ (congr_fun hEq ⟨0, by omega⟩)
    rw [completeGraphMinus_adj] at hnot_adj
    push Not at hnot_adj
    obtain ⟨_, _, hc⟩ := hnot_adj hne
    have hstep : ∀ {a b : Fin n}, (a.1 + 1 = b.1 ∨ (a.1 = n - 1 ∧ b.1 = 0)) →
        cycleFlipMatrix n a = cycleFlipMatrix n b → False := by
      intro a b hab habEq
      obtain ⟨j, hj, hne_j⟩ := cycleFlipStep_ne hn a.2 b.2 hab
      exact hne_j (congrArg Fin.val (congr_fun habEq ⟨j, hj⟩))
    rcases (cycleGraph_adj_val_iff (by omega)).mp hc with hc | hc | ⟨hu0, hw1⟩ | ⟨hw0, hu1⟩
    · exact hstep (Or.inl hc) hEq
    · exact hstep (Or.inl hc) hEq.symm
    · exact hstep (Or.inr ⟨hw1, hu0⟩) hEq.symm
    · exact hstep (Or.inr ⟨hu1, hw0⟩) hEq

private def blockCycleRectVal (n t sr r j : ℕ) : ℕ :=
  if j < t then cyclicModWrap t (sr + j)
  else t + cyclicModWrap (n - t) (r + (j - t))

private def blockCycleRect {n t : ℕ} (_ht : 1 ≤ t) (_hnt : 2 * t ≤ n) (s : Fin t → Fin t)
    (r : Fin t) (j : Fin n) : Fin n :=
  ⟨blockCycleRectVal n t (s r).1 r.1 j.1, by
    have hr := r.2; have hsr := (s r).2; have hj := j.2
    dsimp only [blockCycleRectVal, cyclicModWrap]
    split_ifs <;> omega⟩

private lemma isLatinRectangle_blockCycleRect {n t : ℕ} (ht : 1 ≤ t) (hnt : 2 * t ≤ n)
    {s : Fin t → Fin t} (hs : Function.Injective s) :
    IsLatinRectangle (blockCycleRect ht hnt s) := by
  rw [isLatinRectangle_iff]
  refine ⟨fun r j₁ j₂ hEq ↦ ?_, fun j r₁ r₂ hEq ↦ ?_⟩
  · have hv : blockCycleRectVal n t (s r).1 r.1 j₁.1 = blockCycleRectVal n t (s r).1 r.1 j₂.1 :=
      congrArg Fin.val hEq
    have hr := r.2; have hsr := (s r).2; have hj₁ := j₁.2; have hj₂ := j₂.2
    dsimp only [blockCycleRectVal, cyclicModWrap] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  · have hv : blockCycleRectVal n t (s r₁).1 r₁.1 j.1 = blockCycleRectVal n t (s r₂).1 r₂.1 j.1 :=
      congrArg Fin.val hEq
    have hr₁ := r₁.2; have hr₂ := r₂.2
    have hsr₁ := (s r₁).2; have hsr₂ := (s r₂).2; have hj := j.2
    dsimp only [blockCycleRectVal, cyclicModWrap] at hv
    by_cases hjt : j.1 < t
    · simp only [hjt, ↓reduceIte] at hv
      exact hs (Fin.ext (by split_ifs at hv <;> omega))
    · simp only [hjt, ↓reduceIte] at hv
      exact Fin.ext (by split_ifs at hv <;> omega)

private def evenCycleSrcVal (t j v : ℕ) : ℕ :=
  if v < 2 * t then
    if j < t then v / 2
    else if v % 2 = 0 then (if v / 2 = 0 then t - 1 else v / 2 - 1)
    else v / 2
  else v - t

private lemma evenCycleSrcVal_lt {n t j v : ℕ} (ht : 2 ≤ t) (hnt : 2 * t < n) (hv : v < n) :
    evenCycleSrcVal t j v < n := by
  dsimp only [evenCycleSrcVal]
  split_ifs <;> omega

private lemma isDerangementRepresentable_completeGraphMinus_evenCycle_of_lt {n t : ℕ}
    (ht : 2 ≤ t) (hnt : 2 * t < n) :
    IsDerangementRepresentable (completeGraphMinus n (SimpleGraph.cycleGraph (2 * t))) n := by
  have hrect := isLatinRectangle_blockCycleRect (by omega : 1 ≤ t) (by omega : 2 * t ≤ n)
    (Function.injective_id (α := Fin t))
  let emb : Fin t ↪ Fin n := Fin.castLEEmb (by omega : t ≤ n)
  obtain ⟨L, hL⟩ := hrect.exists_latinSquare_comp_embedding emb
  have hL_lt : ∀ (r : Fin t) (j : Fin n), j.1 < t → (L (emb r) j).1 < t := fun r j hj ↦ by
    rw [hL]; change blockCycleRectVal n t r.1 r.1 j.1 < t
    dsimp only [blockCycleRectVal, cyclicModWrap]; have := r.2; split_ifs <;> omega
  have hL_ge : ∀ (r : Fin t) (j : Fin n), ¬ j.1 < t → t ≤ (L (emb r) j).1 := fun r j hj ↦ by
    rw [hL]; change t ≤ blockCycleRectVal n t r.1 r.1 j.1
    dsimp only [blockCycleRectVal]; split_ifs; omega
  let rowSrc (j v : Fin n) : Fin n := ⟨evenCycleSrcVal t j.1 v.1, evenCycleSrcVal_lt ht hnt v.2⟩
  let M : Fin n → Fin n → Fin n := fun v j ↦ L (rowSrc j v) j
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro v j₁ j₂ hEq
    by_cases hv : v.1 < 2 * t
    · let r₁ : Fin t := ⟨v.1 / 2, by omega⟩
      let r₂ : Fin t :=
        ⟨if v.1 % 2 = 0 then (if v.1 / 2 = 0 then t - 1 else v.1 / 2 - 1) else v.1 / 2,
          by split_ifs <;> omega⟩
      have hsrc : ∀ j : Fin n, rowSrc j v = if j.1 < t then emb r₁ else emb r₂ := fun j ↦ by
        apply Fin.ext
        have hjv : (if j.1 < t then emb r₁ else emb r₂).1 =
            if j.1 < t then r₁.1 else r₂.1 := by split_ifs <;> rfl
        rw [hjv]
        dsimp only [rowSrc, evenCycleSrcVal, r₁, r₂]
        split_ifs <;> omega
      dsimp only [M] at hEq
      rw [hsrc j₁, hsrc j₂] at hEq
      by_cases hj₁ : j₁.1 < t <;> by_cases hj₂ : j₂.1 < t
      · simp only [hj₁, hj₂, ↓reduceIte] at hEq; exact (L.row_bijective _).injective hEq
      · simp only [hj₁, hj₂, ↓reduceIte] at hEq
        exact absurd (congrArg Fin.val hEq)
          (by have := hL_lt r₁ j₁ hj₁; have := hL_ge r₂ j₂ hj₂; omega)
      · simp only [hj₁, hj₂, ↓reduceIte] at hEq
        exact absurd (congrArg Fin.val hEq)
          (by have := hL_ge r₂ j₁ hj₁; have := hL_lt r₁ j₂ hj₂; omega)
      · simp only [hj₁, hj₂, ↓reduceIte] at hEq; exact (L.row_bijective _).injective hEq
    · have hsame : ∀ j : Fin n, rowSrc j v = ⟨v.1 - t, by have := v.2; omega⟩ := fun j ↦ by
        apply Fin.ext; simp [rowSrc, evenCycleSrcVal, hv]
      dsimp only [M] at hEq; rw [hsame j₁, hsame j₂] at hEq
      exact (L.row_bijective _).injective hEq
  · intro u w hEq
    have v0 : evenCycleSrcVal t 0 u.1 = evenCycleSrcVal t 0 w.1 :=
      congrArg Fin.val ((L.col_bijective ⟨0, by omega⟩).injective (congr_fun hEq ⟨0, by omega⟩))
    have vt : evenCycleSrcVal t t u.1 = evenCycleSrcVal t t w.1 :=
      congrArg Fin.val ((L.col_bijective ⟨t, by omega⟩).injective (congr_fun hEq ⟨t, by omega⟩))
    have hu := u.2; have hw := w.2
    dsimp only [evenCycleSrcVal] at v0 vt
    apply Fin.ext; split_ifs at v0 vt <;> omega
  · intro u w
    rw [completeGraphMinus_adj]
    have hadj_iff : (u ≠ w ∧ ∀ (hu : u.1 < 2 * t) (hw : w.1 < 2 * t),
        ¬ (SimpleGraph.cycleGraph (2 * t)).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩) ↔
        u.1 ≠ w.1 ∧ ¬ (u.1 < 2 * t ∧ w.1 < 2 * t ∧
          (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
            (u.1 = 0 ∧ w.1 = 2 * t - 1) ∨ (w.1 = 0 ∧ u.1 = 2 * t - 1))) := by
      refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (Fin.ext hv), fun ⟨hu, hw, hc⟩ ↦ ?_⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (congrArg Fin.val hv), fun hu hw hc ↦ ?_⟩⟩
      · exact h hu hw ((cycleGraph_adj_val_iff (by omega)).mpr hc)
      · exact h ⟨hu, hw, (cycleGraph_adj_val_iff (by omega)).mp hc⟩
    rw [hadj_iff]
    have hu := u.2; have hw := w.2
    constructor
    · rintro ⟨hne, hnot⟩ j hM
      have hsrc : evenCycleSrcVal t j.1 u.1 = evenCycleSrcVal t j.1 w.1 :=
        congrArg Fin.val ((L.col_bijective j).injective hM)
      have hj := j.2
      dsimp only [evenCycleSrcVal] at hsrc
      split_ifs at hsrc <;> omega
    · intro hall
      by_contra hbad
      by_cases heq : u.1 = w.1
      · exact hall ⟨0, by omega⟩ (congrArg (fun x ↦ M x ⟨0, by omega⟩) (Fin.ext heq))
      · have hc : u.1 < 2 * t ∧ w.1 < 2 * t ∧
            (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
              (u.1 = 0 ∧ w.1 = 2 * t - 1) ∨ (w.1 = 0 ∧ u.1 = 2 * t - 1)) := by tauto
        rcases hc with ⟨huk, hwk, hc⟩
        by_cases hdiv : u.1 / 2 = w.1 / 2
        · refine hall ⟨0, by omega⟩ (congrArg (fun x ↦ L x ⟨0, by omega⟩) (Fin.ext ?_))
          change evenCycleSrcVal t 0 u.1 = evenCycleSrcVal t 0 w.1
          dsimp only [evenCycleSrcVal]; split_ifs <;> omega
        · refine hall ⟨t, by omega⟩ (congrArg (fun x ↦ L x ⟨t, by omega⟩) (Fin.ext ?_))
          change evenCycleSrcVal t t u.1 = evenCycleSrcVal t t w.1
          dsimp only [evenCycleSrcVal]; split_ifs <;> omega

private def oddCycleSrcVal (t r₁ rₜ : ℕ) (g : ℕ → ℕ) (j v : ℕ) : ℕ :=
  if v = 0 then
    if j = 0 then t - 1
    else if j = 1 then r₁
    else if j = t then rₜ
    else 0
  else if v < 2 * t - 1 then
    if j < t then v / 2 else (v + 1) / 2
  else
    g (v - (2 * t - 1))

private lemma oddCycleSrcVal_rel (t r₁ rₜ : ℕ) (g : ℕ → ℕ) (j v : ℕ) :
    let z := oddCycleSrcVal t r₁ rₜ g j v
    (v = 0 ∧ ((j = 0 ∧ z = t - 1) ∨ (j = 1 ∧ z = r₁) ∨ (j ≠ 1 ∧ j = t ∧ z = rₜ) ∨
        (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ t ∧ z = 0))) ∨
      (1 ≤ v ∧ v < 2 * t - 1 ∧ ((j < t ∧ z = v / 2) ∨ (t ≤ j ∧ z = (v + 1) / 2))) ∨
      (2 * t - 1 ≤ v ∧ z = g (v - (2 * t - 1))) := by
  dsimp only [oddCycleSrcVal]
  split_ifs <;> omega

private lemma exists_goodCompletionMap {n t : ℕ} (ht : 3 ≤ t) (hnt : 2 * t ≤ n) (r₁ rₜ : Fin n) :
    ∃ g : ℕ → ℕ,
      (∀ m < n - 2 * t + 1, g m < n ∧ t ≤ g m ∧ g m ≠ r₁.1 ∧ g m ≠ rₜ.1) ∧
        ∀ a < n - 2 * t + 1, ∀ b < n - 2 * t + 1, g a = g b → a = b := by
  let goodSet : Finset (Fin n) :=
    (Finset.univ.filter fun x : Fin n ↦ t ≤ x.1).erase r₁ |>.erase rₜ
  have hgood_card : n - 2 * t + 1 ≤ goodSet.card := by
    have hfilt : (Finset.univ.filter fun x : Fin n ↦ t ≤ x.1).card = n - t := by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.filter fun x : Fin n ↦ x.1 < t) ∪
            (Finset.univ.filter fun x : Fin n ↦ t ≤ x.1) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin n ↦ x.1 < t)
          (Finset.univ.filter fun x : Fin n ↦ t ≤ x.1) :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2; omega
      have hlt_card : (Finset.univ.filter fun x : Fin n ↦ x.1 < t).card = t := by
        refine (Finset.card_bij (fun x _ ↦ x.1)
          (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_).trans (Finset.card_range t)
        have hm' : m < t := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      have hc := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
        hlt_card] at hc
      omega
    have he₁ := Finset.pred_card_le_card_erase
      (s := Finset.univ.filter fun x : Fin n ↦ t ≤ x.1) (a := r₁)
    have he₂ := Finset.pred_card_le_card_erase
      (s := (Finset.univ.filter fun x : Fin n ↦ t ≤ x.1).erase r₁) (a := rₜ)
    dsimp only [goodSet]
    omega
  have hcard_emb : Fintype.card (Fin (n - 2 * t + 1)) ≤ Fintype.card goodSet := by
    simpa [Fintype.card_fin, Fintype.card_coe] using hgood_card
  obtain ⟨gEmb⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
  refine ⟨fun m ↦ if hm : m < n - 2 * t + 1 then (gEmb ⟨m, hm⟩).1.1 else 0, ?_, ?_⟩
  · intro m hm
    simp only [hm, ↓reduceDIte]
    have hmem := (gEmb ⟨m, hm⟩).2
    refine ⟨(gEmb ⟨m, hm⟩).1.2,
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))).2,
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 (Fin.ext h),
      fun h ↦ (Finset.mem_erase.mp hmem).1 (Fin.ext h)⟩
  · intro a ha b hb hEq
    simp only [ha, hb, ↓reduceDIte] at hEq
    exact congrArg Fin.val (gEmb.injective (Subtype.ext (Fin.ext hEq)))

private lemma isDerangementRepresentable_completeGraphMinus_oddCycle_of_lt {n t : ℕ}
    (ht : 3 ≤ t) (hnt : 2 * t ≤ n) :
    IsDerangementRepresentable (completeGraphMinus n (SimpleGraph.cycleGraph (2 * t - 1))) n := by
  let shiftFn : Fin t → Fin t := fun r ↦
    ⟨if r.1 = 0 then 0 else if r.1 = t - 1 then 1 else r.1 + 1, by
      have := r.2; split_ifs <;> omega⟩
  have hshift_inj : Function.Injective shiftFn := fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h
    have hr₁ := r₁.2; have hr₂ := r₂.2
    dsimp only [shiftFn] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  have hrect := isLatinRectangle_blockCycleRect (by omega : 1 ≤ t) hnt hshift_inj
  let emb : Fin t ↪ Fin n := Fin.castLEEmb (by omega : t ≤ n)
  obtain ⟨L, hL⟩ := hrect.exists_latinSquare_comp_embedding emb
  have hL_lt : ∀ (r : Fin t) (j : Fin n), j.1 < t → (L (emb r) j).1 < t := fun r j hj ↦ by
    rw [hL]; change blockCycleRectVal n t (shiftFn r).1 r.1 j.1 < t
    dsimp only [blockCycleRectVal, cyclicModWrap]; have := (shiftFn r).2; split_ifs <;> omega
  have hL_ge : ∀ (r : Fin t) (j : Fin n), ¬ j.1 < t → t ≤ (L (emb r) j).1 := fun r j hj ↦ by
    rw [hL]; change t ≤ blockCycleRectVal n t (shiftFn r).1 r.1 j.1
    dsimp only [blockCycleRectVal]; split_ifs; omega
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨1, by omega⟩
  let c₂ : Fin n := ⟨2, by omega⟩
  let cₜ : Fin n := ⟨t, by omega⟩
  let cₜ₁ : Fin n := ⟨t + 1, by omega⟩
  let sym₀ : Fin n := ⟨0, by omega⟩
  let sym₁ : Fin n := ⟨1, by omega⟩
  let symₜ : Fin n := ⟨t, by omega⟩
  let r₁ : Fin n := L.rdiv symₜ c₁
  let rₜ : Fin n := L.rdiv sym₀ cₜ
  have hr₁_ge : t ≤ r₁.1 := by
    by_contra hlt
    have hr_eq : emb ⟨r₁.1, by omega⟩ = r₁ := Fin.ext rfl
    have heq : (L (emb ⟨r₁.1, by omega⟩) c₁).1 = t := by
      rw [hr_eq]; exact congrArg Fin.val (L.apply_rdiv symₜ c₁)
    exact absurd heq (by have := hL_lt ⟨r₁.1, by omega⟩ c₁ (by dsimp [c₁]; omega); omega)
  have hrₜ_ge : t ≤ rₜ.1 := by
    by_contra hlt
    have hr_eq : emb ⟨rₜ.1, by omega⟩ = rₜ := Fin.ext rfl
    have heq : (L (emb ⟨rₜ.1, by omega⟩) cₜ).1 = 0 := by
      rw [hr_eq]; exact congrArg Fin.val (L.apply_rdiv sym₀ cₜ)
    exact absurd heq (by have := hL_ge ⟨rₜ.1, by omega⟩ cₜ (by dsimp [cₜ]; omega); omega)
  obtain ⟨g, hg_props, hg_inj⟩ := exists_goodCompletionMap ht hnt r₁ rₜ
  have hsrc_lt : ∀ (j v : Fin n), oddCycleSrcVal t r₁.1 rₜ.1 g j.1 v.1 < n := fun j v ↦ by
    have hv := v.2; have hr₁ := r₁.2; have hrₜ := rₜ.2
    have hrel := oddCycleSrcVal_rel t r₁.1 rₜ.1 g j.1 v.1
    dsimp only at hrel
    rcases hrel with hrel | hrel | ⟨hv_ge, hz⟩
    · omega
    · omega
    · rw [hz]; exact (hg_props _ (by omega)).1
  let rowSrc (j v : Fin n) : Fin n := ⟨oddCycleSrcVal t r₁.1 rₜ.1 g j.1 v.1, hsrc_lt j v⟩
  let M : Fin n → Fin n → Fin n := fun v j ↦ L (rowSrc j v) j
  have hL0_0 : L ⟨0, by omega⟩ c₀ = sym₀ := by
    have he : emb ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
    rw [← he, hL]; apply Fin.ext
    change blockCycleRectVal n t 0 0 0 = 0
    dsimp only [blockCycleRectVal, cyclicModWrap]; split_ifs <;> omega
  have hL0_1 : L ⟨0, by omega⟩ c₁ = sym₁ := by
    have he : emb ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
    rw [← he, hL]; apply Fin.ext
    change blockCycleRectVal n t 0 0 1 = 1
    dsimp only [blockCycleRectVal, cyclicModWrap]; split_ifs <;> omega
  have hL0_t : L ⟨0, by omega⟩ cₜ = symₜ := by
    have he : emb ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
    rw [← he, hL]; apply Fin.ext
    change blockCycleRectVal n t 0 0 t = t
    dsimp only [blockCycleRectVal, cyclicModWrap]; split_ifs <;> omega
  have hLt1_0 : L ⟨t - 1, by omega⟩ c₀ = sym₁ := by
    have he : emb ⟨t - 1, by omega⟩ = ⟨t - 1, by omega⟩ := Fin.ext rfl
    rw [← he, hL]; apply Fin.ext
    change blockCycleRectVal n t (shiftFn ⟨t - 1, by omega⟩).1 (t - 1) 0 = 1
    dsimp only [blockCycleRectVal, shiftFn, cyclicModWrap]; split_ifs <;> omega
  let tauVal (x : ℕ) : ℕ :=
    if x = 0 then 1 else if x = 1 then t else if x = t then 0 else x
  let tau (x : Fin n) : Fin n := ⟨tauVal x.1, by have := x.2; dsimp [tauVal]; split_ifs <;> omega⟩
  have htau_inj : Function.Injective tau := fun x₁ x₂ h ↦ by
    have hv : tauVal x₁.1 = tauVal x₂.1 := congrArg Fin.val h
    dsimp only [tauVal] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  have hM0_eq : ∀ j : Fin n, M c₀ j = tau (L ⟨0, by omega⟩ j) := fun j ↦ by
    dsimp only [M]
    by_cases hj0 : j.1 = 0
    · obtain rfl : j = c₀ := Fin.ext hj0
      have hs : rowSrc c₀ c₀ = ⟨t - 1, by omega⟩ := Fin.ext rfl
      rw [hs, hLt1_0, hL0_0]
      apply Fin.ext; dsimp only [sym₁, sym₀, tau, tauVal]; split_ifs <;> omega
    · by_cases hj1 : j.1 = 1
      · obtain rfl : j = c₁ := Fin.ext hj1
        have hs : rowSrc c₁ c₀ = r₁ := by
          apply Fin.ext
          change oddCycleSrcVal t r₁.1 rₜ.1 g 1 0 = r₁.1
          dsimp only [oddCycleSrcVal]
          simp
        rw [hs, hL0_1, L.apply_rdiv]
        apply Fin.ext
        have h1 : symₜ.1 = t := rfl
        have h2 : sym₁.1 = 1 := rfl
        change symₜ.1 = tauVal sym₁.1
        rw [h1, h2]
        dsimp only [tauVal]
        simp
      · by_cases hjt : j.1 = t
        · obtain rfl : j = cₜ := Fin.ext hjt
          have hs : rowSrc cₜ c₀ = rₜ := by
            apply Fin.ext
            change oddCycleSrcVal t r₁.1 rₜ.1 g t 0 = rₜ.1
            have ht0 : t ≠ 0 := by omega
            have ht1 : t ≠ 1 := by omega
            dsimp only [oddCycleSrcVal]
            simp [ht0, ht1]
          rw [hs, hL0_t, L.apply_rdiv]
          apply Fin.ext
          have h1 : sym₀.1 = 0 := rfl
          have h2 : symₜ.1 = t := rfl
          change sym₀.1 = tauVal symₜ.1
          rw [h1, h2]
          dsimp only [tauVal]
          have ht0 : t ≠ 0 := by omega
          have ht1 : t ≠ 1 := by omega
          simp [ht0, ht1]
        · have hs : rowSrc j c₀ = ⟨0, by omega⟩ := by
            apply Fin.ext
            change oddCycleSrcVal t r₁.1 rₜ.1 g j.1 0 = 0
            dsimp only [oddCycleSrcVal]; simp [hj0, hj1, hjt]
          rw [hs]
          have hne0 : (L ⟨0, by omega⟩ j).1 ≠ 0 := fun h ↦
            hj0 (congrArg Fin.val ((L.row_bijective _).injective (Fin.ext h |>.trans hL0_0.symm)))
          have hne1 : (L ⟨0, by omega⟩ j).1 ≠ 1 := fun h ↦
            hj1 (congrArg Fin.val ((L.row_bijective _).injective (Fin.ext h |>.trans hL0_1.symm)))
          have hnet : (L ⟨0, by omega⟩ j).1 ≠ t := fun h ↦
            hjt (congrArg Fin.val ((L.row_bijective _).injective (Fin.ext h |>.trans hL0_t.symm)))
          apply Fin.ext
          change (L ⟨0, by omega⟩ j).1 = tauVal (L ⟨0, by omega⟩ j).1
          dsimp only [tauVal]; split_ifs <;> omega
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro v j₁ j₂ hEq
    by_cases hv0 : v = c₀
    · subst hv0
      rw [hM0_eq j₁, hM0_eq j₂] at hEq
      exact (L.row_bijective _).injective (htau_inj hEq)
    · have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      by_cases hvk : v.1 < 2 * t - 1
      · let ra : Fin t := ⟨v.1 / 2, by omega⟩
        let rb : Fin t := ⟨(v.1 + 1) / 2, by omega⟩
        have hsrc : ∀ j : Fin n, rowSrc j v = if j.1 < t then emb ra else emb rb := fun j ↦ by
          apply Fin.ext
          have hjv : (if j.1 < t then emb ra else emb rb).1 =
              if j.1 < t then ra.1 else rb.1 := by split_ifs <;> rfl
          rw [hjv]
          dsimp only [rowSrc, oddCycleSrcVal, ra, rb]
          split_ifs <;> omega
        dsimp only [M] at hEq; rw [hsrc j₁, hsrc j₂] at hEq
        by_cases hj₁ : j₁.1 < t <;> by_cases hj₂ : j₂.1 < t
        · simp only [hj₁, hj₂, ↓reduceIte] at hEq; exact (L.row_bijective _).injective hEq
        · simp only [hj₁, hj₂, ↓reduceIte] at hEq
          exact absurd (congrArg Fin.val hEq)
            (by have := hL_lt ra j₁ hj₁; have := hL_ge rb j₂ hj₂; omega)
        · simp only [hj₁, hj₂, ↓reduceIte] at hEq
          exact absurd (congrArg Fin.val hEq)
            (by have := hL_ge rb j₁ hj₁; have := hL_lt ra j₂ hj₂; omega)
        · simp only [hj₁, hj₂, ↓reduceIte] at hEq; exact (L.row_bijective _).injective hEq
      · have hsrc : ∀ j : Fin n, rowSrc j v =
            ⟨g (v.1 - (2 * t - 1)), (hg_props _ (by have := v.2; omega)).1⟩ := fun j ↦ by
          apply Fin.ext; dsimp only [rowSrc, oddCycleSrcVal]; split_ifs <;> omega
        dsimp only [M] at hEq; rw [hsrc j₁, hsrc j₂] at hEq
        exact (L.row_bijective _).injective hEq
  · intro u w hEq
    have v2 : oddCycleSrcVal t r₁.1 rₜ.1 g 2 u.1 = oddCycleSrcVal t r₁.1 rₜ.1 g 2 w.1 :=
      congrArg Fin.val ((L.col_bijective c₂).injective (congr_fun hEq c₂))
    have vt1 : oddCycleSrcVal t r₁.1 rₜ.1 g (t + 1) u.1 =
        oddCycleSrcVal t r₁.1 rₜ.1 g (t + 1) w.1 :=
      congrArg Fin.val ((L.col_bijective cₜ₁).injective (congr_fun hEq cₜ₁))
    have hu := u.2; have hw := w.2
    have hru2 := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 2 u.1
    have hrw2 := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 2 w.1
    have hrut := oddCycleSrcVal_rel t r₁.1 rₜ.1 g (t + 1) u.1
    have hrwt := oddCycleSrcVal_rel t r₁.1 rₜ.1 g (t + 1) w.1
    dsimp only at hru2 hrw2 hrut hrwt
    by_cases hu_ge : 2 * t - 1 ≤ u.1 <;> by_cases hw_ge : 2 * t - 1 ≤ w.1
    · have hidx := hg_inj (u.1 - (2 * t - 1)) (by omega) (w.1 - (2 * t - 1)) (by omega)
        (by omega)
      exact Fin.ext (by omega)
    · have hg := (hg_props (u.1 - (2 * t - 1)) (by omega)).2.1
      omega
    · have hg := (hg_props (w.1 - (2 * t - 1)) (by omega)).2.1
      omega
    · exact Fin.ext (by omega)
  · intro u w
    rw [completeGraphMinus_adj]
    have hadj_iff : (u ≠ w ∧ ∀ (hu : u.1 < 2 * t - 1) (hw : w.1 < 2 * t - 1),
        ¬ (SimpleGraph.cycleGraph (2 * t - 1)).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩) ↔
        u.1 ≠ w.1 ∧ ¬ (u.1 < 2 * t - 1 ∧ w.1 < 2 * t - 1 ∧
          (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
            (u.1 = 0 ∧ w.1 = 2 * t - 2) ∨ (w.1 = 0 ∧ u.1 = 2 * t - 2))) := by
      refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (Fin.ext hv), fun ⟨hu, hw, hc⟩ ↦ ?_⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun hv ↦ hne (congrArg Fin.val hv), fun hu hw hc ↦ ?_⟩⟩
      · exact h hu hw ((cycleGraph_adj_val_iff (by omega)).mpr hc)
      · exact h ⟨hu, hw, (cycleGraph_adj_val_iff (by omega)).mp hc⟩
    rw [hadj_iff]
    have hu := u.2; have hw := w.2
    constructor
    · rintro ⟨hne, hnot⟩ j hM
      have hsrc : oddCycleSrcVal t r₁.1 rₜ.1 g j.1 u.1 = oddCycleSrcVal t r₁.1 rₜ.1 g j.1 w.1 :=
        congrArg Fin.val ((L.col_bijective j).injective hM)
      have hj := j.2
      have hru := oddCycleSrcVal_rel t r₁.1 rₜ.1 g j.1 u.1
      have hrw := oddCycleSrcVal_rel t r₁.1 rₜ.1 g j.1 w.1
      dsimp only at hru hrw
      by_cases hu_ge : 2 * t - 1 ≤ u.1 <;> by_cases hw_ge : 2 * t - 1 ≤ w.1
      · have hidx := hg_inj (u.1 - (2 * t - 1)) (by omega) (w.1 - (2 * t - 1)) (by omega)
          (by omega)
        omega
      · obtain ⟨_, hg_ge, hg1, hgt⟩ := hg_props (u.1 - (2 * t - 1)) (by omega)
        omega
      · obtain ⟨_, hg_ge, hg1, hgt⟩ := hg_props (w.1 - (2 * t - 1)) (by omega)
        omega
      · omega
    · intro hall
      by_contra hbad
      have hne : u.1 ≠ w.1 := by
        rintro heq
        exact hall c₀ (congrArg (fun x ↦ M x c₀) (Fin.ext heq))
      have hnot_not : ¬ ¬ (u.1 < 2 * t - 1 ∧ w.1 < 2 * t - 1 ∧
          (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
            (u.1 = 0 ∧ w.1 = 2 * t - 2) ∨ (w.1 = 0 ∧ u.1 = 2 * t - 2))) :=
        fun hnot ↦ hbad ⟨hne, hnot⟩
      rw [not_not] at hnot_not
      rcases hnot_not with ⟨huk, hwk, hc⟩
      have hcol : ∃ j : Fin n,
          oddCycleSrcVal t r₁.1 rₜ.1 g j.1 u.1 = oddCycleSrcVal t r₁.1 rₜ.1 g j.1 w.1 := by
        by_cases h0 : u.1 = 0 ∨ w.1 = 0
        · by_cases h1 : u.1 = 1 ∨ w.1 = 1
          · refine ⟨c₂, ?_⟩
            have hru := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 2 u.1
            have hrw := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 2 w.1
            have hc2 : c₂.1 = 2 := rfl
            rw [hc2]; dsimp only at hru hrw; omega
          · refine ⟨c₀, ?_⟩
            have hru := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 0 u.1
            have hrw := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 0 w.1
            have hc0 : c₀.1 = 0 := rfl
            rw [hc0]; dsimp only at hru hrw; omega
        · by_cases hdiv : u.1 / 2 = w.1 / 2
          · refine ⟨c₀, ?_⟩
            have hru := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 0 u.1
            have hrw := oddCycleSrcVal_rel t r₁.1 rₜ.1 g 0 w.1
            have hc0 : c₀.1 = 0 := rfl
            rw [hc0]; dsimp only at hru hrw; omega
          · refine ⟨cₜ, ?_⟩
            have hru := oddCycleSrcVal_rel t r₁.1 rₜ.1 g t u.1
            have hrw := oddCycleSrcVal_rel t r₁.1 rₜ.1 g t w.1
            have hct : cₜ.1 = t := rfl
            rw [hct]; dsimp only at hru hrw; omega
      obtain ⟨j, hj⟩ := hcol
      exact hall j (congrArg (fun x ↦ L x j) (Fin.ext hj))

/-- Upper bound `\mathrm{drn}(K_n - C_k) ≤ n` for `4 ≤ k ≤ n`. -/
theorem derangementRepNum_completeGraphMinus_cycleGraph_le {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    derangementRepNum (completeGraphMinus n (SimpleGraph.cycleGraph k)) ≤ n := by
  by_cases hnk : k = n
  · subst hnk
    exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_cycleFlipMatrix hk).isDerangementRepresentable
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · exact derangementRepNum_le_of_isDerangementRepresentable
        (isDerangementRepresentable_completeGraphMinus_evenCycle_of_lt (by omega) (by omega))
    · have hk_eq : 2 * t + 1 = 2 * (t + 1) - 1 := by omega
      rw [hk_eq]
      exact derangementRepNum_le_of_isDerangementRepresentable
        (isDerangementRepresentable_completeGraphMinus_oddCycle_of_lt (by omega) (by omega))

/-- Lower bound `n - k / 2 ≤ \mathrm{drn}(K_n - C_k)` for `4 ≤ k ≤ n`. -/
theorem le_derangementRepNum_completeGraphMinus_cycleGraph {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    n - k / 2 ≤ derangementRepNum (completeGraphMinus n (SimpleGraph.cycleGraph k)) := by
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have ht : 2 ≤ t := by omega
    let p : ℕ := n - t
    let fVal (i : ℕ) : ℕ := if i < t then 2 * i else i + t
    let f (i : Fin p) : Fin n := ⟨fVal i.1, by have := i.2; dsimp [fVal]; split_ifs <;> omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : fVal i₁.1 = fVal i₂.1 := congrArg Fin.val h
      have hi₁ := i₁.2; have hi₂ := i₂.2
      dsimp only [fVal] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    let emb : (⊤ : SimpleGraph (Fin p)) ↪g
        completeGraphMinus n (SimpleGraph.cycleGraph (2 * t)) :=
      { toEmbedding := ⟨f, hf_inj⟩
        map_rel_iff' := fun {i₁ i₂} ↦ by
          simp only [completeGraphMinus_adj, SimpleGraph.top_adj, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨hne, _⟩ iEq ↦ hne (congrArg f iEq),
            fun hne ↦ ⟨hf_inj.ne hne, fun h1 h2 hc ↦ ?_⟩⟩
          have hc' := (cycleGraph_adj_val_iff (by omega)).mp hc
          change fVal i₁.1 < 2 * t at h1
          change fVal i₂.1 < 2 * t at h2
          change fVal i₁.1 + 1 = fVal i₂.1 ∨ fVal i₂.1 + 1 = fVal i₁.1 ∨
            (fVal i₁.1 = 0 ∧ fVal i₂.1 = 2 * t - 1) ∨
            (fVal i₂.1 = 0 ∧ fVal i₁.1 = 2 * t - 1) at hc'
          dsimp only [fVal] at h1 h2 hc'
          split_ifs at h1 h2 hc' <;> omega }
    have hle := derangementRepNum_le_of_embedding emb
    rw [derangementRepNum_top, Nat.card_fin] at hle
    have hp_eq : n - 2 * t / 2 = p := by omega
    rwa [hp_eq]
  · have ht : 2 ≤ t := by omega
    let p : ℕ := n - t
    have hp3 : 3 ≤ p := by omega
    let fVal (i : ℕ) : ℕ :=
      if i = 0 then 0
      else if i = 1 then 2 * t
      else if i < t + 1 then 2 * (i - 1)
      else i + t
    let f (i : Fin p) : Fin n := ⟨fVal i.1, by have := i.2; dsimp [fVal]; split_ifs <;> omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : fVal i₁.1 = fVal i₂.1 := congrArg Fin.val h
      have hi₁ := i₁.2; have hi₂ := i₂.2
      dsimp only [fVal] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    let emb : completeGraphMinus p (⊤ : SimpleGraph (Fin 2)) ↪g
        completeGraphMinus n (SimpleGraph.cycleGraph (2 * t + 1)) :=
      { toEmbedding := ⟨f, hf_inj⟩
        map_rel_iff' := fun {i₁ i₂} ↦ by
          simp only [completeGraphMinus_adj, SimpleGraph.top_adj, Function.Embedding.coeFn_mk]
          have hi₁ := i₁.2; have hi₂ := i₂.2
          constructor
          · rintro ⟨hne, h⟩
            have hne' : i₁ ≠ i₂ := fun iEq ↦ hne (congrArg f iEq)
            have hne_val : i₁.1 ≠ i₂.1 := fun hv ↦ hne' (Fin.ext hv)
            refine ⟨hne', fun h1 h2 _ ↦ ?_⟩
            have hu : fVal i₁.1 < 2 * t + 1 := by dsimp [fVal]; split_ifs <;> omega
            have hw : fVal i₂.1 < 2 * t + 1 := by dsimp [fVal]; split_ifs <;> omega
            refine h hu hw ((cycleGraph_adj_val_iff (by omega)).mpr ?_)
            change fVal i₁.1 + 1 = fVal i₂.1 ∨ fVal i₂.1 + 1 = fVal i₁.1 ∨
              (fVal i₁.1 = 0 ∧ fVal i₂.1 = 2 * t + 1 - 1) ∨
              (fVal i₂.1 = 0 ∧ fVal i₁.1 = 2 * t + 1 - 1)
            dsimp only [fVal]; split_ifs <;> omega
          · rintro ⟨hne, h⟩
            have hne_val : i₁.1 ≠ i₂.1 := fun hv ↦ hne (Fin.ext hv)
            refine ⟨hf_inj.ne hne, fun h1 h2 hc ↦ ?_⟩
            by_cases hb : i₁.1 < 2 ∧ i₂.1 < 2
            · exact h hb.1 hb.2 (Fin.ne_of_val_ne hne_val)
            · have hc' := (cycleGraph_adj_val_iff (by omega)).mp hc
              change fVal i₁.1 < 2 * t + 1 at h1
              change fVal i₂.1 < 2 * t + 1 at h2
              change fVal i₁.1 + 1 = fVal i₂.1 ∨ fVal i₂.1 + 1 = fVal i₁.1 ∨
                (fVal i₁.1 = 0 ∧ fVal i₂.1 = 2 * t) ∨
                (fVal i₂.1 = 0 ∧ fVal i₁.1 = 2 * t) at hc'
              have hf_eq : ∀ x : ℕ, x < t + 1 → fVal x < 2 * t + 1 →
                  (x = 0 ∧ fVal x = 0) ∨ (x = 1 ∧ fVal x = 2 * t) ∨
                  (2 ≤ x ∧ fVal x = 2 * (x - 1)) := fun x hx _ ↦ by
                dsimp only [fVal]; split_ifs <;> omega
              have hf_gt : ∀ x : ℕ, ¬ x < t + 1 → 2 * t < fVal x := fun x hnot ↦ by
                dsimp only [fVal]; split_ifs <;> omega
              by_cases ha : i₁.1 < t + 1 <;> by_cases hbc : i₂.1 < t + 1
              · have ha' := hf_eq i₁.1 ha h1
                have hb' := hf_eq i₂.1 hbc h2
                omega
              · have := hf_gt i₂.1 hbc; omega
              · have := hf_gt i₁.1 ha; omega
              · have := hf_gt i₁.1 ha; have := hf_gt i₂.1 hbc; omega }
    have hle := (kMinusK2_le_derangementRepNum hp3).trans (derangementRepNum_le_of_embedding emb)
    have hp_eq : n - (2 * t + 1) / 2 = p := by omega
    rwa [hp_eq]

/-- Sharp lower and upper bounds on the derangement representation number of `K_n - C_k` for
`4 ≤ k ≤ n`: `n - k / 2 ≤ \mathrm{drn}(K_n - C_k) ≤ n`. -/
theorem le_and_le_derangementRepNum_completeGraphMinus_cycleGraph {n k : ℕ}
    (hk : 4 ≤ k) (hkn : k ≤ n) :
    n - k / 2 ≤ derangementRepNum (completeGraphMinus n (SimpleGraph.cycleGraph k)) ∧
      derangementRepNum (completeGraphMinus n (SimpleGraph.cycleGraph k)) ≤ n :=
  ⟨le_derangementRepNum_completeGraphMinus_cycleGraph hk hkn,
    derangementRepNum_completeGraphMinus_cycleGraph_le hk hkn⟩

end CompleteGraphMinusCycle

end Papers.arxiv_2404_13424

