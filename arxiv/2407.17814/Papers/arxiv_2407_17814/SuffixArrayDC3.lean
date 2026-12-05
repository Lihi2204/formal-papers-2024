module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.RadixSort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Kärkkäinen–Sanders DC3 / Skew Linear-Time Suffix Array Construction

This module formalizes the Kärkkäinen–Sanders DC3 / Skew algorithm (`dc3`) over positive integer
arrays `1 ≤ T[i] < K`, proving permutation correctness, strict suffix lexicographic ordering
(`suffixLt T`), and the linear RAM step bound `≤ 8 * K + 150 * T.size`.

## Main definitions

* `dc3`: executable Kärkkäinen–Sanders DC3 suffix array constructor with exact RAM step counter.

## Main results

* `dc3_spec`: `dc3 T K` returns a permutation of `List.range T.size` strictly sorted by
  `suffixLt T` in at most `8 * K + 150 * T.size` operations.
-/

public section

namespace Papers.arxiv_2407_17814

/-! ## Section 3: Kärkkäinen–Sanders DC3 / Skew Linear-Time Suffix Array -/

section DC3

/-- Decidable `suffixLt` comparator on `T` (used only for the `T.size ≤ 4` base case). -/
def decSuffixLtAux (T : Array ℕ) (i j : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, k =>
    let ci := charAt T (i + k)
    let cj := charAt T (j + k)
    if ci < cj then true
    else if ci > cj then false
    else decSuffixLtAux T i j fuel (k + 1)

/-- Decidable suffix comparison `T[i..] < T[j..]`. -/
def decSuffixLt (T : Array ℕ) (i j : ℕ) : Bool :=
  decSuffixLtAux T i j (T.size + 1) 0

private theorem decSuffixLt_iff {T : Array ℕ} (hpos : AllPos T) {i j : ℕ}
    (hi : i ≤ T.size) (hj : j ≤ T.size) :
    decSuffixLt T i j = true ↔ suffixLt T i j := by
  have haux : ∀ (fuel k : ℕ), T.size - min i j < k + fuel →
      (decSuffixLtAux T i j fuel k = true ↔
        ∃ m, k ≤ m ∧ (∀ t, k ≤ t → t < m → charAt T (i + t) = charAt T (j + t)) ∧
          charAt T (i + m) < charAt T (j + m)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk
      simp only [decSuffixLtAux, Bool.false_eq_true, false_iff]
      rintro ⟨m, hkm, _, hlt⟩
      have h1 : charAt T (i + m) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
      have h2 : charAt T (j + m) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
      omega
    | succ fuel ih =>
      intro k hk
      unfold decSuffixLtAux
      by_cases hlt : charAt T (i + k) < charAt T (j + k)
      · simp only [hlt, ↓reduceIte, true_iff]
        exact ⟨k, le_rfl, fun _ h1 h2 => by omega, hlt⟩
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : charAt T (i + k) > charAt T (j + k)
        · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro ⟨m, hkm, heq, hmlt⟩
          by_cases hmk : m = k
          · subst hmk; omega
          · have := heq k le_rfl (by omega); omega
        · simp only [hgt, ↓reduceIte]
          have heqk : charAt T (i + k) = charAt T (j + k) := by omega
          rw [ih (k + 1) (by omega)]
          constructor
          · rintro ⟨m, hkm, heq, hmlt⟩
            refine ⟨m, by omega, fun t ht1 ht2 => ?_, hmlt⟩
            by_cases htk : t = k
            · subst htk; exact heqk
            · exact heq t (by omega) ht2
          · rintro ⟨m, hkm, heq, hmlt⟩
            have hmk : m ≠ k := fun h => by subst h; omega
            exact ⟨m, by omega, fun t ht1 ht2 => heq t (by omega) ht2, hmlt⟩
  unfold decSuffixLt
  rw [haux (T.size + 1) 0 (by omega), suffixLt_iff_exists]
  constructor
  · rintro ⟨m, _, heq, hlt⟩
    exact ⟨m, fun t ht => heq t (Nat.zero_le t) ht, hlt⟩
  · rintro ⟨m, heq, hlt⟩
    exact ⟨m, Nat.zero_le m, fun t _ ht => heq t ht, hlt⟩

/-- Insert `x` into a suffix-sorted list `ys` (used only for the `T.size ≤ 4` base case). -/
def insertSuffix (T : Array ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if decSuffixLt T x y then x :: y :: ys else y :: insertSuffix T x ys

/-- Insertion sort on `xs` by `decSuffixLt T` (used only for `T.size ≤ 4`). -/
def sortSmallSuffixes (T : Array ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSuffix T x (sortSmallSuffixes T xs)

private theorem insertSuffix_spec {T : Array ℕ} (hpos : AllPos T) {x : ℕ} (hx : x ≤ T.size)
    {ys : List ℕ} (hys : ∀ y ∈ ys, y ≤ T.size) (hnd : x ∉ ys)
    (hsort : ys.Pairwise (suffixLt T)) :
    (insertSuffix T x ys).Perm (x :: ys) ∧ (insertSuffix T x ys).Pairwise (suffixLt T) := by
  induction ys with
  | nil => simp [insertSuffix]
  | cons y rest ih =>
    unfold insertSuffix
    have hy : y ≤ T.size := hys y List.mem_cons_self
    have hrest_le : ∀ z ∈ rest, z ≤ T.size := fun z hz => hys z (List.mem_cons_of_mem _ hz)
    have hpw := List.pairwise_cons.mp hsort
    have hxne : x ≠ y := fun h => hnd (h ▸ List.mem_cons_self)
    have hxnot : x ∉ rest := fun h => hnd (List.mem_cons_of_mem _ h)
    by_cases hlt : decSuffixLt T x y = true
    · simp only [hlt, ↓reduceIte]
      have hxy : suffixLt T x y := (decSuffixLt_iff hpos hx hy).mp hlt
      refine ⟨List.Perm.refl _, List.pairwise_cons.mpr ⟨fun z hz => ?_, hsort⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact suffixLt_trans hxy (hpw.1 z hz')
    · simp only [Bool.not_eq_true] at hlt
      simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      have hyx : suffixLt T y x := by
        rcases suffixLt_trichotomy hpos hx hy with h1 | h2 | h3
        · have h1' := (decSuffixLt_iff hpos hx hy).mpr h1
          rw [hlt] at h1'; simp at h1'
        · exact absurd h2 hxne
        · exact h3
      have hrec := ih hrest_le hxnot hpw.2
      refine ⟨(hrec.1.cons y).trans (List.Perm.swap x y rest),
        List.pairwise_cons.mpr ⟨fun z hz => ?_, hrec.2⟩⟩
      rcases List.mem_cons.mp (hrec.1.subset hz) with rfl | hz'
      · exact hyx
      · exact hpw.1 z hz'

private theorem sortSmallSuffixes_spec {T : Array ℕ} (hpos : AllPos T) {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x ≤ T.size) (hnd : xs.Nodup) :
    (sortSmallSuffixes T xs).Perm xs ∧ (sortSmallSuffixes T xs).Pairwise (suffixLt T) := by
  induction xs with
  | nil => simp [sortSmallSuffixes]
  | cons x rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hrec := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hnd'.2
    have hins := insertSuffix_spec hpos (hxs x List.mem_cons_self)
      (fun z hz => hxs z (List.mem_cons_of_mem _ (hrec.1.subset hz)))
      (fun hm => hnd'.1 (hrec.1.subset hm)) hrec.2
    exact ⟨hins.1.trans (hrec.1.cons x), hins.2⟩

/-- Map reduced index `p < n0 + n2` back to original index in `B1 ++ B2`. -/
def dc3PosOf (n0 p : ℕ) : ℕ :=
  if p < n0 then 3 * p + 1 else 3 * (p - n0) + 2

/-- Map original index `i ∈ B1 ++ B2` to its reduced index in `[0, n0 + n2)`. -/
def dc3IdxOf (n0 i : ℕ) : ℕ :=
  if i % 3 = 1 then i / 3 else n0 + i / 3

private theorem dc3IdxOf_posOf (n0 p : ℕ) : dc3IdxOf n0 (dc3PosOf n0 p) = p := by
  unfold dc3PosOf dc3IdxOf
  by_cases hp : p < n0
  · simp only [hp, ↓reduceIte]
    have hm : (3 * p + 1) % 3 = 1 := by omega
    simp only [hm, ↓reduceIte]; omega
  · simp only [hp, ↓reduceIte]
    have hm : (3 * (p - n0) + 2) % 3 ≠ 1 := by omega
    simp only [hm, ↓reduceIte]; omega

private theorem dc3PosOf_idxOf (n0 i : ℕ) (h12 : i % 3 = 1 ∨ i % 3 = 2)
    (hbd : i % 3 = 1 → i / 3 < n0) : dc3PosOf n0 (dc3IdxOf n0 i) = i := by
  unfold dc3PosOf dc3IdxOf
  rcases h12 with h1 | h2
  · have hlt := hbd h1
    simp only [h1, ↓reduceIte, hlt]; omega
  · have hne : i % 3 ≠ 1 := by omega
    have hge : ¬ n0 + i / 3 < n0 := by omega
    simp only [hne, ↓reduceIte, hge]; omega

/-- Assign consecutive positive ranks `1 .. M` to a triple-sorted list of indices. -/
def labelSortedTriples (T : Array ℕ) :
    List ℕ → Option (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | [], _, cur => ([], cur)
  | i :: rest, prev, cur =>
    let tr := tripleAt T i
    let cur' := if prev = some tr then cur else cur + 1
    let (pairs, maxRank) := labelSortedTriples T rest (some tr) cur'
    ((i, cur') :: pairs, maxRank)

private theorem tripleLt_irrefl (t : ℕ × ℕ × ℕ) : ¬ tripleLt t t := by
  rcases t with ⟨a, b, c⟩; rw [tripleLt_iff]; omega

private theorem tripleLt_trans {t1 t2 t3 : ℕ × ℕ × ℕ}
    (h1 : tripleLt t1 t2) (h2 : tripleLt t2 t3) : tripleLt t1 t3 := by
  rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; rcases t3 with ⟨a3, b3, c3⟩
  rw [tripleLt_iff] at h1 h2 ⊢; omega

private theorem labelSortedTriples_eq_of_eq_prev (T : Array ℕ) :
    ∀ (xs : List ℕ) (p : ℕ × ℕ × ℕ) (cur : ℕ),
      xs.Pairwise (fun i j => tripleLt (tripleAt T i) (tripleAt T j) ∨
        tripleAt T i = tripleAt T j) →
      (∀ i ∈ xs, tripleLt p (tripleAt T i) ∨ p = tripleAt T i) →
      ∀ a ∈ (labelSortedTriples T xs (some p) cur).1, tripleAt T a.1 = p → a.2 = cur := by
  intro xs
  induction xs with
  | nil => intro p cur _ _ a ha; simp [labelSortedTriples] at ha
  | cons i rest ih =>
    intro p cur hpw hprev a ha hta
    have hpw_c := List.pairwise_cons.mp hpw
    unfold labelSortedTriples at ha
    dsimp only at ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · dsimp only at hta ⊢
      simp [hta]
    · have ha_mem : a.1 ∈ rest := by
        have hmap : ∀ (ys : List ℕ) (pr : Option (ℕ × ℕ × ℕ)) (c : ℕ),
            (labelSortedTriples T ys pr c).1.map Prod.fst = ys := by
          intro ys
          induction ys with
          | nil => intro _ _; rfl
          | cons y ys' ihy => intro pr c; simp [labelSortedTriples, ihy]
        rw [← hmap rest (some (tripleAt T i)) _]
        exact List.mem_map.mpr ⟨a, ha', rfl⟩
      have hpi := hprev i List.mem_cons_self
      have hia := hpw_c.1 a.1 ha_mem
      have hti : tripleAt T i = p := by
        rw [hta] at hia
        rcases hpi with h1 | h2
        · rcases hia with h3 | h4
          · exact absurd (tripleLt_trans h1 h3) (tripleLt_irrefl _)
          · exact absurd (h4 ▸ h1) (tripleLt_irrefl _)
        · exact h2.symm
      rw [hti] at ha'
      simp only [↓reduceIte] at ha'
      exact ih p cur hpw_c.2 (fun j hj => hprev j (List.mem_cons_of_mem _ hj)) a ha' hta

private theorem labelSortedTriples_spec (T : Array ℕ) :
    ∀ (xs : List ℕ) (prev : Option (ℕ × ℕ × ℕ)) (cur : ℕ),
      xs.Pairwise (fun i j => tripleLt (tripleAt T i) (tripleAt T j) ∨
        tripleAt T i = tripleAt T j) →
      (∀ p, prev = some p → ∀ i ∈ xs, tripleLt p (tripleAt T i) ∨ p = tripleAt T i) →
      let (pairs, maxRank) := labelSortedTriples T xs prev cur
      pairs.map Prod.fst = xs ∧
      maxRank ≤ cur + xs.length ∧
      (∀ a ∈ pairs, (if prev = some (tripleAt T a.1) then cur else cur + 1) ≤ a.2 ∧
        a.2 ≤ maxRank) ∧
      pairs.Pairwise (fun a b =>
        (a.2 < b.2 ↔ tripleLt (tripleAt T a.1) (tripleAt T b.1)) ∧
        (a.2 = b.2 ↔ tripleAt T a.1 = tripleAt T b.1)) := by
  intro xs
  induction xs with
  | nil =>
    intro prev cur _ _
    simp [labelSortedTriples]
  | cons i rest ih =>
    intro prev cur hpw hprev
    have hpw_c := List.pairwise_cons.mp hpw
    set tr := tripleAt T i
    set cur' := if prev = some tr then cur else cur + 1
    have hrec := ih (some tr) cur' hpw_c.2 (fun p hp j hj => by
      injection hp with hpeq; subst hpeq; exact hpw_c.1 j hj)
    rcases hlt_eq : labelSortedTriples T rest (some tr) cur' with ⟨pairs, maxRank⟩
    rw [hlt_eq] at hrec
    unfold labelSortedTriples
    dsimp only
    change match (match labelSortedTriples T rest (some tr) cur' with
      | (pairs, maxRank) => ((i, cur') :: pairs, maxRank)) with | (pairs, maxRank) => _
    rw [hlt_eq]
    dsimp only
    have hcur_le : cur' ≤ maxRank := by
      cases rest with
      | nil =>
        simp only [labelSortedTriples, Prod.mk.injEq] at hlt_eq
        omega
      | cons j rest' =>
        have hmem_j : j ∈ pairs.map Prod.fst := by rw [hrec.1]; exact List.mem_cons_self
        rcases List.mem_map.mp hmem_j with ⟨⟨j', rj⟩, hjp, hj_eq⟩
        dsimp only at hj_eq; subst hj_eq
        have hbd := hrec.2.2.1 (j', rj) hjp
        split_ifs at hbd <;> omega
    refine ⟨by simp [hrec.1], ?_, ?_, ?_⟩
    · have : cur' ≤ cur + 1 := by simp only [cur']; split_ifs <;> omega
      simp only [List.length_cons]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨le_rfl, hcur_le⟩
      · have hbd := hrec.2.2.1 a ha'
        have ha_mem : a.1 ∈ rest := by
          rw [← hrec.1]; exact List.mem_map.mpr ⟨a, ha', rfl⟩
        have hi_le_a := hpw_c.1 a.1 ha_mem
        refine ⟨?_, hbd.2⟩
        by_cases hpa : prev = some (tripleAt T a.1)
        · have hpi := hprev (tripleAt T a.1) hpa i List.mem_cons_self
          have heq : tripleAt T a.1 = tr := by
            rcases hpi with h1 | h2
            · rcases hi_le_a with h3 | h4
              · exact absurd (tripleLt_trans h1 h3) (tripleLt_irrefl _)
              · exact absurd (h4 ▸ h1) (tripleLt_irrefl _)
            · exact h2
          simp only [hpa, ↓reduceIte]
          have : cur' = cur := by simp [cur', heq ▸ hpa]
          split_ifs at hbd <;> omega
        · simp only [hpa, ↓reduceIte]
          by_cases hpi : prev = some tr
          · have hne : tr ≠ tripleAt T a.1 := fun h => hpa (h ▸ hpi)
            have hne_s : some tr ≠ some (tripleAt T a.1) := fun h => hne (Option.some.inj h)
            simp only [hne_s, ↓reduceIte] at hbd
            have : cur' = cur := by simp [cur', hpi]
            omega
          · have : cur' = cur + 1 := by simp [cur', hpi]
            split_ifs at hbd <;> omega
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hrec.2.2.2⟩
      have hb_mem : b.1 ∈ rest := by
        rw [← hrec.1]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      have hi_le_b := hpw_c.1 b.1 hb_mem
      have hbd := hrec.2.2.1 b hb
      have hcur'_eq : (if prev = some (tripleAt T i) then cur else cur + 1) = cur' := rfl
      rw [hcur'_eq]
      by_cases htr_eq : tr = tripleAt T b.1
      · have hbe : b.2 = cur' :=
          labelSortedTriples_eq_of_eq_prev T rest tr cur' hpw_c.2 hpw_c.1 b
            (by rw [hlt_eq]; exact hb) htr_eq.symm
        exact ⟨⟨fun h => by omega, fun h => absurd (htr_eq ▸ h) (tripleLt_irrefl _)⟩,
          ⟨fun _ => htr_eq, fun _ => hbe.symm⟩⟩
      · have hne_s : some tr ≠ some (tripleAt T b.1) := fun h => htr_eq (Option.some.inj h)
        simp only [hne_s, ↓reduceIte] at hbd
        have hlt : tripleLt tr (tripleAt T b.1) := hi_le_b.resolve_right htr_eq
        exact ⟨⟨fun _ => hlt, fun _ => by omega⟩,
          ⟨fun h => by omega, fun h => absurd h htr_eq⟩⟩

/-- `O(1)` comparison between `i ∈ B12` (`i < N, i % 3 ≠ 0`) and `j ∈ B0` (`j < N, j % 3 = 0`)
using the `rank12` table of `SA12`. -/
def dc3Cmp120 (T rank12 : Array ℕ) (i j : ℕ) : Bool :=
  if i % 3 = 1 then
    charAt T i < charAt T j ||
      (charAt T i == charAt T j && rank12.getD (i + 1) 0 < rank12.getD (j + 1) 0)
  else
    charAt T i < charAt T j ||
      (charAt T i == charAt T j &&
        (charAt T (i + 1) < charAt T (j + 1) ||
          (charAt T (i + 1) == charAt T (j + 1) &&
            rank12.getD (i + 2) 0 < rank12.getD (j + 2) 0)))

/-- Linear two-way merge of `SA12'` and `SA0` using `dc3Cmp120`. -/
def dc3Merge (T rank12 : Array ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if dc3Cmp120 T rank12 x y then x :: dc3Merge T rank12 xs (y :: ys)
    else y :: dc3Merge T rank12 (x :: xs) ys

private theorem dc3Merge_spec {T rank12 : Array ℕ} (hpos : AllPos T)
    (hcmp : ∀ x y, x < T.size → y < T.size → x % 3 ≠ 0 → y % 3 = 0 →
      (dc3Cmp120 T rank12 x y = true ↔ suffixLt T x y)) :
    ∀ (xs ys : List ℕ),
      (∀ x ∈ xs, x < T.size ∧ x % 3 ≠ 0) →
      (∀ y ∈ ys, y < T.size ∧ y % 3 = 0) →
      xs.Pairwise (suffixLt T) →
      ys.Pairwise (suffixLt T) →
      (dc3Merge T rank12 xs ys).Perm (xs ++ ys) ∧
      (dc3Merge T rank12 xs ys).Pairwise (suffixLt T) := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ _ hys
    exact ⟨by simp [dc3Merge], by simpa [dc3Merge] using hys⟩
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil =>
      intro _ _ hxs _
      exact ⟨by simp [dc3Merge], by simpa [dc3Merge] using hxs⟩
    | cons y ys ihy =>
      intro hxs_ok hys_ok hxs_pw hys_pw
      have hx := hxs_ok x List.mem_cons_self
      have hy := hys_ok y List.mem_cons_self
      have hpw_x := List.pairwise_cons.mp hxs_pw
      have hpw_y := List.pairwise_cons.mp hys_pw
      have hxy_ne : x ≠ y := fun h => hx.2 (h ▸ hy.2)
      unfold dc3Merge
      by_cases hc : dc3Cmp120 T rank12 x y = true
      · simp only [hc, ↓reduceIte]
        have hlt : suffixLt T x y := (hcmp x y hx.1 hy.1 hx.2 hy.2).mp hc
        have hrec := ihx (y :: ys) (fun z hz => hxs_ok z (List.mem_cons_of_mem _ hz)) hys_ok
          hpw_x.2 hys_pw
        refine ⟨hrec.1.cons x, List.pairwise_cons.mpr ⟨fun z hz => ?_, hrec.2⟩⟩
        rcases List.mem_append.mp (hrec.1.subset hz) with hzx | hzy
        · exact hpw_x.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hlt
          · exact suffixLt_trans hlt (hpw_y.1 z hzy')
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hlt : suffixLt T y x := by
          rcases suffixLt_trichotomy hpos (le_of_lt hx.1) (le_of_lt hy.1) with h1 | h2 | h3
          · have h1' := (hcmp x y hx.1 hy.1 hx.2 hy.2).mpr h1
            rw [hc] at h1'; simp at h1'
          · exact absurd h2 hxy_ne
          · exact h3
        have hrec := ihy hxs_ok (fun z hz => hys_ok z (List.mem_cons_of_mem _ hz)) hxs_pw hpw_y.2
        refine ⟨(hrec.1.cons y).trans (List.perm_middle.symm),
          List.pairwise_cons.mpr ⟨fun z hz => ?_, hrec.2⟩⟩
        rcases List.mem_append.mp (hrec.1.subset hz) with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hlt
          · exact suffixLt_trans hlt (hpw_x.1 z hzx')
        · exact hpw_y.1 z hzy

/-- **Kärkkäinen–Sanders DC3 / Skew Algorithm**: constructs the exact suffix array of a positive
integer array `T` (`1 ≤ T[i] < K`) together with its exact RAM operation count. -/
def dc3 (T : Array ℕ) (K : ℕ) : List ℕ × ℕ :=
  let N := T.size
  if hN : N ≤ 4 then
    (sortSmallSuffixes T (List.range N), N * N * (N + 1))
  else
    let n0 := (N + 2) / 3
    let n2 := N / 3
    let N12 := n0 + n2
    let B1 := (List.range n0).map (fun j => 3 * j + 1)
    let B2 := (List.range n2).map (fun j => 3 * j + 2)
    let B12 := B1 ++ B2
    let (sorted12, cTriple) := radixSortTriple K (tripleAt T) B12
    let (labeled, M) := labelSortedTriples T sorted12 none 0
    let R := scatterArray (Array.replicate N12 0) (labeled.map fun p => (dc3IdxOf n0 p.1, p.2))
    let (saR, cRec) := dc3 R (M + 1)
    let sa12 := saR.map (dc3PosOf n0)
    let rankPairs := (sa12.zipIdx 1).filterMap fun (i, r) =>
      if i < N then some (i, r) else none
    let rank12 := scatterArray (Array.replicate (N + 3) 0) rankPairs
    let b0Pre := (sa12.filter fun i => i % 3 == 1).map fun i => i - 1
    let (sa0, c0) := countingSortPass K (charAt T) b0Pre
    let sa12' := sa12.filter fun i => i < N
    let sa := dc3Merge T rank12 sa12' sa0
    let localCost := cTriple + 3 * N12 + (N12 + N) + c0 + N
    (sa, localCost + cRec)
termination_by T.size
decreasing_by
  simp only [scatterArray_size, Array.size_replicate]
  omega

/-- Key DC3 reduction equivalence: the suffix order on the reduced string `R` of length `n0 + n2`
matches `suffixLt T` on `dc3PosOf n0` for all `p, q < n0 + n2`. -/
private theorem dc3_reduced_suffixLt_iff {T R : Array ℕ} (hposT : AllPos T) (hposR : AllPos R)
    (hN : 5 ≤ T.size) (hRsz : R.size = (T.size + 2) / 3 + T.size / 3)
    (hRrank : ∀ p q (hp : p < R.size) (hq : q < R.size),
      (R[p] < R[q] ↔ tripleLt (tripleAt T (dc3PosOf ((T.size + 2) / 3) p))
        (tripleAt T (dc3PosOf ((T.size + 2) / 3) q))) ∧
      (R[p] = R[q] ↔ tripleAt T (dc3PosOf ((T.size + 2) / 3) p) =
        tripleAt T (dc3PosOf ((T.size + 2) / 3) q))) :
    ∀ p q, p < R.size → q < R.size →
      (suffixLt R p q ↔
        suffixLt T (dc3PosOf ((T.size + 2) / 3) p) (dc3PosOf ((T.size + 2) / 3) q)) := by
  set N := T.size
  set n0 := (N + 2) / 3
  set n2 := N / 3
  have hn0_pos : 0 < n0 := by omega
  have hlast_uniq : ∀ q (hq : q < R.size), q ≠ n0 - 1 →
      tripleAt T (dc3PosOf n0 (n0 - 1)) ≠ tripleAt T (dc3PosOf n0 q) := by
    intro q hq hne heq
    simp only [tripleAt_eq, Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    have hpos_last : dc3PosOf n0 (n0 - 1) = 3 * (n0 - 1) + 1 := by
      unfold dc3PosOf; simp [show n0 - 1 < n0 by omega]
    have hq_lt : q < n0 + n2 := by omega
    have hpos_q : dc3PosOf n0 q ≤ N - 1 ∧ dc3PosOf n0 q ≠ dc3PosOf n0 (n0 - 1) := by
      rw [hpos_last]
      unfold dc3PosOf
      by_cases hqn : q < n0
      · simp only [hqn, ↓reduceIte]; omega
      · simp only [hqn, ↓reduceIte]; omega
    rw [hpos_last] at h1 h2 h3
    by_cases hmod1 : N % 3 = 1
    · have h0 : charAt T (3 * (n0 - 1) + 1) = 0 := (charAt_eq_zero_iff hposT _).mpr (by omega)
      have hqpos : 0 < charAt T (dc3PosOf n0 q) := (charAt_pos_iff hposT _).mpr (by omega)
      omega
    · by_cases hmod2 : N % 3 = 2
      · have h0 : charAt T (3 * (n0 - 1) + 1 + 1) = 0 :=
          (charAt_eq_zero_iff hposT _).mpr (by omega)
        have hqpos : 0 < charAt T (dc3PosOf n0 q + 1) := (charAt_pos_iff hposT _).mpr (by omega)
        omega
      · have hmod0 : N % 3 = 0 := by omega
        have h0 : charAt T (3 * (n0 - 1) + 1 + 2) = 0 :=
          (charAt_eq_zero_iff hposT _).mpr (by omega)
        by_cases hqend : dc3PosOf n0 q = N - 1
        · have hq0 : charAt T (dc3PosOf n0 q + 1) = 0 :=
            (charAt_eq_zero_iff hposT _).mpr (by omega)
          have hlast1 : 0 < charAt T (3 * (n0 - 1) + 1 + 1) :=
            (charAt_pos_iff hposT _).mpr (by omega)
          omega
        · have hqpos : 0 < charAt T (dc3PosOf n0 q + 2) := (charAt_pos_iff hposT _).mpr (by omega)
          omega
  -- Strong induction on `d = R.size - min p q` (actually `R.size - p + (R.size - q)`).
  suffices h : ∀ d p q, p < R.size → q < R.size → R.size - p + (R.size - q) = d →
      (suffixLt R p q ↔ suffixLt T (dc3PosOf n0 p) (dc3PosOf n0 q)) from
    fun p q hp hq => h _ p q hp hq rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p q hp hq hd
    by_cases hpq : p = q
    · subst hpq; simp [suffixLt_irrefl]
    rw [suffixLt_iff_step R p q, suffixLt_iff_triple T (dc3PosOf n0 p) (dc3PosOf n0 q)]
    have hcp : charAt R p = R[p] := charAt_of_lt hp
    have hcq : charAt R q = R[q] := charAt_of_lt hq
    rw [hcp, hcq, (hRrank p q hp hq).1, (hRrank p q hp hq).2]
    refine or_congr_right (and_congr_right fun hteq => ?_)
    have hp_ne_last : p ≠ n0 - 1 := fun h => hlast_uniq q hq (h ▸ Ne.symm hpq) (h ▸ hteq)
    have hq_ne_last : q ≠ n0 - 1 := fun h => hlast_uniq p hp (h ▸ hpq) (h ▸ hteq.symm)
    -- Also check if `p + 1 < R.size` and `q + 1 < R.size`.
    have hstep_pos : ∀ r, r < R.size → r ≠ n0 - 1 → r + 1 < R.size →
        dc3PosOf n0 (r + 1) = dc3PosOf n0 r + 3 := by
      intro r hr hrne _
      unfold dc3PosOf
      by_cases hrn : r < n0
      · have hr1 : r + 1 < n0 := by omega
        simp only [hrn, hr1, ↓reduceIte]; omega
      · have hr1 : ¬ r + 1 < n0 := by omega
        simp only [hrn, hr1, ↓reduceIte]; omega
    by_cases hp1 : p + 1 < R.size
    · by_cases hq1 : q + 1 < R.size
      · rw [← hstep_pos p hp hp_ne_last hp1, ← hstep_pos q hq hq_ne_last hq1]
        exact ih (R.size - (p + 1) + (R.size - (q + 1))) (by omega) (p + 1) (q + 1) hp1 hq1 rfl
      · -- `q = R.size - 1`, `p + 1 < R.size`.
        have hq_end : q = R.size - 1 := by omega
        have hpos_q : dc3PosOf n0 q = 3 * (n2 - 1) + 2 := by
          unfold dc3PosOf; simp [show ¬ q < n0 by omega]; omega
        have hmod2 : N % 3 = 2 := by
          -- If `N % 3 ≠ 2`, `tripleAt T (posOf q)` has a zero while `tripleAt T (posOf p)` does
          -- not, or vice versa; check directly via `hteq`:
          by_contra hne2
          simp only [tripleAt_eq, Prod.mk.injEq] at hteq
          obtain ⟨_, h2, h3⟩ := hteq
          have hp_le : dc3PosOf n0 p ≤ N - 3 := by
            unfold dc3PosOf
            by_cases hpn : p < n0
            · simp only [hpn, ↓reduceIte]; omega
            · simp only [hpn, ↓reduceIte]; omega
          by_cases hmod0 : N % 3 = 0
          · have hq0 : charAt T (dc3PosOf n0 q + 1) = 0 :=
              (charAt_eq_zero_iff hposT _).mpr (by omega)
            have hp0 : 0 < charAt T (dc3PosOf n0 p + 1) :=
              (charAt_pos_iff hposT _).mpr (by omega)
            omega
          · have hmod1 : N % 3 = 1 := by omega
            have hq0 : charAt T (dc3PosOf n0 q + 2) = 0 :=
              (charAt_eq_zero_iff hposT _).mpr (by omega)
            have hp0 : 0 < charAt T (dc3PosOf n0 p + 2) :=
              (charAt_pos_iff hposT _).mpr (by omega)
            omega
        -- With `N % 3 = 2`, `posOf q + 3 = N` while `posOf (p + 1) < N`, so BOTH sides are false!
        have hq_out : charAt T (dc3PosOf n0 q + 3) = 0 :=
          (charAt_eq_zero_iff hposT _).mpr (by omega)
        have hp_in : 0 < charAt T (dc3PosOf n0 p + 3) := by
          rw [← hstep_pos p hp hp_ne_last hp1]
          have : dc3PosOf n0 (p + 1) < N := by
            unfold dc3PosOf; split_ifs <;> omega
          exact (charAt_pos_iff hposT _).mpr this
        have hRq_out : charAt R (q + 1) = 0 := (charAt_eq_zero_iff hposR _).mpr (by omega)
        have hRp_in : 0 < charAt R (p + 1) := (charAt_pos_iff hposR _).mpr hp1
        rw [suffixLt_iff_step R (p + 1) (q + 1), suffixLt_iff_step T]
        omega
    · by_cases hq1 : q + 1 < R.size
      · -- Symmetric: `p = R.size - 1`, `q + 1 < R.size`. Both sides are TRUE!
        have hp_end : p = R.size - 1 := by omega
        have hpos_p : dc3PosOf n0 p = 3 * (n2 - 1) + 2 := by
          unfold dc3PosOf; simp [show ¬ p < n0 by omega]; omega
        have hmod2 : N % 3 = 2 := by
          by_contra hne2
          simp only [tripleAt_eq, Prod.mk.injEq] at hteq
          obtain ⟨_, h2, h3⟩ := hteq
          have hq_le : dc3PosOf n0 q ≤ N - 3 := by
            unfold dc3PosOf
            by_cases hqn : q < n0
            · simp only [hqn, ↓reduceIte]; omega
            · simp only [hqn, ↓reduceIte]; omega
          by_cases hmod0 : N % 3 = 0
          · have hp0 : charAt T (dc3PosOf n0 p + 1) = 0 :=
              (charAt_eq_zero_iff hposT _).mpr (by omega)
            have hq0 : 0 < charAt T (dc3PosOf n0 q + 1) :=
              (charAt_pos_iff hposT _).mpr (by omega)
            omega
          · have hmod1 : N % 3 = 1 := by omega
            have hp0 : charAt T (dc3PosOf n0 p + 2) = 0 :=
              (charAt_eq_zero_iff hposT _).mpr (by omega)
            have hq0 : 0 < charAt T (dc3PosOf n0 q + 2) :=
              (charAt_pos_iff hposT _).mpr (by omega)
            omega
        have hp_out : charAt T (dc3PosOf n0 p + 3) = 0 :=
          (charAt_eq_zero_iff hposT _).mpr (by omega)
        have hq_in : 0 < charAt T (dc3PosOf n0 q + 3) := by
          rw [← hstep_pos q hq hq_ne_last hq1]
          have : dc3PosOf n0 (q + 1) < N := by
            unfold dc3PosOf; split_ifs <;> omega
          exact (charAt_pos_iff hposT _).mpr this
        have hRp_out : charAt R (p + 1) = 0 := (charAt_eq_zero_iff hposR _).mpr (by omega)
        have hRq_in : 0 < charAt R (q + 1) := (charAt_pos_iff hposR _).mpr hq1
        rw [suffixLt_iff_step R (p + 1) (q + 1), suffixLt_iff_step T]
        constructor
        · intro _; exact Or.inl (by omega)
        · intro _; exact Or.inl (by omega)
      · omega

private theorem list_pairwise_rel_or_rel {γ : Type*} {R : γ → γ → Prop} {l : List γ}
    (h : l.Pairwise R) {x y : γ} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    have hpw := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (hpw.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (hpw.1 x hx')
      · exact ih hpw.2 hx' hy'

/-- **DC3 Correctness and Linear Time Bound**: for any positive integer array `T` with entries
`< K` (`0 < K`), `dc3 T K` returns a permutation of `List.range T.size` strictly sorted by
`suffixLt T` in at most `8 * K + 150 * T.size` RAM operations. -/
theorem dc3_spec :
    ∀ (N : ℕ) (T : Array ℕ) (K : ℕ),
      T.size = N →
      AllPos T →
      0 < K →
      (∀ i (hi : i < T.size), T[i] < K) →
      let (sa, cost) := dc3 T K
      sa.Perm (List.range T.size) ∧
      sa.Pairwise (suffixLt T) ∧
      cost ≤ 8 * K + 150 * T.size := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T K hsz hpos hKpos hbd
    unfold dc3
    dsimp only
    by_cases hN : T.size ≤ 4
    · simp only [hN, ↓reduceDIte]
      have hss := sortSmallSuffixes_spec hpos
        (fun x hx => le_of_lt (List.mem_range.mp hx)) List.nodup_range
      refine ⟨hss.1, hss.2, ?_⟩
      have hmul : T.size * T.size * (T.size + 1) ≤ 20 * T.size := by nlinarith
      omega
    · simp only [hN, ↓reduceDIte]
      set n0 := (T.size + 2) / 3
      set n2 := T.size / 3
      set N12 := n0 + n2
      set B1 := (List.range n0).map (fun j => 3 * j + 1)
      set B2 := (List.range n2).map (fun j => 3 * j + 2)
      set B12 := B1 ++ B2
      have hB12_len : B12.length = N12 := by simp [B12, B1, B2, N12]
      have hB12_mem : ∀ i, i ∈ B12 ↔
          (i % 3 = 1 ∧ i / 3 < n0) ∨ (i % 3 = 2 ∧ i / 3 < n2) := by
        intro i
        simp only [B12, B1, B2, List.mem_append, List.mem_map, List.mem_range]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; exact ⟨i / 3, h2, by omega⟩
          · right; exact ⟨i / 3, h2, by omega⟩
      have hB12_nodup : B12.Nodup := by
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact List.nodup_range.map (fun a b h => by omega)
        · exact List.nodup_range.map (fun a b h => by omega)
        · intro x hx1 y hx2 heq
          rcases List.mem_map.mp hx1 with ⟨j1, _, rfl⟩
          rcases List.mem_map.mp hx2 with ⟨j2, _, rfl⟩
          omega
      have hchar_lt : ∀ i, charAt T i < K := by
        intro i
        by_cases hi : i < T.size
        · rw [charAt_of_lt hi]; exact hbd i hi
        · rw [charAt_of_ge (by omega)]; exact hKpos
      have htr := radixSortTriple_spec K (tripleAt T) B12
        (fun i _ => by rw [tripleAt_eq]; exact ⟨hchar_lt i, hchar_lt (i + 1), hchar_lt (i + 2)⟩)
      rcases htr_eq : radixSortTriple K (tripleAt T) B12 with ⟨sorted12, cTriple⟩
      rw [htr_eq] at htr
      obtain ⟨hperm12, hpw12, hcTriple⟩ := htr
      have hlab := labelSortedTriples_spec T sorted12 none 0 hpw12 (fun _ h => by simp at h)
      rcases hlab_eq : labelSortedTriples T sorted12 none 0 with ⟨labeled, M⟩
      rw [hlab_eq] at hlab
      obtain ⟨hlab_fst, hM_le, hlab_bd, hlab_pw⟩ := hlab
      have hM_le' : M ≤ N12 := by
        have := hperm12.length_eq
        omega
      set R := scatterArray (Array.replicate N12 0)
        (labeled.map fun p => (dc3IdxOf n0 p.1, p.2))
      have hRsz : R.size = N12 := by simp [R, scatterArray_size]
      have hlab_keys_nd : ((labeled.map fun p => (dc3IdxOf n0 p.1, p.2)).map Prod.fst).Nodup := by
        have hmap_eq : ((labeled.map fun p => (dc3IdxOf n0 p.1, p.2)).map Prod.fst) =
            sorted12.map (dc3IdxOf n0) := by
          rw [List.map_map, ← hlab_fst, List.map_map]; rfl
        rw [hmap_eq]
        refine (hperm12.nodup_iff.mpr hB12_nodup).map_on fun i hi j hj heq => ?_
        have hi' := (hB12_mem i).mp (hperm12.subset hi)
        have hj' := (hB12_mem j).mp (hperm12.subset hj)
        have hpi := dc3PosOf_idxOf n0 i (hi'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
          (fun h1 => hi'.elim (fun h => h.2) (fun h => by omega))
        have hpj := dc3PosOf_idxOf n0 j (hj'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
          (fun h1 => hj'.elim (fun h => h.2) (fun h => by omega))
        rw [← hpi, ← hpj, heq]
      -- Every `p < N12` occurs in `labeled` as `(dc3PosOf n0 p, R[p])`.
      have hR_mem : ∀ p (hp : p < R.size), (dc3PosOf n0 p, R[p]) ∈ labeled := by
        intro p hp
        have hpN : p < N12 := hRsz ▸ hp
        have hpos_mem : dc3PosOf n0 p ∈ sorted12 := by
          rw [hperm12.mem_iff, hB12_mem]
          unfold dc3PosOf
          by_cases hpn : p < n0
          · simp only [hpn, ↓reduceIte]; left; omega
          · simp only [hpn, ↓reduceIte]; right; omega
        have hmem_fst : dc3PosOf n0 p ∈ labeled.map Prod.fst := hlab_fst.symm ▸ hpos_mem
        rcases List.mem_map.mp hmem_fst with ⟨⟨i, r⟩, hmem, hi_eq⟩
        dsimp only at hi_eq; subst hi_eq
        have hpair_mem : (p, r) ∈ labeled.map fun q => (dc3IdxOf n0 q.1, q.2) :=
          List.mem_map.mpr ⟨(dc3PosOf n0 p, r), hmem, Prod.ext (dc3IdxOf_posOf n0 p) rfl⟩
        have hget := scatterArray_getElem_of_nodup (Array.replicate N12 0)
          (labeled.map fun q => (dc3IdxOf n0 q.1, q.2)) hlab_keys_nd (by simp [hpN]) hpair_mem
        have hreq : R[p] = r := hget
        exact hreq.symm ▸ hmem
      have hposR : AllPos R := (allPos_iff R).mpr fun p hp => by
        have hbdp := hlab_bd _ (hR_mem p hp)
        simp only [reduceCtorEq, ↓reduceIte] at hbdp
        omega
      have hR_lt : ∀ p (hp : p < R.size), R[p] < M + 1 := by
        intro p hp
        have hbdp := hlab_bd _ (hR_mem p hp)
        omega
      have hR_rank : ∀ p q (hp : p < R.size) (hq : q < R.size),
          (R[p] < R[q] ↔ tripleLt (tripleAt T (dc3PosOf n0 p)) (tripleAt T (dc3PosOf n0 q))) ∧
          (R[p] = R[q] ↔ tripleAt T (dc3PosOf n0 p) = tripleAt T (dc3PosOf n0 q)) := by
        intro p q hp hq
        by_cases hpq : p = q
        · subst hpq; simp [tripleLt_irrefl]
        have hmp := hR_mem p hp
        have hmq := hR_mem q hq
        have hne_pair : (dc3PosOf n0 p, R[p]) ≠ (dc3PosOf n0 q, R[q]) := by
          intro heq
          have hpos_eq : dc3PosOf n0 p = dc3PosOf n0 q := congrArg Prod.fst heq
          have := congrArg (dc3IdxOf n0) hpos_eq
          rw [dc3IdxOf_posOf, dc3IdxOf_posOf] at this
          exact hpq this
        rcases list_pairwise_rel_or_rel hlab_pw hmp hmq hne_pair with h | h
        · exact h
        · rcases h with ⟨hlt_iff, heq_iff⟩
          have htri : tripleLt (tripleAt T (dc3PosOf n0 q)) (tripleAt T (dc3PosOf n0 p)) ∨
              tripleAt T (dc3PosOf n0 q) = tripleAt T (dc3PosOf n0 p) ∨
              tripleLt (tripleAt T (dc3PosOf n0 p)) (tripleAt T (dc3PosOf n0 q)) := by
            rcases tripleAt T (dc3PosOf n0 q) with ⟨a1, b1, c1⟩
            rcases tripleAt T (dc3PosOf n0 p) with ⟨a2, b2, c2⟩
            simp only [tripleLt_iff, Prod.mk.injEq]; omega
          refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩,
            ⟨fun heq => (heq_iff.mp heq.symm).symm, fun heq => (heq_iff.mpr heq.symm).symm⟩⟩
          · rcases htri with h1 | h2 | h3
            · have := hlt_iff.mpr h1; omega
            · have := heq_iff.mpr h2; omega
            · exact h3
          · by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hltqp
            · exact tripleLt_irrefl _ ((heq_iff.mp heq) ▸ hlt)
            · exact tripleLt_irrefl _ (tripleLt_trans hlt (hlt_iff.mp hltqp))
      have hrec := ih N12 (by omega) R (M + 1) hRsz hposR (Nat.succ_pos M) hR_lt
      rcases hrec_eq : dc3 R (M + 1) with ⟨saR, cRec⟩
      rw [hrec_eq] at hrec
      obtain ⟨hsaR_perm, hsaR_pw, hcRec⟩ := hrec
      have hred_iff := dc3_reduced_suffixLt_iff hpos hposR (by omega) hRsz hR_rank
      set sa12 := saR.map (dc3PosOf n0)
      have hsa12_perm : sa12.Perm B12 := by
        have hrange_map : (List.range N12).map (dc3PosOf n0) = B12 := by
          refine List.ext_getElem (by simp [hB12_len]) fun p hp1 hp2 => ?_
          have hpN : p < N12 := by simpa using hp1
          rw [List.getElem_map, List.getElem_range]
          unfold dc3PosOf
          by_cases hpn : p < n0
          · simp only [hpn, ↓reduceIte, B12]
            rw [List.getElem_append_left (by simp [B1]; omega)]
            simp [B1]
          · simp only [hpn, ↓reduceIte, B12]
            rw [List.getElem_append_right (by simp [B1]; omega)]
            simp [B1, B2]
        rw [← hrange_map]
        exact (hRsz ▸ hsaR_perm).map (dc3PosOf n0)
      have hsa12_pw : sa12.Pairwise (suffixLt T) := by
        rw [List.pairwise_map]
        exact hsaR_pw.imp_of_mem fun {p q} hp hq hlt =>
          (hred_iff p q (List.mem_range.mp (hsaR_perm.subset hp))
            (List.mem_range.mp (hsaR_perm.subset hq))).mp hlt
      set rankPairs := (sa12.zipIdx 1).filterMap fun (i, r) =>
        if i < T.size then some (i, r) else none
      set rank12 := scatterArray (Array.replicate (T.size + 3) 0) rankPairs
      have hrank12_sz : rank12.size = T.size + 3 := by simp [rank12, scatterArray_size]
      have hrankPairs_nodup : (rankPairs.map Prod.fst).Nodup := by
        have hsub : (rankPairs.map Prod.fst).Sublist sa12 := by
          have hgen : ∀ (L : List ℕ) (k : ℕ),
              (((L.zipIdx k).filterMap fun (i, r) =>
                if i < T.size then some (i, r) else none).map Prod.fst).Sublist L := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons x xs ihL =>
              intro k
              simp only [List.zipIdx_cons, List.filterMap_cons]
              split_ifs
              · simpa using (ihL (k + 1)).cons_cons x
              · exact (ihL (k + 1)).cons x
          exact hgen sa12 1
        exact hsub.nodup (hsa12_perm.nodup_iff.mpr hB12_nodup)
      have hrank12_lt : ∀ i, i < T.size → i % 3 ≠ 0 →
          ∃ r, ∃ _hr1 : 1 ≤ r, ∃ _hr2 : r ≤ sa12.length, sa12[r - 1]'(by omega) = i ∧
            rank12.getD i 0 = r := by
        intro i hi hmod
        have hi_mem : i ∈ sa12 := by
          rw [hsa12_perm.mem_iff, hB12_mem]; omega
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi_mem
        have hzip : (i, idx + 1) ∈ sa12.zipIdx 1 := by
          have hm := list_mem_zipIdx_of_getElem sa12 1 idx hidx
          rw [hget, Nat.add_comm 1 idx] at hm
          exact hm
        have hrp : (i, idx + 1) ∈ rankPairs :=
          List.mem_filterMap.mpr ⟨(i, idx + 1), hzip, by simp [hi]⟩
        have hgetR := scatterArray_getElem_of_nodup (Array.replicate (T.size + 3) 0)
          rankPairs hrankPairs_nodup (by simp; omega) hrp
        refine ⟨idx + 1, by omega, by omega, by simpa using hget, ?_⟩
        simp only [Array.getD, show i < rank12.size by omega, ↓reduceDIte]
        exact hgetR
      have hrank12_ge : ∀ i, T.size ≤ i → rank12.getD i 0 = 0 := by
        intro i hi
        by_cases hlt : i < rank12.size
        · simp only [Array.getD, hlt, ↓reduceDIte]
          have hnot : i ∉ rankPairs.map Prod.fst := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨⟨j, r⟩, hj, hji⟩
            dsimp only at hji
            rcases List.mem_filterMap.mp hj with ⟨⟨j', r'⟩, _, hcond⟩
            dsimp only at hcond
            split_ifs at hcond with hjlt
            · injection hcond with hpair
              have : j' = j := congrArg Prod.fst hpair
              omega
          have hget := scatterArray_getElem_of_not_mem (Array.replicate (T.size + 3) 0)
            rankPairs (by simp; omega) hnot
          simpa using hget
        · simp [Array.getD, hlt]
      have hrank12_order : ∀ a b, a % 3 ≠ 0 → b % 3 ≠ 0 → (a < T.size ∨ b < T.size) → a ≠ b →
          (rank12.getD a 0 < rank12.getD b 0 ↔ suffixLt T a b) := by
        intro a b ha3 hb3 hab hne
        by_cases ha : a < T.size
        · by_cases hb : b < T.size
          · obtain ⟨ra, hra1, hra2, hga, hda⟩ := hrank12_lt a ha ha3
            obtain ⟨rb, hrb1, hrb2, hgb, hdb⟩ := hrank12_lt b hb hb3
            rw [hda, hdb]
            have hpwi := List.pairwise_iff_getElem.mp hsa12_pw
            constructor
            · intro hlt
              have := hpwi (ra - 1) (rb - 1) (by omega) (by omega) (by omega)
              rwa [hga, hgb] at this
            · intro hlt
              by_contra hge
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
              · subst heq
                exact hne (hga.symm.trans hgb)
              · have := hpwi (rb - 1) (ra - 1) (by omega) (by omega) (by omega)
                rw [hga, hgb] at this
                exact suffixLt_asymm hlt this
          · obtain ⟨ra, hra1, _, _, hda⟩ := hrank12_lt a ha ha3
            rw [hda, hrank12_ge b (by omega)]
            simp only [Nat.not_lt_zero, false_iff]
            rw [suffixLt_iff_step]
            have h1 : 0 < charAt T a := (charAt_pos_iff hpos a).mpr ha
            have h2 : charAt T b = 0 := (charAt_eq_zero_iff hpos b).mpr (by omega)
            omega
        · have hb : b < T.size := hab.resolve_left ha
          obtain ⟨rb, hrb1, _, _, hdb⟩ := hrank12_lt b hb hb3
          rw [hrank12_ge a (by omega), hdb]
          simp only [show 0 < rb by omega, true_iff]
          rw [suffixLt_iff_step]
          left
          have h1 : charAt T a = 0 := (charAt_eq_zero_iff hpos a).mpr (by omega)
          have h2 : 0 < charAt T b := (charAt_pos_iff hpos b).mpr hb
          omega
      -- Correctness of `dc3Cmp120`.
      have hcmp : ∀ x y, x < T.size → y < T.size → x % 3 ≠ 0 → y % 3 = 0 →
          (dc3Cmp120 T rank12 x y = true ↔ suffixLt T x y) := by
        intro x y hx hy hx3 hy3
        unfold dc3Cmp120
        by_cases hx1 : x % 3 = 1
        · simp only [hx1, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq]
          rw [suffixLt_iff_step T x y]
          refine or_congr_right (and_congr_right fun _ => ?_)
          exact hrank12_order (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega)
        · simp only [hx1, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq]
          rw [suffixLt_iff_step2 T x y]
          refine or_congr_right (and_congr_right fun _ => or_congr_right
            (and_congr_right fun hch1 => ?_))
          have hlt2 : x + 2 < T.size ∨ y + 2 < T.size := by
            by_contra hboth
            push Not at hboth
            have h1 : x = T.size - 2 ∧ y = T.size - 1 ∨ x = T.size - 1 ∧ y = T.size - 2 := by
              omega
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have ha : 0 < charAt T (T.size - 2 + 1) := (charAt_pos_iff hpos _).mpr (by omega)
              have hb : charAt T (T.size - 1 + 1) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
              omega
            · have ha : charAt T (T.size - 1 + 1) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
              have hb : 0 < charAt T (T.size - 2 + 1) := (charAt_pos_iff hpos _).mpr (by omega)
              omega
          exact hrank12_order (x + 2) (y + 2) (by omega) (by omega) hlt2 (by omega)
      set b0Pre := (sa12.filter fun i => i % 3 == 1).map fun i => i - 1
      have hb0_perm : b0Pre.Perm ((List.range T.size).filter fun i => i % 3 == 0) := by
        have hfilt1 : (sa12.filter fun i => i % 3 == 1).Perm B1 := by
          have h1 := hsa12_perm.filter (fun i => i % 3 == 1)
          have hB12_f : (B12.filter fun i => i % 3 == 1) = B1 := by
            simp only [B12, List.filter_append]
            have hf1 : (B1.filter fun i => i % 3 == 1) = B1 :=
              List.filter_eq_self.mpr fun i hi => by
                rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; simp
            have hf2 : (B2.filter fun i => i % 3 == 1) = [] :=
              List.filter_eq_nil_iff.mpr fun i hi => by
                rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; simp
            rw [hf1, hf2, List.append_nil]
          rwa [hB12_f] at h1
        have hmap1 : B1.map (fun i => i - 1) = (List.range n0).map (fun j => 3 * j) := by
          simp only [B1, List.map_map]
          refine List.map_congr_left fun j _ => by dsimp
        have hB0_eq : ((List.range n0).map (fun j => 3 * j)).Perm
            ((List.range T.size).filter fun i => i % 3 == 0) := by
          refine (List.perm_ext_iff_of_nodup
            (List.nodup_range.map fun a b h => by omega)
            (List.nodup_range.filter _)).mpr fun i => ?_
          simp only [List.mem_map, List.mem_range, List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · rintro ⟨hi, hm⟩; exact ⟨i / 3, by omega, by omega⟩
        exact ((hfilt1.map (fun i => i - 1)).trans (by rw [hmap1])).trans hB0_eq
      have hb0_pw : b0Pre.Pairwise (fun a b => suffixLt T (a + 1) (b + 1)) := by
        rw [List.pairwise_map]
        refine (hsa12_pw.filter _).imp_of_mem fun {x y} hx hy hlt => ?_
        have hx1 : x % 3 = 1 := beq_iff_eq.mp (List.mem_filter.mp hx).2
        have hy1 : y % 3 = 1 := beq_iff_eq.mp (List.mem_filter.mp hy).2
        simpa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] using hlt
      have hcs0 := countingSortPass_spec K (charAt T) b0Pre (fun i _ => hchar_lt i)
      rcases hcs0_eq : countingSortPass K (charAt T) b0Pre with ⟨sa0, c0⟩
      rw [hcs0_eq] at hcs0
      obtain ⟨hsa0_perm, _, hsa0_stab, hc0⟩ := hcs0
      have hsa0_pw : sa0.Pairwise (suffixLt T) := by
        have := hsa0_stab _ hb0_pw
        exact this.imp fun h => (suffixLt_iff_step T _ _).mpr h
      set sa12' := sa12.filter fun i => i < T.size
      have hsa12'_perm : sa12'.Perm ((List.range T.size).filter fun i => !(i % 3 == 0)) := by
        refine (List.perm_ext_iff_of_nodup
          ((hsa12_perm.nodup_iff.mpr hB12_nodup).filter _)
          (List.nodup_range.filter _)).mpr fun i => ?_
        simp only [List.mem_filter, hsa12_perm.mem_iff, hB12_mem, List.mem_range,
          decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
        omega
      have hm := dc3Merge_spec hpos hcmp sa12' sa0
        (fun x hx => by
          have := List.mem_filter.mp (hsa12'_perm.subset hx)
          exact ⟨List.mem_range.mp this.1, by simpa using this.2⟩)
        (fun y hy => by
          have := List.mem_filter.mp ((hsa0_perm.trans hb0_perm).subset hy)
          exact ⟨List.mem_range.mp this.1, by simpa using this.2⟩)
        (hsa12_pw.filter _) hsa0_pw
      have hfull_perm : (sa12' ++ sa0).Perm (List.range T.size) := by
        have h1 := hsa12'_perm.append (hsa0_perm.trans hb0_perm)
        have h2 : (((List.range T.size).filter fun i => !(i % 3 == 0)) ++
            ((List.range T.size).filter fun i => i % 3 == 0)).Perm (List.range T.size) :=
          (List.perm_append_comm).trans (list_perm_filter_not (fun i => i % 3 == 0) _)
        exact h1.trans h2
      dsimp only
      refine ⟨hm.1.trans hfull_perm, hm.2, ?_⟩
      have hb0_len : b0Pre.length = n0 := by
        have hlen := hb0_perm.length_eq
        have hlen2 : ((List.range n0).map (fun j => 3 * j)).length = n0 := by simp
        have hB0_eq : ((List.range n0).map (fun j => 3 * j)).Perm
            ((List.range T.size).filter fun i => i % 3 == 0) := by
          refine (List.perm_ext_iff_of_nodup
            (List.nodup_range.map fun a b h => by omega)
            (List.nodup_range.filter _)).mpr fun i => ?_
          simp only [List.mem_map, List.mem_range, List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · rintro ⟨hi, hm⟩; exact ⟨i / 3, by omega, by omega⟩
        have hlen3 := hB0_eq.length_eq
        omega
      rw [hcTriple, hc0, hB12_len, hb0_len]
      rw [hRsz] at hcRec
      have h3N12 : 3 * N12 ≤ 2 * T.size + 1 := by omega
      have h3n0 : 3 * n0 ≤ T.size + 2 := by omega
      omega

end DC3

end Papers.arxiv_2407_17814
