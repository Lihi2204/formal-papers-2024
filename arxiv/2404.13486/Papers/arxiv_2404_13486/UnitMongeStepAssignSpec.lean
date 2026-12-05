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

public import Papers.arxiv_2404_13486.UnitMongeStepEnum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Active-Triple Rank Specification and Subgrid Bin-Packing Bounds

This module implements the load-balancing assignment stage of Section 3.3 (`main.tex:627-638`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`):
- `wvec11`, `wvec13`: fixed-width 11-word and 13-word records carrying active-triple rank slices
  and assigned destination machines.
- `attach8ColorRanksProto`: attaches all 8 `rankLt` slice boundaries
  `(r0Lo, r0Hi, r1Lo, r1Hi, c0Lo, c0Hi, c1Lo, c1Hi)` in `sortedColorVec` tables `rowArr`/`colArr`
  via an 8-iteration `MPCProtocol.seqIter` loop of `fwSearchWVec`.
- `binPackAssignedProto`: marks the first triple of each contiguous `(I, J)` subgrid run via a
  1-round neighbor shift, computes per-triple weights via `fwPrefixScanExclNat`, and broadcasts
  one destination machine `dst(I, J) : Fin m` per subgrid via `fwSegmentedFillWVec`.
- `assignedSubgrid_load_lt`: proves via `subgrid_point_weight_le`, `sum_all_subgrid_points_le`,
  and `prefixBinPack_load_lt` (`C = 24 * b`) that every machine receives total weight `< 48 * b`.

## Main definitions

- `wvec11`, `wvec13`
- `markFirstRuns`, `tripleRank8`, `activeTripleEntry11`, `tripleWeightVal`
- `assignedTripleList`, `assignedTripleEntry13`

## Main results

- `markFirstRuns_groups`, `grouped_scan_fill_eq`
- `assignedTripleList_spec`
-/

public section

namespace Papers.arxiv_2404_13486

section WVec11And13

/-- Eleven-word vector constructor. -/
def wvec11 {w : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Fin (2 ^ w)) : WVec w 11 :=
  ⟨[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], rfl⟩

/-- Underlying list of `wvec11`. -/
theorem wvec11_toList {w : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Fin (2 ^ w)) :
    (wvec11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10).toList =
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] := by rfl

/-- Thirteen-word vector constructor. -/
def wvec13 {w : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Fin (2 ^ w)) : WVec w 13 :=
  ⟨[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12], rfl⟩

/-- Underlying list of `wvec13`. -/
theorem wvec13_toList {w : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Fin (2 ^ w)) :
    (wvec13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12).toList =
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] := by rfl

end WVec11And13

section GroupedBinPackingHelpers

/-- Mark each element of a list `l` with `true` iff it is index `0` or its key `keyOf` differs
from the immediately preceding element. -/
@[expose] def markFirstRuns {α κ : Type*} [DecidableEq κ] (keyOf : α → κ) :
    List α → Option κ → List (α × Bool)
  | [], _ => []
  | a :: t, prev =>
    let k := keyOf a
    let isF := match prev with | none => true | some pk => decide (k ≠ pk)
    (a, isF) :: markFirstRuns keyOf t (some k)

/-- Empty-list equation for `markFirstRuns`. -/
theorem markFirstRuns_nil {α κ : Type*} [DecidableEq κ] (keyOf : α → κ) (prev : Option κ) :
    markFirstRuns keyOf [] prev = [] := by rfl

/-- Cons equation for `markFirstRuns`. -/
theorem markFirstRuns_cons {α κ : Type*} [DecidableEq κ] (keyOf : α → κ)
    (a : α) (t : List α) (prev : Option κ) :
    markFirstRuns keyOf (a :: t) prev =
      (a, match prev with | none => true | some pk => decide (keyOf a ≠ pk)) ::
        markFirstRuns keyOf t (some (keyOf a)) := by rfl

/-- Length of `markFirstRuns`. -/
theorem markFirstRuns_length {α κ : Type*} [DecidableEq κ] (keyOf : α → κ)
    (l : List α) (prev : Option κ) :
    (markFirstRuns keyOf l prev).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons a t ih => simp [markFirstRuns, ih]

/-- Append law for `markFirstRuns`. -/
theorem markFirstRuns_append {α κ : Type*} [DecidableEq κ] (keyOf : α → κ)
    (l₁ l₂ : List α) (prev : Option κ) :
    markFirstRuns keyOf (l₁ ++ l₂) prev =
      markFirstRuns keyOf l₁ prev ++
        markFirstRuns keyOf l₂ (match l₁.getLast? with | none => prev | some x => some (keyOf x))
          := by
  induction l₁ generalizing prev with
  | nil => simp [markFirstRuns]
  | cons a t ih =>
    simp only [List.cons_append, markFirstRuns]
    rw [ih (some (keyOf a))]
    congr 2
    cases t with
    | nil => rfl
    | cons b t' => rfl

/-- Helper: `markFirstRuns` on a non-empty constant-key list whose key differs from `prev`. -/
private lemma markFirstRuns_const_group {α κ : Type*} [DecidableEq κ] (keyOf : α → κ)
    (k : κ) (x : α) (xs : List α) (hx : keyOf x = k) (hxs : ∀ y ∈ xs, keyOf y = k)
    (prev : Option κ) (hprev : ∀ pk, prev = some pk → k ≠ pk) :
    markFirstRuns keyOf (x :: xs) prev = (x, true) :: xs.map (fun y ↦ (y, false)) := by
  have htail : ∀ (l : List α), (∀ y ∈ l, keyOf y = k) →
      markFirstRuns keyOf l (some k) = l.map (fun y ↦ (y, false)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y t ih =>
      simp only [markFirstRuns, hl y List.mem_cons_self, ne_eq, not_true_eq_false, decide_false,
        List.map_cons]
      rw [ih (fun z hz ↦ hl z (List.mem_cons_of_mem y hz))]
  cases prev with
  | none => simp only [markFirstRuns, hx, htail xs hxs]
  | some pk =>
    have hne : k ≠ pk := hprev pk rfl
    simp only [markFirstRuns, hx, hne, ne_eq, not_false_eq_true, decide_true, htail xs hxs]

/-- Helper: `markFirstRuns` on a concatenation of pairwise-distinct non-empty constant-key groups
marks exactly the head of each group `true` and all subsequent group elements `false`. -/
theorem markFirstRuns_groups {α κ : Type*} [DecidableEq κ] (keyOf : α → κ)
    (groups : List (κ × List α))
    (hconst : ∀ g ∈ groups, g.2 ≠ [] ∧ ∀ a ∈ g.2, keyOf a = g.1)
    (hnodup : (groups.map Prod.fst).Nodup)
    (prev : Option κ) (hprev : ∀ pk, prev = some pk → ∀ g ∈ groups, g.1 ≠ pk) :
    markFirstRuns keyOf (groups.flatMap Prod.snd) prev =
      groups.flatMap fun g ↦
        match g.2 with
        | [] => []
        | x :: xs => (x, true) :: xs.map (fun y ↦ (y, false)) := by
  induction groups generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨k, l⟩
    rcases hconst (k, l) List.mem_cons_self with ⟨hlne, hlconst⟩
    cases l with
    | nil => exact absurd rfl hlne
    | cons x xs =>
      simp only [List.flatMap_cons]
      rw [markFirstRuns_append]
      have hhead := markFirstRuns_const_group keyOf k x xs
        (hlconst x List.mem_cons_self)
        (fun y hy ↦ hlconst y (List.mem_cons_of_mem x hy))
        prev (fun pk hpk ↦ hprev pk hpk (k, x :: xs) List.mem_cons_self)
      have hlast : (match (x :: xs).getLast? with | none => prev | some y => some (keyOf y)) =
          some k := by
        have hmem : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ x :: xs := List.getLast_mem _
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
        dsimp only []
        rw [hlconst _ hmem]
      rw [hhead, hlast]
      congr 1
      refine ih (fun g' hg' ↦ hconst g' (List.mem_cons_of_mem _ hg'))
        (List.nodup_cons.mp hnodup).2 (some k) ?_
      intro pk hpk g' hg'
      have hpk' : pk = k := Option.some.inj hpk.symm
      rw [hpk']
      intro heq
      have hmem : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨g', hg', heq⟩
      exact (List.nodup_cons.mp hnodup).1 hmem

/-- Helper: `scanListExcl (· + ·)` + `scanListIncl lastSomeOp` over a list of non-empty groups
gives every element of group `g` the exact bucket `min (groupOff / C) (m - 1)` computed from
the collapsed group-weight scan `scanListExcl (· + ·) acc (groups.map groupWeight)`. -/
theorem grouped_scan_fill_eq {α : Type*} (m C : ℕ) (wOf : α → Bool → ℕ)
    (groups : List (List α)) (hne : ∀ g ∈ groups, g ≠ []) :
    ∀ (acc : ℕ) (initDst : Option ℕ),
      let tagged := groups.flatMap fun g ↦
        match g with | [] => [] | x :: xs => (x, true) :: xs.map (fun y ↦ (y, false))
      let weights := tagged.map fun p ↦ wOf p.1 p.2
      let sc := scanListExcl (· + ·) acc weights
      let opts := (tagged.zip sc).map fun q ↦
        if q.1.2 then some (min (q.2.2 / C) (m - 1)) else none
      let filled := (scanListIncl lastSomeOp initDst opts).map Prod.snd
      let gW : List α → ℕ := fun g ↦
        match g with | [] => 0 | x :: xs => wOf x true + (xs.map fun y ↦ wOf y false).sum
      let gSc := scanListExcl (· + ·) acc (groups.map gW)
      tagged.zip filled =
        (groups.zip gSc).flatMap fun p ↦
          let dst := some (min (p.2.2 / C) (m - 1))
          match p.1 with
          | [] => []
          | x :: xs => ((x, true), dst) :: xs.map fun y ↦ ((y, false), dst) := by
  induction groups with
  | nil => intro _ _; simp [scanListExcl_nil, scanListIncl_nil]
  | cons g rest ih =>
    intro acc initDst
    have hgne : g ≠ [] := hne g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hgne
    | cons x xs =>
      let wHead := wOf x true
      let wTail := xs.map fun y ↦ wOf y false
      let dst := some (min (acc / C) (m - 1))
      have hsc_split : ∀ (l₁ l₂ : List ℕ) (a : ℕ),
          scanListExcl (· + ·) a (l₁ ++ l₂) =
            scanListExcl (· + ·) a l₁ ++ scanListExcl (· + ·) (a + l₁.sum) l₂ := by
        intro l₁; induction l₁ with
        | nil => intro _ _; simp [scanListExcl_nil]
        | cons u t ih1 =>
          intro l₂ a; simp only [List.cons_append, scanListExcl_cons, List.sum_cons]
          rw [ih1 l₂ (a + u), Nat.add_assoc]
      have hinc_split : ∀ (l₁ l₂ : List (Option ℕ)) (init : Option ℕ),
          scanListIncl lastSomeOp init (l₁ ++ l₂) =
            scanListIncl lastSomeOp init l₁ ++
              scanListIncl lastSomeOp (l₁.foldl lastSomeOp init) l₂ := by
        intro l₁; induction l₁ with
        | nil => intro _ _; simp [scanListIncl_nil]
        | cons u t ih1 =>
          intro l₂ init; simp only [List.cons_append, scanListIncl_cons, List.foldl_cons]
          rw [ih1 l₂ (lastSomeOp init u)]
      have hinc_nones : ∀ (k : ℕ) (d : Option ℕ),
          (scanListIncl lastSomeOp d (List.replicate k none)).map Prod.snd =
            List.replicate k d := by
        intro k; induction k with
        | zero => intro _; simp [scanListIncl_nil]
        | succ k ihk =>
          intro d; simp only [List.replicate_succ, scanListIncl_cons, lastSomeOp_none_right,
            List.map_cons, ihk]
      have hfold_nones : ∀ (k : ℕ) (d : Option ℕ),
          (List.replicate k none).foldl lastSomeOp d = d := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk => intro d; simp [List.replicate_succ, lastSomeOp_none_right, ihk]
      dsimp only
      simp only [List.flatMap_cons, List.cons_append, List.map_cons, List.map_append,
        scanListExcl_cons, List.zip_cons_cons]
      have hlen_xs : (xs.map fun y ↦ (y, false)).length =
          (scanListExcl (· + ·) (acc + wOf x true) wTail).length := by
        simp [wTail, scanListExcl_length]
      have hmap_xs : (xs.map fun y ↦ (y, false)).map (fun p ↦ wOf p.1 p.2) = wTail := by
        dsimp only [wTail]; rw [List.map_map]; rfl
      rw [hmap_xs, hsc_split wTail _ (acc + wOf x true), List.zip_append hlen_xs]
      simp only [List.map_append, ↓reduceIte]
      have hnones_eq : ((xs.map fun y ↦ (y, false)).zip
          (scanListExcl (· + ·) (acc + wOf x true) wTail)).map
            (fun q ↦ if q.1.2 then some (min (q.2.2 / C) (m - 1)) else none) =
          List.replicate xs.length none := by
        refine List.ext_getElem (by simp [← hlen_xs]) fun i h1 h2 ↦ ?_
        have hi : i < xs.length := by simpa using h2
        simp [List.getElem_map, List.getElem_zip]
      rw [hnones_eq, scanListIncl_cons, lastSomeOp_some_right]
      change (((x, true) :: ((xs.map fun y ↦ (y, false)) ++ _)).zip
        (dst :: (scanListIncl lastSomeOp dst (List.replicate xs.length none ++ _)).map Prod.snd)) =
          _
      rw [hinc_split, List.map_append, hinc_nones, hfold_nones, List.zip_cons_cons]
      congr 1
      have hlen_rep : (xs.map fun y ↦ (y, false)).length =
        (List.replicate xs.length dst).length := by
        simp
      rw [List.zip_append hlen_rep]
      congr 1
      · refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        have hi : i < xs.length := by simpa using h2
        simp only [List.getElem_zip, List.getElem_map, List.getElem_replicate]; rfl
      · have hacc' : acc + wOf x true + wTail.sum = acc + (wOf x true + wTail.sum) := by omega
        rw [hacc']
        exact ih (fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg')) (acc + (wOf x true + wTail.sum))
          dst

end GroupedBinPackingHelpers

/-- Helper: any cell `(r, c)` inside subgrid `(I, J)` pierced by `q` witnesses
`SubgridIntersected`. -/
theorem subgridIntersected_of_inSubgrid_pierced {H B : ℕ} (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) {G I J : ℕ} {q : Fin H} {r c : Fin (H * B)}
    (hin : InSubgrid G I J r c) (hp : IsPierced hH hB σA σB q r c) :
    SubgridIntersected hH hB σA σB G q I J := by
  rw [subgridIntersected_iff]
  rw [inSubgrid_iff] at hin
  rw [isPierced_iff] at hp
  have hr₀ : subgridBound (H * B) G I ≤ r.castSucc := by
    change (subgridBound (H * B) G I).val ≤ r.val
    rw [subgridBound_val]; exact le_trans (min_le_left _ _) hin.1
  have hr₁ : r.succ ≤ subgridBound (H * B) G (I + 1) := by
    change r.val + 1 ≤ (subgridBound (H * B) G (I + 1)).val
    rw [subgridBound_val]; exact le_min (by omega) r.isLt
  have hc₀ : subgridBound (H * B) G J ≤ c.castSucc := by
    change (subgridBound (H * B) G J).val ≤ c.val
    rw [subgridBound_val]; exact le_trans (min_le_left _ _) hin.2.2.1
  have hc₁ : c.succ ≤ subgridBound (H * B) G (J + 1) := by
    change c.val + 1 ≤ (subgridBound (H * B) G (J + 1)).val
    rw [subgridBound_val]; exact le_min (by omega) c.isLt
  refine ⟨by have : (subgridBound (H * B) G I).val ≤ r.val := hr₀
             have : r.val + 1 ≤ (subgridBound (H * B) G (I + 1)).val := hr₁; omega,
          by have : (subgridBound (H * B) G J).val ≤ c.val := hc₀
             have : c.val + 1 ≤ (subgridBound (H * B) G (J + 1)).val := hc₁; omega,
          le_trans (le_trans (blockOpt_mono_row hH hB σA σB hr₀ _)
            (blockOpt_mono_col hH hB σA σB _ hc₀)) hp.1,
          lt_of_lt_of_le hp.2 (le_trans (blockOpt_mono_row hH hB σA σB hr₁ _)
            (blockOpt_mono_col hH hB σA σB _ hc₁))⟩

section AssignSubgridsSpec

/-- Pure mathematical rank-slice record `(r0Lo, r0Hi, r1Lo, r1Hi, c0Lo, c0Hi, c1Lo, c1Hi)` for
active triple `t = (I, J, q)` against `rowArr` and `colArr`. -/
@[expose] def tripleRank8 (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) (t : Fin M × Fin M × Fin h) : Fin 8 → ℕ :=
  let I := t.1; let J := t.2.1; let q := t.2.2
  let rLo := max (I.val * G) (cutCol J.succ q - 1)
  let rHi := max rLo (min ((I.val + 1) * G) (cutCol J.castSucc q))
  let cLo := max (J.val * G) (cutRow I.succ q - 1)
  let cHi := max cLo (min ((J.val + 1) * G) (cutRow I.castSucc q))
  fun k ↦ match k.val with
    | 0 => rankLt rowArr (wvec3 (encodeNatWord w q.val) (encodeNatWord w rLo) (encodeNatWord w 0))
    | 1 => rankLt rowArr (wvec3 (encodeNatWord w q.val) (encodeNatWord w rHi) (encodeNatWord w 0))
    | 2 => rankLt rowArr (wvec3 (encodeNatWord w (q.val +
      1)) (encodeNatWord w rLo) (encodeNatWord w 0))
    | 3 => rankLt rowArr (wvec3 (encodeNatWord w (q.val +
      1)) (encodeNatWord w rHi) (encodeNatWord w 0))
    | 4 => rankLt colArr (wvec3 (encodeNatWord w q.val) (encodeNatWord w cLo) (encodeNatWord w 0))
    | 5 => rankLt colArr (wvec3 (encodeNatWord w q.val) (encodeNatWord w cHi) (encodeNatWord w 0))
    | 6 => rankLt colArr (wvec3 (encodeNatWord w (q.val +
      1)) (encodeNatWord w cLo) (encodeNatWord w 0))
    | _ => rankLt colArr (wvec3 (encodeNatWord w (q.val +
      1)) (encodeNatWord w cHi) (encodeNatWord w 0))

/-- Eleven-word fixed-width record `(I, J, q, r0Lo, r0Hi, r1Lo, r1Hi, c0Lo, c0Hi, c1Lo, c1Hi)`. -/
@[expose] def activeTripleEntry11 (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) (t : Fin M × Fin M × Fin h) : WVec w 11 :=
  let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr t
  wvec11 (encodeNatWord w t.1.val) (encodeNatWord w t.2.1.val) (encodeNatWord w t.2.2.val)
    (encodeNatWord w (rk 0)) (encodeNatWord w (rk 1))
    (encodeNatWord w (rk 2)) (encodeNatWord w (rk 3))
    (encodeNatWord w (rk 4)) (encodeNatWord w (rk 5))
    (encodeNatWord w (rk 6)) (encodeNatWord w (rk 7))

/-- Equational formula for `activeTripleEntry11`. -/
theorem activeTripleEntry11_eq (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) (t : Fin M × Fin M × Fin h) :
    activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr t =
      let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr t
      wvec11 (encodeNatWord w t.1.val) (encodeNatWord w t.2.1.val) (encodeNatWord w t.2.2.val)
        (encodeNatWord w (rk 0)) (encodeNatWord w (rk 1))
        (encodeNatWord w (rk 2)) (encodeNatWord w (rk 3))
        (encodeNatWord w (rk 4)) (encodeNatWord w (rk 5))
        (encodeNatWord w (rk 6)) (encodeNatWord w (rk 7)) := by rfl

/-- Weight of an active triple `(I, J, q)` given its `isFirst` flag: sum of its 4 non-invariant
point-slice lengths plus `2 * h` for the subgrid's first triple (accounting for its `2 * h`
boundary entries). -/
@[expose] def tripleWeightVal (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) (t : Fin M × Fin M × Fin h) (isFirst : Bool) : ℕ :=
  let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr t
  (rk 1 - rk 0) + (rk 3 - rk 2) + (rk 5 - rk 4) + (rk 7 - rk 6) + (if isFirst then 2 * h else 0)

/-- Equational formula for `tripleWeightVal`. -/
theorem tripleWeightVal_eq (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) (t : Fin M × Fin M × Fin h) (isFirst : Bool) :
    tripleWeightVal G w M h n cutCol cutRow rowArr colArr t isFirst =
      (tripleRank8 G w M h n cutCol cutRow rowArr colArr t 1 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr t 0) +
        (tripleRank8 G w M h n cutCol cutRow rowArr colArr t 3 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr t 2) +
        (tripleRank8 G w M h n cutCol cutRow rowArr colArr t 5 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr t 4) +
        (tripleRank8 G w M h n cutCol cutRow rowArr colArr t 7 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr t 6) +
        (if isFirst then 2 * h else 0) := by rfl

/-- Canonical assigned active-triple list: pairs each `(t, isFirst)` from `markFirstRuns` over
`activeTripleList` with its bin-packed destination machine `dst : ℕ` (`< m`). -/
@[expose] noncomputable def assignedTripleList {h B_blk : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) (G M m b w n : ℕ)
    (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) : List (((Fin M × Fin M × Fin h) × Bool) × ℕ) :=
  let allT := activeTripleList hH hB σA' σB' G M
  let tagged := markFirstRuns (fun t : Fin M × Fin M × Fin h ↦ (t.1, t.2.1)) allT none
  let ws := tagged.map fun p ↦ tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2
  let sc := scanListExcl (· + ·) 0 ws
  let opts := (tagged.zip sc).map fun q ↦
    if q.1.2 then some (min (q.2.2 / (24 * b)) (m - 1)) else none
  let filled := (scanListIncl lastSomeOp none opts).map fun p ↦ p.2.getD 0
  tagged.zip filled

/-- Equational formula for `assignedTripleList`. -/
theorem assignedTripleList_eq {h B_blk : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) (G M m b w n : ℕ)
    (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3) :
    assignedTripleList hH hB σA' σB' G M m b w n cutCol cutRow rowArr colArr =
      let allT := activeTripleList hH hB σA' σB' G M
      let tagged := markFirstRuns (fun t : Fin M × Fin M × Fin h ↦ (t.1, t.2.1)) allT none
      let ws := tagged.map fun p ↦ tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2
      let sc := scanListExcl (· + ·) 0 ws
      let opts := (tagged.zip sc).map fun q ↦
        if q.1.2 then some (min (q.2.2 / (24 * b)) (m - 1)) else none
      let filled := (scanListIncl lastSomeOp none opts).map fun p ↦ p.2.getD 0
      tagged.zip filled := by rfl

/-- Thirteen-word fixed-width record `(I, J, q, isFirst, dst, r0Lo..c1Hi)` for each entry of
`assignedTripleList`. -/
@[expose] def assignedTripleEntry13 (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3)
    (item : ((Fin M × Fin M × Fin h) × Bool) × ℕ) : WVec w 13 :=
  let t := item.1.1; let isF := item.1.2; let dst := item.2
  let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr t
  wvec13 (encodeNatWord w t.1.val) (encodeNatWord w t.2.1.val) (encodeNatWord w t.2.2.val)
    (encodeNatWord w (if isF then 1 else 0)) (encodeNatWord w dst)
    (encodeNatWord w (rk 0)) (encodeNatWord w (rk 1))
    (encodeNatWord w (rk 2)) (encodeNatWord w (rk 3))
    (encodeNatWord w (rk 4)) (encodeNatWord w (rk 5))
    (encodeNatWord w (rk 6)) (encodeNatWord w (rk 7))

/-- Equational formula for `assignedTripleEntry13`. -/
theorem assignedTripleEntry13_eq (G w M h n : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3)
    (item : ((Fin M × Fin M × Fin h) × Bool) × ℕ) :
    assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr item =
      let t := item.1.1; let isF := item.1.2; let dst := item.2
      let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr t
      wvec13 (encodeNatWord w t.1.val) (encodeNatWord w t.2.1.val) (encodeNatWord w t.2.2.val)
        (encodeNatWord w (if isF then 1 else 0)) (encodeNatWord w dst)
        (encodeNatWord w (rk 0)) (encodeNatWord w (rk 1))
        (encodeNatWord w (rk 2)) (encodeNatWord w (rk 3))
        (encodeNatWord w (rk 4)) (encodeNatWord w (rk 5))
        (encodeNatWord w (rk 6)) (encodeNatWord w (rk 7)) := by rfl

/-- **Combinatorial load-balance theorem for `assignedTripleList`**:
1. Every entry's `dst` lies in `[0, m)`.
2. All active triples of the same subgrid `(I, J)` receive the **same** destination `dst(I, J)`,
   with exactly one triple marked `isFirst = true`.
3. Every destination machine `v : Fin m` receives total weight (all 4 point-slice counts plus
   `2 * h` per assigned subgrid) strictly less than `48 * b`, and global weight sum is at most
   `24 * (m * b)`. -/
theorem assignedTripleList_spec {h H G qG b w : ℕ}
    (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ) (hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c)
    (hn_w : (h :: cs_rest).prod * b + 1 < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hH : 0 < h := by omega
    have hB_blk : 0 < B_blk := Nat.mul_pos (prod_pos_of_ge_one cs_rest hcs1_rest) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let uP : Equiv.Perm (Fin n) := eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm)
    let rC : Fin n → Fin h := fun r ↦ rowColor σA' (eN r)
    let cC : Fin n → Fin h := fun c ↦ colColor σB' (eN c)
    let rowArr := sortedColorVec w uP rC
    let colArr := sortedColorVec w uP.symm cC
    let cutCol : Fin (M + 1) → Fin h → ℕ := fun J k ↦
      optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    let cutRow : Fin (M + 1) → Fin h → ℕ := fun I k ↦
      optCutFromCmp h (h * B_blk) (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k
    let assigned := assignedTripleList hH hB_blk σA' σB' G M m b w n cutCol cutRow rowArr colArr
    let wVal := fun item : ((Fin M × Fin M × Fin h) × Bool) × ℕ ↦
      tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2
    (assigned.map fun item ↦ item.1.1) = activeTripleList hH hB_blk σA' σB' G M ∧
    (∀ item ∈ assigned, item.2 < m) ∧
    (∀ item₁ ∈ assigned, ∀ item₂ ∈ assigned,
      item₁.1.1.1 = item₂.1.1.1 → item₁.1.1.2.1 = item₂.1.1.2.1 → item₁.2 = item₂.2) ∧
    (∀ (I J : Fin M), (∃ q : Fin h, (I, J, q) ∈ activeTripleList hH hB_blk σA' σB' G M) →
      ∃! item, item ∈ assigned ∧ item.1.1.1 = I ∧ item.1.1.2.1 = J ∧ item.1.2 = true) ∧
    (assigned.map wVal).sum ≤ 24 * n ∧
    (∀ v : Fin m, ((assigned.filter fun item ↦ decide (item.2 =
      v.val)).map wVal).sum < 48 * b) := by
  intro cs m n M B_blk hH hB_blk hEqN eN σA' σB' uP rC cC rowArr colArr cutCol cutRow assigned wVal
  classical
  have hm : 0 < m := prod_pos_of_ge_one cs fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hrest
    · omega
    · exact hcs1_rest c hrest
  have hMG : M * G = h * B_blk := by rw [← hEqN]; dsimp only [n, M]; rw [hbEq]; ring
  have hG_le_b : G ≤ b := by rw [hbEq]; exact Nat.le_mul_of_pos_left G hqG
  have h8qGhh : 8 * qG * h * h ≤ b := by
    have h1 : 8 * qG * h * h ≤ 2 * (qG + 1) * h * h * 4 := by
      have : 2 * (qG + 1) * h * h * 4 = 8 * qG * h * h + 8 * h * h := by ring
      omega
    have h2 : 2 * (qG + 1) * h * h * 4 ≤ 2 * (qG + 1) * h * h * H :=
      Nat.mul_le_mul_left _ hH4
    omega
  have hh_le_b : 2 * h ≤ b := by
    have h1 : 2 * h ≤ 8 * qG * h * h := by
      have hq1 : 1 ≤ qG := hqG
      have : 8 * 1 * h * 2 ≤ 8 * qG * h * h :=
        Nat.mul_le_mul (Nat.mul_le_mul_right h (Nat.mul_le_mul_left 8 hq1)) hh
      omega
    omega
  have hn_w' : n + 1 < 2 ^ w := hn_w
  have hM_w : M < 2 ^ w := by have := Nat.le_mul_of_pos_right M hG; omega
  have hh_w : h < 2 ^ w := by have : b ≤ n := Nat.le_mul_of_pos_left b hm; omega
  -- Exact cardinality interpretation of `tripleRank8` slices
  have hrk_card : ∀ (I J : Fin M) (q : Fin h), q.val + 1 < h →
      let t := (I, J, q)
      let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr t
      rk 1 - rk 0 = (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = q.val ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val r).card ∧
      rk 3 - rk 2 = (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = q.val + 1 ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val r).card ∧
      rk 5 - rk 4 = (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = q.val ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val c).card ∧
      rk 7 - rk 6 = (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = q.val + 1 ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val c).card := by
    intro I J q hq t rk
    let rLo := max (I.val * G) (cutCol J.succ q - 1)
    let rHi := max rLo (min ((I.val + 1) * G) (cutCol J.castSucc q))
    let cLo := max (J.val * G) (cutRow I.succ q - 1)
    let cHi := max cLo (min ((J.val + 1) * G) (cutRow I.castSucc q))
    have hrHi_le : rHi ≤ n := by
      have hIG0 : I.val * G ≤ (I.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
      have hIG : (I.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G I.isLt
      have hcut : cutCol J.succ q ≤ h * B_blk + 1 := optCutFromCmp_le ..
      dsimp only [rHi, rLo]; omega
    have hcHi_le : cHi ≤ n := by
      have hJG0 : J.val * G ≤ (J.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
      have hJG : (J.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G J.isLt
      have hcut : cutRow I.succ q ≤ h * B_blk + 1 := optCutFromCmp_le ..
      dsimp only [cHi, cLo]; omega
    have hr_iff : ∀ r : Fin n, (rLo ≤ r.val ∧ r.val < rHi) ↔
        RowPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val (eN r) := fun r ↦ by
      have hiff := rowPiercedInSubgrid_iff_cut hH hB_blk σA' σB' hG hMG q (I := I.val) J.isLt (eN r)
      dsimp only at hiff; rw [hiff]
      have hev : (eN r).val = r.val := rfl
      simp only [rLo, rHi, cutCol, Fin.val_castSucc, Fin.val_succ, hev]; omega
    have hc_iff : ∀ c : Fin n, (cLo ≤ c.val ∧ c.val < cHi) ↔
        ColPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val (eN c) := fun c ↦ by
      have hiff := colPiercedInSubgrid_iff_rowCut hH hB_blk σA' σB' hG hMG q (J := J.val) I.isLt
        (eN c)
      dsimp only at hiff; rw [hiff]
      have hev : (eN c).val = c.val := rfl
      simp only [cLo, cHi, cutRow, Fin.val_castSucc, Fin.val_succ, hev]; omega
    have hr0 := (sortedColorVec_slice_spec hh_w hn_w uP rC q (le_max_left _ _) hrHi_le).2.2.2.2
    have hr1 := (sortedColorVec_slice_spec hh_w hn_w uP rC ⟨q.val + 1, hq⟩
      (le_max_left _ _) hrHi_le).2.2.2.2
    have hc0 := (sortedColorVec_slice_spec hh_w hn_w uP.symm cC q (le_max_left _ _) hcHi_le).2.2.2.2
    have hc1 := (sortedColorVec_slice_spec hh_w hn_w uP.symm cC ⟨q.val + 1, hq⟩
      (le_max_left _ _) hcHi_le).2.2.2.2
    have hbij_r : ∀ colVal : Fin h,
        (Finset.univ.filter fun r : Fin n ↦ rC r = colVal ∧ rLo ≤ r.val ∧ r.val < rHi).card =
        (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = colVal.val ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val r).card := fun colVal ↦
      Finset.card_bij (fun r _ ↦ eN r)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨by rw [← hr.1], (hr_iff r).mp hr.2⟩)
        (fun _ _ _ _ h' ↦ eN.injective h')
        (fun r' hr' ↦ ⟨eN.symm r', by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          refine ⟨Fin.ext (by dsimp only [rC]; rw [eN.apply_symm_apply]; exact hr'.1),
            (hr_iff (eN.symm r')).mpr (by rw [eN.apply_symm_apply]; exact hr'.2)⟩,
          eN.apply_symm_apply r'⟩)
    have hbij_c : ∀ colVal : Fin h,
        (Finset.univ.filter fun c : Fin n ↦ cC c = colVal ∧ cLo ≤ c.val ∧ c.val < cHi).card =
        (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = colVal.val ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q I.val J.val c).card := fun colVal ↦
      Finset.card_bij (fun c _ ↦ eN c)
        (fun c hc ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact ⟨by rw [← hc.1], (hc_iff c).mp hc.2⟩)
        (fun _ _ _ _ h' ↦ eN.injective h')
        (fun c' hc' ↦ ⟨eN.symm c', by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
          refine ⟨Fin.ext (by dsimp only [cC]; rw [eN.apply_symm_apply]; exact hc'.1),
            (hc_iff (eN.symm c')).mpr (by rw [eN.apply_symm_apply]; exact hc'.2)⟩,
          eN.apply_symm_apply c'⟩)
    exact ⟨hr0.trans (hbij_r q), hr1.trans (hbij_r ⟨q.val + 1, hq⟩),
      hc0.trans (hbij_c q), hc1.trans (hbij_c ⟨q.val + 1, hq⟩)⟩
  -- Build non-empty `(I, J)` groups matching `activeTripleList`
  let allPairs : List (Fin M × Fin M) :=
    (List.finRange M).flatMap fun I ↦ (List.finRange M).map fun J ↦ (I, J)
  let groupOf : Fin M × Fin M → List (Fin M × Fin M × Fin h) := fun p ↦
    (List.finRange h).filterMap fun q ↦
      if q.val + 1 < h ∧ SubgridIntersected hH hB_blk σA' σB' G q p.1.val p.2.val then
        some (p.1, p.2, q) else none
  let neGroups : List ((Fin M × Fin M) × List (Fin M × Fin M × Fin h)) :=
    (allPairs.map fun p ↦ (p, groupOf p)).filter fun g ↦ decide (g.2 ≠ [])
  have hflat_groups : neGroups.flatMap Prod.snd = activeTripleList hH hB_blk σA' σB' G M := by
    have hfilt : ∀ l : List ((Fin M × Fin M) × List (Fin M × Fin M × Fin h)),
        (l.filter fun g ↦ decide (g.2 ≠ [])).flatMap Prod.snd = l.flatMap Prod.snd := fun l ↦ by
      induction l with
      | nil => rfl
      | cons g t ih =>
        simp only [List.filter_cons, List.flatMap_cons]
        by_cases hg : g.2 = []
        · simp only [hg, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.nil_append]; exact ih
        · simp only [hg, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.flatMap_cons, ih]
    have hfl_eq : neGroups.flatMap Prod.snd =
        (List.finRange M).flatMap fun I ↦ (List.finRange M).flatMap fun J ↦ groupOf (I, J) := by
      dsimp only [neGroups]; rw [hfilt, List.flatMap_map]
      dsimp only [allPairs]; rw [List.flatMap_assoc]
      refine List.flatMap_congr fun I _ ↦ by rw [List.flatMap_map]
    rw [hfl_eq]
    let fE := activeTripleEntry G w M h cutCol cutRow
    have hfE_inj : Function.Injective fE := fun t₁ t₂ hEq ↦ by
      have hl := congrArg WVec.toList hEq
      simp only [fE, activeTripleEntry_eq, wvec7_toList, List.cons.injEq] at hl
      have h1 := congrArg Fin.val hl.1
      have h2 := congrArg Fin.val hl.2.1
      have h3 := congrArg Fin.val hl.2.2.1
      rw [encodeNatWord_val (lt_trans t₁.1.isLt hM_w),
        encodeNatWord_val (lt_trans t₂.1.isLt hM_w)] at h1
      rw [encodeNatWord_val (lt_trans t₁.2.1.isLt hM_w),
        encodeNatWord_val (lt_trans t₂.2.1.isLt hM_w)] at h2
      rw [encodeNatWord_val (lt_trans t₁.2.2.isLt hh_w),
        encodeNatWord_val (lt_trans t₂.2.2.isLt hh_w)] at h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
    have hpw_fin : ∀ k : ℕ, (List.finRange k).Pairwise (· < ·) := fun k ↦
      List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simp only [List.getElem_finRange]; exact h
    have hlt_fE : ∀ t₁ t₂ : Fin M × Fin M × Fin h,
        (t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1) ∨
          (t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ t₁.2.2 < t₂.2.2)) → fE t₁ < fE t₂ := fun t₁ t₂ ho ↦ by
      apply wvec7_lt_of_prefix3
      have hltW : ∀ {a b : ℕ}, a < b → b < 2 ^ w → encodeNatWord w a < encodeNatWord w b := by
        intro a b hab hb; change (encodeNatWord w a).val < (encodeNatWord w b).val
        rw [encodeNatWord_val (lt_trans hab hb), encodeNatWord_val hb]; exact hab
      rcases ho with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (hltW h1 (lt_trans t₂.1.isLt hM_w))
      · exact Or.inr (Or.inl ⟨by rw [h1], hltW h2 (lt_trans t₂.2.1.isLt hM_w)⟩)
      · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2], hltW h3 (lt_trans t₂.2.2.isLt hh_w)⟩)
    have hpw_lhs : (((List.finRange M).flatMap fun I ↦
        (List.finRange M).flatMap fun J ↦ groupOf (I, J)).map fE).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {t₁ t₂} h ↦ hlt_fE t₁ t₂ h) ?_
      refine List.pairwise_flatMap.mpr ⟨fun I _ ↦ ?_, ?_⟩
      · refine List.pairwise_flatMap.mpr ⟨fun J _ ↦ ?_, ?_⟩
        · have hfm : ∀ l : List (Fin h), l.Pairwise (· < ·) →
              (l.filterMap fun q ↦ if q.val + 1 < h ∧ SubgridIntersected hH hB_blk σA' σB' G q
                I.val J.val then some (I, J, q) else none).Pairwise (fun t₁ t₂ ↦
                t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1) ∨
                  (t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ t₁.2.2 < t₂.2.2)) := by
            intro l hl; induction l with
            | nil => simp
            | cons q tl ih =>
              rcases List.pairwise_cons.mp hl with ⟨hq, htl⟩
              simp only [List.filterMap_cons]; split_ifs
              · refine List.pairwise_cons.mpr ⟨fun t ht ↦ ?_, ih htl⟩
                rcases List.mem_filterMap.mp ht with ⟨q', hq'm, hq'e⟩
                split_ifs at hq'e; simp only [Option.some.injEq] at hq'e; subst hq'e
                exact Or.inr (Or.inr ⟨rfl, rfl, hq q' hq'm⟩)
              · exact ih htl
          exact hfm _ (hpw_fin h)
        · refine (hpw_fin M).imp fun {J₁ J₂} hJ t₁ ht₁ t₂ ht₂ ↦ ?_
          rcases List.mem_filterMap.mp ht₁ with ⟨q₁, _, hq1⟩
          rcases List.mem_filterMap.mp ht₂ with ⟨q₂, _, hq2⟩
          split_ifs at hq1 hq2; simp only [Option.some.injEq] at hq1 hq2
          subst hq1 hq2; exact Or.inr (Or.inl ⟨rfl, hJ⟩)
      · refine (hpw_fin M).imp fun {I₁ I₂} hI t₁ ht₁ t₂ ht₂ ↦ ?_
        dsimp only [groupOf] at ht₁ ht₂
        simp only [List.mem_flatMap, List.mem_filterMap] at ht₁ ht₂
        rcases ht₁ with ⟨J₁, _, q₁, _, hq1⟩; rcases ht₂ with ⟨J₂, _, q₂, _, hq2⟩
        split_ifs at hq1 hq2; simp only [Option.some.injEq] at hq1 hq2
        subst hq1 hq2; exact Or.inl hI
    have hnodup_lhs : ((List.finRange M).flatMap fun I ↦
        (List.finRange M).flatMap fun J ↦ groupOf (I, J)).Nodup :=
      List.Nodup.of_map fE (hpw_lhs.imp ne_of_lt)
    have hperm_lr : ((List.finRange M).flatMap fun I ↦
        (List.finRange M).flatMap fun J ↦ groupOf (I, J)).Perm
        (activeTripleList hH hB_blk σA' σB' G M) := by
      refine (List.perm_ext_iff_of_nodup hnodup_lhs
        (activeTripleList_nodup hH hB_blk σA' σB' G M)).mpr fun ⟨I, J, q⟩ ↦ ?_
      rw [mem_activeTripleList_iff]
      simp only [groupOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      constructor
      · rintro ⟨I', J', q', hq'⟩
        split_ifs at hq' with hc; simp only [Option.some.injEq] at hq'
        rcases Prod.mk.inj hq' with ⟨rfl, hJq⟩; rcases Prod.mk.inj hJq with ⟨rfl, rfl⟩; exact hc
      · intro hc; exact ⟨I, J, q, by simp [hc]⟩
    have hmap_eq : (((List.finRange M).flatMap fun I ↦
        (List.finRange M).flatMap fun J ↦ groupOf (I, J)).map fE) =
        (activeTripleList hH hB_blk σA' σB' G M).map fE :=
      (hperm_lr.map fE).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (hpw_lhs.imp le_of_lt)
        ((pairwise_lt_map_activeTripleEntry hH hB_blk hM_w hh_w σA' σB' cutCol cutRow).imp
          le_of_lt)
    exact List.map_injective_iff.mpr hfE_inj hmap_eq
  have hnodup_pairs : allPairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun I _ ↦ (List.nodup_finRange M).map fun _ _ h' ↦
      (Prod.mk.inj h').2, ?_⟩
    refine (List.nodup_finRange M).imp_of_mem fun {I₁ I₂} _ _ hne x hx1 hx2 ↦ ?_
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hnodup_ne : (neGroups.map Prod.fst).Nodup := by
    have hsub : (neGroups.map Prod.fst).Sublist allPairs := by
      have h1 : (allPairs.map fun p ↦ (p, groupOf p)).map Prod.fst = allPairs := by
        rw [List.map_map]; exact List.map_id' allPairs
      rw [← h1]; exact (List.filter_sublist).map Prod.fst
    exact hnodup_pairs.sublist hsub
  have hconst_ne : ∀ g ∈ neGroups, g.2 ≠ [] ∧ ∀ a ∈ g.2, (a.1, a.2.1) = g.1 := by
    intro g hg
    rcases List.mem_filter.mp hg with ⟨hm', hne'⟩
    rcases List.mem_map.mp hm' with ⟨p, _, rfl⟩
    refine ⟨of_decide_eq_true hne', fun a ha ↦ ?_⟩
    rcases List.mem_filterMap.mp ha with ⟨q, _, hq⟩
    split_ifs at hq with hc
    simp only [Option.some.injEq] at hq; subst hq; rfl
  let gLists := neGroups.map Prod.snd
  let wFn : (Fin M × Fin M × Fin h) → Bool → ℕ :=
    tripleWeightVal G w M h n cutCol cutRow rowArr colArr
  let gW : List (Fin M × Fin M × Fin h) → ℕ := fun g ↦
    match g with | [] => 0 | x :: xs => wFn x true + (xs.map fun y ↦ wFn y false).sum
  -- Rewrite `assigned` using `markFirstRuns_groups` and `grouped_scan_fill_eq`
  have hmark := markFirstRuns_groups (fun t : Fin M × Fin M × Fin h ↦ (t.1, t.2.1))
    neGroups hconst_ne hnodup_ne none (fun _ h ↦ nomatch h)
  rw [hflat_groups] at hmark
  have hfill := grouped_scan_fill_eq m (24 * b) wFn gLists
    (fun l hl ↦ by rcases List.mem_map.mp hl with ⟨g, hg, rfl⟩; exact (hconst_ne g hg).1) 0 none
  have hmark_eq : markFirstRuns (fun t : Fin M × Fin M × Fin h ↦ (t.1, t.2.1))
      (activeTripleList hH hB_blk σA' σB' G M) none =
      gLists.flatMap fun g ↦ match g with | [] => [] | x :: xs => (x, true) :: xs.map (fun y ↦ (y,
        false)) := by
    rw [hmark]; dsimp only [gLists]; rw [List.flatMap_map]
    refine List.flatMap_congr fun g _ ↦ by cases g.2 <;> rfl
  have hass_eq : assigned =
      (gLists.zip (scanListExcl (· + ·) 0 (gLists.map gW))).flatMap fun p ↦
        let dst := min (p.2.2 / (24 * b)) (m - 1)
        match p.1 with
        | [] => []
        | x :: xs => ((x, true), dst) :: xs.map fun y ↦ ((y, false), dst) := by
    let tagged0 := markFirstRuns (fun t : Fin M × Fin M × Fin h ↦ (t.1, t.2.1))
      (activeTripleList hH hB_blk σA' σB' G M) none
    let opts0 := (tagged0.zip (scanListExcl (· + ·) 0 (tagged0.map fun p ↦ wFn p.1 p.2))).map
      fun q ↦ if q.1.2 then some (min (q.2.2 / (24 * b)) (m - 1)) else none
    have hmap_getD : assigned =
        (tagged0.zip ((scanListIncl lastSomeOp none opts0).map Prod.snd)).map
          fun p ↦ (p.1, p.2.getD 0) := by
      dsimp only [assigned, assignedTripleList, tagged0, opts0, wFn]
      have hsub : (scanListIncl lastSomeOp none opts0).map (fun p ↦ p.2.getD 0) =
          ((scanListIncl lastSomeOp none opts0).map Prod.snd).map
            (fun o : Option ℕ ↦ o.getD 0) := by
        rw [List.map_map]; rfl
      rw [hsub, List.zip_map_right]; rfl
    rw [hmap_getD]
    have hzip_eq : tagged0.zip ((scanListIncl lastSomeOp none opts0).map Prod.snd) =
        (gLists.zip (scanListExcl (· + ·) 0 (gLists.map gW))).flatMap fun p ↦
          let dst := some (min (p.2.2 / (24 * b)) (m - 1))
          match p.1 with
          | [] => []
          | x :: xs => ((x, true), dst) :: xs.map fun y ↦ ((y, false), dst) := by
      dsimp only [tagged0, opts0]
      let F : List ((Fin M × Fin M × Fin h) × Bool) →
          List (((Fin M × Fin M × Fin h) × Bool) × Option ℕ) := fun tg ↦
        tg.zip ((scanListIncl lastSomeOp none ((tg.zip (scanListExcl (· + ·) 0
          (tg.map fun p ↦ wFn p.1 p.2))).map fun q ↦
            if q.1.2 then some (min (q.2.2 / (24 * b)) (m - 1)) else none)).map Prod.snd)
      have hfill' := hfill
      dsimp only [] at hfill'
      refine Eq.trans (congrArg F (hmark_eq.trans (List.flatMap_congr fun g _ ↦ by
        cases g <;> rfl))) (hfill'.trans ?_)
      exact congrArg₂ List.flatMap (funext fun p ↦ by cases p.1 <;> rfl)
        (congrArg (fun l ↦ gLists.zip (scanListExcl (· + ·) 0 l))
          (List.map_congr_left fun g _ ↦ by cases g <;> rfl))
    rw [hzip_eq, List.map_flatMap]
    refine List.flatMap_congr fun p _ ↦ ?_
    cases p.1 with
    | nil => rfl
    | cons x xs => simp [List.map_map]
  -- Bound each group weight `gW g ≤ 24 * b` and total sum `≤ 24 * n`
  have hgW_eq_sum : ∀ p : Fin M × Fin M, groupOf p ≠ [] →
      gW (groupOf p) = (∑ q : Fin h, if q.val + 1 < h then
        (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = q.val ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val r).card +
        (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = q.val + 1 ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val r).card +
        (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = q.val ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val c).card +
        (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = q.val + 1 ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val c).card
      else 0) + 2 * h := by
    intro p hpne
    have hsplit_gW : ∀ l : List (Fin M × Fin M × Fin h), l ≠ [] →
        gW l = (l.map fun t ↦ wFn t false).sum + 2 * h := fun l hl ↦ by
      cases l with
      | nil => exact absurd rfl hl
      | cons x xs =>
        dsimp only [gW, wFn, tripleWeightVal]; simp only [↓reduceIte, Bool.false_eq_true, add_zero,
          List.map_cons, List.sum_cons]; omega
    rw [hsplit_gW _ hpne]; congr 1
    have hmap_sum : ((groupOf p).map fun t ↦ wFn t false).sum =
        ∑ q : Fin h, if q.val + 1 < h ∧ SubgridIntersected hH hB_blk σA' σB' G q p.1.val p.2.val
          then wFn (p.1, p.2, q) false else 0 := by
      have haux : ∀ l : List (Fin h),
          ((l.filterMap fun q ↦
            if q.val + 1 < h ∧ SubgridIntersected hH hB_blk σA' σB' G q p.1.val p.2.val then
              some (p.1, p.2, q) else none).map fun t ↦ wFn t false).sum =
          (l.map fun q ↦
            if q.val + 1 < h ∧ SubgridIntersected hH hB_blk σA' σB' G q p.1.val p.2.val then
              wFn (p.1, p.2, q) false else 0).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons q tl ih =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          split_ifs <;> simp [ih]
      dsimp only [groupOf]; rw [haux]
      rw [← List.sum_toFinset _ (List.nodup_finRange h), List.toFinset_finRange]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.val + 1 < h
    · by_cases hint : SubgridIntersected hH hB_blk σA' σB' G q p.1.val p.2.val
      · simp only [hq, hint, and_self, ↓reduceIte]
        have hcs := hrk_card p.1 p.2 q hq
        dsimp only [wFn, tripleWeightVal]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
      · simp only [hq, hint, and_false, ↓reduceIte]
        have hzero_r : ∀ off : ℕ, (Finset.univ.filter fun r : Fin (h * B_blk) ↦
            (rowColor σA' r).val = q.val + off ∧
              RowPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val r).card = 0 := fun off ↦ by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ hr
          rcases (rowPiercedInSubgrid_def ..).mp hr.2 with ⟨c, hin, hp⟩
          exact hint (subgridIntersected_of_inSubgrid_pierced hH hB_blk σA' σB' hin hp)
        have hzero_c : ∀ off : ℕ, (Finset.univ.filter fun c : Fin (h * B_blk) ↦
            (colColor σB' c).val = q.val + off ∧
              ColPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val c).card = 0 := fun off ↦ by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _ hc
          rcases (colPiercedInSubgrid_def ..).mp hc.2 with ⟨r, hin, hp⟩
          exact hint (subgridIntersected_of_inSubgrid_pierced hH hB_blk σA' σB' hin hp)
        have hr0 := hzero_r 0; simp only [Nat.add_zero] at hr0
        have hc0 := hzero_c 0; simp only [Nat.add_zero] at hc0
        rw [hr0, hzero_r 1, hc0, hzero_c 1]
    · simp [hq]
  have hgW_le : ∀ w' ∈ gLists.map gW, w' ≤ 24 * b := by
    intro w' hw'
    rcases List.mem_map.mp hw' with ⟨l, hl, rfl⟩
    rcases List.mem_map.mp hl with ⟨g, hg, rfl⟩
    rcases List.mem_filter.mp hg with ⟨hm', hne'⟩
    rcases List.mem_map.mp hm' with ⟨p, _, rfl⟩
    rw [hgW_eq_sum p (of_decide_eq_true hne')]
    have hpt := subgrid_point_weight_le hH hB_blk σA' σB' G p.1.val p.2.val
    omega
  have hgW_sum_le : (gLists.map gW).sum ≤ m * (24 * b) := by
    have hne_len : gLists.length ≤ (h - 1) * (2 * M - 1) := by
      have hle : gLists.length ≤ (gLists.flatten).length := by
        have haux : ∀ ls : List (List (Fin M × Fin M × Fin h)),
            (∀ l ∈ ls, l ≠ []) → ls.length ≤ ls.flatten.length := by
          intro ls hls; induction ls with
          | nil => simp
          | cons l t ih =>
            have hl : 1 ≤ l.length := List.length_pos_of_ne_nil (hls l List.mem_cons_self)
            have ht := ih fun x hx ↦ hls x (List.mem_cons_of_mem l hx)
            simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
        exact haux gLists fun l hl ↦ by
          rcases List.mem_map.mp hl with ⟨g, hg, rfl⟩; exact (hconst_ne g hg).1
      have hfl : gLists.flatten = activeTripleList hH hB_blk σA' σB' G M := by
        rw [← hflat_groups]; dsimp only [gLists]; rw [← List.flatMap_def]
      rw [hfl] at hle
      exact le_trans hle (activeTripleList_length_le hH hB_blk σA' σB' G M)
    let ptsOf : Fin M × Fin M → ℕ := fun p ↦
      ∑ q : Fin h, if q.val + 1 < h then
        (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = q.val ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val r).card +
        (Finset.univ.filter fun r : Fin (h * B_blk) ↦
          (rowColor σA' r).val = q.val + 1 ∧
            RowPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val r).card +
        (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = q.val ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val c).card +
        (Finset.univ.filter fun c : Fin (h * B_blk) ↦
          (colColor σB' c).val = q.val + 1 ∧
            ColPiercedInSubgrid hH hB_blk σA' σB' G q p.1.val p.2.val c).card
      else 0
    have hsum_eq : (gLists.map gW).sum =
        ((neGroups.map Prod.fst).map ptsOf).sum + 2 * h * gLists.length := by
      have haux : ∀ l : List ((Fin M × Fin M) × List (Fin M × Fin M × Fin h)),
          (∀ g ∈ l, g.2 = groupOf g.1 ∧ g.2 ≠ []) →
          ((l.map Prod.snd).map gW).sum = ((l.map Prod.fst).map ptsOf).sum + 2 * h * l.length := by
        intro l hl; induction l with
        | nil => simp
        | cons g t ih =>
          rcases hl g List.mem_cons_self with ⟨hg1, hg2⟩
          have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem g hx)
          simp only [List.map_cons, List.sum_cons, List.length_cons, ht, hg1,
            hgW_eq_sum g.1 (hg1 ▸ hg2)]
          ring
      have hlen : gLists.length = neGroups.length := List.length_map ..
      rw [hlen]
      exact haux neGroups fun g hg ↦ by
        rcases List.mem_filter.mp hg with ⟨hm', hne'⟩
        rcases List.mem_map.mp hm' with ⟨p, _, rfl⟩
        exact ⟨rfl, of_decide_eq_true hne'⟩
    have hpts_le : ((neGroups.map Prod.fst).map ptsOf).sum ≤
        4 * (4 * (h * B_blk) + 2 * (h - 1) * (2 * M - 1)) := by
      have h1 : ((neGroups.map Prod.fst).map ptsOf).sum =
          ∑ p ∈ (neGroups.map Prod.fst).toFinset, ptsOf p :=
        (List.sum_toFinset _ hnodup_ne).symm
      rw [h1]
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) ?_
      exact sum_all_subgrid_points_le hH hB_blk σA' σB' G M
    have htail_le : (8 + 2 * h) * ((h - 1) * (2 * M - 1)) ≤ 2 * n := by
      have h1 : 8 + 2 * h ≤ 6 * h := by omega
      have h2 : (8 + 2 * h) * (h - 1) ≤ 6 * h * h := by
        calc (8 + 2 * h) * (h - 1) ≤ (6 * h) * h := Nat.mul_le_mul h1 (by omega)
          _ = 6 * h * h := by ring
      have h3 : (8 + 2 * h) * ((h - 1) * (2 * M - 1)) ≤ (6 * h * h) * (2 * M) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul h2 (by omega)
      have h4 : (6 * h * h) * (2 * M) = m * (12 * qG * h * h) := by dsimp only [M]; ring
      have h5 : 12 * qG * h * h ≤ 2 * b := by
        have h12 : 12 * qG * h * h ≤ 16 * qG * h * h :=
          Nat.mul_le_mul_right h (Nat.mul_le_mul_right h (Nat.mul_le_mul_right qG (by omega)))
        have h16 : 16 * qG * h * h = 2 * (8 * qG * h * h) := by ring
        omega
      have h6 : m * (12 * qG * h * h) ≤ m * (2 * b) := Nat.mul_le_mul_left m h5
      have h7 : m * (2 * b) = 2 * n := by dsimp only [n]; ring
      omega
    have h2h : 2 * h * gLists.length ≤ 2 * h * ((h - 1) * (2 * M - 1)) :=
      Nat.mul_le_mul_left _ hne_len
    have hexp : 4 * (4 * (h * B_blk) + 2 * (h - 1) * (2 * M - 1)) +
        2 * h * ((h - 1) * (2 * M - 1)) =
        16 * n + (8 + 2 * h) * ((h - 1) * (2 * M - 1)) := by rw [← hEqN]; ring
    have hm24 : m * (24 * b) = 24 * n := by dsimp only [n]; ring
    omega
  -- Now prove all 6 conjuncts cleanly from `hass_eq`!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) projection recovers `activeTripleList`
    rw [hass_eq, List.map_flatMap, ← hflat_groups]
    have haux : ∀ (l : List (List (Fin M × Fin M × Fin h) × (ℕ × ℕ))),
        (l.flatMap fun p ↦ (match p.1 with
          | [] => []
          | x :: xs => ((x, true), min (p.2.2 / (24 * b)) (m - 1)) ::
              xs.map fun y ↦ ((y, false), min (p.2.2 / (24 * b)) (m - 1))).map
          fun item : ((Fin M × Fin M × Fin h) × Bool) × ℕ ↦ item.1.1) =
        (l.map Prod.fst).flatten := fun l ↦ by
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
        cases p.1 with
        | nil => rfl
        | cons x xs =>
          simp only [List.map_cons, List.map_map]
          congr 2
          exact (List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id' xs)
    rw [haux, List.map_fst_zip (by simp [scanListExcl_length])]
    dsimp only [gLists]; rw [← List.flatMap_def]
  · -- (2) `dst < m`
    intro item hitem; rw [hass_eq] at hitem
    rcases List.mem_flatMap.mp hitem with ⟨p, _, hp⟩
    cases hpl : p.1 with
    | nil => simp [hpl] at hp
    | cons x xs =>
      simp only [hpl, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨_, _, rfl⟩ <;> exact Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  · -- (3) same `(I, J)` gets same `dst`
    intro item₁ h1 item₂ h2 hI hJ
    rw [hass_eq] at h1 h2
    rcases List.mem_flatMap.mp h1 with ⟨p₁, hp₁, hm₁⟩
    rcases List.mem_flatMap.mp h2 with ⟨p₂, hp₂, hm₂⟩
    have hmem_of : ∀ {p : List (Fin M × Fin M × Fin h) × (ℕ × ℕ)} {it},
        it ∈ (match p.1 with
          | [] => []
          | x :: xs => ((x, true), min (p.2.2 / (24 * b)) (m - 1)) ::
              xs.map fun y ↦ ((y, false), min (p.2.2 / (24 * b)) (m - 1))) →
        it.1.1 ∈ p.1 ∧ it.2 = min (p.2.2 / (24 * b)) (m - 1) := by
      intro p it hit
      cases hp : p.1 with
      | nil => simp [hp] at hit
      | cons x xs =>
        simp only [hp, List.mem_cons, List.mem_map] at hit
        rcases hit with rfl | ⟨y, hy, rfl⟩
        · exact ⟨List.mem_cons_self, rfl⟩
        · exact ⟨List.mem_cons_of_mem x hy, rfl⟩
    rcases hmem_of hm₁ with ⟨hin1, hd1⟩
    rcases hmem_of hm₂ with ⟨hin2, hd2⟩
    rw [hd1, hd2]
    -- Show `p₁ = p₂` via index equality in `gLists.zip sc`
    rcases List.mem_iff_getElem.mp hp₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases List.mem_iff_getElem.mp hp₂ with ⟨idx₂, hidx₂, rfl⟩
    have hlen_z : (gLists.zip (scanListExcl (· + ·) 0 (gLists.map gW))).length =
      neGroups.length := by
      simp [gLists, scanListExcl_length]
    have hi1 : idx₁ < neGroups.length := by omega
    have hi2 : idx₂ < neGroups.length := by omega
    have hk1 : (item₁.1.1.1, item₁.1.1.2.1) = neGroups[idx₁].1 := by
      have hmem := (hconst_ne neGroups[idx₁] (List.getElem_mem hi1)).2 item₁.1.1
      simp only [List.getElem_zip, gLists, List.getElem_map] at hin1
      exact hmem hin1
    have hk2 : (item₂.1.1.1, item₂.1.1.2.1) = neGroups[idx₂].1 := by
      have hmem := (hconst_ne neGroups[idx₂] (List.getElem_mem hi2)).2 item₂.1.1
      simp only [List.getElem_zip, gLists, List.getElem_map] at hin2
      exact hmem hin2
    have hpair_eq : neGroups[idx₁].1 = neGroups[idx₂].1 := by
      rw [← hk1, ← hk2, hI, hJ]
    have hidx_eq : idx₁ = idx₂ := by
      have hinj := List.nodup_iff_injective_getElem.mp hnodup_ne
      have hfin : (⟨idx₁, by simp [hi1]⟩ : Fin (neGroups.map Prod.fst).length) =
          ⟨idx₂, by simp [hi2]⟩ := hinj (by simp [hpair_eq])
      exact congrArg Fin.val hfin
    subst hidx_eq; rfl
  · -- (4) unique `isFirst = true` entry per active `(I, J)`
    intro I J ⟨q, hq⟩
    have hg_ne : groupOf (I, J) ≠ [] := by
      intro hempty
      have hmem : (I, J, q) ∈ groupOf (I, J) := by
        rw [mem_activeTripleList_iff] at hq
        exact List.mem_filterMap.mpr ⟨q, List.mem_finRange q, by simp [hq]⟩
      rw [hempty] at hmem; cases hmem
    have hmem_ne : ((I, J), groupOf (I, J)) ∈ neGroups := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(I, J), ?_, rfl⟩, decide_eq_true hg_ne⟩
      exact List.mem_flatMap.mpr ⟨I, List.mem_finRange I, List.mem_map.mpr ⟨J, List.mem_finRange J,
        rfl⟩⟩
    rcases List.mem_iff_getElem.mp hmem_ne with ⟨idx, hidx, hne_get⟩
    have hlen_z : (gLists.zip (scanListExcl (· + ·) 0 (gLists.map gW))).length =
      neGroups.length := by
      simp [gLists, scanListExcl_length]
    let p₀ := (gLists.zip (scanListExcl (· + ·) 0 (gLists.map gW)))[idx]'(by omega)
    have hp₀_fst : p₀.1 = groupOf (I, J) := by
      dsimp only [p₀]; simp only [List.getElem_zip, gLists, List.getElem_map, hne_get]
    cases hgl : groupOf (I, J) with
    | nil => exact absurd hgl hg_ne
    | cons x xs =>
      have hxIJ : (x.1, x.2.1) = (I, J) := by
        have hxmem : x ∈ groupOf (I, J) := by rw [hgl]; exact List.mem_cons_self
        have := (hconst_ne ((I, J), groupOf (I, J)) hmem_ne).2 x hxmem; exact this
      refine ⟨((x, true), min (p₀.2.2 / (24 * b)) (m - 1)), ?_, ?_⟩
      · refine ⟨?_, (Prod.mk.inj hxIJ).1, (Prod.mk.inj hxIJ).2, rfl⟩
        rw [hass_eq]; refine List.mem_flatMap.mpr ⟨p₀, List.getElem_mem _, ?_⟩
        rw [hp₀_fst, hgl]; exact List.mem_cons_self
      · rintro item ⟨hmem, hI', hJ', hF'⟩
        rw [hass_eq] at hmem
        rcases List.mem_flatMap.mp hmem with ⟨p, hp, hpit⟩
        rcases List.mem_iff_getElem.mp hp with ⟨idx', hidx', rfl⟩
        have hi' : idx' < neGroups.length := by omega
        cases hpl : neGroups[idx'].2 with
        | nil => exact absurd hpl (hconst_ne neGroups[idx'] (List.getElem_mem hi')).1
        | cons y ys =>
          have hp1 : ((gLists.zip (scanListExcl (· + ·) 0 (gLists.map gW)))[idx']'hidx').1 =
            y :: ys := by
            simp only [List.getElem_zip, gLists, List.getElem_map, hpl]
          rw [hp1] at hpit
          simp only [List.mem_cons, List.mem_map] at hpit
          rcases hpit with rfl | ⟨_, _, rfl⟩
          · have hyIJ : (y.1, y.2.1) = neGroups[idx'].1 :=
              (hconst_ne neGroups[idx']
                (List.getElem_mem hi')).2 y (by rw [hpl]; exact List.mem_cons_self)
            have hpair_eq : neGroups[idx'].1 = neGroups[idx].1 := by
              rw [← hyIJ, hI', hJ', hne_get]
            have hidx_eq : idx' = idx := by
              have hinj := List.nodup_iff_injective_getElem.mp hnodup_ne
              exact congrArg Fin.val (hinj (a₁ := ⟨idx', by simp [hi']⟩) (a₂ :=
                ⟨idx, by simp [hidx]⟩)
                (by simp [hpair_eq]))
            subst hidx_eq
            have hxy : y = x := by
              have : y :: ys = x :: xs := by rw [← hpl, hne_get, hgl]
              exact (List.cons.inj this).1
            subst hxy; rfl
          · cases hF'
  · -- (5) global weight sum `≤ 24 * n`
    have hsum_ass : (assigned.map wVal).sum = (gLists.map gW).sum := by
      rw [hass_eq, List.map_flatMap, list_sum_flatMap]
      have haux : ∀ l : List (List (Fin M × Fin M × Fin h) × (ℕ × ℕ)),
          (l.map fun p ↦ ((match p.1 with
            | [] => []
            | x :: xs => ((x, true), min (p.2.2 / (24 * b)) (m - 1)) ::
                xs.map fun y ↦ ((y, false), min (p.2.2 / (24 * b)) (m - 1))).map wVal).sum).sum =
          ((l.map Prod.fst).map gW).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          cases p.1 with
          | nil => rfl
          | cons x xs => simp only [gW, wVal, wFn, List.map_cons, List.sum_cons, List.map_map]; rfl
      rw [haux, List.map_fst_zip (by simp [scanListExcl_length])]
    rw [hsum_ass]
    have hm24 : m * (24 * b) = 24 * n := by dsimp only [n]; ring
    omega
  · -- (6) per-machine load `< 48 * b` via `prefixBinPack_load_lt`
    intro v
    have hfilt_sum : ((assigned.filter fun item ↦ decide (item.2 = v.val)).map wVal).sum =
        (((scanListExcl (· + ·) 0 (gLists.map gW)).filter
          fun p ↦ decide (min (p.2 / (24 * b)) (m - 1) = v.val)).map Prod.fst).sum := by
      rw [hass_eq, List.filter_flatMap, List.map_flatMap, list_sum_flatMap]
      have haux : ∀ (l : List (List (Fin M × Fin M × Fin h))) (acc : ℕ),
          ((l.zip (scanListExcl (· + ·) acc (l.map gW))).map fun p ↦
            (((match p.1 with
              | [] => []
              | x :: xs => ((x, true), min (p.2.2 / (24 * b)) (m - 1)) ::
                  xs.map fun y ↦ ((y, false), min (p.2.2 / (24 * b)) (m - 1))).filter
                fun item : ((Fin M × Fin M × Fin h) × Bool) × ℕ ↦
                  decide (item.2 = v.val)).map wVal).sum).sum =
          (((scanListExcl (· + ·) acc (l.map gW)).filter
            fun p ↦ decide (min (p.2 / (24 * b)) (m - 1) = v.val)).map Prod.fst).sum := by
        intro l; induction l with
        | nil => intro _; simp [scanListExcl_nil]
        | cons g t ih =>
          intro acc
          simp only [List.map_cons, scanListExcl_cons, List.zip_cons_cons, List.sum_cons,
            List.filter_cons, ih]
          by_cases hdst : min (acc / (24 * b)) (m - 1) = v.val
          · simp only [hdst, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
            congr 1
            cases g with
            | nil => simp [gW]
            | cons x xs =>
              have hfl : (xs.map fun y ↦ ((y, false), v.val)).filter
                  (fun item : ((Fin M × Fin M × Fin h) × Bool) × ℕ ↦ decide (item.2 = v.val)) =
                  xs.map fun y ↦ ((y, false), v.val) :=
                List.filter_eq_self.mpr fun it hit ↦ by
                  rcases List.mem_map.mp hit with ⟨_, _, rfl⟩; simp
              rw [List.filter_cons, hfl]
              simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
                List.map_map, gW, wVal, wFn]
              rfl
          · simp only [hdst, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h0 : (((match g with
                | [] => []
                | x :: xs => ((x, true), min (acc / (24 * b)) (m - 1)) ::
                    xs.map fun y ↦ ((y, false), min (acc / (24 * b)) (m - 1))).filter
                  fun item : ((Fin M × Fin M × Fin h) × Bool) × ℕ ↦
                    decide (item.2 = v.val)).map wVal).sum = 0 := by
              cases g with
              | nil => simp
              | cons x xs =>
                have hfl : (xs.map fun y ↦ ((y, false), min (acc / (24 * b)) (m - 1))).filter
                    (fun item : ((Fin M × Fin M × Fin h) × Bool) × ℕ ↦ decide (item.2 = v.val)) =
                    [] :=
                  List.filter_eq_nil_iff.mpr fun it hit ↦ by
                    rcases List.mem_map.mp hit with ⟨_, _, rfl⟩; simp [hdst]
                rw [List.filter_cons, hfl]; simp [hdst]
            rw [h0, Nat.zero_add]
      exact haux gLists 0
    rw [hfilt_sum]
    have hbp := prefixBinPack_load_lt (C :=
      24 * b) hm (by omega) (gLists.map gW) hgW_le hgW_sum_le v
    simpa only [show 2 * (24 * b) = 48 * b by ring] using hbp

end AssignSubgridsSpec

end Papers.arxiv_2404_13486
