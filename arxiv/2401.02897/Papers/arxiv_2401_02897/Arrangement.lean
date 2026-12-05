module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.ArrangementInsert

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incremental `O(N²)` Line Arrangement Construction and Sub-Edge Chain Walking

This module assembles the incremental line-arrangement algorithms `extendArrangementM`,
`buildArrangementM`, and `buildTwoLayerArrangementM` on top of `insertLineM`, together with the
`walkSubChainM` sub-edge walker for scanning a coarse arrangement `A(L₁)` inside a refined
arrangement `A(L₁ ++ L₂)`.

## Main definitions

- `extendArrangementM`: inserts a list of lines incrementally into an existing arrangement.
- `buildArrangementM`: builds `A(L)` inside a valid bounding box in `O(|L|²)` time.
- `buildTwoLayerArrangementM`: builds `A(L₁)` and its refinement `A(L₁ ++ L₂)` in a shared box.
- `walkSubChainM`: traverses the sub-edge refinement chain of a coarse half-edge `e` in
  `A(L₁ ++ L₂)`, stopping at `splitBy < minIdx` so earlier `L₁`-splits are never followed.
- `MultiRefinesWith` / `MultiRefines`: multi-step refinement invariant between `A(L₁)` and
  `A(L₁ ++ L₂)`.

## Main results

- `extendArrangementM_spec`: correctness, `MultiRefines`, size bounds, and
  `O((|L₁| + |L₂|) * |L₂|)` time.
- `buildArrangementM_spec`: `O(|L|²)` construction of `A(L)`.
- `buildTwoLayerArrangementM_spec`: `O((|L₁|+|L₂|)²)` two-layer construction with `MultiRefines`.
- `walkSubChainM_spec`: exact parameter-ordered crossing list and time bound for one coarse edge.
- `sum_walkSubChainM_time_le` and `sum_allFaces_walkSubChainM_time_le`: disjointness charging
  proving that scanning all coarse faces takes at most `arr₂.edges.size ≤ 4(|L₁|+|L₂|)² + 4` ticks.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Algorithms -/

/-- Inserts a list of lines `L_new` incrementally into `arr` inside `box`, assigning consecutive
indices `startIdx, startIdx + 1, ...`. -/
noncomputable def extendArrangementM (arr : Arrangement) (box : BoundingBox) (startIdx : ℕ) :
    List (ℝ × ℝ) → TimeM ℕ Arrangement
  | [] => pure arr
  | ℓ :: rest => do
    let arr' ← insertLineM arr box ℓ startIdx
    extendArrangementM arr' box (startIdx + 1) rest

/-- Builds the arrangement `A(L)` inside a valid bounding box in `O(|L|²)` time. -/
noncomputable def buildArrangementM (L : List (ℝ × ℝ)) :
    TimeM ℕ (BoundingBox × Arrangement) := do
  let box ← computeBoundingBoxM L
  let arr ← extendArrangementM (initArrangement box) box 0 L
  pure (box, arr)

/-- Builds a shared bounding box for `L₁ ++ L₂`, the coarse arrangement `arr₁ = A(L₁)`, and the
refined arrangement `arr₂ = A(L₁ ++ L₂)` extending `arr₁`, all in `O((|L₁| + |L₂|)²)` time. -/
noncomputable def buildTwoLayerArrangementM (L₁ L₂ : List (ℝ × ℝ)) :
    TimeM ℕ (BoundingBox × Arrangement × Arrangement) := do
  let box ← computeBoundingBoxM (L₁ ++ L₂)
  let arr₁ ← extendArrangementM (initArrangement box) box 0 L₁
  let arr₂ ← extendArrangementM arr₁ box L₁.length L₂
  pure (box, arr₁, arr₂)

/-- Walks the sub-edge refinement chain starting at `cur` in `arr`, following `nextSub` only while
`splitBy = some idx` with `minIdx ≤ idx`, returning the ordered list of `(idx, pCross)` splits. -/
noncomputable def walkSubChainM (arr : Arrangement) (minIdx : ℕ) :
    ℕ → ℕ → TimeM ℕ (List (ℕ × ℝ × ℝ))
  | 0, _ => pure []
  | fuel + 1, cur => do
    tick1
    let he := getEdge arr cur
    match he.splitBy, he.nextSub with
    | some idx, some nxt =>
      if minIdx ≤ idx then
        let rest ← walkSubChainM arr minIdx fuel nxt
        pure ((idx, he.pEnd) :: rest)
      else
        pure []
    | _, _ => pure []

/-! ### Section 2: Segment Parameterization and `MultiRefines` -/

/-- Linear interpolation `p₀ + t * (p₁ - p₀)` along the directed segment `p₀ → p₁`. -/
@[expose]
def segLerp (p₀ p₁ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p₀.1 + t * (p₁.1 - p₀.1), p₀.2 + t * (p₁.2 - p₀.2))

/-- Pair formula for `segLerp p₀ p₁ t`. -/
theorem segLerp_eq_mk (p₀ p₁ : ℝ × ℝ) (t : ℝ) :
    segLerp p₀ p₁ t = (p₀.1 + t * (p₁.1 - p₀.1), p₀.2 + t * (p₁.2 - p₀.2)) := rfl

/-- First coordinate of `segLerp p₀ p₁ t`. -/
theorem segLerp_fst (p₀ p₁ : ℝ × ℝ) (t : ℝ) :
    (segLerp p₀ p₁ t).1 = p₀.1 + t * (p₁.1 - p₀.1) := rfl

/-- Second coordinate of `segLerp p₀ p₁ t`. -/
theorem segLerp_snd (p₀ p₁ : ℝ × ℝ) (t : ℝ) :
    (segLerp p₀ p₁ t).2 = p₀.2 + t * (p₁.2 - p₀.2) := rfl

private lemma segLerp_zero (p₀ p₁ : ℝ × ℝ) : segLerp p₀ p₁ 0 = p₀ := by
  ext <;> simp [segLerp]

private lemma segLerp_one (p₀ p₁ : ℝ × ℝ) : segLerp p₀ p₁ 1 = p₁ := by
  ext <;> simp [segLerp]

private lemma segLerp_comp (p₀ p₁ : ℝ × ℝ) (t₀ t₁ s : ℝ) :
    segLerp (segLerp p₀ p₁ t₀) (segLerp p₀ p₁ t₁) s = segLerp p₀ p₁ (t₀ + s * (t₁ - t₀)) := by
  ext <;> dsimp only [segLerp] <;> ring

private lemma lineSign_segLerp (ℓ p₀ p₁ : ℝ × ℝ) (t : ℝ) :
    lineSign ℓ (segLerp p₀ p₁ t) =
      lineSign ℓ p₀ + t * (lineSign ℓ p₁ - lineSign ℓ p₀) := by
  simp only [lineSign_eq_sub, affEval_eq_mul_add, segLerp_eq_mk]
  ring

private lemma onOpenSeg_of_segLerp {p₀ p₁ : ℝ × ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    onOpenSeg p₀ p₁ (segLerp p₀ p₁ t) :=
  ⟨t, ht0, ht1, rfl⟩

/-- Exact refinement specification for a single coarse half-edge `e < arr₁.edges.size` split into
the nonempty list of sub-edge IDs `us` inside `arr₂ = A(L₁ ++ L₂)`. -/
structure EdgeChainOK (L₁ L₂ : List (ℝ × ℝ)) (arr₁ arr₂ : Arrangement) (e : ℕ)
    (us : List ℕ) : Prop where
  /-- Sub-edge chain is nonempty. -/
  ne_nil : us ≠ []
  /-- Sub-edge IDs are pairwise distinct. -/
  nodup : us.Nodup
  /-- Every sub-edge ID is a valid index in `arr₂`. -/
  mem_lt : ∀ u ∈ us, u < arr₂.edges.size
  /-- Chain starts at the original coarse edge `e`. -/
  head_eq : us[0]'(List.length_pos_of_ne_nil ne_nil) = e
  /-- Every sub-edge retains the carrier tag of `e`. -/
  tag_eq : ∀ u ∈ us, (getEdge arr₂ u).tag = (getEdge arr₁ e).tag
  /-- Strictly increasing parameter partition `0 = ts[0] < ... < ts[us.length] = 1` of `p₀ → p₁`. -/
  params : ∃ ts : List ℝ, ∃ hlen : ts.length = us.length + 1,
    ts[0]'(by omega) = 0 ∧
    ts[us.length]'(by omega) = 1 ∧
    ts.Pairwise (· < ·) ∧
    (∀ (k : ℕ) (hk : k < us.length),
      (getEdge arr₂ (us[k]'hk)).pStart =
        segLerp (getEdge arr₁ e).pStart (getEdge arr₁ e).pEnd (ts[k]'(by omega)) ∧
      (getEdge arr₂ (us[k]'hk)).pEnd =
        segLerp (getEdge arr₁ e).pStart (getEdge arr₁ e).pEnd (ts[k + 1]'(by omega)))
  /-- Every internal transition `us[k] → us[k+1]` is linked via `nextSub` and tagged by an `L₂`
  line passing through `(getEdge arr₂ us[k]).pEnd`. -/
  links : ∀ (k : ℕ) (hk : k + 1 < us.length),
    (getEdge arr₂ (us[k]'(by omega))).nextSub = some (us[k + 1]'hk) ∧
    ∃ j : Fin L₂.length,
      (getEdge arr₂ (us[k]'(by omega))).splitBy = some (L₁.length + j.1) ∧
      lineSign L₂[j] (getEdge arr₂ (us[k]'(by omega))).pEnd = 0
  /-- Split-line indices along the chain are pairwise distinct (no `L₂` line crosses twice). -/
  splits_nodup : ((us.dropLast).map (fun u ↦ (getEdge arr₂ u).splitBy)).Nodup
  /-- Every `L₂` line avoids both endpoints of `e` and splits `e` iff it strictly crosses `e`. -/
  cross_iff : ∀ j : Fin L₂.length,
    lineSign L₂[j] (getEdge arr₁ e).pStart ≠ 0 ∧
    lineSign L₂[j] (getEdge arr₁ e).pEnd ≠ 0 ∧
    ((∃ (k : ℕ) (hk : k + 1 < us.length),
        (getEdge arr₂ (us[k]'(by omega))).splitBy = some (L₁.length + j.1)) ↔
     ((0 < lineSign L₂[j] (getEdge arr₁ e).pStart ∧
         lineSign L₂[j] (getEdge arr₁ e).pEnd < 0) ∨
      (lineSign L₂[j] (getEdge arr₁ e).pStart < 0 ∧
         0 < lineSign L₂[j] (getEdge arr₁ e).pEnd)))
  /-- The last sub-edge preserves `e`'s original `nextSub` and `splitBy` (`< L₁.length`). -/
  last_tail :
    let uLast := us[us.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) one_pos)
    (getEdge arr₂ uLast).nextSub = (getEdge arr₁ e).nextSub ∧
    (getEdge arr₂ uLast).splitBy = (getEdge arr₁ e).splitBy

/-- Multi-step refinement invariant between `arr₁ = A(L₁)` and `arr₂ = A(L₁ ++ L₂)` witnessed by
sub-edge chain map `sub : ℕ → List ℕ`. -/
structure MultiRefinesWith (L₁ L₂ : List (ℝ × ℝ)) (arr₁ arr₂ : Arrangement)
    (sub : ℕ → List ℕ) : Prop where
  /-- Edge count never decreases. -/
  edges_mono : arr₁.edges.size ≤ arr₂.edges.size
  /-- Every coarse edge's original `splitBy` is strictly below `L₁.length`. -/
  base_splitBy_lt : ∀ e < arr₁.edges.size, ∀ k,
    (getEdge arr₁ e).splitBy = some k → k < L₁.length
  /-- Every coarse edge refines into a valid sub-edge chain `sub e`. -/
  chain_ok : ∀ e < arr₁.edges.size, EdgeChainOK L₁ L₂ arr₁ arr₂ e (sub e)
  /-- Distinct coarse edges refine into pairwise disjoint sub-edge chains. -/
  disjoint : ∀ e₁ < arr₁.edges.size, ∀ e₂ < arr₁.edges.size, e₁ ≠ e₂ →
    ∀ u ∈ sub e₁, u ∉ sub e₂

/-- Existential multi-step refinement predicate between `arr₁ = A(L₁)` and `arr₂ = A(L₁ ++ L₂)`. -/
@[expose]
def MultiRefines (L₁ L₂ : List (ℝ × ℝ)) (arr₁ arr₂ : Arrangement) : Prop :=
  ∃ sub : ℕ → List ℕ, MultiRefinesWith L₁ L₂ arr₁ arr₂ sub

/-! ### Section 3: Base Case and Single-Step Advancement for `MultiRefinesWith` -/

private theorem multiRefinesWith_nil {L₁ : List (ℝ × ℝ)} {arr₁ : Arrangement}
    (hsb : ∀ e < arr₁.edges.size, ∀ k, (getEdge arr₁ e).splitBy = some k → k < L₁.length) :
    MultiRefinesWith L₁ [] arr₁ arr₁ (fun e ↦ [e]) where
  edges_mono := le_refl _
  base_splitBy_lt := hsb
  chain_ok := fun e he ↦
    { ne_nil := by simp
      nodup := List.nodup_singleton e
      mem_lt := fun u hu ↦ by simp only [List.mem_singleton] at hu; rwa [hu]
      head_eq := rfl
      tag_eq := fun u hu ↦ by simp only [List.mem_singleton] at hu; rw [hu]
      params := ⟨[0, 1], rfl, rfl, rfl, by simp, fun k hk ↦ by
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        exact ⟨(segLerp_zero _ _).symm, (segLerp_one _ _).symm⟩⟩
      links := fun k hk ↦ by simp at hk
      splits_nodup := by simp
      cross_iff := fun j ↦ Fin.elim0 j
      last_tail := ⟨rfl, rfl⟩ }
  disjoint := fun _ _ _ _ hne u hu1 hu2 ↦ by
    simp only [List.mem_singleton] at hu1 hu2
    exact hne (hu1.symm.trans hu2)

/-- Strict monotonicity of `ts[k]` for a `Pairwise (· < ·)` list. -/
private lemma pairwise_lt_getElem {ts : List ℝ} (hp : ts.Pairwise (· < ·))
    {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length) (hij : i < j) :
    ts[i]'hi < ts[j]'hj :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

/-- Inserting `x` strictly between `ts[k]` and `ts[k+1]` preserves `Pairwise (· < ·)`. -/
private lemma pairwise_lt_insert {ts : List ℝ} (hp : ts.Pairwise (· < ·))
    {k : ℕ} (hk : k + 1 < ts.length) {x : ℝ}
    (hlo : ts[k]'(by omega) < x) (hhi : x < ts[k + 1]'hk) :
    (ts.take (k + 1) ++ x :: ts.drop (k + 1)).Pairwise (· < ·) := by
  have hlen : (ts.take (k + 1) ++ x :: ts.drop (k + 1)).length = ts.length + 1 := by
    simp; omega
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have htk : (ts.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have hget : ∀ a (ha : a < (ts.take (k + 1) ++ x :: ts.drop (k + 1)).length),
      (ts.take (k + 1) ++ x :: ts.drop (k + 1))[a]'ha =
        if h1 : a ≤ k then ts[a]'(by omega)
        else if a = k + 1 then x
        else ts[a - 1]'(by omega) := by
    intro a ha
    by_cases h1 : a ≤ k
    · have ha1 : a < (ts.take (k + 1)).length := by omega
      rw [List.getElem_append_left ha1, List.getElem_take]
      simp only [h1, ↓reduceDIte]
    · have ha1 : ¬ a < (ts.take (k + 1)).length := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [h1, ↓reduceDIte]
      by_cases h2 : a = k + 1
      · simp only [h2, htk, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      · have hsub : a - (ts.take (k + 1)).length = (a - k - 2) + 1 := by omega
        simp only [h2, ↓reduceIte, hsub, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega
  rw [hget i hi, hget j hj]
  by_cases hi1 : i ≤ k <;> by_cases hj1 : j ≤ k
  · simp only [hi1, hj1, ↓reduceDIte]
    exact pairwise_lt_getElem hp (by omega) (by omega) hij
  · simp only [hi1, hj1, ↓reduceDIte]
    by_cases hj2 : j = k + 1
    · simp only [hj2, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; exact hlo
      · exact lt_trans (pairwise_lt_getElem hp (by omega) (by omega) (by omega)) hlo
    · simp only [hj2, ↓reduceIte]
      exact pairwise_lt_getElem hp (by omega) (by omega) (by omega)
  · omega
  · simp only [hi1, hj1, ↓reduceDIte]
    by_cases hi2 : i = k + 1
    · have hj2 : j ≠ k + 1 := by omega
      simp only [hi2, hj2, ↓reduceIte]
      by_cases hjk : j - 1 = k + 1
      · simpa [hjk] using hhi
      · exact lt_trans hhi (pairwise_lt_getElem hp hk (by omega) (by omega))
    · have hj2 : j ≠ k + 1 := by omega
      simp only [hi2, hj2, ↓reduceIte]
      exact pairwise_lt_getElem hp (by omega) (by omega) (by omega)

/-- Helper: indexing into `xs.take (k + 1) ++ x :: xs.drop (k + 1)` when `k < xs.length`. -/
private lemma getElem_insert_at {α : Type*} (xs : List α) (k : ℕ) (x : α) (hk : k < xs.length)
    (i : ℕ) (hi : i < (xs.take (k + 1) ++ x :: xs.drop (k + 1)).length) :
    (xs.take (k + 1) ++ x :: xs.drop (k + 1))[i]'hi =
      if h1 : i ≤ k then xs[i]'(by omega)
      else if i = k + 1 then x
      else xs[i - 1]'(by simp at hi; omega) := by
  have htk : (xs.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  by_cases h1 : i ≤ k
  · have ha1 : i < (xs.take (k + 1)).length := by omega
    rw [List.getElem_append_left ha1, List.getElem_take]
    simp only [h1, ↓reduceDIte]
  · rw [List.getElem_append_right (by omega)]
    simp only [h1, ↓reduceDIte]
    by_cases h2 : i = k + 1
    · simp only [h2, htk, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
    · have hsub : i - (xs.take (k + 1)).length = (i - k - 2) + 1 := by omega
      simp only [h2, ↓reduceIte, hsub, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega

/-- Helper: given a coarse edge `e` strictly crossed by `ℓ`, locate the unique split index `k₀`,
the crossing parameter `tStar ∈ (0, 1)`, the new right sub-edge `u2`, and prove every other
sub-edge `k ≠ k₀` is kept unchanged. -/
private theorem find_cross_subedge {L₁ L_p : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    {arr₁ arr arr' : Arrangement} {e : ℕ} {us : List ℕ} {ts : List ℝ}
    (hc : EdgeChainOK L₁ L_p arr₁ arr e us)
    (hts_len : ts.length = us.length + 1)
    (hts_0 : ts[0]'(by omega) = 0)
    (hts_last : ts[us.length]'(by omega) = 1)
    (hts_pw : ts.Pairwise (· < ·))
    (hts_seg : ∀ (k : ℕ) (hk : k < us.length),
      (getEdge arr (us[k]'hk)).pStart = segLerp (getEdge arr₁ e).pStart (getEdge arr₁ e).pEnd
        (ts[k]'(by omega)) ∧
      (getEdge arr (us[k]'hk)).pEnd = segLerp (getEdge arr₁ e).pStart (getEdge arr₁ e).pEnd
        (ts[k + 1]'(by omega)))
    (hstep : SubStepRefines ℓ (L₁.length + L_p.length) arr arr')
    (hv_ne : ∀ v < arr.edges.size,
      lineSign ℓ (getEdge arr v).pStart ≠ 0 ∧ lineSign ℓ (getEdge arr v).pEnd ≠ 0)
    (hcross : (0 < lineSign ℓ (getEdge arr₁ e).pStart ∧ lineSign ℓ (getEdge arr₁ e).pEnd < 0) ∨
      (lineSign ℓ (getEdge arr₁ e).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr₁ e).pEnd)) :
    let p₀ := (getEdge arr₁ e).pStart
    let p₁ := (getEdge arr₁ e).pEnd
    let idx := L₁.length + L_p.length
    lineSign ℓ p₀ ≠ 0 ∧ lineSign ℓ p₁ ≠ 0 ∧
    ∃ (tStar : ℝ) (k₀ : ℕ) (hk₀ : k₀ < us.length) (u2 : ℕ),
      0 < tStar ∧ tStar < 1 ∧
      lineSign ℓ (segLerp p₀ p₁ tStar) = 0 ∧
      ts[k₀]'(by omega) < tStar ∧ tStar < ts[k₀ + 1]'(by omega) ∧
      arr.edges.size ≤ u2 ∧ u2 < arr'.edges.size ∧
      (∀ (k : ℕ) (hk : k < us.length), k ≠ k₀ →
        let old := getEdge arr (us[k]'hk)
        let cur := getEdge arr' (us[k]'hk)
        cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = old.pEnd ∧
        cur.nextSub = old.nextSub ∧ cur.splitBy = old.splitBy) ∧
      (let u0 := us[k₀]'hk₀
       let q := segLerp p₀ p₁ tStar
       (getEdge arr' u0).tag = (getEdge arr u0).tag ∧
       (getEdge arr' u0).pStart = (getEdge arr u0).pStart ∧
       (getEdge arr' u0).pEnd = q ∧
       (getEdge arr' u0).nextSub = some u2 ∧
       (getEdge arr' u0).splitBy = some idx ∧
       (getEdge arr' u2).tag = (getEdge arr u0).tag ∧
       (getEdge arr' u2).pStart = q ∧
       (getEdge arr' u2).pEnd = (getEdge arr u0).pEnd ∧
       (getEdge arr' u2).nextSub = (getEdge arr u0).nextSub ∧
       (getEdge arr' u2).splitBy = (getEdge arr u0).splitBy) := by
  dsimp only
  set idx := L₁.length + L_p.length
  set p₀ := (getEdge arr₁ e).pStart
  set p₁ := (getEdge arr₁ e).pEnd
  have hus_pos : 0 < us.length := List.length_pos_of_ne_nil hc.ne_nil
  have hp0_eq : (getEdge arr (us[0]'hus_pos)).pStart = p₀ := by
    rw [(hts_seg 0 hus_pos).1, hts_0, segLerp_zero]
  have hp1_eq : (getEdge arr (us[us.length - 1]'(Nat.sub_lt hus_pos one_pos))).pEnd = p₁ := by
    have h := (hts_seg (us.length - 1) (Nat.sub_lt hus_pos one_pos)).2
    have hsub1 : us.length - 1 + 1 = us.length := Nat.sub_add_cancel hus_pos
    simp only [hsub1, hts_last, segLerp_one] at h
    exact h
  have hp0_ne : lineSign ℓ p₀ ≠ 0 := by
    rw [← hp0_eq]; exact (hv_ne _ (hc.mem_lt _ (List.getElem_mem hus_pos))).1
  have hp1_ne : lineSign ℓ p₁ ≠ 0 := by
    rw [← hp1_eq]
    exact (hv_ne _ (hc.mem_lt _ (List.getElem_mem (Nat.sub_lt hus_pos one_pos)))).2
  have hts_ne : ∀ (k : ℕ) (hk : k < ts.length), lineSign ℓ (segLerp p₀ p₁ (ts[k]'hk)) ≠ 0 := by
    intro k hk
    by_cases hkl : k < us.length
    · rw [← (hts_seg k hkl).1]
      exact (hv_ne _ (hc.mem_lt _ (List.getElem_mem hkl))).1
    · have hke : k = us.length := by omega
      subst hke; rw [hts_last, segLerp_one]; exact hp1_ne
  have hdiff_ne : lineSign ℓ p₁ - lineSign ℓ p₀ ≠ 0 := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  set tStar : ℝ := -lineSign ℓ p₀ / (lineSign ℓ p₁ - lineSign ℓ p₀)
  have htStar_zero : lineSign ℓ (segLerp p₀ p₁ tStar) = 0 := by
    rw [lineSign_segLerp]; dsimp only [tStar]; field_simp [hdiff_ne]; ring
  have htStar_bounds : 0 < tStar ∧ tStar < 1 := by
    dsimp only [tStar]
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    · constructor
      · exact div_pos (by linarith) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith
  have htStar_ne : ∀ (k : ℕ) (hk : k < ts.length), ts[k]'hk ≠ tStar := by
    intro k hk heq
    exact hts_ne k hk (by rw [heq]; exact htStar_zero)
  have hsign_side : ∀ t : ℝ,
      lineSign ℓ (segLerp p₀ p₁ t) = (t - tStar) * (lineSign ℓ p₁ - lineSign ℓ p₀) := by
    intro t; rw [lineSign_segLerp]; dsimp only [tStar]; field_simp [hdiff_ne]; ring
  have hex_k0 : ∃ k₀, ∃ hk₀ : k₀ < us.length,
      ts[k₀]'(by omega) < tStar ∧ tStar < ts[k₀ + 1]'(by omega) := by
    suffices ∀ m (hm : m ≤ us.length), tStar < ts[m]'(by omega) →
        ∃ k₀, ∃ hk₀ : k₀ < m, ts[k₀]'(by omega) < tStar ∧ tStar < ts[k₀ + 1]'(by omega) by
      obtain ⟨k₀, hk₀, h1, h2⟩ := this us.length (le_refl _)
        (by rw [hts_last]; exact htStar_bounds.2)
      exact ⟨k₀, hk₀, h1, h2⟩
    intro m
    induction m with
    | zero => intro _ hlt; rw [hts_0] at hlt; linarith [htStar_bounds.1]
    | succ m ih =>
      intro hm hlt
      rcases lt_or_gt_of_ne (htStar_ne m (by omega)) with hlt_m | hgt_m
      · exact ⟨m, Nat.lt_succ_self m, hlt_m, hlt⟩
      · obtain ⟨k₀, hk₀, h1, h2⟩ := ih (by omega) hgt_m
        exact ⟨k₀, Nat.lt_succ_of_lt hk₀, h1, h2⟩
  obtain ⟨k₀, hk₀, hlo_t, hhi_t⟩ := hex_k0
  set u0 := us[k₀]'hk₀
  have hu0_lt : u0 < arr.edges.size := hc.mem_lt u0 (List.getElem_mem hk₀)
  have hkept_ne : ∀ (k : ℕ) (hk : k < us.length), k ≠ k₀ →
      let old := getEdge arr (us[k]'hk)
      let cur := getEdge arr' (us[k]'hk)
      cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = old.pEnd ∧
      cur.nextSub = old.nextSub ∧ cur.splitBy = old.splitBy := by
    intro k hk hne
    have hlt_u := hc.mem_lt _ (List.getElem_mem hk)
    have hsame_side : (ts[k]'(by omega) < tStar ∧ ts[k + 1]'(by omega) < tStar) ∨
        (tStar < ts[k]'(by omega) ∧ tStar < ts[k + 1]'(by omega)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have h1 := pairwise_lt_getElem hts_pw (i := k) (j := k₀) (by omega) (by omega) hlt
        have h2 : ts[k + 1]'(by omega) ≤ ts[k₀]'(by omega) := by
          by_cases heq : k + 1 = k₀
          · simp [heq]
          · exact le_of_lt (pairwise_lt_getElem hts_pw (i := k + 1) (j := k₀)
              (by omega) (by omega) (by omega))
        exact ⟨lt_trans h1 hlo_t, lt_of_le_of_lt h2 hlo_t⟩
      · right
        have h1 : ts[k₀ + 1]'(by omega) ≤ ts[k]'(by omega) := by
          by_cases heq : k₀ + 1 = k
          · simp [heq]
          · exact le_of_lt (pairwise_lt_getElem hts_pw (i := k₀ + 1) (j := k)
              (by omega) (by omega) (by omega))
        have h2 := pairwise_lt_getElem hts_pw (i := k₀ + 1) (j := k + 1)
          (by omega) (by omega) (by omega)
        exact ⟨lt_of_lt_of_le hhi_t h1, lt_trans hhi_t h2⟩
    rcases hstep.split_or_kept _ hlt_u with hkept | ⟨_, _, _, hcr, _⟩
    · exact ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1, hkept.2.2.2.2.1⟩
    · exfalso
      rw [(hts_seg k hk).1, (hts_seg k hk).2, hsign_side, hsign_side] at hcr
      rcases hsame_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hcross with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
        rcases hcr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> nlinarith
  have hcr0 : (0 < lineSign ℓ (getEdge arr u0).pStart ∧
        lineSign ℓ (getEdge arr u0).pEnd < 0) ∨
      (lineSign ℓ (getEdge arr u0).pStart < 0 ∧
        0 < lineSign ℓ (getEdge arr u0).pEnd) := by
    rw [(hts_seg k₀ hk₀).1, (hts_seg k₀ hk₀).2, hsign_side, hsign_side]
    rcases hcross with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · left; exact ⟨by nlinarith, by nlinarith⟩
    · right; exact ⟨by nlinarith, by nlinarith⟩
  rcases hstep.split_or_kept u0 hu0_lt with hkept | ⟨u2, hu2_ge, hu2_lt, _, hrest⟩
  · exfalso
    rcases hkept.2.2.2.2.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hcr0 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> linarith
  · have hq_eq : segCrossPt (getEdge arr u0).pStart (getEdge arr u0).pEnd ℓ =
        segLerp p₀ p₁ tStar := by
      have hsp := segCrossPt_spec (by tauto :
        (lineSign ℓ (getEdge arr u0).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr u0).pEnd) ∨
        (0 < lineSign ℓ (getEdge arr u0).pStart ∧ lineSign ℓ (getEdge arr u0).pEnd < 0))
      obtain ⟨s, _, _, hqs⟩ := hsp.1
      have hqs' : segCrossPt (getEdge arr u0).pStart (getEdge arr u0).pEnd ℓ =
          segLerp p₀ p₁ (ts[k₀]'(by omega) +
            s * (ts[k₀ + 1]'(by omega) - ts[k₀]'(by omega))) := by
        rw [hqs, (hts_seg k₀ hk₀).1, (hts_seg k₀ hk₀).2]
        exact segLerp_comp p₀ p₁ _ _ s
      have hz := hsp.2
      rw [hqs', hsign_side] at hz
      have ht_eq : ts[k₀]'(by omega) +
          s * (ts[k₀ + 1]'(by omega) - ts[k₀]'(by omega)) = tStar := by
        rcases mul_eq_zero.mp hz with h0 | h0
        · linarith
        · exact absurd h0 hdiff_ne
      rw [hqs', ht_eq]
    rw [hq_eq] at hrest
    exact ⟨hp0_ne, hp1_ne, tStar, k₀, hk₀, u2, htStar_bounds.1, htStar_bounds.2,
      htStar_zero, hlo_t, hhi_t, hu2_ge, hu2_lt, hkept_ne, hrest⟩

/-- Helper: `EdgeChainOK` advancement for a single coarse edge `e` when `ℓ` strictly crosses
`p₀ → p₁` (splits exactly one sub-edge `us[k₀]` into `(u0, u2)`). -/
private theorem edgeChainOK_step_cross {L₁ L_p : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    {arr₁ arr arr' : Arrangement} {e : ℕ} {us : List ℕ}
    (hc : EdgeChainOK L₁ L_p arr₁ arr e us)
    (hsb_lt : ∀ v < arr.edges.size, ∀ k, (getEdge arr v).splitBy = some k →
      k < L₁.length + L_p.length)
    (hstep : SubStepRefines ℓ (L₁.length + L_p.length) arr arr')
    (hv_ne : ∀ v < arr.edges.size,
      lineSign ℓ (getEdge arr v).pStart ≠ 0 ∧ lineSign ℓ (getEdge arr v).pEnd ≠ 0)
    (hcross : (0 < lineSign ℓ (getEdge arr₁ e).pStart ∧ lineSign ℓ (getEdge arr₁ e).pEnd < 0) ∨
      (lineSign ℓ (getEdge arr₁ e).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr₁ e).pEnd)) :
    ∃ us' : List ℕ,
      EdgeChainOK L₁ (L_p ++ [ℓ]) arr₁ arr' e us' ∧
      (∀ u ∈ us', u ∈ us ∨
        (arr.edges.size ≤ u ∧ ∃ v ∈ us, (getEdge arr' v).nextSub = some u)) := by
  obtain ⟨ts, hts_len, hts_0, hts_last, hts_pw, hts_seg⟩ := hc.params
  obtain ⟨hp0_ne, hp1_ne, tStar, k₀, hk₀, u2, _, _, htStar_zero, hlo_t, hhi_t, hu2_ge, hu2_lt,
    hkept_ne, hu0_tag, hu0_s, hu0_e, hu0_ns, hu0_sb, hu2_tag, hu2_s, hu2_e, hu2_ns, hu2_sb⟩ :=
    find_cross_subedge hc hts_len hts_0 hts_last hts_pw hts_seg hstep hv_ne hcross
  set us' : List ℕ := us.take (k₀ + 1) ++ u2 :: us.drop (k₀ + 1)
  set ts' : List ℝ := ts.take (k₀ + 1) ++ tStar :: ts.drop (k₀ + 1)
  have hus'_len : us'.length = us.length + 1 := by dsimp only [us']; simp; omega
  have hts'_len : ts'.length = us'.length + 1 := by dsimp only [ts']; simp; omega
  have hus'_get : ∀ (k : ℕ) (hk : k < us'.length),
      us'[k]'hk = if h1 : k ≤ k₀ then us[k]'(by omega)
        else if k = k₀ + 1 then u2
        else us[k - 1]'(by omega) := fun k hk ↦ getElem_insert_at us k₀ u2 hk₀ k hk
  have hts'_get : ∀ (k : ℕ) (hk : k < ts'.length),
      ts'[k]'hk = if h1 : k ≤ k₀ then ts[k]'(by omega)
        else if k = k₀ + 1 then tStar
        else ts[k - 1]'(by omega) := fun k hk ↦ getElem_insert_at ts k₀ tStar (by omega) k hk
  have hu2_not_us : u2 ∉ us := fun hm ↦ by have := hc.mem_lt u2 hm; omega
  have hus'_mem : ∀ u ∈ us', u ∈ us ∨ u = u2 := by
    intro u hu
    dsimp only [us'] at hu
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with h1 | rfl | h2
    · exact Or.inl (List.mem_of_mem_take h1)
    · exact Or.inr rfl
    · exact Or.inl (List.mem_of_mem_drop h2)
  have hus'_nd : us'.Nodup := by
    have hperm : us'.Perm (u2 :: us) := by
      have h1 : us.take (k₀ + 1) ++ us.drop (k₀ + 1) = us := List.take_append_drop _ _
      dsimp only [us']
      exact List.perm_middle.trans (by rw [h1])
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu2_not_us, hc.nodup⟩)
  refine ⟨us',
    { ne_nil := by intro h; rw [h] at hus'_len; simp at hus'_len
      nodup := hus'_nd
      mem_lt := fun u hu ↦ by
        rcases hus'_mem u hu with h | rfl
        · exact lt_of_lt_of_le (hc.mem_lt u h) hstep.edges_mono
        · exact hu2_lt
      head_eq := by
        rw [hus'_get 0 (by omega)]; simp only [Nat.zero_le, ↓reduceDIte]; exact hc.head_eq
      tag_eq := fun u hu ↦ by
        rcases hus'_mem u hu with h | rfl
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
          by_cases hkeq : k = k₀
          · subst hkeq; rw [hu0_tag]; exact hc.tag_eq _ (List.getElem_mem hk)
          · rw [(hkept_ne k hk hkeq).1]; exact hc.tag_eq _ (List.getElem_mem hk)
        · rw [hu2_tag]; exact hc.tag_eq (us[k₀]'hk₀) (List.getElem_mem hk₀)
      params := by
        refine ⟨ts', hts'_len, ?_, ?_, pairwise_lt_insert hts_pw (by omega) hlo_t hhi_t, ?_⟩
        · rw [hts'_get 0 (by omega)]; simp only [Nat.zero_le, ↓reduceDIte]; exact hts_0
        · rw [hts'_get us'.length (by omega)]
          have h1 : ¬ us'.length ≤ k₀ := by omega
          have h2 : us'.length ≠ k₀ + 1 := by omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          have hsub : us'.length - 1 = us.length := by omega
          simp only [hsub, hts_last]
        · intro k hk
          rw [hus'_get k hk, hts'_get k (by omega), hts'_get (k + 1) (by omega)]
          by_cases h1 : k < k₀
          · have hle1 : k ≤ k₀ := by omega
            have hle2 : k + 1 ≤ k₀ := by omega
            simp only [hle1, hle2, ↓reduceDIte]
            have hkp := hkept_ne k (by omega) (by omega)
            rw [hkp.2.1, hkp.2.2.1]; exact hts_seg k (by omega)
          · by_cases h2 : k = k₀
            · subst h2
              have hna : ¬ k + 1 ≤ k := by omega
              simp only [le_refl, hna, ↓reduceDIte, ↓reduceIte]
              exact ⟨by rw [hu0_s]; exact (hts_seg k hk₀).1, hu0_e⟩
            · by_cases h3 : k = k₀ + 1
              · subst h3
                have hna1 : ¬ k₀ + 1 ≤ k₀ := by omega
                have hna2 : ¬ k₀ + 1 + 1 ≤ k₀ := by omega
                have hne2 : k₀ + 1 + 1 ≠ k₀ + 1 := by omega
                simp only [hna1, hna2, hne2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
                exact ⟨hu2_s, by rw [hu2_e]; exact (hts_seg k₀ hk₀).2⟩
              · have hna1 : ¬ k ≤ k₀ := by omega
                have hna2 : ¬ k + 1 ≤ k₀ := by omega
                have hne2 : k + 1 ≠ k₀ + 1 := by omega
                simp only [hna1, hna2, h3, hne2, ↓reduceDIte, ↓reduceIte]
                have hkp := hkept_ne (k - 1) (by omega) (by omega)
                have hts_eq : ts[k + 1 - 1]'(by omega) = ts[k - 1 + 1]'(by omega) := by
                  congr 1; omega
                rw [hkp.2.1, hkp.2.2.1, hts_eq]; exact hts_seg (k - 1) (by omega)
      links := fun k hk ↦ by
        rw [hus'_get k (by omega), hus'_get (k + 1) hk]
        by_cases hlt : k < k₀
        · have h1 : k ≤ k₀ := by omega
          have h2 : k + 1 ≤ k₀ := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hkp := hkept_ne k (by omega) (by omega)
          obtain ⟨hns, j, hsb, hls⟩ := hc.links k (by omega)
          refine ⟨by rw [hkp.2.2.2.1, hns],
            ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_, ?_⟩
          · rw [hkp.2.2.2.2, hsb]
          · simp only [Fin.getElem_fin, List.getElem_append_left j.2]
            rw [hkp.2.2.1]; exact hls
        · by_cases heq : k = k₀
          · subst heq
            have h1 : k ≤ k := le_refl k
            have h2 : ¬ k + 1 ≤ k := by omega
            simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            refine ⟨hu0_ns, ⟨L_p.length, by simp⟩, hu0_sb, ?_⟩
            simp only [Fin.getElem_fin, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            rw [hu0_e]; exact htStar_zero
          · by_cases heq2 : k = k₀ + 1
            · subst heq2
              have h1 : ¬ k₀ + 1 ≤ k₀ := by omega
              have h2 : ¬ k₀ + 1 + 1 ≤ k₀ := by omega
              have h3 : k₀ + 1 + 1 ≠ k₀ + 1 := by omega
              simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
              obtain ⟨hns, j, hsb, hls⟩ := hc.links k₀ (by omega)
              refine ⟨by rw [hu2_ns, hns],
                ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_, ?_⟩
              · rw [hu2_sb, hsb]
              · simp only [Fin.getElem_fin, List.getElem_append_left j.2]
                rw [hu2_e]; exact hls
            · have h1 : ¬ k ≤ k₀ := by omega
              have h2 : ¬ k + 1 ≤ k₀ := by omega
              have h3 : k ≠ k₀ + 1 := heq2
              have h4 : k + 1 ≠ k₀ + 1 := by omega
              simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
              have hkp := hkept_ne (k - 1) (by omega) (by omega)
              obtain ⟨hns, j, hsb, hls⟩ := hc.links (k - 1) (by omega)
              have hsub_add : k - 1 + 1 = k := by omega
              have hsub_eq : k + 1 - 1 = k := by omega
              refine ⟨by rw [hkp.2.2.2.1, hns]; simp only [hsub_add, hsub_eq],
                ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_, ?_⟩
              · rw [hkp.2.2.2.2, hsb]
              · simp only [Fin.getElem_fin, List.getElem_append_left j.2]
                rw [hkp.2.2.1]; exact hls
      splits_nodup := by
        have hlen_dl : us'.dropLast.length = us.length := by rw [List.length_dropLast]; omega
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        simp only [List.length_map, List.length_dropLast] at ha hb
        simp only [List.getElem_map, List.getElem_dropLast] at hab
        have hsb_at : ∀ (m : ℕ) (hm : m < us.length),
            (getEdge arr' (us'[m]'(by omega))).splitBy =
              if m < k₀ then (getEdge arr (us[m]'(by omega))).splitBy
              else if m = k₀ then some (L₁.length + L_p.length)
              else (getEdge arr (us[m - 1]'(by omega))).splitBy := by
          intro m hm
          rw [hus'_get m (by omega)]
          by_cases h1 : m < k₀
          · have hle : m ≤ k₀ := by omega
            simp only [h1, hle, ↓reduceDIte, ↓reduceIte]
            exact (hkept_ne m (by omega) (by omega)).2.2.2.2
          · by_cases h2 : m = k₀
            · subst h2; simp only [le_refl, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact hu0_sb
            · by_cases h3 : m = k₀ + 1
              · subst h3
                have hna : ¬ k₀ + 1 ≤ k₀ := by omega
                simp only [hna, h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
                exact hu2_sb
              · have hna : ¬ m ≤ k₀ := by omega
                simp only [hna, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
                exact (hkept_ne (m - 1) (by omega) (by omega)).2.2.2.2
        have hlt_idx : ∀ (m : ℕ) (hm : m < us.length),
            (getEdge arr (us[m]'hm)).splitBy ≠ some (L₁.length + L_p.length) := by
          intro m hm heq
          have := hsb_lt _ (hc.mem_lt _ (List.getElem_mem hm)) (L₁.length + L_p.length) heq
          omega
        rw [hsb_at a (by omega), hsb_at b (by omega)] at hab
        have hne_idx : ∀ (m : ℕ) (hm : m < us.length), m ≠ k₀ →
            (if m < k₀ then (getEdge arr (us[m]'hm)).splitBy
              else if m = k₀ then some (L₁.length + L_p.length)
              else (getEdge arr (us[m - 1]'(by omega))).splitBy) ≠
                some (L₁.length + L_p.length) := by
          intro m hm hne
          by_cases h1 : m < k₀
          · simp only [h1, ↓reduceIte]; exact hlt_idx m hm
          · simp only [h1, hne, ↓reduceIte]; exact hlt_idx (m - 1) (by omega)
        by_cases ha_eq : a = k₀ <;> by_cases hb_eq : b = k₀
        · exact Fin.ext (ha_eq.trans hb_eq.symm)
        · exfalso
          simp only [ha_eq, lt_irrefl, ↓reduceIte] at hab
          exact hne_idx b (by omega) hb_eq hab.symm
        · exfalso
          simp only [hb_eq, lt_irrefl, ↓reduceIte] at hab
          exact hne_idx a (by omega) ha_eq hab
        · let fa : ℕ := if a < k₀ then a else a - 1
          let fb : ℕ := if b < k₀ then b else b - 1
          have hfa_lt : fa < us.dropLast.length := by
            rw [List.length_dropLast]; dsimp only [fa]; split_ifs <;> omega
          have hfb_lt : fb < us.dropLast.length := by
            rw [List.length_dropLast]; dsimp only [fb]; split_ifs <;> omega
          have heq_fa :
              (us.dropLast.map (fun u ↦ (getEdge arr u).splitBy))[fa]'(by
                rw [List.length_map]; exact hfa_lt) =
              (us.dropLast.map (fun u ↦ (getEdge arr u).splitBy))[fb]'(by
                rw [List.length_map]; exact hfb_lt) := by
            simp only [List.getElem_map, List.getElem_dropLast]
            dsimp only [fa, fb]
            by_cases ha1 : a < k₀ <;> by_cases hb1 : b < k₀ <;>
              simp only [ha1, hb1, ha_eq, hb_eq, ↓reduceIte] at hab ⊢ <;> exact hab
          have hfab := (List.Nodup.getElem_inj_iff hc.splits_nodup).mp heq_fa
          dsimp only [fa, fb] at hfab
          apply Fin.ext
          dsimp only
          by_cases ha1 : a < k₀ <;> by_cases hb1 : b < k₀ <;>
            simp only [ha1, hb1, ↓reduceIte] at hfab <;> omega
      cross_iff := fun j ↦ by
        by_cases hj : j.1 < L_p.length
        · have hlj : (L_p ++ [ℓ])[j] = L_p[j.1]'hj := by
            simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
          rw [hlj]
          obtain ⟨hne0, hne1, hiff0⟩ := hc.cross_iff ⟨j.1, hj⟩
          simp only [Fin.getElem_fin] at hne0 hne1 hiff0
          refine ⟨hne0, hne1, ?_⟩
          rw [← hiff0]
          constructor
          · rintro ⟨k, hk, hsb⟩
            rw [hus'_get k (by omega)] at hsb
            by_cases h1 : k < k₀
            · have hle : k ≤ k₀ := by omega
              simp only [hle, ↓reduceDIte] at hsb
              have hkp := hkept_ne k (by omega) (by omega)
              rw [hkp.2.2.2.2] at hsb
              exact ⟨k, by omega, hsb⟩
            · by_cases h2 : k = k₀
              · subst h2; simp only [le_refl, ↓reduceDIte] at hsb
                rw [hu0_sb] at hsb; injection hsb with heq; omega
              · by_cases h3 : k = k₀ + 1
                · subst h3
                  have hna : ¬ k₀ + 1 ≤ k₀ := by omega
                  simp only [hna, ↓reduceDIte, ↓reduceIte] at hsb
                  rw [hu2_sb] at hsb
                  exact ⟨k₀, by omega, hsb⟩
                · have hna : ¬ k ≤ k₀ := by omega
                  simp only [hna, h3, ↓reduceDIte, ↓reduceIte] at hsb
                  have hkp := hkept_ne (k - 1) (by omega) (by omega)
                  rw [hkp.2.2.2.2] at hsb
                  exact ⟨k - 1, by omega, hsb⟩
          · rintro ⟨k, hk, hsb⟩
            by_cases h1 : k < k₀
            · refine ⟨k, by omega, ?_⟩
              rw [hus'_get k (by omega)]
              have hle : k ≤ k₀ := by omega
              simp only [hle, ↓reduceDIte]
              rw [(hkept_ne k (by omega) (by omega)).2.2.2.2]; exact hsb
            · by_cases h2 : k = k₀
              · subst h2
                refine ⟨k + 1, by omega, ?_⟩
                rw [hus'_get (k + 1) (by omega)]
                have hna : ¬ k + 1 ≤ k := by omega
                simp only [hna, ↓reduceDIte, ↓reduceIte, hu2_sb]; exact hsb
              · refine ⟨k + 1, by omega, ?_⟩
                rw [hus'_get (k + 1) (by omega)]
                have hna : ¬ k + 1 ≤ k₀ := by omega
                have hne : k + 1 ≠ k₀ + 1 := by omega
                simp only [hna, hne, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
                rw [(hkept_ne k (by omega) h2).2.2.2.2]; exact hsb
        · have hj_lt : j.1 < L_p.length + 1 := by simpa using j.2
          have hj_eq : j.1 = L_p.length := by omega
          have hlj : (L_p ++ [ℓ])[j] = ℓ := by
            simp only [Fin.getElem_fin, hj_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
          rw [hlj]
          refine ⟨hp0_ne, hp1_ne, iff_of_true ?_ hcross⟩
          refine ⟨k₀, by omega, ?_⟩
          rw [hus'_get k₀ (by omega)]; simp only [le_refl, ↓reduceDIte, hj_eq]; exact hu0_sb
      last_tail := by
        dsimp only
        rw [hus'_get (us'.length - 1) (by omega)]
        have hna : ¬ us'.length - 1 ≤ k₀ := by omega
        simp only [hna, ↓reduceDIte]
        by_cases hlast_k0 : k₀ + 1 = us.length
        · have heq : us'.length - 1 = k₀ + 1 := by omega
          simp only [heq, ↓reduceIte, hu2_ns, hu2_sb]
          have hidx_last : k₀ = us.length - 1 := by omega
          simpa only [hidx_last] using hc.last_tail
        · have hne : us'.length - 1 ≠ k₀ + 1 := by omega
          simp only [hne, ↓reduceIte]
          have hsub : us'.length - 1 - 1 = us.length - 1 := by omega
          have hkp := hkept_ne (us.length - 1) (by omega) (by omega)
          simp only [hsub, hkp.2.2.2.1, hkp.2.2.2.2]
          exact hc.last_tail },
    fun u hu ↦ by
      rcases hus'_mem u hu with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨hu2_ge, us[k₀]'hk₀, List.getElem_mem hk₀, hu0_ns⟩⟩

/-- Helper: `EdgeChainOK` advancement for a single coarse edge `e` when `ℓ` does NOT strictly
cross `p₀ → p₁` (every sub-edge in `us` is kept unchanged). -/
private theorem edgeChainOK_step_nocross {L₁ L_p : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    {arr₁ arr arr' : Arrangement} {e : ℕ} {us : List ℕ}
    (hc : EdgeChainOK L₁ L_p arr₁ arr e us)
    (hsb_lt : ∀ v < arr.edges.size, ∀ k, (getEdge arr v).splitBy = some k →
      k < L₁.length + L_p.length)
    (hstep : SubStepRefines ℓ (L₁.length + L_p.length) arr arr')
    (hv_ne : ∀ v < arr.edges.size,
      lineSign ℓ (getEdge arr v).pStart ≠ 0 ∧ lineSign ℓ (getEdge arr v).pEnd ≠ 0)
    (hcross : ¬ ((0 < lineSign ℓ (getEdge arr₁ e).pStart ∧
        lineSign ℓ (getEdge arr₁ e).pEnd < 0) ∨
      (lineSign ℓ (getEdge arr₁ e).pStart < 0 ∧
        0 < lineSign ℓ (getEdge arr₁ e).pEnd))) :
    EdgeChainOK L₁ (L_p ++ [ℓ]) arr₁ arr' e us := by
  set p₀ := (getEdge arr₁ e).pStart
  set p₁ := (getEdge arr₁ e).pEnd
  obtain ⟨ts, hts_len, hts_0, hts_last, hts_pw, hts_seg⟩ := hc.params
  have hus_pos : 0 < us.length := List.length_pos_of_ne_nil hc.ne_nil
  have hp0_eq : (getEdge arr (us[0]'hus_pos)).pStart = p₀ := by
    rw [(hts_seg 0 hus_pos).1, hts_0, segLerp_zero]
  have hp1_eq : (getEdge arr (us[us.length - 1]'(Nat.sub_lt hus_pos one_pos))).pEnd = p₁ := by
    have h := (hts_seg (us.length - 1) (Nat.sub_lt hus_pos one_pos)).2
    have hsub1 : us.length - 1 + 1 = us.length := Nat.sub_add_cancel hus_pos
    simp only [hsub1, hts_last, segLerp_one] at h
    exact h
  have hp0_ne : lineSign ℓ p₀ ≠ 0 := by
    rw [← hp0_eq]; exact (hv_ne _ (hc.mem_lt _ (List.getElem_mem hus_pos))).1
  have hp1_ne : lineSign ℓ p₁ ≠ 0 := by
    rw [← hp1_eq]
    exact (hv_ne _ (hc.mem_lt _ (List.getElem_mem (Nat.sub_lt hus_pos one_pos)))).2
  have hsame_end : (0 < lineSign ℓ p₀ ∧ 0 < lineSign ℓ p₁) ∨
      (lineSign ℓ p₀ < 0 ∧ lineSign ℓ p₁ < 0) := by
    rcases lt_or_gt_of_ne hp0_ne with h0 | h0 <;> rcases lt_or_gt_of_ne hp1_ne with h1 | h1
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (Or.inr ⟨h0, h1⟩) hcross
    · exact absurd (Or.inl ⟨h0, h1⟩) hcross
    · exact Or.inl ⟨h0, h1⟩
  have hts_range : ∀ (k : ℕ) (hk : k < ts.length), 0 ≤ ts[k]'hk ∧ ts[k]'hk ≤ 1 := by
    intro k hk
    constructor
    · by_cases h0 : k = 0
      · subst h0; rw [hts_0]
      · rw [← hts_0]
        exact le_of_lt (pairwise_lt_getElem hts_pw (i := 0) (j := k) (by omega) hk (by omega))
    · by_cases h1 : k = us.length
      · subst h1; rw [hts_last]
      · rw [← hts_last]
        exact le_of_lt (pairwise_lt_getElem hts_pw (i := k) (j := us.length)
          hk (by omega) (by omega))
  have hall_kept : ∀ u ∈ us,
      let old := getEdge arr u
      let cur := getEdge arr' u
      cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = old.pEnd ∧
      cur.nextSub = old.nextSub ∧ cur.splitBy = old.splitBy := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hlt_u := hc.mem_lt _ hu
    rcases hstep.split_or_kept _ hlt_u with hkept | ⟨_, _, _, hcr, _⟩
    · exact ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1, hkept.2.2.2.2.1⟩
    · exfalso
      rw [(hts_seg k hk).1, (hts_seg k hk).2, lineSign_segLerp, lineSign_segLerp] at hcr
      have hr1 := hts_range k (by omega)
      have hr2 := hts_range (k + 1) (by omega)
      rcases hsame_end with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hcr with ⟨b0, b1⟩ | ⟨b0, b1⟩ <;>
        nlinarith
  exact
    { ne_nil := hc.ne_nil
      nodup := hc.nodup
      mem_lt := fun u hu ↦ lt_of_lt_of_le (hc.mem_lt u hu) hstep.edges_mono
      head_eq := hc.head_eq
      tag_eq := fun u hu ↦ by rw [(hall_kept u hu).1]; exact hc.tag_eq u hu
      params := ⟨ts, hts_len, hts_0, hts_last, hts_pw, fun k hk ↦ by
        have hkp := hall_kept _ (List.getElem_mem hk)
        rw [hkp.2.1, hkp.2.2.1]; exact hts_seg k hk⟩
      links := fun k hk ↦ by
        have hkp := hall_kept (us[k]'(by omega)) (List.getElem_mem (by omega))
        obtain ⟨hns, j, hsb, hls⟩ := hc.links k hk
        refine ⟨by rw [hkp.2.2.2.1, hns],
          ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩,
          by rw [hkp.2.2.2.2, hsb], ?_⟩
        simp only [Fin.getElem_fin, List.getElem_append_left j.2]
        rw [hkp.2.2.1]; exact hls
      splits_nodup := by
        have hmap : us.dropLast.map (fun u ↦ (getEdge arr' u).splitBy) =
            us.dropLast.map (fun u ↦ (getEdge arr u).splitBy) :=
          List.map_congr_left fun u hu ↦ (hall_kept u (List.dropLast_subset _ hu)).2.2.2.2
        rw [hmap]; exact hc.splits_nodup
      cross_iff := fun j ↦ by
        by_cases hj : j.1 < L_p.length
        · have hlj : (L_p ++ [ℓ])[j] = L_p[j.1]'hj := by
            simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
          rw [hlj]
          obtain ⟨hne0, hne1, hiff0⟩ := hc.cross_iff ⟨j.1, hj⟩
          simp only [Fin.getElem_fin] at hne0 hne1 hiff0
          refine ⟨hne0, hne1, ?_⟩
          rw [← hiff0]
          constructor <;> rintro ⟨k, hk, hsb⟩
          · rw [(hall_kept (us[k]'(by omega)) (List.getElem_mem (by omega))).2.2.2.2] at hsb
            exact ⟨k, hk, hsb⟩
          · refine ⟨k, hk, ?_⟩
            rw [(hall_kept (us[k]'(by omega)) (List.getElem_mem (by omega))).2.2.2.2]; exact hsb
        · have hj_lt : j.1 < L_p.length + 1 := by simpa using j.2
          have hj_eq : j.1 = L_p.length := by omega
          have hlj : (L_p ++ [ℓ])[j] = ℓ := by
            simp only [Fin.getElem_fin, hj_eq, List.getElem_append_right (le_refl _),
              Nat.sub_self, List.getElem_cons_zero]
          rw [hlj]
          refine ⟨hp0_ne, hp1_ne, iff_of_false ?_ hcross⟩
          rintro ⟨k, hk, hsb⟩
          rw [(hall_kept (us[k]'(by omega)) (List.getElem_mem (by omega))).2.2.2.2] at hsb
          have := hsb_lt _ (hc.mem_lt _ (List.getElem_mem (by omega))) (L₁.length + j.1) hsb
          omega
      last_tail := by
        dsimp only
        have hkp := hall_kept (us[us.length - 1]'(Nat.sub_lt hus_pos one_pos))
          (List.getElem_mem (Nat.sub_lt hus_pos one_pos))
        rw [hkp.2.2.2.1, hkp.2.2.2.2]; exact hc.last_tail }

/-- Single-step advancement of `MultiRefinesWith` across one `SubStepRefines ℓ idx` insertion. -/
private theorem multiRefinesWith_step {L₁ L_p : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    {arr₁ arr arr' : Arrangement} {sub : ℕ → List ℕ}
    (hm : MultiRefinesWith L₁ L_p arr₁ arr sub)
    (hsb_lt : ∀ v < arr.edges.size, ∀ k, (getEdge arr v).splitBy = some k →
      k < L₁.length + L_p.length)
    (hstep : SubStepRefines ℓ (L₁.length + L_p.length) arr arr') :
    ∃ sub' : ℕ → List ℕ,
      MultiRefinesWith L₁ (L_p ++ [ℓ]) arr₁ arr' sub' ∧
      (∀ e < arr₁.edges.size, ∀ u ∈ sub' e,
        u ∈ sub e ∨
        (arr.edges.size ≤ u ∧ ∃ v ∈ sub e, (getEdge arr' v).nextSub = some u)) := by
  classical
  have hv_ne : ∀ v < arr.edges.size,
      lineSign ℓ (getEdge arr v).pStart ≠ 0 ∧ lineSign ℓ (getEdge arr v).pEnd ≠ 0 := by
    intro v hv
    rcases hstep.split_or_kept v hv with h | ⟨_, _, _, hcr, _⟩
    · rcases h.2.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hper_edge : ∀ e (he : e < arr₁.edges.size),
      ∃ us' : List ℕ,
        EdgeChainOK L₁ (L_p ++ [ℓ]) arr₁ arr' e us' ∧
        (∀ u ∈ us', u ∈ sub e ∨
          (arr.edges.size ≤ u ∧ ∃ v ∈ sub e, (getEdge arr' v).nextSub = some u)) := by
    intro e he
    by_cases hcross : (0 < lineSign ℓ (getEdge arr₁ e).pStart ∧
        lineSign ℓ (getEdge arr₁ e).pEnd < 0) ∨
      (lineSign ℓ (getEdge arr₁ e).pStart < 0 ∧
        0 < lineSign ℓ (getEdge arr₁ e).pEnd)
    · exact edgeChainOK_step_cross (hm.chain_ok e he) hsb_lt hstep hv_ne hcross
    · exact ⟨sub e, edgeChainOK_step_nocross (hm.chain_ok e he) hsb_lt hstep hv_ne hcross,
        fun _ hu ↦ Or.inl hu⟩
  let sub' : ℕ → List ℕ := fun e ↦
    if he : e < arr₁.edges.size then Classical.choose (hper_edge e he) else []
  have hsub'_spec : ∀ e (he : e < arr₁.edges.size),
      EdgeChainOK L₁ (L_p ++ [ℓ]) arr₁ arr' e (sub' e) ∧
      (∀ u ∈ sub' e, u ∈ sub e ∨
        (arr.edges.size ≤ u ∧ ∃ v ∈ sub e, (getEdge arr' v).nextSub = some u)) := by
    intro e he
    have heq : sub' e = Classical.choose (hper_edge e he) := by
      dsimp only [sub']; simp only [he, ↓reduceDIte]
    rw [heq]; exact Classical.choose_spec (hper_edge e he)
  refine ⟨sub',
    { edges_mono := le_trans hm.edges_mono hstep.edges_mono
      base_splitBy_lt := hm.base_splitBy_lt
      chain_ok := fun e he ↦ (hsub'_spec e he).1
      disjoint := fun e₁ he₁ e₂ he₂ hne u hu₁ hu₂ ↦ by
        rcases (hsub'_spec e₁ he₁).2 u hu₁ with h1 | ⟨hge1, v₁, hv₁, hns₁⟩ <;>
        rcases (hsub'_spec e₂ he₂).2 u hu₂ with h2 | ⟨hge2, v₂, hv₂, hns₂⟩
        · exact hm.disjoint e₁ he₁ e₂ he₂ hne u h1 h2
        · have := (hm.chain_ok e₁ he₁).mem_lt u h1; omega
        · have := (hm.chain_ok e₂ he₂).mem_lt u h2; omega
        · have hv₁_lt := (hm.chain_ok e₁ he₁).mem_lt v₁ hv₁
          have hv₂_lt := (hm.chain_ok e₂ he₂).mem_lt v₂ hv₂
          have hv_eq : v₁ = v₂ := hstep.split_inj v₁ hv₁_lt v₂ hv₂_lt u hge1 hns₁ hns₂
          subst hv_eq
          exact hm.disjoint e₁ he₁ e₂ he₂ hne v₁ hv₁ hv₂ },
    fun e he ↦ (hsub'_spec e he).2⟩

/-! ### Section 4: `extendArrangementM`, `buildArrangementM`, and `buildTwoLayerArrangementM` -/

/-- Prefix helper: `LinesGP (L₁ ++ L₂)` restricts to `LinesGP L₁`. -/
private lemma linesGP_of_append_left {L₁ L₂ : List (ℝ × ℝ)} (h : LinesGP (L₁ ++ L₂)) :
    LinesGP L₁ := by
  have ht := h.take L₁.length
  simpa [List.take_left] using ht

/-- Full inductive specification for `extendArrangementM`: preserves `ArrInv`, establishes
`MultiRefines`, bounds `splitBy` and `nextSub`, bounds face/edge growth, and runs in
`O((|L₁| + |L₂|) * |L₂|)` time. -/
theorem extendArrangementM_spec {L₁ L₂ : List (ℝ × ℝ)} {box : BoundingBox} {arr₁ : Arrangement}
    (hinv₁ : ArrInv L₁ box arr₁) (hgp : LinesGP (L₁ ++ L₂)) (hbox : box.Valid (L₁ ++ L₂))
    (hns₁ : ∀ e < arr₁.edges.size, ∀ k, (getEdge arr₁ e).nextSub = some k → k < arr₁.edges.size)
    (hsb₁ : ∀ e < arr₁.edges.size, ∀ k, (getEdge arr₁ e).splitBy = some k → k < L₁.length) :
    let res := extendArrangementM arr₁ box L₁.length L₂
    ArrInv (L₁ ++ L₂) box res.ret ∧
    MultiRefines L₁ L₂ arr₁ res.ret ∧
    (∀ e < res.ret.edges.size, ∀ k, (getEdge res.ret e).nextSub = some k → k < res.ret.edges.size) ∧
    (∀ e < res.ret.edges.size, ∀ k, (getEdge res.ret e).splitBy = some k →
      k < (L₁ ++ L₂).length) ∧
    res.ret.faces.size ≤ arr₁.faces.size + (L₁.length + L₂.length) * L₂.length + L₂.length ∧
    res.ret.edges.size ≤ arr₁.edges.size + 4 * ((L₁.length + L₂.length) * L₂.length + L₂.length) ∧
    res.time ≤ 34 * ((L₁.length + L₂.length) * L₂.length + L₂.length) + 20 * L₂.length := by
  -- Prove by induction on the suffix `L_rem` accumulating into `L_p` (starting from `L_p = []`).
  suffices ∀ (L_rem L_p : List (ℝ × ℝ)) (arr : Arrangement) (sub : ℕ → List ℕ),
      ArrInv (L₁ ++ L_p) box arr →
      LinesGP (L₁ ++ L_p ++ L_rem) →
      box.Valid (L₁ ++ L_p ++ L_rem) →
      (∀ e < arr.edges.size, ∀ k, (getEdge arr e).nextSub = some k → k < arr.edges.size) →
      (∀ e < arr.edges.size, ∀ k, (getEdge arr e).splitBy = some k → k < (L₁ ++ L_p).length) →
      MultiRefinesWith L₁ L_p arr₁ arr sub →
      let res := extendArrangementM arr box (L₁ ++ L_p).length L_rem
      ArrInv (L₁ ++ L_p ++ L_rem) box res.ret ∧
      MultiRefines L₁ (L_p ++ L_rem) arr₁ res.ret ∧
      (∀ e < res.ret.edges.size, ∀ k, (getEdge res.ret e).nextSub = some k →
        k < res.ret.edges.size) ∧
      (∀ e < res.ret.edges.size, ∀ k, (getEdge res.ret e).splitBy = some k →
        k < (L₁ ++ L_p ++ L_rem).length) ∧
      res.ret.faces.size ≤
        arr.faces.size + (L₁.length + L_p.length + L_rem.length) * L_rem.length + L_rem.length ∧
      res.ret.edges.size ≤
        arr.edges.size +
          4 * ((L₁.length + L_p.length + L_rem.length) * L_rem.length + L_rem.length) ∧
      res.time ≤
        34 * ((L₁.length + L_p.length + L_rem.length) * L_rem.length + L_rem.length) +
          20 * L_rem.length by
    simpa only [List.append_nil, List.nil_append, List.length_nil, add_zero] using
      this L₂ [] arr₁ (fun e ↦ [e]) (by simpa using hinv₁) (by simpa using hgp)
        (by simpa using hbox) hns₁ (by simpa using hsb₁) (multiRefinesWith_nil hsb₁)
  intro L_rem
  induction L_rem with
  | nil =>
    intro L_p arr sub hinv _ _ hns hsb hm
    simp only [extendArrangementM, TimeM.ret_pure, TimeM.time_pure, List.append_nil,
      List.length_nil, mul_zero, add_zero]
    exact ⟨hinv, ⟨sub, hm⟩, hns, hsb, le_refl _, le_refl _, Nat.zero_le _⟩
  | cons ℓ rest ih =>
    intro L_p arr sub hinv hgp_all hbox_all hns hsb hm
    have hassoc : L₁ ++ L_p ++ ℓ :: rest = (L₁ ++ L_p ++ [ℓ]) ++ rest := by
      simp [List.append_assoc]
    have hgp_step : LinesGP (L₁ ++ L_p ++ [ℓ]) :=
      linesGP_of_append_left (hassoc ▸ hgp_all)
    have hbox_step : box.Valid (L₁ ++ L_p ++ [ℓ]) :=
      BoundingBox.Valid.of_append_left (hassoc ▸ hbox_all)
    obtain ⟨σ, hinvW⟩ := hinv
    have hins := insertLineM_spec hinvW hgp_step hbox_step hns
    obtain ⟨hinv', href', hns', hfsz', hesz', htime'⟩ := hins
    set arr' := (insertLineM arr box ℓ (L₁ ++ L_p).length).ret
    have hsb_lt' : ∀ e < arr'.edges.size, ∀ k, (getEdge arr' e).splitBy = some k →
        k < (L₁ ++ L_p ++ [ℓ]).length := by
      intro e he k hk
      rcases href'.splitBy_bound e he k hk with rfl | ⟨e0, he0, hk0⟩
      · simp
      · have := hsb e0 he0 k hk0
        simp only [List.length_append, List.length_singleton] at this ⊢; omega
    have hsb_step : ∀ v < arr.edges.size, ∀ k, (getEdge arr v).splitBy = some k →
        k < L₁.length + L_p.length := by
      intro v hv k hk; simpa only [List.length_append] using hsb v hv k hk
    have href_idx : SubStepRefines ℓ (L₁.length + L_p.length) arr arr' := by
      simpa only [List.length_append] using href'
    obtain ⟨sub', hm', _⟩ := multiRefinesWith_step hm hsb_step href_idx
    have hassoc2 : L₁ ++ (L_p ++ [ℓ]) = L₁ ++ L_p ++ [ℓ] := (List.append_assoc _ _ _).symm
    have hlen_next : (L₁ ++ (L_p ++ [ℓ])).length = (L₁ ++ L_p).length + 1 := by simp; omega
    have hgp_next : LinesGP (L₁ ++ (L_p ++ [ℓ]) ++ rest) := by
      simpa only [List.append_assoc, List.singleton_append] using hgp_all
    have hbox_next : box.Valid (L₁ ++ (L_p ++ [ℓ]) ++ rest) := by
      simpa only [List.append_assoc, List.singleton_append] using hbox_all
    have hih := ih (L_p ++ [ℓ]) arr' sub' (hassoc2.symm ▸ hinv') hgp_next hbox_next hns'
      (by simpa only [hassoc2] using hsb_lt') hm'
    have hstep_eq : extendArrangementM arr box (L₁ ++ L_p).length (ℓ :: rest) =
        (insertLineM arr box ℓ (L₁ ++ L_p).length >>= fun a ↦
          extendArrangementM a box ((L₁ ++ L_p).length + 1) rest) := rfl
    rw [hstep_eq]
    simp only [TimeM.ret_bind, TimeM.time_bind]
    rw [← hlen_next]
    obtain ⟨hinvF, hrefF, hnsF, hsbF, hfszF, heszF, htimeF⟩ := hih
    have h1 : L₁ ++ L_p ++ ℓ :: rest = L₁ ++ (L_p ++ [ℓ]) ++ rest := by simp [List.append_assoc]
    have h2 : L_p ++ ℓ :: rest = L_p ++ [ℓ] ++ rest := by simp [List.append_assoc]
    have hlen_lp : (L_p ++ [ℓ]).length = L_p.length + 1 := by simp
    have hlen_l1p : (L₁ ++ L_p).length = L₁.length + L_p.length := List.length_append
    have hlen_r : (ℓ :: rest).length = rest.length + 1 := rfl
    refine ⟨h1 ▸ hinvF, h2 ▸ hrefF, hnsF, h1 ▸ hsbF, ?_, ?_, ?_⟩
    · rw [hlen_lp] at hfszF; rw [hlen_l1p] at hfsz'; rw [hlen_r]
      dsimp only [arr'] at hfsz' hfszF
      nlinarith
    · rw [hlen_lp] at heszF; rw [hlen_l1p] at hesz'; rw [hlen_r]
      dsimp only [arr'] at hesz' heszF
      nlinarith
    · rw [hlen_lp] at htimeF; rw [hlen_r]
      have htime'_b : (insertLineM arr box ℓ (L₁ ++ L_p).length).time ≤
          34 * (L₁.length + L_p.length) + 20 := le_trans htime' (by rw [hlen_l1p])
      dsimp only [arr'] at htimeF
      nlinarith

/-- Specification of `buildArrangementM`: builds `A(L)` in `O(|L|²)` time with quadratic face
and edge counts. -/
theorem buildArrangementM_spec {L : List (ℝ × ℝ)} (hgp : LinesGP L) :
    let res := buildArrangementM L
    res.ret.1.Valid L ∧
    ArrInv L res.ret.1 res.ret.2 ∧
    res.ret.2.faces.size ≤ L.length * L.length + L.length + 1 ∧
    res.ret.2.edges.size ≤ 4 * (L.length * L.length + L.length) + 4 ∧
    res.time ≤ 35 * L.length * L.length + 55 * L.length := by
  dsimp only
  unfold buildArrangementM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hbox := computeBoundingBoxM_spec hgp
  set box := (computeBoundingBoxM L).ret
  have hinit := arrInv_init (box := box) (by simpa using hbox.1.take 0)
  have hip := initArrangement_props box
  have hext := extendArrangementM_spec (L₁ := []) (L₂ := L) hinit (by simpa using hgp)
    (by simpa using hbox.1)
    (fun e he k hk ↦ by rw [hip.2.2.1 e he] at hk; cases hk)
    (fun e he k hk ↦ by rw [hip.2.2.2 e he] at hk; cases hk)
  simp only [List.nil_append, List.length_nil, zero_add] at hext
  obtain ⟨hinv, _, _, _, hfsz, hesz, htime⟩ := hext
  refine ⟨hbox.1, hinv, by omega, by omega, ?_⟩
  have hbt := hbox.2
  nlinarith

/-- Specification of `buildTwoLayerArrangementM L₁ L₂`: constructs a shared valid bounding box,
the coarse arrangement `arr₁ = A(L₁)`, and the refined arrangement `arr₂ = A(L₁ ++ L₂)` with
`MultiRefines L₁ L₂ arr₁ arr₂`, all in `O((|L₁| + |L₂|)²)` time. -/
theorem buildTwoLayerArrangementM_spec {L₁ L₂ : List (ℝ × ℝ)} (hgp : LinesGP (L₁ ++ L₂)) :
    let res := buildTwoLayerArrangementM L₁ L₂
    let box := res.ret.1
    let arr₁ := res.ret.2.1
    let arr₂ := res.ret.2.2
    let N := L₁.length + L₂.length
    box.Valid (L₁ ++ L₂) ∧
    ArrInv L₁ box arr₁ ∧
    ArrInv (L₁ ++ L₂) box arr₂ ∧
    MultiRefines L₁ L₂ arr₁ arr₂ ∧
    arr₁.faces.size ≤ L₁.length * L₁.length + L₁.length + 1 ∧
    arr₁.edges.size ≤ 4 * (L₁.length * L₁.length + L₁.length) + 4 ∧
    arr₂.faces.size ≤ N * N + N + 1 ∧
    arr₂.edges.size ≤ 4 * (N * N + N) + 4 ∧
    res.time ≤ 35 * N * N + 55 * N := by
  dsimp only
  unfold buildTwoLayerArrangementM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hbox := computeBoundingBoxM_spec hgp
  set box := (computeBoundingBoxM (L₁ ++ L₂)).ret
  have hbox₁ : box.Valid L₁ := BoundingBox.Valid.of_append_left hbox.1
  have hgp₁ : LinesGP L₁ := linesGP_of_append_left hgp
  have hinit := arrInv_init (box := box) (by simpa using hbox₁.take 0)
  have hip := initArrangement_props box
  have hext₁ := extendArrangementM_spec (L₁ := []) (L₂ := L₁) hinit (by simpa using hgp₁)
    (by simpa using hbox₁)
    (fun e he k hk ↦ by rw [hip.2.2.1 e he] at hk; cases hk)
    (fun e he k hk ↦ by rw [hip.2.2.2 e he] at hk; cases hk)
  simp only [List.nil_append, List.length_nil, zero_add] at hext₁
  obtain ⟨hinv₁, _, hns₁, hsb₁, hfsz₁, hesz₁, htime₁⟩ := hext₁
  set arr₁ := (extendArrangementM (initArrangement box) box 0 L₁).ret
  have hext₂ := extendArrangementM_spec hinv₁ hgp hbox.1 hns₁ hsb₁
  obtain ⟨hinv₂, hm, _, _, hfsz₂, hesz₂, htime₂⟩ := hext₂
  refine ⟨hbox.1, hinv₁, hinv₂, hm, by omega, by omega, ?_, ?_, ?_⟩
  · have hquad : L₁.length * L₁.length + L₁.length +
        ((L₁.length + L₂.length) * L₂.length + L₂.length) ≤
        (L₁.length + L₂.length) * (L₁.length + L₂.length) + (L₁.length + L₂.length) := by
      nlinarith
    omega
  · have hquad : L₁.length * L₁.length + L₁.length +
        ((L₁.length + L₂.length) * L₂.length + L₂.length) ≤
        (L₁.length + L₂.length) * (L₁.length + L₂.length) + (L₁.length + L₂.length) := by
      nlinarith
    omega
  · have hbt : (computeBoundingBoxM (L₁ ++ L₂)).time =
        (L₁.length + L₂.length) * (L₁.length + L₂.length) + (L₁.length + L₂.length) := by
      simpa only [List.length_append] using hbox.2
    have hquad : L₁.length * L₁.length + L₁.length +
        ((L₁.length + L₂.length) * L₂.length + L₂.length) ≤
        (L₁.length + L₂.length) * (L₁.length + L₂.length) + (L₁.length + L₂.length) := by
      nlinarith
    nlinarith

/-! ### Section 5: `walkSubChainM` Correctness and Global Disjointness Charging -/

/-- Exact specification of `walkSubChainM` on a single coarse edge `e < arr₁.edges.size`:
returns all `L₂`-crossings along `e` in strictly increasing parameter order, with exact time equal
to the sub-edge count `sub e` (i.e. `crossings.length + 1`). -/
theorem walkSubChainM_spec_with {L₁ L₂ : List (ℝ × ℝ)} {arr₁ arr₂ : Arrangement}
    {sub : ℕ → List ℕ} (hm : MultiRefinesWith L₁ L₂ arr₁ arr₂ sub)
    {e : ℕ} (he : e < arr₁.edges.size) :
    let res := walkSubChainM arr₂ L₁.length arr₂.edges.size e
    let p₀ := (getEdge arr₁ e).pStart
    let p₁ := (getEdge arr₁ e).pEnd
    res.time = (sub e).length ∧
    res.ret.length + 1 = (sub e).length ∧
    (∀ (k : ℕ) (hk : k < res.ret.length),
      ∃ j : Fin L₂.length,
        res.ret[k].1 = L₁.length + j.1 ∧
        lineSign L₂[j] res.ret[k].2 = 0) ∧
    (∃ ts : List ℝ, ∃ hlen : ts.length = res.ret.length + 2,
      ts[0]'(by omega) = 0 ∧
      ts[res.ret.length + 1]'(by omega) = 1 ∧
      ts.Pairwise (· < ·) ∧
      ∀ (k : ℕ) (hk : k < res.ret.length),
        res.ret[k].2 = segLerp p₀ p₁ (ts[k + 1]'(by omega))) ∧
    (res.ret.map Prod.fst).Nodup ∧
    (∀ j : Fin L₂.length,
      lineSign L₂[j] p₀ ≠ 0 ∧ lineSign L₂[j] p₁ ≠ 0 ∧
      ((∃ q, (L₁.length + j.1, q) ∈ res.ret) ↔
       ((0 < lineSign L₂[j] p₀ ∧ lineSign L₂[j] p₁ < 0) ∨
        (lineSign L₂[j] p₀ < 0 ∧ 0 < lineSign L₂[j] p₁)))) := by
  have hc := hm.chain_ok e he
  set us := sub e
  have hus_pos : 0 < us.length := List.length_pos_of_ne_nil hc.ne_nil
  have hus_le : us.length ≤ arr₂.edges.size := by
    have hsub : us.toFinset ⊆ Finset.range arr₂.edges.size := fun u hu ↦ by
      rw [List.mem_toFinset] at hu
      exact Finset.mem_range.mpr (hc.mem_lt u hu)
    rw [← List.toFinset_card_of_nodup hc.nodup]
    simpa [Finset.card_range] using Finset.card_le_card hsub
  -- Core suffix induction proving exact return list and time for `walkSubChainM`.
  have hwalk : ∀ (rem i : ℕ) (hi : i + rem + 1 = us.length) (fuel : ℕ), rem + 1 ≤ fuel →
      let w := walkSubChainM arr₂ L₁.length fuel (us[i]'(by omega))
      w.time = rem + 1 ∧
      w.ret.length = rem ∧
      (∀ (k : ℕ) (hk : k < rem) (hkr : k < w.ret.length),
        (getEdge arr₂ (us[i + k]'(by omega))).splitBy = some (w.ret[k]'hkr).1 ∧
        (w.ret[k]'hkr).2 = (getEdge arr₂ (us[i + k]'(by omega))).pEnd) := by
    intro rem
    induction rem with
    | zero =>
      intro i hi fuel hfuel
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have hi_last : i = us.length - 1 := by omega
      have hsb_last : (getEdge arr₂ (us[i]'(by omega))).splitBy = (getEdge arr₁ e).splitBy := by
        simpa only [hi_last] using hc.last_tail.2
      have hval : walkSubChainM arr₂ L₁.length (fuel' + 1) (us[i]'(by omega)) =
          (tick1 >>= fun _ ↦ pure []) := by
        unfold walkSubChainM
        cases hsb : (getEdge arr₂ (us[i]'(by omega))).splitBy with
        | none => simp only [hsb]
        | some idx =>
          have hsb1 : (getEdge arr₁ e).splitBy = some idx := hsb_last.symm.trans hsb
          have hlt := hm.base_splitBy_lt e he idx hsb1
          have hnot : ¬ L₁.length ≤ idx := by omega
          cases hns : (getEdge arr₂ (us[i]'(by omega))).nextSub with
          | none => simp only [hsb, hns]
          | some nxt => simp only [hsb, hns, hnot, ↓reduceIte]
      dsimp only
      rw [hval]
      simp
    | succ rem ih =>
      intro i hi fuel hfuel
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      obtain ⟨hns, j, hsb, _⟩ := hc.links i (by omega)
      have hge : L₁.length ≤ L₁.length + j.1 := Nat.le_add_right _ _
      obtain ⟨hih_t, hih_l, hih_g⟩ := ih (i + 1) (by omega) fuel' (by omega)
      dsimp only at hih_t hih_l hih_g ⊢
      unfold walkSubChainM
      simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, hsb, hns, hge,
        ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      refine ⟨by omega, by simp [hih_l], fun k hk hkr ↦ ?_⟩
      cases k with
      | zero => simp [hsb]
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' := hih_g k' (by omega) (by omega)
        have hidx_eq : i + 1 + k' = i + (k' + 1) := by omega
        simpa only [hidx_eq] using hk'
  have hw := hwalk (us.length - 1) 0 (by omega) arr₂.edges.size (by omega)
  dsimp only at hw ⊢
  rw [hc.head_eq] at hw
  obtain ⟨htime, hlen, hget⟩ := hw
  obtain ⟨ts, hts_len, hts_0, hts_last, hts_pw, hts_seg⟩ := hc.params
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨_, j, hsb, hls⟩ := hc.links k (by omega)
    have hgk := hget k (by omega) hk
    simp only [zero_add] at hgk
    rw [hgk.1] at hsb
    injection hsb with hidx
    exact ⟨j, hidx, by rw [hgk.2]; exact hls⟩
  · refine ⟨ts, by omega, hts_0, ?_, hts_pw, fun k hk ↦ ?_⟩
    · have hlen_eq : (walkSubChainM arr₂ L₁.length arr₂.edges.size e).ret.length + 1 = us.length :=
        by omega
      simpa only [hlen_eq] using hts_last
    · have hgk := hget k (by omega) hk
      simp only [zero_add] at hgk
      rw [hgk.2]; exact (hts_seg k (by omega)).2
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at hab
    have hga := hget a (by omega) ha; simp only [zero_add] at hga
    have hgb := hget b (by omega) hb; simp only [zero_add] at hgb
    have hdl_a : a < us.dropLast.length := by rw [List.length_dropLast]; omega
    have hdl_b : b < us.dropLast.length := by rw [List.length_dropLast]; omega
    have hsb_eq :
        (us.dropLast.map (fun u ↦ (getEdge arr₂ u).splitBy))[a]'(by
          rw [List.length_map]; exact hdl_a) =
        (us.dropLast.map (fun u ↦ (getEdge arr₂ u).splitBy))[b]'(by
          rw [List.length_map]; exact hdl_b) := by
      simp only [List.getElem_map, List.getElem_dropLast]
      rw [hga.1, hgb.1, hab]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.splits_nodup).mp hsb_eq)
  · intro j
    obtain ⟨hne0, hne1, hiff⟩ := hc.cross_iff j
    refine ⟨hne0, hne1, ?_⟩
    rw [← hiff]
    constructor
    · rintro ⟨q, hmem⟩
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      have hgk := hget k (by omega) hk; simp only [zero_add] at hgk
      refine ⟨k, by omega, ?_⟩
      rw [hgk.1, hkeq]
    · rintro ⟨k, hk, hsb⟩
      have hgk := hget k (by omega) (by omega); simp only [zero_add] at hgk
      rw [hgk.1] at hsb; injection hsb with hidx
      refine ⟨((walkSubChainM arr₂ L₁.length arr₂.edges.size e).ret[k]'(by omega)).2, ?_⟩
      have hmem := List.getElem_mem (l := (walkSubChainM arr₂ L₁.length arr₂.edges.size e).ret)
        (n := k) (by omega)
      rw [← hidx]; exact hmem

/-- Existential `MultiRefines` wrapper around `walkSubChainM_spec_with`. -/
theorem walkSubChainM_spec {L₁ L₂ : List (ℝ × ℝ)} {arr₁ arr₂ : Arrangement}
    (hm : MultiRefines L₁ L₂ arr₁ arr₂) {e : ℕ} (he : e < arr₁.edges.size) :
    let res := walkSubChainM arr₂ L₁.length arr₂.edges.size e
    let p₀ := (getEdge arr₁ e).pStart
    let p₁ := (getEdge arr₁ e).pEnd
    res.time = res.ret.length + 1 ∧
    (∀ (k : ℕ) (hk : k < res.ret.length),
      ∃ j : Fin L₂.length,
        res.ret[k].1 = L₁.length + j.1 ∧
        lineSign L₂[j] res.ret[k].2 = 0) ∧
    (∃ ts : List ℝ, ∃ hlen : ts.length = res.ret.length + 2,
      ts[0]'(by omega) = 0 ∧
      ts[res.ret.length + 1]'(by omega) = 1 ∧
      ts.Pairwise (· < ·) ∧
      ∀ (k : ℕ) (hk : k < res.ret.length),
        res.ret[k].2 = segLerp p₀ p₁ (ts[k + 1]'(by omega))) ∧
    (res.ret.map Prod.fst).Nodup ∧
    (∀ j : Fin L₂.length,
      lineSign L₂[j] p₀ ≠ 0 ∧ lineSign L₂[j] p₁ ≠ 0 ∧
      ((∃ q, (L₁.length + j.1, q) ∈ res.ret) ↔
       ((0 < lineSign L₂[j] p₀ ∧ lineSign L₂[j] p₁ < 0) ∨
        (lineSign L₂[j] p₀ < 0 ∧ 0 < lineSign L₂[j] p₁)))) := by
  obtain ⟨sub, hmw⟩ := hm
  obtain ⟨ht, hl, h1, h2, h3, h4⟩ := walkSubChainM_spec_with hmw he
  exact ⟨by omega, h1, h2, h3, h4⟩

/-- Global disjointness charging: walking any duplicate-free list `es` of coarse half-edges
spends at most `arr₂.edges.size` ticks in total. -/
theorem sum_walkSubChainM_time_le {L₁ L₂ : List (ℝ × ℝ)} {arr₁ arr₂ : Arrangement}
    (hm : MultiRefines L₁ L₂ arr₁ arr₂) (es : List ℕ) (hnd : es.Nodup)
    (hlt : ∀ e ∈ es, e < arr₁.edges.size) :
    (es.map (fun e ↦ (walkSubChainM arr₂ L₁.length arr₂.edges.size e).time)).sum ≤
      arr₂.edges.size := by
  obtain ⟨sub, hmw⟩ := hm
  have heq : (es.map (fun e ↦ (walkSubChainM arr₂ L₁.length arr₂.edges.size e).time)).sum =
      (es.flatMap sub).length := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun e he ↦ (walkSubChainM_spec_with hmw (hlt e he)).1
  rw [heq]
  have hnd_flat : (es.flatMap sub).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e he ↦ (hmw.chain_ok e (hlt e he)).nodup, ?_⟩
    exact hnd.imp_of_mem fun {e₁ e₂} he₁ he₂ hne ↦
      List.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hmw.disjoint e₁ (hlt e₁ he₁) e₂ (hlt e₂ he₂) hne u hu₁ hu₂
  have hsub : (es.flatMap sub).toFinset ⊆ Finset.range arr₂.edges.size := by
    intro u hu
    rw [List.mem_toFinset, List.mem_flatMap] at hu
    obtain ⟨e, he, hu_e⟩ := hu
    exact Finset.mem_range.mpr ((hmw.chain_ok e (hlt e he)).mem_lt u hu_e)
  rw [← List.toFinset_card_of_nodup hnd_flat]
  simpa [Finset.card_range] using Finset.card_le_card hsub

/-- Helper: mapping and summing over a `flatMap` equals summing per-element mapped sums. -/
private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Scanning every face boundary of `arr₁` via `walkSubChainM` takes at most `arr₂.edges.size`
ticks across all faces combined. -/
theorem sum_allFaces_walkSubChainM_time_le {L₁ L₂ : List (ℝ × ℝ)} {box : BoundingBox}
    {arr₁ arr₂ : Arrangement} (hinv₁ : ArrInv L₁ box arr₁) (hm : MultiRefines L₁ L₂ arr₁ arr₂) :
    ((List.range arr₁.faces.size).map (fun f ↦
      ((arr₁.faces.getD f ⟨[]⟩).edges.map (fun e ↦
        (walkSubChainM arr₂ L₁.length arr₂.edges.size e).time)).sum)).sum ≤
      arr₂.edges.size := by
  obtain ⟨σ, hinvW⟩ := hinv₁
  set allE : List ℕ := (List.range arr₁.faces.size).flatMap (fun f ↦ (arr₁.faces.getD f ⟨[]⟩).edges)
  have hsum_eq :
      ((List.range arr₁.faces.size).map (fun f ↦
        ((arr₁.faces.getD f ⟨[]⟩).edges.map (fun e ↦
          (walkSubChainM arr₂ L₁.length arr₂.edges.size e).time)).sum)).sum =
      (allE.map (fun e ↦ (walkSubChainM arr₂ L₁.length arr₂.edges.size e).time)).sum := by
    dsimp only [allE]
    exact (sum_map_flatMap _ _ _).symm
  rw [hsum_eq]
  refine sum_walkSubChainM_time_le hm allE ?_ ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · have hfl : f < arr₁.faces.size := List.mem_range.mp hf
      simpa [Array.getD, hfl] using hinvW.face_edges_nodup f hfl
    · exact (List.nodup_range).imp_of_mem fun {f₁ f₂} hf₁ hf₂ hne ↦ by
        have h1 : f₁ < arr₁.faces.size := List.mem_range.mp hf₁
        have h2 : f₂ < arr₁.faces.size := List.mem_range.mp hf₂
        refine List.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        have ho1 := hinvW.face_edges_owner f₁ h1 e (by simpa [Array.getD, h1] using he₁)
        have ho2 := hinvW.face_edges_owner f₂ h2 e (by simpa [Array.getD, h2] using he₂)
        exact hne (ho1.symm.trans ho2)
  · intro e he
    rw [List.mem_flatMap] at he
    obtain ⟨f, hf, hef⟩ := he
    have hfl : f < arr₁.faces.size := List.mem_range.mp hf
    exact hinvW.face_edges_lt f hfl e (by simpa [Array.getD, hfl] using hef)

end Papers.arxiv_2401_02897

