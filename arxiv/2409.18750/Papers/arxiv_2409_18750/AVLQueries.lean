module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LatencyUpdates
public import CslibFrontier.DataStructure.AVLTree.Impl
import Mathlib.Order.Prod.Lex.Basic

/-!
# Verified Prefix/Suffix, Range-Summary, and Cursor Queries on `Cslib.DataStructure.AVLTree`

This module extends `CslibFrontier`'s height-balanced `Cslib.DataStructure.AVLTree` with the
exact logarithmic-height queries required by Sections 2–4 of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`), without duplicating AVL
balancing proofs:

## Main definitions

* `avlMaxPrefix`, `avlMinSuffix` (with visit counters `avlMaxPrefixVisits`, `avlMinSuffixVisits`):
  single-path `O(log |s|)` predecessor/successor and projection-threshold queries (`pred`, `succ`,
  `strictPred`, `strictSucc`, `blockPredAtTime`, head-range queries).
* `avlSuffixBest`, `avlPrefixMaxDep`, `avlDomThreshold` (with visit counters):
  single-path `O(log |λ(e_v)|)` augmented-BST range queries realizing `extNextHopLabel` and
  `domThreshold` (`main.tex:541, 554, 578`).
* `avlCursorMaxPrefix`: step-by-step `O(1)`-per-level BST cursor descent for external-oracle binary
  search (used by upward `LD(u, v, t)` queries in `O(log L · log M)` time, `main.tex:460`).
* `avlOfList`, `avlOfListVisits`: concrete `AVLTree` construction from a list with total visit
  bound `≤ l.length * (2 * Nat.log 2 (l.length + 1))`.

## Main results

* `avlMaxPrefix_eq_max`, `avlMinSuffix_eq_min`: exact `Finset` maximum/minimum specifications with
  visit bounds `≤ t.cachedHeight ≤ 2 * Nat.log 2 (t.elements.card + 1)`.
* `avlSuffixBest_eq_extNextHopLabel`, `avlDomThreshold_eq_domThreshold`: exact `NextHop` and
  domination-threshold equivalence with `O(log |λ(e_v)|)` visit bounds.
* `avlCursorMaxPrefix_eq_max`: exactness and `≤ t.cachedHeight` step bound for interactive cursor
  binary search.
* `avlOfList_valid`, `avlOfList_elements`, `avlOfListVisits_le`: linear-space, `O(k log k)` build.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-! ### Prefix-Maximum and Suffix-Minimum Single-Path Queries on `AVLTree` -/

section PrefixSuffix

variable {α : Type} [LinearOrder α]

/-- Single-path BST query returning the maximum key `x ∈ t` satisfying an antitone predicate `p`. -/
def avlMaxPrefix (p : α → Bool) : AVLTree α → Option α
  | .nil => none
  | .node a _ l r => if p a then (avlMaxPrefix p r).or (some a) else avlMaxPrefix p l

/-- Number of internal AVL nodes visited by `avlMaxPrefix p t`. -/
def avlMaxPrefixVisits (p : α → Bool) : AVLTree α → ℕ
  | .nil => 0
  | .node a _ l r => 1 + if p a then avlMaxPrefixVisits p r else avlMaxPrefixVisits p l

omit [LinearOrder α] in
theorem avlMaxPrefixVisits_le_cachedHeight (p : α → Bool) {t : AVLTree α}
    (hc : HeightConsistent t) : avlMaxPrefixVisits p t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlMaxPrefixVisits, cachedHeight]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlMaxPrefixVisits, cachedHeight]
    split_ifs
    · have := ihr hcr; omega
    · have := ihl hcl; omega

theorem avlMaxPrefix_eq_max (p : α → Bool)
    (hanti : ∀ x y, x ≤ y → p y = true → p x = true) {t : AVLTree α} (ho : Ordered t) :
    avlMaxPrefix p t =
      WithBot.recBotCoe (none : Option α) some ((t.elements.filter (fun x => p x = true)).max) := by
  induction t with
  | nil => simp [avlMaxPrefix]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hlt, hgt⟩ := ho
    simp only [avlMaxPrefix, elements_node]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte]
      have hfilt : (Insert.insert a (elements l ∪ elements r)).filter (fun x => p x = true) =
          Insert.insert a ((elements l).filter (fun x => p x = true) ∪
            (elements r).filter (fun x => p x = true)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hl | hr, hpx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hl, hpx⟩)
          · exact Or.inr (Or.inr ⟨hr, hpx⟩)
        · rintro (rfl | ⟨hl, hpx⟩ | ⟨hr, hpx⟩)
          · exact ⟨Or.inl rfl, hpa⟩
          · exact ⟨Or.inr (Or.inl hl), hpx⟩
          · exact ⟨Or.inr (Or.inr hr), hpx⟩
      rw [hfilt, ihr hor]
      cases hrmax : ((elements r).filter (fun x => p x = true)).max with
      | bot =>
        simp only [WithBot.recBotCoe_bot, Option.or_some]
        rw [Finset.max_eq_bot] at hrmax
        rw [hrmax, Finset.union_empty]
        have hmax_a : (Insert.insert a
            ((elements l).filter (fun x => p x = true))).max = (a : WithBot α) := by
          refine le_antisymm ?_ (Finset.le_max (Finset.mem_insert_self a _))
          rw [Finset.max_le_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxl
          · exact le_rfl
          · exact WithBot.coe_le_coe.mpr (le_of_lt (hlt x (Finset.mem_filter.mp hxl).1))
        rw [hmax_a]; rfl
      | coe m =>
        simp only [WithBot.recBotCoe_coe, Option.some_or]
        have hm_mem := Finset.mem_of_max hrmax
        have ham : a < m := hgt m (Finset.mem_filter.mp hm_mem).1
        have hmax_m : (Insert.insert a ((elements l).filter (fun x => p x = true) ∪
            (elements r).filter (fun x => p x = true))).max = (m : WithBot α) := by
          refine le_antisymm ?_
            (Finset.le_max (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm_mem)))
          rw [Finset.max_le_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact WithBot.coe_le_coe.mpr (le_of_lt ham)
          · rcases Finset.mem_union.mp hxu with hxl | hxr
            · exact WithBot.coe_le_coe.mpr
                (le_of_lt (lt_trans (hlt x (Finset.mem_filter.mp hxl).1) ham))
            · exact WithBot.coe_le_coe.mpr (Finset.le_max_of_eq hxr hrmax)
        rw [hmax_m]; rfl
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      have hfilt : (Insert.insert a (elements l ∪ elements r)).filter (fun x => p x = true) =
          (elements l).filter (fun x => p x = true) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hl | hr, hpx⟩
          · exact (hpa hpx).elim
          · exact ⟨hl, hpx⟩
          · exact (hpa (hanti a x (le_of_lt (hgt x hr)) hpx)).elim
        · rintro ⟨hl, hpx⟩
          exact ⟨Or.inr (Or.inl hl), hpx⟩
      rw [hfilt]
      exact ihl hol

/-- Single-path BST query returning the minimum key `x ∈ t` satisfying a monotone predicate `q`. -/
def avlMinSuffix (q : α → Bool) : AVLTree α → Option α
  | .nil => none
  | .node a _ l r => if q a then (avlMinSuffix q l).or (some a) else avlMinSuffix q r

/-- Number of internal AVL nodes visited by `avlMinSuffix q t`. -/
def avlMinSuffixVisits (q : α → Bool) : AVLTree α → ℕ
  | .nil => 0
  | .node a _ l r => 1 + if q a then avlMinSuffixVisits q l else avlMinSuffixVisits q r

omit [LinearOrder α] in
theorem avlMinSuffixVisits_le_cachedHeight (q : α → Bool) {t : AVLTree α}
    (hc : HeightConsistent t) : avlMinSuffixVisits q t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlMinSuffixVisits, cachedHeight]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlMinSuffixVisits, cachedHeight]
    split_ifs
    · have := ihl hcl; omega
    · have := ihr hcr; omega

theorem avlMinSuffix_eq_min (q : α → Bool)
    (hmono : ∀ x y, x ≤ y → q x = true → q y = true) {t : AVLTree α} (ho : Ordered t) :
    avlMinSuffix q t =
      WithTop.recTopCoe (none : Option α) some ((t.elements.filter (fun x => q x = true)).min) := by
  induction t with
  | nil => simp [avlMinSuffix]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hlt, hgt⟩ := ho
    simp only [avlMinSuffix, elements_node]
    by_cases hqa : q a = true
    · simp only [hqa, ↓reduceIte]
      have hfilt : (Insert.insert a (elements l ∪ elements r)).filter (fun x => q x = true) =
          Insert.insert a ((elements l).filter (fun x => q x = true) ∪
            (elements r).filter (fun x => q x = true)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hl | hr, hqx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hl, hqx⟩)
          · exact Or.inr (Or.inr ⟨hr, hqx⟩)
        · rintro (rfl | ⟨hl, hqx⟩ | ⟨hr, hqx⟩)
          · exact ⟨Or.inl rfl, hqa⟩
          · exact ⟨Or.inr (Or.inl hl), hqx⟩
          · exact ⟨Or.inr (Or.inr hr), hqx⟩
      rw [hfilt, ihl hol]
      cases hlmin : ((elements l).filter (fun x => q x = true)).min with
      | top =>
        simp only [WithTop.recTopCoe_top, Option.or_some]
        rw [Finset.min_eq_top] at hlmin
        rw [hlmin, Finset.empty_union]
        have hmin_a : (Insert.insert a
            ((elements r).filter (fun x => q x = true))).min = (a : WithTop α) := by
          refine le_antisymm (Finset.min_le (Finset.mem_insert_self a _)) ?_
          rw [Finset.le_min_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxr
          · exact le_rfl
          · exact WithTop.coe_le_coe.mpr (le_of_lt (hgt x (Finset.mem_filter.mp hxr).1))
        rw [hmin_a]; rfl
      | coe m =>
        simp only [WithTop.recTopCoe_coe, Option.some_or]
        have hm_mem := Finset.mem_of_min hlmin
        have hma : m < a := hlt m (Finset.mem_filter.mp hm_mem).1
        have hmin_m : (Insert.insert a ((elements l).filter (fun x => q x = true) ∪
            (elements r).filter (fun x => q x = true))).min = (m : WithTop α) := by
          refine le_antisymm
            (Finset.min_le (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm_mem))) ?_
          rw [Finset.le_min_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact WithTop.coe_le_coe.mpr (le_of_lt hma)
          · rcases Finset.mem_union.mp hxu with hxl | hxr
            · exact WithTop.coe_le_coe.mpr (Finset.min_le_of_eq hxl hlmin)
            · exact WithTop.coe_le_coe.mpr
                (le_of_lt (lt_trans hma (hgt x (Finset.mem_filter.mp hxr).1)))
        rw [hmin_m]; rfl
    · simp only [hqa, Bool.false_eq_true, ↓reduceIte]
      have hfilt : (Insert.insert a (elements l ∪ elements r)).filter (fun x => q x = true) =
          (elements r).filter (fun x => q x = true) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hl | hr, hqx⟩
          · exact (hqa hqx).elim
          · exact (hqa (hmono x a (le_of_lt (hlt x hl)) hqx)).elim
          · exact ⟨hr, hqx⟩
        · rintro ⟨hr, hqx⟩
          exact ⟨Or.inr (Or.inr hr), hqx⟩
      rw [hfilt]
      exact ihr hor

end PrefixSuffix

/-! ### Augmented Range-Summary Queries for Latency Dictionaries (`main.tex:541`) -/

section LatencyRangeQueries

/-- Combine two candidate `NextHop` labels `(ℓ, α)` by keeping the one with smaller arrival time,
breaking ties in favor of larger departure time (`main.tex:517`). -/
def combineNextHop (a b : Option (ℤ × ℤ)) : Option (ℤ × ℤ) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some p, some q =>
    if p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 ≤ p.1) then some p else some q

theorem combineNextHop_spec {S₁ S₂ : Finset (ℤ × ℤ)} {t : ExtInt} :
    combineNextHop (extNextHopLabel S₁ t) (extNextHopLabel S₂ t) =
      extNextHopLabel (S₁ ∪ S₂) t := by
  cases h1 : extNextHopLabel S₁ t with
  | none =>
    simp only [combineNextHop]
    have h1' := extNextHopLabel_eq_none_iff.mp h1
    cases h2 : extNextHopLabel S₂ t with
    | none =>
      symm; rw [extNextHopLabel_eq_none_iff]
      intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact h1' p hp₁
      · exact (extNextHopLabel_eq_none_iff.mp h2) p hp₂
    | some q =>
      rcases q with ⟨ℓ₂, α₂⟩
      obtain ⟨hqS₂, hqt, hmin₂, hmax₂⟩ := extNextHopLabel_eq_some_iff.mp h2
      symm
      refine extNextHopLabel_eq_some_iff.mpr ⟨Finset.mem_union_right _ hqS₂, hqt, ?_, ?_⟩
      · intro r hr hrt
        rcases Finset.mem_union.mp hr with hr₁ | hr₂
        · exact (not_lt_of_ge hrt (h1' r hr₁)).elim
        · exact hmin₂ r hr₂ hrt
      · intro r hr hrt hra
        rcases Finset.mem_union.mp hr with hr₁ | hr₂
        · exact (not_lt_of_ge hrt (h1' r hr₁)).elim
        · exact hmax₂ r hr₂ hrt hra
  | some p =>
    rcases p with ⟨ℓ₁, α₁⟩
    obtain ⟨hpS₁, hpt, hmin₁, hmax₁⟩ := extNextHopLabel_eq_some_iff.mp h1
    cases h2 : extNextHopLabel S₂ t with
    | none =>
      simp only [combineNextHop]
      have h2' := extNextHopLabel_eq_none_iff.mp h2
      symm
      refine extNextHopLabel_eq_some_iff.mpr ⟨Finset.mem_union_left _ hpS₁, hpt, ?_, ?_⟩
      · intro r hr hrt
        rcases Finset.mem_union.mp hr with hr₁ | hr₂
        · exact hmin₁ r hr₁ hrt
        · exact (not_lt_of_ge hrt (h2' r hr₂)).elim
      · intro r hr hrt hra
        rcases Finset.mem_union.mp hr with hr₁ | hr₂
        · exact hmax₁ r hr₁ hrt hra
        · exact (not_lt_of_ge hrt (h2' r hr₂)).elim
    | some q =>
      rcases q with ⟨ℓ₂, α₂⟩
      obtain ⟨hqS₂, hqt, hmin₂, hmax₂⟩ := extNextHopLabel_eq_some_iff.mp h2
      simp only [combineNextHop]
      split_ifs with hpref
      · symm
        refine extNextHopLabel_eq_some_iff.mpr ⟨Finset.mem_union_left _ hpS₁, hpt, ?_, ?_⟩
        · intro r hr hrt
          rcases Finset.mem_union.mp hr with hr₁ | hr₂
          · exact hmin₁ r hr₁ hrt
          · have := hmin₂ r hr₂ hrt; rcases hpref with hlt | ⟨heq, _⟩ <;> omega
        · intro r hr hrt hra
          rcases Finset.mem_union.mp hr with hr₁ | hr₂
          · exact hmax₁ r hr₁ hrt hra
          · have hle := hmin₂ r hr₂ hrt
            rcases hpref with hlt | ⟨heq, hdep⟩
            · omega
            · have := hmax₂ r hr₂ hrt (hra.trans heq); omega
      · symm
        refine extNextHopLabel_eq_some_iff.mpr ⟨Finset.mem_union_right _ hqS₂, hqt, ?_, ?_⟩
        · intro r hr hrt
          rcases Finset.mem_union.mp hr with hr₁ | hr₂
          · have := hmin₁ r hr₁ hrt
            push Not at hpref
            have hle : α₂ ≤ α₁ := hpref.1
            omega
          · exact hmin₂ r hr₂ hrt
        · intro r hr hrt hra
          rcases Finset.mem_union.mp hr with hr₁ | hr₂
          · have hle := hmin₁ r hr₁ hrt
            push Not at hpref
            have hαeq : α₁ = α₂ := by have := hpref.1; omega
            have hdep : ℓ₁ < ℓ₂ := hpref.2 hαeq
            have := hmax₁ r hr₁ hrt (hra.trans hαeq.symm)
            omega
          · exact hmax₂ r hr₂ hrt hra

/-- Subtree `NextHop` summary cached at each node of a departure-ordered `AVLTree (ℤ ×ₗ ℤ)`. -/
def avlSubtreeBest : AVLTree (ℤ ×ₗ ℤ) → Option (ℤ × ℤ)
  | .nil => none
  | .node a _ l r =>
    combineNextHop (some (ofLex a)) (combineNextHop (avlSubtreeBest l) (avlSubtreeBest r))

theorem avlSubtreeBest_eq_extNextHopLabel_bot (t : AVLTree (ℤ ×ₗ ℤ)) :
    avlSubtreeBest t = extNextHopLabel (t.elements.image ofLex) ⊥ := by
  induction t with
  | nil =>
    simp only [avlSubtreeBest, elements_nil, Finset.image_empty]
    symm; exact extNextHopLabel_eq_none_iff.mpr (by simp)
  | node a _ l r ihl ihr =>
    simp only [avlSubtreeBest, ihl, ihr, elements_node, Finset.image_insert, Finset.image_union,
      combineNextHop_spec]
    have hsing : some (ofLex a) = extNextHopLabel {ofLex a} ⊥ := by
      symm
      refine extNextHopLabel_eq_some_iff.mpr ⟨Finset.mem_singleton_self _, bot_le, ?_, ?_⟩
      · intro q hq _; rw [Finset.mem_singleton.mp hq]; exact le_rfl
      · intro q hq _ _; rw [Finset.mem_singleton.mp hq]; exact le_rfl
    rw [hsing, combineNextHop_spec, Finset.singleton_union]

/-- Single-path augmented-BST suffix query computing `extNextHopLabel` on a departure-ordered
`AVLTree (ℤ ×ₗ ℤ)` using `O(1)` cached `avlSubtreeBest` summaries on right subtrees. -/
def avlSuffixBest (lo : ExtInt) : AVLTree (ℤ ×ₗ ℤ) → Option (ℤ × ℤ)
  | .nil => none
  | .node a _ l r =>
    if lo ≤ ofInt (ofLex a).1 then
      combineNextHop (some (ofLex a)) (combineNextHop (avlSuffixBest lo l) (avlSubtreeBest r))
    else
      avlSuffixBest lo r

/-- Number of internal AVL nodes visited along the single root-to-leaf path of `avlSuffixBest`. -/
def avlSuffixBestVisits (lo : ExtInt) : AVLTree (ℤ ×ₗ ℤ) → ℕ
  | .nil => 0
  | .node a _ l r =>
    1 + if lo ≤ ofInt (ofLex a).1 then avlSuffixBestVisits lo l else avlSuffixBestVisits lo r

theorem avlSuffixBestVisits_le_cachedHeight (lo : ExtInt) {t : AVLTree (ℤ ×ₗ ℤ)}
    (hc : HeightConsistent t) : avlSuffixBestVisits lo t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlSuffixBestVisits, cachedHeight]
  | node a _ l r ihl ihr =>
    obtain ⟨_, hcl, hcr⟩ := hc
    simp only [avlSuffixBestVisits, cachedHeight]
    split_ifs
    · have := ihl hcl; omega
    · have := ihr hcr; omega

private theorem extNextHopLabel_eq_bot_of_forall_ge {S : Finset (ℤ × ℤ)} {lo : ExtInt}
    (hge : ∀ p ∈ S, lo ≤ ofInt p.1) : extNextHopLabel S lo = extNextHopLabel S ⊥ := by
  cases h : extNextHopLabel S ⊥ with
  | none =>
    rw [extNextHopLabel_eq_none_iff] at h ⊢
    intro p hp; exact (not_lt_of_ge bot_le (h p hp)).elim
  | some q =>
    rcases q with ⟨ℓ', α'⟩
    obtain ⟨hqS, _, hmin, hmax⟩ := extNextHopLabel_eq_some_iff.mp h
    exact extNextHopLabel_eq_some_iff.mpr
      ⟨hqS, hge _ hqS, fun r hr _ => hmin r hr bot_le, fun r hr _ hra => hmax r hr bot_le hra⟩

private theorem extNextHopLabel_eq_none_of_forall_lt {S : Finset (ℤ × ℤ)} {lo : ExtInt}
    (hlt : ∀ p ∈ S, ofInt p.1 < lo) : extNextHopLabel S lo = none :=
  extNextHopLabel_eq_none_iff.mpr hlt

theorem avlSuffixBest_eq_extNextHopLabel (lo : ExtInt) {t : AVLTree (ℤ ×ₗ ℤ)} (ho : Ordered t) :
    avlSuffixBest lo t = extNextHopLabel (t.elements.image ofLex) lo := by
  induction t with
  | nil =>
    simp only [avlSuffixBest, elements_nil, Finset.image_empty]
    symm; exact extNextHopLabel_eq_none_iff.mpr (by simp)
  | node a _ l r ihl ihr =>
    obtain ⟨hol, hor, hlt, hgt⟩ := ho
    simp only [avlSuffixBest, elements_node, Finset.image_insert, Finset.image_union]
    rw [← Finset.singleton_union]
    by_cases hle : lo ≤ ofInt (ofLex a).1
    · simp only [hle, ↓reduceIte]
      rw [ihl hol, avlSubtreeBest_eq_extNextHopLabel_bot]
      have hr_ge : ∀ p ∈ (elements r).image ofLex, lo ≤ ofInt p.1 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hxr, rfl⟩
        have hax : a < x := hgt x hxr
        have h1 : (ofLex a).1 ≤ (ofLex x).1 := by
          rcases Prod.Lex.lt_iff.mp hax with h | ⟨h, _⟩ <;> omega
        exact hle.trans (ofInt_le_ofInt.mpr h1)
      have ha_sing : some (ofLex a) = extNextHopLabel {ofLex a} lo := by
        symm
        refine extNextHopLabel_eq_some_iff.mpr ⟨Finset.mem_singleton_self _, hle, ?_, ?_⟩
        · intro q hq _; rw [Finset.mem_singleton.mp hq]; exact le_rfl
        · intro q hq _ _; rw [Finset.mem_singleton.mp hq]; exact le_rfl
      rw [← extNextHopLabel_eq_bot_of_forall_ge hr_ge, ha_sing,
        combineNextHop_spec, combineNextHop_spec]
    · simp only [hle, ↓reduceIte]
      rw [ihr hor]
      have hlo_gt : ofInt (ofLex a).1 < lo := lt_of_not_ge hle
      have hl_lt : ∀ p ∈ (elements l).image ofLex, ofInt p.1 < lo := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hxl, rfl⟩
        have hxa : x < a := hlt x hxl
        have h1 : (ofLex x).1 ≤ (ofLex a).1 := by
          rcases Prod.Lex.lt_iff.mp hxa with h | ⟨h, _⟩ <;> omega
        exact lt_of_le_of_lt (ofInt_le_ofInt.mpr h1) hlo_gt
      have hnone_a : extNextHopLabel {ofLex a} lo = none :=
        extNextHopLabel_eq_none_of_forall_lt
          (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hlo_gt)
      have hnone_l : extNextHopLabel ((elements l).image ofLex) lo = none :=
        extNextHopLabel_eq_none_of_forall_lt hl_lt
      rw [← combineNextHop_spec, ← combineNextHop_spec, hnone_a, hnone_l]
      rfl

/-- Subtree maximum-departure summary cached at each node of an arrival-ordered `AVLTree (ℤ ×ₗ ℤ)`
storing `toLex (α, ℓ)`. -/
def avlSubtreeMaxDep : AVLTree (ℤ ×ₗ ℤ) → WithBot ℤ
  | .nil => ⊥
  | .node a _ l r => max ((ofLex a).2 : WithBot ℤ) (max (avlSubtreeMaxDep l) (avlSubtreeMaxDep r))

theorem avlSubtreeMaxDep_eq_max (t : AVLTree (ℤ ×ₗ ℤ)) :
    avlSubtreeMaxDep t = (t.elements.image (fun x => (ofLex x).2)).max := by
  induction t with
  | nil => simp [avlSubtreeMaxDep]
  | node a _ l r ihl ihr =>
    simp only [avlSubtreeMaxDep, ihl, ihr, elements_node, Finset.image_insert, Finset.image_union,
      Finset.max_insert, Finset.max_union]

/-- Single-path augmented-BST prefix query returning `max { ℓ'' | (α'', ℓ'') ∈ t ∧ α'' < α }` on
an arrival-ordered `AVLTree (ℤ ×ₗ ℤ)` using `O(1)` cached `avlSubtreeMaxDep` summaries. -/
def avlPrefixStrictMaxDep (α : ℤ) : AVLTree (ℤ ×ₗ ℤ) → WithBot ℤ
  | .nil => ⊥
  | .node a _ l r =>
    if (ofLex a).1 < α then
      max ((ofLex a).2 : WithBot ℤ) (max (avlSubtreeMaxDep l) (avlPrefixStrictMaxDep α r))
    else
      avlPrefixStrictMaxDep α l

/-- Number of internal AVL nodes visited along the single path of `avlPrefixStrictMaxDep`. -/
def avlPrefixStrictMaxDepVisits (α : ℤ) : AVLTree (ℤ ×ₗ ℤ) → ℕ
  | .nil => 0
  | .node a _ l r =>
    1 + if (ofLex a).1 < α then avlPrefixStrictMaxDepVisits α r else avlPrefixStrictMaxDepVisits α l

theorem avlPrefixStrictMaxDepVisits_le_cachedHeight (α : ℤ) {t : AVLTree (ℤ ×ₗ ℤ)}
    (hc : HeightConsistent t) : avlPrefixStrictMaxDepVisits α t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlPrefixStrictMaxDepVisits, cachedHeight]
  | node a _ l r ihl ihr =>
    obtain ⟨_, hcl, hcr⟩ := hc
    simp only [avlPrefixStrictMaxDepVisits, cachedHeight]
    split_ifs
    · have := ihr hcr; omega
    · have := ihl hcl; omega

theorem avlPrefixStrictMaxDep_eq_max (α : ℤ) {t : AVLTree (ℤ ×ₗ ℤ)} (ho : Ordered t) :
    avlPrefixStrictMaxDep α t =
      ((t.elements.filter (fun x => (ofLex x).1 < α)).image (fun x => (ofLex x).2)).max := by
  induction t with
  | nil => simp [avlPrefixStrictMaxDep]
  | node a _ l r ihl ihr =>
    obtain ⟨hol, hor, hlt, hgt⟩ := ho
    simp only [avlPrefixStrictMaxDep, elements_node]
    by_cases ha : (ofLex a).1 < α
    · simp only [ha, ↓reduceIte]
      have hl_all : (elements l).filter (fun x => (ofLex x).1 < α) = elements l := by
        rw [Finset.filter_eq_self]
        intro x hxl
        have hxa : x < a := hlt x hxl
        have h1 : (ofLex x).1 ≤ (ofLex a).1 := by
          rcases Prod.Lex.lt_iff.mp hxa with h | ⟨h, _⟩ <;> omega
        omega
      have hfilt : (Insert.insert a (elements l ∪ elements r)).filter (fun x => (ofLex x).1 < α) =
          Insert.insert a (elements l ∪ (elements r).filter (fun x => (ofLex x).1 < α)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hxl | hxr, hxα⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hxl)
          · exact Or.inr (Or.inr ⟨hxr, hxα⟩)
        · rintro (rfl | hxl | ⟨hxr, hxα⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · have hx' : x ∈ (elements l).filter (fun y => (ofLex y).1 < α) := hl_all.symm ▸ hxl
            exact ⟨Or.inr (Or.inl hxl), (Finset.mem_filter.mp hx').2⟩
          · exact ⟨Or.inr (Or.inr hxr), hxα⟩
      rw [hfilt, Finset.image_insert, Finset.image_union, Finset.max_insert, Finset.max_union,
        avlSubtreeMaxDep_eq_max, ihr hor]
    · simp only [ha, ↓reduceIte]
      have hr_empty : (elements r).filter (fun x => (ofLex x).1 < α) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxr hxα
        have hax : a < x := hgt x hxr
        have h1 : (ofLex a).1 ≤ (ofLex x).1 := by
          rcases Prod.Lex.lt_iff.mp hax with h | ⟨h, _⟩ <;> omega
        omega
      have hfilt : (Insert.insert a (elements l ∪ elements r)).filter (fun x => (ofLex x).1 < α) =
          (elements l).filter (fun x => (ofLex x).1 < α) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hxl | hxr, hxα⟩
          · exact (ha hxα).elim
          · exact ⟨hxl, hxα⟩
          · exact (Finset.notMem_empty x (hr_empty ▸ Finset.mem_filter.mpr ⟨hxr, hxα⟩)).elim
        · rintro ⟨hxl, hxα⟩
          exact ⟨Or.inr (Or.inl hxl), hxα⟩
      rw [hfilt, ihl hol]

/-- Exact `O(log |λ|)` computation of `domThreshold` on an arrival-ordered `AVLTree (ℤ ×ₗ ℤ)`
storing `toLex (α, ℓ)`: combines `avlPrefixStrictMaxDep α t` with one `avlMaxPrefix` lookup for
the same-arrival tie-break `α'' = α ∧ ℓ < ℓ''`. -/
def avlDomThreshold (ℓ α : ℤ) (t : AVLTree (ℤ ×ₗ ℤ)) : WithBot ℤ :=
  let strictMax := avlPrefixStrictMaxDep α t
  let sameArr : WithBot ℤ :=
    match avlMaxPrefix (fun x => decide ((ofLex x).1 ≤ α)) t with
    | none => ⊥
    | some x => if (ofLex x).1 = α ∧ ℓ < (ofLex x).2 then ((ofLex x).2 : WithBot ℤ) else ⊥
  max strictMax sameArr

/-- Total internal AVL nodes visited by `avlDomThreshold ℓ α t`. -/
def avlDomThresholdVisits (_ℓ α : ℤ) (t : AVLTree (ℤ ×ₗ ℤ)) : ℕ :=
  avlPrefixStrictMaxDepVisits α t + avlMaxPrefixVisits (fun x => decide ((ofLex x).1 ≤ α)) t

theorem avlDomThresholdVisits_le_two_mul_cachedHeight (ℓ α : ℤ) {t : AVLTree (ℤ ×ₗ ℤ)}
    (hc : HeightConsistent t) : avlDomThresholdVisits ℓ α t ≤ 2 * t.cachedHeight := by
  unfold avlDomThresholdVisits
  have h1 := avlPrefixStrictMaxDepVisits_le_cachedHeight α hc
  have h2 := avlMaxPrefixVisits_le_cachedHeight (fun x => decide ((ofLex x).1 ≤ α)) hc
  omega

private theorem withBot_int_eq_of_lt_iff {x y : WithBot ℤ}
    (h : ∀ t : ℤ, x < (t : WithBot ℤ) ↔ y < (t : WithBot ℤ)) : x = y := by
  cases x with
  | bot =>
    cases y with
    | bot => rfl
    | coe b => exact ((h b).mp (WithBot.bot_lt_coe b)).false.elim
  | coe a =>
    cases y with
    | bot => exact ((h a).mpr (WithBot.bot_lt_coe a)).false.elim
    | coe b =>
      congr 1
      have h1 : a < b + 1 :=
        WithBot.coe_lt_coe.mp ((h (b + 1)).mpr (WithBot.coe_lt_coe.mpr (by omega)))
      have h2 : b < a + 1 :=
        WithBot.coe_lt_coe.mp ((h (a + 1)).mp (WithBot.coe_lt_coe.mpr (by omega)))
      omega

theorem avlDomThreshold_eq_domThreshold (ℓ α : ℤ) {t : AVLTree (ℤ ×ₗ ℤ)} (ho : Ordered t) :
    avlDomThreshold ℓ α t =
      domThreshold (t.elements.image (fun x => ((ofLex x).2, (ofLex x).1))) ℓ α := by
  unfold avlDomThreshold
  have hanti : ∀ x y : ℤ ×ₗ ℤ, x ≤ y → decide ((ofLex y).1 ≤ α) = true →
      decide ((ofLex x).1 ≤ α) = true := by
    intro x y hxy hy
    simp only [decide_eq_true_eq] at hy ⊢
    rcases Prod.Lex.le_iff.mp hxy with h | ⟨h, _⟩ <;> omega
  rw [avlPrefixStrictMaxDep_eq_max α ho, avlMaxPrefix_eq_max _ hanti ho]
  set S := t.elements.image (fun x => ((ofLex x).2, (ofLex x).1))
  have hS1 : (t.elements.filter (fun x => (ofLex x).1 < α)).image (fun x => (ofLex x).2) =
      (S.filter (fun q => q.2 < α)).image Prod.fst := by
    ext d; simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hxα⟩, rfl⟩
      exact ⟨((ofLex x).2, (ofLex x).1), ⟨⟨x, hx, rfl⟩, hxα⟩, rfl⟩
    · rintro ⟨q, ⟨⟨x, hx, rfl⟩, hxα⟩, rfl⟩
      exact ⟨x, ⟨hx, hxα⟩, rfl⟩
  have hS2 : (match (WithBot.recBotCoe (none : Option (ℤ ×ₗ ℤ)) some
        ((t.elements.filter (fun x => decide ((ofLex x).1 ≤ α) = true)).max) : Option (ℤ ×ₗ ℤ)) with
      | none => (⊥ : WithBot ℤ)
      | some x => if (ofLex x).1 = α ∧ ℓ < (ofLex x).2 then ((ofLex x).2 : WithBot ℤ) else ⊥) =
      ((S.filter (fun q => q.2 = α ∧ ℓ < q.1)).image Prod.fst).max := by
    cases hmax : (t.elements.filter (fun x => decide ((ofLex x).1 ≤ α) = true)).max with
    | bot =>
      simp only [WithBot.recBotCoe_bot]
      rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hmax
      symm; rw [Finset.max_eq_bot, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      intro q hq hcond
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      dsimp only at hcond
      exact hmax hx (by simp [hcond.1])
    | coe m =>
      simp only [WithBot.recBotCoe_coe]
      have hm := Finset.mem_of_max hmax
      rw [Finset.mem_filter, decide_eq_true_eq] at hm
      by_cases hcond : (ofLex m).1 = α ∧ ℓ < (ofLex m).2
      · simp only [hcond, and_self, ↓reduceIte]
        symm
        refine le_antisymm ?_ ?_
        · rw [Finset.max_le_iff]
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
          rw [Finset.mem_filter] at hq
          rcases Finset.mem_image.mp hq.1 with ⟨x, hx, rfl⟩
          dsimp only at hq
          have hxm : x ≤ m := Finset.le_max_of_eq
            (Finset.mem_filter.mpr ⟨hx, by simp [hq.2.1]⟩) hmax
          have hle : (ofLex x).2 ≤ (ofLex m).2 := by
            rcases Prod.Lex.le_iff.mp hxm with hlt | ⟨_, h2⟩
            · omega
            · exact h2
          exact WithBot.coe_le_coe.mpr hle
        · exact Finset.le_max (Finset.mem_image.mpr
            ⟨((ofLex m).2, (ofLex m).1),
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, hm.1, rfl⟩, hcond⟩, rfl⟩)
      · simp only [hcond, ↓reduceIte]
        symm; rw [Finset.max_eq_bot, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro q hq hqcond
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        dsimp only at hqcond
        have hxm : x ≤ m := Finset.le_max_of_eq
          (Finset.mem_filter.mpr ⟨hx, by simp [hqcond.1]⟩) hmax
        rcases Prod.Lex.le_iff.mp hxm with hlt | ⟨h1, h2⟩
        · omega
        · exact hcond ⟨h1.symm.trans hqcond.1, lt_of_lt_of_le hqcond.2 h2⟩
  rw [hS1, hS2, ← Finset.max_union, ← Finset.image_union]
  refine withBot_int_eq_of_lt_iff fun z => ?_
  rw [domThreshold_lt_iff]
  have hlt_max : ∀ (A : Finset ℤ), A.max < (z : WithBot ℤ) ↔ ∀ d ∈ A, d < z := by
    intro A
    cases h : A.max with
    | bot =>
      rw [Finset.max_eq_bot] at h; subst h; simp
    | coe m =>
      rw [WithBot.coe_lt_coe]
      constructor
      · intro hmz d hd
        have hdm : d ≤ m := Finset.le_max_of_eq hd h
        omega
      · intro hall; exact hall m (Finset.mem_of_max h)
  rw [hlt_max]
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro h q hq hdom
    refine h q.1 ⟨q, ?_, rfl⟩
    rcases hdom with h1 | h2
    · exact Or.inl ⟨hq, h1⟩
    · exact Or.inr ⟨hq, h2⟩
  · rintro h d ⟨q, ⟨hq, h1⟩ | ⟨hq, h2⟩, rfl⟩
    · exact h q hq (Or.inl h1)
    · exact h q hq (Or.inr h2)

end LatencyRangeQueries

/-! ### Interactive `O(1)`-Per-Step BST Cursor Descent & Tree Construction -/

section CursorAndBuild

variable {α : Type} [LinearOrder α]

/-- Step a cursor left (`false`) or right (`true`) in an `AVLTree`. -/
@[expose] def avlCursorStep (goRight : Bool) : AVLTree α → AVLTree α
  | .nil => .nil
  | .node _ _ l r => if goRight then r else l

/-- Read the root key of an `AVLTree` cursor (`O(1)`). -/
@[expose] def avlCursorKey : AVLTree α → Option α
  | .nil => none
  | .node a _ _ _ => some a

omit [LinearOrder α] in
@[simp] theorem avlCursorStep_nil (goRight : Bool) :
    avlCursorStep (α := α) goRight .nil = .nil := rfl

omit [LinearOrder α] in
@[simp] theorem avlCursorStep_node (goRight : Bool) (a : α) (h : ℕ) (l r : AVLTree α) :
    avlCursorStep goRight (.node a h l r) = if goRight then r else l := rfl

omit [LinearOrder α] in
@[simp] theorem avlCursorKey_nil : avlCursorKey (α := α) .nil = none := rfl

omit [LinearOrder α] in
@[simp] theorem avlCursorKey_node (a : α) (h : ℕ) (l r : AVLTree α) :
    avlCursorKey (.node a h l r) = some a := rfl

theorem avlCursorStep_valid (goRight : Bool) {t : AVLTree α} (hv : Valid t) :
    Valid (avlCursorStep goRight t) := by
  cases t with
  | nil => exact valid_nil
  | node a h l r =>
    obtain ⟨⟨hol, hor, _, _⟩, ⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    simp only [avlCursorStep]
    split_ifs
    · exact ⟨hor, hcr, hbr⟩
    · exact ⟨hol, hcl, hbl⟩

/-- Every height-consistent `AVLTree` has `|elements t| + 1 ≤ 2 ^ cachedHeight t`. -/
theorem elements_card_add_one_le_two_pow_cachedHeight {t : AVLTree α} (hc : HeightConsistent t) :
    t.elements.card + 1 ≤ 2 ^ t.cachedHeight := by
  induction t with
  | nil => simp [elements, toBinaryTree, SearchTree.elements, cachedHeight]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    have hl := ihl hcl
    have hr := ihr hcr
    have hcard : (AVLTree.node a h l r).elements.card ≤ 1 + l.elements.card + r.elements.card := by
      have hel : (AVLTree.node a h l r).elements = insert a (l.elements ∪ r.elements) := by
        simp [elements, toBinaryTree, SearchTree.elements]
      rw [hel]
      have h1 : (insert a (l.elements ∪ r.elements)).card ≤ (l.elements ∪ r.elements).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (l.elements ∪ r.elements).card ≤ l.elements.card + r.elements.card :=
        Finset.card_union_le _ _
      omega
    have hle_l : 2 ^ l.cachedHeight ≤ 2 ^ max l.cachedHeight r.cachedHeight :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hle_r : 2 ^ r.cachedHeight ≤ 2 ^ max l.cachedHeight r.cachedHeight :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hpow : 2 ^ (AVLTree.node a h l r).cachedHeight =
        2 ^ max l.cachedHeight r.cachedHeight + 2 ^ max l.cachedHeight r.cachedHeight := by
      change 2 ^ h = _
      rw [hh, Nat.add_comm 1, Nat.pow_succ]
      omega
    omega

/-- Pure model of a `fuel`-step cursor descent with antitone oracle `p` returning the largest
key seen where `p` holds (`main.tex:460`). -/
@[expose] def avlCursorDescent (p : α → Bool) : ℕ → AVLTree α → Option α → Option α
  | 0, _, best => best
  | _fuel + 1, .nil, best => best
  | fuel + 1, .node a _ l r, best =>
    if p a then avlCursorDescent p fuel r (some a)
    else avlCursorDescent p fuel l best

omit [LinearOrder α] in
@[simp] theorem avlCursorDescent_zero (p : α → Bool) (t : AVLTree α) (best : Option α) :
    avlCursorDescent p 0 t best = best := rfl

omit [LinearOrder α] in
@[simp] theorem avlCursorDescent_nil (p : α → Bool) (fuel : ℕ) (best : Option α) :
    avlCursorDescent p (fuel + 1) .nil best = best := rfl

omit [LinearOrder α] in
@[simp] theorem avlCursorDescent_node (p : α → Bool) (fuel : ℕ) (a : α) (h : ℕ)
    (l r : AVLTree α) (best : Option α) :
    avlCursorDescent p (fuel + 1) (.node a h l r) best =
      if p a then avlCursorDescent p fuel r (some a) else avlCursorDescent p fuel l best := rfl

theorem avlCursorDescent_eq_or (p : α → Bool) (fuel : ℕ) (t : AVLTree α) (best : Option α)
    (hc : HeightConsistent t) (hfuel : t.cachedHeight ≤ fuel) :
    avlCursorDescent p fuel t best = (avlMaxPrefix p t).or best := by
  induction t generalizing fuel best with
  | nil =>
    cases fuel <;> simp [avlCursorDescent, avlMaxPrefix]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    cases fuel with
    | zero => simp [cachedHeight] at hfuel; omega
    | succ f =>
      simp only [avlCursorDescent, avlMaxPrefix]
      simp only [cachedHeight] at hfuel
      split_ifs
      · rw [ihr f (some a) hcr (by omega)]
        cases avlMaxPrefix p r <;> rfl
      · exact ihl f best hcl (by omega)

/-- Build a valid `AVLTree` by inserting elements of `l` sequentially. -/
def avlOfList : List α → AVLTree α
  | [] => .nil
  | x :: xs => AVLTree.insert x (avlOfList xs)

/-- Total internal AVL node visits performed by `avlOfList l`. -/
def avlOfListVisits : List α → ℕ
  | [] => 0
  | x :: xs => searchVisits x (avlOfList xs) + avlOfListVisits xs

theorem avlOfList_valid (l : List α) : Valid (avlOfList l) := by
  induction l with
  | nil => exact valid_nil
  | cons x xs ih => exact valid_insert ih x

theorem avlOfList_elements (l : List α) : (avlOfList l).elements = l.toFinset := by
  induction l with
  | nil => simp [avlOfList]
  | cons x xs ih => simp [avlOfList, elements_insert, ih]

theorem avlOfListVisits_le (l : List α) :
    avlOfListVisits l ≤ l.length * (2 * Nat.log 2 (l.length + 1)) := by
  induction l with
  | nil => simp [avlOfListVisits]
  | cons x xs ih =>
    simp only [avlOfListVisits, List.length_cons]
    have hv := avlOfList_valid xs
    have h1 : searchVisits x (avlOfList xs) ≤ (avlOfList xs).cachedHeight :=
      searchVisits_le_cachedHeight hv.heightConsistent x
    have h2 : (avlOfList xs).cachedHeight ≤ 2 * Nat.log 2 ((avlOfList xs).elements.card + 1) :=
      hv.cachedHeight_le_two_mul_log
    have hcard : (avlOfList xs).elements.card ≤ xs.length := by
      rw [avlOfList_elements]; exact List.toFinset_card_le xs
    have hlog1 : Nat.log 2 ((avlOfList xs).elements.card + 1) ≤ Nat.log 2 (xs.length + 1 + 1) :=
      Nat.log_mono_right (by omega)
    have hlog2 : Nat.log 2 (xs.length + 1) ≤ Nat.log 2 (xs.length + 1 + 1) :=
      Nat.log_mono_right (by omega)
    have h3 : xs.length * (2 * Nat.log 2 (xs.length + 1)) ≤
        xs.length * (2 * Nat.log 2 (xs.length + 1 + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog2)
    have hmul : (xs.length + 1) * (2 * Nat.log 2 (xs.length + 1 + 1)) =
        xs.length * (2 * Nat.log 2 (xs.length + 1 + 1)) +
        2 * Nat.log 2 (xs.length + 1 + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

end CursorAndBuild

end Papers.arxiv_2409_18750
