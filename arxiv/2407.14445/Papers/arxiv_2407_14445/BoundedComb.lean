module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic

/-!
# Combinatorial Core and Slope Domination for the Boundedness Test

This module formalizes the finite interval test `T_i^n`, its uniform computability, monotonicity,
neighbor-sufficiency, and slope-domination lemmas from Section 2.1 of `arXiv:2407.14445`.

## Main declarations

- `boundedInterval`, `boundedTestList`, `boundedUnion`, `boundedIntervalSet`: interval endpoints,
  computable finite list of test intervals, their real union `Y_i^n`, and indexed unclipped
  intervals `I[k, m]`.
- `computable_boundedTestList`: uniform computability of `boundedTestList` in `(i, pts)`.
- `boundedUnion_mono`, `boundedUnion_eq_biUnion_Icc`, `boundedUnion_nil`: monotonicity and basic
  union identities.
- `mem_boundedUnion_of_lt_bound`: membership criterion used to derive Solovay reducibility when
  `β ∉ Y_i`.
- `mem_boundedIntervalSet_exists_iff`, `boundedIntervalSet_subset_of_slope_le`,
  `boundedIntervalSet_subset_of_slope_ge`: neighbor-sufficiency and slope-domination lemmas on
  sorted monotone point lists.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{eq:define-intindexone}`: `boundedInterval`, `boundedIntervalSet`, `boundedTestList`,
    `boundedUnion`.
  - `\label{claim:overlapping}`: `boundedUnion_mono`.
  - `\label{only-neighbor-matters}`: `mem_boundedIntervalSet_exists_iff`.
  - `\label{eq:previous-k-annulated}`, `\label{eq:next-l-annulated}`:
    `boundedIntervalSet_subset_of_slope_le`, `boundedIntervalSet_subset_of_slope_ge`.
  - `\label{claim:beta-not-in-test-implies-reducibility}` (interval membership step):
    `mem_boundedUnion_of_lt_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open MeasureTheory Computability
open scoped ENNReal

/-! ### Core definitions -/

/-- The clipped rational test interval endpoints `[max 0 q.1, min 1 (p.1 + (q.2 - p.2) / 2^(i+1))]`
associated with a pair of rational sample points `p, q : ℚ × ℚ` at test level `i : ℕ`. -/
def boundedInterval (i : ℕ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  (max 0 q.1, min 1 (p.1 + (q.2 - p.2) / (2 : ℚ) ^ (i + 1)))

/-- Unfolding identity for `boundedInterval`. -/
theorem boundedInterval_def (i : ℕ) (p q : ℚ × ℚ) :
    boundedInterval i p q =
      (max 0 q.1, min 1 (p.1 + (q.2 - p.2) / (2 : ℚ) ^ (i + 1))) := by rfl

/-- The finite list of clipped rational test intervals generated from a list `pts : List (ℚ × ℚ)`
of sample pairs `(q, g(q))` at test level `i : ℕ`. -/
def boundedTestList (i : ℕ) (pts : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  pts.flatMap fun p ↦
    (pts.filter fun q ↦ decide (p.1 < q.1 ∧ (2 : ℚ) ^ (i + 1) * (q.1 - p.1) ≤ q.2 - p.2)).map
      (boundedInterval i p)

/-- Unfolding identity for `boundedTestList`. -/
theorem boundedTestList_def (i : ℕ) (pts : List (ℚ × ℚ)) :
    boundedTestList i pts = pts.flatMap fun p ↦
      (pts.filter fun q ↦ decide (p.1 < q.1 ∧ (2 : ℚ) ^ (i + 1) * (q.1 - p.1) ≤ q.2 - p.2)).map
        (boundedInterval i p) := by rfl

/-- The union in `ℝ` of all closed intervals in `boundedTestList i pts`. -/
def boundedUnion (i : ℕ) (pts : List (ℚ × ℚ)) : Set ℝ :=
  ⋃ I ∈ boundedTestList i pts, Set.Icc (I.1 : ℝ) I.2

/-- Unfolding identity for `boundedUnion`. -/
theorem boundedUnion_def (i : ℕ) (pts : List (ℚ × ℚ)) :
    boundedUnion i pts = ⋃ I ∈ boundedTestList i pts, Set.Icc (I.1 : ℝ) I.2 := by rfl

/-- Empty point list generates the empty boundedness test union. -/
@[simp]
theorem boundedUnion_nil (i : ℕ) : boundedUnion i [] = ∅ := by
  simp [boundedUnion_def, boundedTestList_def]

/-! ### Computability of `boundedTestList` -/

private lemma computable_rat_max : Computable₂ (max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computablePred_rat_le.decide Computable.snd
    Computable.fst).of_eq fun p ↦ by
      by_cases h : p.1 ≤ p.2 <;> [simp [h]; simp [h, le_of_not_ge h]]

private lemma computable_rat_min : Computable₂ (min : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computablePred_rat_le.decide Computable.fst
    Computable.snd).of_eq fun p ↦ by
      by_cases h : p.1 ≤ p.2 <;> [simp [h]; simp [h, le_of_not_ge h]]

private def ratPowTwoSucc (i : ℕ) : ℚ := (2 : ℚ) ^ (i + 1)

private lemma computable_ratPowTwoSucc : Computable ratPowTwoSucc :=
  computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.succ

private def boundedPairList (i : ℕ) (p q : ℚ × ℚ) : List (ℚ × ℚ) :=
  cond (decide (p.1 < q.1) && decide ((2 : ℚ) ^ (i + 1) * (q.1 - p.1) ≤ q.2 - p.2))
    [boundedInterval i p q] []

private lemma computable_boundedPairList :
    Computable fun t : (ℕ × (ℚ × ℚ)) × (ℚ × ℚ) ↦ boundedPairList t.1.1 t.1.2 t.2 := by
  have hi := Computable.fst.comp (Computable.fst (α := ℕ × (ℚ × ℚ)) (β := ℚ × ℚ))
  have hp1 := Computable.fst.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × (ℚ × ℚ)) (β := ℚ × ℚ)))
  have hp2 := Computable.snd.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × (ℚ × ℚ)) (β := ℚ × ℚ)))
  have hq1 := Computable.fst.comp (Computable.snd (α := ℕ × (ℚ × ℚ)) (β := ℚ × ℚ))
  have hq2 := Computable.snd.comp (Computable.snd (α := ℕ × (ℚ × ℚ)) (β := ℚ × ℚ))
  have hpow := computable_ratPowTwoSucc.comp hi
  have hcond := Primrec.and.to_comp.comp
    (computablePred_rat_lt.decide.comp (hp1.pair hq1))
    (computablePred_rat_le.decide.comp
      ((computable_rat_mul.comp hpow (computable_rat_sub.comp hq1 hp1)).pair
        (computable_rat_sub.comp hq2 hp2)))
  have hint := (computable_rat_max.comp (Computable.const (0 : ℚ)) hq1).pair
    (computable_rat_min.comp (Computable.const (1 : ℚ))
      (computable_rat_add.comp hp1
        (computable_rat_div.comp (computable_rat_sub.comp hq2 hp2) hpow)))
  exact (Computable.cond hcond
    (Computable.list_cons.comp hint (Computable.const [])) (Computable.const [])).of_eq fun _ ↦ rfl

private lemma flatMap_boundedPairList (i : ℕ) (pts : List (ℚ × ℚ)) (p : ℚ × ℚ) :
    pts.flatMap (boundedPairList i p) =
      (pts.filter fun q ↦ decide (p.1 < q.1 ∧ (2 : ℚ) ^ (i + 1) * (q.1 - p.1) ≤ q.2 - p.2)).map
        (boundedInterval i p) := by
  induction pts with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih, boundedPairList]
    by_cases h : p.1 < q.1 ∧ (2 : ℚ) ^ (i + 1) * (q.1 - p.1) ≤ q.2 - p.2 <;> simp [h]

private def boundedPairFlatAux (i : ℕ) (pq : (ℚ × ℚ) × (ℚ × ℚ)) : List (ℚ × ℚ) :=
  boundedPairList i pq.1 pq.2

private lemma computable_boundedPairFlatAux : Computable₂ boundedPairFlatAux :=
  Computable₂.mk <| (computable_boundedPairList.comp
    ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_map_const {α β : Type*} [Primcodable α] [Primcodable β]
    {f : ℕ → α → β} (hf : Computable₂ f) :
    Computable₂ fun (i : ℕ) (l : List α) ↦ l.map (f i) :=
  Computable₂.mk <| Computable.list_map Computable.snd
    (Computable₂.mk <| hf.comp (Computable.fst.comp Computable.fst) Computable.snd)

private lemma computable_boundedTestList_aux :
    Computable fun a : ℕ × List (ℚ × ℚ) ↦
      ((a.2.flatMap fun p ↦ a.2.map fun q ↦ (p, q)).map (boundedPairFlatAux a.1)).flatten :=
  by
  have hcart : Primrec fun pts : List (ℚ × ℚ) ↦ pts.flatMap fun p ↦ pts.map fun q ↦ (p, q) :=
    Primrec.list_flatMap Primrec.id
      (Primrec.list_map Primrec.fst (Primrec.snd.comp Primrec.fst |>.pair Primrec.snd).to₂).to₂
  have hmap := computable_map_const computable_boundedPairFlatAux
  exact Primrec.list_flatten.to_comp.comp
    (hmap.comp Computable.fst (hcart.to_comp.comp Computable.snd))

/-- The finite interval list `boundedTestList i pts` is uniformly computable in `i` and `pts`. -/
theorem computable_boundedTestList : Computable₂ boundedTestList := by
  refine Computable₂.mk <| computable_boundedTestList_aux.of_eq fun ⟨i, pts⟩ ↦ ?_
  rw [← List.flatMap_def, List.flatMap_assoc, boundedTestList_def]
  congr 1; funext p
  rw [List.flatMap_map]
  exact flatMap_boundedPairList i pts p

/-! ### Monotonicity and membership criterion -/

/-- `boundedUnion i pts` is monotone in the set of elements occurring in `pts`. -/
theorem boundedUnion_mono {i : ℕ} {pts₁ pts₂ : List (ℚ × ℚ)} (h : ∀ p ∈ pts₁, p ∈ pts₂) :
    boundedUnion i pts₁ ⊆ boundedUnion i pts₂ := by
  intro x hx
  simp only [boundedUnion_def, Set.mem_iUnion, boundedTestList_def, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hx ⊢
  rcases hx with ⟨I, ⟨p, hp, q, ⟨hq, hcond⟩, rfl⟩, hxI⟩
  exact ⟨boundedInterval i p q, ⟨p, h p hp, q, ⟨h q hq, hcond⟩, rfl⟩, hxI⟩

/-- If sample points `p, q ∈ pts` satisfy `p.1 < q.1`, `0 ≤ q.1`, and
`q.1 < β < min 1 (p.1 + (q.2 - p.2) / 2^(i+1))`, then `β ∈ boundedUnion i pts`. -/
theorem mem_boundedUnion_of_lt_bound {i : ℕ} {pts : List (ℚ × ℚ)} {p q : ℚ × ℚ} {β : ℝ}
    (hp : p ∈ pts) (hq : q ∈ pts) (hpq : p.1 < q.1) (hq0 : (0 : ℚ) ≤ q.1)
    (hqβ : (q.1 : ℝ) < β) (hβ1 : β < 1)
    (hβ : β < (p.1 : ℝ) + ((q.2 : ℝ) - p.2) / (2 : ℝ) ^ (i + 1)) :
    β ∈ boundedUnion i pts := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hslope_R : (2 : ℝ) ^ (i + 1) * ((q.1 : ℝ) - p.1) ≤ (q.2 : ℝ) - p.2 :=
    le_of_lt ((lt_div_iff₀' hpow).mp (by linarith))
  have hslope : (2 : ℚ) ^ (i + 1) * (q.1 - p.1) ≤ q.2 - p.2 := by exact_mod_cast hslope_R
  simp only [boundedUnion_def, Set.mem_iUnion, boundedTestList_def, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  refine ⟨boundedInterval i p q, ⟨p, hp, q, ⟨hq, hpq, hslope⟩, rfl⟩, ?_⟩
  simp only [boundedInterval_def, max_eq_right hq0, Set.mem_Icc, Rat.cast_min, Rat.cast_one,
    Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]
  exact ⟨hqβ.le, le_min hβ1.le hβ.le⟩

/-! ### Indexed intervals on sorted monotone point lists -/

/-- The unclipped real interval `I[k, m]` attached to indices `k, m < pts.length` of a point list
`pts` at level `i`. It is empty unless `k < m` and the secant slope is at least `2^(i+1)`. -/
noncomputable def boundedIntervalSet (i : ℕ) (pts : List (ℚ × ℚ)) (k m : ℕ) : Set ℝ :=
  if hk : k < pts.length then
    if hm : m < pts.length then
      if k < m ∧ (2 : ℚ) ^ (i + 1) * (pts[m].1 - pts[k].1) ≤ pts[m].2 - pts[k].2 then
        Set.Icc (pts[m].1 : ℝ)
          ((pts[k].1 : ℝ) + ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1))
      else ∅
    else ∅
  else ∅

/-- Unfolding identity for `boundedIntervalSet`. -/
theorem boundedIntervalSet_def (i : ℕ) (pts : List (ℚ × ℚ)) (k m : ℕ) :
    boundedIntervalSet i pts k m =
      if hk : k < pts.length then
        if hm : m < pts.length then
          if k < m ∧ (2 : ℚ) ^ (i + 1) * (pts[m].1 - pts[k].1) ≤ pts[m].2 - pts[k].2 then
            Set.Icc (pts[m].1 : ℝ)
              ((pts[k].1 : ℝ) + ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1))
          else ∅
        else ∅
      else ∅ := by rfl

private lemma fst_lt_of_lt {pts : List (ℚ × ℚ)} (hfst : (pts.map Prod.fst).Pairwise (· < ·))
    {k m : ℕ} (hkm : k < m) (hm : m < pts.length) : pts[k].1 < pts[m].1 :=
  List.pairwise_iff_getElem.mp (List.pairwise_map.mp hfst) k m (hkm.trans hm) hm hkm

private lemma fst_le_of_le {pts : List (ℚ × ℚ)} (hfst : (pts.map Prod.fst).Pairwise (· < ·))
    {k m : ℕ} (hkm : k ≤ m) (hm : m < pts.length) : pts[k].1 ≤ pts[m].1 :=
  (eq_or_lt_of_le hkm).elim (fun h ↦ by subst h; exact le_rfl) fun h ↦ (fst_lt_of_lt hfst h hm).le

private lemma snd_le_of_le {pts : List (ℚ × ℚ)} (hsnd : (pts.map Prod.snd).Pairwise (· ≤ ·))
    {k m : ℕ} (hkm : k ≤ m) (hm : m < pts.length) : pts[k].2 ≤ pts[m].2 :=
  (eq_or_lt_of_le hkm).elim (fun h ↦ by subst h; exact le_rfl) fun h ↦
    List.pairwise_iff_getElem.mp (List.pairwise_map.mp hsnd) k m (h.trans hm) hm h

/-- Membership characterization for `boundedIntervalSet i pts k m`. -/
theorem mem_boundedIntervalSet_iff {i : ℕ} {pts : List (ℚ × ℚ)}
    {k m : ℕ} (hk : k < pts.length) (hm : m < pts.length) {x : ℝ} :
    x ∈ boundedIntervalSet i pts k m ↔
      k < m ∧ (2 : ℚ) ^ (i + 1) * (pts[m].1 - pts[k].1) ≤ pts[m].2 - pts[k].2 ∧
        (pts[m].1 : ℝ) ≤ x ∧
        x ≤ (pts[k].1 : ℝ) + ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) := by
  rw [boundedIntervalSet_def]; simp only [hk, hm, ↓reduceDIte]
  split_ifs with h
  · simp [h, Set.mem_Icc]
  · simp only [Set.mem_empty_iff_false, false_iff, not_and]
    exact fun hkm hslope ↦ (h ⟨hkm, hslope⟩).elim

/-- Sufficient bounds for membership in `boundedIntervalSet i pts k m`. -/
theorem mem_boundedIntervalSet_of_bounds {i : ℕ} {pts : List (ℚ × ℚ)}
    {k m : ℕ} (hk : k < pts.length) (hm : m < pts.length) (hkm : k < m) {x : ℝ}
    (hxlo : (pts[m].1 : ℝ) ≤ x)
    (hxhi : x ≤ (pts[k].1 : ℝ) + ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1)) :
    x ∈ boundedIntervalSet i pts k m := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hslope_R : (2 : ℝ) ^ (i + 1) * ((pts[m].1 : ℝ) - pts[k].1) ≤ (pts[m].2 : ℝ) - pts[k].2 :=
    (le_div_iff₀' hpow).mp (by linarith)
  exact (mem_boundedIntervalSet_iff hk hm).mpr ⟨hkm, by exact_mod_cast hslope_R, hxlo, hxhi⟩

/-- `boundedIntervalSet i pts k m` is empty whenever `m ≤ k`. -/
theorem boundedIntervalSet_eq_empty_of_ge {i : ℕ} {pts : List (ℚ × ℚ)}
    {k m : ℕ} (hmk : m ≤ k) : boundedIntervalSet i pts k m = ∅ := by
  rw [boundedIntervalSet_def]; split_ifs with hk hm hcond <;> first | omega | rfl

/-- Neighbor-sufficiency lemma: for `x ∈ [q_m, q_{m+1})` (with `q_{n+1} = 1`) and `k < m`, `x`
belongs to some `I[k, l]` if and only if `x ∈ I[k, m]`. -/
theorem mem_boundedIntervalSet_exists_iff {i : ℕ} {pts : List (ℚ × ℚ)}
    (hfst : (pts.map Prod.fst).Pairwise (· < ·)) (hsnd : (pts.map Prod.snd).Pairwise (· ≤ ·))
    {k m : ℕ} (hm : m < pts.length) (hkm : k < m) {x : ℝ}
    (hxlo : (pts[m].1 : ℝ) ≤ x)
    (hxhi : x < if h : m + 1 < pts.length then (pts[m + 1].1 : ℝ) else 1) :
    (∃ l < pts.length, x ∈ boundedIntervalSet i pts k l) ↔
      x ∈ boundedIntervalSet i pts k m := by
  have hk : k < pts.length := hkm.trans hm
  refine ⟨?_, fun hx ↦ ⟨m, hm, hx⟩⟩
  rintro ⟨l, hl, hxl⟩
  obtain ⟨_, _, hxlo_l, hxhi_l⟩ := (mem_boundedIntervalSet_iff hk hl).mp hxl
  have hlm : l ≤ m := by
    by_contra hml; push Not at hml
    have hm1 : m + 1 < pts.length := Nat.lt_of_le_of_lt hml hl
    have hle_R : (pts[m + 1].1 : ℝ) ≤ pts[l].1 := by exact_mod_cast fst_le_of_le hfst hml hl
    simp only [hm1, ↓reduceDIte] at hxhi; linarith
  have hsnd_lm : (pts[l].2 : ℝ) ≤ pts[m].2 := by exact_mod_cast snd_le_of_le hsnd hlm hm
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hdiv : ((pts[l].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) ≤
      ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  exact mem_boundedIntervalSet_of_bounds hk hm hkm hxlo (by linarith)

/-- Slope-domination (first part): if `(g(q_l) - g(q_k)) / (q_l - q_k) ≤ 2^(i+1)`,
then `I[k, m] ⊆ I[l, m]` for every `m > l`. -/
theorem boundedIntervalSet_subset_of_slope_le {i : ℕ} {pts : List (ℚ × ℚ)}
    {k l m : ℕ} (hk : k < pts.length) (hl : l < pts.length) (hm : m < pts.length) (hlm : l < m)
    (hslope : pts[l].2 - pts[k].2 ≤ (2 : ℚ) ^ (i + 1) * (pts[l].1 - pts[k].1)) :
    boundedIntervalSet i pts k m ⊆ boundedIntervalSet i pts l m := by
  intro x hx
  obtain ⟨_, _, hxlo, hxhi⟩ := (mem_boundedIntervalSet_iff hk hm).mp hx
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hdiv := (div_le_iff₀' hpow).mpr (show (pts[l].2 : ℝ) - pts[k].2 ≤
      (2 : ℝ) ^ (i + 1) * ((pts[l].1 : ℝ) - pts[k].1) by exact_mod_cast hslope)
  have hsplit : ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) -
      ((pts[l].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) =
      ((pts[m].2 : ℝ) - pts[l].2) / (2 : ℝ) ^ (i + 1) := by ring
  exact mem_boundedIntervalSet_of_bounds hl hm hlm hxlo (by linarith)

/-- Slope-domination (second part): if `(g(q_l) - g(q_k)) / (q_l - q_k) ≥ 2^(i+1)` for `k < l`,
then `I[l, m] ⊆ I[k, m]` for every `m < pts.length`. -/
theorem boundedIntervalSet_subset_of_slope_ge {i : ℕ} {pts : List (ℚ × ℚ)}
    {k l m : ℕ} (hk : k < pts.length) (hl : l < pts.length) (hm : m < pts.length) (hkl : k < l)
    (hslope : (2 : ℚ) ^ (i + 1) * (pts[l].1 - pts[k].1) ≤ pts[l].2 - pts[k].2) :
    boundedIntervalSet i pts l m ⊆ boundedIntervalSet i pts k m := by
  intro x hx
  obtain ⟨hlm, _, hxlo, hxhi⟩ := (mem_boundedIntervalSet_iff hl hm).mp hx
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hdiv := (le_div_iff₀' hpow).mpr (show (2 : ℝ) ^ (i + 1) * ((pts[l].1 : ℝ) - pts[k].1) ≤
      (pts[l].2 : ℝ) - pts[k].2 by exact_mod_cast hslope)
  have hsplit : ((pts[m].2 : ℝ) - pts[l].2) / (2 : ℝ) ^ (i + 1) +
      ((pts[l].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) =
      ((pts[m].2 : ℝ) - pts[k].2) / (2 : ℝ) ^ (i + 1) := by ring
  exact mem_boundedIntervalSet_of_bounds hk hm (hkl.trans hlm) hxlo (by linarith)

/-- Embedding of `boundedUnion i pts` into the indexed union of `boundedIntervalSet`s
intersected with `[0, 1]`. -/
theorem boundedUnion_subset_iUnion_boundedIntervalSet {i : ℕ} {pts : List (ℚ × ℚ)}
    (hfst : (pts.map Prod.fst).Pairwise (· < ·))
    (hdom : ∀ p ∈ pts, (0 : ℚ) ≤ p.1 ∧ p.1 < 1 ∧ (0 : ℚ) ≤ p.2 ∧ p.2 < 1) :
    boundedUnion i pts ⊆
      (⋃ k : Fin pts.length, ⋃ l : Fin pts.length, boundedIntervalSet i pts k l) ∩
        Set.Icc (0 : ℝ) 1 := by
  intro x hx
  simp only [boundedUnion_def, Set.mem_iUnion, boundedTestList_def, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hx
  rcases hx with ⟨I, ⟨p, hp, q, ⟨hq, hpq, hslope⟩, rfl⟩, hxI⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
  have hkl : k < l := by
    by_contra hlk; push Not at hlk; exact not_lt.mpr (fst_le_of_le hfst hlk hk) hpq
  have hq0 : (0 : ℚ) ≤ pts[l].1 := (hdom _ (List.getElem_mem hl)).1
  simp only [boundedInterval_def, max_eq_right hq0, Set.mem_Icc, Rat.cast_min, Rat.cast_one,
    Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat] at hxI
  refine ⟨?_, le_trans (by exact_mod_cast hq0) hxI.1, le_trans hxI.2 (min_le_left _ _)⟩
  simp only [Set.mem_iUnion]
  exact ⟨⟨k, hk⟩, ⟨l, hl⟩, (mem_boundedIntervalSet_iff hk hl).mpr
    ⟨hkl, hslope, hxI.1, le_trans hxI.2 (min_le_right _ _)⟩⟩

end Papers.arxiv_2407_14445
