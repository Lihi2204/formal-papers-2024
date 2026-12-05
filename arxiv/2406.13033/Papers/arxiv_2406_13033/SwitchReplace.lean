module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Petersen, Ibrahim Salama, "Arrival of
   information at a target set in a network", arXiv:2406.13033,
   https://arxiv.org/abs/2406.13033, DOI: https://doi.org/10.1007/s00605-025-02066-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13033.Algorithm

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Full Labelings, Subtree Replacements and Switches, and Algorithm Completeness

Section 5 results from *Arrival of information at a target set in a network* (`arXiv:2406.13033`,
`Arrival2025_03_14.tex`): full labelings (Definition 5.1), subtree replacement and switch
operations, level-$n$ invariance (Lemma 5.3), the switch-and-replacement decomposition (Lemma 5.2),
row-wise characterizations of replacement and the converse of Proposition 4.2 (Proposition 5.4),
and the main soundness-and-completeness theorem (Theorem 5.6) under $k \ge s_A$ and
row-essentiality, together with sharpness counterexamples without row-essentiality.

## Main declarations

* `Papers.arxiv_2406_13033.IsFullLabeling`, `Papers.arxiv_2406_13033.exists_isFullLabeling`,
  `Papers.arxiv_2406_13033.exists_isFullLabeling_of_isZeroOne`.
* `Papers.arxiv_2406_13033.subtreeReplace`, `Papers.arxiv_2406_13033.subtreeSwitch`,
  `Papers.arxiv_2406_13033.applyReplaces`, `Papers.arxiv_2406_13033.applySwitches`,
  `Papers.arxiv_2406_13033.agree_on_level_subtreeReplace`,
  `Papers.arxiv_2406_13033.agree_on_level_subtreeSwitch` (Lemma 5.3).
* `Papers.arxiv_2406_13033.applySwitches_applyReplaces_of_isFullLabeling`,
  `Papers.arxiv_2406_13033.exists_full_applySwitches_applyReplaces` (Lemma 5.2).
* `Papers.arxiv_2406_13033.canReplaceAt_succ_imp_of_maxRowSum_le`,
  `Papers.arxiv_2406_13033.canReplaceAt_succ_iff_followerFinset` (Proposition 5.4),
  `Papers.arxiv_2406_13033.relMatrix_succ_pos_iff_canReplaceAt_succ` (Proposition 4.2 iff).
* `Papers.arxiv_2406_13033.hasDegree_eq_height_of_maxRowSum_le`,
  `Papers.arxiv_2406_13033.canReplaceAt_iff_relMatrix_pos`,
  `Papers.arxiv_2406_13033.isFair_iff_forall_relMatrix_pos`,
  `Papers.arxiv_2406_13033.isEventuallyFair_iff_forall_stabilized_pos` (Theorem 5.6).
* `Papers.arxiv_2406_13033.erratumSwitchMatrix`,
  `Papers.arxiv_2406_13033.erratum_lem_switch_counterexample`,
  `Papers.arxiv_2406_13033.erratum_prop_n_and_thm_disc_counterexample`.

## Source correspondence

* `Arrival2025_03_14.tex`, Section 5:
  - Definition 5.1: `IsFullLabeling`, `isFullLabeling_iff_image_eq_followerFinset`,
    `exists_isFullLabeling_of_isZeroOne`.
  - Subtree operations: `subtreeReplace`, `subtreeSwitch`, `applyReplaces`, `applySwitches`.
  - Lemma 5.3: `agree_on_level_subtreeReplace`, `agree_on_level_subtreeSwitch`,
    `agree_on_level_applyReplaces`, `agree_on_level_applySwitches`.
  - Lemma 5.2: `applySwitches_applyReplaces_of_isFullLabeling`,
    `exists_full_applySwitches_applyReplaces`, `erratum_lem_switch_counterexample`.
  - Proposition 5.4 & Proposition 4.2 converse: `canReplaceAt_succ_imp_of_maxRowSum_le`,
    `canReplaceAt_succ_iff_followerFinset`, `relMatrix_succ_pos_iff_canReplaceAt_succ`,
    `erratum_prop_n_and_thm_disc_counterexample`.
  - Theorem 5.6: `hasDegree_eq_height_of_maxRowSum_le`, `canReplaceAt_iff_relMatrix_pos`,
    `isFair_iff_forall_relMatrix_pos`, `isEventuallyFair_iff_forall_stabilized_pos`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Full labelings on finite trees -/

section FullLabelings

/-- **Definition (`\label{def:full}`)**: a labeling `lam : List (Fin k) → D` of $\Delta_n$ is
*full* if it is allowed on $\Delta_n$ and for every `x` with `x.length < n`, every allowed
follower `b` of `lam x` appears among `{lam (x ++ [g]) | g : Fin k}`. -/
def IsFullLabeling {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (lam : List (Fin k) → D) : Prop :=
  IsAllowedSubtree A k n lam ∧
    ∀ x : List (Fin k), x.length < n →
      ∀ b : D, 0 < A (lam x) b → ∃ g : Fin k, lam (x ++ [g]) = b

/-- Definitional expansion of `IsFullLabeling`. -/
theorem isFullLabeling_def {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (lam : List (Fin k) → D) :
    IsFullLabeling A k n lam =
      (IsAllowedSubtree A k n lam ∧
        ∀ x : List (Fin k), x.length < n →
          ∀ b : D, 0 < A (lam x) b → ∃ g : Fin k, lam (x ++ [g]) = b) :=
  rfl

/-- Characterization of `IsFullLabeling A k n lam`. -/
@[simp, grind =]
theorem isFullLabeling_iff {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {lam : List (Fin k) → D} :
    IsFullLabeling A k n lam ↔
      IsAllowedSubtree A k n lam ∧
        ∀ x : List (Fin k), x.length < n →
          ∀ b : D, 0 < A (lam x) b → ∃ g : Fin k, lam (x ++ [g]) = b :=
  Iff.rfl

/-- For a `{0, 1}`-matrix `A`, `IsFullLabeling A k n lam` means `lam` is allowed on $\Delta_n$
and `{lam (x ++ [g]) | g : Fin k} = followerFinset A (lam x)` at every interior site
`x.length < n`. -/
theorem isFullLabeling_iff_image_eq_followerFinset {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    (h01 : A.IsZeroOne) {k n : ℕ} {lam : List (Fin k) → D} :
    IsFullLabeling A k n lam ↔
      IsAllowedSubtree A k n lam ∧
        ∀ x : List (Fin k), x.length < n →
          by classical exact Finset.univ.image (fun g : Fin k ↦ lam (x ++ [g])) =
            followerFinset A (lam x) := by
  classical
  refine and_congr_right fun hallow ↦ forall₂_congr fun x hx ↦ ?_
  rw [Finset.ext_iff]
  refine ⟨fun hfull b ↦ ?_, fun heq b hb ↦ ?_⟩
  · rw [Finset.mem_image, mem_followerFinset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, _, rfl⟩
      have hpos := hallow x hx g
      rcases h01 (lam x) (lam (x ++ [g])) with h0 | h1
      · rw [h0] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact h1
    · intro h1
      obtain ⟨g, hg⟩ := hfull b (by rw [h1]; exact Nat.zero_lt_one)
      exact ⟨g, Finset.mem_univ g, hg⟩
  · have hb' : b ∈ followerFinset A (lam x) := by
      rw [mem_followerFinset_iff]
      rcases h01 (lam x) b with h0 | h1
      · rw [h0] at hb; exact absurd hb (lt_irrefl 0)
      · exact h1
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp ((heq b).mpr hb')
    exact ⟨g, hg⟩

/-- Subtree restriction (`fun y ↦ lam (g :: y)`) preserves `IsFullLabeling`. -/
theorem isFullLabeling_cons {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {lam : List (Fin k) → D} (hfull : IsFullLabeling A k (n + 1) lam) (g : Fin k) :
    IsFullLabeling A k n (fun y ↦ lam (g :: y)) :=
  ⟨isAllowedSubtree_cons hfull.1 g, fun y hy b hb ↦ by
    simpa [List.cons_append] using hfull.2 (g :: y) (by simpa using hy) b hb⟩

/-- Existence of a full labeling on $\Delta_n^i$ when every symbol has at least one allowed
follower and at most `k` allowed followers. -/
theorem exists_isFullLabeling {D R : Type*} [Fintype D] [Zero R] [LT R] (A : Matrix D D R)
    (k n : ℕ) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    (hs : ∀ a : D, (followerFinset (supportMatrix A) a).card ≤ k) (i : D) :
    ∃ lam : List (Fin k) → D, IsFullLabeling A k n lam ∧ lam [] = i := by
  classical
  let e : ∀ a : D, followerFinset (supportMatrix A) a ≃
      Fin (followerFinset (supportMatrix A) a).card := fun a ↦
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  choose fallback hfallback using hrow
  let fill : D → Fin k → D := fun a g ↦
    if hg : g.1 < (followerFinset (supportMatrix A) a).card then ((e a).symm ⟨g.1, hg⟩).1
    else fallback a
  have hfill_pos : ∀ a : D, ∀ g : Fin k, 0 < A a (fill a g) := fun a g ↦ by
    dsimp only [fill]
    split_ifs with hg
    · have hmem := ((e a).symm ⟨g.1, hg⟩).2
      rw [mem_followerFinset_iff, supportMatrix_eq_one_iff] at hmem
      exact hmem
    · exact hfallback a
  let lam : List (Fin k) → D := fun x ↦ x.foldl fill i
  refine ⟨lam, ⟨fun x _ g ↦ ?_, fun x _ b hb ↦ ?_⟩, rfl⟩
  · dsimp only [lam]
    rw [List.foldl_concat]
    exact hfill_pos _ g
  · have hbmem : b ∈ followerFinset (supportMatrix A) (lam x) := by
      rw [mem_followerFinset_iff, supportMatrix_eq_one_iff]
      exact hb
    let idx := e (lam x) ⟨b, hbmem⟩
    let g : Fin k := ⟨idx.1, lt_of_lt_of_le idx.2 (hs (lam x))⟩
    refine ⟨g, ?_⟩
    dsimp only [lam]
    rw [List.foldl_concat]
    dsimp only [fill]
    rw [dite_eq_left idx.2]
    exact congrArg Subtype.val ((e (lam x)).symm_apply_apply ⟨b, hbmem⟩)

/-- Existence of a full labeling on $\Delta_n^i$ for a row-essential `{0, 1}`-matrix when
$k \ge s_A = \max_a |A_a|$. -/
theorem exists_isFullLabeling_of_isZeroOne {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, A a b = 1)
    {k : ℕ} (hs : maxRowSum A ≤ k) (n : ℕ) (i : D) :
    ∃ lam : List (Fin k) → D, IsFullLabeling A k n lam ∧ lam [] = i := by
  refine exists_isFullLabeling A k n (fun a ↦ ?_) (fun a ↦ ?_) i
  · obtain ⟨b, hb⟩ := hrow a
    exact ⟨b, hb ▸ Nat.zero_lt_one⟩
  · have heq : followerFinset (supportMatrix A) a = followerFinset A a := by
      ext b
      simp only [mem_followerFinset_iff, supportMatrix_eq_one_iff]
      rcases h01 a b with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [heq, ← rowSum_eq_card_followerFinset h01]
    exact le_trans (rowSum_le_maxRowSum A a) hs

end FullLabelings

/-! ### Part 2: Subtree replacements, switches, and `lem:same` -/

section SubtreeOps

/-- Subtree replacement `R(x, y)(lam)`: copies the subtree rooted at `y` onto the subtree rooted
at `x`, leaving all sites outside the prefix cone of `x` unchanged. -/
def subtreeReplace {k : ℕ} {D : Type*} (x y : List (Fin k))
    (lam : List (Fin k) → D) (t : List (Fin k)) : D := by
  classical exact if x <+: t then lam (y ++ t.drop x.length) else lam t

/-- Definitional expansion of `subtreeReplace`. -/
theorem subtreeReplace_def {k : ℕ} {D : Type*} (x y : List (Fin k))
    (lam : List (Fin k) → D) (t : List (Fin k)) :
    subtreeReplace x y lam t = by
      classical exact if x <+: t then lam (y ++ t.drop x.length) else lam t := rfl

/-- Evaluation of `subtreeReplace x y lam` on a site `x ++ w` in the `x`-cone. -/
@[simp]
theorem subtreeReplace_append {k : ℕ} {D : Type*} (x y w : List (Fin k))
    (lam : List (Fin k) → D) :
    subtreeReplace x y lam (x ++ w) = lam (y ++ w) := by
  classical
  rw [subtreeReplace_def, ite_eq_left (List.prefix_append x w)]
  simp

/-- Evaluation of `subtreeReplace x y lam` outside the `x`-cone. -/
theorem subtreeReplace_of_not_prefix {k : ℕ} {D : Type*} {x y t : List (Fin k)}
    (h : ¬ x <+: t) (lam : List (Fin k) → D) :
    subtreeReplace x y lam t = lam t := by
  classical rw [subtreeReplace_def, ite_eq_right h]

/-- Subtree switch `S(x, y)(lam)`: exchanges the subtrees rooted at `x` and `y` while leaving
all other sites unchanged. -/
def subtreeSwitch {k : ℕ} {D : Type*} (x y : List (Fin k))
    (lam : List (Fin k) → D) (t : List (Fin k)) : D := by
  classical
  exact if x <+: t then lam (y ++ t.drop x.length)
    else if y <+: t then lam (x ++ t.drop y.length)
    else lam t

/-- Definitional expansion of `subtreeSwitch`. -/
theorem subtreeSwitch_def {k : ℕ} {D : Type*} (x y : List (Fin k))
    (lam : List (Fin k) → D) (t : List (Fin k)) :
    subtreeSwitch x y lam t = by
      classical
      exact if x <+: t then lam (y ++ t.drop x.length)
        else if y <+: t then lam (x ++ t.drop y.length)
        else lam t := rfl

/-- Evaluation of `subtreeSwitch x y lam` on the `x`-cone. -/
@[simp]
theorem subtreeSwitch_append_left {k : ℕ} {D : Type*} (x y w : List (Fin k))
    (lam : List (Fin k) → D) :
    subtreeSwitch x y lam (x ++ w) = lam (y ++ w) := by
  classical
  rw [subtreeSwitch_def, ite_eq_left (List.prefix_append x w)]
  simp

/-- Evaluation of `subtreeSwitch x y lam` on the `y`-cone when `x` is not a prefix of `y ++ w`.
-/
theorem subtreeSwitch_append_right {k : ℕ} {D : Type*} {x y w : List (Fin k)}
    (h : ¬ x <+: y ++ w) (lam : List (Fin k) → D) :
    subtreeSwitch x y lam (y ++ w) = lam (x ++ w) := by
  classical
  rw [subtreeSwitch_def, ite_eq_right h, ite_eq_left (List.prefix_append y w)]
  simp

/-- Evaluation of `subtreeSwitch x y lam` outside both prefix cones. -/
theorem subtreeSwitch_of_not_prefix {k : ℕ} {D : Type*} {x y t : List (Fin k)}
    (hx : ¬ x <+: t) (hy : ¬ y <+: t) (lam : List (Fin k) → D) :
    subtreeSwitch x y lam t = lam t := by
  classical rw [subtreeSwitch_def, ite_eq_right hx, ite_eq_right hy]

private theorem prefix_append_singleton_cases {k : ℕ} {x t : List (Fin k)} {g : Fin k}
    (hxt : ¬ x <+: t) (hxtg : x <+: t ++ [g]) :
    x = t ++ [g] := by
  obtain ⟨s, hs⟩ := hxtg
  induction s using List.reverseRecOn with
  | nil => simp only [List.append_nil] at hs; exact hs
  | append_singleton s' a _ =>
    have hs' : (x ++ s') ++ [a] = t ++ [g] := by simpa [List.append_assoc] using hs
    have hlen : (x ++ s').length = t.length := by
      have h := congrArg List.length hs'
      simp only [List.length_append, List.length_singleton] at h
      simp only [List.length_append]
      omega
    exact absurd ⟨s', (List.append_inj hs' hlen).1⟩ hxt

private theorem sibling_prefix_disjoint {k : ℕ} {z : List (Fin k)} {u v : Fin k}
    (huv : u ≠ v) (w : List (Fin k)) : ¬ (z ++ [u]) <+: (z ++ [v] ++ w) := by
  rintro ⟨s, hs⟩
  rw [List.append_assoc, List.append_assoc] at hs
  have h1 := List.append_cancel_left hs
  simp only [List.singleton_append, List.cons.injEq] at h1
  exact huv h1.1

/-- Replacement between sibling subtrees `z ++ [u]` and `z ++ [v]` (`z.length < n`) preserves
`IsAllowedSubtree A k n`. -/
theorem isAllowedSubtree_subtreeReplace {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {z : List (Fin k)} (hz : z.length < n) (u v : Fin k)
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k n lam) :
    IsAllowedSubtree A k n (subtreeReplace (z ++ [u]) (z ++ [v]) lam) := by
  intro t ht g
  by_cases hpre : (z ++ [u]) <+: t
  · obtain ⟨w, rfl⟩ := hpre
    have h1 := subtreeReplace_append (z ++ [u]) (z ++ [v]) w lam
    have h2 : subtreeReplace (z ++ [u]) (z ++ [v]) lam ((z ++ [u] ++ w) ++ [g]) =
        lam ((z ++ [v]) ++ w ++ [g]) := by
      simpa [List.append_assoc] using subtreeReplace_append (z ++ [u]) (z ++ [v]) (w ++ [g]) lam
    rw [h1, h2]
    have hwlen : ((z ++ [v]) ++ w).length < n := by
      simpa [List.length_append] using ht
    simpa [List.append_assoc] using hlam ((z ++ [v]) ++ w) hwlen g
  · rw [subtreeReplace_of_not_prefix hpre]
    by_cases hpreg : (z ++ [u]) <+: t ++ [g]
    · have heq := (prefix_append_singleton_cases hpre hpreg).symm
      obtain ⟨rfl, rfl⟩ : t = z ∧ g = u := by simpa using heq
      have h1 : subtreeReplace (t ++ [g]) (t ++ [v]) lam (t ++ [g]) = lam (t ++ [v]) := by
        simpa using subtreeReplace_append (t ++ [g]) (t ++ [v]) [] lam
      rw [h1]
      simpa using hlam t hz v
    · rw [subtreeReplace_of_not_prefix hpreg]
      exact hlam t ht g

/-- Switch between sibling subtrees `z ++ [u]` and `z ++ [v]` (`z.length < n`) preserves
`IsAllowedSubtree A k n`. -/
theorem isAllowedSubtree_subtreeSwitch {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {z : List (Fin k)} (hz : z.length < n) (u v : Fin k)
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k n lam) :
    IsAllowedSubtree A k n (subtreeSwitch (z ++ [u]) (z ++ [v]) lam) := by
  intro t ht g
  by_cases huv : u = v
  · subst huv
    have hid : ∀ s, subtreeSwitch (z ++ [u]) (z ++ [u]) lam s = lam s := fun s ↦ by
      by_cases hp : (z ++ [u]) <+: s
      · obtain ⟨w, rfl⟩ := hp
        rw [subtreeSwitch_append_left]
      · rw [subtreeSwitch_of_not_prefix hp hp]
    rw [hid t, hid (t ++ [g])]
    exact hlam t ht g
  · by_cases hpu : (z ++ [u]) <+: t
    · obtain ⟨w, rfl⟩ := hpu
      have h1 := subtreeSwitch_append_left (z ++ [u]) (z ++ [v]) w lam
      have h2 : subtreeSwitch (z ++ [u]) (z ++ [v]) lam ((z ++ [u] ++ w) ++ [g]) =
          lam ((z ++ [v]) ++ w ++ [g]) := by
        simpa [List.append_assoc] using
          subtreeSwitch_append_left (z ++ [u]) (z ++ [v]) (w ++ [g]) lam
      rw [h1, h2]
      have hwlen : ((z ++ [v]) ++ w).length < n := by simpa [List.length_append] using ht
      simpa [List.append_assoc] using hlam ((z ++ [v]) ++ w) hwlen g
    · by_cases hpv : (z ++ [v]) <+: t
      · obtain ⟨w, rfl⟩ := hpv
        have h1 : subtreeSwitch (z ++ [u]) (z ++ [v]) lam ((z ++ [v]) ++ w) =
            lam ((z ++ [u]) ++ w) :=
          subtreeSwitch_append_right (sibling_prefix_disjoint huv w) lam
        have h2 : subtreeSwitch (z ++ [u]) (z ++ [v]) lam (((z ++ [v]) ++ w) ++ [g]) =
            lam ((z ++ [u]) ++ w ++ [g]) := by
          simpa [List.append_assoc] using
            subtreeSwitch_append_right (sibling_prefix_disjoint huv (w ++ [g])) lam
        rw [h1, h2]
        have hwlen : ((z ++ [u]) ++ w).length < n := by simpa [List.length_append] using ht
        simpa [List.append_assoc] using hlam ((z ++ [u]) ++ w) hwlen g
      · rw [subtreeSwitch_of_not_prefix hpu hpv]
        by_cases hpug : (z ++ [u]) <+: t ++ [g]
        · have heq := (prefix_append_singleton_cases hpu hpug).symm
          obtain ⟨rfl, rfl⟩ : t = z ∧ g = u := by simpa using heq
          have h1 : subtreeSwitch (t ++ [g]) (t ++ [v]) lam (t ++ [g]) = lam (t ++ [v]) := by
            simpa using subtreeSwitch_append_left (t ++ [g]) (t ++ [v]) [] lam
          rw [h1]
          simpa using hlam t hz v
        · by_cases hpvg : (z ++ [v]) <+: t ++ [g]
          · have heq := (prefix_append_singleton_cases hpv hpvg).symm
            obtain ⟨rfl, rfl⟩ : t = z ∧ g = v := by simpa using heq
            have h1 : subtreeSwitch (t ++ [u]) (t ++ [g]) lam (t ++ [g]) = lam (t ++ [u]) := by
              simpa using subtreeSwitch_append_right (x := t ++ [u]) (y := t ++ [g]) (w := [])
                (by simpa using sibling_prefix_disjoint (z := t) huv []) lam
            rw [h1]
            simpa using hlam t hz u
          · rw [subtreeSwitch_of_not_prefix hpug hpvg]
            exact hlam t ht g

/-- **Lemma (`\label{lem:same}`, replacement)**: if `x.length = y.length` and `lam₁, lam₂`
agree on level $L_n$, then `subtreeReplace x y lam₁` and `subtreeReplace x y lam₂` agree on
$L_n$. -/
theorem agree_on_level_subtreeReplace {k n : ℕ} {D : Type*} {x y : List (Fin k)}
    (hlen : x.length = y.length) {lam₁ lam₂ : List (Fin k) → D}
    (hagree : ∀ t ∈ treeLevel k n, lam₁ t = lam₂ t) :
    ∀ t ∈ treeLevel k n, subtreeReplace x y lam₁ t = subtreeReplace x y lam₂ t := by
  classical
  intro t ht
  rw [subtreeReplace_def, subtreeReplace_def]
  split_ifs with hp
  · refine hagree (y ++ t.drop x.length) (mem_treeLevel_iff.mpr ?_)
    have hle : x.length ≤ t.length := hp.length_le
    rw [mem_treeLevel_iff] at ht
    simp [hlen, ht]
    omega
  · exact hagree t ht

/-- **Lemma (`\label{lem:same}`, switch)**: if `x.length = y.length` and `lam₁, lam₂` agree on
level $L_n$, then `subtreeSwitch x y lam₁` and `subtreeSwitch x y lam₂` agree on $L_n$. -/
theorem agree_on_level_subtreeSwitch {k n : ℕ} {D : Type*} {x y : List (Fin k)}
    (hlen : x.length = y.length) {lam₁ lam₂ : List (Fin k) → D}
    (hagree : ∀ t ∈ treeLevel k n, lam₁ t = lam₂ t) :
    ∀ t ∈ treeLevel k n, subtreeSwitch x y lam₁ t = subtreeSwitch x y lam₂ t := by
  classical
  intro t ht
  rw [subtreeSwitch_def, subtreeSwitch_def]
  split_ifs with hpx hpy
  · refine hagree (y ++ t.drop x.length) (mem_treeLevel_iff.mpr ?_)
    have hle : x.length ≤ t.length := hpx.length_le
    rw [mem_treeLevel_iff] at ht
    simp [hlen, ht]
    omega
  · refine hagree (x ++ t.drop y.length) (mem_treeLevel_iff.mpr ?_)
    have hle : y.length ≤ t.length := hpy.length_le
    rw [mem_treeLevel_iff] at ht
    simp [hlen, ht]
    omega
  · exact hagree t ht

/-- Sequential application of sibling replacements `(z, u, v) ↦ R(zu, zv)`. -/
def applyReplaces {k : ℕ} {D : Type*} (reps : List (List (Fin k) × Fin k × Fin k))
    (lam : List (Fin k) → D) : List (Fin k) → D :=
  reps.foldl (fun f m ↦ subtreeReplace (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) f) lam

/-- Sequential application of sibling switches `(z, u, v) ↦ S(zu, zv)`. -/
def applySwitches {k : ℕ} {D : Type*} (sws : List (List (Fin k) × Fin k × Fin k))
    (lam : List (Fin k) → D) : List (Fin k) → D :=
  sws.foldl (fun f m ↦ subtreeSwitch (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) f) lam

/-- Definitional expansion of `applyReplaces`. -/
theorem applyReplaces_def {k : ℕ} {D : Type*} (reps : List (List (Fin k) × Fin k × Fin k))
    (lam : List (Fin k) → D) :
    applyReplaces reps lam =
      reps.foldl (fun f m ↦ subtreeReplace (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) f) lam := rfl

/-- Definitional expansion of `applySwitches`. -/
theorem applySwitches_def {k : ℕ} {D : Type*} (sws : List (List (Fin k) × Fin k × Fin k))
    (lam : List (Fin k) → D) :
    applySwitches sws lam =
      sws.foldl (fun f m ↦ subtreeSwitch (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) f) lam := rfl

@[simp]
theorem applyReplaces_nil {k : ℕ} {D : Type*} (lam : List (Fin k) → D) :
    applyReplaces [] lam = lam := rfl

@[simp]
theorem applyReplaces_cons {k : ℕ} {D : Type*} (m : List (Fin k) × Fin k × Fin k)
    (reps : List (List (Fin k) × Fin k × Fin k)) (lam : List (Fin k) → D) :
    applyReplaces (m :: reps) lam =
      applyReplaces reps (subtreeReplace (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) lam) := rfl

@[simp]
theorem applyReplaces_append {k : ℕ} {D : Type*}
    (r₁ r₂ : List (List (Fin k) × Fin k × Fin k)) (lam : List (Fin k) → D) :
    applyReplaces (r₁ ++ r₂) lam = applyReplaces r₂ (applyReplaces r₁ lam) :=
  List.foldl_append

@[simp]
theorem applySwitches_nil {k : ℕ} {D : Type*} (lam : List (Fin k) → D) :
    applySwitches [] lam = lam := rfl

@[simp]
theorem applySwitches_cons {k : ℕ} {D : Type*} (m : List (Fin k) × Fin k × Fin k)
    (sws : List (List (Fin k) × Fin k × Fin k)) (lam : List (Fin k) → D) :
    applySwitches (m :: sws) lam =
      applySwitches sws (subtreeSwitch (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) lam) := rfl

@[simp]
theorem applySwitches_append {k : ℕ} {D : Type*}
    (s₁ s₂ : List (List (Fin k) × Fin k × Fin k)) (lam : List (Fin k) → D) :
    applySwitches (s₁ ++ s₂) lam = applySwitches s₂ (applySwitches s₁ lam) :=
  List.foldl_append

/-- `applyReplaces` preserves the root label `lam []`. -/
@[simp]
theorem applyReplaces_nil_arg {k : ℕ} {D : Type*}
    (reps : List (List (Fin k) × Fin k × Fin k)) (lam : List (Fin k) → D) :
    applyReplaces reps lam [] = lam [] := by
  induction reps generalizing lam with
  | nil => rfl
  | cons m reps ih =>
    rw [applyReplaces_cons, ih, subtreeReplace_of_not_prefix (by simp)]

/-- `applySwitches` preserves the root label `lam []`. -/
@[simp]
theorem applySwitches_nil_arg {k : ℕ} {D : Type*}
    (sws : List (List (Fin k) × Fin k × Fin k)) (lam : List (Fin k) → D) :
    applySwitches sws lam [] = lam [] := by
  induction sws generalizing lam with
  | nil => rfl
  | cons m sws ih =>
    rw [applySwitches_cons, ih, subtreeSwitch_of_not_prefix (by simp) (by simp)]

/-- Valid replacement sequences (`m.1.length < n`) preserve `IsAllowedSubtree A k n`. -/
theorem isAllowedSubtree_applyReplaces {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {reps : List (List (Fin k) × Fin k × Fin k)} (hreps : ∀ m ∈ reps, m.1.length < n)
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k n lam) :
    IsAllowedSubtree A k n (applyReplaces reps lam) := by
  induction reps generalizing lam with
  | nil => exact hlam
  | cons m reps ih =>
    exact ih (fun x hx ↦ hreps x (List.mem_cons_of_mem m hx))
      (isAllowedSubtree_subtreeReplace (hreps m List.mem_cons_self) m.2.1 m.2.2 hlam)

/-- Valid switch sequences (`m.1.length < n`) preserve `IsAllowedSubtree A k n`. -/
theorem isAllowedSubtree_applySwitches {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {sws : List (List (Fin k) × Fin k × Fin k)} (hsws : ∀ m ∈ sws, m.1.length < n)
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k n lam) :
    IsAllowedSubtree A k n (applySwitches sws lam) := by
  induction sws generalizing lam with
  | nil => exact hlam
  | cons m sws ih =>
    exact ih (fun x hx ↦ hsws x (List.mem_cons_of_mem m hx))
      (isAllowedSubtree_subtreeSwitch (hsws m List.mem_cons_self) m.2.1 m.2.2 hlam)

/-- **Lemma (`\label{lem:same}`, replacement sequences)**: `applyReplaces reps` preserves
agreement on $L_n$. -/
theorem agree_on_level_applyReplaces {k n : ℕ} {D : Type*}
    (reps : List (List (Fin k) × Fin k × Fin k)) {lam₁ lam₂ : List (Fin k) → D}
    (hagree : ∀ t ∈ treeLevel k n, lam₁ t = lam₂ t) :
    ∀ t ∈ treeLevel k n, applyReplaces reps lam₁ t = applyReplaces reps lam₂ t := by
  induction reps generalizing lam₁ lam₂ with
  | nil => exact hagree
  | cons m reps ih =>
    exact ih (agree_on_level_subtreeReplace (by simp) hagree)

/-- **Lemma (`\label{lem:same}`, switch sequences)**: `applySwitches sws` preserves agreement
on $L_n$. -/
theorem agree_on_level_applySwitches {k n : ℕ} {D : Type*}
    (sws : List (List (Fin k) × Fin k × Fin k)) {lam₁ lam₂ : List (Fin k) → D}
    (hagree : ∀ t ∈ treeLevel k n, lam₁ t = lam₂ t) :
    ∀ t ∈ treeLevel k n, applySwitches sws lam₁ t = applySwitches sws lam₂ t := by
  induction sws generalizing lam₁ lam₂ with
  | nil => exact hagree
  | cons m sws ih =>
    exact ih (agree_on_level_subtreeSwitch (by simp) hagree)

end SubtreeOps

/-! ### Part 3: The switch-and-replacement decomposition (`lem:switch`) -/

section SwitchAndReplace

private noncomputable def childCount {D : Type*} [DecidableEq D] {k : ℕ}
    (f : List (Fin k) → D) (d : D) : ℕ :=
  (Finset.univ.filter fun g : Fin k ↦ f [g] = d).card

private theorem childCount_pos_iff {D : Type*} [DecidableEq D] {k : ℕ}
    {f : List (Fin k) → D} {d : D} : 0 < childCount f d ↔ ∃ g : Fin k, f [g] = d := by
  simp [childCount, Finset.card_pos, Finset.Nonempty]

private theorem sum_childCount {D : Type*} [Fintype D] [DecidableEq D] {k : ℕ}
    (f : List (Fin k) → D) : ∑ d : D, childCount f d = k := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset D))
    (g := fun g : Fin k ↦ f [g])
  simpa [childCount] using h

private theorem subtreeReplace_head {k : ℕ} {D : Type*} (u v : Fin k) (f : List (Fin k) → D) :
    subtreeReplace [u] [v] f [u] = f [v] := by
  simpa using subtreeReplace_append [u] [v] [] f

private theorem subtreeReplace_head_ne {k : ℕ} {D : Type*} {u v g : Fin k} (h : g ≠ u)
    (f : List (Fin k) → D) :
    subtreeReplace [u] [v] f [g] = f [g] := by
  refine subtreeReplace_of_not_prefix (fun hp ↦ ?_) f
  obtain ⟨s, hs⟩ := hp
  cases s with
  | nil => exact h (by simpa using hs.symm)
  | cons _ _ =>
    have hlen := congrArg List.length hs
    simp at hlen

private theorem childCount_subtreeReplace_eq_of_ne {D : Type*} [DecidableEq D]
    {k : ℕ} (f : List (Fin k) → D) {u v : Fin k} {d : D}
    (hu : d ≠ f [u]) (hv : d ≠ f [v]) :
    childCount (subtreeReplace ([] ++ [u]) ([] ++ [v]) f) d = childCount f d := by
  dsimp only [childCount]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append]
  by_cases hgu : g = u
  · subst hgu
    rw [subtreeReplace_head]
    simp [hu.symm, hv.symm]
  · rw [subtreeReplace_head_ne hgu]

private theorem childCount_subtreeReplace_left {D : Type*} [DecidableEq D]
    {k : ℕ} (f : List (Fin k) → D) {u v : Fin k} (huv : f [u] ≠ f [v]) :
    childCount (subtreeReplace ([] ++ [u]) ([] ++ [v]) f) (f [u]) + 1 =
      childCount f (f [u]) := by
  dsimp only [childCount]
  set s := Finset.univ.filter fun g : Fin k ↦
    subtreeReplace ([] ++ [u]) ([] ++ [v]) f [g] = f [u]
  have hmem : u ∉ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append]
    rw [subtreeReplace_head]
    exact huv.symm
  have heq : Finset.univ.filter (fun g : Fin k ↦ f [g] = f [u]) = insert u s := by
    ext g
    simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append]
    by_cases hgu : g = u
    · subst hgu
      rw [subtreeReplace_head]
      simp [huv.symm]
    · rw [subtreeReplace_head_ne hgu]
      simp [hgu]
  rw [heq, Finset.card_insert_of_notMem hmem]

private theorem childCount_subtreeReplace_right {D : Type*} [DecidableEq D]
    {k : ℕ} (f : List (Fin k) → D) {u v : Fin k} (huv : f [u] ≠ f [v]) :
    childCount (subtreeReplace ([] ++ [u]) ([] ++ [v]) f) (f [v]) =
      childCount f (f [v]) + 1 := by
  dsimp only [childCount]
  set s := Finset.univ.filter fun g : Fin k ↦ f [g] = f [v]
  have hmem : u ∉ s := by
    simp [s, huv]
  have heq : Finset.univ.filter (fun g : Fin k ↦
      subtreeReplace ([] ++ [u]) ([] ++ [v]) f [g] = f [v]) = insert u s := by
    ext g
    simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append]
    by_cases hgu : g = u
    · subst hgu
      rw [subtreeReplace_head]
      simp
    · rw [subtreeReplace_head_ne hgu]
      simp [hgu]
  rw [heq, Finset.card_insert_of_notMem hmem]

private theorem isFullLabeling_child_subtreeReplace_level0 {D R : Type*} [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} {f : List (Fin k) → D}
    (hsub : ∀ g : Fin k, IsFullLabeling A k n (fun y ↦ f (g :: y))) (u v : Fin k) :
    ∀ g : Fin k, IsFullLabeling A k n (fun y ↦ subtreeReplace ([] ++ [u]) ([] ++ [v]) f (g :: y)) :=
  fun g ↦ by
    by_cases hgu : g = u
    · subst hgu
      have heq : (fun y ↦ subtreeReplace ([] ++ [g]) ([] ++ [v]) f (g :: y)) =
          fun y ↦ f (v :: y) := by
        ext y
        simpa using subtreeReplace_append [g] [v] y f
      rw [heq]
      exact hsub v
    · have heq : (fun y ↦ subtreeReplace ([] ++ [u]) ([] ++ [v]) f (g :: y)) =
          fun y ↦ f (g :: y) := by
        ext y
        rw [List.nil_append]
        exact subtreeReplace_of_not_prefix (by
          rintro ⟨t, ht⟩
          simp only [List.singleton_append, List.cons.injEq] at ht
          exact hgu ht.1.symm) f
      rw [heq]
      exact hsub g

private theorem exists_replaces_childCount_eq_aux {D : Type*} [Fintype D] [DecidableEq D]
    {A : Matrix D D ℕ} {k n : ℕ} (lam : List (Fin k) → D) :
    ∀ (m : ℕ) (f : List (Fin k) → D),
      (∑ d : D, (childCount f d - childCount lam d)) ≤ m →
      (∀ g : Fin k, IsFullLabeling A k n (fun y ↦ f (g :: y))) →
      (∀ d : D, 0 < childCount lam d → 0 < childCount f d) →
      ∃ reps : List (List (Fin k) × Fin k × Fin k),
        (∀ r ∈ reps, r.1 = []) ∧
        (∀ g : Fin k, IsFullLabeling A k n (fun y ↦ applyReplaces reps f (g :: y))) ∧
        (∀ d : D, childCount (applyReplaces reps f) d = childCount lam d) := by
  intro m
  induction m with
  | zero =>
    intro f hm hfull _
    refine ⟨[], ?_, fun g ↦ hfull g, fun d ↦ ?_⟩
    · intro r hr
      simp at hr
    · have hle : ∀ c : D, childCount f c ≤ childCount lam c := fun c ↦ by
        have h0 : childCount f c - childCount lam c = 0 :=
          Nat.eq_zero_of_le_zero
            (le_trans (Finset.single_le_sum (f := fun d : D ↦ childCount f d - childCount lam d)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)) hm)
        omega
      have hsum : ∑ c : D, childCount f c = ∑ c : D, childCount lam c := by
        rw [sum_childCount, sum_childCount]
      exact (Finset.sum_eq_sum_iff_of_le fun c _ ↦ hle c).mp hsum d (Finset.mem_univ d)
  | succ m ih =>
    intro f hm hfull hpos
    by_cases heq : ∀ d : D, childCount f d = childCount lam d
    · refine ⟨[], ?_, fun g ↦ hfull g, heq⟩
      intro r hr
      simp at hr
    · have hex_gt : ∃ a : D, childCount lam a < childCount f a := by
        by_contra hno
        push Not at hno
        have hsum : ∑ c : D, childCount f c = ∑ c : D, childCount lam c := by
          rw [sum_childCount, sum_childCount]
        exact heq fun d ↦
          (Finset.sum_eq_sum_iff_of_le fun c _ ↦ hno c).mp hsum d (Finset.mem_univ d)
      have hex_lt : ∃ b : D, childCount f b < childCount lam b := by
        by_contra hno
        push Not at hno
        have hsum : ∑ c : D, childCount lam c = ∑ c : D, childCount f c := by
          rw [sum_childCount, sum_childCount]
        exact heq fun d ↦
          ((Finset.sum_eq_sum_iff_of_le fun c _ ↦ hno c).mp hsum d (Finset.mem_univ d)).symm
      obtain ⟨a, ha⟩ := hex_gt
      obtain ⟨b, hb⟩ := hex_lt
      have hab : a ≠ b := by
        intro h
        subst h
        omega
      obtain ⟨u, hu⟩ := childCount_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) ha)
      obtain ⟨v, hv⟩ := childCount_pos_iff.mp (hpos b (lt_of_le_of_lt (Nat.zero_le _) hb))
      let f' := subtreeReplace ([] ++ [u]) ([] ++ [v]) f
      have hfuv : f [u] ≠ f [v] := by rw [hu, hv]; exact hab
      have hm' : (∑ d : D, (childCount f' d - childCount lam d)) ≤ m := by
        have ha_eq : childCount f' a + 1 = childCount f a := by
          rw [← hu]; exact childCount_subtreeReplace_left f hfuv
        have hb_eq : childCount f' b = childCount f b + 1 := by
          rw [← hv]; exact childCount_subtreeReplace_right f hfuv
        have hdiff_a : (childCount f' a - childCount lam a) + 1 =
            childCount f a - childCount lam a := by omega
        have hdiff_b : childCount f' b - childCount lam b = 0 ∧
            childCount f b - childCount lam b = 0 := by omega
        have hsum_step : (∑ d : D, (childCount f' d - childCount lam d)) + 1 =
            ∑ d : D, (childCount f d - childCount lam d) := by
          calc
            (∑ d : D, (childCount f' d - childCount lam d)) + 1
              = ((childCount f' a - childCount lam a) +
                  ∑ d ∈ Finset.univ.erase a, (childCount f' d - childCount lam d)) + 1 := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            _ = (childCount f a - childCount lam a) +
                  ∑ d ∈ Finset.univ.erase a, (childCount f' d - childCount lam d) := by
                  rw [add_right_comm, hdiff_a]
            _ = (childCount f a - childCount lam a) +
                  ∑ d ∈ Finset.univ.erase a, (childCount f d - childCount lam d) := by
                  congr 1
                  refine Finset.sum_congr rfl fun d hd ↦ ?_
                  have hda : d ≠ a := (Finset.mem_erase.mp hd).1
                  by_cases hdb : d = b
                  · subst hdb; rw [hdiff_b.1, hdiff_b.2]
                  · rw [childCount_subtreeReplace_eq_of_ne f (by rw [hu]; exact hda)
                      (by rw [hv]; exact hdb)]
            _ = ∑ d : D, (childCount f d - childCount lam d) :=
                  Finset.add_sum_erase Finset.univ (fun d : D ↦ childCount f d - childCount lam d)
                    (Finset.mem_univ a)
        omega
      have hpos' : ∀ d : D, 0 < childCount lam d → 0 < childCount f' d := fun d hd ↦ by
        by_cases hda : d = a
        · subst hda
          have ha_eq : childCount f' d + 1 = childCount f d := by
            rw [← hu]; exact childCount_subtreeReplace_left f hfuv
          omega
        · by_cases hdb : d = b
          · subst hdb
            have hb_eq : childCount f' d = childCount f d + 1 := by
              rw [← hv]; exact childCount_subtreeReplace_right f hfuv
            omega
          · rw [childCount_subtreeReplace_eq_of_ne f (by rw [hu]; exact hda)
              (by rw [hv]; exact hdb)]
            exact hpos d hd
      obtain ⟨reps, hreps0, hreps_full, hreps_count⟩ :=
        ih f' hm' (isFullLabeling_child_subtreeReplace_level0 hfull u v) hpos'
      refine ⟨([], u, v) :: reps, fun r hr ↦ ?_, hreps_full, hreps_count⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · exact hreps0 r hr

private theorem exists_perm_child_eq {D : Type*} [DecidableEq D] {k : ℕ}
    {f lam : List (Fin k) → D} (hcount : ∀ d : D, childCount f d = childCount lam d) :
    ∃ σ : Equiv.Perm (Fin k), ∀ g : Fin k, f [σ g] = lam [g] := by
  let S₁ : D → Finset (Fin k) := fun d ↦ Finset.univ.filter fun g : Fin k ↦ f [g] = d
  let S₂ : D → Finset (Fin k) := fun d ↦ Finset.univ.filter fun g : Fin k ↦ lam [g] = d
  let e₁ : Fin k ≃ Σ d : D, S₁ d :=
    { toFun := fun g ↦ ⟨f [g], ⟨g, by simp [S₁]⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨d, ⟨g, hg⟩⟩ ↦ by
        have hfg : f [g] = d := by simpa [S₁] using hg
        subst hfg; rfl }
  let e₂ : Fin k ≃ Σ d : D, S₂ d :=
    { toFun := fun g ↦ ⟨lam [g], ⟨g, by simp [S₂]⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨d, ⟨g, hg⟩⟩ ↦ by
        have hlg : lam [g] = d := by simpa [S₂] using hg
        subst hlg; rfl }
  let eMid : (Σ d : D, S₁ d) ≃ (Σ d : D, S₂ d) :=
    Equiv.sigmaCongrRight fun d ↦
      (Fintype.equivFinOfCardEq (Fintype.card_coe (S₁ d))).trans
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (hcount d).symm)).symm
  refine ⟨(e₂.trans eMid.symm).trans e₁.symm, fun g ↦ ?_⟩
  have hm := (eMid.symm (e₂ g)).2.2
  exact (Finset.mem_filter.mp hm).2

private theorem exists_swaps_perm_aux {k : ℕ} :
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin k)),
      (Finset.univ.filter fun x : Fin k ↦ σ x ≠ x).card ≤ m →
      ∃ sw : List (Fin k × Fin k),
        sw.foldl (fun ρ p ↦ ρ * Equiv.swap p.1 p.2) 1 = σ := by
  intro m
  induction m with
  | zero =>
    intro σ hm
    refine ⟨[], ?_⟩
    apply Equiv.ext
    intro x
    by_contra hne
    simp only [List.foldl_nil, Equiv.Perm.one_apply] at hne
    have hmem : x ∈ Finset.univ.filter fun y : Fin k ↦ σ y ≠ y := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact fun h ↦ hne h.symm
    have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  | succ m ih =>
    intro σ hm
    by_cases hid : σ = 1
    · exact ⟨[], hid.symm⟩
    · have hex : ∃ x : Fin k, σ x ≠ x := by
        by_contra hno
        push Not at hno
        exact hid (Equiv.ext hno)
      obtain ⟨x, hx⟩ := hex
      let y := σ.symm x
      have hyx : y ≠ x := fun hy ↦ hx (by simpa [y] using congrArg σ hy.symm)
      let σ' := σ * Equiv.swap x y
      have hsub : Finset.univ.filter (fun z : Fin k ↦ σ' z ≠ z) ⊆
          (Finset.univ.filter (fun z : Fin k ↦ σ z ≠ z)).erase x := by
        intro z hz
        rw [Finset.mem_filter] at hz
        have hne : σ (Equiv.swap x y z) ≠ z := hz.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
        · intro hzx
          subst hzx
          rw [Equiv.swap_apply_left] at hne
          exact hne (by simp [y])
        · intro hsz
          by_cases hzy : z = y
          · subst hzy
            rw [Equiv.swap_apply_right] at hne
            exact hyx (hsz.symm.trans (by simp [y]))
          · have hzx : z ≠ x := fun hzx ↦ by
              subst hzx
              rw [Equiv.swap_apply_left] at hne
              exact hne (by simp [y])
            rw [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hne
            exact hne hsz
      have hlt : (Finset.univ.filter fun z : Fin k ↦ σ' z ≠ z).card ≤ m := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [hx])] at hc
        omega
      obtain ⟨sw, hsw⟩ := ih σ' hlt
      refine ⟨sw ++ [(x, y)], ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hsw]
      dsimp only [σ']
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]

private theorem subtreeSwitch_singleton_swap {k : ℕ} {D : Type*} (u v : Fin k)
    (f : List (Fin k) → D) (g : Fin k) (y : List (Fin k)) :
    subtreeSwitch ([] ++ [u]) ([] ++ [v]) f (g :: y) = f (Equiv.swap u v g :: y) := by
  simp only [List.nil_append]
  by_cases h1 : g = u
  · subst h1
    simpa [Equiv.swap_apply_left] using subtreeSwitch_append_left [g] [v] y f
  · by_cases h2 : g = v
    · subst h2
      have hnot : ¬ [u] <+: (g :: y) := by
        rintro ⟨t, ht⟩
        simp only [List.singleton_append, List.cons.injEq] at ht
        exact h1 ht.1.symm
      rw [Equiv.swap_apply_right]
      exact subtreeSwitch_append_right (x := [u]) (y := [g]) (w := y) hnot f
    · have hnot1 : ¬ [u] <+: (g :: y) := by
        rintro ⟨t, ht⟩
        simp only [List.singleton_append, List.cons.injEq] at ht
        exact h1 ht.1.symm
      have hnot2 : ¬ [v] <+: (g :: y) := by
        rintro ⟨t, ht⟩
        simp only [List.singleton_append, List.cons.injEq] at ht
        exact h2 ht.1.symm
      rw [subtreeSwitch_of_not_prefix hnot1 hnot2, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem applySwitches_level0_perm {k : ℕ} {D : Type*}
    (sw : List (Fin k × Fin k)) (τ : Equiv.Perm (Fin k))
    (f₀ f : List (Fin k) → D) (hf : ∀ g y, f (g :: y) = f₀ (τ g :: y)) :
    ∀ g y, applySwitches (sw.map fun p ↦ ([], p.1, p.2)) f (g :: y) =
      f₀ ((sw.foldl (fun ρ p ↦ ρ * Equiv.swap p.1 p.2) τ) g :: y) := by
  induction sw generalizing τ f with
  | nil => exact hf
  | cons p sw ih =>
    intro g y
    rw [List.map_cons, applySwitches_cons, List.foldl_cons]
    refine ih (τ * Equiv.swap p.1 p.2) (subtreeSwitch ([] ++ [p.1]) ([] ++ [p.2]) f)
      (fun g' y' ↦ ?_) g y
    rw [subtreeSwitch_singleton_swap, hf, Equiv.Perm.mul_apply]

private def liftMove {k : ℕ} (p : Fin k) (m : List (Fin k) × Fin k × Fin k) :
    List (Fin k) × Fin k × Fin k :=
  (p :: m.1, m.2.1, m.2.2)

private theorem subtreeReplace_liftMove_self {k : ℕ} {D : Type*} (p : Fin k)
    (m : List (Fin k) × Fin k × Fin k) (f : List (Fin k) → D) (y : List (Fin k)) :
    subtreeReplace ((p :: m.1) ++ [m.2.1]) ((p :: m.1) ++ [m.2.2]) f (p :: y) =
      subtreeReplace (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) (fun w ↦ f (p :: w)) y := by
  by_cases hp : (m.1 ++ [m.2.1]) <+: y
  · obtain ⟨w, rfl⟩ := hp
    rw [subtreeReplace_append]
    simpa [List.cons_append] using
      subtreeReplace_append (p :: m.1 ++ [m.2.1]) (p :: m.1 ++ [m.2.2]) w f
  · have hnot : ¬ ((p :: m.1) ++ [m.2.1]) <+: (p :: y) := fun h ↦ by
      rw [List.cons_append, List.cons_prefix_cons] at h
      exact hp h.2
    rw [subtreeReplace_of_not_prefix hnot, subtreeReplace_of_not_prefix hp]

private theorem subtreeReplace_liftMove_ne {k : ℕ} {D : Type*} {p q : Fin k} (hpq : q ≠ p)
    (m : List (Fin k) × Fin k × Fin k) (f : List (Fin k) → D) (y : List (Fin k)) :
    subtreeReplace ((p :: m.1) ++ [m.2.1]) ((p :: m.1) ++ [m.2.2]) f (q :: y) = f (q :: y) := by
  refine subtreeReplace_of_not_prefix (fun hp ↦ ?_) f
  rw [List.cons_append] at hp
  obtain ⟨_, hs⟩ := hp
  exact hpq (List.cons.inj hs).1.symm

private theorem subtreeSwitch_liftMove_self {k : ℕ} {D : Type*} (p : Fin k)
    (m : List (Fin k) × Fin k × Fin k) (f : List (Fin k) → D) (y : List (Fin k)) :
    subtreeSwitch ((p :: m.1) ++ [m.2.1]) ((p :: m.1) ++ [m.2.2]) f (p :: y) =
      subtreeSwitch (m.1 ++ [m.2.1]) (m.1 ++ [m.2.2]) (fun w ↦ f (p :: w)) y := by
  by_cases h1 : (m.1 ++ [m.2.1]) <+: y
  · obtain ⟨w, rfl⟩ := h1
    rw [subtreeSwitch_append_left]
    simpa [List.cons_append] using
      subtreeSwitch_append_left (p :: m.1 ++ [m.2.1]) (p :: m.1 ++ [m.2.2]) w f
  · have hnot1 : ¬ ((p :: m.1) ++ [m.2.1]) <+: (p :: y) := fun h ↦ by
      rw [List.cons_append, List.cons_prefix_cons] at h
      exact h1 h.2
    by_cases h2 : (m.1 ++ [m.2.2]) <+: y
    · obtain ⟨w, rfl⟩ := h2
      rw [subtreeSwitch_append_right h1]
      have hnot1' : ¬ ((p :: m.1) ++ [m.2.1]) <+: (((p :: m.1) ++ [m.2.2]) ++ w) := by
        simpa [List.cons_append, List.append_assoc] using hnot1
      simpa [List.cons_append, List.append_assoc] using subtreeSwitch_append_right hnot1' f
    · have hnot2 : ¬ ((p :: m.1) ++ [m.2.2]) <+: (p :: y) := fun h ↦ by
        rw [List.cons_append, List.cons_prefix_cons] at h
        exact h2 h.2
      rw [subtreeSwitch_of_not_prefix hnot1 hnot2, subtreeSwitch_of_not_prefix h1 h2]

private theorem subtreeSwitch_liftMove_ne {k : ℕ} {D : Type*} {p q : Fin k} (hpq : q ≠ p)
    (m : List (Fin k) × Fin k × Fin k) (f : List (Fin k) → D) (y : List (Fin k)) :
    subtreeSwitch ((p :: m.1) ++ [m.2.1]) ((p :: m.1) ++ [m.2.2]) f (q :: y) = f (q :: y) := by
  refine subtreeSwitch_of_not_prefix ?_ ?_ f <;>
    · rintro ⟨_, hs⟩
      rw [List.cons_append] at hs
      exact hpq (List.cons.inj hs).1.symm

private theorem applyReplaces_liftMove_self {k : ℕ} {D : Type*} (p : Fin k)
    (reps : List (List (Fin k) × Fin k × Fin k)) (f : List (Fin k) → D) (y : List (Fin k)) :
    applyReplaces (reps.map (liftMove p)) f (p :: y) =
      applyReplaces reps (fun w ↦ f (p :: w)) y := by
  induction reps generalizing f with
  | nil => rfl
  | cons m reps ih =>
    rw [List.map_cons, applyReplaces_cons, applyReplaces_cons, ih]
    congr 1
    ext w
    exact subtreeReplace_liftMove_self p m f w

private theorem applyReplaces_liftMove_ne {k : ℕ} {D : Type*} {p q : Fin k} (hpq : q ≠ p)
    (reps : List (List (Fin k) × Fin k × Fin k)) (f : List (Fin k) → D) (y : List (Fin k)) :
    applyReplaces (reps.map (liftMove p)) f (q :: y) = f (q :: y) := by
  induction reps generalizing f with
  | nil => rfl
  | cons m reps ih =>
    rw [List.map_cons, applyReplaces_cons, ih]
    exact subtreeReplace_liftMove_ne hpq m f y

private theorem applySwitches_liftMove_self {k : ℕ} {D : Type*} (p : Fin k)
    (sws : List (List (Fin k) × Fin k × Fin k)) (f : List (Fin k) → D) (y : List (Fin k)) :
    applySwitches (sws.map (liftMove p)) f (p :: y) =
      applySwitches sws (fun w ↦ f (p :: w)) y := by
  induction sws generalizing f with
  | nil => rfl
  | cons m sws ih =>
    rw [List.map_cons, applySwitches_cons, applySwitches_cons, ih]
    congr 1
    ext w
    exact subtreeSwitch_liftMove_self p m f w

private theorem applySwitches_liftMove_ne {k : ℕ} {D : Type*} {p q : Fin k} (hpq : q ≠ p)
    (sws : List (List (Fin k) × Fin k × Fin k)) (f : List (Fin k) → D) (y : List (Fin k)) :
    applySwitches (sws.map (liftMove p)) f (q :: y) = f (q :: y) := by
  induction sws generalizing f with
  | nil => rfl
  | cons m sws ih =>
    rw [List.map_cons, applySwitches_cons, ih]
    exact subtreeSwitch_liftMove_ne hpq m f y

private theorem applyReplaces_flatMap_liftMove {k : ℕ} {D : Type*}
    (ps : List (Fin k)) (hps : ps.Nodup)
    (R : Fin k → List (List (Fin k) × Fin k × Fin k))
    (f : List (Fin k) → D) {p : Fin k} (y : List (Fin k)) :
    applyReplaces (ps.flatMap fun q ↦ (R q).map (liftMove q)) f (p :: y) =
      if p ∈ ps then applyReplaces (R p) (fun w ↦ f (p :: w)) y else f (p :: y) := by
  induction ps generalizing f with
  | nil => simp
  | cons q ps ih =>
    rw [List.nodup_cons] at hps
    rw [List.flatMap_cons, applyReplaces_append]
    rcases hps with ⟨hqnot, hps⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [List.mem_cons, true_or, ↓reduceIte]
      rw [ih hps, ite_eq_right hqnot, applyReplaces_liftMove_self]
    · simp only [List.mem_cons, hpq, false_or]
      rw [ih hps]
      split_ifs
      · congr 1
        ext w
        exact applyReplaces_liftMove_ne hpq (R q) f w
      · exact applyReplaces_liftMove_ne hpq (R q) f y

private theorem applySwitches_flatMap_liftMove {k : ℕ} {D : Type*}
    (ps : List (Fin k)) (hps : ps.Nodup)
    (S : Fin k → List (List (Fin k) × Fin k × Fin k))
    (f : List (Fin k) → D) {p : Fin k} (y : List (Fin k)) :
    applySwitches (ps.flatMap fun q ↦ (S q).map (liftMove q)) f (p :: y) =
      if p ∈ ps then applySwitches (S p) (fun w ↦ f (p :: w)) y else f (p :: y) := by
  induction ps generalizing f with
  | nil => simp
  | cons q ps ih =>
    rw [List.nodup_cons] at hps
    rw [List.flatMap_cons, applySwitches_append]
    rcases hps with ⟨hqnot, hps⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [List.mem_cons, true_or, ↓reduceIte]
      rw [ih hps, ite_eq_right hqnot, applySwitches_liftMove_self]
    · simp only [List.mem_cons, hpq, false_or]
      rw [ih hps]
      split_ifs
      · congr 1
        ext w
        exact applySwitches_liftMove_ne hpq (S q) f w
      · exact applySwitches_liftMove_ne hpq (S q) f y

/-- **Lemma (`\label{lem:switch}`, transformation form)**: given any full labeling `lamStar` and
any allowed labeling `lam` of $\Delta_n^i$ (sharing the same root), `lam` agrees on $\Delta_n$
with a sequence of sibling replacements followed by a sequence of sibling switches applied to
`lamStar`. -/
theorem applySwitches_applyReplaces_of_isFullLabeling {D : Type*} [Finite D]
    {A : Matrix D D ℕ} {k n : ℕ} {lamStar lam : List (Fin k) → D}
    (hfull : IsFullLabeling A k n lamStar) (hlam : IsAllowedSubtree A k n lam)
    (hroot : lamStar [] = lam []) :
    ∃ reps sws : List (List (Fin k) × Fin k × Fin k),
      (∀ m ∈ reps, m.1.length < n) ∧
      (∀ m ∈ sws, m.1.length < n) ∧
      ∀ x : List (Fin k), x.length ≤ n →
        applySwitches sws (applyReplaces reps lamStar) x = lam x := by
  classical
  have : Fintype D := Fintype.ofFinite D
  induction n generalizing lamStar lam with
  | zero =>
    refine ⟨[], [], ?_, ?_, fun x hx ↦ ?_⟩
    · intro r hr
      simp at hr
    · intro s hs
      simp at hs
    · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
      exact hroot
  | succ n ih =>
    have hpos : ∀ d : D, 0 < childCount lam d → 0 < childCount lamStar d := fun d hd ↦ by
      obtain ⟨g, hg⟩ := childCount_pos_iff.mp hd
      have hallow : 0 < A (lam []) d := hg ▸ hlam [] (Nat.zero_lt_succ n) g
      rw [← hroot] at hallow
      obtain ⟨g₀, hg₀⟩ := hfull.2 [] (Nat.zero_lt_succ n) d hallow
      exact childCount_pos_iff.mpr ⟨g₀, hg₀⟩
    have hm : (∑ d : D, (childCount lamStar d - childCount lam d)) ≤
        ∑ d : D, (childCount lamStar d - childCount lam d) := le_rfl
    obtain ⟨reps₀, hreps₀_len, hreps₀_full, hreps₀_count⟩ :=
      exists_replaces_childCount_eq_aux (A := A) (k := k) (n := n) lam _ lamStar hm
        (fun g ↦ isFullLabeling_cons hfull g) hpos
    let f₁ := applyReplaces reps₀ lamStar
    obtain ⟨σ, hσ⟩ := exists_perm_child_eq hreps₀_count
    have hchild : ∀ g : Fin k,
        ∃ (rg sg : List (List (Fin k) × Fin k × Fin k)),
          (∀ m ∈ rg, m.1.length < n) ∧ (∀ m ∈ sg, m.1.length < n) ∧
          ∀ y : List (Fin k), y.length ≤ n →
            applySwitches sg (applyReplaces rg (fun w ↦ f₁ (σ g :: w))) y = lam (g :: y) :=
      fun g ↦ ih (hreps₀_full (σ g)) (isAllowedSubtree_cons hlam g) (hσ g)
    choose rg sg hrg_len hsg_len hsub_agree using hchild
    let R : Fin k → List (List (Fin k) × Fin k × Fin k) := fun p ↦ rg (σ.symm p)
    let S : Fin k → List (List (Fin k) × Fin k × Fin k) := fun p ↦ sg (σ.symm p)
    let repsChildren := (List.finRange k).flatMap fun p ↦ (R p).map (liftMove p)
    let swsChildren := (List.finRange k).flatMap fun p ↦ (S p).map (liftMove p)
    obtain ⟨sw, hsw⟩ := exists_swaps_perm_aux _ σ le_rfl
    let sws₀ : List (List (Fin k) × Fin k × Fin k) := sw.map fun p ↦ ([], p.1, p.2)
    refine ⟨reps₀ ++ repsChildren, swsChildren ++ sws₀, fun m hm ↦ ?_, fun m hm ↦ ?_,
      fun x hx ↦ ?_⟩
    · rcases List.mem_append.mp hm with hm0 | hmc
      · rw [hreps₀_len m hm0]; exact Nat.zero_lt_succ n
      · rw [List.mem_flatMap] at hmc
        obtain ⟨p, _, hm'⟩ := hmc
        rw [List.mem_map] at hm'
        obtain ⟨r, hr, rfl⟩ := hm'
        simp only [liftMove, List.length_cons]
        exact Nat.succ_lt_succ (hrg_len (σ.symm p) r hr)
    · rcases List.mem_append.mp hm with hmc | hm0
      · rw [List.mem_flatMap] at hmc
        obtain ⟨p, _, hm'⟩ := hmc
        rw [List.mem_map] at hm'
        obtain ⟨s, hs, rfl⟩ := hm'
        simp only [liftMove, List.length_cons]
        exact Nat.succ_lt_succ (hsg_len (σ.symm p) s hs)
      · rw [List.mem_map] at hm0
        obtain ⟨p, _, rfl⟩ := hm0
        exact Nat.zero_lt_succ n
    · rw [applyReplaces_append, applySwitches_append]
      cases x with
      | nil =>
        simp only [applySwitches_nil_arg, applyReplaces_nil_arg]
        exact hroot
      | cons g y =>
        let f₃ := applySwitches swsChildren (applyReplaces repsChildren f₁)
        have hf₃ : ∀ g' y', applySwitches sws₀ f₃ (g' :: y') = f₃ (σ g' :: y') := by
          intro g' y'
          have h0 := applySwitches_level0_perm sw 1 f₃ f₃ (fun _ _ ↦ rfl) g' y'
          rw [hsw] at h0
          exact h0
        change applySwitches sws₀ f₃ (g :: y) = lam (g :: y)
        rw [hf₃ g y]
        dsimp only [f₃, swsChildren, repsChildren]
        rw [applySwitches_flatMap_liftMove (List.finRange k) (List.nodup_finRange k) S _ y]
        rw [ite_eq_left (List.mem_finRange (σ g))]
        have heq_sub : (fun w ↦ applyReplaces ((List.finRange k).flatMap fun q ↦
            (R q).map (liftMove q)) f₁ (σ g :: w)) =
            applyReplaces (R (σ g)) (fun w ↦ f₁ (σ g :: w)) := by
          ext w
          rw [applyReplaces_flatMap_liftMove (List.finRange k) (List.nodup_finRange k) R f₁ w,
            ite_eq_left (List.mem_finRange (σ g))]
        rw [heq_sub]
        dsimp only [R, S]
        rw [σ.symm_apply_apply]
        exact hsub_agree g y (Nat.succ_le_succ_iff.mp hx)

/-- **Lemma (`\label{lem:switch}`, full statement)**: assuming row-essentiality and $k \ge s_A$
for a `{0, 1}`-matrix `A`, every allowed labeling `lam` of $\Delta_n^i$ arises from some full
labeling `lamStar` of $\Delta_n^i$ by applying sibling replacements followed by sibling switches.
-/
theorem exists_full_applySwitches_applyReplaces {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) (n : ℕ) {i : D}
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k n lam) (hroot : lam [] = i) :
    ∃ lamStar : List (Fin k) → D, ∃ reps sws : List (List (Fin k) × Fin k × Fin k),
      IsFullLabeling A k n lamStar ∧ lamStar [] = i ∧
      (∀ m ∈ reps, m.1.length < n) ∧
      (∀ m ∈ sws, m.1.length < n) ∧
      ∀ x : List (Fin k), x.length ≤ n →
        applySwitches sws (applyReplaces reps lamStar) x = lam x := by
  have hrow1 : ∀ a : D, ∃ b : D, A a b = 1 := fun a ↦ by
    obtain ⟨b, hb⟩ := hrow a
    rcases h01 a b with h0 | h1
    · rw [h0] at hb; exact absurd hb (lt_irrefl 0)
    · exact ⟨b, h1⟩
  obtain ⟨lamStar, hfull, hrootStar⟩ := exists_isFullLabeling_of_isZeroOne h01 hrow1 hs n i
  obtain ⟨reps, sws, hreps, hsws, hagree⟩ :=
    applySwitches_applyReplaces_of_isFullLabeling hfull hlam (hrootStar.trans hroot.symm)
  exact ⟨lamStar, reps, sws, hfull, hrootStar, hreps, hsws, hagree⟩

end SwitchAndReplace

/-! ### Part 4: Algorithm completeness (`prop:n`, `prop:sum`, `thm:disc`) and Erratum 4 -/

section Completeness

private noncomputable def rootBranch {k : ℕ} {D : Type*} (i : D) (f : List (Fin k) → D) :
    List (Fin k) → D
  | [] => i
  | _ :: y => f y

private theorem isAllowedSubtree_rootBranch {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {i : D} {f : List (Fin k) → D} (hhead : 0 < A i (f []))
    (hf : IsAllowedSubtree A k n f) : IsAllowedSubtree A k (n + 1) (rootBranch i f) :=
  fun x hx g ↦ by
    cases x with
    | nil => exact hhead
    | cons _ y => exact hf y (by simpa using hx) g

/-- **Proposition (`\label{prop:n}` (1), repaired)**: assuming row-essentiality and
$k \ge s_A$ for a `{0, 1}`-matrix `A`, if `i ⇒_{n+1} j` then for every allowed follower `a` of `i`
there exists an allowed follower `b` of `j` with `a ⇒_n b`. -/
theorem canReplaceAt_succ_imp_of_maxRowSum_le {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {n : ℕ} {i j : D}
    (hcan : CanReplaceAt A k (n + 1) i j) :
    ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ CanReplaceAt A k n a b := by
  have hk : 1 ≤ k := by
    obtain ⟨c, hc⟩ := hrow i
    have h1 : A i c = 1 := (h01 i c).resolve_left (Nat.ne_of_gt hc)
    have hle : 1 ≤ rowSum A i := by
      rw [rowSum_apply]
      calc
        1 = A i c := h1.symm
        _ ≤ ∑ d : D, A i d := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    exact le_trans hle (le_trans (rowSum_le_maxRowSum A i) hs)
  have hrow1 : ∀ u : D, ∃ v : D, A u v = 1 := fun u ↦ by
    obtain ⟨v, hv⟩ := hrow u
    exact ⟨v, (h01 u v).resolve_left (Nat.ne_of_gt hv)⟩
  intro a hia
  obtain ⟨lamStar, hfull, hrootStar⟩ := exists_isFullLabeling_of_isZeroOne h01 hrow1 hs n a
  let lam_i := rootBranch i lamStar
  have hlam_i_allow : IsAllowedSubtree A k (n + 1) lam_i :=
    isAllowedSubtree_rootBranch (hrootStar.symm ▸ hia) hfull.1
  obtain ⟨lam_j, hlam_j_allow, hlam_j_root, hlam_j_agree⟩ := hcan lam_i hlam_i_allow rfl
  let g₀ : Fin k := ⟨0, hk⟩
  let b := lam_j [g₀]
  have hjb : 0 < A j b := by
    have hpos := hlam_j_allow [] (Nat.zero_lt_succ n) g₀
    rwa [hlam_j_root] at hpos
  let lam_b : List (Fin k) → D := fun y ↦ lam_j (g₀ :: y)
  have hlam_b_allow : IsAllowedSubtree A k n lam_b := isAllowedSubtree_cons hlam_j_allow g₀
  have hagree_n : ∀ y ∈ treeLevel k n, lam_b y = lamStar y := fun y hy ↦ by
    have hmem : (g₀ :: y) ∈ treeLevel k (n + 1) := by simpa using hy
    have h0 := hlam_j_agree (g₀ :: y) hmem
    simpa [lam_b, lam_i, rootBranch] using h0
  refine ⟨b, hjb, fun lam hlam hroot ↦ ?_⟩
  obtain ⟨reps, sws, hreps, hsws, htrans⟩ :=
    applySwitches_applyReplaces_of_isFullLabeling hfull hlam (hrootStar.trans hroot.symm)
  refine ⟨applySwitches sws (applyReplaces reps lam_b),
    isAllowedSubtree_applySwitches hsws (isAllowedSubtree_applyReplaces hreps hlam_b_allow),
    by simp [lam_b, b], fun y hy ↦ ?_⟩
  have h1 := agree_on_level_applySwitches sws
    (agree_on_level_applyReplaces reps hagree_n) y hy
  exact h1.trans (htrans y (Nat.le_of_eq (mem_treeLevel_iff.mp hy)))

/-- **Proposition (`\label{prop:n}` (1)+(2), follower-finset iff)**: under row-essentiality and
$k \ge s_A$ for a `{0, 1}`-matrix `A`, `i ⇒_{n+1} j` holds if and only if every `a ∈ followerFinset
A i` admits `b ∈ followerFinset A j` with `a ⇒_n b`. -/
theorem canReplaceAt_succ_iff_followerFinset {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {n : ℕ} {i j : D} :
    CanReplaceAt A k (n + 1) i j ↔
      ∀ a ∈ followerFinset A i, ∃ b ∈ followerFinset A j, CanReplaceAt A k n a b := by
  have hi_iff : ∀ a, 0 < A i a ↔ a ∈ followerFinset A i := fun a ↦ by
    rw [mem_followerFinset_iff]
    rcases h01 i a with h | h <;> simp [h]
  have hj_iff : ∀ b, 0 < A j b ↔ b ∈ followerFinset A j := fun b ↦ by
    rw [mem_followerFinset_iff]
    rcases h01 j b with h | h <;> simp [h]
  refine ⟨fun hcan a ha ↦ ?_, fun hstep ↦ canReplaceAt_succ_of_forall_pos fun a ha ↦ ?_⟩
  · obtain ⟨b, hjb, hrep⟩ :=
      canReplaceAt_succ_imp_of_maxRowSum_le h01 hrow hs hcan a ((hi_iff a).mpr ha)
    exact ⟨b, (hj_iff b).mp hjb, hrep⟩
  · obtain ⟨b, hjb, hrep⟩ := hstep a ((hi_iff a).mp ha)
    exact ⟨b, (hj_iff b).mpr hjb, hrep⟩

/-- **Main equivalence**: under row-essentiality and $k \ge s_A$ for a `{0, 1}`-matrix `A`,
replacement at height `n` (`CanReplaceAt A k n i j`) is equivalent to positivity in the
`n`-th relation matrix (`0 < relMatrix A n i j`). -/
theorem canReplaceAt_iff_relMatrix_pos {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {n : ℕ} {i j : D} :
    CanReplaceAt A k n i j ↔ 0 < relMatrix A n i j := by
  induction n generalizing i j with
  | zero => rw [canReplaceAt_zero, relMatrix_zero_pos_iff]
  | succ n ih =>
    rw [relMatrix_succ_pos_iff]
    refine ⟨fun hcan a ha ↦ ?_, fun hstep ↦ canReplaceAt_succ_of_forall_pos fun a ha ↦ ?_⟩
    · obtain ⟨b, hjb, hrep⟩ := canReplaceAt_succ_imp_of_maxRowSum_le h01 hrow hs hcan a ha
      exact ⟨b, hjb, ih.mp hrep⟩
    · obtain ⟨b, hjb, hpos⟩ := hstep a ha
      exact ⟨b, hjb, ih.mpr hpos⟩

/-- **Proposition (`\label{prop:sum}`, full characterization)**: under row-essentiality and
$k \ge s_A$ for a `{0, 1}`-matrix `A`, `(i, j)` is known after Round `n + 1` if and only if
$i \Rightarrow_{n+1} j$, and if and only if every `a ∈ followerFinset A i` admits `b ∈
followerFinset A j` with `0 < relMatrix A n a b`. -/
theorem relMatrix_succ_pos_iff_canReplaceAt_succ {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {n : ℕ} {i j : D} :
    (i, j) ∈ knownRelations A (n + 1) ↔ CanReplaceAt A k (n + 1) i j := by
  rw [mem_knownRelations_iff, (canReplaceAt_iff_relMatrix_pos h01 hrow hs).symm]

/-- **Theorem (`\label{thm:disc}`, discovery at or before round `n`)**: under row-essentiality
and $k \ge s_A$ for a `{0, 1}`-matrix `A`, if `i ⇒_n j` then `(i, j)` has been discovered by
Round `n` (`0 < relMatrix A n i j`). -/
theorem relMatrix_pos_of_canReplaceAt {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {n : ℕ} {i j : D} (hcan : CanReplaceAt A k n i j) :
    0 < relMatrix A n i j :=
  (canReplaceAt_iff_relMatrix_pos h01 hrow hs).mp hcan

/-- **Theorem (`\label{thm:disc}`, height equals degree)**: under row-essentiality and
$k \ge s_A$ for a `{0, 1}`-matrix `A`, `HasDegree A k n i j ↔ HasHeight A n i j` and hence height
equals degree for every discovered relation. -/
theorem hasDegree_iff_hasHeight_of_maxRowSum_le {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {n : ℕ} {i j : D} :
    HasDegree A k n i j ↔ HasHeight A n i j := by
  simp only [hasDegree_iff, hasHeight_iff, canReplaceAt_iff_relMatrix_pos h01 hrow hs]

/-- **Theorem (`\label{thm:disc}`, unique height-degree equality)**: under row-essentiality and
$k \ge s_A$ for a `{0, 1}`-matrix `A`, if `(i, j)` has degree `d` and height `h`, then `d = h`. -/
theorem hasDegree_eq_height_of_maxRowSum_le {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) {d h : ℕ} {i j : D}
    (hd : HasDegree A k d i j) (hh : HasHeight A h i j) : d = h :=
  hasDegree_unique hd ((hasDegree_iff_hasHeight_of_maxRowSum_le h01 hrow hs).mpr hh)

/-- **Theorem (`\label{thm:disc}`, $\mathcal{K}_n = \bigcup_{m \le n} \mathcal{D}_m$)**: under
row-essentiality and $k \ge s_A$ for a `{0, 1}`-matrix `A`, the set of relations discovered by
Round `n` is precisely the union of degree sets up to degree `n`. -/
theorem knownRelations_eq_biUnion_degreeSet {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) (n : ℕ) :
    knownRelations A n = ⋃ m ≤ n, degreeSet A k m := by
  classical
  ext ⟨i, j⟩
  simp only [mem_knownRelations_iff, mem_iUnion, mem_degreeSet_iff, exists_prop]
  refine ⟨fun hpos ↦ ?_, fun ⟨m, hm, hdeg⟩ ↦ ?_⟩
  · have hex : ∃ m : ℕ, 0 < relMatrix A m i j := ⟨n, hpos⟩
    let m := Nat.find hex
    have hm_pos : 0 < relMatrix A m i j := Nat.find_spec hex
    have hm_le : m ≤ n := Nat.find_le hpos
    refine ⟨m, hm_le, (hasDegree_iff_hasHeight_of_maxRowSum_le h01 hrow hs).mpr ⟨hm_pos, fun r hr ↦
      Nat.find_min hex hr⟩⟩
  · exact relMatrix_pos_of_le hm ((canReplaceAt_iff_relMatrix_pos h01 hrow hs).mp hdeg.1)

/-- **Algorithm fairness criterion**: under row-essentiality and $k \ge s_A$ for a
`{0, 1}`-matrix `A`, $A \in P(k, n)$ holds if and only if every entry of `relMatrix A n` is
positive. -/
theorem isFair_iff_forall_relMatrix_pos {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) (n : ℕ) :
    IsFair A k n ↔ ∀ i j : D, 0 < relMatrix A n i j := by
  rw [isFair_iff_forall_canReplaceAt_of_essential hrow]
  simp only [canReplaceAt_iff_relMatrix_pos h01 hrow hs]

/-- **Section 6 decision criterion**: under row-essentiality and $k \ge s_A$ for a
`{0, 1}`-matrix `A`, $A \in P(k) = \bigcup_n P(k, n)$ holds if and only if `relMatrix A
((Fintype.card D) ^ 2)` has strictly positive entries everywhere. -/
theorem isEventuallyFair_iff_forall_stabilized_pos {D : Type*} [Fintype D] [Nonempty D]
    {A : Matrix D D ℕ} (h01 : A.IsZeroOne) (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    {k : ℕ} (hs : maxRowSum A ≤ k) :
    IsEventuallyFair A k ↔ ∀ i j : D, 0 < relMatrix A ((Fintype.card D) ^ 2) i j := by
  refine ⟨fun ⟨n, hn⟩ i j ↦ ?_, fun hpos ↦
    ⟨(Fintype.card D) ^ 2, (isFair_iff_forall_relMatrix_pos h01 hrow hs _).mpr hpos⟩⟩
  have hpos_n := (isFair_iff_forall_relMatrix_pos h01 hrow hs n).mp hn i j
  rcases le_total n ((Fintype.card D) ^ 2) with hle | hge
  · exact relMatrix_pos_of_le hle hpos_n
  · rwa [relMatrix_stabilizes_card_sq A hge] at hpos_n

/-- The $3 \times 3$ matrix `[[0, 1, 1], [0, 0, 0], [0, 0, 1]]` refuting unguarded
`\label{lem:switch}` without row-essentiality. -/
def erratumSwitchMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1
    | 0, 2 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional expansion of `erratumSwitchMatrix`. -/
theorem erratumSwitchMatrix_def :
    erratumSwitchMatrix = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 1 => 1
      | 0, 2 => 1
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `erratumSwitchMatrix`. -/
@[simp, grind =]
theorem erratumSwitchMatrix_apply (i j : Fin 3) :
    erratumSwitchMatrix i j =
      match i.1, j.1 with
      | 0, 1 => 1
      | 0, 2 => 1
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- `erratumSwitchMatrix` is a `{0, 1}`-matrix with `maxRowSum erratumSwitchMatrix = 2`. -/
theorem isZeroOne_and_maxRowSum_erratumSwitchMatrix :
    erratumSwitchMatrix.IsZeroOne ∧ maxRowSum erratumSwitchMatrix = 2 := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, le_antisymm ?_ ?_⟩
  · rw [maxRowSum_le_iff]
    intro i
    rw [rowSum_apply]
    fin_cases i <;> simp [Fin.sum_univ_three]
  · calc
      2 = rowSum erratumSwitchMatrix 0 := by rw [rowSum_apply]; simp [Fin.sum_univ_three]
      _ ≤ maxRowSum erratumSwitchMatrix := rowSum_le_maxRowSum erratumSwitchMatrix 0

/-- **Erratum 4a counterexample (`\label{lem:switch}`, lines 710–713)**: `erratumSwitchMatrix` is
a `{0, 1}`-matrix with `s_A = 2 ≤ k = 2`, and `lam := fun x ↦ if x = [] then 0 else 2` is an
allowed labeling of $\Delta_2^0$, yet no full labeling of $\Delta_2^0$ exists. -/
theorem erratum_lem_switch_counterexample :
    let lam : List (Fin 2) → Fin 3 := fun x ↦ if x = [] then 0 else 2
    erratumSwitchMatrix.IsZeroOne ∧
    maxRowSum erratumSwitchMatrix ≤ 2 ∧
    IsAllowedSubtree erratumSwitchMatrix 2 2 lam ∧
    lam [] = 0 ∧
    ¬ ∃ lamStar : List (Fin 2) → Fin 3,
        IsFullLabeling erratumSwitchMatrix 2 2 lamStar ∧ lamStar [] = 0 := by
  dsimp only
  let lam : List (Fin 2) → Fin 3 := fun x ↦ if x = [] then 0 else 2
  refine ⟨isZeroOne_and_maxRowSum_erratumSwitchMatrix.1,
    isZeroOne_and_maxRowSum_erratumSwitchMatrix.2.le, ?_, rfl, ?_⟩
  · intro x _ g
    have hxne : x ++ [g] ≠ [] := by simp
    dsimp only [lam]
    rw [ite_eq_right hxne]
    split_ifs <;> simp
  · rintro ⟨lamStar, hfull, hroot⟩
    have h1 : 0 < erratumSwitchMatrix (lamStar []) 1 := by rw [hroot]; simp
    obtain ⟨g, hg⟩ := hfull.2 [] (by decide) 1 h1
    have hallow := hfull.1 [g] (by simp) 0
    rw [List.nil_append] at hg
    rw [hg] at hallow
    simp at hallow

/-- **Erratum 4b counterexample (`\label{prop:n}` (1), `\label{prop:sum}` converse, and
`\label{thm:disc}`)**: on `SymbolicDynamics.FullShift.sinkMarkovMatrix` with `k = 2 ≥ s_A = 1`,
`n = 1`, `i = false`, `j = true`, `false ⇒_2 true` holds (and has degree `2`), yet `true` has no
allowed follower and `relMatrix sinkMarkovMatrix m false true = 0` for all `m`. -/
theorem erratum_prop_n_and_thm_disc_counterexample :
    SymbolicDynamics.FullShift.sinkMarkovMatrix.IsZeroOne ∧
    maxRowSum SymbolicDynamics.FullShift.sinkMarkovMatrix ≤ 2 ∧
    CanReplaceAt SymbolicDynamics.FullShift.sinkMarkovMatrix 2 (1 + 1) false true ∧
    HasDegree SymbolicDynamics.FullShift.sinkMarkovMatrix 2 (1 + 1) false true ∧
    (¬ ∃ b : Bool, 0 < SymbolicDynamics.FullShift.sinkMarkovMatrix true b ∧
      CanReplaceAt SymbolicDynamics.FullShift.sinkMarkovMatrix 2 1 true b) ∧
    (∀ m : ℕ, relMatrix SymbolicDynamics.FullShift.sinkMarkovMatrix m false true = 0) := by
  refine ⟨SymbolicDynamics.FullShift.isZeroOne_sinkMarkovMatrix, ?_, ?_, ?_, ?_, ?_⟩
  · rw [maxRowSum_le_iff]
    intro i
    rw [rowSum_apply]
    cases i <;> simp
  · intro lam hlam hroot
    exfalso
    have h0 := hlam [] (by decide) 0
    have h1 := hlam [0] (by decide) 0
    rw [hroot] at h0
    cases hm : lam [0]
    · simp [hm] at h0
    · simp [hm] at h1
  · refine ⟨?_, fun m hm ↦ ?_⟩
    · intro lam hlam hroot
      exfalso
      have h0 := hlam [] (by decide) 0
      have h1 := hlam [0] (by decide) 0
      rw [hroot] at h0
      cases hm : lam [0]
      · simp [hm] at h0
      · simp [hm] at h1
    · have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · simp [canReplaceAt_zero]
      · intro h1
        obtain ⟨lam', hlam', hroot', _⟩ := h1
          (fun x ↦ if x = [] then false else true)
          (fun x hx _ ↦ by
            obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hx)
            simp)
          rfl
        have hpos := hlam' [] Nat.zero_lt_one 0
        rw [hroot'] at hpos
        simp at hpos
  · rintro ⟨b, hb, _⟩
    simp at hb
  · intro m
    induction m with
    | zero => exact relMatrix_zero_of_ne _ (by decide)
    | succ m _ =>
      by_cases h0 : 0 < relMatrix SymbolicDynamics.FullShift.sinkMarkovMatrix m false true
      · exact absurd h0 (by simp [*])
      · refine relMatrix_succ_apply_of_not_step (Nat.eq_zero_of_not_pos h0) ?_
        intro hstep
        obtain ⟨b, hb, _⟩ := hstep true (by simp)
        simp at hb

end Completeness

end Papers.«arxiv_2406_13033»
