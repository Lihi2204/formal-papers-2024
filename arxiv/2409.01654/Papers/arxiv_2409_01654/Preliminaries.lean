module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01654.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1 Preliminaries and Codegree Threshold Equivalence for `arXiv:2409.01654`

Formalization of the piecewise-versus-`max` threshold algebra and the foundational preliminary
propositions of Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu, *Uniquely colorable
hypergraphs* (`arXiv:2409.01654`), proved in Lean with standard Lean axioms.

## Main declarations

- `mainCodegreeThresholdVal`, `mainCodegreeThresholdVal_def`, `right_lt_left_iff`,
  `left_le_right_iff`, `mainCodegreeThresholdVal_eq_left`, `mainCodegreeThresholdVal_eq_right`,
  `mainCodegreeThresholdVal_eq_piecewise`, `mainCodegreeThresholdVal_two`
- `exists_subset_card_ge_compl`, `exists_subset_card_le_compl`, `exists_superset_subset_card_eq`,
  `card_filter_mem_eq_sum_card_fiberFinset`
- `prelim_A_preimage_card_ge`, `prelim_A_preimage_card_ge_standing`, `prelim_A_surjective`,
  `prelim_A_fiberFinset_nonempty`, `prelim_A_card_largeColors_le`
- `prelim_B_large_color`, `prelim_B_small_color`, `prelim_B_small_color_subset`,
  `prelim_B_pair_ordered`, `prelim_B_pair_ordered_max'_le_min'`, `prelim_B_smallHom_superset`
- `completePartite3_222`, `completePartite3_222_coloring`, `prelim_B_two_literal_counterexample`
- `prelim_D_card_goodColors_ge`
- `mem_iterShadow_sub_two_iff`, `prelim_C_pair_in_shadow`

## Source correspondence

- `main.tex`:
  - Lines `202–227`, `413–420`: `mainCodegreeThresholdVal` and piecewise-versus-`max` equivalence.
  - Lines `461–536`: `prelim_A_preimage_card_ge`, `prelim_A_surjective`,
    `prelim_A_card_largeColors_le`.
  - Lines `540–597`: `prelim_B_large_color`, `prelim_B_small_color`,
    `prelim_B_small_color_subset`, `prelim_B_pair_ordered`, `prelim_B_smallHom_superset`.
  - Lines `601–616`: `prelim_D_card_goodColors_ge`.
  - Lines `1921–1972`: `mem_iterShadow_sub_two_iff`,
    `prelim_C_pair_in_shadow`.

## Formalization Notes

- In `main.tex` lines `546–547` (`\label{PROP:Prelim-B}` (ii)),
  the condition `I ⊆ \overline{J_φ}` omits `i ∉ I`; when `i ∈ I`, `|J_φ ∪ I ∪ {i}| = r - 1`
  cannot equal `|φ(e)| = r`. `prelim_B_two_literal_counterexample` exhibits `K_{2,2,2}^{(3)}`
  (`completePartite3_222`) satisfying all standing and local hypotheses while failing the literal
  equality, and `prelim_B_small_color` / `prelim_B_small_color_subset` provide the repaired
  equality (with `I ⊆ (largeColors k φ)ᶜ \ {i}`) and unconditional inclusion forms.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Standing codegree threshold and piecewise-versus-`max` comparison -/

section ThresholdAlgebra

/-- The optimal positive-codegree threshold constant
$\max\left\{\frac{k - r + 1}{k + 2},\ \frac{3k - 3r + 1}{3k - 2}\right\}$. -/
noncomputable def mainCodegreeThresholdVal (k r : ℕ) : ℝ :=
  max (((k : ℝ) - r + 1) / ((k : ℝ) + 2)) ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2))

/-- Definitional unfolding of `mainCodegreeThresholdVal k r`. -/
lemma mainCodegreeThresholdVal_def (k r : ℕ) :
    mainCodegreeThresholdVal k r =
      max (((k : ℝ) - r + 1) / ((k : ℝ) + 2))
        ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2)) := by rfl

/-- The small-$k$ branch never exceeds `mainCodegreeThresholdVal k r`. -/
lemma left_le_mainCodegreeThresholdVal (k r : ℕ) :
    ((k : ℝ) - r + 1) / ((k : ℝ) + 2) ≤ mainCodegreeThresholdVal k r :=
  le_max_left _ _

/-- The large-$k$ branch never exceeds `mainCodegreeThresholdVal k r`. -/
lemma right_le_mainCodegreeThresholdVal (k r : ℕ) :
    (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) ≤ mainCodegreeThresholdVal k r :=
  le_max_right _ _

/-- Any strict lower bound above `mainCodegreeThresholdVal k r * n` exceeds the small-$k$ branch
scaled by `n`. -/
lemma left_mul_lt_of_mainCodegreeThresholdVal_mul_lt {k r n : ℕ} {d : ℝ}
    (h : mainCodegreeThresholdVal k r * (n : ℝ) < d) :
    ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (n : ℝ) < d :=
  (mul_le_mul_of_nonneg_right (left_le_mainCodegreeThresholdVal k r) (Nat.cast_nonneg n)).trans_lt
    h

/-- Any strict lower bound above `mainCodegreeThresholdVal k r * n` exceeds the large-$k$ branch
scaled by `n`. -/
lemma right_mul_lt_of_mainCodegreeThresholdVal_mul_lt {k r n : ℕ} {d : ℝ}
    (h : mainCodegreeThresholdVal k r * (n : ℝ) < d) :
    (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (n : ℝ) < d :=
  (mul_le_mul_of_nonneg_right (right_le_mainCodegreeThresholdVal k r)
    (Nat.cast_nonneg n)).trans_lt h

private lemma threshold_diff_eq {k r : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - r + 1) / ((k : ℝ) + 2) - (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) =
      (8 * (r : ℝ) - 6 * (k : ℝ) - 4) / (((k : ℝ) + 2) * (3 * (k : ℝ) - 2)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by linarith
  have hk3 : (3 * (k : ℝ) - 2) ≠ 0 := by linarith
  rw [div_sub_div _ _ hk2 hk3, div_eq_div_iff (mul_ne_zero hk2 hk3) (mul_ne_zero hk2 hk3)]
  ring

/-- For $1 \le k$, the large-$k$ branch is strictly smaller than the small-$k$ branch if and only
if $k < \frac{4r - 2}{3}$. -/
theorem right_lt_left_iff {k r : ℕ} (hk : 1 ≤ k) :
    (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) < ((k : ℝ) - r + 1) / ((k : ℝ) + 2) ↔
      (k : ℝ) < (4 * (r : ℝ) - 2) / 3 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hpos : (0 : ℝ) < ((k : ℝ) + 2) * (3 * (k : ℝ) - 2) := mul_pos (by linarith) hden
  rw [← sub_pos, threshold_diff_eq hk, div_pos_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- For $1 \le k$, the small-$k$ branch is at most the large-$k$ branch if and only if
$\frac{4r - 2}{3} \le k$. -/
theorem left_le_right_iff {k r : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - r + 1) / ((k : ℝ) + 2) ≤ (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) ↔
      (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ) := by
  rw [← not_lt, right_lt_left_iff hk, not_lt]

/-- In the small-$k$ regime ($1 \le k$ and $k < \frac{4r - 2}{3}$), `mainCodegreeThresholdVal k r`
equals $\frac{k - r + 1}{k + 2}$. -/
theorem mainCodegreeThresholdVal_eq_left {k r : ℕ} (hk : 1 ≤ k)
    (hkr : (k : ℝ) < (4 * (r : ℝ) - 2) / 3) :
    mainCodegreeThresholdVal k r = ((k : ℝ) - r + 1) / ((k : ℝ) + 2) :=
  max_eq_left ((right_lt_left_iff hk).mpr hkr).le

/-- In the large-$k$ regime ($1 \le k$ and $\frac{4r - 2}{3} \le k$), `mainCodegreeThresholdVal k r`
equals $\frac{3k - 3r + 1}{3k - 2}$. -/
theorem mainCodegreeThresholdVal_eq_right {k r : ℕ} (hk : 1 ≤ k)
    (hkr : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ)) :
    mainCodegreeThresholdVal k r = (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) :=
  max_eq_right ((left_le_right_iff hk).mpr hkr)

/-- Exact equivalence between `mainCodegreeThresholdVal k r` and the piecewise threshold function
for all $1 \le k$. -/
theorem mainCodegreeThresholdVal_eq_piecewise {k r : ℕ} (hk : 1 ≤ k) :
    mainCodegreeThresholdVal k r =
      if (k : ℝ) < (4 * (r : ℝ) - 2) / 3 then ((k : ℝ) - r + 1) / ((k : ℝ) + 2)
      else (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) := by
  split_ifs with h
  · exact mainCodegreeThresholdVal_eq_left hk h
  · exact mainCodegreeThresholdVal_eq_right hk (not_lt.mp h)

/-- For $r = 2$ and $2 \le k$, `mainCodegreeThresholdVal k 2` recovers the threshold
$\frac{3k - 5}{3k - 2}$. -/
theorem mainCodegreeThresholdVal_two {k : ℕ} (hk : 2 ≤ k) :
    mainCodegreeThresholdVal k 2 = (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [mainCodegreeThresholdVal_eq_right (by omega) (by norm_num; linarith)]
  push_cast; ring

/-- Whenever $r \le k$, `mainCodegreeThresholdVal k r` is strictly positive. -/
theorem mainCodegreeThresholdVal_pos {k r : ℕ} (hrk : r ≤ k) :
    0 < mainCodegreeThresholdVal k r := by
  have hrk' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hpos : (0 : ℝ) < ((k : ℝ) - r + 1) / ((k : ℝ) + 2) :=
    div_pos (by linarith) (by positivity)
  exact hpos.trans_le (left_le_mainCodegreeThresholdVal k r)

end ThresholdAlgebra

/-! ### 2. Subset selection, fiber decomposition, and shared codegree helpers -/

section Helpers

/-- From any finset $S$ and weight $f : \alpha \to \mathbb{N}$ with $m \le |S|$, one can choose
an $m$-element subset $T \subseteq S$ whose weights dominate all elements of $S \setminus T$. -/
theorem exists_subset_card_ge_compl {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    ∀ {m : ℕ}, m ≤ #S → ∃ T ⊆ S, #T = m ∧ ∀ a ∈ T, ∀ b ∈ S \ T, f b ≤ f a
  | 0, _ => ⟨∅, empty_subset S, card_empty, fun _ ha ↦ absurd ha (notMem_empty _)⟩
  | m + 1, hm => by
    obtain ⟨T', hT'S, hT'card, hT'dom⟩ := exists_subset_card_ge_compl S f (by omega : m ≤ #S)
    have hne : (S \ T').Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hT'S, hT'card]; omega
    obtain ⟨x, hx, hx_max⟩ := exists_max_image (S \ T') f hne
    have hxS : x ∈ S := (mem_sdiff.mp hx).1
    have hxT' : x ∉ T' := (mem_sdiff.mp hx).2
    refine ⟨insert x T', insert_subset_iff.mpr ⟨hxS, hT'S⟩,
      by rw [card_insert_of_notMem hxT', hT'card], fun a ha b hb ↦ ?_⟩
    have hb_sdiff : b ∈ S \ T' :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, fun hbT' ↦ (mem_sdiff.mp hb).2 (mem_insert_of_mem hbT')⟩
    rcases mem_insert.mp ha with rfl | haT'
    · exact hx_max b hb_sdiff
    · exact hT'dom a haT' b hb_sdiff

/-- From any finset $S$ and weight $f : \alpha \to \mathbb{N}$ with $m \le |S|$, one can choose
an $m$-element subset $T \subseteq S$ whose weights are at most those of all elements of
$S \setminus T$. -/
theorem exists_subset_card_le_compl {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    ∀ {m : ℕ}, m ≤ #S → ∃ T ⊆ S, #T = m ∧ ∀ a ∈ T, ∀ b ∈ S \ T, f a ≤ f b
  | 0, _ => ⟨∅, empty_subset S, card_empty, fun _ ha ↦ absurd ha (notMem_empty _)⟩
  | m + 1, hm => by
    obtain ⟨T', hT'S, hT'card, hT'dom⟩ := exists_subset_card_le_compl S f (by omega : m ≤ #S)
    have hne : (S \ T').Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hT'S, hT'card]; omega
    obtain ⟨x, hx, hx_min⟩ := exists_min_image (S \ T') f hne
    have hxS : x ∈ S := (mem_sdiff.mp hx).1
    have hxT' : x ∉ T' := (mem_sdiff.mp hx).2
    refine ⟨insert x T', insert_subset_iff.mpr ⟨hxS, hT'S⟩,
      by rw [card_insert_of_notMem hxT', hT'card], fun a ha b hb ↦ ?_⟩
    have hb_sdiff : b ∈ S \ T' :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, fun hbT' ↦ (mem_sdiff.mp hb).2 (mem_insert_of_mem hbT')⟩
    rcases mem_insert.mp ha with rfl | haT'
    · exact hx_min b hb_sdiff
    · exact hT'dom a haT' b hb_sdiff

/-- Any subset $A \subseteq S$ of cardinality at most $m \le |S|$ extends to an $m$-element
subset $T \subseteq S$. -/
theorem exists_superset_subset_card_eq {α : Type*} {A S : Finset α}
    (hAS : A ⊆ S) {m : ℕ} (hAm : #A ≤ m) (hmS : m ≤ #S) :
    ∃ T ⊆ S, A ⊆ T ∧ #T = m := by
  classical
  obtain ⟨B, hBS, hBcard⟩ := exists_subset_card_eq (s := S \ A) (n := m - #A)
    (by rw [card_sdiff_of_subset hAS]; omega)
  have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono_right hBS
  refine ⟨A ∪ B, union_subset hAS (hBS.trans sdiff_subset), subset_union_left, ?_⟩
  rw [card_union_of_disjoint hdisj, hBcard]; omega

/-- The preimage cardinality $|\varphi^{-1}(J)|$ decomposes as $\sum_{j \in J} |\varphi^{-1}(j)|$.
-/
theorem card_filter_mem_eq_sum_card_fiberFinset {V W : Type*} [Fintype V] [DecidableEq W]
    (φ : V → W) (J : Finset W) :
    #(univ.filter (fun v ↦ φ v ∈ J)) = ∑ j ∈ J, #(fiberFinset φ j) := by
  classical
  have hunion : univ.filter (fun v ↦ φ v ∈ J) = J.biUnion (fiberFinset φ) := by
    ext v; simp
  have hdisj : (J : Set W).PairwiseDisjoint (fiberFinset φ) := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((mem_fiberFinset_iff.mp hv₁).symm.trans (mem_fiberFinset_iff.mp hv₂))
  rw [hunion, card_biUnion hdisj]

private lemma card_pos_of_edges_nonempty {r : ℕ} {V : Type*} [Fintype V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) (hne : H.edges.Nonempty) : 0 < Fintype.card V := by
  obtain ⟨e, he⟩ := hne
  have hepos : 0 < #e := by rw [H.edge_card e he]; omega
  obtain ⟨v, _⟩ := card_pos.mp hepos
  exact Fintype.card_pos_iff.mpr ⟨v⟩

private lemma notMem_image_of_mem_neighborhood {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hφ : H.IsHom (complete r (Fin k)) φ)
    {e : Finset V} (he : e ∈ H.edges) {w z : V} (hw : w ∈ e)
    (hz : z ∈ H.neighborhood (e.erase w)) : φ z ∉ (e.erase w).image φ := by
  intro hmem; rcases mem_image.mp hmem with ⟨y, hy, hyEq⟩
  have hr1 : 1 ≤ r := by have := H.edge_card e he; have := card_pos.mpr ⟨w, hw⟩; omega
  have hz_not : z ∉ e.erase w := fun hm ↦ H.notMem_neighborhood_self hm hz
  have hze : insert z (e.erase w) ∈ H.edges :=
    (mem_neighborhood_iff_insert_edges hr1 (by rw [card_erase_of_mem hw, H.edge_card e he])).mp hz
  exact hz_not ((hφ.injOn hze (mem_insert_of_mem hy) (mem_insert_self z _) hyEq) ▸ hy)

private lemma card_image_inter_insert_erase_gt {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hφ : H.IsHom (complete r (Fin k)) φ)
    {e : Finset V} (he : e ∈ H.edges) {w z : V} (hw : w ∈ e)
    (hz : z ∈ H.neighborhood (e.erase w)) {T : Finset (Fin k)}
    (hwT : φ w ∉ T) (hzT : φ z ∈ T) :
    #(e.image φ ∩ T) < #((insert z (e.erase w)).image φ ∩ T) := by
  have hz_not_img : φ z ∉ (e.erase w).image φ :=
    notMem_image_of_mem_neighborhood hφ he hw hz
  have hleft : e.image φ ∩ T = (e.erase w).image φ ∩ T := by
    conv_lhs => rw [← insert_erase hw, image_insert]
    exact insert_inter_of_notMem hwT
  have hright : (insert z (e.erase w)).image φ ∩ T = insert (φ z) ((e.erase w).image φ ∩ T) := by
    rw [image_insert, insert_inter_of_mem hzT]
  rw [hleft, hright, card_insert_of_notMem (fun h ↦ hz_not_img (mem_inter.mp h).1)]
  omega

private lemma false_of_neighborhood_disjoint_largeColors {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {φ : V → Fin k}
    (hr : 2 ≤ r) (hrk : r ≤ k) (hne : H.edges.Nonempty)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    {e' : Finset V} (he' : e' ∈ H.shadow) {M : Finset (Fin k)} (hMr : r ≤ #M)
    (hJM : largeColors k φ ⊆ M) (havoid : ∀ w ∈ H.neighborhood e', φ w ∉ M) : False := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hpos_den : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_edges_nonempty (by omega) hne)
  have hsub : H.neighborhood e' ⊆ univ.filter (fun v ↦ φ v ∈ Mᶜ) := fun w hw ↦
    mem_filter.mpr ⟨mem_univ w, mem_compl.mpr (havoid w hw)⟩
  have hcard_nbhd : #(H.neighborhood e') ≤ ∑ j ∈ Mᶜ, #(fiberFinset φ j) :=
    (card_le_card hsub).trans_eq (card_filter_mem_eq_sum_card_fiberFinset φ Mᶜ)
  have hsmall : ∀ j ∈ Mᶜ, (#(fiberFinset φ j) : ℝ) ≤
      3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by
    intro j hj
    have hj_not : j ∉ largeColors k φ := fun hjJ ↦ mem_compl.mp hj (hJM hjJ)
    rw [mem_largeColors_iff, isLargeSet_iff] at hj_not
    exact (not_le.mp hj_not).le
  have hcompl_le : (#(Mᶜ) : ℝ) ≤ (k : ℝ) - r := by
    have hMc : #(Mᶜ) = k - #M := by rw [card_compl, Fintype.card_fin]
    have hkM : #M ≤ k := (card_le_univ M).trans_eq (Fintype.card_fin k)
    rw [hMc, Nat.cast_sub hkM]
    have hMr' : (r : ℝ) ≤ (#M : ℝ) := by exact_mod_cast hMr
    linarith
  have hmin : (H.minPosCodegree : ℝ) ≤ (3 * (k : ℝ) - 3 * r) / (3 * (k : ℝ) - 2) *
      (Fintype.card V : ℝ) := by
    calc (H.minPosCodegree : ℝ)
        ≤ (#(H.neighborhood e') : ℝ) := by
          exact_mod_cast minPosCodegree_le_card_neighborhood (by omega) he'
      _ ≤ ∑ j ∈ Mᶜ, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hcard_nbhd
      _ ≤ ∑ _j ∈ Mᶜ, (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := sum_le_sum hsmall
      _ = (#(Mᶜ) : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) - r) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_right hcompl_le (div_nonneg (by positivity) hpos_den.le)
      _ = (3 * (k : ℝ) - 3 * r) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by ring
  have hstrict : (3 * (k : ℝ) - 3 * r) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hpos_den) hn_pos
  linarith

private lemma card_union_insert_erase_ge {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hφ : H.IsHom (complete r (Fin k)) φ)
    {e : Finset V} (he : e ∈ H.edges) {w : V} (hw : w ∈ e) {A : Finset (Fin k)}
    {d : Fin k} (hdA : d ∈ A) (hd_not : d ∉ (e.erase w).image φ) :
    r ≤ #(A ∪ (e.erase w).image φ) := by
  have hcard_e' : #((e.erase w).image φ) = r - 1 := by
    rw [card_image_of_injOn ((hφ.injOn he).mono (erase_subset w e)), card_erase_of_mem hw,
      H.edge_card e he]
  have hssub : (e.erase w).image φ ⊂ A ∪ (e.erase w).image φ := _root_.ssubset_iff_subset_ne.mpr
    ⟨subset_union_right, fun hEq ↦ hd_not (hEq ▸ mem_union_left _ hdA)⟩
  have hlt := card_lt_card hssub
  rw [hcard_e'] at hlt; omega

end Helpers

/-! ### 3. Proposition 2.1 (`PROP:Prelim-A`): preimage bounds, surjectivity, and large-color count
-/

section PropPrelimA

private lemma prelim_A_preimage_exact_card {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hne : H.edges.Nonempty) (hφ : H.IsHom (complete r (Fin k)) φ) {J : Finset (Fin k)}
    (hJ : #J = k - r + 1) :
    H.minPosCodegree ≤ #(univ.filter (fun v ↦ φ v ∈ J)) := by
  obtain ⟨e, he, he_max⟩ := exists_max_image H.edges (fun f ↦ #(f.image φ ∩ Jᶜ)) hne
  have hcard_img : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hcard_Jc : #(Jᶜ) = r - 1 := by rw [card_compl, Fintype.card_fin, hJ]; omega
  have hnot_sub : ¬ (e.image φ ⊆ Jᶜ) := fun hsub ↦ by
    have hle := card_le_card hsub; rw [hcard_img, hcard_Jc] at hle; omega
  obtain ⟨c, hc_img, hc_not_Jc⟩ := not_subset.mp hnot_sub
  obtain ⟨v, hv_e, rfl⟩ := mem_image.mp hc_img
  have he'_sh : e.erase v ∈ H.shadow := UniformHypergraph.erase_mem_shadow he hv_e
  have hnbhd_sub : H.neighborhood (e.erase v) ⊆ univ.filter (fun u ↦ φ u ∈ J) := by
    intro w hw; refine mem_filter.mpr ⟨mem_univ w, ?_⟩
    by_contra hw_not_J
    have hgt := card_image_inter_insert_erase_gt hφ he hv_e hw hc_not_Jc (mem_compl.mpr hw_not_J)
    exact (not_le.mpr hgt) (he_max _ ((mem_neighborhood_iff_insert_edges (by omega)
      (by rw [card_erase_of_mem hv_e, H.edge_card e he])).mp hw))
  exact (minPosCodegree_le_card_neighborhood (by omega) he'_sh).trans (card_le_card hnbhd_sub)

/-- Integer averaging preimage lower bound: for any color set $J \subseteq [k]$ of size at least
$k - r + 1$, $|J| \cdot \delta_{r-1}^+(\mathcal{H}) \le (k - r + 1) \cdot |\varphi^{-1}(J)|$. -/
theorem prelim_A_preimage_card_ge_nat {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hne : H.edges.Nonempty) (hφ : H.IsHom (complete r (Fin k)) φ) {J : Finset (Fin k)}
    (hJ : k - r + 1 ≤ #J) :
    #J * H.minPosCodegree ≤ (k - r + 1) * #(univ.filter (fun v ↦ φ v ∈ J)) := by
  set m : ℕ := k - r + 1
  have hm1 : 1 ≤ m := by omega
  have hchoose_pos : 0 < (#J).choose m := Nat.choose_pos hJ
  have hsum_ge : (#J).choose m * H.minPosCodegree ≤
      ∑ T ∈ J.powersetCard m, #(univ.filter (fun v ↦ φ v ∈ T)) := by
    calc (#J).choose m * H.minPosCodegree
        = ∑ _T ∈ J.powersetCard m, H.minPosCodegree := by
          rw [sum_const, card_powersetCard, smul_eq_mul]
      _ ≤ ∑ T ∈ J.powersetCard m, #(univ.filter (fun v ↦ φ v ∈ T)) := sum_le_sum fun T hT ↦
          prelim_A_preimage_exact_card hr hrk hne hφ (mem_powersetCard.mp hT).2
  have hdouble : (∑ T ∈ J.powersetCard m, #(univ.filter (fun v ↦ φ v ∈ T))) =
      (#J - 1).choose (m - 1) * #(univ.filter (fun v ↦ φ v ∈ J)) := by
    have hsplit : ∀ T ∈ J.powersetCard m, #(univ.filter (fun v ↦ φ v ∈ T)) =
          ∑ j ∈ J, if j ∈ T then #(fiberFinset φ j) else 0 := fun T hT ↦ by
      rw [card_filter_mem_eq_sum_card_fiberFinset]
      exact ((sum_ite_mem J T (fun j ↦ #(fiberFinset φ j))).trans
        (by rw [inter_eq_right.mpr (mem_powersetCard.mp hT).1])).symm
    rw [sum_congr rfl hsplit, sum_comm, card_filter_mem_eq_sum_card_fiberFinset]
    have hcount : ∀ j ∈ J,
        (∑ T ∈ J.powersetCard m, if j ∈ T then #(fiberFinset φ j) else 0) =
          (#J - 1).choose (m - 1) * #(fiberFinset φ j) := by
      intro j hj; rw [← sum_filter, sum_const, smul_eq_mul]; congr 1
      have hbij : #((J.powersetCard m).filter (j ∈ ·)) = #((J.erase j).powersetCard (m - 1)) := by
        refine card_bij (fun T _ ↦ T.erase j) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
          (fun U hU ↦ ?_)
        · obtain ⟨hTJ, hjT⟩ := mem_filter.mp hT
          obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hTJ
          exact mem_powersetCard.mpr ⟨erase_subset_erase j hTsub,
            by rw [card_erase_of_mem hjT, hTcard]⟩
        · rw [← insert_erase (mem_filter.mp hT₁).2, ← insert_erase (mem_filter.mp hT₂).2, hEq]
        · obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hU
          have hjU : j ∉ U := fun hj_mem ↦ notMem_erase j J (hUsub hj_mem)
          refine ⟨insert j U, mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨hj, hUsub.trans (erase_subset _ _)⟩,
              by rw [card_insert_of_notMem hjU, hUcard]; omega⟩,
            mem_insert_self j U⟩, erase_insert hjU⟩
      rw [hbij, card_powersetCard, card_erase_of_mem hj]
    rw [sum_congr rfl hcount, ← mul_sum]
  have hmul : (#J).choose m * (#J * H.minPosCodegree) ≤
      (#J).choose m * (m * #(univ.filter (fun v ↦ φ v ∈ J))) := by
    have hbinom : #J * (#J - 1).choose (m - 1) = (#J).choose m * m := by
      have h := Nat.add_one_mul_choose_eq (#J - 1) (m - 1)
      rwa [show #J - 1 + 1 = #J by omega, show m - 1 + 1 = m by omega] at h
    calc (#J).choose m * (#J * H.minPosCodegree)
        = #J * ((#J).choose m * H.minPosCodegree) := by ring
      _ ≤ #J * ((#J - 1).choose (m - 1) * #(univ.filter (fun v ↦ φ v ∈ J))) :=
          Nat.mul_le_mul_left #J (hsum_ge.trans_eq hdouble)
      _ = (#J * (#J - 1).choose (m - 1)) * #(univ.filter (fun v ↦ φ v ∈ J)) := by ring
      _ = (#J).choose m * (m * #(univ.filter (fun v ↦ φ v ∈ J))) := by rw [hbinom]; ring
  exact Nat.le_of_mul_le_mul_left hmul hchoose_pos

/-- Averaging preimage lower bound at natural generality: for every $J \subseteq [k]$ with
$|J| \ge k - r + 1$, $\frac{|J|}{k - r + 1} \delta_{r-1}^+(\mathcal{H}) \le
\sum_{j \in J} |\varphi^{-1}(j)|$. -/
theorem prelim_A_preimage_card_ge {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hne : H.edges.Nonempty) (hφ : H.IsHom (complete r (Fin k)) φ) {J : Finset (Fin k)}
    (hJ : k - r + 1 ≤ #J) :
    ((#J : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (H.minPosCodegree : ℝ) ≤
      (∑ j ∈ J, #(fiberFinset φ j) : ℝ) := by
  have hnat : #J * H.minPosCodegree ≤ (k - r + 1) * ∑ j ∈ J, #(fiberFinset φ j) := by
    rw [← card_filter_mem_eq_sum_card_fiberFinset]
    exact prelim_A_preimage_card_ge_nat hr hrk hne hφ hJ
  have hreal : (#J : ℝ) * (H.minPosCodegree : ℝ) ≤
      ((k - r + 1 : ℕ) : ℝ) * ((∑ j ∈ J, #(fiberFinset φ j) : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sum] at hreal
  have hden : (0 : ℝ) < ((k - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith

/-- Averaging preimage lower bound expressed on the filtered vertex set $|\varphi^{-1}(J)|$. -/
theorem prelim_A_preimage_filter_card_ge {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hne : H.edges.Nonempty) (hφ : H.IsHom (complete r (Fin k)) φ) {J : Finset (Fin k)}
    (hJ : k - r + 1 ≤ #J) :
    ((#J : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (H.minPosCodegree : ℝ) ≤
      (#(univ.filter (fun v ↦ φ v ∈ J)) : ℝ) := by
  have h := prelim_A_preimage_card_ge hr hrk hne hφ hJ
  rw [← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset] at h
  exact h

/-- Standing-assumption specialization of the averaging preimage lower bound. -/
theorem prelim_A_preimage_card_ge_standing {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hφ : H.IsHom (complete r (Fin k)) φ) {J : Finset (Fin k)} (hJ : k - r + 1 ≤ #J) :
    ((#J : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (H.minPosCodegree : ℝ) ≤
      (∑ j ∈ J, #(fiberFinset φ j) : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact prelim_A_preimage_card_ge hr hrk hno.edges_nonempty hφ hJ

/-- Surjectivity of homomorphisms into $K_k^r$ under the large-$k$ codegree bound alone. -/
theorem prelim_A_surjective_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hne : H.edges.Nonempty)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) : Function.Surjective φ := by
  by_cases hkr : k = r
  · obtain ⟨e, he⟩ := hne
    have hcard : #(e.image φ) = k := by rw [mem_edges_complete.mp (hφ.image_mem he), hkr]
    have himg : e.image φ = univ := eq_univ_of_card (e.image φ) (by rw [hcard, Fintype.card_fin])
    intro c; obtain ⟨v, _, hv⟩ := mem_image.mp (himg ▸ mem_univ c); exact ⟨v, hv⟩
  · have hr1 : r + 1 ≤ k := by omega
    by_contra hnsurj
    obtain ⟨c₀, hc₀⟩ := not_forall.mp hnsurj
    have hsub_card : Fintype.card {c : Fin k // c ≠ c₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let σ : {c : Fin k // c ≠ c₀} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hsub_card
    let ψ : V → Fin (k - 1) := fun v ↦ σ ⟨φ v, fun hEq ↦ hc₀ ⟨v, hEq⟩⟩
    have hψ : H.IsHom (complete r (Fin (k - 1))) ψ := by
      rw [isHom_complete_right_iff]; intro e he u hu w hw hEq
      exact hφ.injOn he hu hw (Subtype.ext_iff.mp (σ.injective hEq))
    have hpre := prelim_A_preimage_card_ge_nat (k := k - 1) hr (by omega) hne hψ
      (J := univ) (by rw [card_univ, Fintype.card_fin]; omega)
    rw [card_univ, Fintype.card_fin,
      show (univ.filter (fun v ↦ ψ v ∈ (univ : Finset (Fin (k - 1))))).card = Fintype.card V by
        rw [filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]] at hpre
    have hnat_real : ((k - 1 : ℕ) : ℝ) * (H.minPosCodegree : ℝ) ≤
        ((k - 1 - r + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hpre
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
    have hcast_km1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcast_kr : ((k - 1 - r + 1 : ℕ) : ℝ) = (k : ℝ) - r := by
      rw [show k - 1 - r + 1 = k - r by omega, Nat.cast_sub hrk]
    rw [hcast_km1, hcast_kr] at hnat_real
    have hmul_deg : (3 * (k : ℝ) - 3 * r + 1) * (Fintype.card V : ℝ) <
        (3 * (k : ℝ) - 2) * (H.minPosCodegree : ℝ) := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hden_pos, mul_comm (H.minPosCodegree : ℝ)] at hdeg
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrk' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have h1 : ((k : ℝ) - 1) * ((3 * (k : ℝ) - 3 * r + 1) * (Fintype.card V : ℝ)) <
        ((k : ℝ) - 1) * ((3 * (k : ℝ) - 2) * (H.minPosCodegree : ℝ)) :=
      mul_lt_mul_of_pos_left hmul_deg hkm1_pos
    have h2 : (3 * (k : ℝ) - 2) * (((k : ℝ) - 1) * (H.minPosCodegree : ℝ)) ≤
        (3 * (k : ℝ) - 2) * (((k : ℝ) - r) * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left hnat_real hden_pos.le
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Under the standing assumptions, every homomorphism $\varphi \in \mathrm{Hom}(\mathcal{H},
K_k^r)$ is surjective. -/
theorem prelim_A_surjective {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) : Function.Surjective φ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact prelim_A_surjective_of_lt hr hrk hno.edges_nonempty
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ

/-- Under the standing assumptions, every color class $\varphi^{-1}(i)$ is nonempty. -/
theorem prelim_A_fiberFinset_nonempty {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (i : Fin k) : (fiberFinset φ i).Nonempty :=
  let ⟨v, hv⟩ := prelim_A_surjective hr hrk hkV hno hdeg hφ i
  ⟨v, mem_fiberFinset_iff.mpr hv⟩

/-- At most $r - 2$ color classes are large under the large-$k$ codegree bound alone. -/
theorem prelim_A_card_largeColors_le_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hne : H.edges.Nonempty)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) : #(largeColors k φ) ≤ r - 2 := by
  by_contra hgt
  have hJ_ge : r - 1 ≤ #(largeColors k φ) := by omega
  obtain ⟨e, he, he_max⟩ := exists_max_image H.edges (fun f ↦ #(f.image φ ∩ largeColors k φ)) hne
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  by_cases hcase : r - 1 ≤ #(e.image φ ∩ largeColors k φ)
  · have hex_v : ∃ v ∈ e, (e.erase v).image φ ⊆ largeColors k φ := by
      by_cases hfull : e.image φ ⊆ largeColors k φ
      · obtain ⟨v, hv⟩ := card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e)
        exact ⟨v, hv, (image_subset_image (erase_subset v e)).trans hfull⟩
      · have hle_inter : #(e.image φ ∩ largeColors k φ) ≤ r - 1 := by
          by_contra hlt
          exact hfull (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
            (by rw [himg_card]; omega)))
        have hsdiff_card : #(e.image φ \ largeColors k φ) = 1 := by
          have := card_sdiff_add_card_inter (e.image φ) (largeColors k φ)
          rw [himg_card] at this; omega
        obtain ⟨c, hc_eq⟩ := card_eq_one.mp hsdiff_card
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).1
        refine ⟨v, hv, fun d hd ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
        have hu_er := mem_erase.mp hu
        by_contra hu_not_J
        have hmem : φ u ∈ ({φ v} : Finset (Fin k)) :=
          hc_eq ▸ mem_sdiff.mpr ⟨mem_image_of_mem φ hu_er.2, hu_not_J⟩
        exact hu_er.1 (hφ.injOn he hu_er.2 hv (mem_singleton.mp hmem))
    obtain ⟨v, hv, hsub_J⟩ := hex_v
    let e' := e.erase v
    have he'_sh : e' ∈ H.shadow := UniformHypergraph.erase_mem_shadow he hv
    have he'_img_card : #(e'.image φ) = r - 1 := by
      rw [card_image_of_injOn ((hφ.injOn he).mono (erase_subset v e)), card_erase_of_mem hv,
        H.edge_card e he]
    have hsub_compl : H.neighborhood e' ⊆ univ.filter (fun u ↦ φ u ∈ (e'.image φ)ᶜ) :=
      fun w hw ↦ mem_filter.mpr ⟨mem_univ w,
        mem_compl.mpr (notMem_image_of_mem_neighborhood hφ he hv hw)⟩
    have hdisj : Disjoint (univ.filter (fun u ↦ φ u ∈ (e'.image φ)ᶜ))
        (univ.filter (fun u ↦ φ u ∈ e'.image φ)) := by
      rw [Finset.disjoint_left]; intro u hu₁ hu₂
      exact (mem_compl.mp (mem_filter.mp hu₁).2) (mem_filter.mp hu₂).2
    have hunion_le : #(univ.filter (fun u ↦ φ u ∈ (e'.image φ)ᶜ)) +
        ∑ j ∈ e'.image φ, #(fiberFinset φ j) ≤ Fintype.card V := by
      rw [← card_filter_mem_eq_sum_card_fiberFinset, ← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq card_univ
    have hcard_disj : #(H.neighborhood e') ≤
        Fintype.card V - ∑ j ∈ e'.image φ, #(fiberFinset φ j) :=
      (card_le_card hsub_compl).trans (Nat.le_sub_of_add_le hunion_le)
    have hsum_large : (r - 1 : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) ≤
        (∑ j ∈ e'.image φ, (#(fiberFinset φ j) : ℝ)) := by
      calc (r - 1 : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2))
          = ∑ _j ∈ e'.image φ, (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
            rw [sum_const, nsmul_eq_mul, he'_img_card, Nat.cast_sub (by omega)]; norm_num
        _ ≤ ∑ j ∈ e'.image φ, (#(fiberFinset φ j) : ℝ) := sum_le_sum fun j hj ↦
            isLargeSet_iff.mp (mem_largeColors_iff.mp (hsub_J hj))
    have hle_tot : ∑ j ∈ e'.image φ, #(fiberFinset φ j) ≤ Fintype.card V := by
      rw [← card_filter_mem_eq_sum_card_fiberFinset]; exact (card_le_univ _).trans_eq card_univ
    have hreal_nbhd : (#(H.neighborhood e') : ℝ) ≤
        (Fintype.card V : ℝ) - (∑ j ∈ e'.image φ, (#(fiberFinset φ j) : ℝ)) := by
      have h1 : (#(H.neighborhood e') : ℝ) ≤
          ((Fintype.card V - ∑ j ∈ e'.image φ, #(fiberFinset φ j) : ℕ) : ℝ) := by
        exact_mod_cast hcard_disj
      rwa [Nat.cast_sub hle_tot, Nat.cast_sum] at h1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hden : (3 * (k : ℝ) - 2) ≠ 0 := by linarith
    have hmin_le : (H.minPosCodegree : ℝ) ≤
        (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
      calc (H.minPosCodegree : ℝ)
          ≤ (#(H.neighborhood e') : ℝ) := by
            exact_mod_cast minPosCodegree_le_card_neighborhood (by omega) he'_sh
        _ ≤ (Fintype.card V : ℝ) - (∑ j ∈ e'.image φ, (#(fiberFinset φ j) : ℝ)) := hreal_nbhd
        _ ≤ (Fintype.card V : ℝ) -
              ((r : ℝ) - 1) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by linarith
        _ = (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
            field_simp [hden]; ring
    linarith
  · have hlt_r1 : #(e.image φ ∩ largeColors k φ) ≤ r - 2 := by omega
    have hnot_sub_J : ¬ (e.image φ ⊆ largeColors k φ) := fun hsub ↦ by
      have hle := card_le_card (subset_inter Subset.rfl hsub)
      rw [himg_card] at hle; omega
    obtain ⟨c, hc_img, hc_not_J⟩ := not_subset.mp hnot_sub_J
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc_img
    have hJ_not_sub : ¬ (largeColors k φ ⊆ (e.erase v).image φ) := fun hsub ↦ by
      have hle := card_le_card (subset_inter (hsub.trans (image_subset_image (erase_subset v e)))
        Subset.rfl)
      omega
    obtain ⟨d, hdJ, hd_not⟩ := not_subset.mp hJ_not_sub
    have hMr := card_union_insert_erase_ge hφ he hv hdJ hd_not
    refine false_of_neighborhood_disjoint_largeColors hr hrk hne hdeg
      (UniformHypergraph.erase_mem_shadow he hv) hMr subset_union_left fun w hw hwM ↦ ?_
    rcases mem_union.mp hwM with hwJ | hw_img
    · exact (not_le.mpr (card_image_inter_insert_erase_gt hφ he hv hw hc_not_J hwJ))
        (he_max _ ((mem_neighborhood_iff_insert_edges (by omega)
          (by rw [card_erase_of_mem hv, H.edge_card e he])).mp hw))
    · exact notMem_image_of_mem_neighborhood hφ he hv hw hw_img

/-- Under the standing assumptions, at most $r - 2$ color classes are large. -/
theorem prelim_A_card_largeColors_le {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) : #(largeColors k φ) ≤ r - 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact prelim_A_card_largeColors_le_of_lt hr hrk hno.edges_nonempty
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ

end PropPrelimA

/-! ### 4. Unified color-realization lemma and Proposition 2.2 (`PROP:Prelim-B`) -/

section PropPrelimB

private lemma exists_edge_superset_containing_largeColors_of_lt {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {φ : V → Fin k}
    (hr : 2 ≤ r) (hrk : r ≤ k)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {A : Finset V} (hA_card : #A ≤ 2)
    (he₀ : ∃ e₀ ∈ H.edges, A ⊆ e₀) :
    ∃ e ∈ H.edges, A ⊆ e ∧ largeColors k φ ⊆ e.image φ := by
  obtain ⟨e₀, he₀H, hAe₀⟩ := he₀
  have hne : H.edges.Nonempty := ⟨e₀, he₀H⟩
  have hJ_card : #(largeColors k φ) ≤ r - 2 :=
    prelim_A_card_largeColors_le_of_lt hr hrk hne hdeg hφ
  let E₁ : Finset (Finset V) := H.edges.filter (fun e ↦ A ⊆ e)
  have hE₁_ne : E₁.Nonempty := ⟨e₀, mem_filter.mpr ⟨he₀H, hAe₀⟩⟩
  obtain ⟨e, heE₁, he_max⟩ := exists_max_image E₁
    (fun f ↦ #(f.image φ ∩ largeColors k φ)) hE₁_ne
  obtain ⟨he, hAe⟩ := mem_filter.mp heE₁
  refine ⟨e, he, hAe, ?_⟩
  by_contra hnot_sub
  have hlt_J : #(e.image φ ∩ largeColors k φ) < #(largeColors k φ) :=
    card_lt_card (_root_.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun hEq ↦ hnot_sub (hEq ▸
      inter_subset_left)⟩)
  have hnot_sub_sdiff : ¬ ((e \ A).image φ ⊆ largeColors k φ) := fun hsub ↦ by
    have hcard_sdiff : #((e \ A).image φ) = r - #A := by
      rw [card_image_of_injOn ((hφ.injOn he).mono sdiff_subset), card_sdiff_of_subset hAe,
        H.edge_card e he]
    have hle1 : #((e \ A).image φ) ≤ #(e.image φ ∩ largeColors k φ) :=
      card_le_card (subset_inter (image_subset_image sdiff_subset) hsub)
    omega
  obtain ⟨c, hc_img, hc_not_J⟩ := not_subset.mp hnot_sub_sdiff
  obtain ⟨w, hw_sdiff, rfl⟩ := mem_image.mp hc_img
  obtain ⟨hw_e, hw_not_A⟩ := mem_sdiff.mp hw_sdiff
  have hAe' : A ⊆ e.erase w := fun x hx ↦ mem_erase.mpr ⟨fun hxw ↦ hw_not_A (hxw ▸ hx), hAe hx⟩
  obtain ⟨d, hdJ, hd_not⟩ := not_subset.mp hnot_sub
  have hMr := card_union_insert_erase_ge hφ he hw_e hdJ fun hd_er ↦
    hd_not (image_subset_image (erase_subset w e) hd_er)
  refine false_of_neighborhood_disjoint_largeColors hr hrk hne hdeg
    (UniformHypergraph.erase_mem_shadow he hw_e) hMr subset_union_left fun z hz hzM ↦ ?_
  rcases mem_union.mp hzM with hzJ | hz_img
  · have hzE₁ : insert z (e.erase w) ∈ E₁ := mem_filter.mpr
      ⟨(mem_neighborhood_iff_insert_edges (by omega)
        (by rw [card_erase_of_mem hw_e, H.edge_card e he])).mp hz, hAe'.trans (subset_insert z _)⟩
    exact (not_le.mpr (card_image_inter_insert_erase_gt hφ he hw_e hz hc_not_J hzJ))
      (he_max _ hzE₁)
  · exact notMem_image_of_mem_neighborhood hφ he hw_e hz hz_img

private lemma exists_edge_superset_image_eq_of_lt {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {φ : V → Fin k}
    (hr : 2 ≤ r) (hrk : r ≤ k)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {A : Finset V} (hA_card : #A ≤ 2)
    (he₀ : ∃ e₀ ∈ H.edges, A ⊆ e₀) {T : Finset (Fin k)} (hTr : #T = r)
    (hJT : largeColors k φ ⊆ T) (hAT : A.image φ ⊆ T) :
    ∃ e ∈ H.edges, A ⊆ e ∧ e.image φ = T := by
  obtain ⟨e₀, he₀H, hAe₀⟩ := he₀
  have hne : H.edges.Nonempty := ⟨e₀, he₀H⟩
  let S : Finset (Finset V) := H.edges.filter (fun e ↦ A ⊆ e ∧ largeColors k φ ⊆ e.image φ)
  have hSne : S.Nonempty := by
    obtain ⟨e₁, he₁, hAe₁, hJe₁⟩ := exists_edge_superset_containing_largeColors_of_lt hr hrk hdeg hφ
      hA_card ⟨e₀, he₀H, hAe₀⟩
    exact ⟨e₁, mem_filter.mpr ⟨he₁, hAe₁, hJe₁⟩⟩
  obtain ⟨e, heS, he_max⟩ := exists_max_image S (fun f ↦ #(f.image φ ∩ T)) hSne
  obtain ⟨he, hAe, hJe⟩ := mem_filter.mp heS
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  refine ⟨e, he, hAe, ?_⟩
  suffices hsub : T ⊆ e.image φ from (eq_of_subset_of_card_le hsub (by rw [himg_card, hTr])).symm
  by_contra hnot_sub
  have hinter_lt : #(e.image φ ∩ T) < r := by
    have hssub : e.image φ ∩ T ⊂ T := _root_.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_right, fun hEq ↦ hnot_sub (hEq ▸ inter_subset_left)⟩
    exact (card_lt_card hssub).trans_eq hTr
  have hnot_img_sub : ¬ (e.image φ ⊆ T) := fun hsub ↦ by
    have hle := card_le_card (subset_inter Subset.rfl hsub)
    rw [himg_card] at hle; omega
  obtain ⟨c, hc_img, hc_not_T⟩ := not_subset.mp hnot_img_sub
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hc_img
  have hw_not_A : w ∉ A := fun hwA ↦ hc_not_T (hAT (mem_image_of_mem φ hwA))
  have hw_not_J : φ w ∉ largeColors k φ := fun hwJ ↦ hc_not_T (hJT hwJ)
  let e' := e.erase w
  have hAe' : A ⊆ e' := fun x hx ↦ mem_erase.mpr ⟨fun hxw ↦ hw_not_A (hxw ▸ hx), hAe hx⟩
  have hJe' : largeColors k φ ⊆ e'.image φ := by
    intro d hd; obtain ⟨y, hy, rfl⟩ := mem_image.mp (hJe hd)
    exact mem_image_of_mem φ (mem_erase.mpr ⟨fun hyw ↦ hw_not_J (hyw ▸ hd), hy⟩)
  obtain ⟨d, hdT, hd_not⟩ := not_subset.mp hnot_sub
  have hMr := card_union_insert_erase_ge hφ he hw hdT fun hd_er ↦
    hd_not (image_subset_image (erase_subset w e) hd_er)
  refine false_of_neighborhood_disjoint_largeColors hr hrk hne hdeg
    (UniformHypergraph.erase_mem_shadow he hw) hMr (hJT.trans subset_union_left) fun z hz hzM ↦ ?_
  rcases mem_union.mp hzM with hzT | hz_img
  · have hzS : insert z e' ∈ S := mem_filter.mpr
      ⟨(mem_neighborhood_iff_insert_edges (by omega)
        (by rw [card_erase_of_mem hw, H.edge_card e he])).mp hz,
      hAe'.trans (subset_insert z e'), hJe'.trans (image_subset_image (subset_insert z e'))⟩
    exact (not_le.mpr (card_image_inter_insert_erase_gt hφ he hw hz hc_not_T hzT))
      (he_max _ hzS)
  · exact notMem_image_of_mem_neighborhood hφ he hw hz hz_img

/-- Unified color-target realization under the large-$k$ codegree bound: any $r$-set
$T \subseteq [k]$ containing `largeColors k φ` and $\varphi(v)$ is realized as $\varphi(e)$ for
some edge $e \in \mathcal{H}$ containing $v$. -/
theorem prelim_B_eq_target_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {v : V} {T : Finset (Fin k)}
    (hTr : #T = r) (hJT : largeColors k φ ⊆ T) (hvT : φ v ∈ T) :
    ∃ e ∈ H.edges, v ∈ e ∧ e.image φ = T := by
  obtain ⟨e₀, he₀, hv₀⟩ := (hasNoIsolatedVertices_iff_exists_mem_edges.mp hno) v
  obtain ⟨e, he, hsub, himg⟩ := exists_edge_superset_image_eq_of_lt hr hrk hdeg hφ
    (A := {v}) (by rw [card_singleton]; omega) ⟨e₀, he₀, singleton_subset_iff.mpr hv₀⟩
    hTr hJT (by simpa [singleton_subset_iff] using hvT)
  exact ⟨e, he, singleton_subset_iff.mp hsub, himg⟩

/-- Unified color-target realization under the standing assumptions. -/
theorem prelim_B_eq_target {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {v : V} {T : Finset (Fin k)}
    (hTr : #T = r) (hJT : largeColors k φ ⊆ T) (hvT : φ v ∈ T) :
    ∃ e ∈ H.edges, v ∈ e ∧ e.image φ = T :=
  prelim_B_eq_target_of_lt hr hrk hno (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ
    hTr hJT hvT

/-- Large-color realization: if $i \in J_\varphi$, $v \in \varphi^{-1}(i)$, and $I \subseteq
\overline{J_\varphi}$ has size $r - |J_\varphi|$, there exists $e \in \mathcal{H}$ with
$v \in e$ and $\varphi(e) = J_\varphi \cup I$. -/
theorem prelim_B_large_color {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} (hi : i ∈ largeColors k φ)
    {v : V} (hv : v ∈ fiberFinset φ i) {I : Finset (Fin k)}
    (hIsub : I ⊆ (largeColors k φ)ᶜ) (hIcard : #I = r - #(largeColors k φ)) :
    ∃ e ∈ H.edges, v ∈ e ∧ e.image φ = largeColors k φ ∪ I := by
  have hJ : #(largeColors k φ) ≤ r - 2 :=
    prelim_A_card_largeColors_le hr hrk hkV hno hdeg hφ
  have hdisj : Disjoint (largeColors k φ) I :=
    Finset.disjoint_left.mpr fun x hx hxI ↦ (mem_compl.mp (hIsub hxI)) hx
  have hcard : #(largeColors k φ ∪ I) = r := by
    rw [card_union_of_disjoint hdisj, hIcard]; omega
  exact prelim_B_eq_target hr hrk hno hdeg hφ hcard subset_union_left
    (mem_union_left I ((mem_fiberFinset_iff.mp hv).symm ▸ hi))

/-- Small-color realization (repaired with $i \notin I$): if $i \in \overline{J_\varphi}$,
$v \in \varphi^{-1}(i)$, and $I \subseteq \overline{J_\varphi} \setminus \{i\}$ has size
$r - 1 - |J_\varphi|$, there exists $e \in \mathcal{H}$ with $v \in e$ and
$\varphi(e) = J_\varphi \cup I \cup \{i\}$. -/
theorem prelim_B_small_color {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} (hi : i ∉ largeColors k φ)
    {v : V} (hv : v ∈ fiberFinset φ i) {I : Finset (Fin k)}
    (hIsub : I ⊆ (largeColors k φ)ᶜ \ {i}) (hIcard : #I = r - 1 - #(largeColors k φ)) :
    ∃ e ∈ H.edges, v ∈ e ∧ e.image φ = largeColors k φ ∪ I ∪ {i} := by
  have hJ : #(largeColors k φ) ≤ r - 2 :=
    prelim_A_card_largeColors_le hr hrk hkV hno hdeg hφ
  have hiI : i ∉ I := fun hi_mem ↦ (mem_sdiff.mp (hIsub hi_mem)).2 (mem_singleton_self i)
  have hdisj : Disjoint (largeColors k φ) I := Finset.disjoint_left.mpr fun x hx hxI ↦
    (mem_compl.mp (mem_sdiff.mp (hIsub hxI)).1) hx
  have hi_not_union : i ∉ largeColors k φ ∪ I := fun hmem ↦ (mem_union.mp hmem).elim hi hiI
  have hcard : #(largeColors k φ ∪ I ∪ {i}) = r := by
    rw [union_singleton, card_insert_of_notMem hi_not_union, card_union_of_disjoint hdisj, hIcard]
    omega
  exact prelim_B_eq_target hr hrk hno hdeg hφ hcard
    (subset_union_left.trans subset_union_left)
    (mem_union_right _ (mem_singleton.mpr (mem_fiberFinset_iff.mp hv)))

/-- Unconditional inclusion form of the small-color realization: for any
$I \subseteq \overline{J_\varphi}$ of size $r - 1 - |J_\varphi|$ (even when $i \in I$), there
exists $e \in \mathcal{H}$ containing $v$ with $J_\varphi \cup I \cup \{i\} \subseteq \varphi(e)$.
-/
theorem prelim_B_small_color_subset {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} (hi : i ∉ largeColors k φ)
    {v : V} (hv : v ∈ fiberFinset φ i) {I : Finset (Fin k)}
    (hIsub : I ⊆ (largeColors k φ)ᶜ) (hIcard : #I = r - 1 - #(largeColors k φ)) :
    ∃ e ∈ H.edges, v ∈ e ∧ largeColors k φ ∪ I ∪ {i} ⊆ e.image φ := by
  have hJ : #(largeColors k φ) ≤ r - 2 :=
    prelim_A_card_largeColors_le hr hrk hkV hno hdeg hφ
  by_cases hiI : i ∈ I
  · have hi_compl : i ∈ (largeColors k φ)ᶜ := mem_compl.mpr hi
    have hsub_sdiff : I.erase i ⊆ (largeColors k φ)ᶜ \ {i} := fun x hx ↦
      mem_sdiff.mpr ⟨hIsub (mem_erase.mp hx).2,
        fun hxi ↦ (mem_erase.mp hx).1 (mem_singleton.mp hxi)⟩
    have hcard_avail : r - 1 - #(largeColors k φ) ≤ #((largeColors k φ)ᶜ \ {i}) := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi_compl), card_compl, Fintype.card_fin,
        card_singleton]
      omega
    obtain ⟨I', hI'sub, hI'sup, hI'card⟩ := exists_superset_subset_card_eq hsub_sdiff
      (by rw [card_erase_of_mem hiI, hIcard]; omega) hcard_avail
    obtain ⟨e, he, hv_e, hEq⟩ :=
      prelim_B_small_color hr hrk hkV hno hdeg hφ hi hv hI'sub hI'card
    refine ⟨e, he, hv_e, ?_⟩
    rw [hEq]
    intro x hx
    rcases mem_union.mp hx with hxJI | hxi
    · rcases mem_union.mp hxJI with hxJ | hxI
      · exact mem_union_left _ (mem_union_left _ hxJ)
      · by_cases hxeq : x = i
        · exact mem_union_right _ (hxeq ▸ mem_singleton_self i)
        · exact mem_union_left _ (mem_union_right _ (hI'sup (mem_erase.mpr ⟨hxeq, hxI⟩)))
    · exact mem_union_right _ hxi
  · have hIsub' : I ⊆ (largeColors k φ)ᶜ \ {i} := fun x hx ↦
      mem_sdiff.mpr ⟨hIsub hx, fun hxi ↦ hiI (mem_singleton.mp hxi ▸ hx)⟩
    obtain ⟨e, he, hv_e, hEq⟩ :=
      prelim_B_small_color hr hrk hkV hno hdeg hφ hi hv hIsub' hIcard
    exact ⟨e, he, hv_e, hEq.symm.subset⟩

private lemma fiber_card_le_of_top_subset {k : ℕ} {V : Type*} [Fintype V]
    {φ : V → Fin k} {B I E : Finset (Fin k)} (hB_sub : largeColors k φ ⊆ B)
    (hIdom : ∀ a ∈ I, ∀ b ∈ Bᶜ \ I, #(fiberFinset φ b) ≤ #(fiberFinset φ a))
    (hE_eq : E = B ∪ I) {S : Finset (Fin k)} (hBS : B \ largeColors k φ ⊆ S) :
    ∀ ℓ₁ ∈ E \ S, ∀ ℓ₂ ∈ Eᶜ, #(fiberFinset φ ℓ₂) ≤ #(fiberFinset φ ℓ₁) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
  rw [hE_eq] at hℓ₁ hℓ₂
  have hℓ₂_sdiff : ℓ₂ ∈ Bᶜ \ I := by
    have hℓ₂_not : ℓ₂ ∉ B ∪ I := mem_compl.mp hℓ₂
    exact mem_sdiff.mpr ⟨mem_compl.mpr fun hB ↦ hℓ₂_not (mem_union_left I hB),
      fun hI ↦ hℓ₂_not (mem_union_right B hI)⟩
  obtain ⟨hℓ₁_mem, hℓ₁_not_S⟩ := mem_sdiff.mp hℓ₁
  rcases mem_union.mp hℓ₁_mem with hℓ₁B | hℓ₁I
  · have hℓ₁J : ℓ₁ ∈ largeColors k φ := by
      by_contra hnotJ; exact hℓ₁_not_S (hBS (mem_sdiff.mpr ⟨hℓ₁B, hnotJ⟩))
    have hL1 : 3 * Fintype.card V ≤ (3 * k - 2) * #(fiberFinset φ ℓ₁) :=
      mem_largeColors_iff_nat.mp hℓ₁J
    have hnotL2 : ¬ (3 * Fintype.card V ≤ (3 * k - 2) * #(fiberFinset φ ℓ₂)) := by
      rw [← mem_largeColors_iff_nat]
      intro hL2; exact (mem_compl.mp (mem_sdiff.mp hℓ₂_sdiff).1) (hB_sub hL2)
    have hmul : (3 * k - 2) * #(fiberFinset φ ℓ₂) < (3 * k - 2) * #(fiberFinset φ ℓ₁) :=
      lt_of_lt_of_le (not_le.mp hnotL2) hL1
    exact (Nat.lt_of_mul_lt_mul_left hmul).le
  · exact hIdom ℓ₁ hℓ₁I ℓ₂ hℓ₂_sdiff

/-- Pair-ordered hyperedge realization: for any distinct $i, j \in [k]$ and $v \in \varphi^{-1}(i)$,
there exists $e \in \mathcal{H}$ with $v \in e$, $j \in \varphi(e)$, $J_\varphi \subseteq
\varphi(e)$, and every color in $\varphi(e) \setminus \{i, j\}$ having fiber at least as large as
every color outside $\varphi(e)$. -/
theorem prelim_B_pair_ordered {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} {v : V} (hv : v ∈ fiberFinset φ i)
    {j : Fin k} (hj : j ∈ univ.erase i) :
    ∃ e ∈ H.edges, v ∈ e ∧ j ∈ e.image φ ∧ largeColors k φ ⊆ e.image φ ∧
      (∀ ℓ ∈ (e.image φ)ᶜ, ¬ IsLargeSet k (fiberFinset φ ℓ)) ∧
      ∀ ℓ₁ ∈ e.image φ \ {i, j}, ∀ ℓ₂ ∈ (e.image φ)ᶜ,
        #(fiberFinset φ ℓ₂) ≤ #(fiberFinset φ ℓ₁) := by
  have hJ : #(largeColors k φ) ≤ r - 2 :=
    prelim_A_card_largeColors_le hr hrk hkV hno hdeg hφ
  let B : Finset (Fin k) := largeColors k φ ∪ {i, j}
  have hBr : #B ≤ r := by
    have h1 : #(largeColors k φ ∪ {i, j}) ≤ #(largeColors k φ) + #{i, j} :=
      card_union_le _ _
    have h2 : #{i, j} = 2 := card_pair (mem_erase.mp hj).1.symm
    change #(largeColors k φ ∪ {i, j}) ≤ r; omega
  have hm_le : r - #B ≤ #(Bᶜ) := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨T, hTB, hTcard, hTdom⟩ :=
    exists_subset_card_ge_compl Bᶜ (fun c ↦ #(fiberFinset φ c)) hm_le
  have hcard_BT : #(B ∪ T) = r := by
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hTB), hTcard]; omega
  obtain ⟨e, he, hv_e, he_img⟩ := prelim_B_eq_target hr hrk hno hdeg hφ (v := v) hcard_BT
    (subset_union_left.trans subset_union_left)
    (mem_union_left T (mem_union_right _
      (mem_insert.mpr (Or.inl (mem_fiberFinset_iff.mp hv)))))
  have hJ_sub : largeColors k φ ⊆ e.image φ :=
    he_img.symm ▸ (subset_union_left.trans subset_union_left)
  have hnot_large : ∀ ℓ ∈ (e.image φ)ᶜ, ¬ IsLargeSet k (fiberFinset φ ℓ) := fun ℓ hℓ hL ↦
    (mem_compl.mp hℓ) (hJ_sub (mem_largeColors_iff.mpr hL))
  refine ⟨e, he, hv_e, he_img.symm ▸ mem_union_left T (mem_union_right _ (by simp)),
    hJ_sub, hnot_large, ?_⟩
  exact fiber_card_le_of_top_subset subset_union_left hTdom he_img fun x hx ↦
    (mem_union.mp (mem_sdiff.mp hx).1).elim (fun hJ ↦ absurd hJ (mem_sdiff.mp hx).2) id

/-- `Finset.max' ≤ Finset.min'` formulation of pair-ordered hyperedge realization when
$3 \le r < k$. -/
theorem prelim_B_pair_ordered_max'_le_min' {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 3 ≤ r) (hrk : r < k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} {v : V} (hv : v ∈ fiberFinset φ i)
    {j : Fin k} (hj : j ∈ univ.erase i) :
    ∃ e ∈ H.edges, v ∈ e ∧ j ∈ e.image φ ∧ largeColors k φ ⊆ e.image φ ∧
      ∃ (hne₁ : ((e.image φ)ᶜ.image (fun ℓ ↦ #(fiberFinset φ ℓ))).Nonempty)
        (hne₂ : ((e.image φ \ {i, j}).image (fun ℓ ↦ #(fiberFinset φ ℓ))).Nonempty),
        ((e.image φ)ᶜ.image (fun ℓ ↦ #(fiberFinset φ ℓ))).max' hne₁ ≤
          ((e.image φ \ {i, j}).image (fun ℓ ↦ #(fiberFinset φ ℓ))).min' hne₂ := by
  obtain ⟨e, he, hv_e, hj_e, hJ_e, _, hord⟩ :=
    prelim_B_pair_ordered (by omega) hrk.le hkV hno hdeg hφ hv hj
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hne_compl : (e.image φ)ᶜ.Nonempty := by
    rw [← card_pos, card_compl, Fintype.card_fin, himg_card]; omega
  have hne_sdiff : (e.image φ \ {i, j}).Nonempty := by
    rw [← card_pos]
    have hsub : e.image φ ⊆ (e.image φ \ {i, j}) ∪ {i, j} := fun x hx ↦ by
      by_cases hx' : x ∈ ({i, j} : Finset (Fin k))
      · exact mem_union_right _ hx'
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hx'⟩)
    have hle : #(e.image φ) ≤ #(e.image φ \ {i, j}) + #{i, j} :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hpair : #{i, j} = 2 := card_pair (mem_erase.mp hj).1.symm
    omega
  refine ⟨e, he, hv_e, hj_e, hJ_e, hne_compl.image _, hne_sdiff.image _, ?_⟩
  rw [max'_le_iff]; rintro _ h₂; obtain ⟨ℓ₂, hℓ₂, rfl⟩ := mem_image.mp h₂
  rw [le_min'_iff]; rintro _ h₁; obtain ⟨ℓ₁, hℓ₁, rfl⟩ := mem_image.mp h₁
  exact hord ℓ₁ hℓ₁ ℓ₂ hℓ₂

/-- When $J_\varphi = \emptyset$, for every $(r - 1)$-subset $I \subseteq [k]$ and every
$v \in \varphi^{-1}(i)$, there exists $e \in \mathcal{H}$ with $v \in e$ and $I \subseteq
\varphi(e)$. -/
theorem prelim_B_smallHom_superset {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hJ : largeColors k φ = ∅)
    {i : Fin k} {v : V} (hv : v ∈ fiberFinset φ i) {I : Finset (Fin k)} (hI : #I = r - 1) :
    ∃ e ∈ H.edges, v ∈ e ∧ I ⊆ e.image φ := by
  have hi : i ∉ largeColors k φ := by rw [hJ]; exact notMem_empty i
  have hIsub : I ⊆ (largeColors k φ)ᶜ := by rw [hJ]; intro x _; simp
  have hIcard : #I = r - 1 - #(largeColors k φ) := by rw [hJ, card_empty, Nat.sub_zero, hI]
  obtain ⟨e, he, hv_e, hsub⟩ :=
    prelim_B_small_color_subset hr hrk hkV hno hdeg hφ hi hv hIsub hIcard
  exact ⟨e, he, hv_e, (subset_union_right.trans subset_union_left).trans hsub⟩

/-- Variant for `IsSmallHom k φ`: when every color class is small, any $r$-set $I \subseteq [k]$
containing $\varphi(v)$ is realized as $\varphi(e)$ for some $e \in \mathcal{H}$ with $v \in e$.
-/
theorem prelim_B_smallHom_eq_of_card_eq {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hsmall : IsSmallHom k φ)
    {i : Fin k} {v : V} (hv : v ∈ fiberFinset φ i) {I : Finset (Fin k)}
    (hI : #I = r) (hiI : i ∈ I) :
    ∃ e ∈ H.edges, v ∈ e ∧ e.image φ = I := by
  have hJ : largeColors k φ = ∅ := isSmallHom_iff_largeColors_eq_empty.mp hsmall
  exact prelim_B_eq_target hr hrk hno hdeg hφ hI (by rw [hJ]; exact empty_subset I)
    ((mem_fiberFinset_iff.mp hv).symm ▸ hiI)

end PropPrelimB

/-! ### 5. Counterexample $K_{2,2,2}^{(3)}$ to the literal statement of Proposition 2.2(ii) -/

section PropPrelimBCounterexample

/-- Balanced $3$-coloring `x ↦ ⌊x / 2⌋` on `Fin 6` partitioning `{0,1}, {2,3}, {4,5}`. -/
def completePartite3_222_coloring (x : Fin 6) : Fin 3 := ⟨x.1 / 2, by omega⟩

/-- Definitional unfolding of `completePartite3_222_coloring`. -/
lemma completePartite3_222_coloring_def (x : Fin 6) :
    completePartite3_222_coloring x = ⟨x.1 / 2, by omega⟩ := by rfl

/-- The complete $3$-partite $3$-uniform hypergraph $K_{2,2,2}^{(3)}$ on parts $\{0, 1\}$,
$\{2, 3\}$, $\{4, 5\}$. -/
def completePartite3_222 : UniformHypergraph 3 (Fin 6) where
  edges := (univ.powersetCard 3).filter
    (fun e ↦ e.image completePartite3_222_coloring = univ)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `completePartite3_222`. -/
lemma completePartite3_222_def :
    completePartite3_222 = ⟨(univ.powersetCard 3).filter
      (fun e ↦ e.image completePartite3_222_coloring = univ),
      fun _e he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Edge membership characterization for $K_{2,2,2}^{(3)}$. -/
@[simp, grind =] lemma mem_completePartite3_222_edges_iff {e : Finset (Fin 6)} :
    e ∈ completePartite3_222.edges ↔
      #e = 3 ∧ e.image completePartite3_222_coloring = univ := by
  rw [completePartite3_222_def, mem_filter, mem_powersetCard]; simp

/-- The canonical $3$-coloring is a homomorphism $K_{2,2,2}^{(3)} \to K_3^3$. -/
theorem isHom_completePartite3_222_coloring :
    completePartite3_222.IsHom (complete 3 (Fin 3)) completePartite3_222_coloring := by
  rw [isHom_iff]; intro e he
  rw [mem_edges_complete, (mem_completePartite3_222_edges_iff.mp he).2]; rfl

/-- $K_{2,2,2}^{(3)}$ is $3$-colorable. -/
theorem isKPartite_completePartite3_222 : completePartite3_222.IsKPartite 3 :=
  isKPartite_iff.mpr ⟨completePartite3_222_coloring, isHom_completePartite3_222_coloring⟩

private lemma card_fiberFinset_completePartite3_222 :
    ∀ c : Fin 3, #(fiberFinset completePartite3_222_coloring c) = 2
  | ⟨0, _⟩ => by
    change #(fiberFinset completePartite3_222_coloring 0) = 2
    have h : fiberFinset completePartite3_222_coloring 0 = {0, 1} := by
      ext x; rw [mem_fiberFinset_iff]; fin_cases x <;> decide
    rw [h]; decide
  | ⟨1, _⟩ => by
    change #(fiberFinset completePartite3_222_coloring 1) = 2
    have h : fiberFinset completePartite3_222_coloring 1 = {2, 3} := by
      ext x; rw [mem_fiberFinset_iff]; fin_cases x <;> decide
    rw [h]; decide
  | ⟨2, _⟩ => by
    change #(fiberFinset completePartite3_222_coloring 2) = 2
    have h : fiberFinset completePartite3_222_coloring 2 = {4, 5} := by
      ext x; rw [mem_fiberFinset_iff]; fin_cases x <;> decide
    rw [h]; decide

/-- $K_{2,2,2}^{(3)}$ has no isolated vertices. -/
theorem hasNoIsolatedVertices_completePartite3_222 :
    HasNoIsolatedVertices completePartite3_222 := by
  rw [hasNoIsolatedVertices_iff_exists_mem_edges]
  intro v; fin_cases v
  · exact ⟨{0, 2, 4}, mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨{1, 2, 4}, mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨{0, 2, 4}, mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨{0, 3, 4}, mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨{0, 2, 4}, mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨{0, 2, 5}, mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩

/-- Every $2$-element shadow edge of $K_{2,2,2}^{(3)}$ has codegree $2$, so
$\delta_2^+(K_{2,2,2}^{(3)}) = 2$. -/
theorem minPosCodegree_completePartite3_222 :
    completePartite3_222.minPosCodegree = 2 := by
  have hcodeg_eq : ∀ S ∈ completePartite3_222.shadow,
      completePartite3_222.codegree S = 2 := by
    intro S hS
    rw [← completePartite3_222.card_neighborhood_eq_codegree (by omega)
      (card_eq_of_mem_shadow hS)]
    obtain ⟨hScard, e, he, hSe⟩ := (mem_shadow_iff (by omega)).mp hS
    have hSimg_card : #(S.image completePartite3_222_coloring) = 2 := by
      rw [card_image_of_injOn ((isHom_completePartite3_222_coloring.injOn he).mono hSe), hScard]
    obtain ⟨c, hc_eq⟩ := card_eq_one.mp
      (by rw [card_compl, Fintype.card_fin, hSimg_card] :
        #((S.image completePartite3_222_coloring)ᶜ) = 1)
    have hc_not : c ∉ S.image completePartite3_222_coloring :=
      mem_compl.mp (hc_eq ▸ mem_singleton_self c)
    have hnbhd_eq : completePartite3_222.neighborhood S =
        fiberFinset completePartite3_222_coloring c := by
      ext w; rw [mem_neighborhood_iff_insert_edges (by omega) (card_eq_of_mem_shadow hS),
        mem_completePartite3_222_edges_iff,
        mem_fiberFinset_iff]
      constructor
      · rintro ⟨_, hw_univ⟩
        have hcw : completePartite3_222_coloring w ∉ S.image completePartite3_222_coloring := by
          intro hmem; obtain ⟨u, hu, huEq⟩ := mem_image.mp hmem
          have hcard_ins : #((insert w S).image completePartite3_222_coloring) = 3 := by
            rw [hw_univ]; rfl
          have hcard_le : #((insert w S).image completePartite3_222_coloring) ≤ 2 := by
            rw [image_insert, insert_eq_of_mem (mem_image.mpr ⟨u, hu, huEq⟩), hSimg_card]
          omega
        exact mem_singleton.mp (hc_eq ▸ mem_compl.mpr hcw)
      · intro hwc
        have hw_not_S : w ∉ S := fun hwS ↦ hc_not (mem_image.mpr ⟨w, hwS, hwc⟩)
        refine ⟨by rw [card_insert_of_notMem hw_not_S, hScard], ?_⟩
        rw [image_insert, hwc]
        exact eq_univ_of_card _ (by rw [card_insert_of_notMem hc_not, hSimg_card]; rfl)
    rw [hnbhd_eq, card_fiberFinset_completePartite3_222 c]
  refine le_antisymm ?_ ?_
  · have hS₀ : ({0, 2} : Finset (Fin 6)) ∈ completePartite3_222.shadow :=
      (mem_shadow_iff (by omega)).mpr ⟨by decide, {0, 2, 4},
        mem_completePartite3_222_edges_iff.mpr ⟨by decide, by decide⟩, by decide⟩
    exact (minPosCodegree_le_codegree_of_mem_shadow (by omega) hS₀).trans_eq (hcodeg_eq _ hS₀)
  · rw [le_minPosCodegree_iff_shadow (by omega)
      hasNoIsolatedVertices_completePartite3_222.edges_nonempty]
    intro S hS; exact (hcodeg_eq S hS).ge

/-- No color class of $K_{2,2,2}^{(3)}$ is large, since $3 \cdot 6 = 18 > 14 = 7 \cdot 2$. -/
theorem largeColors_completePartite3_222_coloring :
    largeColors 3 completePartite3_222_coloring = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_largeColors_iff_nat, Fintype.card_fin, card_fiberFinset_completePartite3_222 c] at hc
  omega

/-- Counterexample on $K_{2,2,2}^{(3)}$ (`completePartite3_222`) showing the necessity of
$i \notin I$ in the small-color realization equality: all standing and local hypotheses hold while
$\varphi(e) = J_\varphi \cup I \cup \{i\}$ fails when $i \in I = \{0, 1\}$. -/
theorem prelim_B_two_literal_counterexample :
    (2 ≤ 3 ∧ 3 ≤ 3 ∧ 3 ≤ Fintype.card (Fin 6)) ∧
      (completePartite3_222.IsKPartite 3 ∧
        completePartite3_222.IsHom (complete 3 (Fin 3)) completePartite3_222_coloring) ∧
      HasNoIsolatedVertices completePartite3_222 ∧
      mainCodegreeThresholdVal 3 3 * (Fintype.card (Fin 6) : ℝ) <
        (completePartite3_222.minPosCodegree : ℝ) ∧
      (0 : Fin 3) ∉ largeColors 3 completePartite3_222_coloring ∧
      (0 : Fin 6) ∈ fiberFinset completePartite3_222_coloring 0 ∧
      ({0, 1} : Finset (Fin 3)) ⊆ (largeColors 3 completePartite3_222_coloring)ᶜ ∧
      #({0, 1} : Finset (Fin 3)) = 3 - 1 - #(largeColors 3 completePartite3_222_coloring) ∧
      ¬ ∃ e ∈ completePartite3_222.edges, (0 : Fin 6) ∈ e ∧
        e.image completePartite3_222_coloring =
          largeColors 3 completePartite3_222_coloring ∪ ({0, 1} : Finset (Fin 3)) ∪ {0} := by
  refine ⟨⟨by omega, by omega, by simp⟩,
    ⟨isKPartite_completePartite3_222, isHom_completePartite3_222_coloring⟩,
    hasNoIsolatedVertices_completePartite3_222, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mainCodegreeThresholdVal_eq_left (by omega) (by norm_num),
      minPosCodegree_completePartite3_222, Fintype.card_fin]
    norm_num
  · rw [largeColors_completePartite3_222_coloring]; exact notMem_empty 0
  · rw [mem_fiberFinset_iff]; decide
  · rw [largeColors_completePartite3_222_coloring]; intro x _; simp
  · rw [largeColors_completePartite3_222_coloring, card_empty]; decide
  · rintro ⟨e, he, _, hEq⟩
    have hcard_e : #(e.image completePartite3_222_coloring) = 3 := by
      rw [(mem_completePartite3_222_edges_iff.mp he).2]; rfl
    rw [largeColors_completePartite3_222_coloring, empty_union] at hEq
    have hcard_rhs : #((({0, 1} : Finset (Fin 3)) ∪ {0}) : Finset (Fin 3)) = 2 := by decide
    rw [hEq, hcard_rhs] at hcard_e
    omega

end PropPrelimBCounterexample

/-! ### 6. Proposition 2.3 (`PROP:Prelim-D`): lower bound on good colors -/

section PropPrelimD

/-- At least $r$ color classes are good under the two separate codegree inequalities. -/
theorem prelim_D_card_goodColors_ge_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H) (hne : H.edges.Nonempty)
    (hdeg₁ : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hdeg₂ : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) : r ≤ #(goodColors k φ) := by
  by_contra hlt
  have hI_le : #(goodColors k φ) ≤ r - 1 := by omega
  have hJI : largeColors k φ ⊆ goodColors k φ := largeColors_subset_goodColors (by omega) φ
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v, _⟩ := card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀)
  let T₀ : Finset (Fin k) := insert (φ v) (goodColors k φ)
  have hT₀_le : #T₀ ≤ r := (card_insert_le (φ v) (goodColors k φ)).trans (by omega)
  obtain ⟨T, _, hT_sup, hT_card⟩ := exists_superset_subset_card_eq (subset_univ T₀) hT₀_le
    (by rw [card_univ, Fintype.card_fin]; exact hrk)
  obtain ⟨e, he, _, he_img⟩ := prelim_B_eq_target_of_lt hr hrk hno hdeg₂ hφ hT_card
    (hJI.trans ((subset_insert (φ v) _).trans hT_sup)) (hT_sup (mem_insert_self (φ v) _))
  have hI_sub : goodColors k φ ⊆ e.image φ :=
    he_img.symm ▸ (subset_insert (φ v) _).trans hT_sup
  have hnot_sub : ¬ (e.image φ ⊆ goodColors k φ) := fun hsub ↦ by
    have hle := card_le_card hsub; rw [mem_edges_complete.mp (hφ.image_mem he)] at hle; omega
  obtain ⟨c, hc_img, hc_not_I⟩ := not_subset.mp hnot_sub
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hc_img
  let e' := e.erase u
  have he'_sh : e' ∈ H.shadow := UniformHypergraph.erase_mem_shadow he hu
  have he'_img_card : #(e'.image φ) = r - 1 := by
    rw [card_image_of_injOn ((hφ.injOn he).mono (erase_subset u e)), card_erase_of_mem hu,
      H.edge_card e he]
  have hcompl_disj : ∀ j ∈ (e'.image φ)ᶜ, j ∉ goodColors k φ := by
    intro j hj hjI; obtain ⟨y, hy, rfl⟩ := mem_image.mp (hI_sub hjI)
    by_cases hyu : y = u
    · exact hc_not_I (hyu ▸ hjI)
    · exact (mem_compl.mp hj) (mem_image_of_mem φ (mem_erase.mpr ⟨hyu, hy⟩))
  have hsub_compl : H.neighborhood e' ⊆ univ.filter (fun w ↦ φ w ∈ (e'.image φ)ᶜ) :=
    fun w hw ↦ mem_filter.mpr ⟨mem_univ w,
      mem_compl.mpr (notMem_image_of_mem_neighborhood hφ he hu hw)⟩
  have hcard_nbhd : #(H.neighborhood e') ≤ ∑ j ∈ (e'.image φ)ᶜ, #(fiberFinset φ j) :=
    (card_le_card hsub_compl).trans_eq (card_filter_mem_eq_sum_card_fiberFinset φ (e'.image φ)ᶜ)
  have hbad : ∀ j ∈ (e'.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) ≤
      (Fintype.card V : ℝ) / ((k : ℝ) + 2) := fun j hj ↦ by
    have hj_not : j ∉ goodColors k φ := hcompl_disj j hj
    rw [mem_goodColors_iff, isGoodSet_iff] at hj_not
    exact (not_le.mp hj_not).le
  have hcompl_card : #((e'.image φ)ᶜ) = k - r + 1 := by
    rw [card_compl, Fintype.card_fin, he'_img_card]; omega
  have hmin_le : (H.minPosCodegree : ℝ) ≤
      ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) := by
    calc (H.minPosCodegree : ℝ)
        ≤ (#(H.neighborhood e') : ℝ) := by
          exact_mod_cast minPosCodegree_le_card_neighborhood (by omega) he'_sh
      _ ≤ ∑ j ∈ (e'.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hcard_nbhd
      _ ≤ ∑ _j ∈ (e'.image φ)ᶜ, ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) := sum_le_sum hbad
      _ = (#((e'.image φ)ᶜ) : ℝ) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ = ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) := by
          rw [hcompl_card, Nat.cast_add, Nat.cast_sub hrk, Nat.cast_one]; ring
  linarith

/-- Under the standing assumptions, at least $r$ color classes are good. -/
theorem prelim_D_card_goodColors_ge {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) : r ≤ #(goodColors k φ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact prelim_D_card_goodColors_ge_of_lt hr hrk hno hno.edges_nonempty
    (left_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg)
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ

end PropPrelimD

/-! ### 7. Proposition 2.18 (`PROP:Prelim-C`): hyperedges over $(r - 2)$-shadow pairs -/

section PropPrelimC

/-- For $2 \le r$, $\{u, v\} \in \partial_{r-2} \mathcal{H}$ if and only if $u \ne v$ and
$\{u, v\}$ is contained in some hyperedge of $\mathcal{H}$. -/
theorem mem_iterShadow_sub_two_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 2 ≤ r) {u v : V} :
    ({u, v} : Finset V) ∈ (H.iterShadowHypergraph (r - 2)).edges ↔
      u ≠ v ∧ ∃ e₀ ∈ H.edges, {u, v} ⊆ e₀ := by
  rw [mem_iterShadowHypergraph_edges_iff (by omega : r - 2 ≤ r), show r - (r - 2) = 2 by omega]
  by_cases h : u = v <;> simp [h]

/-- Pair-in-$(r-2)$-shadow hyperedge realization under the large-$k$ codegree bound alone: for
every pair $\{u, v\} \in \partial_{r-2} \mathcal{H}$, there exists $e \in \mathcal{H}$ containing
$\{u, v\}$ with $J_\varphi \subseteq \varphi(e)$ and all colors in $\varphi(e) \setminus
\{\varphi(u), \varphi(v)\}$ at least as large as all colors in $\overline{\varphi(e)}$. -/
theorem prelim_C_pair_in_shadow_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {u v : V}
    (huv : ({u, v} : Finset V) ∈ (H.iterShadowHypergraph (r - 2)).edges) :
    ∃ e ∈ H.edges, {u, v} ⊆ e ∧ largeColors k φ ⊆ e.image φ ∧
      (∀ i ∈ (e.image φ)ᶜ, ¬ IsLargeSet k (fiberFinset φ i)) ∧
      (∀ w ∈ e \ {u, v}, ∀ i ∈ (e.image φ)ᶜ, #(fiberFinset φ i) ≤ #(colorClass φ w)) ∧
      (∀ j ∈ e.image φ \ {φ u, φ v}, ∀ i ∈ (e.image φ)ᶜ,
        #(fiberFinset φ i) ≤ #(fiberFinset φ j)) := by
  obtain ⟨_, e₀, he₀H, he₀_sub⟩ := (mem_iterShadow_sub_two_iff hr).mp huv
  have hJ_card : #(largeColors k φ) ≤ r - 2 :=
    prelim_A_card_largeColors_le_of_lt hr hrk ⟨e₀, he₀H⟩ hdeg hφ
  let B : Finset (Fin k) := largeColors k φ ∪ {φ u, φ v}
  have hBr : #B ≤ r := by
    have h1 : #(largeColors k φ ∪ {φ u, φ v}) ≤ #(largeColors k φ) + #{φ u, φ v} :=
      card_union_le _ _
    have h2 : #{φ u, φ v} ≤ 2 := card_le_two
    change #(largeColors k φ ∪ {φ u, φ v}) ≤ r; omega
  have hm_le : r - #B ≤ #(Bᶜ) := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨I, hIB, hIcard, hIdom⟩ :=
    exists_subset_card_ge_compl Bᶜ (fun c ↦ #(fiberFinset φ c)) hm_le
  have hcard_BI : #(B ∪ I) = r := by
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hIB), hIcard]; omega
  have huv_img_sub : ({u, v} : Finset V).image φ ⊆ B ∪ I := fun c hc ↦
    mem_union_left _ (mem_union_right _ (by
      rcases mem_image.mp hc with ⟨y, hy, rfl⟩
      rcases mem_insert.mp hy with rfl | hy'
      · exact mem_insert_self _ _
      · exact (mem_singleton.mp hy') ▸ mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨e, he, huv_e, he_img⟩ := exists_edge_superset_image_eq_of_lt hr hrk hdeg hφ
    (A := {u, v}) card_le_two ⟨e₀, he₀H, he₀_sub⟩ hcard_BI
    (subset_union_left.trans subset_union_left) huv_img_sub
  have hJe : largeColors k φ ⊆ e.image φ :=
    he_img.symm ▸ (subset_union_left.trans subset_union_left)
  have hnot_large : ∀ i ∈ (e.image φ)ᶜ, ¬ IsLargeSet k (fiberFinset φ i) := fun i hi hL ↦
    (mem_compl.mp hi) (hJe (mem_largeColors_iff.mpr hL))
  have hord : ∀ j ∈ e.image φ \ {φ u, φ v}, ∀ i ∈ (e.image φ)ᶜ,
      #(fiberFinset φ i) ≤ #(fiberFinset φ j) :=
    fiber_card_le_of_top_subset subset_union_left hIdom he_img fun x hx ↦
      (mem_union.mp (mem_sdiff.mp hx).1).elim (fun hJ ↦ absurd hJ (mem_sdiff.mp hx).2) id
  refine ⟨e, he, huv_e, hJe, hnot_large, fun w hw i hi ↦ ?_, hord⟩
  obtain ⟨hw_e, hw_not_uv⟩ := mem_sdiff.mp hw
  have hφw_sdiff : φ w ∈ e.image φ \ {φ u, φ v} := mem_sdiff.mpr ⟨mem_image_of_mem φ hw_e, by
    intro hmem; rcases mem_insert.mp hmem with hwu | hwv
    · have hw_eq := hφ.injOn he hw_e (huv_e (mem_insert_self u {v})) hwu
      exact hw_not_uv (mem_insert.mpr (Or.inl hw_eq))
    · have hw_eq := hφ.injOn he hw_e
        (huv_e (mem_insert_of_mem (mem_singleton_self v))) (mem_singleton.mp hwv)
      exact hw_not_uv (mem_insert_of_mem (mem_singleton.mpr hw_eq))⟩
  rw [colorClass_def]
  exact hord (φ w) hφw_sdiff i hi

/-- Under the codegree threshold assumption, for every pair $\{u, v\} \in \partial_{r-2}
\mathcal{H}$, there exists $e \in \mathcal{H}$ containing $\{u, v\}$ with $J_\varphi \subseteq
\varphi(e)$ and every vertex $w \in e \setminus \{u, v\}$ satisfying $|[w]_\varphi| \ge
|\varphi^{-1}(i)|$ for all $i \in \overline{\varphi(e)}$. -/
theorem prelim_C_pair_in_shadow {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {u v : V}
    (huv : ({u, v} : Finset V) ∈ (H.iterShadowHypergraph (r - 2)).edges) :
    ∃ e ∈ H.edges, {u, v} ⊆ e ∧ largeColors k φ ⊆ e.image φ ∧
      (∀ i ∈ (e.image φ)ᶜ, ¬ IsLargeSet k (fiberFinset φ i)) ∧
      (∀ w ∈ e \ {u, v}, ∀ i ∈ (e.image φ)ᶜ, #(fiberFinset φ i) ≤ #(colorClass φ w)) ∧
      (∀ j ∈ e.image φ \ {φ u, φ v}, ∀ i ∈ (e.image φ)ᶜ,
        #(fiberFinset φ i) ≤ #(fiberFinset φ j)) :=
  prelim_C_pair_in_shadow_of_lt hr hrk (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg)
    hφ huv

end PropPrelimC

end Papers.arxiv_2409_01654
