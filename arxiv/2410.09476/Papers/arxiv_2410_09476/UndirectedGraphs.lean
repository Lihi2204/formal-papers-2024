module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2410_09476.GeneralBounds
public import Papers.arxiv_2410_09476.RegularGraphs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Section 4: Stronger Upper Bound for Undirected Graphs

This module formalizes Section 4 (*A stronger bound for undirected graphs*) of Lenka Kopfová and
Josef Tkadlec, *"Colonization times in Moran process on graphs"* (`arXiv:2410.09476v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_09476.colonizationTimeFrom_toDigraph_le_sqrt_threshold`
* `Papers.arxiv_2410_09476.colonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq`,
  `maxColonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq`
* `Papers.arxiv_2410_09476.colonizationTime_toDigraph_le_four_mul_sq_mul_sqrt`,
  `maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt`,
  `realTime_toDigraph_le_four_mul_card_mul_sqrt`
* `Papers.arxiv_2410_09476.exists_isLittleO_maxColonizationTime_toDigraph_le`,
  `maxColonizationTime_toDigraph_isBigO_sq_mul_sqrt`

## Source correspondence

* Amortized stage bound and `(10 / 3) n² √n + (10 / 3) n²` refinement
  (`colonizationTimeFrom_toDigraph_le_sqrt_threshold`,
  `colonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq`,
  `maxColonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq`):
  `arxiv.tex`, lines 838–894.
* Main `4 n² √n` upper bound and asymptotic corollaries (`\label{thm:undirected}` /
  `\label{thm:undirected_upper_bound}` — `colonizationTime_toDigraph_le_four_mul_sq_mul_sqrt`,
  `maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt`,
  `exists_isLittleO_maxColonizationTime_toDigraph_le`,
  `maxColonizationTime_toDigraph_isBigO_sq_mul_sqrt`):
  `arxiv.tex`, lines 336–350, 514–516, and 825–895.
* Expected real-time bound (`realTime_toDigraph_le_four_mul_card_mul_sqrt`):
  `arxiv.tex`, line 492.

## Formalization Notes

* Proof of `\label{thm:undirected}` / `\label{thm:undirected_upper_bound}`
  (`arxiv.tex`, line 893): writes
  `(n - 1) · 4n√n + (1 / 4) n²√n = 4 n²√n + o(n²√n)`, whereas the left-hand side equals
  `(17 / 4) n²√n - 4 n√n > 4 n²√n` for every `n ≥ 17` and its excess `(1 / 4) n²√n - 4 n√n` is
  not `o(n²√n)` (witnessed in `errata_undirected_sum_exceeds_four_sq_sqrt` and
  `errata_undirected_sum_sub_not_isLittleO`). We repair the amortized constants via threshold
  `D₀ = ⌊√n⌋ + 1` and `E₀ = ⌊D₀ / 3⌋` (`colonizationTimeFrom_toDigraph_le_sqrt_threshold`),
  yielding `(10 / 3) n²√n + (10 / 3) n² ≤ 4 n²√n` directly.
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter SimpleGraph

section FiniteSetCard

variable {V : Type*} [Finite V]

private lemma ncard_compl_add_sdiff {M Z : Set V} (hMZ : M ⊆ Z) :
    (Zᶜ).ncard + (Z \ M).ncard = (Mᶜ).ncard := by
  have hdisj : Disjoint Zᶜ (Z \ M) := Set.disjoint_left.mpr fun _ hxZ hxZM ↦ hxZ hxZM.1
  have hunion : Zᶜ ∪ (Z \ M) = Mᶜ := by
    ext x; by_cases hxZ : x ∈ Z
    · simp [hxZ]
    · simp [hxZ, show x ∉ M from fun h ↦ hxZ (hMZ h)]
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

private lemma ncard_sdiff_add_ncard_inter (A B : Set V) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  classical
  have hdisj : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
  have hunion : (A \ B) ∪ (A ∩ B) = A := by
    ext x; exact ⟨fun h ↦ h.elim And.left And.left,
      fun hxA ↦ if hxB : x ∈ B then Or.inr ⟨hxA, hxB⟩ else Or.inl ⟨hxA, hxB⟩⟩
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

end FiniteSetCard

section PhaseHittingHelpers

variable {V : Type*} [Fintype V]

private lemma hittingTimeFrom_le_of_monotone_drop {D : Digraph V} {B : Set (Set V)} {M₀ : Set V}
    {Φ : Set V → ℝ} (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀)
    (hB : ∀ ⦃X : Set V⦄, M₀ ⊆ X → X ∈ B → 0 ≤ Φ X)
    (hmono : ∀ ⦃X : Set V⦄, M₀ ⊆ X → X ∉ B → ∀ ⦃w : V⦄, w ∉ X → Φ (insert w X) ≤ Φ X)
    (hdrop : ∀ ⦃X : Set V⦄, M₀ ⊆ X → X ∉ B →
      ∃ F : Finset V, 1 ≤ ∑ w ∈ F, continuousExpandProb D X w * (Φ X - Φ (insert w X))) :
    hittingTimeFrom D B M₀ ≤ Φ M₀ := by
  classical
  refine hittingTimeFrom_le_of_step (I := Set.univ) huniv hstart trivial
    (fun _ _ _ _ _ _ _ ↦ trivial) (fun X _ hsub hXB ↦ hB hsub hXB) (fun X _ hsub hXB ↦ ?_)
  obtain ⟨F, hF⟩ := hdrop hsub hXB
  have hle : ∑ w ∈ F, continuousExpandProb D X w * (Φ X - Φ (insert w X)) ≤
      continuousGainProb D X * Φ X - ∑ w : V, continuousExpandProb D X w * Φ (insert w X) := by
    rw [continuousGainProb_def, Finset.sum_mul, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun w _ _ ↦
      if hw : w ∈ X then by simp [continuousExpandProb_of_mem hw]
      else mul_nonneg (continuousExpandProb_nonneg D X w) (sub_nonneg.mpr (hmono hsub hXB hw))
  linarith

private lemma inv_card_mul_max_le_continuousExpandProb {D : Digraph V} {X : Set V} {u w : V}
    {Dmax : ℝ} (he : IsActiveEdge D X (u, w)) (hdeg : (D.outDegree u : ℝ) ≤ Dmax) :
    ((Fintype.card V : ℝ) * Dmax)⁻¹ ≤ continuousExpandProb D X w := by
  have hd_pos : (0 : ℝ) < D.outDegree u := by
    exact_mod_cast Digraph.outDegree_pos_iff.mpr ⟨w, (isActiveEdge_iff.mp he).2.2⟩
  exact (mul_inv (Fintype.card V : ℝ) Dmax).trans_le
    ((mul_le_mul_of_nonneg_left (inv_anti₀ hd_pos hdeg) (by positivity)).trans
      (inv_card_mul_outDegree_le_continuousExpandProb he))

private lemma hittingTimeFrom_le_of_single_edge {D : Digraph V} {B : Set (Set V)} {M₀ : Set V}
    {g : Set V → ℕ} {Dmax : ℝ} (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀)
    (hDpos : 0 < Dmax)
    (hmono : ∀ ⦃X : Set V⦄, M₀ ⊆ X → X ∉ B → ∀ ⦃w : V⦄, w ∉ X → g (insert w X) ≤ g X)
    (hedge : ∀ ⦃X : Set V⦄, M₀ ⊆ X → X ∉ B →
      ∃ u ∈ X, ∃ w ∉ X, D.Adj u w ∧ (D.outDegree u : ℝ) ≤ Dmax ∧ g (insert w X) + 1 ≤ g X) :
    hittingTimeFrom D B M₀ ≤ (Fintype.card V : ℝ) * Dmax * (g M₀ : ℝ) := by
  let c : ℝ := (Fintype.card V : ℝ) * Dmax
  refine hittingTimeFrom_le_of_monotone_drop (Φ := fun X ↦ c * (g X : ℝ)) huniv hstart
    (fun _ _ _ ↦ by dsimp only [c]; positivity)
    (fun X hsub hXB w hw ↦ mul_le_mul_of_nonneg_left
      ((Nat.cast_le (α := ℝ)).mpr (hmono hsub hXB hw)) (by dsimp only [c]; positivity))
    (fun X hsub hXB ↦ ?_)
  obtain ⟨u, huX, w, hwX, hadj, hdeg, hg_step⟩ := hedge hsub hXB
  have : Nonempty V := ⟨u⟩
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hDpos
  have hexp := inv_card_mul_max_le_continuousExpandProb (isActiveEdge_iff.mpr ⟨huX, hwX, hadj⟩) hdeg
  have h1 : 1 ≤ continuousExpandProb D X w * c :=
    (inv_mul_cancel₀ hc_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hexp hc_pos.le)
  have hcast : ((g (insert w X) : ℝ) + 1) ≤ (g X : ℝ) := by exact_mod_cast hg_step
  refine ⟨{w}, by
    rw [Finset.sum_singleton]
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [hc_pos.le])
      (continuousExpandProb_nonneg D X w))⟩

private lemma hittingTimeFrom_insert_target_le {D : Digraph V} {S M₀ : Set V} {u v : V} {Dmax : ℝ}
    (hstart : IsStartingState D M₀) (hSM₀ : S ⊆ M₀) (huM₀ : u ∈ M₀) (hadj : D.Adj u v)
    (hdeg : (D.outDegree u : ℝ) ≤ Dmax) (hDpos : 0 < Dmax) :
    hittingTimeFrom D {Z : Set V | S ⊆ Z ∧ v ∈ Z} M₀ ≤ (Fintype.card V : ℝ) * Dmax := by
  classical
  let g : Set V → ℕ := fun X ↦ if v ∈ X then 0 else 1
  refine (hittingTimeFrom_le_of_single_edge (B := {Z : Set V | S ⊆ Z ∧ v ∈ Z}) (g := g)
    ⟨Set.subset_univ S, Set.mem_univ v⟩ hstart hDpos (fun X _ _ w _ ↦ by
      dsimp only [g]; by_cases hvX : v ∈ X
      · simp [hvX, Set.mem_insert_of_mem w hvX]
      · simp only [hvX, ↓reduceIte]; split_ifs <;> omega)
    (fun X hsub hXB ↦ ⟨u, hsub huM₀, v, fun hv ↦ hXB ⟨hSM₀.trans hsub, hv⟩, hadj, hdeg,
      by simp [g, show v ∉ X from fun hv ↦ hXB ⟨hSM₀.trans hsub, hv⟩]⟩)).trans ?_
  have hg_le : (g M₀ : ℝ) ≤ 1 := by dsimp only [g]; split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left hg_le (by positivity)).trans_eq (mul_one _)

private lemma hittingTimeFrom_neighbor_target_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Z₀ : Set V} {v : V} {q m : ℕ} (hstart : IsStartingState G.toDigraph Z₀) (hSZ₀ : S ⊆ Z₀)
    (hvZ₀ : v ∈ Z₀) (hq_le : q ≤ G.degree v) (hm_pos : 1 ≤ m)
    (hmargin : ∀ k < q, G.degree v ≤ m * (G.degree v - k)) :
    hittingTimeFrom G.toDigraph
        {Z : Set V | S ⊆ Z ∧ v ∈ Z ∧ q ≤ (Z ∩ G.neighborSet v).ncard} Z₀ ≤
      (m : ℝ) * (Fintype.card V : ℝ) * (q : ℝ) := by
  classical
  have : Nonempty V := ⟨v⟩
  let c : ℝ := (m : ℝ) * (Fintype.card V : ℝ)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have huniv_nc : (Set.univ ∩ G.neighborSet v).ncard = G.degree v := by simp [G.ncard_neighborSet]
  let Φ : Set V → ℝ := fun X ↦ c * (((q - (X ∩ G.neighborSet v).ncard : ℕ) : ℝ))
  refine (hittingTimeFrom_le_of_monotone_drop
    (B := {Z : Set V | S ⊆ Z ∧ v ∈ Z ∧ q ≤ (Z ∩ G.neighborSet v).ncard}) (Φ := Φ)
    ⟨Set.subset_univ S, Set.mem_univ v, hq_le.trans_eq huniv_nc.symm⟩ hstart
    (fun _ _ _ ↦ by dsimp only [Φ, c]; positivity)
    (fun X _ _ w _ ↦ by
      have hnc := Set.ncard_le_ncard
        (Set.inter_subset_inter_left (G.neighborSet v) (Set.subset_insert w X)) (Set.toFinite _)
      exact mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr (by omega))
        (by dsimp only [c]; positivity))
    (fun X hsub hXB ↦ ?_)).trans
    (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le _ _))
      (by dsimp only [c]; positivity))
  have hvX : v ∈ X := hsub hvZ₀
  have hk_lt : (X ∩ G.neighborSet v).ncard < q :=
    lt_of_not_ge fun hge ↦ hXB ⟨hSZ₀.trans hsub, hvX, hge⟩
  have hdeg_pos : (0 : ℝ) < G.degree v :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hk_lt.trans_le hq_le))
  let F : Finset V := Finset.univ.filter (· ∈ activeOutNeighborSet G.toDigraph X v)
  have hF_card : F.card = activeOutDegree G.toDigraph X v := by
    rw [activeOutDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [F]
  have hpart : activeOutDegree G.toDigraph X v + (X ∩ G.neighborSet v).ncard = G.degree v := by
    simpa [Set.insert_eq_of_mem hvX] using activeOutDegree_toDigraph_insert_add_ncard_inter G X v
  have hterm : ∀ w ∈ F, ((G.degree v : ℝ)⁻¹ * (m : ℝ)) ≤
      continuousExpandProb G.toDigraph X w * (Φ X - Φ (insert w X)) := fun w hwF ↦ by
    rcases mem_activeOutNeighborSet_iff.mp (Finset.mem_filter.mp hwF).2 with ⟨hwX, hadj⟩
    have hnc_ins : (insert w X ∩ G.neighborSet v).ncard = (X ∩ G.neighborSet v).ncard + 1 := by
      rw [Set.insert_inter_of_mem (show w ∈ G.neighborSet v from hadj),
        Set.ncard_insert_of_notMem (fun (h : w ∈ X ∩ G.neighborSet v) ↦ hwX h.1) (Set.toFinite _)]
    have hcast : ((((q - ((X ∩ G.neighborSet v).ncard + 1)) + 1 : ℕ)) : ℝ) =
        (((q - (X ∩ G.neighborSet v).ncard : ℕ) : ℝ)) := by exact_mod_cast (by omega)
    have hΦ_diff : Φ X - Φ (insert w X) = c := by
      dsimp only [Φ]; push_cast at hcast; rw [hnc_ins, ← hcast]; ring
    have hexp := mul_le_mul_of_nonneg_right
      (inv_card_mul_max_le_continuousExpandProb (isActiveEdge_iff.mpr ⟨hvX, hwX, hadj⟩)
        (by rw [toDigraph_outDegree_eq_degree])) (show 0 ≤ c by dsimp only [c]; positivity)
    have hcancel : ((Fintype.card V : ℝ) * (G.degree v : ℝ))⁻¹ * c =
        (G.degree v : ℝ)⁻¹ * (m : ℝ) := by dsimp only [c]; field_simp [hn_pos.ne', hdeg_pos.ne']
    rw [hΦ_diff]; linarith
  have hmarg_real : (G.degree v : ℝ) ≤ (F.card : ℝ) * (m : ℝ) := by
    rw [hF_card, show activeOutDegree G.toDigraph X v =
      G.degree v - (X ∩ G.neighborSet v).ncard by omega]
    exact_mod_cast (by have := hmargin _ hk_lt; nlinarith :
      G.degree v ≤ (G.degree v - (X ∩ G.neighborSet v).ncard) * m)
  refine ⟨F, ((one_le_div hdeg_pos).mpr hmarg_real).trans ?_⟩
  rw [show ((F.card : ℝ) * (m : ℝ)) / (G.degree v : ℝ) =
    ∑ _ ∈ F, ((G.degree v : ℝ)⁻¹ * (m : ℝ)) by simp [div_eq_mul_inv]; ring]
  exact Finset.sum_le_sum hterm

private lemma hittingTimeFrom_subset_target_le {D : Digraph V} {M W₀ : Set V}
    (hstart : IsStartingState D M) (hW₀_disj : ∀ w ∈ W₀, w ∉ M)
    (hW₀_adj : ∀ w ∈ W₀, ∃ u ∈ M, D.Adj u w) :
    hittingTimeFrom D {Z : Set V | W₀ ⊆ Z} M ≤ (W₀.ncard : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  rcases W₀.eq_empty_or_nonempty with rfl | ⟨w₁, hw₁⟩
  · rw [hittingTimeFrom_eq_zero_of_mem (Set.empty_subset M)]; positivity
  · obtain ⟨u₁, _, _⟩ := hW₀_adj w₁ hw₁
    have : Nonempty V := ⟨u₁⟩
    have hsdiff_M : W₀ \ M = W₀ := by ext w; exact ⟨And.left, fun hw ↦ ⟨hw, hW₀_disj w hw⟩⟩
    refine (hittingTimeFrom_le_of_single_edge (B := {Z : Set V | W₀ ⊆ Z})
      (g := fun X ↦ (W₀ \ X).ncard) (Set.subset_univ W₀) hstart (Nat.cast_pos.mpr Fintype.card_pos)
      (fun X _ _ w _ ↦ Set.ncard_le_ncard
        (Set.sdiff_subset_sdiff Set.Subset.rfl (Set.subset_insert w X)) (Set.toFinite _))
      (fun X hsub hXB ↦ ?_)).trans_eq (by rw [hsdiff_M]; ring)
    obtain ⟨w₀, hw₀W, hw₀X⟩ : ∃ w₀ ∈ W₀, w₀ ∉ X := by
      by_contra hall; exact hXB fun w hw ↦ by by_contra hwX; exact hall ⟨w, hw, hwX⟩
    obtain ⟨u₀, hu₀M, hadj⟩ := hW₀_adj w₀ hw₀W
    have hsdiff : W₀ \ X = insert w₀ (W₀ \ insert w₀ X) := by
      ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, not_or]
      exact ⟨fun ⟨hyW, hyX⟩ ↦ if hyw : y = w₀ then Or.inl hyw else Or.inr ⟨hyW, hyw, hyX⟩,
        fun h ↦ h.elim (fun hyw ↦ hyw ▸ ⟨hw₀W, hw₀X⟩) (fun ⟨hyW, _, hyX⟩ ↦ ⟨hyW, hyX⟩)⟩
    have hnc : (W₀ \ X).ncard = (W₀ \ insert w₀ X).ncard + 1 := by
      rw [hsdiff, Set.ncard_insert_of_notMem
        (fun (h : w₀ ∈ W₀ \ insert w₀ X) ↦ h.2 (Set.mem_insert w₀ X)) (Set.toFinite _)]
    exact ⟨u₀, hsub hu₀M, w₀, hw₀X, hadj, by exact_mod_cast outDegree_le_card D u₀, hnc.symm.le⟩

private lemma colonizationTimeFrom_small_residents_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {M Z : Set V} {Dmax : ℝ} (hstart : IsStartingState G.toDigraph M) (hMZ : M ⊆ Z)
    (hclosed_M : ∀ w, w ∉ M → (∃ u ∈ M, G.Adj u w) → w ∈ Z)
    (hsmall : ∀ u, u ∉ M → (G.degree u : ℝ) ≤ Dmax) (hDpos : 0 < Dmax) :
    colonizationTimeFrom G.toDigraph Z ≤ (Fintype.card V : ℝ) * Dmax * ((Zᶜ).ncard : ℝ) := by
  rw [colonizationTimeFrom_eq_hittingTimeFrom]
  refine hittingTimeFrom_le_of_single_edge (B := {Set.univ}) (g := fun Y ↦ (Yᶜ).ncard)
    rfl (hstart.mono hMZ) hDpos
    (fun Y _ _ w hw ↦ Nat.le_of_succ_le (ncard_compl_insert_add_one hw).le) (fun Y hZY hYB ↦ ?_)
  obtain ⟨u, x, he⟩ := (hstart.mono (hMZ.trans hZY)).exists_isActiveEdge
    (Set.mem_singleton_iff.not.mp hYB)
  rcases isActiveEdge_iff.mp he with ⟨huY, hxY, hadj⟩
  have huM : u ∉ M := fun huM ↦
    hxY (hZY (hclosed_M x (fun hxM ↦ hxY (hZY (hMZ hxM))) ⟨u, huM, hadj⟩))
  exact ⟨u, huY, x, hxY, hadj, by rw [toDigraph_outDegree_eq_degree]; exact hsmall u huM,
    (ncard_compl_insert_add_one hxY).le⟩

end PhaseHittingHelpers

section ShortestWalkToLargeResident

private lemma exists_seq_of_walk {V : Type*} {G : SimpleGraph V} {u z : V} (p : G.Walk u z) :
    ∃ (L : ℕ) (f : ℕ → V), f 0 = u ∧ f L = z ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
  induction p with
  | nil => exact ⟨0, fun _ ↦ _, rfl, rfl, by simp⟩
  | @cons a _ _ hab _ ih =>
    obtain ⟨L, f, hf0, hfL, hadj⟩ := ih
    refine ⟨L + 1, fun i ↦ match i with | 0 => a | j + 1 => f j, rfl, hfL, fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa [hf0] using hab
    | succ j => exact hadj j (Nat.lt_of_succ_lt_succ hi)

private def walkPrefixSet {V : Type*} (f : ℕ → V) (k : ℕ) : Set V := f '' Set.Icc 1 k

private lemma walkPrefixSet_succ {V : Type*} (f : ℕ → V) (k : ℕ) :
    walkPrefixSet f (k + 1) = insert (f (k + 1)) (walkPrefixSet f k) := by
  ext x; simp only [walkPrefixSet, Set.mem_image, Set.mem_Icc, Set.mem_insert_iff]
  exact ⟨fun ⟨i, ⟨hi1, hi2⟩, hfi⟩ ↦ (eq_or_lt_of_le hi2).elim
    (fun h ↦ Or.inl (hfi ▸ h ▸ rfl)) (fun h ↦ Or.inr ⟨i, ⟨hi1, by omega⟩, hfi⟩),
    fun h ↦ h.elim (fun hx ↦ ⟨k + 1, ⟨by omega, le_rfl⟩, hx.symm⟩)
      (fun ⟨i, ⟨hi1, hi2⟩, hfi⟩ ↦ ⟨i, ⟨hi1, by omega⟩, hfi⟩)⟩

private lemma ncard_walkPrefixSet {V : Type*} [Finite V] {f : ℕ → V} {l : ℕ}
    (hinj : Set.InjOn f (Set.Icc 1 l)) : ∀ k ≤ l, (walkPrefixSet f k).ncard = k := by
  intro k hkl; induction k with
  | zero => simp [show walkPrefixSet f 0 = ∅ by ext x; simp [walkPrefixSet]]
  | succ m ih =>
    have hnot : f (m + 1) ∉ walkPrefixSet f m := fun ⟨i, ⟨hi1, him⟩, hfi⟩ ↦ by
      have := hinj ⟨hi1, by omega⟩ ⟨by omega, hkl⟩ hfi; omega
    rw [walkPrefixSet_succ, Set.ncard_insert_of_notMem hnot (Set.toFinite _), ih (by omega)]

private lemma hittingTimeFrom_walkPrefixSet_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Set V} {f : ℕ → V} {l : ℕ} {Dmax : ℝ}
    (hstart : IsStartingState G.toDigraph M) (hf0 : f 0 ∈ M)
    (hadj : ∀ i < l, G.Adj (f i) (f (i + 1)))
    (hsmall : ∀ i, 1 ≤ i → i < l → (G.degree (f i) : ℝ) ≤ Dmax) (hDpos : 0 < Dmax) :
    ∀ k, 1 ≤ k → k ≤ l →
      hittingTimeFrom G.toDigraph {Z : Set V | walkPrefixSet f k ⊆ Z} M ≤
        (Fintype.card V : ℝ) ^ 2 + (((k - 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) * Dmax := by
  let n : ℝ := Fintype.card V
  intro k hk1 hkl; induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have : Nonempty V := ⟨f 0⟩
      rw [show ({Z : Set V | walkPrefixSet f 1 ⊆ Z} : Set (Set V)) =
        {Z : Set V | (∅ : Set V) ⊆ Z ∧ f 1 ∈ Z} by ext Z; simp [walkPrefixSet]]
      exact (hittingTimeFrom_insert_target_le hstart (Set.empty_subset M) hf0 (hadj 0 (by omega))
        (by exact_mod_cast outDegree_le_card G.toDigraph (f 0))
        (Nat.cast_pos.mpr Fintype.card_pos)).trans_eq (by ring)
    · have hml : m < l := by omega
      have hstep := hittingTimeFrom_le_hittingTimeFrom_add
        (B₁ := {Z : Set V | walkPrefixSet f m ⊆ Z})
        (B₂ := {Z : Set V | walkPrefixSet f (m + 1) ⊆ Z}) (C := n * Dmax)
        (Set.subset_univ _) (Set.subset_univ _) (fun _ _ hX hXY ↦ hX.trans hXY) hstart
        (by dsimp only [n]; positivity) (fun Z hZ hMZ ↦ by
          rw [show ({Y : Set V | walkPrefixSet f (m + 1) ⊆ Y} : Set (Set V)) =
            {Y : Set V | walkPrefixSet f m ⊆ Y ∧ f (m + 1) ∈ Y} by
              ext Y; simp only [Set.mem_ofPred_eq, walkPrefixSet_succ, Set.insert_subset_iff,
                and_comm]]
          exact hittingTimeFrom_insert_target_le (hstart.mono hMZ) hZ (hZ ⟨m, ⟨hm1, le_rfl⟩, rfl⟩)
            (hadj m hml) (by rw [toDigraph_outDegree_eq_degree]; exact hsmall m hm1 hml) hDpos)
      have hih := ih hm1 hml.le
      have hcast : (((m - 1 : ℕ) : ℝ)) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      dsimp only [n] at hstep; rw [Nat.add_sub_cancel]; linarith [congrArg (· * n * Dmax) hcast]

private lemma exists_shortest_walk_to_large_resident {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Set V} {D₀ : ℕ} (hconn : G.Connected) (hM : M.Nonempty)
    (hex_large : ∃ z ∉ M, D₀ ≤ G.degree z) :
    ∃ (l : ℕ) (f : ℕ → V), 1 ≤ l ∧ f 0 ∈ M ∧ (∀ i, 1 ≤ i → i ≤ l → f i ∉ M) ∧
      (∀ i, 1 ≤ i → i < l → G.degree (f i) < D₀) ∧ D₀ ≤ G.degree (f l) ∧
      (∀ i < l, G.Adj (f i) (f (i + 1))) ∧ Set.InjOn f (Set.Icc 1 l) ∧
      (∀ i, 1 ≤ i → i + 1 < l → ¬ G.Adj (f i) (f l)) ∧
      (2 ≤ l → ∀ u ∈ M, ¬ G.Adj u (f l)) := by
  classical
  let P : ℕ → Prop := fun L ↦
    ∃ f : ℕ → V, f 0 ∈ M ∧ f L ∉ M ∧ D₀ ≤ G.degree (f L) ∧ ∀ i < L, G.Adj (f i) (f (i + 1))
  have hexP : ∃ L, P L := by
    obtain ⟨u₀, hu₀⟩ := hM; obtain ⟨z, hzM, hz_deg⟩ := hex_large
    obtain ⟨L, f, hf0, hfL, hadj⟩ := exists_seq_of_walk (hconn u₀ z).some
    exact ⟨L, f, hf0 ▸ hu₀, hfL ▸ hzM, hfL ▸ hz_deg, hadj⟩
  let l : ℕ := Nat.find hexP
  have hl_spec : P l := Nat.find_spec hexP
  obtain ⟨f, hf0, hfl_notM, hfl_deg, hadj⟩ := hl_spec
  have hmin : ∀ m, P m → l ≤ m := fun m hm ↦ Nat.find_min' hexP hm
  have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun hl0 ↦ (hl0 ▸ hfl_notM) hf0
  have hnotM : ∀ i, 1 ≤ i → i ≤ l → f i ∉ M := fun i hi1 hil hfiM ↦ by
    have hil_eq : i + (l - i) = l := by omega
    have hdeg_eq := congrArg (fun k ↦ G.degree (f k)) hil_eq
    have hshort : P (l - i) := ⟨fun k ↦ f (i + k), by simpa using hfiM,
      by dsimp only; rwa [hil_eq], hfl_deg.trans_eq hdeg_eq.symm,
      fun k hk ↦ by simpa [Nat.add_assoc] using hadj (i + k) (by omega)⟩
    have := hmin (l - i) hshort; omega
  have hsmall : ∀ i, 1 ≤ i → i < l → G.degree (f i) < D₀ := fun i hi1 hil ↦
    lt_of_not_ge fun hge ↦ by
      have := hmin i ⟨f, hf0, hnotM i hi1 hil.le, hge, fun k hk ↦ hadj k (hk.trans hil)⟩; omega
  have hinj : Set.InjOn f (Set.Icc 1 l) := by
    intro a ha b hb hab; by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have ha1 : 1 ≤ a := ha.1; have hbl : b ≤ l := hb.2
    let d : ℕ := b - a; let g : ℕ → V := fun k ↦ if k < a then f k else f (k + d)
    have hg0 : g 0 = f 0 := by simp [g, show 0 < a by omega]
    have hgl : g (l - d) = f l := by
      simp only [g, show ¬ l - d < a by omega, ↓reduceIte]; exact congrArg f (by omega)
    have hshort : P (l - d) := ⟨g, hg0 ▸ hf0, hgl ▸ hfl_notM, hgl ▸ hfl_deg, fun k hk ↦ by
      dsimp only [g]; split_ifs with h1 h2 <;> try omega
      · exact hadj k (by omega)
      · rw [show k + 1 + d = b by omega, ← hab, show a = k + 1 by omega]; exact hadj k (by omega)
      · rw [show k + 1 + d = k + d + 1 by omega]; exact hadj (k + d) (by omega)⟩
    have := hmin (l - d) hshort; omega
  have hno_chord : ∀ i, 1 ≤ i → i + 1 < l → ¬ G.Adj (f i) (f l) := fun i _ hil hchord ↦ by
    let g : ℕ → V := fun k ↦ if k ≤ i then f k else f l
    have hshort : P (i + 1) := ⟨g, by simp [g, hf0], by simp [g, hfl_notM],
      (show g (i + 1) = f l by simp [g]) ▸ hfl_deg, fun k hk ↦ by
        dsimp only [g]; split_ifs with h1 h2 <;> try omega
        · exact hadj k (by omega)
        · exact (show k = i by omega) ▸ hchord⟩
    have := hmin (i + 1) hshort; omega
  have hno_M_adj : 2 ≤ l → ∀ u ∈ M, ¬ G.Adj u (f l) := fun hl2 u huM hadj_ul ↦ by
    let g : ℕ → V := fun k ↦ if k = 0 then u else f l
    have hshort : P 1 := ⟨g, by simp [g, huM], by simp [g, hfl_notM], by simp [g, hfl_deg],
      fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; simpa [g] using hadj_ul⟩
    have := hmin 1 hshort; omega
  exact ⟨l, f, hl_pos, hf0, hnotM, hsmall, hfl_deg, hadj, hinj, hno_chord, hno_M_adj⟩

end ShortestWalkToLargeResident

section FourCaseAmortization

variable {V : Type*} [Fintype V]

private lemma colonizationTimeFrom_le_of_phase_gain {D : Digraph V} {M : Set V}
    {B₁ : Set (Set V)} {D₀ E₀ k_gain : ℕ}
    (huniv₁ : Set.univ ∈ B₁) (hup₁ : ∀ ⦃X Y : Set V⦄, X ∈ B₁ → X ⊆ Y → Y ∈ B₁)
    (hstart : IsStartingState D M) (hk_pos : 1 ≤ k_gain)
    (hhit : hittingTimeFrom D B₁ M ≤ 3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * (k_gain : ℝ))
    (hgain : ∀ ⦃Z : Set V⦄, Z ∈ B₁ → M ⊆ Z → k_gain ≤ (Z \ M).ncard)
    (hih : ∀ ⦃Z : Set V⦄, IsStartingState D Z → (Zᶜ).ncard < (Mᶜ).ncard →
      colonizationTimeFrom D Z ≤
        3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Zᶜ).ncard : ℝ) +
          (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2) :
    colonizationTimeFrom D M ≤
      3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Mᶜ).ncard : ℝ) +
        (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  have hkr_le : k_gain ≤ (Mᶜ).ncard :=
    (show Set.univ \ M = Mᶜ by ext x; simp) ▸ hgain huniv₁ (Set.subset_univ M)
  rw [colonizationTimeFrom_eq_hittingTimeFrom]
  have hfinal := hittingTimeFrom_le_hittingTimeFrom_add (B₁ := B₁) (B₂ := {Set.univ})
    (C := 3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((((Mᶜ).ncard - k_gain : ℕ) : ℝ)) +
      (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2)
    huniv₁ rfl hup₁ hstart (by positivity) (fun Z hZ hMZ ↦ by
      rw [← colonizationTimeFrom_eq_hittingTimeFrom]
      have hZM_ge := hgain hZ hMZ; have hpart := ncard_compl_add_sdiff hMZ
      refine (hih (hstart.mono hMZ) (by omega)).trans ?_
      have hZ_le : (Zᶜ).ncard ≤ (Mᶜ).ncard - k_gain := by omega
      gcongr)
  have hsub_cast : ((((Mᶜ).ncard - k_gain : ℕ) : ℝ)) + (k_gain : ℝ) = ((Mᶜ).ncard : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hkr_le
  linarith [congrArg (3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ·) hsub_cast,
    mul_add (3 * (Fintype.card V : ℝ) * (D₀ : ℝ)) ((((Mᶜ).ncard - k_gain : ℕ) : ℝ)) (k_gain : ℝ)]

private lemma step_case1_large_activeEdges (G : SimpleGraph V) {M : Set V} {D₀ E₀ : ℕ}
    (hstart : IsStartingState G.toDigraph M) (hne : M ≠ Set.univ) (hD₀_pos : 1 ≤ D₀)
    (hn_le : Fintype.card V ≤ D₀ ^ 2) (hE₀_gt : D₀ ≤ 3 * (E₀ + 1))
    (hlarge : E₀ < activeEdgeCount G.toDigraph M)
    (hih : ∀ ⦃Z : Set V⦄, IsStartingState G.toDigraph Z → (Zᶜ).ncard < (Mᶜ).ncard →
      colonizationTimeFrom G.toDigraph Z ≤
        3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Zᶜ).ncard : ℝ) +
          (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2) :
    colonizationTimeFrom G.toDigraph M ≤
      3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Mᶜ).ncard : ℝ) +
        (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨u₀, _, _⟩ := hstart.exists_isActiveEdge hne
  have : Nonempty V := ⟨u₀⟩
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hgain_lb := div_card_mul_max_le_continuousGainProb (D := G.toDigraph) (M := M) (Dmax := n)
    (fun u _ ↦ by dsimp only [n]; exact_mod_cast outDegree_le_card G.toDigraph u) hn_pos
  have hD₀_le_3e : (D₀ : ℝ) ≤ 3 * (activeEdgeCount G.toDigraph M : ℝ) := by
    exact_mod_cast (by omega : D₀ ≤ 3 * activeEdgeCount G.toDigraph M)
  have hn_le_D₀ : n ≤ (D₀ : ℝ) ^ 2 := by dsimp only [n]; exact_mod_cast hn_le
  have hD₀_pos_real : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀_pos
  have h1_le_prod : 1 ≤ continuousGainProb G.toDigraph M * (3 * n * (D₀ : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hgain_lb (show 0 ≤ 3 * n * (D₀ : ℝ) by positivity)
    have hge1 : 1 ≤ (activeEdgeCount G.toDigraph M : ℝ) / (n * n) * (3 * n * (D₀ : ℝ)) := by
      rw [show (activeEdgeCount G.toDigraph M : ℝ) / (n * n) * (3 * n * (D₀ : ℝ)) =
        (3 * (activeEdgeCount G.toDigraph M : ℝ) * (D₀ : ℝ)) / n by field_simp [hn_pos.ne'],
        one_le_div hn_pos]; nlinarith
    dsimp only [n] at hgain_lb hmul; linarith
  let B₁ : Set (Set V) := {Z : Set V | 1 ≤ (Z \ M).ncard}
  have huniv₁ : Set.univ ∈ B₁ :=
    let ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, trivial, hx⟩
  let Φ : Set V → ℝ := fun X ↦ if X = M then 3 * n * (D₀ : ℝ) else 0
  have hhit : hittingTimeFrom G.toDigraph B₁ M ≤
      3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((1 : ℕ) : ℝ) := by
    refine (hittingTimeFrom_le_of_step (B := B₁) (I := Set.univ) (Φ := Φ) huniv₁ hstart trivial
      (fun _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ by dsimp only [Φ]; split_ifs <;> positivity)
      (fun X _ hsub hXB ↦ ?_)).trans_eq (by simp [Φ, n])
    have hXM : X = M := Set.Subset.antisymm (fun x hx ↦ by
      by_contra hxM; exact hXB ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx, hxM⟩)) hsub
    subst hXM
    have hsum0 : ∑ w : V, continuousExpandProb G.toDigraph X w * Φ (insert w X) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        by_cases hw : w ∈ X
        · simp [continuousExpandProb_of_mem hw]
        · simp [Φ, show insert w X ≠ X from fun h ↦ hw (h ▸ Set.mem_insert w X)]
    rw [hsum0, add_zero]; simpa [Φ] using h1_le_prod
  exact colonizationTimeFrom_le_of_phase_gain huniv₁
    (fun _ _ hX hXY ↦ hX.trans (Set.ncard_le_ncard (Set.sdiff_subset_sdiff hXY Set.Subset.rfl)
      (Set.toFinite _)))
    hstart le_rfl hhit (fun _ hZ _ ↦ hZ) hih

private lemma step_case2ab_large_resident (G : SimpleGraph V) [DecidableRel G.Adj] {M : Set V}
    {D₀ E₀ : ℕ} (hconn : G.Connected) (hstart : IsStartingState G.toDigraph M)
    (hD₀_ge6 : 6 ≤ D₀) (hn_le : Fintype.card V ≤ D₀ ^ 2) (hE₀_def : E₀ = D₀ / 3)
    (hsmall_e : activeEdgeCount G.toDigraph M ≤ E₀) (hex_large : ∃ z ∉ M, D₀ ≤ G.degree z)
    (hih : ∀ ⦃Z : Set V⦄, IsStartingState G.toDigraph Z → (Zᶜ).ncard < (Mᶜ).ncard →
      colonizationTimeFrom G.toDigraph Z ≤
        3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Zᶜ).ncard : ℝ) +
          (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2) :
    colonizationTimeFrom G.toDigraph M ≤
      3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Mᶜ).ncard : ℝ) +
        (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨l, f, hl_pos, hf0, hnotM, hsmall, hfl_deg, hadj, hinj, hno_chord, hno_M_adj⟩ :=
    exists_shortest_walk_to_large_resident G hconn hstart.nonempty hex_large
  have hD₀_pos : (0 : ℝ) < D₀ := by positivity
  let q : ℕ := (5 * D₀ + 5) / 6; let a : ℕ := 1 + q - E₀; let k_gain : ℕ := (l - 1) + a
  have hq_le_D₀ : q ≤ D₀ := by dsimp only [q]; omega
  have hE₀_ge1 : 1 ≤ E₀ := by omega
  have hE₀_le_q : E₀ ≤ q := by dsimp only [q]; omega
  have h2a_ge : D₀ + 2 ≤ 2 * a := by dsimp only [a, q]; omega
  have h6q_le : 6 * q ≤ 5 * D₀ + 5 := by dsimp only [q]; omega
  let S_l : Set V := walkPrefixSet f l; let B₀ : Set (Set V) := {Z : Set V | S_l ⊆ Z}
  let B₁ : Set (Set V) := {Z : Set V | S_l ⊆ Z ∧ f l ∈ Z ∧ q ≤ (Z ∩ G.neighborSet (f l)).ncard}
  have huniv₁ : Set.univ ∈ B₁ :=
    ⟨Set.subset_univ _, Set.mem_univ _,
      (hq_le_D₀.trans hfl_deg).trans_eq (by rw [Set.univ_inter, G.ncard_neighborSet])⟩
  have hhit_B₀ := hittingTimeFrom_walkPrefixSet_le G hstart hf0 hadj
    (fun i hi1 hil ↦ by exact_mod_cast (hsmall i hi1 hil).le) hD₀_pos l hl_pos le_rfl
  have hhit_B₁ : hittingTimeFrom G.toDigraph B₁ M ≤
      (Fintype.card V : ℝ) ^ 2 + (((l - 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) * (D₀ : ℝ) +
        6 * (Fintype.card V : ℝ) * (q : ℝ) := by
    have hchain := hittingTimeFrom_le_hittingTimeFrom_add (B₁ := B₀) (B₂ := B₁)
      (C := 6 * (Fintype.card V : ℝ) * (q : ℝ)) (Set.subset_univ _) huniv₁
      (fun _ _ hX hXY ↦ hX.trans hXY) hstart (by positivity) (fun Z₀ hZ₀ hMZ₀ ↦
        hittingTimeFrom_neighbor_target_le G (S := S_l) (m := 6) (hstart.mono hMZ₀) hZ₀
          (hZ₀ ⟨l, ⟨hl_pos, le_rfl⟩, rfl⟩) (hq_le_D₀.trans hfl_deg) (by omega)
          (fun k hk ↦ by dsimp only [q] at hk; omega))
    dsimp only [B₀, S_l] at hchain; linarith
  have htime_le : (Fintype.card V : ℝ) ^ 2 +
        (((l - 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) * (D₀ : ℝ) +
          6 * (Fintype.card V : ℝ) * (q : ℝ) ≤
      3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * (k_gain : ℝ) := by
    have hreal : (Fintype.card V : ℝ) + (((l - 1 : ℕ) : ℝ)) * (D₀ : ℝ) + 6 * (q : ℝ) ≤
        3 * (D₀ : ℝ) * (k_gain : ℝ) := by
      exact_mod_cast (by dsimp only [k_gain]; nlinarith :
        Fintype.card V + (l - 1) * D₀ + 6 * q ≤ 3 * D₀ * k_gain)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  refine colonizationTimeFrom_le_of_phase_gain huniv₁
    (fun X Y hX hXY ↦ ⟨hX.1.trans hXY, hXY hX.2.1,
      hX.2.2.trans (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hXY) (Set.toFinite _))⟩)
    hstart (by dsimp only [k_gain, a]; omega) (hhit_B₁.trans htime_le) (fun Z hZ hMZ ↦ ?_) hih
  let A : Set V := Z ∩ G.neighborSet (f l)
  have hZ_q : q ≤ A.ncard := hZ.2.2; have hfl_notM : f l ∉ M := hnotM l hl_pos le_rfl
  rcases eq_or_lt_of_le hl_pos with hl1 | hl2
  · have hAM_eq : A ∩ M = M ∩ G.neighborSet (f l) := by
      ext x; simp only [A, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hMZ h.1, h.2⟩, h.1⟩⟩
    have hA_part := hAM_eq ▸ ncard_sdiff_add_ncard_inter A M
    have hM_le := (ncard_inter_neighborSet_le_activeEdgeCount G hfl_notM).trans hsmall_e
    have hK_nc : (insert (f l) (A \ M)).ncard = (A \ M).ncard + 1 :=
      Set.ncard_insert_of_notMem (fun (h : f l ∈ A \ M) ↦ G.ne_of_adj h.1.2 rfl) (Set.toFinite _)
    have hK_le := Set.ncard_le_ncard
      (Set.insert_subset ⟨hZ.2.1, hfl_notM⟩ (fun _ hx ↦ ⟨hx.1.1, hx.2⟩) :
        insert (f l) (A \ M) ⊆ Z \ M) (Set.toFinite _)
    dsimp only [k_gain, a]; omega
  · have hS_nc : S_l.ncard = l := ncard_walkPrefixSet hinj l le_rfl
    have hSA_sub : S_l ∩ A ⊆ {f (l - 1)} := by
      rintro x ⟨⟨i, ⟨hi1, hil⟩, rfl⟩, _, hadj_li⟩
      rw [mem_neighborSet] at hadj_li
      have hne_l : i ≠ l := fun heq ↦ G.ne_of_adj hadj_li (heq ▸ rfl)
      have hnot_lt : ¬ (i + 1 < l) := fun hlt ↦ hno_chord i hi1 hlt hadj_li.symm
      simp [show i = l - 1 by omega]
    have hSA_le1 : (S_l ∩ A).ncard ≤ 1 :=
      (Set.ncard_le_ncard hSA_sub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
    have hpart_S := ncard_sdiff_add_ncard_inter S_l A
    have hunion_nc : (S_l ∪ A).ncard = (S_l \ A).ncard + A.ncard := by
      rw [← Set.sdiff_union_self, Set.ncard_union_eq Set.disjoint_sdiff_left
        (Set.toFinite _) (Set.toFinite _)]
    have hSU_sub : S_l ∪ A ⊆ Z \ M := Set.union_subset
      (by rintro _ ⟨i, ⟨hi1, hil⟩, rfl⟩; exact ⟨hZ.1 ⟨i, ⟨hi1, hil⟩, rfl⟩, hnotM i hi1 hil⟩)
      (by rintro w ⟨hwZ, hwadj⟩; exact ⟨hwZ, fun hwM ↦ hno_M_adj hl2 w hwM hwadj.symm⟩)
    have hle_ZM := Set.ncard_le_ncard hSU_sub (Set.toFinite _)
    dsimp only [k_gain, a]; omega

private lemma step_case2c_all_small_residents (G : SimpleGraph V) [DecidableRel G.Adj] {M : Set V}
    {D₀ E₀ : ℕ} (hstart : IsStartingState G.toDigraph M) (hD₀_pos : 1 ≤ D₀)
    (hsmall_e : activeEdgeCount G.toDigraph M ≤ E₀)
    (hall_small : ∀ z, z ∉ M → G.degree z < D₀) :
    colonizationTimeFrom G.toDigraph M ≤
      3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Mᶜ).ncard : ℝ) +
        (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let W₀ : Set V := {w : V | w ∉ M ∧ ∃ u ∈ M, G.Adj u w}
  have hW₀_le : W₀.ncard ≤ E₀ := by
    let φ : V → V × V := fun w ↦
      if hw : ∃ u ∈ M, G.Adj u w then (Classical.choose hw, w) else (w, w)
    have hinj : Function.Injective φ := fun w₁ w₂ heq ↦ by
      have h2 := congrArg Prod.snd heq; dsimp only [φ] at h2; split_ifs at h2 <;> simpa using h2
    have hsub : φ '' W₀ ⊆ activeEdgeSet G.toDigraph M := by
      rintro _ ⟨w, ⟨hwM, hex⟩, rfl⟩; simp only [φ, hex, ↓reduceDIte]
      obtain ⟨huM, hadj⟩ := Classical.choose_spec hex
      exact mem_activeEdgeSet_iff.mpr ⟨huM, hwM, hadj⟩
    refine (?_ : W₀.ncard ≤ activeEdgeCount G.toDigraph M).trans hsmall_e
    rw [activeEdgeCount_def, ← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hhit_W₀ : hittingTimeFrom G.toDigraph {Z : Set V | W₀ ⊆ Z} M ≤
      (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 :=
    (hittingTimeFrom_subset_target_le (W₀ := W₀) hstart (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.2)).trans
      (by gcongr)
  have hD₀_pos_real : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀_pos
  rw [colonizationTimeFrom_eq_hittingTimeFrom]
  have hchain := hittingTimeFrom_le_hittingTimeFrom_add
    (B₁ := {Z : Set V | W₀ ⊆ Z}) (B₂ := {Set.univ})
    (C := (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Mᶜ).ncard : ℝ))
    (Set.subset_univ W₀) rfl (fun _ _ hX hXY ↦ hX.trans hXY) hstart (by positivity)
    (fun Z hZ hMZ ↦ by
      rw [← colonizationTimeFrom_eq_hittingTimeFrom]
      refine (colonizationTimeFrom_small_residents_le G hstart hMZ
        (fun w hwM hex ↦ hZ ⟨hwM, hex⟩)
        (fun u huM ↦ by exact_mod_cast (hall_small u huM).le) hD₀_pos_real).trans ?_
      have hZ_le : (Zᶜ).ncard ≤ (Mᶜ).ncard :=
        Set.ncard_le_ncard (Set.compl_subset_compl.mpr hMZ) (Set.toFinite _)
      gcongr)
  linarith [show 0 ≤ (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Mᶜ).ncard : ℝ) by positivity]

/-- **Amortized stage bound for connected undirected graphs (`n ≥ 25`)**: setting
`D₀ = Nat.sqrt n + 1` and `E₀ = D₀ / 3`, from any starting mutant set `M` on `G.toDigraph` we have
`T(G, M) ≤ 3 · n · D₀ · |Mᶜ| + E₀ · n²`. -/
theorem colonizationTimeFrom_toDigraph_le_sqrt_threshold {G : SimpleGraph V}
    (hconn : G.Connected) (hn25 : 25 ≤ Fintype.card V) {M : Set V}
    (hstart : IsStartingState G.toDigraph M) :
    colonizationTimeFrom G.toDigraph M ≤
      3 * (Fintype.card V : ℝ) * (((Nat.sqrt (Fintype.card V) + 1 : ℕ) : ℝ)) * ((Mᶜ).ncard : ℝ) +
        (((Nat.sqrt (Fintype.card V) + 1) / 3 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let D₀ : ℕ := Nat.sqrt (Fintype.card V) + 1; let E₀ : ℕ := D₀ / 3
  have hn_lt_D₀ : Fintype.card V < D₀ * D₀ := Nat.lt_succ_sqrt (Fintype.card V)
  have hn_le_D₀ : Fintype.card V ≤ D₀ ^ 2 := by nlinarith
  have hD₀_ge6 : 6 ≤ D₀ := by nlinarith
  have hE₀_gt : D₀ ≤ 3 * (E₀ + 1) := by dsimp only [E₀]; omega
  suffices hall : ∀ (r : ℕ) {X : Set V}, (Xᶜ).ncard = r → IsStartingState G.toDigraph X →
      colonizationTimeFrom G.toDigraph X ≤
        3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * (r : ℝ) + (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 from
    hall _ rfl hstart
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro X hr hX
    by_cases hX_univ : X = Set.univ
    · subst hX_univ; simp only [colonizationTimeFrom_univ]; positivity
    · subst hr
      have hih : ∀ ⦃Z : Set V⦄, IsStartingState G.toDigraph Z → (Zᶜ).ncard < (Xᶜ).ncard →
          colonizationTimeFrom G.toDigraph Z ≤
            3 * (Fintype.card V : ℝ) * (D₀ : ℝ) * ((Zᶜ).ncard : ℝ) +
              (E₀ : ℝ) * (Fintype.card V : ℝ) ^ 2 := fun _ hZ hlt ↦ ih _ hlt rfl hZ
      rcases lt_or_ge E₀ (activeEdgeCount G.toDigraph X) with hcase1 | hsmall_e
      · exact step_case1_large_activeEdges G hX hX_univ (by omega) hn_le_D₀ hE₀_gt hcase1 hih
      · by_cases hex_large : ∃ z ∉ X, D₀ ≤ G.degree z
        · exact step_case2ab_large_resident G hconn hX hD₀_ge6 hn_le_D₀ rfl hsmall_e hex_large hih
        · exact step_case2c_all_small_residents G hX (by omega) hsmall_e
            (fun z hz ↦ lt_of_not_ge fun hge ↦ hex_large ⟨z, hz, hge⟩)

end FourCaseAmortization

section MainUndirectedBounds

private lemma maxColonizationTime_toDigraph_le_of_forall {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : ℝ} (hconn : G.Connected)
    (h : ∀ v : V, colonizationTime G.toDigraph v ≤ B) :
    maxColonizationTime G.toDigraph ≤ B := by
  obtain ⟨v₀⟩ := hconn.nonempty
  rw [maxColonizationTime_def]
  refine csSup_le ⟨_, v₀, isStartingState_toDigraph_of_connected hconn ⟨v₀, rfl⟩, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩; exact h v

private lemma maxColonizationTime_toDigraph_nonneg_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) : 0 ≤ maxColonizationTime G.toDigraph := by
  obtain ⟨v₀⟩ := hconn.nonempty
  rw [maxColonizationTime_def]
  refine (colonizationTime_def G.toDigraph v₀ ▸ colonizationTimeFrom_nonneg _ _).trans ?_
  exact le_csSup (Set.toFinite _).bddAbove
    ⟨v₀, isStartingState_toDigraph_of_connected hconn ⟨v₀, rfl⟩, rfl⟩

private lemma natSqrt_le_realSqrt (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
  Real.le_sqrt_of_sq_le (by have := Nat.sqrt_le n; exact_mod_cast (by nlinarith : n.sqrt ^ 2 ≤ n))

/-- **Sharper pointwise upper bound on undirected graphs** (`\label{thm:undirected}`,
`arxiv.tex:L340-341`): for any connected finite simple graph `G` on `V` (`n = |V|`) and vertex
`v : V`, `T(G, v) ≤ (10 / 3) · n² · √n + (10 / 3) · n²`. -/
theorem colonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    colonizationTime G.toDigraph v ≤
      10 / 3 * (Fintype.card V : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) +
        10 / 3 * (Fintype.card V : ℝ) ^ 2 := by
  have : Nonempty V := ⟨v⟩
  let n : ℕ := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  rcases lt_or_ge n 25 with hsmall | hn25
  · have hcub := colonizationTime_le_cubic G.isLoopless_toDigraph
      (isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v))
    have hfactor : (n : ℝ) - 1 ≤ 20 / 3 * Real.sqrt (n : ℝ) + 20 / 3 := by
      rcases le_or_gt n 14 with hn14 | hn15
      · have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ^ 2 ≤ n))
        linarith [show (n : ℝ) ≤ 14 by exact_mod_cast hn14]
      · have : (3 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 3 ^ 2 ≤ n))
        linarith [show (n : ℝ) ≤ 24 by exact_mod_cast (by omega : n ≤ 24)]
    have hmul := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
    dsimp only [n] at hmul ⊢; linarith
  · rw [colonizationTime_def]
    have hmain := colonizationTimeFrom_toDigraph_le_sqrt_threshold hconn hn25
      (isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v))
    let D₀ : ℕ := Nat.sqrt n + 1
    have hD₀_le : (D₀ : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      dsimp only [D₀]; push_cast; linarith [natSqrt_le_realSqrt n]
    have hE₀_le : (((D₀ / 3 : ℕ) : ℝ)) ≤ (D₀ : ℝ) / 3 := by
      linarith [show (3 : ℝ) * (((D₀ / 3 : ℕ) : ℝ)) ≤ (D₀ : ℝ) by
        exact_mod_cast Nat.mul_div_le D₀ 3]
    have hr_le : ((({v} : Set V)ᶜ).ncard : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ ({v}ᶜ)) (Set.toFinite _)).trans_eq
        ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)
    have h1 : 3 * (n : ℝ) * (D₀ : ℝ) * ((({v} : Set V)ᶜ).ncard : ℝ) ≤
        3 * (n : ℝ) ^ 2 * (D₀ : ℝ) :=
      (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_right hE₀_le (sq_nonneg (n : ℝ))
    have h3 := mul_le_mul_of_nonneg_left hD₀_le (show 0 ≤ 10 / 3 * (n : ℝ) ^ 2 by positivity)
    dsimp only [n, D₀] at hmain h1 h2 h3 ⊢; linarith

/-- **Sharper worst-case upper bound on undirected graphs** (`\label{thm:undirected}`,
`arxiv.tex:L340-341`): for any connected finite simple graph `G` on `V` (`n = |V|`),
`T(G) ≤ (10 / 3) · n² · √n + (10 / 3) · n²`. -/
theorem maxColonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    maxColonizationTime G.toDigraph ≤
      10 / 3 * (Fintype.card V : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) +
        10 / 3 * (Fintype.card V : ℝ) ^ 2 :=
  maxColonizationTime_toDigraph_le_of_forall hconn
    (colonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq hconn)

/-- **Pointwise `4 n² √n` colonization upper bound for undirected graphs**
(`\label{thm:undirected}`, `arxiv.tex:L340-341`): for any connected finite simple graph `G` and
vertex `v`, `T(G, v) ≤ 4 · |V|² · √|V|`. -/
theorem colonizationTime_toDigraph_le_four_mul_sq_mul_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    colonizationTime G.toDigraph v ≤
      4 * (Fintype.card V : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) := by
  let n : ℕ := Fintype.card V
  rcases lt_or_ge n 25 with hn_lt25 | hn25
  · have hcub := colonizationTime_le_cubic G.isLoopless_toDigraph
      (isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v))
    have hdiv : (n : ℝ) / 8 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by
      have : (n : ℝ) ≤ 64 := by exact_mod_cast (by omega : n ≤ 64)
      nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hmul := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 8 * Real.sqrt (n : ℝ) by linarith)
      (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
    have hnn : 0 ≤ (n : ℝ) ^ 2 / 2 := by positivity
    dsimp only [n] at hmul hnn ⊢; linarith
  · have hsharp := colonizationTime_toDigraph_le_ten_thirds_sq_mul_sqrt_add_sq hconn v
    have h5_sqrt : (5 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 5 ^ 2 ≤ n))
    dsimp only [n] at h5_sqrt ⊢; nlinarith [sq_nonneg (Fintype.card V : ℝ)]

/-- **Worst-case `4 n² √n` colonization upper bound for undirected graphs**
(`\label{thm:undirected}`, `arxiv.tex:L340-341`): for any connected finite simple graph `G`,
`T(G) ≤ 4 · |V|² · √|V|`. -/
theorem maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    maxColonizationTime G.toDigraph ≤
      4 * (Fintype.card V : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) :=
  maxColonizationTime_toDigraph_le_of_forall hconn
    (colonizationTime_toDigraph_le_four_mul_sq_mul_sqrt hconn)

/-- **Expected real-time upper bound `R(G, v) ≤ 4 · |V| · √|V|`** (`arxiv.tex:L492`) for any
connected finite simple graph `G` and starting vertex `v`. -/
theorem realTime_toDigraph_le_four_mul_card_mul_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    realTime G.toDigraph v ≤ 4 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨v⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hv := isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v)
  have hcol := colonizationTime_toDigraph_le_four_mul_sq_mul_sqrt hconn v
  rw [colonizationTime_eq_card_mul_realTime hv] at hcol
  exact le_of_mul_le_mul_left (by linarith : (Fintype.card V : ℝ) * realTime G.toDigraph v ≤
    (Fintype.card V : ℝ) * (4 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ))) hn_pos

/-- **Asymptotic `4 n² √n + o(n² √n)` colonization bound** (`\label{thm:undirected}`,
`arxiv.tex:L340-341`) along any sequence of connected finite simple graphs `G k`. -/
theorem exists_isLittleO_maxColonizationTime_toDigraph_le {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k : ℕ, SimpleGraph (V k)) (hconn : ∀ k, (G k).Connected) :
    ∃ err : ℕ → ℝ,
      err =o[Filter.atTop]
        (fun k ↦ (Fintype.card (V k) : ℝ) ^ 2 * Real.sqrt (Fintype.card (V k) : ℝ)) ∧
      ∀ k, maxColonizationTime (G k).toDigraph ≤
        4 * (Fintype.card (V k) : ℝ) ^ 2 * Real.sqrt (Fintype.card (V k) : ℝ) + err k :=
  ⟨fun _ ↦ 0, isLittleO_zero _ _, fun k ↦ by
    simpa using maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt (hconn k)⟩

/-- **Sequence asymptotic `T(G_k) = O(|V_k|² · √|V_k|)`** (`\label{thm:undirected}`,
`arxiv.tex:L340-341`) along any sequence of connected finite simple graphs `G k`. -/
theorem maxColonizationTime_toDigraph_isBigO_sq_mul_sqrt {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k : ℕ, SimpleGraph (V k)) (hconn : ∀ k, (G k).Connected) :
    (fun k ↦ maxColonizationTime (G k).toDigraph) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ) ^ 2 * Real.sqrt (Fintype.card (V k) : ℝ)) := by
  refine IsBigO.of_bound 4 (Filter.Eventually.of_forall fun k ↦ ?_)
  have hnn := maxColonizationTime_toDigraph_nonneg_of_connected (hconn k)
  have hrhs_nn : 0 ≤ (Fintype.card (V k) : ℝ) ^ 2 * Real.sqrt (Fintype.card (V k) : ℝ) := by
    positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrhs_nn, ← mul_assoc]
  exact maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt (hconn k)

/-- While every connected graph `G` on `Fin n` satisfies `T(G) ≤ 4 n² √n`, the unweighted stage
sum `(n - 1) · 4n√n + (1 / 4) n²√n` in `arxiv.tex:L893` (proof of `\label{thm:undirected}`)
strictly exceeds `4 n²√n` for every `n ≥ 17`. -/
theorem errata_undirected_sum_exceeds_four_sq_sqrt {n : ℕ} (hn : 17 ≤ n) :
    (∀ G : SimpleGraph (Fin n), G.Connected →
      maxColonizationTime G.toDigraph ≤ 4 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) ∧
    ¬ (((n : ℝ) - 1) * (4 * (n : ℝ) * Real.sqrt (n : ℝ)) +
        (1 / 4 : ℝ) * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤
      4 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
  refine ⟨fun G hconn ↦ by
      simpa [Fintype.card_fin] using maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt hconn,
    not_le.mpr ?_⟩
  have hn17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hdiff : ((n : ℝ) - 1) * (4 * (n : ℝ) * Real.sqrt (n : ℝ)) +
      (1 / 4 : ℝ) * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) -
      4 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) =
      ((n : ℝ) / 4 - 4) * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have hpos : 0 < ((n : ℝ) / 4 - 4) * (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hsqrt
  linarith

/-- Witness for `arxiv.tex:L893` (proof of `\label{thm:undirected}`) that while
`maxColonizationTime (⊤ : SimpleGraph (Fin (n + 1))).toDigraph ≤ 4 (n + 1)² √(n + 1)`, the
unweighted sum excess `(n - 1) · 4n√n + (1 / 4) n²√n - 4 n²√n` is not `o(n²√n)`. -/
theorem errata_undirected_sum_sub_not_isLittleO :
    (∀ n : ℕ, maxColonizationTime (⊤ : SimpleGraph (Fin (n + 1))).toDigraph ≤
      4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ∧
    ¬ ((fun n : ℕ ↦ ((n : ℝ) - 1) * (4 * (n : ℝ) * Real.sqrt (n : ℝ)) +
        (1 / 4 : ℝ) * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) -
        4 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
  refine ⟨fun n ↦ by
      simpa [Fintype.card_fin] using
        maxColonizationTime_toDigraph_le_four_mul_sq_mul_sqrt
          (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin (n + 1))).Connected),
    fun ho ↦ ?_⟩
  rw [isLittleO_iff] at ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho (show (0 : ℝ) < 1 / 8 by norm_num))
  let n : ℕ := max N 33
  have hnN : N ≤ n := le_max_left N 33
  have hn33 : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 33
  have hbound := hN n hnN
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hdiff : ((n : ℝ) - 1) * (4 * (n : ℝ) * Real.sqrt (n : ℝ)) +
      (1 / 4 : ℝ) * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) -
      4 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) =
      (1 / 4 * (n : ℝ) - 4) * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have hpos : 0 ≤ (1 / 4 * (n : ℝ) - 4) * (n : ℝ) * Real.sqrt (n : ℝ) :=
    (mul_pos (mul_pos (by linarith) (by linarith)) hsqrt).le
  rw [hdiff, Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)] at hbound
  have hgap : (1 / 4 * (n : ℝ) - 4) * (n : ℝ) * Real.sqrt (n : ℝ) -
      1 / 8 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) =
      (1 / 8 * (n : ℝ) - 4) * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have hgt : 0 < (1 / 8 * (n : ℝ) - 4) * (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hsqrt
  linarith

end MainUndirectedBounds

end Papers.arxiv_2410_09476
