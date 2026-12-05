module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "New results for the
   detection of bicliques", arXiv:2412.11234, https://arxiv.org/abs/2412.11234. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11234.Defs
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Enumeration of Non-Induced Maximal Bicliques (`arXiv:2412.11234`)

This module formalizes Section 4.2 (`\label{fst}`, `main.tex:80-103`)
on Mathlib's `SimpleGraph.bipartiteDoubleCover`:

## Main definitions

* `Papers.arxiv_2412_11234.doubleCover`: Definition 1 (`\label{fdef}`, `main.tex:84-87`),
  reusing Mathlib's `SimpleGraph.bipartiteDoubleCover`.
* `Papers.arxiv_2412_11234.doubleCoverToBiclique`: projection of a biclique in `G_1` to the
  unordered bipartition `{K.toLeft, K.toRight}` in `G`.
* `Papers.arxiv_2412_11234.doubleCoverProj` and `Papers.arxiv_2412_11234.passesDedupFilter`:
  the projection `f : V ⊕ V → V` and minimum-rank deduplication filter (`main.tex:100`).

## Main results

* `Papers.arxiv_2412_11234.doubleCover_card_verts` and
  `Papers.arxiv_2412_11234.doubleCover_maxDegree`: `|V(G_1)| = 2|V(G)|` and `Δ(G_1) = Δ(G)`.
* `Papers.arxiv_2412_11234.doubleCover_fiber_eq` and
  `Papers.arxiv_2412_11234.card_maximalBicliques_doubleCover_eq_two_mul`: the exact
  two-to-one correspondence of Dias et al. (`main.tex:89, 97`).
* `Papers.arxiv_2412_11234.doubleCoverProj_injOn_of_isInducedBiclique` and
  `Papers.arxiv_2412_11234.dedupFilter_bijective`: the deduplication filter yields a bijection
  between filtered maximal bicliques of `G_1` and maximal non-induced bicliques of `G`
  (`main.tex:100-102`).
* `Papers.arxiv_2412_11234.enumeration_total_time_le`: total time bound `O(α Δ^2)` when
  combining an `O(Δ^2)` per-biclique bipartite enumeration procedure with the linear-in-`Δ`
  filter (`main.tex:97-102`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2412_11234

universe u

section DoubleCoverProperties

variable {V : Type u}

/-- Section 4.2, Definition 1 (`\label{fdef}`, `main.tex:84-87`): the bipartite double cover
`G_1 = (V ∪ V', E_1)` of `G`, realized directly by Mathlib's `SimpleGraph.bipartiteDoubleCover`. -/
abbrev doubleCover (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  G.bipartiteDoubleCover

/-- `G_1` is bipartite with parts `V` (`Sum.inl`) and `V'` (`Sum.inr`). -/
theorem doubleCover_isBipartiteWith (G : SimpleGraph V) :
    (doubleCover G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, fun v w hadj ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
    exact Sum.inl_ne_inr hab.symm
  · rcases v with v | v <;> rcases w with w | w
    · simp [doubleCover] at hadj
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨w, rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨w, rfl⟩⟩
    · simp [doubleCover] at hadj

/-- `G_1` is bipartite (Definition 1, `main.tex:86`). -/
theorem doubleCover_isBipartite (G : SimpleGraph V) : (doubleCover G).IsBipartite :=
  (doubleCover_isBipartiteWith G).isBipartite

/-- `G_1` has order `2|V(G)|` (`main.tex:97`). -/
theorem doubleCover_card_verts [Fintype V] :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
  rw [Fintype.card_sum, two_mul]

/-- Every left copy `inl v` in `G_1` has the same degree as `v` in `G`. -/
theorem doubleCover_degree_inl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (doubleCover G).degree (.inl v) = G.degree v := by
  rw [← (doubleCover G).card_neighborFinset_eq_degree (.inl v),
    ← G.card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun w _ ↦ w.elim id id) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
    (fun u hu ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    rcases w with w | w
    · simp [doubleCover] at hw
    · simpa [doubleCover] using hw
  · rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rcases w₁ with w₁ | w₁ <;> rcases w₂ with w₂ | w₂
    · simp [doubleCover] at hw₁
    · simp [doubleCover] at hw₁
    · simp [doubleCover] at hw₂
    · exact congrArg Sum.inr h
  · refine ⟨.inr u, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    simpa [doubleCover] using hu

/-- Every right copy `inr v` in `G_1` has the same degree as `v` in `G`. -/
theorem doubleCover_degree_inr [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (doubleCover G).degree (.inr v) = G.degree v := by
  rw [← (doubleCover G).card_neighborFinset_eq_degree (.inr v),
    ← G.card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun w _ ↦ w.elim id id) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
    (fun u hu ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    rcases w with w | w
    · simpa [doubleCover] using hw
    · simp [doubleCover] at hw
  · rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rcases w₁ with w₁ | w₁ <;> rcases w₂ with w₂ | w₂
    · exact congrArg Sum.inl h
    · simp [doubleCover] at hw₂
    · simp [doubleCover] at hw₁
    · simp [doubleCover] at hw₁
  · refine ⟨.inl u, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    simpa [doubleCover] using hu

/-- `G_1` has the exact same maximum degree as `G` (`main.tex:95, 97`). -/
theorem doubleCover_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (doubleCover G).maxDegree = G.maxDegree := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun w ↦ ?_
    rcases w with v | v
    · rw [doubleCover_degree_inl]; exact G.degree_le_maxDegree v
    · rw [doubleCover_degree_inr]; exact G.degree_le_maxDegree v
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [← doubleCover_degree_inl G v]
    exact (doubleCover G).degree_le_maxDegree (.inl v)

end DoubleCoverProperties

section TwoToOneCorrespondence

variable {V : Type u}

private lemma disjSum_toLeft_toRight (K : Finset (V ⊕ V)) :
    K.toLeft.disjSum K.toRight = K := by
  ext w
  rcases w with v | v <;> simp

private lemma subset_iff_toLeft_toRight {K K' : Finset (V ⊕ V)} :
    K ⊆ K' ↔ K.toLeft ⊆ K'.toLeft ∧ K.toRight ⊆ K'.toRight := by
  constructor
  · intro h
    exact ⟨fun v hv ↦ Finset.mem_toLeft.mpr (h (Finset.mem_toLeft.mp hv)),
      fun v hv ↦ Finset.mem_toRight.mpr (h (Finset.mem_toRight.mp hv))⟩
  · rintro ⟨hL, hR⟩ w hw
    rcases w with v | v
    · exact Finset.mem_toLeft.mp (hL (Finset.mem_toLeft.mpr hw))
    · exact Finset.mem_toRight.mp (hR (Finset.mem_toRight.mpr hw))

/-- A subset `K ⊆ V ⊕ V` is an induced biclique of `G_1 = doubleCover G` if and only if
`(K.toLeft, K.toRight)` is a non-induced biclique pair of `G`. -/
theorem isInducedBiclique_doubleCover_iff {G : SimpleGraph V} {K : Finset (V ⊕ V)} :
    IsInducedBiclique (doubleCover G) K ↔ IsNonInducedBicliquePair G K.toLeft K.toRight := by
  rw [isInducedBiclique_iff, isNonInducedBicliquePair_iff]
  constructor
  · rintro ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hKAB, _, _, hcomp⟩
    have hadj₀ : (doubleCover G).Adj a₀ b₀ := hcomp ha₀ hb₀
    have hmemA : ∀ a ∈ A, a ∈ K := fun a ha ↦
      Finset.mem_coe.mp (by rw [hKAB]; exact Or.inl ha)
    have hmemB : ∀ b ∈ B, b ∈ K := fun b hb ↦
      Finset.mem_coe.mp (by rw [hKAB]; exact Or.inr hb)
    rcases a₀ with u₀ | u₀ <;> rcases b₀ with v₀ | v₀
    · simp [doubleCover] at hadj₀
    · have hA_left : ∀ a ∈ A, a.isLeft := by
        intro a ha
        have h := hcomp ha hb₀
        rcases a with x | x
        · rfl
        · simp [doubleCover] at h
      have hB_right : ∀ b ∈ B, b.isRight := by
        intro b hb
        have h := hcomp ha₀ hb
        rcases b with y | y
        · simp [doubleCover] at h
        · rfl
      refine ⟨⟨u₀, Finset.mem_toLeft.mpr (hmemA _ ha₀)⟩,
        ⟨v₀, Finset.mem_toRight.mpr (hmemB _ hb₀)⟩, fun x hx y hy ↦ ?_⟩
      have hxK : Sum.inl x ∈ (K : Set (V ⊕ V)) := Finset.mem_toLeft.mp hx
      have hyK : Sum.inr y ∈ (K : Set (V ⊕ V)) := Finset.mem_toRight.mp hy
      rw [hKAB] at hxK hyK
      have hxA : Sum.inl x ∈ A := by
        rcases hxK with hxA | hxB
        · exact hxA
        · exact absurd (hB_right _ hxB) (by simp)
      have hyB : Sum.inr y ∈ B := by
        rcases hyK with hyA | hyB
        · exact absurd (hA_left _ hyA) (by simp)
        · exact hyB
      simpa [doubleCover] using hcomp hxA hyB
    · have hA_right : ∀ a ∈ A, a.isRight := by
        intro a ha
        have h := hcomp ha hb₀
        rcases a with x | x
        · simp [doubleCover] at h
        · rfl
      have hB_left : ∀ b ∈ B, b.isLeft := by
        intro b hb
        have h := hcomp ha₀ hb
        rcases b with y | y
        · rfl
        · simp [doubleCover] at h
      refine ⟨⟨v₀, Finset.mem_toLeft.mpr (hmemB _ hb₀)⟩,
        ⟨u₀, Finset.mem_toRight.mpr (hmemA _ ha₀)⟩, fun x hx y hy ↦ ?_⟩
      have hxK : Sum.inl x ∈ (K : Set (V ⊕ V)) := Finset.mem_toLeft.mp hx
      have hyK : Sum.inr y ∈ (K : Set (V ⊕ V)) := Finset.mem_toRight.mp hy
      rw [hKAB] at hxK hyK
      have hxB : Sum.inl x ∈ B := by
        rcases hxK with hxA | hxB
        · exact absurd (hA_right _ hxA) (by simp)
        · exact hxB
      have hyA : Sum.inr y ∈ A := by
        rcases hyK with hyA | hyB
        · exact hyA
        · exact absurd (hB_left _ hyB) (by simp)
      exact (show G.Adj y x by simpa [doubleCover] using hcomp hyA hxB).symm
    · simp [doubleCover] at hadj₀
  · rintro ⟨hLne, hRne, hcomp⟩
    refine ⟨K.toLeft.map Function.Embedding.inl, K.toRight.map Function.Embedding.inr,
      hLne.map, hRne.map, ?_, ?_, ?_, ?_⟩
    · ext w
      rcases w with v | v <;> simp
    · intro u hu v hv _ hadj
      simp only [Finset.coe_map, Function.Embedding.inl_apply, Set.mem_image,
        Finset.mem_coe] at hu hv
      obtain ⟨a, _, rfl⟩ := hu
      obtain ⟨b, _, rfl⟩ := hv
      simp [doubleCover] at hadj
    · intro u hu v hv _ hadj
      simp only [Finset.coe_map, Function.Embedding.inr_apply, Set.mem_image,
        Finset.mem_coe] at hu hv
      obtain ⟨a, _, rfl⟩ := hu
      obtain ⟨b, _, rfl⟩ := hv
      simp [doubleCover] at hadj
    · intro u hu v hv
      simp only [Finset.coe_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      simpa [doubleCover] using hcomp ha hb

/-- A subset `K ⊆ V ⊕ V` is a maximal induced biclique of `G_1 = doubleCover G` if and only if
`(K.toLeft, K.toRight)` is a maximal non-induced biclique pair of `G`. -/
theorem isMaximalInducedBiclique_doubleCover_iff {G : SimpleGraph V} {K : Finset (V ⊕ V)} :
    IsMaximalInducedBiclique (doubleCover G) K ↔
      IsMaximalNonInducedBicliquePair G K.toLeft K.toRight := by
  rw [isMaximalInducedBiclique_iff, isMaximalNonInducedBicliquePair_iff_inclusion]
  constructor
  · rintro ⟨hK, hmax⟩
    refine ⟨isInducedBiclique_doubleCover_iff.mp hK, fun X' Y' hpair' hL hR ↦ ?_⟩
    have hK' : IsInducedBiclique (doubleCover G) (X'.disjSum Y') := by
      rw [isInducedBiclique_doubleCover_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      exact hpair'
    have hsub : K ⊆ X'.disjSum Y' := by
      rw [subset_iff_toLeft_toRight, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      exact ⟨hL, hR⟩
    have heq := hmax (X'.disjSum Y') hK' hsub
    exact ⟨by simpa using congrArg Finset.toLeft heq,
      by simpa using congrArg Finset.toRight heq⟩
  · rintro ⟨hpair, hmax⟩
    refine ⟨isInducedBiclique_doubleCover_iff.mpr hpair, fun K' hK' hsub ↦ ?_⟩
    have hsubLR := subset_iff_toLeft_toRight.mp hsub
    have ⟨hL, hR⟩ := hmax K'.toLeft K'.toRight (isInducedBiclique_doubleCover_iff.mp hK')
      hsubLR.1 hsubLR.2
    rw [← disjSum_toLeft_toRight K', ← disjSum_toLeft_toRight K, hL, hR]

/-- Map a biclique `K` of `G_1` to the unordered non-induced biclique `{K.toLeft, K.toRight}`
of `G`. -/
def doubleCoverToBiclique (K : Finset (V ⊕ V)) : Sym2 (Finset V) :=
  s(K.toLeft, K.toRight)

/-- Maximal induced bicliques of `G_1` map under `doubleCoverToBiclique` to maximal non-induced
bicliques of `G`. -/
theorem isMaximalNonInducedBiclique_doubleCoverToBiclique {G : SimpleGraph V}
    {K : Finset (V ⊕ V)} (hK : IsMaximalInducedBiclique (doubleCover G) K) :
    IsMaximalNonInducedBiclique G (doubleCoverToBiclique K) :=
  isMaximalNonInducedBiclique_mk_iff.mpr (isMaximalInducedBiclique_doubleCover_iff.mp hK)

/-- Section 4.2 (`main.tex:89, 97`, Dias et al.): every maximal non-induced biclique `{X, Y}` of
`G` has exact preimage `{X ⊔ Y', Y ⊔ X'}` in `G_1`, consisting of two distinct maximal induced
bicliques of `G_1`. -/
theorem doubleCover_fiber_eq {G : SimpleGraph V} {X Y : Finset V}
    (hXY : IsMaximalNonInducedBicliquePair G X Y) :
    {K : Finset (V ⊕ V) |
        IsMaximalInducedBiclique (doubleCover G) K ∧ doubleCoverToBiclique K = s(X, Y)} =
      {X.disjSum Y, Y.disjSum X} := by
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, doubleCoverToBiclique,
    Sym2.eq_iff]
  constructor
  · rintro ⟨_, hLR⟩
    rcases hLR with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · left
      rw [← disjSum_toLeft_toRight K, hL, hR]
    · right
      rw [← disjSum_toLeft_toRight K, hL, hR]
  · rintro (rfl | rfl)
    · refine ⟨?_, Or.inl ⟨Finset.toLeft_disjSum, Finset.toRight_disjSum⟩⟩
      rw [isMaximalInducedBiclique_doubleCover_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      exact hXY
    · refine ⟨?_, Or.inr ⟨Finset.toLeft_disjSum, Finset.toRight_disjSum⟩⟩
      rw [isMaximalInducedBiclique_doubleCover_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      exact hXY.symm

/-- The two copies `X ⊔ Y'` and `Y ⊔ X'` of any non-induced biclique `(X, Y)` in `G_1` are
distinct. -/
theorem disjSum_ne_swap_of_isNonInducedBicliquePair {G : SimpleGraph V} {X Y : Finset V}
    (hXY : IsNonInducedBicliquePair G X Y) :
    X.disjSum Y ≠ Y.disjSum X := by
  intro heq
  exact hXY.ne (by simpa using congrArg Finset.toLeft heq)

/-- Section 4.2 (`main.tex:89, 97`): for a finite graph `G`, the number of maximal induced
bicliques of `G_1` is exactly twice the number of maximal non-induced bicliques of `G`. -/
theorem card_maximalBicliques_doubleCover_eq_two_mul [Fintype V] (G : SimpleGraph V) :
    by
      classical
      exact (Finset.univ.filter (IsMaximalInducedBiclique (doubleCover G))).card =
        2 * (Finset.univ.filter (IsMaximalNonInducedBiclique G)).card := by
  classical
  let A := Finset.univ.filter (IsMaximalInducedBiclique (doubleCover G))
  let B := Finset.univ.filter (IsMaximalNonInducedBiclique G)
  have hmaps : ∀ K ∈ A, doubleCoverToBiclique K ∈ B := by
    intro K hK
    have hmax := isMaximalInducedBiclique_doubleCover_iff.mp (Finset.mem_filter.mp hK).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMaximalNonInducedBiclique_mk_iff.mpr hmax⟩
  have hfib : ∀ b ∈ B, (A.filter (fun K ↦ doubleCoverToBiclique K = b)).card = 2 := by
    intro b hb
    induction b using Sym2.ind with
    | _ X Y =>
      have hXY : IsMaximalNonInducedBicliquePair G X Y :=
        isMaximalNonInducedBiclique_mk_iff.mp (Finset.mem_filter.mp hb).2
      have hset : A.filter (fun K ↦ doubleCoverToBiclique K = s(X, Y)) =
          {X.disjSum Y, Y.disjSum X} := by
        ext K
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        have h := Set.ext_iff.mp (doubleCover_fiber_eq hXY) K
        simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using h
      rw [hset, Finset.card_pair (disjSum_ne_swap_of_isNonInducedBicliquePair hXY.isNonInduced)]
  calc A.card
      = ∑ b ∈ B, (A.filter (fun K ↦ doubleCoverToBiclique K = b)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _b ∈ B, 2 := Finset.sum_congr rfl hfib
    _ = B.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * B.card := Nat.mul_comm _ _

end TwoToOneCorrespondence

section DeduplicationFilter

variable {V : Type u}

/-- Section 4.2 (`main.tex:100`): the projection `f : V ⊕ V → V` sending both `x ∈ V` and
`x' ∈ V'` to `x`. -/
def doubleCoverProj : V ⊕ V → V :=
  Sum.elim id id

/-- Projection of `inl x` is `x`. -/
@[simp]
theorem doubleCoverProj_inl (x : V) : doubleCoverProj (Sum.inl x) = x := by rfl

/-- Projection of `inr x` is `x`. -/
@[simp]
theorem doubleCoverProj_inr (x : V) : doubleCoverProj (Sum.inr x) = x := by rfl

/-- Section 4.2 (`main.tex:100`): for any induced biclique `K` of `G_1`, the projection
`f : V ⊕ V → V` is injective on `K` (hence every `x ∈ f(K)` has a unique preimage in `K`,
lying either in `V` or in `V'`). -/
theorem doubleCoverProj_injOn_of_isInducedBiclique {G : SimpleGraph V} {K : Finset (V ⊕ V)}
    (hK : IsInducedBiclique (doubleCover G) K) :
    Set.InjOn doubleCoverProj (K : Set (V ⊕ V)) := by
  have hdisj : Disjoint K.toLeft K.toRight :=
    (isInducedBiclique_doubleCover_iff.mp hK).disjoint
  intro w₁ hw₁ w₂ hw₂ heq
  rcases w₁ with x₁ | x₁ <;> rcases w₂ with x₂ | x₂
  · exact congrArg Sum.inl heq
  · simp only [doubleCoverProj_inl, doubleCoverProj_inr] at heq
    subst heq
    exact (Finset.disjoint_left.mp hdisj
      (Finset.mem_toLeft.mpr hw₁) (Finset.mem_toRight.mpr hw₂)).elim
  · simp only [doubleCoverProj_inl, doubleCoverProj_inr] at heq
    subst heq
    exact (Finset.disjoint_left.mp hdisj
      (Finset.mem_toLeft.mpr hw₂) (Finset.mem_toRight.mpr hw₁)).elim
  · exact congrArg Sum.inr heq

/-- Given an ordering `σ : V ≃ Fin n` and a nonempty `K : Finset (V ⊕ V)`, `minRankVert σ K hK`
is the vertex in `f(K)` of smallest rank in `σ` (`main.tex:100`). -/
def minRankVert {n : ℕ} (σ : V ≃ Fin n) (K : Finset (V ⊕ V)) (hK : K.Nonempty) : V :=
  σ.symm ((K.image (fun w ↦ σ (doubleCoverProj w))).min' (hK.image _))

/-- `minRankVert σ K hK` lies in `f(K)`. -/
theorem minRankVert_mem_image [DecidableEq V] {n : ℕ} (σ : V ≃ Fin n) {K : Finset (V ⊕ V)}
    (hK : K.Nonempty) :
    minRankVert σ K hK ∈ K.image doubleCoverProj := by
  have hmem : (K.image (fun w ↦ σ (doubleCoverProj w))).min' (hK.image _) ∈
      K.image (fun w ↦ σ (doubleCoverProj w)) := Finset.min'_mem _ _
  obtain ⟨w, hw, hσ⟩ := Finset.mem_image.mp hmem
  have hval : minRankVert σ K hK = doubleCoverProj w := by
    simp only [minRankVert, ← hσ, Equiv.symm_apply_apply]
  rw [hval]
  exact Finset.mem_image_of_mem doubleCoverProj hw

/-- `minRankVert σ K hK` achieves the minimum `σ`-rank among all vertices in `f(K)`. -/
theorem minRankVert_le {n : ℕ} (σ : V ≃ Fin n) {K : Finset (V ⊕ V)} (hK : K.Nonempty)
    {w : V ⊕ V} (hw : w ∈ K) :
    σ (minRankVert σ K hK) ≤ σ (doubleCoverProj w) := by
  simp only [minRankVert, Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)

/-- Section 4.2 (`main.tex:100`): the deduplication filter accepts `K` when `K` is nonempty and
the preimage of the minimum-rank vertex `x ∈ f(K)` belongs to the left copy `V` (`Sum.inl x ∈ K`).
-/
def passesDedupFilter {n : ℕ} (σ : V ≃ Fin n) (K : Finset (V ⊕ V)) : Prop :=
  ∃ hK : K.Nonempty, Sum.inl (minRankVert σ K hK) ∈ K

/-- The image of `X.disjSum Y` under `σ ∘ doubleCoverProj` is invariant under swapping `X` and `Y`.
-/
private lemma image_proj_disjSum_comm {n : ℕ} (σ : V ≃ Fin n) (X Y : Finset V) :
    (X.disjSum Y).image (fun w ↦ σ (doubleCoverProj w)) =
      (Y.disjSum X).image (fun w ↦ σ (doubleCoverProj w)) := by
  ext r
  simp only [Finset.mem_image, Finset.mem_disjSum]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases w with x | y
    · exact ⟨.inr x, by simpa using hw, rfl⟩
    · exact ⟨.inl y, by simpa using hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rcases w with y | x
    · exact ⟨.inr y, by simpa using hw, rfl⟩
    · exact ⟨.inl x, by simpa using hw, rfl⟩

/-- Section 4.2 (`main.tex:100`): for any non-induced biclique `(X, Y)` of `G`, the deduplication
filter accepts `X ⊔ Y'` if and only if it rejects `Y ⊔ X'`. -/
theorem passesDedupFilter_iff_not_swap {n : ℕ} (σ : V ≃ Fin n) {G : SimpleGraph V}
    {X Y : Finset V} (hXY : IsNonInducedBicliquePair G X Y) :
    passesDedupFilter σ (X.disjSum Y) ↔ ¬ passesDedupFilter σ (Y.disjSum X) := by
  classical
  have hne1 : (X.disjSum Y).Nonempty := by
    obtain ⟨x, hx⟩ := hXY.left_nonempty
    exact ⟨.inl x, Finset.inl_mem_disjSum.mpr hx⟩
  have hne2 : (Y.disjSum X).Nonempty := by
    obtain ⟨y, hy⟩ := hXY.right_nonempty
    exact ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩
  have hmin_eq : minRankVert σ (X.disjSum Y) hne1 = minRankVert σ (Y.disjSum X) hne2 := by
    simp only [minRankVert]
    congr 1
    apply le_antisymm
    · apply Finset.min'_le
      rw [image_proj_disjSum_comm σ X Y]
      exact Finset.min'_mem _ _
    · apply Finset.min'_le
      rw [← image_proj_disjSum_comm σ X Y]
      exact Finset.min'_mem _ _
  have hmem := minRankVert_mem_image σ hne1
  rw [Finset.mem_image] at hmem
  obtain ⟨w, hw, hwx⟩ := hmem
  have hmemXY : minRankVert σ (X.disjSum Y) hne1 ∈ X ∨
      minRankVert σ (X.disjSum Y) hne1 ∈ Y := by
    rcases w with x | y
    · left
      rw [← hwx, doubleCoverProj_inl]
      exact Finset.inl_mem_disjSum.mp hw
    · right
      rw [← hwx, doubleCoverProj_inr]
      exact Finset.inr_mem_disjSum.mp hw
  have hdisj := hXY.disjoint
  constructor
  · rintro ⟨_, hin1⟩ ⟨_, hin2⟩
    rw [← hmin_eq] at hin2
    exact Finset.disjoint_left.mp hdisj
      (Finset.inl_mem_disjSum.mp hin1) (Finset.inl_mem_disjSum.mp hin2)
  · intro hnot2
    refine ⟨hne1, ?_⟩
    rcases hmemXY with hx | hy
    · exact Finset.inl_mem_disjSum.mpr hx
    · exfalso
      apply hnot2
      refine ⟨hne2, ?_⟩
      rw [← hmin_eq]
      exact Finset.inl_mem_disjSum.mpr hy

/-- Section 4.2 (`main.tex:100-102`): restricting `doubleCoverToBiclique` to maximal induced
bicliques of `G_1` that pass the minimum-rank deduplication filter gives a bijection onto the
maximal non-induced bicliques of `G`. -/
theorem dedupFilter_bijective {n : ℕ} (σ : V ≃ Fin n) (G : SimpleGraph V) :
    Function.Bijective (fun K : {K : Finset (V ⊕ V) //
        IsMaximalInducedBiclique (doubleCover G) K ∧ passesDedupFilter σ K} ↦
      (⟨doubleCoverToBiclique K.1,
        isMaximalNonInducedBiclique_doubleCoverToBiclique K.2.1⟩ :
        {B : Sym2 (Finset V) // IsMaximalNonInducedBiclique G B})) := by
  classical
  constructor
  · rintro ⟨K₁, hK₁max, hK₁filt⟩ ⟨K₂, hK₂max, hK₂filt⟩ heq
    have hbe : doubleCoverToBiclique K₁ = doubleCoverToBiclique K₂ := congrArg Subtype.val heq
    have hpair1 := isMaximalInducedBiclique_doubleCover_iff.mp hK₁max
    have hfib := doubleCover_fiber_eq hpair1
    have hK₂mem : K₂ ∈ ({K₁.toLeft.disjSum K₁.toRight, K₁.toRight.disjSum K₁.toLeft} :
        Set (Finset (V ⊕ V))) := by
      rw [← hfib]
      exact ⟨hK₂max, hbe.symm⟩
    rcases hK₂mem with rfl | rfl
    · exact Subtype.ext (disjSum_toLeft_toRight K₁).symm
    · exfalso
      have hK₁filt' : passesDedupFilter σ (K₁.toLeft.disjSum K₁.toRight) := by
        rwa [disjSum_toLeft_toRight]
      exact (passesDedupFilter_iff_not_swap σ hpair1.isNonInduced).mp hK₁filt' hK₂filt
  · rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ X Y =>
      have hXY : IsMaximalNonInducedBicliquePair G X Y :=
        isMaximalNonInducedBiclique_mk_iff.mp hb
      by_cases h1 : passesDedupFilter σ (X.disjSum Y)
      · refine ⟨⟨X.disjSum Y, ?_, h1⟩, ?_⟩
        · rw [isMaximalInducedBiclique_doubleCover_iff, Finset.toLeft_disjSum,
            Finset.toRight_disjSum]
          exact hXY
        · apply Subtype.ext
          simp only [doubleCoverToBiclique, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      · have h2 : passesDedupFilter σ (Y.disjSum X) := by
          have := (passesDedupFilter_iff_not_swap σ hXY.isNonInduced).not.mp h1
          exact not_not.mp this
        refine ⟨⟨Y.disjSum X, ?_, h2⟩, ?_⟩
        · rw [isMaximalInducedBiclique_doubleCover_iff, Finset.toLeft_disjSum,
            Finset.toRight_disjSum]
          exact hXY.symm
        · apply Subtype.ext
          simp only [doubleCoverToBiclique, Finset.toLeft_disjSum, Finset.toRight_disjSum]
          exact Sym2.eq_swap

/-- Every induced biclique `K` of `G_1 = doubleCover G` has at most `2 * Δ(G)` vertices,
so the deduplication filter inspects at most `2 * Δ(G)` vertices in `O(Δ)` time and space. -/
theorem card_le_two_mul_maxDegree_of_isInducedBiclique_doubleCover [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset (V ⊕ V)}
    (hK : IsInducedBiclique (doubleCover G) K) :
    K.card ≤ 2 * G.maxDegree := by
  have hpair := isInducedBiclique_doubleCover_iff.mp hK
  obtain ⟨x₀, hx₀⟩ := hpair.left_nonempty
  obtain ⟨y₀, hy₀⟩ := hpair.right_nonempty
  have hLsub : K.toLeft ⊆ G.neighborFinset y₀ := fun x hx ↦
    (SimpleGraph.mem_neighborFinset G y₀ x).mpr (hpair.complete hx hy₀).symm
  have hRsub : K.toRight ⊆ G.neighborFinset x₀ := fun y hy ↦
    (SimpleGraph.mem_neighborFinset G x₀ y).mpr (hpair.complete hx₀ hy)
  have hL : K.toLeft.card ≤ G.maxDegree :=
    (Finset.card_le_card hLsub).trans
      ((G.card_neighborFinset_eq_degree y₀).le.trans (G.degree_le_maxDegree y₀))
  have hR : K.toRight.card ≤ G.maxDegree :=
    (Finset.card_le_card hRsub).trans
      ((G.card_neighborFinset_eq_degree x₀).le.trans (G.degree_le_maxDegree x₀))
  rw [← disjSum_toLeft_toRight K, Finset.card_disjSum]
  omega

/-- Section 4.2 (`main.tex:97-102`): combining an `O(Δ^2)` per-biclique bipartite enumeration
procedure on `G_1` (e.g. Makino and Uno) with the `O(|K|) ≤ O(Δ)` deduplication filter runs in
total time `O(α Δ^2)`, where `α` is the number of maximal non-induced bicliques of `G`. -/
theorem enumeration_total_time_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : ℕ} (stepCost : Finset (V ⊕ V) → ℕ)
    (hstep : ∀ K : Finset (V ⊕ V), IsMaximalInducedBiclique (doubleCover G) K →
      stepCost K ≤ C * ((doubleCover G).maxDegree ^ 2 + 1) + K.card) :
    by
      classical
      exact ∑ K ∈ Finset.univ.filter (IsMaximalInducedBiclique (doubleCover G)), stepCost K ≤
        (2 * C + 4) * (Finset.univ.filter (IsMaximalNonInducedBiclique G)).card *
          (G.maxDegree ^ 2 + 1) := by
  classical
  let A := Finset.univ.filter (IsMaximalInducedBiclique (doubleCover G))
  let B := Finset.univ.filter (IsMaximalNonInducedBiclique G)
  have hper : ∀ K ∈ A, stepCost K ≤ (C + 2) * (G.maxDegree ^ 2 + 1) := by
    intro K hK
    have hKmax : IsMaximalInducedBiclique (doubleCover G) K := (Finset.mem_filter.mp hK).2
    have h1 := hstep K hKmax
    rw [doubleCover_maxDegree G] at h1
    have h2 : K.card ≤ 2 * G.maxDegree :=
      card_le_two_mul_maxDegree_of_isInducedBiclique_doubleCover hKmax.isInduced
    have h3 : 2 * G.maxDegree ≤ 2 * (G.maxDegree ^ 2 + 1) := by
      have : G.maxDegree ≤ G.maxDegree ^ 2 + 1 := by
        cases hΔ : G.maxDegree with
        | zero => omega
        | succ d => nlinarith
      omega
    nlinarith
  calc ∑ K ∈ A, stepCost K
      ≤ ∑ _K ∈ A, (C + 2) * (G.maxDegree ^ 2 + 1) := Finset.sum_le_sum hper
    _ = A.card * ((C + 2) * (G.maxDegree ^ 2 + 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * B.card) * ((C + 2) * (G.maxDegree ^ 2 + 1)) := by
        rw [card_maximalBicliques_doubleCover_eq_two_mul G]
    _ = (2 * C + 4) * B.card * (G.maxDegree ^ 2 + 1) := by ring

end DeduplicationFilter

section NonVacuityWitness

/-- Non-degenerate concrete witness on `K_3` (`⊤ : SimpleGraph (Fin 3)`): `K_3` has maximal
non-induced biclique `({0}, {1, 2})`, whose left copy `{inl 0, inr 1, inr 2}` passes the
minimum-rank deduplication filter under the identity ordering while its swapped copy fails it. -/
theorem enumeration_witness_k3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {1, 2}
    IsMaximalNonInducedBicliquePair G X Y ∧
      IsMaximalInducedBiclique (doubleCover G) (X.disjSum Y) ∧
      passesDedupFilter (Equiv.refl (Fin 3)) (X.disjSum Y) ∧
      ¬ passesDedupFilter (Equiv.refl (Fin 3)) (Y.disjSum X) := by
  intro G X Y
  have hpair : IsNonInducedBicliquePair G X Y := by
    rw [isNonInducedBicliquePair_iff]
    refine ⟨by simp [X], by simp [Y], ?_⟩
    intro a ha b hb
    simp only [X, Y, Finset.coe_singleton, Finset.coe_insert, Set.mem_singleton_iff,
      Set.mem_insert_iff] at ha hb
    subst ha
    rcases hb with rfl | rfl <;> decide
  have hXY : IsMaximalNonInducedBicliquePair G X Y := by
    rw [isMaximalNonInducedBicliquePair_iff]
    refine ⟨hpair, ?_, ?_⟩
    · intro u hu
      have h1 : u ≠ 1 := (hu 1 (by simp [Y])).ne
      have h2 : u ≠ 2 := (hu 2 (by simp [Y])).ne
      fin_cases u
      · simp [X]
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
    · intro v hv
      have h0 : (0 : Fin 3) ≠ v := (hv 0 (by simp [X])).ne
      fin_cases v
      · exact (h0 rfl).elim
      · simp [Y]
      · simp [Y]
  have hK : IsMaximalInducedBiclique (doubleCover G) (X.disjSum Y) := by
    rw [isMaximalInducedBiclique_doubleCover_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact hXY
  have hne : (X.disjSum Y).Nonempty := ⟨.inl 0, Finset.inl_mem_disjSum.mpr (by simp [X])⟩
  have hmin : minRankVert (Equiv.refl (Fin 3)) (X.disjSum Y) hne = 0 := by
    have h0mem : (0 : Fin 3) ∈ (X.disjSum Y).image (fun w ↦ (Equiv.refl (Fin 3))
        (doubleCoverProj w)) :=
      Finset.mem_image.mpr ⟨.inl 0, Finset.inl_mem_disjSum.mpr (by simp [X]), rfl⟩
    have hle := Finset.min'_le _ (0 : Fin 3) h0mem
    exact Fin.le_zero_iff.mp hle
  have hfilt : passesDedupFilter (Equiv.refl (Fin 3)) (X.disjSum Y) := by
    refine ⟨hne, ?_⟩
    rw [hmin]
    exact Finset.inl_mem_disjSum.mpr (by simp [X])
  exact ⟨hXY, hK, hfilt, (passesDedupFilter_iff_not_swap (Equiv.refl (Fin 3)) hpair).mp hfilt⟩

end NonVacuityWitness

end Papers.arxiv_2412_11234
