module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Huang, Yusuke Kobayashi, Yaping Mao,
   Bo Ning, Xiumin Wang, "On the two problems in Ramsey achievement games", arXiv:2408.01479,
   https://arxiv.org/abs/2408.01479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PositionalGame.BiasedAchievement

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Ramsey Achievement Games: Shared Graph-Game Infrastructure

Shared definitions, degree-counting APIs, star/path embedding characterizations, and introductory
observations/problems for the formalization of Huang–Kobayashi–Mao–Ning–Wang,
"On the two problems in Ramsey achievement games" (`arXiv:2408.01479`).

## Main declarations

- `Papers.arxiv_2408_01479.obs_weak_le_strong`: Observation `a*(F) ≤ a(F)` (and `(p, q)` form).
- `Papers.arxiv_2408_01479.hararyTreeConjecture`,
  `Papers.arxiv_2408_01479.isHararyEqualAchievementGraph`: paper-scoped bindings to the
  canonical `PaperLib` predicates for Harary's conjecture and equal-achievement problem.
- `Papers.arxiv_2408_01479.completeEdgeBoard`,
  `Papers.arxiv_2408_01479.incidentEdgeFinset`,
  `Papers.arxiv_2408_01479.colorDegree`: edge board of `K_N`, incident-edge stars, and
  monochromatic vertex degrees with handshaking and degree-sum identities.
- `Papers.arxiv_2408_01479.mem_graphAchievementFamily_starGraph_iff`,
  `Papers.arxiv_2408_01479.copy_pathGraph_of_embedding`: exact characterizations of star and
  path embeddings into monochromatic edge subsets of `K_N`.

## Source correspondence

- `main.tex` (`arXiv:2408.01479`):
  - Section 1 (`Introduction`): Definitions 1–2 (`achievementNum`, `weakAchievementNum`,
    `biasedAchievementNum`, `biasedWeakAchievementNum`), Conjecture `\label{conj-1}`,
    Observation `\label{obs}`, Problem `\label{prob1}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_01479

open Combinatorics SimpleGraph

/-! ### 1. Introductory Observation, Conjecture, and Problem -/

section Intro

/-- **Observation**: for every finite graph `F`, the weak (first-player)
achievement number satisfies `a*(F) ≤ a(F)`. -/
theorem obs_weak_le_strong {W : Type*} (F : SimpleGraph W) :
    weakAchievementNum F ≤ achievementNum F :=
  Combinatorics.weakAchievementNum_le_achievementNum F

/-- **Generalized Observation**: for any bias `(p, q)` and finite graph `F`,
`a*(p, q; F) ≤ a(p, q; F)`. -/
theorem obs_biased_weak_le_strong (p q : ℕ) {W : Type*} (F : SimpleGraph W) :
    biasedWeakAchievementNum p q F ≤ biasedAchievementNum p q F :=
  Combinatorics.biasedWeakAchievementNum_le_biasedAchievementNum p q F

/-- **Harary's Tree Achievement Conjecture**: among all trees `T` of order
`n ≥ 2`, `P_n` minimizes `a(T)` and `K_{1, n-1}` maximizes `a(T)`. -/
def hararyTreeConjecture : Prop := Combinatorics.HararyTreeConjecture

/-- Definitional unfolding of `hararyTreeConjecture`. -/
lemma hararyTreeConjecture_def :
    hararyTreeConjecture = Combinatorics.HararyTreeConjecture := by rw [hararyTreeConjecture]

/-- Logical equivalence for `hararyTreeConjecture`. -/
theorem hararyTreeConjecture_iff :
    hararyTreeConjecture ↔
      Combinatorics.HararyTreeMinConjecture ∧ Combinatorics.HararyTreeMaxConjecture := by
  rw [hararyTreeConjecture_def, Combinatorics.hararyTreeConjecture_iff]

/-- **Harary's Equal-Achievement Problem**: predicate characterizing graphs `F`
satisfying `a*(F) = a(F)`. -/
def isHararyEqualAchievementGraph {W : Type*} (F : SimpleGraph W) : Prop :=
  Combinatorics.IsHararyEqualAchievementGraph F

/-- Definitional unfolding of `isHararyEqualAchievementGraph`. -/
lemma isHararyEqualAchievementGraph_def {W : Type*} (F : SimpleGraph W) :
    isHararyEqualAchievementGraph F = Combinatorics.IsHararyEqualAchievementGraph F := by
  rw [isHararyEqualAchievementGraph]

/-- Logical equivalence for `isHararyEqualAchievementGraph`. -/
@[simp]
theorem isHararyEqualAchievementGraph_iff {W : Type*} (F : SimpleGraph W) :
    isHararyEqualAchievementGraph F ↔ weakAchievementNum F = achievementNum F := by
  rw [isHararyEqualAchievementGraph_def, Combinatorics.isHararyEqualAchievementGraph_def]

end Intro

/-! ### 2. Complete-Graph Edge Board and Monochromatic Vertex Degrees -/

section BoardAndDegree

/-- The edge board `E(K_N)` of the complete graph on `Fin N`. -/
noncomputable def completeEdgeBoard (N : ℕ) : Finset (Sym2 (Fin N)) :=
  (⊤ : SimpleGraph (Fin N)).edgeFinset

/-- Definitional expansion of `completeEdgeBoard`. -/
lemma completeEdgeBoard_def (N : ℕ) :
    completeEdgeBoard N = (⊤ : SimpleGraph (Fin N)).edgeFinset := by rw [completeEdgeBoard]

/-- Membership characterization for `completeEdgeBoard N`. -/
@[simp]
theorem mem_completeEdgeBoard_iff {N : ℕ} {e : Sym2 (Fin N)} :
    e ∈ completeEdgeBoard N ↔ ¬ e.IsDiag := by
  rw [completeEdgeBoard_def, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Sym2.mk_isDiag_iff]

/-- Pair membership characterization for `completeEdgeBoard N`. -/
theorem s_mem_completeEdgeBoard_iff {N : ℕ} {u v : Fin N} :
    s(u, v) ∈ completeEdgeBoard N ↔ u ≠ v := by
  rw [mem_completeEdgeBoard_iff, Sym2.mk_isDiag_iff]

/-- The complete graph `K_N` has `N.choose 2` edges. -/
@[simp]
theorem card_completeEdgeBoard (N : ℕ) : (completeEdgeBoard N).card = N.choose 2 := by
  rw [completeEdgeBoard_def, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The set of edges of `K_N` incident to vertex `v : Fin N`. -/
noncomputable def incidentEdgeFinset (N : ℕ) (v : Fin N) : Finset (Sym2 (Fin N)) :=
  (completeEdgeBoard N).filter (fun e ↦ v ∈ e)

/-- Definitional expansion of `incidentEdgeFinset`. -/
lemma incidentEdgeFinset_def (N : ℕ) (v : Fin N) :
    incidentEdgeFinset N v = (completeEdgeBoard N).filter (fun e ↦ v ∈ e) := by
  rw [incidentEdgeFinset]

/-- Membership characterization for `incidentEdgeFinset N v`. -/
@[simp]
theorem mem_incidentEdgeFinset_iff {N : ℕ} {v : Fin N} {e : Sym2 (Fin N)} :
    e ∈ incidentEdgeFinset N v ↔ ¬ e.IsDiag ∧ v ∈ e := by
  rw [incidentEdgeFinset_def, Finset.mem_filter, mem_completeEdgeBoard_iff]

/-- Every edge in `incidentEdgeFinset N v` belongs to `completeEdgeBoard N`. -/
theorem incidentEdgeFinset_subset_completeEdgeBoard (N : ℕ) (v : Fin N) :
    incidentEdgeFinset N v ⊆ completeEdgeBoard N := by
  rw [incidentEdgeFinset_def]
  exact Finset.filter_subset _ _

/-- Pair membership in `incidentEdgeFinset N v`. -/
theorem s_mem_incidentEdgeFinset_iff {N : ℕ} {v u w : Fin N} :
    s(u, w) ∈ incidentEdgeFinset N v ↔ u ≠ w ∧ (v = u ∨ v = w) := by
  rw [mem_incidentEdgeFinset_iff, Sym2.mk_isDiag_iff, Sym2.mem_iff]

/-- Cardinality of `incidentEdgeFinset N v` equals `N - 1`. -/
theorem card_incidentEdgeFinset (N : ℕ) (v : Fin N) :
    (incidentEdgeFinset N v).card = N - 1 := by
  classical
  have hBij : incidentEdgeFinset N v = (Finset.univ.erase v).image (fun w ↦ s(v, w)) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [s_mem_incidentEdgeFinset_iff, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Sym2.eq_iff]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab.symm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, hab, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hw.symm, Or.inl rfl⟩
      · exact ⟨hw, Or.inr rfl⟩
  rw [hBij, Finset.card_image_of_injOn]
  · simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h1 := (Finset.mem_erase.mp hw₁).1
    have h2 := (Finset.mem_erase.mp hw₂).1
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨hEq1, _⟩
    · rfl
    · exact absurd hEq1 h2.symm

/-- The degree of vertex `v : Fin N` in the subgraph induced by edge set `S`. -/
noncomputable def colorDegree {N : ℕ} (S : Finset (Sym2 (Fin N))) (v : Fin N) : ℕ :=
  (S ∩ incidentEdgeFinset N v).card

/-- Definitional expansion of `colorDegree`. -/
lemma colorDegree_def {N : ℕ} (S : Finset (Sym2 (Fin N))) (v : Fin N) :
    colorDegree S v = (S ∩ incidentEdgeFinset N v).card := by rw [colorDegree]

/-- Empty edge set has color degree `0` at every vertex. -/
@[simp]
theorem colorDegree_empty (N : ℕ) (v : Fin N) :
    colorDegree (∅ : Finset (Sym2 (Fin N))) v = 0 := by
  simp [colorDegree]

/-- Adding a new edge incident to `v` increases `colorDegree` by `1`. -/
theorem colorDegree_insert_of_mem {N : ℕ} {S : Finset (Sym2 (Fin N))} {v : Fin N}
    {e : Sym2 (Fin N)} (heS : e ∉ S) (hev : e ∈ incidentEdgeFinset N v) :
    colorDegree (insert e S) v = colorDegree S v + 1 := by
  have hI : insert e S ∩ incidentEdgeFinset N v = insert e (S ∩ incidentEdgeFinset N v) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hev⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
  have hNot : e ∉ S ∩ incidentEdgeFinset N v := fun h ↦ heS (Finset.mem_inter.mp h).1
  rw [colorDegree_def, hI, Finset.card_insert_of_notMem hNot, ← colorDegree_def]

/-- Adding an edge not incident to `v` leaves `colorDegree` unchanged. -/
theorem colorDegree_insert_of_notMem {N : ℕ} {S : Finset (Sym2 (Fin N))} {v : Fin N}
    {e : Sym2 (Fin N)} (hev : e ∉ incidentEdgeFinset N v) :
    colorDegree (insert e S) v = colorDegree S v := by
  have hI : insert e S ∩ incidentEdgeFinset N v = S ∩ incidentEdgeFinset N v := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxv⟩
      · exact absurd hxv hev
      · exact ⟨hx, hxv⟩
    · rintro ⟨hx, hxv⟩
      exact ⟨Or.inr hx, hxv⟩
  rw [colorDegree_def, hI, ← colorDegree_def]

/-- Additivity of `colorDegree` over disjoint edge sets. -/
theorem colorDegree_union_disjoint {N : ℕ} {S T : Finset (Sym2 (Fin N))}
    (hDisj : Disjoint S T) (v : Fin N) :
    colorDegree (S ∪ T) v = colorDegree S v + colorDegree T v := by
  rw [colorDegree_def, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint,
    ← colorDegree_def, ← colorDegree_def]
  exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDisj

/-- Monotonicity of `colorDegree` under edge-set inclusion. -/
theorem colorDegree_mono {N : ℕ} {S T : Finset (Sym2 (Fin N))} (hST : S ⊆ T) (v : Fin N) :
    colorDegree S v ≤ colorDegree T v := by
  rw [colorDegree_def, colorDegree_def]
  exact Finset.card_le_card (Finset.inter_subset_inter hST Finset.Subset.rfl)

/-- For disjoint edge sets `S, T ⊆ E(K_N)`, `colorDegree S v + colorDegree T v ≤ N - 1`. -/
theorem colorDegree_add_le {N : ℕ} {S T : Finset (Sym2 (Fin N))} (hDisj : Disjoint S T)
    (v : Fin N) : colorDegree S v + colorDegree T v ≤ N - 1 := by
  rw [← colorDegree_union_disjoint hDisj, colorDegree_def, ← card_incidentEdgeFinset N v]
  exact Finset.card_le_card Finset.inter_subset_right

/-- Every edge subset `S` has `colorDegree S v ≤ N - 1`. -/
theorem colorDegree_le {N : ℕ} (S : Finset (Sym2 (Fin N))) (v : Fin N) :
    colorDegree S v ≤ N - 1 := by
  simpa using colorDegree_add_le (Finset.disjoint_empty_right S) v

/-- Complementary partition of `completeEdgeBoard N` satisfies `d_S(v) + d_{E \ S}(v) = N - 1`. -/
theorem colorDegree_add_sdiff {N : ℕ} {S : Finset (Sym2 (Fin N))}
    (hS : S ⊆ completeEdgeBoard N) (v : Fin N) :
    colorDegree S v + colorDegree (completeEdgeBoard N \ S) v = N - 1 := by
  rw [← colorDegree_union_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS,
    colorDegree_def, Finset.inter_eq_right.mpr (incidentEdgeFinset_subset_completeEdgeBoard N v),
    card_incidentEdgeFinset]

/-- Handshaking identity on `completeEdgeBoard N`: summing `colorDegree S v` over all `v`
equals `2 * S.card` whenever `S ⊆ completeEdgeBoard N`. -/
theorem sum_colorDegree_eq_two_mul_card {N : ℕ} {S : Finset (Sym2 (Fin N))}
    (hS : S ⊆ completeEdgeBoard N) : ∑ v : Fin N, colorDegree S v = 2 * S.card := by
  classical
  have hCount : ∀ e ∈ S,
      (Finset.univ.filter (fun v : Fin N ↦ e ∈ incidentEdgeFinset N v)).card = 2 := by
    intro e he
    have heB := mem_completeEdgeBoard_iff.mp (hS he)
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp heB
    have hEq : Finset.univ.filter (fun v : Fin N ↦ s(a, b) ∈ incidentEdgeFinset N v) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s_mem_incidentEdgeFinset_iff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hab, h⟩⟩
    rw [hEq, Finset.card_pair hab]
  calc
    ∑ v : Fin N, colorDegree S v
      = ∑ v : Fin N, ∑ _e ∈ S.filter (fun e ↦ e ∈ incidentEdgeFinset N v), 1 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [colorDegree_def, Finset.card_eq_sum_ones, ← Finset.filter_mem_eq_inter]
    _ = ∑ v : Fin N, ∑ e ∈ S, (if e ∈ incidentEdgeFinset N v then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ e ∈ S, ∑ v : Fin N, (if e ∈ incidentEdgeFinset N v then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ e ∈ S, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hCount e he]
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end BoardAndDegree

/-! ### 3. Star and Path Embeddings into Edge Subsets -/

section StarAndPath

private lemma other_endpoint_of_mem_incident {N : ℕ} {v : Fin N} {e : Sym2 (Fin N)}
    (he : e ∈ incidentEdgeFinset N v) : ∃ w : Fin N, w ≠ v ∧ e = s(v, w) := by
  obtain ⟨hDiag, hv⟩ := mem_incidentEdgeFinset_iff.mp he
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
  subst hw
  have hvw : w ≠ v := Ne.symm ((Sym2.mk_isDiag_iff.not.mp hDiag))
  exact ⟨w, hvw, rfl⟩

/-- Embedding `K_{1, n}` (`SimpleGraph.starGraph (0 : Fin (n + 1))`) into `fromEdgeSet S` is
equivalent to the existence of a vertex `v : Fin N` with `n ≤ colorDegree S v`. -/
theorem mem_graphAchievementFamily_starGraph_succ_iff {N n : ℕ}
    {S : Finset (Sym2 (Fin N))} :
    S ∈ graphAchievementFamily N (SimpleGraph.starGraph (0 : Fin (n + 1))) ↔
      ∃ v : Fin N, n ≤ colorDegree S v := by
  classical
  rw [Combinatorics.mem_graphAchievementFamily_iff]
  constructor
  · rintro ⟨c⟩
    refine ⟨c 0, ?_⟩
    let emb : Fin n ↪ Sym2 (Fin N) :=
      ⟨fun i ↦ s(c 0, c i.succ), fun i j hij ↦ by
        rcases Sym2.eq_iff.mp hij with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (c.injective h2)
        · exact absurd (c.injective h1) (Fin.succ_ne_zero j).symm⟩
    have hSub : (Finset.univ : Finset (Fin n)).map emb ⊆ S ∩ incidentEdgeFinset N (c 0) := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
      have hadj : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))).Adj (c 0) (c i.succ) :=
        c.toHom.map_rel (by simp [SimpleGraph.starGraph_adj, (Fin.succ_ne_zero i).symm])
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      exact Finset.mem_inter.mpr ⟨hadj.1, s_mem_incidentEdgeFinset_iff.mpr ⟨hadj.2, Or.inl rfl⟩⟩
    simpa [colorDegree_def] using (Finset.card_le_card hSub).trans_eq' (by simp)
  · rintro ⟨v, hv⟩
    rw [colorDegree_def] at hv
    obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hv
    let equivT : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTCard)).symm
    let getNeighbor : Sym2 (Fin N) → Fin N := fun e ↦
      if he : e ∈ incidentEdgeFinset N v then (other_endpoint_of_mem_incident he).choose else v
    have hGet : ∀ e (he : e ∈ incidentEdgeFinset N v),
        getNeighbor e ≠ v ∧ e = s(v, getNeighbor e) := fun e he ↦ by
      simp only [getNeighbor, he, ↓reduceDIte]
      exact (other_endpoint_of_mem_incident he).choose_spec
    let mapVert : Fin (n + 1) → Fin N := fun i ↦
      Fin.cases v (fun j ↦ getNeighbor (equivT j).1) i
    have hInj : Function.Injective mapVert := by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j' =>
          have hj : (equivT j').1 ∈ incidentEdgeFinset N v :=
            (Finset.mem_inter.mp (hTSub (equivT j').2)).2
          exact absurd hij.symm (hGet _ hj).1
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          have hi : (equivT i').1 ∈ incidentEdgeFinset N v :=
            (Finset.mem_inter.mp (hTSub (equivT i').2)).2
          exact absurd hij (hGet _ hi).1
        | succ j' =>
          have hi : (equivT i').1 ∈ incidentEdgeFinset N v :=
            (Finset.mem_inter.mp (hTSub (equivT i').2)).2
          have hj : (equivT j').1 ∈ incidentEdgeFinset N v :=
            (Finset.mem_inter.mp (hTSub (equivT j').2)).2
          have hEqE : (equivT i').1 = (equivT j').1 := by
            rw [(hGet _ hi).2, (hGet _ hj).2]
            exact congrArg (s(v, ·)) hij
          exact congrArg Fin.succ (equivT.injective (Subtype.ext hEqE))
    refine ⟨⟨⟨mapVert, fun {a b} hab ↦ ?_⟩, hInj⟩⟩
    rw [SimpleGraph.starGraph_adj] at hab
    rcases hab with ⟨hne, rfl | rfl⟩
    · induction b using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j =>
        have hjM := Finset.mem_inter.mp (hTSub (equivT j).2)
        have hEq := (hGet _ hjM.2).2
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, hInj.ne hne⟩
        simpa [mapVert, ← hEq] using hjM.1
    · induction a using Fin.cases with
      | zero => exact absurd rfl hne
      | succ i =>
        have hiM := Finset.mem_inter.mp (hTSub (equivT i).2)
        have hEq := (hGet _ hiM.2).2
        rw [SimpleGraph.fromEdgeSet_adj, Sym2.eq_swap]
        refine ⟨?_, hInj.ne hne⟩
        simpa [mapVert, ← hEq] using hiM.1

/-- Embedding `K_{1, n-1}` (`SimpleGraph.starGraph (0 : Fin n)`) into `fromEdgeSet S` is
equivalent to the existence of `v : Fin N` with `n - 1 ≤ colorDegree S v` (for `n ≥ 2`). -/
theorem mem_graphAchievementFamily_starGraph_iff {N n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Sym2 (Fin N))} :
    S ∈ graphAchievementFamily N (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ↔
      ∃ v : Fin N, n - 1 ≤ colorDegree S v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mem_graphAchievementFamily_starGraph_succ_iff (N := N) (n := m)

/-- Constructing a `SimpleGraph.Copy (pathGraph m) (fromEdgeSet S)` from an injective vertex
sequence `f : Fin m ↪ Fin N` whose consecutive pairs lie in `S`. -/
theorem copy_pathGraph_of_embedding {N m : ℕ} {S : Finset (Sym2 (Fin N))}
    (f : Fin m ↪ Fin N)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → s(f ⟨i, by omega⟩, f ⟨i + 1, hi⟩) ∈ S) :
    S ∈ graphAchievementFamily N (SimpleGraph.pathGraph m) := by
  rw [Combinatorics.mem_graphAchievementFamily_iff]
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩
  rw [SimpleGraph.pathGraph_adj] at huv
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, f.injective.ne (by rintro rfl; omega)⟩
  rcases huv with huv | hvu
  · have hMem := hadj u.1 (by omega)
    rwa [show (⟨u.1, by omega⟩ : Fin m) = u from Fin.ext rfl,
      show (⟨u.1 + 1, by omega⟩ : Fin m) = v from Fin.ext huv] at hMem
  · have hMem := hadj v.1 (by omega)
    rw [show (⟨v.1, by omega⟩ : Fin m) = v from Fin.ext rfl,
      show (⟨v.1 + 1, by omega⟩ : Fin m) = u from Fin.ext hvu, Sym2.eq_swap] at hMem
    exact hMem

/-- Any subgraph of `fromEdgeSet S` isomorphic to `SimpleGraph.pathGraph m` corresponds to an
injective embedding of `Fin m` into `Fin N` with consecutive edges in `S`. -/
theorem exists_embedding_of_mem_graphAchievementFamily_pathGraph {N m : ℕ}
    {S : Finset (Sym2 (Fin N))} (hS : S ∈ graphAchievementFamily N (SimpleGraph.pathGraph m)) :
    ∃ f : Fin m ↪ Fin N,
      ∀ i : ℕ, (hi : i + 1 < m) → s(f ⟨i, by omega⟩, f ⟨i + 1, hi⟩) ∈ S := by
  obtain ⟨c⟩ := Combinatorics.mem_graphAchievementFamily_iff.mp hS
  refine ⟨c.toEmbedding, fun i hi ↦ ?_⟩
  have hAdj : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))).Adj
      (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩) :=
    c.toHom.map_rel (by simp [SimpleGraph.pathGraph_adj])
  rw [SimpleGraph.fromEdgeSet_adj] at hAdj
  exact hAdj.1

/-- `P_3` (`SimpleGraph.pathGraph 3`) has `K_{1, 2}` as an isomorphic star representation. -/
def pathGraphThreeIsoStarGraph :
    SimpleGraph.pathGraph 3 ≃g SimpleGraph.starGraph (1 : Fin 3) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj]

end StarAndPath

end Papers.arxiv_2408_01479
