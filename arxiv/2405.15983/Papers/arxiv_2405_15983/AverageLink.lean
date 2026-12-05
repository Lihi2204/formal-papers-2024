module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "Hierarchical Clustering
   via Local Search", arXiv:2405.15983, https://arxiv.org/abs/2405.15983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15983.Defs
public import Papers.arxiv_2405_15983.LocalOptRevenue

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Average Link Trees are Locally Optimal

Formalization of Section 3 (Lemma 6, `lem:AL`, `main.tex:576-596`) and Fact 1
(`fact:MWavglink`, `main.tex:164-168`) of Hossein Jowhari, *Hierarchical Clustering via Local
Search* (`arXiv:2405.15983`).

## Main definitions

- `avgSim`: average pairwise similarity `w(A, B) / (|A| * |B|)` between two clusters
  (`main.tex:577`).
- `IsAverageLinkStep`, `AverageLinkFrom`, `singletonForest`, `IsAverageLinkTree`: relational
  specification of the agglomerative average link algorithm (`main.tex:577`).

## Main results

- `exists_averageLinkTree`: every nonempty dataset (`n > 0`) admits an average link HC tree.
- `averageLink_isLocallyOptimal`: Lemma 6 (`lem:AL`, `main.tex:579-582`), showing that every tree
  computed by the average link algorithm is locally optimal with respect to interchange operations.
- `averageLink_mwRevenue_ge`: Fact 1 (`fact:MWavglink`, `main.tex:164-168`, Moseley–Wang 2017),
  derived via `averageLink_isLocallyOptimal` and `locallyOptimal_mwRevenue_ge` (`main.tex:323`).
-/

public section

namespace Papers.arxiv_2405_15983

open scoped BigOperators

/-- Average similarity between two cluster trees `t₁` and `t₂`:
`sim(t₁, t₂) = w(leaves(t₁), leaves(t₂)) / (|t₁| * |t₂|)` (`main.tex:577`). -/
noncomputable def avgSim {α : Type*} [DecidableEq α] (w : α → α → ℝ)
    (t₁ t₂ : UnorderedBTree α) : ℝ :=
  cutWeight w t₁.leaves t₂.leaves / ((t₁.leafCount : ℝ) * (t₂.leafCount : ℝ))

theorem avgSim_eq_div {α : Type*} [DecidableEq α] (w : α → α → ℝ)
    (t₁ t₂ : UnorderedBTree α) :
    avgSim w t₁ t₂ =
      cutWeight w t₁.leaves t₂.leaves / ((t₁.leafCount : ℝ) * (t₂.leafCount : ℝ)) := by
  rfl

@[simp]
theorem avgSim_leaf_leaf {α : Type*} [DecidableEq α] (w : α → α → ℝ) (a b : α) :
    avgSim w (.leaf a) (.leaf b) = w a b := by
  simp [avgSim]

theorem avgSim_comm {α : Type*} [DecidableEq α] {w : α → α → ℝ} (hw : ∀ i j, w i j = w j i)
    (t₁ t₂ : UnorderedBTree α) : avgSim w t₁ t₂ = avgSim w t₂ t₁ := by
  simp only [avgSim, cutWeight_symm hw, mul_comm]

/-- One merge step of the agglomerative average link algorithm: merge two distinct clusters
`t₁, t₂ ∈ F` achieving maximum average similarity among all distinct pairs in `F`
(`main.tex:577`). -/
def IsAverageLinkStep {n : ℕ} (w : Fin n → Fin n → ℝ)
    (F F' : Finset (UnorderedBTree (Fin n))) : Prop :=
  ∃ t₁ ∈ F, ∃ t₂ ∈ F, t₁ ≠ t₂ ∧
    (∀ u ∈ F, ∀ v ∈ F, u ≠ v → avgSim w u v ≤ avgSim w t₁ t₂) ∧
    F' = insert (UnorderedBTree.node t₁ t₂) ((F.erase t₁).erase t₂)

theorem IsAverageLinkStep.intro {n : ℕ} {w : Fin n → Fin n → ℝ}
    {F F' : Finset (UnorderedBTree (Fin n))} {t₁ t₂ : UnorderedBTree (Fin n)}
    (ht₁ : t₁ ∈ F) (ht₂ : t₂ ∈ F) (hne : t₁ ≠ t₂)
    (hmax : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → avgSim w u v ≤ avgSim w t₁ t₂)
    (hF' : F' = insert (UnorderedBTree.node t₁ t₂) ((F.erase t₁).erase t₂)) :
    IsAverageLinkStep w F F' :=
  ⟨t₁, ht₁, t₂, ht₂, hne, hmax, hF'⟩

/-- `AverageLinkFrom w F T` holds when repeated average-link merges starting from forest `F`
terminate at the single tree `T`. -/
inductive AverageLinkFrom {n : ℕ} (w : Fin n → Fin n → ℝ) :
    Finset (UnorderedBTree (Fin n)) → UnorderedBTree (Fin n) → Prop
  | done (T : UnorderedBTree (Fin n)) : AverageLinkFrom w {T} T
  | step {F F' : Finset (UnorderedBTree (Fin n))} {T : UnorderedBTree (Fin n)} :
      IsAverageLinkStep w F F' → AverageLinkFrom w F' T → AverageLinkFrom w F T

/-- Initial forest of `n` singleton clusters `{leaf i | i : Fin n}`. -/
def singletonForest (n : ℕ) : Finset (UnorderedBTree (Fin n)) :=
  Finset.univ.image UnorderedBTree.leaf

theorem mem_singletonForest {n : ℕ} {t : UnorderedBTree (Fin n)} :
    t ∈ singletonForest n ↔ ∃ i : Fin n, UnorderedBTree.leaf i = t := by
  simp [singletonForest]

/-- `IsAverageLinkTree w T` asserts that the HC tree `T` is produced by the agglomerative
average link algorithm starting from the `n` singleton clusters (`main.tex:577`). -/
def IsAverageLinkTree {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) : Prop :=
  AverageLinkFrom w (singletonForest n) T.toUnorderedBTree

theorem isAverageLinkTree_iff {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) :
    IsAverageLinkTree w T ↔ AverageLinkFrom w (singletonForest n) T.toUnorderedBTree := by
  rfl

/-- Forest invariant maintained throughout agglomerative clustering: every tree has unique leaf
labels and distinct trees in the forest have pairwise disjoint leaf sets. -/
private def IsValidForest {n : ℕ} (F : Finset (UnorderedBTree (Fin n))) : Prop :=
  (∀ t ∈ F, t.IsUniqueLeaf) ∧ (F : Set (UnorderedBTree (Fin n))).PairwiseDisjoint
    UnorderedBTree.leaves

private theorem isValidForest_singletonForest (n : ℕ) : IsValidForest (singletonForest n) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨a, _, rfl⟩
    exact UnorderedBTree.isUniqueLeaf_leaf a
  · intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg UnorderedBTree.leaf h)
    change Disjoint (UnorderedBTree.leaf a).leaves (UnorderedBTree.leaf b).leaves
    simp [hab]

private theorem isValidForest_step {n : ℕ} {w : Fin n → Fin n → ℝ}
    {F F' : Finset (UnorderedBTree (Fin n))} (hF : IsValidForest F)
    (hstep : IsAverageLinkStep w F F') :
    IsValidForest F' ∧ F'.biUnion UnorderedBTree.leaves = F.biUnion UnorderedBTree.leaves ∧
      F'.card + 1 = F.card := by
  rcases hstep with ⟨t₁, ht₁, t₂, ht₂, hne, _, rfl⟩
  have hdisj₁₂ : Disjoint t₁.leaves t₂.leaves := hF.2 ht₁ ht₂ hne
  have hu₁₂ : (UnorderedBTree.node t₁ t₂).IsUniqueLeaf :=
    UnorderedBTree.isUniqueLeaf_node_iff.mpr ⟨hF.1 t₁ ht₁, hF.1 t₂ ht₂, hdisj₁₂⟩
  have hnotmem : UnorderedBTree.node t₁ t₂ ∉ (F.erase t₁).erase t₂ := by
    intro hmem
    have hmemF : UnorderedBTree.node t₁ t₂ ∈ F :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hne₁ : UnorderedBTree.node t₁ t₂ ≠ t₁ :=
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1
    have hdisj := hF.2 hmemF ht₁ hne₁
    obtain ⟨a, ha⟩ := t₁.leaves_nonempty
    exact Finset.disjoint_left.mp hdisj
      (by rw [UnorderedBTree.leaves_node]; exact Finset.mem_union_left _ ha) ha
  have hF' : IsValidForest (insert (UnorderedBTree.node t₁ t₂) ((F.erase t₁).erase t₂)) := by
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hu₁₂
      · exact hF.1 u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu'))
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu'
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
        · exact absurd rfl huv
        · have hvF : v ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv')
          have hv1 : v ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv')).1
          have hv2 : v ≠ t₂ := (Finset.mem_erase.mp hv').1
          change Disjoint (UnorderedBTree.node t₁ t₂).leaves v.leaves
          rw [UnorderedBTree.leaves_node]
          exact Finset.disjoint_union_left.mpr
            ⟨hF.2 ht₁ hvF hv1.symm, hF.2 ht₂ hvF hv2.symm⟩
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
        · have huF : u ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu')
          have hu1 : u ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu')).1
          have hu2 : u ≠ t₂ := (Finset.mem_erase.mp hu').1
          change Disjoint u.leaves (UnorderedBTree.node t₁ t₂).leaves
          rw [UnorderedBTree.leaves_node]
          exact Finset.disjoint_union_right.mpr
            ⟨hF.2 huF ht₁ hu1, hF.2 huF ht₂ hu2⟩
        · exact hF.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu'))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv')) huv
  have hbiUnion :
      (insert (UnorderedBTree.node t₁ t₂) ((F.erase t₁).erase t₂)).biUnion UnorderedBTree.leaves =
        F.biUnion UnorderedBTree.leaves := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨u, rfl | ⟨_, _, huF⟩, hx⟩
      · rw [UnorderedBTree.leaves_node] at hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact ⟨t₁, ht₁, hx₁⟩
        · exact ⟨t₂, ht₂, hx₂⟩
      · exact ⟨u, huF, hx⟩
    · rintro ⟨u, huF, hx⟩
      by_cases h1 : u = t₁
      · subst h1
        exact ⟨UnorderedBTree.node u t₂, Or.inl rfl,
          by rw [UnorderedBTree.leaves_node]; exact Finset.mem_union_left _ hx⟩
      · by_cases h2 : u = t₂
        · subst h2
          exact ⟨UnorderedBTree.node t₁ u, Or.inl rfl,
            by rw [UnorderedBTree.leaves_node]; exact Finset.mem_union_right _ hx⟩
        · exact ⟨u, Or.inr ⟨h2, h1, huF⟩, hx⟩
  have hcard : (insert (UnorderedBTree.node t₁ t₂) ((F.erase t₁).erase t₂)).card + 1 = F.card := by
    rw [Finset.card_insert_of_notMem hnotmem]
    have ht₂' : t₂ ∈ F.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, ht₂⟩
    have h1 := Finset.card_erase_add_one ht₁
    have h2 := Finset.card_erase_add_one ht₂'
    omega
  exact ⟨hF', hbiUnion, hcard⟩

private theorem averageLinkFrom_invariants {n : ℕ} {w : Fin n → Fin n → ℝ}
    {F : Finset (UnorderedBTree (Fin n))} {T : UnorderedBTree (Fin n)}
    (hF : IsValidForest F) (hal : AverageLinkFrom w F T) :
    T.IsUniqueLeaf ∧ T.leaves = F.biUnion UnorderedBTree.leaves ∧
      (∀ u ∈ F, T.HasSubtree u) := by
  induction hal with
  | done T =>
    refine ⟨hF.1 T (Finset.mem_singleton_self T), by simp, ?_⟩
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact .refl T
  | @step F F' T hstep hal' ih =>
    obtain ⟨hF', hbi, _⟩ := isValidForest_step hF hstep
    obtain ⟨hTu, hTleaves, hsub'⟩ := ih hF'
    refine ⟨hTu, hTleaves.trans hbi, ?_⟩
    rcases hstep with ⟨t₁, _, t₂, _, _, _, rfl⟩
    intro u hu
    by_cases h1 : u = t₁
    · subst h1
      have hnode := hsub' (UnorderedBTree.node u t₂) (Finset.mem_insert_self _ _)
      exact hnode.trans (.left (.refl u))
    · by_cases h2 : u = t₂
      · subst h2
        have hnode := hsub' (UnorderedBTree.node t₁ u) (Finset.mem_insert_self _ _)
        exact hnode.trans (.right (.refl u))
      · exact hsub' u (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩))

/-- Every nonempty dataset of size `n > 0` admits at least one HC tree produced by the
average link algorithm. -/
theorem exists_averageLinkTree {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ) :
    ∃ T : HCTree n, IsAverageLinkTree w T := by
  have hex : ∀ k : ℕ, ∀ F : Finset (UnorderedBTree (Fin n)),
      F.card = k → 0 < k → IsValidForest F → ∃ t, AverageLinkFrom w F t := by
    intro k
    induction k with
    | zero => intro _ _ hk _; omega
    | succ k ih =>
      intro F hcard _ hF
      rcases k with _ | k
      · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
        exact ⟨t, .done t⟩
      · have h2 : 1 < F.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        let pairs := (F.product F).filter (fun p ↦ p.1 ≠ p.2)
        have hp_ne : pairs.Nonempty :=
          ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
        obtain ⟨⟨t₁, t₂⟩, hmem, hmax⟩ := Finset.exists_max_image pairs
          (fun p ↦ avgSim w p.1 p.2) hp_ne
        have hmem' := Finset.mem_filter.mp hmem
        have hprod := Finset.mem_product.mp hmem'.1
        let F' := insert (UnorderedBTree.node t₁ t₂) ((F.erase t₁).erase t₂)
        have hstep : IsAverageLinkStep w F F' := by
          refine ⟨t₁, hprod.1, t₂, hprod.2, hmem'.2, ?_, rfl⟩
          intro u hu v hv huv
          exact hmax (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩)
        obtain ⟨hF', _, hcard'⟩ := isValidForest_step hF hstep
        obtain ⟨t, ht⟩ := ih F' (by omega) (Nat.succ_pos _) hF'
        exact ⟨t, .step hstep ht⟩
  have hcard_s : (singletonForest n).card = n := by
    rw [singletonForest, Finset.card_image_of_injective _ UnorderedBTree.leaf_injective,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨t, hal⟩ := hex n (singletonForest n) hcard_s hn (isValidForest_singletonForest n)
  obtain ⟨htu, htleaves, _⟩ := averageLinkFrom_invariants (isValidForest_singletonForest n) hal
  have huniv : t.leaves = Finset.univ := by
    rw [htleaves]
    ext a
    simp only [Finset.mem_biUnion, singletonForest, Finset.mem_image, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨UnorderedBTree.leaf a, ⟨a, rfl⟩, by simp⟩
  have hcount : t.leafCount = n := by
    rw [← htu.card_leaves, huniv, Finset.card_univ, Fintype.card_fin]
  exact ⟨⟨t, hcount, huniv⟩, hal⟩

/-- In a unique-leaf tree `T` containing a merge `node X C`, any subtree `u` of `T` that properly
contains `C` must also contain `node X C` (and hence `X`). -/
private theorem hasSubtree_parent_of_proper_super {α : Type*} [DecidableEq α]
    {T X C u : UnorderedBTree α} (hTu : T.IsUniqueLeaf)
    (hXC : T.HasSubtree (.node X C)) (hu : T.HasSubtree u)
    (huC : u.HasSubtree C) (hne : u ≠ C) :
    u.HasSubtree (.node X C) := by
  have hXCu : (UnorderedBTree.node X C).IsUniqueLeaf := hXC.isUniqueLeaf hTu
  have hXC_disj : Disjoint X.leaves C.leaves :=
    (UnorderedBTree.isUniqueLeaf_node_iff.mp hXCu).2.2
  rcases UnorderedBTree.HasSubtree.disjoint_or_subset hTu hu hXC with hdisj | hu_sub | hXC_sub
  · obtain ⟨a, ha⟩ := C.leaves_nonempty
    exact absurd (by rw [UnorderedBTree.leaves_node]; exact Finset.mem_union_right _ ha)
      (Finset.disjoint_left.mp hdisj (huC.leaves_subset ha))
  · exact hu_sub
  · rw [UnorderedBTree.HasSubtree.node_iff] at hXC_sub
    rcases hXC_sub with rfl | hXu | hCu
    · exact .refl _
    · obtain ⟨a, ha⟩ := C.leaves_nonempty
      exact absurd ha (Finset.disjoint_left.mp hXC_disj (hXu.leaves_subset (huC.leaves_subset ha)))
    · have hu_uniq : u.IsUniqueLeaf := hu.isUniqueLeaf hTu
      exact absurd (huC.eq_of_leaves_eq hu_uniq hCu.leaves_subset).symm hne

/-- Core induction for Lemma 6 (`lem:AL`, `main.tex:584-596`): every edge
`(node A B, node (node A B) C)` formed during `AverageLinkFrom w F T` satisfies both
local-optimality inequalities. -/
private theorem averageLinkFrom_localEdge {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {F : Finset (UnorderedBTree (Fin n))}
    {T : UnorderedBTree (Fin n)} (hF : IsValidForest F)
    (hal : AverageLinkFrom w F T) :
    ∀ A B C : UnorderedBTree (Fin n),
      T.HasSubtree (.node (.node A B) C) →
      (∀ u ∈ F, ¬ u.HasSubtree (.node A B)) →
      (A.leafCount : ℝ) * cutWeight w B.leaves C.leaves ≤
        (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves ∧
      (B.leafCount : ℝ) * cutWeight w A.leaves C.leaves ≤
        (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
  induction hal with
  | done T =>
    intro A B C hsub hnot
    exact absurd (hsub.trans (.left (.refl _))) (hnot T (Finset.mem_singleton_self T))
  | @step F F' T hstep hal' ih =>
    intro A B C hsub hnot
    obtain ⟨hF', hbi, _⟩ := isValidForest_step hF hstep
    obtain ⟨hTu, hTleaves, hFsub⟩ := averageLinkFrom_invariants hF (.step hstep hal')
    rcases hstep with ⟨t₁, ht₁, t₂, ht₂, hne, hmax, rfl⟩
    by_cases hcreated : (UnorderedBTree.node t₁ t₂).HasSubtree (.node A B)
    · -- `node A B` is created at this exact step, so `{A, B} = {t₁, t₂}`.
      rw [UnorderedBTree.HasSubtree.node_iff] at hcreated
      have hAB_eq : UnorderedBTree.node A B = UnorderedBTree.node t₁ t₂ := by
        rcases hcreated with heq | h1 | h2
        · exact heq
        · exact absurd h1 (hnot t₁ ht₁)
        · exact absurd h2 (hnot t₂ ht₂)
      have hAB_max : A ∈ F ∧ B ∈ F ∧ A ≠ B ∧
          (∀ u ∈ F, ∀ v ∈ F, u ≠ v → avgSim w u v ≤ avgSim w A B) := by
        rcases UnorderedBTree.node_eq_node_iff.mp hAB_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ht₁, ht₂, hne, hmax⟩
        · refine ⟨ht₂, ht₁, hne.symm, fun u hu v hv huv ↦ ?_⟩
          rw [avgSim_comm hw A B]
          exact hmax u hu v hv huv
      obtain ⟨hA_mem, hB_mem, _, hmaxAB⟩ := hAB_max
      -- Collect the active clusters `C₁, …, C_k ∈ F` whose leaves lie inside `C`.
      let FC := F.filter (fun u ↦ u.leaves ⊆ C.leaves)
      have hFC_disj : (FC : Set (UnorderedBTree (Fin n))).PairwiseDisjoint
          UnorderedBTree.leaves :=
        hF.2.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hFC_union : FC.biUnion UnorderedBTree.leaves = C.leaves := by
        ext x
        simp only [Finset.mem_biUnion, FC, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨_, huC⟩, hx⟩
          exact huC hx
        · intro hx
          have hxT : x ∈ F.biUnion UnorderedBTree.leaves := by
            rw [← hTleaves]
            exact (hsub.trans (.right (.refl C))).leaves_subset hx
          obtain ⟨u, huF, hxu⟩ := Finset.mem_biUnion.mp hxT
          have hu_sub_T : T.HasSubtree u := hFsub u huF
          have hC_sub_T : T.HasSubtree C := hsub.trans (.right (.refl C))
          have hu_sub_C : u.leaves ⊆ C.leaves := by
            rcases UnorderedBTree.HasSubtree.disjoint_or_subset hTu hu_sub_T hC_sub_T with
                hdisj | huC | hCu
            · exact absurd hx (Finset.disjoint_left.mp hdisj hxu)
            · by_cases heq : u = C
              · subst heq; exact Finset.Subset.rfl
              · have hpar := hasSubtree_parent_of_proper_super hTu hsub hu_sub_T huC heq
                exact absurd (hpar.trans (.left (.refl _))) (hnot u huF)
            · exact hCu.leaves_subset
          exact ⟨u, ⟨huF, hu_sub_C⟩, hxu⟩
      have hsub_u : (UnorderedBTree.node (.node A B) C).IsUniqueLeaf := hsub.isUniqueLeaf hTu
      obtain ⟨hABu, hCu, hAB_C⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hsub_u
      have hA_C : Disjoint A.leaves C.leaves :=
        hAB_C.mono_left (by rw [UnorderedBTree.leaves_node]; exact Finset.subset_union_left)
      have hB_C : Disjoint B.leaves C.leaves :=
        hAB_C.mono_left (by rw [UnorderedBTree.leaves_node]; exact Finset.subset_union_right)
      have hC_card : (C.leafCount : ℝ) = ∑ u ∈ FC, (u.leafCount : ℝ) := by
        have hnat : C.leafCount = ∑ u ∈ FC, u.leafCount := by
          rw [← hCu.card_leaves, ← hFC_union, Finset.card_biUnion hFC_disj]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          exact (hF.1 u (Finset.mem_filter.mp hu).1).card_leaves
        exact_mod_cast hnat
      have hBC_sum : cutWeight w B.leaves C.leaves = ∑ u ∈ FC, cutWeight w B.leaves u.leaves := by
        rw [← hFC_union, cutWeight_biUnion_right w B.leaves FC UnorderedBTree.leaves hFC_disj]
      have hAC_sum : cutWeight w A.leaves C.leaves = ∑ u ∈ FC, cutWeight w A.leaves u.leaves := by
        rw [← hFC_union, cutWeight_biUnion_right w A.leaves FC UnorderedBTree.leaves hFC_disj]
      have hA_pos : (0 : ℝ) < (A.leafCount : ℝ) := by exact_mod_cast A.leafCount_pos
      have hB_pos : (0 : ℝ) < (B.leafCount : ℝ) := by exact_mod_cast B.leafCount_pos
      have htermB : ∀ u ∈ FC,
          (A.leafCount : ℝ) * cutWeight w B.leaves u.leaves ≤
            (u.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
        intro u hu
        obtain ⟨huF, huC⟩ := Finset.mem_filter.mp hu
        have huB : B ≠ u := by
          rintro rfl
          obtain ⟨a, ha⟩ := B.leaves_nonempty
          exact Finset.disjoint_left.mp hB_C ha (huC ha)
        have hsim := hmaxAB B hB_mem u huF huB
        simp only [avgSim] at hsim
        rw [cutWeight_symm hw A.leaves B.leaves] at hsim
        have hu_pos : (0 : ℝ) < (u.leafCount : ℝ) := by exact_mod_cast u.leafCount_pos
        have hmul := mul_le_mul_of_nonneg_right hsim
          (show (0 : ℝ) ≤ (A.leafCount : ℝ) * (B.leafCount : ℝ) * (u.leafCount : ℝ) by positivity)
        have hl :
            cutWeight w B.leaves u.leaves / ((B.leafCount : ℝ) * (u.leafCount : ℝ)) *
              ((A.leafCount : ℝ) * (B.leafCount : ℝ) * (u.leafCount : ℝ)) =
            (A.leafCount : ℝ) * cutWeight w B.leaves u.leaves := by
          field_simp [hB_pos.ne', hu_pos.ne']
        have hr :
            cutWeight w B.leaves A.leaves / ((A.leafCount : ℝ) * (B.leafCount : ℝ)) *
              ((A.leafCount : ℝ) * (B.leafCount : ℝ) * (u.leafCount : ℝ)) =
            (u.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
          rw [cutWeight_symm hw B.leaves A.leaves]
          field_simp [hA_pos.ne', hB_pos.ne']
        linarith
      have htermA : ∀ u ∈ FC,
          (B.leafCount : ℝ) * cutWeight w A.leaves u.leaves ≤
            (u.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
        intro u hu
        obtain ⟨huF, huC⟩ := Finset.mem_filter.mp hu
        have huA : A ≠ u := by
          rintro rfl
          obtain ⟨a, ha⟩ := A.leaves_nonempty
          exact Finset.disjoint_left.mp hA_C ha (huC ha)
        have hsim := hmaxAB A hA_mem u huF huA
        simp only [avgSim] at hsim
        have hu_pos : (0 : ℝ) < (u.leafCount : ℝ) := by exact_mod_cast u.leafCount_pos
        have hmul := mul_le_mul_of_nonneg_right hsim
          (show (0 : ℝ) ≤ (A.leafCount : ℝ) * (B.leafCount : ℝ) * (u.leafCount : ℝ) by positivity)
        have hl :
            cutWeight w A.leaves u.leaves / ((A.leafCount : ℝ) * (u.leafCount : ℝ)) *
              ((A.leafCount : ℝ) * (B.leafCount : ℝ) * (u.leafCount : ℝ)) =
            (B.leafCount : ℝ) * cutWeight w A.leaves u.leaves := by
          field_simp [hA_pos.ne', hu_pos.ne']
        have hr :
            cutWeight w A.leaves B.leaves / ((A.leafCount : ℝ) * (B.leafCount : ℝ)) *
              ((A.leafCount : ℝ) * (B.leafCount : ℝ) * (u.leafCount : ℝ)) =
            (u.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
          field_simp [hA_pos.ne', hB_pos.ne']
        linarith
      refine ⟨?_, ?_⟩
      · rw [hBC_sum, hC_card, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_le_sum htermB
      · rw [hAC_sum, hC_card, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_le_sum htermA
    · -- `node A B` is not created at this step; recurse into the remaining steps.
      refine ih hF' A B C hsub fun u hu ↦ ?_
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hcreated
      · exact hnot u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu'))

/-- Lemma 6 (`lem:AL`, `main.tex:579-582`):
Let `T` be an HC tree computed by the average link algorithm for a symmetric similarity function
`w`. Then `T` is locally optimal with respect to the interchange operation. -/
theorem averageLink_isLocallyOptimal {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {T : HCTree n} (hAL : IsAverageLinkTree w T) :
    IsLocallyOptimal w T := by
  rw [isLocallyOptimal_iff hw T]
  refine LocalEdgeCondition.intro fun A B C hsub ↦ ?_
  refine averageLinkFrom_localEdge hw (isValidForest_singletonForest n) hAL A B C hsub ?_
  intro u hu hsubu
  rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
  rw [UnorderedBTree.HasSubtree.leaf_iff] at hsubu
  exact UnorderedBTree.leaf_ne_node a A B hsubu.symm

/-- Fact 1 (`fact:MWavglink`, `main.tex:164-168`; Moseley–Wang 2017):
Every HC tree `T` produced by the average link algorithm satisfies
`rev(T) ≥ ((n - 2) / 3) * ∑_{i < j} w(i, j)`. Proved here via Lemma 6 and the Main Theorem
(`main.tex:323`). -/
theorem averageLink_mwRevenue_ge {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {T : HCTree n} (hAL : IsAverageLinkTree w T) :
    mwRevenue w T ≥ ((n : ℝ) - 2) / 3 * totalWeight w :=
  locallyOptimal_mwRevenue_ge hw (averageLink_isLocallyOptimal hw hAL)

end Papers.arxiv_2405_15983
