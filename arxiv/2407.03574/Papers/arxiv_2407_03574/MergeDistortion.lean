module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Elizabeth Coda, "An
   Axiomatic Definition of Hierarchical Clustering", arXiv:2407.03574 (v1),
   https://arxiv.org/abs/2407.03574v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03574.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Topology.Continuum

/-!
# Merge Distortion Characterization and Level-Set Connected Components

Formalization of the general results of Appendix A of Ery Arias-Castro and
Elizabeth Coda, *An Axiomatic Definition of Hierarchical Clustering* (`arXiv:2407.03574v1`):

- Sufficient conditions for zero merge distortion
  $d_M((\mathcal{C}, h_f), (\mathcal{H}_f, h_f)) = 0$ via removing Hartigan clusters across a
  threshold set with empty interior and inserting cluster trees of individual level sets
  $\{f = \lambda_j\}$ (`modifiedDendrogram`, `isClusterTreeOf_modify`,
  `mergeDistortion_eq_zero_of_modify`);
- Closed cluster trees (`IsClosedClusterTree`), nested intersection and attained-infimum union
  closure in Hartigan trees (`hartiganTree_sInter_mem`, `hartiganTree_sUnion_mem_of_attained`), and
  attainment of merge heights (`exists_cluster_eq_mergeHeight_of_isClosed`);
- Disjoint-or-nested relation between connected components of $\{f > s\}$ and $\{f \ge t\}$
  (`strictUpperLevelSet_cc_disjoint_or_nested`);
- Modes (`IsMode`), existence of modes in isolated components of upper level sets
  (`exists_mode_in_component_of_isOpen`, `exists_mode_in_component_of_finite`), and unique component
  decay (`HasUniqueUpperComponentDecay`, `finite_components_of_modes`,
  `hasUniqueUpperComponentDecay_of_locally_finite_modes`);
- Necessary structure of closed cluster trees at zero merge distortion from $\mathcal{H}_f$
  (`hartiganTree_subset_of_mergeDistortion_eq_zero`,
  `strictUpperLevelSet_cc_subset_of_mergeDistortion_eq_zero`,
  `strictUpperLevelSet_inter_eq_sUnion_cc_of_mergeDistortion_eq_zero`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2407_03574.modifiedDendrogram`,
  `Papers.arxiv_2407_03574.isClusterTreeOf_modify`,
  `Papers.arxiv_2407_03574.mergeDistortion_eq_zero_of_modify`
- `Papers.arxiv_2407_03574.IsClosedClusterTree`,
  `Papers.arxiv_2407_03574.exists_cluster_eq_mergeHeight_of_isClosed`
- `Papers.arxiv_2407_03574.strictUpperLevelSet_cc_disjoint_or_nested`
- `Papers.arxiv_2407_03574.IsMode`,
  `Papers.arxiv_2407_03574.exists_mode_in_component_of_isOpen`,
  `Papers.arxiv_2407_03574.HasUniqueUpperComponentDecay`,
  `Papers.arxiv_2407_03574.finite_components_of_modes`,
  `Papers.arxiv_2407_03574.hasUniqueUpperComponentDecay_of_locally_finite_modes`
- `Papers.arxiv_2407_03574.hartiganTree_subset_of_mergeDistortion_eq_zero`,
  `Papers.arxiv_2407_03574.strictUpperLevelSet_cc_subset_of_mergeDistortion_eq_zero`

## Source correspondence (`main.tex`, `arXiv:2407.03574v1`)

- Proposition 3: `isClusterTreeOf_modify`,
  `mergeDistortion_eq_zero_of_modify`
- Lemma 2: `IsClosedClusterTree`,
  `exists_cluster_eq_mergeHeight_of_isClosed`
- Lemma 3: `strictUpperLevelSet_cc_disjoint_or_nested`
- Lemma 4: `IsMode`, `exists_mode_in_component_of_isOpen`,
  `exists_mode_in_component_of_finite`
- Lemma 5: `HasUniqueUpperComponentDecay`, `finite_components_of_modes`,
  `hasUniqueUpperComponentDecay_of_locally_finite_modes`
- Proposition 4: `hartiganTree_subset_of_mergeDistortion_eq_zero`,
  `strictUpperLevelSet_cc_subset_of_mergeDistortion_eq_zero`
-/

public section

namespace Papers.arxiv_2407_03574

/-! ### Sufficient Condition for Zero Merge Distortion (Proposition 3) -/

section SufficientZeroDistortion

variable {α : Type*} [TopologicalSpace α]

/-- Equip any cluster tree $\mathcal{C}$ of $\mathrm{supp}(f)$ for a non-negative function
$f$ with the canonical Hartigan height function $h_f(C) = \inf_{x \in C} f(x)$. -/
noncomputable def modifiedDendrogram (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (𝒞 : Set (Set α)) (h𝒞 : IsClusterTreeOf f 𝒞) : Dendrogram (tsupport f) where
  clusters := 𝒞
  height := hartiganHeight f
  isClusterTree := isClusterTreeOf_iff.mp h𝒞
  antitoneOn := fun _ h₁ _ _ hsub =>
    hartiganHeight_anti hf (h𝒞.isConnected h₁).nonempty hsub

@[simp]
lemma modifiedDendrogram_clusters (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (𝒞 : Set (Set α)) (h𝒞 : IsClusterTreeOf f 𝒞) :
    (modifiedDendrogram f hf 𝒞 h𝒞).clusters = 𝒞 := by rfl

@[simp]
lemma modifiedDendrogram_height (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (𝒞 : Set (Set α)) (h𝒞 : IsClusterTreeOf f 𝒞) :
    (modifiedDendrogram f hf 𝒞 h𝒞).height = hartiganHeight f := by rfl

/-- Zero merge distortion implies pointwise equality of merge heights. -/
lemma mergeHeight_eq_of_mergeDistortion_eq_zero {X Y : Set α}
    (D₁ : Dendrogram X) (D₂ : Dendrogram Y)
    (hbdd : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D₁ p.1 p.2 - mergeHeight D₂ p.1 p.2|))
    (hdist : mergeDistortion D₁ D₂ = 0) (x y : α) :
    mergeHeight D₁ x y = mergeHeight D₂ x y := by
  have hle : |mergeHeight D₁ x y - mergeHeight D₂ x y| ≤ mergeDistortion D₁ D₂ := by
    rw [mergeDistortion_def]
    exact le_csSup hbdd ⟨(x, y), rfl⟩
  rw [hdist] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Every connected component of a closed set is closed in the ambient topological space. -/
lemma isClosed_connectedComponentIn_of_isClosed {S : Set α} (hS : IsClosed S) (x : α) :
    IsClosed (connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · simp only [connectedComponentIn, hx, ↓reduceDIte]
    exact hS.isClosedMap_subtype_val _ isClosed_connectedComponent
  · simp only [connectedComponentIn, hx, ↓reduceDIte]
    exact isClosed_empty

/-- Every connected component $C \in \mathcal{H}_f$ is also a connected component of the upper
level set at its own Hartigan height $h_f(C) = \inf_{x \in C} f(x)$. -/
lemma hartigan_cluster_eq_connectedComponentIn_height {f : α → ℝ} {C : Set α}
    (hC : C ∈ hartiganTree f) {x : α} (hx : x ∈ C) :
    0 < hartiganHeight f C ∧
      C = connectedComponentIn (upperLevelSet f (hartiganHeight f C)) x := by
  rw [mem_hartiganTree] at hC
  rcases hC with ⟨lam, hlam, x₀, hx₀, rfl⟩
  have hconn := isConnected_connectedComponentIn_iff.mpr hx₀
  have hlam_le : lam ≤ hartiganHeight f (connectedComponentIn (upperLevelSet f lam) x₀) :=
    le_hartiganHeight_of_subset_upperLevelSet hconn.nonempty
      (connectedComponentIn_subset (upperLevelSet f lam) x₀)
  refine ⟨hlam.trans_le hlam_le, Set.Subset.antisymm ?_ ?_⟩
  · refine hconn.isPreconnected.subset_connectedComponentIn hx (fun z hz => ?_)
    have hb : BddBelow (f '' connectedComponentIn (upperLevelSet f lam) x₀) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hlamw : lam ≤ f w :=
        mem_upperLevelSet.mp (connectedComponentIn_subset (upperLevelSet f lam) x₀ hw)
      exact hlam.le.trans hlamw
    rw [mem_upperLevelSet, hartiganHeight_def]
    exact csInf_le hb (Set.mem_image_of_mem f hz)
  · exact (connectedComponentIn_mono x (upperLevelSet_anti hlam_le)).trans_eq
      (connectedComponentIn_eq hx).symm

/-- First part of Proposition 3: removing arbitrary clusters
$\mathcal{R}$ from $\mathcal{H}_f$ and inserting cluster trees $\mathcal{S}_j$ of distinct
positive level sets $\{f = \lambda_j\}$ yields a valid cluster tree of $\mathrm{supp}(f)$. -/
theorem isClusterTreeOf_modify {f : α → ℝ} (ℛ : Set (Set α))
    {J : Type*} (lamJ : J → ℝ) (hinj : Function.Injective lamJ) (hlamJ : ∀ j, 0 < lamJ j)
    (𝒮 : J → Set (Set α)) (h𝒮 : ∀ j, IsClusterTree (levelSet f (lamJ j)) (𝒮 j)) :
    IsClusterTreeOf f ((hartiganTree f \ ℛ) ∪ ⋃ j, 𝒮 j) := by
  rw [isClusterTreeOf_iff, isClusterTree_iff]
  refine ⟨?_, ?_⟩
  · rintro C (hC | hC)
    · exact ⟨(isClusterTree_hartiganTree f).subset hC.1,
        (isClusterTree_hartiganTree f).isConnected hC.1⟩
    · rcases Set.mem_iUnion.mp hC with ⟨j, hCj⟩
      refine ⟨fun z hz => subset_tsupport f ?_, (h𝒮 j).isConnected hCj⟩
      have hfz : f z = lamJ j := mem_levelSet.mp ((h𝒮 j).subset hCj hz)
      rw [Function.mem_support, hfz]
      exact ne_of_gt (hlamJ j)
  · have hcross : ∀ (C : Set α) (_ : C ∈ hartiganTree f) (j : J) (S : Set α) (_ : S ∈ 𝒮 j),
        Disjoint S C ∨ S ⊆ C ∨ C ⊆ S := by
      intro C hC j S hSj
      rw [mem_hartiganTree] at hC
      rcases hC with ⟨lam, hlam, xC, hxC, rfl⟩
      have hSconn := (h𝒮 j).isConnected hSj
      rcases hSconn.nonempty with ⟨xS, hxS⟩
      let Cj := connectedComponentIn (upperLevelSet f (lamJ j)) xS
      have hSCj : S ⊆ Cj := hSconn.isPreconnected.subset_connectedComponentIn hxS
        ((h𝒮 j).subset hSj |>.trans (levelSet_subset_upperLevelSet f (lamJ j)))
      have hCj_mem : Cj ∈ hartiganTree f :=
        connectedComponentIn_mem_hartiganTree (hlamJ j)
          (levelSet_subset_upperLevelSet f _ ((h𝒮 j).subset hSj hxS))
      have hC_mem : connectedComponentIn (upperLevelSet f lam) xC ∈ hartiganTree f :=
        connectedComponentIn_mem_hartiganTree hlam hxC
      rcases lt_trichotomy lam (lamJ j) with hlt | heq | hgt
      · rcases (isClusterTree_iff.mp (isClusterTreeOf_iff.mp (isClusterTree_hartiganTree f))).2
            _ hC_mem _ hCj_mem with hdisj | hsub | hsup
        · exact Or.inl (hdisj.symm.mono_left hSCj)
        · have hC_eq_Cj : connectedComponentIn (upperLevelSet f lam) xC = Cj := by
            apply Set.Subset.antisymm hsub
            have hxC_Cj : xC ∈ Cj := hsub (mem_connectedComponentIn hxC)
            calc
              Cj = connectedComponentIn (upperLevelSet f (lamJ j)) xC :=
                connectedComponentIn_eq hxC_Cj
              _ ⊆ connectedComponentIn (upperLevelSet f lam) xC :=
                connectedComponentIn_mono xC (upperLevelSet_anti hlt.le)
          exact Or.inr (Or.inl (hC_eq_Cj ▸ hSCj))
        · exact Or.inr (Or.inl (hSCj.trans hsup))
      · subst heq
        by_cases hdisj : Disjoint Cj (connectedComponentIn (upperLevelSet f (lamJ j)) xC)
        · exact Or.inl (hdisj.mono_left hSCj)
        · rcases Set.not_disjoint_iff.mp hdisj with ⟨z, hz1, hz2⟩
          exact Or.inr (Or.inl (((connectedComponentIn_eq hz1).trans
            (connectedComponentIn_eq hz2).symm) ▸ hSCj))
      · left
        rw [Set.disjoint_left]
        intro z hzS hzC
        have h1 : f z = lamJ j := mem_levelSet.mp ((h𝒮 j).subset hSj hzS)
        have h2 : lam ≤ f z := mem_upperLevelSet.mp (connectedComponentIn_subset _ xC hzC)
        linarith
    rintro C₁ (hC₁ | hC₁) C₂ (hC₂ | hC₂)
    · exact (isClusterTree_iff.mp (isClusterTreeOf_iff.mp (isClusterTree_hartiganTree f))).2
        C₁ hC₁.1 C₂ hC₂.1
    · rcases Set.mem_iUnion.mp hC₂ with ⟨j, hCj⟩
      rcases hcross C₁ hC₁.1 j C₂ hCj with hdisj | hsub | hsup
      · exact Or.inl hdisj.symm
      · exact Or.inr (Or.inr hsub)
      · exact Or.inr (Or.inl hsup)
    · rcases Set.mem_iUnion.mp hC₁ with ⟨j, hCj⟩
      exact hcross C₂ hC₂.1 j C₁ hCj
    · rcases Set.mem_iUnion.mp hC₁ with ⟨j, hCj⟩
      rcases Set.mem_iUnion.mp hC₂ with ⟨k, hCk⟩
      by_cases hjk : j = k
      · subst hjk; exact (isClusterTree_iff.mp (h𝒮 j)).2 C₁ hCj C₂ hCk
      · left
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        exact hjk (hinj ((mem_levelSet.mp ((h𝒮 j).subset hCj hz₁)).symm.trans
          (mem_levelSet.mp ((h𝒮 k).subset hCk hz₂))))

/-- Proposition 3: if $\mathcal{R} \subseteq \mathcal{H}_f$ only
removes components across a threshold set $\Lambda$ with empty interior and $\mathcal{S}_j$ are
cluster trees of distinct positive level sets $\{f = \lambda_j\}$, then
$\mathcal{C} = (\mathcal{H}_f \setminus \mathcal{R}) \cup \bigcup_j \mathcal{S}_j$ has zero merge
distortion to $\mathcal{H}_f$. -/
theorem mergeDistortion_eq_zero_of_modify {f : α → ℝ} (_hcont : Continuous f)
    (hf : ∀ x, 0 ≤ f x) (hbdd : BddAbove (Set.range f))
    {ℛ : Set (Set α)} (_hℛsub : ℛ ⊆ hartiganTree f)
    (hℛ : interior {lam : ℝ | 0 < lam ∧ ∃ C ∈ ℛ, ∃ x ∈ upperLevelSet f lam,
      C = connectedComponentIn (upperLevelSet f lam) x} = ∅)
    {J : Type*} {lamJ : J → ℝ} (hinj : Function.Injective lamJ) (hlamJ : ∀ j, 0 < lamJ j)
    {𝒮 : J → Set (Set α)} (h𝒮 : ∀ j, IsClusterTree (levelSet f (lamJ j)) (𝒮 j)) :
    mergeDistortion
      (modifiedDendrogram f hf ((hartiganTree f \ ℛ) ∪ ⋃ j, 𝒮 j)
        (isClusterTreeOf_modify ℛ lamJ hinj hlamJ 𝒮 h𝒮))
      (hartiganDendrogram f hf) = 0 := by
  let D := modifiedDendrogram f hf ((hartiganTree f \ ℛ) ∪ ⋃ j, 𝒮 j)
    (isClusterTreeOf_modify ℛ lamJ hinj hlamJ 𝒮 h𝒮)
  let H := hartiganDendrogram f hf
  change mergeDistortion D H = 0
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    have hbddD : ∀ x y : α,
        BddAbove {r : ℝ | ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ r = D.height C} := by
      intro x y
      refine ⟨sSup (Set.range f), ?_⟩
      rintro _ ⟨C, _, hxC, _, rfl⟩
      dsimp only [D]
      rw [modifiedDendrogram_height, hartiganHeight_def]
      exact (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩
        (Set.mem_image_of_mem f hxC)).trans (le_csSup hbdd ⟨x, rfl⟩)
    have hm_eq : ∀ x y : α, mergeHeight D x y = mergeHeight H x y := by
      intro x y
      apply le_antisymm
      · rw [mergeHeight_def]
        set SD := {r : ℝ | ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ r = D.height C}
        by_cases hSD : SD.Nonempty
        · refine csSup_le hSD ?_
          rintro _ ⟨C, (hC | hC), hx, hy, rfl⟩
          · dsimp only [D]
            rw [modifiedDendrogram_height, ← hartiganDendrogram_height f hf]
            exact le_mergeHeight H (hartigan_height_set_bddAbove hf x y)
              (by rw [hartiganDendrogram_clusters]; exact hC.1) hx hy
          · rcases Set.mem_iUnion.mp hC with ⟨j, hCj⟩
            have hCconn := (h𝒮 j).isConnected hCj
            have hCsub : C ⊆ levelSet f (lamJ j) := (h𝒮 j).subset hCj
            have hC_height : hartiganHeight f C = lamJ j := by
              rw [hartiganHeight_def]
              exact le_antisymm
                (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩
                  ⟨x, hx, mem_levelSet.mp (hCsub hx)⟩)
                (le_csInf (hCconn.nonempty.image f)
                  (by rintro _ ⟨z, hz, rfl⟩; exact ge_of_eq (mem_levelSet.mp (hCsub hz))))
            let Cj := connectedComponentIn (upperLevelSet f (lamJ j)) x
            have hCj_mem : Cj ∈ hartiganTree f :=
              connectedComponentIn_mem_hartiganTree (hlamJ j)
                (levelSet_subset_upperLevelSet f _ (hCsub hx))
            have hCCj : C ⊆ Cj := hCconn.isPreconnected.subset_connectedComponentIn hx
              (hCsub.trans (levelSet_subset_upperLevelSet f _))
            have hCj_height : lamJ j ≤ hartiganHeight f Cj :=
              le_hartiganHeight_of_subset_upperLevelSet
                ((isClusterTree_hartiganTree f).isConnected hCj_mem).nonempty
                (connectedComponentIn_subset _ x)
            calc
              D.height C = lamJ j := hC_height
              _ ≤ hartiganHeight f Cj := hCj_height
              _ ≤ mergeHeight H x y := by
                rw [← hartiganDendrogram_height f hf]
                exact le_mergeHeight H (hartigan_height_set_bddAbove hf x y)
                  (by rw [hartiganDendrogram_clusters]; exact hCj_mem) (hCCj hx) (hCCj hy)
        · rw [Set.not_nonempty_iff_eq_empty] at hSD
          simp only [SD, hSD, Real.sSup_empty]
          exact mergeHeight_hartiganDendrogram_nonneg hf x y
      · rcases eq_or_lt_of_le (mergeHeight_hartiganDendrogram_nonneg hf x y) with hlam0 | hlam_pos
        · change mergeHeight H x y ≤ mergeHeight D x y
          rw [← hlam0]
          set SD := {r : ℝ | ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ r = D.height C}
          by_cases hSD : SD.Nonempty
          · rcases hSD with ⟨r, C, hC, hx, hy, rfl⟩
            exact (hartiganHeight_nonneg hf C).trans (le_mergeHeight D (hbddD x y) hC hx hy)
          · rw [Set.not_nonempty_iff_eq_empty] at hSD
            simp [mergeHeight_def, SD, hSD]
        · set lam := mergeHeight H x y
          refine le_of_forall_pos_le_add fun eps heps => ?_
          let Λ := {t : ℝ | 0 < t ∧ ∃ C ∈ ℛ, ∃ z ∈ upperLevelSet f t,
            C = connectedComponentIn (upperLevelSet f t) z}
          have hne_open : (Set.Ioo (max 0 (lam - eps)) lam).Nonempty :=
            ⟨(max 0 (lam - eps) + lam) / 2, by
              have hlt : max 0 (lam - eps) < lam := max_lt hlam_pos (sub_lt_self lam heps)
              constructor <;> linarith⟩
          have hnot_sub : ¬ (Set.Ioo (max 0 (lam - eps)) lam ⊆ Λ) := by
            intro hsub
            have hmem := mem_interior.mpr ⟨Set.Ioo (max 0 (lam - eps)) lam, hsub, isOpen_Ioo,
              hne_open.some_mem⟩
            rw [hℛ] at hmem
            exact hmem
          rcases Set.not_subset.mp hnot_sub with ⟨t, htIoo, htΛ⟩
          have ht_pos : 0 < t := (le_max_left 0 (lam - eps)).trans_lt htIoo.1
          have hSH : {r : ℝ | ∃ C ∈ H.clusters, x ∈ C ∧ y ∈ C ∧ r = H.height C}.Nonempty := by
            by_contra hne
            rw [Set.not_nonempty_iff_eq_empty] at hne
            have : mergeHeight H x y = 0 := by simp [mergeHeight_def, hne]
            linarith
          have hlt_sSup : t < sSup {r : ℝ | ∃ C ∈ H.clusters, x ∈ C ∧ y ∈ C ∧ r = H.height C} := by
            rw [← mergeHeight_def]; exact htIoo.2
          rcases exists_lt_of_lt_csSup hSH hlt_sSup with ⟨r, ⟨C', hC', hx', hy', rfl⟩, htr⟩
          have hC'sub : C' ⊆ upperLevelSet f t := fun z hz => by
            rw [mem_upperLevelSet]
            have htr' : t < hartiganHeight f C' := by
              rw [← hartiganDendrogram_height f hf]; exact htr
            rw [hartiganHeight_def] at htr'
            exact htr'.le.trans
              (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩ (Set.mem_image_of_mem f hz))
          let Ct := connectedComponentIn (upperLevelSet f t) x
          have hCt_mem : Ct ∈ D.clusters :=
            Or.inl ⟨connectedComponentIn_mem_hartiganTree ht_pos (hC'sub hx'),
              fun hCtℛ => htΛ ⟨ht_pos, Ct, hCtℛ, x, hC'sub hx', rfl⟩⟩
          have hC'Ct : C' ⊆ Ct := by
            have hC'_conn := (isClusterTree_hartiganTree f).isConnected
              (by rw [← hartiganDendrogram_clusters f hf]; exact hC')
            exact hC'_conn.isPreconnected.subset_connectedComponentIn hx' hC'sub
          have ht_le_Ct : t ≤ D.height Ct := le_hartiganHeight_of_subset_upperLevelSet
            (isConnected_connectedComponentIn_iff.mpr (hC'sub hx')).nonempty
            (connectedComponentIn_subset _ x)
          have hle_mD : t ≤ mergeHeight D x y :=
            ht_le_Ct.trans (le_mergeHeight D (hbddD x y) hCt_mem
              (mem_connectedComponentIn (hC'sub hx')) (hC'Ct hy'))
          have hsub_le : lam - eps ≤ t := (le_max_right 0 (lam - eps)).trans htIoo.1.le
          linarith
    rw [mergeDistortion_def]
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨(x₀, x₀), by simp [hm_eq]⟩⟩ ?_
      rintro _ ⟨p, rfl⟩; simp [hm_eq]
    · exact (abs_nonneg _).trans
        (le_csSup ⟨0, by rintro _ ⟨p, rfl⟩; simp [hm_eq]⟩ ⟨(x₀, x₀), rfl⟩)
  · rw [not_nonempty_iff] at hα
    simp [mergeDistortion_def, Set.range_eq_empty]

end SufficientZeroDistortion

/-! ### Closed Cluster Trees and Merge-Height Attainment (Lemma 2) -/

section ClosedClusterTree

variable {α : Type*} [TopologicalSpace α]

/-- A dendrogram $(\mathcal{C}, h)$ is closed (Appendix A) if for every nonempty nested
subcollection $\mathcal{S} \subseteq \mathcal{C}$, $\bigcap_{C \in \mathcal{S}} C \in \mathcal{C}$,
and whenever $\inf_{C \in \mathcal{S}} h(C) > 0$, $\bigcup_{C \in \mathcal{S}} C \in \mathcal{C}$.
-/
def IsClosedClusterTree {X : Set α} (D : Dendrogram X) : Prop :=
  ∀ 𝒮 : Set (Set α), 𝒮.Nonempty → 𝒮 ⊆ D.clusters →
    (∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) →
      (⋂₀ 𝒮) ∈ D.clusters ∧
        ((∃ δ > (0 : ℝ), ∀ C ∈ 𝒮, δ ≤ D.height C) → (⋃₀ 𝒮) ∈ D.clusters)

lemma isClosedClusterTree_def {X : Set α} (D : Dendrogram X) :
    IsClosedClusterTree D =
      (∀ 𝒮 : Set (Set α), 𝒮.Nonempty → 𝒮 ⊆ D.clusters →
        (∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) →
          (⋂₀ 𝒮) ∈ D.clusters ∧
            ((∃ δ > (0 : ℝ), ∀ C ∈ 𝒮, δ ≤ D.height C) → (⋃₀ 𝒮) ∈ D.clusters)) := by rfl

lemma isClosedClusterTree_iff {X : Set α} {D : Dendrogram X} :
    IsClosedClusterTree D ↔
      ∀ 𝒮 : Set (Set α), 𝒮.Nonempty → 𝒮 ⊆ D.clusters →
        (∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) →
          (⋂₀ 𝒮) ∈ D.clusters ∧
            ((∃ δ > (0 : ℝ), ∀ C ∈ 𝒮, δ ≤ D.height C) → (⋃₀ 𝒮) ∈ D.clusters) := Iff.rfl

/-- Every finite dendrogram is a closed cluster tree (Lemma 2). -/
theorem isClosedClusterTree_of_finite {X : Set α} (D : Dendrogram X)
    (hfin : D.clusters.Finite) : IsClosedClusterTree D := by
  classical
  rw [isClosedClusterTree_iff]
  intro 𝒮 h𝒮_ne h𝒮_sub h𝒮_nested
  have h𝒮_fin : 𝒮.Finite := hfin.subset h𝒮_sub
  have hex_minmax : ∀ {F : Finset (Set α)}, F.Nonempty →
      (∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) →
      (∃ C_min ∈ F, ∀ C ∈ F, C_min ⊆ C) ∧ (∃ C_max ∈ F, ∀ C ∈ F, C ⊆ C_max) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro hne; simp at hne
    | @insert a s _ ih =>
      intro _ hnest
      by_cases hs_ne : s.Nonempty
      · rcases ih hs_ne (fun C₁ h₁ C₂ h₂ => hnest C₁ (Finset.mem_insert_of_mem h₁) C₂
            (Finset.mem_insert_of_mem h₂)) with ⟨⟨cmin, hcmin, hmin⟩, ⟨cmax, hcmax, hmax⟩⟩
        have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
        refine ⟨?_, ?_⟩
        · rcases hnest a ha_mem cmin (Finset.mem_insert_of_mem hcmin) with h1 | h2
          · refine ⟨a, ha_mem, fun C hC => ?_⟩
            rcases Finset.mem_insert.mp hC with rfl | hCs
            · exact Set.Subset.rfl
            · exact h1.trans (hmin C hCs)
          · refine ⟨cmin, Finset.mem_insert_of_mem hcmin, fun C hC => ?_⟩
            rcases Finset.mem_insert.mp hC with rfl | hCs
            · exact h2
            · exact hmin C hCs
        · rcases hnest a ha_mem cmax (Finset.mem_insert_of_mem hcmax) with h1 | h2
          · refine ⟨cmax, Finset.mem_insert_of_mem hcmax, fun C hC => ?_⟩
            rcases Finset.mem_insert.mp hC with rfl | hCs
            · exact h1
            · exact hmax C hCs
          · refine ⟨a, ha_mem, fun C hC => ?_⟩
            rcases Finset.mem_insert.mp hC with rfl | hCs
            · exact Set.Subset.rfl
            · exact (hmax C hCs).trans h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
        subst hs_ne
        exact ⟨⟨a, Finset.mem_singleton_self a, fun _ hC => (Finset.mem_singleton.mp hC).symm.le⟩,
          ⟨a, Finset.mem_singleton_self a, fun _ hC => (Finset.mem_singleton.mp hC).le⟩⟩
  let F := h𝒮_fin.toFinset
  have hF_ne : F.Nonempty := h𝒮_fin.toFinset_nonempty.mpr h𝒮_ne
  have hF_nest : ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ := fun C₁ h₁ C₂ h₂ =>
    h𝒮_nested C₁ (h𝒮_fin.mem_toFinset.mp h₁) C₂ (h𝒮_fin.mem_toFinset.mp h₂)
  rcases hex_minmax hF_ne hF_nest with ⟨⟨cmin, hcmin, hmin⟩, ⟨cmax, hcmax, hmax⟩⟩
  have hcmin' : cmin ∈ 𝒮 := h𝒮_fin.mem_toFinset.mp hcmin
  have hcmax' : cmax ∈ 𝒮 := h𝒮_fin.mem_toFinset.mp hcmax
  refine ⟨?_, fun _ => ?_⟩
  · have hinter : ⋂₀ 𝒮 = cmin := Set.Subset.antisymm (Set.sInter_subset_of_mem hcmin')
      (Set.subset_sInter fun C hC => hmin C (h𝒮_fin.mem_toFinset.mpr hC))
    exact hinter ▸ h𝒮_sub hcmin'
  · have hunion : ⋃₀ 𝒮 = cmax := Set.Subset.antisymm
      (Set.sUnion_subset fun C hC => hmax C (h𝒮_fin.mem_toFinset.mpr hC))
      (Set.subset_sUnion_of_mem hcmax')
    exact hunion ▸ h𝒮_sub hcmax'

/-- In a Hausdorff space, if all positive upper level sets of a continuous non-negative function
$f$ are compact, then $\mathcal{H}_f$ is closed under nonempty nested intersections. -/
theorem hartiganTree_sInter_mem [T2Space α] {f : α → ℝ} (hcont : Continuous f)
    (hf : ∀ x, 0 ≤ f x) (hcomp : ∀ lam > 0, IsCompact (upperLevelSet f lam))
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Nonempty) (hsub : 𝒮 ⊆ hartiganTree f)
    (hnested : ∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) :
    (⋂₀ 𝒮) ∈ hartiganTree f := by
  have hcompact_mem : ∀ C ∈ 𝒮, IsCompact C ∧ C.Nonempty := by
    intro C hC
    have hCm := hsub hC
    rw [mem_hartiganTree] at hCm
    rcases hCm with ⟨lam, hlam, x, hx, rfl⟩
    have hup_cl : IsClosed (upperLevelSet f lam) := by
      rw [upperLevelSet_def]; exact isClosed_Ici.preimage hcont
    have hcl := isClosed_connectedComponentIn_of_isClosed hup_cl x
    exact ⟨(hcomp lam hlam).of_isClosed_subset hcl (connectedComponentIn_subset _ x),
      ⟨x, mem_connectedComponentIn hx⟩⟩
  have : Nonempty 𝒮 := h𝒮.to_subtype
  have hdir : Directed (· ⊇ ·) (fun C : 𝒮 => C.1) := fun C₁ C₂ =>
    (hnested C₁.1 C₁.2 C₂.1 C₂.2).elim (fun h => ⟨C₁, Set.Subset.rfl, h⟩)
      (fun h => ⟨C₂, h, Set.Subset.rfl⟩)
  have heq_iInter : ⋂₀ 𝒮 = ⋂ C : 𝒮, C.1 := by ext z; simp
  have hinter_ne : (⋂₀ 𝒮).Nonempty := by
    rw [heq_iInter]
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun C : 𝒮 => C.1) hdir
      (fun C => (hcompact_mem C.1 C.2).2) (fun C => (hcompact_mem C.1 C.2).1)
      (fun C => (hcompact_mem C.1 C.2).1.isClosed)
  have hinter_conn : IsConnected (⋂₀ 𝒮) := by
    rw [heq_iInter]
    exact TauCeti.isConnected_iInter_of_directed hdir
      (fun C => (hcompact_mem C.1 C.2).2) (fun C => (hcompact_mem C.1 C.2).1)
      (fun C => ((isClusterTree_hartiganTree f).isConnected (hsub C.2)).isPreconnected)
  rcases hinter_ne with ⟨x₀, hx₀⟩
  let C₀ := h𝒮.choose
  have hC₀ : C₀ ∈ 𝒮 := h𝒮.choose_spec
  have hbdd_heights : BddAbove (hartiganHeight f '' 𝒮) := ⟨f x₀, by
    rintro _ ⟨C, hC, rfl⟩
    rw [hartiganHeight_def]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩ (Set.mem_image_of_mem f (hx₀ C hC))⟩
  let lam := sSup (hartiganHeight f '' 𝒮)
  have hlam_pos : 0 < lam :=
    (hartigan_cluster_eq_connectedComponentIn_height (hsub hC₀) (hx₀ C₀ hC₀)).1.trans_le
      (le_csSup hbdd_heights ⟨C₀, hC₀, rfl⟩)
  have hinter_sub : ⋂₀ 𝒮 ⊆ upperLevelSet f lam := fun z hz => by
    rw [mem_upperLevelSet]
    refine csSup_le (h𝒮.image (hartiganHeight f)) ?_
    rintro _ ⟨C, hC, rfl⟩
    rw [hartiganHeight_def]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩ (Set.mem_image_of_mem f (hz C hC))
  rw [mem_hartiganTree]
  refine ⟨lam, hlam_pos, x₀, hinter_sub hx₀, Set.Subset.antisymm
    (hinter_conn.isPreconnected.subset_connectedComponentIn hx₀ hinter_sub) (fun z hz => ?_)⟩
  rw [Set.mem_sInter]
  intro C hC
  rw [(hartigan_cluster_eq_connectedComponentIn_height (hsub hC) (hx₀ C hC)).2]
  exact connectedComponentIn_mono x₀ (upperLevelSet_anti (le_csSup hbdd_heights ⟨C, hC, rfl⟩)) hz

/-- If a nonempty nested subcollection $\mathcal{S} \subseteq \mathcal{H}_f$ attains its
infimum height on some $C_* \in \mathcal{S}$, then $\bigcup_{C \in \mathcal{S}} C = C_* \in
\mathcal{H}_f$. -/
theorem hartiganTree_sUnion_mem_of_attained {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {𝒮 : Set (Set α)} (hsub : 𝒮 ⊆ hartiganTree f)
    (hnested : ∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)
    {C_min : Set α} (hC_min : C_min ∈ 𝒮)
    (hmin : ∀ C ∈ 𝒮, hartiganHeight f C_min ≤ hartiganHeight f C) :
    (⋃₀ 𝒮) ∈ hartiganTree f := by
  have heq : ⋃₀ 𝒮 = C_min := by
    refine Set.Subset.antisymm (fun z hz => ?_) (Set.subset_sUnion_of_mem hC_min)
    rcases Set.mem_sUnion.mp hz with ⟨C, hC, hzC⟩
    rcases hnested C hC C_min hC_min with hsub' | hsup'
    · exact hsub' hzC
    · rcases ((isClusterTree_hartiganTree f).isConnected (hsub hC_min)).nonempty with ⟨xm, hxm⟩
      have hC_eq := (hartigan_cluster_eq_connectedComponentIn_height (hsub hC) (hsup' hxm)).2
      have hmin_eq := (hartigan_cluster_eq_connectedComponentIn_height (hsub hC_min) hxm).2
      have hheight_eq : hartiganHeight f C = hartiganHeight f C_min :=
        le_antisymm (hartiganHeight_anti hf ⟨xm, hxm⟩ hsup') (hmin C hC)
      rw [hC_eq, hheight_eq, ← hmin_eq] at hzC
      exact hzC
  exact heq ▸ hsub hC_min

/-- Lemma 2: in a closed cluster tree $(\mathcal{C}, h)$, whenever
$m_{(\mathcal{C}, h)}(x, y) > 0$, the supremum is attained by some cluster $C \in \mathcal{C}$
containing $x$ and $y$. -/
theorem exists_cluster_eq_mergeHeight_of_isClosed {X : Set α} {D : Dendrogram X}
    (hclosed : IsClosedClusterTree D) {x y : α} (hpos : 0 < mergeHeight D x y) :
    ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ mergeHeight D x y = D.height C := by
  set lam := mergeHeight D x y
  set S := {r : ℝ | ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ r = D.height C}
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : mergeHeight D x y = 0 := by simp [mergeHeight_def, S, hne]
    linarith
  have hS_bdd : BddAbove S := by
    by_contra hnbdd
    have : mergeHeight D x y = 0 := by
      rw [mergeHeight_def]
      exact Real.sSup_of_not_bddAbove hnbdd
    linarith
  have hex_n : ∀ n : ℕ, ∃ C ∈ D.clusters,
      x ∈ C ∧ y ∈ C ∧ lam * (1 - 1 / ((n : ℝ) + 2)) < D.height C := by
    intro n
    have hlt : lam * (1 - 1 / ((n : ℝ) + 2)) < sSup S := by
      have h1 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr (by positivity)
      have hlam_eq : sSup S = lam := (mergeHeight_def D x y).symm
      rw [hlam_eq]
      nlinarith [hpos]
    rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨r, ⟨C, hC, hx, hy, rfl⟩, hr⟩
    exact ⟨C, hC, hx, hy, hr⟩
  choose C hC_mem hxC hyC hC_gt using hex_n
  let 𝒮 := Set.range C
  have h𝒮_ne : 𝒮.Nonempty := ⟨C 0, ⟨0, rfl⟩⟩
  have h𝒮_sub : 𝒮 ⊆ D.clusters := by rintro _ ⟨n, rfl⟩; exact hC_mem n
  have h𝒮_nested : ∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact D.isClusterTree.nested_of_not_disjoint (hC_mem n) (hC_mem m)
      (Set.not_disjoint_iff.mpr ⟨x, hxC n, hxC m⟩)
  have hinter_mem := ((isClosedClusterTree_iff.mp hclosed) 𝒮 h𝒮_ne h𝒮_sub h𝒮_nested).1
  have hx_inter : x ∈ ⋂₀ 𝒮 := Set.mem_sInter.mpr (by rintro _ ⟨n, rfl⟩; exact hxC n)
  have hy_inter : y ∈ ⋂₀ 𝒮 := Set.mem_sInter.mpr (by rintro _ ⟨n, rfl⟩; exact hyC n)
  refine ⟨⋂₀ 𝒮, hinter_mem, hx_inter, hy_inter, le_antisymm ?_
    (le_mergeHeight D hS_bdd hinter_mem hx_inter hy_inter)⟩
  refine le_of_forall_pos_le_add fun eps heps => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (lam / eps)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hheight_ge : D.height (C N) ≤ D.height (⋂₀ 𝒮) :=
    D.antitoneOn hinter_mem (hC_mem N) (Set.sInter_subset_of_mem ⟨N, rfl⟩)
  have hbound : lam - eps ≤ lam * (1 - 1 / ((N : ℝ) + 2)) := by
    have h1 : lam < (N : ℝ) * eps := (div_lt_iff₀ heps).mp hN
    have h2 : lam / ((N : ℝ) + 2) < eps := (div_lt_iff₀ hN_pos).mpr (by nlinarith)
    have h3 : lam * (1 - 1 / ((N : ℝ) + 2)) = lam - lam / ((N : ℝ) + 2) := by ring
    linarith
  linarith [hC_gt N]

end ClosedClusterTree

/-! ### Strict vs Non-Strict Level-Set Components (Lemma 3) -/

section StrictLevelSetComponents

variable {α : Type*} [TopologicalSpace α]

/-- Lemma 3: for any $f : \alpha \to \mathbb{R}$ and any $s, t \in \mathbb{R}$,
any connected component of $\{f > s\}$ and any connected component of $\{f \ge t\}$ are either
disjoint or nested. -/
theorem strictUpperLevelSet_cc_disjoint_or_nested (f : α → ℝ) (s t : ℝ) (x y : α) :
    Disjoint (connectedComponentIn (strictUpperLevelSet f s) x)
        (connectedComponentIn (upperLevelSet f t) y) ∨
      connectedComponentIn (strictUpperLevelSet f s) x ⊆
        connectedComponentIn (upperLevelSet f t) y ∨
      connectedComponentIn (upperLevelSet f t) y ⊆
        connectedComponentIn (strictUpperLevelSet f s) x := by
  by_cases hdisj : Disjoint (connectedComponentIn (strictUpperLevelSet f s) x)
      (connectedComponentIn (upperLevelSet f t) y)
  · exact Or.inl hdisj
  · right
    rcases Set.not_disjoint_iff.mp hdisj with ⟨z, hz1, hz2⟩
    rcases lt_or_ge s t with hlt | hge
    · right
      calc
        connectedComponentIn (upperLevelSet f t) y
            = connectedComponentIn (upperLevelSet f t) z := connectedComponentIn_eq hz2
        _ ⊆ connectedComponentIn (strictUpperLevelSet f s) z :=
            connectedComponentIn_mono z fun _ hw =>
              mem_strictUpperLevelSet.mpr (hlt.trans_le (mem_upperLevelSet.mp hw))
        _ = connectedComponentIn (strictUpperLevelSet f s) x := (connectedComponentIn_eq hz1).symm
    · left
      calc
        connectedComponentIn (strictUpperLevelSet f s) x
            = connectedComponentIn (strictUpperLevelSet f s) z := connectedComponentIn_eq hz1
        _ ⊆ connectedComponentIn (upperLevelSet f t) z :=
            connectedComponentIn_mono z fun _ hw =>
              mem_upperLevelSet.mpr (hge.trans (mem_strictUpperLevelSet.mp hw).le)
        _ = connectedComponentIn (upperLevelSet f t) y := (connectedComponentIn_eq hz2).symm

end StrictLevelSetComponents

/-! ### Modes and Component Decay (Lemmas 4–5) -/

section ModesAndDecay

/-- A point $x \in \Omega$ is a mode of $f : \Omega \to \mathbb{R}$ (Appendix A) if
$f(x) > 0$ and $x$ is a local maximum of $f$ on some closed ball $\overline{B}(x, r)$ with
$r > 0$. -/
def IsMode {Ω : Type*} [PseudoMetricSpace Ω] (f : Ω → ℝ) (x : Ω) : Prop :=
  0 < f x ∧ ∃ r > (0 : ℝ), ∀ y ∈ Metric.closedBall x r, f y ≤ f x

lemma isMode_def {Ω : Type*} [PseudoMetricSpace Ω] (f : Ω → ℝ) (x : Ω) :
    IsMode f x = (0 < f x ∧ ∃ r > (0 : ℝ), ∀ y ∈ Metric.closedBall x r, f y ≤ f x) := by rfl

lemma isMode_iff {Ω : Type*} [PseudoMetricSpace Ω] {f : Ω → ℝ} {x : Ω} :
    IsMode f x ↔ 0 < f x ∧ ∃ r > (0 : ℝ), ∀ y ∈ Metric.closedBall x r, f y ≤ f x := Iff.rfl

/-- Lemma 4: in a proper metric space, if $f$ is continuous, $\lambda > 0$,
$U_\lambda = \{f \ge \lambda\}$ is bounded, and a connected component $C$ of $U_\lambda$ is open
in $U_\lambda$ (isolated from the remaining components of $U_\lambda$), then $C$ contains at
least one mode of $f$. -/
theorem exists_mode_in_component_of_isOpen {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω]
    {f : Ω → ℝ} (hcont : Continuous f) {lam : ℝ} (hlam : 0 < lam)
    (hbdd : Bornology.IsBounded (upperLevelSet f lam))
    {x₀ : Ω} (hx₀ : x₀ ∈ upperLevelSet f lam)
    (hopen : IsOpen ((Subtype.val : upperLevelSet f lam → Ω) ⁻¹'
      connectedComponentIn (upperLevelSet f lam) x₀)) :
    ∃ m ∈ connectedComponentIn (upperLevelSet f lam) x₀, IsMode f m := by
  let C := connectedComponentIn (upperLevelSet f lam) x₀
  have hup_cl : IsClosed (upperLevelSet f lam) := by
    rw [upperLevelSet_def]; exact isClosed_Ici.preimage hcont
  have hup_comp : IsCompact (upperLevelSet f lam) :=
    Metric.isCompact_of_isClosed_isBounded hup_cl hbdd
  have hC_comp : IsCompact C := hup_comp.of_isClosed_subset
    (isClosed_connectedComponentIn_of_isClosed hup_cl x₀) (connectedComponentIn_subset _ x₀)
  rcases hC_comp.exists_isMaxOn ⟨x₀, mem_connectedComponentIn hx₀⟩ hcont.continuousOn with
    ⟨m, hmC, hm_max⟩
  have hm_up : m ∈ upperLevelSet f lam := connectedComponentIn_subset _ x₀ hmC
  rcases isOpen_induced_iff.mp hopen with ⟨U, hUopen, hUC⟩
  have hmU : m ∈ U := by
    have hm_sub : (⟨m, hm_up⟩ : upperLevelSet f lam) ∈
        Subtype.val ⁻¹' connectedComponentIn (upperLevelSet f lam) x₀ := hmC
    rw [← hUC] at hm_sub
    exact hm_sub
  rcases Metric.isOpen_iff.mp hUopen m hmU with ⟨eps, heps, hball⟩
  refine ⟨m, hmC, hlam.trans_le (mem_upperLevelSet.mp hm_up), eps / 2, half_pos heps,
    fun y hy => ?_⟩
  have hyU : y ∈ U := hball (Metric.closedBall_subset_ball (half_lt_self heps) hy)
  by_cases hy_up : y ∈ upperLevelSet f lam
  · have hy_sub : (⟨y, hy_up⟩ : upperLevelSet f lam) ∈ Subtype.val ⁻¹' U := hyU
    rw [hUC] at hy_sub
    exact hm_max hy_sub
  · exact ((not_le.mp (fun h => hy_up (mem_upperLevelSet.mpr h))).trans_le
      (mem_upperLevelSet.mp hm_up)).le

/-- When a subset $S \subseteq \alpha$ has only finitely many connected components, every
connected component of $S$ is open in the subspace topology on $S$. -/
lemma isOpen_preimage_connectedComponentIn_of_finite {α : Type*} [TopologicalSpace α]
    {S : Set α} (hfin : {C : Set α | ∃ x ∈ S, C = connectedComponentIn S x}.Finite)
    (x₀ : α) :
    IsOpen ((Subtype.val : S → α) ⁻¹' connectedComponentIn S x₀) := by
  let 𝒞' := {C : Set α | ∃ x ∈ S, C = connectedComponentIn S x} \ {connectedComponentIn S x₀}
  have hcompl : ((Subtype.val : S → α) ⁻¹' connectedComponentIn S x₀)ᶜ =
      ⋃ C ∈ 𝒞', (Subtype.val : S → α) ⁻¹' C := by
    ext ⟨z, hz⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop, 𝒞',
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hz_not => ⟨connectedComponentIn S z,
        ⟨⟨z, hz, rfl⟩, fun heq => hz_not (heq ▸ mem_connectedComponentIn hz)⟩,
        mem_connectedComponentIn hz⟩,
      fun ⟨C, ⟨⟨w, hw, hC⟩, hne⟩, hzC⟩ hz0 => by
        subst hC
        exact hne ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hz0).symm)⟩
  rw [← isClosed_compl_iff, hcompl]
  refine hfin.sdiff.isClosed_biUnion ?_
  rintro C ⟨⟨w, hw, rfl⟩, _⟩
  refine isClosed_induced_iff.mpr ⟨closure (connectedComponentIn S w), isClosed_closure, ?_⟩
  ext ⟨z, hz⟩
  simp only [Set.mem_preimage]
  refine ⟨fun hz_cl => ?_, fun hzC => subset_closure hzC⟩
  have hconn_w := isConnected_connectedComponentIn_iff.mpr hw
  have hsub_cl : connectedComponentIn S w ⊆ closure (connectedComponentIn S w) ∩ S :=
    Set.subset_inter subset_closure (connectedComponentIn_subset S w)
  have hpre_cl : IsPreconnected (closure (connectedComponentIn S w) ∩ S) :=
    hconn_w.isPreconnected.subset_closure hsub_cl Set.inter_subset_left
  exact hpre_cl.subset_connectedComponentIn (hsub_cl (mem_connectedComponentIn hw))
    Set.inter_subset_right ⟨hz_cl, hz⟩

/-- Corollary of Lemma 4: if $U_\lambda$ has finitely many connected components,
every component of $U_\lambda$ contains a mode. -/
theorem exists_mode_in_component_of_finite {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω]
    {f : Ω → ℝ} (hcont : Continuous f) {lam : ℝ} (hlam : 0 < lam)
    (hbdd : Bornology.IsBounded (upperLevelSet f lam))
    (hfin : {C : Set Ω | ∃ x ∈ upperLevelSet f lam,
      C = connectedComponentIn (upperLevelSet f lam) x}.Finite)
    {x₀ : Ω} (hx₀ : x₀ ∈ upperLevelSet f lam) :
    ∃ m ∈ connectedComponentIn (upperLevelSet f lam) x₀, IsMode f m :=
  exists_mode_in_component_of_isOpen hcont hlam hbdd hx₀
    (isOpen_preimage_connectedComponentIn_of_finite hfin x₀)

/-- Unique component decay (Eq. (17)): for every $\lambda > 0$, for all
sufficiently small $\varepsilon > 0$, each connected component $R$ of $\{f > \lambda\}$ contains a
unique connected component of $\{f > \lambda + \varepsilon\}$. -/
def HasUniqueUpperComponentDecay {α : Type*} [TopologicalSpace α] (f : α → ℝ) : Prop :=
  ∀ lam > (0 : ℝ), ∃ eps₀ > (0 : ℝ), ∀ eps ∈ Set.Ioo (0 : ℝ) eps₀,
    ∀ x ∈ strictUpperLevelSet f lam,
      ∃! C, ∃ y ∈ strictUpperLevelSet f (lam + eps),
        C = connectedComponentIn (strictUpperLevelSet f (lam + eps)) y ∧
          C ⊆ connectedComponentIn (strictUpperLevelSet f lam) x

lemma hasUniqueUpperComponentDecay_def {α : Type*} [TopologicalSpace α] (f : α → ℝ) :
    HasUniqueUpperComponentDecay f =
      (∀ lam > (0 : ℝ), ∃ eps₀ > (0 : ℝ), ∀ eps ∈ Set.Ioo (0 : ℝ) eps₀,
        ∀ x ∈ strictUpperLevelSet f lam,
          ∃! C, ∃ y ∈ strictUpperLevelSet f (lam + eps),
            C = connectedComponentIn (strictUpperLevelSet f (lam + eps)) y ∧
              C ⊆ connectedComponentIn (strictUpperLevelSet f lam) x) := by rfl

lemma hasUniqueUpperComponentDecay_iff {α : Type*} [TopologicalSpace α] {f : α → ℝ} :
    HasUniqueUpperComponentDecay f ↔
      ∀ lam > (0 : ℝ), ∃ eps₀ > (0 : ℝ), ∀ eps ∈ Set.Ioo (0 : ℝ) eps₀,
        ∀ x ∈ strictUpperLevelSet f lam,
          ∃! C, ∃ y ∈ strictUpperLevelSet f (lam + eps),
            C = connectedComponentIn (strictUpperLevelSet f (lam + eps)) y ∧
              C ⊆ connectedComponentIn (strictUpperLevelSet f lam) x := Iff.rfl

/-- First part of Lemma 5: if $U_\lambda$ has finitely many modes
and every connected component of $U_\lambda$ contains a mode, then $U_\lambda$ has finitely many
connected components. -/
theorem finite_components_of_modes {Ω : Type*} [PseudoMetricSpace Ω]
    {f : Ω → ℝ} {lam : ℝ}
    (hmodes_fin : {m ∈ upperLevelSet f lam | IsMode f m}.Finite)
    (hex_mode : ∀ x ∈ upperLevelSet f lam,
      ∃ m ∈ connectedComponentIn (upperLevelSet f lam) x, IsMode f m) :
    {C : Set Ω | ∃ x ∈ upperLevelSet f lam,
      C = connectedComponentIn (upperLevelSet f lam) x}.Finite := by
  let M := {m ∈ upperLevelSet f lam | IsMode f m}
  have : Finite M := hmodes_fin.to_subtype
  refine (Set.finite_range (fun m : M => connectedComponentIn (upperLevelSet f lam) m.1)).subset ?_
  rintro C ⟨x, hx, rfl⟩
  rcases hex_mode x hx with ⟨m, hmC, hm_mode⟩
  exact ⟨⟨m, connectedComponentIn_subset _ x hmC, hm_mode⟩, (connectedComponentIn_eq hmC).symm⟩

private lemma hasUniqueUpperComponentDecay_componentwise {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] {f : α → ℝ} (hcont : Continuous f)
    (hmodes : ∀ lam > (0 : ℝ), ∃ M : Set α, M.Finite ∧
      ∀ eps > (0 : ℝ), ∀ y ∈ strictUpperLevelSet f (lam + eps),
        ∃ m ∈ M, m ∈ connectedComponentIn (strictUpperLevelSet f (lam + eps)) y) :
    ∀ lam > (0 : ℝ), ∀ x ∈ strictUpperLevelSet f lam,
      ∃ eps₀ > (0 : ℝ), ∀ eps ∈ Set.Ioo (0 : ℝ) eps₀,
        ∃! C, ∃ y ∈ strictUpperLevelSet f (lam + eps),
          C = connectedComponentIn (strictUpperLevelSet f (lam + eps)) y ∧
            C ⊆ connectedComponentIn (strictUpperLevelSet f lam) x := by
  intro lam hlam x hx
  let R := connectedComponentIn (strictUpperLevelSet f lam) x
  have hR_conn := isConnected_connectedComponentIn_iff.mpr hx
  rcases hmodes lam hlam with ⟨M, hM_fin, hM_hit⟩
  have hMR_fin : (M ∩ R).Finite := hM_fin.inter_of_left R
  by_contra hno
  push Not at hno
  have hex_eps : ∀ n : ℕ, ∃ eps ∈ Set.Ioo (0 : ℝ) (min (f x - lam) (1 / ((n : ℝ) + 1))),
      ¬ ∃! C, ∃ y ∈ strictUpperLevelSet f (lam + eps),
        C = connectedComponentIn (strictUpperLevelSet f (lam + eps)) y ∧ C ⊆ R := fun n =>
    hno _ (lt_min (sub_pos.mpr (mem_strictUpperLevelSet.mp hx)) (one_div_pos.mpr (by positivity)))
  choose eps heps_mem hnot_uniq using hex_eps
  have heps_pos : ∀ n, 0 < eps n := fun n => (heps_mem n).1
  have heps_lt_fx : ∀ n, lam + eps n < f x := fun n => by
    have := lt_of_lt_of_le (heps_mem n).2 (min_le_left _ _); linarith
  have heps_lt_inv : ∀ n, eps n < 1 / ((n : ℝ) + 1) :=
    fun n => lt_of_lt_of_le (heps_mem n).2 (min_le_right _ _)
  have hex_pair : ∀ n : ℕ, ∃ p : α × α, p.1 ∈ M ∩ R ∧ p.2 ∈ M ∩ R ∧
      p.1 ∈ strictUpperLevelSet f (lam + eps n) ∧
      connectedComponentIn (strictUpperLevelSet f (lam + eps n)) p.1 ≠
        connectedComponentIn (strictUpperLevelSet f (lam + eps n)) p.2 := by
    intro n
    have hC₁R : connectedComponentIn (strictUpperLevelSet f (lam + eps n)) x ⊆ R :=
      connectedComponentIn_mono x fun _ hz =>
        mem_strictUpperLevelSet.mpr
          ((lt_add_of_pos_right lam (heps_pos n)).trans (mem_strictUpperLevelSet.mp hz))
    have hex2 : ∃ C₂, (∃ y₂ ∈ strictUpperLevelSet f (lam + eps n),
        C₂ = connectedComponentIn (strictUpperLevelSet f (lam + eps n)) y₂ ∧ C₂ ⊆ R) ∧
        C₂ ≠ connectedComponentIn (strictUpperLevelSet f (lam + eps n)) x := by
      by_contra hall
      push Not at hall
      exact hnot_uniq n ⟨connectedComponentIn (strictUpperLevelSet f (lam + eps n)) x,
        ⟨x, mem_strictUpperLevelSet.mpr (heps_lt_fx n), rfl, hC₁R⟩, fun C₂ hC₂ => hall C₂ hC₂⟩
    rcases hex2 with ⟨C₂, ⟨y₂, hy₂, rfl, hC₂R⟩, hne12⟩
    rcases hM_hit (eps n) (heps_pos n) x (mem_strictUpperLevelSet.mpr (heps_lt_fx n)) with
      ⟨m₁, hm₁M, hm₁C⟩
    rcases hM_hit (eps n) (heps_pos n) y₂ hy₂ with ⟨m₂, hm₂M, hm₂C⟩
    refine ⟨(m₁, m₂), ⟨hm₁M, hC₁R hm₁C⟩, ⟨hm₂M, hC₂R hm₂C⟩,
      connectedComponentIn_subset _ x hm₁C, ?_⟩
    dsimp only
    have e1 := connectedComponentIn_eq hm₁C
    have e2 := connectedComponentIn_eq hm₂C
    rw [← e1, ← e2]
    exact Ne.symm hne12
  choose pair hpair₁ hpair₂ hpair_in₁ hpair_ne using hex_pair
  have : Finite ((M ∩ R) ×ˢ (M ∩ R)) := (hMR_fin.prod hMR_fin).to_subtype
  let fpair : ℕ → (M ∩ R) ×ˢ (M ∩ R) := fun n => ⟨pair n, hpair₁ n, hpair₂ n⟩
  rcases Finite.exists_infinite_fiber fpair with ⟨⟨⟨a, b⟩, haMR, hbMR⟩, hinf⟩
  have hinf_set : (fpair ⁻¹' {⟨(a, b), haMR, hbMR⟩}).Infinite := Set.infinite_coe_iff.mp hinf
  let U₁ := ⋃ n : ℕ, connectedComponentIn (strictUpperLevelSet f (lam + eps n)) a
  have hopen_level : ∀ n : ℕ, IsOpen (strictUpperLevelSet f (lam + eps n)) := fun n => by
    rw [strictUpperLevelSet_def]; exact isOpen_lt continuous_const hcont
  have hU₁_open : IsOpen U₁ := isOpen_iUnion fun n => IsOpen.connectedComponentIn (hopen_level n)
  have hU₁_compl_open : IsOpen (strictUpperLevelSet f lam \ U₁) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_lam, hz_not⟩
    rw [mem_strictUpperLevelSet] at hz_lam
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (f z - lam))
    have hdiff_pos : 0 < f z - lam := sub_pos.mpr hz_lam
    have hepsN_lt : eps N < f z - lam := by
      have h1 : 1 / ((N : ℝ) + 1) < f z - lam := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (N : ℝ) * (f z - lam) := (div_lt_iff₀ hdiff_pos).mp hN
        nlinarith
      exact (heps_lt_inv N).trans h1
    have hz_N : z ∈ strictUpperLevelSet f (lam + eps N) := by
      rw [mem_strictUpperLevelSet]; linarith
    refine Filter.mem_of_superset
      ((IsOpen.connectedComponentIn (hopen_level N)).mem_nhds (mem_connectedComponentIn hz_N)) ?_
    intro w hwW
    refine ⟨mem_strictUpperLevelSet.mpr ((lt_add_of_pos_right lam (heps_pos N)).trans
      (mem_strictUpperLevelSet.mp (connectedComponentIn_subset _ z hwW))), ?_⟩
    intro hwU₁
    rcases Set.mem_iUnion.mp hwU₁ with ⟨k, hwk⟩
    apply hz_not
    rcases le_total (eps N) (eps k) with hle | hle
    · refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      have hsub_kN : strictUpperLevelSet f (lam + eps k) ⊆ strictUpperLevelSet f (lam + eps N) := by
        intro u hu
        rw [mem_strictUpperLevelSet] at hu ⊢
        linarith
      have hwkN := connectedComponentIn_mono a hsub_kN hwk
      exact ((connectedComponentIn_eq hwW).trans (connectedComponentIn_eq hwkN).symm) ▸
        mem_connectedComponentIn hz_N
    · refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      have hsub : strictUpperLevelSet f (lam + eps N) ⊆ strictUpperLevelSet f (lam + eps k) := by
        intro u hu
        rw [mem_strictUpperLevelSet] at hu ⊢
        linarith
      have hwWk := connectedComponentIn_mono z hsub hwW
      exact ((connectedComponentIn_eq hwWk).trans (connectedComponentIn_eq hwk).symm) ▸
        connectedComponentIn_mono z hsub (mem_connectedComponentIn hz_N)
  have hR_sub : R ⊆ U₁ ∪ (strictUpperLevelSet f lam \ U₁) := fun z hzR =>
    by_cases (fun hzU₁ : z ∈ U₁ => Or.inl hzU₁)
      (fun hzU₁ => Or.inr ⟨connectedComponentIn_subset _ x hzR, hzU₁⟩)
  have hR_ne1 : (R ∩ U₁).Nonempty := by
    rcases hinf_set.nonempty with ⟨n, hn⟩
    have hpair_eq : pair n = (a, b) := Subtype.ext_iff.mp hn
    have ha_up : a ∈ strictUpperLevelSet f (lam + eps n) := by
      have h1 := hpair_in₁ n
      rw [hpair_eq] at h1
      exact h1
    exact ⟨a, haMR.2, Set.mem_iUnion.mpr ⟨n, mem_connectedComponentIn ha_up⟩⟩
  have hR_ne2 : (R ∩ (strictUpperLevelSet f lam \ U₁)).Nonempty := by
    refine ⟨b, hbMR.2, connectedComponentIn_subset _ x hbMR.2, fun hbU₁ => ?_⟩
    rcases Set.mem_iUnion.mp hbU₁ with ⟨k, hbk⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / eps k)
    rcases (hinf_set.sdiff (Set.finite_le_nat M)).nonempty with ⟨n, hn_eq, hn_gt⟩
    rw [Set.mem_ofPred_eq, not_le] at hn_gt
    have hpair_eq : pair n = (a, b) := Subtype.ext_iff.mp hn_eq
    have hne := hpair_ne n
    rw [hpair_eq] at hne
    dsimp only at hne
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : 0 < 1 / eps k := one_div_pos.mpr (heps_pos k); linarith
    have heps_le : eps n ≤ eps k := by
      have h1 : 1 < (M : ℝ) * eps k := (div_lt_iff₀ (heps_pos k)).mp hM
      have h2 : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn_gt.le
      have h3 : 1 / ((n : ℝ) + 1) ≤ eps k := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [heps_pos k]
      exact (heps_lt_inv n).le.trans h3
    have hsub_kn : strictUpperLevelSet f (lam + eps k) ⊆ strictUpperLevelSet f (lam + eps n) := by
      intro u hu
      rw [mem_strictUpperLevelSet] at hu ⊢
      linarith
    have hbn := connectedComponentIn_mono a hsub_kn hbk
    exact hne (connectedComponentIn_eq hbn)
  rcases hR_conn.isPreconnected U₁ (strictUpperLevelSet f lam \ U₁) hU₁_open hU₁_compl_open
    hR_sub hR_ne1 hR_ne2 with ⟨w, _, hw1, hw2⟩
  exact hw2.2 hw1

/-- Second part of Lemma 5: in a locally connected space, if $f$
is continuous and for every $\lambda > 0$ there is a finite set $M_\lambda$ hitting every
connected component of $\{f > \lambda + \varepsilon\}$ for all $\varepsilon > 0$, then $f$
satisfies `HasUniqueUpperComponentDecay`. -/
theorem hasUniqueUpperComponentDecay_of_finite_modes {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] {f : α → ℝ} (hcont : Continuous f)
    (hmodes : ∀ lam > (0 : ℝ), ∃ M : Set α, M.Finite ∧
      ∀ eps > (0 : ℝ), ∀ y ∈ strictUpperLevelSet f (lam + eps),
        ∃ m ∈ M, m ∈ connectedComponentIn (strictUpperLevelSet f (lam + eps)) y) :
    HasUniqueUpperComponentDecay f := by
  rw [hasUniqueUpperComponentDecay_iff]
  intro lam hlam
  let 𝒞 : Set (Set α) :=
    {R | ∃ x ∈ strictUpperLevelSet f lam, R = connectedComponentIn (strictUpperLevelSet f lam) x}
  rcases hmodes (lam / 2) (half_pos hlam) with ⟨M', hM'_fin, hM'_hit⟩
  have h𝒞_fin : 𝒞.Finite := by
    refine (hM'_fin.image (connectedComponentIn (strictUpperLevelSet f lam))).subset ?_
    rintro R ⟨x, hx, rfl⟩
    have hx' : x ∈ strictUpperLevelSet f (lam / 2 + lam / 2) := by
      rw [mem_strictUpperLevelSet] at hx ⊢; linarith
    rcases hM'_hit (lam / 2) (half_pos hlam) x hx' with ⟨m, hmM', hmC⟩
    have hmC' : m ∈ connectedComponentIn (strictUpperLevelSet f lam) x := by
      simpa only [add_halves] using hmC
    exact ⟨m, hmM', (connectedComponentIn_eq hmC').symm⟩
  by_cases h𝒞_ne : 𝒞.Nonempty
  · classical
    have hcomp_R : ∀ R ∈ 𝒞, ∃ eps₀ > (0 : ℝ), ∀ eps ∈ Set.Ioo (0 : ℝ) eps₀,
        ∃! C, ∃ y ∈ strictUpperLevelSet f (lam + eps),
          C = connectedComponentIn (strictUpperLevelSet f (lam + eps)) y ∧ C ⊆ R := by
      rintro R ⟨x, hx, rfl⟩
      exact hasUniqueUpperComponentDecay_componentwise hcont hmodes lam hlam x hx
    choose epsR hepsR_pos hepsR_spec using fun R (hR : R ∈ 𝒞) => hcomp_R R hR
    let F : Finset (Set α) := h𝒞_fin.toFinset
    have hF_ne : F.Nonempty := by
      rcases h𝒞_ne with ⟨R, hR⟩
      exact ⟨R, h𝒞_fin.mem_toFinset.mpr hR⟩
    let g : Set α → ℝ := fun R => if hR : R ∈ 𝒞 then epsR R hR else 1
    refine ⟨F.inf' hF_ne g, (Finset.lt_inf'_iff hF_ne).mpr fun R hR => ?_, ?_⟩
    · have hR𝒞 : R ∈ 𝒞 := h𝒞_fin.mem_toFinset.mp hR
      simp only [g, hR𝒞, ↓reduceDIte]
      exact hepsR_pos R hR𝒞
    · intro eps ⟨heps_pos, heps_lt⟩ x hx
      let R := connectedComponentIn (strictUpperLevelSet f lam) x
      have hR𝒞 : R ∈ 𝒞 := ⟨x, hx, rfl⟩
      have hR_mem : R ∈ F := h𝒞_fin.mem_toFinset.mpr hR𝒞
      have h_le : F.inf' hF_ne g ≤ g R := Finset.inf'_le g hR_mem
      have h_lt_epsR : eps < epsR R hR𝒞 := by
        have hg : g R = epsR R hR𝒞 := by simp only [g, hR𝒞, ↓reduceDIte]
        linarith
      exact hepsR_spec R hR𝒞 eps ⟨heps_pos, h_lt_epsR⟩
  · refine ⟨1, one_pos, fun _ _ x hx => False.elim (h𝒞_ne ⟨_, ⟨x, hx, rfl⟩⟩)⟩

/-- Lemma 5: in a locally connected proper metric space, a
continuous function whose positive upper level sets are bounded and contain finitely many modes
satisfies `HasUniqueUpperComponentDecay`. -/
theorem hasUniqueUpperComponentDecay_of_locally_finite_modes {Ω : Type*} [MetricSpace Ω]
    [ProperSpace Ω] [LocallyConnectedSpace Ω] {f : Ω → ℝ} (hcont : Continuous f)
    (hbdd : ∀ lam > (0 : ℝ), Bornology.IsBounded (upperLevelSet f lam))
    (hmodes_fin : ∀ lam > (0 : ℝ), {m ∈ upperLevelSet f lam | IsMode f m}.Finite) :
    HasUniqueUpperComponentDecay f := by
  refine hasUniqueUpperComponentDecay_of_finite_modes hcont fun lam hlam => ?_
  refine ⟨{m ∈ upperLevelSet f lam | IsMode f m}, hmodes_fin lam hlam, fun eps heps y hy => ?_⟩
  set R := connectedComponentIn (strictUpperLevelSet f (lam + eps)) y
  have hR_conn : IsConnected R := isConnected_connectedComponentIn_iff.mpr hy
  have hR_sub : R ⊆ upperLevelSet f lam := fun z hz => by
    have hz' : lam + eps < f z := mem_strictUpperLevelSet.mp (connectedComponentIn_subset _ y hz)
    rw [mem_upperLevelSet]; linarith
  have hup_cl : IsClosed (upperLevelSet f lam) := by
    rw [upperLevelSet_def]; exact isClosed_Ici.preimage hcont
  have hup_comp : IsCompact (upperLevelSet f lam) :=
    Metric.isCompact_of_isClosed_isBounded hup_cl (hbdd lam hlam)
  have hcl_comp : IsCompact (closure R) :=
    hup_comp.of_isClosed_subset isClosed_closure (closure_minimal hR_sub hup_cl)
  rcases hcl_comp.exists_isMaxOn (hR_conn.nonempty.mono subset_closure) hcont.continuousOn with
    ⟨m, hm_cl, hm_max⟩
  have hy_mem : y ∈ R := mem_connectedComponentIn hy
  have hm_strict : m ∈ strictUpperLevelSet f (lam + eps) := by
    have hm_ge : f y ≤ f m := hm_max (subset_closure hy_mem)
    rw [mem_strictUpperLevelSet] at hy ⊢; linarith
  have hm_R : m ∈ R := by
    have hpre : IsPreconnected (insert m R) :=
      hR_conn.isPreconnected.subset_closure (Set.subset_insert m R)
        (Set.insert_subset hm_cl subset_closure)
    have hsub_S : insert m R ⊆ strictUpperLevelSet f (lam + eps) :=
      Set.insert_subset hm_strict (connectedComponentIn_subset _ y)
    exact hpre.subset_connectedComponentIn (Set.mem_insert_of_mem m hy_mem) hsub_S
      (Set.mem_insert m R)
  have hR_open : IsOpen R := by
    have ho : IsOpen (strictUpperLevelSet f (lam + eps)) := by
      rw [strictUpperLevelSet_def]; exact isOpen_lt continuous_const hcont
    exact ho.connectedComponentIn
  rcases Metric.isOpen_iff.mp hR_open m hm_R with ⟨r, hr, hball⟩
  have hm_mode : IsMode f m := by
    refine ⟨?_, r / 2, half_pos hr, fun z hz => hm_max (subset_closure ?_)⟩
    · have hm_lt := mem_strictUpperLevelSet.mp hm_strict; linarith
    · exact hball (Metric.closedBall_subset_ball (half_lt_self hr) hz)
  exact ⟨m, ⟨hR_sub hm_R, hm_mode⟩, hm_R⟩

end ModesAndDecay

/-! ### Necessary Structure at Zero Merge Distortion (Proposition 4) -/

section NecessaryZeroDistortion

variable {α : Type*} [TopologicalSpace α]

/-- First part of Proposition 4: if $f \ge 0$ is continuous and
$(\mathcal{C}, h_f)$ is a closed cluster tree at zero merge distortion from
$(\mathcal{H}_f, h_f)$, then $\mathcal{H}_f \subseteq \mathcal{C}$. -/
theorem hartiganTree_subset_of_mergeDistortion_eq_zero {f : α → ℝ} (_hcont : Continuous f)
    (hf : ∀ x, 0 ≤ f x)
    (D : Dendrogram (tsupport f)) (hheight : D.height = hartiganHeight f)
    (hclosed : IsClosedClusterTree D)
    (hbdd : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D p.1 p.2 - mergeHeight (hartiganDendrogram f hf) p.1 p.2|))
    (hdist : mergeDistortion D (hartiganDendrogram f hf) = 0) :
    hartiganTree f ⊆ D.clusters := by
  have hm_eq := mergeHeight_eq_of_mergeDistortion_eq_zero D (hartiganDendrogram f hf) hbdd hdist
  intro V hV
  rw [mem_hartiganTree] at hV
  rcases hV with ⟨lam, hlam, x₀, hx₀, rfl⟩
  set V := connectedComponentIn (upperLevelSet f lam) x₀
  have hV_mem : V ∈ hartiganTree f := connectedComponentIn_mem_hartiganTree hlam hx₀
  have hx₀V : x₀ ∈ V := mem_connectedComponentIn hx₀
  obtain ⟨hμ_pos, hV_eq_x⟩ := hartigan_cluster_eq_connectedComponentIn_height hV_mem hx₀V
  set μ := hartiganHeight f V
  let 𝒮 := {C ∈ D.clusters | x₀ ∈ C ∧ C ⊆ V ∧ μ ≤ D.height C}
  have hex_Cy : ∀ y ∈ V, ∃ C ∈ 𝒮, y ∈ C := by
    intro y hyV
    have hμ_le_H : μ ≤ mergeHeight (hartiganDendrogram f hf) x₀ y := by
      dsimp only [μ]
      rw [← hartiganDendrogram_height f hf]
      exact le_mergeHeight (hartiganDendrogram f hf) (hartigan_height_set_bddAbove hf x₀ y)
        (by rw [hartiganDendrogram_clusters]; exact hV_mem) hx₀V hyV
    have hm_D : 0 < mergeHeight D x₀ y := by
      rw [hm_eq x₀ y]
      exact hμ_pos.trans_le hμ_le_H
    rcases exists_cluster_eq_mergeHeight_of_isClosed hclosed hm_D with ⟨Cy, hCy, hxCy, hyCy, hCy_eq⟩
    have hCy_ge : μ ≤ D.height Cy := by
      rw [← hCy_eq, hm_eq x₀ y]
      exact hμ_le_H
    have hCy_sub : Cy ⊆ upperLevelSet f μ := by
      intro z hz
      have h1 : μ ≤ hartiganHeight f Cy := hheight ▸ hCy_ge
      rw [mem_upperLevelSet]
      rw [hartiganHeight_def] at h1
      exact h1.trans (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩
        (Set.mem_image_of_mem f hz))
    have hCyV : Cy ⊆ V := by
      rw [hV_eq_x]
      exact (D.isClusterTree.isConnected hCy).isPreconnected.subset_connectedComponentIn
        hxCy hCy_sub
    exact ⟨Cy, ⟨hCy, hxCy, hCyV, hCy_ge⟩, hyCy⟩
  have h𝒮_ne : 𝒮.Nonempty := by
    rcases hex_Cy x₀ hx₀V with ⟨Cx, hCx, _⟩; exact ⟨Cx, hCx⟩
  have h𝒮_nested : ∀ C₁ ∈ 𝒮, ∀ C₂ ∈ 𝒮, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ := fun C₁ h₁ C₂ h₂ =>
    D.isClusterTree.nested_of_not_disjoint h₁.1 h₂.1
      (Set.not_disjoint_iff.mpr ⟨x₀, h₁.2.1, h₂.2.1⟩)
  have hunion_mem := ((isClosedClusterTree_iff.mp hclosed) 𝒮 h𝒮_ne (fun _ h => h.1) h𝒮_nested).2
    ⟨μ, hμ_pos, fun _ h => h.2.2.2⟩
  have hunion_eq : ⋃₀ 𝒮 = V := Set.Subset.antisymm
    (fun _ hz => by rcases Set.mem_sUnion.mp hz with ⟨C, hC, hzC⟩; exact hC.2.2.1 hzC)
    (fun y hyV => by
      rcases hex_Cy y hyV with ⟨Cy, hCy, hyCy⟩
      exact Set.mem_sUnion.mpr ⟨Cy, hCy, hyCy⟩)
  exact hunion_eq ▸ hunion_mem

/-- Second part of Proposition 4: if $f$ satisfies
`HasUniqueUpperComponentDecay`, then for every cluster $C \in \mathcal{C}$ with $h_f(C) > 0$,
any connected component of $\{f > h_f(C)\}$ intersecting $C$ is contained in $C$. -/
theorem strictUpperLevelSet_cc_subset_of_mergeDistortion_eq_zero
    {f : α → ℝ} (hcont : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hdecay : HasUniqueUpperComponentDecay f)
    (D : Dendrogram (tsupport f)) (hheight : D.height = hartiganHeight f)
    (hclosed : IsClosedClusterTree D)
    (hbdd : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D p.1 p.2 - mergeHeight (hartiganDendrogram f hf) p.1 p.2|))
    (hdist : mergeDistortion D (hartiganDendrogram f hf) = 0)
    {C : Set α} (hC : C ∈ D.clusters) (hC_pos : 0 < hartiganHeight f C)
    {x : α}
    (hne : (connectedComponentIn (strictUpperLevelSet f (hartiganHeight f C)) x ∩ C).Nonempty) :
    connectedComponentIn (strictUpperLevelSet f (hartiganHeight f C)) x ⊆ C := by
  have hH_sub := hartiganTree_subset_of_mergeDistortion_eq_zero hcont hf D hheight hclosed
    hbdd hdist
  set lam := hartiganHeight f C
  rcases hne with ⟨z, hzR, hzC⟩
  rw [connectedComponentIn_eq hzR]
  have hz_strict : z ∈ strictUpperLevelSet f lam := connectedComponentIn_subset _ x hzR
  have hz_lt : lam < f z := mem_strictUpperLevelSet.mp hz_strict
  rcases hasUniqueUpperComponentDecay_iff.mp hdecay lam hC_pos with ⟨eps₀, heps₀, huniq⟩
  intro w hwR
  have hw_strict : w ∈ strictUpperLevelSet f lam := connectedComponentIn_subset _ z hwR
  have hw_lt : lam < f w := mem_strictUpperLevelSet.mp hw_strict
  let eps := min (eps₀ / 2) (min ((f z - lam) / 2) ((f w - lam) / 2))
  have heps_pos : 0 < eps := lt_min (half_pos heps₀)
    (lt_min (half_pos (sub_pos.mpr hz_lt)) (half_pos (sub_pos.mpr hw_lt)))
  have heps_lt : eps < eps₀ := (min_le_left _ _).trans_lt (half_lt_self heps₀)
  have hz_eps : z ∈ strictUpperLevelSet f (lam + eps) := by
    rw [mem_strictUpperLevelSet]
    have : eps ≤ (f z - lam) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [sub_pos.mpr hz_lt]
  have hw_eps : w ∈ strictUpperLevelSet f (lam + eps) := by
    rw [mem_strictUpperLevelSet]
    have : eps ≤ (f w - lam) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [sub_pos.mpr hw_lt]
  have hmono : strictUpperLevelSet f (lam + eps) ⊆ strictUpperLevelSet f lam := fun _ hu =>
    mem_strictUpperLevelSet.mpr
      ((lt_add_of_pos_right lam heps_pos).trans (mem_strictUpperLevelSet.mp hu))
  have hcomp_eq : connectedComponentIn (strictUpperLevelSet f (lam + eps)) w =
      connectedComponentIn (strictUpperLevelSet f (lam + eps)) z :=
    (huniq _ ⟨heps_pos, heps_lt⟩ z hz_strict).unique
      ⟨w, hw_eps, rfl,
        (connectedComponentIn_mono w hmono).trans_eq (connectedComponentIn_eq hwR).symm⟩
      ⟨z, hz_eps, rfl, connectedComponentIn_mono z hmono⟩
  let Veps := connectedComponentIn (upperLevelSet f (lam + eps)) z
  have hVeps_D : Veps ∈ D.clusters := hH_sub
    (connectedComponentIn_mem_hartiganTree (add_pos hC_pos heps_pos)
      (strictUpperLevelSet_subset_upperLevelSet f _ hz_eps))
  have hw_Veps : w ∈ Veps := by
    have hw_Rz : w ∈ connectedComponentIn (strictUpperLevelSet f (lam + eps)) z :=
      hcomp_eq ▸ mem_connectedComponentIn hw_eps
    exact connectedComponentIn_mono z (strictUpperLevelSet_subset_upperLevelSet f _) hw_Rz
  have hVeps_sub_C : Veps ⊆ C := by
    rcases D.isClusterTree.nested_of_not_disjoint hVeps_D hC
      (Set.not_disjoint_iff.mpr ⟨z, mem_connectedComponentIn
        (strictUpperLevelSet_subset_upperLevelSet f _ hz_eps), hzC⟩) with h1 | h2
    · exact h1
    · exfalso
      have h1 : lam + eps ≤ hartiganHeight f Veps := le_hartiganHeight_of_subset_upperLevelSet
        (isConnected_connectedComponentIn_iff.mpr
          (strictUpperLevelSet_subset_upperLevelSet f _ hz_eps)).nonempty
        (connectedComponentIn_subset _ z)
      have h2' : hartiganHeight f Veps ≤ lam :=
        hartiganHeight_anti hf (D.isClusterTree.isConnected hC).nonempty h2
      linarith
  exact hVeps_sub_C hw_Veps

/-- Corollary of Proposition 4: $\{f > h_f(C)\} \cap C$ is the union of all
connected components of $\{f > h_f(C)\}$ that intersect $C$. -/
theorem strictUpperLevelSet_inter_eq_sUnion_cc_of_mergeDistortion_eq_zero
    {f : α → ℝ} (hcont : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hdecay : HasUniqueUpperComponentDecay f)
    (D : Dendrogram (tsupport f)) (hheight : D.height = hartiganHeight f)
    (hclosed : IsClosedClusterTree D)
    (hbdd : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D p.1 p.2 - mergeHeight (hartiganDendrogram f hf) p.1 p.2|))
    (hdist : mergeDistortion D (hartiganDendrogram f hf) = 0)
    {C : Set α} (hC : C ∈ D.clusters) (hC_pos : 0 < hartiganHeight f C) :
    strictUpperLevelSet f (hartiganHeight f C) ∩ C =
      ⋃₀ {R : Set α | (∃ x ∈ strictUpperLevelSet f (hartiganHeight f C),
        R = connectedComponentIn (strictUpperLevelSet f (hartiganHeight f C)) x) ∧
        (R ∩ C).Nonempty} := by
  apply Set.Subset.antisymm
  · intro x ⟨hx_strict, hxC⟩
    exact Set.mem_sUnion.mpr ⟨connectedComponentIn (strictUpperLevelSet f (hartiganHeight f C)) x,
      ⟨⟨x, hx_strict, rfl⟩, ⟨x, mem_connectedComponentIn hx_strict, hxC⟩⟩,
      mem_connectedComponentIn hx_strict⟩
  · intro x hx
    rcases Set.mem_sUnion.mp hx with ⟨R, ⟨⟨y, _, rfl⟩, hne⟩, hxR⟩
    exact ⟨connectedComponentIn_subset _ y hxR,
      strictUpperLevelSet_cc_subset_of_mergeDistortion_eq_zero hcont hf hdecay D hheight
        hclosed hbdd hdist hC hC_pos hne hxR⟩

end NecessaryZeroDistortion

end Papers.arxiv_2407_03574
