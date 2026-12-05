module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVDKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Cubic `O(k^3)` Vertex Kernel for `UCVD`: `Red6`–`Red10` and Bounds (`arXiv:2404.10023`, §2.1)
-/

public section

namespace Papers.arxiv_2404_10023

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : ClusterDecomp G)

/-- **Batch Safety of `Red6`**: In Case 2 (`∃ C₀ ∈ C, 8k ≤ |C₀|`, `|S| ≤ 3k`, `k ≥ 1`), suppose
for every `C ∈ C` we choose a subset `W_C ⊆ C \ N(C)` of exact size `t` such that
`|(C \ N(C)) \ W_C| ≥ k + 1` and `|C₀| - t ≥ 4k + 1`. Let `W = ⋃_{C ∈ C} W_C`. Then
`HasUCVDSolution G k ↔ HasUCVDSolution (G - W) k`. -/
theorem red6_batch_safe [DecidableRel G.Adj] {k t : ℕ}
    (hk : 1 ≤ k) (hS : D.S.card ≤ 3 * k)
    {C₀ : Finset V} (hC₀ : C₀ ∈ D.cliques) (hC₀ge : 8 * k ≤ C₀.card)
    (Wof : Finset V → Finset V)
    (hW_sub : ∀ C ∈ D.cliques, Wof C ⊆ D.cleanIn k C)
    (hW_card : ∀ C ∈ D.cliques, (Wof C).card = t)
    (hRem_ge : ∀ C ∈ D.cliques, k + 1 ≤ (D.cleanIn k C \ Wof C).card)
    (hC₀_rem : 4 * k + 1 ≤ C₀.card - t) :
    let W : Finset V := D.cliques.biUnion Wof
    HasUCVDSolution G k ↔ HasUCVDSolution (G.induce {v : V | v ∉ W}) k := by
  classical
  intro W
  have hW_in_C : ∀ C ∈ D.cliques, Wof C ⊆ C := fun C hC =>
    (hW_sub C hC).trans Finset.sdiff_subset
  have hW_disj_S : Disjoint W D.S := by
    rw [Finset.disjoint_left]
    intro v hvW hvS
    obtain ⟨C, hC, hvWC⟩ := Finset.mem_biUnion.mp hvW
    exact D.not_mem_S hC (hW_in_C C hC hvWC) hvS
  have hW_inter_C : ∀ C ∈ D.cliques, C ∩ W = Wof C := by
    intro C hC
    ext v
    simp only [Finset.mem_inter, W, Finset.mem_biUnion]
    constructor
    · rintro ⟨hvC, C', hC', hvW'⟩
      have hCeq : C = C' := D.unique_clique hC hC' hvC (hW_in_C C' hC' hvW')
      exact hCeq ▸ hvW'
    · intro hvW; exact ⟨hW_in_C C hC hvW, C, hC, hvW⟩
  constructor
  · -- Forward: given a solution `X` of `G` with `|X| ≤ k`, first swap `X ∩ Wof C` with true twins
    -- in `(cleanIn k C \ Wof C) \ X` to get an equivalent solution `X₁` disjoint from `W`, then
    -- removing `W` shrinks every surviving clique by exactly `t`!
    rintro ⟨X, hXcard, c, huc⟩
    -- For each `C ∈ D.cliques`, `|X ∩ Wof C| ≤ |(cleanIn k C \ Wof C) \ X|` because
    -- `|(cleanIn k C \ Wof C) \ X| + |X ∩ (cleanIn k C \ Wof C)| = |cleanIn k C \ Wof C| ≥ k + 1`
    -- and `|X ∩ Wof C| + |X ∩ (cleanIn k C \ Wof C)| ≤ |X| ≤ k`!
    have hrep_ex : ∀ C ∈ D.cliques,
        ∃ R ⊆ (D.cleanIn k C \ Wof C) \ X, R.card = (X ∩ Wof C).card := by
      intro C hC
      have hdisj : Disjoint (X ∩ Wof C) (X ∩ (D.cleanIn k C \ Wof C)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hun_sub : (X ∩ Wof C) ∪ (X ∩ (D.cleanIn k C \ Wof C)) ⊆ X :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hsum_le : (X ∩ Wof C).card + (X ∩ (D.cleanIn k C \ Wof C)).card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card hun_sub).trans hXcard
      have hpart : ((D.cleanIn k C \ Wof C) \ X).card +
          (X ∩ (D.cleanIn k C \ Wof C)).card = (D.cleanIn k C \ Wof C).card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter (D.cleanIn k C \ Wof C) X
      have hge := hRem_ge C hC
      exact Finset.exists_subset_card_eq (by omega)
    let Rof : Finset V → Finset V := fun C =>
      if h : C ∈ D.cliques then Classical.choose (hrep_ex C h) else ∅
    have hRof_sub : ∀ C ∈ D.cliques, Rof C ⊆ (D.cleanIn k C \ Wof C) \ X := by
      intro C hC; simp only [Rof, hC, ↓reduceDIte]; exact (Classical.choose_spec (hrep_ex C hC)).1
    have hRof_card : ∀ C ∈ D.cliques, (Rof C).card = (X ∩ Wof C).card := by
      intro C hC; simp only [Rof, hC, ↓reduceDIte]; exact (Classical.choose_spec (hrep_ex C hC)).2
    -- Build an explicit involution `σ : V ≃ V` swapping `X ∩ Wof C` with `Rof C` inside each `C`,
    -- which is a graph automorphism of `G` because both lie in `cleanIn k C` (true twins)!
    have hbijs : ∀ C ∈ D.cliques, ∃ e : {v : V // v ∈ X ∩ Wof C} ≃ {v : V // v ∈ Rof C}, True := by
      intro C hC
      refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
      rw [Fintype.card_coe, Fintype.card_coe, hRof_card C hC]
    let eOf : ∀ C, C ∈ D.cliques → {v : V // v ∈ X ∩ Wof C} ≃ {v : V // v ∈ Rof C} :=
      fun C hC => Classical.choose (hbijs C hC)
    -- Define `σ : V → V` directly
    let σFun : V → V := fun v =>
      if h : ∃ C ∈ D.cliques, v ∈ X ∩ Wof C then
        let C := Classical.choose h
        let hC := Classical.choose_spec h
        (eOf C hC.1 ⟨v, hC.2⟩).1
      else if h' : ∃ C ∈ D.cliques, v ∈ Rof C then
        let C := Classical.choose h'
        let hC := Classical.choose_spec h'
        ((eOf C hC.1).symm ⟨v, hC.2⟩).1
      else v
    have hdisj_XR : ∀ C₁ ∈ D.cliques, ∀ C₂ ∈ D.cliques, Disjoint (X ∩ Wof C₁) (Rof C₂) := by
      intro C₁ h1 C₂ h2
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (hRof_sub C₂ h2 hv2)).2 (Finset.mem_inter.mp hv1).1
    have hσ_invol : Function.Involutive σFun := by
      intro v
      by_cases h1 : ∃ C ∈ D.cliques, v ∈ X ∩ Wof C
      · set C := Classical.choose h1
        have hC := Classical.choose_spec h1
        have hσv : σFun v = (eOf C hC.1 ⟨v, hC.2⟩).1 := by simp only [σFun, h1, ↓reduceDIte, C]
        have hwR : σFun v ∈ Rof C := hσv ▸ (eOf C hC.1 ⟨v, hC.2⟩).2
        have hnot1 : ¬ ∃ C' ∈ D.cliques, σFun v ∈ X ∩ Wof C' := by
          rintro ⟨C', hC', hv'⟩
          exact Finset.disjoint_left.mp (hdisj_XR C' hC' C hC.1) hv' hwR
        have h2 : ∃ C' ∈ D.cliques, σFun v ∈ Rof C' := ⟨C, hC.1, hwR⟩
        rw [show σFun (σFun v) = ((eOf (Classical.choose h2) (Classical.choose_spec h2).1).symm
            ⟨σFun v, (Classical.choose_spec h2).2⟩).1 by
            simp only [σFun, hnot1, h2, ↓reduceDIte]]
        have hCeq : Classical.choose h2 = C := by
          have hmem1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            (hRof_sub _ (Classical.choose_spec h2).1 (Classical.choose_spec h2).2)).1).1
          have hmem2 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            (hRof_sub C hC.1 hwR)).1).1
          exact D.unique_clique (Classical.choose_spec h2).1 hC.1
            (Finset.mem_sdiff.mp hmem1).1 (Finset.mem_sdiff.mp hmem2).1
        have hstep : ∀ (C' : Finset V) (hC' : C' ∈ D.cliques) (hw' : σFun v ∈ Rof C'),
            C' = C → ((eOf C' hC').symm ⟨σFun v, hw'⟩).1 = v := by
          rintro _ hC' hw' rfl
          have harg : (⟨σFun v, hw'⟩ : {u : V // u ∈ Rof C}) = eOf C hC.1 ⟨v, hC.2⟩ :=
            Subtype.ext hσv
          rw [harg, Equiv.symm_apply_apply]
        exact hstep _ (Classical.choose_spec h2).1 (Classical.choose_spec h2).2 hCeq
      · by_cases h2 : ∃ C ∈ D.cliques, v ∈ Rof C
        · set C := Classical.choose h2
          have hC := Classical.choose_spec h2
          have hσv : σFun v = ((eOf C hC.1).symm ⟨v, hC.2⟩).1 := by
            simp only [σFun, h1, h2, ↓reduceDIte, C]
          have hwX : σFun v ∈ X ∩ Wof C := hσv ▸ ((eOf C hC.1).symm ⟨v, hC.2⟩).2
          have h1' : ∃ C' ∈ D.cliques, σFun v ∈ X ∩ Wof C' := ⟨C, hC.1, hwX⟩
          rw [show σFun (σFun v) = (eOf (Classical.choose h1') (Classical.choose_spec h1').1
              ⟨σFun v, (Classical.choose_spec h1').2⟩).1 by simp only [σFun, h1', ↓reduceDIte]]
          have hCeq : Classical.choose h1' = C :=
            D.unique_clique (Classical.choose_spec h1').1 hC.1
              (hW_in_C _ (Classical.choose_spec h1').1
                (Finset.mem_inter.mp (Classical.choose_spec h1').2).2)
              (hW_in_C C hC.1 (Finset.mem_inter.mp hwX).2)
          have hstep : ∀ (C' : Finset V) (hC' : C' ∈ D.cliques) (hw' : σFun v ∈ X ∩ Wof C'),
              C' = C → (eOf C' hC' ⟨σFun v, hw'⟩).1 = v := by
            rintro _ hC' hw' rfl
            have harg : (⟨σFun v, hw'⟩ : {u : V // u ∈ X ∩ Wof C}) =
                (eOf C hC.1).symm ⟨v, hC.2⟩ := Subtype.ext hσv
            rw [harg, Equiv.apply_symm_apply]
          exact hstep _ (Classical.choose_spec h1').1 (Classical.choose_spec h1').2 hCeq
        · have hσv : σFun v = v := by simp only [σFun, h1, h2, ↓reduceDIte]
          rw [hσv, hσv]
    -- `σFun` preserves membership in every `C ∈ D.cliques`, fixes `V \ ⋃ cleanIn`, and maps
    -- `cleanIn k C` to `cleanIn k C`!
    have hσ_clean : ∀ v, σFun v = v ∨ ∃ C ∈ D.cliques, v ∈ D.cleanIn k C ∧
      σFun v ∈ D.cleanIn k C := by
      intro v
      by_cases h1 : ∃ C ∈ D.cliques, v ∈ X ∩ Wof C
      · right
        set C := Classical.choose h1; have hC := Classical.choose_spec h1
        refine ⟨C, hC.1, hW_sub C hC.1 (Finset.mem_inter.mp hC.2).2, ?_⟩
        rw [show σFun v = (eOf C hC.1 ⟨v, hC.2⟩).1 by simp only [σFun, h1, ↓reduceDIte, C]]
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRof_sub C hC.1 (eOf C hC.1 ⟨v,
          hC.2⟩).2)).1).1
      · by_cases h2 : ∃ C ∈ D.cliques, v ∈ Rof C
        · right
          set C := Classical.choose h2; have hC := Classical.choose_spec h2
          refine ⟨C, hC.1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRof_sub C hC.1 hC.2)).1).1,
            ?_⟩
          rw [show σFun v =
            ((eOf C hC.1).symm ⟨v, hC.2⟩).1 by simp only [σFun, h1, h2, ↓reduceDIte, C]]
          exact hW_sub C hC.1 (Finset.mem_inter.mp ((eOf C hC.1).symm ⟨v, hC.2⟩).2).2
        · left; simp only [σFun, h1, h2, ↓reduceDIte]
    have hσ_adj : ∀ u v, G.Adj (σFun u) (σFun v) ↔ G.Adj u v := by
      have hdir : ∀ u v, G.Adj u v → G.Adj (σFun u) (σFun v) := by
        intro u v huv
        have hne : σFun u ≠ σFun v := fun h => G.ne_of_adj huv (hσ_invol.injective h)
        rcases hσ_clean u with hu | ⟨Cu, hCu, hu1, hu2⟩ <;>
        rcases hσ_clean v with hv | ⟨Cv, hCv, hv1, hv2⟩
        · rw [hu, hv]; exact huv
        · rw [hu]
          have h1 := (D.adj_cleanIn_iff hCv hv1).mp huv.symm
          exact ((D.adj_cleanIn_iff hCv hv2).mpr (by
            rcases h1 with ⟨huCv, _⟩ | huH
            · exact Or.inl ⟨huCv, fun h => hne (by rw [hu, h])⟩
            · exact Or.inr huH)).symm
        · rw [hv]
          have h1 := (D.adj_cleanIn_iff hCu hu1).mp huv
          exact (D.adj_cleanIn_iff hCu hu2).mpr (by
            rcases h1 with ⟨hvCu, _⟩ | hvH
            · exact Or.inl ⟨hvCu, fun h => hne (by rw [hv, h])⟩
            · exact Or.inr hvH)
        · by_cases hCeq : Cu = Cv
          · subst hCeq
            exact D.is_clique Cu hCu (σFun u) (Finset.mem_sdiff.mp hu2).1
              (σFun v) (Finset.mem_sdiff.mp hv2).1 hne
          · exact absurd huv (D.no_cross Cu hCu Cv hCv hCeq u (Finset.mem_sdiff.mp hu1).1
              v (Finset.mem_sdiff.mp hv1).1)
      intro u v
      exact ⟨fun h => by simpa [hσ_invol u, hσ_invol v] using hdir (σFun u) (σFun v) h, hdir u v⟩
    let σIso : G ≃g G :=
      { toEquiv := hσ_invol.toPerm σFun
        map_rel_iff' := fun {a b} => hσ_adj a b }
    -- Apply `σIso` to `X`: `X₁ = X.image σFun` is a UCVD solution of size `|X| ≤ k` and DISJOINT
    -- from `W`!
    let X₁ : Finset V := X.image σFun
    have hX₁card : X₁.card ≤ k := Finset.card_image_le.trans hXcard
    have huc0 : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c := by convert huc
    have hX₁uc : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X₁}) c := by
      refine isUniformClusterGraphOfSize_of_iso ?_ huc0
      refine
        { toFun := fun v => ⟨σFun v.1, by
            intro hmem
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
            exact v.2 (hσ_invol.injective heq ▸ hu)⟩
          invFun := fun w => ⟨σFun w.1, by
            intro hmem
            exact w.2 (Finset.mem_image.mpr ⟨σFun w.1, hmem, hσ_invol w.1⟩)⟩
          left_inv := fun v => Subtype.ext (hσ_invol v.1)
          right_inv := fun w => Subtype.ext (hσ_invol w.1)
          map_rel_iff' := fun {a b} => hσ_adj a.1 b.1 }
    have hX₁_disj_W : Disjoint X₁ W := by
      rw [Finset.disjoint_left]
      intro w hwX₁ hwW
      obtain ⟨u, huX, rfl⟩ := Finset.mem_image.mp hwX₁
      obtain ⟨C, hC, hσuW⟩ := Finset.mem_biUnion.mp hwW
      by_cases h1 : ∃ C' ∈ D.cliques, u ∈ X ∩ Wof C'
      · set C' := Classical.choose h1; have hC' := Classical.choose_spec h1
        have hσR : σFun u ∈ Rof C' := by
          rw [show σFun u = (eOf C' hC'.1 ⟨u, hC'.2⟩).1 by simp only [σFun, h1, ↓reduceDIte, C']]
          exact (eOf C' hC'.1 ⟨u, hC'.2⟩).2
        have hCeq : C' = C := D.unique_clique hC'.1 hC
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            (hRof_sub C' hC'.1 hσR)).1).1).1
          (hW_in_C C hC hσuW)
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRof_sub C' hC'.1 hσR)).1).2
          (hCeq ▸ hσuW)
      · by_cases h2 : ∃ C' ∈ D.cliques, u ∈ Rof C'
        · obtain ⟨C', hC', huR⟩ := h2
          exact (Finset.mem_sdiff.mp (hRof_sub C' hC' huR)).2 huX
        · have hσu : σFun u = u := by simp only [σFun, h1, h2, ↓reduceDIte]
          exact h1 ⟨C, hC, Finset.mem_inter.mpr ⟨huX, hσu ▸ hσuW⟩⟩
    -- Now in `G - X₁`, every surviving vertex `v ∉ W ∪ X₁` belongs to a clique `Q` of `G - X₁` of
    -- size `c ≥ 7k > 3k ≥ |S|`, so `Q` intersects a UNIQUE `C ∈ D.cliques`, and `Wof C ⊆ Q`!
    -- Therefore removing `W` reduces EVERY vertex's degree in `G - X₁` by EXACTLY `t`!
    have hc_ge_7k : 7 * k ≤ c := by
      have := clique_size_le_of_ucvd hX₁card hX₁uc (D.is_clique C₀ hC₀) (by omega)
      omega
    let X' : Finset {v : V // v ∉ W} := Finset.univ.filter fun v => v.1 ∈ X₁
    have hX'card : X'.card ≤ k := by
      have hsub : X'.map (Function.Embedding.subtype _) ⊆ X₁ := by
        intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp hu).2
      calc X'.card = (X'.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
        _ ≤ X₁.card := Finset.card_le_card hsub
        _ ≤ k := hX₁card
    have hres : IsUniformClusterGraphOfSize
        ((G.induce {v : V | v ∉ W}).induce {v | v ∉ X'}) (c - t) := by
      rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hX₁uc ⊢
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans] at hX₁uc ⊢
        intro u v w huw huv hvw
        have huX : u.1.1 ∉ X₁ := fun h => u.2 (by simp [X', h])
        have hvX : v.1.1 ∉ X₁ := fun h => v.2 (by simp [X', h])
        have hwX : w.1.1 ∉ X₁ := fun h => w.2 (by simp [X', h])
        exact hX₁uc.1 ⟨u.1.1, huX⟩ ⟨v.1.1, hvX⟩ ⟨w.1.1, hwX⟩
          (fun h => huw (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))) huv hvw
      · intro u
        have huX : u.1.1 ∉ X₁ := fun h => u.2 (by simp [X', h])
        have hdeg := hX₁uc.2 ⟨u.1.1, huX⟩
        rw [degree_induce_compl_eq] at hdeg
        let N1 := Finset.univ.filter fun w : V => w ∉ X₁ ∧ G.Adj u.1.1 w
        have hdeg_new : ((G.induce {v : V | v ∉ W}).induce {v | v ∉ X'}).degree u =
            (N1 \ W).card := by
          rw [SimpleGraph.degree]
          refine Finset.card_bij (fun w _ => w.1.1) ?_ ?_ ?_
          · intro w hw
            have hadj : G.Adj u.1.1 w.1.1 :=
              (SimpleGraph.mem_neighborFinset
                ((G.induce {v : V | v ∉ W}).induce {v | v ∉ X'}) u w).mp hw
            have hwX : w.1.1 ∉ X₁ := fun h => w.2 (by simp [X', h])
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, hadj⟩, w.1.2⟩
          · intro a _ b _ hab; exact Subtype.ext (Subtype.ext hab)
          · intro w hw
            obtain ⟨hwN, hwW⟩ := Finset.mem_sdiff.mp hw
            obtain ⟨_, hwX, hadj⟩ := Finset.mem_filter.mp hwN
            exact ⟨⟨⟨w, hwW⟩, by simp [X', hwX]⟩,
              (SimpleGraph.mem_neighborFinset
                ((G.induce {v : V | v ∉ W}).induce {v | v ∉ X'}) u _).mpr hadj, rfl⟩
        rw [hdeg_new]
        -- Find the unique clique `C ∈ D.cliques` intersecting `{u.1.1} ∪ N1`
        have hexC : ∃ C ∈ D.cliques, ∃ x ∈ C, x ∉ X₁ ∧ (x = u.1.1 ∨ G.Adj u.1.1 x) := by
          by_cases huS : u.1.1 ∈ D.S
          · -- Since `N1.card = c - 1 ≥ 7k - 1 > 3k ≥ |S|`, some `x ∈ N1` lies outside `S`
            have hexN : ∃ x ∈ N1, x ∉ D.S := by
              by_contra hall; push Not at hall
              have hle : N1.card ≤ D.S.card := Finset.card_le_card hall
              change N1.card + 1 = c at hdeg; omega
            obtain ⟨x, hxN, hxS⟩ := hexN
            obtain ⟨C, hC, hxC⟩ := D.cover x hxS
            obtain ⟨_, hxX, hux⟩ := Finset.mem_filter.mp hxN
            exact ⟨C, hC, x, hxC, hxX, Or.inr hux⟩
          · obtain ⟨C, hC, huC⟩ := D.cover u.1.1 huS
            exact ⟨C, hC, u.1.1, huC, huX, Or.inl rfl⟩
        obtain ⟨C, hC, x, hxC, hxX, hux⟩ := hexC
        -- Show `N1 ∩ W = Wof C`!
        have hinter : N1 ∩ W = Wof C := by
          ext w
          simp only [Finset.mem_inter, N1, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hwX, huw⟩, hwW⟩
            obtain ⟨C', hC', hwW'⟩ := Finset.mem_biUnion.mp hwW
            have hC'eq : C' = C := by
              by_contra hne
              rcases hux with rfl | hux'
              · exact D.no_cross C hC C' hC' (fun h => hne h.symm) u.1.1 hxC w
                  (hW_in_C C' hC' hwW') huw
              · have hxw_ne : (⟨x, hxX⟩ : {v : V // v ∉ X₁}) ≠ ⟨w, hwX⟩ :=
                  fun h => hne (D.unique_clique hC' hC (hW_in_C C' hC' hwW')
                    (Subtype.mk.inj h ▸ hxC))
                have hxw := (isClusterGraph_iff_adj_trans.mp hX₁uc.1)
                  ⟨x, hxX⟩ ⟨u.1.1, huX⟩ ⟨w, hwX⟩ hxw_ne hux'.symm huw
                exact D.no_cross C hC C' hC' (fun h => hne h.symm) x hxC w
                  (hW_in_C C' hC' hwW') hxw
            exact hC'eq ▸ hwW'
          · intro hwWC
            have hwW : w ∈ W := Finset.mem_biUnion.mpr ⟨C, hC, hwWC⟩
            have hwX : w ∉ X₁ := Finset.disjoint_right.mp hX₁_disj_W hwW
            have hwu_ne : w ≠ u.1.1 := fun h => u.1.2 (h ▸ hwW)
            refine ⟨⟨hwX, ?_⟩, hwW⟩
            rcases hux with rfl | hux'
            · exact D.is_clique C hC u.1.1 hxC w (hW_in_C C hC hwWC) hwu_ne.symm
            · by_cases hwx_eq : w = x
              · exact hwx_eq ▸ hux'
              · have hwx : G.Adj w x := D.is_clique C hC w (hW_in_C C hC hwWC) x hxC hwx_eq
                exact (isClusterGraph_iff_adj_trans.mp hX₁uc.1)
                  ⟨u.1.1, huX⟩ ⟨x, hxX⟩ ⟨w,
                    hwX⟩ (fun h => hwu_ne (Subtype.mk.inj h).symm) hux' hwx.symm
        have hcard_inter : (N1 ∩ W).card = t := by rw [hinter, hW_card C hC]
        have hpart := Finset.card_sdiff_add_card_inter N1 W
        rw [hcard_inter] at hpart
        have hct : t + 1 ≤ c := by
          have h1 : C₀.card - k ≤ c := clique_size_le_of_ucvd hX₁card
            (isUniformClusterGraphOfSize_iff_cluster_and_deg.mpr hX₁uc)
            (D.is_clique C₀ hC₀) (by omega)
          omega
        change N1.card + 1 = c at hdeg; omega
    exact ⟨X', hX'card, c - t, by convert hres⟩
  · -- Backward: given a solution `X'` of `G - W` with `|X'| ≤ k`, lift `X = X'.map subtype`.
    -- Every clique of `(G - W) - X'` has size `c' ≥ |C₀ \ W| - k ≥ 4k + 1 - k = 3k + 1 > |S|`,
    -- so it intersects a unique `C ∈ D.cliques` and contains a surviving `v_C ∈ cleanIn k C \ W`;
    -- re-adding `W` appends `Wof C` (size `t`) to that clique, making all cliques of size `c' + t`!
    rintro ⟨X', hX'card, c', huc'⟩
    let X : Finset V := X'.map (Function.Embedding.subtype _)
    have hXcard : X.card ≤ k := by rw [Finset.card_map]; exact hX'card
    have hX_disj_W : Disjoint X W := by
      rw [Finset.disjoint_left]
      intro v hvX
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hvX
      exact u.2
    have huc'0 : IsUniformClusterGraphOfSize
        ((G.induce {v : V | v ∉ W}).induce {v | v ∉ X'}) c' := by convert huc'
    have huc_wx : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ W ∪ X}) c' := by
      refine isUniformClusterGraphOfSize_of_iso ?_ huc'0
      refine
        { toFun := fun w => ⟨w.1.1, by
            intro hmem
            rcases Finset.mem_union.mp hmem with hW | hX
            · exact w.1.2 hW
            · obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hX
              exact w.2 (Subtype.ext heq ▸ hz)⟩
          invFun := fun v => ⟨⟨v.1, fun h => v.2 (Finset.mem_union_left _ h)⟩, by
            intro hmem
            exact v.2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v.1, _⟩, hmem, rfl⟩))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    -- Lower bound on `c'`: `C₀ \ W` is a clique of size `C₀.card - t ≥ 4k + 1`, so `c' ≥ 3k + 1`!
    have hC₀W_card : (C₀ \ W).card = C₀.card - t := by
      have h1 := Finset.card_sdiff_add_card_inter C₀ W
      rw [hW_inter_C C₀ hC₀, hW_card C₀ hC₀] at h1; omega
    have hc'_ge : 3 * k + 1 ≤ c' := by
      have hne : ((C₀ \ W) \ X).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.le_card_sdiff X (C₀ \ W)
        omega
      have hle : ((C₀ \ W) \ X).card ≤ c' := by
        have hsub : (C₀ \ W) \ X = C₀ \ (W ∪ X) := by ext v; simp [and_assoc]
        rw [hsub]
        exact clique_sdiff_card_le_of_ucvd huc_wx (D.is_clique C₀ hC₀) (hsub ▸ hne)
      have := Finset.le_card_sdiff X (C₀ \ W)
      omega
    -- Every `C ∈ D.cliques` has a surviving clean vertex `v_C ∈ (cleanIn k C \ Wof C) \ X`
    have hsurv : ∀ C ∈ D.cliques, ∃ v ∈ D.cleanIn k C \ Wof C, v ∉ X := by
      intro C hC
      have hpos : 0 < ((D.cleanIn k C \ Wof C) \ X).card := by
        have := Finset.le_card_sdiff X (D.cleanIn k C \ Wof C)
        have hge := hRem_ge C hC
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
    -- Notice: any surviving vertex `u ∉ W ∪ X` is adjacent in `G` to `w ∈ Wof C` iff `u` is
    -- adjacent in `G` to `v_C` (or `u = v_C`), because `w` and `v_C` are true twins in `cleanIn k
    -- C`!
    have htwin_adj : ∀ C ∈ D.cliques, ∀ w ∈ D.cleanIn k C, ∀ v ∈ D.cleanIn k C,
        ∀ u : V, u ≠ w → u ≠ v → (G.Adj u w ↔ G.Adj u v) := by
      intro C hC w hw v hv u huw huv
      rw [G.adj_comm u w, G.adj_comm u v, D.adj_cleanIn_iff hC hw, D.adj_cleanIn_iff hC hv]
      simp [huw, huv]
    have hres : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) (c' + t) := by
      rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at huc_wx ⊢
      have hcl' := isClusterGraph_iff_adj_trans.mp huc_wx.1
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u v w huw huv hvw
        -- Replace any endpoint in `W` by its surviving clean twin `v_C ∉ W ∪ X`
        have hlift : ∀ z : V, z ∉ X →
            ∃ z' : V, z' ∉ W ∪ X ∧ (z' = z ∨ ∃ C ∈ D.cliques, z ∈ Wof C ∧
              z' ∈ D.cleanIn k C \ Wof C) := by
          intro z hzX
          by_cases hzW : z ∈ W
          · obtain ⟨C, hC, hzWC⟩ := Finset.mem_biUnion.mp hzW
            obtain ⟨z', hz'clean, hz'X⟩ := hsurv C hC
            have hz'W : z' ∉ W := by
              intro hmem
              obtain ⟨C', hC', hz'W'⟩ := Finset.mem_biUnion.mp hmem
              have hCeq : C = C' := D.unique_clique hC hC'
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz'clean).1).1 (hW_in_C C' hC' hz'W')
              exact (Finset.mem_sdiff.mp hz'clean).2 (hCeq ▸ hz'W')
            exact ⟨z', by simp [hz'W, hz'X], Or.inr ⟨C, hC, hzWC, hz'clean⟩⟩
          · exact ⟨z, by simp [hzW, hzX], Or.inl rfl⟩
        -- Helper: if `a, b ∉ X` and `a', b'` are their lifts, `G.Adj a b → (a' = b' ∨ G.Adj a' b')`
        have hsame_or_adj : ∀ a b a' b',
            (a' = a ∨ ∃ C ∈ D.cliques, a ∈ Wof C ∧ a' ∈ D.cleanIn k C \ Wof C) →
            (b' = b ∨ ∃ C ∈ D.cliques, b ∈ Wof C ∧ b' ∈ D.cleanIn k C \ Wof C) →
            G.Adj a b → a' = b' ∨ G.Adj a' b' := by
          intro a b a' b' ha hb hab
          rcases ha with rfl | ⟨Ca, hCa, haW, ha'⟩ <;> rcases hb with rfl | ⟨Cb, hCb, hbW, hb'⟩
          · exact Or.inr hab
          · by_cases h : a' = b'
            · exact Or.inl h
            · right
              have h1 := (htwin_adj Cb hCb b (hW_sub Cb hCb hbW) b' (Finset.mem_sdiff.mp hb').1
                a' (G.ne_of_adj hab) h).mp hab
              exact h1
          · by_cases h : a' = b'
            · exact Or.inl h
            · right
              have h1 := (htwin_adj Ca hCa a (hW_sub Ca hCa haW) a' (Finset.mem_sdiff.mp ha').1
                b' (G.ne_of_adj hab.symm) (Ne.symm h)).mp hab.symm
              exact h1.symm
          · have hCeq : Ca = Cb := by
              by_contra hne
              exact D.no_cross Ca hCa Cb hCb hne a (hW_in_C Ca hCa haW) b
                (hW_in_C Cb hCb hbW) hab
            subst hCeq
            by_cases h : a' = b'
            · exact Or.inl h
            · exact Or.inr (D.is_clique Ca hCa a'
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha').1).1
                b' (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb').1).1 h)
        obtain ⟨u', hu'WX, hu'⟩ := hlift u.1 u.2
        obtain ⟨v', hv'WX, hv'⟩ := hlift v.1 v.2
        obtain ⟨w', hw'WX, hw'⟩ := hlift w.1 w.2
        have h1 := hsame_or_adj u.1 v.1 u' v' hu' hv' huv
        have h2 := hsame_or_adj v.1 w.1 v' w' hv' hw' hvw
        have huw_lift : u' = w' ∨ G.Adj u' w' := by
          rcases h1 with rfl | h1'
          · exact h2
          · rcases h2 with rfl | h2'
            · exact Or.inr h1'
            · by_cases h : u' = w'
              · exact Or.inl h
              · exact Or.inr (hcl' ⟨u', hu'WX⟩ ⟨v', hv'WX⟩ ⟨w', hw'WX⟩
                  (fun heq => h (Subtype.mk.inj heq)) h1' h2')
        have huw_ne : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
        rcases hu' with rfl | ⟨Cu, hCu, huW, hu'c⟩ <;> rcases hw' with rfl | ⟨Cw, hCw, hwW, hw'c⟩
        · rcases huw_lift with h | h
          · exact absurd h huw_ne
          · exact h
        · rcases huw_lift with rfl | h
          · exact (D.adj_cleanIn_iff hCw (hW_sub Cw hCw hwW)).mpr
              (Or.inl ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw'c).1).1, huw_ne⟩) |>.symm
          · exact (htwin_adj Cw hCw w.1 (hW_sub Cw hCw hwW) w' (Finset.mem_sdiff.mp hw'c).1
              u.1 huw_ne (G.ne_of_adj h)).mpr h
        · rcases huw_lift with rfl | h
          · exact (D.adj_cleanIn_iff hCu (hW_sub Cu hCu huW)).mpr
              (Or.inl ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu'c).1).1, huw_ne.symm⟩)
          · exact ((htwin_adj Cu hCu u.1 (hW_sub Cu hCu huW) u' (Finset.mem_sdiff.mp hu'c).1
              w.1 huw_ne.symm (G.ne_of_adj h.symm)).mpr h.symm).symm
        · have hCeq : Cu = Cw := by
            rcases huw_lift with h | h
            · exact D.unique_clique hCu hCw
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu'c).1).1
                (h ▸ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw'c).1).1)
            · by_contra hne
              exact D.no_cross Cu hCu Cw hCw hne u'
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu'c).1).1 w'
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw'c).1).1 h
          subst hCeq
          exact D.is_clique Cu hCu u.1 (hW_in_C Cu hCu huW) w.1 (hW_in_C Cu hCu hwW) huw_ne
      · intro u
        let Nu := Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u.1 w
        have hdegNu : (G.induce {v : V | v ∉ X}).degree u = Nu.card := by
          convert degree_induce_compl_eq (G := G) (X := X) u
        rw [hdegNu]
        by_cases huW : u.1 ∈ W
        · obtain ⟨C, hC, huWC⟩ := Finset.mem_biUnion.mp huW
          obtain ⟨v, hvclean, hvX⟩ := hsurv C hC
          have hvW : v ∉ W := by
            intro hmem; obtain ⟨C', hC', hvW'⟩ := Finset.mem_biUnion.mp hmem
            have hCeq := D.unique_clique hC hC'
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvclean).1).1 (hW_in_C C' hC' hvW')
            exact (Finset.mem_sdiff.mp hvclean).2 (hCeq ▸ hvW')
          have hvWX : v ∉ W ∪ X := by simp [hvW, hvX]
          have hdegv := huc_wx.2 ⟨v, hvWX⟩
          rw [degree_induce_compl_eq] at hdegv
          let Nv := Finset.univ.filter fun w : V => w ∉ W ∪ X ∧ G.Adj v w
          -- `Nu = (Nv ∪ {v}) ∪ (Wof C).erase u.1` (disjoint union!)
          have hNu_eq : Nu = (Nv ∪ {v}) ∪ (Wof C).erase u.1 := by
            ext w
            simp only [Nu, Nv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨hwX, huw⟩
              by_cases hwW : w ∈ W
              · right
                obtain ⟨C', hC', hwW'⟩ := Finset.mem_biUnion.mp hwW
                have hCeq : C' = C := by
                  by_contra hne
                  exact D.no_cross C hC C' hC' (fun h => hne h.symm) u.1 (hW_in_C C hC huWC)
                    w (hW_in_C C' hC' hwW') huw
                exact ⟨G.ne_of_adj huw.symm, hCeq ▸ hwW'⟩
              · left
                by_cases hwv : w = v
                · exact Or.inr hwv
                · left
                  refine ⟨by simp [hwW, hwX], ?_⟩
                  exact ((htwin_adj C hC u.1 (hW_sub C hC huWC) v (Finset.mem_sdiff.mp hvclean).1
                    w (G.ne_of_adj huw.symm) hwv).mp huw.symm).symm
            · rintro ((⟨hwWX, hvw⟩ | rfl) | ⟨hwu, hwWC⟩)
              · have hwX : w ∉ X := fun h => hwWX (Or.inr h)
                have hwu : w ≠ u.1 := fun h => hwWX (Or.inl (h ▸ huW))
                refine ⟨hwX, ?_⟩
                exact ((htwin_adj C hC u.1 (hW_sub C hC huWC) v (Finset.mem_sdiff.mp hvclean).1
                  w hwu (G.ne_of_adj hvw.symm)).mpr hvw.symm).symm
              · exact ⟨hvX, D.is_clique C hC u.1 (hW_in_C C hC huWC) w
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvclean).1).1 (fun h => hvW (h ▸ huW))⟩
              · exact ⟨Finset.disjoint_right.mp hX_disj_W (Finset.mem_biUnion.mpr ⟨C, hC, hwWC⟩),
                  D.is_clique C hC u.1 (hW_in_C C hC huWC) w (hW_in_C C hC hwWC) hwu.symm⟩
          have hdisj1 : Disjoint Nv {v} := by
            simp [Finset.disjoint_singleton_right, Nv]
          have hdisj2 : Disjoint (Nv ∪ {v}) ((Wof C).erase u.1) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have hwW : w ∈ W := Finset.mem_biUnion.mpr ⟨C, hC, (Finset.mem_erase.mp hw2).2⟩
            rcases Finset.mem_union.mp hw1 with hwNv | hwv
            · exact (Finset.mem_filter.mp hwNv).2.1 (Finset.mem_union_left _ hwW)
            · rw [Finset.mem_singleton] at hwv; subst hwv; exact hvW hwW
          rw [hNu_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
            Finset.card_singleton, Finset.card_erase_of_mem huWC, hW_card C hC]
          have htpos : 1 ≤ t := by rw [← hW_card C hC]; exact Finset.card_pos.mpr ⟨u.1, huWC⟩
          change Nv.card + 1 = c' at hdegv; omega
        · have huX : u.1 ∉ X := u.2
          have huWX : u.1 ∉ W ∪ X := by simp [huW, huX]
          have hdegu := huc_wx.2 ⟨u.1, huWX⟩
          rw [degree_induce_compl_eq] at hdegu
          let Nu' := Finset.univ.filter fun w : V => w ∉ W ∪ X ∧ G.Adj u.1 w
          -- Find the unique clique `C ∈ D.cliques` intersecting `{u.1} ∪ Nu'` (using `c' ≥ 3k + 1 >
          -- |S|`)
          have hexC : ∃ C ∈ D.cliques, ∃ x ∈ C, x ∉ W ∪ X ∧ (x = u.1 ∨ G.Adj u.1 x) := by
            by_cases huS : u.1 ∈ D.S
            · have hexN : ∃ x ∈ Nu', x ∉ D.S := by
                by_contra hall; push Not at hall
                have hsub : Nu' ⊆ D.S.erase u.1 := fun x hx =>
                  Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2.2).symm, hall x hx⟩
                have hle : Nu'.card ≤ D.S.card - 1 := by
                  rw [← Finset.card_erase_of_mem huS]; exact Finset.card_le_card hsub
                change Nu'.card + 1 = c' at hdegu; omega
              obtain ⟨x, hxN, hxS⟩ := hexN
              obtain ⟨C, hC, hxC⟩ := D.cover x hxS
              obtain ⟨_, hxWX, hux⟩ := Finset.mem_filter.mp hxN
              exact ⟨C, hC, x, hxC, hxWX, Or.inr hux⟩
            · obtain ⟨C, hC, huC⟩ := D.cover u.1 huS
              exact ⟨C, hC, u.1, huC, huWX, Or.inl rfl⟩
          obtain ⟨C, hC, x, hxC, hxWX, hux⟩ := hexC
          -- Show `Nu = Nu' ∪ Wof C` (disjoint union!)
          have hNu_eq : Nu = Nu' ∪ Wof C := by
            ext w
            simp only [Nu, Nu', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hwX, huw⟩
              by_cases hwW : w ∈ W
              · right
                obtain ⟨C', hC', hwW'⟩ := Finset.mem_biUnion.mp hwW
                obtain ⟨v', hv'c, hv'X⟩ := hsurv C' hC'
                have hv'W : v' ∉ W := by
                  intro hmem; obtain ⟨C'', hC'', hv'W'⟩ := Finset.mem_biUnion.mp hmem
                  have hCeq := D.unique_clique hC' hC''
                    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv'c).1).1 (hW_in_C C'' hC'' hv'W')
                  exact (Finset.mem_sdiff.mp hv'c).2 (hCeq ▸ hv'W')
                have hv'WX : v' ∉ W ∪ X := by simp [hv'W, hv'X]
                have hC'eq : C' = C := by
                  by_contra hne
                  rcases hux with rfl | hux'
                  · exact D.no_cross C hC C' hC' (fun h => hne h.symm) u.1 hxC w
                      (hW_in_C C' hC' hwW') huw
                  · have huv' : u.1 = v' ∨ G.Adj u.1 v' := by
                      by_cases h : u.1 = v'
                      · exact Or.inl h
                      · exact Or.inr ((htwin_adj C' hC' w (hW_sub C' hC' hwW') v'
                          (Finset.mem_sdiff.mp hv'c).1 u.1 (G.ne_of_adj huw) h).mp huw)
                    rcases huv' with rfl | huv'
                    · exact D.no_cross C hC C' hC' (fun h => hne h.symm) x hxC u.1
                        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv'c).1).1 hux'.symm
                    · have hxv'_ne : (⟨x, hxWX⟩ : {z : V // z ∉ W ∪ X}) ≠ ⟨v', hv'WX⟩ :=
                        fun h => hne (D.unique_clique hC' hC
                          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv'c).1).1
                          (Subtype.mk.inj h ▸ hxC))
                      have hxv' := hcl' ⟨x, hxWX⟩ ⟨u.1, huWX⟩ ⟨v', hv'WX⟩ hxv'_ne hux'.symm huv'
                      exact D.no_cross C hC C' hC' (fun h => hne h.symm) x hxC v'
                        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv'c).1).1 hxv'
                exact hC'eq ▸ hwW'
              · exact Or.inl ⟨by simp [hwW, hwX], huw⟩
            · rintro (⟨hwWX, huw⟩ | hwWC)
              · exact ⟨fun h => hwWX (Or.inr h), huw⟩
              · have hwW : w ∈ W := Finset.mem_biUnion.mpr ⟨C, hC, hwWC⟩
                refine ⟨Finset.disjoint_right.mp hX_disj_W hwW, ?_⟩
                rcases hux with rfl | hux'
                · exact D.is_clique C hC u.1 hxC w (hW_in_C C hC hwWC) (fun h => huW (h ▸ hwW))
                · obtain ⟨v, hvc, hvX⟩ := hsurv C hC
                  have hvW : v ∉ W := by
                    intro hmem; obtain ⟨C', hC', hvW'⟩ := Finset.mem_biUnion.mp hmem
                    have hCeq := D.unique_clique hC hC'
                      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvc).1).1 (hW_in_C C' hC' hvW')
                    exact (Finset.mem_sdiff.mp hvc).2 (hCeq ▸ hvW')
                  have hvWX : v ∉ W ∪ X := by simp [hvW, hvX]
                  by_cases huv_eq : u.1 = v
                  · exact D.is_clique C hC u.1
                      (huv_eq ▸ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvc).1).1) w
                      (hW_in_C C hC hwWC) (fun h => huW (h ▸ hwW))
                  · have huv : G.Adj u.1 v := by
                      by_cases hxv : x = v
                      · exact hxv ▸ hux'
                      · have hxv_adj : G.Adj x v := D.is_clique C hC x hxC v
                          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvc).1).1 hxv
                        exact hcl' ⟨u.1, huWX⟩ ⟨x, hxWX⟩ ⟨v, hvWX⟩
                          (fun h => huv_eq (Subtype.mk.inj h)) hux' hxv_adj
                    exact (htwin_adj C hC w (hW_sub C hC hwWC) v (Finset.mem_sdiff.mp hvc).1
                      u.1 (fun h => huW (h ▸ hwW)) huv_eq).mpr huv
          have hdisj : Disjoint Nu' (Wof C) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact (Finset.mem_filter.mp hw1).2.1 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨C, hC, hw2⟩))
          rw [hNu_eq, Finset.card_union_of_disjoint hdisj, hW_card C hC]
          change Nu'.card + 1 = c' at hdegu; omega
    exact ⟨X, hXcard, c' + t, by convert hres⟩

/-! ### `Red7`, `Red8`, `Red10` when `|L'| ≥ 2k + 1` -/

/-- `L'`: cliques `C ∈ C` that are NOT a heavy neighbor of any `s ∈ S` and satisfy
`|C \ N(C)| ≥ k + 1`. -/
@[expose] def Lprime [DecidableRel G.Adj] (k : ℕ) : Finset (Finset V) :=
  D.cliques.filter fun C => D.heavyS k C = ∅ ∧ k + 1 ≤ (D.cleanIn k C).card

theorem Lprime_def [DecidableRel G.Adj] (k : ℕ) :
    D.Lprime k = D.cliques.filter (fun C => D.heavyS k C = ∅ ∧ k + 1 ≤ (D.cleanIn k C).card) := rfl

/-- Every clean vertex `u ∈ C \ N(C)` of `C ∈ L'` has degree `|C| - 1` in `G` (and no neighbors
outside `C`). -/
theorem cleanIn_Lprime_neighbors [DecidableRel G.Adj] {k : ℕ} {C : Finset V}
    (hCL : C ∈ D.Lprime k) {u : V} (hu : u ∈ D.cleanIn k C) {w : V} :
    G.Adj u w ↔ w ∈ C ∧ w ≠ u := by
  obtain ⟨hC, hH0, _⟩ := Finset.mem_filter.mp hCL
  rw [D.adj_cleanIn_iff hC hu, hH0]
  simp

/-- **Lemma (Determining `c = d + 1` when `|L'| ≥ 2k + 1`)**: If `|L'| ≥ 2k + 1` and `(G, k)` has
a `UCVD` solution `X` of size `≤ k` with target clique size `c`, then at least `|L'| - k ≥ k + 1`
cliques `C ∈ L'` have `|C| = c`. Hence `c` is the UNIQUE size occurring at least `k + 1` times in
`L'`. -/
theorem Lprime_majority_size [DecidableRel G.Adj] {k c : ℕ}
    (hL : 2 * k + 1 ≤ (D.Lprime k).card)
    {X : Finset V} (hXcard : X.card ≤ k)
    (huc : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c) :
    k + 1 ≤ ((D.Lprime k).filter fun C => C.card = c).card := by
  classical
  -- Every `C ∈ L'` disjoint from `X` must have `|C| = c` (since it has a clean vertex `u ∉ X`,
  -- whose entire neighborhood is `C \ {u}`, disjoint from `X`)!
  have hdisj_eq : ∀ C ∈ D.Lprime k, Disjoint C X → C.card = c := by
    intro C hCL hdisj
    obtain ⟨hC, _, hge⟩ := Finset.mem_filter.mp hCL
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (D.cleanIn k C).card)
    have huC : u ∈ C := (Finset.mem_sdiff.mp hu).1
    have huX : u ∉ X := Finset.disjoint_left.mp hdisj huC
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨u, huX⟩
    rw [degree_induce_compl_eq] at hdeg
    have hnbr : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w) = C.erase u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        D.cleanIn_Lprime_neighbors hCL hu]
      exact ⟨fun ⟨_, hwC, hne⟩ => ⟨hne, hwC⟩,
        fun ⟨hne, hwC⟩ => ⟨Finset.disjoint_left.mp hdisj hwC, hwC, hne⟩⟩
    rw [hnbr, Finset.card_erase_of_mem huC] at hdeg
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, huC⟩
    omega
  -- At most `|X| ≤ k` cliques in `L'` can intersect `X` (since cliques are pairwise disjoint)
  let hit := (D.Lprime k).filter fun C => ¬ Disjoint C X
  have hhit_le : hit.card ≤ X.card := by
    by_cases hne : hit.Nonempty
    · obtain ⟨C₀, hC₀⟩ := hne
      have hch : ∀ C ∈ hit, ∃ u ∈ C, u ∈ X := fun C hC =>
        Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC).2
      let v₀ : V := Classical.choose (hch C₀ hC₀)
      let f : Finset V → V := fun C =>
        if h : C ∈ hit then Classical.choose (hch C h) else v₀
      have hinj : Set.InjOn f hit := by
        intro C₁ h1 C₂ h2 heq
        have h1' : C₁ ∈ hit := h1
        have h2' : C₂ ∈ hit := h2
        simp only [f, h1', h2', ↓reduceDIte] at heq
        exact D.unique_clique (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1
          (Classical.choose_spec (hch C₁ h1')).1 (heq ▸ (Classical.choose_spec (hch C₂ h2')).1)
      have hmaps : hit.image f ⊆ X := by
        intro x hx; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
        simp only [f, hC, ↓reduceDIte]; exact (Classical.choose_spec (hch C hC)).2
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmaps
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsub : D.Lprime k \ hit ⊆ (D.Lprime k).filter fun C => C.card = c := by
    intro C hC
    obtain ⟨hCL, hnh⟩ := Finset.mem_sdiff.mp hC
    have hdisj : Disjoint C X := by
      by_contra hnd; exact hnh (Finset.mem_filter.mpr ⟨hCL, hnd⟩)
    exact Finset.mem_filter.mpr ⟨hCL, hdisj_eq C hCL hdisj⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h1
  dsimp only [hit] at hhit_le
  omega

/-- Uniqueness of the majority size `c` in `L'`: if `|L'| ≥ 2k + 1` and `c` is ANY value with
`k + 1 ≤ |{C ∈ L' | |C| = c}|`, then EVERY `UCVD` solution `X` of size `≤ k` MUST have target
clique size `c`! -/
theorem Lprime_size_forced [DecidableRel G.Adj] {k c c' : ℕ}
    (_hL : 2 * k + 1 ≤ (D.Lprime k).card)
    (hmaj : k + 1 ≤ ((D.Lprime k).filter fun C => C.card = c).card)
    {X : Finset V} (hXcard : X.card ≤ k)
    (huc : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c') :
    c' = c := by
  classical
  -- By pigeonhole, some `C ∈ L'` of size `c` is disjoint from `X`
  let Mc := (D.Lprime k).filter fun C => C.card = c
  have hex : ∃ C ∈ Mc, Disjoint C X := by
    by_contra hall; push Not at hall
    have hMc_ne : Mc.Nonempty := Finset.card_pos.mp (by change k + 1 ≤ Mc.card at hmaj; omega)
    obtain ⟨C₀, hC₀⟩ := hMc_ne
    have hch : ∀ C ∈ Mc, ∃ u ∈ C, u ∈ X := fun C hC => Finset.not_disjoint_iff.mp (hall C hC)
    let v₀ : V := Classical.choose (hch C₀ hC₀)
    let f : Finset V → V := fun C =>
      if h : C ∈ Mc then Classical.choose (hch C h) else v₀
    have hinj : Set.InjOn f Mc := by
      intro C₁ h1 C₂ h2 heq
      have h1' : C₁ ∈ Mc := h1
      have h2' : C₂ ∈ Mc := h2
      simp only [f, h1', h2', ↓reduceDIte] at heq
      exact D.unique_clique (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1
        (Classical.choose_spec (hch C₁ h1')).1 (heq ▸ (Classical.choose_spec (hch C₂ h2')).1)
    have hmaps : Mc.image f ⊆ X := by
      intro x hx; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
      simp only [f, hC, ↓reduceDIte]; exact (Classical.choose_spec (hch C hC)).2
    have hle : Mc.card ≤ X.card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmaps
    change k + 1 ≤ Mc.card at hmaj
    omega
  obtain ⟨C, hCM, hdisj⟩ := hex
  obtain ⟨hCL, hCcard⟩ := Finset.mem_filter.mp hCM
  obtain ⟨hC, _, hge⟩ := Finset.mem_filter.mp hCL
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (D.cleanIn k C).card)
  have huC : u ∈ C := (Finset.mem_sdiff.mp hu).1
  have huX : u ∉ X := Finset.disjoint_left.mp hdisj huC
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨u, huX⟩
  rw [degree_induce_compl_eq] at hdeg
  have hnbr : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w) = C.erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      D.cleanIn_Lprime_neighbors hCL hu]
    exact ⟨fun ⟨_, hwC, hne⟩ => ⟨hne, hwC⟩,
      fun ⟨hne, hwC⟩ => ⟨Finset.disjoint_left.mp hdisj hwC, hwC, hne⟩⟩
  rw [hnbr, Finset.card_erase_of_mem huC, hCcard] at hdeg
  have hcpos : 1 ≤ c := by rw [← hCcard]; exact Finset.card_pos.mpr ⟨u, huC⟩
  omega

/-- **Safety of `Red7`**: When the target clique size is forced to be `c`, any vertex `v` with
`G.degree v + 1 < c` must belong to every `UCVD` solution of size `≤ k`. -/
theorem red7_forced [DecidableRel G.Adj] {k c : ℕ}
    (hL : 2 * k + 1 ≤ (D.Lprime k).card)
    (hmaj : k + 1 ≤ ((D.Lprime k).filter fun C => C.card = c).card)
    {v : V} (hdeg : G.degree v + 1 < c) :
    ∀ X : Finset V, X.card ≤ k →
      IsUniformClusterGraph (G.induce {u : V | u ∉ X}) → v ∈ X := by
  classical
  intro X hXcard ⟨c', huc⟩
  have hc' : c' = c := D.Lprime_size_forced hL hmaj hXcard huc
  rcases hc' with rfl
  by_contra hvX
  have hd := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨v, hvX⟩
  rw [degree_induce_compl_eq] at hd
  have hle : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj v w).card ≤ G.degree v := by
    rw [SimpleGraph.degree]
    refine Finset.card_le_card ?_
    intro w hw; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2.2
  dsimp only at hd; omega

/-- **Safety of `Red8`**: When target clique size is forced to be `c` and `C ∈ L'` has `|C| = c`,
every neighbor `s` of `C` outside `C` must belong to every `UCVD` solution of size `≤ k`. -/
theorem red8_forced [DecidableRel G.Adj] {k c : ℕ}
    (hL : 2 * k + 1 ≤ (D.Lprime k).card)
    (hmaj : k + 1 ≤ ((D.Lprime k).filter fun C => C.card = c).card)
    {C : Finset V} (hCL : C ∈ D.Lprime k) (hCcard : C.card = c) :
    let NC : Finset V := Finset.univ.filter fun s : V => s ∉ C ∧ ∃ w ∈ C, G.Adj s w
    ∀ X : Finset V, X.card ≤ k →
      IsUniformClusterGraph (G.induce {u : V | u ∉ X}) → NC ⊆ X := by
  classical
  intro NC X hXcard ⟨c', huc⟩
  have hc' : c' = c := D.Lprime_size_forced hL hmaj hXcard huc
  rcases hc' with rfl
  -- At least one clean vertex `u ∈ C \ N(C)` survives (`∉ X`), forcing ALL of `C` to survive
  -- (since `u` has degree `c - 1 = |C| - 1` and all its neighbors are in `C`)!
  obtain ⟨hC, _, hge⟩ := Finset.mem_filter.mp hCL
  have hexu : ∃ u ∈ D.cleanIn k C, u ∉ X := by
    have hpos : 0 < (D.cleanIn k C \ X).card := by
      have := Finset.le_card_sdiff X (D.cleanIn k C); omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩
  obtain ⟨u, huClean, huX⟩ := hexu
  have huC : u ∈ C := (Finset.mem_sdiff.mp huClean).1
  have hdegu := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨u, huX⟩
  rw [degree_induce_compl_eq] at hdegu
  have hsub : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w) ⊆ C.erase u := by
    intro w hw
    obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwC, hne⟩ := (D.cleanIn_Lprime_neighbors hCL huClean).mp hadj
    exact Finset.mem_erase.mpr ⟨hne, hwC⟩
  have hcard_eq : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w).card = (C.erase u).card := by
    rw [Finset.card_erase_of_mem huC, hCcard]
    have hcpos : 1 ≤ c' := by rw [← hCcard]; exact Finset.card_pos.mpr ⟨u, huC⟩
    dsimp only at hdegu; omega
  have heq : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w) = C.erase u :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hC_disj_X : ∀ w ∈ C, w ∉ X := by
    intro w hwC
    by_cases hwu : w = u
    · exact hwu ▸ huX
    · have : w ∈ Finset.univ.filter fun z : V => z ∉ X ∧ G.Adj u z :=
        heq ▸ Finset.mem_erase.mpr ⟨hwu, hwC⟩
      exact (Finset.mem_filter.mp this).2.1
  -- Now any `s ∈ NC` has a neighbor `w ∈ C` (so `w ∉ X`); if `s ∉ X`, then `s` and `u` are
  -- non-adjacent (since `u` is clean in `L'` and `s ∉ C`), forming a `P_3` `u - w - s` in `G - X`!
  intro s hsNC
  obtain ⟨_, hsC, w, hwC, hsw⟩ := Finset.mem_filter.mp hsNC
  by_contra hsX
  have hwu : w ≠ u := by
    intro rfl
    exact hsC ((D.cleanIn_Lprime_neighbors hCL huClean).mp hsw.symm).1
  have huw : G.Adj u w := D.is_clique C hC u huC w hwC hwu.symm
  have hus_ne : (⟨u, huX⟩ : {z : V // z ∉ X}) ≠ ⟨s, hsX⟩ :=
    fun h => hsC (Subtype.mk.inj h ▸ huC)
  have hus : G.Adj u s := (isClusterGraph_iff_adj_trans.mp huc.1)
    ⟨u, huX⟩ ⟨w, hC_disj_X w hwC⟩ ⟨s, hsX⟩ hus_ne huw hsw.symm
  exact hsC ((D.cleanIn_Lprime_neighbors hCL huClean).mp hus).1

/-- **Safety of `Red10`**: When target clique size is forced to be `c`, if more than `k` cliques in
`L'` have size strictly greater than `c`, then `(G, k)` is a no-instance of `UCVD`. -/
theorem red10_no [DecidableRel G.Adj] {k c : ℕ}
    (hL : 2 * k + 1 ≤ (D.Lprime k).card)
    (hmaj : k + 1 ≤ ((D.Lprime k).filter fun C => C.card = c).card)
    (hgt : k < ((D.Lprime k).filter fun C => c < C.card).card) :
    ¬ HasUCVDSolution G k := by
  classical
  rintro ⟨X, hXcard, c', huc⟩
  have huc0 : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c' := by convert huc
  have hc' : c' = c := D.Lprime_size_forced hL hmaj hXcard huc0
  rcases hc' with rfl
  let big := (D.Lprime k).filter fun C => c' < C.card
  -- Every `C ∈ big` must intersect `X` (otherwise `|C \ X| = |C| > c`, contradicting
  -- `clique_sdiff_card_le`)
  have hch : ∀ C ∈ big, ∃ u ∈ C, u ∈ X := by
    intro C hCb
    obtain ⟨hCL, hCgt⟩ := Finset.mem_filter.mp hCb
    obtain ⟨hC, _, _⟩ := Finset.mem_filter.mp hCL
    by_contra hno; push Not at hno
    have hdiff : C \ X = C := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr hno)
    have hne : (C \ X).Nonempty := by rw [hdiff]; exact D.nonempty C hC
    have hle := clique_sdiff_card_le_of_ucvd huc0 (D.is_clique C hC) hne
    rw [hdiff] at hle; omega
  have hbig_ne : big.Nonempty := Finset.card_pos.mp (by change k < big.card at hgt; omega)
  obtain ⟨C₀, hC₀⟩ := hbig_ne
  let v₀ : V := Classical.choose (hch C₀ hC₀)
  let f : Finset V → V := fun C =>
    if h : C ∈ big then Classical.choose (hch C h) else v₀
  have hinj : Set.InjOn f big := by
    intro C₁ h1 C₂ h2 heq
    have h1' : C₁ ∈ big := h1
    have h2' : C₂ ∈ big := h2
    simp only [f, h1', h2', ↓reduceDIte] at heq
    exact D.unique_clique (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1
      (Classical.choose_spec (hch C₁ h1')).1 (heq ▸ (Classical.choose_spec (hch C₂ h2')).1)
  have hmaps : big.image f ⊆ X := by
    intro x hx; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
    simp only [f, hC, ↓reduceDIte]; exact (Classical.choose_spec (hch C hC)).2
  have hle : big.card ≤ X.card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmaps
  change k < big.card at hgt
  omega

/-! ### Cubic Vertex Bound (`|V| ≤ 154 k^3` for `k ≥ 1`) -/

/-- **Case 1 Vertex Bound**: If `|S| ≤ 3k`, `|C| ≤ 4k^2 + 5k + 1`, and every `C ∈ C` has
`|C| < 8k`, then `|V| ≤ 32k^3 + 40k^2 + 11k ≤ 154k^3` (for `k ≥ 1`). -/
theorem card_univ_le_case1 {k : ℕ} (hk : 1 ≤ k)
    (hS : D.S.card ≤ 3 * k)
    (hC : D.cliques.card ≤ 4 * k ^ 2 + 5 * k + 1)
    (hω : ∀ C ∈ D.cliques, C.card < 8 * k) :
    Fintype.card V ≤ 154 * k ^ 3 := by
  classical
  have hcov : (Finset.univ : Finset V) ⊆ D.S ∪ D.cliques.biUnion id := by
    intro v _
    by_cases hvS : v ∈ D.S
    · exact Finset.mem_union_left _ hvS
    · obtain ⟨C, hCmem, hvC⟩ := D.cover v hvS
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCmem, hvC⟩)
  have hcard : Fintype.card V ≤ D.S.card + ∑ C ∈ D.cliques, C.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ (D.S ∪ D.cliques.biUnion id).card := Finset.card_le_card hcov
      _ ≤ D.S.card + (D.cliques.biUnion id).card := Finset.card_union_le _ _
      _ ≤ D.S.card + ∑ C ∈ D.cliques, C.card := Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum : ∑ C ∈ D.cliques, C.card ≤ D.cliques.card * (8 * k) := by
    calc ∑ C ∈ D.cliques, C.card ≤ ∑ _C ∈ D.cliques, (8 * k) :=
          Finset.sum_le_sum fun C hCmem => le_of_lt (hω C hCmem)
      _ = D.cliques.card * (8 * k) := by simp
  have h1 : Fintype.card V ≤ 3 * k + (4 * k ^ 2 + 5 * k + 1) * (8 * k) := by
    have := Nat.mul_le_mul_right (8 * k) hC; omega
  nlinarith

/-- **Case 2 Vertex Bound**: If `|S| ≤ 3k`, `|C| ≤ 4k^2 + 5k + 1`, `Red1` & `Red3a` & `Red4` hold,
`∃ C_q ∈ C, |C_q \ N(C_q)| ≤ k + 1`, and `|L'| ≤ 2k + 1`, then `|V| ≤ 154k^3` (for `k ≥ 1`). -/
theorem card_univ_le_case2 [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hS : D.S.card ≤ 3 * k)
    (hC : D.cliques.card ≤ 4 * k ^ 2 + 5 * k + 1)
    (hRed1 : ∀ s ∈ D.S, ∀ C ∈ D.cliques,
      k + 1 ≤ (C.filter fun u => G.Adj s u).card →
      (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u).card ≤ k)
    (hRed3a : ∀ C₁ ∈ D.cliques, ∀ C₂ ∈ D.cliques, C₁.card ≤ C₂.card + 4 * k)
    (hRed4 : ∀ s ∈ D.S, ∃ C ∈ D.cliques, D.IsHeavy k s C)
    (hRed6 : ∃ Cq ∈ D.cliques, (D.cleanIn k Cq).card ≤ k + 1)
    (hL' : (D.Lprime k).card ≤ 2 * k + 1) :
    Fintype.card V ≤ 154 * k ^ 3 := by
  classical
  have hbad := D.sum_badIn_card_le hS hRed1 hRed4
  -- Every `C ∈ D.cliques` has `|C| ≤ 15k^2 + 5k + 1`
  obtain ⟨Cq, hCq, hCq_clean⟩ := hRed6
  have hCq_bad : (D.badIn k Cq).card ≤ 15 * k ^ 2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hCq).trans hbad
  have hCq_card : Cq.card ≤ 15 * k ^ 2 + k + 1 := by
    have hsplit : (D.cleanIn k Cq).card + (D.badIn k Cq).card = Cq.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hmaxC : ∀ C ∈ D.cliques, C.card ≤ 15 * k ^ 2 + 5 * k + 1 := fun C hCm => by
    have := hRed3a C hCm Cq hCq; omega
  -- Partition `D.cliques` into `H` (heavy neighbor of some `s ∈ S`), `L'` (`|cleanIn| ≥ k + 1`),
  -- and `L''` (`|cleanIn| ≤ k`).
  let H := D.cliques.filter fun C => (D.heavyS k C).Nonempty
  let L'' := D.cliques.filter fun C => D.heavyS k C = ∅ ∧ (D.cleanIn k C).card ≤ k
  have hH_le : H.card ≤ 3 * k := by
    by_cases hHne : H.Nonempty
    · obtain ⟨C₀, hC₀⟩ := hHne
      have hch : ∀ C ∈ H, ∃ s ∈ D.S, D.IsHeavy k s C := by
        intro C hCH
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hCH).2
        exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
      let v₀ : V := Classical.choose (hch C₀ hC₀)
      let f : Finset V → V := fun C =>
        if h : C ∈ H then Classical.choose (hch C h) else v₀
      have hinj : Set.InjOn f H := by
        intro C₁ h1 C₂ h2 heq
        have h1' : C₁ ∈ H := h1
        have h2' : C₂ ∈ H := h2
        simp only [f, h1', h2', ↓reduceDIte] at heq
        set s₁ := Classical.choose (hch C₁ h1')
        have hs₁ := Classical.choose_spec (hch C₁ h1')
        have hs₂ := Classical.choose_spec (hch C₂ h2')
        obtain ⟨_, _, huniq⟩ := D.existsUnique_heavy hRed1 hRed4 hs₁.1
        have hs2' : D.IsHeavy k s₁ C₂ := by rw [heq]; exact hs₂.2
        exact (huniq C₁ ⟨(Finset.mem_filter.mp h1').1, hs₁.2⟩).trans
          (huniq C₂ ⟨(Finset.mem_filter.mp h2').1, hs2'⟩).symm
      have hmaps : H.image f ⊆ D.S := by
        intro s hs; obtain ⟨C, hCH, rfl⟩ := Finset.mem_image.mp hs
        simp only [f, hCH, ↓reduceDIte]; exact (Classical.choose_spec (hch C hCH)).1
      calc H.card = (H.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ D.S.card := Finset.card_le_card hmaps
        _ ≤ 3 * k := hS
    · rw [Finset.not_nonempty_iff_eq_empty.mp hHne]; simp
  have hL''_le : L''.card ≤ 4 * k ^ 2 + 5 * k + 1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hC
  have hdisj_HL : Disjoint H (D.Lprime k ∪ L'') := by
    rw [Finset.disjoint_left]
    intro C hCH hCLL
    have hHne := (Finset.mem_filter.mp hCH).2
    rcases Finset.mem_union.mp hCLL with hCL' | hCL''
    · exact hHne.ne_empty (Finset.mem_filter.mp hCL').2.1
    · exact hHne.ne_empty (Finset.mem_filter.mp hCL'').2.1
  have hdisj_LL : Disjoint (D.Lprime k) L'' := by
    rw [Finset.disjoint_left]
    intro C hCL' hCL''
    have h1 := (Finset.mem_filter.mp hCL').2.2
    have h2 := (Finset.mem_filter.mp hCL'').2.2
    omega
  have hclean_sum : ∑ C ∈ D.cliques, (D.cleanIn k C).card ≤
      (∑ C ∈ H, (D.cleanIn k C).card) + (∑ C ∈ D.Lprime k, (D.cleanIn k C).card) +
        (∑ C ∈ L'', (D.cleanIn k C).card) := by
    have hcov : D.cliques ⊆ H ∪ (D.Lprime k ∪ L'') := by
      intro C hCm
      by_cases hH : (D.heavyS k C).Nonempty
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hCm, hH⟩)
      · have hH0 : D.heavyS k C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
        by_cases hge : k + 1 ≤ (D.cleanIn k C).card
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hCm, hH0,
          hge⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hCm, hH0, by omega⟩))
    calc ∑ C ∈ D.cliques, (D.cleanIn k C).card
        ≤ ∑ C ∈ H ∪ (D.Lprime k ∪ L''), (D.cleanIn k C).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Nat.zero_le _)
      _ = (∑ C ∈ H, (D.cleanIn k C).card) + ∑ C ∈ D.Lprime k ∪ L'', (D.cleanIn k C).card :=
          Finset.sum_union hdisj_HL
      _ = (∑ C ∈ H, (D.cleanIn k C).card) +
            ((∑ C ∈ D.Lprime k, (D.cleanIn k C).card) + ∑ C ∈ L'', (D.cleanIn k C).card) := by
          rw [Finset.sum_union hdisj_LL]
      _ = _ := by ring
  have hsumH : ∑ C ∈ H, (D.cleanIn k C).card ≤ 3 * k * (15 * k ^ 2 + 5 * k + 1) := by
    calc ∑ C ∈ H, (D.cleanIn k C).card
        ≤ ∑ _C ∈ H, (15 * k ^ 2 + 5 * k + 1) := Finset.sum_le_sum fun C hCH =>
          (Finset.card_le_card Finset.sdiff_subset).trans (hmaxC C (Finset.mem_filter.mp hCH).1)
      _ = H.card * (15 * k ^ 2 + 5 * k + 1) := by simp
      _ ≤ 3 * k * (15 * k ^ 2 + 5 * k + 1) := Nat.mul_le_mul_right _ hH_le
  have hsumL' : ∑ C ∈ D.Lprime k, (D.cleanIn k C).card ≤
      (2 * k + 1) * (15 * k ^ 2 + 5 * k + 1) := by
    calc ∑ C ∈ D.Lprime k, (D.cleanIn k C).card
        ≤ ∑ _C ∈ D.Lprime k, (15 * k ^ 2 + 5 * k + 1) := Finset.sum_le_sum fun C hCL =>
          (Finset.card_le_card Finset.sdiff_subset).trans (hmaxC C (Finset.mem_filter.mp hCL).1)
      _ = (D.Lprime k).card * (15 * k ^ 2 + 5 * k + 1) := by simp
      _ ≤ (2 * k + 1) * (15 * k ^ 2 + 5 * k + 1) := Nat.mul_le_mul_right _ hL'
  have hsumL'' : ∑ C ∈ L'', (D.cleanIn k C).card ≤ (4 * k ^ 2 + 5 * k + 1) * k := by
    calc ∑ C ∈ L'', (D.cleanIn k C).card
        ≤ ∑ _C ∈ L'', k := Finset.sum_le_sum fun C hCL => (Finset.mem_filter.mp hCL).2.2
      _ = L''.card * k := by simp
      _ ≤ (4 * k ^ 2 + 5 * k + 1) * k := Nat.mul_le_mul_right _ hL''_le
  have hcovV : (Finset.univ : Finset V) ⊆ D.S ∪ D.cliques.biUnion id := by
    intro v _
    by_cases hvS : v ∈ D.S
    · exact Finset.mem_union_left _ hvS
    · obtain ⟨C, hCm, hvC⟩ := D.cover v hvS
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCm, hvC⟩)
  have hcard : Fintype.card V ≤ D.S.card + ∑ C ∈ D.cliques, C.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ (D.S ∪ D.cliques.biUnion id).card := Finset.card_le_card hcovV
      _ ≤ D.S.card + (D.cliques.biUnion id).card := Finset.card_union_le _ _
      _ ≤ D.S.card + ∑ C ∈ D.cliques, C.card := Nat.add_le_add_left Finset.card_biUnion_le _
  have hsumC : ∑ C ∈ D.cliques, C.card =
      (∑ C ∈ D.cliques, (D.cleanIn k C).card) + ∑ C ∈ D.cliques, (D.badIn k C).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
  have hk13 : 1 ≤ k ^ 3 := by nlinarith
  nlinarith

end ClusterDecomp

end Papers.arxiv_2404_10023
