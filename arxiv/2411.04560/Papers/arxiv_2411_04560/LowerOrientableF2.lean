module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.MainTheorem

/-!
# Lower Orientable Total Domination Characterization for Family $\mathcal{F}_2$

This module proves the $\mathcal{F}_2$ case of the characterization of connected graphs with
$\dom_t(G) = |V(G)| - 1$ (Result `r:char`, Section 1) from Blázsik and Nagy
(`arXiv:2411.04560v1`), under standard Lean axioms: every graph $G \in \mathcal{F}_2$ satisfying
$\dom_t(G) = |V(G)| - 1$ is isomorphic to $K_4$, $K_{2,3}$, or the diamond graph $K_4 - e$.

## Main declarations

- `Papers.arxiv_2411_04560.inFamilyF2_lower_eq_card_sub_one_cases`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`),
  Section 1 (Result `r:char`, $\mathcal{F}_2$ case).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Common Helpers -/

private lemma not_lower_eq_card_sub_one_of_tds_erase_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {D : Digraph V} (hD : IsValidOrientation G D) {x y : V} (hxy : x ≠ y)
    (htds : IsTotalDominatingSet D ((Finset.univ.erase x).erase y)) : False := by
  have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have hle := Finset.card_le_card (Finset.subset_univ ({x, y} : Finset V))
    rw [Finset.card_pair hxy, Finset.card_univ] at hle
    exact hle
  have hcard : ((Finset.univ.erase x).erase y).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
    omega
  have h1 := lowerOrientableTotalDomNumber_le_totalDominationNumber hD
  have h2 := totalDominationNumber_le_of_isTotalDominatingSet htds
  omega

private lemma exists_cyclic_perm_of_cycles {U : Type*} [Finite U] {H : SimpleGraph U}
    (hcyc : IsDisjointUnionOfCycles H) :
    ∃ (oc : Digraph U) (σ : Equiv.Perm U),
      oc.IsOrientationOf H ∧
      (∀ x y : U, oc.Adj x y ↔ y = σ x) ∧
      (∀ x : U, σ x ≠ x) ∧
      (∀ x : U, σ (σ x) ≠ x) ∧
      (∀ x y : U, H.Adj x y ↔ y = σ x ∨ x = σ y) := by
  classical
  cases nonempty_fintype U
  obtain ⟨oc, hoc_or, hoc_deg⟩ := hcyc.exists_cyclic_orientation
  choose f hf using fun x : U ↦ outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hoc_deg x).2
  have hf_adj : ∀ x : U, oc.Adj x (f x) := fun x ↦
    oc.mem_outNeighborSet_iff.mp (hf x ▸ Set.mem_singleton (f x))
  have hf_iff : ∀ x y : U, oc.Adj x y ↔ y = f x := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ hf_adj x⟩
    have hm : y ∈ oc.outNeighborSet x := hxy
    rwa [hf x, Set.mem_singleton_iff] at hm
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    obtain ⟨_, hw⟩ := inDegree_eq_one_iff_exists_unique_inNeighbor.mp (hoc_deg (f a)).1
    have ha : a ∈ oc.inNeighborSet (f a) := hf_adj a
    have hb : b ∈ oc.inNeighborSet (f a) := hab ▸ hf_adj b
    rw [hw, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  let σ : Equiv.Perm U :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hσ_iff : ∀ x y : U, oc.Adj x y ↔ y = σ x := hf_iff
  have hσ_ne : ∀ x : U, σ x ≠ x := fun x h ↦
    hoc_or.isLoopless.not_adj_self x ((hσ_iff x x).mpr h.symm)
  have hσ2_ne : ∀ x : U, σ (σ x) ≠ x := fun x h ↦
    hoc_or.isOriented.not_adj_symm ((hσ_iff x (σ x)).mpr rfl) ((hσ_iff (σ x) x).mpr h.symm)
  have hH_iff : ∀ x y : U, H.Adj x y ↔ y = σ x ∨ x = σ y := fun x y ↦ by
    refine ⟨fun hxy ↦ (hoc_or.adj_or_adj_of_adj hxy).imp (hσ_iff x y).mp (hσ_iff y x).mp,
      fun hor ↦ hor.elim (fun h ↦ hoc_or.adj_of_adj ((hσ_iff x y).mpr h))
        (fun h ↦ (hoc_or.adj_of_adj ((hσ_iff y x).mpr h)).symm)⟩
  exact ⟨oc, σ, hoc_or, hσ_iff, hσ_ne, hσ2_ne, hH_iff⟩

private lemma ncard_hubNeighbors_eq_vertexDegree {V : Type*} {G : SimpleGraph V} (s : V) :
    ({x : {v : V | v ≠ s} | G.Adj s x.1} : Set {v : V | v ≠ s}).ncard = vertexDegree G s := by
  let N : Set {v : V | v ≠ s} := {x | G.Adj s x.1}
  have hbij : N ≃ G.neighborSet s :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, (G.ne_of_adj y.2).symm⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [vertexDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hbij

/-! ### 2. Case 1: Hub Degree At Least 3 -/

private lemma case_deg_ge_three_subcase_a {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {s : V} {oc : Digraph {v : V | v ≠ s}} {σ : Equiv.Perm {v : V | v ≠ s}}
    (hoc_or : oc.IsOrientationOf (G.induce {v : V | v ≠ s}))
    (hσ_iff : ∀ x y, oc.Adj x y ↔ y = σ x)
    {a b₁ b₂ : {v : V | v ≠ s}} (ha : G.Adj s a.1) (hb₁ : G.Adj s b₁.1) (hb₂ : G.Adj s b₂.1)
    (hb12 : b₁ ≠ b₂) (hb₁a : b₁ ≠ a) (hb₂a : b₂ ≠ a) (hb₁σ : b₁ ≠ σ a) (hb₂σ : b₂ ≠ σ a) :
    False := by
  classical
  let D : Digraph V :=
    { Adj := fun u v ↦
        if hu : u = s then G.Adj s v ∧ v ≠ a.1
        else if hv : v = s then u = a.1
        else oc.Adj ⟨u, hu⟩ ⟨v, hv⟩ }
  have hD_or : D.IsOrientationOf G := by
    refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
    · dsimp [D] at huv hvu
      rcases eq_or_ne s u with rfl | hsu
      · simp only [↓reduceDIte] at huv
        have hvs : v ≠ s := (G.ne_of_adj huv.1).symm
        simp only [hvs, ↓reduceDIte] at hvu
        exact huv.2 hvu
      · have hu : u ≠ s := hsu.symm
        rcases eq_or_ne s v with rfl | hsv
        · simp only [hu, ↓reduceDIte] at huv
          simp only [↓reduceDIte] at hvu
          exact hvu.2 huv
        · have hv : v ≠ s := hsv.symm
          simp only [hu, hv, ↓reduceDIte] at huv hvu
          exact hoc_or.isOriented.not_adj_symm huv hvu
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
      rcases eq_or_ne s u with rfl | hsu <;> rcases eq_or_ne s v with rfl | hsv
      · simp
      · have hv : v ≠ s := hsv.symm
        simp only [hv, ↓reduceDIte]
        refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ h.1) (fun h ↦ h ▸ ha),
          fun h ↦ ⟨Ne.symm hv, by_cases (fun hva : v = a.1 ↦ Or.inr hva)
            (fun hva ↦ Or.inl ⟨h, hva⟩)⟩⟩
      · have hu : u ≠ s := hsu.symm
        simp only [hu, ↓reduceDIte]
        refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ h ▸ ha.symm) (fun h ↦ h.1.symm),
          fun h ↦ ⟨hu, by_cases (fun hua : u = a.1 ↦ Or.inl hua)
            (fun hua ↦ Or.inr ⟨h.symm, hua⟩)⟩⟩
      · have hu : u ≠ s := hsu.symm
        have hv : v ≠ s := hsv.symm
        simp only [hu, hv, ↓reduceDIte]
        refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ SimpleGraph.induce_adj.mp (hoc_or.adj_of_adj h))
            (fun h ↦ (SimpleGraph.induce_adj.mp (hoc_or.adj_of_adj h)).symm),
          fun h ↦ ⟨G.ne_of_adj h,
            hoc_or.adj_or_adj_of_adj (SimpleGraph.induce_adj.mpr h)⟩⟩
  let x₁ : V := (σ.symm b₁).1
  let x₂ : V := (σ.symm b₂).1
  have hx12 : x₁ ≠ x₂ := fun h ↦ hb12 (σ.symm.injective (Subtype.ext h))
  let S : Finset V := (Finset.univ.erase x₁).erase x₂
  have htds : IsTotalDominatingSet D S := by
    rw [isTotalDominatingSet_iff]
    intro v
    rcases eq_or_ne s v with rfl | hsv
    · refine ⟨a.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩
      · intro h; exact hb₂σ (by simpa [x₂] using congrArg σ (Subtype.ext h.symm))
      · intro h; exact hb₁σ (by simpa [x₁] using congrArg σ (Subtype.ext h.symm))
      · dsimp [D]; simp only [show a.1 ≠ s from a.2, ↓reduceDIte]
    · have hvs : v ≠ s := hsv.symm
      let z : {w : V | w ≠ s} := ⟨v, hvs⟩
      by_cases hz1 : z = b₁
      · refine ⟨s, Finset.mem_erase.mpr ⟨(σ.symm b₂).2.symm,
          Finset.mem_erase.mpr ⟨(σ.symm b₁).2.symm, Finset.mem_univ _⟩⟩, ?_⟩
        dsimp [D]
        have hv1 : v = b₁.1 := congrArg Subtype.val hz1
        simp only [↓reduceDIte, hv1]
        exact ⟨hb₁, fun h ↦ hb₁a (Subtype.ext h)⟩
      · by_cases hz2 : z = b₂
        · refine ⟨s, Finset.mem_erase.mpr ⟨(σ.symm b₂).2.symm,
            Finset.mem_erase.mpr ⟨(σ.symm b₁).2.symm, Finset.mem_univ _⟩⟩, ?_⟩
          dsimp [D]
          have hv2 : v = b₂.1 := congrArg Subtype.val hz2
          simp only [↓reduceDIte, hv2]
          exact ⟨hb₂, fun h ↦ hb₂a (Subtype.ext h)⟩
        · refine ⟨(σ.symm z).1, Finset.mem_erase.mpr ⟨?_,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩
          · intro h; exact hz2 (σ.symm.injective (Subtype.ext h))
          · intro h; exact hz1 (σ.symm.injective (Subtype.ext h))
          · dsimp [D]; simp only [show (σ.symm z).1 ≠ s from (σ.symm z).2, hvs, ↓reduceDIte]
            exact (hσ_iff (σ.symm z) z).mpr (σ.apply_symm_apply z).symm
  exact not_lower_eq_card_sub_one_of_tds_erase_two hlow
    (isValidOrientation_iff.mpr ⟨hD_or, htds.one_le_inDegree⟩) hx12 htds

private lemma case_deg_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {s : V} (hs_deg : 3 ≤ vertexDegree G s)
    (hcyc : IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s})) :
    Nonempty (G ≃g completeGraph (Fin 4)) := by
  classical
  let U := {v : V | v ≠ s}
  let H := G.induce U
  obtain ⟨oc, σ, hoc_or, hσ_iff, hσ_ne, hσ2_ne, hH_iff⟩ := exists_cyclic_perm_of_cycles hcyc
  let N : Set U := {x | G.Adj s x.1}
  have hN_card : 3 ≤ N.ncard := by
    rw [show N.ncard = vertexDegree G s from ncard_hubNeighbors_eq_vertexDegree s]
    exact hs_deg
  have hdiff_le1 : ∀ a ∈ N, (N \ {a, σ a}).ncard ≤ 1 := by
    intro a ha
    by_contra hgt
    rw [Set.ncard_le_one (Set.toFinite _)] at hgt
    push Not at hgt
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := hgt
    exact case_deg_ge_three_subcase_a hlow hoc_or hσ_iff ha hb₁.1 hb₂.1 hb12
      (fun h ↦ hb₁.2 (Or.inl h)) (fun h ↦ hb₂.2 (Or.inl h))
      (fun h ↦ hb₁.2 (Or.inr h)) (fun h ↦ hb₂.2 (Or.inr h))
  have hσ_closed : ∀ a ∈ N, σ a ∈ N := by
    intro a ha
    by_contra hnot
    have heq : N \ {a, σ a} = N \ {a} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, fun h ↦ hne (Or.inl h)⟩,
        fun ⟨hx, hne⟩ ↦ ⟨hx, fun hor ↦ hor.elim hne (fun h ↦ hnot (h ▸ hx))⟩⟩
    have hle := hdiff_le1 a ha
    rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.toFinite _),
      Set.ncard_singleton] at hle
    omega
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.ncard ≠ 0)
  have h1 : σ a ∈ N := hσ_closed a ha
  have h2 : σ (σ a) ∈ N := hσ_closed (σ a) h1
  have h3 : σ (σ (σ a)) ∈ N := hσ_closed (σ (σ a)) h2
  have hN_eq3 : N.ncard = 3 := by
    have hpair_sub : ({a, σ a} : Set U) ⊆ N := by rintro x (rfl | rfl); exacts [ha, h1]
    have hle := hdiff_le1 a ha
    rw [Set.ncard_sdiff hpair_sub (Set.toFinite _), Set.ncard_pair (hσ_ne a).symm] at hle
    omega
  have hsub3 : ({a, σ a, σ (σ a)} : Set U) ⊆ N := by
    rintro x (rfl | rfl | rfl); exacts [ha, h1, h2]
  have hcard3 : ({a, σ a, σ (σ a)} : Set U).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [(hσ_ne a).symm, (hσ2_ne a).symm]),
      Set.ncard_pair (hσ_ne (σ a)).symm]
  have hN_eq : N = {a, σ a, σ (σ a)} :=
    (Set.eq_of_subset_of_ncard_le hsub3 (by omega) (Set.toFinite _)).symm
  have hσ3 : σ (σ (σ a)) = a := by
    rw [hN_eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h3
    rcases h3 with h | h | h
    · exact h
    · exact False.elim (hσ2_ne (σ a) h)
    · exact False.elim (hσ_ne (σ (σ a)) h)
  let A : Set V := {s, a.1, (σ a).1, (σ (σ a)).1}
  have hmemA : ∀ z : U, z ∈ ({a, σ a, σ (σ a)} : Set U) → z.1 ∈ A := by
    rintro z (rfl | rfl | rfl) <;> simp [A]
  have hall : ∀ v : V, v ∈ A := fun v ↦ by
    by_contra hv
    have hsA : s ∈ A := Set.mem_insert s _
    obtain ⟨u, huA, w, hwA, huw⟩ := exists_adj_across_cut hconn hsA hv
    have hws : w ≠ s := fun h ↦ hwA (h ▸ hsA)
    rcases eq_or_ne s u with rfl | hsu
    · have hwm : (⟨w, hws⟩ : U) ∈ N := huw
      rw [hN_eq] at hwm
      exact hwA (hmemA ⟨w, hws⟩ hwm)
    · have hus : u ≠ s := hsu.symm
      have hadjH : H.Adj ⟨u, hus⟩ ⟨w, hws⟩ := SimpleGraph.induce_adj.mpr huw
      have hu_mem : (⟨u, hus⟩ : U) ∈ ({a, σ a, σ (σ a)} : Set U) := by
        simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at huA
        rcases huA with h | h | h | h
        · exact False.elim (hus h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
      rcases (hH_iff ⟨u, hus⟩ ⟨w, hws⟩).mp hadjH with hw_eq | hu_eq
      · rcases hu_mem with h | h | h <;> rw [h] at hw_eq
        · exact hwA (hmemA ⟨w, hws⟩ (by simp [hw_eq]))
        · exact hwA (hmemA ⟨w, hws⟩ (by simp [hw_eq]))
        · rw [hσ3] at hw_eq; exact hwA (hmemA ⟨w, hws⟩ (by simp [hw_eq]))
      · have hw_eq : (⟨w, hws⟩ : U) = σ.symm ⟨u, hus⟩ := by rw [hu_eq, Equiv.symm_apply_apply]
        rcases hu_mem with h | h | h <;> rw [h] at hw_eq
        · have hs1 : σ.symm a = σ (σ a) := σ.injective (by simp [hσ3])
          rw [hs1] at hw_eq; exact hwA (hmemA ⟨w, hws⟩ (by simp [hw_eq]))
        · rw [Equiv.symm_apply_apply] at hw_eq
          exact hwA (hmemA ⟨w, hws⟩ (by simp [hw_eq]))
        · rw [Equiv.symm_apply_apply] at hw_eq
          exact hwA (hmemA ⟨w, hws⟩ (by simp [hw_eq]))
  let f : Fin 4 → V
    | 0 => s
    | 1 => a.1
    | 2 => (σ a).1
    | 3 => (σ (σ a)).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> first
      | rfl
      | exact False.elim (a.2 hij.symm)
      | exact False.elim ((σ a).2 hij.symm)
      | exact False.elim ((σ (σ a)).2 hij.symm)
      | exact False.elim (a.2 hij)
      | exact False.elim ((σ a).2 hij)
      | exact False.elim ((σ (σ a)).2 hij)
      | exact False.elim ((hσ_ne a) (Subtype.ext hij.symm))
      | exact False.elim ((hσ_ne a) (Subtype.ext hij))
      | exact False.elim ((hσ2_ne a) (Subtype.ext hij.symm))
      | exact False.elim ((hσ2_ne a) (Subtype.ext hij))
      | exact False.elim ((hσ_ne (σ a)) (Subtype.ext hij.symm))
      | exact False.elim ((hσ_ne (σ a)) (Subtype.ext hij))
  have hf_surj : Function.Surjective f := fun v ↦ by
    have hv := hall v
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have h01 : G.Adj s a.1 := ha
  have h02 : G.Adj s (σ a).1 := h1
  have h03 : G.Adj s (σ (σ a)).1 := h2
  have h12 : G.Adj a.1 (σ a).1 :=
    SimpleGraph.induce_adj.mp ((hH_iff a (σ a)).mpr (Or.inl rfl))
  have h23 : G.Adj (σ a).1 (σ (σ a)).1 :=
    SimpleGraph.induce_adj.mp ((hH_iff (σ a) (σ (σ a))).mpr (Or.inl rfl))
  have h31 : G.Adj (σ (σ a)).1 a.1 :=
    SimpleGraph.induce_adj.mp ((hH_iff (σ (σ a)) a).mpr (Or.inl hσ3.symm))
  let iso : completeGraph (Fin 4) ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ i ≠ j
        fin_cases i <;> fin_cases j <;> dsimp [f] <;>
          simp [h01, h01.symm, h02, h02.symm, h03, h03.symm, h12, h12.symm, h23, h23.symm,
            h31, h31.symm] }
  exact ⟨iso.symm⟩

/-! ### 3. Case 2a: Hub Degree 2 and Disconnected Complement -/

private lemma case_deg_two_disconnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {s : V} (hcyc : IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s}))
    {a b : {v : V | v ≠ s}} (hab : a ≠ b)
    (hN : ∀ v : V, G.Adj s v ↔ v = a.1 ∨ v = b.1)
    (hnot : ¬ (G.induce {v : V | v ≠ s}).Connected) : False := by
  classical
  let U := {v : V | v ≠ s}
  let H := G.induce U
  have hreach_ab : ∀ x : U, H.Reachable a x ∨ H.Reachable b x := by
    let A : Set V :=
      {v : V | v = s ∨ ∃ hv : v ≠ s, H.Reachable a ⟨v, hv⟩ ∨ H.Reachable b ⟨v, hv⟩}
    have hall : ∀ v : V, v ∈ A := fun v ↦ by
      by_contra hv
      obtain ⟨u, huA, w, hwA, huw⟩ :=
        exists_adj_across_cut hconn (Or.inl rfl : s ∈ A) hv
      have hws : w ≠ s := fun h ↦ hwA (Or.inl h)
      rcases huA with rfl | ⟨hus, hr⟩
      · rcases (hN w).mp huw with rfl | rfl
        · exact hwA (Or.inr ⟨hws, Or.inl (Reachable.refl a)⟩)
        · exact hwA (Or.inr ⟨hws, Or.inr (Reachable.refl b)⟩)
      · have hadj : H.Adj ⟨u, hus⟩ ⟨w, hws⟩ := SimpleGraph.induce_adj.mpr huw
        exact hwA (Or.inr ⟨hws, hr.imp (·.trans hadj.reachable) (·.trans hadj.reachable)⟩)
    intro x
    rcases hall x.1 with h | ⟨_, hr⟩
    · exact False.elim (x.2 h)
    · exact hr
  have hnot_reach : ¬ H.Reachable a b := fun hr ↦ by
    apply hnot
    have : Nonempty U := ⟨a⟩
    refine Connected.mk fun x y ↦ ?_
    have hxa : H.Reachable a x := (hreach_ab x).elim id hr.trans
    have hya : H.Reachable a y := (hreach_ab y).elim id hr.trans
    exact hxa.symm.trans hya
  let c₂ : H.ConnectedComponent := H.connectedComponentMk b
  have hb_c₂ : b ∈ c₂ := rfl
  have ha_not_c₂ : a ∉ c₂ := fun h ↦ hnot_reach (ConnectedComponent.exact h)
  have hc₂_cyc : IsDisjointUnionOfCycles c₂.toSimpleGraph := by
    rw [isDisjointUnionOfCycles_iff]
    intro z
    have hbij : c₂.toSimpleGraph.neighborSet z ≃ H.neighborSet z.1 :=
      { toFun := fun y ↦ ⟨y.1.1, (c₂.toSimpleGraph_adj z.2 y.1.2).mp y.2⟩
        invFun := fun y ↦
          have hy_adj : H.Adj z.1 y.1 := y.2
          have hyc : y.1 ∈ c₂ := (ConnectedComponent.sound hy_adj.reachable).symm.trans z.2
          ⟨⟨y.1, hyc⟩, (c₂.toSimpleGraph_adj z.2 hyc).mpr hy_adj⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [vertexDegree_eq_of_equiv hbij]
    exact isDisjointUnionOfCycles_iff.mp hcyc z.1
  have hb_nbr_ne : (c₂.toSimpleGraph.neighborSet ⟨b, hb_c₂⟩).Nonempty :=
    Set.nonempty_of_ncard_ne_zero
      (by rw [← vertexDegree_def, isDisjointUnionOfCycles_iff.mp hc₂_cyc ⟨b, hb_c₂⟩]; omega)
  obtain ⟨q, p, hq, hp0, _, hp_adj⟩ :=
    exists_cycle_equiv_of_connected_two_regular
      c₂.connected_toSimpleGraph hc₂_cyc hb_nbr_ne.some_mem
  let m := q + 1
  have hm3 : 3 ≤ m := by omega
  obtain ⟨oc, σ, hoc_or, hσ_iff, _, _, _⟩ := exists_cyclic_perm_of_cycles hcyc
  let R : Fin m → Fin m → Prop := fun i j ↦ i.1 + 1 = j.1 ∨ (i.1 = 0 ∧ j.1 = m - 1)
  have hR_anti : ∀ i j : Fin m, R i j → ¬ R j i := fun i j h1 h2 ↦ by
    dsimp [R] at h1 h2; omega
  have hR_or : ∀ i j : Fin m,
      (R i j ∨ R j i) ↔ (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m) := fun i j ↦ by
    dsimp [R]
    have hi := i.2; have hj := j.2
    have hmod : ∀ k : Fin m, (k.1 + 1) % m = if k.1 + 1 < m then k.1 + 1 else 0 := fun k ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : k.1 + 1 = m := by have := k.2; omega
        rw [this, Nat.mod_self]
    rw [hmod i, hmod j]
    split_ifs <;> omega
  let D : Digraph V :=
    { Adj := fun u v ↦
        if hu : u = s then v = b.1
        else if hv : v = s then u = a.1
        else
          let x : U := ⟨u, hu⟩
          let y : U := ⟨v, hv⟩
          if hxy : x ∈ c₂ ∧ y ∈ c₂ then R (p.symm ⟨x, hxy.1⟩) (p.symm ⟨y, hxy.2⟩)
          else oc.Adj x y }
  have hD_or : D.IsOrientationOf G := by
    refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
    · dsimp [D] at huv hvu
      rcases eq_or_ne s u with rfl | hsu
      · simp only [↓reduceDIte] at huv
        subst huv; simp only [show b.1 ≠ s from b.2, ↓reduceDIte] at hvu
        exact hab (Subtype.ext hvu.symm)
      · have hu : u ≠ s := hsu.symm
        rcases eq_or_ne s v with rfl | hsv
        · simp only [hu, ↓reduceDIte] at huv
          subst huv; simp only [↓reduceDIte] at hvu
          exact hab (Subtype.ext hvu)
        · have hv : v ≠ s := hsv.symm
          simp only [hu, hv, ↓reduceDIte] at huv hvu
          by_cases hxy : (⟨u, hu⟩ : U) ∈ c₂ ∧ (⟨v, hv⟩ : U) ∈ c₂
          · have hyx : (⟨v, hv⟩ : U) ∈ c₂ ∧ (⟨u, hu⟩ : U) ∈ c₂ := ⟨hxy.2, hxy.1⟩
            rw [dite_eq_left hxy] at huv
            rw [dite_eq_left hyx] at hvu
            exact hR_anti _ _ huv hvu
          · have hyx : ¬ ((⟨v, hv⟩ : U) ∈ c₂ ∧ (⟨u, hu⟩ : U) ∈ c₂) :=
              fun h ↦ hxy ⟨h.2, h.1⟩
            rw [dite_eq_right hxy] at huv
            rw [dite_eq_right hyx] at hvu
            exact hoc_or.isOriented.not_adj_symm huv hvu
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
      rcases eq_or_ne s u with rfl | hsu <;> rcases eq_or_ne s v with rfl | hsv
      · simp
      · have hv : v ≠ s := hsv.symm
        simp only [hv, ↓reduceDIte]
        rw [hN v]; exact ⟨fun ⟨_, hor⟩ ↦ hor.symm, fun hor ↦ ⟨Ne.symm hv, hor.symm⟩⟩
      · have hu : u ≠ s := hsu.symm
        simp only [hu, ↓reduceDIte]
        rw [G.adj_comm, hN u]; exact ⟨fun ⟨_, hor⟩ ↦ hor, fun hor ↦ ⟨hu, hor⟩⟩
      · have hu : u ≠ s := hsu.symm
        have hv : v ≠ s := hsv.symm
        simp only [hu, hv, ↓reduceDIte]
        let x : U := ⟨u, hu⟩; let y : U := ⟨v, hv⟩
        by_cases hxy : x ∈ c₂ ∧ y ∈ c₂
        · have hyx : y ∈ c₂ ∧ x ∈ c₂ := ⟨hxy.2, hxy.1⟩
          rw [dite_eq_left hxy, dite_eq_left hyx]
          have hpadj := hp_adj (p.symm ⟨x, hxy.1⟩) (p.symm ⟨y, hxy.2⟩)
          simp only [Equiv.apply_symm_apply, c₂.toSimpleGraph_adj hxy.1 hxy.2] at hpadj
          rw [hR_or, ← hpadj]
          exact ⟨fun ⟨_, h⟩ ↦ SimpleGraph.induce_adj.mp h,
            fun h ↦ ⟨G.ne_of_adj h, SimpleGraph.induce_adj.mpr h⟩⟩
        · have hyx : ¬ (y ∈ c₂ ∧ x ∈ c₂) := fun h ↦ hxy ⟨h.2, h.1⟩
          rw [dite_eq_right hxy, dite_eq_right hyx]
          exact ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ SimpleGraph.induce_adj.mp (hoc_or.adj_of_adj h))
              (fun h ↦ (SimpleGraph.induce_adj.mp (hoc_or.adj_of_adj h)).symm),
            fun h ↦ ⟨G.ne_of_adj h, hoc_or.adj_or_adj_of_adj (SimpleGraph.induce_adj.mpr h)⟩⟩
  let i₁ : Fin m := ⟨m - 2, by omega⟩
  let i₂ : Fin m := ⟨m - 1, by omega⟩
  let x₁ : V := (p i₁).1.1
  let x₂ : V := (p i₂).1.1
  have hx12 : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg Fin.val (p.injective (Subtype.ext (Subtype.ext h)))
    dsimp [i₁, i₂] at this; omega
  let S : Finset V := (Finset.univ.erase x₁).erase x₂
  have hnot_mem_S_of_not_c₂ : ∀ z : U, z ∉ c₂ → z.1 ∈ S := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hz (by
      have heq : z = (p i₂).1 := Subtype.ext h
      exact heq.symm ▸ (p i₂).2),
    Finset.mem_erase.mpr ⟨fun h ↦ hz (by
      have heq : z = (p i₁).1 := Subtype.ext h
      exact heq.symm ▸ (p i₁).2), Finset.mem_univ _⟩⟩
  have htds : IsTotalDominatingSet D S := by
    rw [isTotalDominatingSet_iff]
    intro v
    rcases eq_or_ne s v with rfl | hsv
    · refine ⟨a.1, hnot_mem_S_of_not_c₂ a ha_not_c₂, ?_⟩
      dsimp [D]; simp only [show a.1 ≠ s from a.2, ↓reduceDIte]
    · have hvs : v ≠ s := hsv.symm
      let y : U := ⟨v, hvs⟩
      by_cases hy : y ∈ c₂
      · let j : Fin m := p.symm ⟨y, hy⟩
        have hpj : (p j).1 = y := congrArg Subtype.val (p.apply_symm_apply ⟨y, hy⟩)
        by_cases hj0 : j.1 = 0
        · refine ⟨s, Finset.mem_erase.mpr ⟨(p i₂).1.2.symm,
            Finset.mem_erase.mpr ⟨(p i₁).1.2.symm, Finset.mem_univ _⟩⟩, ?_⟩
          dsimp [D]; simp only [↓reduceDIte]
          have hjeq : j = 0 := Fin.ext hj0
          have hyb : y = b := by rw [← hpj, hjeq, hp0]
          exact congrArg Subtype.val hyb
        · by_cases hjm : j.1 = m - 1
          · refine ⟨(p 0).1.1, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
              Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩, ?_⟩
            · have := congrArg Fin.val (p.injective (Subtype.ext (Subtype.ext h)))
              dsimp [i₂] at this; omega
            · have := congrArg Fin.val (p.injective (Subtype.ext (Subtype.ext h)))
              dsimp [i₁] at this; omega
            · dsimp [D]
              have hne0 : (p 0).1.1 ≠ s := (p 0).1.2
              have hmem : (⟨(p 0).1.1, hne0⟩ : U) ∈ c₂ ∧ (⟨v, hvs⟩ : U) ∈ c₂ := ⟨(p 0).2, hy⟩
              rw [dite_eq_right hne0, dite_eq_right hvs, dite_eq_left hmem]
              have h0 : p.symm ⟨⟨(p 0).1.1, hne0⟩, hmem.1⟩ = 0 := p.symm_apply_apply 0
              rw [h0]; exact Or.inr ⟨rfl, hjm⟩
          · let i : Fin m := ⟨j.1 - 1, by omega⟩
            refine ⟨(p i).1.1, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
              Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩, ?_⟩
            · have := congrArg Fin.val (p.injective (Subtype.ext (Subtype.ext h)))
              dsimp [i, i₂] at this; omega
            · have hj_lt : j.1 < m := j.2
              have := congrArg Fin.val (p.injective (Subtype.ext (Subtype.ext h)))
              dsimp [i, i₁] at this; omega
            · dsimp [D]
              have hnei : (p i).1.1 ≠ s := (p i).1.2
              have hmem : (⟨(p i).1.1, hnei⟩ : U) ∈ c₂ ∧ (⟨v, hvs⟩ : U) ∈ c₂ := ⟨(p i).2, hy⟩
              rw [dite_eq_right hnei, dite_eq_right hvs, dite_eq_left hmem]
              have hi_eq : p.symm ⟨⟨(p i).1.1, hnei⟩, hmem.1⟩ = i := p.symm_apply_apply i
              have hj_eq : p.symm ⟨⟨v, hvs⟩, hmem.2⟩ = j := rfl
              rw [hi_eq, hj_eq]; exact Or.inl (by dsimp [i]; omega)
      · let x : U := σ.symm y
        have hx_not_c₂ : x ∉ c₂ := fun hx ↦ hy ((ConnectedComponent.sound
          (hoc_or.adj_of_adj ((hσ_iff x y).mpr
            (σ.apply_symm_apply y).symm)).reachable).symm.trans hx)
        refine ⟨x.1, hnot_mem_S_of_not_c₂ x hx_not_c₂, ?_⟩
        dsimp [D]
        have hnex : x.1 ≠ s := x.2
        have hnot_both : ¬ ((⟨x.1, hnex⟩ : U) ∈ c₂ ∧ (⟨v, hvs⟩ : U) ∈ c₂) := fun h ↦ hy h.2
        rw [dite_eq_right hnex, dite_eq_right hvs, dite_eq_right hnot_both]
        exact (hσ_iff x y).mpr (σ.apply_symm_apply y).symm
  exact not_lower_eq_card_sub_one_of_tds_erase_two hlow
    (isValidOrientation_iff.mpr ⟨hD_or, htds.one_le_inDegree⟩) hx12 htds

/-! ### 4. Case 2b: Hub Degree 2 and Connected Complement -/

private lemma exists_normalized_cycle_equiv {U : Type*} [Finite U] {H : SimpleGraph U}
    (hconn : H.Connected) (hcyc : IsDisjointUnionOfCycles H) {a b : U} (hab : a ≠ b) :
    ∃ (q : ℕ) (p : Fin (q + 1) ≃ U) (r : Fin (q + 1)),
      2 ≤ q ∧ p 0 = a ∧ p r = b ∧ 1 ≤ r.1 ∧ 2 * r.1 ≤ q + 1 ∧
      ∀ i j : Fin (q + 1), H.Adj (p i) (p j) ↔
        j.1 = (i.1 + 1) % (q + 1) ∨ i.1 = (j.1 + 1) % (q + 1) := by
  have ha_nbr_ne : (H.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero
      (by rw [← vertexDegree_def, isDisjointUnionOfCycles_iff.mp hcyc a]; omega)
  obtain ⟨q, p₀, hq, hp₀0, _, hp₀_adj⟩ :=
    exists_cycle_equiv_of_connected_two_regular hconn hcyc ha_nbr_ne.some_mem
  let r₀ : Fin (q + 1) := p₀.symm b
  have hr₀_pos : 1 ≤ r₀.1 := by
    by_contra h0
    have hr0 : r₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hab (by rw [← hp₀0, ← hr0]; exact p₀.apply_symm_apply b)
  by_cases hle : 2 * r₀.1 ≤ q + 1
  · exact ⟨q, p₀, r₀, hq, hp₀0, p₀.apply_symm_apply b, hr₀_pos, hle, hp₀_adj⟩
  · let revFun : Fin (q + 1) → Fin (q + 1) :=
    fun i ↦ ⟨(q + 1 - i.1) % (q + 1), Nat.mod_lt _ (by omega)⟩
    have hrev_val : ∀ i : Fin (q + 1), (revFun i).1 = if i.1 = 0 then 0 else q + 1 - i.1 :=
      fun i ↦ by
      dsimp [revFun]; split_ifs with h0
      · rw [h0, Nat.sub_zero, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by have := i.2; omega)
    have hrev_inv : Function.Involutive revFun := fun i ↦ by
      apply Fin.ext; rw [hrev_val, hrev_val]
      have := i.2; split_ifs <;> omega
    let rev : Equiv.Perm (Fin (q + 1)) := hrev_inv.toPerm revFun
    let p : Fin (q + 1) ≃ U := rev.trans p₀
    let r : Fin (q + 1) := rev r₀
    have hp0 : p 0 = a := by
      change p₀ (revFun 0) = a
      rw [show revFun 0 = 0 from Fin.ext (by rw [hrev_val]; simp), hp₀0]
    have hpr : p r = b := by
      change p₀ (revFun (revFun r₀)) = b
      rw [hrev_inv r₀, p₀.apply_symm_apply]
    have hr_val : r.1 = q + 1 - r₀.1 := by
      change (revFun r₀).1 = q + 1 - r₀.1
      rw [hrev_val]; split_ifs <;> omega
    have hr_pos : 1 ≤ r.1 := by have := r₀.2; omega
    have hr_le : 2 * r.1 ≤ q + 1 := by omega
    have hmod : ∀ k : ℕ, k < q + 1 → (k + 1) % (q + 1) = if k + 1 < q + 1 then k + 1 else 0 :=
      fun k hk ↦ by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : k + 1 = q + 1 := by omega
          rw [this, Nat.mod_self]
    have hstep : ∀ x y : Fin (q + 1),
        (revFun y).1 = ((revFun x).1 + 1) % (q + 1) ↔ x.1 = (y.1 + 1) % (q + 1) := fun x y ↦ by
      rw [hrev_val x, hrev_val y]
      have hx := x.2; have hy := y.2
      by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
      · simp only [hx0, hy0, ↓reduceIte, Nat.zero_add]
      · simp only [hx0, hy0, ↓reduceIte, Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : 1 < q + 1), hmod y.1 hy]
        split_ifs <;> simp only [iff_false, iff_true] <;> omega
      · simp only [hx0, hy0, ↓reduceIte, Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : 1 < q + 1), hmod (q + 1 - x.1) (by omega)]
        split_ifs <;> simp only [false_iff, true_iff] <;> omega
      · simp only [hx0, hy0, ↓reduceIte]
        rw [hmod (q + 1 - x.1) (by omega), hmod y.1 hy]
        split_ifs <;> omega
    have hp_adj : ∀ i j : Fin (q + 1), H.Adj (p i) (p j) ↔
        j.1 = (i.1 + 1) % (q + 1) ∨ i.1 = (j.1 + 1) % (q + 1) := fun i j ↦ by
      change H.Adj (p₀ (revFun i)) (p₀ (revFun j)) ↔ _
      rw [hp₀_adj, hstep i j, hstep j i, or_comm]
    exact ⟨q, p, r, hq, hp0, hpr, hr_pos, hr_le, hp_adj⟩

private lemma iso_diamondGraph_of_cycle_three {V : Type*} {G : SimpleGraph V} {s : V}
    {a b : {v : V | v ≠ s}} (hN : ∀ v : V, G.Adj s v ↔ v = a.1 ∨ v = b.1)
    (p : Fin 3 ≃ {v : V | v ≠ s}) (hp0 : p 0 = a) (hp1 : p 1 = b)
    (hp_adj : ∀ i j : Fin 3, (G.induce {v : V | v ≠ s}).Adj (p i) (p j) ↔
      j.1 = (i.1 + 1) % 3 ∨ i.1 = (j.1 + 1) % 3) :
    Nonempty (G ≃g SimpleGraph.diamondGraph) := by
  let f : Fin 4 → V
    | 0 => s
    | 1 => (p 0).1
    | 2 => (p 1).1
    | 3 => (p 2).1
  have hne_p : ∀ i j : Fin 3, i ≠ j → (p i).1 ≠ (p j).1 :=
    fun i j hij h ↦ hij (p.injective (Subtype.ext h))
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> first
      | rfl
      | exact False.elim ((p _).2 hij.symm)
      | exact False.elim ((p _).2 hij)
      | exact False.elim (hne_p _ _ (by decide) hij)
  have hf_surj : Function.Surjective f := fun v ↦ by
    by_cases hvs : v = s
    · exact ⟨0, hvs.symm⟩
    · obtain ⟨k, hk⟩ := p.surjective ⟨v, hvs⟩
      have hpk : (p k).1 = v := congrArg Subtype.val hk
      fin_cases k
      · exact ⟨1, hpk⟩
      · exact ⟨2, hpk⟩
      · exact ⟨3, hpk⟩
  have hGs : ∀ i : Fin 3, G.Adj s (p i).1 ↔ i = 0 ∨ i = 1 := fun i ↦ by
    rw [hN, ← hp0, ← hp1]
    exact ⟨fun hor ↦ hor.elim (fun h ↦ Or.inl (p.injective (Subtype.ext h)))
        (fun h ↦ Or.inr (p.injective (Subtype.ext h))),
      fun hor ↦ hor.elim (fun h ↦ Or.inl (congrArg (fun x ↦ (p x).1) h))
        (fun h ↦ Or.inr (congrArg (fun x ↦ (p x).1) h))⟩
  have hGp : ∀ i j : Fin 3, G.Adj (p i).1 (p j).1 ↔ j.1 = (i.1 + 1) % 3 ∨ i.1 = (j.1 + 1) % 3 :=
    fun i j ↦ (SimpleGraph.induce_adj (G := G)).symm.trans (hp_adj i j)
  let iso : SimpleGraph.diamondGraph ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ SimpleGraph.diamondGraph.Adj i j
        rw [SimpleGraph.diamondGraph_adj]
        fin_cases i <;> fin_cases j <;> dsimp [f]
        all_goals
          first
          | (simp only [SimpleGraph.irrefl]; decide)
          | (rw [hGs]; decide)
          | (rw [G.adj_comm, hGs]; decide)
          | (rw [hGp]; decide) }
  exact ⟨iso.symm⟩

private lemma iso_completeBipartite_of_cycle_four {V : Type*} {G : SimpleGraph V} {s : V}
    {a b : {v : V | v ≠ s}} (hN : ∀ v : V, G.Adj s v ↔ v = a.1 ∨ v = b.1)
    (p : Fin 4 ≃ {v : V | v ≠ s}) (hp0 : p 0 = a) (hp2 : p 2 = b)
    (hp_adj : ∀ i j : Fin 4, (G.induce {v : V | v ≠ s}).Adj (p i) (p j) ↔
      j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) := by
  let f : Fin 2 ⊕ Fin 3 → V
    | Sum.inl 0 => (p 0).1
    | Sum.inl 1 => (p 2).1
    | Sum.inr 0 => s
    | Sum.inr 1 => (p 1).1
    | Sum.inr 2 => (p 3).1
  have hne_p : ∀ i j : Fin 4, i ≠ j → (p i).1 ≠ (p j).1 :=
    fun i j hij h ↦ hij (p.injective (Subtype.ext h))
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp [f] at hij <;> first
      | rfl
      | exact False.elim ((p _).2 hij.symm)
      | exact False.elim ((p _).2 hij)
      | exact False.elim (hne_p _ _ (by decide) hij)
  have hf_surj : Function.Surjective f := fun v ↦ by
    by_cases hvs : v = s
    · exact ⟨Sum.inr 0, hvs.symm⟩
    · obtain ⟨k, hk⟩ := p.surjective ⟨v, hvs⟩
      have hpk : (p k).1 = v := congrArg Subtype.val hk
      fin_cases k
      · exact ⟨Sum.inl 0, hpk⟩
      · exact ⟨Sum.inr 1, hpk⟩
      · exact ⟨Sum.inl 1, hpk⟩
      · exact ⟨Sum.inr 2, hpk⟩
  have hGs : ∀ i : Fin 4, G.Adj s (p i).1 ↔ i = 0 ∨ i = 2 := fun i ↦ by
    rw [hN, ← hp0, ← hp2]
    exact ⟨fun hor ↦ hor.elim (fun h ↦ Or.inl (p.injective (Subtype.ext h)))
        (fun h ↦ Or.inr (p.injective (Subtype.ext h))),
      fun hor ↦ hor.elim (fun h ↦ Or.inl (congrArg (fun x ↦ (p x).1) h))
        (fun h ↦ Or.inr (congrArg (fun x ↦ (p x).1) h))⟩
  have hGp : ∀ i j : Fin 4, G.Adj (p i).1 (p j).1 ↔ j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4 :=
    fun i j ↦ (SimpleGraph.induce_adj (G := G)).symm.trans (hp_adj i j)
  let iso : completeBipartiteGraph (Fin 2) (Fin 3) ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ (completeBipartiteGraph (Fin 2) (Fin 3)).Adj i j
        rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          dsimp [f]
        all_goals
          first
          | (simp [completeBipartiteGraph_adj]; done)
          | (simp [hGs, completeBipartiteGraph_adj]; done)
          | (rw [G.adj_comm]; simp [hGs, completeBipartiteGraph_adj]; done)
          | (simp [hGp, completeBipartiteGraph_adj]) }
  exact ⟨iso.symm⟩

private lemma case_deg_two_connected_general {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {s : V} {a b : {v : V | v ≠ s}} (hab : a ≠ b)
    (hN : ∀ v : V, G.Adj s v ↔ v = a.1 ∨ v = b.1)
    {q : ℕ} (p : Fin (q + 1) ≃ {v : V | v ≠ s}) (r : Fin (q + 1))
    (hp0 : p 0 = a) (hpr : p r = b) (hr1 : 1 ≤ r.1) (hmr : r.1 + 2 ≤ q)
    (hp_adj : ∀ i j : Fin (q + 1), (G.induce {v : V | v ≠ s}).Adj (p i) (p j) ↔
      j.1 = (i.1 + 1) % (q + 1) ∨ i.1 = (j.1 + 1) % (q + 1)) : False := by
  classical
  let R : Fin (q + 1) → Fin (q + 1) → Prop := fun i j ↦
    (i.1 ≤ r.1 ∧ j.1 = i.1 + 1) ∨
    (i.1 = 0 ∧ j.1 = q) ∨
    (r.1 + 1 ≤ j.1 ∧ i.1 = j.1 + 1)
  have hR_anti : ∀ i j : Fin (q + 1), R i j → ¬ R j i := fun i j h1 h2 ↦ by
    dsimp [R] at h1 h2; omega
  have hR_or : ∀ i j : Fin (q + 1),
      (R i j ∨ R j i) ↔ (j.1 = (i.1 + 1) % (q + 1) ∨ i.1 = (j.1 + 1) % (q + 1)) := fun i j ↦ by
    dsimp [R]
    have hi := i.2; have hj := j.2
    have hmod : ∀ k : Fin (q + 1),
        (k.1 + 1) % (q + 1) = if k.1 + 1 < q + 1 then k.1 + 1 else 0 := fun k ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : k.1 + 1 = q + 1 := by have := k.2; omega
        rw [this, Nat.mod_self]
    rw [hmod i, hmod j]
    split_ifs <;> omega
  let D : Digraph V :=
    { Adj := fun u v ↦
        if hu : u = s then v = a.1
        else if hv : v = s then u = b.1
        else R (p.symm ⟨u, hu⟩) (p.symm ⟨v, hv⟩) }
  have hD_or : D.IsOrientationOf G := by
    refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
    · dsimp [D] at huv hvu
      rcases eq_or_ne s u with rfl | hsu
      · simp only [↓reduceDIte] at huv
        subst huv; simp only [show a.1 ≠ s from a.2, ↓reduceDIte] at hvu
        exact hab (Subtype.ext hvu)
      · have hu : u ≠ s := hsu.symm
        rcases eq_or_ne s v with rfl | hsv
        · simp only [hu, ↓reduceDIte] at huv
          subst huv; simp only [↓reduceDIte] at hvu
          exact hab (Subtype.ext hvu.symm)
        · have hv : v ≠ s := hsv.symm
          simp only [hu, hv, ↓reduceDIte] at huv hvu
          exact hR_anti _ _ huv hvu
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
      rcases eq_or_ne s u with rfl | hsu <;> rcases eq_or_ne s v with rfl | hsv
      · simp
      · have hv : v ≠ s := hsv.symm
        simp only [hv, ↓reduceDIte]
        rw [hN v]; exact ⟨fun ⟨_, hor⟩ ↦ hor, fun hor ↦ ⟨Ne.symm hv, hor⟩⟩
      · have hu : u ≠ s := hsu.symm
        simp only [hu, ↓reduceDIte]
        rw [G.adj_comm, hN u]; exact ⟨fun ⟨_, hor⟩ ↦ hor.symm, fun hor ↦ ⟨hu, hor.symm⟩⟩
      · have hu : u ≠ s := hsu.symm
        have hv : v ≠ s := hsv.symm
        simp only [hu, hv, ↓reduceDIte]
        have hpadj := hp_adj (p.symm ⟨u, hu⟩) (p.symm ⟨v, hv⟩)
        simp only [Equiv.apply_symm_apply] at hpadj
        rw [hR_or, ← hpadj]
        exact ⟨fun ⟨_, h⟩ ↦ SimpleGraph.induce_adj.mp h,
          fun h ↦ ⟨G.ne_of_adj h, SimpleGraph.induce_adj.mpr h⟩⟩
  let i₁ : Fin (q + 1) := ⟨r.1 + 1, by omega⟩
  let i₂ : Fin (q + 1) := ⟨r.1 + 2, by omega⟩
  let x₁ : V := (p i₁).1
  let x₂ : V := (p i₂).1
  have hx12 : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg Fin.val (p.injective (Subtype.ext h))
    dsimp [i₁, i₂] at this; omega
  let S : Finset V := (Finset.univ.erase x₁).erase x₂
  have hmem_S_of_ne : ∀ i : Fin (q + 1), i.1 ≠ r.1 + 1 → i.1 ≠ r.1 + 2 → (p i).1 ∈ S :=
    fun i h1 h2 ↦ Finset.mem_erase.mpr ⟨fun h ↦ h2 (by
      have := congrArg Fin.val (p.injective (Subtype.ext h)); dsimp [i₂] at this; exact this),
    Finset.mem_erase.mpr ⟨fun h ↦ h1 (by
      have := congrArg Fin.val (p.injective (Subtype.ext h)); dsimp [i₁] at this; exact this),
      Finset.mem_univ _⟩⟩
  have htds : IsTotalDominatingSet D S := by
    rw [isTotalDominatingSet_iff]
    intro v
    rcases eq_or_ne s v with rfl | hsv
    · refine ⟨(p r).1, hmem_S_of_ne r (by omega) (by omega), ?_⟩
      dsimp [D]; simp only [hpr, show b.1 ≠ s from b.2, ↓reduceDIte]
    · have hvs : v ≠ s := hsv.symm
      let j : Fin (q + 1) := p.symm ⟨v, hvs⟩
      have hpj : (p j).1 = v := congrArg Subtype.val (p.apply_symm_apply ⟨v, hvs⟩)
      by_cases hj0 : j.1 = 0
      · refine ⟨s, Finset.mem_erase.mpr ⟨(p i₂).2.symm,
          Finset.mem_erase.mpr ⟨(p i₁).2.symm, Finset.mem_univ _⟩⟩, ?_⟩
        dsimp [D]; simp only [↓reduceDIte]
        rw [← hpj, show j = 0 from Fin.ext (by simp [hj0]), hp0]
      · by_cases hjr : j.1 ≤ r.1 + 1
        · let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
          refine ⟨(p i).1, hmem_S_of_ne i (by dsimp [i]; omega) (by dsimp [i]; omega), ?_⟩
          dsimp [D]
          have hnei : (p i).1 ≠ s := (p i).2
          rw [dite_eq_right hnei, dite_eq_right hvs]
          have hi_eq : p.symm ⟨(p i).1, hnei⟩ = i := p.symm_apply_apply i
          rw [hi_eq]
          exact Or.inl ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
        · by_cases hjm : j.1 = q
          · refine ⟨(p 0).1, hmem_S_of_ne 0 (by simp) (by simp), ?_⟩
            dsimp [D]
            have hne0 : (p 0).1 ≠ s := (p 0).2
            rw [dite_eq_right hne0, dite_eq_right hvs]
            have h0 : p.symm ⟨(p 0).1, hne0⟩ = 0 := p.symm_apply_apply 0
            rw [h0]
            exact Or.inr (Or.inl ⟨rfl, hjm⟩)
          · let i : Fin (q + 1) := ⟨j.1 + 1, by have := j.2; omega⟩
            refine ⟨(p i).1, hmem_S_of_ne i (by dsimp [i]; omega) (by dsimp [i]; omega), ?_⟩
            dsimp [D]
            have hnei : (p i).1 ≠ s := (p i).2
            rw [dite_eq_right hnei, dite_eq_right hvs]
            have hi_eq : p.symm ⟨(p i).1, hnei⟩ = i := p.symm_apply_apply i
            rw [hi_eq]
            exact Or.inr (Or.inr ⟨by omega, by dsimp [i]⟩)
  exact not_lower_eq_card_sub_one_of_tds_erase_two hlow
    (isValidOrientation_iff.mpr ⟨hD_or, htds.one_le_inDegree⟩) hx12 htds

private lemma case_deg_two_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {s : V} (hcyc : IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s}))
    (hH_conn : (G.induce {v : V | v ≠ s}).Connected)
    {a b : {v : V | v ≠ s}} (hab : a ≠ b)
    (hN : ∀ v : V, G.Adj s v ↔ v = a.1 ∨ v = b.1) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∨
    Nonempty (G ≃g SimpleGraph.diamondGraph) := by
  obtain ⟨q, p, r, hq2, hp0, hpr, hr1, h2r, hp_adj⟩ :=
    exists_normalized_cycle_equiv hH_conn hcyc hab
  by_cases hq_eq2 : q = 2
  · subst hq_eq2
    have hr_eq1 : r = 1 := Fin.ext (by omega : r.1 = 1)
    exact Or.inr (iso_diamondGraph_of_cycle_three hN p hp0 (hr_eq1 ▸ hpr) hp_adj)
  · by_cases hq3 : q = 3 ∧ r.1 = 2
    · obtain ⟨rfl, hr2⟩ := hq3
      have hr_eq2 : r = 2 := Fin.ext hr2
      exact Or.inl (iso_completeBipartite_of_cycle_four hN p hp0 (hr_eq2 ▸ hpr) hp_adj)
    · exact False.elim
        (case_deg_two_connected_general hlow hab hN p r hp0 hpr hr1 (by omega) hp_adj)

/-! ### 5. Main Characterization Theorem for Family $\mathcal{F}_2$ -/

/-- Every graph $G \in \mathcal{F}_2$ whose lower orientable total domination number equals
$|V(G)| - 1$ is isomorphic to $K_4$, $K_{2,3}$, or the diamond graph $K_4 - e$. -/
theorem inFamilyF2_lower_eq_card_sub_one_cases
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hF2 : InFamilyF2 G) (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1) :
    Nonempty (G ≃g completeGraph (Fin 4)) ∨
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∨
    Nonempty (G ≃g SimpleGraph.diamondGraph) := by
  obtain ⟨hconn, s, hs_deg, _, hcyc⟩ := inFamilyF2_iff.mp hF2
  by_cases hs3 : 3 ≤ vertexDegree G s
  · exact Or.inl (case_deg_ge_three hconn hlow hs3 hcyc)
  · have hs2 : vertexDegree G s = 2 := by omega
    let N : Set {v : V | v ≠ s} := {x | G.Adj s x.1}
    have hN_card : N.ncard = 2 := (ncard_hubNeighbors_eq_vertexDegree s).trans hs2
    obtain ⟨a, b, hab, hN_eq⟩ := Set.ncard_eq_two.mp hN_card
    have hN : ∀ v : V, G.Adj s v ↔ v = a.1 ∨ v = b.1 := fun v ↦ by
      refine ⟨fun hsv ↦ ?_, fun hor ↦ hor.elim (fun h ↦ h ▸ ?_) (fun h ↦ h ▸ ?_)⟩
      · have hm : (⟨v, (G.ne_of_adj hsv).symm⟩ : {w : V | w ≠ s}) ∈ N := hsv
        rw [hN_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        exact hm.imp (congrArg Subtype.val) (congrArg Subtype.val)
      · have ha : a ∈ N := by rw [hN_eq]; exact Set.mem_insert a _
        exact ha
      · have hb : b ∈ N := by rw [hN_eq]; exact Set.mem_insert_of_mem a (Set.mem_singleton b)
        exact hb
    by_cases hH_conn : (G.induce {v : V | v ≠ s}).Connected
    · exact Or.inr (case_deg_two_connected hlow hcyc hH_conn hab hN)
    · exact False.elim (case_deg_two_disconnected hconn hlow hcyc hab hN hH_conn)

end Papers.arxiv_2411_04560
