module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11296.BipartiteDefs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import PaperLib.Dynamics.NilfactorGowers.HypergraphRemoval

/-!
# Hypergraph Removal and Asymmetric Kővári–Sós–Turán Bounds

Preliminary extremal tools for *"Induced Turán problem in bipartite graphs"* by Maria Axenovich
and Jakob Zimmermann (`arXiv:2401.11296`, Section 2):

1. **Hypergraph Removal Lemma**: for integers `2 ≤ d ≤ q` and `0 < ε`, there exists `0 < δ` such
   that any finite `d`-uniform hypergraph `ℋ` requiring at least `ε * (|V|.choose d)` hyperedge
   deletions to destroy all `q`-cliques contains at least `δ * (|V|.choose q)` cliques of size `q`,
   derived from the finitary coordinate-grid hypergraph removal lemma
   `Dynamics.finitary_hypergraph_removal`.
2. **Asymmetric Kővári–Sós–Turán Bound**: if a bipartite graph `G ≤ completeBipartiteGraph Y₁ Y₂`
   contains no side-respecting copy (or no copy) of `completeBipartiteGraph (Fin y₁) (Fin y₂)`
   for `1 ≤ y₁`, `1 ≤ y₂`, and `y₁ ≤ |Y₁| + 1`, then
   `#G.edgeFinset ≤ (y₂ - 1)^(1 / y₁) * (|Y₁| - y₁ + 1) * |Y₂|^(1 - 1 / y₁) + (y₁ - 1) * |Y₂|`.

## Main declarations

* `exists_card_cliqueFinsets_ge_of_removal`: the hypergraph removal lower bound on
  `#(cliqueFinsets ℋ q)`.
* `card_edgeFinset_le_kst_bipartite`: the asymmetric Kővári–Sós–Turán edge bound under
  forbidden side-respecting biclique copies (`¬ HasBipartiteCopy G`).
* `card_edgeFinset_le_kst_of_free`: the asymmetric Kővári–Sós–Turán edge bound under
  forbidden unoriented biclique subgraphs (`Free`).

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2:
* Hypergraph Removal Lemma (lines 220--222): `exists_card_cliqueFinsets_ge_of_removal`.
* Kővári–Sós–Turán Theorem (, lines 224--227):
  `card_edgeFinset_le_kst_bipartite`, `card_edgeFinset_le_kst_of_free`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Hypergraph Removal Lemma -/

section HypergraphRemoval

private lemma card_subtype_finset_card_eq (q d : ℕ) :
    Fintype.card {I : Finset (Fin q) // #I = d} = q.choose d := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun I : Finset (Fin q) ↦ #I = d) =
      (Finset.univ : Finset (Fin q)).powersetCard d := by
    ext I; simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma pow_le_two_pow_mul_factorial_mul_choose {d M : ℕ} (hM : 2 * d ≤ M) :
    M ^ d ≤ 2 ^ d * d.factorial * M.choose d := by
  calc
    M ^ d = ∏ _j ∈ Finset.range d, M := by simp
    _ ≤ ∏ j ∈ Finset.range d, (2 * (M - j)) :=
      Finset.prod_le_prod fun j hj ↦ by
        have := Finset.mem_range.mp hj
        omega
    _ = (∏ _j ∈ Finset.range d, 2) * ∏ j ∈ Finset.range d, (M - j) := Finset.prod_mul_distrib
    _ = 2 ^ d * M.descFactorial d := by
      rw [Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_prod_range]
    _ = 2 ^ d * (d.factorial * M.choose d) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = 2 ^ d * d.factorial * M.choose d := by ring

private lemma exists_superset_card_eq_pair {d q : ℕ} (hd : 2 ≤ d) (hdq : d ≤ q)
    {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) :
    ∃ I : Finset (Fin q), #I = d ∧ j₁ ∈ I ∧ j₂ ∈ I := by
  let P : Finset (Fin q) := {j₁, j₂}
  have hPcard : #P = 2 := Finset.card_pair hne
  have hsdiff : #((Finset.univ : Finset (Fin q)) \ P) = q - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin,
      hPcard]
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ P)
    (n := d - 2) (by omega)
  have hdisj : Disjoint P J :=
    Finset.disjoint_left.mpr fun x hxP hxJ ↦ (Finset.mem_sdiff.mp (hJsub hxJ)).2 hxP
  refine ⟨P ∪ J, ?_, Finset.mem_union_left J (by simp [P]), Finset.mem_union_left J (by simp [P])⟩
  rw [Finset.card_union_of_disjoint hdisj, hPcard, hJcard]
  omega

private lemma injective_of_forall_image_mem_edges {d q M : ℕ} {V : Type*} [DecidableEq V]
    (ℋ : TauCeti.UniformHypergraph d V) (hd : 2 ≤ d) (hdq : d ≤ q) (eV : Fin M ≃ V)
    {x : Fin q → Fin M} (hx : ∀ I : Finset (Fin q), #I = d → I.image (eV ∘ x) ∈ ℋ.edges) :
    Function.Injective x := by
  intro j₁ j₂ hEq
  by_contra hne
  obtain ⟨I, hIcard, hj₁, hj₂⟩ := exists_superset_card_eq_pair hd hdq hne
  have hmem := hx I hIcard
  have hcard : #(I.image (eV ∘ x)) = #I := by rw [ℋ.edge_card _ hmem, hIcard]
  have hinj : Set.InjOn (eV ∘ x) I := Finset.card_image_iff.mp hcard
  exact hne (hinj hj₁ hj₂ (by simp [Function.comp_apply, hEq]))

private lemma univ_image_mem_cliqueFinsets {d q M : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (ℋ : TauCeti.UniformHypergraph d V) (hd : 2 ≤ d) (hdq : d ≤ q) (eV : Fin M ≃ V)
    {x : Fin q → Fin M} (hx : ∀ I : Finset (Fin q), #I = d → I.image (eV ∘ x) ∈ ℋ.edges) :
    (Finset.univ : Finset (Fin q)).image (eV ∘ x) ∈ cliqueFinsets ℋ q := by
  have hinj : Function.Injective (eV ∘ x) :=
    eV.injective.comp (injective_of_forall_image_mem_edges ℋ hd hdq eV hx)
  rw [mem_cliqueFinsets]
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.mem_powersetCard] at he
    obtain ⟨I, rfl⟩ := Finset.subset_univ_image_iff.mp he.1
    have hIcard : #I = d := by
      have h := Finset.card_image_of_injective I hinj
      omega
    exact hx I hIcard

private lemma card_good_tuples_le_factorial_mul_cliques {d q M : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (ℋ : TauCeti.UniformHypergraph d V) (hd : 2 ≤ d) (hdq : d ≤ q)
    (eV : Fin M ≃ V) (supp : Fin (q.choose d) → Finset (Fin q))
    (hsupp : ∀ I : Finset (Fin q), #I = d → ∃ i, supp i = I) :
    #(Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, (supp i).image (eV ∘ x) ∈ ℋ.edges) ≤
      q.factorial * #(cliqueFinsets ℋ q) := by
  let Xgood : Finset (Fin q → Fin M) :=
    Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, (supp i).image (eV ∘ x) ∈ ℋ.edges
  let π : (Fin q → Fin M) → Finset V := fun x ↦ (Finset.univ : Finset (Fin q)).image (eV ∘ x)
  have hx_edges : ∀ x ∈ Xgood, ∀ I : Finset (Fin q), #I = d → I.image (eV ∘ x) ∈ ℋ.edges := by
    intro x hx I hI
    obtain ⟨i, rfl⟩ := hsupp I hI
    exact (Finset.mem_filter.mp hx).2 i
  have hmaps : ∀ x ∈ Xgood, π x ∈ cliqueFinsets ℋ q := fun x hx ↦
    univ_image_mem_cliqueFinsets ℋ hd hdq eV (hx_edges x hx)
  have hfiber : ∀ S ∈ cliqueFinsets ℋ q,
      #({x ∈ Xgood | π x = S}) ≤ q.factorial := by
    intro S hS
    have hScard : Fintype.card S = q := by
      rw [Fintype.card_coe, (mem_cliqueFinsets.mp hS).1]
    let eS : S ≃ Fin q := Fintype.equivFinOfCardEq hScard
    let F : Finset (Fin q → Fin M) := {x ∈ Xgood | π x = S}
    have hmemS : ∀ x ∈ F, ∀ j : Fin q, eV (x j) ∈ S := by
      intro x hx j
      rw [← (Finset.mem_filter.mp hx).2]
      exact Finset.mem_image_of_mem (eV ∘ x) (Finset.mem_univ j)
    let toPerm : F → Equiv.Perm (Fin q) := fun x ↦
      let f : Fin q → S := fun j ↦ ⟨eV (x.1 j), hmemS x.1 x.2 j⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ hEq ↦
        injective_of_forall_image_mem_edges ℋ hd hdq eV
          (hx_edges x.1 (Finset.mem_filter.mp x.2).1)
          (eV.injective (congrArg Subtype.val hEq))
      have hg_inj : Function.Injective (eS ∘ f) := eS.injective.comp hf_inj
      Equiv.ofBijective (eS ∘ f) (Finite.injective_iff_bijective.mp hg_inj)
    have htoPerm_inj : Function.Injective toPerm := by
      intro x₁ x₂ hEq
      apply Subtype.ext
      funext j
      have hj : toPerm x₁ j = toPerm x₂ j := Equiv.congr_fun hEq j
      have hjS : (⟨eV (x₁.1 j), hmemS x₁.1 x₁.2 j⟩ : S) = ⟨eV (x₂.1 j), hmemS x₂.1 x₂.2 j⟩ :=
        eS.injective hj
      exact eV.injective (congrArg Subtype.val hjS)
    have hcard_le : Fintype.card F ≤ Fintype.card (Equiv.Perm (Fin q)) :=
      Fintype.card_le_of_injective toPerm htoPerm_inj
    simpa [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] using hcard_le
  calc
    #Xgood = ∑ S ∈ cliqueFinsets ℋ q, #({x ∈ Xgood | π x = S}) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _S ∈ cliqueFinsets ℋ q, q.factorial := Finset.sum_le_sum hfiber
    _ = q.factorial * #(cliqueFinsets ℋ q) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_cylinder_eq {d q M : ℕ} (I : Finset (Fin q)) (hI : #I = d)
    (x₀ : Fin q → Fin M) :
    #(Finset.univ.filter fun y : Fin q → Fin M ↦ ∀ j ∈ I, y j = x₀ j) = M ^ (q - d) := by
  let J : Finset (Fin q) := Finset.univ \ I
  let φ : (J → Fin M) → (Fin q → Fin M) := fun z j ↦
    if hj : j ∈ I then x₀ j else z ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hbij : #(Finset.univ : Finset (J → Fin M)) =
      #(Finset.univ.filter fun y : Fin q → Fin M ↦ ∀ j ∈ I, y j = x₀ j) := by
    refine Finset.card_bij (fun z _ ↦ φ z)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by simp [φ, hj]⟩)
      (fun z₁ _ z₂ _ hEq ↦ funext fun ⟨j, hj⟩ ↦ by
        have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
        have h := congrFun hEq j
        simpa [φ, hjI] using h)
      (fun y hy ↦ ⟨fun k ↦ y k.1, Finset.mem_univ _, funext fun j ↦ ?_⟩)
    by_cases hj : j ∈ I
    · simp [φ, hj, (Finset.mem_filter.mp hy).2 j hj]
    · simp [φ, hj]
  have hJcard : Fintype.card J = q - d := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin, hI]
  have huniv : #(Finset.univ : Finset (J → Fin M)) = M ^ (q - d) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hJcard]
  omega

private lemma card_removed_edges_mul_pow_le {d q M : ℕ} {V : Type*} [DecidableEq V]
    (ℋ ℋ' : TauCeti.UniformHypergraph d V) (eV : Fin M ≃ V)
    (supp : Fin (q.choose d) → Finset (Fin q)) (hsupp_card : ∀ i, #(supp i) = d)
    (E E' : Fin (q.choose d) → Finset (Fin q → Fin M))
    (hE_mem : ∀ i x, x ∈ E i ↔ (supp i).image (eV ∘ x) ∈ ℋ.edges)
    (hE'_dep : ∀ i (x y : Fin q → Fin M), (∀ j ∈ supp i, x j = y j) → (x ∈ E' i ↔ y ∈ E' i))
    (hℋ'_edges : ℋ'.edges = ℋ.edges.filter fun e ↦
      ∀ (i : Fin (q.choose d)) (x : Fin q → Fin M), (supp i).image (eV ∘ x) = e → x ∈ E' i) :
    #(ℋ.edges \ ℋ'.edges) * M ^ (q - d) ≤ ∑ i : Fin (q.choose d), #(E i \ E' i) := by
  let D : Finset (Finset V) := ℋ.edges \ ℋ'.edges
  have hex : ∀ e : D, ∃ (i : Fin (q.choose d)) (x : Fin q → Fin M),
      (supp i).image (eV ∘ x) = e.1 ∧ x ∉ E' i := by
    intro ⟨e, heD⟩
    obtain ⟨heℋ, heℋ'⟩ := Finset.mem_sdiff.mp heD
    rw [hℋ'_edges, Finset.mem_filter, not_and] at heℋ'
    have hnot := heℋ' heℋ
    push Not at hnot
    exact hnot
  choose i_fn x_fn him hnotE' using hex
  let Cyl : D → Finset (Fin q → Fin M) := fun e ↦
    Finset.univ.filter fun y ↦ ∀ j ∈ supp (i_fn e), y j = x_fn e j
  let B : D → Finset (Fin (q.choose d) × (Fin q → Fin M)) := fun e ↦ ({i_fn e} : Finset _) ×ˢ Cyl e
  let T : Finset (Fin (q.choose d) × (Fin q → Fin M)) :=
    Finset.univ.biUnion fun i ↦ ({i} : Finset _) ×ˢ (E i \ E' i)
  have hT_card : #T = ∑ i : Fin (q.choose d), #(E i \ E' i) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_product, Finset.card_singleton, one_mul]
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      rw [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact hp₁.1.symm.trans hp₂.1
  have hCyl_sub : ∀ e : D, Cyl e ⊆ E (i_fn e) \ E' (i_fn e) := by
    intro e y hy
    have hy_eq : ∀ j ∈ supp (i_fn e), y j = x_fn e j := (Finset.mem_filter.mp hy).2
    have him_y : (supp (i_fn e)).image (eV ∘ y) = e.1 := by
      rw [← him e]
      exact Finset.image_congr fun j hj ↦ by simp [Function.comp_apply, hy_eq j hj]
    refine Finset.mem_sdiff.mpr ⟨(hE_mem (i_fn e) y).mpr ?_, ?_⟩
    · rw [him_y]
      exact (Finset.mem_sdiff.mp e.2).1
    · exact fun hyE' ↦ hnotE' e ((hE'_dep (i_fn e) y (x_fn e) hy_eq).mp hyE')
  have hB_sub : (Finset.univ : Finset D).biUnion B ⊆ T := by
    refine Finset.biUnion_subset.mpr fun e _ p hp ↦ ?_
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    refine Finset.mem_biUnion.mpr ⟨i_fn e, Finset.mem_univ _, ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp.1, hCyl_sub e hp.2⟩
  have hB_disj : ((Finset.univ : Finset D) : Set D).PairwiseDisjoint B := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rw [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    have hi_eq : i_fn e₁ = i_fn e₂ := hp₁.1.symm.trans hp₂.1
    have hy₁ : (supp (i_fn e₁)).image (eV ∘ p.2) = e₁.1 := by
      rw [← him e₁]
      exact Finset.image_congr fun j hj ↦ by
        simp [Function.comp_apply, (Finset.mem_filter.mp hp₁.2).2 j hj]
    have hy₂ : (supp (i_fn e₂)).image (eV ∘ p.2) = e₂.1 := by
      rw [← him e₂]
      exact Finset.image_congr fun j hj ↦ by
        simp [Function.comp_apply, (Finset.mem_filter.mp hp₂.2).2 j hj]
    apply Subtype.ext
    rw [← hy₁, ← hy₂, hi_eq]
  have hB_card : #((Finset.univ : Finset D).biUnion B) = #D * M ^ (q - d) := by
    rw [Finset.card_biUnion hB_disj]
    have hterm : ∀ e : D, #(B e) = M ^ (q - d) := fun e ↦ by
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact card_cylinder_eq (supp (i_fn e)) (hsupp_card (i_fn e)) (x_fn e)
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  calc
    #D * M ^ (q - d) = #((Finset.univ : Finset D).biUnion B) := hB_card.symm
    _ ≤ #T := Finset.card_le_card hB_sub
    _ = ∑ i : Fin (q.choose d), #(E i \ E' i) := hT_card

/-- **Hypergraph Removal Lemma**: for integers `2 ≤ d ≤ q` and `0 < ε`, there exists `0 < δ` such
that any finite `d`-uniform hypergraph `ℋ` requiring at least `ε * ((Fintype.card V).choose d)`
hyperedge deletions to destroy all `q`-cliques contains at least `δ * ((Fintype.card V).choose q)`
cliques of size `q`. -/
theorem exists_card_cliqueFinsets_ge_of_removal {d q : ℕ} (hd : 2 ≤ d) (hdq : d ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (ℋ : TauCeti.UniformHypergraph d V),
        (∀ ℋ' : TauCeti.UniformHypergraph d V,
          ℋ'.edges ⊆ ℋ.edges → cliqueFinsets ℋ' q = ∅ →
          ε * ((Fintype.card V).choose d : ℝ) ≤ (#(ℋ.edges \ ℋ'.edges) : ℝ)) →
        δ * ((Fintype.card V).choose q : ℝ) ≤ (#(cliqueFinsets ℋ q) : ℝ) := by
  let I_enum : Fin (q.choose d) ≃ {I : Finset (Fin q) // #I = d} :=
    (Fintype.equivFinOfCardEq (card_subtype_finset_card_eq q d)).symm
  let supp : Fin (q.choose d) → Finset (Fin q) := fun i ↦ (I_enum i).1
  have hsupp_card : ∀ i, #(supp i) = d := fun i ↦ (I_enum i).2
  have hsupp_surj : ∀ I : Finset (Fin q), #I = d → ∃ i, supp i = I := fun I hI ↦
    ⟨I_enum.symm ⟨I, hI⟩, by simp [supp]⟩
  let A : ℝ := (2 : ℝ) ^ d * (d.factorial : ℝ) * (q.choose d : ℝ)
  have hA_nonneg : 0 ≤ A := by positivity
  let ε' : ℝ := ε / (A + 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Dynamics.finitary_hypergraph_removal q (q.choose d) supp hε'_pos
  let δ : ℝ := min (1 / (((2 * d).choose q : ℝ) + 1)) δ₀
  have hδ_pos : 0 < δ := lt_min (by positivity) hδ₀_pos
  refine ⟨δ, hδ_pos, fun {V} _ _ ℋ hdel ↦ ?_⟩
  set M : ℕ := Fintype.card V
  by_cases hMq : M < q
  · rw [Nat.choose_eq_zero_of_lt hMq, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · push Not at hMq
    by_cases hM2d : M < 2 * d
    · have hne : (cliqueFinsets ℋ q).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := hdel ℋ Subset.rfl hemp
        rw [sdiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero] at hle
        have hchoose_pos : 0 < (M.choose d : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (hdq.trans hMq))
        linarith [mul_pos hε hchoose_pos]
      have h1_le : (1 : ℝ) ≤ (#(cliqueFinsets ℋ q) : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr hne
      have hchoose_le : (M.choose q : ℝ) ≤ ((2 * d).choose q : ℝ) := by
        exact_mod_cast Nat.choose_le_choose q (by omega : M ≤ 2 * d)
      have hδ_le : δ ≤ 1 / (((2 * d).choose q : ℝ) + 1) := min_le_left _ _
      have h2dq_nn : (0 : ℝ) ≤ ((2 * d).choose q : ℝ) := Nat.cast_nonneg _
      calc
        δ * (M.choose q : ℝ)
          ≤ (1 / (((2 * d).choose q : ℝ) + 1)) * ((2 * d).choose q : ℝ) :=
            mul_le_mul hδ_le hchoose_le (Nat.cast_nonneg _) (by positivity)
        _ = ((2 * d).choose q : ℝ) / (((2 * d).choose q : ℝ) + 1) := one_div_mul_eq_div _ _
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        _ ≤ (#(cliqueFinsets ℋ q) : ℝ) := h1_le
    · push Not at hM2d
      by_contra hlt_cliques
      push Not at hlt_cliques
      have hM_pos : 0 < M := by omega
      let eV : Fin M ≃ V := (Fintype.equivFin V).symm
      let E : Fin (q.choose d) → Finset (Fin q → Fin M) := fun i ↦
        Finset.univ.filter fun x ↦ (supp i).image (eV ∘ x) ∈ ℋ.edges
      have hE_dep : ∀ i (x y : Fin q → Fin M),
          (∀ j ∈ supp i, x j = y j) → (x ∈ E i ↔ y ∈ E i) := by
        intro i x y hxy
        have him_eq : (supp i).image (eV ∘ x) = (supp i).image (eV ∘ y) :=
          Finset.image_congr fun j hj ↦ by simp [Function.comp_apply, hxy j hj]
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, him_eq]
      have hgood_le :
          (#(Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, x ∈ E i) : ℝ) ≤
            (q.factorial : ℝ) * (#(cliqueFinsets ℋ q) : ℝ) := by
        have hnat := card_good_tuples_le_factorial_mul_cliques ℋ hd hdq eV supp hsupp_surj
        have heq_filt : (Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, x ∈ E i) =
            Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, (supp i).image (eV ∘ x) ∈ ℋ.edges := by
          ext x; simp [E]
        rw [heq_filt]
        exact_mod_cast hnat
      have hdens_lt :
          (#(Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, x ∈ E i) : ℝ) / ((M : ℝ) ^ q) <
            δ₀ := by
        rw [div_lt_iff₀ (by positivity)]
        have hqfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
        have hdesc : (q.factorial : ℝ) * (M.choose q : ℝ) ≤ (M : ℝ) ^ q := by
          have hnat : q.factorial * M.choose q ≤ M ^ q := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow M q
          exact_mod_cast hnat
        have hδ_le : δ ≤ δ₀ := min_le_right _ _
        calc
          (#(Finset.univ.filter fun x : Fin q → Fin M ↦ ∀ i, x ∈ E i) : ℝ)
            ≤ (q.factorial : ℝ) * (#(cliqueFinsets ℋ q) : ℝ) := hgood_le
          _ < (q.factorial : ℝ) * (δ * (M.choose q : ℝ)) :=
              mul_lt_mul_of_pos_left hlt_cliques hqfac_pos
          _ = δ * ((q.factorial : ℝ) * (M.choose q : ℝ)) := by ring
          _ ≤ δ * ((M : ℝ) ^ q) := mul_le_mul_of_nonneg_left hdesc hδ_pos.le
          _ ≤ δ₀ * ((M : ℝ) ^ q) := mul_le_mul_of_nonneg_right hδ_le (by positivity)
      obtain ⟨E', _hE'_sub, hE'_dep, hE'_diff, hE'_empty⟩ := hrem hM_pos E hE_dep hdens_lt
      let ℋ' : TauCeti.UniformHypergraph d V :=
        { edges := ℋ.edges.filter fun e ↦
            ∀ (i : Fin (q.choose d)) (x : Fin q → Fin M),
              (supp i).image (eV ∘ x) = e → x ∈ E' i
          edge_card := fun e he ↦ ℋ.edge_card e (Finset.mem_filter.mp he).1 }
      have hℋ'_empty : cliqueFinsets ℋ' q = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ ?_
        obtain ⟨hScard, hSedges⟩ := mem_cliqueFinsets.mp hS
        let b : Fin q ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
        let x : Fin q → Fin M := fun j ↦ eV.symm (b j).1
        have heVx : ∀ j, (eV ∘ x) j = (b j).1 := fun j ↦ by simp [x]
        have hinj : Function.Injective (eV ∘ x) := fun j₁ j₂ hEq ↦ by
          rw [heVx, heVx] at hEq
          exact b.injective (Subtype.ext hEq)
        have hx_mem : ∀ i : Fin (q.choose d), x ∈ E' i := by
          intro i
          have he_mem : (supp i).image (eV ∘ x) ∈ S.powersetCard d := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_iff.mpr fun j _ ↦ ?_, ?_⟩
            · rw [heVx]
              exact (b j).2
            · rw [Finset.card_image_of_injective _ hinj, hsupp_card i]
          have he_edge : (supp i).image (eV ∘ x) ∈ ℋ'.edges := hSedges he_mem
          exact (Finset.mem_filter.mp he_edge).2 i x rfl
        obtain ⟨i, hi⟩ := hE'_empty x
        exact hi (hx_mem i)
      have hdel_le := hdel ℋ' (Finset.filter_subset _ _) hℋ'_empty
      have hrem_nat := card_removed_edges_mul_pow_le ℋ ℋ' eV supp hsupp_card E E'
        (fun i x ↦ by simp [E]) hE'_dep rfl
      have hrem_real :
          (#(ℋ.edges \ ℋ'.edges) : ℝ) * ((M : ℝ) ^ (q - d)) ≤
            ∑ i : Fin (q.choose d), (#(E i \ E' i) : ℝ) := by
        exact_mod_cast hrem_nat
      have hsum_diff :
          ∑ i : Fin (q.choose d), (#(E i \ E' i) : ℝ) ≤
            ((q.choose d : ℝ) * ε' * ((M : ℝ) ^ d)) * ((M : ℝ) ^ (q - d)) := by
        have hterm : ∀ i : Fin (q.choose d), (#(E i \ E' i) : ℝ) ≤ ε' * ((M : ℝ) ^ q) := fun i ↦
          (div_le_iff₀ (by positivity)).mp (hE'_diff i)
        have hpow_split : (M : ℝ) ^ q = (M : ℝ) ^ d * (M : ℝ) ^ (q - d) := by
          rw [← pow_add, add_comm, Nat.sub_add_cancel hdq]
        calc
          ∑ i : Fin (q.choose d), (#(E i \ E' i) : ℝ)
            ≤ ∑ _i : Fin (q.choose d), (ε' * ((M : ℝ) ^ q)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (q.choose d : ℝ) * (ε' * ((M : ℝ) ^ q)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ((q.choose d : ℝ) * ε' * ((M : ℝ) ^ d)) * ((M : ℝ) ^ (q - d)) := by
              rw [hpow_split]; ring
      have hrem_upper :
          (#(ℋ.edges \ ℋ'.edges) : ℝ) ≤ (q.choose d : ℝ) * ε' * ((M : ℝ) ^ d) :=
        le_of_mul_le_mul_right (hrem_real.trans hsum_diff) (by positivity)
      have hMd_le : (M : ℝ) ^ d ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) * (M.choose d : ℝ) := by
        exact_mod_cast pow_le_two_pow_mul_factorial_mul_choose hM2d
      have hchoose_pos : 0 < (M.choose d : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega : d ≤ M))
      have hεA_lt : ε' * A < ε := by
        dsimp [ε']
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      have hlt_eps : (#(ℋ.edges \ ℋ'.edges) : ℝ) < ε * (M.choose d : ℝ) := by
        calc
          (#(ℋ.edges \ ℋ'.edges) : ℝ)
            ≤ (q.choose d : ℝ) * ε' * ((M : ℝ) ^ d) := hrem_upper
          _ ≤ (q.choose d : ℝ) * ε' * ((2 : ℝ) ^ d * (d.factorial : ℝ) * (M.choose d : ℝ)) :=
              mul_le_mul_of_nonneg_left hMd_le (by positivity)
          _ = (ε' * A) * (M.choose d : ℝ) := by dsimp [A]; ring
          _ < ε * (M.choose d : ℝ) := mul_lt_mul_of_pos_right hεA_lt hchoose_pos
      linarith

end HypergraphRemoval

/-! ### 2. Asymmetric Kővári–Sós–Turán Theorem -/

section KovariSosTuran

private lemma sum_choose_degree_inr_le_of_not_hasBipartiteCopy {Y₁ Y₂ : Type*}
    [Fintype Y₁] [Fintype Y₂] {G : SimpleGraph (Y₁ ⊕ Y₂)} [DecidableRel G.Adj] {y₁ y₂ : ℕ}
    (hG : G ≤ completeBipartiteGraph Y₁ Y₂)
    (hfree : ¬ HasBipartiteCopy G (completeBipartiteGraph (Fin y₁) (Fin y₂))) :
    ∑ u : Y₂, (G.degree (Sum.inr u)).choose y₁ ≤ (y₂ - 1) * (Fintype.card Y₁).choose y₁ := by
  classical
  let e : Y₁ ⊕ Y₂ ≃ Y₂ ⊕ Y₁ := Equiv.sumComm Y₁ Y₂
  let G' : SimpleGraph (Y₂ ⊕ Y₁) := G.map e
  have hG' : G' ≤ completeBipartiteGraph Y₂ Y₁ := by
    intro x y hxy
    rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
    exact (completeBipartiteGraphSwapIso Y₁ Y₂).map_rel_iff.mpr (hG hab)
  have hdeg : ∀ u : Y₂, G'.degree (Sum.inl u) = G.degree (Sum.inr u) := fun u ↦
    (SimpleGraph.Iso.map e G).degree_eq (Sum.inr u)
  have hnb : ∀ X : Finset Y₁, bipartiteLeftNeighbors G' X = bipartiteRightNeighbors G X := by
    intro X
    ext u
    rw [mem_bipartiteLeftNeighbors, mem_bipartiteRightNeighbors]
    refine forall₂_congr fun v _ ↦ ?_
    exact ((SimpleGraph.Iso.map e G).map_adj_iff (v := Sum.inr u) (w := Sum.inl v)).trans
      (G.adj_comm _ _)
  have hcount :
      ∑ u : Y₂, (G.degree (Sum.inr u)).choose y₁ =
        ∑ X ∈ (Finset.univ : Finset Y₁).powersetCard y₁, #(bipartiteRightNeighbors G X) := by
    simp_rw [← hdeg, ← hnb]
    exact (sum_card_bipartiteLeftNeighbors_powersetCard hG' y₁).symm
  rw [hcount]
  have hterm : ∀ X ∈ (Finset.univ : Finset Y₁).powersetCard y₁,
      #(bipartiteRightNeighbors G X) ≤ y₂ - 1 := by
    intro X hX
    by_contra hgt
    have hge : y₂ ≤ #(bipartiteRightNeighbors G X) := by omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge
    have hXcard : #X = y₁ := (Finset.mem_powersetCard.mp hX).2
    let e₁ : Fin y₁ ≃ X := (Fintype.equivFinOfCardEq (by simp [hXcard])).symm
    let e₂ : Fin y₂ ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    let f₁ : Fin y₁ ↪ Y₁ := e₁.toEmbedding.trans (Function.Embedding.subtype _)
    let f₂ : Fin y₂ ↪ Y₂ := e₂.toEmbedding.trans (Function.Embedding.subtype _)
    apply hfree
    rw [hasBipartiteCopy_iff]
    refine ⟨f₁, f₂, fun i j _ ↦ ?_⟩
    have hj : f₂ j ∈ bipartiteRightNeighbors G X := hUsub (e₂ j).2
    exact (mem_bipartiteRightNeighbors.mp hj) (f₁ i) (e₁ i).2
  calc
    ∑ X ∈ (Finset.univ : Finset Y₁).powersetCard y₁, #(bipartiteRightNeighbors G X)
      ≤ ∑ _X ∈ (Finset.univ : Finset Y₁).powersetCard y₁, (y₂ - 1) := Finset.sum_le_sum hterm
    _ = (y₂ - 1) * (Fintype.card Y₁).choose y₁ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]

private lemma pow_sub_pred_mul_choose_le {y₁ d m : ℕ} (hy₁ : 1 ≤ y₁) (hdm : d ≤ m) :
    (d - (y₁ - 1)) ^ y₁ * m.choose y₁ ≤ (m - (y₁ - 1)) ^ y₁ * d.choose y₁ := by
  by_cases hdy : d < y₁
  · have hzero : d - (y₁ - 1) = 0 := by omega
    rw [hzero, zero_pow (by omega), zero_mul]
    exact Nat.zero_le _
  · push Not at hdy
    have hmul : y₁.factorial * ((d - (y₁ - 1)) ^ y₁ * m.choose y₁) ≤
        y₁.factorial * ((m - (y₁ - 1)) ^ y₁ * d.choose y₁) := by
      have hlhs : y₁.factorial * ((d - (y₁ - 1)) ^ y₁ * m.choose y₁) =
          ∏ j ∈ Finset.range y₁, ((d - (y₁ - 1)) * (m - j)) := by
        calc
          y₁.factorial * ((d - (y₁ - 1)) ^ y₁ * m.choose y₁)
            = (d - (y₁ - 1)) ^ y₁ * (y₁.factorial * m.choose y₁) := by ring
          _ = (∏ _j ∈ Finset.range y₁, (d - (y₁ - 1))) *
                ∏ j ∈ Finset.range y₁, (m - j) := by
              rw [Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_factorial_mul_choose,
                Nat.descFactorial_eq_prod_range]
          _ = ∏ j ∈ Finset.range y₁, ((d - (y₁ - 1)) * (m - j)) := Finset.prod_mul_distrib.symm
      have hrhs : y₁.factorial * ((m - (y₁ - 1)) ^ y₁ * d.choose y₁) =
          ∏ j ∈ Finset.range y₁, ((m - (y₁ - 1)) * (d - j)) := by
        calc
          y₁.factorial * ((m - (y₁ - 1)) ^ y₁ * d.choose y₁)
            = (m - (y₁ - 1)) ^ y₁ * (y₁.factorial * d.choose y₁) := by ring
          _ = (∏ _j ∈ Finset.range y₁, (m - (y₁ - 1))) *
                ∏ j ∈ Finset.range y₁, (d - j) := by
              rw [Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_factorial_mul_choose,
                Nat.descFactorial_eq_prod_range]
          _ = ∏ j ∈ Finset.range y₁, ((m - (y₁ - 1)) * (d - j)) := Finset.prod_mul_distrib.symm
      rw [hlhs, hrhs]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hj_lt : j < y₁ := Finset.mem_range.mp hj
      let a : ℕ := d - y₁
      let b : ℕ := m - d
      let c : ℕ := y₁ - 1 - j
      have h1 : d - (y₁ - 1) = a + 1 := by omega
      have h2 : m - j = a + b + c + 1 := by omega
      have h3 : m - (y₁ - 1) = a + b + 1 := by omega
      have h4 : d - j = a + c + 1 := by omega
      rw [h1, h2, h3, h4]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos y₁)

private lemma rpow_kst_bound {y₁ : ℕ} (hy₁ : 1 ≤ y₁) {a M n X : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hn : 0 < n) (hX : 0 ≤ X)
    (hpow : n * X ^ y₁ ≤ a * M ^ y₁) :
    n * X ≤ a ^ ((1 : ℝ) / (y₁ : ℝ)) * M * n ^ (1 - (1 : ℝ) / (y₁ : ℝ)) := by
  have hy₁_pos : (0 : ℝ) < (y₁ : ℝ) := Nat.cast_pos.mpr hy₁
  have hXy_le : X ^ y₁ ≤ a * M ^ y₁ * n⁻¹ := by
    calc
      X ^ y₁ = n⁻¹ * (n * X ^ y₁) := by field_simp
      _ ≤ n⁻¹ * (a * M ^ y₁) := by gcongr
      _ = a * M ^ y₁ * n⁻¹ := by ring
  have hroot : (X ^ y₁) ^ ((1 : ℝ) / (y₁ : ℝ)) ≤ (a * M ^ y₁ * n⁻¹) ^ ((1 : ℝ) / (y₁ : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hX y₁) hXy_le (by positivity)
  have hlhs : (X ^ y₁) ^ ((1 : ℝ) / (y₁ : ℝ)) = X := by
    rw [← Real.rpow_natCast X y₁, ← Real.rpow_mul hX, mul_one_div_cancel hy₁_pos.ne', Real.rpow_one]
  have hrhs :
      (a * M ^ y₁ * n⁻¹) ^ ((1 : ℝ) / (y₁ : ℝ)) =
        a ^ ((1 : ℝ) / (y₁ : ℝ)) * M * n ^ (-((1 : ℝ) / (y₁ : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha (by positivity),
      ← Real.rpow_natCast M y₁, ← Real.rpow_mul hM, mul_one_div_cancel hy₁_pos.ne', Real.rpow_one,
      Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]
  rw [hlhs, hrhs] at hroot
  have hnpow : n * n ^ (-((1 : ℝ) / (y₁ : ℝ))) = n ^ (1 - (1 : ℝ) / (y₁ : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn, sub_eq_add_neg]
  calc
    n * X ≤ n * (a ^ ((1 : ℝ) / (y₁ : ℝ)) * M * n ^ (-((1 : ℝ) / (y₁ : ℝ)))) :=
      mul_le_mul_of_nonneg_left hroot hn.le
    _ = a ^ ((1 : ℝ) / (y₁ : ℝ)) * M * (n * n ^ (-((1 : ℝ) / (y₁ : ℝ)))) := by ring
    _ = a ^ ((1 : ℝ) / (y₁ : ℝ)) * M * n ^ (1 - (1 : ℝ) / (y₁ : ℝ)) := by rw [hnpow]

/-- **Asymmetric Kővári–Sós–Turán Theorem** (side-respecting form): if a bipartite graph
`G ≤ completeBipartiteGraph Y₁ Y₂` contains no side-respecting copy of
`completeBipartiteGraph (Fin y₁) (Fin y₂)` (`1 ≤ y₁`, `1 ≤ y₂`, `y₁ ≤ Fintype.card Y₁ + 1`), then
`#G.edgeFinset ≤ (y₂ - 1)^(1 / y₁) * (|Y₁| - y₁ + 1) * |Y₂|^(1 - 1 / y₁) + (y₁ - 1) * |Y₂|`. -/
theorem card_edgeFinset_le_kst_bipartite {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {G : SimpleGraph (Y₁ ⊕ Y₂)} [DecidableRel G.Adj] {y₁ y₂ : ℕ}
    (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) (hm : y₁ ≤ Fintype.card Y₁ + 1)
    (hG : G ≤ completeBipartiteGraph Y₁ Y₂)
    (hfree : ¬ HasBipartiteCopy G (completeBipartiteGraph (Fin y₁) (Fin y₂))) :
    (#G.edgeFinset : ℝ) ≤
      ((y₂ : ℝ) - 1) ^ ((1 : ℝ) / (y₁ : ℝ)) *
        ((Fintype.card Y₁ : ℝ) - (y₁ : ℝ) + 1) *
        (Fintype.card Y₂ : ℝ) ^ (1 - (1 : ℝ) / (y₁ : ℝ)) +
      ((y₁ : ℝ) - 1) * (Fintype.card Y₂ : ℝ) := by
  set m : ℕ := Fintype.card Y₁
  set n : ℕ := Fintype.card Y₂
  have hy₁_sub : (0 : ℝ) ≤ (y₁ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (y₁ : ℝ) := Nat.one_le_cast.mpr hy₁
    linarith
  have hy₂_sub : (0 : ℝ) ≤ (y₂ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (y₂ : ℝ) := Nat.one_le_cast.mpr hy₂
    linarith
  have hm_sub : (0 : ℝ) ≤ (m : ℝ) - (y₁ : ℝ) + 1 := by
    have : (y₁ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm
    linarith
  have hdeg_le_m : ∀ u : Y₂, G.degree (Sum.inr u) ≤ m := fun u ↦ by
    rw [← card_bipartiteLeftNeighbors_singleton_eq_degree hG u]
    exact Finset.card_le_univ _
  by_cases hn : n = 0
  · have : IsEmpty Y₂ := Fintype.card_eq_zero_iff.mp hn
    have he0 : #G.edgeFinset = 0 := by
      rw [← sum_degree_inr_eq_card_edgeFinset hG]
      simp
    rw [he0, Nat.cast_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    by_cases hsmall : (#G.edgeFinset : ℝ) ≤ ((y₁ : ℝ) - 1) * (n : ℝ)
    · have hterm_nonneg :
          0 ≤ ((y₂ : ℝ) - 1) ^ ((1 : ℝ) / (y₁ : ℝ)) * ((m : ℝ) - (y₁ : ℝ) + 1) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (y₁ : ℝ)) := by
        positivity
      linarith
    · push Not at hsmall
      have hy₁_le_m : y₁ ≤ m := by
        by_contra hgt
        have hy₁_eq : y₁ = m + 1 := by omega
        have hedge_le_mn : #G.edgeFinset ≤ m * n := by
          rw [← sum_degree_inr_eq_card_edgeFinset hG]
          calc
            ∑ u : Y₂, G.degree (Sum.inr u) ≤ ∑ _u : Y₂, m :=
              Finset.sum_le_sum fun u _ ↦ hdeg_le_m u
            _ = m * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        have hedge_le_real : (#G.edgeFinset : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
          exact_mod_cast hedge_le_mn
        have hm_eq : (m : ℝ) = (y₁ : ℝ) - 1 := by
          rw [hy₁_eq]; push_cast; ring
        linarith [hm_eq ▸ hedge_le_real]
      set X : ℝ := ((#G.edgeFinset : ℝ) - ((y₁ : ℝ) - 1) * (n : ℝ)) / (n : ℝ)
      have hX_nonneg : 0 ≤ X := div_nonneg (by linarith) hn_pos.le
      let g : Y₂ → ℝ := fun u ↦ ((G.degree (Sum.inr u) - (y₁ - 1) : ℕ) : ℝ)
      have hdeg_le : ∀ u : Y₂, (G.degree (Sum.inr u) : ℝ) ≤ g u + ((y₁ : ℝ) - 1) := fun u ↦ by
        have hnat : G.degree (Sum.inr u) ≤ (G.degree (Sum.inr u) - (y₁ - 1)) + (y₁ - 1) := by
          omega
        have hcast : (G.degree (Sum.inr u) : ℝ) ≤
            ((G.degree (Sum.inr u) - (y₁ - 1) : ℕ) : ℝ) + ((y₁ - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hy₁, Nat.cast_one] at hcast
      have hsum_deg : ∑ u : Y₂, (G.degree (Sum.inr u) : ℝ) = (#G.edgeFinset : ℝ) := by
        exact_mod_cast sum_degree_inr_eq_card_edgeFinset hG
      have hsum_le : (#G.edgeFinset : ℝ) ≤ (∑ u : Y₂, g u) + (n : ℝ) * ((y₁ : ℝ) - 1) := by
        rw [← hsum_deg]
        calc
          ∑ u : Y₂, (G.degree (Sum.inr u) : ℝ)
            ≤ ∑ u : Y₂, (g u + ((y₁ : ℝ) - 1)) := Finset.sum_le_sum fun u _ ↦ hdeg_le u
          _ = (∑ u : Y₂, g u) + (n : ℝ) * ((y₁ : ℝ) - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnX : (n : ℝ) * X = (#G.edgeFinset : ℝ) - ((y₁ : ℝ) - 1) * (n : ℝ) :=
        mul_div_cancel₀ _ hn_ne
      have hX_le_mean : X ≤ ∑ u : Y₂, (n : ℝ)⁻¹ * g u := by
        rw [← Finset.mul_sum]
        have hle : (n : ℝ) * X ≤ ∑ u : Y₂, g u := by linarith
        calc
          X = (n : ℝ)⁻¹ * ((n : ℝ) * X) := by field_simp
          _ ≤ (n : ℝ)⁻¹ * ∑ u : Y₂, g u := by gcongr
      have hjensen :
          (∑ u : Y₂, (n : ℝ)⁻¹ * g u) ^ y₁ ≤ ∑ u : Y₂, (n : ℝ)⁻¹ * (g u) ^ y₁ :=
        Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (n : ℝ)⁻¹) g
          (fun _ _ ↦ by positivity)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
          (fun _ _ ↦ Nat.cast_nonneg _) y₁
      have hnXy : (n : ℝ) * X ^ y₁ ≤ ∑ u : Y₂, (g u) ^ y₁ := by
        have hpow : X ^ y₁ ≤ (n : ℝ)⁻¹ * ∑ u : Y₂, (g u) ^ y₁ := by
          rw [Finset.mul_sum]
          exact (pow_le_pow_left₀ hX_nonneg hX_le_mean y₁).trans hjensen
        calc
          (n : ℝ) * X ^ y₁ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ u : Y₂, (g u) ^ y₁) := by gcongr
          _ = ∑ u : Y₂, (g u) ^ y₁ := by field_simp
      have hstar : ∑ u : Y₂, (g u) ^ y₁ ≤ ((y₂ : ℝ) - 1) * ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁ := by
        have hm_sub_eq : ((m - (y₁ - 1) : ℕ) : ℝ) = (m : ℝ) - (y₁ : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : y₁ - 1 ≤ m), Nat.cast_sub hy₁, Nat.cast_one]
          ring
        have hterm : ∀ u : Y₂, (g u) ^ y₁ * (m.choose y₁ : ℝ) ≤
            ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁ * ((G.degree (Sum.inr u)).choose y₁ : ℝ) := fun u ↦ by
          rw [← hm_sub_eq]
          dsimp [g]
          exact_mod_cast pow_sub_pred_mul_choose_le hy₁ (hdeg_le_m u)
        have hchoose :
            ∑ u : Y₂, ((G.degree (Sum.inr u)).choose y₁ : ℝ) ≤
              ((y₂ : ℝ) - 1) * (m.choose y₁ : ℝ) := by
          have hcast : ∑ u : Y₂, ((G.degree (Sum.inr u)).choose y₁ : ℝ) ≤
              ((y₂ - 1 : ℕ) : ℝ) * (m.choose y₁ : ℝ) := by
            exact_mod_cast sum_choose_degree_inr_le_of_not_hasBipartiteCopy hG hfree
          rwa [Nat.cast_sub hy₂, Nat.cast_one] at hcast
        have hchoose_pos : 0 < (m.choose y₁ : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hy₁_le_m)
        have hmul_choose :
            (∑ u : Y₂, (g u) ^ y₁) * (m.choose y₁ : ℝ) ≤
              (((y₂ : ℝ) - 1) * ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁) * (m.choose y₁ : ℝ) := by
          calc
            (∑ u : Y₂, (g u) ^ y₁) * (m.choose y₁ : ℝ)
              = ∑ u : Y₂, (g u) ^ y₁ * (m.choose y₁ : ℝ) := Finset.sum_mul ..
            _ ≤ ∑ u : Y₂, ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁ *
                  ((G.degree (Sum.inr u)).choose y₁ : ℝ) :=
                Finset.sum_le_sum fun u _ ↦ hterm u
            _ = ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁ *
                  ∑ u : Y₂, ((G.degree (Sum.inr u)).choose y₁ : ℝ) :=
                (Finset.mul_sum ..).symm
            _ ≤ ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁ * (((y₂ : ℝ) - 1) * (m.choose y₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left hchoose (by positivity)
            _ = (((y₂ : ℝ) - 1) * ((m : ℝ) - (y₁ : ℝ) + 1) ^ y₁) * (m.choose y₁ : ℝ) := by ring
        exact le_of_mul_le_mul_right hmul_choose hchoose_pos
      have hmul := rpow_kst_bound hy₁ hy₂_sub hm_sub hn_pos hX_nonneg (hnXy.trans hstar)
      linarith

/-- **Asymmetric Kővári–Sós–Turán Theorem** (subgraph-free form): if a bipartite graph
`G ≤ completeBipartiteGraph Y₁ Y₂` is `(completeBipartiteGraph (Fin y₁) (Fin y₂))`-free
(`1 ≤ y₁`, `1 ≤ y₂`, `y₁ ≤ Fintype.card Y₁ + 1`), then
`#G.edgeFinset ≤ (y₂ - 1)^(1 / y₁) * (|Y₁| - y₁ + 1) * |Y₂|^(1 - 1 / y₁) + (y₁ - 1) * |Y₂|`. -/
theorem card_edgeFinset_le_kst_of_free {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {G : SimpleGraph (Y₁ ⊕ Y₂)} [DecidableRel G.Adj] {y₁ y₂ : ℕ}
    (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) (hm : y₁ ≤ Fintype.card Y₁ + 1)
    (hG : G ≤ completeBipartiteGraph Y₁ Y₂)
    (hfree : (completeBipartiteGraph (Fin y₁) (Fin y₂)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((y₂ : ℝ) - 1) ^ ((1 : ℝ) / (y₁ : ℝ)) *
        ((Fintype.card Y₁ : ℝ) - (y₁ : ℝ) + 1) *
        (Fintype.card Y₂ : ℝ) ^ (1 - (1 : ℝ) / (y₁ : ℝ)) +
      ((y₁ : ℝ) - 1) * (Fintype.card Y₂ : ℝ) :=
  card_edgeFinset_le_kst_bipartite hy₁ hy₂ hm hG fun hcopy ↦ hfree (hcopy.isContained le_rfl)

end KovariSosTuran

end Papers.arxiv_2401_11296
