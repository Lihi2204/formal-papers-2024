module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hamid Beigy, Mohammad Mahini, Salman Qadami, and
Morteza Saghafian, "Approximating Simplet Frequency Distribution for Simplicial Complexes",
arXiv:2402.16777 (v1), https://arxiv.org/abs/2402.16777v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2402_16777.Examples

/-!
# Sample Simplicial Complexes and SFD Vectors (Figure 2)

This module formalizes the two sample simplicial complexes $\mathcal{K}_1$ (on `7` vertices) and
$\mathcal{K}_2$ (on `6` vertices) of Figure 2 of Beigy, Mahini, Qadami, and
Saghafian, *Approximating Simplet Frequency Distribution for Simplicial Complexes*
(arXiv:2402.16777v1), and verifies their exact `4`-bounded simplet counts (`46` and `47`),
per-type simplet counts $|\mathcal{S}_{\mathcal{K}}(i)|$ across all `18` Figure 1 types, and
Simplet Frequency Distribution (SFD) vectors $\phi_{\mathcal{K}}(i)$, under standard Lean axioms.

## Main declarations

- **Sample complexes and expected count tables (Figure 2)**:
  - `Papers.arxiv_2402_16777.sampleComplex1`, `sampleComplex1_def`, `mem_sampleComplex1_iff`,
    `sampleComplex2`, `sampleComplex2_def`, `mem_sampleComplex2_iff`,
    `sampleComplex1ExpectedCount`, `sampleComplex1ExpectedCount_def`,
    `sampleComplex1ExpectedCount_apply`, `sampleComplex2ExpectedCount`,
    `sampleComplex2ExpectedCount_def`, `sampleComplex2ExpectedCount_apply`.
- **Exact simplet counts and SFD vectors (Figure 2)**:
  - `card_simplets_sampleComplex1_four`, `card_simplets_sampleComplex2_four`,
    `card_simpletsOfType_sampleComplex1`, `card_simpletsOfType_sampleComplex2`,
    `sfdVector_sampleComplex1`, `sfdVector_sampleComplex2`.
-/

public section

namespace Papers.arxiv_2402_16777

open scoped BigOperators
open AbstractSimplicialComplex

/-! ### 1. Computable Simplet Enumeration and Invariant Evaluation -/

section ComputableBridge

private def maxFacesAdj {n : ℕ} (M : Finset (Finset (Fin n))) (u v : Fin n) : Bool :=
  decide (u ≠ v ∧ ∃ τ ∈ M, u ∈ τ ∧ v ∈ τ)

private lemma maxFacesAdj_eq_true_iff {n : ℕ} (M : Finset (Finset (Fin n)))
    (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ) (u v : Fin n) :
    maxFacesAdj M u v = true ↔ (ofMaximalFaces M hcover).oneSkeleton.Adj u v := by
  rw [maxFacesAdj, decide_eq_true_eq, oneSkeleton_adj, mem_ofMaximalFaces_iff]
  refine ⟨fun ⟨hne, τ, hτ, hu, hv⟩ ↦ ⟨hne, ⟨by simp, τ, hτ, fun x hx ↦ ?_⟩⟩,
    fun ⟨hne, _, τ, hτ, hsub⟩ ↦ ⟨hne, τ, hτ, hsub (by simp), hsub (by simp)⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private def reachStep {n : ℕ} (M : Finset (Finset (Fin n))) (s A : Finset (Fin n)) :
    Finset (Fin n) :=
  A ∪ s.filter fun v ↦ ∃ a ∈ A, maxFacesAdj M a v = true

private lemma subset_reachStep {n : ℕ} (M : Finset (Finset (Fin n))) (s A : Finset (Fin n)) :
    A ⊆ reachStep M s A :=
  Finset.subset_union_left

private lemma reachStep_mono {n : ℕ} (M : Finset (Finset (Fin n))) (s : Finset (Fin n))
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    reachStep M s A ⊆ reachStep M s B := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvA | hvF
  · exact Finset.mem_union_left _ (hAB hvA)
  · obtain ⟨hvs, a, haA, hadj⟩ := Finset.mem_filter.mp hvF
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvs, a, hAB haA, hadj⟩)

private lemma reachStep_iterate_mono {n : ℕ} (M : Finset (Finset (Fin n)))
    (s : Finset (Fin n)) {A B : Finset (Fin n)} (hAB : A ⊆ B) (k : ℕ) :
    (reachStep M s)^[k] A ⊆ (reachStep M s)^[k] B := by
  induction k generalizing A B with
  | zero => exact hAB
  | succ k ih => exact ih (reachStep_mono M s hAB)

private lemma reachStep_iterate_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (s A : Finset (Fin n)) {k m : ℕ} (hkm : k ≤ m) :
    (reachStep M s)^[k] A ⊆ (reachStep M s)^[m] A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_reachStep M s _)

private lemma reachable_of_mem_reachStep_iterate {n : ℕ} (M : Finset (Finset (Fin n)))
    (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ) (s : Finset (Fin n)) {u : Fin n} (hu : u ∈ s)
    (k : ℕ) :
    ∀ v ∈ (reachStep M s)^[k] {u}, ∃ hv : v ∈ s,
      ((ofMaximalFaces M hcover).oneSkeleton.induce (s : Set (Fin n))).Reachable
        ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hv
    subst hv
    exact ⟨hu, .rfl⟩
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    rcases Finset.mem_union.mp hv with hvA | hvF
    · exact ih v hvA
    · obtain ⟨hvs, a, haA, hadj⟩ := Finset.mem_filter.mp hvF
      obtain ⟨has, hreach⟩ := ih a haA
      have hadjG : ((ofMaximalFaces M hcover).oneSkeleton.induce (s : Set (Fin n))).Adj
          ⟨a, has⟩ ⟨v, hvs⟩ :=
        SimpleGraph.induce_adj.mpr ((maxFacesAdj_eq_true_iff M hcover a v).mp hadj)
      exact ⟨hvs, hreach.trans hadjG.reachable⟩

private lemma mem_reachStep_iterate_of_walk {n : ℕ} (M : Finset (Finset (Fin n)))
    (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ) (s : Finset (Fin n))
    {x y : ↥(s : Set (Fin n))}
    (p : ((ofMaximalFaces M hcover).oneSkeleton.induce (s : Set (Fin n))).Walk x y) :
    y.1 ∈ (reachStep M s)^[p.length] {x.1} := by
  induction p with
  | nil => simp
  | @cons x z y hadj q ih =>
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply]
    have hz : z.1 ∈ reachStep M s {x.1} := by
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨z.2, x.1, by simp, ?_⟩)
      exact (maxFacesAdj_eq_true_iff M hcover x.1 z.1).mpr (SimpleGraph.induce_adj.mp hadj)
    exact reachStep_iterate_mono M s (Finset.singleton_subset_iff.mpr hz) q.length ih

private def isSimplet4 {n : ℕ} (M : Finset (Finset (Fin n))) (s : Finset (Fin n)) : Bool :=
  decide (2 ≤ s.card ∧ s.card ≤ 4 ∧ ∃ u ∈ s, s ⊆ (reachStep M s)^[3] {u})

private lemma mem_simplets_ofMaximalFaces_four_iff {n : ℕ} (M : Finset (Finset (Fin n)))
    (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ) (s : Finset (Fin n)) :
    s ∈ simplets (ofMaximalFaces M hcover) 4 ↔ isSimplet4 M s = true := by
  rw [mem_simplets_iff_mem_connectedSets, SimpleGraph.mem_connectedSets_iff_isConnectedSet,
    isSimplet4, decide_eq_true_eq]
  refine ⟨fun ⟨hconn, h2, h4⟩ ↦ ⟨h2, h4, ?_⟩, fun ⟨h2, h4, u, hu, hsub⟩ ↦ ⟨?_, h2, h4⟩⟩
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    obtain ⟨p⟩ := (SimpleGraph.isConnectedSet_iff.mp hconn) ⟨u, hu⟩ ⟨v, hv⟩
    have hlen : p.bypass.length ≤ 3 := by
      have hlt := p.bypass_isPath.length_lt
      have hcard_s : Fintype.card ↥(s : Set (Fin n)) = s.card := by simp
      rw [hcard_s] at hlt
      omega
    exact reachStep_iterate_le M s {u} hlen
      (mem_reachStep_iterate_of_walk M hcover s p.bypass)
  · rw [SimpleGraph.isConnectedSet_iff, SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨u, hu⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨_, hreach⟩ := reachable_of_mem_reachStep_iterate M hcover s hu 3 v (hsub hv)
    exact hreach

private def subcomplexInvariant {n : ℕ} (M : Finset (Finset (Fin n)))
    (s : Finset (Fin n)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (s.card,
    ((s.powersetCard 2).filter fun τ ↦ ∃ m ∈ M, τ ⊆ m).card,
    s.sup (fun u ↦
      (s.filter fun v ↦ u ≠ v ∧ ∃ m ∈ M, ({u, v} : Finset (Fin n)) ⊆ m).card),
    ((s.powersetCard 3).filter fun τ ↦ ∃ m ∈ M, τ ⊆ m).card,
    ((s.powersetCard 4).filter fun τ ↦ ∃ m ∈ M, τ ⊆ m).card)

private lemma card_faces_inducedComplex_ofMaximalFaces {n : ℕ}
    (M : Finset (Finset (Fin n))) (s : Finset (Fin n)) (k : ℕ) (hk : 0 < k) :
    (Finset.univ.filter fun σ : Finset ↥(s : Set (Fin n)) ↦
      (σ.Nonempty ∧ ∃ m ∈ M, σ.image Subtype.val ⊆ m) ∧ σ.card = k).card =
    ((s.powersetCard k).filter fun τ ↦ ∃ m ∈ M, τ ⊆ m).card := by
  refine Finset.card_bij (fun σ _ ↦ σ.map (Function.Embedding.subtype (· ∈ s))) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have himg : σ.image Subtype.val = σ.map (Function.Embedding.subtype (· ∈ s)) := by
      ext x; simp
    rw [himg] at hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hσ.1.2⟩
    · intro x hx
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hx
      exact hy
    · rw [Finset.card_map, hσ.2]
  · intro σ₁ _ σ₂ _ hmap
    exact Finset.map_injective _ hmap
  · intro τ hτ
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hτ
    refine ⟨τ.subtype (· ∈ s), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard : (τ.subtype (· ∈ s)).card = k := by
        rw [Finset.card_subtype, Finset.filter_eq_self.mpr hτ.1.1, hτ.1.2]
      refine ⟨⟨Finset.card_pos.mp (hcard ▸ hk), ?_⟩, hcard⟩
      obtain ⟨m, hmM, hτm⟩ := hτ.2
      refine ⟨m, hmM, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hτm (Finset.mem_subtype.mp hy)
    · rw [Finset.subtype_map, Finset.filter_eq_self.mpr hτ.1.1]

private lemma maxDeg_inducedComplex_ofMaximalFaces {n : ℕ}
    (M : Finset (Finset (Fin n))) (s : Finset (Fin n)) :
    Finset.univ.sup (fun u : ↥(s : Set (Fin n)) ↦
      (Finset.univ.filter fun v : ↥(s : Set (Fin n)) ↦
        u ≠ v ∧ ({u, v} : Finset ↥(s : Set (Fin n))).Nonempty ∧
        ∃ m ∈ M, ({u, v} : Finset ↥(s : Set (Fin n))).image Subtype.val ⊆ m).card) =
    s.sup (fun u ↦
      (s.filter fun v ↦ u ≠ v ∧ ∃ m ∈ M, ({u, v} : Finset (Fin n)) ⊆ m).card) := by
  let g : Fin n → ℕ := fun u ↦
    (s.filter fun v ↦ u ≠ v ∧ ∃ m ∈ M, ({u, v} : Finset (Fin n)) ⊆ m).card
  have hdeg : ∀ u : ↥(s : Set (Fin n)),
      (Finset.univ.filter fun v : ↥(s : Set (Fin n)) ↦
        u ≠ v ∧ ({u, v} : Finset ↥(s : Set (Fin n))).Nonempty ∧
        ∃ m ∈ M, ({u, v} : Finset ↥(s : Set (Fin n))).image Subtype.val ⊆ m).card = g u.1 := by
    intro u
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have himg : ({u, v} : Finset ↥(s : Set (Fin n))).image Subtype.val = {u.1, v.1} := by
        ext x; simp
      rw [himg] at hv
      exact Finset.mem_filter.mpr ⟨v.2, Subtype.coe_ne_coe.mpr hv.1, hv.2.2⟩
    · intro v₁ _ v₂ _ h
      exact Subtype.ext h
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have himg : ({u, ⟨v, hv.1⟩} : Finset ↥(s : Set (Fin n))).image Subtype.val =
          {u.1, v} := by
        ext x; simp
      rw [himg]
      exact ⟨Subtype.coe_ne_coe.mp hv.2.1, Finset.insert_nonempty _ _, hv.2.2⟩
  change Finset.univ.sup _ = s.sup g
  simp_rw [hdeg]
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun u _ ↦ Finset.le_sup (f := g) u.2
  · refine Finset.sup_le fun u hu ↦ ?_
    apply Finset.le_sup (f := fun x : ↥(s : Set (Fin n)) ↦ g x.1) (b := ⟨u, hu⟩)
    exact Finset.mem_univ _

private lemma complexInvariant_inducedComplex_ofMaximalFaces {n : ℕ}
    (M : Finset (Finset (Fin n))) (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ)
    (s : Finset (Fin n)) :
    complexInvariant (inducedComplex (ofMaximalFaces M hcover) s) =
      subcomplexInvariant M s := by
  rw [complexInvariant_of_decidable _
    (fun σ : Finset ↥(s : Set (Fin n)) ↦ σ.Nonempty ∧ ∃ m ∈ M, σ.image Subtype.val ⊆ m)
    (fun σ ↦ by rw [mem_inducedComplex_iff, mem_ofMaximalFaces_iff, Finset.image_nonempty]; rfl)]
  have hcard : Fintype.card ↥(s : Set (Fin n)) = s.card := by simp
  rw [hcard,
    card_faces_inducedComplex_ofMaximalFaces M s 2 (by decide),
    maxDeg_inducedComplex_ofMaximalFaces M s,
    card_faces_inducedComplex_ofMaximalFaces M s 3 (by decide),
    card_faces_inducedComplex_ofMaximalFaces M s 4 (by decide)]
  rfl

private lemma card_simplets_ofMaximalFaces_four {n : ℕ} (M : Finset (Finset (Fin n)))
    (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ) :
    (simplets (ofMaximalFaces M hcover) 4).card =
      (Finset.univ.filter fun s : Finset (Fin n) ↦ isSimplet4 M s = true).card := by
  congr 1; ext s
  rw [Finset.mem_filter, mem_simplets_ofMaximalFaces_four_iff]
  simp

private def fig1InvariantTable : Fin 18 → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(2, 1, 1, 0, 0), (3, 2, 2, 0, 0), (3, 3, 2, 0, 0), (3, 3, 2, 1, 0),
    (4, 3, 2, 0, 0), (4, 4, 3, 0, 0), (4, 4, 3, 1, 0), (4, 5, 3, 0, 0),
    (4, 5, 3, 1, 0), (4, 5, 3, 2, 0), (4, 3, 3, 0, 0), (4, 4, 2, 0, 0),
    (4, 6, 3, 0, 0), (4, 6, 3, 1, 0), (4, 6, 3, 2, 0), (4, 6, 3, 3, 0),
    (4, 6, 3, 4, 0), (4, 6, 3, 4, 1)]

private def countSimpletsOfType {n : ℕ} (M : Finset (Finset (Fin n))) (i : Fin 18) : ℕ :=
  ((Finset.univ.filter fun s : Finset (Fin n) ↦ isSimplet4 M s = true).filter
    fun s ↦ subcomplexInvariant M s = fig1InvariantTable i).card

private lemma card_simpletsOfType_ofMaximalFaces {n : ℕ} (M : Finset (Finset (Fin n)))
    (hcover : ∀ w : Fin n, ∃ τ ∈ M, w ∈ τ) (i : Fin 18) :
    (simpletsOfType (ofMaximalFaces M hcover) (figure1SimpletType i)).card =
      countSimpletsOfType M i := by
  let K := ofMaximalFaces M hcover
  refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
  · intro s hs
    rw [mem_simpletsOfType_iff, simpletTypeOf_eq_figure1SimpletType_iff,
      complexInvariant_inducedComplex_ofMaximalFaces, fig1ExpectedInvariant_def] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_simplets_ofMaximalFaces_four_iff M hcover s.val).mp s.property⟩,
      hs⟩
  · intro s₁ _ s₂ _ h
    exact Simplet.val_injective h
  · intro σ hσ
    rw [Finset.mem_filter, Finset.mem_filter] at hσ
    have hmem : σ ∈ simplets K 4 :=
      (mem_simplets_ofMaximalFaces_four_iff M hcover σ).mpr hσ.1.2
    refine ⟨⟨σ, hmem⟩, ?_, rfl⟩
    rw [mem_simpletsOfType_iff, simpletTypeOf_eq_figure1SimpletType_iff,
      complexInvariant_inducedComplex_ofMaximalFaces, fig1ExpectedInvariant_def]
    exact hσ.2

end ComputableBridge

/-! ### 2. Figure 2 Sample Complexes $\mathcal{K}_1$ and $\mathcal{K}_2$ -/

section SampleComplexes

private def sampleComplex1MaxFaces : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {2, 6}, {3, 5}, {4, 5}}

private lemma sampleComplex1MaxFaces_cover :
    ∀ v : Fin 7, ∃ τ ∈ sampleComplex1MaxFaces, v ∈ τ := by
  decide

/-- First sample simplicial complex $\mathcal{K}_1$ on `7` vertices from Figure 2, generated by
maximal faces `{0,1,2}`, `{1,2,3}`, `{2,3,4}`, `{2,6}`, `{3,5}`, and `{4,5}`. -/
def sampleComplex1 : AbstractSimplicialComplex (Fin 7) :=
  ofMaximalFaces sampleComplex1MaxFaces sampleComplex1MaxFaces_cover

/-- Definitional expansion of `sampleComplex1`. -/
theorem sampleComplex1_def :
    sampleComplex1.faces =
      {σ : Finset (Fin 7) | σ.Nonempty ∧
        ∃ τ ∈ ({{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {2, 6}, {3, 5}, {4, 5}} :
          Finset (Finset (Fin 7))), σ ⊆ τ} :=
  ofMaximalFaces_def sampleComplex1MaxFaces sampleComplex1MaxFaces_cover

/-- Membership characterization for `sampleComplex1`. -/
@[simp, grind =] theorem mem_sampleComplex1_iff {σ : Finset (Fin 7)} :
    σ ∈ sampleComplex1 ↔ σ.Nonempty ∧
      ∃ τ ∈ ({{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {2, 6}, {3, 5}, {4, 5}} :
        Finset (Finset (Fin 7))), σ ⊆ τ :=
  mem_ofMaximalFaces_iff

private def sampleComplex2MaxFaces : Finset (Finset (Fin 6)) :=
  {{0, 3, 5}, {1, 3, 4}, {2, 4, 5}, {0, 1}, {0, 2}, {1, 2}}

private lemma sampleComplex2MaxFaces_cover :
    ∀ v : Fin 6, ∃ τ ∈ sampleComplex2MaxFaces, v ∈ τ := by
  decide

/-- Second sample simplicial complex $\mathcal{K}_2$ on `6` vertices from Figure 2, generated by
maximal faces `{0,3,5}`, `{1,3,4}`, `{2,4,5}`, `{0,1}`, `{0,2}`, and `{1,2}`. -/
def sampleComplex2 : AbstractSimplicialComplex (Fin 6) :=
  ofMaximalFaces sampleComplex2MaxFaces sampleComplex2MaxFaces_cover

/-- Definitional expansion of `sampleComplex2`. -/
theorem sampleComplex2_def :
    sampleComplex2.faces =
      {σ : Finset (Fin 6) | σ.Nonempty ∧
        ∃ τ ∈ ({{0, 3, 5}, {1, 3, 4}, {2, 4, 5}, {0, 1}, {0, 2}, {1, 2}} :
          Finset (Finset (Fin 6))), σ ⊆ τ} :=
  ofMaximalFaces_def sampleComplex2MaxFaces sampleComplex2MaxFaces_cover

/-- Membership characterization for `sampleComplex2`. -/
@[simp, grind =] theorem mem_sampleComplex2_iff {σ : Finset (Fin 6)} :
    σ ∈ sampleComplex2 ↔ σ.Nonempty ∧
      ∃ τ ∈ ({{0, 3, 5}, {1, 3, 4}, {2, 4, 5}, {0, 1}, {0, 2}, {1, 2}} :
        Finset (Finset (Fin 6))), σ ⊆ τ :=
  mem_ofMaximalFaces_iff

/-- Expected simplet counts by Figure 1 type (`0` = type 1 through `17` = type 18) for
`sampleComplex1` ($\mathcal{K}_1$, Figure 2), summing to `46`. -/
def sampleComplex1ExpectedCount : Fin 18 → ℕ :=
  ![10, 12, 1, 3, 7, 1, 6, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional expansion of `sampleComplex1ExpectedCount`. -/
theorem sampleComplex1ExpectedCount_def :
    sampleComplex1ExpectedCount =
      ![10, 12, 1, 3, 7, 1, 6, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0] := by rfl

/-- Pointwise evaluation of `sampleComplex1ExpectedCount`. -/
@[simp, grind =] theorem sampleComplex1ExpectedCount_apply (i : Fin 18) :
    sampleComplex1ExpectedCount i =
      ![10, 12, 1, 3, 7, 1, 6, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0] i := by rfl

/-- Expected simplet counts by Figure 1 type (`0` = type 1 through `17` = type 18) for
`sampleComplex2` ($\mathcal{K}_2$, Figure 2), summing to `47`. -/
def sampleComplex2ExpectedCount : Fin 18 → ℕ :=
  ![12, 12, 5, 3, 0, 0, 0, 3, 9, 0, 0, 3, 0, 0, 0, 0, 0, 0]

/-- Definitional expansion of `sampleComplex2ExpectedCount`. -/
theorem sampleComplex2ExpectedCount_def :
    sampleComplex2ExpectedCount =
      ![12, 12, 5, 3, 0, 0, 0, 3, 9, 0, 0, 3, 0, 0, 0, 0, 0, 0] := by rfl

/-- Pointwise evaluation of `sampleComplex2ExpectedCount`. -/
@[simp, grind =] theorem sampleComplex2ExpectedCount_apply (i : Fin 18) :
    sampleComplex2ExpectedCount i =
      ![12, 12, 5, 3, 0, 0, 0, 3, 9, 0, 0, 3, 0, 0, 0, 0, 0, 0] i := by rfl

/-- Total number of simplets on at most `4` vertices in `sampleComplex1` ($\mathcal{K}_1$) is
`46` (Figure 2). -/
theorem card_simplets_sampleComplex1_four : (simplets sampleComplex1 4).card = 46 := by
  rw [sampleComplex1, card_simplets_ofMaximalFaces_four]
  decide

/-- Total number of simplets on at most `4` vertices in `sampleComplex2` ($\mathcal{K}_2$) is
`47` (Figure 2). -/
theorem card_simplets_sampleComplex2_four : (simplets sampleComplex2 4).card = 47 := by
  rw [sampleComplex2, card_simplets_ofMaximalFaces_four]
  decide

private lemma countSimpletsOfType_sampleComplex1_eq (i : Fin 18) :
    countSimpletsOfType sampleComplex1MaxFaces i =
      ![10, 12, 1, 3, 7, 1, 6, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0] i := by
  revert i
  decide

private lemma countSimpletsOfType_sampleComplex2_eq (i : Fin 18) :
    countSimpletsOfType sampleComplex2MaxFaces i =
      ![12, 12, 5, 3, 0, 0, 0, 3, 9, 0, 0, 3, 0, 0, 0, 0, 0, 0] i := by
  revert i
  decide

/-- Exact simplet counts $|\mathcal{S}_{\mathcal{K}_1}(i)|$ for `sampleComplex1` across all `18`
Figure 1 types (Figure 2, ). -/
theorem card_simpletsOfType_sampleComplex1 (i : Fin 18) :
    (simpletsOfType sampleComplex1 (figure1SimpletType i)).card =
      sampleComplex1ExpectedCount i := by
  rw [sampleComplex1, card_simpletsOfType_ofMaximalFaces,
    countSimpletsOfType_sampleComplex1_eq, sampleComplex1ExpectedCount_def]

/-- Exact simplet counts $|\mathcal{S}_{\mathcal{K}_2}(i)|$ for `sampleComplex2` across all `18`
Figure 1 types (Figure 2, ). -/
theorem card_simpletsOfType_sampleComplex2 (i : Fin 18) :
    (simpletsOfType sampleComplex2 (figure1SimpletType i)).card =
      sampleComplex2ExpectedCount i := by
  rw [sampleComplex2, card_simpletsOfType_ofMaximalFaces,
    countSimpletsOfType_sampleComplex2_eq, sampleComplex2ExpectedCount_def]

/-- Exact Simplet Frequency Distribution (SFD) vector $\phi_{\mathcal{K}_1}(i)$ for
`sampleComplex1` across all `18` Figure 1 types (Figure 2, ). -/
theorem sfdVector_sampleComplex1 (i : Fin 18) :
    sfdVector sampleComplex1 (figure1SimpletType i) =
      (sampleComplex1ExpectedCount i : ℝ) / 46 := by
  rw [sfdVector_eq_div_card_simplets, card_simpletsOfType_sampleComplex1,
    card_simplets_sampleComplex1_four]
  norm_num

/-- Exact Simplet Frequency Distribution (SFD) vector $\phi_{\mathcal{K}_2}(i)$ for
`sampleComplex2` across all `18` Figure 1 types (Figure 2, ). -/
theorem sfdVector_sampleComplex2 (i : Fin 18) :
    sfdVector sampleComplex2 (figure1SimpletType i) =
      (sampleComplex2ExpectedCount i : ℝ) / 47 := by
  rw [sfdVector_eq_div_card_simplets, card_simpletsOfType_sampleComplex2,
    card_simplets_sampleComplex2_four]
  norm_num

end SampleComplexes

end Papers.arxiv_2402_16777
