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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2401_11296.BipartiteDefs

import Mathlib.Tactic.Positivity
import Papers.arxiv_2401_11296.HedgehogProperties
import Papers.arxiv_2401_11296.MainTheorem

/-!
# Extremal Corollaries: Sudakov–Tomon and Janzer–Pohoata Theorems

This module derives Theorems 2 and 3 of *"Induced Turán problem in bipartite graphs"* by Maria
Axenovich and Jakob Zimmermann (`arXiv:2401.11296`, Section 1, lines 128--137; proofs in Section 3,
lines 495--513) from the main bipartite induced Turán dichotomy (`MainTheorem.lean`) and the
structural embedding lemmas for augmented hedgehogs (`HedgehogProperties.lean`):

1. **Sudakov–Tomon Theorem**:
   * `extremalNumber_isLittleO_of_bipartite_degree_le`: for `2 ≤ d` and any finite `K_{d, d}`-free
     bipartite graph `H ≤ completeBipartiteGraph V' U'` in which every vertex of `U'` has degree at
     most `d`, `ex(n, H) = o(n ^ (2 - 1 / d))`.
   * `extremalNumber_isLittleO_of_isBipartiteWith_degree_le`: general `SimpleGraph W` formulation
     for any finite `K_{d, d}`-free graph `H` admitting a bipartition `H.IsBipartiteWith A B` with
     degrees at most `d` on `B`.
2. **Janzer–Pohoata Theorem**:
   * `exists_card_edgeFinset_lt_of_bipartiteVCDim_le`: quantitative `ε`–`m₀` upper bound for
     balanced `K_{t, t}`-free bipartite graphs of bounded VC-dimension with respect to either side.
   * `card_edgeFinset_isLittleO_of_bipartiteVCDim_le_half` and
     `card_edgeFinset_isLittleO_of_bipartiteVCDim_le`: asymptotic `o(n ^ (2 - 1 / d))` edge bounds
     for families of `K_{t, t}`-free bipartite graphs with partite sets of sizes `n / 2` (or `n`)
     each and VC-dimension at most `d` (`3 ≤ d`) with respect to one of their sides.
3. **Intended-domain non-vacuity witnesses**:
   * `extremalNumber_hedgehogGraph_three_two_one_isLittleO`: instantiation of Sudakov–Tomon on the
     6-cycle `H(3, 2, 1)`.
   * `exists_bipartite_family_vcdim_le_three_isLittleO`: instantiation of Janzer–Pohoata on
     non-edgeless balanced matching graphs of size `n / 2`.

## Main declarations

* `extremalNumber_isLittleO_of_bipartite_degree_le`
* `extremalNumber_isLittleO_of_isBipartiteWith_degree_le`
* `exists_card_edgeFinset_lt_of_bipartiteVCDim_le`
* `card_edgeFinset_isLittleO_of_bipartiteVCDim_le_half`
* `card_edgeFinset_isLittleO_of_bipartiteVCDim_le`
* `extremalNumber_hedgehogGraph_three_two_one_isLittleO`
* `exists_bipartite_family_vcdim_le_three_isLittleO`

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 1 and Section 3:
* Sudakov–Tomon Theorem (, lines 128--131, proof lines 495--503):
  `extremalNumber_isLittleO_of_bipartite_degree_le`,
  `extremalNumber_isLittleO_of_isBipartiteWith_degree_le`.
* Janzer–Pohoata Theorem (, lines 135--137, proof lines 506--513):
  `exists_card_edgeFinset_lt_of_bipartiteVCDim_le`,
  `card_edgeFinset_isLittleO_of_bipartiteVCDim_le_half`,
  `card_edgeFinset_isLittleO_of_bipartiteVCDim_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Asymptotics

namespace Papers.arxiv_2401_11296

/-! ### 1. Max-cut bipartite padding and Sudakov–Tomon theorem -/

section SudakovTomon

/-- Balanced bipartite graph on `Fin n ⊕ Fin n` representing the cut `(S, Sᶜ)` of
`G : SimpleGraph (Fin n)` with isolated padding vertices outside `S` on the left and inside `S` on
the right. -/
private def paddedCutGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl i, .inr j | .inr j, .inl i => i ∈ S ∧ j ∉ S ∧ G.Adj i j
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by cases x <;> cases y <;> simp
  loopless.irrefl x := by cases x <;> simp

private instance instDecidableRelPaddedCutGraphAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    DecidableRel (paddedCutGraph G S).Adj := fun x y ↦ match x, y with
  | .inl i, .inr j | .inr j, .inl i => inferInstanceAs (Decidable (i ∈ S ∧ j ∉ S ∧ G.Adj i j))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

@[simp]
private lemma paddedCutGraph_adj_inl_inr {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (i j : Fin n) :
    (paddedCutGraph G S).Adj (Sum.inl i) (Sum.inr j) ↔ i ∈ S ∧ j ∉ S ∧ G.Adj i j := Iff.rfl

@[simp]
private lemma paddedCutGraph_adj_inr_inl {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (j i : Fin n) :
    (paddedCutGraph G S).Adj (Sum.inr j) (Sum.inl i) ↔ i ∈ S ∧ j ∉ S ∧ G.Adj i j := Iff.rfl

@[simp]
private lemma paddedCutGraph_adj_inl_inl {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (i j : Fin n) : ¬ (paddedCutGraph G S).Adj (Sum.inl i) (Sum.inl j) := not_false

@[simp]
private lemma paddedCutGraph_adj_inr_inr {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (i j : Fin n) : ¬ (paddedCutGraph G S).Adj (Sum.inr i) (Sum.inr j) := not_false

private lemma paddedCutGraph_le_completeBipartiteGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    paddedCutGraph G S ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro x y h; cases x <;> cases y <;> simp_all

/-- Every subgraph copy in `paddedCutGraph G S` of a graph `K` with no isolated vertices projects
via `Sum.elim id id` to a subgraph copy of `K` in `G`. -/
private lemma isContained_of_paddedCutGraph {n : ℕ} {W : Type*} {K : SimpleGraph W}
    {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hno_iso : ∀ w : W, ∃ w' : W, K.Adj w w')
    (hcopy : K ⊑ paddedCutGraph G S) : K ⊑ G := by
  obtain ⟨f⟩ := hcopy
  let π : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  have hmem : ∀ w : W,
      (∀ i, f w = Sum.inl i → i ∈ S) ∧ (∀ j, f w = Sum.inr j → j ∉ S) := fun w ↦ by
    obtain ⟨w', hadj⟩ := hno_iso w
    have hadj' : (paddedCutGraph G S).Adj (f w) (f w') := f.toHom.map_adj hadj
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hi] at hadj'
      rcases h' : f w' with i' | j'
      · rw [h'] at hadj'; exact False.elim (paddedCutGraph_adj_inl_inl _ _ hadj')
      · rw [h'] at hadj'; exact (paddedCutGraph_adj_inl_inr _ _ |>.mp hadj').1
    · rw [hj] at hadj'
      rcases h' : f w' with i' | j'
      · rw [h'] at hadj'; exact (paddedCutGraph_adj_inr_inl _ _ |>.mp hadj').2.1
      · rw [h'] at hadj'; exact False.elim (paddedCutGraph_adj_inr_inr _ _ hadj')
  have hinj : Function.Injective (π ∘ f) := fun w₁ w₂ heq ↦ by
    dsimp [π] at heq
    rcases h₁ : f w₁ with i₁ | j₁ <;> rcases h₂ : f w₂ with i₂ | j₂
    · rw [h₁, h₂] at heq; exact f.injective (h₁.trans (congrArg Sum.inl heq |>.trans h₂.symm))
    · rw [h₁, h₂] at heq; dsimp at heq
      exact False.elim ((hmem w₂).2 j₂ h₂ (heq ▸ (hmem w₁).1 i₁ h₁))
    · rw [h₁, h₂] at heq; dsimp at heq
      exact False.elim ((hmem w₁).2 j₁ h₁ (heq.symm ▸ (hmem w₂).1 i₂ h₂))
    · rw [h₁, h₂] at heq; exact f.injective (h₁.trans (congrArg Sum.inr heq |>.trans h₂.symm))
  refine isContained_iff_exists_le_comap.mpr ⟨⟨π ∘ f, hinj⟩, fun w₁ w₂ hadj ↦ ?_⟩
  have hadj' : (paddedCutGraph G S).Adj (f w₁) (f w₂) := f.toHom.map_adj hadj
  rcases h₁ : f w₁ with i₁ | j₁ <;> rcases h₂ : f w₂ with i₂ | j₂
  · rw [h₁, h₂] at hadj'; exact False.elim (paddedCutGraph_adj_inl_inl _ _ hadj')
  · rw [h₁, h₂, paddedCutGraph_adj_inl_inr] at hadj'; simpa [π, h₁, h₂] using hadj'.2.2
  · rw [h₁, h₂, paddedCutGraph_adj_inr_inl] at hadj'; simpa [π, h₁, h₂] using hadj'.2.2.symm
  · rw [h₁, h₂] at hadj'; exact False.elim (paddedCutGraph_adj_inr_inr _ _ hadj')

private lemma card_edgeFinset_between_eq_paddedCutGraph {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    #(G.between (S : Set (Fin n)) ((S : Set (Fin n))ᶜ)).edgeFinset =
      #(paddedCutGraph G S).edgeFinset := by
  let B := G.between (S : Set (Fin n)) ((S : Set (Fin n))ᶜ)
  let P := paddedCutGraph G S
  have hdeg : ∀ v : Fin n, P.degree (Sum.inl v) + P.degree (Sum.inr v) = B.degree v := fun v ↦ by
    rw [← P.card_neighborFinset_eq_degree, ← P.card_neighborFinset_eq_degree,
      ← B.card_neighborFinset_eq_degree]
    by_cases hv : v ∈ S
    · have hinl : P.neighborFinset (Sum.inl v) =
          (B.neighborFinset v).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (i | j) <;> simp [P, B, between_adj, hv, and_comm]
      have hinr : P.neighborFinset (Sum.inr v) = ∅ := by
        ext (i | j) <;> simp [P, hv]
      rw [hinl, hinr, Finset.card_map, Finset.card_empty, add_zero]
    · have hinl : P.neighborFinset (Sum.inl v) = ∅ := by
        ext (i | j) <;> simp [P, hv]
      have hinr : P.neighborFinset (Sum.inr v) =
          (B.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (i | j) <;> simp [P, B, between_adj, hv, adj_comm, and_comm]
      rw [hinl, hinr, Finset.card_empty, Finset.card_map, zero_add]
  have hsumP := P.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hsumP
  have hsumB := B.sum_degrees_eq_twice_card_edges
  have heq : ∑ v : Fin n, (P.degree (Sum.inl v) + P.degree (Sum.inr v)) =
      ∑ v : Fin n, B.degree v := Finset.sum_congr rfl fun v _ ↦ hdeg v
  change #B.edgeFinset = #P.edgeFinset
  omega

private lemma card_edgeFinset_between_insert_local {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {T : Finset (Fin n)} {v : Fin n} (hv : v ∉ T) :
    #(G.between ((insert v T : Finset (Fin n)) : Set (Fin n))
        (((insert v T : Finset (Fin n)) : Set (Fin n))ᶜ)).edgeFinset +
        (G.between (T : Set (Fin n)) ((T : Set (Fin n))ᶜ)).degree v =
      #(G.between (T : Set (Fin n)) ((T : Set (Fin n))ᶜ)).edgeFinset +
        (G.between ((insert v T : Finset (Fin n)) : Set (Fin n))
          (((insert v T : Finset (Fin n)) : Set (Fin n))ᶜ)).degree v ∧
      (G.between (T : Set (Fin n)) ((T : Set (Fin n))ᶜ)).degree v +
        (G.between ((insert v T : Finset (Fin n)) : Set (Fin n))
          (((insert v T : Finset (Fin n)) : Set (Fin n))ᶜ)).degree v = G.degree v := by
  let B₀ := G.between (T : Set (Fin n)) ((T : Set (Fin n))ᶜ)
  let B₁ := G.between ((insert v T : Finset (Fin n)) : Set (Fin n))
    (((insert v T : Finset (Fin n)) : Set (Fin n))ᶜ)
  have hN₀ : B₀.neighborFinset v = (G.neighborFinset v).filter (· ∈ T) := by
    ext u; simp [B₀, between_adj, hv]
  have hN₁ : B₁.neighborFinset v = (G.neighborFinset v).filter (· ∉ T) := by
    ext u
    by_cases huv : u = v
    · subst huv; simp [B₁]
    · simp [B₁, between_adj, huv]
  have hdeg_sum : B₀.degree v + B₁.degree v = G.degree v := by
    rw [← B₀.card_neighborFinset_eq_degree, ← B₁.card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree, hN₀, hN₁, Finset.card_filter_add_card_filter_not]
  refine ⟨?_, hdeg_sum⟩
  have hsplit : ∀ H : SimpleGraph (Fin n), [DecidableRel H.Adj] →
      #H.edgeFinset = #(H.edgeFinset.filter (v ∉ ·)) + H.degree v := fun H _ ↦ by
    rw [← H.card_incidenceFinset_eq_degree v, incidenceFinset_eq_filter]
    have hpart := Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := (v ∈ ·))
    linarith
  have hother : B₀.edgeFinset.filter (v ∉ ·) = B₁.edgeFinset.filter (v ∉ ·) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or]
    refine ⟨fun ⟨h, hvx, hvy⟩ ↦ ⟨?_, hvx, hvy⟩, fun ⟨h, hvx, hvy⟩ ↦ ⟨?_, hvx, hvy⟩⟩
    · simpa [B₀, B₁, between_adj, Ne.symm hvx, Ne.symm hvy] using h
    · simpa [B₀, B₁, between_adj, Ne.symm hvx, Ne.symm hvy] using h
  change #B₁.edgeFinset + B₀.degree v = #B₀.edgeFinset + B₁.degree v
  rw [hsplit B₁, hsplit B₀, hother]; omega

private lemma exists_cut_half_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ S : Finset (Fin n), #G.edgeFinset ≤ 2 * #(paddedCutGraph G S).edgeFinset := by
  let cut : Finset (Fin n) → SimpleGraph (Fin n) := fun T ↦
    G.between (T : Set (Fin n)) ((T : Set (Fin n))ᶜ)
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun T ↦ #(cut T).edgeFinset) Finset.univ_nonempty
  refine ⟨S, ?_⟩
  rw [← card_edgeFinset_between_eq_paddedCutGraph G S]
  change #G.edgeFinset ≤ 2 * #(cut S).edgeFinset
  have hdeg : ∀ v : Fin n, G.degree v ≤ 2 * (cut S).degree v := fun v ↦ by
    by_cases hv : v ∈ S
    · have hv_er : v ∉ S.erase v := Finset.notMem_erase v S
      have hins : insert v (S.erase v) = S := Finset.insert_erase hv
      obtain ⟨heq, hsum⟩ := card_edgeFinset_between_insert_local G hv_er
      rw [hins] at heq hsum
      have hmax : #(cut (S.erase v)).edgeFinset ≤ #(cut S).edgeFinset :=
        hSmax (S.erase v) (Finset.mem_univ _)
      change #(cut S).edgeFinset + (cut (S.erase v)).degree v =
        #(cut (S.erase v)).edgeFinset + (cut S).degree v at heq
      change (cut (S.erase v)).degree v + (cut S).degree v = G.degree v at hsum
      omega
    · obtain ⟨heq, hsum⟩ := card_edgeFinset_between_insert_local G hv
      have hmax : #(cut (insert v S)).edgeFinset ≤ #(cut S).edgeFinset :=
        hSmax (insert v S) (Finset.mem_univ _)
      change #(cut (insert v S)).edgeFinset + (cut S).degree v =
        #(cut S).edgeFinset + (cut (insert v S)).degree v at heq
      change (cut S).degree v + (cut (insert v S)).degree v = G.degree v at hsum
      omega
  have hsumG := G.sum_degrees_eq_twice_card_edges
  have hsumS := (cut S).sum_degrees_eq_twice_card_edges
  have hle_sum : ∑ v : Fin n, G.degree v ≤ ∑ v : Fin n, 2 * (cut S).degree v :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  rw [← Finset.mul_sum, hsumG, hsumS] at hle_sum
  omega

private lemma exists_adj_augmentedHedgehogGraph_zero {k d : ℕ} (hd : 2 ≤ d) (hdk : d ≤ k)
    (x : Fin k ⊕ (({E : Finset (Fin k) // #E = d} × Fin (d - 0 - 1)) ⊕ Fin 0)) :
    ∃ y, (augmentedHedgehogGraph k d 0).Adj x y := by
  rcases x with v | u
  · have herase_card : #((Finset.univ : Finset (Fin k)).erase v) = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin k)).erase v) (n := d - 1) (by omega)
    have hvJ : v ∉ J := fun h ↦ (Finset.mem_erase.mp (hJsub h)).1 rfl
    have hEcard : #(insert v J) = d := by
      rw [Finset.card_insert_of_notMem hvJ, hJcard]; omega
    let p : {E : Finset (Fin k) // #E = d} × Fin (d - 0 - 1) :=
      (⟨insert v J, hEcard⟩, ⟨0, by omega⟩)
    exact ⟨Sum.inr (Sum.inl p), Finset.mem_insert_self v J⟩
  · obtain ⟨v, hv⟩ := exists_adj_inl_augmentedHedgehogGraph (by omega) hdk u
    exact ⟨Sum.inl v, hv.symm⟩

/-- **Theorem 2 (Sudakov–Tomon, bipartite sum carrier)**: let `2 ≤ d` and let
`H ≤ completeBipartiteGraph V' U'` be a finite `K_{d, d}`-free bipartite graph in which every
vertex of `U'` has degree at most `d`. Then `ex(n, H) = o(n ^ (2 - 1 / d))` as `n → ∞`. -/
theorem extremalNumber_isLittleO_of_bipartite_degree_le {V' U' : Type*}
    [Fintype V'] [Fintype U'] {H : SimpleGraph (V' ⊕ U')} [DecidableRel H.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hH : H ≤ completeBipartiteGraph V' U')
    (hfree : (completeBipartiteGraph (Fin d) (Fin d)).Free H)
    (hdeg : ∀ u : U', H.degree (Sum.inr u) ≤ d) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ))) := by
  have hno_copy : ¬ HasBipartiteCopy H (completeBipartiteGraph (Fin d) (Fin (d - 0))) :=
    fun hcopy ↦ hfree (hcopy.isContained le_rfl)
  obtain ⟨k₀, hk₀, hk₀_emb⟩ :=
    exists_hedgehog_and_augmentedHedgehog_inducedCopy_of_degree_le (r := 0) (by omega)
      hH hdeg hno_copy
  have hH_W : H ⊑ augmentedHedgehogGraph k₀ d 0 :=
    (hk₀_emb k₀ le_rfl).2.2.2.isIndContained.isContained
  let t : ℕ := max 1 (max (Fintype.card V') (Fintype.card U'))
  have ht1 : 1 ≤ t := le_max_left _ _
  have hV'_le : Fintype.card V' ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hU'_le : Fintype.card U' ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hH_K : H ⊑ completeBipartiteGraph (Fin t) (Fin t) := by
    let f₁ : V' ↪ Fin t := (Fintype.equivFin V').toEmbedding.trans (Fin.castLEEmb hV'_le)
    let f₂ : U' ↪ Fin t := (Fintype.equivFin U').toEmbedding.trans (Fin.castLEEmb hU'_le)
    exact HasBipartiteCopy.isContained ⟨f₁, f₂, fun _ _ _ ↦ by simp⟩ hH
  have hK_no_iso : ∀ x : Fin t ⊕ Fin t,
      ∃ y : Fin t ⊕ Fin t, (completeBipartiteGraph (Fin t) (Fin t)).Adj x y := fun x ↦ by
    rcases x with i | j
    · exact ⟨Sum.inr ⟨0, ht1⟩, by simp⟩
    · exact ⟨Sum.inl ⟨0, ht1⟩, by simp⟩
  have hW_no_iso := exists_adj_augmentedHedgehogGraph_zero hd hk₀
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨n₀, hn₀⟩ :=
    exists_isContained_completeBipartite_or_induced_augmentedHedgehog
      (k := k₀) (r := 0) (d := d) (t := t) (by omega) hk₀ (by positivity : 0 < c / 2)
  refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hG_free
  by_contra hgt; push Not at hgt
  obtain ⟨S, hhalf⟩ := exists_cut_half_edges G
  have hhalfR : (#G.edgeFinset : ℝ) ≤ 2 * (#(paddedCutGraph G S).edgeFinset : ℝ) := by
    exact_mod_cast hhalf
  have hcut_edges :
      (c / 2) * (n : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (#(paddedCutGraph G S).edgeFinset : ℝ) := by
    linarith
  rcases hn₀ (by omega) (Fintype.card_fin n) (Fintype.card_fin n) (paddedCutGraph G S)
      (paddedCutGraph_le_completeBipartiteGraph G S) hcut_edges with hK_sub | hW_ind
  · exact hG_free (hH_K.trans (isContained_of_paddedCutGraph hK_no_iso hK_sub))
  · exact hG_free (hH_W.trans
      (isContained_of_paddedCutGraph hW_no_iso hW_ind.isIndContained.isContained))

/-- **Theorem 2 (Sudakov–Tomon, `IsBipartiteWith` formulation)**: let `2 ≤ d` and let `H` be a
finite `K_{d, d}`-free simple graph on `W` admitting a bipartition `H.IsBipartiteWith A B` such
that every vertex in `B` has degree at most `d`. Then `ex(n, H) = o(n ^ (2 - 1 / d))` as `n → ∞`. -/
theorem extremalNumber_isLittleO_of_isBipartiteWith_degree_le {W : Type*}
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Set W}
    {d : ℕ} (hd : 2 ≤ d) (hbip : H.IsBipartiteWith A B)
    (hfree : (completeBipartiteGraph (Fin d) (Fin d)).Free H)
    (hdeg : ∀ u ∈ B, H.degree u ≤ d) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ))) := by
  classical
  let V' := {w : W // w ∉ B}
  let U' := {w : W // w ∈ B}
  let e : V' ⊕ U' ≃ W :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun w ↦ if hw : w ∈ B then Sum.inr ⟨w, hw⟩ else Sum.inl ⟨w, hw⟩
      left_inv := fun x ↦ by
        rcases x with ⟨w, hw⟩ | ⟨w, hw⟩ <;> simp [hw]
      right_inv := fun w ↦ by
        by_cases hw : w ∈ B <;> simp [hw] }
  let H' : SimpleGraph (V' ⊕ U') := H.comap e
  let iso : H' ≃g H := Iso.comap e H
  have hH' : H' ≤ completeBipartiteGraph V' U' := by
    intro x y hadj
    rcases x with ⟨w₁, hw₁⟩ | ⟨w₁, hw₁⟩ <;> rcases y with ⟨w₂, hw₂⟩ | ⟨w₂, hw₂⟩
    · rcases hbip.mem_of_adj hadj with ⟨_, hB⟩ | ⟨hB, _⟩
      · exact False.elim (hw₂ hB)
      · exact False.elim (hw₁ hB)
    · simp
    · simp
    · rcases hbip.mem_of_adj hadj with ⟨hA, _⟩ | ⟨_, hA⟩
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint hA hw₁)
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint hA hw₂)
  have hfree' : (completeBipartiteGraph (Fin d) (Fin d)).Free H' :=
    (free_congr .refl iso.symm).mp hfree
  have hdeg' : ∀ u : U', H'.degree (Sum.inr u) ≤ d := fun u ↦ by
    have heq : H'.degree (Sum.inr u) = H.degree u.1 := (iso.degree_eq (Sum.inr u)).symm
    rw [heq]; exact hdeg u.1 u.2
  have hext_eq : ∀ n : ℕ, extremalNumber n H = extremalNumber n H' := fun n ↦
    extremalNumber_congr rfl iso.symm
  simp_rw [hext_eq]
  exact extremalNumber_isLittleO_of_bipartite_degree_le hd hH' hfree' hdeg'

end SudakovTomon

/-! ### 2. Janzer–Pohoata theorem -/

section JanzerPohoata

private lemma exists_card_edgeFinset_lt_of_bipartiteVCDimLeft_le.{u, v} {d t : ℕ} (hd : 3 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ {A : Type u} {B : Type v} [Fintype A] [DecidableEq A] [Fintype B] {m : ℕ},
      m₀ < m → Fintype.card A = m → Fintype.card B = m →
      ∀ (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        bipartiteVCDimLeft G ≤ d →
        (#G.edgeFinset : ℝ) < ε * (m : ℝ) ^ (2 - 1 / (d : ℝ)) := by
  let k : ℕ := (d + 1) + d * 2 ^ (d + 1)
  have hdk : d ≤ k := by dsimp [k]; omega
  have hpow_emb :
      HasSideRespectingInducedCopy (augmentedHedgehogGraph k d (d - 2))
        (powersetIncidenceGraph (d + 1)) :=
    hasSideRespectingInducedCopy_augmentedHedgehogGraph_powersetIncidenceGraph hd le_rfl
  obtain ⟨m₀, hm₀⟩ :=
    exists_isContained_completeBipartite_or_induced_augmentedHedgehog.{u, v}
      (k := k) (r := d - 2) (d := d) (t := t) (by omega) hdk hε
  refine ⟨m₀, fun {A B} _ _ _ {m} hm hA hB G _ hG hfree hvc ↦ ?_⟩
  by_contra hge; push Not at hge
  rcases hm₀ hm hA hB G hG hge with hK | hW
  · exact hfree hK
  · have hW_side : HasSideRespectingInducedCopy G (augmentedHedgehogGraph k d (d - 2)) :=
      (hasInducedCopyWithBodyInLeft_iff_hasSideRespectingInducedCopy hG
        (augmentedHedgehogGraph_le_completeBipartiteGraph k d (d - 2))
        (exists_adj_inl_augmentedHedgehogGraph (by omega) hdk)).mp hW
    exact (bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy G d).mp hvc
      (hW_side.trans hpow_emb)

/-- Quantitative `ε`–`m₀` form of Janzer–Pohoata: for `3 ≤ d`, any `t : ℕ`, and `0 < ε`, there
exists `m₀ : ℕ` such that every balanced bipartite graph `G ≤ completeBipartiteGraph A B` on parts
of size `m > m₀` that is `K_{t, t}`-free and has VC-dimension at most `d` with respect to one of
its sides satisfies `(#G.edgeFinset : ℝ) < ε * m ^ (2 - 1 / d)`. -/
theorem exists_card_edgeFinset_lt_of_bipartiteVCDim_le.{u, v} {d t : ℕ} (hd : 3 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ {A : Type u} {B : Type v} [Fintype A] [DecidableEq A] [Fintype B]
        [DecidableEq B] {m : ℕ},
      m₀ < m → Fintype.card A = m → Fintype.card B = m →
      ∀ (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        (bipartiteVCDimLeft G ≤ d ∨ bipartiteVCDimRight G ≤ d) →
        (#G.edgeFinset : ℝ) < ε * (m : ℝ) ^ (2 - 1 / (d : ℝ)) := by
  obtain ⟨m₁, hm₁⟩ := exists_card_edgeFinset_lt_of_bipartiteVCDimLeft_le.{u, v} (t := t) hd hε
  obtain ⟨m₂, hm₂⟩ := exists_card_edgeFinset_lt_of_bipartiteVCDimLeft_le.{v, u} (t := t) hd hε
  refine ⟨max m₁ m₂, fun {A B} _ _ _ _ {m} hm hA hB G _ hG hfree hvc ↦ ?_⟩
  rcases hvc with hvcL | hvcR
  · exact hm₁ ((le_max_left m₁ m₂).trans_lt hm) hA hB G hG hfree hvcL
  · let e := (Equiv.sumComm A B).symm
    let Gswap : SimpleGraph (B ⊕ A) := G.comap e
    let _ : DecidableRel Gswap.Adj := inferInstanceAs (DecidableRel (G.comap e).Adj)
    let iso : Gswap ≃g G := Iso.comap e G
    have hGswap : Gswap ≤ completeBipartiteGraph B A := by
      intro x y h
      rcases x with b | a <;> rcases y with b' | a'
      · exact False.elim (by simpa [e] using hG h)
      · simp
      · simp
      · exact False.elim (by simpa [e] using hG h)
    have hfree_swap : (completeBipartiteGraph (Fin t) (Fin t)).Free Gswap :=
      (free_congr .refl iso.symm).mp hfree
    have hvc_swap : bipartiteVCDimLeft Gswap ≤ d := by
      rwa [← bipartiteVCDimRight_eq_bipartiteVCDimLeft_swap G]
    have hcard_eq : (#Gswap.edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by
      exact_mod_cast iso.card_edgeFinset_eq
    rw [← hcard_eq]
    exact hm₂ ((le_max_right m₁ m₂).trans_lt hm) hB hA Gswap hGswap hfree_swap hvc_swap

/-- **Theorem 3 (Janzer–Pohoata, partite sets of size `n / 2`)**: for `3 ≤ d`, any `t : ℕ`, and
any sequence of `K_{t, t}`-free bipartite graphs `G n ≤ completeBipartiteGraph (A n) (B n)` on
partite sets of size `n / 2` each having VC-dimension at most `d` with respect to one of its
sides, `(#(G n).edgeFinset : ℝ) = o(n ^ (2 - 1 / d))` as `n → ∞`. -/
theorem card_edgeFinset_isLittleO_of_bipartiteVCDim_le_half {d t : ℕ} (hd : 3 ≤ d)
    {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]
    (G : ∀ n, SimpleGraph (A n ⊕ B n)) [∀ n, DecidableRel (G n).Adj]
    (hcardA : ∀ n, Fintype.card (A n) = n / 2)
    (hcardB : ∀ n, Fintype.card (B n) = n / 2)
    (hG : ∀ n, G n ≤ completeBipartiteGraph (A n) (B n))
    (hfree : ∀ n, (completeBipartiteGraph (Fin t) (Fin t)).Free (G n))
    (hvc : ∀ n, bipartiteVCDimLeft (G n) ≤ d ∨ bipartiteVCDimRight (G n) ≤ d) :
    (fun n : ℕ ↦ (#(G n).edgeFinset : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m₀, hm₀⟩ := exists_card_edgeFinset_lt_of_bipartiteVCDim_le (t := t) hd hc
  refine Filter.eventually_atTop.mpr ⟨2 * m₀ + 2, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hm_gt : m₀ < n / 2 := by omega
  have hlt := hm₀ hm_gt (hcardA n) (hcardB n) (G n) (hG n) (hfree n) (hvc n)
  have hexp_nn : (0 : ℝ) ≤ 2 - 1 / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) hd_pos.le
    linarith
  have hpow : ((n / 2 : ℕ) : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self n 2)) hexp_nn
  exact hlt.le.trans (mul_le_mul_of_nonneg_left hpow hc.le)

/-- **Theorem 3 (Janzer–Pohoata, partite sets of size `n`)**: for `3 ≤ d`, any `t : ℕ`, and any
sequence of `K_{t, t}`-free bipartite graphs `G n ≤ completeBipartiteGraph (A n) (B n)` on partite
sets of size `n` each having VC-dimension at most `d` with respect to one of its sides,
`(#(G n).edgeFinset : ℝ) = o(n ^ (2 - 1 / d))` as `n → ∞`. -/
theorem card_edgeFinset_isLittleO_of_bipartiteVCDim_le {d t : ℕ} (hd : 3 ≤ d)
    {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]
    (G : ∀ n, SimpleGraph (A n ⊕ B n)) [∀ n, DecidableRel (G n).Adj]
    (hcardA : ∀ n, Fintype.card (A n) = n)
    (hcardB : ∀ n, Fintype.card (B n) = n)
    (hG : ∀ n, G n ≤ completeBipartiteGraph (A n) (B n))
    (hfree : ∀ n, (completeBipartiteGraph (Fin t) (Fin t)).Free (G n))
    (hvc : ∀ n, bipartiteVCDimLeft (G n) ≤ d ∨ bipartiteVCDimRight (G n) ≤ d) :
    (fun n : ℕ ↦ (#(G n).edgeFinset : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m₀, hm₀⟩ := exists_card_edgeFinset_lt_of_bipartiteVCDim_le (t := t) hd hc
  refine Filter.eventually_atTop.mpr ⟨m₀ + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact (hm₀ (by omega) (hcardA n) (hcardB n) (G n) (hG n) (hfree n) (hvc n)).le

end JanzerPohoata

/-! ### 3. Concrete non-vacuity witnesses for Theorems 2 and 3 -/

section NonVacuity

/-- Concrete non-vacuity witness for Theorem 2: the 6-vertex, 6-edge hedgehog
`hedgehogGraph 3 2 1` (the `1`-subdivision of `K_3`, i.e., `C_6`) satisfies `2 ≤ 2`, is bipartite,
is `K_{2, 2}`-free, and has right-part degrees equal to `2`, yielding
`ex(n, H(3, 2, 1)) = o(n ^ (2 - 1 / 2))`. -/
theorem extremalNumber_hedgehogGraph_three_two_one_isLittleO :
    #(hedgehogGraph 3 2 1).edgeFinset = 6 ∧
      (fun n : ℕ ↦ (extremalNumber n (hedgehogGraph 3 2 1) : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (2 : ℝ))) := by
  refine ⟨by rw [card_edgeFinset_hedgehogGraph (by omega)]; decide, ?_⟩
  refine extremalNumber_isLittleO_of_bipartite_degree_le (d := 2) (by omega)
    (hedgehogGraph_le_completeBipartiteGraph 3 2 1) ?_ ?_
  · rintro ⟨f⟩
    have hadj : ∀ (i j : Fin 2),
        (hedgehogGraph 3 2 1).Adj (f (Sum.inl i)) (f (Sum.inr j)) := fun i j ↦
      f.toHom.map_adj (by simp)
    rcases hx0 : f (Sum.inl 0) with v₀ | p₀
    · have hp : ∀ j : Fin 2, ∃ p, f (Sum.inr j) = Sum.inr p := fun j ↦ by
        have h := hadj 0 j; rw [hx0] at h
        rcases hy : f (Sum.inr j) with v | p
        · rw [hy] at h; exact False.elim h
        · exact ⟨p, rfl⟩
      obtain ⟨p₀, hp₀⟩ := hp 0
      obtain ⟨p₁, hp₁⟩ := hp 1
      have hv₁ : ∃ v₁, f (Sum.inl 1) = Sum.inl v₁ := by
        have h := hadj 1 0; rw [hp₀] at h
        rcases hx1 : f (Sum.inl 1) with v₁ | q
        · exact ⟨v₁, rfl⟩
        · rw [hx1] at h; exact False.elim h
      obtain ⟨v₁, hx1⟩ := hv₁
      have hv_ne : v₀ ≠ v₁ := fun h ↦ by
        have h01 := Sum.inl.inj (f.injective (hx0.trans (congrArg Sum.inl h |>.trans hx1.symm)))
        exact absurd h01 (by decide)
      have hv₀_p₀ : v₀ ∈ p₀.1.1 := by have h := hadj 0 0; rwa [hx0, hp₀] at h
      have hv₁_p₀ : v₁ ∈ p₀.1.1 := by have h := hadj 1 0; rwa [hx1, hp₀] at h
      have hv₀_p₁ : v₀ ∈ p₁.1.1 := by have h := hadj 0 1; rwa [hx0, hp₁] at h
      have hv₁_p₁ : v₁ ∈ p₁.1.1 := by have h := hadj 1 1; rwa [hx1, hp₁] at h
      have hpair_sub₀ : ({v₀, v₁} : Finset (Fin 3)) ⊆ p₀.1.1 :=
        Finset.insert_subset hv₀_p₀ (Finset.singleton_subset_iff.mpr hv₁_p₀)
      have hpair_sub₁ : ({v₀, v₁} : Finset (Fin 3)) ⊆ p₁.1.1 :=
        Finset.insert_subset hv₀_p₁ (Finset.singleton_subset_iff.mpr hv₁_p₁)
      have hE₀ : ({v₀, v₁} : Finset (Fin 3)) = p₀.1.1 :=
        Finset.eq_of_subset_of_card_le hpair_sub₀ (by rw [p₀.1.2, Finset.card_pair hv_ne])
      have hE₁ : ({v₀, v₁} : Finset (Fin 3)) = p₁.1.1 :=
        Finset.eq_of_subset_of_card_le hpair_sub₁ (by rw [p₁.1.2, Finset.card_pair hv_ne])
      have hp_eq : p₀ = p₁ := Prod.ext (Subtype.ext (hE₀.symm.trans hE₁)) (Subsingleton.elim _ _)
      have h01 : (0 : Fin 2) = 1 :=
        Sum.inr.inj (f.injective (hp₀.trans (congrArg Sum.inr hp_eq |>.trans hp₁.symm)))
      exact absurd h01 (by decide)
    · have hv : ∀ j : Fin 2, ∃ v, f (Sum.inr j) = Sum.inl v := fun j ↦ by
        have h := hadj 0 j; rw [hx0] at h
        rcases hy : f (Sum.inr j) with v | p
        · exact ⟨v, rfl⟩
        · rw [hy] at h; exact False.elim h
      obtain ⟨v₀, hv₀⟩ := hv 0
      obtain ⟨v₁, hv₁⟩ := hv 1
      have hp₁ : ∃ p₁, f (Sum.inl 1) = Sum.inr p₁ := by
        have h := hadj 1 0; rw [hv₀] at h
        rcases hx1 : f (Sum.inl 1) with v | p₁
        · rw [hx1] at h; exact False.elim h
        · exact ⟨p₁, rfl⟩
      obtain ⟨p₁, hx1⟩ := hp₁
      have hv_ne : v₀ ≠ v₁ := fun h ↦ by
        have h01 := Sum.inr.inj (f.injective (hv₀.trans (congrArg Sum.inl h |>.trans hv₁.symm)))
        exact absurd h01 (by decide)
      have hv₀_p₀ : v₀ ∈ p₀.1.1 := by have h := hadj 0 0; rwa [hx0, hv₀] at h
      have hv₁_p₀ : v₁ ∈ p₀.1.1 := by have h := hadj 0 1; rwa [hx0, hv₁] at h
      have hv₀_p₁ : v₀ ∈ p₁.1.1 := by have h := hadj 1 0; rwa [hx1, hv₀] at h
      have hv₁_p₁ : v₁ ∈ p₁.1.1 := by have h := hadj 1 1; rwa [hx1, hv₁] at h
      have hE₀ : ({v₀, v₁} : Finset (Fin 3)) = p₀.1.1 :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hv₀_p₀ (Finset.singleton_subset_iff.mpr hv₁_p₀))
          (by rw [p₀.1.2, Finset.card_pair hv_ne])
      have hE₁ : ({v₀, v₁} : Finset (Fin 3)) = p₁.1.1 :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hv₀_p₁ (Finset.singleton_subset_iff.mpr hv₁_p₁))
          (by rw [p₁.1.2, Finset.card_pair hv_ne])
      have hp_eq : p₀ = p₁ := Prod.ext (Subtype.ext (hE₀.symm.trans hE₁)) (Subsingleton.elim _ _)
      have h01 : (0 : Fin 2) = 1 :=
        Sum.inl.inj (f.injective (hx0.trans (congrArg Sum.inr hp_eq |>.trans hx1.symm)))
      exact absurd h01 (by decide)
  · intro u
    rw [← card_bipartiteLeftNeighbors_singleton_eq_degree
      (hedgehogGraph_le_completeBipartiteGraph 3 2 1) u]
    have heq : bipartiteLeftNeighbors (hedgehogGraph 3 2 1) {u} = u.1.1 := by
      ext v; simp
    rw [heq, u.1.2]

/-- Perfect matching on `Fin m ⊕ Fin m`, serving as a non-edgeless `K_{2, 2}`-free family of
bounded VC-dimension (`bipartiteVCDimLeft ≤ 1`). -/
private def matchingBipartiteGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj x y := match x, y with
    | .inl i, .inr j | .inr j, .inl i => i = j
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by cases x <;> cases y <;> simp [eq_comm]
  loopless.irrefl x := by cases x <;> simp

private instance instDecidableRelMatchingBipartiteGraphAdj (m : ℕ) :
    DecidableRel (matchingBipartiteGraph m).Adj := fun x y ↦ match x, y with
  | .inl i, .inr j | .inr j, .inl i => inferInstanceAs (Decidable (i = j))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

@[simp]
private lemma matchingBipartiteGraph_adj_inl_inr {m : ℕ} (i j : Fin m) :
    (matchingBipartiteGraph m).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := Iff.rfl

@[simp]
private lemma matchingBipartiteGraph_adj_inr_inl {m : ℕ} (j i : Fin m) :
    (matchingBipartiteGraph m).Adj (Sum.inr j) (Sum.inl i) ↔ i = j := Iff.rfl

@[simp]
private lemma matchingBipartiteGraph_adj_inl_inl {m : ℕ} (i j : Fin m) :
    ¬ (matchingBipartiteGraph m).Adj (Sum.inl i) (Sum.inl j) := not_false

@[simp]
private lemma matchingBipartiteGraph_adj_inr_inr {m : ℕ} (i j : Fin m) :
    ¬ (matchingBipartiteGraph m).Adj (Sum.inr i) (Sum.inr j) := not_false

/-- Concrete non-vacuity witness for Theorem 3: there exists a sequence of
balanced `K_{3, 3}`-free bipartite graphs `G n ≤ completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))`
with positive edge count for all `n ≥ 2` and left VC-dimension at most `3`, and for this sequence
`(#(G n).edgeFinset : ℝ) = o(n ^ (2 - 1 / 3))` as `n → ∞`. -/
theorem exists_bipartite_family_vcdim_le_three_isLittleO :
    ∃ (G : ∀ n, SimpleGraph (Fin (n / 2) ⊕ Fin (n / 2)))
      (_ : ∀ n, DecidableRel (G n).Adj),
      (∀ n ≥ 2, 0 < #(G n).edgeFinset) ∧
      (∀ n, G n ≤ completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))) ∧
      (∀ n, (completeBipartiteGraph (Fin 3) (Fin 3)).Free (G n)) ∧
      (∀ n, bipartiteVCDimLeft (G n) ≤ 3) ∧
      (fun n : ℕ ↦ (#(G n).edgeFinset : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (3 : ℝ))) := by
  have hpos : ∀ n ≥ 2, 0 < #(matchingBipartiteGraph (n / 2)).edgeFinset := fun n hn ↦ by
    have hm : 0 < n / 2 := by omega
    let i₀ : Fin (n / 2) := ⟨0, hm⟩
    exact Finset.card_pos.mpr ⟨s(Sum.inl i₀, Sum.inr i₀), mem_edgeFinset.mpr (by simp)⟩
  have hbip : ∀ n, matchingBipartiteGraph (n / 2) ≤
      completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2)) :=
    fun n x y h ↦ by cases x <;> cases y <;> simp_all
  have hfree : ∀ n, (completeBipartiteGraph (Fin 3) (Fin 3)).Free
      (matchingBipartiteGraph (n / 2)) := fun n ⟨f⟩ ↦ by
    have hadj00 : (matchingBipartiteGraph (n / 2)).Adj (f (Sum.inl 0)) (f (Sum.inr 0)) :=
      f.toHom.map_adj (by simp)
    rcases hx : f (Sum.inl 0) with i₀ | j₀
    · have hadj01 : (matchingBipartiteGraph (n / 2)).Adj (Sum.inl i₀) (f (Sum.inr 1)) :=
        hx ▸ f.toHom.map_adj (by simp)
      rw [hx] at hadj00
      have hr0 : f (Sum.inr 0) = Sum.inr i₀ := by
        rcases hy : f (Sum.inr 0) with i | j
        · rw [hy] at hadj00; exact False.elim (matchingBipartiteGraph_adj_inl_inl _ _ hadj00)
        · rw [hy, matchingBipartiteGraph_adj_inl_inr] at hadj00; exact congrArg Sum.inr hadj00.symm
      have hr1 : f (Sum.inr 1) = Sum.inr i₀ := by
        rcases hy : f (Sum.inr 1) with i | j
        · rw [hy] at hadj01; exact False.elim (matchingBipartiteGraph_adj_inl_inl _ _ hadj01)
        · rw [hy, matchingBipartiteGraph_adj_inl_inr] at hadj01; exact congrArg Sum.inr hadj01.symm
      have h01 : (0 : Fin 3) = 1 := Sum.inr.inj (f.injective (hr0.trans hr1.symm))
      exact absurd h01 (by decide)
    · have hadj01 : (matchingBipartiteGraph (n / 2)).Adj (Sum.inr j₀) (f (Sum.inr 1)) :=
        hx ▸ f.toHom.map_adj (by simp)
      rw [hx] at hadj00
      have hl0 : f (Sum.inr 0) = Sum.inl j₀ := by
        rcases hy : f (Sum.inr 0) with i | j
        · rw [hy, matchingBipartiteGraph_adj_inr_inl] at hadj00; exact congrArg Sum.inl hadj00
        · rw [hy] at hadj00; exact False.elim (matchingBipartiteGraph_adj_inr_inr _ _ hadj00)
      have hl1 : f (Sum.inr 1) = Sum.inl j₀ := by
        rcases hy : f (Sum.inr 1) with i | j
        · rw [hy, matchingBipartiteGraph_adj_inr_inl] at hadj01; exact congrArg Sum.inl hadj01
        · rw [hy] at hadj01; exact False.elim (matchingBipartiteGraph_adj_inr_inr _ _ hadj01)
      have h01 : (0 : Fin 3) = 1 := Sum.inr.inj (f.injective (hl0.trans hl1.symm))
      exact absurd h01 (by decide)
  have hvc : ∀ n, bipartiteVCDimLeft (matchingBipartiteGraph (n / 2)) ≤ 3 := fun n ↦ by
    rw [bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy]
    rintro ⟨f₁, f₂, hf⟩
    let S : Finset (Fin 4) := {0, 1}
    have hadj0 : f₁ 0 = f₂ S :=
      matchingBipartiteGraph_adj_inl_inr _ _ |>.mp ((hf 0 S).mp (by simp [S]))
    have hadj1 : f₁ 1 = f₂ S :=
      matchingBipartiteGraph_adj_inl_inr _ _ |>.mp ((hf 1 S).mp (by simp [S]))
    have h01 : (0 : Fin 4) = 1 := f₁.injective (hadj0.trans hadj1.symm)
    exact absurd h01 (by decide)
  refine ⟨fun n ↦ matchingBipartiteGraph (n / 2), inferInstance, hpos, hbip, hfree, hvc, ?_⟩
  exact card_edgeFinset_isLittleO_of_bipartiteVCDim_le_half (d := 3) (t := 3) (by omega)
    (fun n ↦ matchingBipartiteGraph (n / 2))
    (fun n ↦ Fintype.card_fin (n / 2))
    (fun n ↦ Fintype.card_fin (n / 2))
    hbip hfree (fun n ↦ Or.inl (hvc n))

end NonVacuity

end Papers.arxiv_2401_11296
