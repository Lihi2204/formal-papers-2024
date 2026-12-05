module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08921.Defs

/-!
# Six-Part `K_5^{(3)-}`-Free Construction

This module formalizes the bipartite DeBiasio–Jiang construction `debiasioJiang` and the six-part
`3`-uniform hypergraph `extremalK53Minus`, proving `K_5^{(3)-}`-freeness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_08921.debiasioJiang`, `not_embeds_complete_four_debiasioJiang`
- `Papers.arxiv_2410_08921.PartIdx`, `partMult`, `PartBlock`, `BlockVertex`, `card_blockVertex`
- `Papers.arxiv_2410_08921.forbiddenTriples`, `allowedSkew`, `edgesTriple`, `edgesSkew`,
  `edgesDJ01`, `edgesDJ34`, `edgesDiag`, `extremalK53Minus`, `edges_extremalK53Minus`
- `Papers.arxiv_2410_08921.miss_two_extremalK53Minus`,
  `not_embeds_completeMinusEdge_five_extremalK53Minus`

## Source correspondence

- `main.tex` (`arXiv:2410.08921`), Section 3 (lines 778–821).

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

section DeBiasioJiang

/-- The **DeBiasio–Jiang `3`-uniform hypergraph** on `Fin n ⊕ Fin n`, whose edges are all triples
`{Sum.inl i, Sum.inr j, Sum.inl k}` and `{Sum.inl i, Sum.inr j, Sum.inr k}` with `i, j < k`. -/
def debiasioJiang (n : ℕ) : UniformHypergraph 3 (Fin n ⊕ Fin n) where
  edges := (univ : Finset (Fin n ⊕ Fin n)).powersetCard 3 |>.filter fun e ↦
    ∃ i j k : Fin n, i < k ∧ j < k ∧
      (e = {Sum.inl i, Sum.inr j, Sum.inl k} ∨ e = {Sum.inl i, Sum.inr j, Sum.inr k})
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `debiasioJiang n`. -/
lemma debiasioJiang_def (n : ℕ) :
    debiasioJiang n = ⟨(univ : Finset (Fin n ⊕ Fin n)).powersetCard 3 |>.filter fun e ↦
      ∃ i j k : Fin n, i < k ∧ j < k ∧
        (e = {Sum.inl i, Sum.inr j, Sum.inl k} ∨ e = {Sum.inl i, Sum.inr j, Sum.inr k}),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `debiasioJiang n`. -/
@[simp, grind =] lemma mem_edges_debiasioJiang_iff {n : ℕ} {e : Finset (Fin n ⊕ Fin n)} :
    e ∈ (debiasioJiang n).edges ↔ ∃ i j k : Fin n, i < k ∧ j < k ∧
      (e = {Sum.inl i, Sum.inr j, Sum.inl k} ∨ e = {Sum.inl i, Sum.inr j, Sum.inr k}) := by
  rw [debiasioJiang_def]
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨i, j, k, hik, hjk, rfl | rfl⟩
  · rw [card_insert_of_notMem (by simp [hik.ne]), card_pair (by simp)]
  · rw [card_insert_of_notMem (by simp), card_pair (by simp [hjk.ne])]

private def sumIdx {n : ℕ} : Fin n ⊕ Fin n → Fin n := Sum.elim id id
private lemma debiasioJiang_edge_unique_max {n : ℕ} {e : Finset (Fin n ⊕ Fin n)}
    (he : e ∈ (debiasioJiang n).edges) :
    ∃ z ∈ e, (∀ w ∈ e, w ≠ z → sumIdx w < sumIdx z) ∧
      ∀ x ∈ e, ∀ y ∈ e, x ≠ z → y ≠ z → x ≠ y → x.isLeft ≠ y.isLeft := by
  rcases mem_edges_debiasioJiang_iff.mp he with ⟨i, j, k, hik, hjk, h⟩
  have hb : ∃ b : Bool, e = {Sum.inl i, Sum.inr j, if b then Sum.inl k else Sum.inr k} :=
    h.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  rcases hb with ⟨b, rfl⟩
  refine ⟨if b then Sum.inl k else Sum.inr k, by simp, fun w hw hwz ↦ ?_,
    fun x hx y hy hxz hyz hxy ↦ ?_⟩
  · have hzk : sumIdx (if b then (Sum.inl k : Fin n ⊕ Fin n) else Sum.inr k) = k := by
      cases b <;> rfl
    rw [hzk]; simp only [mem_insert, mem_singleton] at hw
    exact hw.elim (fun h ↦ h ▸ hik) (fun h ↦ h.elim (fun h ↦ h ▸ hjk) (fun h ↦ absurd h hwz))
  · simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

/-- The DeBiasio–Jiang bipartite `3`-graph `debiasioJiang n` is `K_4^{(3)}`-free. -/
theorem not_embeds_complete_four_debiasioJiang (n : ℕ) :
    ¬ (complete 3 (Fin 4)).Embeds (debiasioJiang n) := by
  intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rcases Finset.exists_max_image (univ : Finset (Fin 4)) (fun a ↦ sumIdx (f a))
    ⟨0, mem_univ 0⟩ with ⟨a₀, _, ha₀⟩
  have hopp : ∀ b c : Fin 4, b ≠ a₀ → c ≠ a₀ → b ≠ c → (f b).isLeft ≠ (f c).isLeft := by
    intro b c hba hca hbc
    have he3 : ({a₀, b, c} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hba.symm, hca.symm]), card_pair hbc]
    have himg : ({f a₀, f b, f c} : Finset _) ∈ (debiasioJiang n).edges := by
      simpa only [image_insert, image_singleton] using
        (isHom_iff.mp hfhom) _ (mem_edges_complete.mpr he3)
    rcases debiasioJiang_edge_unique_max himg with ⟨z, hz, hmax, hopp'⟩
    simp only [mem_insert, mem_singleton] at hz
    have hza : z = f a₀ := hz.elim id (fun h ↦ h.elim
      (fun h ↦ absurd (h ▸ hmax (f a₀) (by simp) (fun h' ↦ hba (hfinj (h'.trans h)).symm))
        (not_lt_of_ge (ha₀ b (mem_univ b))))
      (fun h ↦ absurd (h ▸ hmax (f a₀) (by simp) (fun h' ↦ hca (hfinj (h'.trans h)).symm))
        (not_lt_of_ge (ha₀ c (mem_univ c)))))
    exact (hza ▸ hopp') (f b) (by simp) (f c) (by simp)
      (fun h ↦ hba (hfinj h)) (fun h ↦ hca (hfinj h)) (fun h ↦ hbc (hfinj h))
  rcases card_eq_three.mp (show ((univ : Finset (Fin 4)).erase a₀).card = 3 by
    rw [card_erase_of_mem (mem_univ a₀), card_univ, Fintype.card_fin]) with
    ⟨u, v, w, huv, huw, hvw, herase⟩
  have hne : ∀ x ∈ ({u, v, w} : Finset (Fin 4)), x ≠ a₀ := fun x hx ↦ (mem_erase.mp (herase ▸ hx)).1
  have h1 := hopp u v (hne u (by simp)) (hne v (by simp)) huv
  have h2 := hopp u w (hne u (by simp)) (hne w (by simp)) huw
  have h3 := hopp v w (hne v (by simp)) (hne w (by simp)) hvw
  revert h1 h2 h3
  generalize (f u).isLeft = a, (f v).isLeft = b, (f w).isLeft = c
  revert a b c
  decide

end DeBiasioJiang

section ExtremalK53Minus

/-- Index type for the six vertex parts `V_0, …, V_5` of the `K_5^{(3)-}`-free construction. -/
abbrev PartIdx := Fin 6
/-- Multiplicity factor of part `i`: `q` for `i ∈ {2, 5}` and `p` for `i ∈ {0, 1, 3, 4}`. -/
abbrev partMult (p q : ℕ) (i : PartIdx) : ℕ := if i = 2 ∨ i = 5 then q else p
/-- Evaluation formula for `partMult p q i`. -/
@[simp] lemma partMult_apply (p q : ℕ) (i : PartIdx) :
    partMult p q i = if i = 2 ∨ i = 5 then q else p := by rfl
/-- The `i`-th vertex block `(Fin r → Fin 6) × Fin (partMult p q i)` of `H(r, p, q)`. -/
abbrev PartBlock (r p q : ℕ) (i : PartIdx) : Type := (Fin r → Fin 6) × Fin (partMult p q i)
/-- The disjoint union `⨆ i : Fin 6, PartBlock r p q i` of the six vertex parts of `H(r, p, q)`. -/
abbrev BlockVertex (r p q : ℕ) : Type := Σ i : PartIdx, PartBlock r p q i
/-- Exact cardinality of the `i`-th vertex block `PartBlock r p q i`. -/
theorem card_partBlock (r p q : ℕ) (i : PartIdx) :
    Fintype.card (PartBlock r p q i) = 6 ^ r * partMult p q i := by simp [Fintype.card_prod]
/-- Exact total vertex count of `BlockVertex r p q`: `6 ^ r * (4 * p + 2 * q)`. -/
theorem card_blockVertex (r p q : ℕ) :
    Fintype.card (BlockVertex r p q) = 6 ^ r * (4 * p + 2 * q) := by
  rw [Fintype.card_sigma]; simp only [card_partBlock, ← mul_sum]; congr 1
  rw [Fin.sum_univ_six]; dsimp [partMult]; ring

private def injPart {r p q : ℕ} (i : PartIdx) : PartBlock r p q i ↪ BlockVertex r p q :=
  ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
private def injPair {r p q : ℕ} {i j : PartIdx} (hij : i ≠ j) :
    PartBlock r p q i ⊕ PartBlock r p q j ↪ BlockVertex r p q :=
  ⟨Sum.elim (fun x ↦ ⟨i, x⟩) (fun y ↦ ⟨j, y⟩), by
    rintro (x₁ | y₁) (x₂ | y₂) h
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj h).2)
    · exact absurd (congrArg Sigma.fst h) hij
    · exact absurd (congrArg Sigma.fst h) hij.symm
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)⟩
private def partHypergraph (r p q : ℕ) (i : PartIdx) : UniformHypergraph 3 (PartBlock r p q i) :=
  blowupVert (iterBlowup franklFurediS6 r) (partMult p q i)
private noncomputable def djPairEquiv (r p q : ℕ) {i j : PartIdx}
    (hi : partMult p q i = p) (hj : partMult p q j = p) :
    PartBlock r p q i ⊕ PartBlock r p q j ≃ Fin (6 ^ r * p) ⊕ Fin (6 ^ r * p) :=
  (Fintype.equivFinOfCardEq (by rw [card_partBlock, hi])).sumCongr
    (Fintype.equivFinOfCardEq (by rw [card_partBlock, hj]))
private noncomputable def djPairHypergraph (r p q : ℕ) {i j : PartIdx}
    (hi : partMult p q i = p) (hj : partMult p q j = p) :
    UniformHypergraph 3 (PartBlock r p q i ⊕ PartBlock r p q j) :=
  (debiasioJiang (6 ^ r * p)).mapEquiv (djPairEquiv r p q hi hj).symm

/-- The four forbidden part-triples `{{0, 1, 2}, {3, 4, 5}, {0, 1, 5}, {2, 3, 4}}` in `Fin 6`. -/
def forbiddenTriples : Finset (Finset PartIdx) :=
  {({0, 1, 2} : Finset PartIdx), {3, 4, 5}, {0, 1, 5}, {2, 3, 4}}
/-- Definitional unfolding of `forbiddenTriples`. -/
lemma forbiddenTriples_def :
    forbiddenTriples = {({0, 1, 2} : Finset PartIdx), {3, 4, 5}, {0, 1, 5}, {2, 3, 4}} := by rfl
/-- Ordered part pairs `(i, j)` hosting complete `(2, 1)`-skewed bipartite triples. -/
def allowedSkew (i j : PartIdx) : Bool :=
  (i == 2 && (j == 0 || j == 1)) || (i == 5 && (j == 3 || j == 4)) ||
  ((i == 0 || i == 1) && j == 5) || ((i == 3 || i == 4) && j == 2)
/-- Definitional unfolding of `allowedSkew i j`. -/
lemma allowedSkew_def (i j : PartIdx) :
    allowedSkew i j = ((i == 2 && (j == 0 || j == 1)) || (i == 5 && (j == 3 || j == 4)) ||
      ((i == 0 || i == 1) && j == 5) || ((i == 3 || i == 4) && j == 2)) := by rfl
/-- Three-part edges of `H(r, p, q)` spanning three distinct parts outside `forbiddenTriples`. -/
def edgesTriple (r p q : ℕ) : Finset (Finset (BlockVertex r p q)) :=
  (univ : Finset (BlockVertex r p q)).powersetCard 3 |>.filter fun e ↦
    (e.image Sigma.fst).card = 3 ∧ e.image Sigma.fst ∉ forbiddenTriples
/-- Membership characterization for `edgesTriple r p q`. -/
@[simp, grind =] lemma mem_edgesTriple_iff {r p q : ℕ} {e : Finset (BlockVertex r p q)} :
    e ∈ edgesTriple r p q ↔
      e.card = 3 ∧ (e.image Sigma.fst).card = 3 ∧ e.image Sigma.fst ∉ forbiddenTriples := by
  rw [edgesTriple]; simp [mem_powersetCard]
/-- Complete `(2, 1)`-skewed bipartite edges of `H(r, p, q)` governed by `allowedSkew`. -/
def edgesSkew (r p q : ℕ) : Finset (Finset (BlockVertex r p q)) :=
  (univ : Finset (BlockVertex r p q)).powersetCard 3 |>.filter fun e ↦
    ∃ i j : PartIdx, allowedSkew i j = true ∧
      #(e.filter fun v ↦ v.1 = i) = 2 ∧ #(e.filter fun v ↦ v.1 = j) = 1
/-- Membership characterization for `edgesSkew r p q`. -/
@[simp, grind =] lemma mem_edgesSkew_iff {r p q : ℕ} {e : Finset (BlockVertex r p q)} :
    e ∈ edgesSkew r p q ↔ e.card = 3 ∧ ∃ i j : PartIdx, allowedSkew i j = true ∧
      #(e.filter fun v ↦ v.1 = i) = 2 ∧ #(e.filter fun v ↦ v.1 = j) = 1 := by
  rw [edgesSkew]; simp [mem_powersetCard]
/-- DeBiasio–Jiang bipartite edges placed between `V_0` and `V_1`. -/
noncomputable def edgesDJ01 (r p q : ℕ) : Finset (Finset (BlockVertex r p q)) :=
  (djPairHypergraph r p q (i := 0) (j := 1) rfl rfl).edges.image (Finset.map (injPair (by decide)))
/-- DeBiasio–Jiang bipartite edges placed between `V_3` and `V_4`. -/
noncomputable def edgesDJ34 (r p q : ℕ) : Finset (Finset (BlockVertex r p q)) :=
  (djPairHypergraph r p q (i := 3) (j := 4) rfl rfl).edges.image (Finset.map (injPair (by decide)))
/-- Iterated-blow-up `S_6^*` edges placed inside each individual vertex part `V_i`. -/
def edgesDiag (r p q : ℕ) : Finset (Finset (BlockVertex r p q)) :=
  univ.biUnion fun i : PartIdx ↦ (partHypergraph r p q i).edges.image (Finset.map (injPart i))
/-- The six-part `3`-uniform hypergraph `H(r, p, q)` on `BlockVertex r p q`. -/
noncomputable def extremalK53Minus (r p q : ℕ) : UniformHypergraph 3 (BlockVertex r p q) where
  edges :=
    edgesTriple r p q ∪ edgesSkew r p q ∪ edgesDJ01 r p q ∪ edgesDJ34 r p q ∪ edgesDiag r p q
  edge_card e he := by
    rcases by simpa only [mem_union] using he with (((h | h) | h) | h) | h
    · exact (mem_edgesTriple_iff.mp h).1
    · exact (mem_edgesSkew_iff.mp h).1
    · rcases mem_image.mp h with ⟨f, hf, rfl⟩
      exact (card_map _).trans ((djPairHypergraph _ _ _ _ _).edge_card f hf)
    · rcases mem_image.mp h with ⟨f, hf, rfl⟩
      exact (card_map _).trans ((djPairHypergraph _ _ _ _ _).edge_card f hf)
    · rw [edgesDiag] at h; rcases mem_biUnion.mp h with ⟨i, _, hi⟩
      rcases mem_image.mp hi with ⟨f, hf, rfl⟩
      exact (card_map _).trans ((partHypergraph _ _ _ i).edge_card f hf)
/-- Decomposition of `(extremalK53Minus r p q).edges` into its five constituent edge classes. -/
lemma edges_extremalK53Minus (r p q : ℕ) :
    (extremalK53Minus r p q).edges = edgesTriple r p q ∪ edgesSkew r p q ∪
      edgesDJ01 r p q ∪ edgesDJ34 r p q ∪ edgesDiag r p q := by rfl
/-- Irreflexivity of `allowedSkew`. -/
lemma allowedSkew_irrefl : ∀ i : PartIdx, allowedSkew i i = false := by decide
/-- Asymmetry of `allowedSkew`. -/
lemma allowedSkew_asym :
    ∀ i j : PartIdx, allowedSkew i j = true → allowedSkew j i = false := by decide
/-- If `allowedSkew i j = true`, then `{i, j}` is neither `{0, 1}` nor `{3, 4}`. -/
lemma allowedSkew_not_dj : ∀ i j : PartIdx, allowedSkew i j = true →
    ({i, j} : Finset PartIdx) ≠ {0, 1} ∧ ({i, j} : Finset PartIdx) ≠ {3, 4} := by decide

private lemma image_fst_of_two_one {r p q : ℕ} {e : Finset (BlockVertex r p q)}
    (he3 : e.card = 3) {i j : PartIdx} (hij : i ≠ j)
    (hci : #(e.filter fun v ↦ v.1 = i) = 2) (hcj : #(e.filter fun v ↦ v.1 = j) = 1) :
    e.image Sigma.fst = {i, j} := by
  have heq : e.filter (fun w ↦ w.1 = i) ∪ e.filter (fun w ↦ w.1 = j) = e :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)),
        hci, hcj, he3])
  refine Subset.antisymm (fun m hm ↦ ?_) (insert_subset_iff.mpr ⟨?_, singleton_subset_iff.mpr ?_⟩)
  · rcases mem_image.mp hm with ⟨v, hv, rfl⟩; rw [← heq, mem_union, mem_filter, mem_filter] at hv
    exact hv.elim (fun h ↦ by simp [h.2]) (fun h ↦ by simp [h.2])
  · rcases card_pos.mp (by rw [hci]; omega) with ⟨v, hv⟩
    exact mem_image.mpr ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  · rcases card_pos.mp (by rw [hcj]; omega) with ⟨v, hv⟩
    exact mem_image.mpr ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
/-- Every edge in `edgesSkew r p q` spans `{i, j}` for some `i, j` with `allowedSkew i j = true`. -/
lemma image_fst_edgesSkew {r p q : ℕ} {e : Finset (BlockVertex r p q)} (he : e ∈ edgesSkew r p q) :
    ∃ i j : PartIdx, allowedSkew i j = true ∧ e.image Sigma.fst = {i, j} := by
  rcases mem_edgesSkew_iff.mp he with ⟨he3, i, j, hsk, hci, hcj⟩
  have hij : i ≠ j := fun h ↦ by subst h; exact Bool.false_ne_true (allowedSkew_irrefl i ▸ hsk)
  exact ⟨i, j, hsk, image_fst_of_two_one he3 hij hci hcj⟩
private lemma image_fst_djImage {r p q : ℕ} {a b : PartIdx} (hab : a ≠ b)
    (ha : partMult p q a = p) (hb : partMult p q b = p) {e : Finset (BlockVertex r p q)}
    (he : e ∈ (djPairHypergraph r p q ha hb).edges.image (Finset.map (injPair hab))) :
    e.image Sigma.fst = {a, b} := by
  rcases mem_image.mp he with ⟨f, hf, rfl⟩
  rw [djPairHypergraph, edges_mapEquiv, mem_map] at hf; rcases hf with ⟨g, hg, rfl⟩
  let ψ := (djPairEquiv r p q ha hb).symm.toEmbedding
  change ((g.map ψ).map (injPair hab)).image Sigma.fst = {a, b}
  have hl : ∀ i : Fin (6 ^ r * p), (injPair hab (ψ (Sum.inl i))).1 = a := fun _ ↦ rfl
  have hr : ∀ j : Fin (6 ^ r * p), (injPair hab (ψ (Sum.inr j))).1 = b := fun _ ↦ rfl
  rcases mem_edges_debiasioJiang_iff.mp hg with ⟨i, j, k, _, _, rfl | rfl⟩
  · simp only [map_insert, map_singleton, image_insert, image_singleton, hl, hr]; ext m; simp; tauto
  · simp only [map_insert, map_singleton, image_insert, image_singleton, hl, hr]; ext m; simp
/-- Every edge in `edgesDJ01 r p q` spans parts `{0, 1}`. -/
lemma image_fst_edgesDJ01 {r p q : ℕ} {e : Finset (BlockVertex r p q)} (he : e ∈ edgesDJ01 r p q) :
    e.image Sigma.fst = {0, 1} := image_fst_djImage (by decide) rfl rfl he
/-- Every edge in `edgesDJ34 r p q` spans parts `{3, 4}`. -/
lemma image_fst_edgesDJ34 {r p q : ℕ} {e : Finset (BlockVertex r p q)} (he : e ∈ edgesDJ34 r p q) :
    e.image Sigma.fst = {3, 4} := image_fst_djImage (by decide) rfl rfl he
private lemma image_fst_map_injPart {r p q : ℕ} {i : PartIdx} {f : Finset (PartBlock r p q i)}
    (hf : f ∈ (partHypergraph r p q i).edges) : (f.map (injPart i)).image Sigma.fst = {i} := by
  rcases card_pos.mp (by rw [(partHypergraph r p q i).edge_card f hf]; omega) with ⟨x, hx⟩
  ext m; simp only [mem_image, mem_map, injPart, mem_singleton]
  exact ⟨by rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; rfl, fun hm ↦ ⟨⟨i, x⟩, ⟨x, hx, rfl⟩, hm.symm⟩⟩
/-- Every edge in `edgesDiag r p q` lies inside a single part `{i}`. -/
lemma image_fst_edgesDiag {r p q : ℕ} {e : Finset (BlockVertex r p q)} (he : e ∈ edgesDiag r p q) :
    ∃ i : PartIdx, e.image Sigma.fst = {i} := by
  rw [edgesDiag] at he; rcases mem_biUnion.mp he with ⟨i, _, hi⟩
  rcases mem_image.mp hi with ⟨f, hf, rfl⟩; exact ⟨i, image_fst_map_injPart hf⟩
/-- Every bipartite-class edge in `edgesSkew ∪ edgesDJ01 ∪ edgesDJ34` spans `2` parts. -/
lemma card_image_fst_of_mem_bipartite {r p q : ℕ} {e : Finset (BlockVertex r p q)}
    (he : e ∈ edgesSkew r p q ∪ edgesDJ01 r p q ∪ edgesDJ34 r p q) :
    (e.image Sigma.fst).card = 2 := by
  rcases by simpa only [mem_union] using he with (h | h) | h
  · rcases image_fst_edgesSkew h with ⟨a, b, hsk, hEq⟩
    have hab : a ≠ b := fun hab ↦ by
      subst hab; exact Bool.false_ne_true (allowedSkew_irrefl a ▸ hsk)
    rw [hEq, card_pair hab]
  · rw [image_fst_edgesDJ01 h]; decide
  · rw [image_fst_edgesDJ34 h]; decide
/-- Every diagonal-class edge in `edgesDiag r p q` spans `1` part. -/
lemma card_image_fst_of_mem_edgesDiag {r p q : ℕ} {e : Finset (BlockVertex r p q)}
    (he : e ∈ edgesDiag r p q) : (e.image Sigma.fst).card = 1 := by
  rcases image_fst_edgesDiag he with ⟨i, hi⟩; rw [hi, card_singleton]
/-- Exact cardinality of `edgesDJ01 r p q`. -/
theorem card_edgesDJ01 (r p q : ℕ) : #(edgesDJ01 r p q) = #(debiasioJiang (6 ^ r * p)).edges := by
  rw [edgesDJ01, card_image_of_injective _ (Finset.map_injective (injPair (by decide))),
    djPairHypergraph, card_edges_mapEquiv]
/-- Exact cardinality of `edgesDJ34 r p q`. -/
theorem card_edgesDJ34 (r p q : ℕ) : #(edgesDJ34 r p q) = #(debiasioJiang (6 ^ r * p)).edges := by
  rw [edgesDJ34, card_image_of_injective _ (Finset.map_injective (injPair (by decide))),
    djPairHypergraph, card_edges_mapEquiv]
/-- Exact cardinality of `edgesDiag r p q`. -/
theorem card_edgesDiag (r p q : ℕ) :
    #(edgesDiag r p q) = (4 * p ^ 3 + 2 * q ^ 3) * #(iterBlowup franklFurediS6 r).edges := by
  rw [edgesDiag, card_biUnion]
  · have hterm : ∀ i : PartIdx,
        #((partHypergraph r p q i).edges.image (Finset.map (injPart i))) =
          (partMult p q i) ^ 3 * #(iterBlowup franklFurediS6 r).edges := fun i ↦ by
      rw [card_image_of_injective _ (Finset.map_injective (injPart i)),
        partHypergraph, card_edges_blowupVert]
    simp only [hterm, ← sum_mul]; congr 1; rw [Fin.sum_univ_six]; dsimp [partMult]; ring
  · intro i _ j _ hij; refine disjoint_left.mpr fun e hei hej ↦ hij ?_
    rcases mem_image.mp hei with ⟨f, hf, rfl⟩; rcases mem_image.mp hej with ⟨g, hg, hEq⟩
    exact singleton_injective ((image_fst_map_injPart hf).symm.trans
      (hEq ▸ image_fst_map_injPart hg))

private lemma mem_edges_tripartition {r p q : ℕ} {e : Finset (BlockVertex r p q)} :
    e ∈ (extremalK53Minus r p q).edges ↔ e ∈ edgesTriple r p q ∨
      e ∈ edgesSkew r p q ∪ edgesDJ01 r p q ∪ edgesDJ34 r p q ∨ e ∈ edgesDiag r p q := by
  simp only [edges_extremalK53Minus, mem_union, or_assoc]
private lemma mem_edges_of_card_parts_eq_three {r p q : ℕ} {e : Finset (BlockVertex r p q)}
    (he3 : e.card = 3) (hparts : (e.image Sigma.fst).card = 3) :
    e ∈ (extremalK53Minus r p q).edges ↔ e.image Sigma.fst ∉ forbiddenTriples := by
  rw [mem_edges_tripartition]
  refine ⟨?_, fun hnot ↦ Or.inl (mem_edgesTriple_iff.mpr ⟨he3, hparts, hnot⟩)⟩
  rintro (h | h | h)
  · exact (mem_edgesTriple_iff.mp h).2.2
  · exact absurd (card_image_fst_of_mem_bipartite h) (by omega)
  · exact absurd (card_image_fst_of_mem_edgesDiag h) (by omega)
private lemma mem_edges_of_image_fst_pair {r p q : ℕ} {e : Finset (BlockVertex r p q)}
    {i j : PartIdx} (hij : i ≠ j) (himg : e.image Sigma.fst = {i, j}) :
    e ∈ (extremalK53Minus r p q).edges ↔
      e ∈ edgesSkew r p q ∨ e ∈ edgesDJ01 r p q ∨ e ∈ edgesDJ34 r p q := by
  have hc2 : (e.image Sigma.fst).card = 2 := by rw [himg, card_pair hij]
  rw [mem_edges_tripartition]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl (by simpa only [mem_union, or_assoc] using h))⟩
  rintro (h | h | h)
  · exact absurd (mem_edgesTriple_iff.mp h).2.1 (by omega)
  · simpa only [mem_union, or_assoc] using h
  · exact absurd (card_image_fst_of_mem_edgesDiag h) (by omega)
private lemma mem_edges_of_same_part {r p q : ℕ} {i : PartIdx} {f : Finset (PartBlock r p q i)} :
    f.map (injPart i) ∈ (extremalK53Minus r p q).edges ↔ f ∈ (partHypergraph r p q i).edges := by
  have hle1 : ((f.map (injPart i)).image Sigma.fst).card ≤ 1 := by
    refine (card_singleton i) ▸ card_le_card fun m hm ↦ ?_
    rcases mem_image.mp hm with ⟨v, hv, rfl⟩
    rcases mem_map.mp hv with ⟨x, _, rfl⟩; exact mem_singleton_self i
  rw [mem_edges_tripartition]
  refine ⟨?_, fun hf ↦ Or.inr (Or.inr (by
    rw [edgesDiag]; exact mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ hf⟩))⟩
  rintro (h | h | h)
  · exact absurd (mem_edgesTriple_iff.mp h).2.1 (by omega)
  · exact absurd (card_image_fst_of_mem_bipartite h) (by omega)
  · rw [edgesDiag] at h; rcases mem_biUnion.mp h with ⟨j, _, hj⟩
    rcases mem_image.mp hj with ⟨g, hg, hEq⟩
    rcases card_pos.mp (by rw [(partHypergraph r p q j).edge_card g hg]; omega) with ⟨y, hy⟩
    rcases mem_map.mp (hEq ▸ mem_map.mpr ⟨y, hy, rfl⟩) with ⟨x, _, hxy⟩
    cases congrArg Sigma.fst hxy; exact (Finset.map_injective (injPart i) hEq) ▸ hg
private lemma miss_two_partHypergraph (r p q : ℕ) (i : PartIdx)
    (T : Finset (PartBlock r p q i)) (hT : T.card = 4) :
    2 ≤ #(T.powersetCard 3 \ (partHypergraph r p q i).edges) :=
  miss_two_of_vertexLink_cliqueFree3
    (cliqueFree_vertexLink_iterBlowup cliqueFree_vertexLink_franklFurediS6 (by omega) r)
    (partMult p q i) T hT
/-- Uniqueness of the `(2, 1)`-skewed part pair for any `3`-element edge. -/
lemma eq_pair_of_mem_edgesSkew {r p q : ℕ} {a b i' j' : PartIdx} (hab : a ≠ b)
    {e : Finset (BlockVertex r p q)} (he3 : e.card = 3)
    (ha : #(e.filter fun v ↦ v.1 = a) = 2) (hb : #(e.filter fun v ↦ v.1 = b) = 1)
    (hi' : #(e.filter fun v ↦ v.1 = i') = 2) (hj' : #(e.filter fun v ↦ v.1 = j') = 1)
    (hij' : i' ≠ j') : i' = a ∧ j' = b := by
  have hEq : ({i', j'} : Finset PartIdx) = {a, b} :=
    (image_fst_of_two_one he3 hij' hi' hj').symm.trans (image_fst_of_two_one he3 hab ha hb)
  have hi'b : i' ≠ b := fun h ↦ by subst h; omega
  have hi'a : i' = a := (mem_insert.mp (hEq ▸ mem_insert_self i' {j'})).elim id
    (fun h ↦ absurd (mem_singleton.mp h) hi'b)
  subst hi'a; refine ⟨rfl, ?_⟩
  exact (mem_insert.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self j'))).elim
    (fun h ↦ absurd h.symm hij') mem_singleton.mp
private lemma not_mem_edgesSkew_of_false {r p q : ℕ} {a b : PartIdx} (hab : a ≠ b)
    (hsk : allowedSkew a b = false) {e : Finset (BlockVertex r p q)}
    (ha : #(e.filter fun v ↦ v.1 = a) = 2) (hb : #(e.filter fun v ↦ v.1 = b) = 1) :
    e ∉ edgesSkew r p q := by
  intro he; rcases mem_edgesSkew_iff.mp he with ⟨he3, i', j', hsk', hi', hj'⟩
  have hij' : i' ≠ j' := fun h ↦ by subst h; exact Bool.false_ne_true (allowedSkew_irrefl i' ▸ hsk')
  rcases eq_pair_of_mem_edgesSkew hab he3 ha hb hi' hj' hij' with ⟨rfl, rfl⟩
  exact Bool.false_ne_true (hsk ▸ hsk')
private lemma triple_subset {V : Type*} [DecidableEq V] {D : Finset V} {a b c : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) : ({a, b, c} : Finset V) ⊆ D :=
  insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩
private lemma card_triple_two_one {r p q : ℕ} {v₁ v₂ w : BlockVertex r p q} {i m : PartIdx}
    (hv : v₁ ≠ v₂) (hv₁ : v₁.1 = i) (hv₂ : v₂.1 = i) (hw : w.1 = m) (him : i ≠ m) :
    ({v₁, v₂, w} : Finset (BlockVertex r p q)).card = 3 := by
  have h1 : v₁ ≠ w := fun h ↦ him (hv₁.symm.trans (congrArg Sigma.fst h |>.trans hw))
  have h2 : v₂ ≠ w := fun h ↦ him (hv₂.symm.trans (congrArg Sigma.fst h |>.trans hw))
  rw [card_insert_of_notMem (by simp [hv, h1]), card_pair h2]
private def canHostTwoOne (i j : PartIdx) : Bool :=
  allowedSkew i j || (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 3 && j == 4) || (i == 4 && j == 3)
private lemma canHostTwoOne_of_dj_pair : ∀ i m : PartIdx, i ≠ m →
    (({i, m} : Finset PartIdx) = {0, 1} ∨ ({i, m} : Finset PartIdx) = {3, 4}) →
    canHostTwoOne i m = true := by decide
private lemma canHostTwoOne_false_of_non_dj : ∀ i j : PartIdx, i ≠ j →
    ({i, j} : Finset PartIdx) ≠ {0, 1} → ({i, j} : Finset PartIdx) ≠ {3, 4} →
    canHostTwoOne i j = false ∨ canHostTwoOne j i = false := by decide
private lemma forbidden_of_canHostTwoOne_pair : ∀ i j k : PartIdx, i ≠ j → i ≠ k → j ≠ k →
    canHostTwoOne i j = true → canHostTwoOne i k = true →
    ({i, j, k} : Finset PartIdx) ∈ forbiddenTriples := by decide
private lemma canHostTwoOne_of_mem_edges {r p q : ℕ} {v₁ v₂ w : BlockVertex r p q}
    {i m : PartIdx} (hv : v₁ ≠ v₂) (hv₁ : v₁.1 = i) (hv₂ : v₂.1 = i)
    (hw : w.1 = m) (him : i ≠ m)
    (he : ({v₁, v₂, w} : Finset (BlockVertex r p q)) ∈ (extremalK53Minus r p q).edges) :
    canHostTwoOne i m = true := by
  let e : Finset (BlockVertex r p q) := {v₁, v₂, w}
  have he3 : e.card = 3 := card_triple_two_one hv hv₁ hv₂ hw him
  have hgei : 2 ≤ #(e.filter fun v ↦ v.1 = i) := (card_pair hv) ▸ card_le_card
    (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨by simp [e], hv₁⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [e], hv₂⟩)⟩)
  have hgem : 1 ≤ #(e.filter fun v ↦ v.1 = m) := card_pos.mpr ⟨w, mem_filter.mpr ⟨by simp [e], hw⟩⟩
  have hd : Disjoint (e.filter fun v ↦ v.1 = i) (e.filter fun v ↦ v.1 = m) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ him (h1.symm.trans h2)
  have hsum : #(e.filter fun v ↦ v.1 = i) + #(e.filter fun v ↦ v.1 = m) ≤ 3 := he3 ▸
    card_union_of_disjoint hd ▸ card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have himg : e.image Sigma.fst = {i, m} := by simp [e, hv₁, hv₂, hw]
  rcases (mem_edges_of_image_fst_pair him himg).mp he with hsk | h01 | h34
  · have hsk_im : allowedSkew i m = true := by
      by_contra hnot
      exact not_mem_edgesSkew_of_false him (Bool.eq_false_iff.mpr hnot) (by omega) (by omega) hsk
    simp [canHostTwoOne, hsk_im]
  · exact canHostTwoOne_of_dj_pair i m him (Or.inl (himg.symm.trans (image_fst_edgesDJ01 h01)))
  · exact canHostTwoOne_of_dj_pair i m him (Or.inr (himg.symm.trans (image_fst_edgesDJ34 h34)))

private lemma dj_pair_miss_two_two {r p q : ℕ} {a b : PartIdx} (hab : a ≠ b)
    (ha : partMult p q a = p) (hb : partMult p q b = p)
    {S : Finset (BlockVertex r p q)} (hS : S.card = 4)
    (hca : #(S.filter fun v ↦ v.1 = a) = 2) (hcb : #(S.filter fun v ↦ v.1 = b) = 2)
    (hmemDJ : ∀ {e : Finset (BlockVertex r p q)}, e.image Sigma.fst = {a, b} →
      e ∈ (extremalK53Minus r p q).edges →
      e ∈ (djPairHypergraph r p q ha hb).edges.image (Finset.map (injPair hab))) :
    ∃ e ∈ S.powersetCard 3, e ∉ (extremalK53Minus r p q).edges := by
  have hSeq : S.filter (fun v ↦ v.1 = a) ∪ S.filter (fun v ↦ v.1 = b) = S :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)),
        hca, hcb, hS])
  let U : Finset (PartBlock r p q a ⊕ PartBlock r p q b) := univ.filter fun u ↦ injPair hab u ∈ S
  have hU : U.map (injPair hab) = S := by
    ext ⟨m, x⟩; simp only [U, mem_map, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨u, hu, hEq⟩; exact hEq ▸ hu, fun hv ↦ ?_⟩
    have hm := hv; rw [← hSeq, mem_union, mem_filter, mem_filter] at hm
    exact hm.elim (fun ⟨_, hma⟩ ↦ by cases hma; exact ⟨Sum.inl x, hv, rfl⟩)
      (fun ⟨_, hmb⟩ ↦ by cases hmb; exact ⟨Sum.inr x, hv, rfl⟩)
  let φ : Fin 4 ≃ ↥U :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← card_map (injPair hab), hU, hS])).symm
  let ψ := djPairEquiv r p q ha hb; let g := fun t : Fin 4 ↦ (φ t).1
  have hginj : Function.Injective g := Subtype.val_injective.comp φ.injective
  by_contra hnot; push Not at hnot
  refine not_embeds_complete_four_debiasioJiang (6 ^ r * p) (embeds_iff.mpr
    ⟨ψ ∘ g, isEmbed_iff.mpr ⟨ψ.injective.comp hginj, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩)
  have hfU : e₀.image g ⊆ U := fun u hu ↦ by rcases mem_image.mp hu with ⟨t, _, rfl⟩; exact (φ t).2
  let e := (e₀.image g).map (injPair hab); have heS : e ⊆ S := hU ▸ map_subset_map.mpr hfU
  have he3 : e.card = 3 := by
    rw [card_map, card_image_of_injective _ hginj]; exact mem_edges_complete.mp he₀
  have hlea : #(e.filter fun v ↦ v.1 = a) ≤ 2 := hca ▸ card_le_card (filter_subset_filter _ heS)
  have hleb : #(e.filter fun v ↦ v.1 = b) ≤ 2 := hcb ▸ card_le_card (filter_subset_filter _ heS)
  have hd : Disjoint (e.filter fun v ↦ v.1 = a) (e.filter fun v ↦ v.1 = b) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)
  have hes : #(e.filter fun v ↦ v.1 = a) + #(e.filter fun v ↦ v.1 = b) = 3 := by
    rw [← card_union_of_disjoint hd, ← he3]
    refine congrArg card (Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
      fun v hv ↦ ?_)
    have hvS := heS hv; rw [← hSeq, mem_union, mem_filter, mem_filter] at hvS
    exact hvS.elim (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨hv, h.2⟩))
      (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨hv, h.2⟩))
  have himg : e.image Sigma.fst = {a, b} := by
    rcases (by omega : #(e.filter fun v ↦ v.1 = a) = 2 ∧ #(e.filter fun v ↦ v.1 = b) = 1 ∨
        #(e.filter fun v ↦ v.1 = b) = 2 ∧ #(e.filter fun v ↦ v.1 = a) = 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact image_fst_of_two_one he3 hab h1 h2
    · rw [pair_comm]; exact image_fst_of_two_one he3 hab.symm h1 h2
  rcases mem_image.mp (hmemDJ himg (hnot e (mem_powersetCard.mpr ⟨heS, he3⟩))) with ⟨f', hf', hEq⟩
  have hf'_eq : e₀.image g = f' := (Finset.map_injective (injPair hab) hEq).symm
  have himg' : (e₀.image (ψ ∘ g)).image ψ.symm ∈
      ((debiasioJiang (6 ^ r * p)).mapEquiv ψ.symm).edges := by
    rw [image_image]; simpa [Function.comp_def, ψ, djPairHypergraph, hf'_eq] using hf'
  exact image_mem_mapEquiv_edges_iff.mp himg'

private lemma part_pair_miss_two_two {r p q : ℕ} {i j : PartIdx} (hij : i ≠ j)
    {S : Finset (BlockVertex r p q)} (hS : S.card = 4)
    (hci : #(S.filter fun v ↦ v.1 = i) = 2) (hcj : #(S.filter fun v ↦ v.1 = j) = 2) :
    ∃ e ∈ S.powersetCard 3, e ∉ (extremalK53Minus r p q).edges := by
  have hpair2 : ∀ x ∈ ({i, j} : Finset PartIdx), #(S.filter fun v ↦ v.1 = x) = 2 := fun x hx ↦
    (mem_insert.mp hx).elim (fun h ↦ h ▸ hci) (fun h ↦ (mem_singleton.mp h) ▸ hcj)
  by_cases h01 : ({i, j} : Finset PartIdx) = {0, 1}
  · refine dj_pair_miss_two_two (a := 0) (b := 1) (by decide) rfl rfl hS
      (hpair2 0 (h01 ▸ by simp)) (hpair2 1 (h01 ▸ by simp)) fun {e} himg heE ↦ ?_
    rcases (mem_edges_of_image_fst_pair (by decide) himg).mp heE with hsk | hdj | h34
    · rcases image_fst_edgesSkew hsk with ⟨a, b, hab, hEq⟩
      exact absurd (hEq.symm.trans himg) (allowedSkew_not_dj a b hab).1
    · exact hdj
    · exact absurd ((image_fst_edgesDJ34 h34).symm.trans himg) (by decide)
  · by_cases h34 : ({i, j} : Finset PartIdx) = {3, 4}
    · refine dj_pair_miss_two_two (a := 3) (b := 4) (by decide) rfl rfl hS
        (hpair2 3 (h34 ▸ by simp)) (hpair2 4 (h34 ▸ by simp)) fun {e} himg heE ↦ ?_
      rcases (mem_edges_of_image_fst_pair (by decide) himg).mp heE with hsk | hdj | h34'
      · rcases image_fst_edgesSkew hsk with ⟨a, b, hab, hEq⟩
        exact absurd (hEq.symm.trans himg) (allowedSkew_not_dj a b hab).2
      · exact absurd ((image_fst_edgesDJ01 hdj).symm.trans himg) (by decide)
      · exact h34'
    · have hbuild : ∀ (a b : PartIdx), a ≠ b → #(S.filter fun v ↦ v.1 = a) = 2 →
          #(S.filter fun v ↦ v.1 = b) = 2 → canHostTwoOne a b = false →
          ∃ e ∈ S.powersetCard 3, e ∉ (extremalK53Minus r p q).edges := by
        intro a b hab hca hcb hfalse; rcases card_eq_two.mp hca with ⟨x₁, x₂, hx12, hxa⟩
        rcases card_pos.mp (by rw [hcb]; omega) with ⟨y, hy⟩
        rcases mem_filter.mp hy with ⟨hyS, hyb⟩
        rcases mem_filter.mp (hxa ▸ mem_insert_self x₁ {x₂}) with ⟨hx₁S, hx₁a⟩
        rcases mem_filter.mp (hxa ▸ mem_insert_of_mem (mem_singleton_self x₂)) with ⟨hx₂S, hx₂a⟩
        exact ⟨{x₁, x₂, y}, mem_powersetCard.mpr ⟨triple_subset hx₁S hx₂S hyS,
          card_triple_two_one hx12 hx₁a hx₂a hyb hab⟩, fun he ↦ Bool.false_ne_true
            (hfalse ▸ canHostTwoOne_of_mem_edges hx12 hx₁a hx₂a hyb hab he)⟩
      rcases canHostTwoOne_false_of_non_dj i j hij h01 h34 with h | h
      · exact hbuild i j hij hci hcj h
      · exact hbuild j i hij.symm hcj hci h
private lemma miss_on_quad {r p q : ℕ} {i j : PartIdx} (hij : i ≠ j)
    {a₁ a₂ b₁ b₂ : BlockVertex r p q} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (ha₁ : a₁.1 = i) (ha₂ : a₂.1 = i) (hb₁ : b₁.1 = j) (hb₂ : b₂.1 = j) :
    ∃ e ⊆ ({a₁, a₂, b₁, b₂} : Finset _), e.card = 3 ∧ e ∉ (extremalK53Minus r p q).edges := by
  let S : Finset (BlockVertex r p q) := {a₁, a₂, b₁, b₂}
  have hgei : 2 ≤ #(S.filter fun v ↦ v.1 = i) := (card_pair ha) ▸ card_le_card
    (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨by simp [S], ha₁⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [S], ha₂⟩)⟩)
  have hgej : 2 ≤ #(S.filter fun v ↦ v.1 = j) := (card_pair hb) ▸ card_le_card
    (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨by simp [S], hb₁⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [S], hb₂⟩)⟩)
  have hsum : #(S.filter fun v ↦ v.1 = i) + #(S.filter fun v ↦ v.1 = j) ≤ S.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2))]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hle4 : S.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))
  rcases part_pair_miss_two_two (S := S) hij (by omega) (by omega) (by omega) with ⟨e, heS, henot⟩
  exact ⟨e, (mem_powersetCard.mp heS).1, (mem_powersetCard.mp heS).2, henot⟩
private lemma two_le_card_missing_of_two {V : Type*} [DecidableEq V]
    {D : Finset V} {E : Finset (Finset V)} {e₁ e₂ : Finset V}
    (he₁sub : e₁ ⊆ D) (he₁card : e₁.card = 3) (he₁not : e₁ ∉ E)
    (he₂sub : e₂ ⊆ D) (he₂card : e₂.card = 3) (he₂not : e₂ ∉ E) (hne : e₁ ≠ e₂) :
    2 ≤ #(D.powersetCard 3 \ E) := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ D.powersetCard 3 \ E := fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    exact he.elim (fun h ↦ h ▸ mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨he₁sub, he₁card⟩, he₁not⟩)
      (fun h ↦ h ▸ mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨he₂sub, he₂card⟩, he₂not⟩)
  exact (by rw [card_pair hne] : 2 = #({e₁, e₂} : Finset _)).trans_le (card_le_card hsub)
private lemma card_of_mem_forbiddenTriples : ∀ t ∈ forbiddenTriples, t.card = 3 := by decide
private lemma exists_two_forbidden_of_erase : ∀ m₀ : PartIdx,
    ∃ t₁ ∈ forbiddenTriples, ∃ t₂ ∈ forbiddenTriples, t₁ ≠ t₂ ∧ m₀ ∉ t₁ ∧ m₀ ∉ t₂ := by decide
private lemma two_missing_of_forbidden_parts {r p q : ℕ} {D : Finset (BlockVertex r p q)}
    {v₁ v₂ u w : BlockVertex r p q} {i a b : PartIdx}
    (hv₁D : v₁ ∈ D) (hv₂D : v₂ ∈ D) (huD : u ∈ D) (hwD : w ∈ D)
    (hv : v₁ ≠ v₂) (hv₁ : v₁.1 = i) (hv₂ : v₂.1 = i) (hu : u.1 = a) (hw : w.1 = b)
    (hia : i ≠ a) (hib : i ≠ b) (hforb : ({i, a, b} : Finset PartIdx) ∈ forbiddenTriples) :
    2 ≤ #(D.powersetCard 3 \ (extremalK53Minus r p q).edges) := by
  have hp3 : ({i, a, b} : Finset PartIdx).card = 3 := card_of_mem_forbiddenTriples _ hforb
  have hmk : ∀ v : BlockVertex r p q, v ∈ D → v.1 = i →
      ({v, u, w} : Finset _) ⊆ D ∧ ({v, u, w} : Finset _).card = 3 ∧
        ({v, u, w} : Finset _) ∉ (extremalK53Minus r p q).edges := fun v hvD hvi ↦ by
    have himg : ({v, u, w} : Finset _).image Sigma.fst = {i, a, b} := by simp [hvi, hu, hw]
    have hc3 : ({v, u, w} : Finset _).card = 3 := le_antisymm
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)) (hp3 ▸ himg ▸ card_image_le)
    exact ⟨triple_subset hvD huD hwD, hc3,
      fun he ↦ ((mem_edges_of_card_parts_eq_three hc3 (himg ▸ hp3)).mp he) (himg ▸ hforb)⟩
  rcases hmk v₁ hv₁D hv₁ with ⟨h1s, h1c, h1n⟩; rcases hmk v₂ hv₂D hv₂ with ⟨h2s, h2c, h2n⟩
  refine two_le_card_missing_of_two h1s h1c h1n h2s h2c h2n fun hEq ↦ ?_
  have hm : v₁ ∈ ({v₂, u, w} : Finset _) := hEq ▸ mem_insert_self v₁ {u, w}
  simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h
  · exact hv h
  · exact hia (hv₁.symm.trans (congrArg Sigma.fst h |>.trans hu))
  · exact hib (hv₁.symm.trans (congrArg Sigma.fst h |>.trans hw))
private lemma caseD_asymm {r p q : ℕ} {D : Finset (BlockVertex r p q)}
    {v₁ v₂ wa wb v₅ : BlockVertex r p q} {i a b : PartIdx}
    (hv₁D : v₁ ∈ D) (hv₂D : v₂ ∈ D) (hwaD : wa ∈ D) (hwbD : wb ∈ D) (hv₅D : v₅ ∈ D)
    (hv : v₁ ≠ v₂) (hv₁ : v₁.1 = i) (hv₂ : v₂.1 = i) (hwa : wa.1 = a) (hwb : wb.1 = b)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hv₅not : v₅ ∉ ({v₁, v₂, wa, wb} : Finset (BlockVertex r p q)))
    (hea : ({v₁, v₂, wa} : Finset _) ∈ (extremalK53Minus r p q).edges)
    (heb : ({v₁, v₂, wb} : Finset _) ∉ (extremalK53Minus r p q).edges) :
    2 ≤ #(D.powersetCard 3 \ (extremalK53Minus r p q).edges) := by
  have hhost_a := canHostTwoOne_of_mem_edges hv hv₁ hv₂ hwa hia hea
  have hebs := triple_subset hv₁D hv₂D hwbD; have hebc := card_triple_two_one hv hv₁ hv₂ hwb hib
  simp only [mem_insert, mem_singleton, not_or] at hv₅not
  rcases hv₅not with ⟨hv₅1, hv₅2, hv₅a, hv₅b⟩
  have hnot3 : v₅ ∉ ({v₁, v₂, wb} : Finset _) := by simp [hv₅1, hv₅2, hv₅b]
  by_cases h5a : v₅.1 = a
  · rcases miss_on_quad hia hv (Ne.symm hv₅a) hv₁ hv₂ hwa h5a with ⟨e', he'sub, he'3, he'not⟩
    have hSD : ({v₁, v₂, wa, v₅} : Finset _) ⊆ D :=
      insert_subset_iff.mpr ⟨hv₁D, triple_subset hv₂D hwaD hv₅D⟩
    refine two_le_card_missing_of_two (he'sub.trans hSD) he'3 he'not hebs hebc heb fun hEq ↦ ?_
    have hm : wb ∈ ({v₁, v₂, wa, v₅} : Finset _) := he'sub (hEq ▸ by simp)
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h | h
    · exact hib (hv₁.symm.trans (congrArg Sigma.fst h.symm |>.trans hwb))
    · exact hib (hv₂.symm.trans (congrArg Sigma.fst h.symm |>.trans hwb))
    · exact hab (hwa.symm.trans (congrArg Sigma.fst h.symm |>.trans hwb))
    · exact hv₅b h.symm
  · by_cases h5i : v₅.1 = i
    · have he'c := card_triple_two_one (Ne.symm hv₅1) hv₁ h5i hwb hib
      by_cases he' : ({v₁, v₅, wb} : Finset _) ∈ (extremalK53Minus r p q).edges
      · exact two_missing_of_forbidden_parts hv₁D hv₂D hwaD hwbD hv hv₁ hv₂ hwa hwb hia hib
          (forbidden_of_canHostTwoOne_pair i a b hia hib hab hhost_a
            (canHostTwoOne_of_mem_edges (Ne.symm hv₅1) hv₁ h5i hwb hib he'))
      · exact two_le_card_missing_of_two (triple_subset hv₁D hv₅D hwbD) he'c he' hebs hebc heb
          (fun hEq ↦ hnot3 (hEq ▸ by simp))
    · have he'c : ({v₁, v₂, v₅} : Finset _).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv, Ne.symm hv₅1]), card_pair (Ne.symm hv₅2)]
      by_cases he' : ({v₁, v₂, v₅} : Finset _) ∈ (extremalK53Minus r p q).edges
      · exact two_missing_of_forbidden_parts hv₁D hv₂D hwaD hv₅D hv hv₁ hv₂ hwa rfl
          hia (Ne.symm h5i) (forbidden_of_canHostTwoOne_pair i a v₅.1 hia (Ne.symm h5i)
            (Ne.symm h5a) hhost_a (canHostTwoOne_of_mem_edges hv hv₁ hv₂ rfl (Ne.symm h5i) he'))
      · exact two_le_card_missing_of_two (triple_subset hv₁D hv₂D hv₅D) he'c he' hebs hebc heb
          (fun hEq ↦ hnot3 (hEq ▸ by simp))

/-- Every `5`-subset of `BlockVertex r p q` misses at least two hyperedges of
`extremalK53Minus r p q`. -/
theorem miss_two_extremalK53Minus (r p q : ℕ) (D : Finset (BlockVertex r p q)) (hD : D.card = 5) :
    2 ≤ #(D.powersetCard 3 \ (extremalK53Minus r p q).edges) := by
  by_cases hA : ∃ i : PartIdx, 4 ≤ #(D.filter fun v ↦ v.1 = i)
  · rcases hA with ⟨i, hi4⟩; rcases exists_subset_card_eq hi4 with ⟨T, hTsub, hT4⟩
    let U : Finset (PartBlock r p q i) := univ.filter fun x ↦ injPart i x ∈ T
    have hUmap : U.map (injPart i) = T := by
      ext ⟨m, x⟩; simp only [U, mem_map, mem_filter, mem_univ, true_and]
      refine ⟨by rintro ⟨y, hy, hEq⟩; exact hEq ▸ hy, fun hvT ↦ ?_⟩
      cases (mem_filter.mp (hTsub hvT)).2; exact ⟨x, hvT, rfl⟩
    have hmiss := miss_two_partHypergraph r p q i U (by rw [← card_map (injPart i), hUmap, hT4])
    rw [← card_image_of_injective _ (Finset.map_injective (injPart i))] at hmiss
    refine hmiss.trans (card_le_card fun e he ↦ ?_)
    rcases mem_image.mp he with ⟨f, hf, rfl⟩; rcases mem_sdiff.mp hf with ⟨hf3, hfnot⟩
    rcases mem_powersetCard.mp hf3 with ⟨hfU, hfcard⟩
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨(map_subset_map.mpr hfU).trans (hUmap.trans_subset (hTsub.trans (filter_subset _ _))),
        by rw [card_map, hfcard]⟩, fun hmem ↦ hfnot (mem_edges_of_same_part.mp hmem)⟩
  · by_cases hB : ∃ i j : PartIdx,
        i ≠ j ∧ #(D.filter fun v ↦ v.1 = i) = 3 ∧ #(D.filter fun v ↦ v.1 = j) = 2
    · rcases hB with ⟨i, j, hij, hci, hcj⟩
      rcases card_eq_three.mp hci with ⟨x₁, x₂, x₃, hx12, hx13, hx23, hX⟩
      rcases card_eq_two.mp hcj with ⟨y₁, y₂, hy12, hY⟩
      have hxmem : ∀ x ∈ ({x₁, x₂, x₃} : Finset _), x ∈ D ∧ x.1 = i :=
        fun x hx ↦ mem_filter.mp (hX ▸ hx)
      rcases mem_filter.mp (hY ▸ mem_insert_self y₁ {y₂}) with ⟨hy₁D, hy₁j⟩
      rcases mem_filter.mp (hY ▸ mem_insert_of_mem (mem_singleton_self y₂)) with ⟨hy₂D, hy₂j⟩
      rcases miss_on_quad hij hx23 hy12 (hxmem x₂ (by simp)).2 (hxmem x₃ (by simp)).2 hy₁j hy₂j
        with ⟨e₁, he₁sub, he₁c, he₁not⟩
      rcases miss_on_quad hij hx13 hy12 (hxmem x₁ (by simp)).2 (hxmem x₃ (by simp)).2 hy₁j hy₂j
        with ⟨e₂, he₂sub, he₂c, he₂not⟩
      rcases miss_on_quad hij hx12 hy12 (hxmem x₁ (by simp)).2 (hxmem x₂ (by simp)).2 hy₁j hy₂j
        with ⟨e₃, he₃sub, he₃c, he₃not⟩
      have hQD : ∀ u v : BlockVertex r p q, u ∈ ({x₁, x₂, x₃} : Finset _) →
          v ∈ ({x₁, x₂, x₃} : Finset _) → ({u, v, y₁, y₂} : Finset _) ⊆ D :=
        fun u v hu hv ↦ insert_subset_iff.mpr ⟨(hxmem u hu).1,
          triple_subset (hxmem v hv).1 hy₁D hy₂D⟩
      have hnotall : ¬ (e₁ = e₂ ∧ e₂ = e₃) := by
        rintro ⟨h12, h23⟩
        have hsubY : e₁ ⊆ {y₁, y₂} := fun w hw ↦ by
          have hw1 := he₁sub hw; have hw2 := he₂sub (h12 ▸ hw)
          have hw3 := he₃sub ((h12.trans h23) ▸ hw)
          simp only [mem_insert, mem_singleton] at hw1 hw2 hw3 ⊢
          rcases hw1 with rfl | rfl | h | h
          · exact hw2.elim (fun h ↦ absurd h.symm hx12) (fun h ↦ h.elim (fun h ↦ absurd h hx23) id)
          · exact hw3.elim (fun h ↦ absurd h.symm hx13)
              (fun h ↦ h.elim (fun h ↦ absurd h.symm hx23) id)
          · exact Or.inl h
          · exact Or.inr h
        have hle := (card_le_card hsubY).trans card_le_two; omega
      by_cases h12 : e₁ = e₂
      · exact two_le_card_missing_of_two (he₂sub.trans (hQD x₁ x₃ (by simp) (by simp))) he₂c he₂not
          (he₃sub.trans (hQD x₁ x₂ (by simp) (by simp))) he₃c he₃not (fun h ↦ hnotall ⟨h12, h⟩)
      · exact two_le_card_missing_of_two (he₁sub.trans (hQD x₂ x₃ (by simp) (by simp))) he₁c he₁not
          (he₂sub.trans (hQD x₁ x₃ (by simp) (by simp))) he₂c he₂not h12
    · by_cases hC : (D.image Sigma.fst).card = 5
      · have hinj : Set.InjOn Sigma.fst (D : Set (BlockVertex r p q)) :=
          Finset.injOn_of_card_image_eq (hC.trans hD.symm)
        rcases card_eq_one.mp (show ((univ : Finset PartIdx) \ D.image Sigma.fst).card = 1 by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hC]) with ⟨m₀, hm₀⟩
        have hmem_of_ne : ∀ m : PartIdx, m ≠ m₀ → m ∈ D.image Sigma.fst := fun m hm ↦ by
          by_contra hnot; exact hm (mem_singleton.mp (hm₀ ▸ mem_sdiff.mpr ⟨mem_univ m, hnot⟩))
        rcases exists_two_forbidden_of_erase m₀ with ⟨t₁, ht₁, t₂, ht₂, ht12, hm₀1, hm₀2⟩
        let liftT := fun t : Finset PartIdx ↦ D.filter fun v ↦ v.1 ∈ t
        have hlift : ∀ t ∈ forbiddenTriples, m₀ ∉ t →
            liftT t ⊆ D ∧ (liftT t).image Sigma.fst = t ∧ (liftT t).card = 3 ∧
              liftT t ∉ (extremalK53Minus r p q).edges := fun t ht hm₀t ↦ by
          have himg : (liftT t).image Sigma.fst = t := by
            ext m; dsimp only [liftT]; simp only [mem_image, mem_filter]
            refine ⟨fun ⟨_, ⟨_, hmt⟩, hvm⟩ ↦ hvm ▸ hmt, fun hmt ↦ ?_⟩
            rcases mem_image.mp (hmem_of_ne m (fun h ↦ hm₀t (h ▸ hmt))) with ⟨v, hvD, hvm⟩
            exact ⟨v, ⟨hvD, hvm.symm ▸ hmt⟩, hvm⟩
          have hc3 : (liftT t).card = 3 := by
            rw [← card_image_of_injOn (hinj.mono (filter_subset _ D)), himg]
            exact card_of_mem_forbiddenTriples t ht
          refine ⟨filter_subset _ D, himg, hc3, fun he ↦ ?_⟩
          have hnot := (mem_edges_of_card_parts_eq_three hc3
            (by rw [himg]; exact card_of_mem_forbiddenTriples t ht)).mp he
          rw [himg] at hnot; exact hnot ht
        rcases hlift t₁ ht₁ hm₀1 with ⟨h1s, h1i, h1c, h1n⟩
        rcases hlift t₂ ht₂ hm₀2 with ⟨h2s, h2i, h2c, h2n⟩
        exact two_le_card_missing_of_two h1s h1c h1n h2s h2c h2n
          (fun hEq ↦ ht12 (h1i.symm.trans (congrArg (Finset.image Sigma.fst) hEq |>.trans h2i)))
      · push Not at hA hB
        have hfib : ∑ m ∈ D.image Sigma.fst, #(D.filter fun v ↦ v.1 = m) = 5 :=
          (card_eq_sum_card_fiberwise (fun v hv ↦ mem_image_of_mem Sigma.fst hv)).symm.trans hD
        have hex2 : ∃ i : PartIdx, 2 ≤ #(D.filter fun v ↦ v.1 = i) := by
          by_contra hall1; push Not at hall1
          have hle5 : 5 ≤ ∑ _ ∈ D.image Sigma.fst, 1 :=
            hfib ▸ sum_le_sum fun m _ ↦ Nat.lt_succ_iff.mp (hall1 m)
          rw [sum_const, smul_eq_mul, mul_one] at hle5
          exact hC (le_antisymm (hD ▸ card_image_le) hle5)
        rcases hex2 with ⟨i, hi2⟩
        have hi_mem : i ∈ D.image Sigma.fst := by
          rcases card_pos.mp (by omega : 0 < #(D.filter fun v ↦ v.1 = i)) with ⟨v, hv⟩
          exact mem_image.mpr ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
        have himg_ge3 : 3 ≤ (D.image Sigma.fst).card := by
          by_contra hlt3
          rcases Nat.lt_or_eq_of_le (by omega : (D.image Sigma.fst).card ≤ 2) with hlt2 | heq2
          · have hle3 : 5 ≤ ∑ _ ∈ D.image Sigma.fst, 3 :=
              hfib ▸ sum_le_sum fun m _ ↦ Nat.lt_succ_iff.mp (hA m)
            rw [sum_const, smul_eq_mul] at hle3; omega
          · rcases card_eq_two.mp heq2 with ⟨a, b, hab, hab_eq⟩
            rw [hab_eq, sum_pair hab] at hfib; have := hA a; have := hA b
            by_cases hca3 : #(D.filter fun v ↦ v.1 = a) = 3
            · exact hB a b hab hca3 (by omega)
            · exact hB b a hab.symm (by omega) (by omega)
        rcases Finset.one_lt_card.mp (show 1 < ((D.image Sigma.fst).erase i).card by
          rw [card_erase_of_mem hi_mem]; omega) with ⟨j, hj_mem, k, hk_mem, hjk⟩
        have hij : i ≠ j := (mem_erase.mp hj_mem).1.symm
        have hik : i ≠ k := (mem_erase.mp hk_mem).1.symm
        rcases Finset.one_lt_card.mp (by omega : 1 < #(D.filter fun v ↦ v.1 = i)) with
          ⟨v₁, hv₁f, v₂, hv₂f, hv12⟩
        rcases mem_image.mp (mem_erase.mp hj_mem).2 with ⟨v₃, hv₃D, hv₃j⟩
        rcases mem_image.mp (mem_erase.mp hk_mem).2 with ⟨v₄, hv₄D, hv₄k⟩
        rcases mem_filter.mp hv₁f with ⟨hv₁D, hv₁i⟩; rcases mem_filter.mp hv₂f with ⟨hv₂D, hv₂i⟩
        have hQle4 : ({v₁, v₂, v₃, v₄} : Finset (BlockVertex r p q)).card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))
        have hsdiff_pos : 0 < (D \ {v₁, v₂, v₃, v₄}).card := by
          have := le_card_sdiff ({v₁, v₂, v₃, v₄} : Finset _) D; omega
        rcases card_pos.mp hsdiff_pos with ⟨v₅, hv₅⟩; rcases mem_sdiff.mp hv₅ with ⟨hv₅D, hv₅not⟩
        by_cases he3 : ({v₁, v₂, v₃} : Finset _) ∈ (extremalK53Minus r p q).edges
        · by_cases he4 : ({v₁, v₂, v₄} : Finset _) ∈ (extremalK53Minus r p q).edges
          · exact two_missing_of_forbidden_parts hv₁D hv₂D hv₃D hv₄D hv12 hv₁i hv₂i hv₃j hv₄k
              hij hik (forbidden_of_canHostTwoOne_pair i j k hij hik hjk
                (canHostTwoOne_of_mem_edges hv12 hv₁i hv₂i hv₃j hij he3)
                (canHostTwoOne_of_mem_edges hv12 hv₁i hv₂i hv₄k hik he4))
          · exact caseD_asymm hv₁D hv₂D hv₃D hv₄D hv₅D hv12 hv₁i hv₂i hv₃j hv₄k
              hij hik hjk hv₅not he3 he4
        · by_cases he4 : ({v₁, v₂, v₄} : Finset _) ∈ (extremalK53Minus r p q).edges
          · have hv₅not' : v₅ ∉ ({v₁, v₂, v₄, v₃} : Finset _) := fun hm ↦ hv₅not (by
              simp only [mem_insert, mem_singleton] at hm ⊢
              exact hm.elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inl)
                (fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl))))
            exact caseD_asymm hv₁D hv₂D hv₄D hv₃D hv₅D hv12 hv₁i hv₂i hv₄k hv₃j
              hik hij hjk.symm hv₅not' he4 he3
          · refine two_le_card_missing_of_two (triple_subset hv₁D hv₂D hv₃D)
              (card_triple_two_one hv12 hv₁i hv₂i hv₃j hij) he3 (triple_subset hv₁D hv₂D hv₄D)
              (card_triple_two_one hv12 hv₁i hv₂i hv₄k hik) he4 fun hEq ↦ hjk ?_
            have himg := congrArg (Finset.image Sigma.fst) hEq
            simp only [image_insert, image_singleton, hv₁i, hv₂i, hv₃j, hv₄k, insert_idem] at himg
            have hj_in : j ∈ ({i, k} : Finset PartIdx) := himg ▸ by simp
            exact (mem_insert.mp hj_in).elim (fun h ↦ absurd h.symm hij) mem_singleton.mp

/-- The six-part hypergraph `extremalK53Minus r p q` is `K_5^{(3)-}`-free for all `r, p, q : ℕ`. -/
theorem not_embeds_completeMinusEdge_five_extremalK53Minus (r p q : ℕ) :
    ¬ (completeMinusEdge 3 5).Embeds (extremalK53Minus r p q) :=
  not_embeds_completeMinusEdge_of_miss_two (miss_two_extremalK53Minus r p q)

end ExtremalK53Minus

end Papers.arxiv_2410_08921
