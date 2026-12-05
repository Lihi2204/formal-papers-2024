module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.IntroResults
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Diameter-2 Helpers and Lemma `co2` for `(n - t)`-Regular Graphs

Formalizes Section 2.2 (`advance.tex:228-252`, `\label{co2}`) of Bustan, Salman, and Putri
(`arXiv:2403.06004v1`):

1. Diameter-`2`, connectivity, and automatic rainbow-vertex coloring helpers
   (`isRainbowVertexColoring_of_ediam_le_two`,
   `isRainbowVertexColoring_of_isRegularOfDegree_sub`) for `(n - t)`-regular graphs satisfying
   `2 * t ≤ n + 1`.
2. Color-code entry `1`/`2` characterizations on diameter-`2` graphs.
3. Lemma `co2` (`co2_part1`, `co2_part2`, `co2_part3`, `co2_for_coloring`, and `co2`) bounding
   entries equal to `2` per rainbow code, color-class sizes, and vertices at distance `2` from a
   color class.
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

/-! ### 1. Diameter-2 and Rainbow-Vertex Helpers for `(n - t)`-Regular Graphs -/

section RegularDiamTwo

private lemma ncard_neighborSet_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (v : V) : (G.neighborSet v).ncard = G.degree v := by
  simp [ncard_neighborSet]

/-- In any finite locally-finite simple graph, every vertex degree is strictly less than the
order of the vertex type. -/
theorem degree_lt_card_of_locallyFinite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (v : V) : G.degree v < Fintype.card V := by
  have hsub : G.neighborSet v ⊆ ({v}ᶜ : Set V) := fun u hu hmem ↦ by
    simp only [Set.mem_singleton_iff] at hmem
    exact G.ne_of_adj hu hmem.symm
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_neighborSet_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- The number of non-neighbors of `v` (other than `v` itself) in a finite simple graph equals
`Fintype.card V - 1 - G.degree v`. -/
theorem ncard_nonneighbors_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (v : V) : ({u : V | u ≠ v ∧ ¬ G.Adj v u}).ncard = Fintype.card V - 1 - G.degree v := by
  classical
  have hsub : G.neighborSet v ⊆ ({v}ᶜ : Set V) := fun u hu hmem ↦ by
    simp only [Set.mem_singleton_iff] at hmem
    exact G.ne_of_adj hu hmem.symm
  have heq : {u : V | u ≠ v ∧ ¬ G.Adj v u} = ({v}ᶜ : Set V) \ G.neighborSet v := by
    ext u
    simp [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff, mem_neighborSet]
  rw [heq, Set.ncard_sdiff hsub (Set.toFinite _), ncard_neighborSet_eq, Set.ncard_compl,
    Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- Every `(n - t)`-regular graph on `n` vertices with `2 * t ≤ n + 1` has extended diameter at
most `2`. -/
theorem ediam_le_two_of_isRegularOfDegree_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {n t : ℕ}
    (hcard : Fintype.card V = n) (h2t : 2 * t ≤ n + 1)
    (hreg : G.IsRegularOfDegree (n - t)) : G.ediam ≤ 2 := by
  classical
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · have h2n : 2 ≤ n := by
        rw [← hcard]
        exact Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
      have hU : ({u, v}ᶜ : Set V).ncard = n - 2 := by
        rw [Set.ncard_compl, Set.ncard_pair huv, Nat.card_eq_fintype_card, hcard]
      have hsub_u : G.neighborSet u ⊆ ({u, v}ᶜ : Set V) := fun w hw hmem ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact G.ne_of_adj hw rfl
        · exact hadj hw
      have hsub_v : G.neighborSet v ⊆ ({u, v}ᶜ : Set V) := fun w hw hmem ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hadj hw.symm
        · exact G.ne_of_adj hw rfl
      have hne_inter : (G.neighborSet u ∩ G.neighborSet v).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) :=
          Set.disjoint_iff_inter_eq_empty.mpr hemp
        have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        have hle := Set.ncard_le_ncard (Set.union_subset hsub_u hsub_v) (Set.toFinite _)
        rw [hU, hsum, ncard_neighborSet_eq, ncard_neighborSet_eq, hreg u, hreg v] at hle
        omega
      obtain ⟨w, hwu, hwv⟩ := hne_inter
      have hwu' : G.Adj u w := (mem_neighborSet G u w).mp hwu
      have hwv' : G.Adj w v := ((mem_neighborSet G v w).mp hwv).symm
      have hlen : ((Walk.cons hwu' (Walk.cons hwv' Walk.nil)).length : ℕ∞) = 2 := by simp
      exact (edist_le (Walk.cons hwu' (Walk.cons hwv' Walk.nil))).trans_eq hlen

/-- Every `(n - t)`-regular graph on `n ≥ 1` vertices with `2 * t ≤ n + 1` is connected. -/
theorem connected_of_isRegularOfDegree_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {n t : ℕ}
    (hcard : Fintype.card V = n) (hn : 1 ≤ n) (h2t : 2 * t ≤ n + 1)
    (hreg : G.IsRegularOfDegree (n - t)) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hed := ediam_le_two_of_isRegularOfDegree_sub hcard h2t hreg
  exact G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hed)

/-- Every `(n - t)`-regular graph on `n` vertices with `2 ≤ t` and `2 * t ≤ n + 1` has extended
diameter `2`. -/
theorem ediam_eq_two_of_isRegularOfDegree_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {n t : ℕ}
    (hcard : Fintype.card V = n) (ht : 2 ≤ t) (h2t : 2 * t ≤ n + 1)
    (hreg : G.IsRegularOfDegree (n - t)) : G.ediam = 2 := by
  have hn3 : 3 ≤ n := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hed : G.ediam ≤ 2 := ediam_le_two_of_isRegularOfDegree_sub hcard h2t hreg
  have hne0 : G.ediam ≠ 0 := G.ediam_ne_zero
  have hne1 : G.ediam ≠ 1 := by
    intro h1
    have htop : G = ⊤ := G.ediam_eq_one.mp h1
    obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    have hdeg := hreg v
    have hdeg_top : G.degree v = n - 1 := by
      rw [← ncard_neighborSet_eq, htop, neighborSet_top, Set.ncard_compl, Set.ncard_singleton,
        Nat.card_eq_fintype_card, hcard]
    omega
  exact le_antisymm hed (Order.add_one_le_of_lt (lt_of_le_of_ne
    (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)) hne1.symm))

/-- Every `(n - t)`-regular graph on `n` vertices with `2 ≤ t` and `2 * t ≤ n + 1` has diameter
`2`. -/
theorem diam_eq_two_of_isRegularOfDegree_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {n t : ℕ}
    (hcard : Fintype.card V = n) (ht : 2 ≤ t) (h2t : 2 * t ≤ n + 1)
    (hreg : G.IsRegularOfDegree (n - t)) : G.diam = 2 := by
  rw [SimpleGraph.diam, ediam_eq_two_of_isRegularOfDegree_sub hcard ht h2t hreg]
  rfl

/-- Every vertex coloring of a graph with extended diameter at most `2` is automatically a
rainbow-vertex coloring. -/
theorem isRainbowVertexColoring_of_ediam_le_two {V α : Type*} {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) (c : V → α) : G.IsRainbowVertexColoring c :=
  SimpleGraph.isRainbowVertexColoring_of_ediam_le_two hd c

/-- Every vertex coloring of an `(n - t)`-regular graph on `n` vertices with `2 * t ≤ n + 1` is
a rainbow-vertex coloring. -/
theorem isRainbowVertexColoring_of_isRegularOfDegree_sub {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {n t : ℕ}
    (hcard : Fintype.card V = n) (h2t : 2 * t ≤ n + 1)
    (hreg : G.IsRegularOfDegree (n - t)) (c : V → α) : G.IsRainbowVertexColoring c :=
  SimpleGraph.isRainbowVertexColoring_of_ediam_le_two
    (ediam_le_two_of_isRegularOfDegree_sub hcard h2t hreg) c

private lemma colorCode_le_two_of_ediam_le_two {V α : Type*} {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) (c : V → α) (v : V) {a : α} (ha : a ∈ Set.range c) :
    G.colorCode c v a ≤ 2 := by
  obtain ⟨u, hu⟩ := ha
  rw [colorCode_apply]
  exact (colorClassEDist_le_edist hu).trans (edist_le_ediam.trans hd)

/-- On a graph of extended diameter at most `2`, every off-vertex color-code entry for an
occurring color equals `1` or `2`. -/
theorem colorCode_eq_one_or_two_of_ne {V α : Type*} {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) (c : V → α) (v : V) {a : α} (ha : a ∈ Set.range c) (hne : c v ≠ a) :
    G.colorCode c v a = 1 ∨ G.colorCode c v a = 2 := by
  have h1 : (1 : ℕ∞) ≤ G.colorCode c v a := by
    rw [colorCode_apply]
    exact one_le_colorClassEDist_of_ne hne
  have h2 : G.colorCode c v a ≤ 2 := colorCode_le_two_of_ediam_le_two hd c v ha
  rcases eq_or_lt_of_le h2 with h | h
  · exact Or.inr h
  · left
    have hle1 : G.colorCode c v a ≤ 1 :=
      (ENat.lt_add_one_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mp
        (h.trans_eq (by decide : (2 : ℕ∞) = 1 + 1))
    exact le_antisymm hle1 h1

/-- If `G.colorCode c v w = 2` and `c u = w`, then `u ≠ v` and `¬ G.Adj v u`. -/
theorem ne_and_not_adj_of_colorCode_eq_two {V α : Type*} {G : SimpleGraph V}
    {c : V → α} {v u : V} {w : α} (h2 : G.colorCode c v w = 2) (hu : c u = w) :
    u ≠ v ∧ ¬ G.Adj v u := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [colorCode_apply, ← hu, colorClassEDist_self] at h2
    exact absurd h2 (by decide)
  · intro hadj
    have hle : G.colorCode c v w ≤ 1 := by
      rw [colorCode_apply]
      exact (colorClassEDist_le_edist hu).trans_eq (edist_eq_one_iff_adj.mpr hadj)
    rw [h2] at hle
    exact absurd hle (by decide)

private lemma range_mem_of_colorCode_eq_two {V α : Type*} {G : SimpleGraph V}
    {c : V → α} {v : V} {w : α} (h2 : G.colorCode c v w = 2) : w ∈ Set.range c := by
  by_contra hnot
  rw [colorCode_apply, colorClassEDist_eq_top_of_notMem_range hnot] at h2
  exact absurd h2 (by decide)

/-- On a graph of extended diameter at most `2`, `G.colorCode c v w = 2` for an occurring color
`w ∈ Set.range c` iff `c v ≠ w` and `v` is non-adjacent to every `w`-colored vertex. -/
theorem colorCode_eq_two_iff_of_ediam_le_two {V α : Type*} {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) (c : V → α) (v : V) {w : α} (hw : w ∈ Set.range c) :
    G.colorCode c v w = 2 ↔ c v ≠ w ∧ ∀ u : V, c u = w → ¬ G.Adj v u := by
  refine ⟨fun h2 ↦ ⟨?_, fun u hu ↦ (ne_and_not_adj_of_colorCode_eq_two h2 hu).2⟩, ?_⟩
  · intro hcv
    rw [colorCode_apply, ← hcv, colorClassEDist_self] at h2
    exact absurd h2 (by decide)
  · rintro ⟨hcv, hnadj⟩
    rcases colorCode_eq_one_or_two_of_ne hd c v hw hcv with h1 | h2
    · rw [colorCode_apply, colorClassEDist_def] at h1
      have hne : (G.edist v '' {u : V | c u = w}).Nonempty := by
        obtain ⟨u, hu⟩ := hw
        exact ⟨G.edist v u, u, hu, rfl⟩
      have hmem : (1 : ℕ∞) ∈ G.edist v '' {u : V | c u = w} := h1 ▸ csInf_mem hne
      obtain ⟨u, hu, he1⟩ := hmem
      exact absurd (edist_eq_one_iff_adj.mp he1) (hnadj u hu)
    · exact h2

end RegularDiamTwo

/-! ### 2. Lemma `co2` (`advance.tex:232-241`) -/

section LemmaCo2

/-- **Lemma `co2` (part 1)** (`advance.tex:235`, `\label{co2}`):
in an `(n - t)`-regular graph on `n` vertices, each vertex's rainbow code contains at most
`t - 1` entries equal to `2`. -/
theorem co2_part1 {V α : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {n t : ℕ} (hcard : Fintype.card V = n) (hreg : G.IsRegularOfDegree (n - t))
    (c : V → α) (v : V) : {w : α | G.colorCode c v w = 2}.ncard ≤ t - 1 := by
  classical
  have hdeg_lt : G.degree v < n := hcard ▸ degree_lt_card_of_locallyFinite v
  have ht1 : 1 ≤ t := by
    have := hreg v
    omega
  let S : Set α := {w : α | G.colorCode c v w = 2}
  let N : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  have hN_card : N.ncard ≤ t - 1 := by
    rw [ncard_nonneighbors_eq, hcard, hreg v]
    omega
  let g : α → V := fun w ↦ if hw : w ∈ S then Classical.choose (range_mem_of_colorCode_eq_two hw)
    else v
  have hg_eq : ∀ w (hw : w ∈ S),
      g w = Classical.choose (range_mem_of_colorCode_eq_two hw) := by
    intro w hw
    dsimp only [g]
    split_ifs
    rfl
  have hg_maps : ∀ w ∈ S, g w ∈ N := by
    intro w hw
    rw [hg_eq w hw]
    exact ne_and_not_adj_of_colorCode_eq_two hw
      (Classical.choose_spec (range_mem_of_colorCode_eq_two hw))
  have hg_inj : Set.InjOn g S := by
    intro w₁ hw₁ w₂ hw₂ hge
    rw [hg_eq w₁ hw₁, hg_eq w₂ hw₂] at hge
    have hu1 : c (Classical.choose (range_mem_of_colorCode_eq_two hw₁)) = w₁ :=
      Classical.choose_spec (range_mem_of_colorCode_eq_two hw₁)
    have hu2 : c (Classical.choose (range_mem_of_colorCode_eq_two hw₂)) = w₂ :=
      Classical.choose_spec (range_mem_of_colorCode_eq_two hw₂)
    rw [← hu1, ← hu2, hge]
  have hle : S.ncard ≤ N.ncard := Set.ncard_le_ncard_of_injOn g hg_maps hg_inj (Set.toFinite N)
  exact hle.trans hN_card

/-- **Lemma `co2` (part 2)** (`advance.tex:236`, `\label{co2}`):
in a locating rainbow `Fin r`-coloring of an `(n - t)`-regular graph on `n` vertices with
`2 * t ≤ n + 1`, every color `w : Fin r` is assigned to at most
`1 + ∑ k ∈ Finset.Icc 1 (t - 1), (r - 1).choose (t - k)` vertices. -/
theorem co2_part2 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {n t : ℕ} (hcard : Fintype.card V = n) (h2t : 2 * t ≤ n + 1)
    (hreg : G.IsRegularOfDegree (n - t)) {r : ℕ} {c : V → Fin r}
    (hc : G.IsLocatingRainbowColoring c) (w : Fin r) :
    {v : V | c v = w}.ncard ≤ 1 + ∑ k ∈ Finset.Icc 1 (t - 1), (r - 1).choose (t - k) := by
  classical
  cases t with
  | zero =>
    have hemp : IsEmpty V := ⟨fun v ↦ by
      have hlt : G.degree v < n := hcard ▸ degree_lt_card_of_locallyFinite v
      have hdeg := hreg v
      omega⟩
    have hset : {v : V | c v = w} = ∅ := Set.eq_empty_of_isEmpty _
    rw [hset, Set.ncard_empty]
    exact Nat.zero_le _
  | succ t₀ =>
    have hed : G.ediam ≤ 2 := ediam_le_two_of_isRegularOfDegree_sub hcard h2t hreg
    let U : Finset (Fin r) := Finset.univ.erase w
    have hU_card : U.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_fin]
    let F : Finset (Finset (Fin r)) := U.powerset.filter fun S ↦ S.card ≤ t₀
    let φ : {v : V // c v = w} → F := fun ⟨v, _⟩ ↦
      ⟨Finset.univ.filter fun a : Fin r ↦ a ≠ w ∧ G.colorCode c v a = 2, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ ?_, ?_⟩
        · rw [Finset.mem_filter] at ha
          exact Finset.mem_erase.mpr ⟨ha.2.1, Finset.mem_univ a⟩
        · have hsub :
              ((Finset.univ.filter fun a : Fin r ↦ a ≠ w ∧ G.colorCode c v a = 2 :
                Finset (Fin r)) : Set (Fin r)) ⊆ {a : Fin r | G.colorCode c v a = 2} := by
            intro a ha
            rw [Finset.mem_coe, Finset.mem_filter] at ha
            exact ha.2.2
          have hle_ncard :
              (Finset.univ.filter fun a : Fin r ↦ a ≠ w ∧ G.colorCode c v a = 2).card ≤
                ({a : Fin r | G.colorCode c v a = 2}).ncard := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          have hco1 := co2_part1 hcard hreg c v
          omega⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      have hset : (Finset.univ.filter fun a : Fin r ↦ a ≠ w ∧ G.colorCode c u a = 2) =
          Finset.univ.filter fun a : Fin r ↦ a ≠ w ∧ G.colorCode c v a = 2 :=
        congrArg Subtype.val heq
      apply Subtype.ext
      refine hc.injective_colorCode (funext fun a ↦ ?_)
      dsimp only
      by_cases haw : a = w
      · subst haw
        rw [colorCode_apply, colorCode_apply, ← hu, colorClassEDist_self, hu,
          ← hv, colorClassEDist_self]
      · by_cases ha_range : a ∈ Set.range c
        · have hu_ne : c u ≠ a := fun h ↦ haw (h.symm.trans hu)
          have hv_ne : c v ≠ a := fun h ↦ haw (h.symm.trans hv)
          have hmem_iff : G.colorCode c u a = 2 ↔ G.colorCode c v a = 2 := by
            have he := Finset.ext_iff.mp hset a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, haw, ne_eq,
              not_false_eq_true] at he
            exact he
          rcases colorCode_eq_one_or_two_of_ne hed c u ha_range hu_ne with hu1 | hu2 <;>
            rcases colorCode_eq_one_or_two_of_ne hed c v ha_range hv_ne with hv1 | hv2
          · rw [hu1, hv1]
          · exact absurd (hmem_iff.mpr hv2) (by rw [hu1]; decide)
          · exact absurd (hmem_iff.mp hu2) (by rw [hv1]; decide)
          · rw [hu2, hv2]
        · rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range ha_range,
            colorClassEDist_eq_top_of_notMem_range ha_range]
    have hcard_le : {v : V | c v = w}.ncard ≤ F.card := by
      rw [← Set.fintypeCard_eq_ncard]
      exact (Fintype.card_le_of_injective φ hφ_inj).trans_eq (Fintype.card_coe F)
    have hF_eq : F = (Finset.range (t₀ + 1)).biUnion fun m ↦ U.powersetCard m := by
      ext S
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      refine ⟨fun ⟨hSU, hScard⟩ ↦ ⟨S.card, by omega, hSU, rfl⟩,
        fun ⟨m, hm, hSU, hSm⟩ ↦ ⟨hSU, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (t₀ + 1) : Set ℕ) fun m ↦ U.powersetCard m := by
      intro m _ k _ hmk
      refine Finset.disjoint_left.mpr fun S hSm hSk ↦ hmk ?_
      rw [Finset.mem_powersetCard] at hSm hSk
      exact hSm.2.symm.trans hSk.2
    have hF_card : F.card = ∑ m ∈ Finset.range (t₀ + 1), (r - 1).choose m := by
      rw [hF_eq, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.card_powersetCard, hU_card]
    have hsum_eq : ∑ m ∈ Finset.range (t₀ + 1), (r - 1).choose m =
        1 + ∑ k ∈ Finset.Icc 1 t₀, (r - 1).choose (t₀ + 1 - k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, add_comm _ 1]
      congr 1
      refine Finset.sum_bij (fun m _ ↦ t₀ - m) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_range] at hm₁ hm₂
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨t₀ - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_range] at hm
        congr 1
        omega
    simpa only [Nat.add_sub_cancel] using hcard_le.trans_eq (hF_card.trans hsum_eq)

/-- **Lemma `co2` (part 3)** (`advance.tex:237`, `\label{co2}`):
in an `(n - t)`-regular graph on `n` vertices, for every color `w`, at most `t - 1` vertices
have distance `2` to the color class of `w`. -/
theorem co2_part3 {V α : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {n t : ℕ} (hcard : Fintype.card V = n) (hreg : G.IsRegularOfDegree (n - t))
    (c : V → α) (w : α) : {v : V | G.colorCode c v w = 2}.ncard ≤ t - 1 := by
  classical
  let S : Set V := {v : V | G.colorCode c v w = 2}
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hw_range : w ∈ Set.range c := range_mem_of_colorCode_eq_two hv₀
    obtain ⟨x₀, hx₀⟩ := hw_range
    have hx₀_deg_lt : G.degree x₀ < n := hcard ▸ degree_lt_card_of_locallyFinite x₀
    have ht1 : 1 ≤ t := by
      have := hreg x₀
      omega
    have hsub : S ⊆ {v : V | v ≠ x₀ ∧ ¬ G.Adj x₀ v} := fun v hv ↦ by
      have h := ne_and_not_adj_of_colorCode_eq_two hv hx₀
      exact ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [ncard_nonneighbors_eq, hcard, hreg x₀] at hle
    exact hle.trans (by omega)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change S.ncard ≤ t - 1
    rw [hne, Set.ncard_empty]
    exact Nat.zero_le _

/-- **Lemma `co2` (for any locating rainbow `Fin r`-coloring)** (`advance.tex:232-241`,
`\label{co2}`): every locating rainbow `Fin r`-coloring of an `(n - t)`-regular graph of order
`n ≥ 5` (`t ∈ {2, 3}`) satisfies all three bounds of Lemma `co2`. -/
theorem co2_for_coloring {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {n t r : ℕ} (hcard : Fintype.card V = n) (hn : 5 ≤ n) (ht : t = 2 ∨ t = 3)
    (hreg : G.IsRegularOfDegree (n - t)) {c : V → Fin r}
    (hc : G.IsLocatingRainbowColoring c) :
    (∀ v : V, {w : Fin r | G.colorCode c v w = 2}.ncard ≤ t - 1) ∧
      (∀ w : Fin r, {v : V | c v = w}.ncard ≤
        1 + ∑ k ∈ Finset.Icc 1 (t - 1), (r - 1).choose (t - k)) ∧
      (∀ w : Fin r, {v : V | G.colorCode c v w = 2}.ncard ≤ t - 1) := by
  have h2t : 2 * t ≤ n + 1 := by rcases ht with rfl | rfl <;> omega
  exact ⟨fun v ↦ co2_part1 hcard hreg c v,
    fun w ↦ co2_part2 hcard h2t hreg hc w, fun w ↦ co2_part3 hcard hreg c w⟩

/-- **Lemma `co2`** (`advance.tex:232-241`, `\label{co2}`):
if `G` is an `(n - t)`-regular graph of order `n ≥ 5` with `t ∈ {2, 3}` and
`G.locatingRainbowConnectionNumber = r`, then `G` admits a locating rainbow `Fin r`-coloring
satisfying all three bounds of Lemma `co2`. -/
theorem co2 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {n t r : ℕ} (hcard : Fintype.card V = n) (hn : 5 ≤ n) (ht : t = 2 ∨ t = 3)
    (hreg : G.IsRegularOfDegree (n - t))
    (hr_eq : G.locatingRainbowConnectionNumber = r) :
    ∃ c : V → Fin r, G.IsLocatingRainbowColoring c ∧
      (∀ v : V, {w : Fin r | G.colorCode c v w = 2}.ncard ≤ t - 1) ∧
      (∀ w : Fin r, {v : V | c v = w}.ncard ≤
        1 + ∑ k ∈ Finset.Icc 1 (t - 1), (r - 1).choose (t - k)) ∧
      (∀ w : Fin r, {v : V | G.colorCode c v w = 2}.ncard ≤ t - 1) := by
  have hne_top : G.locatingRainbowConnectionNumber ≠ ⊤ := by
    rw [hr_eq]
    exact ENat.natCast_ne_top r
  have hk : G.IsKLocatingRainbowColored r := by
    simpa [hr_eq] using isKLocatingRainbowColored_toNat_of_ne_top hne_top
  obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hk
  exact ⟨c, hc, co2_for_coloring hcard hn ht hreg hc⟩

end LemmaCo2

end Papers.arxiv_2403_06004
