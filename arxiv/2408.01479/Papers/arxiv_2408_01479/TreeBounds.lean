module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Huang, Yusuke Kobayashi, Yaping Mao,
   Bo Ning, Xiumin Wang, "On the two problems in Ramsey achievement games", arXiv:2408.01479,
   https://arxiv.org/abs/2408.01479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_01479.Basic

/-!
# Tree Bounds for Biased and Unbiased Ramsey Achievement Games

Formalization of the general tree upper and lower bounds in Section 2 of
Huang–Kobayashi–Mao–Ning–Wang, "On the two problems in Ramsey achievement games"
(`arXiv:2408.01479`).

## Main declarations

- `Papers.arxiv_2408_01479.exists_tree_vertex_ordering`: every finite tree admits a rooted
  vertex ordering `v : Fin n ≃ V` with strictly earlier parent map `par`.
- `Papers.arxiv_2408_01479.isTree_hasNoIsolatedVertices_iff_two_le_card`: a finite tree has no
  isolated vertices if and only if it has at least two vertices.
- `Papers.arxiv_2408_01479.IsTreePrefixEmbedding`: predicate for embedding the `i`-edge subtree
  prefix `T_i` into a blue edge set on `Fin N` with all blue edges supported on the prefix image.
- `Papers.arxiv_2408_01479.tree_step_claim`, `Papers.arxiv_2408_01479.tree_multi_step_claim`:
  Claim `\label{clm:tree}` — inductive extension of an embedded `i`-edge subtree `T_i` to `T_{i+1}`
  (and `m`-step iteration) avoiding Bob's red edges.
- `Papers.arxiv_2408_01479.tree_biasedStrongGraphWins`: Alice wins `(p, q; K_N, T, +)` on
  `N = n + q * ⌊(n - 2) / p⌋` vertices for every tree `T` of order `n ≥ 2` when `1 ≤ p` and
  `q ≤ p`.
- `Papers.arxiv_2408_01479.tree_biasedAchievementNum_bounds`,
  `Papers.arxiv_2408_01479.tree_biasedAchievementNum_bounds_of_hasNoIsolatedVertices`,
  `Papers.arxiv_2408_01479.biasedAchievementNum_lt_top_of_isTree`: Theorem `\label{th-trees}` —
  `n ≤ a(p, q; T) ≤ n + q * ⌊(n - 2) / p⌋` and finiteness of `a(p, q; T)` for all finite trees.
- `Papers.arxiv_2408_01479.tree_achievementNum_bounds`,
  `Papers.arxiv_2408_01479.tree_achievementNum_bounds_of_hasNoIsolatedVertices`:
  Corollary `\label{cor3-1}` — `n ≤ a(T) ≤ 2n - 2` for every tree of order `n ≥ 2`.

## Source correspondence

- `main.tex` (`arXiv:2408.01479`), Section 2:
  - Theorem `\label{th-trees}`: `tree_biasedAchievementNum_bounds`.
  - Claim `\label{clm:tree}`: `tree_step_claim`, `tree_multi_step_claim`.
  - Corollary `\label{cor3-1}`: `tree_achievementNum_bounds`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_01479

open Combinatorics SimpleGraph

/-! ### 1. Rooted Vertex Ordering and Tree Edge-Count Lemmas -/

section TreeOrdering

private lemma exists_tree_vertex_ordering_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = n →
      ∃ (v : Fin n ≃ V) (par : Fin n → Fin n),
        ∀ i : Fin n, 0 < i.1 → (par i).1 < i.1 ∧ T.Adj (v (par i)) (v i) := by
  intro n
  induction n with
  | zero =>
    intro V _ T hT hCard
    have : Nonempty V := hT.connected.nonempty
    have hPos : 0 < Fintype.card V := Fintype.card_pos
    omega
  | succ n ih =>
    intro V _ T hT hCard
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hnPos
    · refine ⟨(Fintype.equivFinOfCardEq hCard).symm, id, fun i hi ↦ ?_⟩
      omega
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, huDeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, huw, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp huDeg
      have hwu : w ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr huw.ne'
      have hTree' : (T.induce ({u}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one huDeg,
          hT.isAcyclic.induce ({u}ᶜ : Set V)⟩
      have hCard' : Fintype.card ↥({u}ᶜ : Set V) = n := by
        have hSub : Fintype.card ↥({u}ᶜ : Set V) = Fintype.card V - 1 := by
          rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)]
          exact Set.card_ne_eq u
        omega
      obtain ⟨v', par', h'⟩ := ih (T.induce ({u}ᶜ : Set V)) hTree' hCard'
      let wIdx : Fin n := v'.symm ⟨w, hwu⟩
      let v : Fin (n + 1) ≃ V :=
        { toFun := fun i ↦ if hi : i.1 < n then (v' ⟨i.1, hi⟩).1 else u
          invFun := fun x ↦
            if hx : x = u then ⟨n, Nat.lt_succ_self n⟩
            else ⟨(v'.symm ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩).1,
              Nat.lt_succ_of_lt (v'.symm ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩).isLt⟩
          left_inv := fun i ↦ by
            by_cases hi : i.1 < n
            · have hne : (v' ⟨i.1, hi⟩).1 ≠ u :=
                Set.mem_compl_singleton_iff.mp (v' ⟨i.1, hi⟩).2
              simp [hi, hne]
            · have hin : i.1 = n := by omega
              simp [Fin.ext_iff, hin]
          right_inv := fun x ↦ by
            by_cases hx : x = u
            · simp [hx]
            · simp [hx] }
      let par : Fin (n + 1) → Fin (n + 1) := fun i ↦
        if hi : i.1 < n then ⟨(par' ⟨i.1, hi⟩).1, Nat.lt_succ_of_lt (par' ⟨i.1, hi⟩).isLt⟩
        else ⟨wIdx.1, Nat.lt_succ_of_lt wIdx.isLt⟩
      refine ⟨v, par, fun i hi0 ↦ ?_⟩
      by_cases hi : i.1 < n
      · obtain ⟨hlt, hadj⟩ := h' ⟨i.1, hi⟩ hi0
        have hParLt : (par' ⟨i.1, hi⟩).1 < n := (par' ⟨i.1, hi⟩).isLt
        refine ⟨by simpa [par, hi] using hlt, ?_⟩
        simpa [v, par, hi, hParLt] using hadj
      · have hin : i.1 = n := by omega
        refine ⟨by simp [par, hi]; omega, ?_⟩
        have hvw : (v' wIdx).1 = w := congrArg Subtype.val (v'.apply_symm_apply ⟨w, hwu⟩)
        simpa [v, par, hi, wIdx.isLt, hvw] using huw.symm

/-- Every finite tree `T` on `n = Fintype.card V` vertices admits a vertex ordering
`v : Fin n ≃ V` and parent map `par : Fin n → Fin n` such that every non-root vertex `i`
(`0 < i.1`) is adjacent in `T` to a strictly earlier parent `par i` with `(par i).1 < i.1`. -/
theorem exists_tree_vertex_ordering {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (par : Fin (Fintype.card V) → Fin (Fintype.card V)),
      ∀ i : Fin (Fintype.card V), 0 < i.1 →
        (par i).1 < i.1 ∧ T.Adj (v (par i)) (v i) :=
  exists_tree_vertex_ordering_aux (Fintype.card V) T hT rfl

/-- A finite tree has no isolated vertices if and only if it has at least two vertices. -/
theorem isTree_hasNoIsolatedVertices_iff_two_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.HasNoIsolatedVertices ↔ 2 ≤ Fintype.card V := by
  constructor
  · intro hIso
    obtain ⟨u⟩ := hT.connected.nonempty
    obtain ⟨w, huw⟩ := hIso u
    exact Fintype.one_lt_card_iff.mpr ⟨u, w, huw.ne⟩
  · intro hCard u
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hne⟩ := exists_ne u
    obtain ⟨p⟩ := hT.connected u w
    have hNil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne.symm
    exact ⟨p.snd, p.adj_snd hNil⟩

private lemma not_mem_graphAchievementFamily_of_card_lt_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {N : ℕ}
    {C : Finset (Sym2 (Fin N))} (hCard : C.card < Fintype.card V - 1) :
    C ∉ graphAchievementFamily N T := by
  classical
  rw [Combinatorics.mem_graphAchievementFamily_iff]
  rintro ⟨c⟩
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  have hEdgeT : Fintype.card T.edgeSet = Fintype.card V - 1 := by
    have h := hT.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at h
    omega
  let φ : T.edgeSet → C := fun e ↦
    ⟨(c.mapEdgeSet e).1, by
      have he := (SimpleGraph.edgeSet_fromEdgeSet
        (s := (C : Set (Sym2 (Fin N))))).subset (c.mapEdgeSet e).2
      exact Finset.mem_coe.mp he.1⟩
  have hInj : Function.Injective φ := fun e₁ e₂ hEq ↦
    c.mapEdgeSet.injective (Subtype.ext (congrArg (fun x : C ↦ x.1) hEq))
  have hLe := Fintype.card_le_of_injective φ hInj
  rw [Fintype.card_coe, hEdgeT] at hLe
  omega

end TreeOrdering

/-! ### 2. Subtree Prefix Embeddings and Claim `\label{clm:tree}` -/

section SubtreeExtension

/-- Predicate stating that `f : Fin n → Fin N` embeds the prefix `{k : Fin n | k.1 ≤ i}` of a
tree ordering into `Fin N`, places every parent-child edge `s(f (par k), f k)` (`0 < k.1 ≤ i`)
in `A`, and keeps every edge of `A` supported on the prefix image. -/
def IsTreePrefixEmbedding {n N : ℕ} (par : Fin n → Fin n) (i : ℕ)
    (f : Fin n → Fin N) (A : Finset (Sym2 (Fin N))) : Prop :=
  Set.InjOn f {k : Fin n | k.1 ≤ i} ∧
  (∀ k : Fin n, 0 < k.1 → k.1 ≤ i → s(f (par k), f k) ∈ A) ∧
  (∀ e ∈ A, ∀ w : Fin N,
    w ∉ (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i).image f → w ∉ e)

/-- Definitional expansion of `IsTreePrefixEmbedding`. -/
lemma isTreePrefixEmbedding_def {n N : ℕ} (par : Fin n → Fin n) (i : ℕ)
    (f : Fin n → Fin N) (A : Finset (Sym2 (Fin N))) :
    IsTreePrefixEmbedding par i f A =
      (Set.InjOn f {k : Fin n | k.1 ≤ i} ∧
        (∀ k : Fin n, 0 < k.1 → k.1 ≤ i → s(f (par k), f k) ∈ A) ∧
        (∀ e ∈ A, ∀ w : Fin N,
          w ∉ (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i).image f → w ∉ e)) := by
  rfl

/-- Logical characterization of `IsTreePrefixEmbedding`. -/
theorem isTreePrefixEmbedding_iff {n N : ℕ} (par : Fin n → Fin n) (i : ℕ)
    (f : Fin n → Fin N) (A : Finset (Sym2 (Fin N))) :
    IsTreePrefixEmbedding par i f A ↔
      Set.InjOn f {k : Fin n | k.1 ≤ i} ∧
      (∀ k : Fin n, 0 < k.1 → k.1 ≤ i → s(f (par k), f k) ∈ A) ∧
      (∀ e ∈ A, ∀ w : Fin N,
        w ∉ (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i).image f → w ∉ e) :=
  Iff.rfl

private lemma card_filter_le_fin {n i : ℕ} (hi : i < n) :
    (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i).card = i + 1 := by
  have hEq : (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i) =
      Finset.univ.image (Fin.castLE (by omega : i + 1 ≤ n)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk
      exact ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact Nat.lt_succ_iff.mp j.isLt
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_univ, Fintype.card_fin]

private lemma card_prefixImage_eq {n N i : ℕ} (hi : i < n) {f : Fin n → Fin N}
    (hInj : Set.InjOn f {k : Fin n | k.1 ≤ i}) :
    ((Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i).image f).card = i + 1 := by
  classical
  have hInjOn : Set.InjOn f (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i : Finset (Fin n)) := by
    intro a ha b hb hEq
    exact hInj (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 hEq
  rw [Finset.card_image_of_injOn hInjOn, card_filter_le_fin hi]

private lemma card_image_s_of_notMem {N : ℕ} {S : Finset (Fin N)} {u : Fin N} (hu : u ∈ S) :
    ((Finset.univ \ S).image (fun w ↦ s(u, w))).card = (Finset.univ \ S).card := by
  classical
  refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_
  have hw₂Not : w₂ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw₂)).2
  have huNe : u ≠ w₂ := fun h ↦ hw₂Not (h ▸ hu)
  rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 huNe

private lemma mem_graphAchievementFamily_of_tree_prefix {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {N : ℕ}
    {v : Fin (Fintype.card V) ≃ V} {par : Fin (Fintype.card V) → Fin (Fintype.card V)}
    (hpar : ∀ k : Fin (Fintype.card V), 0 < k.1 →
      (par k).1 < k.1 ∧ T.Adj (v (par k)) (v k))
    {f : Fin (Fintype.card V) → Fin N} {A : Finset (Sym2 (Fin N))}
    (hPref : IsTreePrefixEmbedding par (Fintype.card V - 1) f A) :
    A ∈ graphAchievementFamily N T := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hnPos : 0 < Fintype.card V := Fintype.card_pos
  have hfInj : Function.Injective f := fun k₁ k₂ hEq ↦
    hPref.1 (Nat.le_pred_of_lt k₁.isLt) (Nat.le_pred_of_lt k₂.isLt) hEq
  let idxFin : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun k : Fin (Fintype.card V) ↦ 0 < k.1
  let parEdges : Finset (Sym2 V) := idxFin.image fun k ↦ s(v (par k), v k)
  have hSub : parEdges ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hpar k (Finset.mem_filter.mp hk).2).2
  have hIdxEq : idxFin = Finset.univ.erase ⟨0, hnPos⟩ := by
    ext k
    simp only [idxFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
    exact Nat.pos_iff_ne_zero
  have hIdxCard : idxFin.card = Fintype.card V - 1 := by
    rw [hIdxEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hEdgeInj : Set.InjOn (fun k : Fin (Fintype.card V) ↦ s(v (par k), v k))
      (idxFin : Set (Fin (Fintype.card V))) := by
    intro k₁ hk₁ k₂ hk₂ hEq
    have hk₁Pos : 0 < k₁.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
    have hk₂Pos : 0 < k₂.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
    have hlt₁ : (par k₁).1 < k₁.1 := (hpar k₁ hk₁Pos).1
    have hlt₂ : (par k₂).1 < k₂.1 := (hpar k₂ hk₂Pos).1
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact v.injective h2
    · have hEq1 : (par k₁).1 = k₂.1 := congrArg Fin.val (v.injective h1)
      have hEq2 : k₁.1 = (par k₂).1 := congrArg Fin.val (v.injective h2)
      omega
  have hParCard : T.edgeFinset.card ≤ parEdges.card := by
    rw [Finset.card_image_of_injOn hEdgeInj, hIdxCard]
    have hTCard := hT.card_edgeFinset
    omega
  have hParEq : parEdges = T.edgeFinset := Finset.eq_of_subset_of_card_le hSub hParCard
  rw [Combinatorics.mem_graphAchievementFamily_iff]
  refine ⟨⟨⟨fun x ↦ f (v.symm x), fun {x y} hxy ↦ ?_⟩, hfInj.comp v.symm.injective⟩⟩
  have hsxy : s(x, y) ∈ parEdges := hParEq ▸ SimpleGraph.mem_edgeFinset.mpr hxy
  obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp hsxy
  have hkPos : 0 < k.1 := (Finset.mem_filter.mp hk).2
  have hkMem : s(f (par k), f k) ∈ A := hPref.2.1 k hkPos (Nat.le_pred_of_lt k.isLt)
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, (hfInj.comp v.symm.injective).ne hxy.ne⟩
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : v.symm x = par k := v.symm_apply_eq.mpr h1.symm
    have hy : v.symm y = k := v.symm_apply_eq.mpr h2.symm
    rwa [hx, hy]
  · have hx : v.symm x = k := v.symm_apply_eq.mpr h2.symm
    have hy : v.symm y = par k := v.symm_apply_eq.mpr h1.symm
    rw [hx, hy, Sym2.eq_swap]
    exact hkMem

/-- **Claim**: one-step inductive extension of an embedded `i`-edge subtree
`T_i` (`i + 2 ≤ n`) to `T_{i+1}` by picking an uncolored edge `e ∈ completeEdgeBoard N \ (A ∪ C)`
incident to the parent vertex `u_i = f (par (i + 1))` and a vertex outside the embedded subtree,
assuming `C.card < N - (i + 1)`. -/
theorem tree_step_claim {n N i : ℕ} (hi : i + 2 ≤ n) (par : Fin n → Fin n)
    (hpar : ∀ k : Fin n, 0 < k.1 → (par k).1 < k.1)
    {f : Fin n → Fin N} {A C : Finset (Sym2 (Fin N))}
    (hPref : IsTreePrefixEmbedding par i f A)
    (hCard : C.card < N - (i + 1)) :
    ∃ (e : Sym2 (Fin N)) (f' : Fin n → Fin N),
      e ∈ completeEdgeBoard N \ (A ∪ C) ∧
      (∀ k : Fin n, k.1 ≤ i → f' k = f k) ∧
      IsTreePrefixEmbedding par (i + 1) f' (insert e A) := by
  classical
  let S : Finset (Fin N) := (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ i).image f
  have hiLt : i < n := by omega
  have hSCard : S.card = i + 1 := card_prefixImage_eq hiLt hPref.1
  let kNext : Fin n := ⟨i + 1, by omega⟩
  have hParLt : (par kNext).1 ≤ i := Nat.lt_succ_iff.mp (hpar kNext (by simp [kNext]))
  let u : Fin N := f (par kNext)
  have huS : u ∈ S := Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hParLt⟩)
  let Wout : Finset (Fin N) := Finset.univ \ S
  have hWoutCard : Wout.card = N - (i + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hSCard]
  let cand : Finset (Sym2 (Fin N)) := Wout.image (fun w ↦ s(u, w))
  have hCandCard : cand.card = N - (i + 1) := (card_image_s_of_notMem huS).trans hWoutCard
  have hNe : (cand \ C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    have hSub : cand ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp hEmp
    have hLe := Finset.card_le_card hSub
    omega
  obtain ⟨e, he⟩ := hNe
  obtain ⟨heCand, heC⟩ := Finset.mem_sdiff.mp he
  obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp heCand
  have hwNotS : w ∉ S := (Finset.mem_sdiff.mp hwW).2
  have huw : u ≠ w := fun h ↦ hwNotS (h ▸ huS)
  have heB : s(u, w) ∈ completeEdgeBoard N := s_mem_completeEdgeBoard_iff.mpr huw
  have heA : s(u, w) ∉ A := fun hMem ↦
    hPref.2.2 _ hMem w hwNotS (Sym2.mem_iff.mpr (Or.inr rfl))
  have heMem : s(u, w) ∈ completeEdgeBoard N \ (A ∪ C) :=
    Finset.mem_sdiff.mpr ⟨heB, by simp [heA, heC]⟩
  let f' : Fin n → Fin N := Function.update f kNext w
  have hf'Eq : ∀ k : Fin n, k.1 ≤ i → f' k = f k := fun k hk ↦ by
    have hne : k ≠ kNext := fun h ↦ by
      have hkVal : k.1 = i + 1 := congrArg Fin.val h
      omega
    simp [f', hne]
  refine ⟨s(u, w), f', heMem, hf'Eq, ?_, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ hEq
    have hLeOfNe : ∀ k : Fin n, k.1 ≤ i + 1 → k ≠ kNext → k.1 ≤ i := fun k hk hne ↦ by
      have hNeVal : k.1 ≠ i + 1 := fun h ↦ hne (Fin.ext h)
      omega
    by_cases h1 : k₁ = kNext <;> by_cases h2 : k₂ = kNext
    · exact h1.trans h2.symm
    · have hk₂Le := hLeOfNe k₂ hk₂ h2
      have hf1 : f' k₁ = w := h1 ▸ Function.update_self kNext w f
      have hInS : w ∈ S := by
        rw [← hf1, hEq, hf'Eq k₂ hk₂Le]
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂Le⟩)
      exact absurd hInS hwNotS
    · have hk₁Le := hLeOfNe k₁ hk₁ h1
      have hf2 : f' k₂ = w := h2 ▸ Function.update_self kNext w f
      have hInS : w ∈ S := by
        rw [← hf2, ← hEq, hf'Eq k₁ hk₁Le]
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁Le⟩)
      exact absurd hInS hwNotS
    · have hk₁Le := hLeOfNe k₁ hk₁ h1
      have hk₂Le := hLeOfNe k₂ hk₂ h2
      rw [hf'Eq k₁ hk₁Le, hf'Eq k₂ hk₂Le] at hEq
      exact hPref.1 hk₁Le hk₂Le hEq
  · intro k hk0 hkLe
    by_cases hki : k.1 ≤ i
    · have hParK : (par k).1 ≤ i := Nat.le_trans (Nat.le_of_lt (hpar k hk0)) hki
      rw [hf'Eq (par k) hParK, hf'Eq k hki]
      exact Finset.mem_insert_of_mem (hPref.2.1 k hk0 hki)
    · have hkEq : k = kNext := Fin.ext (by dsimp only [kNext]; omega)
      subst hkEq
      rw [hf'Eq (par kNext) hParLt]
      dsimp only [f']
      rw [Function.update_self]
      exact Finset.mem_insert_self s(u, w) A
  · intro e' he' z hzNotS'
    have hzNotS : z ∉ S := fun hzS ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzS
      have hkLe : k.1 ≤ i := (Finset.mem_filter.mp hk).2
      apply hzNotS'
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      exact hf'Eq k hkLe
    have hzNeW : z ≠ w := fun hzW ↦ by
      apply hzNotS'
      refine Finset.mem_image.mpr ⟨kNext, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
      dsimp only [f']
      rw [Function.update_self, hzW]
    rcases Finset.mem_insert.mp he' with rfl | heA'
    · rw [Sym2.mem_iff]
      rintro (rfl | rfl)
      · exact hzNotS huS
      · exact hzNeW rfl
    · exact hPref.2.2 e' heA' z hzNotS

/-- **Multi-step Claim**: iterating `tree_step_claim` `m` times extends
an embedded `i`-edge subtree `T_i` (`i + m + 1 ≤ n`) by a set `P` of `m` uncolored edges to
an embedded `(i + m)`-edge subtree `T_{i + m}` whenever `C.card < N - (i + m)`. -/
theorem tree_multi_step_claim {n N i : ℕ} (par : Fin n → Fin n)
    (hpar : ∀ k : Fin n, 0 < k.1 → (par k).1 < k.1)
    {f : Fin n → Fin N} {A C : Finset (Sym2 (Fin N))}
    (hPref : IsTreePrefixEmbedding par i f A) :
    ∀ m : ℕ, i + m + 1 ≤ n → C.card < N - (i + m) →
      ∃ (P : Finset (Sym2 (Fin N))) (f' : Fin n → Fin N),
        P ⊆ completeEdgeBoard N \ (A ∪ C) ∧ P.card = m ∧
        IsTreePrefixEmbedding par (i + m) f' (A ∪ P) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨∅, f, Finset.empty_subset _, Finset.card_empty, by simpa using hPref⟩
  | succ m ih =>
    intro hm hCard
    obtain ⟨P₀, f₀, hP₀Sub, hP₀Card, hPref₀⟩ := ih (by omega) (by omega)
    obtain ⟨e, f', heMem, _, hPref'⟩ :=
      tree_step_claim (i := i + m) (by omega) par hpar hPref₀ (by omega)
    have heAC : e ∈ completeEdgeBoard N \ (A ∪ C) := by
      rw [Finset.mem_sdiff] at heMem ⊢
      exact ⟨heMem.1, fun hMem ↦ heMem.2 (by
        rcases Finset.mem_union.mp hMem with hA | hC
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hA)
        · exact Finset.mem_union_right _ hC)⟩
    have heNotP₀ : e ∉ P₀ := fun hMem ↦
      (Finset.mem_sdiff.mp heMem).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hMem))
    refine ⟨insert e P₀, f', Finset.insert_subset_iff.mpr ⟨heAC, hP₀Sub⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem heNotP₀, hP₀Card]
    · have hUnion : insert e (A ∪ P₀) = A ∪ insert e P₀ := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      rwa [← hUnion, ← add_assoc]

end SubtreeExtension

/-! ### 3. Winning Strategy on `K_N`, Theorem `\label{th-trees}`, and Corollary `\label{cor3-1}` -/

section TreeAchievementBounds

private lemma exists_superset_subset_card_eq {α : Type*}
    {P₀ S : Finset α} {r : ℕ} (hSub : P₀ ⊆ S) (hLe₁ : P₀.card ≤ r) (hLe₂ : r ≤ S.card) :
    ∃ P : Finset α, P₀ ⊆ P ∧ P ⊆ S ∧ P.card = r := by
  classical
  obtain ⟨P₁, hP₁Sub, hP₁Card⟩ := Finset.exists_subset_card_eq (by
    rw [Finset.card_sdiff_of_subset hSub]
    omega : r - P₀.card ≤ (S \ P₀).card)
  have hDisj : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦
    (Finset.mem_sdiff.mp (hP₁Sub hx₁)).2 hx₀
  refine ⟨P₀ ∪ P₁, Finset.subset_union_left,
    Finset.union_subset hSub (hP₁Sub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hDisj, hP₁Card]
  omega

/-- Alice forces a `(p, q)`-biased strong achievement win for any finite tree `T` of order
`n ≥ 2` on `K_N` where `N = n + q * ⌊(n - 2) / p⌋`, whenever `1 ≤ p` and `q ≤ p`. -/
theorem tree_biasedStrongGraphWins {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) {p q : ℕ} (hp : 1 ≤ p) (hqp : q ≤ p) :
    BiasedStrongGraphWins p q (Fintype.card V + q * ((Fintype.card V - 2) / p)) T := by
  classical
  let n : ℕ := Fintype.card V
  let t : ℕ := (n - 2) / p
  let N : ℕ := n + q * t
  obtain ⟨v, par, hpar⟩ := exists_tree_vertex_ordering T hT
  have hparLt : ∀ k : Fin n, 0 < k.1 → (par k).1 < k.1 := fun k hk ↦ (hpar k hk).1
  let B : Finset (Sym2 (Fin N)) := completeEdgeBoard N
  let ℱ : Set (Finset (Sym2 (Fin N))) := graphAchievementFamily N T
  let Inv : Finset (Sym2 (Fin N)) → Finset (Sym2 (Fin N)) → Prop := fun A C ↦
    ∃ (rounds : ℕ) (f : Fin n → Fin N),
      p * rounds ≤ n - 2 ∧ C.card ≤ q * rounds ∧ IsTreePrefixEmbedding par (p * rounds) f A
  rw [biasedStrongGraphWins_def, ← completeEdgeBoard_def N]
  change BiasedStrongWins p q B ℱ ∅ ∅
  refine biasedStrongWins_of_invariant Inv ?_ ?_
  · refine ⟨0, fun _ ↦ ⟨0, by omega⟩, by simp, by simp, ?_, ?_, ?_⟩
    · intro k₁ hk₁ k₂ hk₂ _
      exact Fin.ext (by
        have h1 : k₁.1 ≤ 0 := hk₁
        have h2 : k₂.1 ≤ 0 := hk₂
        omega)
    · intro k hk0 hkLe
      omega
    · intro e he
      simp at he
  · intro A C _ _ _ ⟨rounds, f, hRoundsLe, hCCard, hPref⟩
    have hRoundsLeT : rounds ≤ t :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [mul_comm]; exact hRoundsLe)
    have hqtLe : q * rounds ≤ q * t := Nat.mul_le_mul_left q hRoundsLeT
    by_cases hFin : n - 1 ≤ p * (rounds + 1)
    · let m : ℕ := (n - 1) - p * rounds
      have hmPos : 1 ≤ m := by omega
      have hmLeP : m ≤ p := by
        have hMul : p * (rounds + 1) = p * rounds + p := Nat.mul_succ p rounds
        omega
      have hCardLt : C.card < N - (p * rounds + m) := by
        have hN : N = n + q * t := rfl
        omega
      obtain ⟨P₀, f', hP₀Sub, hP₀Card, hPref'⟩ :=
        tree_multi_step_claim par hparLt hPref m (by omega) hCardLt
      have hWin₀ : A ∪ P₀ ∈ ℱ :=
        mem_graphAchievementFamily_of_tree_prefix hT hpar (by
          simpa [show p * rounds + m = n - 1 by omega] using hPref')
      have hP₀LeMin : P₀.card ≤ min p (B \ (A ∪ C)).card :=
        le_min (by omega) (Finset.card_le_card hP₀Sub)
      obtain ⟨P, hP₀P, hPSub, hPCard⟩ :=
        exists_superset_subset_card_eq hP₀Sub hP₀LeMin (min_le_right p (B \ (A ∪ C)).card)
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      have hWin : A ∪ P ∈ ℱ :=
        isUpperSet_graphAchievementFamily N T (Finset.union_subset_union_right hP₀P) hWin₀
      exact ⟨P, hPSub, hPCard, hPne, Or.inl hWin⟩
    · have hNextLe : p * (rounds + 1) ≤ n - 2 := by omega
      have hMul : p * (rounds + 1) = p * rounds + p := Nat.mul_succ p rounds
      have hRoundsSuccT : rounds + 1 ≤ t :=
        (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [mul_comm]; exact hNextLe)
      have hqtSucc : q * (rounds + 1) ≤ q * t := Nat.mul_le_mul_left q hRoundsSuccT
      have hCardLt : C.card < N - (p * rounds + p) := by
        have hN : N = n + q * t := rfl
        omega
      obtain ⟨P, f', hPSub, hPCard, hPref'⟩ :=
        tree_multi_step_claim par hparLt hPref p (by omega) hCardLt
      have hPLeRem : p ≤ (B \ (A ∪ C)).card := hPCard ▸ Finset.card_le_card hPSub
      have hPCardMin : P.card = min p (B \ (A ∪ C)).card := hPCard.trans (min_eq_left hPLeRem).symm
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      rw [← hMul] at hPref'
      let S' : Finset (Fin N) :=
        (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ p * (rounds + 1)).image f'
      have hS'Card : S'.card = p * (rounds + 1) + 1 :=
        card_prefixImage_eq (by omega) hPref'.1
      let u₀ : Fin N := f' ⟨0, by omega⟩
      have hu₀S' : u₀ ∈ S' :=
        Finset.mem_image_of_mem f' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩)
      let Wout' : Finset (Fin N) := Finset.univ \ S'
      have hWout'Card : Wout'.card = N - (p * (rounds + 1) + 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hS'Card]
      let E' : Finset (Sym2 (Fin N)) := Wout'.image (fun w ↦ s(u₀, w))
      have hE'Card : E'.card = N - (p * (rounds + 1) + 1) :=
        (card_image_s_of_notMem hu₀S').trans hWout'Card
      have hE'Sub : E' ⊆ B \ (A ∪ P) := by
        intro e he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        have hwNotS' : w ∉ S' := (Finset.mem_sdiff.mp hw).2
        have huw : u₀ ≠ w := fun h ↦ hwNotS' (h ▸ hu₀S')
        refine Finset.mem_sdiff.mpr ⟨s_mem_completeEdgeBoard_iff.mpr huw, ?_⟩
        intro hAP
        exact hPref'.2.2 s(u₀, w) hAP w hwNotS' (Sym2.mem_iff.mpr (Or.inr rfl))
      have hECSub : E' \ C ⊆ B \ ((A ∪ P) ∪ C) := by
        intro e he
        obtain ⟨heE', heC⟩ := Finset.mem_sdiff.mp he
        obtain ⟨heB, heAP⟩ := Finset.mem_sdiff.mp (hE'Sub heE')
        exact Finset.mem_sdiff.mpr ⟨heB, fun hMem ↦ (Finset.mem_union.mp hMem).elim heAP heC⟩
      have hqMul : q * (rounds + 1) = q * rounds + q := Nat.mul_succ q rounds
      have hRemCard : q + 1 ≤ (B \ ((A ∪ P) ∪ C)).card := by
        have hLe1 : E'.card - C.card ≤ (E' \ C).card := Finset.le_card_sdiff C E'
        have hLe2 : (E' \ C).card ≤ (B \ ((A ∪ P) ∪ C)).card := Finset.card_le_card hECSub
        have hN : N = n + q * t := rfl
        omega
      have hneRem : (B \ ((A ∪ P) ∪ C)).Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨P, hPSub, hPCardMin, hPne, Or.inr ⟨hneRem, fun Q hQSub hQCard ↦ ?_⟩⟩
      have hQEq : Q.card = q := hQCard.trans (min_eq_left (by omega))
      have hCQCard : (C ∪ Q).card ≤ q * (rounds + 1) := by
        have hUnion := Finset.card_union_le C Q
        omega
      have hqpMul : q * (rounds + 1) ≤ p * (rounds + 1) := Nat.mul_le_mul_right (rounds + 1) hqp
      have hSafe : C ∪ Q ∉ ℱ :=
        not_mem_graphAchievementFamily_of_card_lt_of_isTree hT (by omega)
      exact ⟨hSafe, ⟨rounds + 1, f', hNextLe, hCQCard, hPref'⟩⟩

/-- **Theorem**: for every finite tree `T` of order `n ≥ 2` and biases
`1 ≤ p`, `q ≤ p`, the `(p, q)`-biased achievement number satisfies
`n ≤ a(p, q; T) ≤ n + q * ⌊(n - 2) / p⌋`. -/
theorem tree_biasedAchievementNum_bounds {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) {p q : ℕ} (hp : 1 ≤ p) (hqp : q ≤ p) :
    (Fintype.card V : ℕ∞) ≤ biasedAchievementNum p q T ∧
      biasedAchievementNum p q T ≤
        ((Fintype.card V + q * ((Fintype.card V - 2) / p) : ℕ) : ℕ∞) :=
  ⟨card_le_biasedAchievementNum p q T,
    biasedAchievementNum_le_of_wins (by omega) (tree_biasedStrongGraphWins T hT hn hp hqp)⟩

/-- **Theorem (`\label{th-trees}`, isolated-vertex-free form)**: for every finite tree `T`
without isolated vertices and biases `1 ≤ p`, `q ≤ p`,
`Fintype.card V ≤ a(p, q; T) ≤ Fintype.card V + q * ⌊(Fintype.card V - 2) / p⌋`. -/
theorem tree_biasedAchievementNum_bounds_of_hasNoIsolatedVertices {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hIso : T.HasNoIsolatedVertices)
    {p q : ℕ} (hp : 1 ≤ p) (hqp : q ≤ p) :
    (Fintype.card V : ℕ∞) ≤ biasedAchievementNum p q T ∧
      biasedAchievementNum p q T ≤
        ((Fintype.card V + q * ((Fintype.card V - 2) / p) : ℕ) : ℕ∞) :=
  tree_biasedAchievementNum_bounds T hT
    ((isTree_hasNoIsolatedVertices_iff_two_le_card hT).mp hIso) hp hqp

/-- The `(p, q)`-biased achievement number of every finite tree with `1 ≤ p` and `q ≤ p`
is finite. -/
theorem biasedAchievementNum_lt_top_of_isTree {V : Type*} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) {p q : ℕ} (hp : 1 ≤ p) (hqp : q ≤ p) :
    biasedAchievementNum p q T < ⊤ := by
  have := Fintype.ofFinite V
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hLt | hGe
  · have : Nonempty V := hT.connected.nonempty
    have hCard1 : Fintype.card V = 1 := by
      have hPos : 0 < Fintype.card V := Fintype.card_pos
      omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hTBot : T = ⊥ := Subsingleton.elim _ _
    have hWins2 : BiasedStrongGraphWins p q 2 T := by
      let e₀ : Sym2 (Fin 2) := s((0 : Fin 2), 1)
      have hB : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {e₀} := by
        ext e
        induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
          Finset.mem_singleton, Sym2.eq_iff, e₀]
        fin_cases a <;> fin_cases b <;> decide
      have he₀ : e₀ ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset \ (∅ ∪ ∅) := by simp [hB]
      rw [biasedStrongGraphWins_def]
      refine BiasedStrongWins.now (Finset.singleton_subset_iff.mpr he₀)
        (by
          rw [Finset.empty_union, Finset.sdiff_empty, hB, Finset.card_singleton]
          exact (Nat.min_eq_right hp).symm)
        (Finset.singleton_nonempty e₀) ?_
      rw [Combinatorics.mem_graphAchievementFamily_iff, hTBot]
      exact ⟨SimpleGraph.Copy.bot (Function.Embedding.nonempty_of_card_le (by simp [hCard1])).some⟩
    exact (biasedAchievementNum_le_of_wins (by decide) hWins2).trans_lt (ENat.natCast_lt_top 2)
  · exact (tree_biasedAchievementNum_bounds T hT hGe hp hqp).2.trans_lt (ENat.natCast_lt_top _)

/-- **Corollary**: for every finite tree `T` of order `n ≥ 2`, the
unbiased achievement number satisfies `n ≤ a(T) ≤ 2n - 2`. -/
theorem tree_achievementNum_bounds {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℕ∞) ≤ achievementNum T ∧
      achievementNum T ≤ ((2 * Fintype.card V - 2 : ℕ) : ℕ∞) := by
  have h := tree_biasedAchievementNum_bounds T hT hn (p := 1) (q := 1) le_rfl le_rfl
  rw [← achievementNum_def] at h
  have hArith : Fintype.card V + 1 * ((Fintype.card V - 2) / 1) = 2 * Fintype.card V - 2 := by
    omega
  rwa [hArith] at h

/-- **Corollary (`\label{cor3-1}`, isolated-vertex-free form)**: for every finite tree `T`
without isolated vertices, `Fintype.card V ≤ a(T) ≤ 2 * Fintype.card V - 2`. -/
theorem tree_achievementNum_bounds_of_hasNoIsolatedVertices {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hIso : T.HasNoIsolatedVertices) :
    (Fintype.card V : ℕ∞) ≤ achievementNum T ∧
      achievementNum T ≤ ((2 * Fintype.card V - 2 : ℕ) : ℕ∞) :=
  tree_achievementNum_bounds T hT ((isTree_hasNoIsolatedVertices_iff_two_le_card hT).mp hIso)

end TreeAchievementBounds

end Papers.arxiv_2408_01479
