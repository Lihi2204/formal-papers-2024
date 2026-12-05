module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurício Collares, Sahar Diskin, Joshua
   Erde, Michael Krivelevich, "Long Cycles in Percolated Expanders", arXiv:2407.11495,
   https://arxiv.org/abs/2407.11495, DOI: https://doi.org/10.37236/13219. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11495.DFS
public import Papers.arxiv_2407_11495.Defs

import PaperLib.Probability.Percolation.ThinningSprinkling

/-!
# Long Paths in Percolated Expanders

This module formalizes Section 3 of *Long Cycles in Percolated Expanders* (`arXiv:2407.11495`),
proving Theorem 2: for sufficiently small `ε > 0`, large enough `d`, every
`(k, d)`-vertex-expander `G` on at least `k` vertices, and `p = (1 + ε) / d`, the bond percolation
subgraph `G_p` contains a simple path of length at least `ε ^ 2 * k * d / 10` with probability at
least `1 - exp(-c * k * d)`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_11495.bondHasPathEvent_mono_embedding`: monotonicity of `bondHasPathEvent`
  probability under graph embeddings.
- `Papers.arxiv_2407_11495.dfs_exists_long_path_of_posQueries`: deterministic DFS contradiction
  showing that sufficiently many positive answers among the first `⌊ε * k * d ^ 2 / (2 * (1 + ε))⌋₊`
  queries force a simple path of length at least `⌈ε ^ 2 * k * d / 10⌉₊`.
- `Papers.arxiv_2407_11495.long_path_percolated_expander_explicit`: explicit quantitative form of
  Theorem 2 with `ε ≤ 1 / 20`, `d ≥ ⌈200 / ε ^ 2⌉₊`, and failure exponent `-(ε ^ 3 / 800) * k * d`.
- `Papers.arxiv_2407_11495.long_path_percolated_expander`: existential Theorem 2.

## Source correspondence

Corresponds to `Long_cyles_in_expanders.tex` (`arXiv:2407.11495`):
- Section 1, Theorem 2: `long_path_percolated_expander`,
  `long_path_percolated_expander_explicit`.
- Section 3: `dfs_exists_long_path_of_posQueries` and probabilistic Chernoff
  reduction in `long_path_percolated_expander_explicit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11495

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory

section Transport

/-- Monotonicity of `bondHasPathEvent` probability under graph embeddings `f : G₀ ↪g G` (in
particular, transporting along graph isomorphisms or passing from a subgraph to `G`). -/
theorem bondHasPathEvent_mono_embedding {V₀ V : Type*} [Finite V₀]
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (f : G₀ ↪g G) (L : ℕ) (p : unitInterval) :
    (G₀.bondMeasure p).real (bondHasPathEvent G₀ L) ≤
      (G.bondMeasure p).real (bondHasPathEvent G L) := by
  let g : G₀.edgeSet → G.edgeSet := fun e ↦
    ⟨Sym2.map f e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using (f.map_rel_iff).mpr he⟩
  have hg : Function.Injective g := by
    intro e₁ e₂ hEq
    apply Subtype.ext
    have hmap : Sym2.map f e₁.1 = Sym2.map f e₂.1 := congrArg Subtype.val hEq
    exact Sym2.map.injective f.injective hmap
  rw [SimpleGraph.bondMeasure_def, SimpleGraph.bondMeasure_def]
  refine SimpleGraph.precomp_bernoulliHomMeasure_real_le hg p
    (measurableSet_bondEvent_of_finite G₀ _) ?_
  intro η hη
  rw [mem_bondHasPathEvent_iff, hasPathOfLength_iff] at hη
  rw [mem_bondHasPathEvent_iff, hasPathOfLength_iff]
  rcases hη with ⟨u, v, w, hw, hlen⟩
  let φ : G₀.bondOpenGraph (fun e ↦ η (g e)) →g G.bondOpenGraph η :=
    { toFun := f
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.bondOpenGraph_adj] at hab ⊢
        rcases hab with ⟨hab₀, hηe⟩
        refine ⟨f.map_rel_iff.mpr hab₀, ?_⟩
        simpa [g] using hηe }
  refine ⟨f u, f v, w.map φ, hw.map f.injective, ?_⟩
  simpa using hlen

private lemma isKDExpander_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {k d : ℕ} (e : W ≃ V) (hexp : IsKDExpander G k d) :
    IsKDExpander (G.comap e) k d := by
  classical
  rw [isKDExpander_iff] at hexp ⊢
  intro S hScard
  have hTcard : (S.image e).card = k := by
    rw [Finset.card_image_of_injective S e.injective, hScard]
  have hN : k * d ≤ (G.externalNeighborFinset (S.image e)).card := hexp (S.image e) hTcard
  refine hN.trans (Finset.card_le_card_of_injOn e.symm ?_ fun _ _ _ _ h ↦ e.symm.injective h)
  intro v hv
  simp only [Finset.mem_coe, SimpleGraph.mem_externalNeighborFinset_iff] at hv ⊢
  rcases hv with ⟨hv_not, u, hu, hadj⟩
  rcases Finset.mem_image.mp hu with ⟨x, hxS, rfl⟩
  refine ⟨fun hvS ↦ hv_not (Finset.mem_image.mpr ⟨e.symm v, hvS, e.apply_symm_apply v⟩),
    x, hxS, ?_⟩
  simpa [SimpleGraph.comap_adj] using hadj

end Transport

section DeterministicDFS

private lemma exists_disjoint_subsets_card_eq {α : Type*}
    (S : Finset α) (k : ℕ) :
    ∀ r : ℕ, r * k ≤ S.card →
      ∃ f : Fin r → Finset α,
        (∀ i, f i ⊆ S) ∧ (∀ i, (f i).card = k) ∧
        (Set.univ : Set (Fin r)).PairwiseDisjoint f
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i⟩
  | r + 1, hr => by
    classical
    have hr' : r * k ≤ S.card := le_trans (Nat.mul_le_mul_right k (Nat.le_succ r)) hr
    obtain ⟨f, hf_sub, hf_card, hf_disj⟩ := exists_disjoint_subsets_card_eq S k r hr'
    set U : Finset α := (Finset.univ : Finset (Fin r)).biUnion f
    have hU_sub : U ⊆ S := Finset.biUnion_subset.mpr fun i _ ↦ hf_sub i
    have hU_card : U.card = r * k := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hf_disj (Set.mem_univ i) (Set.mem_univ j) hij)]
      simp [hf_card]
    have hrem : k ≤ (S \ U).card := by
      rw [Finset.card_sdiff_of_subset hU_sub, hU_card]
      have : (r + 1) * k = r * k + k := Nat.succ_mul r k
      omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hrem
    let g : Fin (r + 1) → Finset α := Fin.snoc (α := fun _ ↦ Finset α) f A
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [g, Fin.snoc_last]
        exact hA_sub.trans Finset.sdiff_subset
      · simp only [g, Fin.snoc_castSucc]
        exact hf_sub j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [g, hA_card]
      · simp [g, hf_card]
    · intro i _ j _ hij
      change Disjoint (g i) (g j)
      have hA_disj : ∀ l : Fin r, Disjoint (f l) A := fun l ↦ by
        rw [Finset.disjoint_left]
        intro x hxl hxA
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hxl⟩
        exact (Finset.mem_sdiff.mp (hA_sub hxA)).2 hxU
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
        exact (hA_disj j').symm
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
        · simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
          exact hA_disj i'
        · simp only [g, Fin.snoc_castSucc]
          have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h)
          exact hf_disj (Set.mem_univ i') (Set.mem_univ j') hne

private lemma queryBudget_le_card_edgeSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hV : k ≤ n) (hexp : IsKDExpander G k d) :
    ⌊ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε))⌋₊ ≤ Fintype.card G.edgeSet := by
  have hedge : k * d ^ 2 ≤ 2 * G.edgeFinset.card :=
    card_edgeFinset_ge_of_isKDExpander (by simpa using hV) hexp
  have hcard_eq : G.edgeFinset.card = Fintype.card G.edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [hcard_eq] at hedge
  have hedgeR : (k : ℝ) * (d : ℝ) ^ 2 ≤ 2 * (Fintype.card G.edgeSet : ℝ) := by
    exact_mod_cast hedge
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hN_nonneg : 0 ≤ ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε)) := by positivity
  have hN_le_real : ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε)) ≤ (Fintype.card G.edgeSet : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε))]
    have hkd_nn : 0 ≤ (k : ℝ) * (d : ℝ) ^ 2 := by positivity
    nlinarith
  have hfloor : (⌊ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε))⌋₊ : ℝ) ≤
      (Fintype.card G.edgeSet : ℝ) :=
    (Nat.floor_le hN_nonneg).trans hN_le_real
  exact_mod_cast hfloor

private lemma dfs_contradiction_real {ε K D mR LR procR rR N1R : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) (hK1 : 1 ≤ K) (hε2D : 200 ≤ ε ^ 2 * D)
    (hm_ge : (1 - ε / 5) * (ε * K * D / 2) ≤ mR)
    (hm_lt : mR < (1 - ε / 5) * (ε * K * D / 2) + 1)
    (hL_lt : LR < ε ^ 2 * K * D / 10 + 1)
    (hproc_ge : mR - LR ≤ procR)
    (hr_gt : procR < (rR + 1) * K)
    (hsumR : rR * (K * D - mR) ≤ N1R)
    (hN1_le : N1R ≤ ε * K * D ^ 2 / (2 * (1 + ε))) : False := by
  have hK0 : 0 < K := by linarith
  have hD_pos : 0 < D := by nlinarith [sq_nonneg ε]
  have hε2KD : 200 ≤ ε ^ 2 * K * D := by
    have : 200 * 1 ≤ (ε ^ 2 * D) * K := by nlinarith
    linarith
  have h2K_le : 2 * K ≤ ε ^ 2 * K * D / 100 := by
    nlinarith [hε2D, hK0]
  have hrK_gt : (1 - 21 * ε / 50) * (ε * K * D / 2) < rR * K := by
    nlinarith
  have hcut_gt : (1 - ε / 2) * (K * D) < K * D - mR := by
    nlinarith
  have hrK_pos : 0 < (1 - 21 * ε / 50) * (ε * K * D / 2) := by
    have : 0 < 1 - 21 * ε / 50 := by linarith
    positivity
  have hcut_pos : 0 < (1 - ε / 2) * (K * D) := by
    have : 0 < 1 - ε / 2 := by linarith
    positivity
  have hprod_gt :
      (1 - 21 * ε / 50) * (ε * K * D / 2) * ((1 - ε / 2) * (K * D)) < K * N1R := by
    have h1 : (1 - 21 * ε / 50) * (ε * K * D / 2) * ((1 - ε / 2) * (K * D)) <
        (rR * K) * (K * D - mR) :=
      mul_lt_mul'' hrK_gt hcut_gt (le_of_lt hrK_pos) (le_of_lt hcut_pos)
    have h2 : (rR * K) * (K * D - mR) ≤ K * N1R := by
      have := mul_le_mul_of_nonneg_left hsumR (le_of_lt hK0)
      linarith
    exact lt_of_lt_of_le h1 h2
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have hKN1_le : (1 + ε) * (K * N1R) ≤ ε * K ^ 2 * D ^ 2 / 2 := by
    have h1 : K * N1R ≤ K * (ε * K * D ^ 2 / (2 * (1 + ε))) :=
      mul_le_mul_of_nonneg_left hN1_le (le_of_lt hK0)
    have h2 : (1 + ε) * (K * (ε * K * D ^ 2 / (2 * (1 + ε)))) = ε * K ^ 2 * D ^ 2 / 2 := by
      field_simp [ne_of_gt h1ε_pos]
    nlinarith
  have hfinal_lt :
      (1 + ε) * (1 - 21 * ε / 50) * (1 - ε / 2) * (ε * K ^ 2 * D ^ 2 / 2) <
        ε * K ^ 2 * D ^ 2 / 2 := by
    have h1 : (1 + ε) * ((1 - 21 * ε / 50) * (ε * K * D / 2) * ((1 - ε / 2) * (K * D))) <
        (1 + ε) * (K * N1R) :=
      mul_lt_mul_of_pos_left hprod_gt h1ε_pos
    have heq : (1 + ε) * ((1 - 21 * ε / 50) * (ε * K * D / 2) * ((1 - ε / 2) * (K * D))) =
        (1 + ε) * (1 - 21 * ε / 50) * (1 - ε / 2) * (ε * K ^ 2 * D ^ 2 / 2) := by
      ring
    linarith
  have hfactor_gt : 1 < (1 + ε) * (1 - 21 * ε / 50) * (1 - ε / 2) := by
    have hpoly : (1 + ε) * (1 - 21 * ε / 50) * (1 - ε / 2) - 1 =
        ε * (2 / 25 - 71 / 100 * ε + 21 / 100 * ε ^ 2) := by ring
    have hpos_inner : 0 < 2 / 25 - 71 / 100 * ε + 21 / 100 * ε ^ 2 := by
      nlinarith [sq_nonneg ε]
    nlinarith
  have hscale_pos : 0 < ε * K ^ 2 * D ^ 2 / 2 := by positivity
  nlinarith

/-- Deterministic DFS contradiction: on a `(k, d)`-vertex-expander `G : SimpleGraph (Fin n)` with
`k ≤ n`, `1 ≤ k`, `0 < ε ≤ 1 / 20`, and `d ≥ ⌈200 / ε ^ 2⌉₊`, if a query tape produces at least
`⌈(1 - ε / 5) * (ε * k * d / 2)⌉₊` positive answers among the first
`⌊ε * k * d ^ 2 / (2 * (1 + ε))⌋₊` queries, then `G.bondOpenGraph (dfsTapeEquiv G tape)` contains
a simple path of length at least `⌈ε ^ 2 * k * d / 10⌉₊`. -/
theorem dfs_exists_long_path_of_posQueries {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) (hk : 1 ≤ k)
    (hd : ⌈200 / ε ^ 2⌉₊ ≤ d) (hV : k ≤ n) (hexp : IsKDExpander G k d)
    (tape : Fin (Fintype.card G.edgeSet) → Bool)
    (hpos : ⌈(1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2)⌉₊ ≤
      ((Finset.univ.filter fun i : Fin (Fintype.card G.edgeSet) ↦
          i.1 < ⌊ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε))⌋₊).filter
        fun i ↦ tape i = true).card) :
    HasPathOfLength (G.bondOpenGraph (dfsTapeEquiv G tape))
      ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊ := by
  let N₁ : ℕ := ⌊ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε))⌋₊
  let m : ℕ := ⌈(1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2)⌉₊
  let L : ℕ := ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hD_ge : 200 / ε ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have hε2D : 200 ≤ ε ^ 2 * (d : ℝ) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    rwa [div_le_iff₀ hε2, mul_comm] at hD_ge
  have hD_pos : 0 < (d : ℝ) := by nlinarith [sq_nonneg ε]
  have hKD_ge : 200 ≤ (k : ℝ) * (d : ℝ) := by
    have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
    have hD_ge_200 : 200 ≤ (d : ℝ) := by nlinarith
    nlinarith
  have hN₁_le : N₁ ≤ Fintype.card G.edgeSet := queryBudget_le_card_edgeSet G hε0 hV hexp
  have hm_nonneg : 0 ≤ (1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2) := by
    have : 0 ≤ 1 - ε / 5 := by linarith
    positivity
  have hm_lt : (m : ℝ) < (1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2) + 1 :=
    Nat.ceil_lt_add_one hm_nonneg
  have hm_ge : (1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le_kd : m ≤ k * d := by
    have hR : (m : ℝ) ≤ ((k * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      nlinarith
    exact Nat.cast_le.mp hR
  have hkd_le_n : k * (d + 1) ≤ n := by
    simpa using card_ge_of_isKDExpander (by simpa using hV) hexp
  have hm_le_n : m ≤ n :=
    hm_le_kd.trans ((Nat.mul_le_mul_left k (Nat.le_succ d)).trans hkd_le_n)
  obtain ⟨t₁, _, ht₁_len⟩ := exists_time_queryLog_length_eq G (extendTape tape) hN₁_le
  have hm_le_vis₁ : m ≤ (dfsRun G (extendTape tape) t₁).visitedCard := by
    rcases dfsRun_posQueries_le_visitedCard G (extendTape tape) t₁ with hUempty | hpos_le
    · have hadd := dfsRun_visitedCard_add_unvisited G (extendTape tape) t₁
      rw [hUempty, Finset.card_empty, add_zero] at hadd
      omega
    · rw [ht₁_len] at hpos_le
      have hcard_le :
          ((Finset.univ.filter fun i : Fin (Fintype.card G.edgeSet) ↦ i.1 < N₁).filter
              fun i ↦ tape i = true).card ≤
            ((Finset.range N₁).filter fun i ↦ extendTape tape i = true).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin (Fintype.card G.edgeSet) ↦ i.1) ?_
          fun _ _ _ _ h ↦ Fin.ext h
        intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hi ⊢
        refine ⟨hi.1, ?_⟩
        rw [extendTape_of_lt tape i.2]
        exact hi.2
      exact hpos.trans (hcard_le.trans hpos_le)
  obtain ⟨t₂, ht₂_le, ht₂_vis⟩ := exists_time_visitedCard_eq G (extendTape tape) hm_le_vis₁
  set st₂ := dfsRun G (extendTape tape) t₂
  have hq₂_le : st₂.queryLog.length ≤ N₁ := by
    rw [← ht₁_len]
    exact dfsRun_queryLog_length_mono G (extendTape tape) ht₂_le
  by_contra hno
  have hact_le : st₂.active.length ≤ L :=
    dfsRun_active_length_le_of_not_hasPathOfLength G tape t₂ L hno
  have hvis_eq : st₂.processed.card + st₂.active.length = m := by
    rw [← GraphDFSState.visitedCard_def]
    exact ht₂_vis
  let r : ℕ := st₂.processed.card / k
  obtain ⟨f, hf_sub, hf_card, hf_disj⟩ :=
    exists_disjoint_subsets_card_eq st₂.processed k r (Nat.div_mul_le_self _ _)
  have hpart := dfsRun_partition G (extendTape tape) t₂
  have hcut_i : ∀ i : Fin r, k * d - m ≤ G.edgeCountBetween (f i) st₂.unvisited := fun i ↦ by
    have hN : k * d ≤ (G.externalNeighborFinset (f i)).card :=
      (isKDExpander_iff G k d).mp hexp (f i) (hf_card i)
    have hsub : G.externalNeighborFinset (f i) ⊆
        (G.externalNeighborFinset (f i) ∩ st₂.unvisited) ∪
          (st₂.processed ∪ st₂.active.toFinset) := by
      intro v hv
      have huniv : v ∈ st₂.processed ∪ st₂.active.toFinset ∪ st₂.unvisited := by
        rw [hpart.2.2.2.2]
        exact Finset.mem_univ v
      rcases Finset.mem_union.mp huniv with hwa | hu
      · exact Finset.mem_union_right _ hwa
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hu⟩)
    have hwa_card : (st₂.processed ∪ st₂.active.toFinset).card ≤ m := by
      calc
        (st₂.processed ∪ st₂.active.toFinset).card
            ≤ st₂.processed.card + st₂.active.toFinset.card := Finset.card_union_le _ _
        _ ≤ st₂.processed.card + st₂.active.length :=
          Nat.add_le_add_left (List.toFinset_card_le _) _
        _ = m := hvis_eq
    have hcard_split : (G.externalNeighborFinset (f i)).card ≤
        (G.externalNeighborFinset (f i) ∩ st₂.unvisited).card + m := by
      calc
        (G.externalNeighborFinset (f i)).card
            ≤ ((G.externalNeighborFinset (f i) ∩ st₂.unvisited) ∪
                (st₂.processed ∪ st₂.active.toFinset)).card := Finset.card_le_card hsub
        _ ≤ (G.externalNeighborFinset (f i) ∩ st₂.unvisited).card +
              (st₂.processed ∪ st₂.active.toFinset).card := Finset.card_union_le _ _
        _ ≤ (G.externalNeighborFinset (f i) ∩ st₂.unvisited).card + m :=
          Nat.add_le_add_left hwa_card _
    have hedge_i := card_inter_externalNeighborFinset_le_edgeCountBetween G (f i) st₂.unvisited
    omega
  have hsum_le : r * (k * d - m) ≤ N₁ := by
    calc
      r * (k * d - m) = ∑ _i : Fin r, (k * d - m) := by simp
      _ ≤ ∑ i : Fin r, G.edgeCountBetween (f i) st₂.unvisited :=
        Finset.sum_le_sum fun i _ ↦ hcut_i i
      _ = G.edgeCountBetween ((Finset.univ : Finset (Fin r)).biUnion f) st₂.unvisited := by
        symm
        exact edgeCountBetween_biUnion_left G Finset.univ f
          (fun i _ j _ hij ↦ hf_disj (Set.mem_univ i) (Set.mem_univ j) hij) st₂.unvisited
      _ ≤ G.edgeCountBetween st₂.processed st₂.unvisited :=
        SimpleGraph.edgeCountBetween_mono le_rfl (Finset.biUnion_subset.mpr fun i _ ↦ hf_sub i)
          (Finset.Subset.refl _)
      _ ≤ st₂.queryLog.length :=
        dfsRun_edgeCountBetween_processed_unvisited_le_queryLog G (extendTape tape) t₂
      _ ≤ N₁ := hq₂_le
  have hsumR : (r : ℝ) * ((k : ℝ) * (d : ℝ) - (m : ℝ)) ≤ (N₁ : ℝ) := by
    have hcast : ((r * (k * d - m) : ℕ) : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr hsum_le
    rwa [Nat.cast_mul, Nat.cast_sub hm_le_kd, Nat.cast_mul] at hcast
  have hL_lt : (L : ℝ) < ε ^ 2 * (k : ℝ) * (d : ℝ) / 10 + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ ε ^ 2 * (k : ℝ) * (d : ℝ) / 10)
  have hr_nat : st₂.processed.card < (r + 1) * k := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add (by omega)
  have hr_gt : (st₂.processed.card : ℝ) < ((r : ℝ) + 1) * (k : ℝ) := by
    have hcast : (st₂.processed.card : ℝ) < (((r + 1) * k : ℕ) : ℝ) := Nat.cast_lt.mpr hr_nat
    simpa [Nat.cast_mul, Nat.cast_add] using hcast
  have hproc_ge : (m : ℝ) - (L : ℝ) ≤ (st₂.processed.card : ℝ) := by
    have h1 : (st₂.processed.card : ℝ) + (st₂.active.length : ℝ) = (m : ℝ) := by
      exact_mod_cast hvis_eq
    have h2 : (st₂.active.length : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hact_le
    linarith
  have hN₁_le_R : (N₁ : ℝ) ≤ ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε)) :=
    Nat.floor_le (by positivity)
  exact dfs_contradiction_real hε0 hε hK1 hε2D hm_ge hm_lt hL_lt hproc_ge hr_gt hsumR hN₁_le_R

end DeterministicDFS

section TheoremTwo

/-- Quantitative long-path bound for percolated vertex-expanders: for any `0 < ε ≤ 1 / 20`,
`d ≥ ⌈200 / ε ^ 2⌉₊`, any `(k, d)`-vertex-expander `G` on at least `k` vertices, and
`p = (1 + ε) / d`, the bond percolation subgraph `G_p` contains a simple path of length at least
`⌈ε ^ 2 * k * d / 10⌉₊` with probability at least `1 - exp(-(ε ^ 3 / 800) * k * d)`. -/
theorem long_path_percolated_expander_explicit {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k d : ℕ} {ε : ℝ} {p : unitInterval}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) (hd : ⌈200 / ε ^ 2⌉₊ ≤ d)
    (hV : k ≤ Fintype.card V) (hexp : IsKDExpander G k d)
    (hp : (p : ℝ) = (1 + ε) / (d : ℝ)) :
    1 - Real.exp (-(ε ^ 3 / 800) * ((k : ℝ) * (d : ℝ))) ≤
      (G.bondMeasure p).real (bondHasPathEvent G ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, sub_self]
    exact MeasureTheory.measureReal_nonneg
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  set n : ℕ := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap e
  let φ : G' ↪g G := ⟨e.toEmbedding, Iff.rfl⟩
  have hle_emb :
      (G'.bondMeasure p).real (bondHasPathEvent G' ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊) ≤
        (G.bondMeasure p).real (bondHasPathEvent G ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊) :=
    bondHasPathEvent_mono_embedding φ _ p
  have hexp' : IsKDExpander G' k d := isKDExpander_comap_equiv e hexp
  refine le_trans ?_ hle_emb
  classical
  let M : ℕ := Fintype.card G'.edgeSet
  let N₁ : ℕ := ⌊ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε))⌋₊
  let m : ℕ := ⌈(1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2)⌉₊
  let L : ℕ := ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hD_ge : 200 / ε ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have hε2D : 200 ≤ ε ^ 2 * (d : ℝ) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    rwa [div_le_iff₀ hε2, mul_comm] at hD_ge
  have hε2KD : 200 ≤ ε ^ 2 * (k : ℝ) * (d : ℝ) := by
    have : 200 * 1 ≤ (ε ^ 2 * (d : ℝ)) * (k : ℝ) := by nlinarith
    linarith
  have hD_pos : 0 < (d : ℝ) := by nlinarith [sq_nonneg ε]
  have hN₁_le : N₁ ≤ M := queryBudget_le_card_edgeSet G' hε0 hV hexp'
  let s : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 < N₁
  have hs_card : s.card = N₁ := by
    rw [← Finset.card_range N₁]
    refine Finset.card_bij (fun (i : Fin M) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext hEq
    · intro j hj
      have hjN : j < N₁ := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hjN hN₁_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjN⟩, rfl⟩
  let μ : Measure (Fin M → Bool) := bernoulliHomMeasure (Fin M) p
  let Good : Set (Fin M → Bool) := {tape | m ≤ (s.filter fun i ↦ tape i = true).card}
  have hGood_sub : Good ⊆ dfsTapeEquiv G' ⁻¹' bondHasPathEvent G' L := fun tape htape ↦ by
    rw [Set.mem_preimage, mem_bondHasPathEvent_iff]
    exact dfs_exists_long_path_of_posQueries G' hε0 hε hk hd hV hexp' tape htape
  have hGood_meas : MeasurableSet Good := by
    rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  have hprob_ge : 1 - μ.real Goodᶜ ≤ (G'.bondMeasure p).real (bondHasPathEvent G' L) := by
    rw [← bernoulliHomMeasure_real_preimage_dfsTapeEquiv G' p (bondHasPathEvent G' L)]
    have hcompl : μ.real Good = 1 - μ.real Goodᶜ := by
      have h := MeasureTheory.probReal_compl_eq_one_sub (μ := μ) hGood_meas
      linarith
    rw [← hcompl]
    exact MeasureTheory.measureReal_mono hGood_sub
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have hNp_gt : ε * (k : ℝ) * (d : ℝ) / 2 - 1 < (N₁ : ℝ) * (p : ℝ) := by
    have hfl : ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε)) - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor _
    have hp_pos : 0 < (p : ℝ) := by rw [hp]; positivity
    have hmul : (ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε)) - 1) * (p : ℝ) <
        (N₁ : ℝ) * (p : ℝ) :=
      mul_lt_mul_of_pos_right hfl hp_pos
    have hsimp : (ε * (k : ℝ) * (d : ℝ) ^ 2 / (2 * (1 + ε)) - 1) * (p : ℝ) =
        ε * (k : ℝ) * (d : ℝ) / 2 - (1 + ε) / (d : ℝ) := by
      rw [hp]
      field_simp [ne_of_gt h1ε_pos, ne_of_gt hD_pos]
    have hdiv_le : (1 + ε) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hD_pos]
      nlinarith [sq_nonneg ε]
    linarith
  have hm_le_mean : (m : ℝ) ≤ (1 - ε / 10) * ((s.card : ℝ) * (p : ℝ)) := by
    rw [hs_card]
    have hm_nonneg : 0 ≤ (1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2) := by
      have : 0 ≤ 1 - ε / 5 := by linarith
      positivity
    have hm_lt : (m : ℝ) < (1 - ε / 5) * (ε * (k : ℝ) * (d : ℝ) / 2) + 1 :=
      Nat.ceil_lt_add_one hm_nonneg
    have h1m : 0 < 1 - ε / 10 := by linarith
    have hstep : (1 - ε / 10) * (ε * (k : ℝ) * (d : ℝ) / 2 - 1) <
        (1 - ε / 10) * ((N₁ : ℝ) * (p : ℝ)) :=
      mul_lt_mul_of_pos_left hNp_gt h1m
    nlinarith
  have hBad_sub : Goodᶜ ⊆
      {tape | ((s.filter fun i ↦ tape i = true).card : ℝ) ≤
        (1 - ε / 10) * ((s.card : ℝ) * (p : ℝ))} := by
    intro tape htape
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Good] at htape ⊢
    have hlt : ((s.filter fun i ↦ tape i = true).card : ℝ) < (m : ℝ) := Nat.cast_lt.mpr htape
    exact le_trans (le_of_lt hlt) hm_le_mean
  have hChernoff : μ.real Goodᶜ ≤ Real.exp (-((s.card : ℝ) * (p : ℝ)) * (ε / 10) ^ 2 / 2) :=
    (MeasureTheory.measureReal_mono hBad_sub).trans
      (ProbabilityTheory.bernoulliHomMeasure_real_card_true_le_exp p s (δ := ε / 10)
        (by positivity))
  have hexp_le :
      Real.exp (-((s.card : ℝ) * (p : ℝ)) * (ε / 10) ^ 2 / 2) ≤
        Real.exp (-(ε ^ 3 / 800) * ((k : ℝ) * (d : ℝ))) := by
    rw [hs_card]
    apply Real.exp_le_exp.mpr
    have hεKD_ge : 200 ≤ ε * (k : ℝ) * (d : ℝ) := by
      have : ε ^ 2 * (k : ℝ) * (d : ℝ) ≤ ε * (k : ℝ) * (d : ℝ) := by nlinarith [hK1, hD_pos]
      linarith
    have hNp_quarter : ε * (k : ℝ) * (d : ℝ) / 4 ≤ (N₁ : ℝ) * (p : ℝ) := by linarith
    have hε2_nn : 0 ≤ ε ^ 2 / 200 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hNp_quarter hε2_nn
    linarith
  linarith

/-- Long paths in percolated `(k, d)`-vertex-expanders: for sufficiently small `ε > 0`, there exist
`d₀` and `c > 0` (depending only on `ε`) such that for every `k, d ∈ ℕ` with `d ≥ d₀`, every
`(k, d)`-vertex-expander `G` on at least `k` vertices, and `p = (1 + ε) / d`, the percolated graph
`G_p` contains a simple path of length at least `ε ^ 2 * k * d / 10` with probability at least
`1 - exp(-c * k * d)`. -/
theorem long_path_percolated_expander.{u} :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k d : ℕ) (p : unitInterval),
          d₀ ≤ d → k ≤ Fintype.card V → IsKDExpander G k d →
          (p : ℝ) = (1 + ε) / (d : ℝ) →
          1 - Real.exp (-c * ((k : ℝ) * (d : ℝ))) ≤
            (G.bondMeasure p).real (bondHasPathEvent G ⌈ε ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊) := by
  refine ⟨1 / 20, by norm_num, fun ε hε0 hε ↦ ⟨⌈200 / ε ^ 2⌉₊, ε ^ 3 / 800, by positivity, ?_⟩⟩
  intro V _ G k d p hd hV hexp hp
  exact long_path_percolated_expander_explicit G hε0 hε hd hV hexp hp

end TheoremTwo

end Papers.arxiv_2407_11495
