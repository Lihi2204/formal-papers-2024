module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.BalancedExact

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Balanced Benchmarks and Rainbow Simonovits Theorem

Intended-domain balancedness witnesses (`edgeCountParameter` with `a = 0` and
`vertexScaledEdgeParameter` with `a = 1 > 0`) and exact Rainbow Simonovits theorems derived from
Proposition 4.6 (`\label{prop4.5}`) and Theorem 4.3 (`\label{main}` / Section 4) of Dániel Gerbner,
Hilal Hama Karim, and Gaurav Kucheriya, *On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 318 and 366–377), proved under standard Lean
axioms.

## Main declarations

- **Balancedness benchmarks (`Papers.«arxiv-2410.09617»`)**:
  `isBalancedForWithExp_edgeCountParameter_zero`, `isBalancedForNonneg_edgeCountParameter`,
  `vertexScaledEdgeParameter`, `vertexScaledEdgeParameter_def`, `vertexScaledEdgeParameter_apply`,
  `isBalancedFor_vertexScaledEdgeParameter`, `isStronglyESSStable_vertexScaledEdgeParameter`.
- **Rainbow Simonovits exact theorems**:
  `eventually_partitionTuranFun_edgeCount_rainbowPartition_of_isEdgeCritical`,
  `eventually_partitionTuranFun_edgeCount_rainbowPartition_top`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Line 318 (Simonovits edge-critical exactness, `a = 0`):
  `isBalancedForWithExp_edgeCountParameter_zero`, `isBalancedForNonneg_edgeCountParameter`,
  `eventually_partitionTuranFun_edgeCount_rainbowPartition_of_isEdgeCritical`,
  `eventually_partitionTuranFun_edgeCount_rainbowPartition_top`.
- Lines 302 & 320 (`a > 0` non-vacuity benchmark): `vertexScaledEdgeParameter`,
  `isBalancedFor_vertexScaledEdgeParameter`, `isStronglyESSStable_vertexScaledEdgeParameter`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics Finset SimpleGraph

section BenchmarksAndRainbowSimonovits

private lemma edgeCountParameter_sub_of_le {V : Type} [Fintype V]
    {G G' : SimpleGraph V} (hle : G' ≤ G) :
    edgeCountParameter G - edgeCountParameter G' = (editDist G G' : ℝ) := by
  classical
  simp only [edgeCountParameter_apply, editDist_eq_card_sdiff_of_le hle]
  have hcast : ((#(G.edgeFinset \ G'.edgeFinset) : ℕ) : ℝ) + (#G'.edgeFinset : ℝ) =
      (#G.edgeFinset : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hle)
  linarith

private lemma edgeCountParameter_sup_fromEdgeSet {V : Type} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnG : ¬ G.Adj u v) :
    edgeCountParameter (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) = edgeCountParameter G + 1 := by
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have h1 := editDist_sup_fromEdgeSet_of_le (G := G') (H := G)
    le_sup_left (Or.inr ⟨Set.mem_singleton _, huv⟩) hnG
  change editDist G' G' + 1 = editDist G' G at h1; rw [editDist_self] at h1
  have hsub := edgeCountParameter_sub_of_le (G := G') (G' := G) le_sup_left
  rw [← h1, Nat.cast_one] at hsub; linarith

private lemma edgeCountParameter_cloneVertex {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeCountParameter (cloneVertex G v) = edgeCountParameter G + (G.degree v : ℝ) := by
  simp only [edgeCountParameter_apply]; exact_mod_cast card_edgeFinset_cloneVertex G v

private lemma degree_ge_of_isCompleteMultipartiteWithRealMinPart {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) {B : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsCompleteMultipartiteWithRealMinPart ℓ B G) (v : Fin n) : B ≤ (G.degree v : ℝ) := by
  classical
  obtain ⟨Vp, _, hcard, ⟨e⟩⟩ := (isCompleteMultipartiteWithRealMinPart_def _ _ _).mp hG
  let i₁ : Fin ℓ := if (e v).1.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi : i₁ ≠ (e v).1 := by
    dsimp [i₁]; split_ifs with h0
    · exact Fin.ne_of_val_ne (by dsimp; omega)
    · exact Fin.ne_of_val_ne (Ne.symm h0)
  let emb : Vp i₁ ↪ Fin n := ⟨fun y ↦ e.symm ⟨i₁, y⟩,
    fun _ _ heq ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.symm.injective heq)).2⟩
  have hsub : univ.map emb ⊆ G.neighborFinset v := fun w hw ↦ by
    rcases Finset.mem_map.mp hw with ⟨y, _, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]; refine e.map_rel_iff.mp ?_
    change (e v).1 ≠ (e (e.symm ⟨i₁, y⟩)).1; rw [RelIso.apply_symm_apply]; exact hi.symm
  have hle : Fintype.card (Vp i₁) ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]; simpa using Finset.card_le_card hsub
  exact (hcard i₁).trans (Nat.cast_le.mpr hle)

/-- `edgeCountParameter` satisfies `IsBalancedForWithExp k 0` for every `k ≥ 3`. -/
theorem isBalancedForWithExp_edgeCountParameter_zero {k : ℕ} (hk : 3 ≤ k) :
    edgeCountParameter.IsBalancedForWithExp k 0 := by
  classical
  rw [GraphParameter.isBalancedForWithExp_def]
  refine ⟨by omega, ⟨1, zero_lt_one, ?_⟩, ⟨1, zero_lt_one, ?_⟩, fun c _ ↦ ?_, fun _ _ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _ G u v huv hnG
    rw [edgeCountParameter_sup_fromEdgeSet G huv hnG, Real.rpow_zero]; norm_num
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _ G v
    rw [edgeCountParameter_cloneVertex G v, zero_add, Real.rpow_one, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast (G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
  · refine ⟨min c 1, max c 1, 1, by positivity, (min_le_left _ _).trans (le_max_left _ _),
      fun n _ G hG ↦ ⟨fun u v huv hnG ↦ ?_, fun v ↦ ?_⟩⟩
    · rw [edgeCountParameter_sup_fromEdgeSet G huv hnG, Real.rpow_zero]
      exact ⟨by linarith [min_le_right c 1], by linarith [le_max_right c 1]⟩
    · rw [edgeCountParameter_cloneVertex G v, zero_add, Real.rpow_one, add_sub_cancel_left]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlb := degree_ge_of_isCompleteMultipartiteWithRealMinPart (by omega) hG v
      have hub : (G.degree v : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left c 1) hn_nn).trans hlb,
        hub.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_right c 1) hn_nn)⟩
  · refine ⟨1, 1, 1, zero_lt_one, le_rfl, fun n _ G G' _ hle ↦ ?_⟩
    rw [edgeCountParameter_sub_of_le hle, Real.rpow_zero]; simp

/-- `edgeCountParameter` satisfies `IsBalancedForNonneg k` for every `k ≥ 3`. -/
theorem isBalancedForNonneg_edgeCountParameter {k : ℕ} (hk : 3 ≤ k) :
    edgeCountParameter.IsBalancedForNonneg k :=
  (GraphParameter.isBalancedForNonneg_def _ _).mpr
    ⟨0, le_rfl, isBalancedForWithExp_edgeCountParameter_zero hk⟩

/-- The **vertex-scaled edge count parameter** `h(G) = |V(G)| · |E(G)|`, an intended-domain
benchmark with strictly positive balancedness exponent `a = 1 > 0`. -/
@[expose] noncomputable def vertexScaledEdgeParameter : GraphParameter where
  toFun {V} _ G := (Fintype.card V : ℝ) * edgeCountParameter G
  congr_iso {_ _} _ _ {_ _} e := by
    rw [Fintype.card_congr e.toEquiv, edgeCountParameter.apply_congr e]

/-- Unfolding lemma for `vertexScaledEdgeParameter`. -/
lemma vertexScaledEdgeParameter_def :
    vertexScaledEdgeParameter =
      { toFun := fun {V} _ G ↦ (Fintype.card V : ℝ) * edgeCountParameter G
        congr_iso := fun {_ _} _ _ {_ _} e ↦ by
          rw [Fintype.card_congr e.toEquiv, edgeCountParameter.apply_congr e] } := rfl

/-- Evaluation formula for `vertexScaledEdgeParameter` on a decidable finite simple graph. -/
@[simp]
theorem vertexScaledEdgeParameter_apply {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    vertexScaledEdgeParameter G = (Fintype.card V : ℝ) * (#G.edgeFinset : ℝ) := by
  change (Fintype.card V : ℝ) * edgeCountParameter G = _; rw [edgeCountParameter_apply]

private lemma vertexScaled_eq_mul {V : Type} [Fintype V] (G : SimpleGraph V) :
    vertexScaledEdgeParameter G = (Fintype.card V : ℝ) * edgeCountParameter G := rfl

private lemma edgeCountParameter_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCountParameter G ≤ (n : ℝ) ^ 2 := by
  classical
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ ↦
    (G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  rw [edgeCountParameter_apply]; exact_mod_cast (by nlinarith : #G.edgeFinset ≤ n ^ 2)

/-- `vertexScaledEdgeParameter` is balanced (`a = 1 > 0`) for every `k ≥ 3`. -/
theorem isBalancedFor_vertexScaledEdgeParameter {k : ℕ} (hk : 3 ≤ k) :
    vertexScaledEdgeParameter.IsBalancedFor k := by
  classical
  rw [GraphParameter.isBalancedFor_def]
  refine ⟨1, zero_lt_one, (GraphParameter.isBalancedForWithExp_def _ _ _).mpr
    ⟨by omega, ⟨1, zero_lt_one, ?_⟩, ⟨3, by norm_num, ?_⟩,
      fun c _ ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _ G u v huv hnG
    simp only [vertexScaled_eq_mul, Fintype.card_fin,
      edgeCountParameter_sup_fromEdgeSet G huv hnG, Real.rpow_one]
    rw [show (n : ℝ) * (edgeCountParameter G + 1) - (n : ℝ) * edgeCountParameter G = (n : ℝ)
      by ring, abs_of_nonneg (Nat.cast_nonneg n), one_mul]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 G v
    simp only [vertexScaled_eq_mul, Fintype.card_option, Fintype.card_fin,
      edgeCountParameter_cloneVertex G v, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    have hed_nn : 0 ≤ edgeCountParameter G := by rw [edgeCountParameter_apply]; positivity
    have hed_ub := edgeCountParameter_le_sq G
    have hdeg_ub : (G.degree v : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hdeg_nn : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
    have hdiff_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * (edgeCountParameter G + (G.degree v : ℝ)) -
        (n : ℝ) * edgeCountParameter G := by push_cast; nlinarith
    rw [abs_of_nonneg hdiff_nn]; push_cast; nlinarith
  · refine ⟨min c 1, max 3 c, 1, by positivity,
      (min_le_right c 1).trans ((show (1 : ℝ) ≤ 3 by norm_num).trans (le_max_left 3 c)),
      fun n hn1 G hG ↦ ⟨fun u v huv hnG ↦ ?_, fun v ↦ ?_⟩⟩
    · simp only [vertexScaled_eq_mul, Fintype.card_fin,
        edgeCountParameter_sup_fromEdgeSet G huv hnG, Real.rpow_one]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact ⟨by nlinarith [min_le_right c 1], by nlinarith [le_max_left 3 c]⟩
    · simp only [vertexScaled_eq_mul, Fintype.card_option, Fintype.card_fin,
        edgeCountParameter_cloneVertex G v, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
      have hed_nn : 0 ≤ edgeCountParameter G := by rw [edgeCountParameter_apply]; positivity
      have hed_ub := edgeCountParameter_le_sq G
      have hlb := degree_ge_of_isCompleteMultipartiteWithRealMinPart (by omega) hG v
      have hub : (G.degree v : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast
      exact ⟨by nlinarith [min_le_left c 1, mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg n)],
        by nlinarith [le_max_left 3 c]⟩
  · refine ⟨1, 1, 1, zero_lt_one, le_rfl, fun n _ G G' _ hle ↦ ?_⟩
    simp only [vertexScaled_eq_mul, Fintype.card_fin, Real.rpow_one]
    rw [show (n : ℝ) * edgeCountParameter G - (n : ℝ) * edgeCountParameter G' =
      (n : ℝ) * (edgeCountParameter G - edgeCountParameter G') by ring,
      edgeCountParameter_sub_of_le hle]
    exact ⟨by linarith, by linarith⟩

private lemma turanTypeFun_vertexScaledEdgeParameter (n : ℕ) {W : Type*}
    {F : SimpleGraph W} (hF : F ≠ ⊥) :
    turanTypeFun vertexScaledEdgeParameter n F =
      (n : ℝ) * turanTypeFun edgeCountParameter n F := by
  obtain ⟨G₁, hG₁_f, hG₁_eq⟩ := exists_eq_turanTypeFun vertexScaledEdgeParameter n hF
  obtain ⟨G₂, hG₂_f, hG₂_eq⟩ := exists_eq_turanTypeFun edgeCountParameter n hF
  have h1 := le_turanTypeFun vertexScaledEdgeParameter hG₂_f
  have h2 := le_turanTypeFun edgeCountParameter hG₁_f
  simp only [vertexScaled_eq_mul, Fintype.card_fin] at hG₁_eq h1
  exact le_antisymm (hG₁_eq ▸ mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) (hG₂_eq ▸ h1)

/-- `vertexScaledEdgeParameter` is strongly `k`-ESS-stable for every `k ≥ 3`. -/
theorem isStronglyESSStable_vertexScaledEdgeParameter {k : ℕ} (hk : 3 ≤ k) :
    vertexScaledEdgeParameter.IsStronglyESSStable k := by
  have hEdge := isStronglyESSStable_edgeCountParameter hk
  rw [GraphParameter.isStronglyESSStable_def] at hEdge ⊢
  have hne_bot : ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W),
      F.chromaticNumber = (k : ℕ∞) → F ≠ ⊥ := fun W _ F hchi hbot ↦ by
    subst hbot
    have hle : (⊥ : SimpleGraph W).chromaticNumber ≤ (1 : ℕ∞) :=
      chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩
    rw [hchi] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  refine ⟨?_, fun W _ F hF_chi G hG_free ⟨ε, hε_o, hε_lb⟩ ↦ ?_⟩
  · rw [GraphParameter.isStronglyESS_def] at *
    refine ⟨hEdge.1.1, fun W _ F hF_chi ↦ ?_⟩
    have ho := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO (hEdge.1.2 F hF_chi)
    refine ho.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · dsimp only; rw [turanTypeFun_vertexScaledEdgeParameter n (hne_bot F hF_chi),
        vertexScaled_eq_mul, Fintype.card_fin]; ring
    · dsimp only; rw [vertexScaled_eq_mul, Fintype.card_fin]
  · refine hEdge.2 F hF_chi G hG_free ⟨ε, hε_o, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hε_lb] with n hn1 hlb
    rw [turanTypeFun_vertexScaledEdgeParameter n (hne_bot F hF_chi), vertexScaled_eq_mul,
      Fintype.card_fin] at hlb
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    nlinarith

/-- **Rainbow Simonovits Theorem for general color-critical `F`**: for any finite `k`-chromatic
graph `F` (`k ≥ 3`) with a color-critical edge, the rainbow Turán function for edge count equals
`|E(T(n, k - 1))|` for all sufficiently large `n`. -/
theorem eventually_partitionTuranFun_edgeCount_rainbowPartition_of_isEdgeCritical
    {W : Type*} [Finite W] (F : SimpleGraph W) {k : ℕ} (hk : 3 ≤ k)
    (hχ : F.chromaticNumber = (k : ℕ∞)) (hcrit : F.IsEdgeCritical) :
    ∀ᶠ n in atTop,
      partitionTuranFun edgeCountParameter n (rainbowPartition F) =
        edgeCountParameter (turanGraph n (k - 1)) := by
  classical
  have hExact := (isBalancedForNonneg_edgeCountParameter hk).exact_of_isEdgeCritical
    (isStronglyESSStable_edgeCountParameter hk).isWeaklyESSStable
    (isEdgeCritical_rainbowPartition F hχ hcrit)
  have hnot_col : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hχ]
    intro hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  filter_upwards [hExact] with n ⟨T, ⟨Vp, _, ⟨e⟩⟩, hT_eq⟩
  have hTur_all : (rainbowPartition F).allowed (turanGraph n (k - 1)) := by
    rw [rainbowPartition_allowed]
    exact admitsRainbowFreeProperEdgeColoring_of_free (free_of_colorable hnot_col
      ⟨Coloring.mk (fun v : Fin n ↦ ⟨v.1 % (k - 1), Nat.mod_lt _ (by omega)⟩)
        fun {u v} huv ↦ Fin.ne_of_val_ne (turanGraph_adj.mp huv)⟩)
  have hlb := le_partitionTuranFun edgeCountParameter hTur_all
  have hT_col : T.Colorable (k - 1) := by
    obtain ⟨col⟩ : (completeMultipartiteGraph Vp).Colorable (k - 1) := by
      simpa using completeMultipartiteGraph.colorable Vp
    exact ⟨col.comp e.toHom⟩
  have hub : edgeCountParameter T ≤ edgeCountParameter (turanGraph n (k - 1)) := by
    simp only [edgeCountParameter_apply]; exact_mod_cast
      (by simpa [Fintype.card_fin] using
        (hT_col.cliqueFree (show k - 1 < (k - 1) + 1 by omega)).card_edgeFinset_le :
        #T.edgeFinset ≤ #(turanGraph n (k - 1)).edgeFinset)
  linarith

/-- **Rainbow Simonovits Theorem for `K_k`**: for every `k ≥ 3` and sufficiently large `n`,
`partitionTuranFun edgeCountParameter n (rainbowPartition ⊤)` equals
`edgeCountParameter (turanGraph n (k - 1))`. -/
theorem eventually_partitionTuranFun_edgeCount_rainbowPartition_top {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n in atTop,
      partitionTuranFun edgeCountParameter n (rainbowPartition (⊤ : SimpleGraph (Fin k))) =
        edgeCountParameter (turanGraph n (k - 1)) := by
  have hχ : (⊤ : SimpleGraph (Fin k)).chromaticNumber = (k : ℕ∞) := by simp [chromaticNumber_top]
  have hcrit : (⊤ : SimpleGraph (Fin k)).IsEdgeCritical := by
    rw [SimpleGraph.isEdgeCritical_iff]
    let u₀ : Fin k := ⟨0, by omega⟩; let v₀ : Fin k := ⟨1, by omega⟩
    refine ⟨s(u₀, v₀), by simp [u₀, v₀, Fin.ext_iff], ?_⟩
    rw [hχ]
    have hcol : ((⊤ : SimpleGraph (Fin k)).deleteEdges {s(u₀, v₀)}).Colorable (k - 1) := by
      refine ⟨Coloring.mk
        (fun x : Fin k ↦ if x.1 ≤ 1 then ⟨0, by omega⟩ else ⟨x.1 - 1, by omega⟩)
        fun {x y} hxy ↦ ?_⟩
      rw [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
      obtain ⟨hne, hn01⟩ := hxy; split_ifs with hx hy hy
      · exfalso; rcases (by omega : x.1 = 0 ∨ x.1 = 1) with hx0 | hx0 <;>
          rcases (by omega : y.1 = 0 ∨ y.1 = 1) with hy0 | hy0 <;>
          first | exact hne (Fin.ext (hx0.trans hy0.symm)) |
            exact hn01 (Or.inl ⟨Fin.ext hx0, Fin.ext hy0⟩) |
            exact hn01 (Or.inr ⟨Fin.ext hx0, Fin.ext hy0⟩)
      · exact Fin.ne_of_val_ne (by dsimp; omega)
      · exact Fin.ne_of_val_ne (by dsimp; omega)
      · exact Fin.ne_of_val_ne (by dsimp; have := Fin.val_injective.ne hne; omega)
    exact lt_of_le_of_lt (chromaticNumber_le_iff_colorable.mpr hcol) (by exact_mod_cast (by omega))
  exact eventually_partitionTuranFun_edgeCount_rainbowPartition_of_isEdgeCritical _ hk hχ hcrit

end BenchmarksAndRainbowSimonovits

end Papers.arxiv_2410_09617
