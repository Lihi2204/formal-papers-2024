module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Bailey, David Brown, Michael Snyder,
   Nicole Turner, "Dot Product Representations of Graphs Using Tropical Arithmetic",
   arXiv:2402.14953v1, https://arxiv.org/abs/2402.14953. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.TropicalDotProduct

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Tropical Dot Product Representations: Preliminaries and Existence (Sections 2–5)

Faithful formalization of Sections 2–5 of Bailey–Brown–Snyder–Turner (`arXiv:2402.14953v1`,
`Tropical_ArXiv.tex`, lines 61–220) under standard Lean axioms, stated on canonical `SimpleGraph`,
`MinTropical (WithTop ℝ)`, and `MaxTropical (WithBot ℝ)` carriers while proving the paper's
arbitrary-threshold `t > 0` constructions and inductive bounds directly.

## Main declarations

- Sec 2.2: `threshold_four_way_characterization`, `threshold_compl_iff`, `chvatal_hammer_le`,
  `chvatal_hammer_triangle_free`
- Sec 3: `every_graph_has_dot_product_rep_card_edgeSet`, `every_graph_has_dot_product_rep`
- Sec 4: `tropical_semiring_neg_iso`, `max_tropical_dotProduct_le_iff`
- Sec 5: `minPlusUpperTriangularVec`, `minPlusUpperTriangularVec_adj_bounds`,
  `minPlusUpperTriangularVec_nonadj_eq`, `minPlusUpperTriangularVec_isRep`,
  `every_graph_has_min_tropical_dpr_of_pos`, `every_graph_has_min_tropical_dpr`,
  `extendMinTropicalByVertex`, `extendMinTropicalByVertex_isRep`,
  `min_tropical_dim_le_induce_compl_add_one`, `card_two_min_tropical_rep_of_pos`,
  `min_tropical_dim_le_card_sub_one`, `maxPlusDiagConstruction`,
  `maxPlusDiagConstruction_adj_eq`, `maxPlusDiagConstruction_nonadj_le`,
  `maxPlusDiagConstruction_isRep`, `every_graph_has_max_tropical_dpr_of_pos`,
  `every_graph_has_max_tropical_dpr`, `min_tropical_rep_rescale`, `max_tropical_rep_rescale`,
  `hasMinTropicalDotProductRep_iff_at_threshold`, `hasMaxTropicalDotProductRep_iff_at_threshold`,
  `hasMinTropicalDotProductRep_iff_exists_at_threshold`,
  `hasMaxTropicalDotProductRep_iff_exists_at_threshold`,
  `minTropicalDotProductDim_eq_sInf_at_threshold`, `maxTropicalDotProductDim_eq_sInf_at_threshold`

## Source correspondence (`Tropical_ArXiv.tex`)

- `L84-106` (Sec 2.2): `threshold_four_way_characterization`, `threshold_compl_iff`,
  `chvatal_hammer_le`, `chvatal_hammer_triangle_free`.
- `L111-115` (Sec 3): `every_graph_has_dot_product_rep_card_edgeSet`,
  `every_graph_has_dot_product_rep`.
- `L143-167` (Sec 4): `tropical_semiring_neg_iso`, `max_tropical_dotProduct_le_iff`.
- `L175-184` (Sec 5 Thm): `minPlusUpperTriangularVec`, `minPlusUpperTriangularVec_adj_bounds`,
  `minPlusUpperTriangularVec_nonadj_eq`, `minPlusUpperTriangularVec_isRep`,
  `every_graph_has_min_tropical_dpr_of_pos`, `every_graph_has_min_tropical_dpr`.
- `L186-198` (Sec 5 Cor `\ref{g-v}`): `extendMinTropicalByVertex`,
  `extendMinTropicalByVertex_isRep`, `min_tropical_dim_le_induce_compl_add_one`.
- `L200-203` (Sec 5 Cor): `card_two_min_tropical_rep_of_pos`, `min_tropical_dim_le_card_sub_one`.
- `L205-213` (Sec 5 Thm): `maxPlusDiagConstruction`, `maxPlusDiagConstruction_adj_eq`,
  `maxPlusDiagConstruction_nonadj_le`, `maxPlusDiagConstruction_isRep`,
  `every_graph_has_max_tropical_dpr_of_pos`, `every_graph_has_max_tropical_dpr`.
- `L216-217` (Sec 5 Thm): `min_tropical_rep_rescale`, `max_tropical_rep_rescale`,
  `hasMinTropicalDotProductRep_iff_at_threshold`, `hasMaxTropicalDotProductRep_iff_at_threshold`,
  `minTropicalDotProductDim_eq_sInf_at_threshold`, `maxTropicalDotProductDim_eq_sInf_at_threshold`.

## Formalization Notes

1. `L183`: for an edge `v_i v_j ∈ E(G)` (`i < j`), the paper claims `f(v_i) ⊙ f(v_j) = 4t/3`;
   if a later vertex `v_r` (`r > j`) is non-adjacent to both, coordinate `r` yields `t/2 + t/2 = t`,
   so `t ≤ f(v_i) ⊙ f(v_j) ≤ 4t/3` (still `≥ t`).
2. `L200-203`: the `n - 1` proof picks an edge `uv ∈ E(G)` and states `t ≥ 0`, omitting
   edgeless graphs (e.g. `⊥` on `2` vertices, represented in 1D by `f u = f v = 0` for `t > 0`),
   `|V| ≤ 1` (dimension `0`), and requiring `t > 0`.
3. `L206-212`: the max-plus construction sets diagonal `j = i` to `t` and assumes `t ≥ 0`, giving
   `t + 0 = t ≥ t` on non-edges instead of `≤ 2t/3 < t`; replacing the diagonal with `2t/3` and
   requiring `t > 0` repairs the proof.
-/

public section

namespace Papers.arxiv_2402_14953

open SimpleGraph

/-! ### Section 2.2: Threshold graphs and the Chvátal–Hammer theorem -/

section Preliminaries

/-- **Four-way characterization of finite threshold graphs** (Section 2.2, `(1)–(4)`): strict
weighted, non-strict weighted, sequential isolated/universal build, and `{C₄, P₄, 2K₂}`-freeness.
-/
theorem threshold_four_way_characterization {V : Type*} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsThresholdGraph,
      ∃ (w : V → ℝ) (t : ℝ), G = weightedThresholdGraphLe w t,
      G.IsThresholdBuild,
      IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G) ∧
        IsEmpty (twoK2Graph ↪g G)] :=
  tfae_isThresholdGraph_weighted_build G

private lemma isEmpty_pathGraph_four_compl_iff {V : Type*} (G : SimpleGraph V) :
    IsEmpty (pathGraph 4 ↪g Gᶜ) ↔ IsEmpty (pathGraph 4 ↪g G) := by
  refine ⟨fun hC ↦ ⟨fun f ↦ hC.false ?_⟩, fun hG ↦ ⟨fun f ↦ hG.false ?_⟩⟩
  · exact (Embedding.complEquiv f).comp pathGraphFourComplIso.toEmbedding
  · have h1 : (pathGraph 4)ᶜ ↪g Gᶜᶜ := Embedding.complEquiv f
    rw [compl_compl] at h1
    exact h1.comp pathGraphFourComplIso.toEmbedding

/-- **Complement closure of threshold graphs** (Section 2.2): `Gᶜ` is threshold iff `G` is
threshold, proved via complement closure of `{C₄, P₄, 2K₂}`. -/
theorem threshold_compl_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    Gᶜ.IsThresholdGraph ↔ G.IsThresholdGraph := by
  have hGc := (threshold_four_way_characterization Gᶜ).out 1 4
  have hG := (threshold_four_way_characterization G).out 1 4
  have hC4 : IsEmpty (cycleGraph 4 ↪g Gᶜ) ↔ IsEmpty (twoK2Graph ↪g G) :=
    (isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl (G := G)).symm
  have h2K2 : IsEmpty (twoK2Graph ↪g Gᶜ) ↔ IsEmpty (cycleGraph 4 ↪g G) := by
    rw [isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl (G := Gᶜ), compl_compl]
  rw [hGc, hG, hC4, isEmpty_pathGraph_four_compl_iff G, h2K2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨c, b, a⟩, fun ⟨a, b, c⟩ ↦ ⟨c, b, a⟩⟩

/-- **Chvátal–Hammer upper bound** (Section 2.2): `G.thresholdDimension ≤ Nat.card V - G.indepNum`.
-/
theorem chvatal_hammer_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.thresholdDimension ≤ Nat.card V - G.indepNum :=
  G.thresholdDimension_le_natCard_sub_indepNum

/-- **Chvátal–Hammer theorem for triangle-free graphs** (Section 2.2): if `G.CliqueFree 3`, then
`G.thresholdDimension = Nat.card V - G.indepNum`. -/
theorem chvatal_hammer_triangle_free {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) :
    G.thresholdDimension = Nat.card V - G.indepNum :=
  hcf.thresholdDimension_eq_natCard_sub_indepNum

end Preliminaries

/-! ### Section 3: Classical dot product representations -/

section ClassicalDPR

/-- Every finite graph admits a classical DPR of dimension `Nat.card G.edgeSet`. -/
theorem every_graph_has_dot_product_rep_card_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.HasDotProductRep (Nat.card G.edgeSet) :=
  G.hasDotProductRep_card_edgeSet

/-- **Fiduccia–Scheinerman–Trenk–Zito existence** (Section 3): every finite graph admits a
classical `k`-dot product representation for some `k : ℕ`. -/
theorem every_graph_has_dot_product_rep {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.HasDotProductRep k :=
  G.exists_hasDotProductRep_of_finite

end ClassicalDPR

/-! ### Section 4: Tropical semirings and tropical dot products -/

section TropicalArithmetic

/-- Negation ring isomorphism `MaxTropical (WithBot ℝ) ≃+* MinTropical (WithTop ℝ)`. -/
noncomputable def tropical_semiring_neg_iso :
    MaxTropical (WithBot ℝ) ≃+* MinTropical (WithTop ℝ) :=
  MaxTropical.negRingEquivMinTropical

/-- Definitional expansion of `tropical_semiring_neg_iso`. -/
lemma tropical_semiring_neg_iso_def :
    tropical_semiring_neg_iso = MaxTropical.negRingEquivMinTropical :=
  (rfl)

/-- On finite real elements, `tropical_semiring_neg_iso` negates the underlying real number. -/
@[simp] theorem tropical_semiring_neg_iso_apply_coe (r : ℝ) :
    tropical_semiring_neg_iso (MaxTropical.trop (r : WithBot ℝ)) =
      MinTropical.trop ((-r : ℝ) : WithTop ℝ) :=
  (rfl)

private lemma sum_maxTropical_le_iff {ι : Type*} (s : Finset ι) (g : ι → MaxTropical (WithBot ℝ))
    (t : ℝ) :
    ∑ i ∈ s, g i ≤ MaxTropical.trop (t : WithBot ℝ) ↔
      ∀ i ∈ s, g i ≤ MaxTropical.trop (t : WithBot ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← MaxTropical.untrop_le_iff, MaxTropical.untrop_add, max_le_iff]
    simp only [MaxTropical.untrop_le_iff, ih, Finset.forall_mem_insert]

/-- In `MaxTropical (WithBot ℝ)`, `u ⬝ᵥ v ≤ trop t` iff every coordinate sum is at most `t`. -/
theorem max_tropical_dotProduct_le_iff {k : ℕ} (u v : Fin k → MaxTropical (WithBot ℝ)) (t : ℝ) :
    u ⬝ᵥ v ≤ MaxTropical.trop (t : WithBot ℝ) ↔
      ∀ i : Fin k, MaxTropical.untrop (u i) + MaxTropical.untrop (v i) ≤ (t : WithBot ℝ) := by
  rw [dotProduct, sum_maxTropical_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← MaxTropical.untrop_le_iff,
    MaxTropical.untrop_trop, MaxTropical.untrop_mul]

private lemma dotProduct_snoc {α : Type*} [NonUnitalNonAssocSemiring α] {k : ℕ}
    (a c : Fin k → α) (b d : α) : Fin.snoc a b ⬝ᵥ Fin.snoc c d = a ⬝ᵥ c + b * d := by
  simp [dotProduct, Fin.sum_univ_castSucc]

end TropicalArithmetic

/-! ### Section 5: Min-plus tropical existence for arbitrary `t > 0` -/

section MinTropicalExistence

/-- Upper-triangular min-plus vector assignment for `G` under `e : V ≃ Fin (Nat.card V)` and
threshold `t`: `trop (t / 3)` at `j = e v`, `0` (`∞`) at `j < e v`, `trop t` at `j > e v` if
adjacent, and `trop (t / 2)` otherwise. -/
noncomputable def minPlusUpperTriangularVec {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) : V → Fin (Nat.card V) → MinTropical (WithTop ℝ) :=
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  fun v j ↦
    if j = e v then MinTropical.trop ((t / 3 : ℝ) : WithTop ℝ)
    else if j < e v then 0
    else if G.Adj v (e.symm j) then MinTropical.trop (t : WithTop ℝ)
    else MinTropical.trop ((t / 2 : ℝ) : WithTop ℝ)

/-- Definitional expansion of `minPlusUpperTriangularVec`. -/
lemma minPlusUpperTriangularVec_def {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) :
    minPlusUpperTriangularVec G e t =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      fun v j ↦
        if j = e v then MinTropical.trop ((t / 3 : ℝ) : WithTop ℝ)
        else if j < e v then 0
        else if G.Adj v (e.symm j) then MinTropical.trop (t : WithTop ℝ)
        else MinTropical.trop ((t / 2 : ℝ) : WithTop ℝ) :=
  (rfl)

/-- Diagonal entry `j = e v` of `minPlusUpperTriangularVec` is `trop (t / 3)`. -/
@[simp] theorem minPlusUpperTriangularVec_apply_self {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) (v : V) :
    minPlusUpperTriangularVec G e t v (e v) = MinTropical.trop ((t / 3 : ℝ) : WithTop ℝ) := by
  simp [minPlusUpperTriangularVec]

/-- Lower-triangular entry `j < e v` of `minPlusUpperTriangularVec` equals `0` (`∞`). -/
@[simp] theorem minPlusUpperTriangularVec_apply_lt {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) {v : V} {j : Fin (Nat.card V)} (hj : j < e v) :
    minPlusUpperTriangularVec G e t v j = 0 := by
  simp [minPlusUpperTriangularVec, hj.ne, hj]

/-- Upper-triangular adjacent entry `e v < j` of `minPlusUpperTriangularVec` is `trop t`. -/
@[simp] theorem minPlusUpperTriangularVec_apply_gt_of_adj {V : Type*} (G : SimpleGraph V)
    [Finite V] (e : V ≃ Fin (Nat.card V)) (t : ℝ) {v : V} {j : Fin (Nat.card V)} (hj : e v < j)
    (hadj : G.Adj v (e.symm j)) :
    minPlusUpperTriangularVec G e t v j = MinTropical.trop (t : WithTop ℝ) := by
  simp [minPlusUpperTriangularVec, hj.ne', hj.not_gt, hadj]

/-- Upper-triangular non-adjacent entry `e v < j` of `minPlusUpperTriangularVec` is
`trop (t / 2)`. -/
@[simp] theorem minPlusUpperTriangularVec_apply_gt_of_not_adj {V : Type*} (G : SimpleGraph V)
    [Finite V] (e : V ≃ Fin (Nat.card V)) (t : ℝ) {v : V} {j : Fin (Nat.card V)} (hj : e v < j)
    (hadj : ¬ G.Adj v (e.symm j)) :
    minPlusUpperTriangularVec G e t v j = MinTropical.trop ((t / 2 : ℝ) : WithTop ℝ) := by
  simp [minPlusUpperTriangularVec, hj.ne', hj.not_gt, hadj]

private lemma minPlus_gt_ge_half {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {v : V} {j : Fin (Nat.card V)}
    (hj : e v < j) :
    ((t / 2 : ℝ) : WithTop ℝ) ≤ MinTropical.untrop (minPlusUpperTriangularVec G e t v j) := by
  by_cases hadj : G.Adj v (e.symm j)
  · rw [minPlusUpperTriangularVec_apply_gt_of_adj G e t hj hadj, MinTropical.untrop_trop,
      WithTop.coe_le_coe]; linarith
  · rw [minPlusUpperTriangularVec_apply_gt_of_not_adj G e t hj hadj, MinTropical.untrop_trop]

private lemma minPlus_ordered_ge {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t c : ℝ} (ht : 0 < t) (hct : c ≤ t) {u v : V} (hlt : e u < e v)
    (hdiag : (c : WithTop ℝ) ≤ MinTropical.untrop (minPlusUpperTriangularVec G e t u (e v)) +
      ((t / 3 : ℝ) : WithTop ℝ)) :
    MinTropical.trop (c : WithTop ℝ) ≤
      minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v := by
  rw [trop_le_dotProduct_minTropical_iff]; intro r
  rcases lt_trichotomy r (e v) with hrlt | rfl | hrgt
  · rw [minPlusUpperTriangularVec_apply_lt G e t hrlt]; simp
  · simpa only [minPlusUpperTriangularVec_apply_self, MinTropical.untrop_trop] using hdiag
  · calc (c : WithTop ℝ) ≤ ((t / 2 : ℝ) : WithTop ℝ) + ((t / 2 : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith
      _ ≤ _ := add_le_add (minPlus_gt_ge_half G e ht (hlt.trans hrgt))
          (minPlus_gt_ge_half G e ht hrgt)

private lemma minPlus_adj_bounds_ordered {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} (hlt : e u < e v)
    (hadj : G.Adj u v) :
    MinTropical.trop (t : WithTop ℝ) ≤
        minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v ∧
      minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v ≤
        MinTropical.trop ((4 * t / 3 : ℝ) : WithTop ℝ) := by
  have hadj' : G.Adj u (e.symm (e v)) := by simpa only [Equiv.symm_apply_apply] using hadj
  refine ⟨minPlus_ordered_ge G e ht le_rfl hlt ?_, ?_⟩
  · rw [minPlusUpperTriangularVec_apply_gt_of_adj G e t hlt hadj', MinTropical.untrop_trop,
      ← WithTop.coe_add, WithTop.coe_le_coe]; linarith
  · rw [dotProduct, ← IdempotentSemiring.tsum_def]
    have hle := IdempotentSemiring.tsum_le_of_mem
      (f := fun r ↦ minPlusUpperTriangularVec G e t u r * minPlusUpperTriangularVec G e t v r)
      (Finset.mem_univ (e v))
    rw [minPlusUpperTriangularVec_apply_gt_of_adj G e t hlt hadj',
      minPlusUpperTriangularVec_apply_self, ← MinTropical.trop_add] at hle
    refine hle.trans_eq (congrArg MinTropical.trop ?_)
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]; linarith

/-- For adjacent vertices `G.Adj u v` and any `t > 0`, the min-plus dot product of
`minPlusUpperTriangularVec` satisfies `trop t ≤ f u ⬝ᵥ f v ≤ trop (4 * t / 3)`. -/
theorem minPlusUpperTriangularVec_adj_bounds {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} (hadj : G.Adj u v) :
    MinTropical.trop (t : WithTop ℝ) ≤
        minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v ∧
      minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v ≤
        MinTropical.trop ((4 * t / 3 : ℝ) : WithTop ℝ) := by
  rcases lt_or_gt_of_ne (e.injective.ne (G.ne_of_adj hadj)) with h | h
  · exact minPlus_adj_bounds_ordered G e ht h hadj
  · rw [dotProduct_comm]; exact minPlus_adj_bounds_ordered G e ht h hadj.symm

private lemma minPlus_nonadj_eq_ordered {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} (hlt : e u < e v)
    (hnadj : ¬ G.Adj u v) :
    minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v =
      MinTropical.trop ((5 * t / 6 : ℝ) : WithTop ℝ) := by
  have hnadj' : ¬ G.Adj u (e.symm (e v)) := by
    simpa only [Equiv.symm_apply_apply] using hnadj
  apply le_antisymm
  · rw [dotProduct, ← IdempotentSemiring.tsum_def]
    have hle := IdempotentSemiring.tsum_le_of_mem
      (f := fun r ↦ minPlusUpperTriangularVec G e t u r * minPlusUpperTriangularVec G e t v r)
      (Finset.mem_univ (e v))
    rw [minPlusUpperTriangularVec_apply_gt_of_not_adj G e t hlt hnadj',
      minPlusUpperTriangularVec_apply_self, ← MinTropical.trop_add] at hle
    refine hle.trans_eq (congrArg MinTropical.trop ?_)
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]; linarith
  · refine minPlus_ordered_ge G e ht (by linarith) hlt ?_
    rw [minPlusUpperTriangularVec_apply_gt_of_not_adj G e t hlt hnadj', MinTropical.untrop_trop,
      ← WithTop.coe_add, WithTop.coe_le_coe]; linarith

/-- For distinct non-adjacent vertices `u ≠ v`, `¬ G.Adj u v`, and any `t > 0`, the min-plus dot
product of `minPlusUpperTriangularVec` equals `trop (5 * t / 6)`. -/
theorem minPlusUpperTriangularVec_nonadj_eq {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    minPlusUpperTriangularVec G e t u ⬝ᵥ minPlusUpperTriangularVec G e t v =
      MinTropical.trop ((5 * t / 6 : ℝ) : WithTop ℝ) := by
  rcases lt_or_gt_of_ne (e.injective.ne huv) with h | h
  · exact minPlus_nonadj_eq_ordered G e ht h hnadj
  · rw [dotProduct_comm]
    exact minPlus_nonadj_eq_ordered G e ht h (fun hvu ↦ hnadj hvu.symm)

/-- `minPlusUpperTriangularVec G e t` is a `(Nat.card V)`-dimensional min-plus tropical DPR of
`G` at any threshold `t > 0`. -/
theorem minPlusUpperTriangularVec_isRep {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) :
    G.IsMinTropicalDotProductRep (minPlusUpperTriangularVec G e t) t := by
  refine ⟨ht, fun u v huv ↦ ⟨fun hadj ↦ (minPlusUpperTriangularVec_adj_bounds G e ht hadj).1,
    fun hle ↦ ?_⟩⟩
  by_contra hnadj
  rw [minPlusUpperTriangularVec_nonadj_eq G e ht huv hnadj, ← MinTropical.untrop_le_iff,
    MinTropical.untrop_trop, MinTropical.untrop_trop, WithTop.coe_le_coe] at hle
  linarith

/-- **Min-plus existence at arbitrary `t > 0`** (Section 5): every finite graph on `n` vertices
admits an `n`-dimensional min-plus tropical DPR at any threshold `t > 0`. -/
theorem every_graph_has_min_tropical_dpr_of_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    {t : ℝ} (ht : 0 < t) :
    ∃ f : V → Fin (Nat.card V) → MinTropical (WithTop ℝ),
      G.IsMinTropicalDotProductRep f t := by
  let _ := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := V)).symm
  exact ⟨minPlusUpperTriangularVec G e t, minPlusUpperTriangularVec_isRep G e ht⟩

/-- **Min-plus tropical DPR existence** (Section 5): every finite graph admits a min-plus
tropical dot product representation. -/
theorem every_graph_has_min_tropical_dpr {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.HasMinTropicalDotProductRep k := by
  obtain ⟨f, hf⟩ := every_graph_has_min_tropical_dpr_of_pos G zero_lt_one
  exact ⟨Nat.card V, f, 1, hf⟩

end MinTropicalExistence

/-! ### Section 5: Vertex-deletion extension and recursive `n - 1` bound -/

section VertexExtensionAndBound

/-- Extension of a `k`-dimensional min-plus assignment `f` on `G - {v}` to `G` in dimension
`k + 1` at threshold `t`: maps `v` to `(∞_k, t / 3)`, neighbors of `v` to `(f u, t)`, and
non-neighbors `u ≠ v` to `(f u, t / 2)`. -/
noncomputable def extendMinTropicalByVertex {V : Type*} (G : SimpleGraph V) (v : V) {k : ℕ}
    (f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) :
    V → Fin (k + 1) → MinTropical (WithTop ℝ) :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  fun u ↦
    if hu : u = v then Fin.snoc (fun _ ↦ 0) (MinTropical.trop ((t / 3 : ℝ) : WithTop ℝ))
    else Fin.snoc (f ⟨u, hu⟩)
      (MinTropical.trop ((if G.Adj u v then t else t / 2 : ℝ) : WithTop ℝ))

/-- Definitional expansion of `extendMinTropicalByVertex`. -/
lemma extendMinTropicalByVertex_def {V : Type*} (G : SimpleGraph V) (v : V) {k : ℕ}
    (f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) :
    extendMinTropicalByVertex G v f t =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      fun u ↦
        if hu : u = v then Fin.snoc (fun _ ↦ 0) (MinTropical.trop ((t / 3 : ℝ) : WithTop ℝ))
        else Fin.snoc (f ⟨u, hu⟩)
          (MinTropical.trop ((if G.Adj u v then t else t / 2 : ℝ) : WithTop ℝ)) :=
  (rfl)

/-- Evaluation of `extendMinTropicalByVertex` at the added vertex `v`. -/
@[simp] theorem extendMinTropicalByVertex_apply_self {V : Type*} (G : SimpleGraph V) (v : V)
    {k : ℕ} (f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) :
    extendMinTropicalByVertex G v f t v =
      Fin.snoc (fun _ ↦ 0) (MinTropical.trop ((t / 3 : ℝ) : WithTop ℝ)) := by
  simp [extendMinTropicalByVertex]

/-- Evaluation of `extendMinTropicalByVertex` at a neighbor `u` of `v`. -/
@[simp] theorem extendMinTropicalByVertex_apply_of_adj {V : Type*} (G : SimpleGraph V) (v : V)
    {k : ℕ} (f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) {u : V}
    (huv : G.Adj u v) :
    extendMinTropicalByVertex G v f t u =
      Fin.snoc (f ⟨u, huv.ne⟩) (MinTropical.trop (t : WithTop ℝ)) := by
  simp [extendMinTropicalByVertex, huv.ne, huv]

/-- Evaluation of `extendMinTropicalByVertex` at a non-neighbor `u ≠ v` of `v`. -/
@[simp] theorem extendMinTropicalByVertex_apply_of_ne_of_not_adj {V : Type*} (G : SimpleGraph V)
    (v : V) {k : ℕ} (f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) {u : V}
    (hu : u ≠ v) (hadj : ¬ G.Adj u v) :
    extendMinTropicalByVertex G v f t u =
      Fin.snoc (f ⟨u, hu⟩) (MinTropical.trop ((t / 2 : ℝ) : WithTop ℝ)) := by
  simp [extendMinTropicalByVertex, hu, hadj]

private lemma extendMinTropicalByVertex_star_iff {V : Type*} (G : SimpleGraph V) (v : V) {k : ℕ}
    (f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)) {t : ℝ} (ht : 0 < t)
    {y : V} (hy : y ≠ v) :
    G.Adj v y ↔ MinTropical.trop (t : WithTop ℝ) ≤
      extendMinTropicalByVertex G v f t v ⬝ᵥ extendMinTropicalByVertex G v f t y := by
  have hzero : ((fun _ : Fin k ↦ (0 : MinTropical (WithTop ℝ))) ⬝ᵥ f ⟨y, hy⟩) = 0 := by
    simp [dotProduct]
  by_cases hadj : G.Adj y v
  · rw [extendMinTropicalByVertex_apply_self, extendMinTropicalByVertex_apply_of_adj G v f t hadj,
      dotProduct_snoc, hzero, zero_add, ← MinTropical.trop_add, ← MinTropical.untrop_le_iff,
      MinTropical.untrop_trop, MinTropical.untrop_trop, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact iff_of_true hadj.symm (by linarith)
  · rw [extendMinTropicalByVertex_apply_self,
      extendMinTropicalByVertex_apply_of_ne_of_not_adj G v f t hy hadj, dotProduct_snoc, hzero,
      zero_add, ← MinTropical.trop_add, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
      MinTropical.untrop_trop, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact iff_of_false (fun h ↦ hadj h.symm) (by linarith)

/-- **Vertex-deletion extension at arbitrary `t > 0`** (Section 5, Corollary `g-v`): extending a
`k`-dimensional min-plus DPR of `G.induce {v}ᶜ` at threshold `t > 0` produces a `(k + 1)`-
dimensional min-plus DPR of `G` at the same threshold `t`. -/
theorem extendMinTropicalByVertex_isRep {V : Type*} (G : SimpleGraph V) (v : V) {k : ℕ}
    {f : ({v}ᶜ : Set V) → Fin k → MinTropical (WithTop ℝ)} {t : ℝ}
    (hf : (G.induce ({v}ᶜ : Set V)).IsMinTropicalDotProductRep f t) :
    G.IsMinTropicalDotProductRep (extendMinTropicalByVertex G v f t) t := by
  classical
  refine ⟨hf.1, fun x y hxy ↦ ?_⟩
  by_cases hx : x = v
  · subst hx; exact extendMinTropicalByVertex_star_iff G x f hf.1 hxy.symm
  · by_cases hy : y = v
    · subst hy; rw [adj_comm, dotProduct_comm]
      exact extendMinTropicalByVertex_star_iff G y f hf.1 hx
    · have hsub : (⟨x, hx⟩ : ({v}ᶜ : Set V)) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      let cx : ℝ := if G.Adj x v then t else t / 2
      let cy : ℝ := if G.Adj y v then t else t / 2
      have hfx : extendMinTropicalByVertex G v f t x =
          Fin.snoc (f ⟨x, hx⟩) (MinTropical.trop (cx : WithTop ℝ)) := by
        by_cases h : G.Adj x v <;> simp [cx, h, hx]
      have hfy : extendMinTropicalByVertex G v f t y =
          Fin.snoc (f ⟨y, hy⟩) (MinTropical.trop (cy : WithTop ℝ)) := by
        by_cases h : G.Adj y v <;> simp [cy, h, hy]
      have htail : MinTropical.trop (t : WithTop ℝ) ≤
          MinTropical.trop (cx : WithTop ℝ) * MinTropical.trop (cy : WithTop ℝ) := by
        rw [← MinTropical.trop_add, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
          MinTropical.untrop_trop, ← WithTop.coe_add, WithTop.coe_le_coe]
        dsimp [cx, cy]; split_ifs <;> linarith [hf.1]
      rw [hfx, hfy, dotProduct_snoc, IdempotentSemiring.le_add_iff, and_iff_left htail,
        ← hf.2 hsub]
      rfl

/-- **Vertex-deletion bound** (Section 5, Corollary `g-v`):
`G.minTropicalDotProductDim ≤ (G.induce {v}ᶜ).minTropicalDotProductDim + 1`. -/
theorem min_tropical_dim_le_induce_compl_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.minTropicalDotProductDim ≤ (G.induce ({v}ᶜ : Set V)).minTropicalDotProductDim + 1 := by
  rw [minTropicalDotProductDim_le_iff]
  obtain ⟨f, t, hf⟩ :=
    (G.induce ({v}ᶜ : Set V)).hasMinTropicalDotProductRep_minTropicalDotProductDim
  exact ⟨extendMinTropicalByVertex G v f t, t, extendMinTropicalByVertex_isRep G v hf⟩

/-- **Two-vertex base case at arbitrary `t > 0`**: every `2`-vertex graph (`K₂` or `⊥`) admits a
`1`-dimensional min-plus tropical DPR at any threshold `t > 0`. -/
theorem card_two_min_tropical_rep_of_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V = 2) {t : ℝ} (ht : 0 < t) :
    ∃ f : V → Fin 1 → MinTropical (WithTop ℝ), G.IsMinTropicalDotProductRep f t := by
  classical
  let _ := Fintype.ofFinite V
  have hfc : Fintype.card V = 2 := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hmem : ∀ w : V, w = u ∨ w = v := fun w ↦ by
    by_contra! h
    let g : Fin 3 → V | 0 => u | 1 => v | 2 => w
    have hle := Fintype.card_le_of_injective g fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [g, huv.symm, h.1.symm]
    simp only [Fintype.card_fin] at hle; omega
  let c : ℝ := if G.Adj u v then t else 0
  refine ⟨fun _ _ ↦ MinTropical.trop (c : WithTop ℝ), ht, fun x y hxy ↦ ?_⟩
  have hadj_iff : G.Adj x y ↔ G.Adj u v := by
    rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
    · exact (hxy rfl).elim
    · exact Iff.rfl
    · exact adj_comm G x y
    · exact (hxy rfl).elim
  have hdot : (fun _ : Fin 1 ↦ MinTropical.trop (c : WithTop ℝ)) ⬝ᵥ
      (fun _ : Fin 1 ↦ MinTropical.trop (c : WithTop ℝ)) =
      MinTropical.trop ((c + c : ℝ) : WithTop ℝ) := by
    apply MinTropical.untrop_injective; simp [dotProduct, ← WithTop.coe_add]
  rw [hadj_iff, hdot, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
    MinTropical.untrop_trop, WithTop.coe_le_coe]
  by_cases hadj : G.Adj u v <;> simp [c, hadj] <;> linarith

private lemma min_tropical_dim_le_card_sub_one_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.minTropicalDotProductDim ≤ n - 1
  | 0, W, _, H, hcard => by
    have : IsEmpty W := (Finite.card_eq_zero_iff (α := W)).mp hcard
    have htop : H = ⊤ := by ext u; exact isEmptyElim u
    rw [htop, minTropicalDotProductDim_top]
  | 1, W, _, H, hcard => by
    have : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp hcard.le
    have htop : H = ⊤ := by
      ext u v; simp only [top_adj]
      exact ⟨fun h ↦ (h.ne (Subsingleton.elim u v)).elim, fun h ↦ (h (Subsingleton.elim u v)).elim⟩
    rw [htop, minTropicalDotProductDim_top]
  | 2, W, _, H, hcard => by
    obtain ⟨f, hf⟩ := card_two_min_tropical_rep_of_pos H hcard zero_lt_one
    exact minTropicalDotProductDim_le_iff.mpr ⟨f, 1, hf⟩
  | m + 3, W, _, H, hcard => by
    classical
    obtain ⟨v⟩ := Finite.card_pos_iff.mp (by omega : 0 < Nat.card W)
    let e : ({v}ᶜ : Set W) ⊕ Fin 1 ≃ W :=
      { toFun | .inl x => x.1 | .inr _ => v,
        invFun w := if hw : w = v then .inr 0 else .inl ⟨w, hw⟩,
        left_inv x := by
          rcases x with ⟨x, hx⟩ | i
          · have hne : x ≠ v := hx; simp [hne]
          · simp [Subsingleton.elim i 0],
        right_inv w := by by_cases hw : w = v <;> simp [hw] }
    have hcard_sum : Nat.card (({v}ᶜ : Set W) ⊕ Fin 1) = Nat.card W := Nat.card_congr e
    rw [Nat.card_sum, Nat.card_fin, hcard] at hcard_sum
    have ih := min_tropical_dim_le_card_sub_one_aux (m + 2) (H.induce ({v}ᶜ : Set W)) (by omega)
    exact (min_tropical_dim_le_induce_compl_add_one H v).trans (by omega)

/-- **`n - 1` min-plus tropical dimension bound via recursive vertex insertion** (Section 5,
Corollary): for every finite graph `G` on `n` vertices, `G.minTropicalDotProductDim ≤ n - 1`. -/
theorem min_tropical_dim_le_card_sub_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.minTropicalDotProductDim ≤ Nat.card V - 1 :=
  min_tropical_dim_le_card_sub_one_aux (Nat.card V) G rfl

end VertexExtensionAndBound

/-! ### Section 5: Max-plus tropical existence for arbitrary `t > 0` -/

section MaxTropicalExistence

/-- Repaired max-plus vector assignment for `G` under `e : V ≃ Fin (Nat.card V)` and threshold
`t`: `2 * t / 3` at `j = e v` (repairing literal `t`), `t / 3` if `G.Adj v (e.symm j)`, and real
`0` otherwise. -/
noncomputable def maxPlusDiagConstruction {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) : V → Fin (Nat.card V) → MaxTropical (WithBot ℝ) :=
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  fun v j ↦ MaxTropical.trop
    ((if j = e v then 2 * t / 3 else if G.Adj v (e.symm j) then t / 3 else 0 : ℝ) : WithBot ℝ)

/-- Definitional expansion of `maxPlusDiagConstruction`. -/
lemma maxPlusDiagConstruction_def {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) :
    maxPlusDiagConstruction G e t =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      fun v j ↦ MaxTropical.trop
        ((if j = e v then 2 * t / 3 else if G.Adj v (e.symm j) then t / 3 else 0 : ℝ) :
          WithBot ℝ) :=
  (rfl)

/-- Diagonal entry `j = e v` of `maxPlusDiagConstruction` is `trop (2 * t / 3)`. -/
@[simp] theorem maxPlusDiagConstruction_apply_self {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) (v : V) :
    maxPlusDiagConstruction G e t v (e v) =
      MaxTropical.trop ((2 * t / 3 : ℝ) : WithBot ℝ) := by
  simp [maxPlusDiagConstruction]

/-- Off-diagonal adjacent entry of `maxPlusDiagConstruction` is `trop (t / 3)`. -/
@[simp] theorem maxPlusDiagConstruction_apply_adj {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) {v : V} {j : Fin (Nat.card V)}
    (hadj : G.Adj v (e.symm j)) :
    maxPlusDiagConstruction G e t v j = MaxTropical.trop ((t / 3 : ℝ) : WithBot ℝ) := by
  have hne : j ≠ e v := fun h ↦ by rw [h, Equiv.symm_apply_apply] at hadj; exact hadj.ne rfl
  simp [maxPlusDiagConstruction, hne, hadj]

/-- Off-diagonal non-adjacent entry of `maxPlusDiagConstruction` is `trop (0 : ℝ)`. -/
@[simp] theorem maxPlusDiagConstruction_apply_ne_of_not_adj {V : Type*} (G : SimpleGraph V)
    [Finite V] (e : V ≃ Fin (Nat.card V)) (t : ℝ) {v : V} {j : Fin (Nat.card V)}
    (hne : j ≠ e v) (hadj : ¬ G.Adj v (e.symm j)) :
    maxPlusDiagConstruction G e t v j = MaxTropical.trop ((0 : ℝ) : WithBot ℝ) := by
  simp [maxPlusDiagConstruction, hne, hadj]

private lemma maxPlus_non_diag_sum_le {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} {r : Fin (Nat.card V)}
    (hru : r ≠ e u) (hrv : r ≠ e v) :
    MaxTropical.untrop (maxPlusDiagConstruction G e t u r) +
      MaxTropical.untrop (maxPlusDiagConstruction G e t v r) ≤ ((2 * t / 3 : ℝ) : WithBot ℝ) := by
  have hle : ∀ x : V, r ≠ e x →
      MaxTropical.untrop (maxPlusDiagConstruction G e t x r) ≤ ((t / 3 : ℝ) : WithBot ℝ) := by
    intro x hrx
    by_cases hadj : G.Adj x (e.symm r)
    · rw [maxPlusDiagConstruction_apply_adj G e t hadj, MaxTropical.untrop_trop]
    · rw [maxPlusDiagConstruction_apply_ne_of_not_adj G e t hrx hadj, MaxTropical.untrop_trop,
        WithBot.coe_le_coe]; linarith
  calc _ ≤ ((t / 3 : ℝ) : WithBot ℝ) + ((t / 3 : ℝ) : WithBot ℝ) :=
          add_le_add (hle u hru) (hle v hrv)
    _ = ((2 * t / 3 : ℝ) : WithBot ℝ) := by rw [← WithBot.coe_add, WithBot.coe_eq_coe]; linarith

/-- For adjacent vertices `G.Adj u v` and any `t > 0`, the max-plus dot product of
`maxPlusDiagConstruction` equals `trop t`. -/
theorem maxPlusDiagConstruction_adj_eq {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} (hadj : G.Adj u v) :
    maxPlusDiagConstruction G e t u ⬝ᵥ maxPlusDiagConstruction G e t v =
      MaxTropical.trop (t : WithBot ℝ) := by
  have hadj_vu : G.Adj v (e.symm (e u)) := by simpa only [Equiv.symm_apply_apply] using hadj.symm
  have hadj_uv : G.Adj u (e.symm (e v)) := by simpa only [Equiv.symm_apply_apply] using hadj
  apply le_antisymm
  · rw [max_tropical_dotProduct_le_iff]; intro r
    by_cases hru : r = e u
    · subst hru; rw [maxPlusDiagConstruction_apply_self, maxPlusDiagConstruction_apply_adj G e t
        hadj_vu]; simp only [MaxTropical.untrop_trop, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith
    · by_cases hrv : r = e v
      · subst hrv; rw [maxPlusDiagConstruction_apply_adj G e t hadj_uv,
          maxPlusDiagConstruction_apply_self]
        simp only [MaxTropical.untrop_trop, ← WithBot.coe_add, WithBot.coe_le_coe]; linarith
      · exact (maxPlus_non_diag_sum_le G e ht hru hrv).trans
          (WithBot.coe_le_coe.mpr (by linarith))
  · rw [trop_le_dotProduct_maxTropical_iff]; refine ⟨e u, ?_⟩
    rw [maxPlusDiagConstruction_apply_self, maxPlusDiagConstruction_apply_adj G e t hadj_vu]
    simp only [MaxTropical.untrop_trop, ← WithBot.coe_add, WithBot.coe_le_coe]; linarith

/-- For distinct non-adjacent vertices `u ≠ v`, `¬ G.Adj u v`, and any `t > 0`, the max-plus dot
product of `maxPlusDiagConstruction` is at most `trop (2 * t / 3)`. -/
theorem maxPlusDiagConstruction_nonadj_le {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    maxPlusDiagConstruction G e t u ⬝ᵥ maxPlusDiagConstruction G e t v ≤
      MaxTropical.trop ((2 * t / 3 : ℝ) : WithBot ℝ) := by
  rw [max_tropical_dotProduct_le_iff]; intro r
  by_cases hru : r = e u
  · subst hru
    have hnadj' : ¬ G.Adj v (e.symm (e u)) := by
      simpa only [Equiv.symm_apply_apply] using fun h ↦ hnadj h.symm
    rw [maxPlusDiagConstruction_apply_self,
      maxPlusDiagConstruction_apply_ne_of_not_adj G e t (e.injective.ne huv) hnadj']
    simp only [MaxTropical.untrop_trop, ← WithBot.coe_add, WithBot.coe_le_coe]; linarith
  · by_cases hrv : r = e v
    · subst hrv
      have hnadj' : ¬ G.Adj u (e.symm (e v)) := by
        simpa only [Equiv.symm_apply_apply] using hnadj
      rw [maxPlusDiagConstruction_apply_ne_of_not_adj G e t hru hnadj',
        maxPlusDiagConstruction_apply_self]
      simp only [MaxTropical.untrop_trop, ← WithBot.coe_add, WithBot.coe_le_coe]; linarith
    · exact maxPlus_non_diag_sum_le G e ht hru hrv

/-- `maxPlusDiagConstruction G e t` (with repaired diagonal `2 * t / 3`) is a
`(Nat.card V)`-dimensional max-plus tropical DPR of `G` at any threshold `t > 0`. -/
theorem maxPlusDiagConstruction_isRep {V : Type*} (G : SimpleGraph V) [Finite V]
    (e : V ≃ Fin (Nat.card V)) {t : ℝ} (ht : 0 < t) :
    G.IsMaxTropicalDotProductRep (maxPlusDiagConstruction G e t) t := by
  refine ⟨ht, fun u v huv ↦ ⟨fun hadj ↦ ?_, fun hle ↦ ?_⟩⟩
  · rw [maxPlusDiagConstruction_adj_eq G e ht hadj]
  · by_contra hnadj
    have hle' := hle.trans (maxPlusDiagConstruction_nonadj_le G e ht huv hnadj)
    rw [← MaxTropical.untrop_le_iff, MaxTropical.untrop_trop, MaxTropical.untrop_trop,
      WithBot.coe_le_coe] at hle'
    linarith

/-- **Max-plus existence at arbitrary `t > 0`** (Section 5): every finite graph on `n` vertices
admits an `n`-dimensional max-plus tropical DPR at any threshold `t > 0`. -/
theorem every_graph_has_max_tropical_dpr_of_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    {t : ℝ} (ht : 0 < t) :
    ∃ f : V → Fin (Nat.card V) → MaxTropical (WithBot ℝ), G.IsMaxTropicalDotProductRep f t := by
  let _ := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := V)).symm
  exact ⟨maxPlusDiagConstruction G e t, maxPlusDiagConstruction_isRep G e ht⟩

/-- **Max-plus tropical DPR existence** (Section 5): every finite graph admits a max-plus
tropical dot product representation. -/
theorem every_graph_has_max_tropical_dpr {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.HasMaxTropicalDotProductRep k := by
  obtain ⟨f, hf⟩ := every_graph_has_max_tropical_dpr_of_pos G zero_lt_one
  exact ⟨Nat.card V, f, 1, hf⟩

end MaxTropicalExistence

/-! ### Section 5: Arbitrary positive threshold invariance -/

section ThresholdRescaling

private lemma rescale_real_add_le_iff {t₁ t₂ x y : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    t₂ ≤ (t₂ / t₁) * x + (t₂ / t₁) * y ↔ t₁ ≤ x + y := by
  rw [← mul_add, ← div_le_iff₀' (div_pos ht₂ ht₁), div_div_eq_mul_div,
    mul_div_cancel_left₀ _ ht₂.ne']

/-- **Min-plus threshold rescaling** (Section 5): scaling a min-plus tropical DPR `f` at `t₁ > 0`
by `t₂ / t₁` yields a min-plus tropical DPR at `t₂ > 0`. -/
theorem min_tropical_rep_rescale {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Fin k → MinTropical (WithTop ℝ)} {t₁ t₂ : ℝ}
    (hf : G.IsMinTropicalDotProductRep f t₁) (ht₂ : 0 < t₂) :
    G.IsMinTropicalDotProductRep
      (fun v i ↦ MinTropical.trop (WithTop.map ((t₂ / t₁) * ·) (MinTropical.untrop (f v i))))
      t₂ := by
  refine ⟨ht₂, fun u v huv ↦ ?_⟩
  rw [hf.2 huv, trop_le_dotProduct_minTropical_iff, trop_le_dotProduct_minTropical_iff]
  refine forall_congr' fun i ↦ ?_; simp only [MinTropical.untrop_trop]
  cases MinTropical.untrop (f u i) using WithTop.recTopCoe <;>
    cases MinTropical.untrop (f v i) using WithTop.recTopCoe <;> try (simp; done)
  simp only [WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
  exact (rescale_real_add_le_iff hf.1 ht₂).symm

/-- **Max-plus threshold rescaling** (Section 5): scaling a max-plus tropical DPR `f` at `t₁ > 0`
by `t₂ / t₁` yields a max-plus tropical DPR at `t₂ > 0`. -/
theorem max_tropical_rep_rescale {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Fin k → MaxTropical (WithBot ℝ)} {t₁ t₂ : ℝ}
    (hf : G.IsMaxTropicalDotProductRep f t₁) (ht₂ : 0 < t₂) :
    G.IsMaxTropicalDotProductRep
      (fun v i ↦ MaxTropical.trop (WithBot.map ((t₂ / t₁) * ·) (MaxTropical.untrop (f v i))))
      t₂ := by
  refine ⟨ht₂, fun u v huv ↦ ?_⟩
  rw [hf.2 huv, trop_le_dotProduct_maxTropical_iff, trop_le_dotProduct_maxTropical_iff]
  refine exists_congr fun i ↦ ?_; simp only [MaxTropical.untrop_trop]
  cases MaxTropical.untrop (f u i) using WithBot.recBotCoe <;>
    cases MaxTropical.untrop (f v i) using WithBot.recBotCoe <;> try (simp; done)
  simp only [WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (rescale_real_add_le_iff hf.1 ht₂).symm

/-- **Threshold invariance for min-plus representability** (Section 5). -/
theorem hasMinTropicalDotProductRep_iff_at_threshold {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∃ f : V → Fin k → MinTropical (WithTop ℝ), G.IsMinTropicalDotProductRep f t₁) ↔
      ∃ f : V → Fin k → MinTropical (WithTop ℝ), G.IsMinTropicalDotProductRep f t₂ :=
  ⟨fun ⟨_, hf⟩ ↦ ⟨_, min_tropical_rep_rescale hf ht₂⟩,
    fun ⟨_, hf⟩ ↦ ⟨_, min_tropical_rep_rescale hf ht₁⟩⟩

/-- **Threshold invariance for max-plus representability** (Section 5). -/
theorem hasMaxTropicalDotProductRep_iff_at_threshold {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∃ f : V → Fin k → MaxTropical (WithBot ℝ), G.IsMaxTropicalDotProductRep f t₁) ↔
      ∃ f : V → Fin k → MaxTropical (WithBot ℝ), G.IsMaxTropicalDotProductRep f t₂ :=
  ⟨fun ⟨_, hf⟩ ↦ ⟨_, max_tropical_rep_rescale hf ht₂⟩,
    fun ⟨_, hf⟩ ↦ ⟨_, max_tropical_rep_rescale hf ht₁⟩⟩

/-- `G.HasMinTropicalDotProductRep k` agrees with fixed-threshold representability at `t > 0`. -/
theorem hasMinTropicalDotProductRep_iff_exists_at_threshold {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {t : ℝ} (ht : 0 < t) :
    G.HasMinTropicalDotProductRep k ↔
      ∃ f : V → Fin k → MinTropical (WithTop ℝ), G.IsMinTropicalDotProductRep f t :=
  ⟨fun ⟨_, _, hf⟩ ↦ ⟨_, min_tropical_rep_rescale hf ht⟩, fun ⟨f, hf⟩ ↦ ⟨f, t, hf⟩⟩

/-- `G.HasMaxTropicalDotProductRep k` agrees with fixed-threshold representability at `t > 0`. -/
theorem hasMaxTropicalDotProductRep_iff_exists_at_threshold {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {t : ℝ} (ht : 0 < t) :
    G.HasMaxTropicalDotProductRep k ↔
      ∃ f : V → Fin k → MaxTropical (WithBot ℝ), G.IsMaxTropicalDotProductRep f t :=
  ⟨fun ⟨_, _, hf⟩ ↦ ⟨_, max_tropical_rep_rescale hf ht⟩, fun ⟨f, hf⟩ ↦ ⟨f, t, hf⟩⟩

/-- **Threshold invariance of min-plus dimension** (Section 5): for any `t > 0`,
`G.minTropicalDotProductDim` equals the infimum of dimensions admitting a min-plus DPR at `t`. -/
theorem minTropicalDotProductDim_eq_sInf_at_threshold {V : Type*} (G : SimpleGraph V)
    {t : ℝ} (ht : 0 < t) :
    G.minTropicalDotProductDim =
      sInf {k : ℕ | ∃ f : V → Fin k → MinTropical (WithTop ℝ),
        G.IsMinTropicalDotProductRep f t} := by
  simp only [minTropicalDotProductDim_def, hasMinTropicalDotProductRep_iff_exists_at_threshold ht]

/-- **Threshold invariance of max-plus dimension** (Section 5): for any `t > 0`,
`G.maxTropicalDotProductDim` equals the infimum of dimensions admitting a max-plus DPR at `t`. -/
theorem maxTropicalDotProductDim_eq_sInf_at_threshold {V : Type*} (G : SimpleGraph V)
    {t : ℝ} (ht : 0 < t) :
    G.maxTropicalDotProductDim =
      sInf {k : ℕ | ∃ f : V → Fin k → MaxTropical (WithBot ℝ),
        G.IsMaxTropicalDotProductRep f t} := by
  simp only [maxTropicalDotProductDim_def, hasMaxTropicalDotProductRep_iff_exists_at_threshold ht]

end ThresholdRescaling

end Papers.arxiv_2402_14953
