module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.SubstituteGraph
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gabow Weighted Cost Bounds and Edge-Partition Components for Extreme-Matching Speed-Up

This module provides the Subsection 6.1 Gabow weighted work bounds and per-part matching and
upper-bound components used to construct the speed-up extreme matching $M_1$ in
Paluch and Wasylkiewicz (`arXiv:2405.00429v1`, `running.tex:17-51`). All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_00429.GadgetRole`,
  `Papers.arxiv_2405_00429.SpeedupPart`.
- `Papers.arxiv_2405_00429.gabowWeightedPhaseCost`,
  `Papers.arxiv_2405_00429.gabowWeightedWork`,
  `Papers.arxiv_2405_00429.phase_cost_product_le`.
- `Papers.arxiv_2405_00429.neg_w_unique_sub`,
  `Papers.arxiv_2405_00429.pairSubSubset`,
  `Papers.arxiv_2405_00429.pairSubSubset_props`,
  `Papers.arxiv_2405_00429.maxAbsEdgeWeight_sub_card_weight`,
  `Papers.arxiv_2405_00429.choose_part_weights_sum_le`.
- `Papers.arxiv_2405_00429.isPathEdge`,
  `Papers.arxiv_2405_00429.pathMatching`,
  `Papers.arxiv_2405_00429.mem_pathMatching_isPathEdge`,
  `Papers.arxiv_2405_00429.pathMatching_edgeIncCard`,
  `Papers.arxiv_2405_00429.pathMatching_weight`,
  `Papers.arxiv_2405_00429.pathPart_weight_le`.

## Source correspondence

`running.tex` (`lines 17-51`, Subsection 6.1) (`arXiv:2405.00429v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph Graph Finset
open scoped Graph

/-! ### 1. Gabow Weighted Work and Cost Product Bounds -/

section WeightedWork

/-- Role of a vertex of an auxiliary gadget multigraph `G'` in the Subsection 6.1 extreme-matching
speed-up partition: original vertices of `G`, gadget subdivision vertices, and gadget global
vertices. -/
inductive GadgetRole : Type where
  /-- An original vertex of `G`. -/
  | orig
  /-- A gadget subdivision vertex (`l v = b v`). -/
  | sub
  /-- A gadget global vertex (`l v = b v` and all incident weights equal `0`). -/
  | glob
  deriving DecidableEq

/-- Finiteness of `GadgetRole`. -/
instance instFintypeGadgetRole : Fintype GadgetRole where
  elems := {.orig, .sub, .glob}
  complete x := by cases x <;> simp

/-- Per-phase Gabow weighted matching work cost
`min (|E(G')| * ⌊log₂ |V(G')|⌋) (|V(G')| ^ 2)` on a finite auxiliary multigraph `G'`. -/
def gabowWeightedPhaseCost {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] : ℕ :=
  min (Fintype.card E(G') * Nat.log 2 (Fintype.card V(G'))) (Fintype.card V(G') ^ 2)

/-- Definitional unfolding of `gabowWeightedPhaseCost`. -/
theorem gabowWeightedPhaseCost_def {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] :
    gabowWeightedPhaseCost G' =
      min (Fintype.card E(G') * Nat.log 2 (Fintype.card V(G'))) (Fintype.card V(G') ^ 2) := by
  unfold gabowWeightedPhaseCost; rfl

/-- Total Gabow weighted work `phases * gabowWeightedPhaseCost G'`. -/
def gabowWeightedWork {α β : Type*} (G' : Graph α β) [Fintype V(G')] [Fintype G'.edgeSet]
    (phases : ℕ) : ℕ :=
  phases * gabowWeightedPhaseCost G'

/-- Definitional unfolding of `gabowWeightedWork`. -/
theorem gabowWeightedWork_def {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] (phases : ℕ) :
    gabowWeightedWork G' phases = phases * gabowWeightedPhaseCost G' := by
  unfold gabowWeightedWork; rfl

/-- When `|V(G')| ≤ 2 * n`, `|E(G')| ≤ 3 * m`, and `phases ≤ 2 * n`, the total Gabow weighted work
satisfies `gabowWeightedWork G' phases ≤ min (6 * n * m * (Nat.log 2 n + 1)) (8 * n ^ 3)`. -/
theorem phase_cost_product_le {α β : Type*} {G' : Graph α β} [Fintype V(G')]
    [Fintype G'.edgeSet] {n m phases : ℕ}
    (hv : Fintype.card V(G') ≤ 2 * n) (he : Fintype.card E(G') ≤ 3 * m) (hp : phases ≤ 2 * n) :
    gabowWeightedWork G' phases ≤ min (6 * n * m * (Nat.log 2 n + 1)) (8 * n ^ 3) := by
  rw [gabowWeightedWork_def, gabowWeightedPhaseCost_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : phases = 0 := by omega
    simp [hp0]
  · have hlog : Nat.log 2 (Fintype.card V(G')) ≤ Nat.log 2 n + 1 := by
      have h1 : Nat.log 2 (Fintype.card V(G')) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right hv
      have h2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
        rw [Nat.mul_comm]; exact Nat.log_mul_base (by decide) hn.ne'
      omega
    have hA : phases * (Fintype.card E(G') * Nat.log 2 (Fintype.card V(G'))) ≤
        6 * n * m * (Nat.log 2 n + 1) := by
      calc phases * (Fintype.card E(G') * Nat.log 2 (Fintype.card V(G')))
          ≤ (2 * n) * ((3 * m) * (Nat.log 2 n + 1)) :=
            Nat.mul_le_mul hp (Nat.mul_le_mul he hlog)
        _ = 6 * n * m * (Nat.log 2 n + 1) := by ring
    have hB : phases * (Fintype.card V(G') ^ 2) ≤ 8 * n ^ 3 := by
      calc phases * (Fintype.card V(G') ^ 2)
          ≤ (2 * n) * ((2 * n) ^ 2) := Nat.mul_le_mul hp (Nat.pow_le_pow_left hv 2)
        _ = 8 * n ^ 3 := by ring
    exact le_min ((Nat.mul_le_mul_left phases (min_le_left _ _)).trans hA)
      ((Nat.mul_le_mul_left phases (min_le_right _ _)).trans hB)

end WeightedWork

/-! ### 2. Edge Partition Index and Local Part Components (`running.tex:27-51`) -/

section PartitionComponents

variable {α β : Type*}

/-- Partition index for edges of `substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)`
used in Subsection 6.1: substitutes `E_{x_i}` of copies of `v : V(G')` (plus positive-weight
`origCopy` edges incident to `.sub` vertices), added-path parts `E_P` (all edges of path `(v, j)`
plus central substitutes), and nonpositive-weight remainder edges `E_e`. -/
inductive SpeedupPart (G' : Graph α β) (l b : V(G') → ℕ) : Type _ where
  /-- Part `E_{v_i}` attached to copy `i` of vertex `v : V(G')`. -/
  | copyVert (i : Bool) (v : V(G'))
  /-- Part `E_P` attached to the `j`-th added path of `v : V(G')`. -/
  | path (v : V(G')) (j : Fin (b v - l v))
  /-- Singleton remainder part for a nonpositive-weight `origCopy` edge. -/
  | rem (f : E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)))

/-- Decidable equality on `SpeedupPart G' l b`. -/
noncomputable instance instDecidableEqSpeedupPart {G' : Graph α β} {l b : V(G') → ℕ} :
    DecidableEq (SpeedupPart G' l b) := Classical.typeDecidableEq _

/-- Uniqueness of the `.sub` endpoint of a negative-weight edge `e` when every negative-weight
edge links a `.sub` vertex and an `.orig` vertex. -/
theorem neg_w_unique_sub {G' : Graph α β} {w' : E(G') → ℝ} {role : V(G') → GadgetRole}
    (hneg : ∀ e : E(G'), 0 < -w' e →
      ∃ u v : V(G'), G'.IsLink e.1 u.1 v.1 ∧ role u = .sub ∧ role v = .orig)
    {e : E(G')} (he : 0 < -w' e) {u' : V(G')} (hu' : role u' = .sub) (hinc : G'.Inc e.1 u'.1) :
    u' = (hneg e he).choose := by
  obtain ⟨v, hl, hsub, horig⟩ := (hneg e he).choose_spec
  obtain ⟨w', hl'⟩ := hinc
  rcases hl'.left_eq_or_eq hl with h | h
  · exact Subtype.ext h
  · exfalso; have : role u' = role v := congrArg (fun x : V(G') ↦ role x) (Subtype.ext h)
    rw [hu', horig] at this; cases this

private def subEdgeIdx {γ δ : Type*} {H : Graph γ δ} {bStar : V(H) → ℕ} :
    SubstituteEdge H bStar → ℕ
  | .origEdge _ => 0
  | .subEdge _ _ _ k => k.1

/-- Canonical matching inside the substitute of `x` pairing the `d(x) - bStar x` internal vertices
with a chosen subset `B ⊆ H.incidentEdges {x}` of size `d(x) - bStar x`. -/
noncomputable def pairSubSubset {γ δ : Type*} (H : Graph γ δ) [Fintype H.edgeSet]
    (bStar : V(H) → ℕ) (x : V(H)) (B : Finset E(H)) (hB_sub : B ⊆ H.incidentEdges {x})
    (hB_card : B.card = H.incidenceCount x.1 - bStar x) : Finset E(substituteGraph H bStar) := by
  classical
  let g : Fin (H.incidenceCount x.1 - bStar x) ≃ B :=
    (finCongr ((Fintype.card_coe B).trans hB_card).symm).trans (Fintype.equivFin B).symm
  exact Finset.univ.map ⟨fun k ↦ subEdgeMk (.subEdge x (g k).1
    (inc_of_mem_incidentEdges (hB_sub (g k).2)) k),
    fun _ _ h ↦ Fin.ext (congrArg (fun f : E(substituteGraph H bStar) ↦ subEdgeIdx f.1) h)⟩

/-- Cardinality, edge structure, and internal/external incidence counts of `pairSubSubset`. -/
theorem pairSubSubset_props {γ δ : Type*} {H : Graph γ δ} [Fintype H.edgeSet]
    [DecidableEq V(H)] [DecidableEq E(H)] {bStar : V(H) → ℕ} (x : V(H)) (B : Finset E(H))
    (hB_sub : B ⊆ H.incidentEdges {x}) (hB_card : B.card = H.incidenceCount x.1 - bStar x) :
    let P := pairSubSubset H bStar x B hB_sub hB_card
    P.card = H.incidenceCount x.1 - bStar x ∧
    (∀ f ∈ P, ∃ (e : E(H)) (hinc : H.Inc e.1 x.1) (k : Fin (H.incidenceCount x.1 - bStar x)),
      e ∈ B ∧ f = subEdgeMk (.subEdge x e hinc k)) ∧
    (∀ (y : V(H)) (k₀ : Fin (H.incidenceCount y.1 - bStar y)),
      (substituteGraph H bStar).edgeIncCard P (subVertMk (.internal y k₀)) =
        if y = x then 1 else 0) ∧
    (∀ (y : V(H)) (e₀ : E(H)) (hinc₀ : H.Inc e₀.1 y.1),
      (substituteGraph H bStar).edgeIncCard P (subVertMk (.external y e₀ hinc₀)) =
        if y = x ∧ e₀ ∈ B then 1 else 0) := by
  classical
  dsimp only [pairSubSubset]
  set g : Fin (H.incidenceCount x.1 - bStar x) ≃ B :=
    (finCongr ((Fintype.card_coe B).trans hB_card).symm).trans (Fintype.equivFin B).symm
  refine ⟨by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin],
    fun f hf ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hf; exact ⟨(g k).1, _, k, (g k).2, rfl⟩,
    fun y k₀ ↦ ?_, fun y e₀ hinc₀ ↦ ?_⟩
  · rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map]
    by_cases hy : y = x
    · subst hy; simp only [↓reduceIte]; refine Finset.card_eq_one.mpr ⟨k₀, ?_⟩
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (substituteGraph H bStar).Inc (.subEdge y (g k).1 _ k) (.internal y k₀) ↔ k = k₀
      rw [substituteGraph_inc_subEdge_internal]; simp [eq_comm]
    · simp only [hy, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hi
      change (substituteGraph H bStar).Inc (.subEdge x (g k).1 _ k) (.internal y k₀) at hi
      rw [substituteGraph_inc_subEdge_internal] at hi; exact hy hi.1
  · rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map]
    by_cases hye : y = x ∧ e₀ ∈ B
    · simp only [hye, and_self, ↓reduceIte]; rcases hye with ⟨rfl, heB⟩
      refine Finset.card_eq_one.mpr ⟨g.symm ⟨e₀, heB⟩, ?_⟩
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (substituteGraph H bStar).Inc (.subEdge y (g k).1 _ k) (.external y e₀ hinc₀) ↔ _
      rw [substituteGraph_inc_subEdge_external]
      exact ⟨fun ⟨_, he⟩ ↦ (g.eq_symm_apply).mpr (Subtype.ext he.symm),
        fun hk ↦ ⟨rfl, by rw [hk, g.apply_symm_apply]⟩⟩
    · simp only [hye, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hi
      change (substituteGraph H bStar).Inc (.subEdge x (g k).1 _ k) (.external y e₀ hinc₀) at hi
      rw [substituteGraph_inc_subEdge_external] at hi; exact hye ⟨hi.1, hi.2 ▸ (g k).2⟩

/-- Total substitute-graph weight of `pairSubSubset` at `x` equals `(d(x) - bStar x) * (2 * W)`. -/
theorem maxAbsEdgeWeight_sub_card_weight {G' : Graph α β} [Fintype V(G')]
    [Fintype G'.edgeSet] {l b : V(G') → ℕ} {w' : E(G') → ℝ}
    (x : V(addedPathGraph G' l b)) (B : Finset E(addedPathGraph G' l b))
    (hB_sub : B ⊆ (addedPathGraph G' l b).incidentEdges {x})
    (hB_card : B.card = (addedPathGraph G' l b).incidenceCount x.1 - addedPathCap G' l b x) :
    (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeWeightSum
        (substituteWeight (addedPathGraph G' l b) (addedPathCap G' l b)
          (addedPathWeight G' l b w') (maxAbsEdgeWeight G' w'))
        (pairSubSubset (addedPathGraph G' l b) (addedPathCap G' l b) x B hB_sub hB_card) =
      (((addedPathGraph G' l b).incidenceCount x.1 - addedPathCap G' l b x : ℕ) : ℝ) *
        (2 * maxAbsEdgeWeight G' w') := by
  have hp := pairSubSubset_props x B hB_sub hB_card
  rw [Graph.edgeWeightSum_def]
  calc ∑ f ∈ pairSubSubset (addedPathGraph G' l b) (addedPathCap G' l b) x B hB_sub hB_card,
        substituteWeight (addedPathGraph G' l b) (addedPathCap G' l b)
          (addedPathWeight G' l b w') (maxAbsEdgeWeight G' w') f
      = ∑ _ ∈ pairSubSubset (addedPathGraph G' l b) (addedPathCap G' l b) x B hB_sub hB_card,
          2 * maxAbsEdgeWeight G' w' :=
        Finset.sum_congr rfl fun f hf ↦ by
          obtain ⟨e, hinc, k, _, rfl⟩ := hp.2.1 f hf
          exact substituteWeight_subEdge (addedPathCap G' l b)
            (addedPathWeight G' l b w') (maxAbsEdgeWeight G' w') x e hinc k
    _ = (((addedPathGraph G' l b).incidenceCount x.1 - addedPathCap G' l b x : ℕ) : ℝ) *
          (2 * maxAbsEdgeWeight G' w') := by
        rw [Finset.sum_const, hp.1, nsmul_eq_mul]

/-- Optimality helper for `.sub` copy parts `E_{u_i}`: picking `min b_u |H|` heaviest edges `S ⊆ H`
together with `d - b_u` substitute edges maximizes total weight over all valid `a ≤ d - b_u` and
`T ⊆ H` with `a + |T| ≤ d`. -/
theorem choose_part_weights_sum_le {γ : Type*}
    {H S : Finset γ} {b_u : ℕ} {f : γ → ℝ} {W : ℝ}
    (hSmax : ∀ T ⊆ H, T.card = min b_u H.card → ∑ e ∈ T, f e ≤ ∑ e ∈ S, f e)
    (hf_pos : ∀ e ∈ H, 0 < f e) (hf_ub : ∀ e ∈ H, f e ≤ 2 * W) (hW : 0 ≤ W)
    {d a : ℕ} {T : Finset γ} (hTH : T ⊆ H)
    (ha_le : a ≤ d - b_u) (hac_le : a + T.card ≤ d) :
    (a : ℝ) * (2 * W) + ∑ e ∈ T, f e ≤
      ((d - b_u : ℕ) : ℝ) * (2 * W) + ∑ e ∈ S, f e := by
  classical
  by_cases hcb : T.card ≤ b_u
  · have hle : T.card ≤ min b_u H.card := le_min hcb (Finset.card_le_card hTH)
    obtain ⟨T', hTT', hT'H, hT'card⟩ :
        ∃ T', T ⊆ T' ∧ T' ⊆ H ∧ T'.card = min b_u H.card := by
      have hcard_sd : min b_u H.card - T.card ≤ (H \ T).card := by
        rw [Finset.card_sdiff_of_subset hTH]; omega
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcard_sd
      refine ⟨T ∪ D, Finset.subset_union_left, Finset.union_subset hTH
        (hDsub.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.card_union_of_disjoint (_root_.disjoint_sdiff_self_right.mono_right hDsub),
        hDcard]; omega
    have h1 : ∑ e ∈ T, f e ≤ ∑ e ∈ T', f e :=
      Finset.sum_le_sum_of_subset_of_nonneg hTT' fun e he _ ↦ (hf_pos e (hT'H he)).le
    have h2 : ∑ e ∈ T', f e ≤ ∑ e ∈ S, f e := hSmax T' hT'H hT'card
    have ha_real : (a : ℝ) * (2 * W) ≤ ((d - b_u : ℕ) : ℝ) * (2 * W) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha_le) (by linarith)
    linarith
  · push Not at hcb
    have hmin : min b_u H.card = b_u :=
      min_eq_left (hcb.le.trans (Finset.card_le_card hTH))
    obtain ⟨T₀, hT₀T, hT₀card⟩ := Finset.exists_subset_card_eq hcb.le
    have hT₀max : ∑ e ∈ T₀, f e ≤ ∑ e ∈ S, f e :=
      hSmax T₀ (hT₀T.trans hTH) (hT₀card.trans hmin.symm)
    have hsum_split : ∑ e ∈ T, f e = ∑ e ∈ T₀, f e + ∑ e ∈ T \ T₀, f e :=
      (Finset.sum_sdiff hT₀T).symm.trans (add_comm _ _)
    have hrem_card : (T \ T₀).card = T.card - b_u := by
      rw [Finset.card_sdiff_of_subset hT₀T, hT₀card]
    have hrem_wt : ∑ e ∈ T \ T₀, f e ≤ ((T.card - b_u : ℕ) : ℝ) * (2 * W) :=
      calc ∑ e ∈ T \ T₀, f e
          ≤ ∑ _ ∈ T \ T₀, (2 * W) :=
            Finset.sum_le_sum fun e he ↦ hf_ub e (hTH (Finset.mem_sdiff.mp he).1)
        _ = ((T.card - b_u : ℕ) : ℝ) * (2 * W) := by
            rw [Finset.sum_const, hrem_card, nsmul_eq_mul]
    have hcnt : a + (T.card - b_u) ≤ d - b_u := by omega
    have hcntR : ((a : ℝ) + ((T.card - b_u : ℕ) : ℝ)) * (2 * W) ≤
        ((d - b_u : ℕ) : ℝ) * (2 * W) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by linarith)
    linarith

/-- Membership predicate characterizing the edge part `E_P` belonging to added path `(v, j)`. -/
def isPathEdge {G' : Graph α β} (l b : V(G') → ℕ) (v : V(G')) (j : Fin (b v - l v))
    (f : E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) : Prop :=
  match f.1 with
  | .subEdge x _ _ _ => x.1 = .central false v j ∨ x.1 = .central true v j
  | .origEdge e =>
    e.1 = .outer false v j ∨ e.1 = .outer true v j ∨ e.1 = .middle v j

/-- Evaluation of `isPathEdge` on a substitute edge. -/
@[simp] theorem isPathEdge_subEdge {G' : Graph α β} {l b : V(G') → ℕ} {v : V(G')}
    {j : Fin (b v - l v)} {x : V(addedPathGraph G' l b)}
    {e : E(addedPathGraph G' l b)}
    {hinc : (addedPathGraph G' l b).Inc e.1 x.1}
    {k : Fin ((addedPathGraph G' l b).incidenceCount x.1 - addedPathCap G' l b x)}
    {hf : SubstituteEdge.subEdge x e hinc k ∈
      E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))} :
    isPathEdge l b v j ⟨.subEdge x e hinc k, hf⟩ ↔
      x.1 = .central false v j ∨ x.1 = .central true v j := by
  unfold isPathEdge; rfl

/-- Evaluation of `isPathEdge` on an original edge of `addedPathGraph G' l b`. -/
@[simp] theorem isPathEdge_origEdge {G' : Graph α β} {l b : V(G') → ℕ} {v : V(G')}
    {j : Fin (b v - l v)} {e : E(addedPathGraph G' l b)}
    {hf : SubstituteEdge.origEdge e ∈
      E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))} :
    isPathEdge l b v j ⟨.origEdge e, hf⟩ ↔
      e.1 = .outer false v j ∨ e.1 = .outer true v j ∨ e.1 = .middle v j := by
  unfold isPathEdge; rfl

/-- Matching representation of the added-path part `E_P` for `(v, j)`: takes `{e_mid, sub_out}`
when `drop = true` and `{e_outF, e_outT, sub_mid}` when `drop = false`. -/
noncomputable def pathMatching {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (v : V(G')) (j : Fin (b v - l v)) (drop : Bool) :
    Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)) :=
  let GStar := addedPathGraph G' l b
  let bStar := addedPathCap G' l b
  let e_mid := apEdgeMk (.middle v j)
  let e_outF := apEdgeMk (.outer false v j)
  let e_outT := apEdgeMk (.outer true v j)
  let xF := apVertMk (.central false v j)
  let xT := apVertMk (.central true v j)
  let inc_outF : GStar.Inc e_outF.1 xF.1 :=
    (addedPathGraph_inc_outer_central false false v v j j).mpr ⟨rfl, rfl, rfl⟩
  let inc_outT : GStar.Inc e_outT.1 xT.1 :=
    (addedPathGraph_inc_outer_central true true v v j j).mpr ⟨rfl, rfl, rfl⟩
  let inc_midF : GStar.Inc e_mid.1 xF.1 :=
    (addedPathGraph_inc_middle_central false v v j j).mpr ⟨rfl, rfl⟩
  let inc_midT : GStar.Inc e_mid.1 xT.1 :=
    (addedPathGraph_inc_middle_central true v v j j).mpr ⟨rfl, rfl⟩
  let k0 (i : Bool) : Fin (GStar.incidenceCount (.central i v j) -
      bStar (apVertMk (.central i v j))) :=
    ⟨0, by dsimp only [bStar]; rw [addedPathGraph_incidenceCount_central, addedPathCap_central]
           decide⟩
  if drop then
    {subEdgeMk (.origEdge e_mid), subEdgeMk (.subEdge xF e_outF inc_outF (k0 false)),
     subEdgeMk (.subEdge xT e_outT inc_outT (k0 true))}
  else
    {subEdgeMk (.origEdge e_outF), subEdgeMk (.origEdge e_outT),
     subEdgeMk (.subEdge xF e_mid inc_midF (k0 false)),
     subEdgeMk (.subEdge xT e_mid inc_midT (k0 true))}

/-- Every edge of `pathMatching l b v j drop` satisfies `isPathEdge l b v j`. -/
theorem mem_pathMatching_isPathEdge {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (v : V(G')) (j : Fin (b v - l v)) (drop : Bool)
    {f : E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))}
    (hf : f ∈ pathMatching l b v j drop) : isPathEdge l b v j f := by
  dsimp only [pathMatching] at hf
  cases drop <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hf
  · rcases hf with rfl | rfl | rfl | rfl <;> simp [isPathEdge]
  · rcases hf with rfl | rfl | rfl <;> simp [isPathEdge]

private lemma central_sub_fin_eq_zero {G' : Graph α β} [Finite V(G')] [Finite G'.edgeSet]
    {l b : V(G') → ℕ} {i : Bool} {v : V(G')} {j : Fin (b v - l v)}
    (k : Fin ((addedPathGraph G' l b).incidenceCount (.central i v j) -
      addedPathCap G' l b (apVertMk (.central i v j)))) : k.1 = 0 := by
  have hmod : (addedPathGraph G' l b).incidenceCount (.central i v j) -
      addedPathCap G' l b (apVertMk (.central i v j)) = 1 := by
    rw [addedPathGraph_incidenceCount_central, addedPathCap_central]
  exact Nat.lt_one_iff.mp (hmod ▸ k.isLt)

private lemma apInc_outer_central {G' : Graph α β} {l b : V(G') → ℕ}
    (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    (addedPathGraph G' l b).Inc (apEdgeMk (.outer i v j)).1
      (apVertMk (.central i v j)).1 :=
  (addedPathGraph_inc_outer_central i i v v j j).mpr ⟨rfl, rfl, rfl⟩

private lemma apInc_middle_central {G' : Graph α β} {l b : V(G') → ℕ}
    (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    (addedPathGraph G' l b).Inc (apEdgeMk (.middle v j)).1
      (apVertMk (.central i v j)).1 :=
  (addedPathGraph_inc_middle_central i v v j j).mpr ⟨rfl, rfl⟩

private abbrev apCentralK0 {G' : Graph α β} [Finite V(G')] [Finite G'.edgeSet]
    (l b : V(G') → ℕ) (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    Fin ((addedPathGraph G' l b).incidenceCount (.central i v j) -
      addedPathCap G' l b (apVertMk (.central i v j))) :=
  ⟨0, by rw [addedPathGraph_incidenceCount_central, addedPathCap_central]; decide⟩

/-- Exact vertex-incidence counts of `pathMatching l b v j drop` across all internal and external
vertices of `substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)`. -/
theorem pathMatching_edgeIncCard {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (v : V(G')) (j : Fin (b v - l v)) (drop : Bool)
    (z : V(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) :
    (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeIncCard
        (pathMatching l b v j drop) z =
      match z.1 with
      | .internal x _ =>
        if x = apVertMk (.central false v j) ∨ x = apVertMk (.central true v j) then 1 else 0
      | .external x e₀ _ =>
        if (x = apVertMk (.central false v j) ∨ x = apVertMk (.central true v j)) ∧
            (e₀ = apEdgeMk (.outer false v j) ∨ e₀ = apEdgeMk (.outer true v j) ∨
              e₀ = apEdgeMk (.middle v j)) then 1
        else if ¬ drop ∧
            ((x = apVertMk (.copy false v) ∧ e₀ = apEdgeMk (.outer false v j)) ∨
             (x = apVertMk (.copy true v) ∧ e₀ = apEdgeMk (.outer true v j))) then 1
        else 0 := by
  classical
  let GStar := addedPathGraph G' l b
  let bStar := addedPathCap G' l b
  let e_mid := apEdgeMk (.middle v j)
  let e_outF := apEdgeMk (.outer false v j)
  let e_outT := apEdgeMk (.outer true v j)
  let xF := apVertMk (.central false v j)
  let xT := apVertMk (.central true v j)
  let inc_outF := apInc_outer_central (G' := G') (l := l) (b := b) false v j
  let inc_outT := apInc_outer_central (G' := G') (l := l) (b := b) true v j
  let inc_midF := apInc_middle_central (G' := G') (l := l) (b := b) false v j
  let inc_midT := apInc_middle_central (G' := G') (l := l) (b := b) true v j
  let k0 := fun i ↦ apCentralK0 l b i v j
  have hxFT : xF ≠ xT := fun h ↦ by cases Subtype.mk.inj h
  have hinc_mid_cent : ∀ (x : V(GStar)), GStar.Inc e_mid.1 x.1 → x = xF ∨ x = xT := by
    rintro ⟨⟨i', u⟩ | ⟨i', u, j'⟩, _⟩ h
    · exact absurd h (addedPathGraph_not_inc_middle_copy i' v u j)
    · obtain ⟨hu, hj'⟩ := (addedPathGraph_inc_middle_central i' v u j j').mp h
      obtain rfl : u = v := hu
      obtain rfl : j' = j := hj'
      cases i' <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hinc_outer_ends : ∀ (i : Bool) (x : V(GStar)),
      GStar.Inc (apEdgeMk (.outer i v j)).1 x.1 →
        x = apVertMk (.copy i v) ∨ x = apVertMk (.central i v j) := by
    intro i ⟨x, _⟩ h
    cases x with
    | copy i' u =>
      obtain ⟨hi', hu⟩ := (addedPathGraph_inc_outer_copy i i' v u j).mp h
      subst hi'; subst hu; exact Or.inl rfl
    | central i' u j' =>
      obtain ⟨hi', hu, hj'⟩ := (addedPathGraph_inc_outer_central i i' v u j j').mp h
      subst hi'; obtain rfl : u = v := hu; obtain rfl : j' = j := hj'; exact Or.inr rfl
  have hsub_int : ∀ (i : Bool) (e : E(GStar)) (hinc : GStar.Inc e.1 (apVertMk (.central i v j)).1)
      (k₁ : Fin (GStar.incidenceCount (.central i v j) - bStar (apVertMk (.central i v j))))
      (x : V(GStar)) (k : Fin (GStar.incidenceCount x.1 - bStar x)),
      (substituteGraph GStar bStar).Inc (.subEdge (apVertMk (.central i v j)) e hinc k₁)
          (.internal x k) ↔
        x = apVertMk (.central i v j) := fun i e hinc k₁ x k ↦ by
    rw [substituteGraph_inc_subEdge_internal]
    refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ?_⟩⟩
    subst hx; apply Fin.ext
    rw [central_sub_fin_eq_zero k, central_sub_fin_eq_zero k₁]
  dsimp only [pathMatching]
  cases drop
  · simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_and]
    have hnot1 : subEdgeMk (.origEdge e_outF) ∉ ({subEdgeMk (.origEdge e_outT),
        subEdgeMk (.subEdge xF e_mid inc_midF (k0 false)),
        subEdgeMk (.subEdge xT e_mid inc_midT (k0 true))} :
        Finset E(substituteGraph GStar bStar)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · dsimp only [e_outF, e_outT] at h; cases Subtype.mk.inj h
      · cases Subtype.mk.inj h
      · cases Subtype.mk.inj h
    have hnot2 : subEdgeMk (.origEdge e_outT) ∉
        ({subEdgeMk (.subEdge xF e_mid inc_midF (k0 false)),
          subEdgeMk (.subEdge xT e_mid inc_midT (k0 true))} :
          Finset E(substituteGraph GStar bStar)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> cases Subtype.mk.inj h
    have hnot3 : subEdgeMk (.subEdge xF e_mid inc_midF (k0 false)) ∉
        ({subEdgeMk (.subEdge xT e_mid inc_midT (k0 true))} :
          Finset E(substituteGraph GStar bStar)) := by
      rw [Finset.mem_singleton]; intro h; dsimp only [xF, xT] at h; cases Subtype.mk.inj h
    rw [Graph.edgeIncCard_insert_of_notMem hnot1, Graph.edgeIncCard_insert_of_notMem hnot2,
      Graph.edgeIncCard_insert_of_notMem hnot3, Graph.edgeIncCard_singleton]
    rcases z with ⟨z, _⟩; cases z with
    | internal x k =>
      change (if (substituteGraph GStar bStar).Inc (.subEdge xT _ _ _) (.internal x k)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.subEdge xF _ _ _) (.internal x k)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.origEdge e_outT) (.internal x k)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.origEdge e_outF) (.internal x k)
            then 1 else 0) = _
      rw [hsub_int true, hsub_int false]
      simp only [substituteGraph_not_inc_origEdge_internal, ↓reduceIte, add_zero]
      by_cases h1 : x = xF <;> by_cases h2 : x = xT
      · exact absurd (h1.symm.trans h2) hxFT
      · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left (Or.inl h1)]
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (Or.inr h2)]
      · rw [ite_eq_right h2, ite_eq_right h1,
          ite_eq_right (by rintro (h | h) <;> [exact h1 h; exact h2 h])]
    | external x e₀ hinc₀ =>
      change (if (substituteGraph GStar bStar).Inc (.subEdge xT e_mid _ _) (.external x e₀ hinc₀)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.subEdge xF e_mid _ _) (.external x e₀ hinc₀)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.origEdge e_outT) (.external x e₀ hinc₀)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.origEdge e_outF) (.external x e₀ hinc₀)
            then 1 else 0) = _
      simp only [substituteGraph_inc_subEdge_external, substituteGraph_inc_origEdge_external]
      have hne_mf : e_mid ≠ e_outF := fun h ↦ by
        dsimp only [e_mid, e_outF] at h; cases Subtype.mk.inj h
      have hne_mt : e_mid ≠ e_outT := fun h ↦ by
        dsimp only [e_mid, e_outT] at h; cases Subtype.mk.inj h
      have hne_ft : e_outF ≠ e_outT := fun h ↦ by
        dsimp only [e_outF, e_outT] at h; cases Subtype.mk.inj h
      by_cases hm : e₀ = e_mid
      · subst hm
        rcases hinc_mid_cent x hinc₀ with rfl | rfl
        · rw [ite_eq_right (fun h ↦ hxFT h.1), ite_eq_left ⟨rfl, rfl⟩,
            ite_eq_right hne_mt, ite_eq_right hne_mf,
            ite_eq_left ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩]
        · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hxFT h.1.symm),
            ite_eq_right hne_mt, ite_eq_right hne_mf,
            ite_eq_left ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩]
      · by_cases hoF : e₀ = e_outF
        · subst hoF
          rcases hinc_outer_ends false x hinc₀ with rfl | rfl
          · have hnc1 : apVertMk (.copy false v) ≠ xF := fun h ↦ by cases Subtype.mk.inj h
            have hnc2 : apVertMk (.copy false v) ≠ xT := fun h ↦ by cases Subtype.mk.inj h
            rw [ite_eq_right (fun h ↦ hnc2 h.1), ite_eq_right (fun h ↦ hnc1 h.1),
              ite_eq_right hne_ft, ite_eq_left rfl,
              ite_eq_right (by rintro ⟨h | h, _⟩ <;> [exact hnc1 h; exact hnc2 h]),
              ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
          · rw [ite_eq_right (fun h ↦ hxFT h.1), ite_eq_right (fun h ↦ hne_mf.symm h.2),
              ite_eq_right hne_ft, ite_eq_left rfl,
              ite_eq_left ⟨Or.inl rfl, Or.inl rfl⟩]
        · by_cases hoT : e₀ = e_outT
          · subst hoT
            rcases hinc_outer_ends true x hinc₀ with rfl | rfl
            · have hnc1 : apVertMk (.copy true v) ≠ xF := fun h ↦ by cases Subtype.mk.inj h
              have hnc2 : apVertMk (.copy true v) ≠ xT := fun h ↦ by cases Subtype.mk.inj h
              rw [ite_eq_right (fun h ↦ hnc2 h.1), ite_eq_right (fun h ↦ hnc1 h.1),
                ite_eq_left rfl, ite_eq_right hne_ft.symm,
                ite_eq_right (by rintro ⟨h | h, _⟩ <;> [exact hnc1 h; exact hnc2 h]),
                ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
            · rw [ite_eq_right (fun h ↦ hne_mt.symm h.2),
                ite_eq_right (fun h ↦ hxFT h.1.symm), ite_eq_left rfl,
                ite_eq_right hne_ft.symm, ite_eq_left ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩]
          · rw [ite_eq_right (fun h ↦ hm h.2), ite_eq_right (fun h ↦ hm h.2),
              ite_eq_right hoT, ite_eq_right hoF,
              ite_eq_right (by rintro ⟨_, h | h | h⟩ <;> [exact hoF h; exact hoT h; exact hm h]),
              ite_eq_right (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hoF h; exact hoT h])]
  · simp only [↓reduceIte, not_true_eq_false, false_and]
    have hnot1 : subEdgeMk (.origEdge e_mid) ∉
        ({subEdgeMk (.subEdge xF e_outF inc_outF (k0 false)),
          subEdgeMk (.subEdge xT e_outT inc_outT (k0 true))} :
          Finset E(substituteGraph GStar bStar)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> cases Subtype.mk.inj h
    have hnot2 : subEdgeMk (.subEdge xF e_outF inc_outF (k0 false)) ∉
        ({subEdgeMk (.subEdge xT e_outT inc_outT (k0 true))} :
          Finset E(substituteGraph GStar bStar)) := by
      rw [Finset.mem_singleton]; intro h; dsimp only [xF, xT] at h; cases Subtype.mk.inj h
    rw [Graph.edgeIncCard_insert_of_notMem hnot1, Graph.edgeIncCard_insert_of_notMem hnot2,
      Graph.edgeIncCard_singleton]
    rcases z with ⟨z, _⟩; cases z with
    | internal x k =>
      change (if (substituteGraph GStar bStar).Inc (.subEdge xT _ _ _) (.internal x k)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.subEdge xF _ _ _) (.internal x k)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.origEdge e_mid) (.internal x k)
            then 1 else 0) = _
      rw [hsub_int true, hsub_int false]
      simp only [substituteGraph_not_inc_origEdge_internal, ↓reduceIte, add_zero]
      by_cases h1 : x = xF <;> by_cases h2 : x = xT
      · exact absurd (h1.symm.trans h2) hxFT
      · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left (Or.inl h1)]
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (Or.inr h2)]
      · rw [ite_eq_right h2, ite_eq_right h1,
          ite_eq_right (by rintro (h | h) <;> [exact h1 h; exact h2 h])]
    | external x e₀ hinc₀ =>
      change (if (substituteGraph GStar bStar).Inc (.subEdge xT e_outT _ _) (.external x e₀ hinc₀)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.subEdge xF e_outF _ _) (.external x e₀ hinc₀)
            then 1 else 0) +
          (if (substituteGraph GStar bStar).Inc (.origEdge e_mid) (.external x e₀ hinc₀)
            then 1 else 0) = _
      simp only [substituteGraph_inc_subEdge_external, substituteGraph_inc_origEdge_external]
      have hne_mf : e_mid ≠ e_outF := fun h ↦ by
        dsimp only [e_mid, e_outF] at h; cases Subtype.mk.inj h
      have hne_mt : e_mid ≠ e_outT := fun h ↦ by
        dsimp only [e_mid, e_outT] at h; cases Subtype.mk.inj h
      by_cases hm : e₀ = e_mid
      · subst hm
        rcases hinc_mid_cent x hinc₀ with rfl | rfl
        · rw [ite_eq_right (fun h ↦ hxFT h.1), ite_eq_right (fun h ↦ hne_mf h.2),
            ite_eq_left rfl, ite_eq_left ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩]
        · rw [ite_eq_right (fun h ↦ hne_mt h.2), ite_eq_right (fun h ↦ hxFT h.1.symm),
            ite_eq_left rfl, ite_eq_left ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩]
      · by_cases hoF : e₀ = e_outF
        · subst hoF
          rcases hinc_outer_ends false x hinc₀ with rfl | rfl
          · have hnc1 : apVertMk (.copy false v) ≠ xF := fun h ↦ by cases Subtype.mk.inj h
            have hnc2 : apVertMk (.copy false v) ≠ xT := fun h ↦ by cases Subtype.mk.inj h
            rw [ite_eq_right (fun h ↦ hnc2 h.1), ite_eq_right (fun h ↦ hnc1 h.1),
              ite_eq_right hne_mf.symm,
              ite_eq_right (by rintro ⟨h | h, _⟩ <;> [exact hnc1 h; exact hnc2 h])]
          · rw [ite_eq_right (fun h ↦ hxFT h.1), ite_eq_left ⟨rfl, rfl⟩,
              ite_eq_right hne_mf.symm, ite_eq_left ⟨Or.inl rfl, Or.inl rfl⟩]
        · by_cases hoT : e₀ = e_outT
          · subst hoT
            rcases hinc_outer_ends true x hinc₀ with rfl | rfl
            · have hnc1 : apVertMk (.copy true v) ≠ xF := fun h ↦ by cases Subtype.mk.inj h
              have hnc2 : apVertMk (.copy true v) ≠ xT := fun h ↦ by cases Subtype.mk.inj h
              rw [ite_eq_right (fun h ↦ hnc2 h.1), ite_eq_right (fun h ↦ hnc1 h.1),
                ite_eq_right hne_mt.symm,
                ite_eq_right (by rintro ⟨h | h, _⟩ <;> [exact hnc1 h; exact hnc2 h])]
            · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hxFT h.1.symm),
                ite_eq_right hne_mt.symm, ite_eq_left ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩]
          · rw [ite_eq_right (fun h ↦ hoT h.2), ite_eq_right (fun h ↦ hoF h.2),
              ite_eq_right hm,
              ite_eq_right (by rintro ⟨_, h | h | h⟩ <;> [exact hoF h; exact hoT h; exact hm h])]

/-- Regardless of `drop`, the substitute-graph weight of `pathMatching l b v j drop` equals
`6 * maxAbsEdgeWeight G' w'`. -/
theorem pathMatching_weight {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (v : V(G')) (j : Fin (b v - l v)) (drop : Bool) :
    (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeWeightSum
        (substituteWeight (addedPathGraph G' l b) (addedPathCap G' l b)
          (addedPathWeight G' l b w') (maxAbsEdgeWeight G' w'))
        (pathMatching l b v j drop) =
      6 * maxAbsEdgeWeight G' w' := by
  classical
  dsimp only [pathMatching]; rw [Graph.edgeWeightSum_def]
  cases drop
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot1 : subEdgeMk (.origEdge (apEdgeMk (.outer false v j))) ∉
        ({subEdgeMk (.origEdge (apEdgeMk (.outer true v j))),
          subEdgeMk (.subEdge (apVertMk (.central false v j)) (apEdgeMk (.middle v j))
            (apInc_middle_central false v j) (apCentralK0 l b false v j)),
          subEdgeMk (.subEdge (apVertMk (.central true v j)) (apEdgeMk (.middle v j))
            (apInc_middle_central true v j) (apCentralK0 l b true v j))} :
          Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> cases Subtype.mk.inj h
    have hnot2 : subEdgeMk (.origEdge (apEdgeMk (.outer true v j))) ∉
        ({subEdgeMk (.subEdge (apVertMk (.central false v j)) (apEdgeMk (.middle v j))
            (apInc_middle_central false v j) (apCentralK0 l b false v j)),
          subEdgeMk (.subEdge (apVertMk (.central true v j)) (apEdgeMk (.middle v j))
            (apInc_middle_central true v j) (apCentralK0 l b true v j))} :
          Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> cases Subtype.mk.inj h
    have hnot3 : subEdgeMk (.subEdge (apVertMk (.central false v j)) (apEdgeMk (.middle v j))
          (apInc_middle_central false v j) (apCentralK0 l b false v j)) ∉
        ({subEdgeMk (.subEdge (apVertMk (.central true v j)) (apEdgeMk (.middle v j))
            (apInc_middle_central true v j) (apCentralK0 l b true v j))} :
          Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) := by
      rw [Finset.mem_singleton]; intro h; cases Subtype.mk.inj h
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
      Finset.sum_singleton, substituteWeight_origEdge, substituteWeight_origEdge,
      substituteWeight_subEdge, substituteWeight_subEdge, addedPathWeight_outer,
      addedPathWeight_outer]
    ring
  · simp only [↓reduceIte]
    have hnot1 : subEdgeMk (.origEdge (apEdgeMk (.middle v j))) ∉
        ({subEdgeMk (.subEdge (apVertMk (.central false v j)) (apEdgeMk (.outer false v j))
            (apInc_outer_central false v j) (apCentralK0 l b false v j)),
          subEdgeMk (.subEdge (apVertMk (.central true v j)) (apEdgeMk (.outer true v j))
            (apInc_outer_central true v j) (apCentralK0 l b true v j))} :
          Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> cases Subtype.mk.inj h
    have hnot2 : subEdgeMk (.subEdge (apVertMk (.central false v j))
          (apEdgeMk (.outer false v j))
          (apInc_outer_central false v j) (apCentralK0 l b false v j)) ∉
        ({subEdgeMk (.subEdge (apVertMk (.central true v j)) (apEdgeMk (.outer true v j))
            (apInc_outer_central true v j) (apCentralK0 l b true v j))} :
          Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))) := by
      rw [Finset.mem_singleton]; intro h; cases Subtype.mk.inj h
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      substituteWeight_origEdge, substituteWeight_subEdge, substituteWeight_subEdge,
      addedPathWeight_middle]
    ring

/-- Every subset `P ⊆ N` of a `(0, 1)`-matching supported in the added-path part `isPathEdge l b
v j` has substitute-graph weight at most `6 * maxAbsEdgeWeight G' w'`. -/
theorem pathPart_weight_le {G' : Graph α β} [Finite V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (v : V(G')) (j : Fin (b v - l v))
    {N : Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))}
    (hN : (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).IsIntervalMatching
      0 1 N)
    {P : Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))}
    (hPN : P ⊆ N) (hP_path : ∀ f ∈ P, isPathEdge l b v j f) :
    (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeWeightSum
        (substituteWeight (addedPathGraph G' l b) (addedPathCap G' l b)
          (addedPathWeight G' l b w') (maxAbsEdgeWeight G' w')) P ≤
      6 * maxAbsEdgeWeight G' w' := by
  classical
  let W := maxAbsEdgeWeight G' w'
  let GHat := substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)
  let wHat := substituteWeight (addedPathGraph G' l b) (addedPathCap G' l b)
    (addedPathWeight G' l b w') W
  have hW : 0 ≤ W := maxAbsEdgeWeight_nonneg G' w'
  let GStar := addedPathGraph G' l b
  let bStar := addedPathCap G' l b
  let xF := apVertMk (.central false v j)
  let xT := apVertMk (.central true v j)
  let e_mid := apEdgeMk (.middle v j)
  let e_outF := apEdgeMk (.outer false v j)
  let e_outT := apEdgeMk (.outer true v j)
  let inc_outF := apInc_outer_central (G' := G') (l := l) (b := b) false v j
  let k0 := fun i ↦ apCentralK0 l b i v j
  have hxFT : xF ≠ xT := fun h ↦ by cases Subtype.mk.inj h
  have hne_ft : e_outF ≠ e_outT := fun h ↦ by
    dsimp only [e_outF, e_outT] at h; cases Subtype.mk.inj h
  have hne_fm : e_outF ≠ e_mid := fun h ↦ by
    dsimp only [e_outF, e_mid] at h; cases Subtype.mk.inj h
  have hne_tm : e_outT ≠ e_mid := fun h ↦ by
    dsimp only [e_outT, e_mid] at h; cases Subtype.mk.inj h
  let gS : Fin 6 → V(GHat) := fun
    | ⟨0, _⟩ => subVertMk (.internal xF (k0 false))
    | ⟨1, _⟩ => subVertMk (.internal xT (k0 true))
    | ⟨2, _⟩ => subVertMk (.external xF e_outF inc_outF)
    | ⟨3, _⟩ => subVertMk (.external xT e_outT (apInc_outer_central true v j))
    | ⟨4, _⟩ => subVertMk (.external xF e_mid (apInc_middle_central false v j))
    | ⟨5, _⟩ => subVertMk (.external xT e_mid (apInc_middle_central true v j))
  have hsum6 (F : Fin 6 → ℝ) : (∑ i : Fin 6, F i) =
      F ⟨0, by decide⟩ + F ⟨1, by decide⟩ + F ⟨2, by decide⟩ +
        F ⟨3, by decide⟩ + F ⟨4, by decide⟩ + F ⟨5, by decide⟩ := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change F ⟨0, _⟩ + (F ⟨1, _⟩ + (F ⟨2, _⟩ + (F ⟨3, _⟩ + (F ⟨4, _⟩ + F ⟨5, _⟩)))) = _
    ring
  have hsub_int : ∀ (i : Bool) (e : E(GStar)) (hinc : GStar.Inc e.1 (apVertMk (.central i v j)).1)
      (k : Fin (GStar.incidenceCount (.central i v j) - bStar (apVertMk (.central i v j))))
      (i' : Bool),
      (substituteGraph GStar bStar).Inc (.subEdge (apVertMk (.central i v j)) e hinc k)
          (.internal (apVertMk (.central i' v j)) (k0 i')) ↔ i' = i := fun i e hinc k i' ↦ by
    rw [substituteGraph_inc_subEdge_internal]
    refine ⟨fun ⟨hx, _⟩ ↦ by cases Subtype.mk.inj hx; rfl, fun hi' ↦ ?_⟩
    subst hi'; refine ⟨rfl, Fin.ext ?_⟩
    rw [central_sub_fin_eq_zero k, central_sub_fin_eq_zero (k0 i')]
  have hw_eq (f : E(GHat)) (hf : isPathEdge l b v j f) :
      wHat f = ∑ i : Fin 6, if (substituteGraph GStar bStar).Inc f.1 (gS i).1 then W else 0 := by
    rw [hsum6]; dsimp only [gS]
    rcases f with ⟨f₁, _⟩; cases f₁ with
    | origEdge e =>
      change wHat (subEdgeMk (.origEdge e)) = _
      rw [show wHat (subEdgeMk (.origEdge e)) =
          substituteWeight GStar bStar (addedPathWeight G' l b w') W (subEdgeMk (.origEdge e))
          from rfl, substituteWeight_origEdge]
      simp only [substituteGraph_not_inc_origEdge_internal, substituteGraph_inc_origEdge_external,
        ↓reduceIte, zero_add]
      rw [isPathEdge_origEdge] at hf
      rcases hf with h | h | h
      · have he : e = e_outF := Subtype.ext h; subst he
        change addedPathWeight G' l b w' e_outF = _
        rw [addedPathWeight_outer, ite_eq_left rfl, ite_eq_right hne_ft.symm,
          ite_eq_right hne_fm.symm]
        ring
      · have he : e = e_outT := Subtype.ext h; subst he
        change addedPathWeight G' l b w' e_outT = _
        rw [addedPathWeight_outer, ite_eq_right hne_ft, ite_eq_left rfl,
          ite_eq_right hne_tm.symm]
        ring
      · have he : e = e_mid := Subtype.ext h; subst he
        change addedPathWeight G' l b w' e_mid = _
        rw [addedPathWeight_middle, ite_eq_right hne_fm, ite_eq_right hne_tm,
          ite_eq_left rfl]
        ring
    | subEdge x e hinc k =>
      change wHat (subEdgeMk (.subEdge x e hinc k)) = _
      rw [show wHat (subEdgeMk (.subEdge x e hinc k)) =
          substituteWeight GStar bStar (addedPathWeight G' l b w') W
            (subEdgeMk (.subEdge x e hinc k)) from rfl, substituteWeight_subEdge]
      simp only [substituteGraph_inc_subEdge_external]
      rw [isPathEdge_subEdge] at hf
      rcases hf with hx | hx
      · obtain rfl : x = xF := Subtype.ext hx
        have heq1 : (substituteGraph GStar bStar).Inc (.subEdge xF e hinc k)
            (.internal xF (k0 false)) := (hsub_int false e hinc k false).mpr rfl
        have hne1 : ¬ (substituteGraph GStar bStar).Inc (.subEdge xF e hinc k)
            (.internal xT (k0 true)) := by
          rw [hsub_int false e hinc k true]; decide
        have he_cases : e = e_outF ∨ e = e_mid := by
          rcases e with ⟨⟨i', e₀⟩ | ⟨i', v', j'⟩ | ⟨v', j'⟩, _⟩
          · exact absurd hinc (addedPathGraph_not_inc_origCopy_central _ _ _ _ _)
          · obtain ⟨hi', hv', hj'⟩ := (addedPathGraph_inc_outer_central i' false v' v j' j).mp hinc
            cases hi'; cases hv'; cases hj'; exact Or.inl rfl
          · obtain ⟨hv', hj'⟩ := (addedPathGraph_inc_middle_central false v' v j' j).mp hinc
            cases hv'; cases hj'; exact Or.inr rfl
        rw [ite_eq_left heq1, ite_eq_right hne1]
        rcases he_cases with rfl | rfl
        · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hxFT.symm h.1),
            ite_eq_right (fun h ↦ hne_fm h.2.symm), ite_eq_right (fun h ↦ hxFT.symm h.1)]
          ring
        · rw [ite_eq_right (fun h ↦ hne_fm.symm h.2.symm), ite_eq_right (fun h ↦ hxFT.symm h.1),
            ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hxFT.symm h.1)]
          ring
      · obtain rfl : x = xT := Subtype.ext hx
        have heq1 : (substituteGraph GStar bStar).Inc (.subEdge xT e hinc k)
            (.internal xT (k0 true)) := (hsub_int true e hinc k true).mpr rfl
        have hne1 : ¬ (substituteGraph GStar bStar).Inc (.subEdge xT e hinc k)
            (.internal xF (k0 false)) := by
          rw [hsub_int true e hinc k false]; decide
        have he_cases : e = e_outT ∨ e = e_mid := by
          rcases e with ⟨⟨i', e₀⟩ | ⟨i', v', j'⟩ | ⟨v', j'⟩, _⟩
          · exact absurd hinc (addedPathGraph_not_inc_origCopy_central _ _ _ _ _)
          · obtain ⟨hi', hv', hj'⟩ := (addedPathGraph_inc_outer_central i' true v' v j' j).mp hinc
            cases hi'; cases hv'; cases hj'; exact Or.inl rfl
          · obtain ⟨hv', hj'⟩ := (addedPathGraph_inc_middle_central true v' v j' j).mp hinc
            cases hv'; cases hj'; exact Or.inr rfl
        rw [ite_eq_right hne1, ite_eq_left heq1]
        rcases he_cases with rfl | rfl
        · rw [ite_eq_right (fun h ↦ hxFT h.1), ite_eq_left ⟨rfl, rfl⟩,
            ite_eq_right (fun h ↦ hxFT h.1), ite_eq_right (fun h ↦ hne_tm h.2.symm)]
          ring
        · rw [ite_eq_right (fun h ↦ hxFT h.1), ite_eq_right (fun h ↦ hne_tm.symm h.2.symm),
            ite_eq_right (fun h ↦ hxFT h.1), ite_eq_left ⟨rfl, rfl⟩]
          ring
  calc GHat.edgeWeightSum wHat P
      = ∑ f ∈ P,
          ∑ i : Fin 6, (if (substituteGraph GStar bStar).Inc f.1 (gS i).1 then W else 0) := by
        rw [Graph.edgeWeightSum_def]
        exact Finset.sum_congr rfl fun f hf ↦ hw_eq f (hP_path f hf)
    _ = ∑ i : Fin 6, ∑ f ∈ P,
          (if (substituteGraph GStar bStar).Inc f.1 (gS i).1 then W else 0) := Finset.sum_comm
    _ = ∑ i : Fin 6, ((GHat.edgeIncCard P (gS i) : ℝ) * W) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Graph.edgeIncCard_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
    _ ≤ ∑ _ : Fin 6, (1 : ℝ) * W := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          (by
            exact_mod_cast (GHat.edgeIncCard_mono hPN (gS i)).trans
              ((Graph.isIntervalMatching_def _ _ _ _).mp hN (gS i)).2) hW
    _ = 6 * W := by simp [Finset.sum_const]

end PartitionComponents

end Papers.arxiv_2405_00429
