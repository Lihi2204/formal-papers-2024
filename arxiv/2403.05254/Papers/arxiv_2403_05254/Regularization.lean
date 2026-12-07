module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v2), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2403_05254.Defs

import PaperLib.Combinatorics.SimpleGraph.Matching.RegularBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Graph Regularization and Odd-Girth Bounds

This module formalizes Section 3 (`\label{sec:regularization}`) of Akbari, Hosseini Dolatabadi,
Jamaali, Klavžar, and Movarraei (`arXiv:2403.05254v2`) on canonical `SimpleGraph` carriers under
standard Lean axioms.

## Main declarations

- **Regularization (`regularizeStep`, `regularizeIter`, `regularization`)**: `R(G)` is
  `G.maxDegree`-regular and preserves `maxDegree`, `G ≠ ⊥`, connectivity, and odd girth, with even
  order whenever `G` is non-regular.
- **Regularization ratio and linear-bound reduction**:
  `card_div_edgeStability_regularization_le`, `edgeStability_le_of_forall_regular`, and
  `edgeStability_le_of_regular_bound`.
- **Odd-girth upper bound and sharpness witnesses**: `edgeStability_le_of_oddGirth_eq`,
  `edgeStability_top_fin_three_eq_oddGirth_bound`,
  `edgeStability_cycleGraph_five_eq_oddGirth_bound`, and `regularization_pathGraph_three_witness`.

## Source correspondence

- Section 3 regularization construction (`main.tex`, lines 204–206):
  `regularizeStep`, `regularizeIter`, `regularization`, `isRegularOfDegree_regularization`.
- Lemma 3.1, `\label{lem: regularization lemma}` (`main.tex`,
  lines 210–227): `card_regularization_mul_edgeStability_le`,
  `card_div_edgeStability_regularization_le`.
- Theorem 3.2, `\label{thm:reduction-to-regular}` (`main.tex`,
  lines 231–242): `edgeStability_le_of_forall_regular`, `edgeStability_le_of_regular_bound`.
- Theorem 3.3 (`main.tex`, lines 246–272):
  `eoddGirth_regularization`, `oddGirth_regularization`, `mul_edgeStability_le_of_oddGirth_eq`,
  `edgeStability_le_of_oddGirth_eq`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

universe u

/-! ### 1. Single-Step and Iterated Graph Regularization -/

/-- Iterated vertex type `V^{(i)}` (`V^{(0)} = V`, `V^{(i + 1)} = V^{(i)} ⊕ V^{(i)}`). -/
@[expose]
def regularizeVerts (V : Type u) : ℕ → Type u
  | 0 => V
  | i + 1 => regularizeVerts V i ⊕ regularizeVerts V i

/-- Finite vertex-type instance on `regularizeVerts V i`. -/
instance instFintypeRegularizeVerts {V : Type u} [inst : Fintype V] :
    (i : ℕ) → Fintype (regularizeVerts V i)
  | 0 => inst
  | i + 1 => @instFintypeSum _ _ (instFintypeRegularizeVerts i) (instFintypeRegularizeVerts i)

/-- Decidable equality instance on `regularizeVerts V i`. -/
instance instDecidableEqRegularizeVerts {V : Type u} [inst : DecidableEq V] :
    (i : ℕ) → DecidableEq (regularizeVerts V i)
  | 0 => inst
  | i + 1 =>
    @instDecidableEqSum _ _ (instDecidableEqRegularizeVerts i) (instDecidableEqRegularizeVerts i)

/-- The order of `regularizeVerts V i` equals `2 ^ i * Fintype.card V`. -/
theorem card_regularizeVerts (V : Type u) [Fintype V] (i : ℕ) :
    Fintype.card (regularizeVerts V i) = 2 ^ i * Fintype.card V := by
  induction i with
  | zero => change Fintype.card V = 2 ^ 0 * Fintype.card V; simp
  | succ i ih =>
    rw [show Fintype.card (regularizeVerts V (i + 1)) =
        Fintype.card (regularizeVerts V i) + Fintype.card (regularizeVerts V i) from
      @Fintype.card_sum _ _ (instFintypeRegularizeVerts i) (instFintypeRegularizeVerts i), ih]
    ring

variable {V : Type u} [Fintype V]

/-- Single regularization step `G^{(1)}`: two disjoint copies of `G` on `V ⊕ V` joined by the
matching `{(.inl u, .inr u) | u ∉ core G}` across non-core vertices. -/
def regularizeStep (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v | .inr u, .inr v => G.Adj u v
    | .inl u, .inr v => u = v ∧ u ∉ core G | .inr u, .inl v => u = v ∧ u ∉ core G
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> [exact h.symm; exact ⟨h.1.symm, h.1 ▸ h.2⟩;
      exact ⟨h.1.symm, h.1 ▸ h.2⟩; exact h.symm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact G.irrefl h⟩

/-- Classical decidability of adjacency in `regularizeStep G`. -/
noncomputable instance instDecidableAdjRegularizeStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (regularizeStep G).Adj := Classical.decRel _

/-- Definitional characterization of adjacency in `regularizeStep G`. -/
lemma regularizeStep_adj_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V ⊕ V) :
    (regularizeStep G).Adj x y ↔ match x, y with
      | .inl u, .inl v => G.Adj u v | .inr u, .inr v => G.Adj u v
      | .inl u, .inr v => u = v ∧ u ∉ core G | .inr u, .inl v => u = v ∧ u ∉ core G := by rfl

/-- Adjacency inside the left copy of `G` in `regularizeStep G`. -/
@[simp, grind =]
theorem regularizeStep_adj_inl_inl {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    (regularizeStep G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by rfl

/-- Adjacency inside the right copy of `G` in `regularizeStep G`. -/
@[simp, grind =]
theorem regularizeStep_adj_inr_inr {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    (regularizeStep G).Adj (.inr u) (.inr v) ↔ G.Adj u v := by rfl

/-- Cross-adjacency from the left copy to the right copy in `regularizeStep G`. -/
@[simp, grind =]
theorem regularizeStep_adj_inl_inr {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    (regularizeStep G).Adj (.inl u) (.inr v) ↔ u = v ∧ u ∉ core G := by rfl

/-- Cross-adjacency from the right copy to the left copy in `regularizeStep G`. -/
@[simp, grind =]
theorem regularizeStep_adj_inr_inl {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    (regularizeStep G).Adj (.inr u) (.inl v) ↔ u = v ∧ u ∉ core G := by rfl

/-- Iterated regularization graph `G^{(i)}` on `regularizeVerts V i`. -/
noncomputable def regularizeIter (G : SimpleGraph V) [DecidableRel G.Adj] :
    (i : ℕ) → SimpleGraph (regularizeVerts V i)
  | 0 => G
  | i + 1 => @regularizeStep _ _ (regularizeIter G i) (Classical.decRel _)

/-- Decidability of adjacency in `regularizeIter G i`. -/
noncomputable instance instDecidableAdjRegularizeIter (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) : DecidableRel (regularizeIter G i).Adj := Classical.decRel _

/-- At step `0`, `regularizeIter G 0` is `G`. -/
lemma regularizeIter_zero (G : SimpleGraph V) [DecidableRel G.Adj] : regularizeIter G 0 = G := by
  rfl

/-- At step `i + 1`, `regularizeIter G (i + 1)` is `regularizeStep (regularizeIter G i)`. -/
lemma regularizeIter_succ (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    regularizeIter G (i + 1) = regularizeStep (regularizeIter G i) := by rfl

/-- Vertex type of the regularization `R(G) = G^{(Δ(G) - δ(G))}` of a finite simple graph `G`. -/
abbrev regularizationVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Type u :=
  regularizeVerts V (G.maxDegree - G.minDegree)

/-- The *regularization* `regularization G` (`R(G) = G^{(Δ(G) - δ(G))}`) of `G`. -/
noncomputable def regularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (regularizationVerts G) := regularizeIter G (G.maxDegree - G.minDegree)

/-- Decidability of adjacency in `regularization G`. -/
noncomputable instance instDecidableAdjRegularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (regularization G).Adj := Classical.decRel _

/-- Definitional unfolding of `regularization G`. -/
lemma regularization_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    regularization G = regularizeIter G (G.maxDegree - G.minDegree) := by rfl

/-- The order of `regularization G` equals `2 ^ (G.maxDegree - G.minDegree) * Fintype.card V`. -/
theorem card_regularizationVerts (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (regularizationVerts G) = 2 ^ (G.maxDegree - G.minDegree) * Fintype.card V :=
  card_regularizeVerts V (G.maxDegree - G.minDegree)

/-- The order of `regularization G` is at least `Fintype.card V`. -/
theorem card_le_card_regularizationVerts (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ Fintype.card (regularizationVerts G) := by
  rw [card_regularizationVerts]; exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

/-! ### 2. Degree, Regularity, Connectivity, and Parity Properties -/

private def regularizeStepSwapIso (G : SimpleGraph V) [DecidableRel G.Adj] :
    regularizeStep G ≃g regularizeStep G where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp

/-- Closed formula for the degree of `.inl u` in `regularizeStep G`. -/
theorem degree_regularizeStep_inl (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (regularizeStep G).degree (.inl u) =
      if G.degree u = G.maxDegree then G.degree u else G.degree u + 1 := by
  split_ifs with h <;> rw [← ncard_neighborSet, ← ncard_neighborSet]
  · have hu : u ∈ core G := mem_core.mpr h
    rw [show (regularizeStep G).neighborSet (.inl u) = Sum.inl '' G.neighborSet u from
      Set.ext fun x ↦ by cases x <;> simp [hu], Set.ncard_image_of_injective _ Sum.inl_injective]
  · have hu : u ∉ core G := mem_core.not.mpr h
    have hset : (regularizeStep G).neighborSet (.inl u) =
        insert (.inr u) (Sum.inl '' G.neighborSet u) := Set.ext fun
      | .inl _ => by simp
      | .inr _ => by simp [hu, eq_comm]
    rw [hset, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Closed formula for the degree of `.inr u` in `regularizeStep G`. -/
theorem degree_regularizeStep_inr (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (regularizeStep G).degree (.inr u) =
      if G.degree u = G.maxDegree then G.degree u else G.degree u + 1 :=
  ((regularizeStepSwapIso G).degree_eq (.inl u)).trans (degree_regularizeStep_inl G u)

private lemma minDegree_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl => simp [SimpleGraph.minDegree, SimpleGraph.maxDegree]
  | inr hne => obtain ⟨v⟩ := hne; exact (G.minDegree_le_degree v).trans (G.degree_le_maxDegree v)

/-- `regularizeStep` preserves `maxDegree`. -/
theorem maxDegree_regularizeStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularizeStep G).maxDegree = G.maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl => simp [SimpleGraph.maxDegree]
  | inr _ =>
    refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_) ?_
    · cases x <;> [rw [degree_regularizeStep_inl]; rw [degree_regularizeStep_inr]] <;>
        (split_ifs with h; · exact h.le
         · exact Nat.succ_le_of_lt (lt_of_le_of_ne (G.degree_le_maxDegree _) h))
    · obtain ⟨v, hv⟩ := core_nonempty G
      have hdeg : (regularizeStep G).degree (.inl v) = G.maxDegree := by
        simp [degree_regularizeStep_inl, mem_core.mp hv]
      exact hdeg ▸ (regularizeStep G).degree_le_maxDegree (.inl v)

/-- `regularizeStep` replaces `minDegree` by `min (G.minDegree + 1) G.maxDegree`. -/
theorem minDegree_regularizeStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularizeStep G).minDegree = min (G.minDegree + 1) G.maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl => simp [SimpleGraph.minDegree, SimpleGraph.maxDegree]
  | inr _ =>
    refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_)
    · by_cases hlt : G.minDegree < G.maxDegree
      · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
        have := (regularizeStep G).minDegree_le_degree (.inl v)
        rw [degree_regularizeStep_inl, ← hv] at this; split_ifs at this <;> omega
      · have := minDegree_le_maxDegree G; have := minDegree_le_maxDegree (regularizeStep G)
        rw [maxDegree_regularizeStep] at this; omega
    · cases x <;> [rw [degree_regularizeStep_inl]; rw [degree_regularizeStep_inr]] <;>
        (split_ifs with h; · exact h ▸ min_le_right _ _
         · exact (min_le_left _ _).trans (Nat.add_le_add_right (G.minDegree_le_degree _) 1))

/-- `regularizeIter` preserves `maxDegree` at every step `i`. -/
theorem maxDegree_regularizeIter (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    (regularizeIter G i).maxDegree = G.maxDegree := by
  induction i with
  | zero => change @SimpleGraph.maxDegree V G _ (Classical.decRel _) = G.maxDegree; congr
  | succ i ih => rw [← ih]; exact maxDegree_regularizeStep (regularizeIter G i)

/-- `regularizeIter G i` has minimum degree `min (G.minDegree + i) G.maxDegree`. -/
theorem minDegree_regularizeIter (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    (regularizeIter G i).minDegree = min (G.minDegree + i) G.maxDegree := by
  induction i with
  | zero =>
    rw [add_zero, min_eq_left (minDegree_le_maxDegree G)]
    change @SimpleGraph.minDegree V G _ (Classical.decRel _) = G.minDegree; congr
  | succ i ih =>
    have hstep := minDegree_regularizeStep (regularizeIter G i)
    rw [ih, maxDegree_regularizeIter] at hstep; exact hstep.trans (by omega)

/-- `regularization G` has the same maximum degree as `G`. -/
theorem maxDegree_regularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularization G).maxDegree = G.maxDegree :=
  maxDegree_regularizeIter G (G.maxDegree - G.minDegree)

/-- `regularization G` has minimum degree equal to `G.maxDegree`. -/
theorem minDegree_regularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularization G).minDegree = G.maxDegree := by
  have h := minDegree_regularizeIter G (G.maxDegree - G.minDegree)
  have := minDegree_le_maxDegree G; exact h.trans (by omega)

/-- Every finite simple graph's regularization `regularization G` is `G.maxDegree`-regular. -/
theorem isRegularOfDegree_regularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularization G).IsRegularOfDegree G.maxDegree := fun x ↦ by
  have : Nonempty (regularizationVerts G) := ⟨x⟩
  exact le_antisymm
    (((regularization G).degree_le_maxDegree x).trans (maxDegree_regularization G).le)
    ((minDegree_regularization G).symm.le.trans ((regularization G).minDegree_le_degree x))

/-- `regularizeStep` preserves `G ≠ ⊥`. -/
theorem regularizeStep_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    regularizeStep G ≠ ⊥ :=
  let ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hG
  ne_bot_iff_exists_adj.mpr ⟨.inl u, .inl v, huv⟩

/-- `regularizeIter` preserves `G ≠ ⊥` at every step `i`. -/
theorem regularizeIter_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) (i : ℕ) :
    regularizeIter G i ≠ ⊥ := Nat.rec hG (fun _ ih ↦ regularizeStep_ne_bot ih) i

/-- `regularization` preserves `G ≠ ⊥`. -/
theorem regularization_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    regularization G ≠ ⊥ := regularizeIter_ne_bot hG (G.maxDegree - G.minDegree)

private noncomputable def regularizeIterZeroIso (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {k : ℕ}, k = 0 → regularizeIter G k ≃g G | 0, rfl => SimpleGraph.Iso.refl

/-- If `G` is regular of degree `d`, then `regularization G` is isomorphic to `G`. -/
theorem regularization_iso_self_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) : Nonempty (regularization G ≃g G) :=
  ⟨regularizeIterZeroIso G <| by
    cases isEmpty_or_nonempty V with
    | inl => simp [SimpleGraph.maxDegree, SimpleGraph.minDegree]
    | inr _ => rw [hreg.maxDegree_eq, hreg.minDegree_eq, Nat.sub_self]⟩

/-- `G` fails to be `G.maxDegree`-regular if and only if `G.minDegree < G.maxDegree`. -/
theorem not_isRegularOfDegree_maxDegree_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    ¬ G.IsRegularOfDegree G.maxDegree ↔ G.minDegree < G.maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl => simp [IsRegularOfDegree, SimpleGraph.minDegree, SimpleGraph.maxDegree]
  | inr _ =>
    refine ⟨fun hnot ↦ ?_, fun hlt hreg ↦ ?_⟩
    · simp only [IsRegularOfDegree, not_forall] at hnot; obtain ⟨v, hv⟩ := hnot
      exact (G.minDegree_le_degree v).trans_lt (lt_of_le_of_ne (G.degree_le_maxDegree v) hv)
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; have := hreg v; omega

/-- Whenever `G` is not regular, its regularization `regularization G` has even order. -/
theorem even_card_regularization_of_not_isRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ¬ G.IsRegularOfDegree G.maxDegree) : Even (Fintype.card (regularizationVerts G)) := by
  have hlt := not_isRegularOfDegree_maxDegree_iff.mp h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : G.maxDegree - G.minDegree ≠ 0)
  rw [card_regularizationVerts, hm, pow_succ']; exact ⟨2 ^ m * Fintype.card V, by ring⟩

/-- Single-step regularization preserves connectivity whenever `G` is connected and not regular. -/
theorem connected_regularizeStep {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotreg : ¬ G.IsRegularOfDegree G.maxDegree) :
    (regularizeStep G).Connected := by
  simp only [IsRegularOfDegree, not_forall] at hnotreg; obtain ⟨w, hw_deg⟩ := hnotreg
  let inlHom : G →g regularizeStep G := ⟨Sum.inl, fun h ↦ h⟩
  let inrHom : G →g regularizeStep G := ⟨Sum.inr, fun h ↦ h⟩
  have hb : (regularizeStep G).Reachable (.inl w) (.inr w) :=
    Adj.reachable (regularizeStep_adj_inl_inr.mpr ⟨rfl, mem_core.not.mpr hw_deg⟩)
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl hconn.nonempty.some⟩ }
  cases x <;> cases y
  · exact (hconn.preconnected _ _).map inlHom
  · exact ((hconn.preconnected _ w).map inlHom).trans
      (hb.trans ((hconn.preconnected w _).map inrHom))
  · exact (((hconn.preconnected _ w).map inlHom).trans
      (hb.trans ((hconn.preconnected w _).map inrHom))).symm
  · exact (hconn.preconnected _ _).map inrHom

/-- Iterated regularization preserves connectivity for all `i ≤ G.maxDegree - G.minDegree`. -/
theorem connected_regularizeIter {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {i : ℕ} (hi : i ≤ G.maxDegree - G.minDegree) :
    (regularizeIter G i).Connected := by
  induction i with
  | zero => exact hconn
  | succ i ih =>
    refine connected_regularizeStep (ih (by omega)) ?_
    rw [not_isRegularOfDegree_maxDegree_iff, minDegree_regularizeIter, maxDegree_regularizeIter]
    omega

/-- Regularization preserves connectivity for every finite connected simple graph `G`. -/
theorem connected_regularization {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) : (regularization G).Connected :=
  connected_regularizeIter hconn le_rfl

/-! ### 3. Lemma 3.1 and Theorem 3.2: Regularization Ratio and Reduction to Regular Graphs -/

private lemma edgeStability_eq_zero_of_eq_bot {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH : H = ⊥) : edgeStability H = 0 := by
  subst hH; convert edgeStability_bot (V := W)

/-- Every single regularization step at least doubles the Δ-edge stability number. -/
theorem two_mul_edgeStability_le_edgeStability_regularizeStep (G : SimpleGraph V)
    [DecidableRel G.Adj] : 2 * edgeStability G ≤ edgeStability (regularizeStep G) := by
  classical
  by_cases hG : G = ⊥
  · rw [edgeStability_eq_zero_of_eq_bot hG]; omega
  · have hG1 : regularizeStep G ≠ ⊥ := regularizeStep_ne_bot hG
    obtain ⟨M, hM, hMcard⟩ := exists_isMitigatingSet_card_eq_edgeStability hG1
    let inlEmb : Sym2 V ↪ Sym2 (V ⊕ V) := (Function.Embedding.inl : V ↪ V ⊕ V).sym2Map
    let inrEmb : Sym2 V ↪ Sym2 (V ⊕ V) := (Function.Embedding.inr : V ↪ V ⊕ V).sym2Map
    let M₁ : Finset (Sym2 V) := Finset.univ.filter fun e ↦ inlEmb e ∈ M
    let M₂ : Finset (Sym2 V) := Finset.univ.filter fun e ↦ inrEmb e ∈ M
    have hdisj : Disjoint (M₁.map inlEmb) (M₂.map inrEmb) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h₂
        induction e₁ using Sym2.ind with | _ a b =>
        have hinl : (.inl a : V ⊕ V) ∈ inlEmb s(a, b) := by simp [inlEmb]
        rw [← heq] at hinl; simp [inrEmb] at hinl
    have hsum_le : M₁.card + M₂.card ≤ edgeStability (regularizeStep G) := by
      rw [← hMcard, ← Finset.card_map inlEmb, ← Finset.card_map inrEmb,
        ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset
        (fun _ hx ↦ let ⟨_, he, heq⟩ := Finset.mem_map.mp hx; heq ▸ (Finset.mem_filter.mp he).2)
        (fun _ hx ↦ let ⟨_, he, heq⟩ := Finset.mem_map.mp hx; heq ▸ (Finset.mem_filter.mp he).2))
    have hpull : ∀ (f : V ↪ V ⊕ V) (hadj : ∀ a b, (regularizeStep G).Adj (f a) (f b) → G.Adj a b)
        (hcore : ∀ v ∈ core G, f v ∈ core (regularizeStep G) ∧
          ∀ y, (regularizeStep G).Adj (f v) y → ∃ w, f w = y),
        IsMitigatingSet G ((Finset.univ.filter fun e ↦ f.sym2Map e ∈ M : Finset _) : Set _) :=
      fun f hadj hcore ↦ by
        have hsub : ((Finset.univ.filter fun e ↦ f.sym2Map e ∈ M : Finset _) : Set _) ⊆
            G.edgeSet := fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b => exact hadj a b (hM.subset_edgeSet (Finset.mem_filter.mp he).2)
        refine (isMitigatingSet_iff_exists_incidence hG hsub).mpr fun v hv ↦ ?_
        obtain ⟨hvf, honly⟩ := hcore v hv
        obtain ⟨e', he'M, hve'⟩ :=
          (isMitigatingSet_iff_exists_incidence hG1 hM.subset_edgeSet).mp hM (f v) hvf
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve'
        obtain ⟨w, rfl⟩ := honly y (hM.subset_edgeSet he'M)
        exact ⟨s(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'M⟩, Sym2.mem_mk_left v w⟩
    have hM₁ : IsMitigatingSet G (M₁ : Set (Sym2 V)) := hpull Function.Embedding.inl (fun _ _ h ↦ h)
      fun v hv ↦ ⟨by simp [mem_core, degree_regularizeStep_inl, maxDegree_regularizeStep,
        mem_core.mp hv], fun y hy ↦ by cases y with
          | inl w => exact ⟨w, rfl⟩
          | inr _ => exact False.elim ((regularizeStep_adj_inl_inr.mp hy).2 hv)⟩
    have hM₂ : IsMitigatingSet G (M₂ : Set (Sym2 V)) := hpull Function.Embedding.inr (fun _ _ h ↦ h)
      fun v hv ↦ ⟨by simp [mem_core, degree_regularizeStep_inr, maxDegree_regularizeStep,
        mem_core.mp hv], fun y hy ↦ by cases y with
          | inl _ => exact False.elim ((regularizeStep_adj_inr_inl.mp hy).2 hv)
          | inr w => exact ⟨w, rfl⟩⟩
    have := edgeStability_le_card_of_isMitigatingSet hM₁
    have := edgeStability_le_card_of_isMitigatingSet hM₂; omega

/-- Iterating `regularizeStep` `i` times multiplies `edgeStability` by at least `2 ^ i`. -/
theorem pow_mul_edgeStability_le_edgeStability_regularizeIter (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : ℕ) :
    2 ^ i * edgeStability G ≤ edgeStability (regularizeIter G i) := by
  induction i with
  | zero =>
    rw [pow_zero, one_mul]; exact (show edgeStability (regularizeIter G 0) = edgeStability G from by
      change @edgeStability V _ G (Classical.decRel _) = edgeStability G; congr).ge
  | succ i ih =>
    have := two_mul_edgeStability_le_edgeStability_regularizeStep (regularizeIter G i)
    rw [pow_succ', mul_assoc]; change _ ≤ edgeStability (regularizeStep _); omega

/-- Cross-multiplied regularization inequality at step `i`. -/
theorem card_regularizeIter_mul_edgeStability_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) : Fintype.card (regularizeVerts V i) * edgeStability G ≤
      Fintype.card V * edgeStability (regularizeIter G i) := by
  have := pow_mul_edgeStability_le_edgeStability_regularizeIter G i
  rw [card_regularizeVerts]; nlinarith

/-- Cross-multiplied regularization inequality: `|V(R(G))| * es_Δ(G) ≤ |V(G)| * es_Δ(R(G))`. -/
theorem card_regularization_mul_edgeStability_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (regularizationVerts G) * edgeStability G ≤
      Fintype.card V * edgeStability (regularization G) :=
  card_regularizeIter_mul_edgeStability_le G (G.maxDegree - G.minDegree)

/-- Ratio inequality `|V(G^{(i)})| / es_Δ(G^{(i)}) ≤ |V(G)| / es_Δ(G)` for `G ≠ ⊥`. -/
theorem card_div_edgeStability_regularizeIter_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (i : ℕ) :
    (Fintype.card (regularizeVerts V i) : ℝ) / (edgeStability (regularizeIter G i) : ℝ) ≤
      (Fintype.card V : ℝ) / (edgeStability G : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (edgeStability_pos (regularizeIter_ne_bot hG i)))
    (Nat.cast_pos.mpr (edgeStability_pos hG))]
  exact_mod_cast card_regularizeIter_mul_edgeStability_le G i

/-- **Regularization ratio inequality**: for every finite simple graph `G ≠ ⊥`,
`|V(R(G))| / es_Δ(R(G)) ≤ |V(G)| / es_Δ(G)`. -/
theorem card_div_edgeStability_regularization_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    (Fintype.card (regularizationVerts G) : ℝ) / (edgeStability (regularization G) : ℝ) ≤
      (Fintype.card V : ℝ) / (edgeStability G : ℝ) :=
  card_div_edgeStability_regularizeIter_le hG (G.maxDegree - G.minDegree)

/-- Pointwise linear-bound transfer from `regularization G` to `G`. -/
theorem edgeStability_le_of_regularization_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hG : G ≠ ⊥)
    (hR : (edgeStability (regularization G) : ℝ) ≤ c * Fintype.card (regularizationVerts G)) :
    (edgeStability G : ℝ) ≤ c * Fintype.card V := by
  obtain ⟨u, _, _⟩ := ne_bot_iff_exists_adj.mp hG
  have : Nonempty V := ⟨u⟩
  have hcardV : 0 < Fintype.card V := Fintype.card_pos
  have hcardR : (0 : ℝ) < Fintype.card (regularizationVerts G) := by
    rw [card_regularizationVerts]; positivity
  have hmul : (Fintype.card (regularizationVerts G) : ℝ) * (edgeStability G : ℝ) ≤
      (Fintype.card V : ℝ) * (edgeStability (regularization G) : ℝ) := by
    exact_mod_cast card_regularization_mul_edgeStability_le G
  exact le_of_mul_le_mul_left (by nlinarith) hcardR

/-- **Reduction of linear Δ-edge stability bounds to regular graphs** (`G ≠ ⊥` form for arbitrary
`c : ℝ`): if `es_Δ(H) ≤ c * |V(H)|` holds for every finite `Δ`-regular graph `H ≠ ⊥`, then
`es_Δ(G) ≤ c * |V(G)|` holds for every `G ≠ ⊥` with `G.maxDegree = Δ`. -/
theorem edgeStability_le_of_forall_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {c : ℝ} (hG : G ≠ ⊥) (hΔ : G.maxDegree = Δ)
    (hreg : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H ≠ ⊥ → H.IsRegularOfDegree Δ → (edgeStability H : ℝ) ≤ c * Fintype.card W) :
    (edgeStability G : ℝ) ≤ c * Fintype.card V :=
  edgeStability_le_of_regularization_le hG
    (hreg (regularization G) (regularization_ne_bot hG) (hΔ ▸ isRegularOfDegree_regularization G))

/-- **Reduction of linear Δ-edge stability bounds to regular graphs**: for any `c ≥ 0` (in
particular `0 < c < 1`), if `es_Δ(H) ≤ c * |V(H)|` holds for every finite `Δ`-regular graph
`H ≠ ⊥`, then `es_Δ(G) ≤ c * |V(G)|` holds for every finite simple graph `G` with
`G.maxDegree = Δ`. -/
theorem edgeStability_le_of_regular_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {c : ℝ} (hc : 0 ≤ c) (hΔ : G.maxDegree = Δ)
    (hreg : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H ≠ ⊥ → H.IsRegularOfDegree Δ → (edgeStability H : ℝ) ≤ c * Fintype.card W) :
    (edgeStability G : ℝ) ≤ c * Fintype.card V := by
  by_cases hG : G = ⊥
  · rw [edgeStability_eq_zero_of_eq_bot hG, Nat.cast_zero]; exact mul_nonneg hc (Nat.cast_nonneg _)
  · exact edgeStability_le_of_forall_regular hG hΔ hreg

/-! ### 4. Theorem 3.3: Odd-Girth Invariance and Odd-Girth Upper Bound -/

private abbrev regularizeProj : V ⊕ V → V | .inl u => u | .inr u => u
private abbrev regularizeSideBit : V ⊕ V → ℕ | .inl _ => 0 | .inr _ => 1

private def foldRegularizeWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V ⊕ V} : (regularizeStep G).Walk x y → G.Walk (regularizeProj x) (regularizeProj y)
  | .nil => .nil
  | @Walk.cons _ _ x z _ h rest => match x, z, h, rest with
    | .inl _, .inl _, h, rest => .cons (regularizeStep_adj_inl_inl.mp h) (foldRegularizeWalk rest)
    | .inr _, .inr _, h, rest => .cons (regularizeStep_adj_inr_inr.mp h) (foldRegularizeWalk rest)
    | .inl _, .inr _, h, rest =>
      (foldRegularizeWalk rest).copy (regularizeStep_adj_inl_inr.mp h).1.symm rfl
    | .inr _, .inl _, h, rest =>
      (foldRegularizeWalk rest).copy (regularizeStep_adj_inr_inl.mp h).1.symm rfl

private lemma length_foldRegularizeWalk_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V ⊕ V} (p : (regularizeStep G).Walk x y) :
    (foldRegularizeWalk p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | @cons x z y h rest ih => cases x <;> cases z <;> simp [foldRegularizeWalk] <;> omega

private lemma even_length_add_foldRegularizeWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V ⊕ V} (p : (regularizeStep G).Walk x y) :
    Even (p.length + (foldRegularizeWalk p).length +
      regularizeSideBit x + regularizeSideBit y) := by
  induction p with
  | nil => rename_i x; exact ⟨regularizeSideBit x, by simp [foldRegularizeWalk]⟩
  | @cons x z y h rest ih =>
    obtain ⟨m, hm⟩ := ih; cases x <;> cases z <;>
      simp only [regularizeSideBit, add_zero, Walk.length_cons, foldRegularizeWalk,
        Walk.length_copy] at hm ⊢ <;>
      [exact ⟨m + 1, by omega⟩; exact ⟨m, by omega⟩;
       exact ⟨m + 1, by omega⟩; exact ⟨m + 1, by omega⟩]

/-- Single-step regularization preserves the extended odd girth `eoddGirth`. -/
theorem eoddGirth_regularizeStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularizeStep G).eoddGirth = G.eoddGirth := by
  refine le_antisymm (IsContained.eoddGirth_le
    ⟨{ toHom := ⟨Sum.inl, fun h ↦ h⟩, injective' := Sum.inl_injective }⟩) ?_
  rw [le_eoddGirth]; intro x w _ ⟨r, hr⟩
  obtain ⟨m, hm⟩ := even_length_add_foldRegularizeWalk w
  exact ((foldRegularizeWalk w).eoddGirth_le_length_of_odd
    ⟨m - r - regularizeSideBit x - 1, by omega⟩).trans
    (ENat.natCast_le_natCast.mpr (length_foldRegularizeWalk_le w))

/-- Iterated regularization preserves `eoddGirth` at every step `i`. -/
theorem eoddGirth_regularizeIter (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    (regularizeIter G i).eoddGirth = G.eoddGirth :=
  Nat.rec rfl (fun j ih ↦ (eoddGirth_regularizeStep (regularizeIter G j)).trans ih) i

/-- Regularization preserves the extended odd girth `eoddGirth`. -/
theorem eoddGirth_regularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularization G).eoddGirth = G.eoddGirth :=
  eoddGirth_regularizeIter G (G.maxDegree - G.minDegree)

/-- Regularization preserves `oddGirth`. -/
theorem oddGirth_regularization (G : SimpleGraph V) [DecidableRel G.Adj] :
    (regularization G).oddGirth = G.oddGirth := by simp [oddGirth_def, eoddGirth_regularization]

private lemma exists_edgeCover_of_walk {W : Type*} {H : SimpleGraph W} :
    ∀ (n : ℕ) {a b : W} (q : H.Walk a b), q.length = n →
      ∃ S : Finset (Sym2 W), (S : Set (Sym2 W)) ⊆ H.edgeSet ∧
        (∀ x ∈ q.support, x = b ∨ ∃ e ∈ S, x ∈ e) ∧
        (1 ≤ q.length → ∃ e ∈ S, a ∈ e) ∧ S.card ≤ (q.length + 1) / 2 := by
  classical
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro a b q hlen; cases q with
  | nil => exact ⟨∅, by simp, fun x hx ↦ Or.inl (by simpa using hx), fun h ↦ by simp at h, by simp⟩
  | @cons _ u _ hau q' =>
    cases q' with
    | nil =>
      refine ⟨{s(a, b)}, fun e he ↦ (Finset.mem_singleton.mp he) ▸ hau, fun x hx ↦ ?_,
        fun _ ↦ ⟨s(a, b), Finset.mem_singleton_self _, Sym2.mem_mk_left a b⟩, by simp⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact hx.elim (fun h ↦ Or.inr ⟨s(a, b), Finset.mem_singleton_self _,
        h ▸ Sym2.mem_mk_left a b⟩) Or.inl
    | @cons _ w _ huw q'' =>
      obtain ⟨S', hS'_sub, hS'_cov, _, hS'_card⟩ := ih q''.length (by subst hlen; simp) q'' rfl
      refine ⟨insert s(a, u) S', fun e he ↦ (Finset.mem_insert.mp he).elim (· ▸ hau) (hS'_sub ·),
        fun x hx ↦ ?_, fun _ ↦ ⟨s(a, u), Finset.mem_insert_self _ _, Sym2.mem_mk_left a u⟩,
        by have := Finset.card_insert_le s(a, u) S'; simp only [Walk.length_cons]; omega⟩
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx''
      · exact Or.inr ⟨s(x, u), Finset.mem_insert_self _ _, Sym2.mem_mk_left x u⟩
      · exact Or.inr ⟨s(a, x), Finset.mem_insert_self _ _, Sym2.mem_mk_right a x⟩
      · exact (hS'_cov x hx'').imp id fun ⟨e, he, hxe⟩ ↦ ⟨e, Finset.mem_insert_of_mem he, hxe⟩

private lemma exists_edgeCover_of_isCycle {W : Type*} {H : SimpleGraph W}
    {v : W} {c : H.Walk v v} (hc : c.IsCycle) :
    ∃ S : Finset (Sym2 W), (S : Set (Sym2 W)) ⊆ H.edgeSet ∧
      (∀ x ∈ c.support, ∃ e ∈ S, x ∈ e) ∧ S.card ≤ (c.length + 1) / 2 := by
  obtain ⟨S, hsub, hcov, hv, hcard⟩ := exists_edgeCover_of_walk c.length c rfl
  exact ⟨S, hsub, fun x hx ↦ (hcov x hx).elim
    (fun hxv ↦ hxv ▸ hv (by have := hc.three_le_length; omega)) id, hcard⟩

private lemma mul_edgeStability_le_of_isRegularOfDegree_of_le_eoddGirth {W : Type u}
    [Fintype W] {R : SimpleGraph W} [DecidableRel R.Adj] {d k : ℕ}
    (hreg : R.IsRegularOfDegree d) (hd : 1 ≤ d) (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ R.eoddGirth) :
    (2 * k + 1) * edgeStability R ≤ (k + 1) * Fintype.card W := by
  classical
  cases isEmpty_or_nonempty W with
  | inl hE => rw [edgeStability_eq_zero_of_eq_bot (by ext x; exact IsEmpty.elim hE x)]; omega
  | inr _ =>
    have hR_ne : R ≠ ⊥ := fun hbot ↦ by
      have h0 : R.maxDegree = 0 := maxDegree_eq_zero_iff.mpr hbot
      rw [hreg.maxDegree_eq] at h0; omega
    obtain ⟨F, _, hF_verts, _, hF_comp⟩ := hreg.exists_one_two_factor hd
    let VOf : F.coe.ConnectedComponent → Finset W := fun K ↦ (Subtype.val '' K.supp).toFinset
    have hcomp_cover : ∀ K : F.coe.ConnectedComponent, ∃ SK : Finset (Sym2 W),
        (SK : Set (Sym2 W)) ⊆ R.edgeSet ∧ (∀ w ∈ VOf K, ∃ e ∈ SK, w ∈ e) ∧
          (2 * k + 1) * SK.card ≤ (k + 1) * (VOf K).card := fun K ↦ by
      have hVcard : (VOf K).card = K.supp.ncard := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset,
          Set.ncard_image_of_injective _ Subtype.val_injective]
      rcases hF_comp K with ⟨hcard2, _⟩ | ⟨_, _, v, c, hc, hlen, hsupp, _⟩
      · obtain ⟨x, y, hxy, hsupp2⟩ := Set.ncard_eq_two.mp hcard2
        have hxK : x ∈ K.supp := hsupp2 ▸ Set.mem_insert x {y}
        have hyK : y ∈ K.supp := hsupp2 ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
        obtain ⟨p⟩ : F.coe.Reachable x y := ConnectedComponent.eq.mp <|
          ((ConnectedComponent.mem_supp_iff K x).mp hxK).trans
            ((ConnectedComponent.mem_supp_iff K y).mp hyK).symm
        have hadjF : F.coe.Adj x y := by
          cases p with
          | nil => exact False.elim (hxy rfl)
          | @cons _ z _ hxz _ =>
            have hzK : z ∈ K.supp := K.mem_supp_of_adj_mem_supp hxK hxz; rw [hsupp2] at hzK
            exact hzK.elim (fun h ↦ False.elim (F.coe.ne_of_adj hxz h.symm))
              fun hz_eq ↦ (Set.mem_singleton_iff.mp hz_eq) ▸ hxz
        refine ⟨{s(x.1, y.1)}, fun e he ↦ (Finset.mem_singleton.mp he) ▸ F.adj_sub hadjF,
          fun w hw ↦ ?_, by rw [hVcard, hcard2, Finset.card_singleton]; omega⟩
        have hw' : w ∈ Subtype.val '' K.supp := Set.mem_toFinset.mp hw; rw [hsupp2] at hw'
        rcases hw' with ⟨z, rfl | hz, rfl⟩
        · exact ⟨s(z.1, y.1), Finset.mem_singleton_self _, Sym2.mem_mk_left z.1 y.1⟩
        · rw [Set.mem_singleton_iff.mp hz]
          exact ⟨s(x.1, y.1), Finset.mem_singleton_self _, Sym2.mem_mk_right x.1 y.1⟩
      · obtain ⟨SK, hSK_sub, hSK_cov, hSK_card⟩ := exists_edgeCover_of_isCycle hc
        refine ⟨SK, hSK_sub, fun w hw ↦ hSK_cov w
          (show w ∈ {x | x ∈ c.support} from hsupp.symm ▸ Set.mem_toFinset.mp hw), ?_⟩
        rw [hVcard, ← hlen]
        by_cases heven : Even c.length
        · obtain ⟨r, hr⟩ := heven; rw [hr]
          have : SK.card ≤ r := by omega
          nlinarith
        · have hodd : Odd c.length := Nat.not_even_iff_odd.mp heven
          have hge : 2 * k + 1 ≤ c.length :=
            ENat.natCast_le_natCast.mp (hog.trans (hc.eoddGirth_le_length hodd))
          obtain ⟨r, hr⟩ := hodd; rw [hr] at hSK_card hge ⊢
          have : SK.card ≤ r + 1 := by omega
          nlinarith
    choose SOf hSOf_sub hSOf_cov hSOf_card using hcomp_cover
    let S : Finset (Sym2 W) := Finset.univ.biUnion SOf
    have hS_sub : (S : Set (Sym2 W)) ⊆ R.edgeSet := fun e he ↦
      let ⟨K, _, heK⟩ := Finset.mem_biUnion.mp he; hSOf_sub K heK
    have hS_mit : IsMitigatingSet R (S : Set (Sym2 W)) :=
      (isMitigatingSet_iff_exists_incidence hR_ne hS_sub).mpr fun w _ ↦ by
        let wF : F.verts := ⟨w, hF_verts.symm ▸ Set.mem_univ w⟩
        obtain ⟨e, heK, hwe⟩ := hSOf_cov (F.coe.connectedComponentMk wF) w
          (Set.mem_toFinset.mpr ⟨wF, ConnectedComponent.connectedComponentMk_mem, rfl⟩)
        exact ⟨e, Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, heK⟩, hwe⟩
    let allComps : Finset F.coe.ConnectedComponent := Finset.univ
    have hV_disj : (allComps : Set F.coe.ConnectedComponent).PairwiseDisjoint VOf :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw1 hw2 ↦ by
        obtain ⟨x₁, hx₁, rfl⟩ := Set.mem_toFinset.mp hw1
        obtain ⟨x₂, hx₂, heq⟩ := Set.mem_toFinset.mp hw2
        exact hne (ConnectedComponent.eq_of_common_vertex hx₁ (Subtype.ext heq ▸ hx₂))
    have hV_union : allComps.biUnion VOf = Finset.univ := Finset.ext fun w ↦ by
      simp only [allComps, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      let wF : F.verts := ⟨w, hF_verts.symm ▸ Set.mem_univ w⟩
      exact ⟨_, Set.mem_toFinset.mpr ⟨wF, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
    have hsum_verts : ∑ K : F.coe.ConnectedComponent, (VOf K).card = Fintype.card W := by
      change ∑ K ∈ allComps, (VOf K).card = Fintype.card W
      rw [← Finset.card_biUnion hV_disj, hV_union, Finset.card_univ]
    have h1 := edgeStability_le_card_of_isMitigatingSet hS_mit
    have h2 : S.card ≤ ∑ K : F.coe.ConnectedComponent, (SOf K).card := Finset.card_biUnion_le
    calc (2 * k + 1) * edgeStability R
        ≤ (2 * k + 1) * ∑ K, (SOf K).card := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = ∑ K, (2 * k + 1) * (SOf K).card := Finset.mul_sum _ _ _
      _ ≤ ∑ K, (k + 1) * (VOf K).card := Finset.sum_le_sum fun K _ ↦ hSOf_card K
      _ = (k + 1) * Fintype.card W := by rw [← Finset.mul_sum, hsum_verts]

/-- Cross-multiplied extended-odd-girth upper bound: if `2 * k + 1 ≤ G.eoddGirth`, then
`(2 * k + 1) * edgeStability G ≤ (k + 1) * Fintype.card V`. -/
theorem mul_edgeStability_le_of_le_eoddGirth {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth) :
    (2 * k + 1) * edgeStability G ≤ (k + 1) * Fintype.card V := by
  by_cases hG : G = ⊥
  · rw [edgeStability_eq_zero_of_eq_bot hG]; omega
  · obtain ⟨u, _, _⟩ := ne_bot_iff_exists_adj.mp hG
    have : Nonempty V := ⟨u⟩
    have hd : 1 ≤ G.maxDegree := Nat.pos_of_ne_zero (maxDegree_eq_zero_iff.not.mpr hG)
    have hR := mul_edgeStability_le_of_isRegularOfDegree_of_le_eoddGirth
      (isRegularOfDegree_regularization G) hd (by rwa [eoddGirth_regularization])
    have hlem := card_regularization_mul_edgeStability_le G
    have hW_pos : 0 < Fintype.card (regularizationVerts G) := by
      rw [card_regularizationVerts]; exact Nat.mul_pos (pow_pos (by decide) _) Fintype.card_pos
    exact Nat.le_of_mul_le_mul_left (by nlinarith) hW_pos

/-- Extended-odd-girth upper bound: if `2 * k + 1 ≤ G.eoddGirth`, then
`es_Δ(G) ≤ ((k + 1) / (2 * k + 1)) * |V(G)|`. -/
theorem edgeStability_le_of_le_eoddGirth {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth) :
    (edgeStability G : ℝ) ≤ ((k + 1 : ℝ) / (2 * k + 1)) * Fintype.card V := by
  have hmul : (2 * k + 1 : ℝ) * (edgeStability G : ℝ) ≤ (k + 1 : ℝ) * Fintype.card V := by
    exact_mod_cast mul_edgeStability_le_of_le_eoddGirth hog
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- Cross-multiplied odd-girth upper bound: if `G.oddGirth = 2 * k + 1`, then
`(2 * k + 1) * edgeStability G ≤ (k + 1) * Fintype.card V`. -/
theorem mul_edgeStability_le_of_oddGirth_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hog : G.oddGirth = 2 * k + 1) :
    (2 * k + 1) * edgeStability G ≤ (k + 1) * Fintype.card V :=
  mul_edgeStability_le_of_le_eoddGirth (hog ▸ natCast_oddGirth_le_eoddGirth)

/-- **Odd-girth upper bound on Δ-edge stability**: for every finite simple graph `G` with
`G.oddGirth = 2 * k + 1` (which automatically forces `1 ≤ k` and `G ≠ ⊥`),
`es_Δ(G) ≤ ((k + 1) / (2 * k + 1)) * |V(G)|`. -/
theorem edgeStability_le_of_oddGirth_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hog : G.oddGirth = 2 * k + 1) :
    (edgeStability G : ℝ) ≤ ((k + 1 : ℝ) / (2 * k + 1)) * Fintype.card V :=
  edgeStability_le_of_le_eoddGirth (hog ▸ natCast_oddGirth_le_eoddGirth)

/-! ### 5. Concrete Nontrivial Witnesses -/

private lemma card_core_le_two_mul_edgeStability {W : Type u} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (core G).card ≤ 2 * edgeStability G := by
  classical
  have h1 := edgeStability_add_half_maxMatchedOn_core hG
  have h2 : (G.induce (core G : Set W)).maxMatchedOn Finset.univ ≤ (core G).card := by
    simpa [Finset.card_univ, Fintype.card_coe] using
      (G.induce (core G : Set W)).maxMatchedOn_le_card Finset.univ
  omega

/-- Sharpness of the odd-girth bound at `k = 1` (`oddGirth = 3`) on the triangle `K_3`. -/
theorem edgeStability_top_fin_three_eq_oddGirth_bound :
    (⊤ : SimpleGraph (Fin 3)).oddGirth = 2 * 1 + 1 ∧
      (edgeStability (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((1 + 1 : ℝ) / (2 * 1 + 1)) * Fintype.card (Fin 3) :=
  ⟨oddGirth_top_fin_three, by rw [edgeStability_top_fin_three, Fintype.card_fin]; norm_num⟩

/-- The `5`-cycle `C_5` (`cycleGraph 5`) has Δ-edge stability number `3`. -/
theorem edgeStability_cycleGraph_five : edgeStability (cycleGraph 5) = 3 := by
  have hne : cycleGraph 5 ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  refine le_antisymm (by
    have hmul := mul_edgeStability_le_of_oddGirth_eq (k := 2) oddGirth_cycleGraph_five
    rw [Fintype.card_fin] at hmul; omega) ?_
  have hcore := card_core_le_two_mul_edgeStability hne
  rw [core_eq_univ_of_isRegularOfDegree hreg, Finset.card_univ, Fintype.card_fin] at hcore; omega

/-- Sharpness of the odd-girth bound at `k = 2` (`oddGirth = 5`) on the triangle-free `5`-cycle
`C_5`. -/
theorem edgeStability_cycleGraph_five_eq_oddGirth_bound :
    (cycleGraph 5).oddGirth = 2 * 2 + 1 ∧
      (edgeStability (cycleGraph 5) : ℝ) =
        ((2 + 1 : ℝ) / (2 * 2 + 1)) * Fintype.card (Fin 5) :=
  ⟨oddGirth_cycleGraph_five, by rw [edgeStability_cycleGraph_five, Fintype.card_fin]; norm_num⟩

/-- On the non-regular `3`-vertex path `pathGraph 3` (`Δ = 2`, `δ = 1`), `regularization`
produces a connected `2`-regular graph of even order `6` with `edgeStability = 3`, witnessing a
strict ratio inequality `6 / 3 < 3 / 1`. -/
theorem regularization_pathGraph_three_witness :
    ¬ (pathGraph 3).IsRegularOfDegree (pathGraph 3).maxDegree ∧
      Fintype.card (regularizationVerts (pathGraph 3)) = 6 ∧
      (regularization (pathGraph 3)).IsRegularOfDegree 2 ∧
      (regularization (pathGraph 3)).Connected ∧
      edgeStability (pathGraph 3) = 1 ∧
      edgeStability (regularization (pathGraph 3)) = 3 ∧
      (Fintype.card (regularizationVerts (pathGraph 3)) : ℝ) /
          (edgeStability (regularization (pathGraph 3)) : ℝ) <
        (Fintype.card (Fin 3) : ℝ) / (edgeStability (pathGraph 3) : ℝ) := by
  have hne : pathGraph 3 ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hmax : (pathGraph 3).maxDegree = 2 := by decide
  have hmin : (pathGraph 3).minDegree = 1 := by decide
  have hnotreg : ¬ (pathGraph 3).IsRegularOfDegree (pathGraph 3).maxDegree := by
    rw [not_isRegularOfDegree_maxDegree_iff, hmin, hmax]; decide
  have hcard : Fintype.card (regularizationVerts (pathGraph 3)) = 6 := by
    rw [card_regularizationVerts, hmax, hmin, Fintype.card_fin]; decide
  have hreg : (regularization (pathGraph 3)).IsRegularOfDegree 2 :=
    hmax ▸ isRegularOfDegree_regularization (pathGraph 3)
  have h0 : ∀ v : Fin 3, (pathGraph 3).Reachable 0 v := fun v ↦ by
    fin_cases v; · exact .rfl
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
  have hconnP : (pathGraph 3).Connected :=
    { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨0⟩ }
  have hesP : edgeStability (pathGraph 3) = 1 := le_antisymm (by
    let S : Finset (Sym2 (Fin 3)) := {s(0, 1)}
    have hsub : (S : Set (Sym2 (Fin 3))) ⊆ (pathGraph 3).edgeSet := fun e he ↦ by
      rw [Finset.mem_coe, Finset.mem_singleton] at he; subst he; decide
    have hmit : IsMitigatingSet (pathGraph 3) (S : Set (Sym2 (Fin 3))) :=
      (isMitigatingSet_iff_exists_incidence hne hsub).mpr fun v hv ↦ by
        rw [mem_core, hmax] at hv; have hv1 : v = 1 := by fin_cases v <;> revert hv <;> decide
        exact hv1 ▸ ⟨s(0, 1), Finset.mem_singleton_self _, Sym2.mem_mk_right 0 1⟩
    exact (edgeStability_le_card_of_isMitigatingSet hmit).trans_eq rfl) (edgeStability_pos hne)
  have hesR : edgeStability (regularization (pathGraph 3)) = 3 := le_antisymm (by
    have hbip : (regularization (pathGraph 3)).eoddGirth = ⊤ := by
      rw [eoddGirth_regularization, eoddGirth_eq_top]; exact IsBipartite.pathGraph 3
    have hmul := mul_edgeStability_le_of_le_eoddGirth
      (G := regularization (pathGraph 3)) (k := 3) (hbip ▸ le_top)
    rw [hcard] at hmul; omega) (by
    have hcore := card_core_le_two_mul_edgeStability (regularization_ne_bot hne)
    rw [core_eq_univ_of_isRegularOfDegree hreg, Finset.card_univ, hcard] at hcore; omega)
  exact ⟨hnotreg, hcard, hreg, connected_regularization hconnP, hesP, hesR,
    by rw [hcard, hesR, Fintype.card_fin, hesP]; norm_num⟩

end Papers.arxiv_2403_05254
