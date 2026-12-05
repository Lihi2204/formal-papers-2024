module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diogo Kendy Matsumoto,
"Travel groupoids on complete multipartite graphs", arXiv:2412.05510v1,
https://arxiv.org/abs/2412.05510v1 (published in Bull. Iran. Math. Soc. 51 (2025)).
Original paper copyright (c) 2024 Diogo Kendy Matsumoto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.TravelGroupoid.Basic
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Travel Groupoids on Complete Multipartite Graphs

This module formalizes Section 3 of Diogo Kendy Matsumoto, *"Travel groupoids on complete
multipartite graphs"* (`arXiv:2412.05510v1`), characterizing travel groupoids whose associated
simple graph is complete multipartite and establishing their two-step convergence, non-confusing,
diameter, semi-smoothness, and smoothness properties:

1. **Edge characterization and existence**:
   `SimpleGraph.isCompleteMultipartite_iff_forall_adj_or_adj` characterizes complete multipartite
   graphs by `G.Adj v w → G.Adj v u ∨ G.Adj w u` on pairwise distinct vertices, and
   `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff` shows existence of a travel
   groupoid unless `G = ⊥` on a nontrivial vertex set.
2. **Condition `(tcm)`**: `IsTcm` and `SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm`
   characterize travel groupoids on complete multipartite graphs algebraically.
3. **Counterexample and sharp repaired characterization**: `FinThreeTcmMagma` disproves the
   implication from bare idempotence under `(t1)` and `(tcm)` to `(t2)` and `travelIter u v 2 = v`
   (with non-vacuous `(tcm)` and associated graph $K_{1,2}$), while `tfae_travel_of_tcm` and
   `isTravelGroupoid_and_isCompleteMultipartite_travelGraph_iff` establish the sharp equivalence
   using left-fixation rigidity `∀ u v, u * v = u ↔ u = v`.
4. **Two-step stabilization, diameter `≤ 2`, and paw-graph non-converse**:
   `SimpleGraph.ediam_travelGraph_le_two_of_forall_travelIter_two`,
   `IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite`,
   `IsTravelGroupoid.isNonConfusing_of_isCompleteMultipartite`, their `TravelGroupoidOn` versions,
   and `SimpleGraph.pawTravelGroupoid` on `SimpleGraph.pawGraph` ($\mathrm{diam} = 2$).
5. **Semi-smoothness, smoothness under part size `≤ 2`, and the $K_{2,3}$ example**:
   `IsTravelGroupoid.isSemiSmooth_of_isCompleteMultipartite`,
   `IsTravelGroupoid.isSmooth_of_compl_cliqueFree_three`,
   `SimpleGraph.TravelGroupoidOn.isSmooth_completeMultipartiteGraphFin_of_le_two`, and the
   non-smooth semi-smooth witness `SimpleGraph.k23NonSmoothTravelGroupoid` on $K_{2,3}$.

## Main declarations

- `SimpleGraph.isCompleteMultipartite_iff_forall_adj_or_adj`,
  `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff`,
  `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_not_bot_and_one_lt_card`,
  `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_ne_bot_or_card_eq_one`.
- `IsTcm`, `SimpleGraph.TravelGroupoidOn.IsTcm`,
  `SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm`,
  `SimpleGraph.TravelGroupoidOn.isCompleteMultipartite_iff_isTcm`.
- `finThreeTcmOp`, `FinThreeTcmMagma`, `FinThreeTcmMagma.isTcm`,
  `FinThreeTcmMagma.not_isTravelGroupoid`, `tfae_travel_of_tcm`,
  `isTravelGroupoid_and_isCompleteMultipartite_travelGraph_iff`.
- `SimpleGraph.ediam_travelGraph_le_two_of_forall_travelIter_two`,
  `SimpleGraph.diam_travelGraph_le_two_of_forall_travelIter_two`,
  `IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite`,
  `IsTravelGroupoid.isNonConfusing_of_isCompleteMultipartite`,
  `SimpleGraph.TravelGroupoidOn.iter_two_of_isCompleteMultipartite`,
  `SimpleGraph.TravelGroupoidOn.isNonConfusing_of_isCompleteMultipartite`.
- `SimpleGraph.pawTravelGroupoid`, `SimpleGraph.diam_pawGraph`,
  `SimpleGraph.pawTravelGroupoid_iter_zero_three_two`.
- `IsTravelGroupoid.isSemiSmooth_of_isCompleteMultipartite`,
  `SimpleGraph.TravelGroupoidOn.isSemiSmooth_of_isCompleteMultipartite`,
  `IsTravelGroupoid.isSmooth_of_compl_cliqueFree_three`,
  `SimpleGraph.TravelGroupoidOn.isSmooth_of_compl_cliqueFree_three`,
  `SimpleGraph.TravelGroupoidOn.isSmooth_completeMultipartiteGraphFin_of_le_two`,
  `SimpleGraph.k23NonSmoothTravelGroupoid`,
  `SimpleGraph.not_isSmooth_k23NonSmoothTravelGroupoid`.

## Source correspondence

Corresponds to Section 3 (lines 348–585) of `main.tex`
(`arXiv:2412.05510v1`):
- Lemma 3.1 (edge condition for complete multipartite graphs, lines 351–382):
  `SimpleGraph.isCompleteMultipartite_iff_forall_adj_or_adj`; existence remark (lines 387–392):
  `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff`,
  `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_not_bot_and_one_lt_card`,
  `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_ne_bot_or_card_eq_one`.
- Theorem 3.2 (characterization via condition `(tcm)`, lines 394–411): `IsTcm`,
  `SimpleGraph.TravelGroupoidOn.IsTcm`,
  `SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm`,
  `SimpleGraph.TravelGroupoidOn.isCompleteMultipartite_iff_isTcm`.
- Lemma 3.3 (equivalent conditions under `(t1)` and `(tcm)`), Definition 3.4, and Theorem 3.5
  (idempotent groupoids, lines 421–480): `FinThreeTcmMagma`,
  `exists_mul_fin2_idempotent_t1_tcm_not_isTravelGroupoid`, `tfae_travel_of_tcm`,
  `forall_eq_of_mul_mul_right_iff_forall_mul_eq_left_iff`,
  `forall_mul_eq_left_iff_iff_forall_travelIter_two`,
  `isTravelGroupoid_and_isCompleteMultipartite_travelGraph_iff`.
- Diameter bound, Corollary 3.6 (two-step stabilization and non-confusing property, lines 487–496),
  and the diameter-`2` non-converse remark (paw graph, lines 502–525):
  `SimpleGraph.ediam_travelGraph_le_two_of_forall_travelIter_two`,
  `SimpleGraph.connected_travelGraph_of_forall_travelIter_two`,
  `SimpleGraph.diam_travelGraph_le_two_of_forall_travelIter_two`,
  `IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite`,
  `IsTravelGroupoid.isNonConfusing_of_isCompleteMultipartite`,
  `SimpleGraph.TravelGroupoidOn.iter_two_of_isCompleteMultipartite`,
  `SimpleGraph.TravelGroupoidOn.isNonConfusing_of_isCompleteMultipartite`,
  `SimpleGraph.pawTravelGroupoid`, `SimpleGraph.connected_pawGraph`, `SimpleGraph.ediam_pawGraph`,
  `SimpleGraph.diam_pawGraph`, `SimpleGraph.pawTravelGroupoid_iter_zero_three_two`.
- Theorem 3.7 (semi-smoothness, lines 530–535), Theorem 3.8 (smoothness under part size at most
  `2`, lines 539–555), and Example 1 (the $K_{2,3}$ non-smooth travel groupoid, lines 559–584):
  `IsTravelGroupoid.isSemiSmooth_of_isCompleteMultipartite`,
  `SimpleGraph.TravelGroupoidOn.isSemiSmooth_of_isCompleteMultipartite`,
  `IsTravelGroupoid.isSmooth_of_compl_cliqueFree_three`,
  `SimpleGraph.TravelGroupoidOn.isSmooth_of_compl_cliqueFree_three`,
  `SimpleGraph.TravelGroupoidOn.isSmooth_completeMultipartiteGraphFin_of_le_two`,
  `SimpleGraph.k23NonSmoothTravelGroupoid`, `SimpleGraph.not_isSmooth_k23NonSmoothTravelGroupoid`,
  `SimpleGraph.isSemiSmooth_k23NonSmoothTravelGroupoid`.

-/

@[expose] public section

namespace Papers.arxiv_2412_05510

open _root_.SimpleGraph

/-! ### 1. Edge Characterization and Existence on Complete Multipartite Graphs -/

namespace SimpleGraph

private lemma IsCompleteMultipartite.adj_or_adj_of_adj {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) {v w : V} (hvw : G.Adj v w) (u : V) :
    G.Adj v u ∨ G.Adj w u := by
  by_contra hnor
  rcases not_or.mp hnor with ⟨hvu, hwu⟩
  exact hG.trans v u w hvu (by rwa [adj_comm] at hwu) hvw

/-- A simple graph `G` is complete multipartite if and only if for every triple of pairwise
distinct vertices `u, v, w`, adjacency `G.Adj v w` implies `G.Adj v u ∨ G.Adj w u`. -/
theorem isCompleteMultipartite_iff_forall_adj_or_adj {V : Type*} {G : SimpleGraph V} :
    G.IsCompleteMultipartite ↔
      ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → G.Adj v w → G.Adj v u ∨ G.Adj w u := by
  refine ⟨fun hG u v w _ _ _ hvw ↦ IsCompleteMultipartite.adj_or_adj_of_adj hG hvw u,
    fun hall ↦ ⟨fun v u w hvu huw hvw ↦ ?_⟩⟩
  have huv : u ≠ v := fun heq ↦ huw (heq ▸ hvw)
  have huw' : u ≠ w := fun heq ↦ hvu (heq ▸ hvw)
  exact (hall huv huw' hvw.ne hvw).elim hvu (fun hwu' ↦ huw hwu'.symm)

/-- Constructive (modulo classical decidability) travel groupoid on a complete multipartite graph
`G` possessing at least one edge `G.Adj x y`: distinct non-adjacent vertices `u, v` step from `u`
to whichever endpoint `x` or `y` is adjacent to `u`. -/
private noncomputable def IsCompleteMultipartite.travelGroupoidOnOfAdj {V : Type*}
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) {x y : V} (hxy : G.Adj x y) :
    G.TravelGroupoidOn := by
  classical
  let pivot : V → V := fun u ↦ if G.Adj u x then x else y
  have hadj_pivot : ∀ u : V, G.Adj u (pivot u) := fun u ↦ by
    dsimp only [pivot]
    split_ifs with hux
    · exact hux
    · exact (IsCompleteMultipartite.adj_or_adj_of_adj hG hxy u).resolve_left
        (fun hxu ↦ hux hxu.symm) |>.symm
  let op : V → V → V := fun u v ↦
    if u = v then u else if G.Adj u v then v else pivot u
  have hop_two : ∀ u v : V, op (op u v) v = v := fun u v ↦ by
    dsimp only [op]
    obtain rfl | huv := eq_or_ne u v
    · simp
    · by_cases hadj : G.Adj u v
      · simp [huv, hadj]
      · have hpv : G.Adj (pivot u) v :=
          (IsCompleteMultipartite.adj_or_adj_of_adj hG (hadj_pivot u) v).resolve_left hadj
        simp [huv, hadj, hpv.ne, hpv]
  refine
    { op := op
      op_op_self := fun u v ↦ ?_
      eq_of_op_op_right := fun {u v} h ↦ (hop_two u v ▸ h).symm
      adj_iff := fun {u v} huv ↦ ?_ }
  · dsimp only [op]
    obtain rfl | huv := eq_or_ne u v
    · simp
    · by_cases hadj : G.Adj u v
      · simp [huv, hadj, hadj.symm.ne, hadj.symm]
      · have hpu : G.Adj (pivot u) u := (hadj_pivot u).symm
        simp [huv, hadj, hpu.ne, hpu]
  · dsimp only [op]
    refine ⟨fun hadj ↦ by simp [huv, hadj], fun hop ↦ ?_⟩
    by_contra hnot
    simp only [huv, hnot, ↓reduceIte] at hop
    exact hnot (hop ▸ hadj_pivot u)

/-- A complete multipartite graph `G` admits a travel groupoid if and only if `G ≠ ⊥` or the
vertex type `V` is subsingleton. -/
theorem IsCompleteMultipartite.nonempty_travelGroupoidOn_iff {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) :
    Nonempty G.TravelGroupoidOn ↔ G ≠ ⊥ ∨ Subsingleton V := by
  refine ⟨fun ⟨T⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases subsingleton_or_nontrivial V with hsub | hnt
    · exact Or.inr hsub
    · have hne : @travelGraph V T.toMul ≠ ⊥ :=
        @travelGraph_ne_bot_of_nontrivial V T.toMul T.toMul_isTravelGroupoid hnt
      rw [T.travelGraph_toMul] at hne
      exact Or.inl hne
  · rcases h with hne | hsub
    · obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp hne
      exact ⟨IsCompleteMultipartite.travelGroupoidOnOfAdj hG hxy⟩
    · exact ⟨{ op := fun u _ ↦ u
               op_op_self := fun _ _ ↦ rfl
               eq_of_op_op_right := fun {u v} _ ↦ Subsingleton.elim u v
               adj_iff := fun {u v} huv ↦ (huv (Subsingleton.elim u v)).elim }⟩

/-- On a finite vertex type `V`, a complete multipartite graph `G` admits a travel groupoid if and
only if `G` is not an edgeless graph on more than one vertex (`¬ (G = ⊥ ∧ 1 < Fintype.card V)`). -/
theorem IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_not_bot_and_one_lt_card
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    Nonempty G.TravelGroupoidOn ↔ ¬ (G = ⊥ ∧ 1 < Fintype.card V) := by
  rw [IsCompleteMultipartite.nonempty_travelGroupoidOn_iff hG,
    ← Fintype.card_le_one_iff_subsingleton]
  by_cases hbot : G = ⊥ <;> simp [hbot]

/-- On a finite nonempty vertex type `V`, a complete multipartite graph `G` admits a travel
groupoid if and only if `G ≠ ⊥` or `Fintype.card V = 1`. -/
theorem IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_ne_bot_or_card_eq_one
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    Nonempty G.TravelGroupoidOn ↔ G ≠ ⊥ ∨ Fintype.card V = 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_not_bot_and_one_lt_card hG]
  by_cases hbot : G = ⊥ <;> simp [hbot]; omega

end SimpleGraph

/-! ### 2. Condition `(tcm)` and Associated Complete Multipartite Graphs -/

/-- Condition `(tcm)` on a magma `(V, *)`: for all pairwise distinct `u, v, w : V`, if
`v * w = w`, then `v * u = u` or `w * u = u`. -/
def IsTcm (V : Type*) [Mul V] : Prop :=
  ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → v * w = w → v * u = u ∨ w * u = u

/-- Definitional expansion of `IsTcm`. -/
theorem isTcm_def (V : Type*) [Mul V] :
    IsTcm V = (∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → v * w = w → v * u = u ∨ w * u = u) :=
  rfl

@[simp, grind =]
theorem isTcm_iff {V : Type*} [Mul V] :
    IsTcm V ↔ ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → v * w = w → v * u = u ∨ w * u = u :=
  Iff.rfl

namespace SimpleGraph

/-- A travel groupoid `(V, *)` has a complete multipartite associated graph `travelGraph V` if and
only if it satisfies condition `(tcm)` (`IsTcm V`). -/
theorem isCompleteMultipartite_travelGraph_iff_isTcm {V : Type*} [Mul V] [IsTravelGroupoid V] :
    (travelGraph V).IsCompleteMultipartite ↔ IsTcm V := by
  rw [isCompleteMultipartite_iff_forall_adj_or_adj, isTcm_iff]
  refine ⟨fun h u v w huv huw hvw hmul ↦ ?_, fun h u v w huv huw hvw hadj ↦ ?_⟩
  · rcases h huv huw hvw (travelGraph_adj.mpr ⟨hvw, hmul⟩) with hvu | hwu
    · exact Or.inl (travelGraph_adj.mp hvu).2
    · exact Or.inr (travelGraph_adj.mp hwu).2
  · rcases h huv huw hvw (travelGraph_adj.mp hadj).2 with hvu | hwu
    · exact Or.inl (travelGraph_adj.mpr ⟨huv.symm, hvu⟩)
    · exact Or.inr (travelGraph_adj.mpr ⟨huw.symm, hwu⟩)

namespace TravelGroupoidOn

/-- Bundled condition `(tcm)` on a travel groupoid `T : G.TravelGroupoidOn`. -/
def IsTcm {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) : Prop :=
  @Papers.arxiv_2412_05510.IsTcm V T.toMul

/-- Definitional expansion of `SimpleGraph.TravelGroupoidOn.IsTcm`. -/
theorem isTcm_def {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    IsTcm T = @Papers.arxiv_2412_05510.IsTcm V T.toMul := rfl

@[simp, grind =]
theorem isTcm_iff {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    IsTcm T ↔ ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → T v w = w → T v u = u ∨ T w u = u :=
  Iff.rfl

/-- For any bundled travel groupoid `T : G.TravelGroupoidOn`, the underlying graph `G` is complete
multipartite if and only if `T` satisfies `(tcm)`. -/
theorem isCompleteMultipartite_iff_isTcm {V : Type*} {G : SimpleGraph V}
    (T : G.TravelGroupoidOn) : G.IsCompleteMultipartite ↔ IsTcm T := by
  rw [TravelGroupoidOn.isTcm_def T,
    ← @isCompleteMultipartite_travelGraph_iff_isTcm V T.toMul T.toMul_isTravelGroupoid,
    T.travelGraph_toMul]

end TravelGroupoidOn

end SimpleGraph

/-! ### 3. Counterexample and Sharp Repaired Characterizations under `(t1)` and `(tcm)` -/

/-- Binary operation on `Fin 3` realizing idempotence, `(t1)`, and non-vacuous `(tcm)` with
associated graph $K_{1,2}$, while fixing the left factor on `{0, 2}` (`0 * 2 = 0`, `2 * 0 = 2`). -/
def finThreeTcmOp : Fin 3 → Fin 3 → Fin 3
  | 0, 1 => 1 | 1, 0 => 0 | 1, 2 => 2 | 2, 1 => 1 | u, _ => u

/-- Definitional expansion of `finThreeTcmOp`. -/
theorem finThreeTcmOp_def (u v : Fin 3) :
    finThreeTcmOp u v =
      match u, v with | 0, 1 => 1 | 1, 0 => 0 | 1, 2 => 2 | 2, 1 => 1 | u, _ => u := rfl

/-- Three-element magma carrier equipping `Fin 3` with `finThreeTcmOp` to witness that bare
idempotence `∀ u, u * u = u` together with `(t1)` and `(tcm)` does not imply `(t2)` or
`travelIter u v 2 = v`. -/
@[ext]
structure FinThreeTcmMagma where
  /-- Underlying `Fin 3` vertex. -/
  val : Fin 3
  deriving DecidableEq, Repr

namespace FinThreeTcmMagma

/-- Canonical equivalence between `FinThreeTcmMagma` and `Fin 3`. -/
def equivFin3 : FinThreeTcmMagma ≃ Fin 3 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivFin3_apply (u : FinThreeTcmMagma) : equivFin3 u = u.val := rfl
@[simp, grind =] theorem equivFin3_symm_apply (i : Fin 3) : equivFin3.symm i = ⟨i⟩ := rfl

/-- Finite enumeration of `FinThreeTcmMagma` transported from `Fin 3`. -/
instance instFintype : Fintype FinThreeTcmMagma := Fintype.ofEquiv (Fin 3) equivFin3.symm

@[simp] theorem card_eq_three : Fintype.card FinThreeTcmMagma = 3 := Fintype.card_congr equivFin3

/-- `FinThreeTcmMagma` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivial : Nontrivial FinThreeTcmMagma := ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- Multiplication on `FinThreeTcmMagma` induced by `finThreeTcmOp`. -/
instance instMul : Mul FinThreeTcmMagma := ⟨fun u v ↦ ⟨finThreeTcmOp u.val v.val⟩⟩

/-- Definitional evaluation of multiplication on `FinThreeTcmMagma`. -/
theorem mul_def (u v : FinThreeTcmMagma) : u * v = ⟨finThreeTcmOp u.val v.val⟩ := rfl

@[simp, grind =]
theorem val_mul (u v : FinThreeTcmMagma) : (u * v).val = finThreeTcmOp u.val v.val := rfl

/-- Every element of `FinThreeTcmMagma` is idempotent (`u * u = u`). -/
@[simp, grind =]
theorem mul_self (u : FinThreeTcmMagma) : u * u = u := by
  rcases u with ⟨i⟩; ext; fin_cases i <;> rfl

/-- Multiplication on `FinThreeTcmMagma` is an idempotent binary operation. -/
instance instIdempotentOp :
    Std.IdempotentOp (· * · : FinThreeTcmMagma → FinThreeTcmMagma → FinThreeTcmMagma) :=
  ⟨mul_self⟩

/-- `FinThreeTcmMagma` satisfies axiom `(t1)`: `(u * v) * u = u` for all `u, v`. -/
@[simp, grind =]
theorem mul_mul_self (u v : FinThreeTcmMagma) : (u * v) * u = u := by
  rcases u with ⟨i⟩; rcases v with ⟨j⟩; ext; fin_cases i <;> fin_cases j <;> rfl

/-- `FinThreeTcmMagma` satisfies condition `(tcm)`. -/
theorem isTcm : IsTcm FinThreeTcmMagma := by
  rw [isTcm_iff]
  rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hik hjk hmul
  have hij' : i ≠ j := fun h ↦ hij (congrArg mk h)
  have hik' : i ≠ k := fun h ↦ hik (congrArg mk h)
  have hjk' : j ≠ k := fun h ↦ hjk (congrArg mk h)
  have hmul' : finThreeTcmOp j k = k := congrArg val hmul
  have hor : finThreeTcmOp j i = i ∨ finThreeTcmOp k i = i := by
    clear hij hik hjk hmul; revert i j k hij' hik' hjk' hmul'; decide
  exact hor.imp FinThreeTcmMagma.ext FinThreeTcmMagma.ext

/-- The premise of `(tcm)` is non-vacuously realized in `FinThreeTcmMagma` on pairwise distinct
vertices `⟨2⟩, ⟨0⟩, ⟨1⟩`. -/
theorem exists_tcm_premise :
    ∃ u v w : FinThreeTcmMagma, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ v * w = w :=
  ⟨⟨2⟩, ⟨0⟩, ⟨1⟩, by decide, by decide, by decide, rfl⟩

/-- The associated graph `SimpleGraph.travelGraph FinThreeTcmMagma` is complete multipartite
(isomorphic to $K_{1,2}$ with hub `⟨1⟩` and independent part `{⟨0⟩, ⟨2⟩}`). -/
theorem isCompleteMultipartite_travelGraph :
    (SimpleGraph.travelGraph FinThreeTcmMagma).IsCompleteMultipartite := by
  rw [SimpleGraph.isCompleteMultipartite_iff_forall_adj_or_adj]
  rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hik hjk hadj
  rw [SimpleGraph.travelGraph_adj_of_mul] at hadj ⊢
  rw [SimpleGraph.travelGraph_adj_of_mul]
  have hij' : i ≠ j := fun h ↦ hij (congrArg mk h)
  have hik' : i ≠ k := fun h ↦ hik (congrArg mk h)
  have hjk' : j ≠ k := fun h ↦ hjk (congrArg mk h)
  have hadj' : finThreeTcmOp j k = k ∨ finThreeTcmOp k j = j :=
    hadj.2.imp (congrArg val) (congrArg val)
  have hor :
      (finThreeTcmOp j i = i ∨ finThreeTcmOp i j = j) ∨
        (finThreeTcmOp k i = i ∨ finThreeTcmOp i k = k) := by
    clear hij hik hjk hadj; revert i j k hij' hik' hjk' hadj'; decide
  exact hor.imp (fun h ↦ ⟨hij.symm, h.imp FinThreeTcmMagma.ext FinThreeTcmMagma.ext⟩)
    (fun h ↦ ⟨hik.symm, h.imp FinThreeTcmMagma.ext FinThreeTcmMagma.ext⟩)

/-- Explicit failure of two-step convergence at `u = ⟨0⟩`, `v = ⟨2⟩`: `(⟨0⟩ * ⟨2⟩) * ⟨2⟩ = ⟨0⟩`. -/
theorem mul_mul_right_zero_two : ((⟨0⟩ : FinThreeTcmMagma) * ⟨2⟩) * ⟨2⟩ = ⟨0⟩ := rfl

/-- `FinThreeTcmMagma` refutes `∀ u v, travelIter u v 2 = v`. -/
theorem not_forall_travelIter_two :
    ¬ ∀ u v : FinThreeTcmMagma, travelIter u v 2 = v := fun hall ↦ by
  have h02 := hall ⟨0⟩ ⟨2⟩
  rw [travelIter_two, mul_mul_right_zero_two] at h02
  exact absurd (congrArg val h02) (by decide)

/-- `FinThreeTcmMagma` refutes axiom `(t2)` (`∀ u v, (u * v) * v = u → u = v`). -/
theorem not_t2 : ¬ ∀ u v : FinThreeTcmMagma, (u * v) * v = u → u = v := fun ht2 ↦
  absurd (congrArg val (ht2 ⟨0⟩ ⟨2⟩ mul_mul_right_zero_two)) (by decide)

/-- `FinThreeTcmMagma` is an idempotent magma satisfying `(t1)` and `(tcm)`, yet is not a travel
groupoid. -/
theorem not_isTravelGroupoid : ¬ IsTravelGroupoid FinThreeTcmMagma := by
  rw [isTravelGroupoid_iff]; exact fun h ↦ not_t2 h.2

end FinThreeTcmMagma

/-- Minimal 2-element secondary witness on `Fin 2`: the left-zero multiplication `u * v = u` is
idempotent and satisfies `(t1)` and `(tcm)`, yet violates `(t2)` and `IsTravelGroupoid`. -/
theorem exists_mul_fin2_idempotent_t1_tcm_not_isTravelGroupoid :
    ∃ m : Mul (Fin 2),
      @Std.IdempotentOp (Fin 2) m.mul ∧
        (∀ u v : Fin 2, m.mul (m.mul u v) u = u) ∧
        @IsTcm (Fin 2) m ∧
        ¬ @IsTravelGroupoid (Fin 2) m := by
  refine ⟨⟨fun u _ ↦ u⟩, ⟨fun _ ↦ rfl⟩, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro u v w huv huw hvw _
    exfalso
    revert u v w huv huw hvw
    decide
  · intro htg
    have h01 : (0 : Fin 2) = 1 := @IsTravelGroupoid.eq_of_mul_mul_right (Fin 2) ⟨fun u _ ↦ u⟩ htg
      (u := 0) (v := 1) rfl
    exact absurd h01 (by decide)

section RepairedCharacterizations

variable {V : Type*} [Mul V]

/-- Under `(t1)` and `(tcm)`, axiom `(t2)` holds if and only if left-fixation rigidity
`∀ u v : V, u * v = u ↔ u = v` holds. -/
theorem forall_eq_of_mul_mul_right_iff_forall_mul_eq_left_iff
    (ht1 : ∀ u v : V, (u * v) * u = u) (htcm : IsTcm V) :
    (∀ u v : V, (u * v) * v = u → u = v) ↔ (∀ u v : V, u * v = u ↔ u = v) := by
  refine ⟨fun ht2 u v ↦ ?_, fun hfix u v hmul ↦ ?_⟩
  · have htg : IsTravelGroupoid V := ⟨ht1, fun {x y} ↦ ht2 x y⟩
    exact @IsTravelGroupoid.mul_eq_left_iff V _ htg u v
  · by_cases huv : u = v
    · exact huv
    · by_cases huv_eq : u * v = v
      · rw [huv_eq, (hfix v v).mpr rfl] at hmul
        exact hmul.symm
      · have huv_ne_u : u * v ≠ u := mt (hfix u v).mp huv
        have hstep : (u * v) * v = v ∨ u * v = v :=
          htcm (Ne.symm huv_eq) (Ne.symm huv) huv_ne_u (ht1 u v)
        rcases hstep with h2 | h1
        · exact (h2.symm.trans hmul).symm
        · exact (huv_eq h1).elim

/-- Under `(t1)` and `(tcm)`, left-fixation rigidity `∀ u v : V, u * v = u ↔ u = v` holds if and
only if two-step convergence `∀ u v : V, travelIter u v 2 = v` holds. -/
theorem forall_mul_eq_left_iff_iff_forall_travelIter_two
    (ht1 : ∀ u v : V, (u * v) * u = u) (htcm : IsTcm V) :
    (∀ u v : V, u * v = u ↔ u = v) ↔ (∀ u v : V, travelIter u v 2 = v) := by
  refine ⟨fun hfix u v ↦ ?_, fun hiter u v ↦ ?_⟩
  · rw [travelIter_two]
    by_cases huv : u = v
    · subst huv
      rw [(hfix u u).mpr rfl, (hfix u u).mpr rfl]
    · by_cases huv_eq : u * v = v
      · rw [huv_eq, (hfix v v).mpr rfl]
      · have huv_ne_u : u * v ≠ u := mt (hfix u v).mp huv
        rcases htcm (Ne.symm huv_eq) (Ne.symm huv) huv_ne_u (ht1 u v) with h2 | h1
        · exact h2
        · exact (huv_eq h1).elim
  · have ht2 : ∀ x y : V, (x * y) * y = x → x = y := fun x y hxy ↦ by
      have h2 := hiter x y
      rw [travelIter_two] at h2
      exact hxy.symm.trans h2
    exact (forall_eq_of_mul_mul_right_iff_forall_mul_eq_left_iff ht1 htcm).mp ht2 u v

/-- Under `(t1)` and `(tcm)`, axiom `(t2)` holds if and only if two-step convergence
`∀ u v : V, travelIter u v 2 = v` holds. -/
theorem forall_eq_of_mul_mul_right_iff_forall_travelIter_two
    (ht1 : ∀ u v : V, (u * v) * u = u) (htcm : IsTcm V) :
    (∀ u v : V, (u * v) * v = u → u = v) ↔ (∀ u v : V, travelIter u v 2 = v) :=
  (forall_eq_of_mul_mul_right_iff_forall_mul_eq_left_iff ht1 htcm).trans
    (forall_mul_eq_left_iff_iff_forall_travelIter_two ht1 htcm)

/-- Sharp repaired three-way equivalence for a magma `(V, *)` satisfying `(t1)` and `(tcm)`:
`(1)` axiom `(t2)`, `(2)` left-fixation rigidity `∀ u v, u * v = u ↔ u = v`, and `(3)` two-step
convergence `∀ u v, travelIter u v 2 = v` are equivalent. -/
theorem tfae_travel_of_tcm (ht1 : ∀ u v : V, (u * v) * u = u) (htcm : IsTcm V) :
    List.TFAE
      [∀ u v : V, (u * v) * v = u → u = v,
       ∀ u v : V, u * v = u ↔ u = v,
       ∀ u v : V, travelIter u v 2 = v] := by
  tfae_have 1 ↔ 2 := forall_eq_of_mul_mul_right_iff_forall_mul_eq_left_iff ht1 htcm
  tfae_have 2 ↔ 3 := forall_mul_eq_left_iff_iff_forall_travelIter_two ht1 htcm
  tfae_finish

/-- Sharp algebraic characterization of travel groupoids on complete multipartite graphs: a magma
`(V, *)` is a travel groupoid whose associated graph `SimpleGraph.travelGraph V` is complete
multipartite if and only if it satisfies `(t1)`, `(tcm)`, and left-fixation rigidity
`∀ u v : V, u * v = u ↔ u = v`. -/
theorem isTravelGroupoid_and_isCompleteMultipartite_travelGraph_iff :
    (IsTravelGroupoid V ∧ (SimpleGraph.travelGraph V).IsCompleteMultipartite) ↔
      (∀ u v : V, (u * v) * u = u) ∧ IsTcm V ∧ (∀ u v : V, u * v = u ↔ u = v) := by
  refine ⟨fun ⟨htg, hcm⟩ ↦ ?_, fun ⟨ht1, htcm, hfix⟩ ↦ ?_⟩
  · exact ⟨htg.mul_mul_self,
      (@SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm V _ htg).mp hcm,
      fun u v ↦ @IsTravelGroupoid.mul_eq_left_iff V _ htg u v⟩
  · have ht2 := (forall_eq_of_mul_mul_right_iff_forall_mul_eq_left_iff ht1 htcm).mpr hfix
    have htg : IsTravelGroupoid V := ⟨ht1, fun {u v} ↦ ht2 u v⟩
    exact ⟨htg, (@SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm V _ htg).mpr htcm⟩

end RepairedCharacterizations

/-! ### 4. Diameter-`2` Bound, Two-Step Stabilization, and the Paw-Graph Counterexample -/

namespace SimpleGraph

/-- If a travel groupoid `(V, *)` satisfies `travelIter u v 2 = v` for all `u, v : V`, then its
associated graph `travelGraph V` has extended diameter at most `2`. -/
theorem ediam_travelGraph_le_two_of_forall_travelIter_two {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h2 : ∀ u v : V, travelIter u v 2 = v) :
    (travelGraph V).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  obtain rfl | huv := eq_or_ne u v
  · simp
  · by_cases hmul : u * v = v
    · have hadj : (travelGraph V).Adj u v := travelGraph_adj.mpr ⟨huv, hmul⟩
      exact (edist_le hadj.toWalk).trans (by simp)
    · have hadj₁ : (travelGraph V).Adj u (u * v) := travelGraph_adj_mul huv
      have hadj₂ : (travelGraph V).Adj (u * v) ((u * v) * v) := travelGraph_adj_mul hmul
      have hend : (u * v) * v = v := by
        rw [← travelIter_two]
        exact h2 u v
      rw [hend] at hadj₂
      exact edist_le (Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil))

/-- If a nonempty travel groupoid `(V, *)` satisfies `travelIter u v 2 = v` for all `u, v : V`,
then its associated graph `travelGraph V` is connected. -/
theorem connected_travelGraph_of_forall_travelIter_two {V : Type*} [Nonempty V] [Mul V]
    [IsTravelGroupoid V] (h2 : ∀ u v : V, travelIter u v 2 = v) :
    (travelGraph V).Connected :=
  (travelGraph V).connected_of_ediam_ne_top <|
    ne_top_of_le_ne_top (by simp) (ediam_travelGraph_le_two_of_forall_travelIter_two h2)

/-- If a travel groupoid `(V, *)` satisfies `travelIter u v 2 = v` for all `u, v : V`, then its
associated graph `travelGraph V` has `ℕ`-valued diameter at most `2`. -/
theorem diam_travelGraph_le_two_of_forall_travelIter_two {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h2 : ∀ u v : V, travelIter u v 2 = v) :
    (travelGraph V).diam ≤ 2 :=
  ENat.toNat_le_toNat (ediam_travelGraph_le_two_of_forall_travelIter_two h2) (by simp)

end SimpleGraph

/-- Every travel groupoid whose associated graph `SimpleGraph.travelGraph V` is complete
multipartite reaches any target vertex in at most two steps: `travelIter u v 2 = v`. -/
theorem IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h : (SimpleGraph.travelGraph V).IsCompleteMultipartite) (u v : V) :
    travelIter u v 2 = v := by
  have htcm : IsTcm V := SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm.mp h
  exact (forall_mul_eq_left_iff_iff_forall_travelIter_two IsTravelGroupoid.mul_mul_self htcm).mp
    (fun _ _ ↦ IsTravelGroupoid.mul_eq_left_iff) u v

/-- Every travel groupoid whose associated graph `SimpleGraph.travelGraph V` is complete
multipartite is non-confusing, without any finiteness assumption on `V`. -/
theorem IsTravelGroupoid.isNonConfusing_of_isCompleteMultipartite {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h : (SimpleGraph.travelGraph V).IsCompleteMultipartite) :
    IsNonConfusingTravelGroupoid V :=
  isNonConfusingTravelGroupoid_of_forall_exists_travelIter_eq fun u v _ ↦
    ⟨2, by omega, IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite h u v⟩

namespace SimpleGraph

namespace TravelGroupoidOn

/-- Every bundled travel groupoid `T : G.TravelGroupoidOn` on a complete multipartite graph `G`
satisfies `T.iter u v 2 = v` for all `u, v : V`. -/
theorem iter_two_of_isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (T : G.TravelGroupoidOn) (u v : V) :
    T.iter u v 2 = v :=
  @IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite V T.toMul T.toMul_isTravelGroupoid
    (by rwa [T.travelGraph_toMul]) u v

/-- Every bundled travel groupoid `T : G.TravelGroupoidOn` on a complete multipartite graph `G`
is non-confusing. -/
theorem isNonConfusing_of_isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (T : G.TravelGroupoidOn) :
    T.IsNonConfusing := by
  rw [T.isNonConfusing_def]
  exact @IsTravelGroupoid.isNonConfusing_of_isCompleteMultipartite V T.toMul
    T.toMul_isTravelGroupoid (by rwa [T.travelGraph_toMul])

/-- Any graph `G` carrying a travel groupoid `T` on a complete multipartite structure has extended
diameter at most `2`. -/
theorem ediam_le_two_of_isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (T : G.TravelGroupoidOn) :
    G.ediam ≤ 2 := by
  rw [← T.travelGraph_toMul]
  exact @ediam_travelGraph_le_two_of_forall_travelIter_two V T.toMul T.toMul_isTravelGroupoid
    (TravelGroupoidOn.iter_two_of_isCompleteMultipartite hG T)

/-- Any graph `G` carrying a travel groupoid `T` on a complete multipartite structure has diameter
at most `2`. -/
theorem diam_le_two_of_isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (T : G.TravelGroupoidOn) :
    G.diam ≤ 2 :=
  ENat.toNat_le_toNat (TravelGroupoidOn.ediam_le_two_of_isCompleteMultipartite hG T) (by simp)

end TravelGroupoidOn

/-! #### Paw-graph counterexample to the diameter-`2` converse -/

/-- Binary operation on `Fin 4` defining the travel groupoid on `SimpleGraph.pawGraph` (triangle
`{0, 1, 2}` with pendant `{2, 3}`, indexing `u₁ = 3, u₂ = 2, u₃ = 1, u₄ = 0`) in which stepping
from `u₄ = 0` toward `u₁ = 3` routes via `u₃ = 1` and then `u₂ = 2`. -/
def pawOp : Fin 4 → Fin 4 → Fin 4
  | 0, 3 => 1 | 0, v => v | 1, 3 => 2 | 1, v => v | 2, v => v | 3, 3 => 3 | 3, _ => 2

/-- Definitional expansion of `SimpleGraph.pawOp`. -/
theorem pawOp_def (u v : Fin 4) :
    pawOp u v =
      match u, v with
      | 0, 3 => 1 | 0, v => v | 1, 3 => 2 | 1, v => v | 2, v => v | 3, 3 => 3 | 3, _ => 2 := rfl

/-- Bundled travel groupoid on `SimpleGraph.pawGraph` demonstrating that $\mathrm{diam}(G) = 2$
does not force `T.iter u v 2 = v`. -/
def pawTravelGroupoid : pawGraph.TravelGroupoidOn where
  op := pawOp
  op_op_self := by decide
  eq_of_op_op_right {u v} h := by revert u v h; decide
  adj_iff {u v} h := by revert u v h; decide

@[simp, grind =]
theorem pawTravelGroupoid_apply (u v : Fin 4) : pawTravelGroupoid u v = pawOp u v := rfl

/-- The paw graph is not complete multipartite (`{0, 1}` is an edge whereas `3` is non-adjacent to
both `0` and `1`). -/
theorem not_isCompleteMultipartite_pawGraph : ¬ pawGraph.IsCompleteMultipartite := by
  rw [isCompleteMultipartite_iff_forall_adj_or_adj]
  intro hall
  rcases hall (u := 3) (v := 0) (w := 1) (by decide) (by decide) (by decide) (by decide) with
    h03 | h13
  · exact absurd h03 (by decide)
  · exact absurd h13 (by decide)

/-- The extended diameter of `SimpleGraph.pawGraph` equals `2`. -/
theorem ediam_pawGraph : pawGraph.ediam = 2 := by
  apply le_antisymm
  · have hecc2 : pawGraph.eccent 2 ≤ 1 := by
      refine iSup_le fun v ↦ edist_le_one_iff_adj_or_eq.mpr ?_
      revert v
      decide
    calc
      pawGraph.ediam ≤ 2 * pawGraph.eccent 2 := pawGraph.ediam_le_two_mul_eccent 2
      _ ≤ 2 * 1 := mul_le_mul_right hecc2 2
      _ = 2 := mul_one 2
  · have hnot1 : ¬ pawGraph.edist 3 0 ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      decide
    exact (Order.succ_le_of_lt (not_le.mp hnot1)).trans edist_le_ediam

/-- The paw graph `SimpleGraph.pawGraph` is connected. -/
theorem connected_pawGraph : pawGraph.Connected :=
  pawGraph.connected_of_ediam_ne_top (by simp [ediam_pawGraph])

/-- The diameter of `SimpleGraph.pawGraph` equals `2`. -/
@[simp]
theorem diam_pawGraph : pawGraph.diam = 2 := by
  simp [SimpleGraph.diam, ediam_pawGraph]

/-- On `SimpleGraph.pawGraph` ($\mathrm{diam} = 2$), two steps from `u₄ = 0` toward `u₁ = 3` land
at `u₂ = 2` rather than `3`. -/
theorem pawTravelGroupoid_iter_zero_three_two : pawTravelGroupoid.iter 0 3 2 = 2 := rfl

/-- Refutation of the converse to the diameter-`2` bound: `pawTravelGroupoid` lies on a connected
graph of diameter `2` yet violates `∀ u v, T.iter u v 2 = v`. -/
theorem not_forall_pawTravelGroupoid_iter_two :
    ¬ ∀ u v : Fin 4, pawTravelGroupoid.iter u v 2 = v := by
  intro hall
  have h := hall 0 3
  rw [pawTravelGroupoid_iter_zero_three_two] at h
  exact absurd h (by decide)

end SimpleGraph

/-! ### 5. Semi-Smoothness, Smoothness under Part Size `≤ 2`, and the $K_{2,3}$ Example -/

/-- Any travel groupoid satisfying two-step stabilization `∀ u v, travelIter u v 2 = v` is
semi-smooth. -/
theorem IsTravelGroupoid.isSemiSmooth_of_forall_travelIter_two {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h2 : ∀ u v : V, travelIter u v 2 = v) :
    IsSemiSmoothTravelGroupoid V where
  mul_mul_or_of_mul_eq {u v w} huv := Or.inr <| by
    have hvw : (v * w) * w = w := by
      rw [← travelIter_two]
      exact h2 v w
    rw [hvw, huv]

/-- Every travel groupoid on a complete multipartite graph
(`(SimpleGraph.travelGraph V).IsCompleteMultipartite`) is semi-smooth. -/
theorem IsTravelGroupoid.isSemiSmooth_of_isCompleteMultipartite {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h : (SimpleGraph.travelGraph V).IsCompleteMultipartite) :
    IsSemiSmoothTravelGroupoid V :=
  IsTravelGroupoid.isSemiSmooth_of_forall_travelIter_two
    (IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite h)

/-- Every travel groupoid whose associated graph `SimpleGraph.travelGraph V` is complete
multipartite with no independent set of size `3` (`(travelGraph V)ᶜ.CliqueFree 3`) is smooth. -/
theorem IsTravelGroupoid.isSmooth_of_compl_cliqueFree_three {V : Type*} [Mul V]
    [IsTravelGroupoid V] (hcm : (SimpleGraph.travelGraph V).IsCompleteMultipartite)
    (hcf : (SimpleGraph.travelGraph V)ᶜ.CliqueFree 3) :
    IsSmoothTravelGroupoid V where
  mul_mul_of_mul_eq {u v w} heq := by
    classical
    by_cases hvw : v = w
    · subst hvw
      rw [IsTravelGroupoid.mul_self]
    · by_cases huv : u = v
      · subst huv
        rw [IsTravelGroupoid.mul_self] at heq
        exact (hvw (IsTravelGroupoid.mul_eq_left_iff.mp heq.symm)).elim
      · by_cases huw : u = w
        · subst huw
          rw [IsTravelGroupoid.mul_self] at heq
          exact (hvw (IsTravelGroupoid.mul_eq_left_iff.mp heq).symm).elim
        · have htcm : IsTcm V := SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm.mp hcm
          by_cases huv_eq : u * v = v
          · have hvu : v * u = u := IsTravelGroupoid.mul_eq_right_iff.mp huv_eq
            rcases htcm (Ne.symm hvw) (Ne.symm huw) (Ne.symm huv) hvu with hvw_eq | huw_eq
            · rw [IsTravelGroupoid.mul_eq_right_iff.mp hvw_eq]
            · exact (hvw (huv_eq.symm.trans (heq.trans huw_eq))).elim
          · by_cases huw_eq : u * w = w
            · have hwu : w * u = u := IsTravelGroupoid.mul_eq_right_iff.mp huw_eq
              rcases htcm hvw (Ne.symm huv) (Ne.symm huw) hwu with hwv_eq | huv_eq'
              · rw [hwv_eq]
              · exact (huv_eq huv_eq').elim
            · exfalso
              have hnot_uv : ¬ (SimpleGraph.travelGraph V).Adj u v := fun hadj ↦
                huv_eq (SimpleGraph.travelGraph_adj.mp hadj).2
              have hnot_uw : ¬ (SimpleGraph.travelGraph V).Adj u w := fun hadj ↦
                huw_eq (SimpleGraph.travelGraph_adj.mp hadj).2
              have hnot_vw : ¬ (SimpleGraph.travelGraph V).Adj v w :=
                hcm.trans v u w (by rwa [SimpleGraph.adj_comm] at hnot_uv) hnot_uw
              have hclique : (SimpleGraph.travelGraph V)ᶜ.IsNClique 3 {u, v, w} :=
                SimpleGraph.is3Clique_triple_iff.mpr
                  ⟨⟨huv, hnot_uv⟩, ⟨huw, hnot_uw⟩, ⟨hvw, hnot_vw⟩⟩
              exact hcf {u, v, w} hclique

namespace SimpleGraph

private lemma isCompleteMultipartite_completeMultipartiteGraphFin {l : ℕ} (n : Fin l → ℕ) :
    (completeMultipartiteGraphFin n).IsCompleteMultipartite := by
  rw [isCompleteMultipartite_iff_forall_adj_or_adj]
  intro u v w _ _ _ hvw
  rw [completeMultipartiteGraphFin_adj] at hvw ⊢
  rw [completeMultipartiteGraphFin_adj]
  by_contra hnor
  push Not at hnor
  exact hvw (hnor.1.trans hnor.2.symm)

namespace TravelGroupoidOn

/-- Every bundled travel groupoid `T : G.TravelGroupoidOn` on a complete multipartite graph `G`
is semi-smooth. -/
theorem isSemiSmooth_of_isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (T : G.TravelGroupoidOn) :
    T.IsSemiSmooth := by
  rw [T.isSemiSmooth_def]
  exact @IsTravelGroupoid.isSemiSmooth_of_isCompleteMultipartite V T.toMul T.toMul_isTravelGroupoid
    (by rwa [T.travelGraph_toMul])

/-- Every bundled travel groupoid `T : G.TravelGroupoidOn` on a complete multipartite graph `G`
whose complement `Gᶜ` is `3`-clique-free (every part has at most `2` vertices) is smooth. -/
theorem isSmooth_of_compl_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (hcf : Gᶜ.CliqueFree 3) (T : G.TravelGroupoidOn) :
    T.IsSmooth := by
  rw [T.isSmooth_def]
  exact @IsTravelGroupoid.isSmooth_of_compl_cliqueFree_three V T.toMul T.toMul_isTravelGroupoid
    (by rwa [T.travelGraph_toMul]) (by rwa [T.travelGraph_toMul])

/-- Every travel groupoid on the finite complete multipartite graph $K_{n_1, \dots, n_l}$
(`SimpleGraph.completeMultipartiteGraphFin n`) with all part sizes `n i ≤ 2` is smooth. -/
theorem isSmooth_completeMultipartiteGraphFin_of_le_two {l : ℕ} {n : Fin l → ℕ}
    (hn : ∀ i : Fin l, n i ≤ 2)
    (T : (completeMultipartiteGraphFin n).TravelGroupoidOn) :
    T.IsSmooth := by
  have hcf : (completeMultipartiteGraphFin n)ᶜ.CliqueFree 3 := by
    intro s hs
    obtain ⟨⟨i, ja⟩, ⟨ib, jb⟩, ⟨ic, jc⟩, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    rw [compl_adj, completeMultipartiteGraphFin_adj, not_ne_iff] at hab hac hbc
    rcases hab with ⟨hab_ne, rfl⟩
    rcases hac with ⟨hac_ne, rfl⟩
    rcases hbc with ⟨hbc_ne, -⟩
    have hja_jb : ja.val ≠ jb.val := fun h ↦ hab_ne (congrArg (Sigma.mk i) (Fin.ext h))
    have hja_jc : ja.val ≠ jc.val := fun h ↦ hac_ne (congrArg (Sigma.mk i) (Fin.ext h))
    have hjb_jc : jb.val ≠ jc.val := fun h ↦ hbc_ne (congrArg (Sigma.mk i) (Fin.ext h))
    have hbound : n i ≤ 2 := hn i
    have hlt_a : ja.val < n i := ja.isLt
    have hlt_b : jb.val < n i := jb.isLt
    have hlt_c : jc.val < n i := jc.isLt
    omega
  exact TravelGroupoidOn.isSmooth_of_compl_cliqueFree_three
    (isCompleteMultipartite_completeMultipartiteGraphFin n) hcf T

end TravelGroupoidOn

/-! #### Explicit $5 \times 5$ non-smooth travel groupoid on $K_{2,3}$ -/

/-- Vertex `u₁ = (0, 0)` of $K_{2,3}$ (`SimpleGraph.completeMultipartiteGraphFin ![2, 3]`). -/
def k23U1 : Σ i : Fin 2, Fin (![2, 3] i) := ⟨0, ⟨0, by simp⟩⟩

/-- Vertex `u₂ = (0, 1)` of $K_{2,3}$ (`SimpleGraph.completeMultipartiteGraphFin ![2, 3]`). -/
def k23U2 : Σ i : Fin 2, Fin (![2, 3] i) := ⟨0, ⟨1, by simp⟩⟩

/-- Vertex `u₃ = (1, 0)` of $K_{2,3}$ (`SimpleGraph.completeMultipartiteGraphFin ![2, 3]`). -/
def k23U3 : Σ i : Fin 2, Fin (![2, 3] i) := ⟨1, ⟨0, by simp⟩⟩

/-- Vertex `u₄ = (1, 1)` of $K_{2,3}$ (`SimpleGraph.completeMultipartiteGraphFin ![2, 3]`). -/
def k23U4 : Σ i : Fin 2, Fin (![2, 3] i) := ⟨1, ⟨1, by simp⟩⟩

/-- Vertex `u₅ = (1, 2)` of $K_{2,3}$ (`SimpleGraph.completeMultipartiteGraphFin ![2, 3]`). -/
def k23U5 : Σ i : Fin 2, Fin (![2, 3] i) := ⟨1, ⟨2, by simp⟩⟩

/-- Binary operation on the vertex type `Σ i : Fin 2, Fin (![2, 3] i)` of $K_{2,3}$ matching the
$5 \times 5$ multiplication table on `k23U1`..`k23U5`. -/
def k23NonSmoothOp (u v : Σ i : Fin 2, Fin (![2, 3] i)) : Σ i : Fin 2, Fin (![2, 3] i) :=
  if u = v then u
  else if u.1 ≠ v.1 then v
  else if u.1 = 0 then
    if u.2.val = 0 then k23U3 else k23U5
  else
    if u.2.val = 0 then k23U1 else k23U2

/-- Definitional expansion of `SimpleGraph.k23NonSmoothOp`. -/
theorem k23NonSmoothOp_def (u v : Σ i : Fin 2, Fin (![2, 3] i)) :
    k23NonSmoothOp u v =
      if u = v then u
      else if u.1 ≠ v.1 then v
      else if u.1 = 0 then
        if u.2.val = 0 then k23U3 else k23U5
      else
        if u.2.val = 0 then k23U1 else k23U2 := rfl

private lemma k23NonSmoothOp_of_ne_of_fst_ne {u v : Σ i : Fin 2, Fin (![2, 3] i)}
    (hne : u ≠ v) (h1 : u.1 ≠ v.1) : k23NonSmoothOp u v = v := by
  simp [k23NonSmoothOp_def, hne, h1]

private lemma k23NonSmoothOp_of_ne_of_fst_eq {u v : Σ i : Fin 2, Fin (![2, 3] i)}
    (hne : u ≠ v) (h1 : u.1 = v.1) :
    k23NonSmoothOp u v =
      if u.1 = 0 then (if u.2.val = 0 then k23U3 else k23U5)
      else (if u.2.val = 0 then k23U1 else k23U2) := by
  simp [k23NonSmoothOp_def, hne, h1]

private lemma k23NonSmoothOp_fst_ne_of_eq {u v : Σ i : Fin 2, Fin (![2, 3] i)}
    (hne : u ≠ v) (h1 : u.1 = v.1) : (k23NonSmoothOp u v).1 ≠ u.1 := by
  rw [k23NonSmoothOp_of_ne_of_fst_eq hne h1]
  split_ifs with hu0
  · rw [hu0]; decide
  · rw [hu0]; decide
  · exact fun h ↦ hu0 h.symm
  · exact fun h ↦ hu0 h.symm

/-- Explicit travel groupoid on $K_{2,3}$ (`SimpleGraph.completeMultipartiteGraphFin ![2, 3]`)
demonstrating the sharpness of the bound `n i ≤ 2` for automatic smoothness. -/
def k23NonSmoothTravelGroupoid :
    (completeMultipartiteGraphFin ![2, 3]).TravelGroupoidOn where
  op := k23NonSmoothOp
  op_op_self u v := by
    obtain rfl | huv := eq_or_ne u v
    · simp [k23NonSmoothOp_def]
    · by_cases h1 : u.1 ≠ v.1
      · rw [k23NonSmoothOp_of_ne_of_fst_ne huv h1,
          k23NonSmoothOp_of_ne_of_fst_ne huv.symm h1.symm]
      · have h1_eq : u.1 = v.1 := not_ne_iff.mp h1
        have hfst : (k23NonSmoothOp u v).1 ≠ u.1 := k23NonSmoothOp_fst_ne_of_eq huv h1_eq
        exact k23NonSmoothOp_of_ne_of_fst_ne (fun h ↦ hfst (congrArg Sigma.fst h)) hfst
  eq_of_op_op_right {u v} hop := by
    have htwo : k23NonSmoothOp (k23NonSmoothOp u v) v = v := by
      obtain rfl | huv := eq_or_ne u v
      · simp [k23NonSmoothOp_def]
      · by_cases h1 : u.1 ≠ v.1
        · rw [k23NonSmoothOp_of_ne_of_fst_ne huv h1]
          simp [k23NonSmoothOp_def]
        · have h1_eq : u.1 = v.1 := not_ne_iff.mp h1
          have hfst : (k23NonSmoothOp u v).1 ≠ v.1 := h1_eq ▸ k23NonSmoothOp_fst_ne_of_eq huv h1_eq
          exact k23NonSmoothOp_of_ne_of_fst_ne (fun h ↦ hfst (congrArg Sigma.fst h)) hfst
    exact (htwo ▸ hop).symm
  adj_iff {u v} hne := by
    rw [completeMultipartiteGraphFin_adj]
    refine ⟨fun h1 ↦ k23NonSmoothOp_of_ne_of_fst_ne hne h1, fun hop ↦ ?_⟩
    by_cases h1 : u.1 = v.1
    · exact ((h1 ▸ k23NonSmoothOp_fst_ne_of_eq hne h1) (congrArg Sigma.fst hop)).elim
    · exact h1

@[simp, grind =]
theorem k23NonSmoothTravelGroupoid_apply (u v : Σ i : Fin 2, Fin (![2, 3] i)) :
    k23NonSmoothTravelGroupoid u v = k23NonSmoothOp u v := rfl

private lemma k23_ne_of_snd_val_ne (u v : Σ i : Fin 2, Fin (![2, 3] i)) (h : u.2.val ≠ v.2.val) :
    u ≠ v := fun heq ↦ h (congrArg (fun x ↦ x.2.val) heq)

/-- In `k23NonSmoothTravelGroupoid`, stepping from `u₃ = (1, 0)` toward `u₄ = (1, 1)` gives
`u₁ = (0, 0)`. -/
theorem k23NonSmoothTravelGroupoid_u3_u4 :
    k23NonSmoothTravelGroupoid k23U3 k23U4 = k23U1 := by
  rw [k23NonSmoothTravelGroupoid_apply,
    k23NonSmoothOp_of_ne_of_fst_eq (k23_ne_of_snd_val_ne k23U3 k23U4 (by simp [k23U3, k23U4])) rfl]
  simp [k23U3]

/-- In `k23NonSmoothTravelGroupoid`, stepping from `u₃ = (1, 0)` toward `u₅ = (1, 2)` also gives
`u₁ = (0, 0)`. -/
theorem k23NonSmoothTravelGroupoid_u3_u5 :
    k23NonSmoothTravelGroupoid k23U3 k23U5 = k23U1 := by
  rw [k23NonSmoothTravelGroupoid_apply,
    k23NonSmoothOp_of_ne_of_fst_eq (k23_ne_of_snd_val_ne k23U3 k23U5 (by simp [k23U3, k23U5])) rfl]
  simp [k23U3]

/-- In `k23NonSmoothTravelGroupoid`, `u₃ * (u₄ * u₅) = u₂ = (0, 1)` (`≠ u₁ = (0, 0)`). -/
theorem k23NonSmoothTravelGroupoid_u3_mul_u4_u5 :
    k23NonSmoothTravelGroupoid k23U3 (k23NonSmoothTravelGroupoid k23U4 k23U5) = k23U2 := by
  have h45 : k23NonSmoothTravelGroupoid k23U4 k23U5 = k23U2 := by
    rw [k23NonSmoothTravelGroupoid_apply,
      k23NonSmoothOp_of_ne_of_fst_eq
        (k23_ne_of_snd_val_ne k23U4 k23U5 (by simp [k23U4, k23U5])) rfl]
    simp [k23U4]
  rw [h45, k23NonSmoothTravelGroupoid_apply]
  exact k23NonSmoothOp_of_ne_of_fst_ne (fun h ↦ by
    have := congrArg Sigma.fst h; simp [k23U3, k23U2] at this) (by decide)

/-- Distinctness of `u₂ = (0, 1)` and `u₁ = (0, 0)` on $K_{2,3}$. -/
theorem k23U2_ne_k23U1 : k23U2 ≠ k23U1 :=
  k23_ne_of_snd_val_ne k23U2 k23U1 (by simp [k23U1, k23U2])

/-- The travel groupoid `SimpleGraph.k23NonSmoothTravelGroupoid` on $K_{2,3}$ is not smooth:
`T u₃ u₅ = T u₃ u₄ = u₁`, yet `T u₃ (T u₄ u₅) = u₂ ≠ u₁`. -/
theorem not_isSmooth_k23NonSmoothTravelGroupoid :
    ¬ k23NonSmoothTravelGroupoid.IsSmooth := by
  rw [TravelGroupoidOn.isSmooth_iff]
  intro hsm
  have hpremises :
      k23NonSmoothTravelGroupoid k23U3 k23U5 = k23NonSmoothTravelGroupoid k23U3 k23U4 := by
    rw [k23NonSmoothTravelGroupoid_u3_u5, k23NonSmoothTravelGroupoid_u3_u4]
  have heq := hsm k23U3 k23U5 k23U4 hpremises
  rw [k23NonSmoothTravelGroupoid_u3_mul_u4_u5, k23NonSmoothTravelGroupoid_u3_u5] at heq
  exact k23U2_ne_k23U1 heq

/-- Although not smooth, `SimpleGraph.k23NonSmoothTravelGroupoid` on $K_{2,3}$ is semi-smooth
(hence strictly separates `IsSemiSmooth` from `IsSmooth` on complete multipartite graphs). -/
theorem isSemiSmooth_k23NonSmoothTravelGroupoid :
    k23NonSmoothTravelGroupoid.IsSemiSmooth :=
  TravelGroupoidOn.isSemiSmooth_of_isCompleteMultipartite
    (isCompleteMultipartite_completeMultipartiteGraphFin ![2, 3]) k23NonSmoothTravelGroupoid

end SimpleGraph

end Papers.arxiv_2412_05510
