module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.IntersectionNumbers
public import Papers.arxiv_2409_11559.SplittingInvariance

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Simplifications

/-!
# Decorated Trees: Multiplicity Correction Term and Arrow-Splitting Identities

This module formalizes the multiplicity correction term $\mathfrak{M}(\mathcal{T}, X)$ and the
arrow-splitting identities for intersection numbers and correction sums needed for the general
additive formulas for $M(\mathcal{T})$ under standard Lean axioms, following Cassou-Noguès and
Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.corrM`,
  `Papers.arxiv_2409_11559.DecoratedTree.corrM_def`,
  `Papers.arxiv_2409_11559.DecoratedTree.corrM_empty`,
  `Papers.arxiv_2409_11559.DecoratedTree.corrM_eq_sum_sub_div`,
  `Papers.arxiv_2409_11559.DecoratedTree.corrM_eq_zero_of_f_eq_one`,
  `Papers.arxiv_2409_11559.DecoratedTree.cast_corrM_rat`,
  `Papers.arxiv_2409_11559.DecoratedTree.corrM_singleton`,
  `Papers.arxiv_2409_11559.DecoratedTree.corrM_singleton_of_adj`,
  `Papers.arxiv_2409_11559.DecoratedTree.cast_corrM_singleton_rat`:
  the multiplicity correction term $\mathfrak{M}(\mathcal{T}, X)$ and its properties.
* `Papers.arxiv_2409_11559.DecoratedTree.interNum_splitLeft_nonZeroArrows`,
  `Papers.arxiv_2409_11559.DecoratedTree.sum_corrM_splitLeft_nonZeroArrows`:
  behaviour of $I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$ and
  $\sum_{\beta} \mathfrak{M}(\mathcal{T}, \{\beta\})$ under arrow splitting.

## Source correspondence

* Multiplicity correction term (`9S908uhggjgyDHjcB83yedgSUgh62ffBoks`,
  `o287348712hdbfwzaa2a1aqxpmcgmpcrtieuhj873sE`) — `DecoratedTree.corrM`,
  `DecoratedTree.corrM_eq_zero_of_f_eq_one`, `DecoratedTree.cast_corrM_rat`,
  `DecoratedTree.corrM_singleton`
* Equations `(526e)` and `(dp92)` in the proof of the general additive formula for $M$
  (`sfcv073btFbhd8SwAQedfffGnUd21653OLlp743`) — `DecoratedTree.interNum_splitLeft_nonZeroArrows`,
  `DecoratedTree.sum_corrM_splitLeft_nonZeroArrows`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### Multiplicity correction term $\mathfrak{M}(\mathcal{T}, X)$ -/

namespace DecoratedTree

section CorrM

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Multiplicity correction term
$\mathfrak{M}(\mathcal{T}, X) = \sum_{\alpha \in X} (1 - \frac{1}{f(\alpha)}) I(\{\alpha\}, X^c)$
where $X^c = (\mathcal{A} \setminus \mathcal{A}_0) \setminus X$, represented directly as an integer
via exact division by $f(\alpha)$. -/
noncomputable def corrM (T : DecoratedTree V A) (X : Finset A) : ℤ := by
  classical
  exact ∑ α ∈ X, (T.f α - 1) * (T.interNum {α} (T.nonZeroArrows \ X) / T.f α)

/-- Definitional expansion of `DecoratedTree.corrM`. -/
theorem corrM_def [inst : DecidableEq A] (T : DecoratedTree V A) (X : Finset A) :
    T.corrM X = ∑ α ∈ X, (T.f α - 1) * (T.interNum {α} (T.nonZeroArrows \ X) / T.f α) := by
  dsimp only [corrM]
  have hsd : ∀ (d₁ d₂ : DecidableEq A),
      @SDiff.sdiff _ (@Finset.instSDiff _ d₁) T.nonZeroArrows X =
        @SDiff.sdiff _ (@Finset.instSDiff _ d₂) T.nonZeroArrows X := fun d₁ d₂ ↦ by
    rw [Subsingleton.elim d₁ d₂]
  rw [hsd (Classical.decEq A) inst]

@[simp]
theorem corrM_empty (T : DecoratedTree V A) : T.corrM ∅ = 0 := by
  classical rw [corrM_def]; simp

/-- Equivalent integer expansion
$\mathfrak{M}(\mathcal{T}, X) = \sum_{\alpha \in X}
(I(\{\alpha\}, X^c) - I(\{\alpha\}, X^c) / f(\alpha))$. -/
theorem corrM_eq_sum_sub_div [DecidableEq A] (T : DecoratedTree V A) (X : Finset A) :
    T.corrM X = ∑ α ∈ X,
      (T.interNum {α} (T.nonZeroArrows \ X) -
        T.interNum {α} (T.nonZeroArrows \ X) / T.f α) := by
  rw [T.corrM_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmul : T.f α * (T.interNum {α} (T.nonZeroArrows \ X) / T.f α) =
      T.interNum {α} (T.nonZeroArrows \ X) :=
    Int.mul_ediv_cancel' (T.f_dvd_interNum_singleton α (T.nonZeroArrows \ X))
  linarith [sub_mul (T.f α) 1 (T.interNum {α} (T.nonZeroArrows \ X) / T.f α)]

/-- If $f(\alpha) = 1$ for every $\alpha \in X$, then $\mathfrak{M}(\mathcal{T}, X) = 0$. -/
theorem corrM_eq_zero_of_f_eq_one (T : DecoratedTree V A) {X : Finset A}
    (hf : ∀ α ∈ X, T.f α = 1) : T.corrM X = 0 := by
  classical
  rw [T.corrM_def]
  exact Finset.sum_eq_zero fun α hα ↦ by rw [hf α hα, sub_self, zero_mul]

/-- Rational formula for $\mathfrak{M}(\mathcal{T}, X)$:
$(\mathfrak{M}(\mathcal{T}, X) : \mathbb{Q}) =
\sum_{\alpha \in X} (1 - 1 / f(\alpha)) I(\{\alpha\}, X^c)$ for
$X \subseteq \mathcal{A} \setminus \mathcal{A}_0$. -/
theorem cast_corrM_rat [DecidableEq A] (T : DecoratedTree V A) {X : Finset A}
    (hX : X ⊆ T.nonZeroArrows) :
    (T.corrM X : ℚ) =
      ∑ α ∈ X, (1 - (1 : ℚ) / (T.f α : ℚ)) * (T.interNum {α} (T.nonZeroArrows \ X) : ℚ) := by
  rw [T.corrM_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hne_int : T.f α ≠ 0 := T.mem_nonZeroArrows.mp (hX hα)
  have hne : (T.f α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne_int
  obtain ⟨k, hk⟩ := T.f_dvd_interNum_singleton α (T.nonZeroArrows \ X)
  rw [hk, Int.mul_ediv_cancel_left k hne_int]
  push_cast
  field_simp

/-- Singleton formula for the multiplicity correction term:
$\mathfrak{M}(\mathcal{T}, \{\alpha\}) = (f(\alpha) - 1) p(\alpha, e_\alpha)$ for
$\alpha \in \mathcal{A} \setminus \mathcal{A}_0$. -/
theorem corrM_singleton (T : DecoratedTree V A) {α : A} (hα : α ∈ T.nonZeroArrows) :
    T.corrM {α} = (T.f α - 1) * T.pVal (.inr α) (T.arrowEdge α) := by
  classical
  rw [T.corrM_def, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
    ← T.arrowInterNum_def, T.arrowInterNum_eq_f_mul_pVal_arrowEdge,
    Int.mul_ediv_cancel_left _ (T.mem_nonZeroArrows.mp hα)]

/-- Singleton formula for $\mathfrak{M}(\mathcal{T}, \{\alpha\})$ using an explicit incident
vertex $v$ adjacent to $\alpha$. -/
theorem corrM_singleton_of_adj (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.corrM {α} = (T.f α - 1) * T.pVal (.inr α) s(.inl v, .inr α) := by
  have he : T.arrowEdge α = s(.inl v, .inr α) := by
    rw [T.arrowEdge_def, (T.arrowNeighbor_spec α).2 (.inl v) hadj.symm, Sym2.eq_swap]
  rw [T.corrM_singleton hα, he]

/-- Rational singleton formula:
$(\mathfrak{M}(\mathcal{T}, \{\alpha\}) : \mathbb{Q}) = (1 - 1 / f(\alpha)) I(\alpha)$ for
$\alpha \in \mathcal{A} \setminus \mathcal{A}_0$. -/
theorem cast_corrM_singleton_rat (T : DecoratedTree V A) {α : A} (hα : α ∈ T.nonZeroArrows) :
    (T.corrM {α} : ℚ) = (1 - (1 : ℚ) / (T.f α : ℚ)) * (T.arrowInterNum α : ℚ) := by
  classical
  rw [T.cast_corrM_rat (Finset.singleton_subset_iff.mpr hα), Finset.sum_singleton,
    Finset.sdiff_singleton_eq_erase, ← T.arrowInterNum_def]

end CorrM

/-! ### Path, multiplicity, and arrow-splitting identities -/

section SplitIdentities

variable {V A : Type u} [Fintype V] [Fintype A]

/-- At an arrow $\alpha$, the directional invariant $p(\alpha, e_\alpha)$ along its unique
incident edge equals the multiplicity $\mathrm{mult}(\alpha)$. -/
theorem pVal_arrowEdge_eq_mult {W B : Type u} [Fintype W] [Fintype B]
    (T : DecoratedTree W B) (α : B) :
    T.pVal (.inr α) (T.arrowEdge α) = T.mult (.inr α) := by
  classical
  rw [T.pVal_def, T.mult_def]
  refine Finset.sum_bij (fun β _ ↦ ⟨β.1, T.ne_inr_of_mem_arrowDir β.2⟩)
    (fun β _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact (T.mem_arrowDir.mp β.2).1)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    (fun β hβ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
      refine ⟨⟨β.1, T.mem_arrowDir.mpr ⟨hβ, ?_⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hnil : ¬(T.uniquePath (.inr α) (.inr β.1)).Nil := SimpleGraph.Walk.not_nil_of_ne β.2
      have hsnd : (T.uniquePath (.inr α) (.inr β.1)).snd = T.arrowNeighbor α :=
        T.adj_inr_iff.mp ((T.uniquePath (.inr α) (.inr β.1)).adj_snd hnil)
      rw [T.arrowEdge_def, ← hsnd]
      exact (T.uniquePath (.inr α) (.inr β.1)).edge_firstDart hnil ▸
        List.mem_map_of_mem ((T.uniquePath (.inr α) (.inr β.1)).firstDart_mem_darts hnil))
    (fun β _ ↦ by rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul])

/-- For any cell $x \neq \alpha$, the unique edge $s(v, \alpha)$ incident to $\alpha$ lies on
the unique path from $x$ to $\alpha$. -/
theorem mem_edges_uniquePath_of_adj_inr {W B : Type u} [Fintype W] [Fintype B]
    (T : DecoratedTree W B) {x : W ⊕ B} {v : W} {α : B}
    (hne : x ≠ .inr α) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    s(.inl v, .inr α) ∈ (T.uniquePath x (.inr α)).edges := by
  have hrev_not_nil : ¬(T.uniquePath x (.inr α)).reverse.Nil :=
    SimpleGraph.Walk.not_nil_of_ne hne.symm
  cases hr : (T.uniquePath x (.inr α)).reverse with
  | nil => exact (hrev_not_nil (hr ▸ SimpleGraph.Walk.Nil.nil)).elim
  | @cons _ w _ hadj_w q =>
    have hw : w = .inl v :=
      ((T.arrowNeighbor_spec α).2 w hadj_w).trans
        ((T.arrowNeighbor_spec α).2 (.inl v) hadj.symm).symm
    have hmem_r : s(.inr α, w) ∈ (T.uniquePath x (.inr α)).reverse.edges := by
      rw [hr, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
    rw [hw, SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hmem_r
    exact hmem_r

/-- Generic comparison of `pathBigQ` across an injective graph homomorphism that bijects
neighbors and preserves `adjDec` at `u` as well as membership of incident edges in the paths. -/
theorem pathBigQ_eq_of_hom {W B W₁ B₁ : Type u} [Fintype W] [Fintype B]
    [Fintype W₁] [Fintype B₁] {T : DecoratedTree W B} {T₁ : DecoratedTree W₁ B₁}
    (e : T.graph →g T₁.graph) (he_inj : Function.Injective e)
    {x y : W ⊕ B} {x₁ y₁ : W₁ ⊕ B₁} (p : T.graph.Walk x y) (p₁ : T₁.graph.Walk x₁ y₁)
    (u : W ⊕ B)
    (hadj_bij : ∀ {z₁ : W₁ ⊕ B₁} (hz₁ : T₁.graph.Adj (e u) z₁),
      ∃ (z : W ⊕ B) (hz : T.graph.Adj u z), e z = z₁ ∧ T₁.adjDec hz₁ = T.adjDec hz)
    (hedge : ∀ z : W ⊕ B, s(e u, e z) ∈ p₁.edges ↔ s(u, z) ∈ p.edges) :
    T₁.pathBigQ p₁ (e u) = T.pathBigQ p u := by
  classical
  rw [T₁.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]; symm
  refine Finset.prod_bij (fun z _ ↦ ⟨e z.1, e.map_rel z.2⟩)
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact mt (hedge z.1).mp hz)
    (fun _ _ _ _ h ↦ Subtype.ext (he_inj (congrArg Subtype.val h)))
    (fun z₁ hz₁ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁
      obtain ⟨z, hz, hz_eq, _⟩ := hadj_bij z₁.2
      refine ⟨⟨z, hz⟩, ?_, Subtype.ext hz_eq⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact mt (hedge z).mpr (by rwa [hz_eq]))
    (fun z _ ↦ by
      obtain ⟨z', _, hz'_eq, hdec⟩ := hadj_bij (e.map_rel z.2)
      obtain rfl : z' = z.1 := he_inj hz'_eq
      exact hdec.symm)

/-! #### Partition of nonzero arrows in `T.splitLeft hadj` -/

/-- Lift a surviving nonzero arrow `β ≠ α` to `T.CutArrow (.inl v) (.inr α)`. -/
noncomputable def splitOldArrow [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (β : { β : A // β ∈ T.nonZeroArrows.erase α }) :
    T.CutArrow (.inl v) (.inr α) :=
  ⟨β.1, (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β.1).mpr (Finset.mem_erase.mp β.2).1⟩

@[simp] theorem splitOldArrow_val [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (β : { β : A // β ∈ T.nonZeroArrows.erase α }) :
    (T.splitOldArrow hadj β).1 = β.1 := by rfl

/-- Embedding of surviving nonzero arrows `β ≠ α` into the arrows of `T.splitLeft hadj`. -/
noncomputable def splitOldEmb [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    { β : A // β ∈ T.nonZeroArrows.erase α } ↪
      T.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin (T.splitDegree hadj)) :=
  ⟨fun β ↦ .inl (T.splitOldArrow hadj β), fun _ _ h ↦ by
    have h' : T.splitOldArrow hadj _ = T.splitOldArrow hadj _ := Sum.inl.inj h
    exact Subtype.ext (congrArg (fun c : T.CutArrow (.inl v) (.inr α) ↦ c.1) h')⟩

/-- Embedding of the newly created unit arrows `Fin (T.splitDegree hadj)` into the arrows of
`T.splitLeft hadj`. -/
noncomputable def splitNewEmb (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    Fin (T.splitDegree hadj) ↪
      T.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin (T.splitDegree hadj)) :=
  ⟨fun j ↦ .inr (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩

/-- Evaluation formula for `DecoratedTree.splitOldEmb`. -/
theorem splitOldEmb_apply [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (β : { β : A // β ∈ T.nonZeroArrows.erase α }) :
    T.splitOldEmb hadj β = .inl (T.splitOldArrow hadj β) := by rfl

/-- Evaluation formula for `DecoratedTree.splitNewEmb`. -/
theorem splitNewEmb_apply (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (j : Fin (T.splitDegree hadj)) :
    T.splitNewEmb hadj j = .inr (.inr j) := by rfl

/-- The old nonzero arrows and new unit arrows in `T.splitLeft hadj` are disjoint. -/
theorem split_nonZeroArrows_disjoint [DecidableEq A] (T : DecoratedTree V A)
    {v : V} {α : A} (hadj : T.graph.Adj (.inl v) (.inr α)) :
    Disjoint ((T.nonZeroArrows.erase α).attach.map (T.splitOldEmb hadj))
      ((Finset.univ : Finset (Fin (T.splitDegree hadj))).map (T.splitNewEmb hadj)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hxA
  obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hxB
  rw [splitOldEmb_apply, splitNewEmb_apply] at hEq
  cases hEq

/-- Decomposition of `(T.splitLeft hadj).nonZeroArrows` as the disjoint union of surviving old
nonzero arrows and newly created unit arrows. -/
theorem split_nonZeroArrows_eq_disjUnion [DecidableEq A] (T : DecoratedTree V A)
    {v : V} {α : A} (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.splitLeft hadj).nonZeroArrows =
      ((T.nonZeroArrows.erase α).attach.map (T.splitOldEmb hadj)).disjUnion
        ((Finset.univ : Finset (Fin (T.splitDegree hadj))).map (T.splitNewEmb hadj))
        (T.split_nonZeroArrows_disjoint hadj) := by
  ext x
  rw [Finset.mem_disjUnion, T.mem_nonZeroArrows_splitLeft_iff hadj]
  constructor
  · rintro (⟨β, rfl, hβ_nz⟩ | ⟨j, rfl⟩)
    · refine Or.inl (Finset.mem_map.mpr ?_)
      have hne : β.1 ≠ α := (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β.1).mp β.2
      exact ⟨⟨β.1, Finset.mem_erase.mpr ⟨hne, hβ_nz⟩⟩, Finset.mem_attach _ _,
        by rw [splitOldEmb_apply]; exact congrArg Sum.inl (Subtype.ext rfl)⟩
    · exact Or.inr (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  · rintro (hxA | hxB)
    · obtain ⟨β, _, rfl⟩ := Finset.mem_map.mp hxA
      exact Or.inl ⟨T.splitOldArrow hadj β, splitOldEmb_apply T hadj β,
        (Finset.mem_erase.mp β.2).2⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hxB
      exact Or.inr ⟨j, rfl⟩

/-! #### Equations `(526e)` and `(dp92)` under arrow splitting -/

private theorem adjBigQ_splitLeft_z_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).adjBigQ (T.splitLeft_adj_z_unitArrow hadj j) =
      T.splitParamX1 hadj * T.splitParamA1 hadj := by
  classical
  let T₁ := T.splitLeft hadj
  have hj := T.splitLeft_adj_z_unitArrow hadj j
  have hbig : T₁.adjBigQ hj = T₁.pathBigQ (.cons hj .nil) (.inl (.inr ())) :=
    (T₁.pathBigQ_start_eq_adjBigQ (p := .cons hj .nil)
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)) (by simp)).symm
  rw [hbig, T₁.pathBigQ_eq_prod_neighbors]
  let S := (Set.toFinite { w : { w // T₁.graph.Adj (.inl (.inr ())) w } |
    s(.inl (.inr ()), w.1) ∉ (SimpleGraph.Walk.cons hj .nil).edges }).toFinset
  let w_anc : { w // T₁.graph.Adj (.inl (.inr ())) w } :=
    ⟨T.splitAnchor hadj, T.splitLeft_adj_z_anchor hadj⟩
  let w_zero : { w // T₁.graph.Adj (.inl (.inr ())) w } :=
    ⟨.inr (.inr (.inl ())), T.splitLeft_adj_z_zeroArrow hadj⟩
  have hanc_mem : w_anc ∈ S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; dsimp only [w_anc]
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact T.splitAnchor_ne_new hadj (.inr j) h2
    · exact Sum.inl_ne_inr h1
  have hzero_mem : w_zero ∈ S.erase w_anc := by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun heq ↦ T.splitAnchor_ne_new hadj (.inl ()) (congrArg Subtype.val heq).symm, ?_⟩
    dsimp only [w_zero]; simp
  rw [← Finset.mul_prod_erase S (fun w ↦ T₁.adjDec w.2) hanc_mem,
    ← Finset.mul_prod_erase (S.erase w_anc) (fun w ↦ T₁.adjDec w.2) hzero_mem,
    T.splitLeft_adjDec_z_anchor hadj, T.splitLeft_adjDec_z_zeroArrow hadj]
  suffices h1 : (∏ w ∈ (S.erase w_anc).erase w_zero, T₁.adjDec w.2) = 1 by rw [h1, mul_one]
  refine Finset.prod_eq_one fun w hw ↦ ?_
  obtain ⟨hw_ne_zero, hw1⟩ := Finset.mem_erase.mp hw
  obtain ⟨hw_ne_anc, _⟩ := Finset.mem_erase.mp hw1
  rcases (T.splitLeft_adj_z_left_iff hadj w.1).mp w.2 with hanc | ⟨⟨⟩ | k, hγ⟩
  · exact (hw_ne_anc (Subtype.ext hanc)).elim
  · exact (hw_ne_zero (Subtype.ext hγ)).elim
  · exact (T₁.adjDec_congr rfl hγ w.2
      (T.splitLeft_adj_z_unitArrow hadj k)).trans (T.splitLeft_adjDec_z_unitArrow hadj k)

private theorem arrowInterNum_splitLeft_unitArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).arrowInterNum (.inr (.inr j)) =
      T.splitParamA1 hadj * T.splitParamA2 hadj := by
  let T₁ := T.splitLeft hadj
  have hj_adj := T.splitLeft_adj_z_unitArrow hadj j
  have hj_nz : (.inr (.inr j) : T.CutArrow (.inl v) (.inr α) ⊕
      (Unit ⊕ Fin (T.splitDegree hadj))) ∈ T₁.nonZeroArrows := by
    rw [T₁.mem_nonZeroArrows, T.splitLeft_f_unitArrow]; exact one_ne_zero
  have hmult :=
    T₁.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hj_adj (T₁.isZeroCell_inl (.inr ()))
  rw [T.mult_splitLeft_z hadj, adjBigQ_splitLeft_z_unitArrow T hadj j,
    T₁.pVal_nonZeroArrow_left hj_nz hj_adj, T.splitLeft_f_unitArrow hadj j,
    T.splitLeft_adjDec_z_unitArrow hadj j, mul_one, one_mul] at hmult
  have hx1 : T.splitParamX1 hadj = -T.splitParamA2 hadj := by
    rw [T.splitParamX1_def hadj,
      ite_eq_right_iff.mpr fun h0 ↦ ((T.splitDegree_nonZeroArrow_pos hα hadj).ne' h0).elim]
  rw [T₁.arrowInterNum_eq_f_mul_pVal hj_adj, T.splitLeft_f_unitArrow hadj j, one_mul]
  rw [hx1] at hmult; linarith

/-- Change in $I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$ under
arrow splitting:
$I(\mathcal{A}_1 \setminus \mathcal{A}_{1,0}, \mathcal{A}_1 \setminus \mathcal{A}_{1,0}) =
I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0) -
a_1 a_2 d(d - 1)$. -/
theorem interNum_splitLeft_nonZeroArrows (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.splitLeft hadj).interNum (T.splitLeft hadj).nonZeroArrows
        (T.splitLeft hadj).nonZeroArrows =
      T.interNum T.nonZeroArrows T.nonZeroArrows -
        T.splitParamA1 hadj * T.splitParamA2 hadj * (T.splitDegree hadj : ℤ) *
          ((T.splitDegree hadj : ℤ) - 1) := by
  classical
  let T₁ := T.splitLeft hadj
  let d := T.splitDegree hadj
  let a₁ := T.splitParamA1 hadj
  let a₂ := T.splitParamA2 hadj
  have hd_pos : 0 < d := T.splitDegree_nonZeroArrow_pos hα hadj
  have hx1 : T.splitParamX1 hadj = -a₂ := by
    rw [T.splitParamX1_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd_pos.ne' h0).elim]
  let fA := T.splitOldEmb hadj
  let fB := T.splitNewEmb hadj
  let 𝔸 := (T.nonZeroArrows.erase α).attach.map fA
  let 𝔹 := (Finset.univ : Finset (Fin d)).map fB
  have hdisj : Disjoint 𝔸 𝔹 := T.split_nonZeroArrows_disjoint hadj
  have hunion : T₁.nonZeroArrows = 𝔸 ∪ 𝔹 := by
    rw [← Finset.disjUnion_eq_union 𝔸 𝔹 hdisj]; exact T.split_nonZeroArrows_eq_disjUnion hadj
  have hAA : T₁.interNum 𝔸 𝔸 =
      T.interNum (T.nonZeroArrows.erase α) (T.nonZeroArrows.erase α) := by
    rw [T₁.interNum_eq_sum_erase, T.interNum_eq_sum_erase, Finset.sum_map,
      ← Finset.sum_attach (T.nonZeroArrows.erase α)]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [show 𝔸.erase (fA β₁) = ((T.nonZeroArrows.erase α).attach.erase β₁).map fA from
      (Finset.map_erase fA _ β₁).symm, Finset.sum_map]
    refine Finset.sum_bij (fun β₂ _ ↦ β₂.1)
      (fun β₂ hβ₂ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hβ₂).1 (Subtype.ext h), β₂.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h),
          Finset.mem_attach _ _⟩, rfl⟩)
      (fun β₂ _ ↦ by
        rw [splitOldEmb_apply, splitOldEmb_apply, T.pathQStar_splitLeft_old_old hadj,
          T.splitLeft_f_inl, T.splitLeft_f_inl, splitOldArrow_val, splitOldArrow_val])
  have hT_split : T.interNum T.nonZeroArrows T.nonZeroArrows =
      T.interNum (T.nonZeroArrows.erase α) (T.nonZeroArrows.erase α) +
        2 * (a₁ * (d : ℤ)) * (a₂ * (d : ℤ)) := by
    have hcov : T.nonZeroArrows = (T.nonZeroArrows.erase α) ∪ {α} := by
      ext β; by_cases h : β = α <;> simp [h, hα]
    conv_lhs => rw [hcov]
    rw [T.interNum_union_self (by simp), T.interNum_singleton_self, add_zero,
      T.interNum_comm (T.nonZeroArrows.erase α) {α}, ← T.arrowInterNum_def,
      T.arrowInterNum_eq_f_mul_pVal hadj, ← T.pVal_nonZeroArrow_left hα hadj,
      ← T.splitParamA1_mul_splitDegree hadj, ← T.splitParamA2_mul_splitDegree hadj]
    ring
  have hBB_single : ∀ j : Fin d, T₁.interNum {fB j} 𝔹 = -a₁ * a₂ * ((d : ℤ) - 1) := by
    intro j
    rw [T₁.interNum_singleton_left,
      show 𝔹.erase (fB j) = ((Finset.univ : Finset (Fin d)).erase j).map fB from
        (Finset.map_erase fB Finset.univ j).symm, Finset.sum_map]
    have hsum : ∑ k ∈ (Finset.univ : Finset (Fin d)).erase j,
        T₁.pathQStar (T₁.uniquePath (.inr (fB j)) (.inr (fB k))) * T₁.f (fB j) * T₁.f (fB k) =
        ∑ _k ∈ (Finset.univ : Finset (Fin d)).erase j, (-a₁ * a₂) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [splitNewEmb_apply, splitNewEmb_apply,
        T.pathQStar_splitLeft_unitArrow_unitArrow hadj (Finset.mem_erase.mp hk).1.symm,
        T.splitLeft_f_unitArrow, T.splitLeft_f_unitArrow, hx1]; ring
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Int.natCast_sub (Nat.succ_le_of_lt hd_pos), Nat.cast_one]
    ring
  have hB_bi : 𝔹 = (Finset.univ : Finset (Fin d)).biUnion (fun j ↦ {fB j}) := by
    ext x; simp only [𝔹, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_singleton]
    exact exists_congr fun _ ↦ eq_comm
  have hBB : T₁.interNum 𝔹 𝔹 = -a₁ * a₂ * (d : ℤ) * ((d : ℤ) - 1) := by
    nth_rw 1 [hB_bi]
    rw [T₁.interNum_biUnion_left _ _ (fun j₁ _ j₂ _ hne ↦ by simp [fB.injective.ne hne]),
      Finset.sum_congr rfl fun j _ ↦ hBB_single j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hAB : T₁.interNum 𝔸 𝔹 = (a₁ * (d : ℤ)) * (a₂ * (d : ℤ)) := by
    rw [T₁.interNum_comm]
    nth_rw 1 [hB_bi]
    rw [T₁.interNum_biUnion_left _ _ (fun j₁ _ j₂ _ hne ↦ by simp [fB.injective.ne hne])]
    have hsingle : ∀ j : Fin d, T₁.interNum {fB j} 𝔸 = a₁ * a₂ * (d : ℤ) := fun j ↦ by
      have htot : T₁.interNum {fB j} T₁.nonZeroArrows = a₁ * a₂ := by
        rw [← T₁.arrowInterNum_eq_interNum_singleton, splitNewEmb_apply]
        exact arrowInterNum_splitLeft_unitArrow T hα hadj j
      rw [hunion, T₁.interNum_union_right _ hdisj, hBB_single j] at htot; linarith
    rw [Finset.sum_congr rfl fun j _ ↦ hsingle j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hunion, T₁.interNum_union_self hdisj, hAA, hAB, hBB]; linarith

/-- Sum of singleton multiplicity correction terms under arrow splitting:
$\sum_{\beta \in \mathcal{A}_1 \setminus \mathcal{A}_{1,0}} \mathfrak{M}(\mathcal{T}_1, \{\beta\})
= (\sum_{\beta \in \mathcal{A} \setminus \mathcal{A}_0} \mathfrak{M}(\mathcal{T}, \{\beta\})) -
\mathfrak{M}(\mathcal{T}, \{\alpha\})$. -/
theorem sum_corrM_splitLeft_nonZeroArrows (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    ∑ β ∈ (T.splitLeft hadj).nonZeroArrows, (T.splitLeft hadj).corrM {β} =
      (∑ β ∈ T.nonZeroArrows, T.corrM {β}) - T.corrM {α} := by
  classical
  let T₁ := T.splitLeft hadj
  rw [T.split_nonZeroArrows_eq_disjUnion hadj, Finset.sum_disjUnion]
  have hB_zero : ∑ β ∈ (Finset.univ : Finset (Fin (T.splitDegree hadj))).map (T.splitNewEmb hadj),
      T₁.corrM {β} = 0 := by
    rw [Finset.sum_map]
    exact Finset.sum_eq_zero fun j _ ↦ T₁.corrM_eq_zero_of_f_eq_one fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp hγ, splitNewEmb_apply]; exact T.splitLeft_f_unitArrow hadj j
  have hA_eq : ∑ β ∈ (T.nonZeroArrows.erase α).attach.map (T.splitOldEmb hadj), T₁.corrM {β} =
      ∑ β ∈ T.nonZeroArrows.erase α, T.corrM {β} := by
    rw [Finset.sum_map, ← Finset.sum_attach (T.nonZeroArrows.erase α)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hβ_nz : β.1 ∈ T.nonZeroArrows := (Finset.mem_erase.mp β.2).2
    have hβ_not : s(.inl v, .inr α) ∉ (T.uniquePath (.inl v) (.inr β.1)).edges :=
      (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β.1).mpr (Finset.mem_erase.mp β.2).1
    have hβ₁_nz : T.splitOldEmb hadj β ∈ T₁.nonZeroArrows := by
      rw [T₁.mem_nonZeroArrows, splitOldEmb_apply, T.splitLeft_f_inl]
      exact T.mem_nonZeroArrows.mp hβ_nz
    rw [T₁.corrM_singleton hβ₁_nz, T.corrM_singleton hβ_nz,
      T₁.pVal_arrowEdge_eq_mult, T.pVal_arrowEdge_eq_mult, splitOldEmb_apply, T.splitLeft_f_inl]
    have hmult := T.mult_splitLeft_liftCell hadj (x := .inr β.1) hβ_not
    rw [T.splitLiftCell_inr] at hmult
    exact congrArg ((T.f β.1 - 1) * ·) hmult
  rw [hB_zero, add_zero, hA_eq, Finset.sum_erase_eq_sub hα]

end SplitIdentities

end DecoratedTree

namespace PseudoRootedTree

section SubTreeHelpers

variable {V A : Type u} [Fintype V] [Fintype A]

/-- In a pseudo-rooted tree, every arrow is adjacent to a vertex (since the root is a vertex and
the unique path from an arrow to the root cannot pass through another arrow). -/
theorem exists_adj_inl_of_arrow (T : PseudoRootedTree V A) (α : A) :
    ∃ v : V, T.tree.graph.Adj (.inl v) (.inr α) := by
  rcases h : T.tree.arrowNeighbor α with v | β
  · exact ⟨v, (h ▸ T.tree.arrowNeighbor_adj α).symm⟩
  · exfalso
    cases hp : T.tree.uniquePath (.inr α) (.inl T.root) with
    | @cons _ w _ hadj_w q =>
      have hw : w = .inr β := h ▸ T.tree.adj_inr_iff.mp hadj_w
      have hmem : Sum.inr β ∈ (T.tree.uniquePath (.inr α) (.inl T.root)).support := by
        rw [hp, SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (hw ▸ q.start_mem_support)
      rcases T.tree.eq_endpoints_of_inr_mem_support (T.tree.uniquePath_isPath _ _) hmem with
        h1 | h2
      · exact (h ▸ T.tree.arrowNeighbor_adj α).ne h1.symm
      · exact Sum.inl_ne_inr h2.symm

/-- In a single-arrow subtree `T_{γ}`, the multiplicity of any zero cell equals the single term
`xVal x (.inl ⟨γ, _⟩)`. -/
theorem mult_subTree_singleton_eq_xVal {W B : Type u} [Fintype W] [Fintype B]
    (T : PseudoRootedTree W B) {γ : B} (hγ : γ ∈ T.tree.nonZeroArrows)
    {x} (hx : x ∈ (T.subTree {γ} (Finset.singleton_subset_iff.mpr hγ)
      (Finset.singleton_nonempty γ)).tree.zeroCells) :
    let S := (T.subTree {γ} (Finset.singleton_subset_iff.mpr hγ)
      (Finset.singleton_nonempty γ)).tree
    S.mult x = S.xVal x (.inl ⟨γ, Finset.mem_singleton_self γ⟩) (by
      intro h
      rw [h, S.mem_zeroCells, S.isZeroCell_inr, S.mem_zeroArrows, T.subTree_f_inl] at hx
      exact T.tree.mem_nonZeroArrows.mp hγ hx) := by
  classical
  intro S
  let γS : { a : B // a ∈ ({γ} : Finset B) } := ⟨γ, Finset.mem_singleton_self γ⟩
  rw [S.mult_eq_sum_nonZeroArrows (S.mem_zeroCells.mp hx)]
  rw [Finset.sum_eq_single (a := ⟨.inl γS, T.inl_mem_nonZeroArrows_subTree _ _ _ γS⟩)]
  · intro a _ hne; exfalso; apply hne; apply Subtype.ext
    obtain ⟨δ, hδ⟩ := (T.mem_nonZeroArrows_subTree_iff _ _ _ a.1).mp a.2
    rw [hδ]; exact congrArg Sum.inl (Subtype.ext (Finset.mem_singleton.mp δ.2))
  · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim

/-- Characterization of vertices in the single-arrow subtree `T_{γ}`. -/
theorem mem_subTreeVert_singleton_iff {W B : Type u} [Fintype W] [Fintype B]
    (T : PseudoRootedTree W B) (γ : B) (w : W) :
    w ∈ { w : W | ∃ a ∈ ({γ} : Finset B),
        Sum.inl w ∈ (T.tree.uniquePath (.inl T.root) (.inr a)).support } ↔
      Sum.inl w ∈ (T.tree.uniquePath (.inl T.root) (.inr γ)).support := by
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left]

end SubTreeHelpers

end PseudoRootedTree

end Papers.arxiv_2409_11559
