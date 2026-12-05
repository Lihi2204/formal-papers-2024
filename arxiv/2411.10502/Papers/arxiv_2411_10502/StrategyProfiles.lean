module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.GameValueDefs

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# History-Dependent Randomized Strategy Profiles and Bellman Optimality

Defines history-dependent randomized strategies `TreeStrategy` on finite `Fin`-indexed trees,
expected winning probabilities `strategyWinProbFirst`, `strategyWinProbSecond`, and
`twoPlayerStrategyWinProbFirst`, and Bellman optimality characterizations
(`strategyWinProbFirst_eq_iff`, `strategyWinProbSecond_eq_iff`,
`twoPlayerStrategyWinProbFirst_eq_optimalWinProb_iff`,
`twoPlayerStrategyWinProbFirst_eq_of_isOptimal`).

## Main declarations

- `componentFinGraph`, `componentFinIso`, `isTree_componentFinGraph`,
  `nonempty_iso_pathGraph_componentFinGraph`: `Fin`-standardized connected components of `U ∖ {x}`
  and path-graph closure under vertex deletion.
- `GameStep`, `TreeStrategy`: game history records and history-dependent randomized strategies.
- `strategyWinProbFirst`, `strategyWinProbSecond`, `strategyWinProbFirst_le`,
  `strategyWinProbSecond_le`, `exists_optimal_treeStrategy`, `strategyWinProbFirst_eq_iff`,
  `strategyWinProbSecond_eq_iff`: strategy win probabilities and Bellman optimality against a
  uniformly random opponent.
- `twoPlayerStrategyWinProbFirst`, `optimalTwoPlayerStrategy`,
  `twoPlayerStrategyWinProbFirst_le_optimalWinProb`,
  `optimalWinProb_le_twoPlayerStrategyWinProbFirst`,
  `twoPlayerStrategyWinProbFirst_eq_optimalWinProb_iff`,
  `twoPlayerStrategyWinProbFirst_eq_of_isOptimal`:
  minimax optimality and Bellman characterizations for two-player strategies.

## Source correspondence

Formalizes the multi-turn strategy profiles and backward-induction optimality framework used in
Theorems 1.1 and 1.2 of Ben Andrews, *Strategies in a misère two-player tree search game*
(`arXiv:2411.10502`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. `Fin`-standardized connected components and path closure -/

/-- Canonical `Fin`-indexed graph on a connected component `C` of `G`. -/
noncomputable def componentFinGraph {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype ↥C] : SimpleGraph (Fin (Fintype.card ↥C)) :=
  C.toSimpleGraph.comap (Fintype.equivFin ↥C).symm.toEmbedding

/-- Canonical graph isomorphism between `C.toSimpleGraph` and `componentFinGraph C`. -/
noncomputable def componentFinIso {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype ↥C] : C.toSimpleGraph ≃g componentFinGraph C where
  toEquiv := Fintype.equivFin ↥C
  map_rel_iff' := by intro a b; simp [componentFinGraph]

/-- Every `Fin`-standardized connected component of a finite tree after vertex deletion is a tree.
-/
theorem isTree_componentFinGraph {V : Type*} {U : SimpleGraph V} (hU : U.IsTree) (x : V)
    (C : (U.induce ({x}ᶜ : Set V)).ConnectedComponent) [Fintype ↥C] :
    (componentFinGraph C).IsTree :=
  (componentFinIso C).isTree_iff.mp (hU.isAcyclic.induce _ |>.isTree_connectedComponent C)

private def sumInrCCIso {W V₁ V₂ : Type} {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (hG₂ : G₂.Preconnected) (ψ : H ≃g G₁ ⊕g G₂) (j : V₂) :
    ((H.connectedComponentMk (ψ.symm (Sum.inr j))).toSimpleGraph) ≃g G₂ := by
  let ψ' : H ≃g G₂ ⊕g G₁ := ψ.trans SimpleGraph.Iso.sumComm
  have hmk : ψ'.connectedComponentEquiv (H.connectedComponentMk (ψ'.symm (Sum.inl j))) =
      (G₂ ⊕g G₁).connectedComponentMk (Sum.inl j) := by
    classical
    change (H.connectedComponentMk (ψ'.symm (Sum.inl j))).map ψ'.toHom = _
    rw [ConnectedComponent.map_mk]
    simp
  let isoEq : (ψ'.connectedComponentEquiv _).toSimpleGraph ≃g
      ((G₂ ⊕g G₁).connectedComponentMk (Sum.inl j)).toSimpleGraph :=
    { toEquiv :=
        { toFun := fun ⟨a, ha⟩ ↦ ⟨a, hmk ▸ ha⟩
          invFun := fun ⟨a, ha⟩ ↦ ⟨a, hmk.symm ▸ ha⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := by intro _ _; rfl }
  have hL : ((G₂ ⊕g G₁).connectedComponentMk (Sum.inl j)).toSimpleGraph ≃g G₂ :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ match x with
            | Sum.inl a => a
            | Sum.inr b => False.elim (SimpleGraph.not_reachable_sum_inl_inr j b
                (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm))
          invFun := fun a ↦ ⟨Sum.inl a, ConnectedComponent.sound
            ((hG₂ a j).map SimpleGraph.Embedding.sumInl.toHom)⟩
          left_inv := fun ⟨x, hx⟩ ↦ match x with
            | Sum.inl _ => rfl
            | Sum.inr b => False.elim (SimpleGraph.not_reachable_sum_inl_inr j b
                (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm))
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        rintro ⟨a₁ | b₁, h₁⟩ ⟨a₂ | b₂, h₂⟩
        · exact @SimpleGraph.sum_adj_inl V₂ V₁ G₂ G₁ a₁ a₂
        · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr j b₂
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₂).symm))
        · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr j b₁
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm))
        · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr j b₁
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm)) }
  exact ((connectedComponentIsoOfIso ψ' _).trans isoEq).trans hL

/-- Any connected component obtained by deleting a vertex from a graph isomorphic to `pathGraph m`
is isomorphic to `pathGraph` on its vertex cardinality. -/
theorem nonempty_iso_pathGraph_componentFinGraph {m : ℕ} {U : SimpleGraph (Fin m)}
    (φ : U ≃g SimpleGraph.pathGraph m) (x : Fin m)
    (C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent) [Fintype ↥C] :
    Nonempty (componentFinGraph C ≃g SimpleGraph.pathGraph (Fintype.card ↥C)) := by
  let ψ := (induceComplIso φ x).trans (pathGraphInduceComplIso m (φ x))
  have hC : C = (U.induce ({x}ᶜ : Set (Fin m))).connectedComponentMk C.out := C.out_eq.symm
  cases hψ : ψ C.out with
  | inl i =>
    have hw : C.out = ψ.symm (Sum.inl i) := (ψ.symm_apply_eq.mpr hψ.symm).symm
    have hiso₀ : C.toSimpleGraph ≃g SimpleGraph.pathGraph (φ x).val := by
      rw [hC, hw]
      exact sumInrCCIso (SimpleGraph.preconnected_pathGraph (φ x).val)
        (ψ.trans SimpleGraph.Iso.sumComm) i
    have hiso₁ : componentFinGraph C ≃g SimpleGraph.pathGraph (φ x).val :=
      (componentFinIso C).symm.trans hiso₀
    have hcard : (φ x).val = Fintype.card ↥C :=
      (Fintype.card_fin (φ x).val).symm.trans (Fintype.card_congr hiso₀.toEquiv.symm)
    refine ⟨hiso₁.trans ⟨finCongr hcard, ?_⟩⟩
    intro a b
    simp [SimpleGraph.pathGraph_adj]
  | inr j =>
    have hw : C.out = ψ.symm (Sum.inr j) := (ψ.symm_apply_eq.mpr hψ.symm).symm
    have hiso₀ : C.toSimpleGraph ≃g SimpleGraph.pathGraph (m - 1 - (φ x).val) := by
      rw [hC, hw]
      exact sumInrCCIso (SimpleGraph.preconnected_pathGraph (m - 1 - (φ x).val)) ψ j
    have hiso₁ : componentFinGraph C ≃g SimpleGraph.pathGraph (m - 1 - (φ x).val) :=
      (componentFinIso C).symm.trans hiso₀
    have hcard : m - 1 - (φ x).val = Fintype.card ↥C :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr hiso₀.toEquiv.symm)
    refine ⟨hiso₁.trans ⟨finCongr hcard, ?_⟩⟩
    intro a b
    simp [SimpleGraph.pathGraph_adj]

/-! ### 2. History-dependent randomized strategies -/

/-- A single turn in a misère tree search game on `Fin`-indexed trees. -/
@[ext]
structure GameStep where
  /-- Number of vertices of the tree at this turn. -/
  size : ℕ
  /-- The tree graph on `Fin size`. -/
  tree : SimpleGraph (Fin size)
  /-- The vertex guessed at this turn. -/
  vertex : Fin size

/-- A history-dependent randomized strategy on finite `Fin`-indexed trees. -/
@[ext]
structure TreeStrategy where
  /-- Probability distribution over vertices chosen at tree `U` after history `hist`. -/
  move : ∀ {m : ℕ} [NeZero m] {U : SimpleGraph (Fin m)}, U.IsTree → List GameStep → PMF (Fin m)

/-- Component-size-weighted continuation average over `Fin`-standardized components after deleting
vertex `x`. -/
noncomputable def finTreeBranchAvg {m : ℕ} {U : SimpleGraph (Fin m)} (hU : U.IsTree)
    (x : Fin m) (cont : ∀ {k : ℕ} [NeZero k] {W : SimpleGraph (Fin k)}, W.IsTree → ℝ) : ℝ :=
  @Finset.sum (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent ℝ _
    (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
      let _ : Fintype ↥C := Fintype.ofFinite _
      ((Fintype.card ↥C : ℝ) / (m : ℝ)) * cont (isTree_componentFinGraph hU x C)

/-- Definitional formula for `finTreeBranchAvg`. -/
theorem finTreeBranchAvg_def {m : ℕ} {U : SimpleGraph (Fin m)} (hU : U.IsTree)
    (x : Fin m) (cont : ∀ {k : ℕ} [NeZero k] {W : SimpleGraph (Fin k)}, W.IsTree → ℝ) :
    finTreeBranchAvg hU x cont =
      @Finset.sum (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent ℝ _
        (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
          let _ : Fintype ↥C := Fintype.ofFinite _
          ((Fintype.card ↥C : ℝ) / (m : ℝ)) * cont (isTree_componentFinGraph hU x C) := rfl

private lemma finTreeBranchAvg_congr {m : ℕ} {U : SimpleGraph (Fin m)} (hU : U.IsTree) (x : Fin m)
    {f g : ∀ {k : ℕ} [NeZero k] {W : SimpleGraph (Fin k)}, W.IsTree → ℝ}
    (hfg : ∀ (C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent) [Fintype ↥C],
      f (isTree_componentFinGraph hU x C) = g (isTree_componentFinGraph hU x C)) :
    finTreeBranchAvg hU x f = finTreeBranchAvg hU x g := by
  unfold finTreeBranchAvg
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  dsimp only
  congr 1
  exact @hfg C (Fintype.ofFinite _)

private lemma finTreeBranchAvg_mono_on {m : ℕ} {U : SimpleGraph (Fin m)} (hU : U.IsTree)
    (x : Fin m) {f g : ∀ {k : ℕ} [NeZero k] {W : SimpleGraph (Fin k)}, W.IsTree → ℝ}
    (hfg : ∀ (C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent) [Fintype ↥C],
      f (isTree_componentFinGraph hU x C) ≤ g (isTree_componentFinGraph hU x C)) :
    finTreeBranchAvg hU x f ≤ finTreeBranchAvg hU x g := by
  unfold finTreeBranchAvg
  refine Finset.sum_le_sum fun C _ ↦ ?_
  dsimp only
  exact mul_le_mul_of_nonneg_left (@hfg C (Fintype.ofFinite _)) (by positivity)

private lemma finTreeBranchAvg_eq_iff {m : ℕ} [NeZero m] {U : SimpleGraph (Fin m)}
    (hU : U.IsTree) (x : Fin m)
    {f g : ∀ {k : ℕ} [NeZero k] {W : SimpleGraph (Fin k)}, W.IsTree → ℝ}
    (hfg : ∀ (C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent) [Fintype ↥C],
      f (isTree_componentFinGraph hU x C) ≤ g (isTree_componentFinGraph hU x C)) :
    finTreeBranchAvg hU x f = finTreeBranchAvg hU x g ↔
      let _ : Fintype (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent := Fintype.ofFinite _
      ∀ C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent,
        let _ : Fintype ↥C := Fintype.ofFinite _
        f (isTree_componentFinGraph hU x C) = g (isTree_componentFinGraph hU x C) := by
  unfold finTreeBranchAvg
  refine @sum_pos_mul_eq_iff _ (Fintype.ofFinite _) _ _ _ (fun C ↦ ?_)
    (fun C ↦ @hfg C (Fintype.ofFinite _))
  let _ : Fintype ↥C := Fintype.ofFinite _
  exact div_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr C.nonempty_supp.to_subtype))
    (Nat.cast_pos.mpr (NeZero.pos m))

private lemma finTreeBranchAvg_eq_moveProbOf {m : ℕ} {U : SimpleGraph (Fin m)}
    (hU : U.IsTree) (x : Fin m)
    (F : ∀ {W : Type} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (hIso : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → F hK₁ = F hK₂) :
    finTreeBranchAvg hU x (fun hC ↦ F hC) = moveProbOf F hU x := by
  unfold finTreeBranchAvg
  rw [moveProbOf_def, Fintype.card_fin]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  dsimp only
  congr 1
  exact @hIso _ _ _ (Fintype.ofFinite _) _ _
    (@isTree_componentFinGraph _ _ hU x C (Fintype.ofFinite _)) _
    (@componentFinIso _ _ C (Fintype.ofFinite _)).symm

/-! ### 3. Exploitative strategy win probabilities and Bellman optimality -/

/-- Simultaneous first- and second-player win-probability pair for strategy `σ` against `R`. -/
noncomputable def strategyWinProbPair (σ : TreeStrategy) (m : ℕ) :
    ∀ [NeZero m] {U : SimpleGraph (Fin m)}, U.IsTree → List GameStep → ℝ × ℝ :=
  Nat.strongRecOn (motive := fun n ↦
    ∀ [NeZero n] {U : SimpleGraph (Fin n)}, U.IsTree → List GameStep → ℝ × ℝ)
    m fun k ih _ {U} hU hist ↦
      let firstVal := ∑ x : Fin k, (σ.move hU hist x).toReal *
        (@Finset.sum (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
            let _ : Fintype ↥C := Fintype.ofFinite _
            ((Fintype.card ↥C : ℝ) / (k : ℝ)) *
              (ih (Fintype.card ↥C)
                (by simpa using card_connectedComponent_induce_compl_lt x C)
                (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist)).2)
      let secondVal := (k : ℝ)⁻¹ * ∑ v : Fin k, ((k : ℝ)⁻¹ +
        (@Finset.sum (U.induce ({v}ᶜ : Set (Fin k))).ConnectedComponent ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
            let _ : Fintype ↥C := Fintype.ofFinite _
            ((Fintype.card ↥C : ℝ) / (k : ℝ)) *
              (ih (Fintype.card ↥C)
                (by simpa using card_connectedComponent_induce_compl_lt v C)
                (isTree_componentFinGraph hU v C) (⟨k, U, v⟩ :: hist)).1))
      (firstVal, secondVal)

private theorem strategyWinProbPair_eq (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbPair σ m hU hist =
      (∑ x : Fin m, (σ.move hU hist x).toReal *
        (@Finset.sum (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
            let _ : Fintype ↥C := Fintype.ofFinite _
            ((Fintype.card ↥C : ℝ) / (m : ℝ)) *
              (strategyWinProbPair σ (Fintype.card ↥C)
                (isTree_componentFinGraph hU x C) (⟨m, U, x⟩ :: hist)).2),
      (m : ℝ)⁻¹ * ∑ v : Fin m, ((m : ℝ)⁻¹ +
        (@Finset.sum (U.induce ({v}ᶜ : Set (Fin m))).ConnectedComponent ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
            let _ : Fintype ↥C := Fintype.ofFinite _
            ((Fintype.card ↥C : ℝ) / (m : ℝ)) *
              (strategyWinProbPair σ (Fintype.card ↥C)
                (isTree_componentFinGraph hU v C) (⟨m, U, v⟩ :: hist)).1))) := by
  dsimp only [strategyWinProbPair, Nat.strongRecOn]
  rw [WellFounded.fix_eq]

/-- Win probability for `X` using `σ` when playing first on `U` with history `hist` against `R`.
-/
noncomputable def strategyWinProbFirst (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) : ℝ :=
  (strategyWinProbPair σ m hU hist).1

/-- Win probability for `X` using `σ` when playing second on `U` with history `hist` against `R`.
-/
noncomputable def strategyWinProbSecond (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) : ℝ :=
  (strategyWinProbPair σ m hU hist).2

/-- One-step Bellman equation for `strategyWinProbFirst`. -/
theorem strategyWinProbFirst_eq (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbFirst σ hU hist = ∑ x : Fin m, (σ.move hU hist x).toReal *
      finTreeBranchAvg hU x (fun hC ↦ strategyWinProbSecond σ hC (⟨m, U, x⟩ :: hist)) := by
  rw [strategyWinProbFirst, strategyWinProbPair_eq]
  rfl

/-- One-step Bellman equation for `strategyWinProbSecond`. -/
theorem strategyWinProbSecond_eq (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbSecond σ hU hist = (m : ℝ)⁻¹ * ∑ v : Fin m, ((m : ℝ)⁻¹ +
      finTreeBranchAvg hU v (fun hC ↦ strategyWinProbFirst σ hC (⟨m, U, v⟩ :: hist))) := by
  rw [strategyWinProbSecond, strategyWinProbPair_eq]
  rfl

private theorem strategyWinProb_le_aux (σ : TreeStrategy) :
    ∀ m : ℕ, ∀ [NeZero m] {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep),
      strategyWinProbFirst σ hU hist ≤ exploitativeFirstProb hU ∧
      strategyWinProbSecond σ hU hist ≤ exploitativeSecondProb hU := by
  intro m
  induction m using Nat.strongRecOn with
  | ind k ih =>
    intro _ U hU hist
    have hcomp : ∀ (x : Fin k) (C : (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent)
        [Fintype ↥C],
        strategyWinProbFirst σ (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist) ≤
          exploitativeFirstProb (isTree_componentFinGraph hU x C) ∧
        strategyWinProbSecond σ (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist) ≤
          exploitativeSecondProb (isTree_componentFinGraph hU x C) :=
      fun x C _ ↦ ih (Fintype.card ↥C)
        (by simpa using card_connectedComponent_induce_compl_lt x C)
        (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist)
    refine ⟨?_, ?_⟩
    · rw [strategyWinProbFirst_eq]
      refine PMF.sum_toReal_mul_le (σ.move hU hist) Finset.univ
        (exploitativeFirstProb_nonneg hU) fun x _ ↦ ?_
      refine le_trans ?_ (exploitativeMoveProb_le hU x)
      rw [exploitativeMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x _
        exploitativeSecondProb_iso]
      exact finTreeBranchAvg_mono_on hU x fun C _ ↦ (hcomp x C).2
    · let instCC : ∀ v : Fin k, Fintype (U.induce ({v}ᶜ : Set (Fin k))).ConnectedComponent :=
        fun _ ↦ Fintype.ofFinite _
      let instSupp : ∀ (v : Fin k) {C : (U.induce ({v}ᶜ : Set (Fin k))).ConnectedComponent},
          Fintype ↥C := fun v C ↦ @Fintype.ofFinite ↥C Subtype.finite
      rw [strategyWinProbSecond_eq, @exploitativeSecondProb_eq _ _ U hU instCC instSupp]
      simp_rw [← moveProbOf_eq exploitativeFirstProb hU, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ add_le_add_right ?_ _)
        (inv_nonneg.mpr (Nat.cast_nonneg k))
      rw [← finTreeBranchAvg_eq_moveProbOf hU v _ exploitativeFirstProb_iso]
      exact finTreeBranchAvg_mono_on hU v fun C _ ↦ (hcomp v C).1

/-- No strategy `σ` can exceed `exploitativeFirstProb hU` when playing first against `R`. -/
theorem strategyWinProbFirst_le (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbFirst σ hU hist ≤ exploitativeFirstProb hU :=
  (strategyWinProb_le_aux σ m hU hist).1

/-- No strategy `σ` can exceed `exploitativeSecondProb hU` when playing second against `R`. -/
theorem strategyWinProbSecond_le (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbSecond σ hU hist ≤ exploitativeSecondProb hU :=
  (strategyWinProb_le_aux σ m hU hist).2

/-- Existence of a deterministic Markovian `TreeStrategy` achieving `exploitativeFirstProb` and
`exploitativeSecondProb` on all finite trees. -/
theorem exists_optimal_treeStrategy :
    ∃ σ : TreeStrategy,
      (∀ {m : ℕ} [NeZero m] {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep),
        ∃ x : Fin m, σ.move hU hist = PMF.pure x) ∧
      (∀ {m : ℕ} [NeZero m] {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep),
        strategyWinProbFirst σ hU hist = exploitativeFirstProb hU ∧
        strategyWinProbSecond σ hU hist = exploitativeSecondProb hU) := by
  let optChoice : ∀ {m : ℕ} [NeZero m] {U : SimpleGraph (Fin m)}, U.IsTree → Fin m :=
    fun hU ↦ Classical.choose (exists_isOptimalExploitativeMove hU)
  let σ : TreeStrategy := ⟨fun hU _ ↦ PMF.pure (optChoice hU)⟩
  refine ⟨σ, fun hU hist ↦ ⟨optChoice hU, rfl⟩, fun {m} _ {U} hU hist ↦ ?_⟩
  induction m using Nat.strongRecOn generalizing hist with
  | ind k ih =>
    have hcomp : ∀ (x : Fin k) (C : (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent)
        [Fintype ↥C],
        strategyWinProbFirst σ (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist) =
          exploitativeFirstProb (isTree_componentFinGraph hU x C) ∧
        strategyWinProbSecond σ (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist) =
          exploitativeSecondProb (isTree_componentFinGraph hU x C) :=
      fun x C _ ↦ @ih (Fintype.card ↥C)
        (by simpa using card_connectedComponent_induce_compl_lt x C)
        (instNeZeroCardSupp C) (componentFinGraph C) (isTree_componentFinGraph hU x C)
        (⟨k, U, x⟩ :: hist)
    refine ⟨?_, ?_⟩
    · rw [strategyWinProbFirst_eq]
      have hpure : ∀ x : Fin k, (σ.move hU hist x).toReal =
          if x = optChoice hU then 1 else 0 := fun x ↦ by
        simp only [σ, PMF.pure_apply]
        split_ifs <;> simp
      simp_rw [hpure, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
      rw [← Classical.choose_spec (exists_isOptimalExploitativeMove hU), exploitativeMoveProb_def,
        ← finTreeBranchAvg_eq_moveProbOf hU (optChoice hU) _ exploitativeSecondProb_iso]
      exact finTreeBranchAvg_congr hU (optChoice hU) fun C _ ↦ (hcomp (optChoice hU) C).2
    · let instCC : ∀ v : Fin k, Fintype (U.induce ({v}ᶜ : Set (Fin k))).ConnectedComponent :=
        fun _ ↦ Fintype.ofFinite _
      let instSupp : ∀ (v : Fin k) {C : (U.induce ({v}ᶜ : Set (Fin k))).ConnectedComponent},
          Fintype ↥C := fun v C ↦ @Fintype.ofFinite ↥C Subtype.finite
      rw [strategyWinProbSecond_eq, @exploitativeSecondProb_eq _ _ U hU instCC instSupp]
      simp_rw [← moveProbOf_eq exploitativeFirstProb hU, Fintype.card_fin]
      refine congrArg ((k : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun v _ ↦ congrArg ((k : ℝ)⁻¹ + ·) ?_)
      rw [← finTreeBranchAvg_eq_moveProbOf hU v _ exploitativeFirstProb_iso]
      exact finTreeBranchAvg_congr hU v fun C _ ↦ (hcomp v C).1

/-- Bellman optimality characterization for `strategyWinProbFirst`. -/
theorem strategyWinProbFirst_eq_iff (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbFirst σ hU hist = exploitativeFirstProb hU ↔
      ∀ x ∈ (σ.move hU hist).support,
        IsOptimalExploitativeMove hU x ∧
          let _ : Fintype (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent := Fintype.ofFinite _
          ∀ C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent,
            let _ : Fintype ↥C := Fintype.ofFinite _
            strategyWinProbSecond σ (isTree_componentFinGraph hU x C) (⟨m, U, x⟩ :: hist) =
              exploitativeSecondProb (isTree_componentFinGraph hU x C) := by
  let val : Fin m → ℝ := fun x ↦
    finTreeBranchAvg hU x (fun hC ↦ strategyWinProbSecond σ hC (⟨m, U, x⟩ :: hist))
  have hvalLe : ∀ x : Fin m, val x ≤ exploitativeFirstProb hU := fun x ↦ by
    refine le_trans ?_ (exploitativeMoveProb_le hU x)
    rw [exploitativeMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x _
      exploitativeSecondProb_iso]
    exact finTreeBranchAvg_mono_on hU x fun C _ ↦ strategyWinProbSecond_le σ _ _
  rw [strategyWinProbFirst_eq, pmf_sum_mul_eq_iff (σ.move hU hist) hvalLe]
  refine forall₂_congr fun x _ ↦ ?_
  have hsumLe : val x ≤ exploitativeMoveProb hU x := by
    rw [exploitativeMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x _
      exploitativeSecondProb_iso]
    exact finTreeBranchAvg_mono_on hU x fun C _ ↦ strategyWinProbSecond_le σ _ _
  have hsplit : val x = exploitativeFirstProb hU ↔
      exploitativeMoveProb hU x = exploitativeFirstProb hU ∧ val x = exploitativeMoveProb hU x :=
    ⟨fun h ↦ ⟨le_antisymm (exploitativeMoveProb_le hU x) (h ▸ hsumLe),
      h.trans (le_antisymm (exploitativeMoveProb_le hU x) (h ▸ hsumLe)).symm⟩,
     fun ⟨h1, h2⟩ ↦ h2.trans h1⟩
  rw [hsplit, isOptimalExploitativeMove_iff]
  refine and_congr Iff.rfl ?_
  rw [exploitativeMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x _
    exploitativeSecondProb_iso]
  exact finTreeBranchAvg_eq_iff hU x fun C _ ↦ strategyWinProbSecond_le σ _ _

/-- Bellman optimality characterization for `strategyWinProbSecond`. -/
theorem strategyWinProbSecond_eq_iff (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    strategyWinProbSecond σ hU hist = exploitativeSecondProb hU ↔
      ∀ v : Fin m,
        let _ : Fintype (U.induce ({v}ᶜ : Set (Fin m))).ConnectedComponent := Fintype.ofFinite _
        ∀ C : (U.induce ({v}ᶜ : Set (Fin m))).ConnectedComponent,
          let _ : Fintype ↥C := Fintype.ofFinite _
          strategyWinProbFirst σ (isTree_componentFinGraph hU v C) (⟨m, U, v⟩ :: hist) =
            exploitativeFirstProb (isTree_componentFinGraph hU v C) := by
  let instCC : ∀ v : Fin m, Fintype (U.induce ({v}ᶜ : Set (Fin m))).ConnectedComponent :=
    fun _ ↦ Fintype.ofFinite _
  let instSupp : ∀ (v : Fin m) {C : (U.induce ({v}ᶜ : Set (Fin m))).ConnectedComponent},
      Fintype ↥C := fun v C ↦ @Fintype.ofFinite ↥C Subtype.finite
  rw [strategyWinProbSecond_eq, @exploitativeSecondProb_eq _ _ U hU instCC instSupp]
  have hrhs : ∀ v : Fin m,
      (∑ C : (U.induce ({v}ᶜ : Set (Fin m))).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) / (Fintype.card (Fin m) : ℝ)) *
          exploitativeFirstProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C)) =
      finTreeBranchAvg hU v (fun hC ↦ exploitativeFirstProb hC) := fun v ↦ by
    rw [← moveProbOf_eq exploitativeFirstProb hU v,
      finTreeBranchAvg_eq_moveProbOf hU v _ exploitativeFirstProb_iso]
  simp_rw [hrhs, Fintype.card_fin]
  rw [mul_left_cancel_iff_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m)))]
  have houterLe : ∀ v : Fin m,
      ((m : ℝ)⁻¹ + finTreeBranchAvg hU v (fun hC ↦ strategyWinProbFirst σ hC (⟨m, U, v⟩ :: hist))) ≤
      ((m : ℝ)⁻¹ + finTreeBranchAvg hU v (fun hC ↦ exploitativeFirstProb hC)) := fun v ↦ by
    gcongr
    exact finTreeBranchAvg_mono_on hU v fun C _ ↦ strategyWinProbFirst_le σ _ _
  have houter := sum_pos_mul_eq_iff (fun _ : Fin m ↦ zero_lt_one) houterLe
  simp only [one_mul] at houter
  rw [houter]
  refine forall_congr' fun v ↦ ?_
  rw [add_left_cancel_iff]
  exact finTreeBranchAvg_eq_iff hU v fun C _ ↦ strategyWinProbFirst_le σ _ _

/-! ### 4. Two-player strategy win probabilities and minimax optimality -/

/-- First-player winning probability in `MS(U)` when player 1 uses `σ₁` and player 2 uses `σ₂`.
-/
noncomputable def twoPlayerStrategyWinProbFirst (σ₁ σ₂ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) : ℝ :=
  (Nat.strongRecOn (motive := fun n ↦
    ∀ (τ₁ τ₂ : TreeStrategy) [NeZero n] {W : SimpleGraph (Fin n)},
      W.IsTree → List GameStep → ℝ)
    m fun k ih τ₁ τ₂ _ {W} hW hhist ↦
      ∑ x : Fin k, (τ₁.move hW hhist x).toReal *
        (@Finset.sum (W.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
            let _ : Fintype ↥C := Fintype.ofFinite _
            ((Fintype.card ↥C : ℝ) / (k : ℝ)) *
              (1 - ih (Fintype.card ↥C)
                (by simpa using card_connectedComponent_induce_compl_lt x C)
                τ₂ τ₁ (isTree_componentFinGraph hW x C) (⟨k, W, x⟩ :: hhist))))
    σ₁ σ₂ hU hist

/-- One-step Bellman equation for `twoPlayerStrategyWinProbFirst`. -/
theorem twoPlayerStrategyWinProbFirst_eq (σ₁ σ₂ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ σ₂ hU hist =
      ∑ x : Fin m, (σ₁.move hU hist x).toReal *
        finTreeBranchAvg hU x
          (fun hC ↦ 1 - twoPlayerStrategyWinProbFirst σ₂ σ₁ hC (⟨m, U, x⟩ :: hist)) := by
  dsimp only [twoPlayerStrategyWinProbFirst, Nat.strongRecOn]
  rw [WellFounded.fix_eq]
  rfl

/-- Canonical deterministic Markovian minimax-optimal strategy for two-player play. -/
noncomputable def optimalTwoPlayerStrategy : TreeStrategy where
  move hU _ := PMF.pure (Classical.choose (exists_isOptimalTwoPlayerMove hU))

private theorem twoPlayerStrategyWinProb_bellman :
    ∀ m : ℕ, ∀ [NeZero m] {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep),
      (∀ σ₁ : TreeStrategy,
        twoPlayerStrategyWinProbFirst σ₁ optimalTwoPlayerStrategy hU hist ≤ optimalWinProb hU) ∧
      (∀ σ₂ : TreeStrategy,
        optimalWinProb hU ≤ twoPlayerStrategyWinProbFirst optimalTwoPlayerStrategy σ₂ hU hist) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind k ih =>
    intro _ U hU hist
    have hcomp : ∀ (x : Fin k) (C : (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent)
        [Fintype ↥C],
        (∀ σ₁ : TreeStrategy,
          twoPlayerStrategyWinProbFirst σ₁ optimalTwoPlayerStrategy
            (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist) ≤
          optimalWinProb (isTree_componentFinGraph hU x C)) ∧
        (∀ σ₂ : TreeStrategy,
          optimalWinProb (isTree_componentFinGraph hU x C) ≤
          twoPlayerStrategyWinProbFirst optimalTwoPlayerStrategy σ₂
            (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist)) :=
      fun x C _ ↦ ih (Fintype.card ↥C)
        (by simpa using card_connectedComponent_induce_compl_lt x C)
        (isTree_componentFinGraph hU x C) (⟨k, U, x⟩ :: hist)
    have hoptIso : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
        {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
        K₁ ≃g K₂ → (1 - optimalWinProb hK₁) = (1 - optimalWinProb hK₂) :=
      fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]
    refine ⟨fun σ₁ ↦ ?_, fun σ₂ ↦ ?_⟩
    · rw [twoPlayerStrategyWinProbFirst_eq]
      refine PMF.sum_toReal_mul_le (σ₁.move hU hist) Finset.univ
        (optimalWinProb_nonneg hU) fun x _ ↦ ?_
      refine le_trans ?_ (optimalMoveProb_le_optimalWinProb hU x)
      rw [optimalMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x
        (fun hK ↦ 1 - optimalWinProb hK) hoptIso]
      exact finTreeBranchAvg_mono_on hU x fun C _ ↦ sub_le_sub_left ((hcomp x C).2 σ₁) 1
    · rw [twoPlayerStrategyWinProbFirst_eq]
      let xStar := Classical.choose (exists_isOptimalTwoPlayerMove hU)
      have hpure : ∀ x : Fin k, (optimalTwoPlayerStrategy.move hU hist x).toReal =
          if x = xStar then 1 else 0 := fun x ↦ by
        simp only [optimalTwoPlayerStrategy, xStar, PMF.pure_apply]
        split_ifs <;> simp
      simp_rw [hpure, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
      rw [← Classical.choose_spec (exists_isOptimalTwoPlayerMove hU), optimalMoveProb_def,
        ← finTreeBranchAvg_eq_moveProbOf hU xStar (fun hK ↦ 1 - optimalWinProb hK) hoptIso]
      exact finTreeBranchAvg_mono_on hU xStar fun C _ ↦ sub_le_sub_left ((hcomp xStar C).1 σ₂) 1

/-- Bellman upper bound against `optimalTwoPlayerStrategy`. -/
theorem twoPlayerStrategyWinProbFirst_le_optimalWinProb (σ₁ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ optimalTwoPlayerStrategy hU hist ≤ optimalWinProb hU :=
  (twoPlayerStrategyWinProb_bellman m hU hist).1 σ₁

/-- Bellman lower bound for `optimalTwoPlayerStrategy`. -/
theorem optimalWinProb_le_twoPlayerStrategyWinProbFirst (σ₂ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    optimalWinProb hU ≤ twoPlayerStrategyWinProbFirst optimalTwoPlayerStrategy σ₂ hU hist :=
  (twoPlayerStrategyWinProb_bellman m hU hist).2 σ₂

/-- Bellman characterization for a first-player strategy `σ₁` to achieve `optimalWinProb hU`
against `optimalTwoPlayerStrategy`. -/
theorem twoPlayerStrategyWinProbFirst_eq_optimalWinProb_iff (σ₁ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ optimalTwoPlayerStrategy hU hist = optimalWinProb hU ↔
      ∀ x ∈ (σ₁.move hU hist).support,
        IsOptimalTwoPlayerMove hU x ∧
          let _ : Fintype (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent := Fintype.ofFinite _
          ∀ C : (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent,
            let _ : Fintype ↥C := Fintype.ofFinite _
            twoPlayerStrategyWinProbFirst optimalTwoPlayerStrategy σ₁
              (isTree_componentFinGraph hU x C) (⟨m, U, x⟩ :: hist) =
              optimalWinProb (isTree_componentFinGraph hU x C) := by
  let val : Fin m → ℝ := fun x ↦ finTreeBranchAvg hU x
    (fun hC ↦ 1 - twoPlayerStrategyWinProbFirst optimalTwoPlayerStrategy σ₁ hC (⟨m, U, x⟩ :: hist))
  have hoptIso : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → (1 - optimalWinProb hK₁) = (1 - optimalWinProb hK₂) :=
    fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]
  have hsumLe : ∀ x : Fin m, val x ≤ optimalMoveProb hU x := fun x ↦ by
    rw [optimalMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x
      (fun hK ↦ 1 - optimalWinProb hK) hoptIso]
    exact finTreeBranchAvg_mono_on hU x fun C _ ↦
      sub_le_sub_left (optimalWinProb_le_twoPlayerStrategyWinProbFirst σ₁ _ _) 1
  have hvalLe : ∀ x : Fin m, val x ≤ optimalWinProb hU := fun x ↦
    (hsumLe x).trans (optimalMoveProb_le_optimalWinProb hU x)
  rw [twoPlayerStrategyWinProbFirst_eq, pmf_sum_mul_eq_iff (σ₁.move hU hist) hvalLe]
  refine forall₂_congr fun x _ ↦ ?_
  have hsplit : val x = optimalWinProb hU ↔
      optimalMoveProb hU x = optimalWinProb hU ∧ val x = optimalMoveProb hU x :=
    ⟨fun h ↦ ⟨le_antisymm (optimalMoveProb_le_optimalWinProb hU x) (h ▸ hsumLe x),
      h.trans (le_antisymm (optimalMoveProb_le_optimalWinProb hU x) (h ▸ hsumLe x)).symm⟩,
     fun ⟨h1, h2⟩ ↦ h2.trans h1⟩
  rw [hsplit, isOptimalTwoPlayerMove_iff]
  refine and_congr Iff.rfl ?_
  rw [optimalMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hU x
    (fun hK ↦ 1 - optimalWinProb hK) hoptIso]
  refine (finTreeBranchAvg_eq_iff hU x fun C _ ↦
    sub_le_sub_left (optimalWinProb_le_twoPlayerStrategyWinProbFirst σ₁ _ _) 1).trans ?_
  let _ : Fintype (U.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent := Fintype.ofFinite _
  refine forall_congr' fun C ↦ ?_
  dsimp only
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When both players restrict support to optimal moves on a deletion-closed class `P` of finite
trees, the first player achieves `optimalWinProb hU`. -/
theorem twoPlayerStrategyWinProbFirst_eq_of_isOptimal_on_class
    {P : ∀ {m : ℕ} {_W : SimpleGraph (Fin m)}, Prop}
    (hP_closed : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)},
      @P m W → ∀ (x : Fin m) (C : (W.induce ({x}ᶜ : Set (Fin m))).ConnectedComponent) [Fintype ↥C],
        @P (Fintype.card ↥C) (componentFinGraph C))
    {σ₁ σ₂ : TreeStrategy}
    (hσ₁ : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)} (hW : W.IsTree),
      @P m W → ∀ (hhist : List GameStep) (x : Fin m),
        x ∈ (σ₁.move hW hhist).support → IsOptimalTwoPlayerMove hW x)
    (hσ₂ : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)} (hW : W.IsTree),
      @P m W → ∀ (hhist : List GameStep) (x : Fin m),
        x ∈ (σ₂.move hW hhist).support → IsOptimalTwoPlayerMove hW x)
    {n : ℕ} [NeZero n] {U : SimpleGraph (Fin n)} (hU : U.IsTree) (hPU : @P n U)
    (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ σ₂ hU hist = optimalWinProb hU := by
  have hmain : ∀ k : ℕ, ∀ [NeZero k] {W : SimpleGraph (Fin k)} (hW : W.IsTree), @P k W →
      ∀ {τ₁ τ₂ : TreeStrategy},
        (∀ {m : ℕ} [NeZero m] {K : SimpleGraph (Fin m)} (hK : K.IsTree),
          @P m K → ∀ (hhist : List GameStep) (x : Fin m),
            x ∈ (τ₁.move hK hhist).support → IsOptimalTwoPlayerMove hK x) →
        (∀ {m : ℕ} [NeZero m] {K : SimpleGraph (Fin m)} (hK : K.IsTree),
          @P m K → ∀ (hhist : List GameStep) (x : Fin m),
            x ∈ (τ₂.move hK hhist).support → IsOptimalTwoPlayerMove hK x) →
        ∀ (hhist : List GameStep),
          twoPlayerStrategyWinProbFirst τ₁ τ₂ hW hhist = optimalWinProb hW := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro _ W hW hPW τ₁ τ₂ hτ₁ hτ₂ hhist
      have hoptIso : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
          {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
          K₁ ≃g K₂ → (1 - optimalWinProb hK₁) = (1 - optimalWinProb hK₂) :=
        fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]
      have hbranch : ∀ x : Fin k,
          finTreeBranchAvg hW x
            (fun hC ↦ 1 - twoPlayerStrategyWinProbFirst τ₂ τ₁ hC (⟨k, W, x⟩ :: hhist)) =
            optimalMoveProb hW x := fun x ↦ by
        rw [optimalMoveProb_def, ← finTreeBranchAvg_eq_moveProbOf hW x
          (fun hK ↦ 1 - optimalWinProb hK) hoptIso]
        refine finTreeBranchAvg_congr hW x fun C _ ↦ ?_
        have hrec := @ih (Fintype.card ↥C)
          (by simpa using card_connectedComponent_induce_compl_lt x C)
          (instNeZeroCardSupp C) (componentFinGraph C) (isTree_componentFinGraph hW x C)
          (hP_closed hPW x C) τ₂ τ₁ hτ₂ hτ₁ (⟨k, W, x⟩ :: hhist)
        rw [hrec]
      rw [twoPlayerStrategyWinProbFirst_eq]
      simp_rw [hbranch]
      exact (pmf_sum_mul_eq_iff (τ₁.move hW hhist) (optimalMoveProb_le_optimalWinProb hW)).mpr
        fun x hx ↦ isOptimalTwoPlayerMove_iff hW x |>.mp (hτ₁ hW hPW hhist x hx)
  exact hmain n hU hPU hσ₁ hσ₂ hist

/-- When both players support only optimal moves across all finite trees, player 1 achieves
`optimalWinProb hU`. -/
theorem twoPlayerStrategyWinProbFirst_eq_of_isOptimal {σ₁ σ₂ : TreeStrategy}
    (hσ₁ : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)} (hW : W.IsTree)
      (hhist : List GameStep) (x : Fin m),
      x ∈ (σ₁.move hW hhist).support → IsOptimalTwoPlayerMove hW x)
    (hσ₂ : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)} (hW : W.IsTree)
      (hhist : List GameStep) (x : Fin m),
      x ∈ (σ₂.move hW hhist).support → IsOptimalTwoPlayerMove hW x)
    {n : ℕ} [NeZero n] {U : SimpleGraph (Fin n)} (hU : U.IsTree) (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ σ₂ hU hist = optimalWinProb hU :=
  twoPlayerStrategyWinProbFirst_eq_of_isOptimal_on_class (P := fun {_} {_} ↦ True)
    (fun _ _ _ ↦ trivial) (fun hW _ ↦ hσ₁ hW) (fun hW _ ↦ hσ₂ hW) hU trivial hist

end Papers.arxiv_2411_10502
