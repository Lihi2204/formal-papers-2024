module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.WalkTreeBijection

/-!
# Maximal Walk-Tree Enumeration, Multiplicity Sum, and Small-Order Polynomials

This module proves the exact maximal walk-tree counts `t_{r_1,...,r_k}` (`(7.6)`) and `t_k^{(q)}`
(`(2.11)`, `(7.2)`, `(7.5)`), the weighted edge-multiplicity sum for `denseWalkCumulantLimitOne`
(`(2.18)`), and the complete tree-diagram generating polynomials at `(k, q) = (1, 2)` and
`(k, q) = (2, 2)` (`(2.20)` repaired and literal discrepancy witnesses) under standard Lean axioms
(`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».card_heteroMaxTreeDiagrams`: `(7.6)` exact heterogeneous maximal
  walk-tree count `heteroMaxTreeDiagramCount r`.
- `Papers.«arxiv-2407.11667».card_maxWalkTreeDiagrams`: `(2.11)/(7.2)/(7.5)` exact homogeneous
  maximal walk-tree count `maxTreeDiagramCount k q`.
- `Papers.«arxiv-2407.11667».sum_maxWalkTreeDiagrams_prod_mult`: `(2.18)` exact multiplicity sum
  evaluating to `denseWalkCumulantLimitOne V k q`.
- `Papers.«arxiv-2407.11667».card_walkTreeDiagrams_one_two`,
  `Papers.«arxiv-2407.11667».sum_treeDiagrams_one_two`,
  `Papers.«arxiv-2407.11667».card_walkTreeDiagrams_two_two`,
  `Papers.«arxiv-2407.11667».sum_treeDiagrams_two_two`: exact tree-diagram classification and
  polynomials at `(k, q) = (1, 2)` (`s V_1^2 + V_2`) and `(k, q) = (2, 2)`
  (`8 s^2 V_1^2 V_2 + s (8 V_1 V_3 + 2 V_2^2) + 2 V_4`).

## Source correspondence

`LTWT-06-26.tex`:
- `(2.11)`, `(2.18)`, `(2.20)`, and Section 7.1–7.2 (`(7.2)`, `(7.5)`, `(7.6)`).

## Formalization notes

- In `(2.20)`, the printed expressions `Ξ_1^{(2,2)}(s) = s V_1 + V_2` and
  `Ξ_2^{(2,2)}(s) = 8 s^2 V_1^2 V_2 + 8 s V_1 V_3 + 2 V_4` omit the exponent `2` on `V_1^2` at
  `k = 1` (since a 2-step open walk `(0, 1, 2)` has `2` edges of multiplicity `1`) and omit the
  `2 s V_2^2` term from the `2` non-maximal `E = 2, V = 3` full-overlap 2-path tree diagrams at
  `k = 2`.
-/

public section

namespace Papers.arxiv_2407_11667

open Function
open scoped BigOperators

/-! ### 1. Exact Maximal Walk-Tree Enumeration and Multiplicity Sum (`(7.6)`, `(2.11)`, `(2.18)`) -/

/-- Canonical equivalence between `HeteroDecoratedRootedForest` at constant step length `q` and
`SimpleGraph.DecoratedRootedForest (Fin k) (Fin (q - 1)) Unit`. -/
noncomputable def heteroConstForestEquivDecorated (k q : ℕ) :
    HeteroDecoratedRootedForest (fun _ : Fin k ↦ q) ≃
      SimpleGraph.DecoratedRootedForest (Fin k) (Fin (q - 1)) Unit where
  toFun H :=
    { graph := H.graph
      roots := H.roots
      isRootedForest := H.isRootedForest
      edgeLabel := fun e ↦ H.parentEdgeLabel (H.isRootedForest.edgeEquivNonRoot e)
      rootLabel := fun _ ↦ () }
  invFun F :=
    { graph := F.graph
      roots := F.roots
      isRootedForest := F.isRootedForest
      parentEdgeLabel := fun v ↦ F.edgeLabel (F.isRootedForest.edgeEquivNonRoot.symm v) }
  left_inv H := HeteroDecoratedRootedForest.ext rfl rfl
    (heq_of_eq (funext fun v ↦ by dsimp only; rw [Equiv.apply_symm_apply]))
  right_inv F := SimpleGraph.DecoratedRootedForest.ext rfl rfl
    (heq_of_eq (funext fun e ↦ by dsimp only; rw [Equiv.symm_apply_apply]))
    (heq_of_eq (funext fun _ ↦ rfl))

/-- Edge-multiplicity product correspondence under `heteroMaxWalkTreeRootedEquiv`: for any weight
`V : ℕ → ℝ` and `(H, rootStep, orient)`, `∏ e ∈ D.graph.edgeFinset, V (D.mult e)` equals
`V |H.roots|` times `∏ (p, c), V (1 + #{v ∉ H.roots | parent = p, label = c})`. -/
theorem heteroMaxWalkTreeRootedEquiv_prod_mult {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (V : ℕ → ℝ)
    (code : Σ H : HeteroDecoratedRootedForest r,
      (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool))
    [DecidablePred (· ∈ code.1.roots)] :
    (∏ e ∈ (((heteroMaxWalkTreeRootedEquiv hk hr).symm code).1.1).graph.edgeFinset,
      V ((((heteroMaxWalkTreeRootedEquiv hk hr).symm code).1.1).mult e)) =
      V (Finset.univ.filter (fun j : Fin k ↦ j ∈ code.1.roots)).card *
        ∏ pc : (Σ p : Fin k, Fin (r p - 1)),
          V ((Finset.univ.filter (fun v : {v : Fin k // v ∉ code.1.roots} ↦
            (⟨code.1.isRootedForest.forestParent v.1, code.1.parentEdgeLabel v⟩ :
              Σ p : Fin k, Fin (r p - 1)) = pc)).card + 1) := by
  classical
  rcases code with ⟨H, rootStep, orient⟩
  rw [heteroMaxWalkTreeRootedEquiv_symm_fst hk hr ⟨H, rootStep, orient⟩]
  set D := gluedDiagram hk hr H rootStep orient
  let edgeEqv := gluedEdgeEquivSym hk hr H rootStep orient
  have hstep_iff := step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient
  have hmult_inr : D.mult (edgeEqv (Sum.inr ())).1 =
      (Finset.univ.filter (fun j : Fin k ↦ j ∈ H.roots)).card := by
    rw [D.mult_def]; refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨j, t⟩ hp; rw [Finset.mem_filter] at hp ⊢
      have hs := (hstep_iff j t (Sum.inr ())).mp hp.2
      rw [stepColorSym_def] at hs; split_ifs at hs with ht hjr; exact ⟨Finset.mem_univ _, hjr⟩
    · intro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ hjj; dsimp only at hjj; subst hjj
      have hs₁ := (hstep_iff j₁ t₁ (Sum.inr ())).mp (Finset.mem_filter.mp hp₁).2
      have hs₂ := (hstep_iff j₁ t₂ (Sum.inr ())).mp (Finset.mem_filter.mp hp₂).2
      rw [stepColorSym_def] at hs₁ hs₂
      have ht₁ : t₁ = rootStep j₁ := by by_contra h; simp [h] at hs₁
      have ht₂ : t₂ = rootStep j₁ := by by_contra h; simp [h] at hs₂
      exact Sigma.ext rfl (heq_of_eq (ht₁.trans ht₂.symm))
    · intro j hj
      refine ⟨⟨j, rootStep j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hstep_iff, stepColorSym_def]; simp [(Finset.mem_filter.mp hj).2]
  have hmult_inl : ∀ pc : (Σ p : Fin k, Fin (r p - 1)),
      D.mult (edgeEqv (Sum.inl pc)).1 =
        (Finset.univ.filter (fun v : {v : Fin k // v ∉ H.roots} ↦
          (⟨H.isRootedForest.forestParent v.1, H.parentEdgeLabel v⟩ :
            Σ p : Fin k, Fin (r p - 1)) = pc)).card + 1 := fun ⟨p₀, c₀⟩ ↦ by
    rw [D.mult_def]
    let t₀ := (succAboveSubtypeEquiv (r p₀) (hr p₀) (rootStep p₀) c₀).1
    let baseStep : (j : Fin k) × Fin (r j) := ⟨p₀, t₀⟩
    have hbase_mem : baseStep ∈ (Finset.univ : Finset ((j : Fin k) × Fin (r j))).filter
        (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) =
          (edgeEqv (Sum.inl ⟨p₀, c₀⟩)).1) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hstep_iff p₀ t₀ (Sum.inl ⟨p₀, c₀⟩)).mpr ?_⟩
      have hne : t₀ ≠ rootStep p₀ := ((succAboveSubtypeEquiv (r p₀) (hr p₀) (rootStep p₀)) c₀).2
      rw [stepColorSym_def]; simp only [hne, ↓reduceDIte]
      rw [(succAboveSubtypeEquiv (r p₀) (hr p₀) (rootStep p₀)).symm_apply_apply c₀]
    rw [← Finset.card_erase_add_one hbase_mem]
    have hnot_rootStep : ∀ {j : Fin k} {t : Fin (r j)} (ht : t ≠ rootStep j),
        stepColorSym hr H rootStep j t = Sum.inl ⟨p₀, c₀⟩ →
          (⟨j, t⟩ : (i : Fin k) × Fin (r i)) = baseStep := fun {j t} ht hs ↦ by
      rw [stepColorSym_def] at hs; simp only [ht, ↓reduceDIte, Sum.inl.injEq] at hs
      injection hs with hp_eq hc_eq; subst hp_eq
      have hc' : (succAboveSubtypeEquiv (r j) (hr j) (rootStep j)).symm ⟨t, ht⟩ = c₀ :=
        eq_of_heq hc_eq
      have ht_sub : (⟨t, ht⟩ : {x : Fin (r j) // x ≠ rootStep j}) =
          succAboveSubtypeEquiv (r j) (hr j) (rootStep j) c₀ := by
        rw [← hc', Equiv.apply_symm_apply]
      exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val ht_sub))
    refine congrArg (· + 1) (Finset.card_bij (fun p hp ↦ ⟨p.1, fun hjr ↦ ?_⟩) ?_ ?_ ?_)
    · obtain ⟨hne_b, hfilt⟩ := Finset.mem_erase.mp hp
      have hs := (hstep_iff p.1 p.2 (Sum.inl ⟨p₀, c₀⟩)).mp (Finset.mem_filter.mp hfilt).2
      by_cases ht : p.2 = rootStep p.1
      · rw [stepColorSym_def] at hs; simp [ht, hjr] at hs
      · exact hne_b (hnot_rootStep ht hs)
    · intro ⟨j, t⟩ hp; obtain ⟨hne_b, hfilt⟩ := Finset.mem_erase.mp hp
      have hs := (hstep_iff j t (Sum.inl ⟨p₀, c₀⟩)).mp (Finset.mem_filter.mp hfilt).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_cases ht : t = rootStep j
      · rw [stepColorSym_def] at hs; by_cases hjr : j ∈ H.roots
        · simp [ht, hjr] at hs
        · simp only [ht, ↓reduceDIte, hjr, Sum.inl.injEq] at hs; exact hs
      · exact absurd (hnot_rootStep ht hs) hne_b
    · intro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ hsub
      have hj_eq : j₁ = j₂ := congrArg Subtype.val hsub; subst hj_eq
      have ht1 : t₁ = rootStep j₁ := by
        by_contra ht; obtain ⟨hne_b, hfilt⟩ := Finset.mem_erase.mp hp₁
        exact hne_b (hnot_rootStep ht ((hstep_iff j₁ t₁ _).mp (Finset.mem_filter.mp hfilt).2))
      have ht2 : t₂ = rootStep j₁ := by
        by_contra ht; obtain ⟨hne_b, hfilt⟩ := Finset.mem_erase.mp hp₂
        exact hne_b (hnot_rootStep ht ((hstep_iff j₁ t₂ _).mp (Finset.mem_filter.mp hfilt).2))
      exact Sigma.ext rfl (heq_of_eq (ht1.trans ht2.symm))
    · intro ⟨j, hjr⟩ hv; refine ⟨⟨j, rootStep j⟩, Finset.mem_erase.mpr ⟨fun hb ↦ ?_, ?_⟩, rfl⟩
      · injection hb with hj_eq ht_eq; subst hj_eq
        exact ((succAboveSubtypeEquiv (r j) (hr j) (rootStep j)) c₀).2 (eq_of_heq ht_eq).symm
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hstep_iff, stepColorSym_def]; simp [hjr, (Finset.mem_filter.mp hv).2]
  have hprod_inr : (∏ u : Unit, V (D.mult (edgeEqv (Sum.inr u)).1)) =
      V (D.mult (edgeEqv (Sum.inr ())).1) := Fintype.prod_unique _
  rw [← Finset.prod_coe_sort D.graph.edgeFinset, ← Equiv.prod_comp edgeEqv,
    Fintype.prod_sum_type, hprod_inr, hmult_inr, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun pc _ ↦ ?_
  rw [hmult_inl pc]

/-- **Exact Heterogeneous Maximal Walk-Tree Count (`(7.6)`)**: for `1 ≤ k` and `∀ i, 1 ≤ r i`,
the number of maximal tree-type diagrams in `HeteroWalkDiagram r` equals
`heteroMaxTreeDiagramCount r = 2^{k - 1} ((∑_i r_i) - k + 1)^{k - 2} ∏_i r_i`. -/
theorem card_heteroMaxTreeDiagrams {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) :
    ((Finset.univ.filter (HeteroWalkDiagram.IsMaxTreeDiagram (r := r))).card : ℝ) =
      heteroMaxTreeDiagramCount r := by
  classical
  set M : ℕ := (∑ i : Fin k, r i) - k + 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  apply mul_left_cancel₀ hM_ne
  rw [mul_heteroMaxTreeDiagramCount_eq_card_forest hk hr]
  have hlhs_nat : M * (Finset.univ.filter (HeteroWalkDiagram.IsMaxTreeDiagram (r := r))).card =
      Fintype.card (Σ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram},
        D.1.graph.edgeFinset) := by
    rw [Fintype.card_sigma]
    have hconst : ∀ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram},
        Fintype.card D.1.graph.edgeFinset = M := fun D ↦ by
      rw [Fintype.card_coe]; have h2 := D.2; rw [D.1.isMaxTreeDiagram_def] at h2; exact h2.2.2
    rw [Finset.sum_congr rfl (fun D _ ↦ hconst D), Finset.sum_const, Finset.card_univ,
      Fintype.card_subtype, smul_eq_mul, mul_comm]
  have hrhs_nat : Fintype.card (Σ H : HeteroDecoratedRootedForest r,
      (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) =
      2 ^ (k - 1) * (∏ i : Fin k, r i) * Fintype.card (HeteroDecoratedRootedForest r) := by
    rw [Fintype.card_sigma]
    have hconst : ∀ H : HeteroDecoratedRootedForest r,
        Fintype.card ((∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) =
          (∏ i : Fin k, r i) * 2 ^ (k - 1) := fun H ↦ by
      rw [Fintype.card_prod, Fintype.card_pi, card_ne_minRoot_bool hk H]
      simp [Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun H _ ↦ hconst H), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    ring
  have heq_nat : M * (Finset.univ.filter (HeteroWalkDiagram.IsMaxTreeDiagram (r := r))).card =
      2 ^ (k - 1) * (∏ i : Fin k, r i) * Fintype.card (HeteroDecoratedRootedForest r) := by
    rw [hlhs_nat, Fintype.card_congr (heteroMaxWalkTreeRootedEquiv hk hr), hrhs_nat]
  have heq_real := congrArg (fun n : ℕ ↦ (n : ℝ)) heq_nat
  push_cast at heq_real
  exact heq_real

/-- **Exact Homogeneous Maximal Walk-Tree Count (`(2.11)`, `(7.2)`, `(7.5)`)**: for `1 ≤ k` and
`1 ≤ q`, the number of maximal tree-type walk diagrams in `WalkDiagram k q` equals
`maxTreeDiagramCount k q = 2^{k - 1} q^k (k (q - 1) + 1)^{k - 2}`. -/
theorem card_maxWalkTreeDiagrams {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ((Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q))).card : ℝ) =
      maxTreeDiagramCount k q := by
  have hbij : (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q))).card =
      (Finset.univ.filter
        (HeteroWalkDiagram.IsMaxTreeDiagram (r := fun _ : Fin k ↦ q))).card := by
    refine Finset.card_bij (fun D _ ↦ walkDiagramEquivHeteroConst k q D)
      (fun D hD ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (walkDiagramEquivHeteroConst_isMaxTreeDiagram_iff D).mpr (Finset.mem_filter.mp hD).2⟩)
      (fun _ _ _ _ h ↦ (walkDiagramEquivHeteroConst k q).injective h)
      (fun D' hD' ↦ ⟨(walkDiagramEquivHeteroConst k q).symm D',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hD').2
          rwa [← walkDiagramEquivHeteroConst_isMaxTreeDiagram_iff, Equiv.apply_symm_apply]⟩,
        Equiv.apply_symm_apply _ _⟩)
  rw [hbij, card_heteroMaxTreeDiagrams hk (fun _ ↦ hq), heteroMaxTreeDiagramCount_const]

/-- **Maximal Walk-Tree Multiplicity Sum (`(2.18)`)**: for `1 ≤ k`, `1 ≤ q`, and any moment
sequence `V : ℕ → ℝ`, summing `∏_{e ∈ G(D)} V_{m(e)}` over all maximal tree-type diagrams
`D ∈ WalkDiagram k q` equals `denseWalkCumulantLimitOne V k q` (`Ξ_k^{(q,1)}`). -/
theorem sum_maxWalkTreeDiagrams_prod_mult {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (V : ℕ → ℝ) :
    (∑ D ∈ Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)),
      ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) = denseWalkCumulantLimitOne V k q := by
  classical
  let r : Fin k → ℕ := fun _ ↦ q
  have hr : ∀ i : Fin k, 1 ≤ r i := fun _ ↦ hq
  have hsum_het : (∑ D ∈ Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)),
      ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
      ∑ D ∈ Finset.univ.filter (HeteroWalkDiagram.IsMaxTreeDiagram (r := r)),
        ∏ e ∈ D.graph.edgeFinset, V (D.mult e) := by
    refine Finset.sum_bij (fun D _ ↦ walkDiagramEquivHeteroConst k q D)
      (fun D hD ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (walkDiagramEquivHeteroConst_isMaxTreeDiagram_iff D).mpr (Finset.mem_filter.mp hD).2⟩)
      (fun _ _ _ _ h ↦ (walkDiagramEquivHeteroConst k q).injective h)
      (fun D' hD' ↦ ⟨(walkDiagramEquivHeteroConst k q).symm D',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hD').2
          rwa [← walkDiagramEquivHeteroConst_isMaxTreeDiagram_iff, Equiv.apply_symm_apply]⟩,
        Equiv.apply_symm_apply _ _⟩)
      (fun D _ ↦ (walkDiagramEquivHeteroConst_prod_mult D V).symm)
  rw [hsum_het]
  set M : ℕ := k * (q - 1) + 1
  have hM_eq : (∑ i : Fin k, r i) - k + 1 = M := by
    simp only [r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, M,
      show k * q - k = k * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  apply mul_left_cancel₀ hM_ne
  rw [mul_denseWalkCumulantLimitOne_eq_sum_colorPruferSeq hk V q]
  have hlhs_rooted : (M : ℝ) *
      (∑ D ∈ Finset.univ.filter (HeteroWalkDiagram.IsMaxTreeDiagram (r := r)),
        ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
      ∑ de : (Σ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram}, D.1.graph.edgeFinset),
        ∏ e ∈ de.1.1.graph.edgeFinset, V (de.1.1.mult e) := by
    rw [Fintype.sum_sigma]
    have hconst : ∀ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram},
        (∑ _ : D.1.graph.edgeFinset, ∏ e ∈ D.1.graph.edgeFinset, V (D.1.mult e)) =
          (M : ℝ) * ∏ e ∈ D.1.graph.edgeFinset, V (D.1.mult e) := fun D ↦ by
      have h2 := D.2; rw [D.1.isMaxTreeDiagram_def] at h2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, h2.2.2, hM_eq, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun D _ ↦ hconst D), ← Finset.mul_sum,
      Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
  rw [hlhs_rooted, ← Equiv.sum_comp (heteroMaxWalkTreeRootedEquiv hk hr).symm, Fintype.sum_sigma]
  let ePrufer : ColorPruferSeq k q ≃ HeteroDecoratedRootedForest r :=
    (colorPruferEquivDecoratedForest hk q).trans (heteroConstForestEquivDecorated k q).symm
  rw [← Equiv.sum_comp ePrufer]
  have hw_term : ∀ w : ColorPruferSeq k q,
      (∑ ro : (∀ _ : Fin k, Fin q) × ({j : Fin k // j ≠ minRoot hk (ePrufer w)} → Bool),
        ∏ e ∈ (((heteroMaxWalkTreeRootedEquiv hk hr).symm ⟨ePrufer w, ro⟩).1.1).graph.edgeFinset,
          V ((((heteroMaxWalkTreeRootedEquiv hk hr).symm ⟨ePrufer w, ro⟩).1.1).mult e)) =
        (2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k *
          ∏ a : ColorPruferSymbol k q,
            V ((Finset.univ.filter (fun idx ↦ w idx = a)).card + 1) := fun w ↦ by
    let F_dec := colorPruferEquivDecoratedForest hk q w
    have hro : ∀ ro : (∀ _ : Fin k, Fin q) × ({j : Fin k // j ≠ minRoot hk (ePrufer w)} → Bool),
        (∏ e ∈ (((heteroMaxWalkTreeRootedEquiv hk hr).symm ⟨ePrufer w, ro⟩).1.1).graph.edgeFinset,
          V ((((heteroMaxWalkTreeRootedEquiv hk hr).symm ⟨ePrufer w, ro⟩).1.1).mult e)) =
        ∏ a : ColorPruferSymbol k q,
          V ((Finset.univ.filter (fun idx ↦ w idx = a)).card + 1) := fun ro ↦ by
      rw [heteroMaxWalkTreeRootedEquiv_prod_mult hk hr V ⟨ePrufer w, ro⟩]
      dsimp only
      have hprod_u : (∏ u : Unit,
          V ((Finset.univ.filter (fun idx ↦ w idx = Sum.inr u)).card + 1)) =
          V ((Finset.univ.filter (fun idx ↦ w idx = Sum.inr ())).card + 1) :=
        Fintype.prod_unique _
      rw [Fintype.prod_sum_type, hprod_u]
      conv_rhs => rw [mul_comm]
      congr 1
      · change V (Finset.univ.filter (fun j : Fin k ↦ j ∈ F_dec.roots)).card = _
        rw [card_roots_colorPruferEquivDecoratedForest hk q w]
      · rw [Fintype.prod_prod_type, Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
        congr 1; congr 1
        have hp_eq := card_parentEdge_colorPruferEquivDecoratedForest hk q w p c
        dsimp only at hp_eq; rw [← hp_eq]
        refine Finset.card_bij (fun v _ ↦ ⟨v.1, v.2⟩) ?_
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h)) ?_
        · intro v hv; rw [Finset.mem_filter] at hv ⊢
          have hs : (⟨F_dec.isRootedForest.forestParent v.1,
              F_dec.edgeLabel (F_dec.isRootedForest.edgeEquivNonRoot.symm ⟨v.1, v.2⟩)⟩ :
              Σ _ : Fin k, Fin (q - 1)) = ⟨p, c⟩ := hv.2
          injection hs with hp1 hc1; exact ⟨Finset.mem_univ _, hp1, hc1⟩
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨⟨v.1, v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Sigma.ext hv.2.1 (heq_of_eq hv.2.2)⟩, rfl⟩
    rw [Finset.sum_congr rfl (fun ro _ ↦ hro ro), Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      card_ne_minRoot_bool hk (ePrufer w), nsmul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun w _ ↦ hw_term w), ← Finset.mul_sum]

/-! ### 2. Small-Order Tree-Diagram Polynomials at `(k, q) = (1, 2)` and `(k, q) = (2, 2)` -/

section SmallOrderWalkTrees

/-- At `(k, q) = (1, 2)`, there are `2` tree diagrams (`1` maximal with `E = 2, V = 3` and `1`
minimal with `E = 1, V = 2`). -/
theorem card_walkTreeDiagrams_one_two :
    (Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := 1) (q := 2))).card = 2 ∧
    (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2))).card = 1 ∧
    (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2))).card = 1 := by
  have hmax : (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2))).card = 1 := by
    have hr := card_maxWalkTreeDiagrams (k := 1) (q := 2) le_rfl (by omega)
    rw [maxTreeDiagramCount_one_left (by omega)] at hr; exact_mod_cast hr
  have hmin : (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2))).card = 1 :=
    card_minWalkTreeDiagrams le_rfl (by omega)
  have hunion : Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := 1) (q := 2)) =
      Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2)) ∪
        Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2)) := by
    ext D; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hT ↦ ?_, fun h ↦ h.elim WalkDiagram.IsMaxTreeDiagram.isTreeDiagram
      WalkDiagram.IsMinTreeDiagram.isTreeDiagram⟩
    have hV2 : 2 ≤ D.V := D.two_le_V le_rfl (by omega)
    have hT' := hT; rw [D.isTreeDiagram_def] at hT'
    have hV3 : D.V ≤ 3 := by
      have h1 := D.edgeCard_le_max le_rfl (by omega) hT'.1; omega
    rcases (by omega : D.V = 3 ∨ D.V = 2) with h3 | h2
    · exact Or.inl ((D.isMaxTreeDiagram_iff le_rfl (by omega)).mpr ⟨hT'.1, h3⟩)
    · exact Or.inr (by rw [D.isMinTreeDiagram_def]; exact ⟨hT'.1, h2, by omega⟩)
  have hdisj : Disjoint (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2)))
      (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2))) :=
    Finset.disjoint_filter.mpr fun D _ h1 h2 ↦ by
      rw [D.isMaxTreeDiagram_def] at h1; rw [D.isMinTreeDiagram_def] at h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hmax, hmin]
  exact ⟨rfl, rfl, rfl⟩

/-- **Exact `(k, q) = (1, 2)` Tree-Diagram Sum (`(2.20)` Repaired)**:
`∑_{D : Tree(1,2)} s^{E(D) - 1} ∏_{e ∈ G(D)} V_{m(e)} = s V_1^2 + V_2`. -/
theorem sum_treeDiagrams_one_two (s : ℝ) (V : ℕ → ℝ) :
    (∑ D ∈ Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := 1) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
      s * V 1 ^ 2 + V 2 := by
  classical
  have hunion : Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := 1) (q := 2)) =
      Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2)) ∪
        Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2)) := by
    ext D; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hT ↦ ?_, fun h ↦ h.elim WalkDiagram.IsMaxTreeDiagram.isTreeDiagram
      WalkDiagram.IsMinTreeDiagram.isTreeDiagram⟩
    have hV2 : 2 ≤ D.V := D.two_le_V le_rfl (by omega)
    have hT' := hT; rw [D.isTreeDiagram_def] at hT'
    have hV3 : D.V ≤ 3 := by have := D.edgeCard_le_max le_rfl (by omega) hT'.1; omega
    rcases (by omega : D.V = 3 ∨ D.V = 2) with h3 | h2
    · exact Or.inl ((D.isMaxTreeDiagram_iff le_rfl (by omega)).mpr ⟨hT'.1, h3⟩)
    · exact Or.inr (by rw [D.isMinTreeDiagram_def]; exact ⟨hT'.1, h2, by omega⟩)
  have hdisj : Disjoint (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2)))
      (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2))) :=
    Finset.disjoint_filter.mpr fun D _ h1 h2 ↦ by
      rw [D.isMaxTreeDiagram_def] at h1; rw [D.isMinTreeDiagram_def] at h2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hmax_s : ∀ D ∈ Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 1) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * (∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
        s * ∏ e ∈ D.graph.edgeFinset, V (D.mult e) := fun D hD ↦ by
    have h2 := (Finset.mem_filter.mp hD).2; rw [D.isMaxTreeDiagram_def] at h2
    rw [h2.2.2]; simp
  have hmin_s : ∀ D ∈ Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 1) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * (∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
        ∏ e ∈ D.graph.edgeFinset, V (D.mult e) := fun D hD ↦ by
    have h2 := (Finset.mem_filter.mp hD).2; rw [D.isMinTreeDiagram_def] at h2
    rw [h2.2.2]; simp
  rw [Finset.sum_congr rfl hmax_s, ← Finset.mul_sum,
    sum_maxWalkTreeDiagrams_prod_mult le_rfl (by omega) V,
    denseWalkCumulantLimitOne_one (by decide),
    Finset.sum_congr rfl hmin_s, sum_minWalkTreeDiagrams_prod_mult le_rfl (by omega) V]
  norm_num

private def e2Walk1 : Fin 10 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 1, 2)
  | 1 => (1, 0, 2)
  | 2 => (2, 0, 1)
  | 3 => (2, 1, 0)
  | 4 => (0, 1, 0)
  | 5 => (0, 1, 2)
  | 6 => (1, 0, 1)
  | 7 => (1, 2, 1)
  | 8 => (2, 1, 0)
  | 9 => (2, 1, 2)

private def e2Vmap (idx : Fin 10) : Fin 2 → Fin 3 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => if idx.1 < 4 then 0 else 2
  | 1, 0 => (e2Walk1 idx).1
  | 1, 1 => (e2Walk1 idx).2.1
  | 1, 2 => (e2Walk1 idx).2.2

private def e2Diagram (idx : Fin 10) : WalkDiagram 2 2 where
  V := 3
  vmap := e2Vmap idx
  surj := by fin_cases idx <;> decide
  canonical := by fin_cases idx <;> decide
  loopless := by fin_cases idx <;> decide

private lemma e2Diagram_injective : Function.Injective e2Diagram := fun i₁ i₂ h ↦ by
  have hv : e2Vmap i₁ = e2Vmap i₂ := eq_of_heq (Sigma.ext_iff.mp (by
    have h0 := congrArg (fun D : WalkDiagram 2 2 ↦ (⟨D.V, D.vmap⟩ : Σ V, Fin 2 → Fin 3 → Fin V)) h
    exact h0)).2
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (exfalso; revert hv; decide)

private lemma e2Diagram_walkEdges_zero (idx : Fin 10) :
    Finset.image (fun t : Fin 2 ↦ s(e2Vmap idx 0 t.castSucc, e2Vmap idx 0 t.succ)) Finset.univ =
      if idx.1 < 4 then {s(0, 1)} else {s(0, 1), s(1, 2)} := by
  fin_cases idx <;> decide

private lemma e2Diagram_walkEdges_one (idx : Fin 10) :
    Finset.image (fun t : Fin 2 ↦ s(e2Vmap idx 1 t.castSucc, e2Vmap idx 1 t.succ)) Finset.univ =
      match idx with
      | 0 => {s(0, 1), s(1, 2)}
      | 1 => {s(0, 1), s(0, 2)}
      | 2 => {s(0, 2), s(0, 1)}
      | 3 => {s(1, 2), s(0, 1)}
      | 4 => {s(0, 1)}
      | 5 => {s(0, 1), s(1, 2)}
      | 6 => {s(0, 1)}
      | 7 => {s(1, 2)}
      | 8 => {s(1, 2), s(0, 1)}
      | 9 => {s(1, 2)} := by
  fin_cases idx <;> decide

private lemma e2Diagram_edgeFinset (idx : Fin 10) :
    (e2Diagram idx).graph.edgeFinset =
      if idx = 1 ∨ idx = 2 then ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3)))
      else ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
  rw [(e2Diagram idx).edgeFinset_eq_biUnion_walkEdges]
  have hbu : ∀ f : Fin 2 → Finset (Sym2 (Fin (e2Diagram idx).V)),
      Finset.univ.biUnion f = f 0 ∪ f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.biUnion_insert, Finset.singleton_biUnion]
  rw [hbu, (e2Diagram idx).walkEdges_def, (e2Diagram idx).walkEdges_def]
  change Finset.image (fun t : Fin 2 ↦ s(e2Vmap idx 0 t.castSucc, e2Vmap idx 0 t.succ))
        Finset.univ ∪
      Finset.image (fun t : Fin 2 ↦ s(e2Vmap idx 1 t.castSucc, e2Vmap idx 1 t.succ))
        Finset.univ = _
  rw [e2Diagram_walkEdges_zero, e2Diagram_walkEdges_one]
  fin_cases idx <;> decide

private lemma e2Diagram_spec (idx : Fin 10) :
    (e2Diagram idx).IsTreeDiagram ∧ (e2Diagram idx).V = 3 ∧
      (e2Diagram idx).graph.edgeFinset.card = 2 := by
  have hcardE : (e2Diagram idx).graph.edgeFinset.card = 2 := by
    rw [e2Diagram_edgeFinset idx]; fin_cases idx <;> decide
  have hadj01 : (e2Diagram idx).stepGraph.Adj 0 1 := by
    rw [(e2Diagram idx).stepGraph_adj_iff, (e2Diagram idx).walkEdges_def,
      (e2Diagram idx).walkEdges_def]
    refine ⟨by decide, ?_⟩
    change ¬ Disjoint
      (Finset.image (fun t : Fin 2 ↦ s(e2Vmap idx 0 t.castSucc, e2Vmap idx 0 t.succ)) Finset.univ)
      (Finset.image (fun t : Fin 2 ↦ s(e2Vmap idx 1 t.castSucc, e2Vmap idx 1 t.succ)) Finset.univ)
    rw [e2Diagram_walkEdges_zero, e2Diagram_walkEdges_one]
    fin_cases idx <;> decide
  have hconn : (e2Diagram idx).IsEConnected := by
    rw [(e2Diagram idx).isEConnected_def]
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨0⟩ }
    fin_cases j₁ <;> fin_cases j₂
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .rfl
  rw [(e2Diagram idx).isTreeDiagram_def]
  exact ⟨⟨hconn, by change 3 = (e2Diagram idx).graph.edgeFinset.card + 1; omega⟩, rfl, hcardE⟩

private lemma walkDiagram_two_two_V3_tree_mem_range {D : WalkDiagram 2 2}
    (hT : D.IsTreeDiagram) (hV : D.V = 3) :
    ∃ idx : Fin 10, e2Diagram idx = D := by
  have hT_def := hT; rw [D.isTreeDiagram_def] at hT_def
  obtain ⟨hconn, hVE⟩ := hT_def
  have hE : D.graph.edgeFinset.card = 2 := by omega
  rcases D with ⟨V, vmap, surj, canonical, loopless⟩
  dsimp only at hV; subst hV
  let D₀ : WalkDiagram 2 2 := ⟨3, vmap, surj, canonical, loopless⟩
  change D₀.graph.edgeFinset.card = 2 at hE
  change D₀.IsEConnected at hconn
  have hv00 : vmap 0 0 = 0 := by
    by_contra hne
    have hpos : (0 : Fin 3) < vmap 0 0 := Fin.pos_iff_ne_zero.mpr hne
    obtain ⟨m, hm, _⟩ := isCanonicalSeq_iff.mp canonical (finProdFinEquiv (0, 0)) 0
      (by simpa [Equiv.symm_apply_apply] using hpos)
    have : m.1 < 0 := hm; omega
  have hv01 : vmap 0 1 = 1 := by
    have hne0 : (vmap 0 1).1 ≠ 0 := fun h ↦
      (loopless 0 0).symm (Fin.ext (h.trans (congrArg Fin.val hv00).symm))
    by_contra hne1
    have h2 : vmap 0 1 = 2 := Fin.ext (by
      have hne1' : (vmap 0 1).1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      have := (vmap 0 1).2; omega)
    obtain ⟨m, hm, hm_eq⟩ := isCanonicalSeq_iff.mp canonical (finProdFinEquiv (0, 1)) 1
      (by simp [Equiv.symm_apply_apply, h2])
    have hm0 : m = finProdFinEquiv (0, 0) := Fin.ext (by
      have : m.1 < (finProdFinEquiv ((0 : Fin 2), (1 : Fin 3))).1 := hm
      simpa [finProdFinEquiv] using this)
    have hm_eq' : Function.uncurry vmap (finProdFinEquiv.symm m) = 1 := hm_eq
    rw [hm0, Equiv.symm_apply_apply] at hm_eq'
    change vmap 0 0 = 1 at hm_eq'
    rw [hv00] at hm_eq'; exact absurd hm_eq' (by decide)
  have hnot3 : ¬ (s(0, 1) ∈ D₀.graph.edgeFinset ∧ s(1, 2) ∈ D₀.graph.edgeFinset ∧
      s(0, 2) ∈ D₀.graph.edgeFinset) := fun ⟨h1, h2, h3⟩ ↦ by
    have hsub : ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) ⊆ D₀.graph.edgeFinset := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    have hc3 : ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))).card = 3 := by decide
    omega
  have hadj01 : ¬ Disjoint (D₀.walkEdges 0) (D₀.walkEdges 1) := by
    rw [D₀.isEConnected_def] at hconn
    obtain ⟨w⟩ := hconn.preconnected 0 1
    cases w with
    | @cons _ m _ hadj _ =>
      have hm1 : m = 1 := by
        have hne := (D₀.stepGraph_adj_iff 0 m).mp hadj |>.1
        fin_cases m <;> simp_all
      subst hm1; exact ((D₀.stepGraph_adj_iff 0 1).mp hadj).2
  have hmem_step : ∀ (j : Fin 2) (t : Fin 2),
      s(vmap j t.castSucc, vmap j t.succ) ∈ D₀.walkEdges j := fun j t ↦ by
    rw [D₀.walkEdges_def]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hmem_G : ∀ (j : Fin 2) (t : Fin 2),
      s(vmap j t.castSucc, vmap j t.succ) ∈ D₀.graph.edgeFinset := fun j t ↦
    D₀.walkEdges_subset_edgeFinset j (hmem_step j t)
  have h01_G : s(0, 1) ∈ D₀.graph.edgeFinset := by
    have h := hmem_G 0 0; simpa [hv00, hv01] using h
  have hv02_cases : vmap 0 2 = 0 ∨ vmap 0 2 = 2 := by
    have hne1 : (vmap 0 2).1 ≠ 1 := fun h ↦
      (loopless 0 1).symm (Fin.ext (h.trans (congrArg Fin.val hv01).symm))
    have hb := (vmap 0 2).2
    rcases (by omega : (vmap 0 2).1 = 0 ∨ (vmap 0 2).1 = 2) with h0 | h2
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h2)
  have hsurj2 : ∃ j t, vmap j t = 2 := by obtain ⟨⟨j, t⟩, h⟩ := surj 2; exact ⟨j, t, h⟩
  have hl10 : vmap 1 0 ≠ vmap 1 1 := loopless 1 0
  have hl11 : vmap 1 1 ≠ vmap 1 2 := loopless 1 1
  have hw0_sub : ∀ e ∈ D₀.walkEdges 0, e = s(0, 1) ∨ e = s(1, vmap 0 2) := fun e he ↦ by
    rw [D₀.walkEdges_def, Finset.mem_image] at he
    obtain ⟨t, _, rfl⟩ := he; fin_cases t
    · exact Or.inl (by change s(vmap 0 0, vmap 0 1) = _; rw [hv00, hv01])
    · exact Or.inr (by change s(vmap 0 1, vmap 0 2) = _; rw [hv01])
  have hw1_sub : ∀ e ∈ D₀.walkEdges 1,
      e = s(vmap 1 0, vmap 1 1) ∨ e = s(vmap 1 1, vmap 1 2) := fun e he ↦ by
    rw [D₀.walkEdges_def, Finset.mem_image] at he
    obtain ⟨t, _, rfl⟩ := he; fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨esh, hesh0, hesh1⟩ := Finset.not_disjoint_iff.mp hadj01
  have hesh0' := hw0_sub esh hesh0
  have hesh1' := hw1_sub esh hesh1
  have hm10 : s(vmap 1 0, vmap 1 1) ∈ D₀.graph.edgeFinset := hmem_G 1 0
  have hm11 : s(vmap 1 1, vmap 1 2) ∈ D₀.graph.edgeFinset := hmem_G 1 1
  have hm01 : s(1, vmap 0 2) ∈ D₀.graph.edgeFinset := by
    have h := hmem_G 0 1; change s(vmap 0 1, vmap 0 2) ∈ _ at h; rwa [hv01] at h
  have h2_exists : vmap 0 2 = 2 ∨ vmap 1 0 = 2 ∨ vmap 1 1 = 2 ∨ vmap 1 2 = 2 := by
    obtain ⟨j, t, hjt⟩ := hsurj2
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      rcases (by fin_cases t <;> decide : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · rw [hv00] at hjt; exact absurd hjt (by decide)
    · rw [hv01] at hjt; exact absurd hjt (by decide)
    · exact Or.inl hjt
    · exact Or.inr (Or.inl hjt)
    · exact Or.inr (Or.inr (Or.inl hjt))
    · exact Or.inr (Or.inr (Or.inr hjt))
  generalize ha02 : vmap 0 2 = a02 at hv02_cases hm01 hesh0' h2_exists
  generalize hb0 : vmap 1 0 = b0 at hl10 hm10 hesh1' h2_exists
  generalize hb1 : vmap 1 1 = b1 at hl10 hl11 hm10 hm11 hesh1' h2_exists
  generalize hb2 : vmap 1 2 = b2 at hl11 hm11 hesh1' h2_exists
  have hfind : ∃ idx : Fin 10,
      e2Vmap idx 0 2 = a02 ∧ e2Vmap idx 1 0 = b0 ∧ e2Vmap idx 1 1 = b1 ∧ e2Vmap idx 1 2 = b2 := by
    rcases hv02_cases with rfl | rfl
    · have hesh_eq : esh = s(0, 1) := by
        rcases hesh0' with h | h
        · exact h
        · exact h.trans Sym2.eq_swap
      rw [hesh_eq] at hesh1'
      change (s(0, 1) : Sym2 (Fin 3)) = s(b0, b1) ∨ (s(0, 1) : Sym2 (Fin 3)) = s(b1, b2) at hesh1'
      fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
        first
        | exact absurd rfl hl10
        | exact absurd rfl hl11
        | (exfalso; revert h2_exists; decide)
        | (exfalso; revert hesh1'; decide)
        | exact ⟨0, rfl, rfl, rfl, rfl⟩
        | exact ⟨1, rfl, rfl, rfl, rfl⟩
        | exact ⟨2, rfl, rfl, rfl, rfl⟩
        | exact ⟨3, rfl, rfl, rfl, rfl⟩
    · have h02_not_G : s(0, 2) ∉ D₀.graph.edgeFinset := fun h02 ↦ hnot3 ⟨h01_G, hm01, h02⟩
      have h20_not_G : s(2, 0) ∉ D₀.graph.edgeFinset := by rwa [Sym2.eq_swap]
      fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
        first
        | exact absurd rfl hl10
        | exact absurd rfl hl11
        | exact absurd hm10 h02_not_G
        | exact absurd hm10 h20_not_G
        | exact absurd hm11 h02_not_G
        | exact absurd hm11 h20_not_G
        | exact ⟨4, rfl, rfl, rfl, rfl⟩
        | exact ⟨5, rfl, rfl, rfl, rfl⟩
        | exact ⟨6, rfl, rfl, rfl, rfl⟩
        | exact ⟨7, rfl, rfl, rfl, rfl⟩
        | exact ⟨8, rfl, rfl, rfl, rfl⟩
        | exact ⟨9, rfl, rfl, rfl, rfl⟩
  obtain ⟨idx, hi02, hi10, hi11, hi12⟩ := hfind
  refine ⟨idx, WalkDiagram.ext rfl (heq_of_eq (funext fun j ↦ funext fun t ↦ ?_))⟩
  fin_cases j <;> fin_cases t
  · exact hv00.symm
  · exact hv01.symm
  · exact hi02.trans ha02.symm
  · exact hi10.trans hb0.symm
  · exact hi11.trans hb1.symm
  · exact hi12.trans hb2.symm

private lemma card_walkTreeDiagrams_two_two_aux (U : Finset (WalkDiagram 2 2))
    (hU : ∀ D, D ∈ U)
    (hmax : (U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2))).card = 8)
    (hmin : (U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))).card = 2) :
    (U.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2))).card = 20 ∧
    (U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2))).card = 8 ∧
    (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3)).card = 10 ∧
    (U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))).card = 2 := by
  classical
  have hmid_eq : U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3) =
      Finset.univ.map ⟨e2Diagram, e2Diagram_injective⟩ := by
    ext D; rw [Finset.mem_filter, Finset.mem_map]
    refine ⟨fun ⟨_, hT, hV⟩ ↦ ?_, fun ⟨idx, _, h⟩ ↦ ⟨hU D, h ▸ (e2Diagram_spec idx).1,
      h ▸ (e2Diagram_spec idx).2.1⟩⟩
    obtain ⟨idx, h⟩ := walkDiagram_two_two_V3_tree_mem_range hT hV
    exact ⟨idx, Finset.mem_univ idx, h⟩
  have hmid : (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3)).card = 10 := by
    rw [hmid_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hunion : U.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2)) =
      U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2)) ∪
      (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3) ∪
        U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))) := by
    ext D
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun ⟨hDU, hT⟩ ↦ ?_, fun h ↦ ⟨hU D, ?_⟩⟩
    · have hV2 : 2 ≤ D.V := D.two_le_V (by omega) (by omega)
      have hT' := hT; rw [D.isTreeDiagram_def] at hT'
      have hV4 : D.V ≤ 4 := by have := D.edgeCard_le_max (by omega) (by omega) hT'.1; omega
      rcases (by omega : D.V = 4 ∨ D.V = 3 ∨ D.V = 2) with h4 | h3 | h2
      · exact Or.inl ⟨hDU, (D.isMaxTreeDiagram_iff (by omega) (by omega)).mpr ⟨hT'.1, h4⟩⟩
      · exact Or.inr (Or.inl ⟨hDU, hT, h3⟩)
      · exact Or.inr (Or.inr ⟨hDU, by rw [D.isMinTreeDiagram_def]; exact ⟨hT'.1, h2, by omega⟩⟩)
    · rcases h with ⟨_, hm⟩ | ⟨_, hm, _⟩ | ⟨_, hm⟩
      · exact hm.isTreeDiagram
      · exact hm
      · exact hm.isTreeDiagram
  have hd1 : Disjoint (U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2)))
      (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3) ∪
        U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))) :=
    Finset.disjoint_left.mpr fun D h1 h2 ↦ by
      have hm1 := (Finset.mem_filter.mp h1).2; rw [D.isMaxTreeDiagram_def] at hm1
      rcases Finset.mem_union.mp h2 with hm2 | hm2
      · have hv := (Finset.mem_filter.mp hm2).2.2; omega
      · have hv := (Finset.mem_filter.mp hm2).2; rw [D.isMinTreeDiagram_def] at hv; omega
  have hd2 : Disjoint (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3))
      (U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))) :=
    Finset.disjoint_filter.mpr fun D _ h1 h2 ↦ by
      rw [D.isMinTreeDiagram_def] at h2; omega
  have htot : (U.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2))).card = 20 := by
    rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hmax, hmid, hmin]
  exact ⟨htot, hmax, hmid, hmin⟩

/-- At `(k, q) = (2, 2)`, there are `20` tree diagrams in total: `8` maximal (`E = 3, V = 4`),
`10` intermediate (`E = 2, V = 3`), and `2` minimal (`E = 1, V = 2`). -/
theorem card_walkTreeDiagrams_two_two :
    (Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2))).card = 20 ∧
    (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2))).card = 8 ∧
    (Finset.univ.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3)).card = 10 ∧
    (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))).card = 2 :=
  card_walkTreeDiagrams_two_two_aux Finset.univ Finset.mem_univ
    (by have hr := card_maxWalkTreeDiagrams (k := 2) (q := 2) (by omega) (by omega)
        have h8 : (2 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 = ((8 : ℕ) : ℝ) := by norm_num
        rw [maxTreeDiagramCount_two_left 2, h8] at hr; exact Nat.cast_inj.mp hr)
    (card_minWalkTreeDiagrams (by omega) (by omega))

private lemma e2Diagram_mult_eq (idx : Fin 10) (e : Sym2 (Fin 3)) :
    (e2Diagram idx).mult e =
      ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
        (fun p ↦ s(e2Vmap idx p.1 p.2.castSucc, e2Vmap idx p.1 p.2.succ) = e)).card :=
  (e2Diagram idx).mult_def e

private lemma prod_e2Diagram_mult (idx : Fin 10) (V : ℕ → ℝ) :
    (∏ e ∈ (e2Diagram idx).graph.edgeFinset, V ((e2Diagram idx).mult e)) =
      if idx = 5 ∨ idx = 8 then V 2 ^ 2 else V 1 * V 3 := by
  have hm01 : (e2Diagram idx).mult (s(0, 1) : Sym2 (Fin 3)) =
      if idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 6 then 3
      else if idx = 5 ∨ idx = 8 then 2 else 1 := by
    rw [e2Diagram_mult_eq]; fin_cases idx <;> decide
  have hm02 : (e2Diagram idx).mult (s(0, 2) : Sym2 (Fin 3)) =
      if idx = 1 ∨ idx = 2 then 1 else 0 := by
    rw [e2Diagram_mult_eq]; fin_cases idx <;> decide
  have hm12 : (e2Diagram idx).mult (s(1, 2) : Sym2 (Fin 3)) =
      if idx = 7 ∨ idx = 9 then 3
      else if idx = 5 ∨ idx = 8 then 2
      else if idx = 1 ∨ idx = 2 then 0 else 1 := by
    rw [e2Diagram_mult_eq]; fin_cases idx <;> decide
  have hne02 : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2) := by decide
  have hne12 : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
  rw [e2Diagram_edgeFinset idx]
  by_cases h12 : idx = 1 ∨ idx = 2
  · simp only [h12, ↓reduceIte]
    change (∏ e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))), V ((e2Diagram idx).mult e)) = _
    rw [Finset.prod_pair hne02, hm01, hm02]
    rcases h12 with rfl | rfl <;> simp [mul_comm]
  · simp only [h12, ↓reduceIte]
    change (∏ e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))), V ((e2Diagram idx).mult e)) = _
    rw [Finset.prod_pair hne12, hm01, hm12]
    revert h12
    fin_cases idx <;> intro h12 <;>
      first | exact absurd (Or.inl rfl) h12 | exact absurd (Or.inr rfl) h12 | simp [mul_comm, sq]

private lemma sum_treeDiagrams_two_two_aux (U : Finset (WalkDiagram 2 2)) (hU : ∀ D, D ∈ U)
    (s : ℝ) (V : ℕ → ℝ)
    (hmax_sum : (∑ D ∈ U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2)),
      ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) = 8 * V 1 ^ 2 * V 2)
    (hmin_sum : (∑ D ∈ U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2)),
      ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) = 2 * V 4) :
    (∑ D ∈ U.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
      8 * s ^ 2 * V 1 ^ 2 * V 2 + s * (8 * V 1 * V 3 + 2 * V 2 ^ 2) + 2 * V 4 := by
  classical
  have hunion : U.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2)) =
      U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2)) ∪
      (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3) ∪
        U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))) := by
    ext D
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun ⟨hDU, hT⟩ ↦ ?_, fun h ↦ ⟨hU D, ?_⟩⟩
    · have hV2 : 2 ≤ D.V := D.two_le_V (by omega) (by omega)
      have hT' := hT; rw [D.isTreeDiagram_def] at hT'
      have hV4 : D.V ≤ 4 := by have := D.edgeCard_le_max (by omega) (by omega) hT'.1; omega
      rcases (by omega : D.V = 4 ∨ D.V = 3 ∨ D.V = 2) with h4 | h3 | h2
      · exact Or.inl ⟨hDU, (D.isMaxTreeDiagram_iff (by omega) (by omega)).mpr ⟨hT'.1, h4⟩⟩
      · exact Or.inr (Or.inl ⟨hDU, hT, h3⟩)
      · exact Or.inr (Or.inr ⟨hDU, by rw [D.isMinTreeDiagram_def]; exact ⟨hT'.1, h2, by omega⟩⟩)
    · rcases h with ⟨_, hm⟩ | ⟨_, hm, _⟩ | ⟨_, hm⟩
      · exact hm.isTreeDiagram
      · exact hm
      · exact hm.isTreeDiagram
  have hd1 : Disjoint (U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2)))
      (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3) ∪
        U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))) :=
    Finset.disjoint_left.mpr fun D h1 h2 ↦ by
      have hm1 := (Finset.mem_filter.mp h1).2; rw [D.isMaxTreeDiagram_def] at hm1
      rcases Finset.mem_union.mp h2 with hm2 | hm2
      · have hv := (Finset.mem_filter.mp hm2).2.2; omega
      · have hv := (Finset.mem_filter.mp hm2).2; rw [D.isMinTreeDiagram_def] at hv; omega
  have hd2 : Disjoint (U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3))
      (U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2))) :=
    Finset.disjoint_filter.mpr fun D _ h1 h2 ↦ by
      rw [D.isMinTreeDiagram_def] at h2; omega
  rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
  have hmax_s : ∀ D ∈ U.filter (WalkDiagram.IsMaxTreeDiagram (k := 2) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * (∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
        s ^ 2 * ∏ e ∈ D.graph.edgeFinset, V (D.mult e) := fun D hD ↦ by
    have h2 := (Finset.mem_filter.mp hD).2; rw [D.isMaxTreeDiagram_def] at h2
    rw [h2.2.2]
  have hmin_s : ∀ D ∈ U.filter (WalkDiagram.IsMinTreeDiagram (k := 2) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * (∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
        ∏ e ∈ D.graph.edgeFinset, V (D.mult e) := fun D hD ↦ by
    have h2 := (Finset.mem_filter.mp hD).2; rw [D.isMinTreeDiagram_def] at h2
    rw [h2.2.2]; simp
  have hmid_eq : U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3) =
      Finset.univ.map ⟨e2Diagram, e2Diagram_injective⟩ := by
    ext D; rw [Finset.mem_filter, Finset.mem_map]
    refine ⟨fun ⟨_, hT, hV⟩ ↦ ?_, fun ⟨idx, _, h⟩ ↦ ⟨hU D, h ▸ (e2Diagram_spec idx).1,
      h ▸ (e2Diagram_spec idx).2.1⟩⟩
    obtain ⟨idx, h⟩ := walkDiagram_two_two_V3_tree_mem_range hT hV
    exact ⟨idx, Finset.mem_univ idx, h⟩
  have hmid_sum : (∑ D ∈ U.filter (fun D : WalkDiagram 2 2 ↦ D.IsTreeDiagram ∧ D.V = 3),
      s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
      s * (8 * V 1 * V 3 + 2 * V 2 ^ 2) := by
    rw [hmid_eq, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have heval : ∀ idx : Fin 10,
        s ^ ((e2Diagram idx).graph.edgeFinset.card - 1) *
          (∏ e ∈ (e2Diagram idx).graph.edgeFinset, V ((e2Diagram idx).mult e)) =
        s * (if idx.1 = 5 ∨ idx.1 = 8 then V 2 ^ 2 else V 1 * V 3) := fun idx ↦ by
      rw [(e2Diagram_spec idx).2.2, show 2 - 1 = 1 from rfl, pow_one, prod_e2Diagram_mult]
      congr 1
      fin_cases idx <;> simp
    rw [Finset.sum_congr rfl (fun idx _ ↦ heval idx)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num; ring
  rw [Finset.sum_congr rfl hmax_s, ← Finset.mul_sum, hmax_sum, hmid_sum,
    Finset.sum_congr rfl hmin_s, hmin_sum]
  ring

/-- **Exact `(k, q) = (2, 2)` Tree-Diagram Sum (`(2.20)` Repaired)**:
`∑_{D : Tree(2,2)} s^{E(D) - 1} ∏_{e ∈ G(D)} V_{m(e)} =
  8 s^2 V_1^2 V_2 + s (8 V_1 V_3 + 2 V_2^2) + 2 V_4`. -/
theorem sum_treeDiagrams_two_two (s : ℝ) (V : ℕ → ℝ) :
    (∑ D ∈ Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := 2) (q := 2)),
      s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
      8 * s ^ 2 * V 1 ^ 2 * V 2 + s * (8 * V 1 * V 3 + 2 * V 2 ^ 2) + 2 * V 4 :=
  sum_treeDiagrams_two_two_aux Finset.univ Finset.mem_univ s V
    (by rw [sum_maxWalkTreeDiagrams_prod_mult (by omega) (by omega) V,
          denseWalkCumulantLimitOne_two (by decide)]; norm_num)
    (by rw [sum_minWalkTreeDiagrams_prod_mult (by omega) (by omega) V]; norm_num)

end SmallOrderWalkTrees

end Papers.arxiv_2407_11667
