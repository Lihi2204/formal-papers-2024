/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08263.GeneralStabilizability
public import Papers.arxiv_2408_08263.SingleEdgeRemoval

/-!
# Removable Edge Sets, Stable DAGs, and Structural Stabilizability (Section VI.B)

Formalization of Section VI.B and Appendix E of *Vibrational Control of Complex Networks*
(`arXiv:2408.08263v2`):

1. **Corollary 4 (`corollary_removable_edge_sets`)**:
   all four removable edge set criteria `(i)(a)-(c)`, `(ii)`, `(iii)`, and `(iv)`
   (`IsRemovableCluster` / `IsRemovableWithDriverSet`).
2. **Lemma 6 (`lemma_stable_dag`)**:
   under `a_{ii} < 0` for all `i`, acyclicity of `G(A)` implies `A.IsHurwitzStable`,
   `IsExponentiallyStabilized A 0`, and `IsAsymptoticallyStabilized A 0`.
3. **Repaired Theorem 4 (`theorem_structural_stabilizability_repaired`)**:
   if `a_{ii} < 0` for all `i` and vertex-disjoint driver sets remove edge sets `E^{(p)}` leaving
   a directed acyclic graph, then `A` is vibrationally stabilizable
   (plus `theorem_structural_stabilizability_of_single_direct_clusters`).

## Source correspondence

- `main.tex:683–726` (Section VI.B, Assumption 1 `\label{stable:scalor}`, Definition 7
  `\label{defi:remove_graph}`, Corollary 4 `\label{Coro:removable}`, Theorem 4 `\label{structural}`)
  and `main.tex:993–1005` (Appendix E, Lemma 6 `\label{lemma:stable_graph}`).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 3).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

section StructuralStabilizability

variable {n : ℕ}

/-- An edge set `E₁ ⊆ E(A)` satisfies the **removable edge-set criterion** if one of the four
conditions holds: `(i)` `E₁ = {(j, i)}` is directly, path-enabled (and non-unidirectional), or
2-cycle-enabled removable; `(ii)` `E₁ ⊆ E_rmv^dir` has longest trail at most `1`; `(iii)`
`E₁` has a unique 2-cycle edge `(j₀, i₀) ∈ E_rmv^dir` and all edges in `E₁` enter `i₀` or
all leave `j₀`; or `(iv)` `E₁` has no 2-cycle edges and all edges in `E₁` enter `i₀` or all
leave `j₀` for some 2-cycle edge `(j₀, i₀) ∈ E(A) \ E₁`. -/
def IsRemovableCluster (A : Matrix (Fin n) (Fin n) ℝ) (E₁ : Set (Fin n × Fin n)) : Prop :=
  (∃ j i : Fin n, E₁ = {(j, i)} ∧
    ((j, i) ∈ directlyRemovableEdges A ∨
      ((j, i) ∈ pathRemovableEdges A ∧ (j, i) ∉ unidirectionalEdges A) ∨
      (j, i) ∈ twoCycleRemovableEdges A)) ∨
  (E₁ ⊆ directlyRemovableEdges A ∧ LongestTrailLeOne E₁) ∨
  (∃ j₀ i₀ : Fin n, (j₀, i₀) ∈ E₁ ∧ (j₀, i₀) ∈ directlyRemovableEdges A ∧
    (∀ j i, (j, i) ∈ E₁ → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i) ∧
    ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀))) ∨
  ((∀ j i, (j, i) ∈ E₁ → ¬ HasTwoCycle A j i) ∧
    ∃ j₀ i₀ : Fin n, (networkDigraph A).Adj j₀ i₀ ∧ (j₀, i₀) ∉ E₁ ∧ HasTwoCycle A j₀ i₀ ∧
      ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀)))

theorem isRemovableCluster_def (A : Matrix (Fin n) (Fin n) ℝ) (E₁ : Set (Fin n × Fin n)) :
    IsRemovableCluster A E₁ =
      ((∃ j i : Fin n, E₁ = {(j, i)} ∧
        ((j, i) ∈ directlyRemovableEdges A ∨
          ((j, i) ∈ pathRemovableEdges A ∧ (j, i) ∉ unidirectionalEdges A) ∨
          (j, i) ∈ twoCycleRemovableEdges A)) ∨
      (E₁ ⊆ directlyRemovableEdges A ∧ LongestTrailLeOne E₁) ∨
      (∃ j₀ i₀ : Fin n, (j₀, i₀) ∈ E₁ ∧ (j₀, i₀) ∈ directlyRemovableEdges A ∧
        (∀ j i, (j, i) ∈ E₁ → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i) ∧
        ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀))) ∨
      ((∀ j i, (j, i) ∈ E₁ → ¬ HasTwoCycle A j i) ∧
        ∃ j₀ i₀ : Fin n, (networkDigraph A).Adj j₀ i₀ ∧ (j₀, i₀) ∉ E₁ ∧ HasTwoCycle A j₀ i₀ ∧
          ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀)))) := rfl

/-- Pairing of a removable edge cluster `E₁ ⊆ E(A)` with its explicit vibrational driver set
`drv ⊆ E(A)` across all four removable edge-set criteria. -/
def IsRemovableWithDriverSet (A : Matrix (Fin n) (Fin n) ℝ)
    (E₁ drv : Set (Fin n × Fin n)) : Prop :=
  (∃ j i : Fin n, E₁ = {(j, i)} ∧
    (((j, i) ∈ directlyRemovableEdges A ∧ drv = {(j, i)}) ∨
      ((networkDigraph A).Adj j i ∧ (j, i) ∉ unidirectionalEdges A ∧
        ∃ p q : Fin n, IsPathThree A j p q i ∧ drv = {(j, p), (q, i)}) ∨
      ((networkDigraph A).Adj j i ∧
        ∃ p q : Fin n, IsTrailThree A j p q i ∧
          ((p = i ∧ drv = {(j, i), (q, i)}) ∨ (q = j ∧ drv = {(j, i), (j, p)}))))) ∨
  (E₁ ⊆ directlyRemovableEdges A ∧ LongestTrailLeOne E₁ ∧ drv = E₁) ∨
  (∃ j₀ i₀ : Fin n, (j₀, i₀) ∈ E₁ ∧ (j₀, i₀) ∈ directlyRemovableEdges A ∧
    (∀ j i, (j, i) ∈ E₁ → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i) ∧
    ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀)) ∧
    drv = E₁) ∨
  ((∀ j i, (j, i) ∈ E₁ → ¬ HasTwoCycle A j i) ∧
    ∃ j₀ i₀ : Fin n, (networkDigraph A).Adj j₀ i₀ ∧ (j₀, i₀) ∉ E₁ ∧ HasTwoCycle A j₀ i₀ ∧
      ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀)) ∧
      drv = E₁ ∪ {(j₀, i₀)})

theorem isRemovableWithDriverSet_def (A : Matrix (Fin n) (Fin n) ℝ)
    (E₁ drv : Set (Fin n × Fin n)) :
    IsRemovableWithDriverSet A E₁ drv =
      ((∃ j i : Fin n, E₁ = {(j, i)} ∧
        (((j, i) ∈ directlyRemovableEdges A ∧ drv = {(j, i)}) ∨
          ((networkDigraph A).Adj j i ∧ (j, i) ∉ unidirectionalEdges A ∧
            ∃ p q : Fin n, IsPathThree A j p q i ∧ drv = {(j, p), (q, i)}) ∨
          ((networkDigraph A).Adj j i ∧
            ∃ p q : Fin n, IsTrailThree A j p q i ∧
              ((p = i ∧ drv = {(j, i), (q, i)}) ∨ (q = j ∧ drv = {(j, i), (j, p)}))))) ∨
      (E₁ ⊆ directlyRemovableEdges A ∧ LongestTrailLeOne E₁ ∧ drv = E₁) ∨
      (∃ j₀ i₀ : Fin n, (j₀, i₀) ∈ E₁ ∧ (j₀, i₀) ∈ directlyRemovableEdges A ∧
        (∀ j i, (j, i) ∈ E₁ → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i) ∧
        ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀)) ∧
        drv = E₁) ∨
      ((∀ j i, (j, i) ∈ E₁ → ¬ HasTwoCycle A j i) ∧
        ∃ j₀ i₀ : Fin n, (networkDigraph A).Adj j₀ i₀ ∧ (j₀, i₀) ∉ E₁ ∧ HasTwoCycle A j₀ i₀ ∧
          ((∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀)) ∧
          drv = E₁ ∪ {(j₀, i₀)})) := rfl

/-- An edge cluster `E₁` satisfies `IsRemovableCluster` iff it pairs with a driver set `drv`
under `IsRemovableWithDriverSet`. -/
theorem isRemovableCluster_iff_exists_isRemovableWithDriverSet
    {A : Matrix (Fin n) (Fin n) ℝ} {E₁ : Set (Fin n × Fin n)} :
    IsRemovableCluster A E₁ ↔ ∃ drv, IsRemovableWithDriverSet A E₁ drv := by
  constructor
  · rintro (⟨j, i, rfl, hdir | ⟨hpat, hnot⟩ | hcyc⟩ | ⟨hsub, htr⟩ |
        ⟨j₀, i₀, hm, hd, hu, hh⟩ | ⟨hno2, j₀, i₀, ha, hn, h2, hh⟩)
    · exact ⟨{(j, i)}, Or.inl ⟨j, i, rfl, Or.inl ⟨hdir, rfl⟩⟩⟩
    · obtain ⟨hji, p, q, hp⟩ := hpat
      exact ⟨{(j, p), (q, i)}, Or.inl ⟨j, i, rfl, Or.inr (Or.inl ⟨hji, hnot, p, q, hp, rfl⟩)⟩⟩
    · obtain ⟨hji, p, q, ht, hpq⟩ := hcyc
      rcases hpq with hpi | hqj
      · exact ⟨{(j, i), (q, i)},
          Or.inl ⟨j, i, rfl, Or.inr (Or.inr ⟨hji, p, q, ht, Or.inl ⟨hpi, rfl⟩⟩)⟩⟩
      · exact ⟨{(j, i), (j, p)},
          Or.inl ⟨j, i, rfl, Or.inr (Or.inr ⟨hji, p, q, ht, Or.inr ⟨hqj, rfl⟩⟩)⟩⟩
    · exact ⟨E₁, Or.inr (Or.inl ⟨hsub, htr, rfl⟩)⟩
    · exact ⟨E₁, Or.inr (Or.inr (Or.inl ⟨j₀, i₀, hm, hd, hu, hh, rfl⟩))⟩
    · exact ⟨E₁ ∪ {(j₀, i₀)}, Or.inr (Or.inr (Or.inr ⟨hno2, j₀, i₀, ha, hn, h2, hh, rfl⟩))⟩
  · rintro ⟨drv, ⟨j, i, rfl, ⟨hdir, _⟩ | ⟨hji, hnot, p, q, hp, _⟩ |
        ⟨hji, p, q, ht, ⟨hpi, _⟩ | ⟨hqj, _⟩⟩⟩ | ⟨hsub, htr, _⟩ |
        ⟨j₀, i₀, hm, hd, hu, hh, _⟩ | ⟨hno2, j₀, i₀, ha, hn, h2, hh, _⟩⟩
    · exact Or.inl ⟨j, i, rfl, Or.inl hdir⟩
    · exact Or.inl ⟨j, i, rfl, Or.inr (Or.inl ⟨⟨hji, p, q, hp⟩, hnot⟩)⟩
    · exact Or.inl ⟨j, i, rfl, Or.inr (Or.inr ⟨hji, p, q, ht, Or.inl hpi⟩)⟩
    · exact Or.inl ⟨j, i, rfl, Or.inr (Or.inr ⟨hji, p, q, ht, Or.inr hqj⟩)⟩
    · exact Or.inr (Or.inl ⟨hsub, htr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j₀, i₀, hm, hd, hu, hh⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hno2, j₀, i₀, ha, hn, h2, hh⟩))

private lemma removal_matrix_facts {A : Matrix (Fin n) (Fin n) ℝ} {E₁ : Set (Fin n × Fin n)}
    (hE₁_sub : E₁ ⊆ (networkDigraph A).arcSet) :
    let Δ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b ↦ @ite ℝ ((b, a) ∈ E₁) (Classical.propDecidable _) (-A a b) 0
    (∀ i, Δ i i = 0) ∧
      (networkDigraph Δ).arcSet = E₁ ∧
      (∀ a b, (A + Δ) a b ≠ A a b → a ∈ edgeVertices E₁ ∧ b ∈ edgeVertices E₁) ∧
      (∀ x y, (networkDigraph (A + Δ)).Adj x y ↔ (networkDigraph A).Adj x y ∧ (x, y) ∉ E₁) ∧
      (∀ i, (A + Δ) i i = A i i) := by
  classical
  intro Δ
  have hdiag : ∀ i, Δ i i = 0 := fun i ↦ by
    have hnot : (i, i) ∉ E₁ := fun h ↦ (hE₁_sub h).1 rfl
    simp [Δ, hnot]
  have harc : (networkDigraph Δ).arcSet = E₁ := by
    ext ⟨x, y⟩
    simp only [Digraph.mem_arcSet_iff, networkDigraph_adj, Δ, Matrix.of_apply]
    constructor
    · rintro ⟨_, hnz⟩; by_contra hnot; simp [hnot] at hnz
    · intro hxy; exact ⟨(hE₁_sub hxy).1, by simp [hxy, (hE₁_sub hxy).2]⟩
  refine ⟨hdiag, harc, ?_, ?_, fun i ↦ by simp [hdiag i]⟩
  · intro a b hab
    have hΔnz : Δ a b ≠ 0 := by simpa [Matrix.add_apply] using hab
    have hmem : (b, a) ∈ E₁ := by by_contra hnot; simp [Δ, hnot] at hΔnz
    exact ⟨⟨b, Or.inl hmem⟩, ⟨a, Or.inr hmem⟩⟩
  · intro x y
    by_cases hxy : (x, y) ∈ E₁ <;> simp [networkDigraph_adj, Δ, hxy]

private lemma exists_removal_cluster_multi_direct {A : Matrix (Fin n) (Fin n) ℝ}
    {E₁ : Set (Fin n × Fin n)} (hE₁_sub : E₁ ⊆ (networkDigraph A).arcSet)
    (hsub_dir : E₁ ⊆ directlyRemovableEdges A) (htrail : LongestTrailLeOne E₁)
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ E₁ → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ E₁ → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b → a ∈ edgeVertices E₁ ∧ b ∈ edgeVertices E₁) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq E₁ a b) ∧
      (∀ j i, (networkDigraph Abar).Adj j i ↔ (networkDigraph A).Adj j i ∧ (j, i) ∉ E₁) ∧
      (∀ i, Abar i i = A i i) := by
  classical
  let Δ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b ↦ @ite ℝ ((b, a) ∈ E₁) (Classical.propDecidable _) (-A a b) 0
  obtain ⟨_, hdrv_eq, hvert, hadj, hdiag_eq⟩ := removal_matrix_facts hE₁_sub
  have hsub_sgn : SignGraphSubset Δ (unidirectionalMatrix A) := by
    intro y x hΔnz
    have hmem : (x, y) ∈ E₁ := by by_contra hnot; simp [Δ, hnot] at hΔnz
    have hdir := hsub_dir hmem
    have huni : (x, y) ∈ unidirectionalEdges A := mem_unidirectionalEdges.mpr ⟨hdir.1.1, hdir.1.2.2⟩
    have huni_nz : unidirectionalMatrix A y x ≠ 0 := by
      rw [unidirectionalMatrix_apply_eq_sign huni]
      rcases lt_or_gt_of_ne hdir.1.2.2 with hneg | hpos
      · simp [Real.sign_of_neg hneg]
      · simp [Real.sign_of_pos hpos]
    refine ⟨huni_nz, ?_⟩
    rw [unidirectionalMatrix_apply_eq_sign huni]
    simp only [Δ, Matrix.of_apply, hmem, ↓reduceIte, Real.sign_neg]
    rw [hdir.2]
    rcases lt_or_gt_of_ne hdir.1.2.2 with hneg | hpos
    · simp [Real.sign_of_neg hneg, Real.sign_neg]
    · simp [Real.sign_of_pos hpos]
  have hlt_Δ : LongestTrailLeOne (networkDigraph Δ).arcSet := by
    rintro ⟨a, b, c, hab, hbc⟩
    exact htrail ⟨a, b, c, hdrv_eq ▸ hab, hdrv_eq ▸ hbc⟩
  have hc : IsClusterRealizable A Δ E₁ :=
    isClusterRealizable_multi_direct hsub_sgn hlt_Δ hdrv_eq.symm
  obtain ⟨u, freq, hAs, hUs, hfb, hno2, _, hsum⟩ :=
    exists_sinusoidal_design_of_isClusterRealizable hc base hbase
  exact ⟨u, freq, A + Δ, hAs, hUs, hfb, hno2, hvert,
    fun a b ↦ by rw [Matrix.add_apply, hsum a b], hadj, hdiag_eq⟩

private lemma exists_removal_cluster_multi_joint {A : Matrix (Fin n) (Fin n) ℝ}
    {E₁ : Set (Fin n × Fin n)} {j₀ i₀ : Fin n} (hE₁_sub : E₁ ⊆ (networkDigraph A).arcSet)
    (hmem0 : (j₀, i₀) ∈ E₁) (hdir0 : (j₀, i₀) ∈ directlyRemovableEdges A)
    (huniq : ∀ j i, (j, i) ∈ E₁ → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i)
    (hhom : (∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀))
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ E₁ → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ E₁ → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b → a ∈ edgeVertices E₁ ∧ b ∈ edgeVertices E₁) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq E₁ a b) ∧
      (∀ j i, (networkDigraph Abar).Adj j i ↔ (networkDigraph A).Adj j i ∧ (j, i) ∉ E₁) ∧
      (∀ i, Abar i i = A i i) := by
  classical
  let Δ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b ↦ @ite ℝ ((b, a) ∈ E₁) (Classical.propDecidable _) (-A a b) 0
  obtain ⟨hdiag, hdrv_eq, hvert, hadj, hdiag_eq⟩ := removal_matrix_facts hE₁_sub
  have hsgn0 : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀ := by
    have huni : (j₀, i₀) ∈ unidirectionalEdges A :=
      mem_unidirectionalEdges.mpr ⟨hdir0.1.1, hdir0.1.2.2⟩
    rw [unidirectionalMatrix_apply_eq_sign huni]
    simp only [Δ, Matrix.of_apply, hmem0, ↓reduceIte, Real.sign_neg]
    exact congrArg Neg.neg hdir0.2
  have hc : IsClusterRealizable A Δ E₁ := by
    have hΔ0 : (networkDigraph Δ).Adj j₀ i₀ := Digraph.mem_arcSet_iff.mp (hdrv_eq.symm ▸ hmem0)
    refine isClusterRealizable_multi_joint hdiag (hdrv_eq ▸ hE₁_sub) hdir0.1 hΔ0
      hsgn0 (fun x y hxy hne ↦ huniq x y (hdrv_eq ▸ hxy) hne) ?_ hdrv_eq.symm
    rcases hhom with h | h
    · exact Or.inl fun x y hxy ↦ h x y (hdrv_eq ▸ hxy)
    · exact Or.inr fun x y hxy ↦ h x y (hdrv_eq ▸ hxy)
  obtain ⟨u, freq, hAs, hUs, hfb, hno2, _, hsum⟩ :=
    exists_sinusoidal_design_of_isClusterRealizable hc base hbase
  exact ⟨u, freq, A + Δ, hAs, hUs, hfb, hno2, hvert,
    fun a b ↦ by rw [Matrix.add_apply, hsum a b], hadj, hdiag_eq⟩

private lemma exists_removal_cluster_noTwoCycle_helper {A : Matrix (Fin n) (Fin n) ℝ}
    {E₁ : Set (Fin n × Fin n)} {j₀ i₀ : Fin n} (hE₁_sub : E₁ ⊆ (networkDigraph A).arcSet)
    (hno2_E : ∀ j i, (j, i) ∈ E₁ → ¬ HasTwoCycle A j i)
    (hadj0 : (networkDigraph A).Adj j₀ i₀) (hnot0 : (j₀, i₀) ∉ E₁)
    (h2cyc0 : HasTwoCycle A j₀ i₀)
    (hhom : (∀ j i, (j, i) ∈ E₁ → i = i₀) ∨ (∀ j i, (j, i) ∈ E₁ → j = j₀))
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ E₁ ∪ {(j₀, i₀)} → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ E₁ ∪ {(j₀, i₀)} → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ E₁ ∪ {(j₀, i₀)}, ∀ e₂ ∈ E₁ ∪ {(j₀, i₀)}, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b →
        a ∈ edgeVertices (E₁ ∪ {(j₀, i₀)}) ∧ b ∈ edgeVertices (E₁ ∪ {(j₀, i₀)})) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq (E₁ ∪ {(j₀, i₀)}) a b) ∧
      (∀ j i, (networkDigraph Abar).Adj j i ↔ (networkDigraph A).Adj j i ∧ (j, i) ∉ E₁) ∧
      (∀ i, Abar i i = A i i) := by
  classical
  let Δ₀ : ℝ := if A j₀ i₀ < 0 then |A i₀ j₀| + 1 else -(|A i₀ j₀| + 1)
  have hΔ₀_nz : Δ₀ ≠ 0 := by
    dsimp [Δ₀]; split_ifs with h <;> linarith [abs_nonneg (A i₀ j₀)]
  have hA_plus_Δ₀_nz : A i₀ j₀ + Δ₀ ≠ 0 := by
    dsimp [Δ₀]; split_ifs with h
    · linarith [neg_abs_le (A i₀ j₀)]
    · linarith [le_abs_self (A i₀ j₀)]
  let Δ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if (a, b) = (i₀, j₀) then Δ₀ else if (b, a) ∈ E₁ then -A a b else 0
  have hdiag : ∀ i, Δ i i = 0 := fun i ↦ by
    have hne0' : ¬ (i = i₀ ∧ i = j₀) := fun h ↦ hadj0.1 (h.2.symm.trans h.1)
    have hnot : (i, i) ∉ E₁ := fun h ↦ (hE₁_sub h).1 rfl
    simp [Δ, hne0', hnot]
  have hdrv_eq : (networkDigraph Δ).arcSet = E₁ ∪ {(j₀, i₀)} := by
    ext ⟨x, y⟩
    simp only [Digraph.mem_arcSet_iff, networkDigraph_adj, Δ, Matrix.of_apply, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hnz⟩
      by_cases hxy : (y, x) = (i₀, j₀)
      · rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
        exact Or.inr rfl
      · simp only [hxy, ↓reduceIte] at hnz
        left; by_contra hnot; simp [hnot] at hnz
    · rintro (hxy | hxy)
      · have hne0 : (y, x) ≠ (i₀, j₀) := fun h ↦ by
          rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hnot0 hxy
        exact ⟨(hE₁_sub hxy).1,
          by simp only [hne0, ↓reduceIte, hxy, neg_ne_zero]; exact (hE₁_sub hxy).2⟩
      · rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
        exact ⟨hadj0.1, by simp [hΔ₀_nz]⟩
  have hsgn0 : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀ := by
    have huni : (j₀, i₀) ∈ unidirectionalEdges A :=
      mem_unidirectionalEdges.mpr ⟨h2cyc0.1, h2cyc0.2.2⟩
    rw [unidirectionalMatrix_apply_eq_sign huni]
    simp only [Δ, Matrix.of_apply, ↓reduceIte, Δ₀]
    split_ifs with hneg
    · rw [Real.sign_of_pos (by positivity), Real.sign_of_neg hneg]; ring
    · have hpos : 0 < A j₀ i₀ := lt_of_le_of_ne (not_lt.mp hneg) h2cyc0.2.2.symm
      have hneg2 : -(|A i₀ j₀| + 1) < 0 := by linarith [abs_nonneg (A i₀ j₀)]
      rw [Real.sign_of_neg hneg2, Real.sign_of_pos hpos]
  have hc : IsClusterRealizable A Δ (E₁ ∪ {(j₀, i₀)}) := by
    refine isClusterRealizable_multi_joint hdiag ?_ h2cyc0 ?_ hsgn0 ?_ ?_ hdrv_eq.symm
    · rw [hdrv_eq]; exact Set.union_subset hE₁_sub (Set.singleton_subset_iff.mpr hadj0)
    · exact ⟨hadj0.1, by simp [Δ, hΔ₀_nz]⟩
    · intro x y hxy hne
      rcases (hdrv_eq ▸ hxy : (x, y) ∈ E₁ ∪ {(j₀, i₀)}) with hE | h0
      · exact hno2_E x y hE
      · exact False.elim (hne h0)
    · rcases hhom with h | h
      · refine Or.inl fun x y hxy ↦ ?_
        rcases (hdrv_eq ▸ hxy : (x, y) ∈ E₁ ∪ {(j₀, i₀)}) with hE | h0
        · exact h x y hE
        · exact congrArg Prod.snd h0
      · refine Or.inr fun x y hxy ↦ ?_
        rcases (hdrv_eq ▸ hxy : (x, y) ∈ E₁ ∪ {(j₀, i₀)}) with hE | h0
        · exact h x y hE
        · exact congrArg Prod.fst h0
  obtain ⟨u, freq, hAs, hUs, hfb, hno2, _, hsum⟩ :=
    exists_sinusoidal_design_of_isClusterRealizable hc base hbase
  refine ⟨u, freq, A + Δ, hAs, hUs, hfb, hno2, ?_, ?_, ?_, fun k ↦ by simp [hdiag k]⟩
  · intro a b hab
    have hΔnz : Δ a b ≠ 0 := by simpa [Matrix.add_apply] using hab
    have hne : a ≠ b := fun heq ↦ hΔnz (heq ▸ hdiag a)
    have hmem : (b, a) ∈ E₁ ∪ {(j₀, i₀)} := hdrv_eq ▸ ⟨hne.symm, hΔnz⟩
    exact ⟨⟨b, Or.inl hmem⟩, ⟨a, Or.inr hmem⟩⟩
  · intro a b; rw [Matrix.add_apply, hsum a b]
  · intro x y
    by_cases hxy : (x, y) ∈ E₁
    · have hne0 : ¬ (y = i₀ ∧ x = j₀) := fun ⟨hy, hx⟩ ↦
        hnot0 (by rw [← hx, ← hy]; exact hxy)
      simp [networkDigraph_adj, Δ, hne0, hxy]
    · by_cases h0 : (x, y) = (j₀, i₀)
      · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩
        simp [networkDigraph_adj, Δ, hA_plus_Δ₀_nz, hadj0.1, hadj0.2, hnot0]
      · have hne0 : ¬ (y = i₀ ∧ x = j₀) := fun ⟨hy, hx⟩ ↦ h0 (Prod.ext hx hy)
        simp [networkDigraph_adj, Δ, hne0, hxy]

private lemma exists_removal_cluster_of_isRemovableWithDriverSet {A : Matrix (Fin n) (Fin n) ℝ}
    {E₁ drv : Set (Fin n × Fin n)} (hE₁_sub : E₁ ⊆ (networkDigraph A).arcSet)
    (hrmv : IsRemovableWithDriverSet A E₁ drv) (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ drv → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ drv → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ drv, ∀ e₂ ∈ drv, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b → a ∈ edgeVertices drv ∧ b ∈ edgeVertices drv) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq drv a b) ∧
      (∀ j i, (networkDigraph Abar).Adj j i ↔ (networkDigraph A).Adj j i ∧ (j, i) ∉ E₁) ∧
      (∀ i, Abar i i = A i i) := by
  rcases hrmv with ⟨j, i, rfl, hcase⟩ | ⟨hsub_dir, htrail, rfl⟩ |
      ⟨j₀, i₀, hmem0, hdir0, huniq, hhom, rfl⟩ |
      ⟨hno2_E, j₀, i₀, hadj0, hnot0, h2cyc0, hhom, rfl⟩
  · rcases hcase with ⟨hdir, rfl⟩ | ⟨hji, hnot_uni, p, q, hpath, rfl⟩ |
        ⟨hji, p, q, ht, hcase_pq⟩
    · exact exists_removal_cluster_direct hdir base hbase
    · exact exists_removal_cluster_path hji hnot_uni hpath base hbase
    · rcases hcase_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact exists_removal_cluster_twoCycle_S2 hji ht base hbase
      · exact exists_removal_cluster_twoCycle_S3 hji ht base hbase
  · exact exists_removal_cluster_multi_direct hE₁_sub hsub_dir htrail base hbase
  · exact exists_removal_cluster_multi_joint hE₁_sub hmem0 hdir0 huniq hhom base hbase
  · exact exists_removal_cluster_noTwoCycle_helper hE₁_sub hno2_E hadj0 hnot0 h2cyc0 hhom
      base hbase

/-- Every edge set `E₁ ⊆ E(A)` satisfying one of the four removable cluster criteria
(`IsRemovableCluster`) is vibrationally removable (`IsRemovableEdgeSet A E₁`). -/
theorem corollary_removable_edge_sets {A : Matrix (Fin n) (Fin n) ℝ} {E₁ : Set (Fin n × Fin n)}
    (hE₁_sub : E₁ ⊆ (networkDigraph A).arcSet) (hcond : IsRemovableCluster A E₁) :
    IsRemovableEdgeSet A E₁ := by
  classical
  obtain ⟨drv, hrmv⟩ := isRemovableCluster_iff_exists_isRemovableWithDriverSet.mp hcond
  obtain ⟨u, freq, Abar, hAs, hUs, hfb, hno2, _, hsum, hadj, _⟩ :=
    exists_removal_cluster_of_isRemovableWithDriverSet hE₁_sub hrmv (n * n + 1) (Nat.succ_pos _)
  obtain ⟨V, hVad, hreal⟩ :=
    realizesAveragedMatrix_of_vertexDisjoint_banded_designs (r := 1) (A := A) (drv := fun _ ↦ drv)
      (up := fun _ ↦ u) (freqp := fun _ ↦ freq) (Abarp := fun _ ↦ Abar)
      (fun p q hpq ↦ False.elim (hpq (Subsingleton.elim p q)))
      (fun _ ↦ hAs) (fun _ ↦ hUs)
      (fun p a b ↦ by
        obtain ⟨k, hk1, hk2, hkeq⟩ := hfb a b
        exact ⟨k, by simpa only [Fin.eq_zero p, Fin.val_zero, zero_add, one_mul] using hk1,
          by simpa only [Fin.eq_zero p, Fin.val_zero, zero_add, one_mul] using hk2, hkeq⟩)
      (fun _ ↦ hno2) (fun _ ↦ hsum)
  have hAbar_eq : (Matrix.of fun a b ↦ A a b + ∑ _p : Fin 1, (Abar a b - A a b)) = Abar := by
    ext a b; simp
  rw [hAbar_eq] at hreal
  exact ⟨hE₁_sub, V, Abar, hVad, hreal, hadj⟩

/-- If every diagonal entry of `A` is strictly negative (`∀ i, A i i < 0`) and the unweighted
interconnection digraph `G(A)` is a directed acyclic graph (DAG), then `A` is Hurwitz stable,
exponentially stabilized, and asymptotically stabilized (without vibrational control). -/
theorem lemma_stable_dag {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, A i i < 0) (hacyc : (networkDigraph A).IsAcyclic) :
    A.IsHurwitzStable ∧ IsExponentiallyStabilized A 0 ∧ IsAsymptoticallyStabilized A 0 := by
  have hHur : A.IsHurwitzStable := Digraph.isHurwitzStable_of_isAcyclic_of_diag_neg hacyc hdiag
  exact ⟨hHur, isExponentiallyStabilized_zero_of_isHurwitzStable hHur⟩

/-- **Structural vibrational stabilizability (repaired)**:
If `∀ i, A i i < 0`, each edge set `E_rmv p ⊆ E(A)` satisfies a removable cluster criterion paired
with driver set `drv p` (`IsRemovableWithDriverSet A (E_rmv p) (drv p)`), the driver sets `drv`
are **vertex-disjoint** (`IsVertexDisjointDriverSets drv`), and removing `⋃ p, E_rmv p` from `G(A)`
yields a directed acyclic graph (DAG), then `A` is vibrationally stabilizable. -/
theorem theorem_structural_stabilizability_repaired {r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {E_rmv drv : Fin r → Set (Fin n × Fin n)}
    (hdiag : ∀ i, A i i < 0)
    (hsub : ∀ p, E_rmv p ⊆ (networkDigraph A).arcSet)
    (hrmv : ∀ p, IsRemovableWithDriverSet A (E_rmv p) (drv p))
    (hacyc : (⟨fun j i : Fin n ↦ (networkDigraph A).Adj j i ∧
      ∀ p : Fin r, (j, i) ∉ E_rmv p⟩ : Digraph (Fin n)).IsAcyclic)
    (hdisj : IsVertexDisjointDriverSets drv) :
    IsVibrationallyStabilizable A := by
  classical
  have hdes : ∀ p : Fin r, ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ drv p → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ drv p → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, (p.1 + 1) * (n * n + 1) ≤ k ∧
        k < (p.1 + 1) * (n * n + 1) + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ drv p, ∀ e₂ ∈ drv p, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b → a ∈ edgeVertices (drv p) ∧ b ∈ edgeVertices (drv p)) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq (drv p) a b) ∧
      (∀ j i, (networkDigraph Abar).Adj j i ↔
        (networkDigraph A).Adj j i ∧ (j, i) ∉ E_rmv p) ∧
      (∀ i, Abar i i = A i i) := fun p ↦
    exists_removal_cluster_of_isRemovableWithDriverSet (hsub p) (hrmv p)
      ((p.1 + 1) * (n * n + 1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  choose up freqp Abarp hAsupp hUsupp hfreq_bnd hno2p hvert hsum_p hadj_p hdiag_p using hdes
  obtain ⟨V, hVad, hreal⟩ :=
    realizesAveragedMatrix_of_vertexDisjoint_banded_designs hdisj hAsupp hUsupp hfreq_bnd hno2p
      hsum_p
  let Abar : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b ↦ A a b + ∑ p : Fin r, (Abarp p a b - A a b)
  have hAbar_diag : ∀ i, Abar i i < 0 := fun i ↦ by
    have hsum0 : (∑ p : Fin r, (Abarp p i i - A i i)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hdiag_p p i, sub_self]
    simp only [Abar, Matrix.of_apply, hsum0, add_zero]
    exact hdiag i
  have hAbar_adj : ∀ j i, (networkDigraph Abar).Adj j i ↔
      (networkDigraph A).Adj j i ∧ ∀ p : Fin r, (j, i) ∉ E_rmv p := by
    intro j i
    have hatmost : ∀ p q : Fin r, Abarp p i j ≠ A i j → Abarp q i j ≠ A i j → p = q := by
      intro p q hp hq
      by_contra hpq
      exact (hdisj hpq).notMem_of_mem_left (hvert p i j hp).1 (hvert q i j hq).1
    have hval : (∃ p : Fin r, Abarp p i j ≠ A i j) ∨ (∀ p : Fin r, Abarp p i j = A i j) := by
      by_cases hex : ∃ p : Fin r, Abarp p i j ≠ A i j
      · exact Or.inl hex
      · push Not at hex; exact Or.inr hex
    rcases hval with ⟨p, hp⟩ | hnone
    · have hsum_eq : Abar i j = Abarp p i j := by
        simp only [Abar, Matrix.of_apply]
        rw [Finset.sum_eq_single p (fun q _ hqp ↦ by
          by_contra hnz
          exact hqp (hatmost q p (sub_ne_zero.mp hnz) hp)) (by simp)]
        ring
      have hadj_p' := hadj_p p j i
      simp only [networkDigraph_adj] at hadj_p' ⊢
      constructor
      · intro h
        have h1 : j ≠ i ∧ Abarp p i j ≠ 0 := ⟨h.1, hsum_eq ▸ h.2⟩
        have h2 := hadj_p'.mp h1
        refine ⟨h2.1, fun q ↦ ?_⟩
        by_cases hqp : q = p
        · exact hqp ▸ h2.2
        · intro hmem
          have hq_adj : ¬ (networkDigraph (Abarp q)).Adj j i := fun hq ↦
            (hadj_p q j i).mp hq |>.2 hmem
          have hAbar_q0 : Abarp q i j = 0 := by
            by_contra hnz; exact hq_adj ⟨h.1, hnz⟩
          have hq_ne : Abarp q i j ≠ A i j := by rw [hAbar_q0]; exact h2.1.2.symm
          exact hqp (hatmost q p hq_ne hp)
      · rintro ⟨hA, hnot⟩
        have h1 := hadj_p'.mpr ⟨hA, hnot p⟩
        exact ⟨h1.1, hsum_eq.symm ▸ h1.2⟩
    · have hsum_eq : Abar i j = A i j := by
        simp only [Abar, Matrix.of_apply]
        have hz : (∑ p : Fin r, (Abarp p i j - A i j)) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by rw [hnone p, sub_self]
        rw [hz, add_zero]
      simp only [networkDigraph_adj, hsum_eq]
      constructor
      · intro hA
        refine ⟨hA, fun p hmem ↦ ?_⟩
        have hq_adj : ¬ (networkDigraph (Abarp p)).Adj j i := fun hq ↦
          (hadj_p p j i).mp hq |>.2 hmem
        have hAbar_p0 : Abarp p i j = 0 := by
          by_contra hnz; exact hq_adj ⟨hA.1, hnz⟩
        rw [hnone p] at hAbar_p0
        exact hA.2 hAbar_p0
      · rintro ⟨hA, _⟩; exact hA
  have hAbar_acyc : (networkDigraph Abar).IsAcyclic := by
    have hle : networkDigraph Abar ≤
        (⟨fun j i : Fin n ↦ (networkDigraph A).Adj j i ∧ ∀ p : Fin r, (j, i) ∉ E_rmv p⟩ :
          Digraph (Fin n)) := fun j i h ↦ (hAbar_adj j i).mp h
    exact hacyc.anti hle
  exact hreal.isVibrationallyStabilizable_of_isHurwitzStable hVad
    (lemma_stable_dag hAbar_diag hAbar_acyc).1

/-- Structural vibrational stabilizability when each removable edge cluster is a singleton
directly removable edge `{e p}` with vertex-disjoint driver sets. -/
theorem theorem_structural_stabilizability_of_single_direct_clusters {r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin r → Fin n × Fin n}
    (hdiag : ∀ i, A i i < 0)
    (hdir : ∀ p, (e p) ∈ directlyRemovableEdges A)
    (hacyc : (⟨fun j i : Fin n ↦ (networkDigraph A).Adj j i ∧
      ∀ p : Fin r, (j, i) ≠ e p⟩ : Digraph (Fin n)).IsAcyclic)
    (hdisj : IsVertexDisjointDriverSets (fun p ↦ ({e p} : Set (Fin n × Fin n)))) :
    IsVibrationallyStabilizable A :=
  theorem_structural_stabilizability_repaired hdiag
    (fun p ↦ Set.singleton_subset_iff.mpr (hdir p).1.1)
    (fun p ↦ Or.inl ⟨(e p).1, (e p).2, rfl, Or.inl ⟨hdir p, rfl⟩⟩)
    (by simpa only [Set.mem_singleton_iff] using hacyc)
    hdisj

end StructuralStabilizability

end Papers.arxiv_2408_08263
