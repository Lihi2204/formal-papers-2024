module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2406_06922.Irreducibility
public import Papers.arxiv_2406_06922.Preliminaries
public import Papers.arxiv_2406_06922.Rayleigh

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Positive Semidefiniteness of $B_\alpha$-Matrices and the Critical Threshold $\beta_o(G)$

This module formalizes Section 3 of `arXiv:2406.06922v1`:

1. **Irreducibility of $B_\alpha(G)$**: permutation irreducibility for connected graphs at
   `α ≠ 1 / 2`, and matrix irreducibility for nontrivial connected graphs on `(1 / 2, 1]`.
2. **Uniform continuity of $B_\alpha$-eigenvalues**: quantitative Lipschitz bound in terms of
   `2 * μ₁(G) + Δ(G)`, `LipschitzWith`, and uniform continuity on `[0, 1]` (and `ℝ`).
3. **The critical threshold $\beta_o(G)$**: existence in `[1 / 2, 1)`, vanishing of the
   smallest eigenvalue at `betaZero G`, and strict negativity above `betaZero G` up to `1`.
4. **Positive definiteness, positive semidefiniteness, and indefiniteness**: positive definiteness
   on `(0, 2 / 3)` for connected graphs and graphs without isolated vertices, `2 / 3 ≤ betaZero G`,
   complete positive-semidefiniteness characterization on `[0, betaZero G]`, and indefiniteness
   characterization on `(betaZero G, 1]`.
5. **Regular graphs and Hoffman bound**: exact eigenvalue formulas on `[1 / 2, ∞)` and
   `(-∞, 1 / 2]`, closed form for `betaZero G`, and the `betaZero G` upper bound on `G.indepNum`.

## Main declarations

- `isPermIrreducible_bAlphaMatrix_of_connected`, `isIrreducible_bAlphaMatrix_of_connected`.
- `abs_bAlphaEigenvalues_sub_le`, `lipschitzWith_bAlphaEigenvalues`,
  `uniformContinuous_bAlphaEigenvalues`, `uniformContinuousOn_bAlphaEigenvalues`,
  `continuous_bAlphaEigenvalues`.
- `betaZero`, `betaZero_def`, `exists_mem_Ico_half_one_bAlphaEigenvalues_last_eq_zero`,
  `half_le_betaZero`, `betaZero_lt_one`, `betaZero_mem_Ioo`,
  `bAlphaEigenvalues_last_betaZero_eq_zero`, `bAlphaEigenvalues_last_neg_of_betaZero_lt`.
- `posDef_bAlphaMatrix_of_connected`, `posDef_bAlphaMatrix_of_forall_degree_pos`,
  `two_thirds_le_betaZero`, `posSemidef_bAlphaMatrix_iff`, `IsIndefinite`, `isIndefinite_def`,
  `isIndefinite_iff`, `isIndefinite_iff_eigenvalues₀`, `isIndefinite_bAlphaMatrix_iff`.
- `IsRegularOfDegree.bAlphaEigenvalues_eq_of_half_le`,
  `IsRegularOfDegree.bAlphaEigenvalues_eq_of_le_half`, `IsRegularOfDegree.betaZero_eq`,
  `IsRegularOfDegree.indepNum_le_card_mul_one_sub_betaZero_div`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Section 3:
- `\label{ieq1}` (irreducibility of `B_α`): `isPermIrreducible_bAlphaMatrix_of_connected`,
  `isIrreducible_bAlphaMatrix_of_connected`.
- `\label{Th3.1}`: `abs_bAlphaEigenvalues_sub_le`, `lipschitzWith_bAlphaEigenvalues`,
  `uniformContinuous_bAlphaEigenvalues`, `uniformContinuousOn_bAlphaEigenvalues`.
- Critical threshold `β₀`: `betaZero`, `exists_mem_Ico_half_one_bAlphaEigenvalues_last_eq_zero`,
  `half_le_betaZero`, `betaZero_lt_one`, `betaZero_mem_Ioo`,
  `bAlphaEigenvalues_last_betaZero_eq_zero`, `bAlphaEigenvalues_last_neg_of_betaZero_lt`.
- `\label{Th3.2}`: `posDef_bAlphaMatrix_of_connected`.
- `\label{Cor 3.2}`: `posDef_bAlphaMatrix_of_forall_degree_pos`.
- Lower bound and characterization of positive semidefiniteness:
  `two_thirds_le_betaZero`, `posSemidef_bAlphaMatrix_iff`.
- Indefinite matrices and characterization on `(β₀, 1]`:
  `IsIndefinite`, `isIndefinite_iff_eigenvalues₀`, `isIndefinite_bAlphaMatrix_iff`.
- Regular-graph threshold and independence-number bound:
  `IsRegularOfDegree.bAlphaEigenvalues_eq_of_half_le`,
  `IsRegularOfDegree.bAlphaEigenvalues_eq_of_le_half`, `IsRegularOfDegree.betaZero_eq`,
  `IsRegularOfDegree.indepNum_le_card_mul_one_sub_betaZero_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Matrix Polynomial

/-! ### 1. Irreducibility of $B_\alpha(G)$ -/

section IrreducibilityBAlpha

private noncomputable def adjPathToBAlphaPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} (hα₀ : 1 / 2 < α) :
    ∀ {a b : V}, @Quiver.Path V (G.adjMatrix ℝ).toQuiver a b →
      @Quiver.Path V (bAlphaMatrix G α).toQuiver a b
  | a, _, @Quiver.Path.nil _ (G.adjMatrix ℝ).toQuiver _ =>
    @Quiver.Path.nil V (bAlphaMatrix G α).toQuiver a
  | _, _, @Quiver.Path.cons _ (G.adjMatrix ℝ).toQuiver _ b c q e =>
    have hadj : G.Adj b c := by
      have hpos : (0 : ℝ) < G.adjMatrix ℝ b c := e.down
      by_contra hnot
      simp [adjMatrix_apply, hnot] at hpos
    have hpos' : (0 : ℝ) < bAlphaMatrix G α b c := by
      rw [bAlphaMatrix_apply_of_adj α hadj]
      linarith
    @Quiver.Path.cons V (bAlphaMatrix G α).toQuiver _ b c
      (adjPathToBAlphaPath hα₀ q) (PLift.up hpos')

private lemma adjPathToBAlphaPath_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} (hα₀ : 1 / 2 < α) :
    ∀ {a b : V} (p : @Quiver.Path V (G.adjMatrix ℝ).toQuiver a b),
      @Quiver.Path.length V (bAlphaMatrix G α).toQuiver _ _ (adjPathToBAlphaPath hα₀ p) =
        @Quiver.Path.length V (G.adjMatrix ℝ).toQuiver _ _ p
  | _, _, @Quiver.Path.nil _ (G.adjMatrix ℝ).toQuiver _ => by
    simp only [adjPathToBAlphaPath, Quiver.Path.length]
  | _, _, @Quiver.Path.cons _ (G.adjMatrix ℝ).toQuiver _ _ _ q _ => by
    simp only [adjPathToBAlphaPath, Quiver.Path.length, adjPathToBAlphaPath_length hα₀ q]

/-- For any connected finite simple graph `G` and any `α ≠ 1 / 2`, `bAlphaMatrix G α` is
permutation-irreducible. -/
theorem isPermIrreducible_bAlphaMatrix_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα : α ≠ 1 / 2) :
    IsPermIrreducible (bAlphaMatrix G α) := by
  rw [isPermIrreducible_iff_offDiagAdj_stronglyConnected]
  intro u v
  have hconn := isPermIrreducible_offDiagAdj_stronglyConnected
    (connected_isPermIrreducible_adjMatrix (R := ℝ) hG) u v
  induction hconn with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    rw [offDiagAdj_iff] at hbc ⊢
    refine ⟨hbc.1, ?_⟩
    have hadj : G.Adj b c := by
      by_contra hnot
      exact hbc.2 (by simp [adjMatrix_apply, hnot])
    rw [bAlphaMatrix_apply_of_adj α hadj]
    intro hzero
    apply hα
    linarith

/-- For a connected finite simple graph `G` on a nontrivial vertex type and `α ∈ (1 / 2, 1]`,
`bAlphaMatrix G α` is an irreducible nonnegative matrix. -/
theorem isIrreducible_bAlphaMatrix_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ}
    (hα₀ : 1 / 2 < α) (hα₁ : α ≤ 1) : (bAlphaMatrix G α).IsIrreducible := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [bAlphaMatrix_apply_self]
      exact mul_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg _)
    · rw [bAlphaMatrix_apply_ne G α hij]
      split_ifs <;> linarith
  · obtain ⟨p, hp⟩ := (hG.isIrreducible_adjMatrix).connected i j
    refine ⟨adjPathToBAlphaPath hα₀ p, ?_⟩
    rwa [adjPathToBAlphaPath_length hα₀ p]

end IrreducibilityBAlpha

/-! ### 2. Spectral Helpers and Uniform Continuity of $B_\alpha$-Eigenvalues -/

section UniformContinuity

private lemma eigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hab : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst hab
  rfl

private lemma eigenvalues₀_smul_of_nonneg' {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hsmul : (c • A).IsHermitian) (k : Fin (Fintype.card V)) :
    hsmul.eigenvalues₀ k = c * hA.eigenvalues₀ k := by
  rw [eigenvalues₀_congr rfl hsmul (hA.smul (IsSelfAdjoint.all c)) k]
  exact Matrix.eigenvalues₀_smul_of_nonneg hA hc k

private lemma isHermitian_posDef_iff_eigenvalues₀_last_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔
      0 < hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [hA.posDef_iff_eigenvalues_pos]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun h ↦ by simpa [IsHermitian.eigenvalues, e] using h (e ⟨Fintype.card V - 1,
    Nat.sub_lt Fintype.card_pos Nat.one_pos⟩), fun hlast v ↦ ?_⟩
  have hle : e.symm v ≤ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm v).isLt)
  simpa [IsHermitian.eigenvalues, e] using lt_of_lt_of_le hlast (hA.eigenvalues₀_antitone hle)

private lemma isHermitian_posSemidef_iff_eigenvalues₀_last_nonneg {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.PosSemidef ↔
      0 ≤ hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun h ↦ by simpa [IsHermitian.eigenvalues, e] using h (e ⟨Fintype.card V - 1,
    Nat.sub_lt Fintype.card_pos Nat.one_pos⟩), fun hlast v ↦ ?_⟩
  have hle : e.symm v ≤ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm v).isLt)
  simpa [IsHermitian.eigenvalues, e] using le_trans hlast (hA.eigenvalues₀_antitone hle)

private lemma degMatrix_eigenvalues₀_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isHermitian_degMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (G.maxDegree : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_dot, hv_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀_zero (G.isHermitian_degMatrix ℝ)
    have hquad : v ⬝ᵥ (G.degMatrix ℝ *ᵥ v) =
        (G.isHermitian_degMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    rw [← hquad, G.dotProduct_mulVec_degMatrix v]
    calc ∑ u : V, (G.degree u : ℝ) * v u * v u
        ≤ ∑ u : V, (G.maxDegree : ℝ) * (v u * v u) := Finset.sum_le_sum fun u _ ↦ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree u))
            (mul_self_nonneg _)
      _ = (G.maxDegree : ℝ) * (v ⬝ᵥ v) := by rw [← Finset.mul_sum]; rfl
      _ = (G.maxDegree : ℝ) := by rw [hv_dot, mul_one]
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    have hray := dotProduct_mulVec_le_eigenvalues₀_zero (G.isHermitian_degMatrix ℝ)
      (Pi.single u (1 : ℝ))
    simp only [dotProduct_single, mul_one, Pi.single_eq_same, G.dotProduct_mulVec_degMatrix,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hray
    rwa [← hu] at hray

private lemma degMatrix_eigenvalues₀_last {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isHermitian_degMatrix ℝ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (G.minDegree : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
    have hray := eigenvalues₀_last_mul_dotProduct_le (G.isHermitian_degMatrix ℝ)
      (Pi.single u (1 : ℝ))
    simp only [dotProduct_single, mul_one, Pi.single_eq_same, G.dotProduct_mulVec_degMatrix,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hray
    rwa [← hu] at hray
  · obtain ⟨v, hv_dot, hv_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀_last (G.isHermitian_degMatrix ℝ)
    have hquad : v ⬝ᵥ (G.degMatrix ℝ *ᵥ v) =
        (G.isHermitian_degMatrix ℝ).eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    rw [← hquad, G.dotProduct_mulVec_degMatrix v]
    calc (G.minDegree : ℝ) = (G.minDegree : ℝ) * (v ⬝ᵥ v) := by rw [hv_dot, mul_one]
      _ = ∑ u : V, (G.minDegree : ℝ) * (v u * v u) := by rw [← Finset.mul_sum]; rfl
      _ ≤ ∑ u : V, (G.degree u : ℝ) * v u * v u := Finset.sum_le_sum fun u _ ↦ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree u))
            (mul_self_nonneg _)

private lemma eigenvalues₀_smul_zero_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hlast : 0 ≤ hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (c : ℝ) (hsmul : (c • A).IsHermitian) :
    hsmul.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ |c| * hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  by_cases hc : 0 ≤ c
  · rw [eigenvalues₀_smul_of_nonneg' hA hc hsmul, abs_of_nonneg hc]
  · have hc' : 0 ≤ -c := by linarith
    have hneg_eq : c • A = -((-c) • A) := by rw [← neg_smul, neg_neg]
    let hpos : ((-c) • A).IsHermitian := hA.smul (IsSelfAdjoint.all (-c))
    rw [eigenvalues₀_congr hneg_eq hsmul hpos.neg, eigenvalues₀_neg_eq hpos,
      eigenvalues₀_smul_of_nonneg' hA hc' hpos]
    have hrev : Fin.rev (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      ext; simp [Fin.rev]
    rw [hrev]
    have htop : 0 ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hlast.trans (hA.eigenvalues₀_antitone (Fin.zero_le _))
    exact (neg_nonpos.mpr (mul_nonneg hc' hlast)).trans (mul_nonneg (abs_nonneg c) htop)

private lemma bAlphaEigenvalues_sub_le_aux {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (k : Fin (Fintype.card V)) :
    bAlphaEigenvalues G α k - bAlphaEigenvalues G β k ≤
      |α - β| * (2 * G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ + (G.maxDegree : ℝ)) := by
  let A : Matrix V V ℝ := bAlphaMatrix G α - bAlphaMatrix G β
  let B : Matrix V V ℝ := bAlphaMatrix G β
  have hA : A.IsHermitian :=
    (isHermitian_bAlphaMatrix G α).sub (isHermitian_bAlphaMatrix G β)
  have hB : B.IsHermitian := isHermitian_bAlphaMatrix G β
  have hweyl := eigenvalues₀_sub_add_le hA hB (i := Fintype.card V - k.val) (j := k.val)
    (by have := k.isLt; omega) (by omega) (by have := k.isLt; omega)
  have hidx1 : (⟨Fintype.card V - (Fintype.card V - k.val), by
      have := k.isLt; omega⟩ : Fin (Fintype.card V)) = k :=
    Fin.ext (by have := k.isLt; simp; omega)
  have hidx2 : (⟨Fintype.card V - (Fintype.card V - k.val) - k.val, by
      have := k.isLt; omega⟩ : Fin (Fintype.card V)) = ⟨0, Fintype.card_pos⟩ :=
    Fin.ext (by simp)
  rw [hidx1, hidx2,
    eigenvalues₀_congr (sub_add_cancel _ _) (hA.add hB) (isHermitian_bAlphaMatrix G α) k] at hweyl
  have hA_decomp : A = (2 * (β - α)) • G.lapMatrix ℝ + (α - β) • G.degMatrix ℝ := by
    dsimp only [A]
    rw [bAlphaMatrix_eq_lap_add_deg G α, bAlphaMatrix_eq_lap_add_deg G β]
    ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hL : ((2 * (β - α)) • G.lapMatrix ℝ).IsHermitian :=
    (G.isHermitian_lapMatrix ℝ).smul (IsSelfAdjoint.all _)
  have hD : ((α - β) • G.degMatrix ℝ).IsHermitian :=
    (G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all _)
  have hA_top : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hD.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [eigenvalues₀_congr hA_decomp hA (hL.add hD)]
    exact eigenvalues₀_zero_add_le hL hD
  have hL_bd := eigenvalues₀_smul_zero_le (G.isHermitian_lapMatrix ℝ)
    (by rw [← lapMatrixEigenvalues_def, G.last_lapEigenvalue_eq_zero]) (2 * (β - α)) hL
  have hD_bd := eigenvalues₀_smul_zero_le (G.isHermitian_degMatrix ℝ)
    (by rw [degMatrix_eigenvalues₀_last]; exact Nat.cast_nonneg _) (α - β) hD
  rw [degMatrix_eigenvalues₀_zero] at hD_bd
  rw [← lapMatrixEigenvalues_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_sub_comm β α] at hL_bd
  rw [bAlphaEigenvalues_apply, bAlphaEigenvalues_apply]
  linarith

/-- Quantitative Lipschitz estimate for the `k`-th largest $B_\alpha$-eigenvalue of a nonempty
finite simple graph `G` over all `α, β : ℝ`. -/
theorem abs_bAlphaEigenvalues_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (k : Fin (Fintype.card V)) :
    |bAlphaEigenvalues G α k - bAlphaEigenvalues G β k| ≤
      |α - β| * (2 * G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ + (G.maxDegree : ℝ)) := by
  refine abs_sub_le_iff.mpr ⟨bAlphaEigenvalues_sub_le_aux G α β k, ?_⟩
  simpa only [abs_sub_comm α β] using bAlphaEigenvalues_sub_le_aux G β α k

/-- Each sorted $B_\alpha$-eigenvalue map `α ↦ bAlphaEigenvalues G α k` is Lipschitz continuous on
`ℝ` with constant `2 * λ₁(L(G)) + Δ(G)`. -/
theorem lipschitzWith_bAlphaEigenvalues {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    LipschitzWith
      (Real.toNNReal (2 * G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ + (G.maxDegree : ℝ)))
      (fun α : ℝ ↦ bAlphaEigenvalues G α k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro α β
  have hnn : 0 ≤ 2 * G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ + (G.maxDegree : ℝ) :=
    add_nonneg (mul_nonneg zero_le_two (G.lapMatrixEigenvalues_nonneg _)) (Nat.cast_nonneg _)
  rw [Real.coe_toNNReal _ hnn, Real.dist_eq, Real.dist_eq, mul_comm]
  exact abs_bAlphaEigenvalues_sub_le G α β k

/-- Each sorted $B_\alpha$-eigenvalue map `α ↦ bAlphaEigenvalues G α k` is uniformly continuous on
`ℝ`. -/
theorem uniformContinuous_bAlphaEigenvalues {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    UniformContinuous (fun α : ℝ ↦ bAlphaEigenvalues G α k) :=
  (lipschitzWith_bAlphaEigenvalues G k).uniformContinuous

/-- Each sorted $B_\alpha$-eigenvalue map `α ↦ bAlphaEigenvalues G α k` is uniformly continuous on
`[0, 1]`. -/
theorem uniformContinuousOn_bAlphaEigenvalues {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    UniformContinuousOn (fun α : ℝ ↦ bAlphaEigenvalues G α k) (Set.Icc (0 : ℝ) 1) :=
  (uniformContinuous_bAlphaEigenvalues G k).uniformContinuousOn

/-- Each sorted $B_\alpha$-eigenvalue map `α ↦ bAlphaEigenvalues G α k` is continuous on `ℝ`. -/
theorem continuous_bAlphaEigenvalues {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    Continuous (fun α : ℝ ↦ bAlphaEigenvalues G α k) :=
  (uniformContinuous_bAlphaEigenvalues G k).continuous

end UniformContinuity

/-! ### 3. The Critical Threshold $\beta_o(G)$ -/

section BetaZero

private lemma nonempty_of_edgeFinset_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) : Nonempty V := by
  obtain ⟨e, _⟩ := he
  induction e using Sym2.ind with | _ u _ => exact ⟨u⟩

private lemma edgeFinset_nonempty_of_forall_degree_pos {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.edgeFinset.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcard : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact hdeg v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  exact ⟨s(v, w), G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)⟩

/-- The critical threshold $\beta_o(G) := \sup \{\beta \in (0, 1) \mid \lambda_n(B_\beta(G)) = 0\}$
governing positive semidefiniteness of $B_\alpha(G)$. -/
noncomputable def betaZero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ hne : Nonempty V,
      bAlphaEigenvalues G β
        ⟨Fintype.card V - 1, Nat.sub_lt (@Fintype.card_pos V _ hne) Nat.one_pos⟩ = 0}

/-- Definitional expansion of `betaZero`. -/
theorem betaZero_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    betaZero G =
      sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ hne : Nonempty V,
          bAlphaEigenvalues G β
            ⟨Fintype.card V - 1, Nat.sub_lt (@Fintype.card_pos V _ hne) Nat.one_pos⟩ = 0} := by
  rfl

private lemma bAlphaEigenvalues_half_last_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaEigenvalues G (1 / 2) ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (1 / 2 : ℝ) * (G.minDegree : ℝ) := by
  rw [bAlphaEigenvalues_apply,
    eigenvalues₀_congr (bAlphaMatrix_half G) (isHermitian_bAlphaMatrix G (1 / 2))
      ((G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all _)),
    eigenvalues₀_smul_of_nonneg' (G.isHermitian_degMatrix ℝ) (by norm_num),
    degMatrix_eigenvalues₀_last]

/-- If `G` has at least one edge, then there exists `β ∈ [1 / 2, 1)` at which the smallest
eigenvalue `λ_n(B_β(G))` vanishes. -/
theorem exists_mem_Ico_half_one_bAlphaEigenvalues_last_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) :
    ∃ β ∈ Set.Ico (1 / 2 : ℝ) 1,
      bAlphaEigenvalues G β ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  have hf_half : 0 ≤ bAlphaEigenvalues G (1 / 2)
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [bAlphaEigenvalues_half_last_eq]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hf_one : bAlphaEigenvalues G 1
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
    rw [bAlphaEigenvalues_one_eq_adjEigenvalues]
    exact adjEigenvalues_last_neg_of_edgeFinset_nonempty G he
  exact intermediate_value_Ico' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (continuous_bAlphaEigenvalues G _).continuousOn ⟨hf_one, hf_half⟩

private lemma betaZero_set_nonempty_of_edgeFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ hne : Nonempty V, bAlphaEigenvalues G β
        ⟨Fintype.card V - 1, Nat.sub_lt (@Fintype.card_pos V _ hne) Nat.one_pos⟩ = 0}.Nonempty :=
  let hne := nonempty_of_edgeFinset_nonempty he
  let ⟨β, hβ_mem, hβ_eq⟩ := exists_mem_Ico_half_one_bAlphaEigenvalues_last_eq_zero G he
  ⟨β, ⟨by linarith [hβ_mem.1], hβ_mem.2⟩, hne, hβ_eq⟩

private lemma betaZero_set_bddAbove {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddAbove {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ hne : Nonempty V, bAlphaEigenvalues G β
        ⟨Fintype.card V - 1, Nat.sub_lt (@Fintype.card_pos V _ hne) Nat.one_pos⟩ = 0} :=
  ⟨1, fun _ h ↦ h.1.2.le⟩

/-- For any finite simple graph `G` with at least one edge, `1 / 2 ≤ betaZero G`. -/
theorem half_le_betaZero {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) : (1 : ℝ) / 2 ≤ betaZero G := by
  have hne := nonempty_of_edgeFinset_nonempty he
  obtain ⟨β, hβ_mem, hβ_eq⟩ := exists_mem_Ico_half_one_bAlphaEigenvalues_last_eq_zero G he
  exact hβ_mem.1.trans (le_csSup (betaZero_set_bddAbove G)
    ⟨⟨by linarith [hβ_mem.1], hβ_mem.2⟩, hne, hβ_eq⟩)

/-- For any finite simple graph `G` with at least one edge, `λ_n(B_{betaZero G}(G)) = 0`. -/
theorem bAlphaEigenvalues_last_betaZero_eq_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    bAlphaEigenvalues G (betaZero G)
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  let S : Set ℝ := {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ hne : Nonempty V, bAlphaEigenvalues G β
      ⟨Fintype.card V - 1, Nat.sub_lt (@Fintype.card_pos V _ hne) Nat.one_pos⟩ = 0}
  let Z : Set ℝ := {β : ℝ | bAlphaEigenvalues G β
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0}
  have hmem_clos : betaZero G ∈ closure S := by
    rw [betaZero_def]
    exact csSup_mem_closure (betaZero_set_nonempty_of_edgeFinset_nonempty he)
      (betaZero_set_bddAbove G)
  have hZ_closed : IsClosed Z :=
    isClosed_singleton.preimage (continuous_bAlphaEigenvalues G _)
  have hsub : S ⊆ Z := fun _ ⟨_, _, hzero⟩ ↦ hzero
  exact hZ_closed.closure_subset_iff.mpr hsub hmem_clos

/-- For any finite simple graph `G` with at least one edge, `betaZero G < 1`. -/
theorem betaZero_lt_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) : betaZero G < 1 := by
  have hne := nonempty_of_edgeFinset_nonempty he
  have hle : betaZero G ≤ 1 := by
    rw [betaZero_def]
    exact csSup_le (betaZero_set_nonempty_of_edgeFinset_nonempty he) fun _ h ↦ h.1.2.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hzero := bAlphaEigenvalues_last_betaZero_eq_zero G he
  rw [heq, bAlphaEigenvalues_one_eq_adjEigenvalues] at hzero
  exact (adjEigenvalues_last_neg_of_edgeFinset_nonempty G he).ne hzero

/-- For any finite simple graph `G` with at least one edge, `betaZero G ∈ (0, 1)`. -/
theorem betaZero_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) : betaZero G ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [half_le_betaZero he], betaZero_lt_one he⟩

/-- For any graph `G` with at least one edge and any `β ∈ (betaZero G, 1]`, the smallest
$B_\beta$-eigenvalue `λ_n(B_β(G))` is strictly negative. -/
theorem bAlphaEigenvalues_last_neg_of_betaZero_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) {β : ℝ}
    (hβ : β ∈ Set.Ioc (betaZero G) 1) :
    bAlphaEigenvalues G β ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt
  · rw [bAlphaEigenvalues_one_eq_adjEigenvalues]
    exact adjEigenvalues_last_neg_of_edgeFinset_nonempty G he
  · by_contra hge
    push Not at hge
    have hf1 : bAlphaEigenvalues G 1
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
      rw [bAlphaEigenvalues_one_eq_adjEigenvalues]
      exact adjEigenvalues_last_neg_of_edgeFinset_nonempty G he
    obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Ico' hβ_lt.le
      (continuous_bAlphaEigenvalues G _).continuousOn ⟨hf1, hge⟩
    have hγ_le : γ ≤ betaZero G := by
      rw [betaZero_def]
      exact le_csSup (betaZero_set_bddAbove G)
        ⟨⟨by linarith [half_le_betaZero he, hβ.1, hγ_mem.1], hγ_mem.2⟩, ‹Nonempty V›, hγ_eq⟩
    linarith [hβ.1, hγ_mem.1]

end BetaZero

/-! ### 4. Positive Definiteness, Positive Semidefiniteness, and Indefiniteness -/

section PositiveDefiniteness

/-- For a connected finite simple graph `G` on a nontrivial vertex type and `α ∈ (0, 2 / 3)`,
`bAlphaMatrix G α` is positive definite. -/
theorem posDef_bAlphaMatrix_of_connected {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα₀ : 0 < α)
    (hα₂₃ : α < 2 / 3) : (bAlphaMatrix G α).PosDef := by
  by_cases hhalf : α ≤ 1 / 2
  · rw [isHermitian_posDef_iff_eigenvalues₀_last_pos (isHermitian_bAlphaMatrix G α)]
    let hL : ((1 - 2 * α) • G.lapMatrix ℝ).IsHermitian :=
      (G.isHermitian_lapMatrix ℝ).smul (IsSelfAdjoint.all _)
    let hD : (α • G.degMatrix ℝ).IsHermitian :=
      (G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all _)
    have hweyl := eigenvalues₀_last_add_le_eigenvalues₀_last_add hL hD
    rw [eigenvalues₀_congr (bAlphaMatrix_eq_lap_add_deg G α).symm (hL.add hD)
        (isHermitian_bAlphaMatrix G α),
      eigenvalues₀_smul_of_nonneg' (G.isHermitian_lapMatrix ℝ) (by linarith) hL,
      eigenvalues₀_smul_of_nonneg' (G.isHermitian_degMatrix ℝ) hα₀.le hD,
      ← lapMatrixEigenvalues_def, G.last_lapEigenvalue_eq_zero, mul_zero, zero_add,
      degMatrix_eigenvalues₀_last] at hweyl
    have hmin_pos : (0 : ℝ) < (G.minDegree : ℝ) :=
      Nat.cast_pos.mpr hG.preconnected.minDegree_pos_of_nontrivial
    exact lt_of_lt_of_le (mul_pos hα₀ hmin_pos) hweyl
  · have hhalf_lt : 1 / 2 < α := lt_of_not_ge hhalf
    have hdeg_pos : ∀ i : V, (0 : ℝ) < (G.degree i : ℝ) := fun i ↦ Nat.cast_pos.mpr
      (lt_of_lt_of_le hG.preconnected.minDegree_pos_of_nontrivial (G.minDegree_le_degree i))
    have hstrict : (bAlphaMatrix G α).IsStrictlyRowDiagDominant := by
      rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro i
      have hdiag : ‖bAlphaMatrix G α i i‖ = (1 - α) * (G.degree i : ℝ) := by
        rw [bAlphaMatrix_apply_self, Real.norm_of_nonneg
          (mul_nonneg (by linarith) (Nat.cast_nonneg _))]
      have hoff : (bAlphaMatrix G α).offDiagRowSum i = (2 * α - 1) * (G.degree i : ℝ) := by
        rw [Matrix.offDiagRowSum_def]
        have hsum : ∑ j ∈ Finset.univ.erase i, ‖bAlphaMatrix G α i j‖ =
            ∑ j : V, if G.Adj i j then 2 * α - 1 else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ite_eq_right_iff.mpr fun h ↦ False.elim (G.loopless.irrefl i h), zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [bAlphaMatrix_apply_ne G α (Finset.mem_erase.mp hj).1.symm]
          split_ifs
          · exact Real.norm_of_nonneg (by linarith)
          · exact norm_zero
        rw [hsum, G.degree_eq_sum_if_adj (R := ℝ) i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hdiag, hoff]
      exact mul_lt_mul_of_pos_right (by linarith) (hdeg_pos i)
    refine posDef_of_isIrreduciblyDiagDominant (isHermitian_bAlphaMatrix G α)
      (isStrictlyRowDiagDominant_isIrreduciblyDiagDominant hstrict
        (isPermIrreducible_bAlphaMatrix_of_connected hG hhalf_lt.ne'))
      fun i ↦ by
        rw [RCLike.re_to_real, bAlphaMatrix_apply_self]
        exact mul_pos (by linarith) (hdeg_pos i)

private lemma degree_toSimpleGraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c]
    [DecidableRel c.toSimpleGraph.Adj] (v : c) :
    c.toSimpleGraph.degree v = G.degree v.1 := by
  rw [← G.card_neighborFinset_eq_degree, ← c.toSimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ by rw [mem_neighborFinset] at hu ⊢; exact hu)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
  rw [mem_neighborFinset] at hw
  have hw_mem : w ∈ c := c.mem_supp_of_adj_mem_supp v.2 hw
  exact ⟨⟨w, hw_mem⟩, (c.toSimpleGraph.mem_neighborFinset v ⟨w, hw_mem⟩).mpr hw, rfl⟩

private lemma bAlphaMatrix_toSimpleGraph_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c]
    [DecidableRel c.toSimpleGraph.Adj] (α : ℝ) (u v : c) :
    bAlphaMatrix c.toSimpleGraph α u v = bAlphaMatrix G α u.1 v.1 := by
  by_cases huv : u = v
  · subst huv
    rw [bAlphaMatrix_apply_self, bAlphaMatrix_apply_self, degree_toSimpleGraph_eq c u]
  · rw [bAlphaMatrix_apply_ne c.toSimpleGraph α huv,
      bAlphaMatrix_apply_ne G α (fun h ↦ huv (Subtype.ext h))]
    have hadj' : c.toSimpleGraph.Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl
    by_cases hadj : G.Adj u.1 v.1 <;> simp [hadj, hadj']

/-- For any finite simple graph `G` without isolated vertices (`∀ v, 0 < G.degree v`) and any
`α ∈ (0, 2 / 3)`, `bAlphaMatrix G α` is positive definite. -/
theorem posDef_bAlphaMatrix_of_forall_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) {α : ℝ}
    (hα₀ : 0 < α) (hα₂₃ : α < 2 / 3) : (bAlphaMatrix G α).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_bAlphaMatrix G α) fun x hx ↦ ?_
  simp only [star_trivial]
  have hcomp_pd : ∀ c : G.ConnectedComponent, (bAlphaMatrix c.toSimpleGraph α).PosDef := fun c ↦ by
    have hcard : 0 < (G.neighborFinset c.out).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg c.out
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    have hadj : G.Adj c.out w := (G.mem_neighborFinset c.out w).mp hw
    have hnt : Nontrivial c := ⟨⟨⟨c.out, c.out_eq⟩, ⟨w, c.mem_supp_of_adj_mem_supp c.out_eq hadj⟩,
      fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq)⟩⟩
    exact posDef_bAlphaMatrix_of_connected c.connected_toSimpleGraph hα₀ hα₂₃
  have hsplit : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) =
      ∑ c : G.ConnectedComponent,
        (fun u : c ↦ x u.1) ⬝ᵥ (bAlphaMatrix c.toSimpleGraph α *ᵥ (fun u : c ↦ x u.1)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have heq_sum : (∑ u : V, ∑ v : V, x u * (bAlphaMatrix G α u v * x v)) =
        ∑ p : Σ c : G.ConnectedComponent, c,
          ∑ q : Σ c : G.ConnectedComponent, c,
            x p.2.1 * (bAlphaMatrix G α p.2.1 q.2.1 * x q.2.1) :=
      Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent _ _ fun _ ↦
        Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent _ _ fun _ ↦ rfl
    rw [heq_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun v _ ↦ ?_) (by simp)]
    · exact Finset.sum_congr rfl fun v _ ↦ by rw [bAlphaMatrix_toSimpleGraph_apply c α u v]
    · have hu' : G.connectedComponentMk u.1 = c := u.2
      have hv' : G.connectedComponentMk v.1 = c' := v.2
      have hne_uv : u.1 ≠ v.1 := fun heq ↦ hc' (by rw [← hv', ← heq, hu'])
      have hnadj : ¬ G.Adj u.1 v.1 := fun hadj ↦
        hc' (by rw [← hv', ← ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hu'])
      rw [bAlphaMatrix_apply_of_ne_not_adj α hne_uv hnadj, zero_mul, mul_zero]
  rw [hsplit]
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have hnonneg : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
      0 ≤ (fun u : c ↦ x u.1) ⬝ᵥ (bAlphaMatrix c.toSimpleGraph α *ᵥ (fun u : c ↦ x u.1)) :=
    fun c _ ↦ by simpa only [star_trivial] using (hcomp_pd c).posSemidef.dotProduct_mulVec_nonneg _
  have hpos_c₀ : 0 <
      (fun u : c₀ ↦ x u.1) ⬝ᵥ (bAlphaMatrix c₀.toSimpleGraph α *ᵥ (fun u : c₀ ↦ x u.1)) := by
    have hxc₀ : (fun u : c₀ ↦ x u.1) ≠ 0 := fun h0 ↦ hv₀ (congrFun h0 ⟨v₀, rfl⟩)
    simpa only [star_trivial] using (hcomp_pd c₀).dotProduct_mulVec_pos hxc₀
  exact Finset.sum_pos' hnonneg ⟨c₀, Finset.mem_univ c₀, hpos_c₀⟩

/-- If `G` is a nonempty finite simple graph without isolated vertices, then
`2 / 3 ≤ betaZero G`. -/
theorem two_thirds_le_betaZero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    (2 : ℝ) / 3 ≤ betaZero G := by
  have he : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_forall_degree_pos hdeg
  by_contra hlt
  push Not at hlt
  have hpd := posDef_bAlphaMatrix_of_forall_degree_pos hdeg (betaZero_mem_Ioo he).1 hlt
  have hpos := (isHermitian_posDef_iff_eigenvalues₀_last_pos
    (isHermitian_bAlphaMatrix G (betaZero G))).mp hpd
  have hzero := bAlphaEigenvalues_last_betaZero_eq_zero G he
  rw [bAlphaEigenvalues_apply] at hzero
  linarith

/-- For a nonempty finite simple graph `G` without isolated vertices and `α ∈ [0, 1]`,
`bAlphaMatrix G α` is positive semidefinite if and only if `α ∈ [0, betaZero G]`. -/
theorem posSemidef_bAlphaMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (bAlphaMatrix G α).PosSemidef ↔ α ∈ Set.Icc 0 (betaZero G) := by
  have he : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_forall_degree_pos hdeg
  constructor
  · intro hpsd
    refine ⟨hα.1, ?_⟩
    by_contra hlt
    push Not at hlt
    have hneg := bAlphaEigenvalues_last_neg_of_betaZero_lt he ⟨hlt, hα.2⟩
    have hnn := hpsd.eigenvalues₀_nonneg
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [← bAlphaEigenvalues_apply] at hnn
    linarith
  · rintro ⟨hα₀, hαβ⟩
    rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
    · rw [bAlphaMatrix_zero]; exact G.posSemidef_lapMatrix ℝ
    · by_cases hlt23 : α < 2 / 3
      · exact (posDef_bAlphaMatrix_of_forall_degree_pos hdeg hα_pos hlt23).posSemidef
      · have hge23 : 2 / 3 ≤ α := le_of_not_gt hlt23
        let β₀ : ℝ := betaZero G
        have hβ₀_half : 1 / 2 < β₀ := by linarith [two_thirds_le_betaZero hdeg]
        have h2α_pos : 0 < 2 * α - 1 := by linarith
        have h2β_pos : 0 < 2 * β₀ - 1 := by linarith
        have hβ₀_psd : (bAlphaMatrix G β₀).PosSemidef := by
          refine (isHermitian_posSemidef_iff_eigenvalues₀_last_nonneg
            (isHermitian_bAlphaMatrix G β₀)).mpr ?_
          rw [← bAlphaEigenvalues_apply]
          exact (bAlphaEigenvalues_last_betaZero_eq_zero G he).ge
        have hratio : β₀ / (2 * β₀ - 1) ≤ α / (2 * α - 1) := by
          rw [div_le_div_iff₀ h2β_pos h2α_pos]; nlinarith
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_bAlphaMatrix G α)
          fun x ↦ ?_
        simp only [star_trivial]
        have hxβ : 0 ≤ x ⬝ᵥ (bAlphaMatrix G β₀ *ᵥ x) := by
          simpa only [star_trivial] using hβ₀_psd.dotProduct_mulVec_nonneg x
        rw [dotProduct_bAlphaMatrix_mulVec] at hxβ ⊢
        set Dsum : ℝ := ∑ i : V, (G.degree i : ℝ) * x i ^ 2
        set Esum : ℝ := (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2
        have hD_nn : 0 ≤ Dsum :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        have hE_le : Esum ≤ (β₀ / (2 * β₀ - 1)) * Dsum := by
          rw [div_mul_eq_mul_div, le_div_iff₀' h2β_pos]; linarith
        have h2α_le : (2 * α - 1) * Esum ≤ α * Dsum := by
          have h1 := hE_le.trans (mul_le_mul_of_nonneg_right hratio hD_nn)
          rwa [div_mul_eq_mul_div, le_div_iff₀' h2α_pos] at h1
        linarith

/-- A real square matrix `M` is **indefinite** if it is symmetric and takes both strictly positive
and strictly negative quadratic-form values. -/
def IsIndefinite {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Prop :=
  M.IsSymm ∧ ∃ x y : V → ℝ, 0 < y ⬝ᵥ (M *ᵥ y) ∧ x ⬝ᵥ (M *ᵥ x) < 0

/-- Definitional expansion of `IsIndefinite`. -/
theorem isIndefinite_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    IsIndefinite M ↔ M.IsSymm ∧ ∃ x y : V → ℝ, 0 < y ⬝ᵥ (M *ᵥ y) ∧ x ⬝ᵥ (M *ᵥ x) < 0 := by
  exact Iff.rfl

/-- Characterization of `IsIndefinite`. -/
@[simp, grind =]
theorem isIndefinite_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ} :
    IsIndefinite M ↔ M.IsSymm ∧ ∃ x y : V → ℝ, 0 < y ⬝ᵥ (M *ᵥ y) ∧ x ⬝ᵥ (M *ᵥ x) < 0 := by
  exact Iff.rfl

/-- A real Hermitian matrix on a nonempty finite type is indefinite if and only if its largest
eigenvalue is positive and its smallest eigenvalue is negative. -/
theorem isIndefinite_iff_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    IsIndefinite M ↔
      0 < hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
        hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  constructor
  · rintro ⟨_, x, y, hy, hx⟩
    have hdot_pos : ∀ z : V → ℝ, z ⬝ᵥ (M *ᵥ z) ≠ 0 → 0 < z ⬝ᵥ z := fun z hz ↦ by
      by_contra hle
      push Not at hle
      have hz0 : z = 0 := by
        by_contra hne
        have hpos : 0 < z ⬝ᵥ z := by
          simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := z)).mpr hne
        linarith
      rw [hz0, Matrix.mulVec_zero, dotProduct_zero] at hz
      exact hz rfl
    have hyy := hdot_pos y hy.ne'
    have hxx := hdot_pos x hx.ne
    have htop := dotProduct_mulVec_le_eigenvalues₀_zero hM y
    have hbot := eigenvalues₀_last_mul_dotProduct_le hM x
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have := mul_nonpos_of_nonpos_of_nonneg hle hyy.le; linarith
    · by_contra hle; push Not at hle
      have := mul_nonneg hle hxx.le; linarith
  · rintro ⟨htop, hbot⟩
    obtain ⟨y, hy_dot, hy_eig⟩ := exists_unit_eigenvector_eigenvalues₀_zero hM
    obtain ⟨x, hx_dot, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀_last hM
    refine ⟨isHermitian_iff_isSymm.mp hM, x, y, ?_, ?_⟩
    · rwa [hy_eig, dotProduct_smul, smul_eq_mul, hy_dot, mul_one]
    · rwa [hx_eig, dotProduct_smul, smul_eq_mul, hx_dot, mul_one]

/-- For a nonempty finite simple graph `G` without isolated vertices and `α ∈ [0, 1]`,
`bAlphaMatrix G α` is indefinite if and only if `α ∈ (betaZero G, 1]`. -/
theorem isIndefinite_bAlphaMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsIndefinite (bAlphaMatrix G α) ↔ α ∈ Set.Ioc (betaZero G) 1 := by
  have he : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_forall_degree_pos hdeg
  rw [isIndefinite_iff_eigenvalues₀ (isHermitian_bAlphaMatrix G α)]
  constructor
  · rintro ⟨_, hlast_lt⟩
    have hnot_psd : ¬ (bAlphaMatrix G α).PosSemidef := by
      rw [isHermitian_posSemidef_iff_eigenvalues₀_last_nonneg (isHermitian_bAlphaMatrix G α)]
      exact not_le_of_gt hlast_lt
    rw [posSemidef_bAlphaMatrix_iff hdeg hα] at hnot_psd
    exact ⟨lt_of_not_ge fun hle ↦ hnot_psd ⟨hα.1, hle⟩, hα.2⟩
  · intro hα_mem
    refine ⟨?_, ?_⟩
    · have h2α_pos : 0 < 2 * α - 1 := by linarith [two_thirds_le_betaZero hdeg, hα_mem.1]
      have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_mem.2
      let hD : ((1 - α) • G.degMatrix ℝ).IsHermitian :=
        (G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all _)
      let hA : ((2 * α - 1) • G.adjMatrix ℝ).IsHermitian :=
        G.isHermitian_adjMatrix_real.smul (IsSelfAdjoint.all _)
      have hweyl := eigenvalues₀_last_add_eigenvalues₀_zero_le_zero hD hA
      have hdecomp : (1 - α) • G.degMatrix ℝ + (2 * α - 1) • G.adjMatrix ℝ =
          bAlphaMatrix G α := by rw [bAlphaMatrix_eq_adj_add_deg G α, add_comm]
      rw [eigenvalues₀_congr hdecomp (hD.add hA) (isHermitian_bAlphaMatrix G α),
        eigenvalues₀_smul_of_nonneg' (G.isHermitian_degMatrix ℝ) h1α_nn hD,
        eigenvalues₀_smul_of_nonneg' G.isHermitian_adjMatrix_real h2α_pos.le hA,
        degMatrix_eigenvalues₀_last, ← adjEigenvalues_def] at hweyl
      have hadj_top_pos : 0 < G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hsum_deg : (0 : ℝ) < ∑ v : V, (G.degree v : ℝ) :=
          Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
            ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (hdeg v₀)⟩
        have hray := dotProduct_mulVec_le_eigenvalues₀_zero G.isHermitian_adjMatrix_real (1 : V → ℝ)
        have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
        have hquad : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) =
            ∑ v : V, (G.degree v : ℝ) := by
          simp [dotProduct, G.adjMatrix_mulVec_apply, G.card_neighborFinset_eq_degree]
        rw [h11, hquad, ← adjEigenvalues_def] at hray
        have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg hle hcard_pos.le; linarith
      have hterm1 : 0 ≤ (1 - α) * (G.minDegree : ℝ) := mul_nonneg h1α_nn (Nat.cast_nonneg _)
      have hterm2 : 0 < (2 * α - 1) * G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
        mul_pos h2α_pos hadj_top_pos
      linarith
    · rw [← bAlphaEigenvalues_apply]
      exact bAlphaEigenvalues_last_neg_of_betaZero_lt he hα_mem

end PositiveDefiniteness

/-! ### 5. Regular Graphs and Hoffman Independence-Number Bound -/

section RegularGraphs

private lemma bAlphaSpectrum_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    bAlphaSpectrum G α =
      Multiset.map (fun k : Fin (Fintype.card V) ↦
        (2 * α - 1) * G.adjEigenvalues k + (1 - α) * (r : ℝ)) Finset.univ.val := by
  let d : V → ℝ := G.isHermitian_adjMatrix_real.eigenvalues
  have hA_eq : G.adjMatrix ℝ =
      Unitary.conjStarAlgAut ℝ _ G.isHermitian_adjMatrix_real.eigenvectorUnitary
        (Matrix.diagonal d) := by
    simpa [d] using G.isHermitian_adjMatrix_real.spectral_theorem
  have hB_eq : bAlphaMatrix G α =
      Unitary.conjStarAlgAut ℝ _ G.isHermitian_adjMatrix_real.eigenvectorUnitary
        (Matrix.diagonal (fun v : V ↦ (2 * α - 1) * d v + (1 - α) * (r : ℝ))) := by
    rw [bAlphaMatrix_eq_adj_add_deg G α, hreg.degMatrix_eq ℝ]
    conv_lhs => rw [hA_eq]
    have hnat : ((r : ℕ) : Matrix V V ℝ) = (r : ℝ) • (1 : Matrix V V ℝ) := by
      ext u v; by_cases huv : u = v <;> simp [Matrix.natCast_apply, huv]
    rw [hnat, smul_smul, ← map_one (Unitary.conjStarAlgAut ℝ _
      G.isHermitian_adjMatrix_real.eigenvectorUnitary), ← map_smul, ← map_smul, ← map_add]
    congr 1; ext u v; by_cases huv : u = v <;> simp [huv]
  have hchar : bAlphaCharpoly G α =
      ∏ k : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C ((2 * α - 1) * G.adjEigenvalues k + (1 - α) * (r : ℝ))) := by
    rw [bAlphaCharpoly_def, hB_eq, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm,
      ← mul_assoc, Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal]
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    refine (Fintype.prod_equiv e _ _ fun k ↦ ?_).symm
    simp only [d, Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, adjEigenvalues_def]
  rw [bAlphaSpectrum_def, hchar, Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    simp
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _

/-- For an `r`-regular finite simple graph `G` and `1 / 2 ≤ α`, the `i`-th largest
$B_\alpha$-eigenvalue equals `(2 * α - 1) * G.adjEigenvalues i + (1 - α) * r`. -/
theorem IsRegularOfDegree.bAlphaEigenvalues_eq_of_half_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) {α : ℝ}
    (hα : 1 / 2 ≤ α) (i : Fin (Fintype.card V)) :
    bAlphaEigenvalues G α i = (2 * α - 1) * G.adjEigenvalues i + (1 - α) * (r : ℝ) := by
  have h2α : 0 ≤ 2 * α - 1 := by linarith
  let f : Fin (Fintype.card V) → ℝ :=
    fun k ↦ (2 * α - 1) * G.adjEigenvalues k + (1 - α) * (r : ℝ)
  have hf : Antitone f := fun a b hab ↦ by
    dsimp only [f]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (G.adjEigenvalues_antitone hab) h2α) _
  have hspec := bAlphaSpectrum_of_isRegularOfDegree hreg α
  exact congrFun (bAlphaEigenvalues_eq_of_antitone hf hspec) i

/-- For an `r`-regular finite simple graph `G` and `α ≤ 1 / 2`, the `i`-th largest
$B_\alpha$-eigenvalue equals `(2 * α - 1) * G.adjEigenvalues i.rev + (1 - α) * r`. -/
theorem IsRegularOfDegree.bAlphaEigenvalues_eq_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) {α : ℝ}
    (hα : α ≤ 1 / 2) (i : Fin (Fintype.card V)) :
    bAlphaEigenvalues G α i = (2 * α - 1) * G.adjEigenvalues i.rev + (1 - α) * (r : ℝ) := by
  have h2α : 2 * α - 1 ≤ 0 := by linarith
  let f : Fin (Fintype.card V) → ℝ :=
    fun k ↦ (2 * α - 1) * G.adjEigenvalues k.rev + (1 - α) * (r : ℝ)
  have hf : Antitone f := fun a b hab ↦ by
    dsimp only [f]
    have hmon := G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab)
    exact add_le_add_left (mul_le_mul_of_nonpos_left hmon h2α) _
  have hspec : bAlphaSpectrum G α = Multiset.map f Finset.univ.val := by
    rw [bAlphaSpectrum_of_isRegularOfDegree hreg α]
    have hcomp :
        f = (fun k : Fin (Fintype.card V) ↦
          (2 * α - 1) * G.adjEigenvalues k + (1 - α) * (r : ℝ)) ∘ Fin.revPerm := rfl
    rw [hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv Fin.revPerm]
  exact congrFun (bAlphaEigenvalues_eq_of_antitone hf hspec) i

/-- For a nonempty `r`-regular finite simple graph `G` with `1 ≤ r`,
`betaZero G = (r - ρ_n(G)) / (r - 2 * ρ_n(G))`. -/
theorem IsRegularOfDegree.betaZero_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    betaZero G =
      ((r : ℝ) - G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        ((r : ℝ) -
          2 * G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  have he : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_forall_degree_pos fun v ↦ by
    rw [hreg.degree_eq v]; exact hr
  have hzero := bAlphaEigenvalues_last_betaZero_eq_zero G he
  rw [IsRegularOfDegree.bAlphaEigenvalues_eq_of_half_le hreg (half_le_betaZero he)] at hzero
  have hρ_neg := adjEigenvalues_last_neg_of_edgeFinset_nonempty G he
  have hdenom_pos :
      0 < (r : ℝ) -
        2 * G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    linarith
  symm
  refine div_eq_of_eq_mul hdenom_pos.ne' ?_
  linarith

/-- For a nonempty `r`-regular finite simple graph `G` with `1 ≤ r`, Hoffman's ratio bound gives
`G.indepNum ≤ |V| * (1 - betaZero G) / betaZero G`. -/
theorem IsRegularOfDegree.indepNum_le_card_mul_one_sub_betaZero_div {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * ((1 - betaZero G) / betaZero G) := by
  have he : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_forall_degree_pos fun v ↦ by
    rw [hreg.degree_eq v]; exact hr
  have hhoff := G.indepNum_le_hoffman_ratio hreg hr
  dsimp only at hhoff
  let ρ := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hρ_eq :
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = ρ := by
    dsimp only [ρ]
    rw [adjEigenvalues_def]
  rw [hρ_eq] at hhoff
  have hβ_eq : betaZero G = ((r : ℝ) - ρ) / ((r : ℝ) - 2 * ρ) :=
    IsRegularOfDegree.betaZero_eq hreg hr
  have hρ_neg : ρ < 0 := adjEigenvalues_last_neg_of_edgeFinset_nonempty G he
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd2 : (r : ℝ) - 2 * ρ ≠ 0 := by linarith
  have h1sub : 1 - betaZero G = -ρ / ((r : ℝ) - 2 * ρ) := by
    rw [hβ_eq, one_sub_div hd2]
    ring
  have hratio :
      (Fintype.card V : ℝ) * ((1 - betaZero G) / betaZero G) =
        -(Fintype.card V : ℝ) * ρ / ((r : ℝ) - ρ) := by
    rw [h1sub, hβ_eq, div_div_div_cancel_right₀ hd2]
    ring
  rw [hratio]
  exact hhoff

end RegularGraphs

end Papers.arxiv_2406_06922
