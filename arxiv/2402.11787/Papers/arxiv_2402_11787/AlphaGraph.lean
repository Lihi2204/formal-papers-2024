module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, "Spherical two-distance sets
   and graph eigenvalues", arXiv:2402.11787, https://arxiv.org/abs/2402.11787. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2402_11787.Preliminaries
public import Papers.arxiv_2402_11787.SphericalCodes

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Associated α-Graphs of Spherical Two-Distance Sets

This module develops the correspondence between spherical `{\alpha, \beta}`-codes (`\beta < 0`)
and their associated `\alpha`-graphs, the non-main eigenvector and `{1}`-inverse remarks,
induced-subgraph edge and independence bounds, `K_{r+1}`-freeness, and the neighborhood and
non-neighborhood spectral bounds of Jiang Zhou's paper *Spherical two-distance sets and graph
eigenvalues* (`arXiv:2402.11787`).

## Main declarations

- **Gram matrix and spectral-positivity bridge**: `gramMatrix_eq_alphaGraph`,
  `posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue`,
  `posSemidef_adjMatrix_add_smul_one_iff_adjEigenvalues`,
  `alphaGraph_matrix_conditions_of_isSphericalCode`,
  `posSemidef_gramCandidate_of_matrix_conditions`.
- **Main `\alpha`-graph characterization and non-main eigenvector remarks**:
  `theorem_3_1_forward`, `theorem_3_1_forward_minEigenvalue`, `theorem_3_1_converse`,
  `theorem_3_1_converse_minEigenvalue`, `remark_1_nonMain`, `remark_1_nonMain_of_minEigenvalue_eq`,
  `remark_1_nonMain_of_adjEigenvalues_eq`, `remark_1_innerInverse`.
- **Induced subgraph bounds, independence bounds, and clique-freeness**:
  `theorem_3_2`, `card_indepSet_le_of_posSemidef_mem_range`, `corollary_3_3`,
  `corollary_3_3_indepNum`, `theorem_3_4`.
- **Neighborhood and non-neighborhood inheritance and bounds**:
  `induce_posSemidef_and_mem_range`, `rank_neighborhoodSubgraph_le_sub_one`,
  `rank_nonNeighborSubgraph_le_sub_one`, `theorem_3_5`.
-/

@[expose] public section

open Matrix
open scoped Finset InnerProductSpace

namespace Papers.arxiv_2402_11787

/-! ### 1. Gram Matrix Identity and Spectral-Positivity Bridge -/

section GramAndSpectralBridge

/-- For a spherical `{α, β}`-code `S` with `α ≠ β` and `μ = (1 - β) / (α - β)`, the Gram matrix
equals `(α - β) • ((alphaGraph S α).adjMatrix ℝ + μ • 1 + (β / (α - β)) • allOnesMatrix S)`. -/
theorem gramMatrix_eq_alphaGraph {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {α β μ : ℝ} (hαβ : α ≠ β) (hS : IsSphericalCode S α β) (hμ : μ = (1 - β) / (α - β)) :
    gramMatrix S =
      (α - β) • ((alphaGraph S α).adjMatrix ℝ + μ • 1 + (β / (α - β)) • allOnesMatrix S) := by
  have hdiff : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  ext u v
  simp only [gramMatrix_apply, Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul, mul_one]
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add, hS.inner_self_eq_one u.2, hμ]
    field_simp
    ring
  · have hne : (u : EuclideanSpace ℝ (Fin d)) ≠ v := fun h ↦ huv (Subtype.ext h)
    by_cases hadj : (alphaGraph S α).Adj u v
    · have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = α :=
        ((alphaGraph_adj S α u v).mp hadj).2
      simp only [hadj, ↓reduceIte, huv, mul_zero, add_zero, hinner]
      field_simp
      ring
    · have hnotα : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ ≠ α :=
        fun h ↦ hadj ((alphaGraph_adj S α u v).mpr ⟨huv, h⟩)
      have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = β :=
        (hS.inner_eq_or u.2 v.2 hne).resolve_left hnotα
      simp only [hadj, ↓reduceIte, huv, mul_zero, add_zero, zero_add, hinner]
      field_simp

/-- Adding a real scalar multiple of `1` to a graph's real adjacency matrix preserves
Hermiticity. -/
theorem isHermitian_adjMatrix_add_smul_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).IsHermitian := by
  refine G.isHermitian_adjMatrix_real.add ?_
  ext u v
  by_cases huv : u = v <;> simp [huv, eq_comm]

/-- For a nonempty finite simple graph `G`, `G.adjMatrix ℝ + μ • 1` is positive semidefinite if and
only if `-μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue`. -/
theorem posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef ↔
      -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue := by
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
  have hM_herm : M.IsHermitian := isHermitian_adjMatrix_add_smul_one G μ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩
    let k₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i₀ : V := e k₀
    let v : V → ℝ := ⇑(hA.eigenvectorBasis i₀)
    have hnorm_sq : v ⬝ᵥ v = 1 := by
      have hn : ‖hA.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, ← sq] using hn
    have hquad : v ⬝ᵥ G.adjMatrix ℝ *ᵥ v = hA.minEigenvalue := by
      have heig := hA.eigenvalues_eq i₀
      simp only [RCLike.re_to_real, star_trivial] at heig
      rw [← heig, hA.minEigenvalue_eq_eigenvalues₀_last, ← hA.eigenvalues_apply_equivOfCardEq k₀]
    have hMv : 0 ≤ v ⬝ᵥ M *ᵥ v := by simpa [star_trivial] using hnonneg v
    have hsplit : v ⬝ᵥ M *ᵥ v = v ⬝ᵥ G.adjMatrix ℝ *ᵥ v + μ * (v ⬝ᵥ v) := by
      simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hsplit, hquad, hnorm_sq, mul_one] at hMv
    linarith
  · intro hmin
    refine ⟨hM_herm, fun x ↦ ?_⟩
    have hdot_nn : 0 ≤ x ⬝ᵥ x := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hq := hA.minEigenvalue_mul_dotProduct_le x
    have hsplit : star x ⬝ᵥ M *ᵥ x = x ⬝ᵥ G.adjMatrix ℝ *ᵥ x + μ * (x ⬝ᵥ x) := by
      simp [M, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hsplit]
    nlinarith

/-- For a nonempty finite simple graph `G`, `G.adjMatrix ℝ + μ • 1` is positive semidefinite if and
only if `-μ ≤ G.adjEigenvalues ⟨Fintype.card V - 1, _⟩`. -/
theorem posSemidef_adjMatrix_add_smul_one_iff_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef ↔
      -μ ≤ G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  rw [posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue,
    G.isHermitian_adjMatrix_real.minEigenvalue_eq_eigenvalues₀_last,
    ← SimpleGraph.adjEigenvalues_def]

private lemma negInertia_eq_zero_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : hA.isHermitian.negInertia = 0 := by
  classical
  rw [hA.isHermitian.negInertia_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact not_lt_of_ge (hA.eigenvalues_nonneg i)

private lemma posSemidef_of_negInertia_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hneg : hA.negInertia = 0) : A.PosSemidef := by
  classical
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro i
  rw [hA.negInertia_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hneg
  exact not_lt.mp fun hlt ↦ hneg (Finset.mem_univ i) hlt

private lemma posInertia_eq_rank_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : hA.isHermitian.posInertia = A.rank := by
  have hsum := hA.isHermitian.posInertia_add_negInertia_eq_rank
  rw [negInertia_eq_zero_of_posSemidef hA, add_zero] at hsum
  exact hsum

/-- Forward matrix characterization of the associated `α`-graph of a spherical `{α, β}`-code
with `β < α`, `β < 0`, and `μ = (1 - β) / (α - β)`. -/
theorem alphaGraph_matrix_conditions_of_isSphericalCode {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {α β μ : ℝ}
    (hβα : β < α) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β) :
    let M : Matrix S S ℝ := (alphaGraph S α).adjMatrix ℝ + μ • 1
    M.PosSemidef ∧
      allOnes S ∈ Set.range M.mulVec ∧
      allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-β) ∧
      M.rank =
        if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-β)
        then codeRank S + 1 else codeRank S := by
  intro M
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have hdiff_ne : α - β ≠ 0 := hdiff_pos.ne'
  have hβ0 : β ≠ 0 := hβ_neg.ne
  have hc_neg : β / (α - β) < 0 := div_neg_of_neg_of_pos hβ_neg hdiff_pos
  have hM_herm : M.IsHermitian := isHermitian_adjMatrix_add_smul_one (alphaGraph S α) μ
  have hgram := gramMatrix_eq_alphaGraph hβα.ne' hS hμ
  let c : ℝ := β / (α - β)
  let N : Matrix S S ℝ := M + c • Matrix.vecMulVec (allOnes S) (allOnes S)
  have hN_eq : N = (α - β)⁻¹ • gramMatrix S := by
    dsimp only [N, c]
    rw [vecMulVec_allOnes, hgram, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
  have hN_psd : N.PosSemidef := by
    rw [hN_eq]
    exact (posSemidef_gramMatrix S).smul (inv_pos.mpr hdiff_pos).le
  have hN_herm : N.IsHermitian := hN_psd.isHermitian
  have hM_psd : M.PosSemidef := by
    have hneg_c : 0 ≤ -(β / (α - β)) := neg_nonneg.mpr hc_neg.le
    have hM_split : M = N + (-c) • Matrix.vecMulVec (allOnes S) (allOnes S) := by
      dsimp only [N]
      rw [neg_smul, add_assoc, add_neg_cancel, add_zero]
    rw [hM_split]
    have hvec_psd : (Matrix.vecMulVec (allOnes S) (allOnes S)).PosSemidef := by
      simpa [Pi.star_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star (allOnes S)
    exact hN_psd.add (hvec_psd.smul hneg_c)
  have hM_neg0 : hM_herm.negInertia = 0 := negInertia_eq_zero_of_posSemidef hM_psd
  have hM_pos : hM_herm.posInertia = M.rank := posInertia_eq_rank_of_posSemidef hM_psd
  have hN_neg0 : hN_herm.negInertia = 0 := negInertia_eq_zero_of_posSemidef hN_psd
  have hN_pos : hN_herm.posInertia = N.rank := posInertia_eq_rank_of_posSemidef hN_psd
  have hN_rank : N.rank = codeRank S := by
    rw [hN_eq, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hdiff_ne)), codeRank_eq_rank_gramMatrix]
  have h_mem : allOnes S ∈ Set.range M.mulVec := by
    by_contra hnot
    have h24 := lemma_2_4_case1 hM_herm (allOnes S) hc_neg hN_herm hnot
    omega
  let x : S → ℝ := drazinInverse M *ᵥ allOnes S
  have hx : allOnes S = M *ᵥ x :=
    (hM_herm.mulVec_drazinInverse_mulVec_of_mem_range h_mem).symm
  have hq_eq : x ⬝ᵥ allOnes S = allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) :=
    dotProduct_comm x (allOnes S)
  have hmul_eq : c * ((α - β) / (-β)) = -1 := by
    dsimp only [c]
    field_simp
  have hnot_lt : ¬ c * (x ⬝ᵥ allOnes S) < -1 := by
    intro hlt
    have h24 := lemma_2_4_case3 hM_herm (allOnes S) hc_neg hN_herm hx hlt
    omega
  have hle_neg_one : -1 ≤ c * (x ⬝ᵥ allOnes S) := not_lt.mp hnot_lt
  have h_le : allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-β) := by
    rw [← hq_eq]
    have hmul : 0 ≤ (-c) * ((α - β) / (-β) - x ⬝ᵥ allOnes S) := by
      have hid : (-c) * ((α - β) / (-β) - x ⬝ᵥ allOnes S) = 1 + c * (x ⬝ᵥ allOnes S) := by
        dsimp only [c]
        field_simp
        ring
      linarith
    have hnonneg : 0 ≤ (α - β) / (-β) - x ⬝ᵥ allOnes S :=
      nonneg_of_mul_nonneg_right hmul (neg_pos.mpr hc_neg)
    linarith
  have h_rank :
      M.rank =
        if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-β)
        then codeRank S + 1 else codeRank S := by
    split_ifs with heq
    · have hcx : c * (x ⬝ᵥ allOnes S) = -1 := by
        rw [hq_eq, heq]
        exact hmul_eq
      have h1 := lemma_2_4_case4_one_le_posInertia hM_herm (allOnes S) hc_neg hx hcx
      have h24 := lemma_2_4_case4 hM_herm (allOnes S) hc_neg hN_herm hx hcx
      change hN_herm.posInertia = hM_herm.posInertia - 1 ∧ hN_herm.negInertia = hM_herm.negInertia
        at h24
      change 1 ≤ hM_herm.posInertia at h1
      omega
    · have hlt : allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) < (α - β) / (-β) :=
        lt_of_le_of_ne h_le heq
      have hcx : -1 < c * (x ⬝ᵥ allOnes S) := by
        rw [hq_eq]
        have hmul : 0 < (-c) * ((α - β) / (-β) - allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) :=
          mul_pos (neg_pos.mpr hc_neg) (sub_pos.mpr hlt)
        have hid : (-c) * ((α - β) / (-β) - allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) =
            1 + c * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) := by
          dsimp only [c]
          field_simp
          ring
        linarith
      have h24 := lemma_2_4_case2 hM_herm (allOnes S) hc_neg hN_herm hx hcx
      change hN_herm.posInertia = hM_herm.posInertia ∧ hN_herm.negInertia = hM_herm.negInertia
        at h24
      omega
  exact ⟨hM_psd, h_mem, h_le, h_rank⟩

/-- Converse matrix reconstruction: if a finite simple graph `G` satisfies the spectral-positivity,
range, quadratic-form bound, and rank conditions for `M = G.adjMatrix ℝ + μ • 1` (`β < α`,
`β < 0`), then `B = (α - β) • (M + (β / (α - β)) • allOnesMatrix V)` is a positive semidefinite
matrix of rank `r` realizing `1` on the diagonal, `α` on edges of `G`, and `β` on non-edges
of `G`. -/
theorem posSemidef_gramCandidate_of_matrix_conditions {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α β μ : ℝ}
    (hβα : β < α) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (r : ℕ)
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (h_le : allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) ≤
      (α - β) / (-β))
    (h_rank : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank =
      if allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) =
          (α - β) / (-β)
      then r + 1 else r) :
    let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
    let B : Matrix V V ℝ := (α - β) • (M + (β / (α - β)) • allOnesMatrix V)
    B.PosSemidef ∧ B.rank = r ∧ (∀ v : V, B v v = 1) ∧
      (∀ u v : V, G.Adj u v → B u v = α) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → B u v = β) := by
  intro M B
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have hdiff_ne : α - β ≠ 0 := hdiff_pos.ne'
  have hβ0 : β ≠ 0 := hβ_neg.ne
  have hc_neg : β / (α - β) < 0 := div_neg_of_neg_of_pos hβ_neg hdiff_pos
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  let c : ℝ := β / (α - β)
  let N : Matrix V V ℝ := M + c • Matrix.vecMulVec (allOnes V) (allOnes V)
  have hN_herm : N.IsHermitian := isHermitian_add_smul_vecMulVec hM_herm (allOnes V) c
  have hM_neg0 : hM_herm.negInertia = 0 := negInertia_eq_zero_of_posSemidef hM_psd
  have hM_pos : hM_herm.posInertia = M.rank := posInertia_eq_rank_of_posSemidef hM_psd
  change M.rank = if allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) = (α - β) / (-β)
      then r + 1 else r at h_rank
  let x : V → ℝ := drazinInverse M *ᵥ allOnes V
  have hx : allOnes V = M *ᵥ x :=
    (hM_herm.mulVec_drazinInverse_mulVec_of_mem_range h_mem).symm
  have hq_eq : x ⬝ᵥ allOnes V = allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) :=
    dotProduct_comm x (allOnes V)
  have hN_in : hN_herm.negInertia = 0 ∧ hN_herm.posInertia = r := by
    split_ifs at h_rank with heq
    · have hcx : c * (x ⬝ᵥ allOnes V) = -1 := by
        rw [hq_eq, heq]
        dsimp only [c]
        field_simp
      have h1 := lemma_2_4_case4_one_le_posInertia hM_herm (allOnes V) hc_neg hx hcx
      have h24 := lemma_2_4_case4 hM_herm (allOnes V) hc_neg hN_herm hx hcx
      change hN_herm.posInertia = hM_herm.posInertia - 1 ∧ hN_herm.negInertia = hM_herm.negInertia
        at h24
      change 1 ≤ hM_herm.posInertia at h1
      omega
    · have hlt : allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) < (α - β) / (-β) :=
        lt_of_le_of_ne h_le heq
      have hcx : -1 < c * (x ⬝ᵥ allOnes V) := by
        rw [hq_eq]
        have hmul : 0 < (-c) * ((α - β) / (-β) - allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)) :=
          mul_pos (neg_pos.mpr hc_neg) (sub_pos.mpr hlt)
        have hid : (-c) * ((α - β) / (-β) - allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)) =
            1 + c * (allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)) := by
          dsimp only [c]
          field_simp
          ring
        linarith
      have h24 := lemma_2_4_case2 hM_herm (allOnes V) hc_neg hN_herm hx hcx
      change hN_herm.posInertia = hM_herm.posInertia ∧ hN_herm.negInertia = hM_herm.negInertia
        at h24
      omega
  have hN_psd : N.PosSemidef := posSemidef_of_negInertia_eq_zero hN_herm hN_in.1
  have hN_rank : N.rank = r := by
    have hsum := hN_herm.posInertia_add_negInertia_eq_rank
    omega
  have hB_eq : B = (α - β) • N := by
    dsimp only [B, N, c]
    rw [vecMulVec_allOnes]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_eq]
    exact hN_psd.smul hdiff_pos.le
  · rw [hB_eq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdiff_ne),
      hN_rank]
  · intro v
    simp only [B, M, Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq, allOnesMatrix_apply, smul_eq_mul,
      mul_one, zero_add, hμ]
    field_simp
    ring
  · intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    simp only [B, M, Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, huv,
      ↓reduceIte, Matrix.one_apply_ne hne, allOnesMatrix_apply, smul_eq_mul, mul_zero, add_zero,
      mul_one]
    field_simp
    ring
  · intro u v hne hnadj
    simp only [B, M, Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, hnadj,
      ↓reduceIte, Matrix.one_apply_ne hne, allOnesMatrix_apply, smul_eq_mul, mul_zero, add_zero,
      zero_add, mul_one]
    field_simp

end GramAndSpectralBridge

/-! ### 2. Main α-Graph Correspondence and Non-Main Eigenvector Remarks -/

section Theorem31AndRemark1

/-- Minimum-eigenvalue form of the forward correspondence between spherical `{α, β}`-codes
(`β < α`, `β < 0`) and their associated `α`-graphs. -/
theorem theorem_3_1_forward_minEigenvalue {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : S.Nonempty) {α β μ : ℝ}
    (hβα : β < α) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β) :
    have : Nonempty S := hne.to_subtype
    let M : Matrix S S ℝ := (alphaGraph S α).adjMatrix ℝ + μ • 1
    (-μ) ≤ (alphaGraph S α).isHermitian_adjMatrix_real.minEigenvalue ∧
      allOnes S ∈ Set.range M.mulVec ∧
      allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-β) ∧
      M.rank =
        if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-β)
        then codeRank S + 1 else codeRank S := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨hpsd, hmem, hle, hrank⟩ :=
    alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg hμ hS
  refine ⟨?_, hmem, hle, hrank⟩
  exact (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue (alphaGraph S α) μ).mp hpsd

/-- Forward correspondence between spherical `{α, β}`-codes (`β < α`, `β < 0`) and their
associated `α`-graphs in terms of the least adjacency eigenvalue
`(alphaGraph S α).adjEigenvalues`. -/
theorem theorem_3_1_forward {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty)
    {α β μ : ℝ} (hβα : β < α) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β) :
    let M : Matrix S S ℝ := (alphaGraph S α).adjMatrix ℝ + μ • 1
    (-μ) ≤ (alphaGraph S α).adjEigenvalues
        ⟨S.card - 1, by rw [Fintype.card_coe]; exact Nat.sub_lt hne.card_pos one_pos⟩ ∧
      allOnes S ∈ Set.range M.mulVec ∧
      allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-β) ∧
      M.rank =
        if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-β)
        then codeRank S + 1 else codeRank S := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨hmin, hmem, hle, hrank⟩ :=
    theorem_3_1_forward_minEigenvalue hne hβα hβ_neg hμ hS
  rw [(alphaGraph S α).isHermitian_adjMatrix_real.minEigenvalue_eq_eigenvalues₀_last,
    ← SimpleGraph.adjEigenvalues_def] at hmin
  refine ⟨?_, hmem, hle, hrank⟩
  convert hmin using 2
  exact Fin.ext (by simp)

/-- Minimum-eigenvalue form of the converse reconstruction of a spherical `{α, β}`-code of rank
`r` in `ℝʳ` whose `α`-graph is isomorphic to `G` (`β < α < 1`, `β < 0`). -/
theorem theorem_3_1_converse_minEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α β μ : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (r : ℕ)
    (hmin : -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (h_le : allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) ≤
      (α - β) / (-β))
    (h_rank : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank =
      if allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) =
          (α - β) / (-β)
      then r + 1 else r) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin r)),
      IsSphericalCode S α β ∧ S.card = Fintype.card V ∧ codeRank S = r ∧
        Nonempty (alphaGraph S α ≃g G) := by
  have hM_psd := (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue G μ).mpr hmin
  obtain ⟨hB_psd, hB_rank, hB_diag, hB_adj, hB_nonadj⟩ :=
    posSemidef_gramCandidate_of_matrix_conditions G hβα hβ_neg hμ r hM_psd
      h_mem h_le h_rank
  have hoff : ∀ u v : V, u ≠ v →
      ((α - β) • (G.adjMatrix ℝ + μ • 1 + (β / (α - β)) • allOnesMatrix V)) u v = α ∨
        ((α - β) • (G.adjMatrix ℝ + μ • 1 + (β / (α - β)) • allOnesMatrix V)) u v = β := by
    intro u v huv
    by_cases hadj : G.Adj u v
    · left; exact hB_adj u v hadj
    · right; exact hB_nonadj u v huv hadj
  obtain ⟨S, e, hS_code, hS_card, hS_rank, hS_inner⟩ :=
    exists_isSphericalCode_of_posSemidef hα (hβα.trans hα) _ hB_psd hB_rank.le hB_diag hoff
  refine ⟨S, hS_code, hS_card, hS_rank.trans hB_rank, ⟨?_⟩⟩
  refine
    { toEquiv := e.symm
      map_rel_iff' := by
        intro u v
        have hinner : ⟪(u : EuclideanSpace ℝ (Fin r)), v⟫_ℝ =
            ((α - β) • (G.adjMatrix ℝ + μ • 1 + (β / (α - β)) • allOnesMatrix V))
              (e.symm u) (e.symm v) := by
          simpa using hS_inner (e.symm u) (e.symm v)
        simp only [alphaGraph_adj, ne_eq, hinner]
        constructor
        · intro hadj
          exact ⟨fun h ↦ G.ne_of_adj hadj (congrArg e.symm h), hB_adj _ _ hadj⟩
        · rintro ⟨huv, huval⟩
          have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
          by_contra hnadj
          have hβ := hB_nonadj _ _ hne hnadj
          linarith }

/-- Converse reconstruction of a spherical `{α, β}`-code of rank `r` in `ℝʳ` whose `α`-graph is
isomorphic to `G` (`β < α < 1`, `β < 0`), from `-μ ≤ G.adjEigenvalues ⟨|V| - 1, _⟩`. -/
theorem theorem_3_1_converse {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α β μ : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (r : ℕ)
    (heig : -μ ≤ G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (h_le : allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) ≤
      (α - β) / (-β))
    (h_rank : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank =
      if allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) =
          (α - β) / (-β)
      then r + 1 else r) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin r)),
      IsSphericalCode S α β ∧ S.card = Fintype.card V ∧ codeRank S = r ∧
        Nonempty (alphaGraph S α ≃g G) := by
  have hmin : -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue := by
    rwa [G.isHermitian_adjMatrix_real.minEigenvalue_eq_eigenvalues₀_last,
      ← SimpleGraph.adjEigenvalues_def]
  exact theorem_3_1_converse_minEigenvalue G hβα hα hβ_neg hμ r hmin h_mem h_le h_rank

/-- For any real Hermitian (symmetric) matrix `M`, a vector lies in the column space
`Set.range M.mulVec` if and only if it is orthogonal to every vector in `ker M`. -/
theorem mem_range_mulVec_iff_orthogonal_ker {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V → ℝ) :
    u ∈ Set.range M.mulVec ↔ ∀ x : V → ℝ, M *ᵥ x = 0 → u ⬝ᵥ x = 0 := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ x hx
    calc (M *ᵥ y) ⬝ᵥ x = (y ᵥ* Mᵀ) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ (Mᵀ *ᵥ x) := (dotProduct_mulVec y Mᵀ x).symm
      _ = y ⬝ᵥ (M *ᵥ x) := by rw [hM.isSymm]
      _ = 0 := by rw [hx, dotProduct_zero]
  · intro horth
    have hgrp := hM.isGroupInvertible
    have hcomm : M * drazinInverse M = drazinInverse M * M :=
      (isDrazinInverseOf_one_iff_mul_and_comm.mp hgrp.isDrazinInverseOf_drazinInverse).2.2
    have hmul : M * drazinInverse M * M = M := hgrp.mul_drazinInverse_mul
    let P : Matrix V V ℝ := M * drazinInverse M
    have hMP : M * P = M := by
      dsimp only [P]
      rw [hcomm, ← Matrix.mul_assoc, hmul]
    have hPP : P * P = P := by
      calc P * P = (M * drazinInverse M * M) * drazinInverse M := by
            simp only [P, Matrix.mul_assoc]
        _ = P := by rw [hmul]
    have hP_herm : P.IsHermitian := by
      dsimp only [P]
      rw [Matrix.IsHermitian, conjTranspose_mul, hM.eq, hM.isHermitian_drazinInverse.eq, ← hcomm]
    let x : V → ℝ := u - P *ᵥ u
    have hMx : M *ᵥ x = 0 := by
      simp only [x, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMP, sub_self]
    have hPx : P *ᵥ x = 0 := by
      simp only [x, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPP, sub_self]
    have hux : u ⬝ᵥ x = 0 := horth x hMx
    have hPux : (P *ᵥ u) ⬝ᵥ x = 0 := by
      calc (P *ᵥ u) ⬝ᵥ x = (u ᵥ* Pᵀ) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (Pᵀ *ᵥ x) := (dotProduct_mulVec u Pᵀ x).symm
        _ = u ⬝ᵥ (P *ᵥ x) := by rw [hP_herm.isSymm]
        _ = 0 := by rw [hPx, dotProduct_zero]
    have hxx : x ⬝ᵥ x = 0 := by
      calc x ⬝ᵥ x = (u - P *ᵥ u) ⬝ᵥ x := rfl
        _ = u ⬝ᵥ x - (P *ᵥ u) ⬝ᵥ x := sub_dotProduct u (P *ᵥ u) x
        _ = 0 := by rw [hux, hPux, sub_zero]
    have hx0 : x = 0 := by
      rw [dotProduct] at hxx
      have hzero : ∀ i ∈ (Finset.univ : Finset V), x i * x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp hxx
      ext i
      exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
    have hu_eq : u = M *ᵥ (drazinInverse M *ᵥ u) := by
      have : u = P *ᵥ u := eq_of_sub_eq_zero hx0
      simpa [P, Matrix.mulVec_mulVec] using this
    exact ⟨drazinInverse M *ᵥ u, hu_eq.symm⟩

/-- For any finite simple graph `G`, `allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • 1).mulVec` holds
if and only if `-μ` is not a main eigenvalue of `G`. -/
theorem remark_1_nonMain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec ↔
      ¬ G.IsMainEigenvalue (-μ) := by
  let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
  have hM_herm : M.IsHermitian := isHermitian_adjMatrix_add_smul_one G μ
  rw [mem_range_mulVec_iff_orthogonal_ker hM_herm, SimpleGraph.isMainEigenvalue_iff]
  have heig : ∀ x : V → ℝ, M *ᵥ x = 0 ↔ G.adjMatrix ℝ *ᵥ x = (-μ) • x := by
    intro x
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul]
    exact add_eq_zero_iff_eq_neg
  have hsum : ∀ x : V → ℝ, allOnes V ⬝ᵥ x = ∑ v : V, x v := by
    intro x
    simp [dotProduct]
  push Not
  constructor
  · intro h x hAx
    simpa [hsum x] using h x ((heig x).mpr hAx)
  · intro h x hMx
    rw [hsum]
    exact h x ((heig x).mp hMx)

/-- When the least eigenvalue of a nonempty finite simple graph `G` equals `-μ`, membership of
`allOnes V` in `Set.range (G.adjMatrix ℝ + μ • 1).mulVec` is equivalent to the least eigenvalue
being non-main. -/
theorem remark_1_nonMain_of_minEigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hmin : G.isHermitian_adjMatrix_real.minEigenvalue = -μ) :
    allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec ↔
      ¬ G.IsMainEigenvalue G.isHermitian_adjMatrix_real.minEigenvalue := by
  rw [hmin]
  exact remark_1_nonMain G μ

/-- Ordered-eigenvalue form of `remark_1_nonMain_of_minEigenvalue_eq` for the smallest adjacency
eigenvalue `G.adjEigenvalues ⟨Fintype.card V - 1, _⟩`. -/
theorem remark_1_nonMain_of_adjEigenvalues_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hmin : G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -μ) :
    allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec ↔
      ¬ G.IsMainEigenvalue
        (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) := by
  rw [hmin]
  exact remark_1_nonMain G μ

/-- If `M` is Hermitian and `allOnes V ∈ Set.range M.mulVec`, then the quadratic form of
`drazinInverse M` at `allOnes V` equals that of any `{1}`-inverse `N` of `M`. -/
theorem remark_1_innerInverse {V : Type*} [Fintype V] [DecidableEq V]
    {M N : Matrix V V ℝ} (hM : M.IsHermitian)
    (h_mem : allOnes V ∈ Set.range M.mulVec) (hN : IsInnerInverse M N) :
    allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) = allOnes V ⬝ᵥ (N *ᵥ allOnes V) := by
  rcases h_mem with ⟨y, hy⟩
  have hinner_eq : ∀ G : Matrix V V ℝ, IsInnerInverse M G →
      allOnes V ⬝ᵥ (G *ᵥ allOnes V) = y ⬝ᵥ (M *ᵥ y) := by
    intro G hG
    calc allOnes V ⬝ᵥ (G *ᵥ allOnes V)
        = (M *ᵥ y) ⬝ᵥ (G *ᵥ (M *ᵥ y)) := by rw [hy]
      _ = (y ᵥ* Mᵀ) ⬝ᵥ ((G * M) *ᵥ y) := by rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (Mᵀ *ᵥ ((G * M) *ᵥ y)) := (dotProduct_mulVec y Mᵀ _).symm
      _ = y ⬝ᵥ ((M * G * M) *ᵥ y) := by
          rw [hM.isSymm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ (M *ᵥ y) := by rw [hG.mul_mul_eq_self]
  exact (hinner_eq (drazinInverse M) hM.isGroupInvertible.isReflexiveInverse_drazinInverse.1).trans
    (hinner_eq N hN).symm

end Theorem31AndRemark1

/-! ### 3. Induced Subgraph Edge Bounds, Independence Bounds, and Clique-Freeness -/

section SubgraphAndCliqueBounds

private lemma allOnes_mem_range_reindex {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {M : Matrix V V ℝ} (h : allOnes V ∈ Set.range M.mulVec) :
    allOnes W ∈ Set.range (M.reindex e e).mulVec := by
  rcases h with ⟨y, hy⟩
  refine ⟨y ∘ e.symm, ?_⟩
  ext w
  have hw := congrFun hy (e.symm w)
  have hsum : (M.reindex e e *ᵥ (y ∘ e.symm)) w = (M *ᵥ y) (e.symm w) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hsum, hw]
  rfl

private lemma dotProduct_drazinInverse_reindex_allOnes {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (M : Matrix V V ℝ) :
    allOnes W ⬝ᵥ (drazinInverse (M.reindex e e) *ᵥ allOnes W) =
      allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) := by
  rw [drazinInverse_reindex]
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    allOnes_apply, one_mul, mul_one]
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

private lemma quadForm_adjMatrix_add_smul_one_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (U : Set V) [Fintype U] :
    let s : Finset V := (Finset.univ : Finset U).map ⟨Subtype.val, Subtype.val_injective⟩
    let x : V → ℝ := fun v ↦ if v ∈ s then 1 else 0
    x ⬝ᵥ allOnes V = (Fintype.card U : ℝ) ∧
      x ⬝ᵥ ((G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ x) =
        2 * (#(G.induce U).edgeFinset : ℝ) + (Fintype.card U : ℝ) * μ := by
  intro s x
  have hcard_s : s.card = Fintype.card U := by simp [s]
  have hx_allOnes : x ⬝ᵥ allOnes V = (Fintype.card U : ℝ) := by simp [x, dotProduct, hcard_s]
  have hx_self : x ⬝ᵥ x = (Fintype.card U : ℝ) := by
    have hsq : ∀ v : V, x v * x v = x v := fun v ↦ by by_cases hv : v ∈ s <;> simp [x, hv]
    simp [dotProduct, hsq, x, hcard_s]
  have hx_adj : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 * (#(G.induce U).edgeFinset : ℝ) := by
    let H := G.induce U
    have hsum_deg : ∑ u : U, (H.degree u : ℝ) = 2 * (#H.edgeFinset : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [← hsum_deg]
    have hs_adj : ∀ w : V, w ∈ s ↔ w ∈ U := fun w ↦ by simp [s]
    have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ s) = s := by ext v; simp
    have hrow : ∀ u : U, (∑ v : V, (G.adjMatrix ℝ u.1 v * x v)) = (H.degree u : ℝ) := by
      intro u
      have hmul : ∀ v : V, G.adjMatrix ℝ u.1 v * x v =
          if v ∈ s then G.adjMatrix ℝ u.1 v else 0 :=
        fun v ↦ by by_cases hv : v ∈ s <;> simp [x, hv]
      simp_rw [hmul, ← Finset.sum_filter (p := fun v : V ↦ v ∈ s), hfilt]
      have hbij :
          ∑ v ∈ s, G.adjMatrix ℝ u.1 v = ∑ v : U, if H.Adj u v then (1 : ℝ) else 0 :=
        Finset.sum_bij (fun (w : V) hw ↦ ⟨w, (hs_adj w).mp hw⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun v _ ↦ ⟨v.1, (hs_adj v.1).mpr v.2, rfl⟩)
          (fun w _ ↦ by simp [H])
      rw [hbij, Finset.sum_boole]
      have hcard_deg : #{v : U | H.Adj u v} = H.degree u := by
        rw [← H.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      exact_mod_cast hcard_deg
    have hsum_s : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ u ∈ s, ∑ v : V, G.adjMatrix ℝ u v * x v := by
      rw [dotProduct]
      have hmul : ∀ u : V, x u * (G.adjMatrix ℝ *ᵥ x) u =
          if u ∈ s then (G.adjMatrix ℝ *ᵥ x) u else 0 :=
        fun u ↦ by by_cases hu : u ∈ s <;> simp [x, hu]
      simp_rw [hmul, ← Finset.sum_filter (p := fun u : V ↦ u ∈ s), hfilt]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Matrix.mulVec, dotProduct]
    rw [hsum_s]
    exact Finset.sum_bij (fun (u : V) hu ↦ ⟨u, (hs_adj u).mp hu⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, (hs_adj u.1).mpr u.2, rfl⟩)
      (fun u hu ↦ hrow ⟨u, (hs_adj u).mp hu⟩)
  refine ⟨hx_allOnes, ?_⟩
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hx_adj, hx_self]
  ring

/-- Induced-subgraph quadratic-form edge inequality for the associated `α`-graph of a spherical
`{α, β}`-code with `β < α` and `β < 0`. -/
theorem theorem_3_2 {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β μ : ℝ}
    (hβα : β < α) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β)
    (U : Set S) [Fintype U] :
    let G := alphaGraph S α
    let H := G.induce U
    let t := Fintype.card U
    let M : Matrix S S ℝ := G.adjMatrix ℝ + μ • 1
    (t : ℝ) ^ 2 ≤
        (2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ) * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ∧
      (2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ) * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ≤
        ((α - β) / (-β)) * (2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ) := by
  intro G H t M
  obtain ⟨hM_psd, h_mem, h_le, _⟩ :=
    alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg hμ hS
  let s : Finset S := (Finset.univ : Finset U).map ⟨Subtype.val, Subtype.val_injective⟩
  let x : S → ℝ := fun v ↦ if v ∈ s then 1 else 0
  obtain ⟨hx_j, hx_M⟩ := quadForm_adjMatrix_add_smul_one_indicator G μ U
  change x ⬝ᵥ allOnes S = (t : ℝ) at hx_j
  change x ⬝ᵥ (M *ᵥ x) = 2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ at hx_M
  have hdom := hM_psd.smul_sub_vecMulVec_of_mem_range h_mem
  have hquad_dom : 0 ≤ x ⬝ᵥ
      (((allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) • M -
        Matrix.vecMulVec (allOnes S) (allOnes S)) *ᵥ x) := by
    simpa only [star_trivial] using hdom.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, op_smul_eq_smul] at hquad_dom
  change 0 ≤ (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) * (x ⬝ᵥ (M *ᵥ x)) -
    (allOnes S ⬝ᵥ x) * (x ⬝ᵥ allOnes S) at hquad_dom
  rw [hx_M, dotProduct_comm (allOnes S) x, hx_j] at hquad_dom
  have h1 : (t : ℝ) ^ 2 ≤
      (2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ) * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) := by
    nlinarith
  have hM_nn : 0 ≤ 2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ := by
    rw [← hx_M]
    simpa only [star_trivial] using hM_psd.dotProduct_mulVec_nonneg x
  have h2 :
      (2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ) * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ≤
        ((α - β) / (-β)) * (2 * (#H.edgeFinset : ℝ) + (t : ℝ) * μ) := by
    nlinarith
  exact ⟨h1, h2⟩

/-- General graph independence bound: if `M = G.adjMatrix ℝ + μ • 1` is positive semidefinite with
`0 < μ` and `allOnes V ∈ Set.range M.mulVec`, then every independent set `I` of `G` satisfies
`(I.card : ℝ) ≤ μ * (allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V))`. -/
theorem card_indepSet_le_of_posSemidef_mem_range {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 0 < μ)
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
    (I.card : ℝ) ≤ μ * (allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)) := by
  intro M
  let H := G.induce (I : Set V)
  have hH_bot : H = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [H, SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    intro hadj
    exact hI hu hv (G.ne_of_adj hadj) hadj
  have hEdge0 : #(G.induce (I : Set V)).edgeFinset = 0 := by
    have heq : (G.induce (I : Set V)).edgeFinset = ∅ := by
      rw [SimpleGraph.edgeFinset_eq_empty]
      exact hH_bot
    rw [heq, Finset.card_empty]
  let s : Finset V := (Finset.univ : Finset (I : Set V)).map ⟨Subtype.val, Subtype.val_injective⟩
  let x : V → ℝ := fun v ↦ if v ∈ s then 1 else 0
  obtain ⟨hx_j, hx_M⟩ := quadForm_adjMatrix_add_smul_one_indicator G μ (I : Set V)
  change x ⬝ᵥ allOnes V = (Fintype.card (I : Set V) : ℝ) at hx_j
  change x ⬝ᵥ (M *ᵥ x) =
    2 * (#(G.induce (I : Set V)).edgeFinset : ℝ) + (Fintype.card (I : Set V) : ℝ) * μ at hx_M
  have hcard_I : Fintype.card (I : Set V) = I.card := by simp
  rw [hcard_I] at hx_j hx_M
  rw [hEdge0, Nat.cast_zero, mul_zero, zero_add] at hx_M
  have hdom := hM_psd.smul_sub_vecMulVec_of_mem_range h_mem
  have hquad_dom : 0 ≤ x ⬝ᵥ
      (((allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)) • M -
        Matrix.vecMulVec (allOnes V) (allOnes V)) *ᵥ x) := by
    simpa only [star_trivial] using hdom.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, op_smul_eq_smul] at hquad_dom
  change 0 ≤ (allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)) * (x ⬝ᵥ (M *ᵥ x)) -
    (allOnes V ⬝ᵥ x) * (x ⬝ᵥ allOnes V) at hquad_dom
  rw [hx_M, dotProduct_comm (allOnes V) x, hx_j] at hquad_dom
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact mul_nonneg hμ.le (hM_psd.dotProduct_drazinInverse_mulVec_nonneg (allOnes V))
  · have hposR : (0 : ℝ) < I.card := Nat.cast_pos.mpr hpos
    nlinarith

/-- Independent-set size bound for the associated `α`-graph of a spherical `{α, β}`-code
with `β < α < 1` and `β < 0`. -/
theorem corollary_3_3 {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β μ : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β)
    (I : Finset S) (hI : (alphaGraph S α).IsIndepSet (I : Set S)) :
    let M : Matrix S S ℝ := (alphaGraph S α).adjMatrix ℝ + μ • 1
    (I.card : ℝ) ≤ μ * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ∧
      μ * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ≤ (1 - β) / (-β) := by
  intro M
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have h1_lt_μ : 1 < μ := by
    rw [hμ, one_lt_div hdiff_pos]
    linarith
  have hμ_pos : 0 < μ := zero_lt_one.trans h1_lt_μ
  obtain ⟨hM_psd, h_mem, h_le, _⟩ :=
    alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg hμ hS
  refine ⟨card_indepSet_le_of_posSemidef_mem_range (alphaGraph S α) hμ_pos hM_psd h_mem I hI, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h_le hμ_pos.le
  refine hmul.trans_eq ?_
  rw [hμ]
  have hdiff_ne : α - β ≠ 0 := hdiff_pos.ne'
  have hβ0 : β ≠ 0 := hβ_neg.ne
  field_simp

/-- Independence-number bound for the associated `α`-graph of a spherical `{α, β}`-code
with `β < α < 1` and `β < 0`. -/
theorem corollary_3_3_indepNum {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β μ : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β) :
    let M : Matrix S S ℝ := (alphaGraph S α).adjMatrix ℝ + μ • 1
    ((alphaGraph S α).indepNum : ℝ) ≤ μ * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ∧
      μ * (allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S)) ≤ (1 - β) / (-β) := by
  obtain ⟨I, hI⟩ := (alphaGraph S α).exists_isNIndepSet_indepNum
  have h := corollary_3_3 hβα hα hβ_neg hμ hS I hI.isIndepSet
  rwa [hI.card_eq] at h

private lemma cliqueFree_of_rank_le_of_adjMatrix_add_smul_one {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 1 < μ) {r : ℕ}
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (hM_rank_le : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r + 1)
    (K : Finset V) (hK : G.IsNClique (r + 1) K) (hcard_lt : r + 1 < Fintype.card V) : False := by
  let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
  let U₁ : Set V := (K : Set V)
  let U₂ : Set V := U₁ᶜ
  have hU2_ne : Nonempty U₂ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hle' : Fintype.card V ≤ K.card := Finset.card_le_card fun v _ ↦ by
      by_contra hv; exact h.false ⟨v, hv⟩
    rw [hK.card_eq] at hle'; omega
  let e : V ≃ U₁ ⊕ U₂ := (Equiv.Set.sumCompl U₁).symm
  let M' : Matrix (U₁ ⊕ U₂) (U₁ ⊕ U₂) ℝ := M.reindex e e
  let A : Matrix U₁ U₁ ℝ := M'.toBlocks₁₁
  let B : Matrix U₁ U₂ ℝ := M'.toBlocks₁₂
  let C : Matrix U₂ U₂ ℝ := M'.toBlocks₂₂
  have hM'_eq : M' = Matrix.fromBlocks A B Bᵀ C := by
    have hsymm : M'.toBlocks₂₁ = Bᵀ := by
      ext w u; exact ((hM_psd.isHermitian.submatrix e.symm).isSymm).apply (.inl u) (.inr w)
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M', hsymm]
  have hA_eq : A = allOnesMatrix U₁ + (μ - 1) • (1 : Matrix U₁ U₁ ℝ) := by
    ext u v
    change M u.1 v.1 = allOnesMatrix U₁ u v + (μ - 1) * (1 : Matrix U₁ U₁ ℝ) u v
    simp only [M, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      allOnesMatrix_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq, mul_one, zero_add]
      ring
    · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp [hK.isClique u.2 v.2 huv', Matrix.one_apply_ne huv, Matrix.one_apply_ne huv']
  have hA_pd : A.PosDef := by
    rw [hA_eq, add_comm]
    have h1_psd : (allOnesMatrix U₁).PosSemidef := by
      rw [← vecMulVec_allOnes]
      simpa [Pi.star_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star (allOnes U₁)
    exact (Matrix.PosDef.one.smul (sub_pos.mpr hμ)).add_posSemidef h1_psd
  have hA_unit : IsUnit A := hA_pd.isUnit
  have hcard_U1 : Fintype.card U₁ = r + 1 := by simpa [U₁, Fintype.card_coe] using hK.card_eq
  have hA_rank : A.rank = r + 1 := by rw [Matrix.rank_of_isUnit A hA_unit, hcard_U1]
  have hM'_rank : M'.rank = M.rank := Matrix.rank_submatrix M e.symm e.symm
  have hGuttman := Matrix.rank_fromBlocks_of_isUnit₁₁ B Bᵀ C hA_unit
  rw [← hM'_eq, hM'_rank, hA_rank] at hGuttman
  have hM_rank_eq : M'.rank = A.rank := by change M.rank ≤ r + 1 at hM_rank_le; omega
  rw [hM'_eq] at hM_rank_eq
  have hC_eq : C = Bᵀ * A⁻¹ * B := (Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ hA_unit).mp
    hM_rank_eq
  rcases allOnes_mem_range_reindex e h_mem with ⟨y, hy⟩
  let y₁ : U₁ → ℝ := y ∘ Sum.inl
  let y₂ : U₂ → ℝ := y ∘ Sum.inr
  have hy' : Matrix.fromBlocks A B Bᵀ C *ᵥ Sum.elim y₁ y₂ =
      Sum.elim (allOnes U₁) (allOnes U₂) := by
    rw [← hM'_eq]; convert hy using 1 <;> [congr 1; skip] <;> ext (i | i) <;> rfl
  rw [Matrix.fromBlocks_mulVec] at hy'
  have hy1 : A *ᵥ y₁ + B *ᵥ y₂ = allOnes U₁ := funext fun i ↦ congrFun hy' (.inl i)
  have hy2 : Bᵀ *ᵥ y₁ + C *ᵥ y₂ = allOnes U₂ := funext fun j ↦ congrFun hy' (.inr j)
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hy1_inv : y₁ + A⁻¹ *ᵥ (B *ᵥ y₂) = A⁻¹ *ᵥ allOnes U₁ := by
    rw [← hy1, Matrix.mulVec_add, Matrix.mulVec_mulVec y₁ A⁻¹ A,
      Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  have hBT_eq : Bᵀ *ᵥ (A⁻¹ *ᵥ allOnes U₁) = allOnes U₂ := by
    calc Bᵀ *ᵥ (A⁻¹ *ᵥ allOnes U₁) = Bᵀ *ᵥ (y₁ + A⁻¹ *ᵥ (B *ᵥ y₂)) := by rw [hy1_inv]
      _ = Bᵀ *ᵥ y₁ + (Bᵀ * A⁻¹ * B) *ᵥ y₂ := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = allOnes U₂ := by rw [← hC_eq, hy2]
  have hA_allOnes : A *ᵥ allOnes U₁ = ((r : ℝ) + μ) • allOnes U₁ := by
    rw [hA_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, allOnes_apply, mul_one, Matrix.mulVec,
      dotProduct, allOnesMatrix_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_U1]
    push_cast; ring
  have hrmu_ne : (r : ℝ) + μ ≠ 0 := by linarith
  have hAinv_allOnes : A⁻¹ *ᵥ allOnes U₁ = ((r : ℝ) + μ)⁻¹ • allOnes U₁ := by
    have hmul : A⁻¹ *ᵥ (A *ᵥ allOnes U₁) = ((r : ℝ) + μ) • (A⁻¹ *ᵥ allOnes U₁) := by
      rw [hA_allOnes, Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec] at hmul
    calc A⁻¹ *ᵥ allOnes U₁ = ((r : ℝ) + μ)⁻¹ • (((r : ℝ) + μ) • (A⁻¹ *ᵥ allOnes U₁)) := by
          rw [smul_smul, inv_mul_cancel₀ hrmu_ne, one_smul]
      _ = ((r : ℝ) + μ)⁻¹ • allOnes U₁ := by rw [← hmul]
  rw [hAinv_allOnes, Matrix.mulVec_smul] at hBT_eq
  obtain ⟨w⟩ := hU2_ne
  have hw := congrFun hBT_eq w
  simp only [Pi.smul_apply, smul_eq_mul, allOnes_apply] at hw
  have hsum_eq : (Bᵀ *ᵥ allOnes U₁) w = (r : ℝ) + μ := by
    simpa [← mul_assoc, mul_inv_cancel₀ hrmu_ne] using congrArg (((r : ℝ) + μ) * ·) hw
  have hsum_le : (Bᵀ *ᵥ allOnes U₁) w ≤ (r : ℝ) + 1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, allOnes_apply, mul_one]
    have hle_one : ∀ u : U₁, B u w ≤ 1 := fun u ↦ by
      have hne_uw : (e.symm (.inl u) : V) ≠ e.symm (.inr w) := fun h ↦ by cases e.symm.injective h
      change M (e.symm (.inl u)) (e.symm (.inr w)) ≤ 1
      simp only [M, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        Matrix.one_apply_ne hne_uw, smul_eq_mul, mul_zero, add_zero]
      split_ifs <;> norm_num
    calc ∑ u : U₁, B u w ≤ ∑ _u : U₁, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hle_one u
      _ = (r : ℝ) + 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_U1]; push_cast; ring
  linarith

/-- If the associated `α`-graph of a spherical `{α, β}`-code `S` (`β < α < 1`, `β < 0`) of
rank `r` is not isomorphic to `K_{r+1}`, then it is `K_{r+1}`-free. -/
theorem theorem_3_4 {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hS : IsSphericalCode S α β) :
    let r := codeRank S
    ¬ Nonempty (alphaGraph S α ≃g SimpleGraph.completeGraph (Fin (r + 1))) →
      (alphaGraph S α).CliqueFree (r + 1) := by
  intro r hnotiso
  by_contra hnotfree
  rw [SimpleGraph.CliqueFree] at hnotfree
  push Not at hnotfree
  obtain ⟨K, hK⟩ := hnotfree
  let G := alphaGraph S α
  have hcard_le : K.card ≤ S.card := by
    rw [← Fintype.card_coe S]
    exact Finset.card_le_univ K
  rw [hK.card_eq] at hcard_le
  rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
  · have hK_univ : K = Finset.univ := Finset.eq_univ_of_card K (by rw [hK.card_eq, hcard_eq]; simp)
    have hG_top : G = ⊤ := by
      rw [← SimpleGraph.isClique_univ]
      simpa [hK_univ] using hK.isClique
    have hcard_S : Fintype.card S = r + 1 := by simpa [Fintype.card_coe] using hcard_eq.symm
    let e : S ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hcard_S
    refine hnotiso ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro u v
    change (SimpleGraph.completeGraph (Fin (r + 1))).Adj (e u) (e v) ↔ G.Adj u v
    rw [hG_top]
    simp [e.apply_eq_iff_eq]
  · let μ : ℝ := (1 - β) / (α - β)
    have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
    have h1_lt_μ : 1 < μ := by
      rw [one_lt_div hdiff_pos]
      linarith
    obtain ⟨hM_psd, h_mem, _, h_rank⟩ :=
      alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg rfl hS
    have hM_rank_le : (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank ≤ r + 1 := by
      change (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank =
        if allOnes S ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)) *ᵥ allOnes S) =
            (α - β) / (-β)
        then r + 1 else r at h_rank
      rw [h_rank]
      split_ifs <;> omega
    exact cliqueFree_of_rank_le_of_adjMatrix_add_smul_one G h1_lt_μ hM_psd h_mem hM_rank_le K hK
      (by simpa [Fintype.card_coe] using hcard_lt)

end SubgraphAndCliqueBounds

/-! ### 4. Neighborhood and Non-Neighborhood Inheritance and Bounds -/

section InducedSubgraphsAndTheorem35

/-- Induced-subgraph inheritance for `G.adjMatrix ℝ + μ • 1`: positive semidefiniteness, membership
of the all-ones vector in the column space, rank monotonicity, and quadratic-form monotonicity
of the Drazin inverse. -/
theorem induce_posSemidef_and_mem_range {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (U : Set V) [Fintype U] :
    let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
    let H := G.induce U
    let MH : Matrix U U ℝ := H.adjMatrix ℝ + μ • 1
    MH.PosSemidef ∧
      allOnes U ∈ Set.range MH.mulVec ∧
      MH.rank ≤ M.rank ∧
      allOnes U ⬝ᵥ (drazinInverse MH *ᵥ allOnes U) ≤
        allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) := by
  intro M H MH
  have hMH_eq : MH = M.submatrix Subtype.val Subtype.val := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [MH, M, H]
    · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp [MH, M, H, huv, huv']
  have hMH_psd : MH.PosSemidef := by
    rw [hMH_eq]
    exact hM_psd.submatrix Subtype.val
  have hMH_rank : MH.rank ≤ M.rank := by
    rw [hMH_eq]
    exact Matrix.rank_submatrix_le M Subtype.val Subtype.val
  let q : ℝ := allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)
  let D : Matrix V V ℝ := q • M - Matrix.vecMulVec (allOnes V) (allOnes V)
  have hD_psd : D.PosSemidef := hM_psd.smul_sub_vecMulVec_of_mem_range h_mem
  let DU : Matrix U U ℝ := q • MH - Matrix.vecMulVec (allOnes U) (allOnes U)
  have hDU_eq : DU = D.submatrix Subtype.val Subtype.val := by
    ext u v
    simp [DU, D, hMH_eq]
  have hDU_psd : DU.PosSemidef := by
    rw [hDU_eq]
    exact hD_psd.submatrix Subtype.val
  have hMH_mem : allOnes U ∈ Set.range MH.mulVec := by
    rw [mem_range_mulVec_iff_orthogonal_ker hMH_psd.isHermitian]
    intro z hz
    have hq_nn : 0 ≤ z ⬝ᵥ (DU *ᵥ z) := by
      simpa [star_trivial] using hDU_psd.dotProduct_mulVec_nonneg z
    simp only [DU, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, op_smul_eq_smul, hz, dotProduct_zero, mul_zero, zero_sub,
      neg_nonneg] at hq_nn
    rw [dotProduct_comm z (allOnes U), ← sq] at hq_nn
    exact sq_eq_zero_iff.mp (le_antisymm hq_nn (sq_nonneg _))
  have hMH_le : allOnes U ⬝ᵥ (drazinInverse MH *ᵥ allOnes U) ≤ q := by
    let xU : U → ℝ := drazinInverse MH *ᵥ allOnes U
    have hxU : MH *ᵥ xU = allOnes U :=
      hMH_psd.isHermitian.mulVec_drazinInverse_mulVec_of_mem_range hMH_mem
    let s : ℝ := allOnes U ⬝ᵥ xU
    have hs_nn : 0 ≤ s := hMH_psd.dotProduct_drazinInverse_mulVec_nonneg (allOnes U)
    have hq_nn : 0 ≤ q := hM_psd.dotProduct_drazinInverse_mulVec_nonneg (allOnes V)
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · exact hs0.symm.trans_le hq_nn
    · have hquad : 0 ≤ xU ⬝ᵥ (DU *ᵥ xU) := by
        simpa [star_trivial] using hDU_psd.dotProduct_mulVec_nonneg xU
      simp only [DU, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, op_smul_eq_smul, hxU] at hquad
      have hs_eq : xU ⬝ᵥ allOnes U = s := dotProduct_comm xU (allOnes U)
      rw [hs_eq] at hquad
      nlinarith
  exact ⟨hMH_psd, hMH_mem, hMH_rank, hMH_le⟩

private noncomputable def closedNeighborhoodEquiv {V : Type*} (G : SimpleGraph V) (u : V) :
    closedNeighborhood G u ≃ openNeighborhood G u ⊕ Unit where
  toFun v := by
    classical
    exact if hvEq : v.1 = u then Sum.inr () else Sum.inl ⟨v.1, v.2.resolve_left hvEq⟩
  invFun := Sum.elim (fun v ↦ ⟨v.1, Or.inr v.2⟩) (fun _ ↦ ⟨u, Or.inl rfl⟩)
  left_inv v := by rcases v with ⟨v, hv⟩; by_cases hvEq : v = u <;> simp [hvEq]
  right_inv
    | Sum.inl ⟨v, hv⟩ => by simp [(G.ne_of_adj hv).symm]
    | Sum.inr () => by simp

private lemma closedNeighborhood_reindex_fromBlocks {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (u : V) :
    let e := closedNeighborhoodEquiv G u
    let H := G.induce (closedNeighborhood G u)
    let MH : Matrix (closedNeighborhood G u) (closedNeighborhood G u) ℝ := H.adjMatrix ℝ + μ • 1
    let Mu : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ :=
      (neighborhoodSubgraph G u).adjMatrix ℝ + μ • 1
    let B : Matrix (openNeighborhood G u) Unit ℝ :=
      Matrix.replicateCol Unit (allOnes (openNeighborhood G u))
    let D : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ μ)
    MH.reindex e e = Matrix.fromBlocks Mu B Bᵀ D := by
  intro e H MH Mu B D
  ext (i | i) (j | j)
  · change MH ⟨i.1, Or.inr i.2⟩ ⟨j.1, Or.inr j.2⟩ = Mu i j
    simp only [MH, H, Mu, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.induce_adj, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (⟨i.1, Or.inr i.2⟩ : closedNeighborhood G u) ≠ ⟨j.1, Or.inr j.2⟩ :=
        fun h ↦ hij (Subtype.ext (congrArg (Subtype.val : closedNeighborhood G u → V) h))
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij']
  · change MH ⟨i.1, Or.inr i.2⟩ ⟨u, Or.inl rfl⟩ = B i j
    have hne : (⟨i.1, Or.inr i.2⟩ : closedNeighborhood G u) ≠ ⟨u, Or.inl rfl⟩ :=
      fun h ↦ (G.ne_of_adj i.2).symm (congrArg Subtype.val h)
    have hadj : G.Adj i.1 u := i.2.symm
    simp [MH, H, B, Matrix.one_apply_ne hne, hadj]
  · change MH ⟨u, Or.inl rfl⟩ ⟨j.1, Or.inr j.2⟩ = Bᵀ i j
    have hne : (⟨u, Or.inl rfl⟩ : closedNeighborhood G u) ≠ ⟨j.1, Or.inr j.2⟩ :=
      fun h ↦ G.ne_of_adj j.2 (congrArg Subtype.val h)
    have hadj : G.Adj u j.1 := j.2
    simp [MH, H, B, Matrix.one_apply_ne hne, hadj]
  · change MH ⟨u, Or.inl rfl⟩ ⟨u, Or.inl rfl⟩ = D i j
    simp [MH, H, D]

private noncomputable def insertNonNeighborEquiv {V : Type*} (G : SimpleGraph V) (u : V) :
    ↥(insert u (nonNeighborSet G u)) ≃ nonNeighborSet G u ⊕ Unit where
  toFun v := by
    classical
    exact if hvEq : v.1 = u then Sum.inr () else
      Sum.inl ⟨v.1, by
        rcases v.2 with hmem | hnon
        · exact (hvEq hmem).elim
        · exact hnon⟩
  invFun := Sum.elim (fun v ↦ ⟨v.1, Or.inr v.2⟩) (fun _ ↦ ⟨u, Or.inl rfl⟩)
  left_inv v := by
    rcases v with ⟨v, hv⟩
    by_cases hvEq : v = u <;> simp [hvEq]
  right_inv := by
    rintro (⟨v, hv⟩ | ⟨⟩)
    · simp [hv.1]
    · simp

private lemma insertNonNeighbor_reindex_fromBlocks {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (u : V) :
    let e := insertNonNeighborEquiv G u
    let H₁ := G.induce (insert u (nonNeighborSet G u))
    let MH₁ : Matrix ↥(insert u (nonNeighborSet G u)) ↥(insert u (nonNeighborSet G u)) ℝ :=
      H₁.adjMatrix ℝ + μ • 1
    let Mnon : Matrix (nonNeighborSet G u) (nonNeighborSet G u) ℝ :=
      (nonNeighborSubgraph G u).adjMatrix ℝ + μ • 1
    let D : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ μ)
    MH₁.reindex e e = Matrix.fromBlocks Mnon 0 0 D := by
  intro e H₁ MH₁ Mnon D
  ext (i | i) (j | j)
  · change MH₁ ⟨i.1, Or.inr i.2⟩ ⟨j.1, Or.inr j.2⟩ = Mnon i j
    simp only [MH₁, H₁, Mnon, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.induce_adj, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (⟨i.1, Or.inr i.2⟩ : ↥(insert u (nonNeighborSet G u))) ≠ ⟨j.1, Or.inr j.2⟩ :=
        fun h ↦ hij (Subtype.ext (congrArg (Subtype.val : ↥(insert u (nonNeighborSet G u)) → V) h))
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij']
  · change MH₁ ⟨i.1, Or.inr i.2⟩ ⟨u, Or.inl rfl⟩ = 0
    have hne : (⟨i.1, Or.inr i.2⟩ : ↥(insert u (nonNeighborSet G u))) ≠ ⟨u, Or.inl rfl⟩ :=
      fun h ↦ i.2.1 (congrArg Subtype.val h)
    have hnadj : ¬ G.Adj i.1 u := fun h ↦ i.2.2 h.symm
    simp [MH₁, H₁, Matrix.one_apply_ne hne, hnadj]
  · change MH₁ ⟨u, Or.inl rfl⟩ ⟨j.1, Or.inr j.2⟩ = 0
    have hne : (⟨u, Or.inl rfl⟩ : ↥(insert u (nonNeighborSet G u))) ≠ ⟨j.1, Or.inr j.2⟩ :=
      fun h ↦ j.2.1.symm (congrArg Subtype.val h)
    have hnadj : ¬ G.Adj u j.1 := j.2.2
    simp [MH₁, H₁, Matrix.one_apply_ne hne, hnadj]
  · change MH₁ ⟨u, Or.inl rfl⟩ ⟨u, Or.inl rfl⟩ = D i j
    simp [MH₁, H₁, D]

private lemma neighborhood_quadForm_lt_mu {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 1 < μ)
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (u : V) :
    let Gu := neighborhoodSubgraph G u
    let Mu : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ := Gu.adjMatrix ℝ + μ • 1
    let H := G.induce (closedNeighborhood G u)
    let MH : Matrix (closedNeighborhood G u) (closedNeighborhood G u) ℝ := H.adjMatrix ℝ + μ • 1
    Mu.PosSemidef ∧
      allOnes (openNeighborhood G u) ∈ Set.range Mu.mulVec ∧
      allOnes (openNeighborhood G u) ⬝ᵥ (drazinInverse Mu *ᵥ allOnes (openNeighborhood G u)) < μ ∧
      MH.rank = Mu.rank + 1 ∧
      MH.rank ≤ (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank := by
  classical
  intro Gu Mu H MH
  let U : Set V := closedNeighborhood G u
  let U₁ : Set V := openNeighborhood G u
  obtain ⟨hMH_psd, hMH_mem, hMH_rank, _⟩ := induce_posSemidef_and_mem_range G hM_psd h_mem U
  obtain ⟨hMu_psd, hMu_mem, _, _⟩ := induce_posSemidef_and_mem_range G hM_psd h_mem U₁
  let e := closedNeighborhoodEquiv G u
  let MH' : Matrix (U₁ ⊕ Unit) (U₁ ⊕ Unit) ℝ := MH.reindex e e
  let B : Matrix U₁ Unit ℝ := Matrix.replicateCol Unit (allOnes U₁)
  let D : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ μ)
  have hMH'_eq : MH' = Matrix.fromBlocks Mu B Bᵀ D := closedNeighborhood_reindex_fromBlocks G μ u
  have hMH'_psd : MH'.PosSemidef := hMH_psd.submatrix e.symm
  let w : U₁ → ℝ := drazinInverse Mu *ᵥ allOnes U₁
  have hw : Mu *ᵥ w = allOnes U₁ :=
    hMu_psd.isHermitian.mulVec_drazinInverse_mulVec_of_mem_range hMu_mem
  let x : ℝ := allOnes U₁ ⬝ᵥ w
  have hx_le : x ≤ μ := by
    let z : U₁ ⊕ Unit → ℝ := Sum.elim (-w) (fun _ ↦ 1)
    have hz_nn : 0 ≤ z ⬝ᵥ (MH' *ᵥ z) := by
      simpa [star_trivial] using hMH'_psd.dotProduct_mulVec_nonneg z
    have hB1 : B *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = allOnes U₁ := by
      ext i; simp [B, Matrix.mulVec, dotProduct]
    have hBT_w : (Bᵀ *ᵥ (-w)) () = -x := by simp [B, x, Matrix.mulVec, dotProduct]
    have hMz : MH' *ᵥ z = Sum.elim (0 : U₁ → ℝ) (fun _ : Unit ↦ μ - x) := by
      rw [hMH'_eq, Matrix.fromBlocks_mulVec]
      ext (i | _)
      · simp [z, Matrix.mulVec_neg, hw, hB1]
      · simp [z, hBT_w, D, sub_eq_add_neg, add_comm]
    rw [hMz] at hz_nn
    have hdot : z ⬝ᵥ Sum.elim (0 : U₁ → ℝ) (fun _ : Unit ↦ μ - x) = μ - x := by
      simp [z, dotProduct, Fintype.sum_sum_type]
    rw [hdot] at hz_nn
    linarith
  have hBTB : Bᵀ * drazinInverse Mu * B = Matrix.diagonal (fun _ : Unit ↦ x) := by
    have hsymm : (drazinInverse Mu).IsSymm := hMu_psd.isHermitian.isHermitian_drazinInverse.isSymm
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq]
    calc ∑ k : U₁, (∑ i : U₁, B i () * drazinInverse Mu i k) * B k ()
        = ∑ k : U₁, (∑ i : U₁, drazinInverse Mu k i * allOnes U₁ i) * allOnes U₁ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsymm.apply k i]; simp [B, mul_comm]
      _ = allOnes U₁ ⬝ᵥ w := by rw [dotProduct_comm]; rfl
  have hx_ne : x ≠ μ := by
    intro hx_eq
    have hS0 : D - Bᵀ * drazinInverse Mu * B = 0 := by ext ⟨⟩ ⟨⟩; simp [D, hBTB, hx_eq]
    let N : Matrix (U₁ ⊕ Unit) (U₁ ⊕ Unit) ℝ := Matrix.fromBlocks (drazinInverse Mu) 0 0 0
    have hpsd' : (Matrix.fromBlocks Mu B Bᵀ D).PosSemidef := hMH'_eq ▸ hMH'_psd
    have hMH'_abs1 : Bᵀ * drazinInverse Mu * Mu = Bᵀ := by
      simpa using hpsd'.conjTranspose_mul_eq_of_mul_eq
        hMu_psd.isHermitian.isGroupInvertible.mul_drazinInverse_mul
    have hMH'_abs2 : Mu * drazinInverse Mu * B = B := by
      simpa using hpsd'.mul_eq_of_mul_eq hMu_psd.isHermitian.isHermitian_drazinInverse
        hMu_psd.isHermitian.isGroupInvertible.mul_drazinInverse_mul
    have hD_eq : Bᵀ * drazinInverse Mu * B = D := (sub_eq_zero.mp hS0).symm
    have hMu_inner : Mu * drazinInverse Mu * Mu = Mu :=
      hMu_psd.isHermitian.isGroupInvertible.mul_drazinInverse_mul
    have hN_inner : IsInnerInverse MH' N := by
      rw [isInnerInverse_iff, hMH'_eq]
      simp only [N, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rw [hMu_inner, hMH'_abs2, hMH'_abs1, hD_eq]
    have hN_sol : MH' *ᵥ (N *ᵥ allOnes (U₁ ⊕ Unit)) = allOnes (U₁ ⊕ Unit) :=
      hN_inner.exists_mulVec_eq_iff.mp (allOnes_mem_range_reindex e hMH_mem)
    have hsol_inr := congrFun hN_sol (Sum.inr ())
    have hN_allOnes : N *ᵥ allOnes (U₁ ⊕ Unit) = Sum.elim w 0 := by
      have hcomp : allOnes (U₁ ⊕ Unit) ∘ Sum.inl = allOnes U₁ := rfl
      ext (i | _)
      · simp [N, Matrix.fromBlocks_mulVec, hcomp, w]
      · simp [N, Matrix.fromBlocks_mulVec]
    rw [hN_allOnes, hMH'_eq, Matrix.fromBlocks_mulVec] at hsol_inr
    have hx_one : x = 1 := by simpa [B, x, Matrix.mulVec, dotProduct] using hsol_inr
    linarith
  have hx_lt : x < μ := lt_of_le_of_ne hx_le hx_ne
  have hS_rank : (D - Bᵀ * drazinInverse Mu * B).rank = 1 := by
    rw [hBTB]
    have hdiag : D - Matrix.diagonal (fun _ : Unit ↦ x) =
        Matrix.diagonal (fun _ : Unit ↦ μ - x) := by ext ⟨⟩ ⟨⟩; simp [D]
    rw [hdiag, Matrix.rank_diagonal]
    simp [(sub_pos.mpr hx_lt).ne']
  have hMH_rank_eq : MH.rank = Mu.rank + 1 := by
    have hGutt : MH'.rank = Mu.rank + (D - Bᵀ * drazinInverse Mu * B).rank := by
      have hMH'_eq' : (Matrix.fromBlocks Mu B Bᵀ D).PosSemidef := hMH'_eq ▸ hMH'_psd
      rw [hMH'_eq]
      exact hMH'_eq'.rank_fromBlocks_eq_add_schurComplement₁₁
        hMu_psd.isHermitian.isHermitian_drazinInverse
        hMu_psd.isHermitian.isGroupInvertible.mul_drazinInverse_mul
    have hre : MH'.rank = MH.rank := Matrix.rank_submatrix MH e.symm e.symm
    rw [← hre, hGutt, hS_rank]
  exact ⟨hMu_psd, hMu_mem, hx_lt, hMH_rank_eq, hMH_rank⟩

/-- For any finite simple graph `G` with `1 < μ`, `(G.adjMatrix ℝ + μ • 1).PosSemidef`, and
`allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • 1).mulVec`, passing to the open-neighborhood subgraph
`neighborhoodSubgraph G u` strictly decreases the matrix rank. -/
theorem rank_neighborhoodSubgraph_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 1 < μ)
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (u : V) :
    ((neighborhoodSubgraph G u).adjMatrix ℝ + μ •
      (1 : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ)).rank ≤
      (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank - 1 := by
  obtain ⟨_, _, _, hMH_rank_eq, hMH_rank⟩ :=
    neighborhood_quadForm_lt_mu G hμ hM_psd h_mem u
  omega

/-- For any finite simple graph `G` and `μ ≠ 0`, passing to the non-neighborhood subgraph
`nonNeighborSubgraph G u` strictly decreases the rank of `G.adjMatrix ℝ + μ • 1`. -/
theorem rank_nonNeighborSubgraph_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : μ ≠ 0) (u : V) :
    ((nonNeighborSubgraph G u).adjMatrix ℝ + μ •
      (1 : Matrix (nonNeighborSet G u) (nonNeighborSet G u) ℝ)).rank ≤
      (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank - 1 := by
  classical
  let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
  let U₁ : Set V := insert u (nonNeighborSet G u)
  let H₁ := G.induce U₁
  let MH₁ : Matrix U₁ U₁ ℝ := H₁.adjMatrix ℝ + μ • 1
  have hMH₁_eq : MH₁ = M.submatrix Subtype.val Subtype.val := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [MH₁, M, H₁]
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [MH₁, M, H₁, hij, hij']
  have hMH₁_rank : MH₁.rank ≤ M.rank := by
    rw [hMH₁_eq]; exact Matrix.rank_submatrix_le M Subtype.val Subtype.val
  let e := insertNonNeighborEquiv G u
  let Mnon : Matrix (nonNeighborSet G u) (nonNeighborSet G u) ℝ :=
    (nonNeighborSubgraph G u).adjMatrix ℝ + μ • 1
  let D : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ μ)
  have hMH₁_re : MH₁.reindex e e = Matrix.fromBlocks Mnon 0 0 D :=
    insertNonNeighbor_reindex_fromBlocks G μ u
  have hD_rank : D.rank = 1 := by rw [Matrix.rank_diagonal]; simp [hμ]
  have hrk : MH₁.rank = Mnon.rank + 1 := by
    have hre : (MH₁.reindex e e).rank = MH₁.rank := Matrix.rank_submatrix MH₁ e.symm e.symm
    rw [← hre, hMH₁_re, Matrix.rank_fromBlocks_zero, hD_rank]
  change Mnon.rank ≤ M.rank - 1
  omega

/-- General open-neighborhood quadratic-form inequality for `drazinInverse`: under `1 < μ`,
`M.PosSemidef`, `allOnes V ∈ Set.range M.mulVec`, and
`allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) ≤ p`, the open-neighborhood quadratic form `x`
satisfies `(μ + p - 2) * x ≤ p * μ - 1`. -/
theorem mul_dotProduct_drazinInverse_neighborhoodSubgraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ p : ℝ} (hμ : 1 < μ)
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (h_le : allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) ≤ p)
    (u : V) :
    let Mu : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ :=
      (neighborhoodSubgraph G u).adjMatrix ℝ + μ • 1
    let x := allOnes (openNeighborhood G u) ⬝ᵥ (drazinInverse Mu *ᵥ allOnes (openNeighborhood G u))
    (μ + p - 2) * x ≤ p * μ - 1 := by
  classical
  intro Mu x
  obtain ⟨hMu_psd, hMu_mem, hx_lt, _, _⟩ := neighborhood_quadForm_lt_mu G hμ hM_psd h_mem u
  let U : Set V := closedNeighborhood G u
  let U₁ : Set V := openNeighborhood G u
  let H := G.induce U
  let MH : Matrix U U ℝ := H.adjMatrix ℝ + μ • 1
  obtain ⟨hMH_psd, _, _, hMH_le⟩ := induce_posSemidef_and_mem_range G hM_psd h_mem U
  let e := closedNeighborhoodEquiv G u
  let MH' : Matrix (U₁ ⊕ Unit) (U₁ ⊕ Unit) ℝ := MH.reindex e e
  let B : Matrix U₁ Unit ℝ := Matrix.replicateCol Unit (allOnes U₁)
  let D : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ μ)
  have hMH'_eq : MH' = Matrix.fromBlocks Mu B Bᵀ D := closedNeighborhood_reindex_fromBlocks G μ u
  have hMH'_psd : MH'.PosSemidef := hMH_psd.submatrix e.symm
  let w : U₁ → ℝ := drazinInverse Mu *ᵥ allOnes U₁
  have hw : Mu *ᵥ w = allOnes U₁ :=
    hMu_psd.isHermitian.mulVec_drazinInverse_mulVec_of_mem_range hMu_mem
  have hmx_pos : 0 < μ - x := sub_pos.mpr hx_lt
  have hmx_ne : μ - x ≠ 0 := hmx_pos.ne'
  let c₁ : ℝ := (μ - 1) / (μ - x)
  let c₂ : ℝ := (1 - x) / (μ - x)
  let y : U₁ ⊕ Unit → ℝ := Sum.elim (c₁ • w) (fun _ ↦ c₂)
  have hy_eq : MH' *ᵥ y = allOnes (U₁ ⊕ Unit) := by
    rw [hMH'_eq, Matrix.fromBlocks_mulVec]
    have hB_c2 : B *ᵥ (fun _ : Unit ↦ c₂) = c₂ • allOnes U₁ := by
      ext i; simp [B, Matrix.mulVec, dotProduct]
    have hBT_w : (Bᵀ *ᵥ (c₁ • w)) () = c₁ * x := by
      have h1 : Bᵀ *ᵥ w = fun _ ↦ x := by
        ext ⟨⟩; change allOnes U₁ ⬝ᵥ w = x; rfl
      rw [Matrix.mulVec_smul, h1]; rfl
    ext (i | _)
    · change (Mu *ᵥ (c₁ • w) + B *ᵥ (fun _ : Unit ↦ c₂)) i = 1
      rw [Matrix.mulVec_smul, hw, hB_c2]
      change c₁ * 1 + c₂ * 1 = 1
      dsimp only [c₁, c₂]; field_simp; ring
    · change (Bᵀ *ᵥ (c₁ • w) + D *ᵥ (fun _ : Unit ↦ c₂)) () = 1
      simp only [Pi.add_apply, D, Matrix.mulVec_diagonal]
      rw [hBT_w]
      dsimp only [c₁, c₂]; field_simp; ring
  have hquad_MH' : allOnes (U₁ ⊕ Unit) ⬝ᵥ (drazinInverse MH' *ᵥ allOnes (U₁ ⊕ Unit)) =
      y ⬝ᵥ (MH' *ᵥ y) :=
    hMH'_psd.dotProduct_drazinInverse_mulVec_of_mulVec_eq hy_eq.symm
  have hMH_re : allOnes (U₁ ⊕ Unit) ⬝ᵥ (drazinInverse MH' *ᵥ allOnes (U₁ ⊕ Unit)) =
      allOnes U ⬝ᵥ (drazinInverse MH *ᵥ allOnes U) :=
    dotProduct_drazinInverse_reindex_allOnes e MH
  have hy_dot : y ⬝ᵥ allOnes (U₁ ⊕ Unit) = ((μ - 1) * x + (1 - x)) / (μ - x) := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hsum1 : (∑ i : U₁, y (Sum.inl i) * allOnes (U₁ ⊕ Unit) (Sum.inl i)) = c₁ * x := by
      have hx' : x = w ⬝ᵥ allOnes U₁ := dotProduct_comm (allOnes U₁) w
      calc ∑ i : U₁, (c₁ • w) i * 1 = c₁ * ∑ i : U₁, w i * 1 := by simp [Finset.mul_sum]
        _ = c₁ * x := by simpa [dotProduct] using congrArg (c₁ * ·) hx'.symm
    have hsum2 : (∑ i : Unit, y (Sum.inr i) * allOnes (U₁ ⊕ Unit) (Sum.inr i)) = c₂ := by simp [y]
    rw [hsum1, hsum2]; dsimp only [c₁, c₂]; field_simp
  rw [hy_eq, hy_dot, hMH_re] at hquad_MH'
  have hle_p : ((μ - 1) * x + (1 - x)) / (μ - x) ≤ p :=
    hquad_MH'.symm.trans_le (hMH_le.trans h_le)
  have hmul : (μ - 1) * x + (1 - x) ≤ p * (μ - x) := (div_le_iff₀ hmx_pos).mp hle_p
  linarith

/-- General non-neighborhood quadratic-form inequality for `drazinInverse`: under `0 < μ`,
`M.PosSemidef`, `allOnes V ∈ Set.range M.mulVec`, and
`allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) ≤ p`, the non-neighborhood quadratic form is at most
`p - μ⁻¹`. -/
theorem dotProduct_drazinInverse_nonNeighborSubgraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ p : ℝ} (hμ : 0 < μ)
    (hM_psd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (h_mem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (h_le : allOnes V ⬝ᵥ (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) ≤ p)
    (u : V) :
    let Mnon : Matrix (nonNeighborSet G u) (nonNeighborSet G u) ℝ :=
      (nonNeighborSubgraph G u).adjMatrix ℝ + μ • 1
    allOnes (nonNeighborSet G u) ⬝ᵥ (drazinInverse Mnon *ᵥ allOnes (nonNeighborSet G u)) ≤
      p - μ⁻¹ := by
  classical
  intro Mnon
  let U₁ : Set V := insert u (nonNeighborSet G u)
  let U₂ : Set V := nonNeighborSet G u
  let H₁ := G.induce U₁
  let MH₁ : Matrix U₁ U₁ ℝ := H₁.adjMatrix ℝ + μ • 1
  obtain ⟨hMH₁_psd, _, _, hMH₁_le⟩ := induce_posSemidef_and_mem_range G hM_psd h_mem U₁
  obtain ⟨hMnon_psd, hMnon_mem, _, _⟩ := induce_posSemidef_and_mem_range G hM_psd h_mem U₂
  let e := insertNonNeighborEquiv G u
  let MH₁' : Matrix (U₂ ⊕ Unit) (U₂ ⊕ Unit) ℝ := MH₁.reindex e e
  let D : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ μ)
  have hMH₁'_eq : MH₁' = Matrix.fromBlocks Mnon 0 0 D := insertNonNeighbor_reindex_fromBlocks G μ u
  have hMH₁'_psd : MH₁'.PosSemidef := hMH₁_psd.submatrix e.symm
  let w : U₂ → ℝ := drazinInverse Mnon *ᵥ allOnes U₂
  have hw : Mnon *ᵥ w = allOnes U₂ :=
    hMnon_psd.isHermitian.mulVec_drazinInverse_mulVec_of_mem_range hMnon_mem
  let y : U₂ ⊕ Unit → ℝ := Sum.elim w (fun _ ↦ μ⁻¹)
  have hy_eq : MH₁' *ᵥ y = allOnes (U₂ ⊕ Unit) := by
    rw [hMH₁'_eq, Matrix.fromBlocks_mulVec]
    ext (i | _)
    · simp [y, hw]
    · simp [y, D, hμ.ne']
  have hquad_MH₁' : allOnes (U₂ ⊕ Unit) ⬝ᵥ (drazinInverse MH₁' *ᵥ allOnes (U₂ ⊕ Unit)) =
      y ⬝ᵥ (MH₁' *ᵥ y) :=
    hMH₁'_psd.dotProduct_drazinInverse_mulVec_of_mulVec_eq hy_eq.symm
  have hMH₁_re : allOnes (U₂ ⊕ Unit) ⬝ᵥ (drazinInverse MH₁' *ᵥ allOnes (U₂ ⊕ Unit)) =
      allOnes U₁ ⬝ᵥ (drazinInverse MH₁ *ᵥ allOnes U₁) :=
    dotProduct_drazinInverse_reindex_allOnes e MH₁
  have hy_dot : y ⬝ᵥ allOnes (U₂ ⊕ Unit) = allOnes U₂ ⬝ᵥ w + μ⁻¹ := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hsum1 : (∑ i : U₂, y (Sum.inl i) * allOnes (U₂ ⊕ Unit) (Sum.inl i)) = allOnes U₂ ⬝ᵥ w := by
      simp [y, dotProduct]
    have hsum2 : (∑ i : Unit, y (Sum.inr i) * allOnes (U₂ ⊕ Unit) (Sum.inr i)) = μ⁻¹ := by simp [y]
    rw [hsum1, hsum2]
  rw [hy_eq, hy_dot, hMH₁_re] at hquad_MH₁'
  have hle_p : allOnes U₂ ⬝ᵥ w + μ⁻¹ ≤ p := hquad_MH₁'.symm.trans_le (hMH₁_le.trans h_le)
  linarith

/-- Bounds on the quadratic form and rank of the shifted adjacency matrix for the open
neighborhood subgraph `G_u` and the non-neighborhood subgraph `G - N_G[u]` of the associated
`α`-graph of a spherical `{α, β}`-code with `β < α < 1` and `β < 0`. -/
theorem theorem_3_5 {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β μ : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hμ : μ = (1 - β) / (α - β)) (hS : IsSphericalCode S α β) (u : S) :
    let G := alphaGraph S α
    let Gu := neighborhoodSubgraph G u
    let Gnon := nonNeighborSubgraph G u
    let M : Matrix S S ℝ := G.adjMatrix ℝ + μ • 1
    let Mu : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ := Gu.adjMatrix ℝ + μ • 1
    let Mnon : Matrix (nonNeighborSet G u) (nonNeighborSet G u) ℝ := Gnon.adjMatrix ℝ + μ • 1
    allOnes (openNeighborhood G u) ⬝ᵥ (drazinInverse Mu *ᵥ allOnes (openNeighborhood G u)) ≤
        (α - β) / (α ^ 2 - β) ∧
      Mu.rank ≤ M.rank - 1 ∧
      allOnes (nonNeighborSet G u) ⬝ᵥ (drazinInverse Mnon *ᵥ allOnes (nonNeighborSet G u)) ≤
        (α - β) / (-β * (1 - β)) ∧
      Mnon.rank ≤ M.rank - 1 := by
  intro G Gu Gnon M Mu Mnon
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have hdiff_ne : α - β ≠ 0 := hdiff_pos.ne'
  have hβ0 : β ≠ 0 := hβ_neg.ne
  have h1_lt_μ : 1 < μ := by rw [hμ, one_lt_div hdiff_pos]; linarith
  obtain ⟨hM_psd, h_mem, h_le, _⟩ :=
    alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg hμ hS
  have hbound1_aux :=
    mul_dotProduct_drazinInverse_neighborhoodSubgraph_le G h1_lt_μ hM_psd h_mem h_le u
  have hnum_pos : 0 < α ^ 2 - β := add_pos_of_nonneg_of_pos (sq_nonneg α) (neg_pos.mpr hβ_neg)
  have hdenom_eq : μ + (α - β) / (-β) - 2 = (α ^ 2 - β) / ((-β) * (α - β)) := by
    rw [hμ]; field_simp; ring
  have hdenom_pos : 0 < μ + (α - β) / (-β) - 2 := by
    rw [hdenom_eq]; exact div_pos hnum_pos (mul_pos (neg_pos.mpr hβ_neg) hdiff_pos)
  have hrhs_eq : (α - β) / (-β) * μ - 1 = 1 / (-β) := by rw [hμ]; field_simp; ring
  have hbound1 :
      allOnes (openNeighborhood G u) ⬝ᵥ (drazinInverse Mu *ᵥ allOnes (openNeighborhood G u)) ≤
        (α - β) / (α ^ 2 - β) := by
    have hdiv := (le_div_iff₀' hdenom_pos).mpr hbound1_aux
    rw [hdenom_eq, hrhs_eq] at hdiv
    refine hdiv.trans_eq ?_
    have hden_ne : α ^ 2 - β ≠ 0 := hnum_pos.ne'
    field_simp
  have hrank1 : Mu.rank ≤ M.rank - 1 :=
    rank_neighborhoodSubgraph_le_sub_one G h1_lt_μ hM_psd h_mem u
  have hbound2_aux :=
    dotProduct_drazinInverse_nonNeighborSubgraph_le
      G (zero_lt_one.trans h1_lt_μ) hM_psd h_mem h_le u
  have hbound2 :
      allOnes (nonNeighborSet G u) ⬝ᵥ (drazinInverse Mnon *ᵥ allOnes (nonNeighborSet G u)) ≤
        (α - β) / (-β * (1 - β)) := by
    refine hbound2_aux.trans_eq ?_
    rw [hμ]
    have h1β_ne : 1 - β ≠ 0 := by linarith
    field_simp; ring
  have hrank2 : Mnon.rank ≤ M.rank - 1 :=
    rank_nonNeighborSubgraph_le_sub_one G (zero_lt_one.trans h1_lt_μ).ne' u
  exact ⟨hbound1, hrank1, hbound2, hrank2⟩

end InducedSubgraphsAndTheorem35

end Papers.arxiv_2402_11787
