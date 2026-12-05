module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyoung Choi, Jiawang Nie, Xindong Tang,
   Suhan Zhong, "Generalized Nash equilibrium problems with quasi-linear constraints",
   arXiv:2405.03926, https://arxiv.org/abs/2405.03926. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2405_03926.Defs
import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Partial Lagrange Multiplier Expressions and KKT Set Decomposition

This module formalizes Section 3 ("Partial Lagrange Multiplier Expressions") of `arXiv:2405.03926`
for generalized Nash equilibrium problems with polynomial objectives and quasi-linear constraints,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03926.QuasiLinearGNEP.playerRank`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.subMatA`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.subRhsB`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.subConstraintSlack`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.playerLabelSet`: own-strategy constraint ranks `r_i`,
  row submatrices `A_{i, J_i}`, restricted right-hand sides `b_{i, J_i}(x_{-i})`, restricted slacks,
  and full-row-rank label sets `𝒫_i`.
- `Papers.arxiv_2405_03926.exists_mem_playerLabelSet_superset_of_linearIndependent`,
  `Papers.arxiv_2405_03926.playerLabelSet_nonempty`,
  `Papers.arxiv_2405_03926.isUnit_subMatA_mul_transpose`: row-basis extension into `𝒫_i`,
  nonemptiness of `𝒫_i`, and invertibility of `A_{i, J_i} A_{i, J_i}ᵀ` for `J_i ∈ 𝒫_i`.
- `Papers.arxiv_2405_03926.QuasiLinearGNEP.IsBasicFeasibleMultiplier`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.pLME`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.pLMEPoly`,
  `Papers.arxiv_2405_03926.subMatA_transpose_mulVec_pLME_of_rank_eq`,
  `Papers.arxiv_2405_03926.pLME_eq_inv_transpose_mulVec_of_rank_eq`: basic feasible multipliers,
  partial Lagrange multiplier expressions `λ_{i, J_i}(x)`, polynomial lifts, and the `r_i = n_i`
  inverse-transpose simplification.
- `Papers.arxiv_2405_03926.QuasiLinearGNEP.IsPlayerPLMEKKTAt`,
  `Papers.arxiv_2405_03926.isPlayerKKT_iff_exists_isPlayerPLMEKKTAt`: single-player KKT
  equivalence via conic Carathéodory reduction.
- `Papers.arxiv_2405_03926.LabelTuple`, `Papers.arxiv_2405_03926.QuasiLinearGNEP.labelSet`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.kktSlice`,
  `Papers.arxiv_2405_03926.kktSet_eq_biUnion_kktSlice`,
  `Papers.arxiv_2405_03926.kktSlice_eq_of_forall_playerRank_eq`,
  `Papers.arxiv_2405_03926.kktSet_eq_biUnion_of_forall_playerRank_eq`: product label set `𝒫`,
  branch slices `𝒦_J`, decomposition `𝒦 = ⋃_{J ∈ 𝒫} 𝒦_J`, and the full-column-rank reduction.

## Source correspondence

- `main.tex`, Section 3 (`rank:ri`, `eq:df=Almd`, `eq:Pmr`,
  `eq:kktbs`, `eq:pLME`, `pLME:ri=ni`, `ex:pLME:iri`, `eq:kidcp`, `thm:Kidecomp`, `eq:setP`,
  `eq:KJ`, `thm:k=ukj`, `eq:Kdcp`, `prop:KJ`, `K:ri=ni`, lines 602-967).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_03926

open Matrix Topology

/-! ### Ranks, full-row-rank LMEs, row submatrices, and player label sets -/

private lemma isUnit_of_rank_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (h : M.rank = Fintype.card α) :
    IsUnit M :=
  M.mulVec_surjective_iff_isUnit.mp (M.mulVec_surjective_iff_rank_eq_card.mpr h)

/-- Rank `r_i := rank(A_i)` of player `i`'s own-strategy constraint matrix `A_i`. -/
noncomputable def QuasiLinearGNEP.playerRank {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) : ℕ :=
  (G.matA i).rank

theorem playerRank_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) (i : Fin N) :
    G.playerRank i = (G.matA i).rank := by
  rfl

/-- Player `i`'s constraint matrix rank satisfies `r_i ≤ min(m_i, n_i)`. -/
theorem playerRank_le_min {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) (i : Fin N) :
    G.playerRank i ≤ min (m i) (n i) := by
  rw [playerRank_def]
  exact le_min (G.matA i).rank_le_height (G.matA i).rank_le_width

theorem playerRank_le_m {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) (i : Fin N) :
    G.playerRank i ≤ m i :=
  (playerRank_le_min G i).trans (Nat.min_le_left _ _)

theorem playerRank_le_n {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) (i : Fin N) :
    G.playerRank i ≤ n i :=
  (playerRank_le_min G i).trans (Nat.min_le_right _ _)

/-- When `rank(A_i) = m_i`, the Gram matrix `A_i A_iᵀ` is invertible. -/
theorem isUnit_matA_mul_transpose_of_rank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} (hrank : (G.matA i).rank = m i) :
    IsUnit (G.matA i * (G.matA i)ᵀ) := by
  refine isUnit_of_rank_eq_card ?_
  rw [Matrix.rank_self_mul_transpose, hrank, Fintype.card_fin]

/-- Full-row-rank Lagrange multiplier uniqueness: when `rank(A_i) = m_i`, any multiplier vector `μ`
solving `A_iᵀ μ = ∇_{x_i} f_i(x)` is uniquely given by `(A_i A_iᵀ)⁻¹ A_i ∇_{x_i} f_i(x)`. -/
theorem eq_inv_matA_mul_transpose_mulVec_of_rank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n} {μ : Fin (m i) → ℝ}
    (hrank : (G.matA i).rank = m i) (hμ : (G.matA i)ᵀ *ᵥ μ = G.partialGrad i x) :
    μ = (G.matA i * (G.matA i)ᵀ)⁻¹ *ᵥ (G.matA i *ᵥ G.partialGrad i x) := by
  have hdet : IsUnit (G.matA i * (G.matA i)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matA_mul_transpose_of_rank_eq hrank)
  rw [← hμ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Row submatrix `A_{i, J_i} ∈ ℝ^{J_i × n_i}` of `A_i` indexed by a constraint label subset
`J_i ⊆ [m_i]`. -/
def QuasiLinearGNEP.subMatA {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) : Matrix Ji (Fin (n i)) ℝ :=
  (G.matA i).submatrix Subtype.val id

theorem subMatA_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) :
    G.subMatA i Ji = (G.matA i).submatrix Subtype.val id := by
  rfl

@[simp]
theorem subMatA_apply {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (k : Ji) (j : Fin (n i)) :
    G.subMatA i Ji k j = G.matA i k.1 j := by
  rfl

/-- Restricted right-hand side vector `b_{i, J_i}(x_{-i})` indexed by `J_i`. -/
def QuasiLinearGNEP.subRhsB {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) : Ji → ℝ :=
  fun k ↦ G.evalRhsB i x k.1

theorem subRhsB_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) :
    G.subRhsB i Ji x = fun k ↦ G.evalRhsB i x k.1 := by
  rfl

@[simp]
theorem subRhsB_apply {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) (k : Ji) :
    G.subRhsB i Ji x k = G.evalRhsB i x k.1 := by
  rfl

/-- Restricted constraint slack vector `A_{i, J_i} x_i - b_{i, J_i}(x_{-i})` indexed by `J_i`. -/
def QuasiLinearGNEP.subConstraintSlack {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) : Ji → ℝ :=
  G.subMatA i Ji *ᵥ x i - G.subRhsB i Ji x

theorem subConstraintSlack_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) :
    G.subConstraintSlack i Ji x = G.subMatA i Ji *ᵥ x i - G.subRhsB i Ji x := by
  rfl

@[simp]
theorem subConstraintSlack_apply {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) (k : Ji) :
    G.subConstraintSlack i Ji x k = G.constraintSlack i x k.1 := by
  simp [subConstraintSlack_def, constraintSlack_apply, mulVec, dotProduct]

theorem subConstraintSlack_nonneg_of_mem_playerFeasibleSet {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    (hx : x i ∈ G.playerFeasibleSet i x) (Ji : Finset (Fin (m i))) :
    0 ≤ G.subConstraintSlack i Ji x := by
  intro k
  rw [Pi.zero_apply, subConstraintSlack_apply]
  exact self_mem_playerFeasibleSet_iff.mp hx k.1

/-- Collection `𝒫_i = {J_i ⊆ [m_i] : |J_i| = r_i ∧ rank(A_{i, J_i}) = r_i}` of full-row-rank
constraint label sets of size `r_i` for player `i`. -/
noncomputable def QuasiLinearGNEP.playerLabelSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) : Finset (Finset (Fin (m i))) :=
  Finset.univ.filter fun Ji ↦ Ji.card = G.playerRank i ∧ (G.subMatA i Ji).rank = G.playerRank i

theorem playerLabelSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) (i : Fin N) :
    G.playerLabelSet i =
      Finset.univ.filter fun Ji ↦
        Ji.card = G.playerRank i ∧ (G.subMatA i Ji).rank = G.playerRank i := by
  rfl

@[simp]
theorem mem_playerLabelSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {Ji : Finset (Fin (m i))} :
    Ji ∈ G.playerLabelSet i ↔
      Ji.card = G.playerRank i ∧ (G.subMatA i Ji).rank = G.playerRank i := by
  simp [playerLabelSet_def]

/-- Every linearly independent subset `I₀` of rows of `A_i` extends to a maximal linearly
independent row label set `J_i ∈ 𝒫_i`. -/
theorem exists_mem_playerLabelSet_superset_of_linearIndependent {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) {I₀ : Finset (Fin (m i))}
    (hli : LinearIndependent ℝ (fun k : I₀ ↦ G.matA i k.1)) :
    ∃ Ji ∈ G.playerLabelSet i, I₀ ⊆ Ji := by
  have hli_on : LinearIndepOn ℝ (G.matA i) (I₀ : Set (Fin (m i))) := hli
  obtain ⟨b, -, hb_sup, hb_span, hb_li⟩ :=
    exists_linearIndepOn_extension hli_on (Set.subset_univ (I₀ : Set (Fin (m i))))
  classical
  let Ji : Finset (Fin (m i)) := b.toFinset
  have hcoe : (Ji : Set (Fin (m i))) = b := Set.coe_toFinset b
  have hsub : I₀ ⊆ Ji := by
    rw [← Finset.coe_subset, hcoe]
    exact hb_sup
  have hrow_li : LinearIndependent ℝ (G.subMatA i Ji).row := by
    have hli' : LinearIndepOn ℝ (G.matA i) (Ji : Set (Fin (m i))) := by
      rwa [hcoe]
    exact hli'
  have hrange_sub : Set.range (G.subMatA i Ji).row = (G.matA i) '' b := by
    rw [← hcoe]
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.1, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  have hspan_eq :
      Submodule.span ℝ (Set.range (G.subMatA i Ji).row) =
        Submodule.span ℝ (Set.range (G.matA i).row) := by
    rw [hrange_sub]
    apply le_antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
    · refine Submodule.span_le.mpr ?_
      have huniv : Set.range (G.matA i).row = (G.matA i) '' Set.univ := by
        change Set.range (G.matA i) = (G.matA i) '' Set.univ
        exact Set.image_univ.symm
      rw [huniv]
      exact hb_span
  have hrank_eq : (G.subMatA i Ji).rank = G.playerRank i := by
    rw [playerRank_def, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hspan_eq]
  have hcard_eq : Ji.card = G.playerRank i := by
    rw [← hrank_eq, hrow_li.rank_matrix, Fintype.card_coe]
  exact ⟨Ji, mem_playerLabelSet_iff.mpr ⟨hcard_eq, hrank_eq⟩, hsub⟩

/-- Player `i`'s label set `𝒫_i` is always nonempty. -/
theorem playerLabelSet_nonempty {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) :
    (G.playerLabelSet i).Nonempty := by
  have hli : LinearIndependent ℝ (fun k : (∅ : Finset (Fin (m i))) ↦ G.matA i k.1) :=
    linearIndependent_empty_type
  obtain ⟨Ji, hJi, -⟩ := exists_mem_playerLabelSet_superset_of_linearIndependent G i hli
  exact ⟨Ji, hJi⟩

/-- The number of label sets in `𝒫_i` is at most `Nat.choose (m i) (G.playerRank i)`. -/
theorem card_playerLabelSet_le_choose {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) :
    (G.playerLabelSet i).card ≤ (m i).choose (G.playerRank i) := by
  have hsub : G.playerLabelSet i ⊆
      (Finset.univ : Finset (Fin (m i))).powersetCard (G.playerRank i) := by
    intro Ji hJi
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ Ji, (mem_playerLabelSet_iff.mp hJi).1⟩
  calc
    (G.playerLabelSet i).card
        ≤ ((Finset.univ : Finset (Fin (m i))).powersetCard (G.playerRank i)).card :=
          Finset.card_le_card hsub
    _ = (m i).choose (G.playerRank i) := by
          rw [Finset.card_powersetCard, Finset.card_fin]

/-- **Totalized-inverse guard:** for every `J_i ∈ 𝒫_i`, the `r_i × r_i` Gram matrix
`A_{i, J_i} A_{i, J_i}ᵀ` is invertible (`IsUnit`). -/
theorem isUnit_subMatA_mul_transpose {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {Ji : Finset (Fin (m i))} (hJi : Ji ∈ G.playerLabelSet i) :
    IsUnit (G.subMatA i Ji * (G.subMatA i Ji)ᵀ) := by
  rcases mem_playerLabelSet_iff.mp hJi with ⟨hcard, hrank⟩
  refine isUnit_of_rank_eq_card ?_
  rw [Matrix.rank_self_mul_transpose, hrank, ← hcard, Fintype.card_coe]

theorem isUnit_det_subMatA_mul_transpose {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {Ji : Finset (Fin (m i))} (hJi : Ji ∈ G.playerLabelSet i) :
    IsUnit (G.subMatA i Ji * (G.subMatA i Ji)ᵀ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_subMatA_mul_transpose hJi)

theorem inv_mul_subMatA_mul_transpose {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {Ji : Finset (Fin (m i))} (hJi : Ji ∈ G.playerLabelSet i) :
    (G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ * (G.subMatA i Ji * (G.subMatA i Ji)ᵀ) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_subMatA_mul_transpose hJi)

theorem mul_inv_subMatA_mul_transpose {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {Ji : Finset (Fin (m i))} (hJi : Ji ∈ G.playerLabelSet i) :
    (G.subMatA i Ji * (G.subMatA i Ji)ᵀ) * (G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_subMatA_mul_transpose hJi)

/-! ### Basic feasible multipliers and partial Lagrange multiplier expressions (pLMEs) -/

/-- A vector `λ_i ∈ ℝ^{m_i}` is a basic feasible solution of `∇_{x_i} f_i(x) = A_iᵀ λ_i, λ_i ≥ 0`
with respect to `J_i` if `λ_i ≥ 0`, `λ_{i, j} = 0` for all `j ∉ J_i`, and
`∇_{x_i} f_i(x) = A_{i, J_i}ᵀ λ_{i, J_i}`. -/
def QuasiLinearGNEP.IsBasicFeasibleMultiplier {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (x : StrategyProfile N n)
    (Ji : Finset (Fin (m i))) (lam : Fin (m i) → ℝ) : Prop :=
  0 ≤ lam ∧ (∀ j, j ∉ Ji → lam j = 0) ∧
    G.partialGrad i x = (G.subMatA i Ji)ᵀ *ᵥ (fun k : Ji ↦ lam k.1)

theorem isBasicFeasibleMultiplier_def {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (x : StrategyProfile N n)
    (Ji : Finset (Fin (m i))) (lam : Fin (m i) → ℝ) :
    G.IsBasicFeasibleMultiplier i x Ji lam ↔
      0 ≤ lam ∧ (∀ j, j ∉ Ji → lam j = 0) ∧
        G.partialGrad i x = (G.subMatA i Ji)ᵀ *ᵥ (fun k : Ji ↦ lam k.1) := by
  rfl

private lemma matA_transpose_mulVec_eq_subMatA {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (Ji : Finset (Fin (m i)))
    {lam : Fin (m i) → ℝ} (hsupp : ∀ j, j ∉ Ji → lam j = 0) :
    (G.matA i)ᵀ *ᵥ lam = (G.subMatA i Ji)ᵀ *ᵥ (fun k : Ji ↦ lam k.1) := by
  ext l
  simp only [mulVec, dotProduct, transpose_apply, subMatA_apply]
  calc
    ∑ j : Fin (m i), G.matA i j l * lam j
        = ∑ j ∈ Ji, G.matA i j l * lam j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Ji) fun j _ hj ↦ ?_
            rw [hsupp j hj, mul_zero]
    _ = ∑ k : Ji, G.matA i k.1 l * lam k.1 := (Finset.sum_coe_sort Ji _).symm

/-- Equivalent sum-of-rows characterization of `IsBasicFeasibleMultiplier` matching `(3.6)`:
`∇_{x_i} f_i(x) = ∑_{j ∈ J_i} λ_{i, j} a_{i, j} = A_iᵀ λ_i`. -/
theorem isBasicFeasibleMultiplier_iff_matA_transpose_mulVec {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    {Ji : Finset (Fin (m i))} {lam : Fin (m i) → ℝ} :
    G.IsBasicFeasibleMultiplier i x Ji lam ↔
      0 ≤ lam ∧ (∀ j, j ∉ Ji → lam j = 0) ∧ G.partialGrad i x = (G.matA i)ᵀ *ᵥ lam := by
  rw [isBasicFeasibleMultiplier_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hsupp ↦ ?_
  rw [matA_transpose_mulVec_eq_subMatA G i Ji hsupp]

/-- Partial Lagrange multiplier expression (pLME)
`λ_{i, J_i}(x) := (A_{i, J_i} A_{i, J_i}ᵀ)⁻¹ A_{i, J_i} ∇_{x_i} f_i(x)` for player `i` and label
set `J_i`. -/
noncomputable def QuasiLinearGNEP.pLME {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (Ji : Finset (Fin (m i)))
    (x : StrategyProfile N n) : Ji → ℝ :=
  (G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ *ᵥ (G.subMatA i Ji *ᵥ G.partialGrad i x)

theorem pLME_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (x : StrategyProfile N n) :
    G.pLME i Ji x =
      (G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ *ᵥ (G.subMatA i Ji *ᵥ G.partialGrad i x) := by
  rfl

/-- For `J_i ∈ 𝒫_i`, any subvector `u : J_i → ℝ` satisfying `A_{i, J_i}ᵀ u = ∇_{x_i} f_i(x)`
coincides with the pLME `G.pLME i Ji x`. -/
theorem eq_pLME_of_subMatA_transpose_mulVec_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {Ji : Finset (Fin (m i))}
    {x : StrategyProfile N n} {u : Ji → ℝ}
    (hJi : Ji ∈ G.playerLabelSet i)
    (hu : (G.subMatA i Ji)ᵀ *ᵥ u = G.partialGrad i x) :
    u = G.pLME i Ji x := by
  rw [pLME_def, ← hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    inv_mul_subMatA_mul_transpose hJi, Matrix.one_mulVec]

/-- Every basic feasible multiplier `λ_i` with respect to `J_i ∈ 𝒫_i` restricts on `J_i` to the
pLME `G.pLME i Ji x`. -/
theorem restrict_eq_pLME_of_isBasicFeasibleMultiplier {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    {Ji : Finset (Fin (m i))} {lam : Fin (m i) → ℝ}
    (hJi : Ji ∈ G.playerLabelSet i) (hbfs : G.IsBasicFeasibleMultiplier i x Ji lam) :
    (fun k : Ji ↦ lam k.1) = G.pLME i Ji x :=
  eq_pLME_of_subMatA_transpose_mulVec_eq hJi hbfs.2.2.symm

/-- Polynomial representation of the `k`-th coordinate of player `i`'s pLME `λ_{i, J_i}(x)` in
`MvPolynomial (StrategyIdx N n) ℝ`. -/
noncomputable def QuasiLinearGNEP.pLMEPoly {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (Ji : Finset (Fin (m i))) (k : Ji) :
    MvPolynomial (StrategyIdx N n) ℝ :=
  ∑ j : Fin (n i),
    MvPolynomial.C (((G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ * G.subMatA i Ji) k j) *
      G.partialGradPoly i j

theorem pLMEPoly_def {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (Ji : Finset (Fin (m i))) (k : Ji) :
    G.pLMEPoly i Ji k =
      ∑ j : Fin (n i),
        MvPolynomial.C (((G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ * G.subMatA i Ji) k j) *
          G.partialGradPoly i j := by
  rfl

/-- Evaluating `G.pLMEPoly i Ji k` at `flatStrategy x` recovers `G.pLME i Ji x k`. -/
@[simp]
theorem eval_pLMEPoly {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (Ji : Finset (Fin (m i))) (k : Ji) (x : StrategyProfile N n) :
    MvPolynomial.eval (flatStrategy x) (G.pLMEPoly i Ji k) = G.pLME i Ji x k := by
  rw [pLMEPoly_def, pLME_def]
  have hmul :=
    congr_fun
      (Matrix.mulVec_mulVec (G.partialGrad i x)
        (G.subMatA i Ji * (G.subMatA i Ji)ᵀ)⁻¹ (G.subMatA i Ji))
      k
  rw [hmul]
  simp [mulVec, dotProduct]

/-- When `r_i = n_i` and `J_i ∈ 𝒫_i`, reindexing the rows of `A_{i, J_i}` along any equivalence
`e : J_i ≃ Fin (n i)` produces an invertible `n_i × n_i` matrix. -/
theorem isUnit_reindex_subMatA_of_rank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {Ji : Finset (Fin (m i))}
    (h_rank : G.playerRank i = n i) (hJi : Ji ∈ G.playerLabelSet i) (e : Ji ≃ Fin (n i)) :
    IsUnit ((G.subMatA i Ji).reindex e (Equiv.refl (Fin (n i)))) := by
  refine isUnit_of_rank_eq_card ?_
  rw [Matrix.rank_reindex, (mem_playerLabelSet_iff.mp hJi).2, h_rank, Fintype.card_fin]

/-- When `r_i = n_i` and `J_i ∈ 𝒫_i`, the stationarity equation
`A_{i, J_i}ᵀ λ_{i, J_i}(x) = ∇_{x_i} f_i(x)` holds identically for every strategy profile `x`. -/
theorem subMatA_transpose_mulVec_pLME_of_rank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {Ji : Finset (Fin (m i))}
    (h_rank : G.playerRank i = n i) (hJi : Ji ∈ G.playerLabelSet i)
    (x : StrategyProfile N n) :
    (G.subMatA i Ji)ᵀ *ᵥ G.pLME i Ji x = G.partialGrad i x := by
  have htr_rank : ((G.subMatA i Ji)ᵀ).rank = Fintype.card (Fin (n i)) := by
    rw [Matrix.rank_transpose, (mem_playerLabelSet_iff.mp hJi).2, h_rank, Fintype.card_fin]
  obtain ⟨u, hu⟩ :=
    (((G.subMatA i Ji)ᵀ).mulVec_surjective_iff_rank_eq_card.mpr htr_rank) (G.partialGrad i x)
  have hu_eq : u = G.pLME i Ji x := eq_pLME_of_subMatA_transpose_mulVec_eq hJi hu
  rwa [← hu_eq]

/-- **Full-column-rank pLME formula:** when `r_i = n_i` and `J_i ∈ 𝒫_i`, the pLME simplifies to
`λ_{i, J_i}(x) = A_{i, J_i}⁻ᵀ ∇_{x_i} f_i(x)` along any equivalence `e : J_i ≃ Fin (n i)`. -/
theorem pLME_eq_inv_transpose_mulVec_of_rank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {Ji : Finset (Fin (m i))}
    (h_rank : G.playerRank i = n i) (hJi : Ji ∈ G.playerLabelSet i)
    (e : Ji ≃ Fin (n i)) (x : StrategyProfile N n) (l : Fin (n i)) :
    G.pLME i Ji x (e.symm l) =
      (((G.subMatA i Ji).reindex e (Equiv.refl (Fin (n i))))⁻¹ᵀ *ᵥ G.partialGrad i x) l := by
  let M : Matrix (Fin (n i)) (Fin (n i)) ℝ := (G.subMatA i Ji).reindex e (Equiv.refl (Fin (n i)))
  have hM_unit : IsUnit M := isUnit_reindex_subMatA_of_rank_eq h_rank hJi e
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMT_det : IsUnit Mᵀ.det := Matrix.isUnit_det_transpose M hM_det
  have hstat := subMatA_transpose_mulVec_pLME_of_rank_eq h_rank hJi x
  have hM_mul : Mᵀ *ᵥ (fun r : Fin (n i) ↦ G.pLME i Ji x (e.symm r)) = G.partialGrad i x := by
    rw [← hstat]
    ext j
    simp only [M, mulVec, dotProduct, transpose_apply, reindex_apply, submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    exact e.symm.sum_comp (fun k : Ji ↦ G.subMatA i Ji k j * G.pLME i Ji x k)
  have hinv : M⁻¹ᵀ *ᵥ G.partialGrad i x = fun r : Fin (n i) ↦ G.pLME i Ji x (e.symm r) := by
    rw [Matrix.transpose_nonsing_inv, ← hM_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hMT_det, Matrix.one_mulVec]
  exact (congr_fun hinv l).symm

/-! ### Single-player pLME KKT characterization -/

/-- Player `i`'s pLME-based KKT condition at label set `J_i` and profile `x`:
`∇_{x_i} f_i(x) = A_{i, J_i}ᵀ λ_{i, J_i}(x)` and
`0 ≤ λ_{i, J_i}(x) ⊥ (A_{i, J_i} x_i - b_{i, J_i}(x_{-i})) ≥ 0`. -/
def QuasiLinearGNEP.IsPlayerPLMEKKTAt {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (Ji : Finset (Fin (m i)))
    (x : StrategyProfile N n) : Prop :=
  G.partialGrad i x = (G.subMatA i Ji)ᵀ *ᵥ G.pLME i Ji x ∧
    0 ≤ G.pLME i Ji x ∧
    0 ≤ G.subConstraintSlack i Ji x ∧
    IsVecPerp (G.pLME i Ji x) (G.subConstraintSlack i Ji x)

theorem isPlayerPLMEKKTAt_def {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (Ji : Finset (Fin (m i)))
    (x : StrategyProfile N n) :
    G.IsPlayerPLMEKKTAt i Ji x ↔
      G.partialGrad i x = (G.subMatA i Ji)ᵀ *ᵥ G.pLME i Ji x ∧
        0 ≤ G.pLME i Ji x ∧
        0 ≤ G.subConstraintSlack i Ji x ∧
        IsVecPerp (G.pLME i Ji x) (G.subConstraintSlack i Ji x) := by
  rfl

/-- Extending a nonnegative pLME witness on any `J_i` by zeros outside `J_i` yields a full KKT
multiplier whenever `x_i ∈ X_i(x_{-i})`. -/
theorem isPlayerKKT_of_isPlayerPLMEKKTAt {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {Ji : Finset (Fin (m i))}
    {x : StrategyProfile N n} (hfeas : x i ∈ G.playerFeasibleSet i x)
    (hp : G.IsPlayerPLMEKKTAt i Ji x) :
    G.IsPlayerKKT i x := by
  rcases hp with ⟨hgrad, hp_nonneg, -, hperp⟩
  let lam : Fin (m i) → ℝ := fun j ↦ if hj : j ∈ Ji then G.pLME i Ji x ⟨j, hj⟩ else 0
  have hsupp : ∀ j, j ∉ Ji → lam j = 0 := fun j hj ↦ by simp [lam, hj]
  have hres : (fun k : Ji ↦ lam k.1) = G.pLME i Ji x := by
    ext k
    simp [lam, k.2]
  rw [isPlayerKKT_def]
  refine ⟨lam, isPlayerKKTWith_iff_eq.mpr ⟨?_, ?_, self_mem_playerFeasibleSet_iff.mp hfeas, ?_⟩⟩
  · rw [matA_transpose_mulVec_eq_subMatA G i Ji hsupp, hres, ← hgrad]
  · intro j
    dsimp only [lam]
    split_ifs with hj
    · exact hp_nonneg ⟨j, hj⟩
    · exact le_rfl
  · calc
      lam ⬝ᵥ G.constraintSlack i x
          = ∑ j : Fin (m i), lam j * G.constraintSlack i x j := rfl
      _ = ∑ j ∈ Ji, lam j * G.constraintSlack i x j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Ji) fun j _ hj ↦ ?_
            rw [hsupp j hj, zero_mul]
      _ = ∑ k : Ji, G.pLME i Ji x k * G.subConstraintSlack i Ji x k := by
            rw [← Finset.sum_coe_sort Ji]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [lam, k.2]
      _ = 0 := isVecPerp_iff.mp hperp

/-- **Single-player pLME KKT theorem (player-feasible form):** for `x_i ∈ X_i(x_{-i})`, `x_i` is a
KKT point of player `i`'s decision problem if and only if there exists `J_i ∈ 𝒫_i` satisfying
`IsPlayerPLMEKKTAt`. -/
theorem isPlayerKKT_iff_exists_isPlayerPLMEKKTAt_of_mem_playerFeasibleSet {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    (hx_i : x i ∈ G.playerFeasibleSet i x) :
    G.IsPlayerKKT i x ↔ ∃ Ji ∈ G.playerLabelSet i, G.IsPlayerPLMEKKTAt i Ji x := by
  refine ⟨fun hkkt ↦ ?_, fun ⟨Ji, _, hp⟩ ↦ isPlayerKKT_of_isPlayerPLMEKKTAt hx_i hp⟩
  rcases (isPlayerKKT_def G i x).mp hkkt with ⟨lam, hkkt_lam⟩
  rcases isPlayerKKTWith_iff_eq.mp hkkt_lam with ⟨hgrad, hlam_nonneg, hslack_nonneg, hperp⟩
  have hcompl : ∀ k : Fin (m i), lam k * G.constraintSlack i x k = 0 :=
    (isVecPerp_iff_forall_mul_eq_zero hlam_nonneg hslack_nonneg).mp (isVecPerp_iff.mpr hperp)
  let S₀ : Set (Fin (m i)) := {k | G.constraintSlack i x k = 0}
  let μ₀ : Fin (m i) →₀ ℝ := Finsupp.equivFunOnFinite.symm lam
  have hmem_cone :
      G.partialGrad i x ∈
        VariationalAnalysis.indexedConicHull (fun k : Fin (m i) ↦ G.matA i k) S₀ := by
    refine VariationalAnalysis.mem_indexedConicHull_iff.mpr ⟨μ₀, ?_, ?_, ?_⟩
    · rw [VariationalAnalysis.mem_posMultiplierCone_iff]
      intro k
      exact hlam_nonneg k
    · intro k hk
      have hne : lam k ≠ 0 := by
        simpa [μ₀] using Finsupp.mem_support_iff.mp hk
      exact (mul_eq_zero.mp (hcompl k)).resolve_left hne
    · rw [VariationalAnalysis.finsuppCombo_def]
      have hsum₀ :
          (μ₀.sum fun t c ↦ c • G.matA i t) = ∑ k : Fin (m i), μ₀ k • G.matA i k :=
        Finsupp.sum_fintype μ₀ (fun t c ↦ c • G.matA i t) (fun t ↦ zero_smul ℝ (G.matA i t))
      rw [hsum₀, hgrad]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change lam k * G.matA i k j = G.matA i k j * lam k
      ring
  obtain ⟨μ, hμ_pos, hμ_supp, hμ_li, hμ_sum⟩ :=
    VariationalAnalysis.exists_linearIndependent_finsuppCombo_of_mem_indexedConicHull hmem_cone
  obtain ⟨Ji, hJi_mem, hJi_sup⟩ :=
    exists_mem_playerLabelSet_superset_of_linearIndependent G i hμ_li
  have hμ_zero : ∀ j, j ∉ Ji → μ j = 0 := fun j hj ↦
    Finsupp.notMem_support_iff.mp fun hmem ↦ hj (hJi_sup hmem)
  have hgrad_μ : (G.matA i)ᵀ *ᵥ (μ : Fin (m i) → ℝ) = G.partialGrad i x := by
    rw [← hμ_sum, VariationalAnalysis.finsuppCombo_def]
    have hsum_μ :
        (μ.sum fun t c ↦ c • G.matA i t) = ∑ k : Fin (m i), μ k • G.matA i k :=
      Finsupp.sum_fintype μ (fun t c ↦ c • G.matA i t) (fun t ↦ zero_smul ℝ (G.matA i t))
    rw [hsum_μ]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsub_μ : (G.subMatA i Ji)ᵀ *ᵥ (fun k : Ji ↦ μ k.1) = G.partialGrad i x := by
    rw [← matA_transpose_mulVec_eq_subMatA G i Ji hμ_zero, hgrad_μ]
  have hp_eq : G.pLME i Ji x = fun k : Ji ↦ μ k.1 :=
    (eq_pLME_of_subMatA_transpose_mulVec_eq hJi_mem hsub_μ).symm
  refine ⟨Ji, hJi_mem, ?_, ?_, subConstraintSlack_nonneg_of_mem_playerFeasibleSet hx_i Ji, ?_⟩
  · rw [hp_eq, hsub_μ]
  · rw [hp_eq]
    intro k
    exact VariationalAnalysis.mem_posMultiplierCone_iff.mp hμ_pos k.1
  · rw [isVecPerp_iff, hp_eq]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only
    by_cases hk : k.1 ∈ μ.support
    · have hk_zero : G.constraintSlack i x k.1 = 0 := hμ_supp hk
      simp [hk_zero]
    · rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

/-- **Single-player pLME KKT characterization:** for any joint feasible profile `x ∈ X`, `x_i` is a
KKT point of `F_i(x_{-i})` if and only if there exists `J_i ∈ 𝒫_i` satisfying
`IsPlayerPLMEKKTAt`. -/
theorem isPlayerKKT_iff_exists_isPlayerPLMEKKTAt {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    (hx : x ∈ G.feasibleSet) :
    G.IsPlayerKKT i x ↔ ∃ Ji ∈ G.playerLabelSet i, G.IsPlayerPLMEKKTAt i Ji x :=
  isPlayerKKT_iff_exists_isPlayerPLMEKKTAt_of_mem_playerFeasibleSet (mem_feasibleSet_iff.mp hx i)

/-! ### Product label set `𝒫`, KKT slices `𝒦_J`, KKT decomposition, and full-column-rank form -/

/-- Tuple `J = (J_1, ..., J_N)` of constraint label sets across all `N` players. -/
abbrev LabelTuple (N : ℕ) (m : Fin N → ℕ) : Type :=
  ∀ i : Fin N, Finset (Fin (m i))

/-- Cartesian product label set `𝒫 = 𝒫_1 × ⋯ × 𝒫_N` of player label sets. -/
noncomputable def QuasiLinearGNEP.labelSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) : Finset (LabelTuple N m) :=
  Fintype.piFinset fun i ↦ G.playerLabelSet i

theorem labelSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.labelSet = Fintype.piFinset fun i ↦ G.playerLabelSet i := by
  rfl

@[simp]
theorem mem_labelSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {J : LabelTuple N m} :
    J ∈ G.labelSet ↔ ∀ i, J i ∈ G.playerLabelSet i :=
  Fintype.mem_piFinset

/-- The joint label set `𝒫` is always nonempty. -/
theorem labelSet_nonempty {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.labelSet.Nonempty :=
  Fintype.piFinset_nonempty.mpr fun i ↦ playerLabelSet_nonempty G i

/-- Cardinality `|𝒫| = ∏_{i = 1}^N |𝒫_i|` of the joint label set. -/
theorem card_labelSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.labelSet.card = ∏ i, (G.playerLabelSet i).card :=
  Fintype.card_piFinset _

/-- Upper bound `|𝒫| ≤ ∏_{i = 1}^N C(m_i, r_i)` on the number of pLME branches. -/
theorem card_labelSet_le_prod_choose {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.labelSet.card ≤ ∏ i, (m i).choose (G.playerRank i) := by
  rw [card_labelSet]
  exact Finset.prod_le_prod fun i _ ↦ card_playerLabelSet_le_choose G i

/-- Branch KKT slice `𝒦_J` associated with a label tuple `J = (J_1, ..., J_N)`:
all feasible profiles `x ∈ X` satisfying `IsPlayerPLMEKKTAt` at `(i, J_i)` for every player `i`. -/
def QuasiLinearGNEP.kktSlice {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) : Set (StrategyProfile N n) :=
  {x ∈ G.feasibleSet | ∀ i, G.IsPlayerPLMEKKTAt i (J i) x}

theorem kktSlice_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) :
    G.kktSlice J = {x ∈ G.feasibleSet | ∀ i, G.IsPlayerPLMEKKTAt i (J i) x} := by
  rfl

@[simp]
theorem mem_kktSlice_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {J : LabelTuple N m} {x : StrategyProfile N n} :
    x ∈ G.kktSlice J ↔ x ∈ G.feasibleSet ∧ ∀ i, G.IsPlayerPLMEKKTAt i (J i) x := by
  rfl

theorem kktSlice_subset_feasibleSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    G.kktSlice J ⊆ G.feasibleSet :=
  fun _ hx ↦ hx.1

/-- Every point in a KKT slice `𝒦_J` belongs to the KKT set `𝒦`. -/
theorem kktSlice_subset_kktSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    G.kktSlice J ⊆ G.kktSet := by
  intro x hx
  rcases mem_kktSlice_iff.mp hx with ⟨hx_feas, hx_p⟩
  exact mem_kktSet_iff.mpr
    ⟨hx_feas, fun i ↦ isPlayerKKT_of_isPlayerPLMEKKTAt (mem_feasibleSet_iff.mp hx_feas i) (hx_p i)⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert continuous_const (y := (0 : ℝ)) using 1
    ext x
    exact Finset.sum_empty
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext x
    exact Finset.sum_insert ha

private lemma continuous_eval_flatStrategy {N : ℕ} {n : Fin N → ℕ}
    (p : MvPolynomial (StrategyIdx N n) ℝ) :
    Continuous (fun x : StrategyProfile N n ↦ MvPolynomial.eval (flatStrategy x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert continuous_const (y := a) using 1
    ext x
    exact MvPolynomial.eval_C a
  | add q r hq hr =>
    convert hq.add hr using 1
    ext x
    exact map_add _ q r
  | mul_X q idx hq =>
    have hcoord : Continuous (fun x : StrategyProfile N n ↦ x idx.1 idx.2) :=
      (continuous_apply idx.2).comp (continuous_apply idx.1)
    convert hq.mul hcoord using 1
    ext x
    simp

/-- The joint feasible set `X` of a quasi-linear polynomial GNEP is closed in the Euclidean product
topology. -/
theorem isClosed_feasibleSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    IsClosed G.feasibleSet := by
  have heq : G.feasibleSet = ⋂ i : Fin N, ⋂ k : Fin (m i), {x | 0 ≤ G.constraintSlack i x k} := by
    ext x
    simp [mem_feasibleSet_iff_constraintSlack_nonneg, Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ ?_
  have hcont : Continuous (fun x : StrategyProfile N n ↦ G.constraintSlack i x k) := by
    simpa only [eval_constraintPoly] using continuous_eval_flatStrategy (G.constraintPoly i k)
  exact isClosed_le continuous_const hcont

/-- Every KKT slice `𝒦_J` is a closed semialgebraic subset of `StrategyProfile N n`. -/
theorem isClosed_kktSlice {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    IsClosed (G.kktSlice J) := by
  have hcont_grad : ∀ i j, Continuous (fun x : StrategyProfile N n ↦ G.partialGrad i x j) := by
    intro i j
    simpa only [eval_partialGradPoly] using continuous_eval_flatStrategy (G.partialGradPoly i j)
  have hcont_pLME : ∀ i (k : J i),
      Continuous (fun x : StrategyProfile N n ↦ G.pLME i (J i) x k) := by
    intro i k
    simpa only [eval_pLMEPoly] using continuous_eval_flatStrategy (G.pLMEPoly i (J i) k)
  have hcont_slack : ∀ i (k : J i),
      Continuous (fun x : StrategyProfile N n ↦ G.subConstraintSlack i (J i) x k) := by
    intro i k
    have hc : Continuous (fun x : StrategyProfile N n ↦ G.constraintSlack i x k.1) := by
      simpa only [eval_constraintPoly] using continuous_eval_flatStrategy (G.constraintPoly i k.1)
    simpa only [subConstraintSlack_apply] using hc
  have hclosed_player : ∀ i : Fin N, IsClosed {x | G.IsPlayerPLMEKKTAt i (J i) x} := by
    intro i
    have heq : {x | G.IsPlayerPLMEKKTAt i (J i) x} =
        (⋂ j : Fin (n i),
          {x | G.partialGrad i x j = ((G.subMatA i (J i))ᵀ *ᵥ G.pLME i (J i) x) j}) ∩
        ((⋂ k : J i, {x | 0 ≤ G.pLME i (J i) x k}) ∩
          ((⋂ k : J i, {x | 0 ≤ G.subConstraintSlack i (J i) x k}) ∩
            {x | G.pLME i (J i) x ⬝ᵥ G.subConstraintSlack i (J i) x = 0})) := by
      ext x
      simp [isPlayerPLMEKKTAt_def, funext_iff, Pi.le_def]
    rw [heq]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · refine isClosed_iInter fun j ↦ isClosed_eq (hcont_grad i j) ?_
      have hlin : (fun x : StrategyProfile N n ↦ ((G.subMatA i (J i))ᵀ *ᵥ G.pLME i (J i) x) j) =
          fun x ↦ ∑ k : J i, G.matA i k.1 j * G.pLME i (J i) x k := by
        ext x
        simp [mulVec, dotProduct]
      rw [hlin]
      exact continuous_sum_finset _ fun k _ ↦ continuous_const.mul (hcont_pLME i k)
    · exact isClosed_iInter fun k ↦ isClosed_le continuous_const (hcont_pLME i k)
    · exact isClosed_iInter fun k ↦ isClosed_le continuous_const (hcont_slack i k)
    · refine isClosed_eq ?_ continuous_const
      exact continuous_sum_finset _ fun k _ ↦ (hcont_pLME i k).mul (hcont_slack i k)
  have hslice :
      G.kktSlice J = G.feasibleSet ∩ ⋂ i : Fin N, {x | G.IsPlayerPLMEKKTAt i (J i) x} := by
    ext x
    simp [kktSlice_def]
  rw [hslice]
  exact (isClosed_feasibleSet G).inter (isClosed_iInter hclosed_player)

/-- **Decomposition of the KKT set:** the KKT set `𝒦` of a quasi-linear GNEP equals the finite
union `⋃_{J ∈ 𝒫} 𝒦_J` over all full-row-rank label tuples `J ∈ 𝒫`. -/
theorem kktSet_eq_biUnion_kktSlice {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.kktSet = ⋃ J ∈ G.labelSet, G.kktSlice J := by
  ext x
  simp only [mem_kktSet_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx_feas, hkkt⟩
    have hex : ∀ i, ∃ Ji ∈ G.playerLabelSet i, G.IsPlayerPLMEKKTAt i Ji x := fun i ↦
      (isPlayerKKT_iff_exists_isPlayerPLMEKKTAt hx_feas).mp (hkkt i)
    choose J hJ_mem hJ_kkt using hex
    exact ⟨J, mem_labelSet_iff.mpr hJ_mem, mem_kktSlice_iff.mpr ⟨hx_feas, hJ_kkt⟩⟩
  · rintro ⟨J, -, hx_slice⟩
    exact mem_kktSet_iff.mp (kktSlice_subset_kktSet G J hx_slice)

/-- **Full-column-rank slice simplification:** if `r_i = n_i` for every player `i`, then for every
`J ∈ 𝒫` the stationarity equation in `𝒦_J` is redundant and `𝒦_J` is cut out solely by
`0 ≤ λ_{i, J_i}(x) ⊥ (A_{i, J_i} x_i - b_{i, J_i}(x_{-i})) ≥ 0` on `X`. -/
theorem kktSlice_eq_of_forall_playerRank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} (h_rank : ∀ i, G.playerRank i = n i)
    {J : LabelTuple N m} (hJ : J ∈ G.labelSet) :
    G.kktSlice J =
      {x ∈ G.feasibleSet | ∀ i,
        0 ≤ G.pLME i (J i) x ∧
          0 ≤ G.subConstraintSlack i (J i) x ∧
          IsVecPerp (G.pLME i (J i) x) (G.subConstraintSlack i (J i) x)} := by
  ext x
  simp only [mem_kktSlice_iff, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [isPlayerPLMEKKTAt_def]
  have hstat :=
    (subMatA_transpose_mulVec_pLME_of_rank_eq (h_rank i) (mem_labelSet_iff.mp hJ i) x).symm
  exact and_iff_right hstat

/-- Explicit inverse-transpose formulation of `kktSlice_eq_of_forall_playerRank_eq` matching
`0 ≤ A_{i, J_i}⁻ᵀ ∇_{x_i} f_i(x) ⊥ (A_{i, J_i} x_i - b_{i, J_i}(x_{-i})) ≥ 0` along any family of
equivalences `e : ∀ i, J i ≃ Fin (n i)`. -/
theorem kktSlice_eq_inv_transpose_of_forall_playerRank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} (h_rank : ∀ i, G.playerRank i = n i)
    {J : LabelTuple N m} (hJ : J ∈ G.labelSet) (e : ∀ i, J i ≃ Fin (n i)) :
    G.kktSlice J =
      {x ∈ G.feasibleSet | ∀ i,
        0 ≤ ((G.subMatA i (J i)).reindex (e i) (Equiv.refl (Fin (n i))))⁻¹ᵀ *ᵥ
              G.partialGrad i x ∧
          0 ≤ G.subConstraintSlack i (J i) x ∧
          IsVecPerp
            (((G.subMatA i (J i)).reindex (e i) (Equiv.refl (Fin (n i))))⁻¹ᵀ *ᵥ
              G.partialGrad i x)
            (G.subConstraintSlack i (J i) x ∘ (e i).symm)} := by
  rw [kktSlice_eq_of_forall_playerRank_eq h_rank hJ]
  ext x
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hJi := mem_labelSet_iff.mp hJ i
  have hvec : (((G.subMatA i (J i)).reindex (e i) (Equiv.refl (Fin (n i))))⁻¹ᵀ *ᵥ
      G.partialGrad i x) = fun l ↦ G.pLME i (J i) x ((e i).symm l) := by
    ext l
    exact (pLME_eq_inv_transpose_mulVec_of_rank_eq (h_rank i) hJi (e i) x l).symm
  rw [hvec]
  refine and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · constructor
    · intro h l
      exact h ((e i).symm l)
    · intro h k
      simpa using h (e i k)
  · simp only [isVecPerp_iff, dotProduct, Function.comp_apply]
    rw [(e i).symm.sum_comp (fun k : J i ↦ G.pLME i (J i) x k * G.subConstraintSlack i (J i) x k)]

/-- **Full-column-rank KKT set decomposition:** when `r_i = n_i` for every player `i`, the KKT set
`𝒦` equals the union over `J ∈ 𝒫` of the stationarity-free complementarity slices. -/
theorem kktSet_eq_biUnion_of_forall_playerRank_eq {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} (h_rank : ∀ i, G.playerRank i = n i) :
    G.kktSet =
      ⋃ J ∈ G.labelSet,
        {x ∈ G.feasibleSet | ∀ i,
          0 ≤ G.pLME i (J i) x ∧
            0 ≤ G.subConstraintSlack i (J i) x ∧
            IsVecPerp (G.pLME i (J i) x) (G.subConstraintSlack i (J i) x)} := by
  rw [kktSet_eq_biUnion_kktSlice G]
  exact Set.iUnion₂_congr fun J hJ ↦ kktSlice_eq_of_forall_playerRank_eq h_rank hJ

end Papers.arxiv_2405_03926
