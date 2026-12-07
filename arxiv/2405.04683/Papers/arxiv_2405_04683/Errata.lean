module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Multicomplex Ideals, Modules and Hilbert Spaces", arXiv:2405.04683v4,
   https://arxiv.org/abs/2405.04683v2, DOI: https://doi.org/10.1007/s00006-025-01373-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04683.Modules

/-!
# Disproofs and Repaired Statements (`arXiv:2405.04683` §4.2–§4.3)

This module formalizes compiling disproofs on genuine intended-domain carriers satisfying all
standing hypotheses of Derek Courchesne and Sébastien Tremblay, *Multicomplex Ideals, Modules and
Hilbert Spaces* (`arXiv:2405.04683`, `main.tex` lines 706–778),
together with the sharp repaired statements:

- **§4.3 Operator commutation vs. `V`-invariance (`main.tex`, lines 758–777)**: the source theorem
  asserts `[A, P_j] = 0` iff `A W ⊆ V`. For `n ≥ 2` and `m ≥ 1`, `LinearMap.id` commutes with every
  ket projector `P_j` while `id(W) = W ⊄ V`, refuted at rank `m = 1`
  (`Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le`) and rank `m = 2`
  (`Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le_rank2`). The sharp condition
  equivalent to commuting with `P_j` is `V`-invariance `A V ⊆ V`
  (`Papers.arxiv_2405_04683.repaired_commute_projKet_iff_mapsTo_complexSubspace`), equivalently
  equality of all projected operators on `V`
  (`Papers.arxiv_2405_04683.repaired_mapsTo_complexSubspace_iff_forall_projOpV_eq`), while
  `A W ⊆ V` holds iff `A = 0`
  (`Papers.arxiv_2405_04683.repaired_range_le_complexSubspace_iff_eq_zero`).
- **§4.2 Determinant vanishing index range (`main.tex`, line 723)**: the prose asserts `\det A = 0`
  iff `\det A_{\hat{l}} = 0` for `l = 1, \ldots, m`, writing the matrix dimension `m` in place of
  the number of canonical idempotents `2^{n-1}`. At `n = 2`, `m = 1`, the `1 × 1` bicomplex matrix
  with entry `canonIdem ℝ 1 1` satisfies `\det A_{\hat{0}} = 0` while `\det A ≠ 0`
  (`Papers.arxiv_2405_04683.erratum_det_matrix_index_bound_one_by_one`), sharply repaired by
  quantifying over all `2^{n-1}` canonical idempotents
  (`Papers.arxiv_2405_04683.repaired_det_matrix_eq_zero_iff`).

## Main declarations

- `Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le`
- `Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le_rank2`
- `Papers.arxiv_2405_04683.repaired_commute_projKet_iff_mapsTo_complexSubspace`
- `Papers.arxiv_2405_04683.repaired_mapsTo_complexSubspace_iff_forall_projOpV_eq`
- `Papers.arxiv_2405_04683.repaired_range_le_complexSubspace_iff_eq_zero`
- `Papers.arxiv_2405_04683.erratum_det_matrix_index_bound_one_by_one`
- `Papers.arxiv_2405_04683.repaired_det_matrix_eq_zero_iff`

## Source correspondence

`main.tex` (`arXiv:2405.04683`, Section 4.2–4.3, lines 706–778):

- Section 4.3 (lines 758–777, `\label{eq:PjA}`):
  `Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le`,
  `Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le_rank2`,
  `Papers.arxiv_2405_04683.repaired_commute_projKet_iff_mapsTo_complexSubspace`,
  `Papers.arxiv_2405_04683.repaired_mapsTo_complexSubspace_iff_forall_projOpV_eq`,
  `Papers.arxiv_2405_04683.repaired_range_le_complexSubspace_iff_eq_zero`.
- Section 4.2 (lines 706–735, line 723, `\label{thm : inverseSingular}`):
  `Papers.arxiv_2405_04683.erratum_det_matrix_index_bound_one_by_one`,
  `Papers.arxiv_2405_04683.repaired_det_matrix_eq_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2405_04683

open Multicomplex

section OperatorCommutationErrata

private lemma canonIdem_smul_basis_not_mem_complexSubspace {m : ℕ} {W : Type*}
    [AddCommGroup W] [Module (Multicomplex ℝ 2) W] [Module ℂ W]
    [IsScalarTower ℂ (Multicomplex ℝ 2) W]
    (w : Module.Basis (Fin m) (Multicomplex ℝ 2) W) (i : Fin m) :
    canonIdem ℝ 1 0 • w i ∉ complexSubspace w := by
  intro hmem
  have h0 := projKet_of_mem_complexSubspace w 0 ⟨_, hmem⟩
  have h1 := projKet_of_mem_complexSubspace w 1 ⟨_, hmem⟩
  have heq := h0.trans h1.symm
  simp only [projKet_smul, projℂ_canonIdem, Fin.isValue, ↓reduceIte, one_smul, one_ne_zero,
    zero_smul] at heq
  have hcoe := congrArg Subtype.val heq
  rw [projKet_basis, ZeroMemClass.coe_zero] at hcoe
  exact w.linearIndependent.ne_zero i hcoe

/-- Bicomplex rank-1 counterexample (`W = Multicomplex ℝ 2`, `w = {1}`) refuting the equivalence
between commuting with the ket projector `projKet w j` and mapping all of `W` into
`complexSubspace w`: `LinearMap.id` commutes with `projKet w j` for every `j : Fin 2`, whereas
`LinearMap.id (canonIdem ℝ 1 0) = canonIdem ℝ 1 0 ∉ complexSubspace w`. -/
theorem erratum_commute_projKet_not_range_le :
    let W := Multicomplex ℝ 2
    let w : Module.Basis (Fin 1) (Multicomplex ℝ 2) W :=
      Module.Basis.singleton (Fin 1) (Multicomplex ℝ 2)
    let A : W →ₗ[Multicomplex ℝ 2] W := LinearMap.id
    (∀ (j : Fin 2) (ψ : W), (projOp w j A ψ : W) = A (projKet w j ψ : W)) ∧
      ¬ (∀ ψ : W, A ψ ∈ complexSubspace w) := by
  intro W w A
  refine ⟨fun j ↦ (commute_projKet_iff_mapsTo_complexSubspace w j A).mpr fun _ hv ↦ hv, ?_⟩
  intro hrange
  have hmem : canonIdem ℝ 1 0 ∈ complexSubspace w := hrange (canonIdem ℝ 1 0)
  have hsmul : canonIdem ℝ 1 0 • w 0 = canonIdem ℝ 1 0 := by
    simp [w, Module.Basis.singleton_apply]
  rw [← hsmul] at hmem
  exact canonIdem_smul_basis_not_mem_complexSubspace w 0 hmem

/-- Bicomplex rank-2 counterexample (`W = (Fin 2 → Multicomplex ℝ 2)`,
`w₀ = Pi.basisFun (Multicomplex ℝ 2) (Fin 2)`) refuting the equivalence between commuting with
`projKet w₀ j` and mapping all of `W` into `complexSubspace w₀`: `LinearMap.id` commutes with
`projKet w₀ j` for every `j : Fin 2`, whereas `canonIdem ℝ 1 0 • w₀ 0 ∉ complexSubspace w₀`. -/
theorem erratum_commute_projKet_not_range_le_rank2 :
    let W := Fin 2 → Multicomplex ℝ 2
    let w₀ : Module.Basis (Fin 2) (Multicomplex ℝ 2) W :=
      Pi.basisFun (Multicomplex ℝ 2) (Fin 2)
    let A : W →ₗ[Multicomplex ℝ 2] W := LinearMap.id
    (∀ (j : Fin 2) (ψ : W), (projOp w₀ j A ψ : W) = A (projKet w₀ j ψ : W)) ∧
      ¬ (∀ ψ : W, A ψ ∈ complexSubspace w₀) := by
  intro W w₀ A
  refine ⟨fun j ↦ (commute_projKet_iff_mapsTo_complexSubspace w₀ j A).mpr fun _ hv ↦ hv, ?_⟩
  intro hrange
  exact canonIdem_smul_basis_not_mem_complexSubspace w₀ 0 (hrange (canonIdem ℝ 1 0 • w₀ 0))

/-- Sharp commutation criterion: a `Multicomplex ℝ (n + 1)`-linear operator `A : W → W` commutes
with the ket projector `projKet w j` if and only if `A` maps `complexSubspace w` into itself. -/
theorem repaired_commute_projKet_iff_mapsTo_complexSubspace {n m : ℕ} {W : Type*}
    [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W] [Module ℂ W]
    [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n))
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    (∀ ψ : W, (projOp w j A ψ : W) = A (projKet w j ψ : W)) ↔
      (∀ v ∈ complexSubspace w, A v ∈ complexSubspace w) :=
  commute_projKet_iff_mapsTo_complexSubspace w j A

/-- Characterization of `complexSubspace w`-invariance: `A` leaves `complexSubspace w` invariant
if and only if all `2 ^ n` projected operators `projOpV w k A` on `complexSubspace w` coincide. -/
theorem repaired_mapsTo_complexSubspace_iff_forall_projOpV_eq {n m : ℕ} {W : Type*}
    [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W] [Module ℂ W]
    [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n))
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    (∀ v ∈ complexSubspace w, A v ∈ complexSubspace w) ↔
      ∀ k : Fin (2 ^ n), projOpV w k A = projOpV w j A :=
  mapsTo_complexSubspace_iff_forall_projOpV_eq w j A

/-- For `Multicomplex ℝ (n + 2)` (`n ≥ 2` in 1-indexed multicomplex degree), a multicomplex linear
operator `A : W → W` maps all of `W` into `complexSubspace w` if and only if `A = 0`. -/
theorem repaired_range_le_complexSubspace_iff_eq_zero {n m : ℕ} {W : Type*}
    [AddCommGroup W] [Module (Multicomplex ℝ (n + 2)) W] [Module ℂ W]
    [IsScalarTower ℂ (Multicomplex ℝ (n + 2)) W]
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 2)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 2)] W) :
    (∀ ψ : W, A ψ ∈ complexSubspace w) ↔ A = 0 :=
  range_le_complexSubspace_iff_eq_zero w A

end OperatorCommutationErrata

section DeterminantErrata

/-- Counterexample (`n = 2`, `m = 1`, where `m < 2 ^ (n - 1)`) showing that vanishing of the
first `m` projected determinants `(projMatrix 1 l.castSucc A).det = 0` for `l : Fin 1` does not
imply `A.det = 0`: the `1 × 1` bicomplex matrix with entry `canonIdem ℝ 1 1` has vanishing `0`-th
projected determinant while `A.det = canonIdem ℝ 1 1 ≠ 0`. -/
theorem erratum_det_matrix_index_bound_one_by_one :
    let A : Matrix (Fin 1) (Fin 1) (Multicomplex ℝ 2) :=
      Matrix.of fun _ _ ↦ canonIdem ℝ 1 1
    (∀ l : Fin 1, (projMatrix 1 l.castSucc A).det = 0) ∧ A.det ≠ 0 := by
  intro A
  refine ⟨fun l ↦ ?_, ?_⟩
  · fin_cases l
    rw [Matrix.det_fin_one, projMatrix_apply]
    dsimp only [A, Matrix.of_apply]
    rw [projℂ_canonIdem]
    simp
  · rw [Matrix.det_fin_one]
    exact canonIdem_ne_zero (R := ℝ) 1 1

/-- Sharp determinant-vanishing criterion for a square `m × m` matrix over
`Multicomplex ℝ (n + 1)`: `A.det = 0` if and only if `(projMatrix n l A).det = 0` for all
`2 ^ n` canonical idempotent indices `l : Fin (2 ^ n)`. -/
theorem repaired_det_matrix_eq_zero_iff {n m : ℕ}
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    A.det = 0 ↔ ∀ l : Fin (2 ^ n), (projMatrix n l A).det = 0 :=
  det_matrix_eq_zero_iff A

end DeterminantErrata

end Papers.arxiv_2405_04683
