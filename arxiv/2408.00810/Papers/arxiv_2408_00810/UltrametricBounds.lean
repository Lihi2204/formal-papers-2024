module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Equiangular
   Lines and p-adic van Lint-Seidel Relative Bound", arXiv:2408.00810,
   https://arxiv.org/abs/2408.00810, DOI: https://doi.org/10.4064/ba240825-18-10. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00810.UltrametricHilbert

import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Non-Archimedean Equiangular Lines, Ultrametric van Lint–Seidel Bounds, and Gerzon Bound

Non-Archimedean tight frames, `(γ, a)`-equiangular and `γ`-equiangular line collections, the
ultrametric Welch and van Lint–Seidel relative bounds, and the operator-trace proof of the
non-Archimedean Gerzon bound over arbitrary ultrametric normed fields from Section 2 and the
concluding remark (line 366) of K. Mahesh Krishna, *$p$-adic Equiangular Lines and $p$-adic van
Lint–Seidel Relative Bound* (`arXiv:2408.00810`,
`P-ADIC_EQUIANGULAR.tex`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2408_00810`:

- **Non-Archimedean tight frames and equiangular line predicates (`Matrix`)**:
  `Matrix.IsUltrametricTightFrame`, `Matrix.isUltrametricTightFrame_def`,
  `Matrix.isUltrametricTightFrame_iff`,
  `Matrix.IsUltrametricTightFrame.exists_conj_diagonal_and_trace_eq`,
  `Matrix.IsUltrametricScaledEquiangularLines`, `Matrix.isUltrametricScaledEquiangularLines_def`,
  `Matrix.isUltrametricScaledEquiangularLines_iff`, `Matrix.IsUltrametricEquiangularLines`,
  `Matrix.isUltrametricEquiangularLines_def`, `Matrix.isUltrametricEquiangularLines_iff`,
  `Matrix.isUltrametricScaledEquiangularLines_one_iff`.
- **Ultrametric Welch and van Lint–Seidel relative bounds (`Matrix`)**:
  `Matrix.ultrametric_welch_bound`, `Matrix.ultrametric_vanLintSeidel_bound`,
  `Matrix.ultrametric_vanLintSeidel_of_le`, `Matrix.ultrametric_vanLintSeidel_of_ge`,
  `Matrix.IsUltrametricScaledEquiangularLines.vanLintSeidel_bound`,
  `Matrix.IsUltrametricScaledEquiangularLines.vanLintSeidel_of_norm_le`,
  `Matrix.IsUltrametricScaledEquiangularLines.vanLintSeidel_of_norm_ge`,
  `Matrix.IsUltrametricEquiangularLines.vanLintSeidel_bound`,
  `Matrix.IsUltrametricEquiangularLines.vanLintSeidel_of_norm_le`,
  `Matrix.IsUltrametricEquiangularLines.vanLintSeidel_of_norm_ge`,
  `Matrix.isUltrametricScaledEquiangularLines_of_tightFrame`,
  `Matrix.ultrametric_scaledVanLintSeidel_of_tightFrame`,
  `Matrix.isUltrametricEquiangularLines_of_tightFrame`,
  `Matrix.ultrametric_vanLintSeidel_of_tightFrame`, `Matrix.ultrametric_scaledWelch_bound`,
  `Matrix.ultrametric_scaledWelch_bound_of_one_lt`, `Matrix.ultrametric_unit_welch_bound`,
  `Matrix.ultrametric_unit_welch_bound_of_one_lt`.
- **Rank-one operator linear independence and non-Archimedean Gerzon bound (`Matrix`)**:
  `Matrix.linearIndependent_rankOneOp`, `Matrix.ultrametric_gerzon_bound`,
  `Matrix.ultrametric_gerzon_bound_real`.

## Source correspondence

Anchored to `P-ADIC_EQUIANGULAR.tex` (Section 2, lines 149–366,
including the concluding remark on line 366 replacing $\mathbb{Q}_p$ by any non-Archimedean field):
- `\label{EL}`, Observations 1–2, and `\label{PE}` (lines 149–210, 366):
  `Matrix.IsUltrametricTightFrame`,
  `Matrix.IsUltrametricTightFrame.exists_conj_diagonal_and_trace_eq`,
  `Matrix.IsUltrametricEquiangularLines`,
  `Matrix.IsUltrametricEquiangularLines.vanLintSeidel_bound`,
  `Matrix.IsUltrametricEquiangularLines.vanLintSeidel_of_norm_le`,
  `Matrix.IsUltrametricEquiangularLines.vanLintSeidel_of_norm_ge`.
- Tight-frame corollaries and general Welch bounds (lines 211–244, 281–313, 366):
  `Matrix.ultrametric_welch_bound`, `Matrix.ultrametric_vanLintSeidel_bound`,
  `Matrix.ultrametric_vanLintSeidel_of_le`, `Matrix.ultrametric_vanLintSeidel_of_ge`,
  `Matrix.isUltrametricEquiangularLines_of_tightFrame`,
  `Matrix.ultrametric_vanLintSeidel_of_tightFrame`, `Matrix.ultrametric_unit_welch_bound`,
  `Matrix.ultrametric_unit_welch_bound_of_one_lt`,
  `Matrix.isUltrametricScaledEquiangularLines_of_tightFrame`,
  `Matrix.ultrametric_scaledVanLintSeidel_of_tightFrame`,
  `Matrix.ultrametric_scaledWelch_bound`, `Matrix.ultrametric_scaledWelch_bound_of_one_lt`.
- `\label{A}` and scaled relative bounds (lines 246–280, 366):
  `Matrix.IsUltrametricScaledEquiangularLines`,
  `Matrix.isUltrametricScaledEquiangularLines_one_iff`,
  `Matrix.IsUltrametricScaledEquiangularLines.vanLintSeidel_bound`,
  `Matrix.IsUltrametricScaledEquiangularLines.vanLintSeidel_of_norm_le`,
  `Matrix.IsUltrametricScaledEquiangularLines.vanLintSeidel_of_norm_ge`.
- `\label{PGERZON}` (lines 324–366): `Matrix.linearIndependent_rankOneOp`,
  `Matrix.ultrametric_gerzon_bound`, `Matrix.ultrametric_gerzon_bound_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00810

namespace Matrix

open _root_.Matrix

private lemma max'_insert_image_eq_max_sup' {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).offDiag.Nonempty) (x : ℝ) (f : Fin n × Fin n → ℝ) :
    (insert x (Finset.univ.offDiag.image f)).max' (Finset.insert_nonempty _ _) =
      max x (Finset.univ.offDiag.sup' hne f) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (max_le ?_ ?_)
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_max_left _ _
    · obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.mp hy'
      exact (Finset.le_sup' f hjk).trans (le_max_right _ _)
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · exact Finset.sup'_le _ _ fun jk hjk ↦
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hjk))

/-! ### Non-Archimedean tight frames and equiangular line definitions -/

section UltrametricDefs

/-- Ultrametric tight frame `τ : Fin n → Fin d → K` over a field `K`: there exists a nonzero scalar
`b : K` such that `∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x` for all `x`. -/
def IsUltrametricTightFrame {K : Type*} [Field K] {d n : ℕ} (τ : Fin n → Fin d → K) : Prop :=
  ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x

/-- Definitional expansion of `Matrix.IsUltrametricTightFrame`. -/
theorem isUltrametricTightFrame_def {K : Type*} [Field K] {d n : ℕ} (τ : Fin n → Fin d → K) :
    IsUltrametricTightFrame τ =
      ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x := rfl

/-- Characterization of `Matrix.IsUltrametricTightFrame` via existence of a nonzero frame scalar. -/
@[simp, grind =]
theorem isUltrametricTightFrame_iff {K : Type*} [Field K] {d n : ℕ} {τ : Fin n → Fin d → K} :
    IsUltrametricTightFrame τ ↔
      ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x := Iff.rfl

/-- Every tight frame over a normed field `K` has a diagonal scalar frame operator via
`LinearEquiv.refl` whose constant eigenvalue `b ≠ 0` satisfies
`‖∑ _ : Fin d, b‖ ^ 2 = ‖(d : K)‖ * ‖∑ _ : Fin d, b ^ 2‖`. -/
theorem IsUltrametricTightFrame.exists_conj_diagonal_and_trace_eq {K : Type*} [NormedField K]
    {d n : ℕ} {τ : Fin n → Fin d → K} (hτ : IsUltrametricTightFrame τ) :
    ∃ b : K, b ≠ 0 ∧
      (LinearEquiv.refl K (Fin d → K)).symm.toLinearMap ∘ₗ
          Matrix.toLin' (dotFrameMatrix τ) ∘ₗ (LinearEquiv.refl K (Fin d → K)).toLinearMap =
        Matrix.toLin' (Matrix.diagonal fun _ : Fin d ↦ b) ∧
      ‖∑ _ : Fin d, b‖ ^ 2 = ‖(d : K)‖ * ‖∑ _ : Fin d, b ^ 2‖ := by
  obtain ⟨b, hb0, hb⟩ := hτ
  have hlin := toLin'_dotFrameMatrix_eq_diagonal_of_forall hb
  refine ⟨b, hb0, LinearMap.ext fun x ↦ ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply] using DFunLike.congr_fun hlin x
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [norm_mul, mul_pow, norm_mul, norm_pow, ← mul_assoc, ← sq]

/-- System of `(γ, a)`-equiangular lines `τ : Fin n → Fin d → K` over a normed field `K`: `0 ≤ γ`,
`a ≠ 0`, `τ j ⬝ᵥ τ j = a` for all `j`, `‖τ j ⬝ᵥ τ k‖ = γ` for `j ≠ k`, and
`Matrix.toLin' (dotFrameMatrix τ)` is linearly similar over `K` to a diagonal operator with
eigenvalues `lam` satisfying `‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖`. -/
def IsUltrametricScaledEquiangularLines {K : Type*} [NormedField K]
    {d n : ℕ} (γ : ℝ) (a : K) (τ : Fin n → Fin d → K) : Prop :=
  0 ≤ γ ∧ a ≠ 0 ∧ (∀ j, τ j ⬝ᵥ τ j = a) ∧ (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
  ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
    e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
      Matrix.toLin' (Matrix.diagonal lam) ∧ ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖

/-- Definitional expansion of `Matrix.IsUltrametricScaledEquiangularLines`. -/
theorem isUltrametricScaledEquiangularLines_def {K : Type*} [NormedField K]
    {d n : ℕ} (γ : ℝ) (a : K) (τ : Fin n → Fin d → K) :
    IsUltrametricScaledEquiangularLines γ a τ =
      (0 ≤ γ ∧ a ≠ 0 ∧ (∀ j, τ j ⬝ᵥ τ j = a) ∧ (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
        e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
          Matrix.toLin' (Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖) := rfl

/-- Characterization of `Matrix.IsUltrametricScaledEquiangularLines` by its defining conditions. -/
@[simp, grind =]
theorem isUltrametricScaledEquiangularLines_iff {K : Type*} [NormedField K]
    {d n : ℕ} {γ : ℝ} {a : K} {τ : Fin n → Fin d → K} :
    IsUltrametricScaledEquiangularLines γ a τ ↔
      0 ≤ γ ∧ a ≠ 0 ∧ (∀ j, τ j ⬝ᵥ τ j = a) ∧ (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
        e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
          Matrix.toLin' (Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖ := Iff.rfl

/-- System of unit `γ`-equiangular lines `τ : Fin n → Fin d → K` over a normed field `K`: `0 ≤ γ`,
`τ j ⬝ᵥ τ j = 1` for all `j`, `‖τ j ⬝ᵥ τ k‖ = γ` for `j ≠ k`, and
`Matrix.toLin' (dotFrameMatrix τ)` is linearly similar over `K` to a diagonal operator with
eigenvalues `lam` satisfying `‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖`. -/
def IsUltrametricEquiangularLines {K : Type*} [NormedField K] {d n : ℕ}
    (γ : ℝ) (τ : Fin n → Fin d → K) : Prop :=
  0 ≤ γ ∧ (∀ j, τ j ⬝ᵥ τ j = 1) ∧ (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
  ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
    e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
      Matrix.toLin' (Matrix.diagonal lam) ∧ ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖

/-- Definitional expansion of `Matrix.IsUltrametricEquiangularLines`. -/
theorem isUltrametricEquiangularLines_def {K : Type*} [NormedField K]
    {d n : ℕ} (γ : ℝ) (τ : Fin n → Fin d → K) :
    IsUltrametricEquiangularLines γ τ =
      (0 ≤ γ ∧ (∀ j, τ j ⬝ᵥ τ j = 1) ∧ (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
        e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
          Matrix.toLin' (Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖) := rfl

/-- Characterization of `Matrix.IsUltrametricEquiangularLines` by its defining conditions. -/
@[simp, grind =]
theorem isUltrametricEquiangularLines_iff {K : Type*} [NormedField K]
    {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → K} :
    IsUltrametricEquiangularLines γ τ ↔
      0 ≤ γ ∧ (∀ j, τ j ⬝ᵥ τ j = 1) ∧ (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
        e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
          Matrix.toLin' (Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖ := Iff.rfl

/-- `(γ, 1)`-equiangular lines over a normed field `K` coincide with unit `γ`-equiangular lines
over `K`. -/
theorem isUltrametricScaledEquiangularLines_one_iff {K : Type*} [NormedField K] {d n : ℕ}
    {γ : ℝ} {τ : Fin n → Fin d → K} :
    IsUltrametricScaledEquiangularLines γ 1 τ ↔ IsUltrametricEquiangularLines γ τ := by
  simp

end UltrametricDefs

/-! ### Core ultrametric Welch and van Lint–Seidel trace-norm proof -/

section CoreUltrametricProof

variable {K I J : Type*} [NormedField K] [IsUltrametricDist K]
  [Fintype I] [DecidableEq I] [Fintype J]

/-- **Ultrametric Welch bound**: over an ultrametric normed field `K`, if `τ : J → I → K` has
constant nonzero self dot product `τ j ⬝ᵥ τ j = a` (`a ≠ 0`) and `dotFrameMatrix τ` is linearly
similar over `K` to `Matrix.diagonal lam` with
`‖∑ i, lam i‖ ^ 2 ≤ ‖(card I : K)‖ * ‖∑ i, lam i ^ 2‖`, then `‖(card J : K)‖ ^ 2` is bounded by
`‖(card I : K)‖` times the maximum of `‖(card J : K)‖` and all off-diagonal ratios
`‖τ j ⬝ᵥ τ k‖ ^ 2 / ‖a ^ 2‖` (`j ≠ k`). -/
theorem ultrametric_welch_bound {τ : J → I → K} {a : K} (ha : a ≠ 0)
    (hdiag : ∀ j, τ j ⬝ᵥ τ j = a)
    (hspec : ∃ (e : (I → K) ≃ₗ[K] (I → K)) (lam : I → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧
      ‖∑ i : I, lam i‖ ^ 2 ≤ ‖(Fintype.card I : K)‖ * ‖∑ i : I, lam i ^ 2‖) :
    ‖(Fintype.card J : K)‖ ^ 2 ≤
      ‖(Fintype.card I : K)‖ *
        (insert ‖(Fintype.card J : K)‖
          (Finset.univ.offDiag.image fun jk : J × J ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖)).max'
          (Finset.insert_nonempty _ _) := by
  obtain ⟨e, lam, hconj, hlam_ineq⟩ := hspec
  let Sset : Finset ℝ := insert ‖(Fintype.card J : K)‖
    (Finset.univ.offDiag.image fun jk : J × J ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖)
  let M : ℝ := Sset.max' (Finset.insert_nonempty _ _)
  have hcard_le_M : ‖(Fintype.card J : K)‖ ≤ M :=
    Finset.le_max' Sset _ (Finset.mem_insert_self _ _)
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans hcard_le_M
  have ha2_pos : 0 < ‖a ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ha)
  have hsum_lam : ∑ i : I, lam i = (Fintype.card J : K) * a := by
    rw [← trace_eq_sum_of_toLin'_conj_diagonal hconj, trace_dotFrameMatrix]
    simp [hdiag]
  have hsum_lam_sq : ∑ i : I, lam i ^ 2 =
      (Fintype.card J : K) * a ^ 2 +
        ∑ jk ∈ (Finset.univ : Finset J).offDiag, (τ jk.1 ⬝ᵥ τ jk.2) ^ 2 := by
    classical
    rw [← trace_mul_self_eq_sum_sq_of_toLin'_conj_diagonal hconj, trace_dotFrameMatrix_mul_self,
      ← Finset.sum_product']
    change ∑ jk ∈ (Finset.univ : Finset J) ×ˢ Finset.univ, (τ jk.1 ⬝ᵥ τ jk.2) ^ 2 = _
    rw [← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset J))]
    congr 1
    rw [Finset.sum_diag]
    simp [hdiag]
  have hdiag_norm : ‖(Fintype.card J : K) * a ^ 2‖ ≤ M * ‖a ^ 2‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcard_le_M ha2_pos.le
  have hoff_norm : ‖∑ jk ∈ (Finset.univ : Finset J).offDiag, (τ jk.1 ⬝ᵥ τ jk.2) ^ 2‖ ≤
      M * ‖a ^ 2‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM_nonneg ha2_pos.le) fun jk hjk ↦ ?_
    have hmem : ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖ ∈ Sset :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hjk)
    have hle : ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖ ≤ M := Finset.le_max' Sset _ hmem
    rw [norm_pow]
    exact (div_le_iff₀ ha2_pos).mp hle
  have htr2_norm : ‖∑ i : I, lam i ^ 2‖ ≤ M * ‖a ^ 2‖ := by
    rw [hsum_lam_sq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiag_norm hoff_norm)
  have hlhs_eq : ‖∑ i : I, lam i‖ ^ 2 = ‖(Fintype.card J : K)‖ ^ 2 * ‖a ^ 2‖ := by
    rw [hsum_lam, norm_mul, mul_pow, norm_pow]
  have hmul_le : ‖(Fintype.card J : K)‖ ^ 2 * ‖a ^ 2‖ ≤ (‖(Fintype.card I : K)‖ * M) * ‖a ^ 2‖ :=
    calc ‖(Fintype.card J : K)‖ ^ 2 * ‖a ^ 2‖ = ‖∑ i : I, lam i‖ ^ 2 := hlhs_eq.symm
      _ ≤ ‖(Fintype.card I : K)‖ * ‖∑ i : I, lam i ^ 2‖ := hlam_ineq
      _ ≤ ‖(Fintype.card I : K)‖ * (M * ‖a ^ 2‖) :=
          mul_le_mul_of_nonneg_left htr2_norm (norm_nonneg _)
      _ = (‖(Fintype.card I : K)‖ * M) * ‖a ^ 2‖ := (mul_assoc _ _ _).symm
  exact le_of_mul_le_mul_right hmul_le ha2_pos

/-- **Ultrametric van Lint–Seidel relative bound**: under the hypotheses of
`Matrix.ultrametric_welch_bound`, if `‖τ j ⬝ᵥ τ k‖ = γ` for all distinct `j ≠ k`, then
`‖(card J : K)‖ ^ 2 ≤ ‖(card I : K)‖ * max ‖(card J : K)‖ (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem ultrametric_vanLintSeidel_bound {τ : J → I → K} {a : K} {γ : ℝ} (ha : a ≠ 0)
    (hdiag : ∀ j, τ j ⬝ᵥ τ j = a) (hoff : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (hspec : ∃ (e : (I → K) ≃ₗ[K] (I → K)) (lam : I → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧
      ‖∑ i : I, lam i‖ ^ 2 ≤ ‖(Fintype.card I : K)‖ * ‖∑ i : I, lam i ^ 2‖) :
    ‖(Fintype.card J : K)‖ ^ 2 ≤
      ‖(Fintype.card I : K)‖ * max ‖(Fintype.card J : K)‖ (γ ^ 2 / ‖a ^ 2‖) := by
  refine (ultrametric_welch_bound ha hdiag hspec).trans
    (mul_le_mul_of_nonneg_left (Finset.max'_le _ _ _ fun x hx ↦ ?_) (norm_nonneg _))
  rcases Finset.mem_insert.mp hx with rfl | hx_off
  · exact le_max_left _ _
  · obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.mp hx_off
    rw [hoff jk.1 jk.2 (Finset.mem_offDiag.mp hjk).2.2]
    exact le_max_right _ _

/-- **Ultrametric van Lint–Seidel bound (large-coherence regime)**: when
`‖a ^ 2 * (Fintype.card J : K)‖ ≤ γ ^ 2`, one has
`‖(Fintype.card J : K)‖ ^ 2 ≤ ‖(Fintype.card I : K)‖ * (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem ultrametric_vanLintSeidel_of_le {τ : J → I → K} {a : K} {γ : ℝ} (ha : a ≠ 0)
    (hdiag : ∀ j, τ j ⬝ᵥ τ j = a) (hoff : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (hspec : ∃ (e : (I → K) ≃ₗ[K] (I → K)) (lam : I → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧
      ‖∑ i : I, lam i‖ ^ 2 ≤ ‖(Fintype.card I : K)‖ * ‖∑ i : I, lam i ^ 2‖)
    (hle : ‖a ^ 2 * (Fintype.card J : K)‖ ≤ γ ^ 2) :
    ‖(Fintype.card J : K)‖ ^ 2 ≤ ‖(Fintype.card I : K)‖ * (γ ^ 2 / ‖a ^ 2‖) := by
  have ha2_pos : 0 < ‖a ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ha)
  have hcard_le : ‖(Fintype.card J : K)‖ ≤ γ ^ 2 / ‖a ^ 2‖ := by
    rw [le_div_iff₀ ha2_pos, mul_comm, ← norm_mul]
    exact hle
  simpa only [max_eq_right hcard_le] using ultrametric_vanLintSeidel_bound ha hdiag hoff hspec

/-- **Ultrametric van Lint–Seidel bound (small-coherence regime)**: when
`γ ^ 2 ≤ ‖a ^ 2 * (Fintype.card J : K)‖`, one has
`‖(Fintype.card J : K)‖ ≤ ‖(Fintype.card I : K)‖`. -/
theorem ultrametric_vanLintSeidel_of_ge {τ : J → I → K} {a : K} {γ : ℝ} (ha : a ≠ 0)
    (hdiag : ∀ j, τ j ⬝ᵥ τ j = a) (hoff : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (hspec : ∃ (e : (I → K) ≃ₗ[K] (I → K)) (lam : I → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧
      ‖∑ i : I, lam i‖ ^ 2 ≤ ‖(Fintype.card I : K)‖ * ‖∑ i : I, lam i ^ 2‖)
    (hge : γ ^ 2 ≤ ‖a ^ 2 * (Fintype.card J : K)‖) :
    ‖(Fintype.card J : K)‖ ≤ ‖(Fintype.card I : K)‖ := by
  have ha2_pos : 0 < ‖a ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ha)
  have hdiv_le : γ ^ 2 / ‖a ^ 2‖ ≤ ‖(Fintype.card J : K)‖ := by
    rw [div_le_iff₀ ha2_pos, mul_comm, ← norm_mul]
    exact hge
  have hsq : ‖(Fintype.card J : K)‖ ^ 2 ≤
      ‖(Fintype.card I : K)‖ * ‖(Fintype.card J : K)‖ := by
    simpa only [max_eq_left hdiv_le] using ultrametric_vanLintSeidel_bound ha hdiag hoff hspec
  rcases eq_or_lt_of_le (norm_nonneg (Fintype.card J : K)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos

end CoreUltrametricProof

/-! ### API projections and ultrametric equiangular / Welch theorems on `Fin d` -/

namespace IsUltrametricScaledEquiangularLines

section Projections

variable {K : Type*} [NormedField K] {d n : ℕ} {γ : ℝ} {a : K} {τ : Fin n → Fin d → K}

/-- Nonnegativity `0 ≤ γ` of the common off-diagonal coherence parameter. -/
theorem nonneg (hτ : IsUltrametricScaledEquiangularLines γ a τ) : 0 ≤ γ := hτ.1

/-- Non-vanishing `a ≠ 0` of the common self dot-product scalar. -/
theorem a_ne_zero (hτ : IsUltrametricScaledEquiangularLines γ a τ) : a ≠ 0 := hτ.2.1

/-- Strict positivity `0 < ‖a ^ 2‖` of the denominator in the scaled ultrametric relative bound. -/
theorem norm_sq_a_pos (hτ : IsUltrametricScaledEquiangularLines γ a τ) : 0 < ‖a ^ 2‖ :=
  norm_pos_iff.mpr (pow_ne_zero 2 hτ.a_ne_zero)

/-- Every vector `τ j` in a `(γ, a)`-equiangular system satisfies `τ j ⬝ᵥ τ j = a`. -/
theorem dotProduct_self (hτ : IsUltrametricScaledEquiangularLines γ a τ) (j : Fin n) :
    τ j ⬝ᵥ τ j = a := hτ.2.2.1 j

/-- Distinct vectors `τ j` and `τ k` (`j ≠ k`) have dot-product norm `‖τ j ⬝ᵥ τ k‖ = γ`. -/
theorem norm_dotProduct_of_ne (hτ : IsUltrametricScaledEquiangularLines γ a τ) {j k : Fin n}
    (hjk : j ≠ k) : ‖τ j ⬝ᵥ τ k‖ = γ := hτ.2.2.2.1 j k hjk

/-- Diagonalizability and eigenvalue-sum inequality for `Matrix.toLin' (dotFrameMatrix τ)`. -/
theorem exists_conj_diagonal (hτ : IsUltrametricScaledEquiangularLines γ a τ) :
    ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧
      ‖∑ j : Fin d, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j : Fin d, lam j ^ 2‖ := hτ.2.2.2.2

end Projections

section Bounds

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {d n : ℕ} {γ : ℝ} {a : K} {τ : Fin n → Fin d → K}

/-- **Scaled ultrametric van Lint–Seidel relative bound**: for any `(γ, a)`-equiangular system
`τ : Fin n → Fin d → K` over an ultrametric normed field `K`,
`‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem vanLintSeidel_bound (hτ : IsUltrametricScaledEquiangularLines γ a τ) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2 / ‖a ^ 2‖) := by
  simpa only [Fintype.card_fin] using ultrametric_vanLintSeidel_bound hτ.a_ne_zero
    hτ.dotProduct_self (fun j k hjk ↦ hτ.norm_dotProduct_of_ne hjk)
    (by simpa only [Fintype.card_fin] using hτ.exists_conj_diagonal)

/-- **Scaled ultrametric van Lint–Seidel bound (large-coherence regime)**: when
`‖a ^ 2 * (n : K)‖ ≤ γ ^ 2`, one has `‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem vanLintSeidel_of_norm_le (hτ : IsUltrametricScaledEquiangularLines γ a τ)
    (hn : ‖a ^ 2 * (n : K)‖ ≤ γ ^ 2) : ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * (γ ^ 2 / ‖a ^ 2‖) := by
  simpa only [Fintype.card_fin] using ultrametric_vanLintSeidel_of_le hτ.a_ne_zero
    hτ.dotProduct_self (fun j k hjk ↦ hτ.norm_dotProduct_of_ne hjk)
    (by simpa only [Fintype.card_fin] using hτ.exists_conj_diagonal)
    (by simpa only [Fintype.card_fin] using hn)

/-- **Scaled ultrametric van Lint–Seidel bound (small-coherence regime)**: when
`γ ^ 2 ≤ ‖a ^ 2 * (n : K)‖`, one has `‖(n : K)‖ ≤ ‖(d : K)‖`. -/
theorem vanLintSeidel_of_norm_ge (hτ : IsUltrametricScaledEquiangularLines γ a τ)
    (hn : γ ^ 2 ≤ ‖a ^ 2 * (n : K)‖) : ‖(n : K)‖ ≤ ‖(d : K)‖ := by
  simpa only [Fintype.card_fin] using ultrametric_vanLintSeidel_of_ge hτ.a_ne_zero
    hτ.dotProduct_self (fun j k hjk ↦ hτ.norm_dotProduct_of_ne hjk)
    (by simpa only [Fintype.card_fin] using hτ.exists_conj_diagonal)
    (by simpa only [Fintype.card_fin] using hn)

end Bounds

end IsUltrametricScaledEquiangularLines

namespace IsUltrametricEquiangularLines

section Projections

variable {K : Type*} [NormedField K] {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → K}

/-- Nonnegativity `0 ≤ γ` of the common off-diagonal coherence parameter. -/
theorem nonneg (hτ : IsUltrametricEquiangularLines γ τ) : 0 ≤ γ := hτ.1

/-- Every vector `τ j` in a unit `γ`-equiangular system satisfies `τ j ⬝ᵥ τ j = 1`. -/
theorem dotProduct_self (hτ : IsUltrametricEquiangularLines γ τ) (j : Fin n) : τ j ⬝ᵥ τ j = 1 :=
  hτ.2.1 j

/-- Distinct vectors `τ j` and `τ k` (`j ≠ k`) have dot-product norm `‖τ j ⬝ᵥ τ k‖ = γ`. -/
theorem norm_dotProduct_of_ne (hτ : IsUltrametricEquiangularLines γ τ) {j k : Fin n}
    (hjk : j ≠ k) : ‖τ j ⬝ᵥ τ k‖ = γ := hτ.2.2.1 j k hjk

/-- Diagonalizability and eigenvalue-sum inequality for `Matrix.toLin' (dotFrameMatrix τ)`. -/
theorem exists_conj_diagonal (hτ : IsUltrametricEquiangularLines γ τ) :
    ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧
      ‖∑ j : Fin d, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j : Fin d, lam j ^ 2‖ := hτ.2.2.2

/-- Every unit `γ`-equiangular system over `K` is a `(γ, 1)`-equiangular system over `K`. -/
theorem toScaled (hτ : IsUltrametricEquiangularLines γ τ) :
    IsUltrametricScaledEquiangularLines γ 1 τ :=
  isUltrametricScaledEquiangularLines_one_iff.mpr hτ

end Projections

section Bounds

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → K}

/-- **Ultrametric van Lint–Seidel relative bound**: for any unit `γ`-equiangular system
`τ : Fin n → Fin d → K` over an ultrametric normed field `K`,
`‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2)`. -/
theorem vanLintSeidel_bound (hτ : IsUltrametricEquiangularLines γ τ) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2) := by
  simpa only [one_pow, norm_one, div_one] using hτ.toScaled.vanLintSeidel_bound

/-- **Ultrametric van Lint–Seidel bound (large-coherence regime)**: when `‖(n : K)‖ ≤ γ ^ 2`, one
has `‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * γ ^ 2`. -/
theorem vanLintSeidel_of_norm_le (hτ : IsUltrametricEquiangularLines γ τ)
    (hn : ‖(n : K)‖ ≤ γ ^ 2) : ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * γ ^ 2 := by
  simpa only [one_pow, norm_one, div_one] using
    hτ.toScaled.vanLintSeidel_of_norm_le (by simpa only [one_pow, one_mul] using hn)

/-- **Ultrametric van Lint–Seidel bound (small-coherence regime)**: when `γ ^ 2 ≤ ‖(n : K)‖`, one
has `‖(n : K)‖ ≤ ‖(d : K)‖`. -/
theorem vanLintSeidel_of_norm_ge (hτ : IsUltrametricEquiangularLines γ τ)
    (hn : γ ^ 2 ≤ ‖(n : K)‖) : ‖(n : K)‖ ≤ ‖(d : K)‖ :=
  hτ.toScaled.vanLintSeidel_of_norm_ge (by simpa only [one_pow, one_mul] using hn)

end Bounds

end IsUltrametricEquiangularLines

section TightFrameLift

variable {K : Type*} [NormedField K]

/-- Any collection `τ : Fin n → Fin d → K` over a normed field `K` with constant nonzero self dot
product `a`, off-diagonal dot-product norm `γ ≥ 0`, and scalar tight-frame identity
`b • x = ∑ j, (x ⬝ᵥ τ j) • τ j` (`b ≠ 0`) is `(γ, a)`-equiangular. -/
theorem isUltrametricScaledEquiangularLines_of_tightFrame {d n : ℕ} {γ : ℝ} {a : K}
    {τ : Fin n → Fin d → K} (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a) (hγ : 0 ≤ γ)
    (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    IsUltrametricScaledEquiangularLines γ a τ := by
  obtain ⟨b, hb0, hbx⟩ := h3
  have htf : IsUltrametricTightFrame τ := ⟨b, hb0, fun x ↦ (hbx x).symm⟩
  obtain ⟨b', _, hconj, htr⟩ := htf.exists_conj_diagonal_and_trace_eq
  exact ⟨hγ, ha, h1, h2, LinearEquiv.refl K (Fin d → K), fun _ ↦ b', hconj, htr.le⟩

/-- Any tight frame `τ : Fin n → Fin d → K` over a normed field `K` with unit self dot product
`τ j ⬝ᵥ τ j = 1` and off-diagonal dot-product norm `γ ≥ 0` forms unit `γ`-equiangular lines. -/
theorem isUltrametricEquiangularLines_of_tightFrame {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → K}
    (h1 : ∀ j, τ j ⬝ᵥ τ j = 1) (hγ : 0 ≤ γ) (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    IsUltrametricEquiangularLines γ τ :=
  isUltrametricScaledEquiangularLines_one_iff.mp
    (isUltrametricScaledEquiangularLines_of_tightFrame one_ne_zero h1 hγ h2 h3)

end TightFrameLift

section UltrametricCorollariesAndWelch

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **Scaled ultrametric van Lint–Seidel bound for tight frames**: any tight frame
`τ : Fin n → Fin d → K` with `τ j ⬝ᵥ τ j = a ≠ 0` and off-diagonal dot-product norm `γ ≥ 0`
satisfies `‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem ultrametric_scaledVanLintSeidel_of_tightFrame {d n : ℕ} {γ : ℝ} {a : K}
    {τ : Fin n → Fin d → K} (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a) (hγ : 0 ≤ γ)
    (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2 / ‖a ^ 2‖) :=
  (isUltrametricScaledEquiangularLines_of_tightFrame ha h1 hγ h2 h3).vanLintSeidel_bound

/-- **Ultrametric van Lint–Seidel bound for unit tight frames**: any unit-dot-product tight frame
`τ : Fin n → Fin d → K` with off-diagonal dot-product norm `γ ≥ 0` satisfies
`‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2)`. -/
theorem ultrametric_vanLintSeidel_of_tightFrame {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → K}
    (h1 : ∀ j, τ j ⬝ᵥ τ j = 1) (hγ : 0 ≤ γ) (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖ (γ ^ 2) :=
  (isUltrametricEquiangularLines_of_tightFrame h1 hγ h2 h3).vanLintSeidel_bound

/-- **Scaled general ultrametric Welch bound** on `Fin n → Fin d → K` over an ultrametric normed
field `K`, valid unconditionally for all `n : ℕ`. -/
theorem ultrametric_scaledWelch_bound {d n : ℕ} {a : K} {τ : Fin n → Fin d → K} (ha : a ≠ 0)
    (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧ ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * (insert ‖(n : K)‖ (Finset.univ.offDiag.image fun jk ↦
      ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖)).max' (Finset.insert_nonempty _ _) := by
  simpa only [Fintype.card_fin] using
    ultrametric_welch_bound ha h1 (by simpa only [Fintype.card_fin] using h2)

/-- **Scaled general ultrametric Welch bound for `1 < n`** on `Fin n → Fin d → K`, expressed with
binary `max` and the nonempty off-diagonal `Finset.sup'`. -/
theorem ultrametric_scaledWelch_bound_of_one_lt {d n : ℕ} {a : K} {τ : Fin n → Fin d → K}
    (hn : 1 < n) (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧ ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖
      (Finset.univ.offDiag.sup' ⟨(⟨0, by omega⟩, ⟨1, hn⟩), by simp [Fin.ext_iff]⟩
        fun jk : Fin n × Fin n ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖) :=
  (ultrametric_scaledWelch_bound ha h1 h2).trans_eq
    (congrArg (‖(d : K)‖ * ·) (max'_insert_image_eq_max_sup' _ _ _))

/-- **Unit general ultrametric Welch bound** on `Fin n → Fin d → K` over an ultrametric normed
field `K`, valid unconditionally for all `n : ℕ`. -/
theorem ultrametric_unit_welch_bound {d n : ℕ} {τ : Fin n → Fin d → K} (h1 : ∀ j, τ j ⬝ᵥ τ j = 1)
    (h2 : ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧ ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * (insert ‖(n : K)‖ (Finset.univ.offDiag.image fun jk ↦
      ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2)).max' (Finset.insert_nonempty _ _) := by
  simpa only [one_pow, norm_one, div_one] using
    ultrametric_scaledWelch_bound (a := (1 : K)) one_ne_zero h1 h2

/-- **Unit general ultrametric Welch bound for `1 < n`** on `Fin n → Fin d → K`, expressed with
binary `max` and the nonempty off-diagonal `Finset.sup'`. -/
theorem ultrametric_unit_welch_bound_of_one_lt {d n : ℕ} {τ : Fin n → Fin d → K} (hn : 1 < n)
    (h1 : ∀ j, τ j ⬝ᵥ τ j = 1)
    (h2 : ∃ (e : (Fin d → K) ≃ₗ[K] (Fin d → K)) (lam : Fin d → K),
      e.symm.toLinearMap ∘ₗ Matrix.toLin' (dotFrameMatrix τ) ∘ₗ e.toLinearMap =
        Matrix.toLin' (Matrix.diagonal lam) ∧ ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : K)‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : K)‖ ^ 2 ≤ ‖(d : K)‖ * max ‖(n : K)‖
      (Finset.univ.offDiag.sup' ⟨(⟨0, by omega⟩, ⟨1, hn⟩), by simp [Fin.ext_iff]⟩
        fun jk : Fin n × Fin n ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2) :=
  (ultrametric_unit_welch_bound h1 h2).trans_eq
    (congrArg (‖(d : K)‖ * ·) (max'_insert_image_eq_max_sup' _ _ _))

end UltrametricCorollariesAndWelch

/-! ### Operator-trace proof of the non-Archimedean Gerzon bound -/

section UltrametricGerzon

/-- **Linear independence of rank-one operators `τ j ⊗ τ j`**: over any commutative integral
domain `R`, if `τ : J → I → R` satisfies `τ j ⬝ᵥ τ j = a ≠ 0` for all `j` and
`(τ j ⬝ᵥ τ k) ^ 2 = b ≠ a ^ 2` for all `j ≠ k`, then the rank-one endomorphisms
`j ↦ rankOneOp (τ j)` on `I → R` are `R`-linearly independent. -/
theorem linearIndependent_rankOneOp {R I J : Type*} [CommRing R] [IsDomain R] [Fintype I]
    [DecidableEq I] {τ : J → I → R} {a b : R} (ha : a ≠ 0)
    (h1 : ∀ j, τ j ⬝ᵥ τ j = a) (h2 : ∀ j k, j ≠ k → (τ j ⬝ᵥ τ k) ^ 2 = b) (h3 : a ^ 2 ≠ b) :
    LinearIndependent R (fun j : J ↦ rankOneOp (τ j)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  have htr₁ : LinearMap.trace R (I → R) (∑ j ∈ s, c j • rankOneOp (τ j)) = 0 := by simp [hc]
  rw [map_sum] at htr₁
  have hsum_a : (∑ j ∈ s, c j) * a = 0 := by
    calc (∑ j ∈ s, c j) * a = ∑ j ∈ s, c j * (τ j ⬝ᵥ τ j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [h1 j]
      _ = ∑ j ∈ s, LinearMap.trace R (I → R) (c j • rankOneOp (τ j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, trace_rankOneOp, smul_eq_mul]
      _ = 0 := htr₁
  have hsum_c : ∑ j ∈ s, c j = 0 := (mul_eq_zero.mp hsum_a).resolve_right ha
  intro k hk
  have htr₂ : LinearMap.trace R (I → R)
      ((∑ j ∈ s, c j • rankOneOp (τ j)) ∘ₗ rankOneOp (τ k)) = 0 := by simp [hc]
  have hcomp : (∑ j ∈ s, c j • rankOneOp (τ j)) ∘ₗ rankOneOp (τ k) =
      ∑ j ∈ s, (c j • rankOneOp (τ j)) ∘ₗ rankOneOp (τ k) := by
    ext x
    simp
  rw [hcomp, map_sum] at htr₂
  have hterm (j : J) : LinearMap.trace R (I → R) ((c j • rankOneOp (τ j)) ∘ₗ rankOneOp (τ k)) =
      c j * b + if j = k then c j * (a ^ 2 - b) else 0 := by
    rw [LinearMap.smul_comp, map_smul, trace_rankOneOp_comp, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [h1 j]; ring
    · simp [hjk, h2 j k hjk]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_c, zero_mul, zero_add] at htr₂
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hks ↦ (hks hk).elim)] at htr₂
  simp only [↓reduceIte] at htr₂
  exact (mul_eq_zero.mp htr₂).resolve_right (sub_ne_zero.mpr h3)

/-- **Non-Archimedean Gerzon bound**: over any field `K` (and in particular any ultrametric normed
field), if `τ : Fin n → Fin d → K` satisfies `τ j ⬝ᵥ τ j = a ≠ 0` for all `j` and
`(τ j ⬝ᵥ τ k) ^ 2 = b ≠ a ^ 2` for all `j ≠ k`, then `n ≤ d * (d + 1) / 2`, proved by mapping the
linearly independent operators `rankOneOp (τ j)` to their standard-basis symmetric matrices in
`selfAdjointMatricesSubmodule (1 : Matrix (Fin d) (Fin d) K)`. -/
theorem ultrametric_gerzon_bound {K : Type*} [Field K] {d n : ℕ} {τ : Fin n → Fin d → K}
    {a b : K} (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∀ j k, j ≠ k → (τ j ⬝ᵥ τ k) ^ 2 = b) (h3 : a ^ 2 ≠ b) : n ≤ d * (d + 1) / 2 := by
  have hli_op := linearIndependent_rankOneOp ha h1 h2 h3
  have hli_mat : LinearIndependent K (fun j : Fin n ↦ LinearMap.toMatrix' (rankOneOp (τ j))) :=
    (LinearMap.toMatrix' : ((Fin d → K) →ₗ[K] Fin d → K) ≃ₗ[K]
      _root_.Matrix (Fin d) (Fin d) K).toLinearMap.linearIndependent_iff_of_injOn
      LinearMap.toMatrix'.injective.injOn |>.mpr hli_op
  let f : Fin n → selfAdjointMatricesSubmodule (1 : _root_.Matrix (Fin d) (Fin d) K) :=
    fun j ↦ ⟨LinearMap.toMatrix' (rankOneOp (τ j)), by
      rw [toMatrix'_rankOneOp]
      exact Matrix.vecMulVec_self_mem_selfAdjointMatricesSubmodule_one (τ j)⟩
  have hli_sym : LinearIndependent K f :=
    LinearIndependent.of_comp
      (selfAdjointMatricesSubmodule (1 : _root_.Matrix (Fin d) (Fin d) K)).subtype hli_mat
  simpa only [Matrix.finrank_selfAdjointMatricesSubmodule_one, Fintype.card_fin] using
    hli_sym.fintype_card_le_finrank

/-- Exact `ℝ`-valued form of `Matrix.ultrametric_gerzon_bound`, confirming zero `ℕ`-division
truncation since `d * (d + 1)` is always even. -/
theorem ultrametric_gerzon_bound_real {K : Type*} [Field K] {d n : ℕ} {τ : Fin n → Fin d → K}
    {a b : K} (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∀ j k, j ≠ k → (τ j ⬝ᵥ τ k) ^ 2 = b) (h3 : a ^ 2 ≠ b) :
    (n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  have hnat : n * 2 ≤ d * (d + 1) := by
    have hle := ultrametric_gerzon_bound ha h1 h2 h3
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self d)
    omega
  have hreal : (n : ℝ) * 2 ≤ (d : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hnat
  linarith

end UltrametricGerzon

end Matrix

end Papers.arxiv_2408_00810
