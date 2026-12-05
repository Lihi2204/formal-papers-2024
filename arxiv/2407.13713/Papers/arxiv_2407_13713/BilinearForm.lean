module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, Tanusri Senapati, Debmalya
   Sain, "Orthogonality of bilinear forms and application to matrices", arXiv:2407.13713v1,
   https://arxiv.org/abs/2407.13713v1, DOI: https://doi.org/10.1016/j.laa.2020.12.032. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BilinearOrthogonality
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2407_13713.FunctionSpace

/-!
# Birkhoff--James Orthogonality of Bilinear Forms and the Matrix Bhatia--Šemrl Theorem

This module formalizes Section 1 (`(\ref{presentation})`) and Section 2 (Proposition
`\ref{preliminary}` through Theorem `\ref{BhatiaSemrl}`) of Saikat Roy, Tanusri Senapati, and
Debmalya Sain, *Orthogonality of bilinear forms and application to matrices*
(`main.tex`, lines 93--102 and 200--235). Following the paper's
proof architecture directly, `Theorem \ref{Bilinearform}` is proved first via sphere-product
restrictions (reducing `H₁` to a finite-dimensional subspace when `H₁` is not assumed proper),
`Theorem \ref{realcontinuity}`, Sain--Paul connectedness (`\cite{SP}` via
`eq_pair_or_isConnected_normAttainmentSet_of_properSpace`) on the sheet `W₁ ⊆ M_{T_A}`, and
`Theorem \ref{componentcontinuity}`; then `Theorem \ref{BhatiaSemrl}` is deduced as an application
of `Theorem \ref{Bilinearform}`.

## Main declarations

* `Papers.«arxiv-2407.13713».ContinuousLinearMap.toSesqForm_add_smul`,
  `Papers.«arxiv-2407.13713».ContinuousLinearMap.norm_toSesqForm_eq_opNorm`,
  `Papers.«arxiv-2407.13713».ContinuousLinearMap.norm_restrictSphereProd_toSesqForm`,
  `Papers.«arxiv-2407.13713».ContinuousLinearMap.bilinNormAttainmentSet_toSesqForm_of_ne_zero`:
  linearity, operator/sphere-supremum norm preservation, and norm-attainment set of the real
  bilinear form `ContinuousLinearMap.toSesqForm A`.
* `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.isBirkhoffOrthogonal_toSesqForm_iff_exists_zero`,
  `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.isBirkhoffOrthogonal_bilinForm_iff_exists_zero`, and
  `Papers.«arxiv-2407.13713».ContinuousLinearMap.isBirkhoffOrthogonal_zero_id_bilin_real`:
  Birkhoff--James orthogonality characterization for represented and general bounded real bilinear
  forms via vanishing on `bilinNormAttainmentSet`, plus the `Φ = 0` sharpness witness.
* `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.hilbert_isBirkhoffOrthogonal_iff_exists_unit_inner_eq_zero`:
  real Hilbert-space Bhatia--Šemrl theorem deduced from
  `isBirkhoffOrthogonal_toSesqForm_iff_exists_zero`.
* `Papers.«arxiv-2407.13713».Matrix.isBirkhoffOrthogonal_iff_toEuclideanCLM`,
  `Papers.«arxiv-2407.13713».Matrix.isBirkhoffOrthogonal_iff_exists_mulVec_dotProduct_eq_zero`, and
  `Papers.«arxiv-2407.13713».Matrix.finZero_matrix_bhatiaSemrl_counterexample`:
  matrix Bhatia--Šemrl theorem in the `L2Operator` norm under the sharp `[NeZero n]` hypothesis,
  together with the `n = 0` sharpness counterexample.
* `Papers.«arxiv-2407.13713».Matrix.finTwo_nonsymm_bhatiaSemrl_and_bilin_witness`:
  joint non-degenerate `2 × 2` full-rank non-symmetric witness exercising both the matrix
  Bhatia--Šemrl characterization and bilinear-form orthogonality.

## Source correspondence

- Source paper: `main.tex` (Sections 1--2, lines 93--102 and
  200--235).
- `(\ref{presentation})` (lines 93--102) & `\label{preliminary}` (lines 202--207):
  - `(i)`: `Papers.«arxiv-2407.13713».ContinuousLinearMap.toSesqForm_add_smul` (omits unused
    finite-dimensionality and nonzeroness hypotheses).
  - `(ii)` and lines 98--101 sphere supremum norm:
    `Papers.«arxiv-2407.13713».ContinuousLinearMap.norm_toSesqForm_eq_opNorm` and
    `Papers.«arxiv-2407.13713».ContinuousLinearMap.norm_restrictSphereProd_toSesqForm`.
  - `(iii)`:
    `Papers.«arxiv-2407.13713».ContinuousLinearMap.bilinNormAttainmentSet_toSesqForm_of_ne_zero`
    (omits unused finite-dimensionality).
- `\label{Bilinearform}` (lines 211--221):
  `Papers.«arxiv-2407.13713».ContinuousLinearMap.isBirkhoffOrthogonal_toSesqForm_iff_exists_zero`
  and `Papers.«arxiv-2407.13713».ContinuousLinearMap.isBirkhoffOrthogonal_bilinForm_iff_exists_zero`
  (omit unused finite-dimensionality and second-argument nonzeroness hypotheses), with sharpness
  at `Φ = 0` in
  `Papers.«arxiv-2407.13713».ContinuousLinearMap.isBirkhoffOrthogonal_zero_id_bilin_real`.
- `\label{BhatiaSemrl}` (lines 223--234):
  - Operator form:
    `Papers.«arxiv-2407.13713».ContinuousLinearMap`
    `.hilbert_isBirkhoffOrthogonal_iff_exists_unit_inner_eq_zero`
    (deduced from `isBirkhoffOrthogonal_toSesqForm_iff_exists_zero`; generalizes `1 < finrank ℝ H`
    to `[ProperSpace H] [Nontrivial H]`).
  - Matrix form: `Papers.«arxiv-2407.13713».Matrix.isBirkhoffOrthogonal_iff_toEuclideanCLM` and
    `Papers.«arxiv-2407.13713».Matrix.isBirkhoffOrthogonal_iff_exists_mulVec_dotProduct_eq_zero`
    (generalizes `1 < n` to the sharp `[NeZero n]` condition), with `n = 0` sharpness in
    `Papers.«arxiv-2407.13713».Matrix.finZero_matrix_bhatiaSemrl_counterexample`.
- Non-degenerate witness:
  `Papers.«arxiv-2407.13713».Matrix.finTwo_nonsymm_bhatiaSemrl_and_bilin_witness`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2407_13713

namespace ContinuousLinearMap

/-! ### Preliminary properties of represented real bilinear forms -/

section PreliminarySeminormed

variable {H₁ H₂ : Type*}
  [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Real bilinear form association `ContinuousLinearMap.toSesqForm` is `ℝ`-linear: for bounded
operators `A, B : H₂ →L[ℝ] H₁` and `c : ℝ`, `toSesqForm A + c • toSesqForm B` coincides with
`toSesqForm (A + c • B)`. -/
theorem toSesqForm_add_smul (A B : H₂ →L[ℝ] H₁) (c : ℝ) :
    (_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) +
        c • (_root_.ContinuousLinearMap.toSesqForm B : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) =
      (_root_.ContinuousLinearMap.toSesqForm (A + c • B) : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) := by
  rw [← _root_.ContinuousLinearMap.toSesqFormₗᵢ_apply,
    ← _root_.ContinuousLinearMap.toSesqFormₗᵢ_apply,
    ← _root_.ContinuousLinearMap.toSesqFormₗᵢ_apply, map_add, map_smul]

/-- For any bounded real linear operator `A : H₂ →L[ℝ] H₁` between seminormed inner product
spaces, the operator norm of the associated real bilinear form `toSesqForm A` equals `‖A‖`. -/
theorem norm_toSesqForm_eq_opNorm (A : H₂ →L[ℝ] H₁) :
    ‖(_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ)‖ = ‖A‖ :=
  _root_.ContinuousLinearMap.norm_toSesqForm_real A

end PreliminarySeminormed

section PreliminaryProper

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [ProperSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]

/-- On proper real inner product spaces `H₁` and `H₂`, the uniform supremum norm of the unit-sphere
product restriction `(ContinuousLinearMap.toSesqForm A).restrictSphereProd` (representing
`sup_{(x, y) ∈ S_{H₁} × S_{H₂}} |⟪x, A y⟫_ℝ|`) equals the operator norm `‖A‖`. -/
theorem norm_restrictSphereProd_toSesqForm (A : H₂ →L[ℝ] H₁) :
    ‖(_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ).restrictSphereProd‖ =
      ‖A‖ := by
  rw [_root_.ContinuousLinearMap.norm_restrictSphereProd,
    _root_.ContinuousLinearMap.norm_toSesqForm_real]

end PreliminaryProper

section PreliminaryNormAttainment

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- For a nonzero bounded operator `A : H₂ →L[ℝ] H₁` between real inner product spaces, the
bilinear norm-attainment set of `ContinuousLinearMap.toSesqForm A` consists precisely of all pairs
`(± (‖A‖⁻¹ • A y), y)` with `y ∈ A.normAttainmentSet`. -/
theorem bilinNormAttainmentSet_toSesqForm_of_ne_zero {A : H₂ →L[ℝ] H₁} (hA : A ≠ 0) :
    (_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ).bilinNormAttainmentSet =
      {(x, y) : H₁ × H₂ |
        y ∈ A.normAttainmentSet ∧ (x = ‖A‖⁻¹ • A y ∨ x = -(‖A‖⁻¹ • A y))} :=
  _root_.ContinuousLinearMap.bilinNormAttainmentSet_toSesqForm_eq hA

end PreliminaryNormAttainment

/-! ### Birkhoff--James orthogonality of real bilinear forms -/

section BilinearFormOrthogonality

private lemma isBirkhoffOrthogonal_toSesqForm_iff_exists_zero_proper
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [ProperSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]
    {A : H₂ →L[ℝ] H₁} (hA : A ≠ 0) (B : H₂ →L[ℝ] H₁) :
    NormedSpace.IsBirkhoffOrthogonal ℝ
        (_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ)
        (_root_.ContinuousLinearMap.toSesqForm B : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) ↔
      ∃ p ∈ (_root_.ContinuousLinearMap.toSesqForm A :
          H₁ →L[ℝ] H₂ →L[ℝ] ℝ).bilinNormAttainmentSet,
        (_root_.ContinuousLinearMap.toSesqForm B : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) p.1 p.2 = 0 := by
  let Φ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ := _root_.ContinuousLinearMap.toSesqForm A
  let Ψ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ := _root_.ContinuousLinearMap.toSesqForm B
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    exact hA (_root_.ContinuousLinearMap.toSesqFormₗᵢ.injective
      (by simpa [_root_.ContinuousLinearMap.toSesqFormₗᵢ_apply] using h0))
  have hΦ_orth_iff : NormedSpace.IsBirkhoffOrthogonal ℝ Φ Ψ ↔
      NormedSpace.IsBirkhoffOrthogonal ℝ Φ.restrictSphereProd Ψ.restrictSphereProd := by
    simp only [NormedSpace.isBirkhoffOrthogonal_def]
    refine forall_congr' fun c ↦ ?_
    rw [← _root_.ContinuousLinearMap.norm_restrictSphereProd Φ,
      ← _root_.ContinuousLinearMap.norm_restrictSphereProd (Φ + c • Ψ),
      _root_.ContinuousLinearMap.restrictSphereProd_add,
      _root_.ContinuousLinearMap.restrictSphereProd_smul]
  have hΦ_sp_ne : Φ.restrictSphereProd ≠ 0 := by
    intro h0
    apply hΦ_ne
    rw [← norm_eq_zero, ← _root_.ContinuousLinearMap.norm_restrictSphereProd, h0, norm_zero]
  constructor
  · intro hΦΨ
    obtain ⟨p₁, hp₁, p₂, hp₂, hplus, hminus⟩ :=
      (ContinuousMap.isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus
        hΦ_sp_ne Ψ.restrictSphereProd).mp (hΦ_orth_iff.mp hΦΨ)
    let S₁ : Type _ := Metric.sphere (0 : H₁) 1
    let S₂ : Type _ := Metric.sphere (0 : H₂) 1
    have hp₁_bil : (p₁.1.1, p₁.2.1) ∈ Φ.bilinNormAttainmentSet :=
      (_root_.ContinuousLinearMap.mem_normAttainmentSet_restrictSphereProd_iff Φ).mp hp₁
    have hp₂_bil : (p₂.1.1, p₂.2.1) ∈ Φ.bilinNormAttainmentSet :=
      (_root_.ContinuousLinearMap.mem_normAttainmentSet_restrictSphereProd_iff Φ).mp hp₂
    have hp₁_mem := (bilinNormAttainmentSet_toSesqForm_of_ne_zero hA).subset hp₁_bil
    have hp₂_mem := (bilinNormAttainmentSet_toSesqForm_of_ne_zero hA).subset hp₂_bil
    dsimp only [Set.mem_ofPred_eq] at hp₁_mem hp₂_mem
    have hH₂_nt : Nontrivial H₂ := ⟨⟨p₁.2.1, 0, Metric.ne_of_mem_sphere p₁.2.2 one_ne_zero⟩⟩
    have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hp₁_pos_mul : 0 ≤ Φ p₁.1.1 p₁.2.1 * Ψ p₁.1.1 p₁.2.1 := by
      have hne : Φ.restrictSphereProd p₁ ≠ 0 := by
        intro h0
        have hn := (_root_.ContinuousMap.mem_normAttainmentSet_iff Φ.restrictSphereProd).mp hp₁
        rw [h0, norm_zero] at hn
        exact hΦ_sp_ne (norm_eq_zero.mp hn.symm)
      exact (Real.mem_birkhoffPlus_iff.mp hplus).resolve_left hne
    have hp₂_neg_mul : Φ p₂.1.1 p₂.2.1 * Ψ p₂.1.1 p₂.2.1 ≤ 0 := by
      have hne : Φ.restrictSphereProd p₂ ≠ 0 := by
        intro h0
        have hn := (_root_.ContinuousMap.mem_normAttainmentSet_iff Φ.restrictSphereProd).mp hp₂
        rw [h0, norm_zero] at hn
        exact hΦ_sp_ne (norm_eq_zero.mp hn.symm)
      exact (Real.mem_birkhoffMinus_iff.mp hminus).resolve_left hne
    have hmul_eq : ∀ {q : S₁ × S₂} {y : H₂}, y ∈ A.normAttainmentSet →
        (q.1.1 = ‖A‖⁻¹ • A y ∨ q.1.1 = -(‖A‖⁻¹ • A y)) → q.2.1 = y →
        Φ q.1.1 q.2.1 * Ψ q.1.1 q.2.1 = ⟪A y, B y⟫_ℝ := by
      intro q y hyM hq_sign hq2
      have hsq : ‖A y‖ ^ 2 = ‖A‖ ^ 2 := by
        rw [((_root_.ContinuousLinearMap.mem_normAttainmentSet_iff A).mp hyM).2]
      have hsq_eq : ‖A‖⁻¹ * ‖A‖⁻¹ * ‖A‖ ^ 2 = 1 := by field_simp [hA_pos.ne']
      rcases hq_sign with hpos | hneg
      · have heval : Φ q.1.1 q.2.1 * Ψ q.1.1 q.2.1 =
            ‖A‖⁻¹ * ‖A‖⁻¹ * ‖A‖ ^ 2 * ⟪A y, B y⟫_ℝ := by
          dsimp only [Φ, Ψ]
          rw [_root_.ContinuousLinearMap.toSesqForm_apply_apply,
            _root_.ContinuousLinearMap.toSesqForm_apply_apply, hpos, hq2,
            real_inner_smul_left, real_inner_smul_left]
          calc
            ‖A‖⁻¹ * ⟪A y, A y⟫_ℝ * (‖A‖⁻¹ * ⟪A y, B y⟫_ℝ) =
                (‖A‖⁻¹ * ‖A‖⁻¹ * ⟪A y, A y⟫_ℝ) * ⟪A y, B y⟫_ℝ := by ring
            _ = ‖A‖⁻¹ * ‖A‖⁻¹ * ‖A‖ ^ 2 * ⟪A y, B y⟫_ℝ := by
              rw [real_inner_self_eq_norm_sq, hsq]
        rw [heval, hsq_eq, one_mul]
      · have heval : Φ q.1.1 q.2.1 * Ψ q.1.1 q.2.1 =
            ‖A‖⁻¹ * ‖A‖⁻¹ * ‖A‖ ^ 2 * ⟪A y, B y⟫_ℝ := by
          dsimp only [Φ, Ψ]
          rw [_root_.ContinuousLinearMap.toSesqForm_apply_apply,
            _root_.ContinuousLinearMap.toSesqForm_apply_apply, hneg, hq2,
            inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
          calc
            -(‖A‖⁻¹ * ⟪A y, A y⟫_ℝ) * -(‖A‖⁻¹ * ⟪A y, B y⟫_ℝ) =
                (‖A‖⁻¹ * ‖A‖⁻¹ * ⟪A y, A y⟫_ℝ) * ⟪A y, B y⟫_ℝ := by ring
            _ = ‖A‖⁻¹ * ‖A‖⁻¹ * ‖A‖ ^ 2 * ⟪A y, B y⟫_ℝ := by
              rw [real_inner_self_eq_norm_sq, hsq]
        rw [heval, hsq_eq, one_mul]
    have hy₁_ge : 0 ≤ ⟪A p₁.2.1, B p₁.2.1⟫_ℝ := by
      rwa [← hmul_eq hp₁_mem.1 hp₁_mem.2 rfl]
    have hy₂_le : ⟪A p₂.2.1, B p₂.2.1⟫_ℝ ≤ 0 := by
      rwa [← hmul_eq hp₂_mem.1 hp₂_mem.2 rfl]
    rcases A.eq_pair_or_isConnected_normAttainmentSet_of_properSpace with
      ⟨y, hyM, hM_pair⟩ | hM_conn
    · have hpair_eval : ∀ z ∈ A.normAttainmentSet, ⟪A z, B z⟫_ℝ = ⟪A y, B y⟫_ℝ := by
        intro z hzM
        rw [hM_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hzM
        rcases hzM with rfl | rfl
        · rfl
        · simp
      have hinner0 : ⟪A y, B y⟫_ℝ = 0 :=
        le_antisymm (hpair_eval p₂.2.1 hp₂_mem.1 ▸ hy₂_le)
          (hpair_eval p₁.2.1 hp₁_mem.1 ▸ hy₁_ge)
      refine ⟨(‖A‖⁻¹ • A y, y),
        (bilinNormAttainmentSet_toSesqForm_of_ne_zero hA).symm.subset ⟨hyM, Or.inl rfl⟩, ?_⟩
      rw [_root_.ContinuousLinearMap.toSesqForm_apply_apply, inner_smul_left, hinner0, mul_zero]
    · have hW₁_sphere : ∀ y ∈ A.normAttainmentSet, ‖A‖⁻¹ • A y ∈ Metric.sphere (0 : H₁) 1 := by
        intro y hy
        have hy_att := (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff A).mp hy
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), hy_att.2, inv_mul_cancel₀ hA_pos.ne']
      classical
      let f₁ : H₂ → S₁ × S₂ := fun y ↦
        if hy : y ∈ A.normAttainmentSet then
          (⟨‖A‖⁻¹ • A y, hW₁_sphere y hy⟩,
            ⟨y, _root_.ContinuousLinearMap.normAttainmentSet_subset_sphere A hy⟩)
        else p₁
      have hf₁_eval : ∀ {y : H₂} (hy : y ∈ A.normAttainmentSet),
          f₁ y = (⟨‖A‖⁻¹ • A y, hW₁_sphere y hy⟩,
            ⟨y, _root_.ContinuousLinearMap.normAttainmentSet_subset_sphere A hy⟩) := by
        intro y hy
        dsimp only [f₁]
        split_ifs
        rfl
      have hf₁_cont : ContinuousOn f₁ A.normAttainmentSet := by
        rw [(Topology.IsInducing.subtypeVal.prodMap
          Topology.IsInducing.subtypeVal).continuousOn_iff]
        have hf₁₀ : Continuous fun y : H₂ ↦ (‖A‖⁻¹ • A y, y) :=
          (continuous_const_smul ‖A‖⁻¹ |>.comp A.continuous).prodMk continuous_id
        refine hf₁₀.continuousOn.congr fun y hy ↦ ?_
        change ((f₁ y).1.1, (f₁ y).2.1) = (‖A‖⁻¹ • A y, y)
        rw [hf₁_eval hy]
      let W₁ : Set (S₁ × S₂) := f₁ '' A.normAttainmentSet
      have hW₁_conn : IsPreconnected W₁ := hM_conn.isPreconnected.image f₁ hf₁_cont
      have hW₁_sub : W₁ ⊆ Φ.restrictSphereProd.normAttainmentSet := by
        rintro q ⟨y, hy, rfl⟩
        rw [hf₁_eval hy, _root_.ContinuousLinearMap.mem_normAttainmentSet_restrictSphereProd_iff]
        exact (bilinNormAttainmentSet_toSesqForm_of_ne_zero hA).symm.subset ⟨hy, Or.inl rfl⟩
      let u₁ : S₁ × S₂ := f₁ p₁.2.1
      let u₂ : S₁ × S₂ := f₁ p₂.2.1
      have hu₁W : u₁ ∈ W₁ := ⟨p₁.2.1, hp₁_mem.1, rfl⟩
      have hu₂W : u₂ ∈ W₁ := ⟨p₂.2.1, hp₂_mem.1, rfl⟩
      have hu₁_eq : u₁ =
          (⟨‖A‖⁻¹ • A p₁.2.1, hW₁_sphere p₁.2.1 hp₁_mem.1⟩, p₁.2) :=
        hf₁_eval hp₁_mem.1
      have hu₂_eq : u₂ =
          (⟨‖A‖⁻¹ • A p₂.2.1, hW₁_sphere p₂.2.1 hp₂_mem.1⟩, p₂.2) :=
        hf₁_eval hp₂_mem.1
      have hu₁_plus : Ψ.restrictSphereProd u₁ ∈
          NormedSpace.birkhoffPlus (Φ.restrictSphereProd u₁) := by
        rw [Real.mem_birkhoffPlus_iff]
        refine Or.inr ?_
        rw [hu₁_eq, _root_.ContinuousLinearMap.restrictSphereProd_apply,
          _root_.ContinuousLinearMap.restrictSphereProd_apply]
        have hrel := hmul_eq (q := (⟨‖A‖⁻¹ • A p₁.2.1, hW₁_sphere p₁.2.1 hp₁_mem.1⟩, p₁.2))
          hp₁_mem.1 (Or.inl rfl) rfl
        exact hrel.symm ▸ hy₁_ge
      have hu₂_minus : Ψ.restrictSphereProd u₂ ∈
          NormedSpace.birkhoffMinus (Φ.restrictSphereProd u₂) := by
        rw [Real.mem_birkhoffMinus_iff]
        refine Or.inr ?_
        rw [hu₂_eq, _root_.ContinuousLinearMap.restrictSphereProd_apply,
          _root_.ContinuousLinearMap.restrictSphereProd_apply]
        have hrel := hmul_eq (q := (⟨‖A‖⁻¹ • A p₂.2.1, hW₁_sphere p₂.2.1 hp₂_mem.1⟩, p₂.2))
          hp₂_mem.1 (Or.inl rfl) rfl
        exact hrel.symm ▸ hy₂_le
      obtain ⟨p₀, hp₀W, hp₀_orth⟩ :=
        (ContinuousMap.exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal
          hW₁_conn).mp ⟨u₁, hu₁W, u₂, hu₂W, hu₁_plus, hu₂_minus⟩
      have hp₀_att := hW₁_sub hp₀W
      have hp₀_ne : Φ.restrictSphereProd p₀ ≠ 0 := by
        intro h0
        have hnorm := (_root_.ContinuousMap.mem_normAttainmentSet_iff Φ.restrictSphereProd).mp
          hp₀_att
        rw [h0, norm_zero] at hnorm
        exact hΦ_sp_ne (norm_eq_zero.mp hnorm.symm)
      have hΨ_zero : Ψ.restrictSphereProd p₀ = 0 := by
        by_contra hne
        have hlt := NormedSpace.isBirkhoffOrthogonal_def.mp hp₀_orth
          (-Φ.restrictSphereProd p₀ / Ψ.restrictSphereProd p₀)
        have hcancel : Φ.restrictSphereProd p₀ +
            (-Φ.restrictSphereProd p₀ / Ψ.restrictSphereProd p₀) •
              Ψ.restrictSphereProd p₀ = 0 := by
          rw [smul_eq_mul, div_mul_cancel₀ _ hne, add_neg_cancel]
        rw [hcancel, norm_zero, norm_le_zero_iff] at hlt
        exact hp₀_ne hlt
      exact ⟨(p₀.1.1, p₀.2.1),
        (_root_.ContinuousLinearMap.mem_normAttainmentSet_restrictSphereProd_iff Φ).mp hp₀_att,
        by
          change Ψ p₀.1.1 p₀.2.1 = 0
          simpa [_root_.ContinuousLinearMap.restrictSphereProd_apply] using hΨ_zero⟩
  · rintro ⟨p, hp, hzero⟩
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have hpS := (_root_.ContinuousLinearMap.mem_bilinNormAttainmentSet_iff Φ).mp hp
    have hzero' : Ψ p.1 p.2 = 0 := hzero
    calc
      ‖Φ‖ = ‖Φ p.1 p.2‖ := hpS.2.2.symm
      _ = ‖(Φ + c • Ψ) p.1 p.2‖ := by
        rw [add_apply, add_apply, smul_apply, smul_apply, hzero', smul_zero, add_zero]
      _ ≤ ‖Φ + c • Ψ‖ * ‖p.1‖ * ‖p.2‖ := (Φ + c • Ψ).le_opNorm₂ p.1 p.2
      _ = ‖Φ + c • Ψ‖ := by rw [hpS.1, hpS.2.1, mul_one, mul_one]

/-- For bounded real operators `A, B : H₂ →L[ℝ] H₁` with `A ≠ 0` and `H₂` proper,
`toSesqForm A` is Birkhoff--James orthogonal to `toSesqForm B` if and only if `toSesqForm B`
vanishes at some point `p ∈ (toSesqForm A).bilinNormAttainmentSet`. -/
theorem isBirkhoffOrthogonal_toSesqForm_iff_exists_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]
    {A : H₂ →L[ℝ] H₁} (hA : A ≠ 0) (B : H₂ →L[ℝ] H₁) :
    NormedSpace.IsBirkhoffOrthogonal ℝ
        (_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ)
        (_root_.ContinuousLinearMap.toSesqForm B : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) ↔
      ∃ p ∈ (_root_.ContinuousLinearMap.toSesqForm A :
          H₁ →L[ℝ] H₂ →L[ℝ] ℝ).bilinNormAttainmentSet,
        (_root_.ContinuousLinearMap.toSesqForm B : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) p.1 p.2 = 0 := by
  let Φ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ := _root_.ContinuousLinearMap.toSesqForm A
  let Ψ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ := _root_.ContinuousLinearMap.toSesqForm B
  constructor
  · intro hΦΨ
    have hA_orth_B : NormedSpace.IsBirkhoffOrthogonal ℝ A B :=
      (_root_.ContinuousLinearMap.toSesqFormₗᵢ (E₁ := H₁) (E₂ := H₂)).isBirkhoffOrthogonal_iff.mp
        hΦΨ
    have hfin_H₂ : FiniteDimensional ℝ H₂ :=
      FiniteDimensional.of_isCompact_closedBall ℝ (zero_lt_one) (isCompact_closedBall (0 : H₂) 1)
    let K : Submodule ℝ H₁ := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
    have hfin_K : FiniteDimensional ℝ K := by
      have : FiniteDimensional ℝ (LinearMap.range A.toLinearMap) :=
        LinearMap.finiteDimensional_range A.toLinearMap
      have : FiniteDimensional ℝ (LinearMap.range B.toLinearMap) :=
        LinearMap.finiteDimensional_range B.toLinearMap
      exact Submodule.finiteDimensional_sup _ _
    let ι : K →ₗᵢ[ℝ] H₁ := K.subtypeₗᵢ
    let AK : H₂ →L[ℝ] K := A.codRestrict K fun y ↦ Submodule.mem_sup_left ⟨y, rfl⟩
    let BK : H₂ →L[ℝ] K := B.codRestrict K fun y ↦ Submodule.mem_sup_right ⟨y, rfl⟩
    have hιAK : ι.toContinuousLinearMap.comp AK = A := by
      ext y
      rfl
    have hnorm_lin : ∀ c : ℝ, ‖AK + c • BK‖ = ‖A + c • B‖ := fun c ↦ by
      rw [show A + c • B = ι.toContinuousLinearMap.comp (AK + c • BK) by
        ext y; rfl]
      exact (ι.norm_toContinuousLinearMap_comp (g := AK + c • BK)).symm
    have hAK_ne : AK ≠ 0 := by
      intro h0
      apply hA
      rw [← hιAK, h0, _root_.ContinuousLinearMap.comp_zero]
    have hAK_orth_BK : NormedSpace.IsBirkhoffOrthogonal ℝ AK BK := by
      rw [NormedSpace.isBirkhoffOrthogonal_def]
      intro c
      have h0 : ‖AK‖ = ‖A‖ := by simpa using hnorm_lin 0
      rw [h0, hnorm_lin c]
      exact NormedSpace.isBirkhoffOrthogonal_def.mp hA_orth_B c
    have hΦK_orth : NormedSpace.IsBirkhoffOrthogonal ℝ
        (_root_.ContinuousLinearMap.toSesqForm AK : K →L[ℝ] H₂ →L[ℝ] ℝ)
        (_root_.ContinuousLinearMap.toSesqForm BK : K →L[ℝ] H₂ →L[ℝ] ℝ) :=
      (_root_.ContinuousLinearMap.toSesqFormₗᵢ (E₁ := K) (E₂ := H₂)).isBirkhoffOrthogonal_iff.mpr
        hAK_orth_BK
    have hProperK : ProperSpace K := FiniteDimensional.proper ℝ K
    obtain ⟨⟨x, y⟩, hxy_mem, hxy_zero⟩ :=
      (isBirkhoffOrthogonal_toSesqForm_iff_exists_zero_proper hAK_ne BK).mp hΦK_orth
    have hnorm_AK : ‖AK‖ = ‖A‖ := by
      simpa using hnorm_lin 0
    have hxy_att := (_root_.ContinuousLinearMap.mem_bilinNormAttainmentSet_toSesqForm_iff hAK_ne).mp
      hxy_mem
    have hyM_A : y ∈ A.normAttainmentSet := by
      have hyM_AK := (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff AK).mp hxy_att.1
      rw [_root_.ContinuousLinearMap.mem_normAttainmentSet_iff, ← hnorm_AK]
      exact ⟨hyM_AK.1, hyM_AK.2⟩
    refine ⟨((x : H₁), y), ?_, ?_⟩
    · refine (_root_.ContinuousLinearMap.mem_bilinNormAttainmentSet_toSesqForm_iff hA).mpr
        ⟨hyM_A, ?_⟩
      rcases hxy_att.2 with hpos | hneg
      · left
        have hval := congrArg Subtype.val hpos
        simpa [AK, hnorm_AK] using hval
      · right
        have hval := congrArg Subtype.val hneg
        simpa [AK, hnorm_AK] using hval
    · change ⟪(x : H₁), (BK y : H₁)⟫_ℝ = 0
      simpa [Submodule.coe_inner, _root_.ContinuousLinearMap.toSesqForm_apply_apply] using
        hxy_zero
  · rintro ⟨p, hp, hzero⟩
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have hpS := (_root_.ContinuousLinearMap.mem_bilinNormAttainmentSet_iff Φ).mp hp
    have hzero' : Ψ p.1 p.2 = 0 := hzero
    calc
      ‖Φ‖ = ‖Φ p.1 p.2‖ := hpS.2.2.symm
      _ = ‖(Φ + c • Ψ) p.1 p.2‖ := by
        rw [add_apply, add_apply, smul_apply, smul_apply, hzero', smul_zero, add_zero]
      _ ≤ ‖Φ + c • Ψ‖ * ‖p.1‖ * ‖p.2‖ := (Φ + c • Ψ).le_opNorm₂ p.1 p.2
      _ = ‖Φ + c • Ψ‖ := by rw [hpS.1, hpS.2.1, mul_one, mul_one]

/-- For bounded real bilinear forms `Φ, Ψ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ` with `Φ ≠ 0`, `H₁` complete,
and `H₂` proper, `Φ` is Birkhoff--James orthogonal to `Ψ` if and only if `Ψ` vanishes at some pair
`p ∈ Φ.bilinNormAttainmentSet`. -/
theorem isBirkhoffOrthogonal_bilinForm_iff_exists_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]
    {Φ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ} (hΦ : Φ ≠ 0) (Ψ : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ Φ Ψ ↔
      ∃ p ∈ Φ.bilinNormAttainmentSet, Ψ p.1 p.2 = 0 := by
  let A : H₂ →L[ℝ] H₁ := _root_.ContinuousLinearMap.toSesqFormₗᵢEquiv.symm Φ
  let B : H₂ →L[ℝ] H₁ := _root_.ContinuousLinearMap.toSesqFormₗᵢEquiv.symm Ψ
  have hA : A ≠ 0 := by
    intro h0
    apply hΦ
    calc
      Φ = (_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) :=
        (_root_.ContinuousLinearMap.toSesqForm_toSesqFormₗᵢEquiv_symm Φ).symm
      _ = 0 := by simp [h0]
  have hΦ_eq : (_root_.ContinuousLinearMap.toSesqForm A : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) = Φ :=
    _root_.ContinuousLinearMap.toSesqForm_toSesqFormₗᵢEquiv_symm Φ
  have hΨ_eq : (_root_.ContinuousLinearMap.toSesqForm B : H₁ →L[ℝ] H₂ →L[ℝ] ℝ) = Ψ :=
    _root_.ContinuousLinearMap.toSesqForm_toSesqFormₗᵢEquiv_symm Ψ
  simpa only [hΦ_eq, hΨ_eq] using isBirkhoffOrthogonal_toSesqForm_iff_exists_zero hA B

/-- Sharpness witness for `Φ = 0` in bilinear Birkhoff--James orthogonality: on `ℝ × ℝ`, the zero
bilinear form `Φ₀ = 0` satisfies `Φ₀ ⊥_B Ψ₁` for `Ψ₁ = toSesqForm (id ℝ ℝ)`, whereas `Ψ₁`
vanishes nowhere on `Φ₀.bilinNormAttainmentSet = {1, -1} ×ˢ {1, -1}`. -/
theorem isBirkhoffOrthogonal_zero_id_bilin_real :
    let Φ₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let Ψ₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      _root_.ContinuousLinearMap.toSesqForm (_root_.ContinuousLinearMap.id ℝ ℝ)
    NormedSpace.IsBirkhoffOrthogonal ℝ Φ₀ Ψ₁ ∧
      Φ₀.bilinNormAttainmentSet = ({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ) ∧
      ∀ p ∈ Φ₀.bilinNormAttainmentSet, Ψ₁ p.1 p.2 ≠ 0 := by
  intro Φ₀ Ψ₁
  obtain ⟨hM, hne⟩ := _root_.ContinuousLinearMap.not_mem_bilinNormAttainmentSet_zero_id_real
  exact ⟨NormedSpace.isBirkhoffOrthogonal_zero_left Ψ₁, hM, hne⟩

end BilinearFormOrthogonality

/-! ### Hilbert-space Bhatia--Šemrl theorem (deduced from bilinear forms) -/

section HilbertBhatiaSemrl

/-- **Hilbert-space Bhatia--Šemrl theorem**: for bounded real linear operators `A, B : H →L[ℝ] H`
on a proper nontrivial real inner product space `H`, `A` is Birkhoff--James orthogonal to `B` if and
only if there exists a unit vector `y₀ : H` satisfying `‖A‖ = ‖A y₀‖` and `⟪A y₀, B y₀⟫_ℝ = 0`.
Following the paper, the `A ≠ 0` case is deduced directly from
`isBirkhoffOrthogonal_toSesqForm_iff_exists_zero`. -/
theorem hilbert_isBirkhoffOrthogonal_iff_exists_unit_inner_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] [Nontrivial H]
    (A B : H →L[ℝ] H) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ y₀ : H, ‖y₀‖ = 1 ∧ ‖A‖ = ‖A y₀‖ ∧ ⟪A y₀, B y₀⟫_ℝ = 0 := by
  by_cases hA : A = 0
  · subst hA
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    let y₀ : H := ‖x₀‖⁻¹ • x₀
    have hy₀_norm : ‖y₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
    exact ⟨fun _ ↦ ⟨y₀, hy₀_norm, by simp, by simp⟩,
      fun _ ↦ NormedSpace.isBirkhoffOrthogonal_zero_left B⟩
  · have hAnorm_ne : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    rw [← (_root_.ContinuousLinearMap.toSesqFormₗᵢ (E₁ := H) (E₂ := H)).isBirkhoffOrthogonal_iff,
      _root_.ContinuousLinearMap.toSesqFormₗᵢ_apply,
      _root_.ContinuousLinearMap.toSesqFormₗᵢ_apply,
      isBirkhoffOrthogonal_toSesqForm_iff_exists_zero hA B]
    constructor
    · rintro ⟨p, hp, hzero⟩
      obtain ⟨hp2, hp1⟩ :=
        (_root_.ContinuousLinearMap.mem_bilinNormAttainmentSet_toSesqForm_iff hA).mp hp
      obtain ⟨hy_norm, hAy_norm⟩ :=
        (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff A).mp hp2
      refine ⟨p.2, hy_norm, hAy_norm.symm, ?_⟩
      rw [_root_.ContinuousLinearMap.toSesqForm_apply_apply] at hzero
      rcases hp1 with hp1 | hp1
      · rw [hp1, inner_smul_left, mul_eq_zero] at hzero
        exact hzero.resolve_left (inv_ne_zero hAnorm_ne)
      · rw [hp1, inner_neg_left, inner_smul_left, neg_eq_zero, mul_eq_zero] at hzero
        exact hzero.resolve_left (inv_ne_zero hAnorm_ne)
    · rintro ⟨y₀, hy₀_norm, hAy₀_norm, hinner⟩
      have hy₀_att : y₀ ∈ A.normAttainmentSet :=
        (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff A).mpr
          ⟨hy₀_norm, hAy₀_norm.symm⟩
      refine ⟨(‖A‖⁻¹ • A y₀, y₀),
        (_root_.ContinuousLinearMap.mem_bilinNormAttainmentSet_toSesqForm_iff hA).mpr
          ⟨hy₀_att, Or.inl rfl⟩, ?_⟩
      rw [_root_.ContinuousLinearMap.toSesqForm_apply_apply, inner_smul_left, hinner, mul_zero]

end HilbertBhatiaSemrl

end ContinuousLinearMap

/-! ### Real matrix Bhatia--Šemrl theorem and non-symmetric witness -/

namespace Matrix

section MatrixBhatiaSemrl

open scoped _root_.Matrix.Norms.L2Operator

/-- Birkhoff--James orthogonality of real square matrices in the `L2Operator` norm coincides with
Birkhoff--James orthogonality of their induced operators `Matrix.toEuclideanCLM` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isBirkhoffOrthogonal_iff_toEuclideanCLM {n : ℕ}
    (A B : _root_.Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      NormedSpace.IsBirkhoffOrthogonal ℝ
        (_root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
        (_root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B) := by
  simp only [NormedSpace.isBirkhoffOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  rw [_root_.Matrix.cstar_norm_def (n := Fin n) (𝕜 := ℝ) A,
    _root_.Matrix.cstar_norm_def (n := Fin n) (𝕜 := ℝ) (A + c • B), map_add, map_smul]

/-- **Matrix Bhatia--Šemrl theorem (real case)**: for `n > 0` (`[NeZero n]`) and real square
matrices `A, B : Matrix (Fin n) (Fin n) ℝ`, `A` is Birkhoff--James orthogonal to `B` in the
`L2Operator` norm if and only if there exists a unit vector `y₀ : EuclideanSpace ℝ (Fin n)` such
that `‖A‖ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ y₀)‖` and `(A *ᵥ y₀) ⬝ᵥ (B *ᵥ y₀) = 0`.
-/
theorem isBirkhoffOrthogonal_iff_exists_mulVec_dotProduct_eq_zero {n : ℕ} [NeZero n]
    (A B : _root_.Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ y₀ : EuclideanSpace ℝ (Fin n), ‖y₀‖ = 1 ∧
        ‖A‖ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ y₀)‖ ∧
        (A *ᵥ y₀) ⬝ᵥ (B *ᵥ y₀) = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ), 0, fun h0 ↦ ?_⟩⟩
    have hnorm : ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [isBirkhoffOrthogonal_iff_toEuclideanCLM,
    ContinuousLinearMap.hilbert_isBirkhoffOrthogonal_iff_exists_unit_inner_eq_zero]
  refine exists_congr fun y₀ ↦ ?_
  have hnormA : ‖_root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ = ‖A‖ :=
    (_root_.Matrix.cstar_norm_def (n := Fin n) (𝕜 := ℝ) A).symm
  have hAy : _root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A y₀ =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ y₀) := by
    apply WithLp.ofLp_injective
    rw [_root_.Matrix.ofLp_toEuclideanCLM]
    rfl
  have hdot : ⟪_root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A y₀,
        _root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B y₀⟫_ℝ =
      (A *ᵥ y₀) ⬝ᵥ (B *ᵥ y₀) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, _root_.Matrix.ofLp_toEuclideanCLM,
      _root_.Matrix.ofLp_toEuclideanCLM, star_trivial, dotProduct_comm]
  rw [hnormA, hdot, hAy]

/-- Sharpness of `[NeZero n]` for the matrix Bhatia--Šemrl theorem: for `n = 0`, the zero
matrices `A = B = 0 : Matrix (Fin 0) (Fin 0) ℝ` satisfy `NormedSpace.IsBirkhoffOrthogonal ℝ A B`,
whereas `EuclideanSpace ℝ (Fin 0)` contains no unit vector. -/
theorem finZero_matrix_bhatiaSemrl_counterexample :
    let A : _root_.Matrix (Fin 0) (Fin 0) ℝ := 0
    let B : _root_.Matrix (Fin 0) (Fin 0) ℝ := 0
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ∧
      ¬ ∃ y₀ : EuclideanSpace ℝ (Fin 0), ‖y₀‖ = 1 := by
  intro A B
  refine ⟨NormedSpace.isBirkhoffOrthogonal_zero_left B, ?_⟩
  rintro ⟨y₀, hy₀⟩
  have hz : y₀ = 0 := Subsingleton.elim y₀ 0
  rw [hz, norm_zero] at hy₀
  norm_num at hy₀

/-- Non-degenerate `2 × 2` full-rank non-symmetric witness jointly verifying the matrix
Bhatia--Šemrl theorem and bilinear-form Birkhoff--James orthogonality: `A` sends `(y₀, y₁)` to
`(2 y₁, y₀)`, `B` sends `(y₀, y₁)` to `(y₀, y₀ + y₁)`, both are nonzero, non-symmetric, and
invertible, `‖A‖ = 2` is attained at `y₀ = (0, 1)` where `(A *ᵥ y₀) ⬝ᵥ (B *ᵥ y₀) = 0`,
`A ⊥_B B` and `toSesqForm (toEuclideanCLM A) ⊥_B toSesqForm (toEuclideanCLM B)` hold, and
`(2⁻¹ • toEuclideanCLM A y₀, y₀)` witnesses norm attainment with vanishing
`toSesqForm (toEuclideanCLM B)`, whereas `(A *ᵥ e₀) ⬝ᵥ (B *ᵥ e₀) ≠ 0` at `e₀ = (1, 0)`. -/
theorem finTwo_nonsymm_bhatiaSemrl_and_bilin_witness :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (2 : ℝ) else if i = 1 ∧ j = 0 then (1 : ℝ) else 0)
    let B : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of (fun i j : Fin 2 ↦
        if i = 1 ∧ j = 0 then (1 : ℝ) else if i = j then (1 : ℝ) else 0)
    let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let TA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      _root_.Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A
    let TB : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      _root_.Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B
    let ΦA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      _root_.ContinuousLinearMap.toSesqForm TA
    let ΦB : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      _root_.ContinuousLinearMap.toSesqForm TB
    (A ≠ 0 ∧ Aᵀ ≠ A ∧ A.det ≠ 0) ∧
      (B ≠ 0 ∧ Bᵀ ≠ B ∧ B.det ≠ 0) ∧
      ‖y₀‖ = 1 ∧
      ‖A‖ = 2 ∧
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ y₀)‖ = ‖A‖ ∧
      (A *ᵥ y₀) ⬝ᵥ (B *ᵥ y₀) = 0 ∧
      NormedSpace.IsBirkhoffOrthogonal ℝ A B ∧
      NormedSpace.IsBirkhoffOrthogonal ℝ ΦA ΦB ∧
      ((2 : ℝ)⁻¹ • TA y₀, y₀) ∈ ΦA.bilinNormAttainmentSet ∧
      ΦB ((2 : ℝ)⁻¹ • TA y₀) y₀ = 0 ∧
      (A *ᵥ e₀) ⬝ᵥ (B *ᵥ e₀) ≠ 0 := by
  intro A B y₀ e₀ TA TB ΦA ΦB
  have hA_ne : A ≠ 0 := by
    intro h0
    have h01 : A 0 1 = 0 := by rw [h0]; rfl
    norm_num [A] at h01
  have hAT_ne : Aᵀ ≠ A := by
    intro hT
    have h01 : Aᵀ 0 1 = A 0 1 := by rw [hT]
    norm_num [A] at h01
  have hAdet : A.det ≠ 0 := by
    rw [_root_.Matrix.det_fin_two]
    norm_num [A]
  have hB_ne : B ≠ 0 := by
    intro h0
    have h00 : B 0 0 = 0 := by rw [h0]; rfl
    norm_num [B] at h00
  have hBT_ne : Bᵀ ≠ B := by
    intro hT
    have h01 : Bᵀ 0 1 = B 0 1 := by rw [hT]
    norm_num [B] at h01
  have hBdet : B.det ≠ 0 := by
    rw [_root_.Matrix.det_fin_two]
    norm_num [B]
  have hy₀_norm : ‖y₀‖ = 1 := by simp [y₀, PiLp.norm_single]
  have hTA_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      (TA x) 0 = 2 * x 1 ∧ (TA x) 1 = x 0 := by
    intro x
    have hx : (TA x).ofLp = A *ᵥ x.ofLp := _root_.Matrix.ofLp_toEuclideanCLM A x
    constructor
    · have h0 := congrFun hx 0
      simpa [A, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun hx 1
      simpa [A, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hTA_norm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖TA x‖ ^ 2 = (2 * x 1) ^ 2 + (x 0) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    obtain ⟨h0, h1⟩ := hTA_eval x
    simp only [h0, h1, Real.norm_eq_abs, sq_abs]
  have hTA_le : ∀ x : EuclideanSpace ℝ (Fin 2), ‖TA x‖ ≤ 2 * ‖x‖ := by
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hTA_norm_sq, mul_pow (2 : ℝ) ‖x‖ 2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx0 : ‖x 0‖ ^ 2 = x 0 ^ 2 := by simp [Real.norm_eq_abs]
    have hx1 : ‖x 1‖ ^ 2 = x 1 ^ 2 := by simp [Real.norm_eq_abs]
    rw [hx0, hx1]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hTA_y₀_norm : ‖TA y₀‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [hTA_norm_sq]
    have hy0 : y₀ 0 = 0 := by simp [y₀]
    have hy1 : y₀ 1 = 1 := by simp [y₀]
    rw [hy0, hy1]
    norm_num
  have hTA_norm : ‖TA‖ = 2 := by
    refine le_antisymm (TA.opNorm_le_bound (by norm_num) hTA_le) ?_
    have hle := TA.le_opNorm y₀
    rw [hTA_y₀_norm, hy₀_norm, mul_one] at hle
    exact hle
  have hA_norm : ‖A‖ = 2 := by
    rw [_root_.Matrix.cstar_norm_def (n := Fin 2) (𝕜 := ℝ) A]
    exact hTA_norm
  have hAy₀_vec : (EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ y₀) = TA y₀ := by
    apply WithLp.ofLp_injective
    rw [_root_.Matrix.ofLp_toEuclideanCLM]
    rfl
  have hAy₀_norm : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ y₀)‖ = ‖A‖ := by
    rw [hAy₀_vec, hTA_y₀_norm, hA_norm]
  have hdot_y₀ : (A *ᵥ y₀) ⬝ᵥ (B *ᵥ y₀) = 0 := by
    have hy0 : y₀ 0 = 0 := by simp [y₀]
    have hy1 : y₀ 1 = 1 := by simp [y₀]
    simp [A, B, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0, hy1]
  have hAB : NormedSpace.IsBirkhoffOrthogonal ℝ A B :=
    (isBirkhoffOrthogonal_iff_exists_mulVec_dotProduct_eq_zero A B).mpr
      ⟨y₀, hy₀_norm, hAy₀_norm.symm, hdot_y₀⟩
  have hTA_ne : TA ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hTA_norm
    norm_num at hTA_norm
  have hy₀_att : y₀ ∈ TA.normAttainmentSet :=
    (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff TA).mpr
      ⟨hy₀_norm, by rw [hTA_y₀_norm, hTA_norm]⟩
  have hp_mem : ((2 : ℝ)⁻¹ • TA y₀, y₀) ∈ ΦA.bilinNormAttainmentSet := by
    rw [ContinuousLinearMap.bilinNormAttainmentSet_toSesqForm_of_ne_zero hTA_ne]
    exact ⟨hy₀_att, Or.inl (by simp [hTA_norm])⟩
  have hp_zero : ΦB ((2 : ℝ)⁻¹ • TA y₀) y₀ = 0 := by
    rw [_root_.ContinuousLinearMap.toSesqForm_apply_apply, inner_smul_left]
    have hinner : ⟪TA y₀, TB y₀⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, _root_.Matrix.ofLp_toEuclideanCLM,
        _root_.Matrix.ofLp_toEuclideanCLM, star_trivial, dotProduct_comm]
      exact hdot_y₀
    rw [hinner, mul_zero]
  have hΦ_AB : NormedSpace.IsBirkhoffOrthogonal ℝ ΦA ΦB :=
    (ContinuousLinearMap.isBirkhoffOrthogonal_toSesqForm_iff_exists_zero hTA_ne TB).mpr
      ⟨((2 : ℝ)⁻¹ • TA y₀, y₀), hp_mem, hp_zero⟩
  have hdot_e₀ : (A *ᵥ e₀) ⬝ᵥ (B *ᵥ e₀) ≠ 0 := by
    have he0 : e₀ 0 = 1 := by simp [e₀]
    have he1 : e₀ 1 = 0 := by simp [e₀]
    simp [A, B, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, he0, he1]
  exact ⟨⟨hA_ne, hAT_ne, hAdet⟩, ⟨hB_ne, hBT_ne, hBdet⟩, hy₀_norm, hA_norm, hAy₀_norm,
    hdot_y₀, hAB, hΦ_AB, hp_mem, hp_zero, hdot_e₀⟩

end MatrixBhatiaSemrl

end Matrix

end Papers.arxiv_2407_13713
