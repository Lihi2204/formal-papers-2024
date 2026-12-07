module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block Decomposition, Weyl Spectral Gaps, and Penalty Subspace Preservation

Formalizes monotonicity of Hamiltonian embeddings, the block decomposition of perturbative
Hamiltonians `H = g • Hpen + Q` (`appendix.tex:100-106`), the Weyl spectral-gap lower bound
(`weyl_spectral_gap_ge`, `eigenvalues₀_block_gap_ge`), Rayleigh compression bounds, block
spectral-separation data for Schrieffer-Wolff perturbation theory (`diagBlock_spectral_data`), and
ground-space gap preservation under Kronecker sums of penalties (`kronQubit_penalty_gap_ge`).

## Main declarations

- `Papers.«arxiv-2401.08550».isEmbeddingWith_mono`, `isEmbedding_mono`.
- `Papers.«arxiv-2401.08550».isHermitian_perturbativeHam`,
  `isometry_conjTranspose_mul_perturbativeHam_mul`, `isBlockDiag_of_proj_mul_eq_zero`,
  `offDiag_perturbativeHam_eq`.
- `Papers.«arxiv-2401.08550».starProjection_range_toEuclideanLin`, `weyl_spectral_gap_ge`,
  `eigenvalues₀_block_gap_ge`, `re_inner_le_eigenvalues₀_zero_of_isometry`,
  `eigenvalues₀_last_le_re_inner_of_isometry`.
- `Papers.«arxiv-2401.08550».diagBlock_spectral_data`, `kronQubit_penalty_gap_ge`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `appendix.tex:100-106`: `weyl_spectral_gap_ge`, `eigenvalues₀_block_gap_ge`.
- `appendix.tex:110-125`: `diagBlock_spectral_data`.
- `appendix.tex:147-163`: `kronQubit_penalty_gap_ge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

noncomputable section

/-! ### 1. Embedding Monotonicity and Perturbative Block Decomposition -/

/-- Monotonicity of witnessed embeddings in the error parameters `η` and `ε`. -/
theorem isEmbeddingWith_mono {q : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ} (hη : η₁ ≤ η₂) (hε : ε₁ ≤ ε₂)
    {H : QubitOp q} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : TargetOp ι}
    {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η₁ ε₁ H A V U) : IsEmbeddingWith q η₂ ε₂ H A V U := by
  rw [isEmbeddingWith_def] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hη, h.2.2.2.2.trans hε⟩

/-- Monotonicity of existential embeddings in `η` and `ε`. -/
theorem isEmbedding_mono {q : ℕ} {η₁ η₂ ε₁ ε₂ : ℝ} (hη : η₁ ≤ η₂) (hε : ε₁ ≤ ε₂)
    {H : QubitOp q} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : TargetOp ι}
    (h : IsEmbedding q η₁ ε₁ H A) : IsEmbedding q η₂ ε₂ H A := by
  rw [isEmbedding_def] at h
  rcases h with ⟨V, U, hW⟩
  exact (isEmbeddingWith_mono hη hε hW).toIsEmbedding

/-- The perturbative Hamiltonian `(g : ℂ) • Hpen + Q` is Hermitian whenever `Q` and `Hpen` are. -/
theorem isHermitian_perturbativeHam {q : ℕ} {Q Hpen : QubitOp q} (hQ : Q.IsHermitian)
    (hHpen : Hpen.IsHermitian) (g : ℝ) : ((g : ℂ) • Hpen + Q).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hHpen.eq, hQ.eq]

/-- When `P * Hpen = 0` with `P = V * Vᴴ` and `V` an isometry, compressing `(g : ℂ) • Hpen + Q`
along `V` recovers `Vᴴ * Q * V`. -/
theorem isometry_conjTranspose_mul_perturbativeHam_mul {q : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V)
    {Hpen : QubitOp q} (hPH : (V * Vᴴ) * Hpen = 0) (Q : QubitOp q) (g : ℝ) :
    Vᴴ * ((g : ℂ) • Hpen + Q) * V = Vᴴ * Q * V := by
  have hVH : Vᴴ * Hpen = 0 := by
    calc Vᴴ * Hpen = (Vᴴ * V) * (Vᴴ * Hpen) := by rw [hV.eq, Matrix.one_mul]
      _ = Vᴴ * ((V * Vᴴ) * Hpen) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPH, Matrix.mul_zero]
  simp [Matrix.mul_add, Matrix.mul_smul, hVH]

/-- When `P * Hpen = 0` for Hermitian `P` and `Hpen`, `Hpen` is block-diagonal with respect to `P`.
-/
theorem isBlockDiag_of_proj_mul_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {P Hpen : Matrix m m ℂ} (hP : P.IsHermitian) (hHpen : Hpen.IsHermitian)
    (hPH : P * Hpen = 0) : IsBlockDiag P Hpen := by
  rw [isBlockDiag_def]
  have hHP : Hpen * P = 0 := by
    have h0 := congrArg Matrix.conjTranspose hPH
    rwa [Matrix.conjTranspose_mul, hHpen.eq, hP.eq, Matrix.conjTranspose_zero] at h0
  exact ⟨by rw [hPH, Matrix.zero_mul], by rw [Matrix.mul_assoc, hHP, Matrix.mul_zero]⟩

/-- For `P * Hpen = 0` with Hermitian `P` and `Hpen`, the off-diagonal block of
`(g : ℂ) • Hpen + Q` equals `(1 - P) * Q * P`. -/
theorem offDiag_perturbativeHam_eq {q : ℕ} {P Hpen Q : QubitOp q} (hP : P.IsHermitian)
    (hHpen : Hpen.IsHermitian) (hPH : P * Hpen = 0) (g : ℝ) :
    (1 - P) * ((g : ℂ) • Hpen + Q) * P = (1 - P) * Q * P := by
  have hHP : Hpen * P = 0 := by
    have h0 := congrArg Matrix.conjTranspose hPH
    rwa [Matrix.conjTranspose_mul, hHpen.eq, hP.eq, Matrix.conjTranspose_zero] at h0
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hHP]

/-- Orthogonal projections onto `S = range (toEuclideanLin V)` and `Sᗮ` coincide with the
`toEuclideanCLM` images of `V * Vᴴ` and `1 - V * Vᴴ` when `V` is an isometry. -/
theorem starProjection_range_toEuclideanLin {q : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) :
    let S := LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)
    S.starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) (V * Vᴴ) ∧
      Sᗮ.starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : QubitOp q) - V * Vᴴ) := by
  intro S
  let V_clm : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (QubitBasis q) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℂ) V)
  have hV_adj : ∀ x, V_clm.adjoint x = Matrix.toEuclideanLin (𝕜 := ℂ) Vᴴ x := fun x ↦
    ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪Matrix.toEuclideanLin (𝕜 := ℂ) V y, x⟫_ℂ = ⟪y, Matrix.toEuclideanLin (𝕜 := ℂ) Vᴴ x⟫_ℂ
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint V]
      exact (LinearMap.adjoint_inner_right _ _ _).symm
  have hgram : V_clm.adjoint ∘L V_clm = 1 := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, hV_adj]
    change (Matrix.toEuclideanLin (𝕜 := ℂ) Vᴴ ∘ₗ Matrix.toEuclideanLin (𝕜 := ℂ) V) x = x
    rw [← Matrix.toLpLin_mul_same, hV.eq]
    simp
  have hIso : Isometry V_clm := (ContinuousLinearMap.isometry_iff_adjoint_comp_self V_clm).mpr hgram
  have hPS' := ContinuousLinearMap.comp_adjoint_eq_starProjection_range hIso
  change V_clm ∘L V_clm.adjoint = S.starProjection at hPS'
  have hPS : S.starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) (V * Vᴴ) := by
    rw [← hPS']
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, hV_adj, Matrix.toEuclideanCLM_apply]
    change (Matrix.toEuclideanLin (𝕜 := ℂ) V ∘ₗ Matrix.toEuclideanLin (𝕜 := ℂ) Vᴴ) x = _
    rw [← Matrix.toLpLin_mul_same]
  exact ⟨hPS, by rw [Submodule.starProjection_orthogonal', hPS, map_sub, map_one]⟩

/-! ### 2. Weyl Spectral Gap and Compression Rayleigh Bounds (`appendix.tex:100-106`) -/

/-- Weyl spectral-gap lower bound (`appendix.tex:100-106`): if `Q` has upper bound `lamMaxA` on
`S = range V` and lower bound `lamMaxA + Δ₀` on `Sᗮ`, while `Hpen` vanishes on `S` (`P * Hpen = 0`)
and has lower bound `lam1` on `Sᗮ`, then for `0 ≤ g`, `H = g • Hpen + Q` retains upper bound
`lamMaxA` on `S` and gains lower bound `lamMaxA + (g * lam1 + Δ₀)` on `Sᗮ`. -/
theorem weyl_spectral_gap_ge {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0) {lamMaxA Δ₀ lam1 g : ℝ} (hg : 0 ≤ g)
    (hQ_S : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hQ_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ₀) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q y, y⟫_ℂ)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) :
    let S := LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)
    let H := (g : ℂ) • Hpen + Q
    (∀ x ∈ S, RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2) ∧
      (∀ y ∈ Sᗮ,
        (lamMaxA + (g * lam1 + Δ₀)) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    := by
  intro S H
  have hPS := (starProjection_range_toEuclideanLin hV).1
  have hHP : Hpen * (V * Vᴴ) = 0 := by
    have h0 := congrArg Matrix.conjTranspose hPH
    rwa [Matrix.conjTranspose_mul, hHpen.eq, (isHermitian_isometry_proj V).eq,
      Matrix.conjTranspose_zero] at h0
  have hH_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) H =
      (g : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen + Matrix.toEuclideanCLM (𝕜 := ℂ) Q := by
    dsimp [H]; rw [map_add]; congr 1
    exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (g : ℂ) Hpen
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxP : Matrix.toEuclideanCLM (𝕜 := ℂ) (V * Vᴴ) x = x := by
      rw [← hPS]; exact Submodule.starProjection_eq_self_iff.mpr hx
    have hHx : Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen x = 0 := by
      calc Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen x
          = (Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen * Matrix.toEuclideanCLM (𝕜 := ℂ) (V * Vᴴ)) x := by
            simp [hxP]
        _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (Hpen * (V * Vᴴ)) x := by rw [← map_mul]
        _ = 0 := by rw [hHP, map_zero, zero_apply]
    have hEq : Matrix.toEuclideanCLM (𝕜 := ℂ) H x = Matrix.toEuclideanCLM (𝕜 := ℂ) Q x := by
      rw [hH_clm, add_apply, smul_apply, hHx, smul_zero, zero_add]
    rw [hEq]; exact hQ_S x hx
  · have hsum : RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ =
        g * RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ +
          RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q y, y⟫_ℂ := by
      rw [hH_clm, add_apply, smul_apply, inner_add_left, inner_smul_left,
        Complex.conj_ofReal, map_add]
      change Complex.re ((g : ℂ) * _) + _ = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left (hHpen_Sperp y hy) hg
    have h2 := hQ_Sperp y hy
    linarith

/-- Concrete matrix-eigenvalue Weyl gap bound on the `Sᗮ` block `G = B + g • C`:
`g * λ_min(C) + (λ_min(B) - λ_max(A)) ≤ λ_min(B + g • C) - λ_max(A)` for `0 ≤ g`. -/
theorem eigenvalues₀_block_gap_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {A : TargetOp ι} {B C : TargetOp κ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) {g : ℝ} (hg : 0 ≤ g) :
    let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    let j₀ : Fin (Fintype.card κ) := ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hBC : (B + (g : ℂ) • C).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hB.eq, hC.eq]
    g * hC.eigenvalues₀ j₀ + (hB.eigenvalues₀ j₀ - hA.eigenvalues₀ i₀) ≤
      hBC.eigenvalues₀ j₀ - hA.eigenvalues₀ i₀ := by
  intro i₀ j₀ hBC
  have hgC_herm : ((g : ℂ) • C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hC.eq]
  have hweyl := hB.le_eigenvalues₀_add hgC_herm (i := j₀) (j := j₀) (k := j₀) (by
    dsimp [j₀]; have hpos : 0 < Fintype.card κ := Fintype.card_pos; omega)
  have hsmul : hgC_herm.eigenvalues₀ j₀ = g * hC.eigenvalues₀ j₀ := by
    let hCs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
    let hgs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hgC_herm
    let w := hCs.eigenvectorBasis finrank_euclideanSpace
    let μ : Fin (Fintype.card κ) → ℝ := fun k ↦ g * hC.eigenvalues₀ k
    have hμ : Antitone μ := fun _ _ hab ↦
      mul_le_mul_of_nonneg_left (hC.eigenvalues₀_antitone hab) hg
    have hw : ∀ k, Matrix.toEuclideanLin ((g : ℂ) • C) (w k) = (μ k : ℂ) • w k := fun k ↦ by
      have hk := hCs.apply_eigenvectorBasis finrank_euclideanSpace k
      change Matrix.toEuclideanLin C (w k) = ((hC.eigenvalues₀ k : ℝ) : ℂ) • w k at hk
      rw [map_smul, LinearMap.smul_apply, hk, smul_smul, Complex.ofReal_mul]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hgs
      finrank_euclideanSpace w hμ hw) j₀
  rw [hsmul] at hweyl
  linarith

private lemma re_inner_toEuclideanLin_isometry {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {M : QubitOp q} {A : TargetOp ι}
    (hA : A.IsHermitian) (hVA : Vᴴ * M * V = A) (u : EuclideanSpace ℂ ι) :
    let hAs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let x := Matrix.toEuclideanLin (𝕜 := ℂ) V u
    ‖x‖ = ‖u‖ ∧
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) M x, x⟫_ℂ =
        ∑ k, hA.eigenvalues₀ k *
          ‖(hAs.eigenvectorBasis finrank_euclideanSpace).repr u k‖ ^ 2 := by
  intro hAs x
  have hnorm : ‖x‖ = ‖u‖ := by
    have hsq : ‖x‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, ← inner_self_eq_norm_sq (𝕜 := ℂ) u]
      congr 1
      have h1 : x = Matrix.toEuclideanLin (𝕜 := ℂ) (1 : QubitOp q) x := by simp
      conv_lhs => rhs; rw [h1]
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin V 1 u]
      have hI : Vᴴ * (1 : QubitOp q) * V = 1 := by simp [hV.eq]
      rw [hI]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinner : RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) M x, x⟫_ℂ =
      RCLike.re ⟪Matrix.toEuclideanLin (𝕜 := ℂ) A u, u⟫_ℂ := by
    rw [Matrix.toEuclideanCLM_apply, ← inner_conj_symm _ x, RCLike.conj_re,
      Matrix.inner_toEuclideanLin_toEuclideanLin, hVA,
      ← inner_conj_symm (Matrix.toEuclideanLin (𝕜 := ℂ) A u) u, RCLike.conj_re]
  refine ⟨hnorm, hinner.trans ?_⟩
  exact hAs.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace u

/-- Compression Rayleigh bound: if `V` is an isometry and `A = Vᴴ * M * V` is Hermitian, then the
Rayleigh quotient of `M` on `range V` is bounded above by the largest eigenvalue `λ_max(A)`. -/
theorem re_inner_le_eigenvalues₀_zero_of_isometry {q : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V)
    {M : QubitOp q} {A : TargetOp ι} (hA : A.IsHermitian) (hVA : Vᴴ * M * V = A) :
    let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) M x, x⟫_ℂ ≤ hA.eigenvalues₀ i₀ * ‖x‖ ^ 2 := by
  intro i₀ x hx
  rcases LinearMap.mem_range.mp hx with ⟨u, rfl⟩
  obtain ⟨hnorm, hdiag⟩ := re_inner_toEuclideanLin_isometry hV hA hVA u
  let hAs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [hdiag, hnorm, show hA.eigenvalues₀ i₀ * ‖u‖ ^ 2 = ∑ k : Fin (Fintype.card ι),
      hA.eigenvalues₀ i₀ * ‖(hAs.eigenvectorBasis finrank_euclideanSpace).repr u k‖ ^ 2 by
    rw [← Finset.mul_sum, ← (hAs.eigenvectorBasis finrank_euclideanSpace).repr.norm_map,
      EuclideanSpace.norm_sq_eq]]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (hA.eigenvalues₀_antitone (Nat.zero_le _)) (sq_nonneg _)

/-- Compression Rayleigh lower bound: if `W` is an isometry and `G = Wᴴ * M * W` is Hermitian,
then the Rayleigh quotient of `M` on `range W` is bounded below by `λ_min(G)`. -/
theorem eigenvalues₀_last_le_re_inner_of_isometry {q : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {W : Matrix (QubitBasis q) κ ℂ} (hW : IsIsometry W)
    {M : QubitOp q} {G : TargetOp κ} (hG : G.IsHermitian) (hWG : Wᴴ * M * W = G) :
    let j₀ : Fin (Fintype.card κ) := ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∀ y ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) W),
      hG.eigenvalues₀ j₀ * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) M y, y⟫_ℂ := by
  intro j₀ y hy
  rcases LinearMap.mem_range.mp hy with ⟨v, rfl⟩
  obtain ⟨hnorm, hdiag⟩ := re_inner_toEuclideanLin_isometry hW hG hWG v
  let hGs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  rw [hdiag, hnorm, show hG.eigenvalues₀ j₀ * ‖v‖ ^ 2 = ∑ k : Fin (Fintype.card κ),
      hG.eigenvalues₀ j₀ * ‖(hGs.eigenvectorBasis finrank_euclideanSpace).repr v k‖ ^ 2 by
    rw [← Finset.mul_sum, ← (hGs.eigenvectorBasis finrank_euclideanSpace).repr.norm_map,
      EuclideanSpace.norm_sq_eq]]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (hG.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.2)) (sq_nonneg _)

/-! ### 3. Block Spectral Data for Davis Direct Rotation -/

private lemma l2_opNorm_offDiag_block {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian) :
    let P := V * Vᴴ
    ‖P * H * (1 - P) + (1 - P) * H * P‖ = ‖(1 - P) * H * P‖ := by
  intro P
  set S := LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)
  obtain ⟨hPS, hPSperp⟩ := starProjection_range_toEuclideanLin hV
  set P_S := S.starProjection
  set P_Sperp := Sᗮ.starProjection
  set H_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) H
  set R := (1 - P) * H * P
  set R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
  set V_off := P * H * (1 - P) + R
  set V_off_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) V_off
  have hR_clm : R_clm = P_Sperp ∘L H_clm ∘L P_S := by
    simp only [R_clm, R, map_mul, hPS, hPSperp]; rfl
  have hRadj_clm : R_clm.adjoint = P_S ∘L H_clm ∘L P_Sperp := by
    rw [hR_clm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      (isSelfAdjoint_starProjection S).adjoint_eq,
      (isSelfAdjoint_starProjection Sᗮ).adjoint_eq,
      Matrix.adjoint_toEuclideanCLM, hH.eq]; rfl
  have hV_clm : V_off_clm = R_clm.adjoint + R_clm := by
    have hPh : Pᴴ = P := (isHermitian_isometry_proj V).eq
    have hP1 : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
    have hRh : Rᴴ = P * H * (1 - P) := by
      simp [R, Matrix.conjTranspose_mul, hP1, hH.eq, hPh, Matrix.mul_assoc]
    dsimp [V_off_clm, V_off, R_clm]
    rw [← hRh, map_add, Matrix.adjoint_toEuclideanCLM]
  have hle : ‖V_off‖ ≤ ‖R‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM R]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have horth : ⟪R_clm.adjoint x, R_clm x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (by rw [hRadj_clm]; exact S.starProjection_apply_mem _)
        (by rw [hR_clm]; exact Sᗮ.starProjection_apply_mem _)
    have hPSp_idem : P_Sperp (P_Sperp x) = P_Sperp x :=
      Submodule.starProjection_eq_self_iff.mpr (Sᗮ.starProjection_apply_mem x)
    have hPS_idem : P_S (P_S x) = P_S x :=
      Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)
    have hR1 : R_clm.adjoint x = R_clm.adjoint (P_Sperp x) := by
      rw [hRadj_clm]; simp only [ContinuousLinearMap.comp_apply, hPSp_idem]
    have hR2 : R_clm x = R_clm (P_S x) := by
      rw [hR_clm]; simp only [ContinuousLinearMap.comp_apply, hPS_idem]
    have hsq : ‖V_off_clm x‖ ^ 2 ≤ (‖R_clm‖ * ‖x‖) ^ 2 := by
      conv_lhs =>
        rw [hV_clm, add_apply, sq,
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq, hR1, hR2]
      have h1 : ‖R_clm.adjoint (P_Sperp x)‖ ≤ ‖R_clm‖ * ‖P_Sperp x‖ := by
        simpa [ContinuousLinearMap.adjoint.norm_map] using R_clm.adjoint.le_opNorm (P_Sperp x)
      have h2 : ‖R_clm (P_S x)‖ ≤ ‖R_clm‖ * ‖P_S x‖ := R_clm.le_opNorm (P_S x)
      have hpy : ‖P_S x‖ ^ 2 + ‖P_Sperp x‖ ^ 2 = ‖x‖ ^ 2 :=
        (Submodule.norm_sq_eq_add_norm_sq_starProjection x S).symm
      calc ‖R_clm.adjoint (P_Sperp x)‖ ^ 2 + ‖R_clm (P_S x)‖ ^ 2
          ≤ (‖R_clm‖ * ‖P_Sperp x‖) ^ 2 + (‖R_clm‖ * ‖P_S x‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
              (pow_le_pow_left₀ (norm_nonneg _) h2 2)
        _ = ‖R_clm‖ ^ 2 * (‖P_S x‖ ^ 2 + ‖P_Sperp x‖ ^ 2) := by ring
        _ = (‖R_clm‖ * ‖x‖) ^ 2 := by rw [hpy]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hge : ‖R‖ ≤ ‖V_off‖ := by
    have hP2 : P * P = P := isometry_proj_mul_self hV
    have h0 : (1 - P) * P = 0 := by simp [Matrix.sub_mul, hP2]
    have h1 : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.sub_mul, Matrix.mul_sub, hP2]
    have hQ : (1 - P) * V_off * P = R := by
      have h00 : (1 - P) * P * H * (1 - P) * P = 0 := by
        rw [h0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      calc (1 - P) * (P * H * (1 - P) + R) * P
          = (1 - P) * P * H * (1 - P) * P + ((1 - P) * (1 - P)) * H * (P * P) := by
            dsimp [R]; noncomm_ring
        _ = R := by rw [h00, zero_add, h1, hP2]
    calc ‖R‖ = ‖(1 - P) * V_off * P‖ := by rw [hQ]
      _ ≤ (‖1 - P‖ * ‖V_off‖) * ‖P‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * ‖V_off‖) * 1 := by
          gcongr <;> [exact l2_opNorm_one_sub_isometry_proj_le_one hV;
            exact l2_opNorm_isometry_proj_le_one hV]
      _ = ‖V_off‖ := by ring
  exact le_antisymm hle hge

/-- Block spectral separation data comparing `H` to its block-diagonal truncation
`H₀ = P H P + (1 - P) H (1 - P)` when `κ = ‖(1 - P) * H * P‖ / Δ < 1 / 2`. -/
theorem diagBlock_spectral_data {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 2) :
    let S := LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)
    let P := V * Vᴴ
    let H₀ := P * H * P + (1 - P) * H * (1 - P)
    let E := EuclideanSpace ℂ (QubitBasis q)
    let H_op : E →ₗ[ℂ] E := (Matrix.toEuclideanCLM (𝕜 := ℂ) H : E →ₗ[ℂ] E)
    let H₀_op : E →ₗ[ℂ] E := (Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ : E →ₗ[ℂ] E)
    let T := Module.End.pointSpectralSubspace H_op (Set.Iic (lamMaxA + Δ / 2))
    H₀.IsHermitian ∧ ‖H - H₀‖ = ‖(1 - P) * H * P‖ ∧
      (∀ x ∈ S, Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ x ∈ S) ∧
      (∀ x ∈ S, RCLike.re ⟪H₀_op x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2) ∧
      (∀ y ∈ Tᗮ, (lamMaxA + Δ - ‖(1 - P) * H * P‖) * ‖y‖ ^ 2 ≤ RCLike.re ⟪H_op y, y⟫_ℂ) ∧
      Module.finrank ℂ T = Module.finrank ℂ S := by
  intro S P H₀ E H_op H₀_op T
  obtain ⟨hPS, hPSperp⟩ := starProjection_range_toEuclideanLin hV
  set P_S := S.starProjection
  set P_Sperp := Sᗮ.starProjection
  set H_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) H
  set H₀_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) H₀
  have hP_herm : P.IsHermitian := isHermitian_isometry_proj V
  have hQ_herm : (1 - P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
  have hH₀_herm : H₀.IsHermitian := by
    have h1 : (P * H * P)ᴴ = P * H * P := by
      calc (P * H * P)ᴴ = Pᴴ * (P * H)ᴴ := Matrix.conjTranspose_mul (P * H) P
        _ = P * (Hᴴ * Pᴴ) := by
          rw [Matrix.conjTranspose_mul P H]
          exact congrArg (· * (Hᴴ * Pᴴ)) hP_herm.eq
        _ = P * (H * P) := by rw [hP_herm.eq, hH.eq]
        _ = P * H * P := (Matrix.mul_assoc P H P).symm
    have h2 : ((1 - P) * H * (1 - P))ᴴ = (1 - P) * H * (1 - P) := by
      calc ((1 - P) * H * (1 - P))ᴴ = (1 - P)ᴴ * ((1 - P) * H)ᴴ :=
            Matrix.conjTranspose_mul ((1 - P) * H) (1 - P)
        _ = (1 - P) * (Hᴴ * (1 - P)ᴴ) := by
          rw [Matrix.conjTranspose_mul (1 - P) H]
          exact congrArg (· * (Hᴴ * (1 - P)ᴴ)) hQ_herm.eq
        _ = (1 - P) * (H * (1 - P)) := by rw [hQ_herm.eq, hH.eq]
        _ = (1 - P) * H * (1 - P) := (Matrix.mul_assoc (1 - P) H (1 - P)).symm
    dsimp [H₀]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, h1, h2]
  have hnorm_diff : ‖H - H₀‖ = ‖(1 - P) * H * P‖ := by
    rw [show H - H₀ = P * H * (1 - P) + (1 - P) * H * P by dsimp [H₀]; noncomm_ring]
    exact l2_opNorm_offDiag_block hV hH
  have hH₀_clm : H₀_clm = P_S ∘L H_clm ∘L P_S + P_Sperp ∘L H_clm ∘L P_Sperp := by
    simp only [H₀_clm, H₀, map_add, map_mul, hPS, hPSperp]; rfl
  have hS_inv : ∀ x ∈ S, H₀_clm x ∈ S := fun x hx ↦ by
    have hxQ : P_Sperp x = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hx
    rw [hH₀_clm]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hxQ, map_zero, add_zero]
    exact S.starProjection_apply_mem _
  have hSperp_inv : ∀ y ∈ Sᗮ, H₀_clm y ∈ Sᗮ := fun y hy ↦ by
    have hyP : P_S y = 0 := Submodule.starProjection_apply_eq_zero_iff (K := S).mpr hy
    rw [hH₀_clm]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hyP, map_zero, zero_add]
    exact Sᗮ.starProjection_apply_mem _
  have hH₀_S : ∀ x ∈ S, RCLike.re ⟪H₀_op x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2 := fun x hx ↦ by
    have hxP : P_S x = x := Submodule.starProjection_eq_self_iff.mpr hx
    have hxQ : P_Sperp x = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hx
    have hinner : ⟪H₀_op x, x⟫_ℂ = ⟪H_clm x, x⟫_ℂ := by
      change ⟪H₀_clm x, x⟫_ℂ = ⟪H_clm x, x⟫_ℂ
      rw [hH₀_clm]
      simp only [add_apply, ContinuousLinearMap.comp_apply, hxQ, map_zero,
        add_zero, hxP]
      change ⟪S.starProjection (H_clm x), x⟫_ℂ = ⟪H_clm x, x⟫_ℂ
      rw [S.inner_starProjection_left_eq_right]; exact congrArg (⟪H_clm x, ·⟫_ℂ) hxP
    rw [hinner]; exact hS_le x hx
  have hH₀_Sperp : ∀ y ∈ Sᗮ, (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪H₀_op y, y⟫_ℂ := fun y hy ↦ by
    have hyP : P_S y = 0 := Submodule.starProjection_apply_eq_zero_iff (K := S).mpr hy
    have hyQ : P_Sperp y = y := Submodule.starProjection_eq_self_iff.mpr hy
    have hinner : ⟪H₀_op y, y⟫_ℂ = ⟪H_clm y, y⟫_ℂ := by
      change ⟪H₀_clm y, y⟫_ℂ = ⟪H_clm y, y⟫_ℂ
      rw [hH₀_clm]
      simp only [add_apply, ContinuousLinearMap.comp_apply, hyP, map_zero,
        zero_add, hyQ]
      change ⟪Sᗮ.starProjection (H_clm y), y⟫_ℂ = ⟪H_clm y, y⟫_ℂ
      rw [Sᗮ.inner_starProjection_left_eq_right]; exact congrArg (⟪H_clm y, ·⟫_ℂ) hyQ
    rw [hinner]; exact hSperp_ge y hy
  have hcommP : P_S * H₀_clm = H₀_clm * P_S := by
    apply ContinuousLinearMap.ext; intro v
    have h1 : H₀_clm (P_S v) ∈ S := hS_inv _ (S.starProjection_apply_mem v)
    have h2 : H₀_clm (P_Sperp v) ∈ Sᗮ := hSperp_inv _ (Sᗮ.starProjection_apply_mem v)
    calc P_S (H₀_clm v) = P_S (H₀_clm (P_S v + P_Sperp v)) := by
          rw [Submodule.starProjection_add_starProjection_orthogonal]
      _ = P_S (H₀_clm (P_S v)) + P_S (H₀_clm (P_Sperp v)) := by rw [map_add, map_add]
      _ = H₀_clm (P_S v) := by
          rw [Submodule.starProjection_eq_self_iff.mpr h1,
            Submodule.starProjection_apply_eq_zero_iff (K := S).mpr h2, add_zero]
  have hcommQ : P_Sperp * H₀_clm = H₀_clm * P_Sperp := by
    rw [show P_Sperp = 1 - P_S from Submodule.starProjection_orthogonal' S,
      sub_mul, mul_sub, one_mul, mul_one, hcommP]
  let c := lamMaxA + Δ / 2
  have hH₀_symm : H₀_op.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀_herm
  have hH_symm : H_op.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hS_eq : S = Module.End.pointSpectralSubspace H₀_op (Set.Iic c) := by
    refine le_antisymm ?_ (Module.End.pointSpectralSubspace_le_iff.mpr fun μ hμ x hx ↦ ?_)
    · have hS_symm := hH₀_symm.restrict_invariant (fun x hx ↦ hS_inv x hx)
      let b := hS_symm.eigenvectorBasis rfl
      intro x hx
      rw [show x = S.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      have hbi_eig : H₀_op (b i : E) = (hS_symm.eigenvalues rfl i : ℂ) • (b i : E) :=
        congrArg Subtype.val (hS_symm.apply_eigenvectorBasis rfl i)
      have hbi_ne : (b i : E) ≠ 0 := by exact_mod_cast b.orthonormal.ne_zero i
      have hle_lam : hS_symm.eigenvalues rfl i ≤ lamMaxA :=
        Module.End.pointSpectrumIn_iff.mp
          (Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le hH₀_S)
          (b i : E) (b i).2 hbi_ne _ hbi_eig
      exact Module.End.eigenspace_le_pointSpectralSubspace (by dsimp [c]; linarith : _ ≤ c)
        (Module.End.mem_eigenspace_iff.mpr hbi_eig)
    · rw [Module.End.mem_eigenspace_iff] at hx
      have hQx : H₀_op (P_Sperp x) = (μ : ℂ) • (P_Sperp x) := by
        change H₀_clm (P_Sperp x) = (μ : ℂ) • (P_Sperp x)
        rw [← mul_apply_eq_comp, ← hcommQ, mul_apply_eq_comp]
        change P_Sperp (H₀_op x) = (μ : ℂ) • (P_Sperp x)
        rw [hx, map_smul]
        simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
      have hQzero : P_Sperp x = 0 := by
        by_contra hne
        have hge : lamMaxA + Δ ≤ μ :=
          Module.End.pointSpectrumIn_iff.mp
            (Module.End.pointSpectrumIn_Ici_of_le_re_inner_apply_self hH₀_Sperp)
            (P_Sperp x) (Sᗮ.starProjection_apply_mem x) hne _ hQx
        have hle : μ ≤ c := hμ
        dsimp [c] at hle
        linarith
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := S) x, hQzero, add_zero]
      exact S.starProjection_apply_mem x
  have heig₀_dich : ∀ i : Fin (Fintype.card (QubitBasis q)),
      hH₀_herm.eigenvalues₀ i ≤ lamMaxA ∨ lamMaxA + Δ ≤ hH₀_herm.eigenvalues₀ i := fun i ↦ by
    let v := hH₀_symm.eigenvectorBasis finrank_euclideanSpace i
    have hv_ne : v ≠ 0 := (hH₀_symm.eigenvectorBasis finrank_euclideanSpace).orthonormal.ne_zero i
    have hv_eig : H₀_op v = (hH₀_herm.eigenvalues₀ i : ℂ) • v :=
      hH₀_symm.apply_eigenvectorBasis finrank_euclideanSpace i
    by_cases hPv : P_S v = 0
    · have hQv : P_Sperp v = v := by rw [Submodule.starProjection_orthogonal_val, hPv, sub_zero]
      exact Or.inr (Module.End.pointSpectrumIn_iff.mp
        (Module.End.pointSpectrumIn_Ici_of_le_re_inner_apply_self hH₀_Sperp)
        v (hQv ▸ Sᗮ.starProjection_apply_mem v) hv_ne _ hv_eig)
    · have hPv_eig : H₀_op (P_S v) = (hH₀_herm.eigenvalues₀ i : ℂ) • (P_S v) := by
        change H₀_clm (P_S v) = _
        rw [← mul_apply_eq_comp, ← hcommP, mul_apply_eq_comp]
        change P_S (H₀_op v) = _; rw [hv_eig, map_smul]
      exact Or.inl (Module.End.pointSpectrumIn_iff.mp
        (Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le hH₀_S)
        (P_S v) (S.starProjection_apply_mem v) hPv _ hPv_eig)
  have hR_lt : ‖(1 - P) * H * P‖ < Δ / 2 := by
    have hlt := (div_lt_iff₀ hΔ).mp hκ; linarith
  have heig_iff : ∀ i, hH.eigenvalues₀ i ≤ c ↔ hH₀_herm.eigenvalues₀ i ≤ c := fun i ↦ by
    have hw := hH.abs_eigenvalues₀_sub_le_norm hH₀_herm i
    rw [hnorm_diff] at hw
    obtain ⟨hw1, hw2⟩ := abs_le.mp hw
    dsimp [c]
    rcases heig₀_dich i with hlo | hhi <;> constructor <;> intro _ <;> linarith
  have hfinrank : Module.finrank ℂ T = Module.finrank ℂ S := by
    rw [hS_eq, hH_symm.finrank_pointSpectralSubspace finrank_euclideanSpace (Set.Iic c),
      hH₀_symm.finrank_pointSpectralSubspace finrank_euclideanSpace (Set.Iic c)]
    congr 1; ext i; exact heig_iff i
  have hT_inv : ∀ x ∈ T, H_op x ∈ T := fun x hx ↦
    Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)
  have hTperp_inv : ∀ y ∈ Tᗮ, H_op y ∈ Tᗮ := fun y hy ↦
    (T.mem_orthogonal _).mpr fun x hx ↦ by
      rw [← hH_symm x y]; exact (T.mem_orthogonal _).mp hy (H_op x) (hT_inv x hx)
  have hTperp :
      Module.End.PointSpectrumIn H_op Tᗮ (Set.Ici (lamMaxA + Δ - ‖(1 - P) * H * P‖)) := by
    rw [Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset]
    intro ν hν
    have hgt : c < ν := by
      simpa [Set.mem_compl_iff, Set.mem_Iic] using
        Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
          (Module.End.pointSpectrumIn_orthogonal_pointSpectralSubspace H_op (Set.Iic c)) hν
    obtain ⟨x, _, hx0, hx⟩ := Module.End.mem_restrictedPointSpectrum_iff.mp hν
    let b := hH_symm.eigenvectorBasis finrank_euclideanSpace
    obtain ⟨i, hi⟩ : ∃ i, ⟪b i, x⟫_ℂ ≠ 0 := by
      by_contra! hall; apply hx0
      exact b.repr.injective (by ext i; simp [OrthonormalBasis.repr_apply_apply, hall i])
    have h1 : ⟪b i, H_op x⟫_ℂ = (ν : ℂ) * ⟪b i, x⟫_ℂ := by
      rw [hx, inner_smul_right]
      simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    have h2 : ⟪b i, H_op x⟫_ℂ = (hH.eigenvalues₀ i : ℂ) * ⟪b i, x⟫_ℂ := by
      rw [← hH_symm (b i) x]
      have hbi : H_op (b i) = (hH.eigenvalues₀ i : ℂ) • b i :=
        hH_symm.apply_eigenvectorBasis finrank_euclideanSpace i
      rw [hbi, inner_smul_left, Complex.conj_ofReal]
    have hνi : hH.eigenvalues₀ i = ν := by
      have hceq : ((hH.eigenvalues₀ i : ℂ) - (ν : ℂ)) * ⟪b i, x⟫_ℂ = 0 := by
        linear_combination h2.symm.trans h1
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hceq).resolve_right hi)
    have hgt₀ : ¬ hH₀_herm.eigenvalues₀ i ≤ c := by rw [← heig_iff i, hνi]; exact not_le_of_gt hgt
    have hhi₀ : lamMaxA + Δ ≤ hH₀_herm.eigenvalues₀ i :=
      (heig₀_dich i).resolve_left (fun hle ↦ hgt₀ (by dsimp [c]; linarith))
    have hw := hH.abs_eigenvalues₀_sub_le_norm hH₀_herm i
    rw [hnorm_diff] at hw
    change lamMaxA + Δ - ‖(1 - P) * H * P‖ ≤ ν
    linarith [(abs_le.mp hw).1]
  have hTperp_re : ∀ y ∈ Tᗮ, (lamMaxA + Δ - ‖(1 - P) * H * P‖) * ‖y‖ ^ 2 ≤
      RCLike.re ⟪H_op y, y⟫_ℂ :=
    fun y hy ↦ hH_symm.le_re_inner_apply_self_of_pointSpectrumIn hTperp_inv hTperp hy
  exact ⟨hH₀_herm, hnorm_diff, hS_inv, hH₀_S, hTperp_re, hfinrank⟩

/-! ### 4. Ground-Space Spectral Gap Preservation Under Kronecker Sums -/

private lemma posSemidef_sub_smul_one_sub_proj {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    (hPH : (V * Vᴴ) * H = 0) {lam : ℝ}
    (hSperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ) :
    (H - (lam : ℂ) • ((1 : QubitOp q) - V * Vᴴ)).PosSemidef := by
  set P := V * Vᴴ
  set M := H - (lam : ℂ) • (1 - P)
  have hPh : P.IsHermitian := isHermitian_isometry_proj V
  have hMh : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hPh.eq, hH.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hMh, fun x ↦ ?_⟩
  let u : EuclideanSpace ℂ (QubitBasis q) := WithLp.toLp 2 x
  have hinner_eq : star x ⬝ᵥ (M *ᵥ x) = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  rw [hinner_eq]
  have him : (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ).im = 0 := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMh
    have hconj : star ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ =
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm]; exact hsym u u
    have him' := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  have hreal_eq : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ =
      ((RCLike.re ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using him)
  rw [hreal_eq, Complex.zero_le_real]
  set S := LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)
  obtain ⟨hPS, hPSperp⟩ := starProjection_range_toEuclideanLin hV
  set y := Sᗮ.starProjection u
  set z := S.starProjection u
  have hy_mem : y ∈ Sᗮ := Sᗮ.starProjection_apply_mem u
  have hzy : u = z + y := (Submodule.starProjection_add_starProjection_orthogonal u).symm
  have hHP : H * P = 0 := by
    have h0 := congrArg Matrix.conjTranspose hPH
    rwa [Matrix.conjTranspose_mul, hH.eq, hPh.eq, Matrix.conjTranspose_zero] at h0
  have hHz : Matrix.toEuclideanCLM (𝕜 := ℂ) H z = 0 := by
    have hzP : Matrix.toEuclideanCLM (𝕜 := ℂ) P z = z := by
      rw [← hPS]; exact Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem u)
    calc Matrix.toEuclideanCLM (𝕜 := ℂ) H z
        = (Matrix.toEuclideanCLM (𝕜 := ℂ) H * Matrix.toEuclideanCLM (𝕜 := ℂ) P) z := by simp [hzP]
      _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (H * P) z := by rw [← map_mul]
      _ = 0 := by rw [hHP, map_zero, zero_apply]
  have hHy_orth : ⟪z, Matrix.toEuclideanCLM (𝕜 := ℂ) H y⟫_ℂ = 0 := by
    have hPHy : Matrix.toEuclideanCLM (𝕜 := ℂ) P (Matrix.toEuclideanCLM (𝕜 := ℂ) H y) = 0 := by
      calc Matrix.toEuclideanCLM (𝕜 := ℂ) P (Matrix.toEuclideanCLM (𝕜 := ℂ) H y)
          = Matrix.toEuclideanCLM (𝕜 := ℂ) (P * H) y := by rw [map_mul]; rfl
        _ = 0 := by rw [hPH, map_zero, zero_apply]
    have hmem : Matrix.toEuclideanCLM (𝕜 := ℂ) H y ∈ Sᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff (K := S), hPS]
      exact hPHy
    exact Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem u) hmem
  have hH_re : RCLike.re ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H u⟫_ℂ =
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ := by
    conv_lhs => rw [hzy]
    rw [map_add, hHz, zero_add, inner_add_left, hHy_orth, zero_add,
      Matrix.toEuclideanCLM_apply, Matrix.isSymmetric_toEuclideanLin_iff.mpr hH y y]
  have hQ_re : RCLike.re ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) u⟫_ℂ = ‖y‖ ^ 2 := by
    rw [← hPSperp]
    calc RCLike.re ⟪u, Sᗮ.starProjection u⟫_ℂ
        = RCLike.re ⟪u, Sᗮ.starProjection (Sᗮ.starProjection u)⟫_ℂ := by
          rw [Submodule.starProjection_eq_self_iff.mpr (Sᗮ.starProjection_apply_mem u)]
      _ = RCLike.re ⟪Sᗮ.starProjection u, Sᗮ.starProjection u⟫_ℂ := by
          rw [← Sᗮ.inner_starProjection_left_eq_right]
      _ = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  have hM_re : RCLike.re ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M u⟫_ℂ =
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ - lam * ‖y‖ ^ 2 := by
    have hM_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) M =
        Matrix.toEuclideanCLM (𝕜 := ℂ) H -
          (lam : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) := by
      dsimp [M]; rw [map_sub]; congr 1
      exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (lam : ℂ) (1 - P)
    rw [hM_clm, sub_apply, smul_apply, inner_sub_right, inner_smul_right, map_sub]
    change _ - Complex.re ((lam : ℂ) * _) = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change RCLike.re ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H u⟫_ℂ -
        lam * RCLike.re ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) u⟫_ℂ = _
    rw [hH_re, hQ_re]
  rw [hM_re]
  linarith [hSperp y hy_mem]

/-- Kronecker-sum penalty gap preservation (`appendix.tex:152-162`): if `Hpen₁` and `Hpen₂` vanish
on `S₁ = range V₁` and `S₂ = range V₂` with spectral gaps `lam1, lam2 ≥ 0` on `S₁ᗮ, S₂ᗮ`, then
`Hpen = Hpen₁ ⊗ 1 + 1 ⊗ Hpen₂` vanishes on `S = range (kronIsometry V₁ V₂)` and has spectral gap
at least `min lam1 lam2` on `Sᗮ`. -/
theorem kronQubit_penalty_gap_ge {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} (hV₁ : IsIsometry V₁)
    {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ} (hV₂ : IsIsometry V₂)
    {Hpen₁ : QubitOp q₁} (hH₁ : Hpen₁.IsHermitian) (hPH₁ : (V₁ * V₁ᴴ) * Hpen₁ = 0)
    {Hpen₂ : QubitOp q₂} (hH₂ : Hpen₂.IsHermitian) (hPH₂ : (V₂ * V₂ᴴ) * Hpen₂ = 0)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hS₁ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V₁))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₁ y, y⟫_ℂ)
    (hS₂ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V₂))ᗮ,
      lam2 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₂ y, y⟫_ℂ) :
    let V := kronIsometry V₁ V₂
    let Hpen := kronQubit Hpen₁ 1 + kronQubit 1 Hpen₂
    Hpen.IsHermitian ∧ (V * Vᴴ) * Hpen = 0 ∧
      ∀ w ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
        min lam1 lam2 * ‖w‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen w, w⟫_ℂ := by
  intro V Hpen
  set P₁ := V₁ * V₁ᴴ
  set P₂ := V₂ * V₂ᴴ
  set P := V * Vᴴ
  have hH_herm : Hpen.IsHermitian := by
    dsimp [Hpen]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, kronQubit_conjTranspose,
      kronQubit_conjTranspose, hH₁.eq, hH₂.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  have hPeq : P = kronQubit P₁ P₂ := kronIsometry_mul_conjTranspose V₁ V₂
  have hPH : P * Hpen = 0 := by
    rw [hPeq, Matrix.mul_add, kronQubit_mul, kronQubit_mul, hPH₁, hPH₂,
      Matrix.mul_one, Matrix.mul_one]
    have hz₁ : kronQubit (0 : QubitOp q₁) P₂ = 0 := by ext σ τ; simp
    have hz₂ : kronQubit P₁ (0 : QubitOp q₂) = 0 := by ext σ τ; simp
    rw [hz₁, hz₂, add_zero]
  refine ⟨hH_herm, hPH, fun w hw ↦ ?_⟩
  set lam := min lam1 lam2
  have hlam_nn : 0 ≤ lam := le_min hlam1 hlam2
  have hpsd₁ : (Hpen₁ - (lam : ℂ) • ((1 : QubitOp q₁) - P₁)).PosSemidef :=
    posSemidef_sub_smul_one_sub_proj hV₁ hH₁ hPH₁ fun y hy ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hS₁ y hy)
  have hpsd₂ : (Hpen₂ - (lam : ℂ) • ((1 : QubitOp q₂) - P₂)).PosSemidef :=
    posSemidef_sub_smul_one_sub_proj hV₂ hH₂ hPH₂ fun y hy ↦
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hS₂ y hy)
  have hQ₁_psd : ((1 : QubitOp q₁) - P₁).PosSemidef := by
    have hq : ((1 : QubitOp q₁) - P₁)ᴴ * ((1 : QubitOp q₁) - P₁) = (1 : QubitOp q₁) - P₁ := by
      have h1 : ((1 : QubitOp q₁) - P₁)ᴴ = 1 - P₁ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (isHermitian_isometry_proj V₁).eq]
      calc ((1 : QubitOp q₁) - P₁)ᴴ * ((1 : QubitOp q₁) - P₁) = (1 - P₁) * (1 - P₁) := by rw [h1]
        _ = 1 - P₁ - P₁ + P₁ * P₁ := by noncomm_ring
        _ = 1 - P₁ := by dsimp [P₁]; rw [isometry_proj_mul_self hV₁]; abel
    rw [← hq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQ₂_psd : ((1 : QubitOp q₂) - P₂).PosSemidef := by
    have hq : ((1 : QubitOp q₂) - P₂)ᴴ * ((1 : QubitOp q₂) - P₂) = (1 : QubitOp q₂) - P₂ := by
      have h1 : ((1 : QubitOp q₂) - P₂)ᴴ = 1 - P₂ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (isHermitian_isometry_proj V₂).eq]
      calc ((1 : QubitOp q₂) - P₂)ᴴ * ((1 : QubitOp q₂) - P₂) = (1 - P₂) * (1 - P₂) := by rw [h1]
        _ = 1 - P₂ - P₂ + P₂ * P₂ := by noncomm_ring
        _ = 1 - P₂ := by dsimp [P₂]; rw [isometry_proj_mul_self hV₂]; abel
    rw [← hq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hk₁ :
      (kronQubit (Hpen₁ - (lam : ℂ) • ((1 : QubitOp q₁) - P₁)) (1 : QubitOp q₂)).PosSemidef := by
    rw [kronQubit_def]
    exact (hpsd₁.kronecker Matrix.PosSemidef.one).submatrix (finSplitEquiv q₁ q₂)
  have hk₂ :
      (kronQubit (1 : QubitOp q₁) (Hpen₂ - (lam : ℂ) • ((1 : QubitOp q₂) - P₂))).PosSemidef := by
    rw [kronQubit_def]
    exact (Matrix.PosSemidef.one.kronecker hpsd₂).submatrix (finSplitEquiv q₁ q₂)
  have hk₃ : (lam • kronQubit ((1 : QubitOp q₁) - P₁) ((1 : QubitOp q₂) - P₂)).PosSemidef := by
    rw [kronQubit_def]
    exact ((hQ₁_psd.kronecker hQ₂_psd).submatrix (finSplitEquiv q₁ q₂)).smul hlam_nn
  set Qtot : QubitOp (q₁ + q₂) := 1 - P
  set M : QubitOp (q₁ + q₂) := Hpen - (lam : ℂ) • Qtot
  have htot : M.PosSemidef := by
    have h11 : (1 : QubitOp (q₁ + q₂)) = kronQubit 1 1 := kronQubit_one_one.symm
    have heq : M =
        kronQubit (Hpen₁ - (lam : ℂ) • ((1 : QubitOp q₁) - P₁)) (1 : QubitOp q₂) +
          kronQubit (1 : QubitOp q₁) (Hpen₂ - (lam : ℂ) • ((1 : QubitOp q₂) - P₂)) +
          lam • kronQubit ((1 : QubitOp q₁) - P₁) ((1 : QubitOp q₂) - P₂) := by
      ext σ τ
      simp only [M, Qtot, Hpen, hPeq, h11, kronQubit_def, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
        smul_eq_mul]
      ring
    rw [heq]; exact (hk₁.add hk₂).add hk₃
  have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp htot).2 w.ofLp
  have hinner : star w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ⟪w, Matrix.toEuclideanCLM (𝕜 := ℂ) M w⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  rw [hinner] at hdot
  have hre : 0 ≤ RCLike.re ⟪w, Matrix.toEuclideanCLM (𝕜 := ℂ) M w⟫_ℂ := by
    simpa using (Complex.le_def.mp hdot).1
  have hwQ : Matrix.toEuclideanCLM (𝕜 := ℂ) Qtot w = w := by
    dsimp [Qtot]
    rw [← (starProjection_range_toEuclideanLin (kronIsometry_isIsometry hV₁ hV₂)).2]
    exact Submodule.starProjection_eq_self_iff.mpr hw
  have htot_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) M =
      Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen - (lam : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) Qtot := by
    dsimp [M]; rw [map_sub]; congr 1
    exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (lam : ℂ) Qtot
  rw [htot_clm, sub_apply, smul_apply, hwQ, inner_sub_right, inner_smul_right, map_sub] at hre
  change 0 ≤ RCLike.re ⟪w, Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen w⟫_ℂ -
    Complex.re ((lam : ℂ) * ⟪w, w⟫_ℂ) at hre
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show Complex.re ⟪w, w⟫_ℂ = ‖w‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) w,
    Matrix.toEuclideanCLM_apply,
    ← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_herm w w] at hre
  rw [Matrix.toEuclideanCLM_apply]
  linarith

end

end Papers.arxiv_2401_08550
