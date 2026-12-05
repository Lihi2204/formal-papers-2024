module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.EvolutionBound
public import Papers.arxiv_2401_08550.Perturbative.SchriefferWolff
public import Papers.arxiv_2401_08550.Perturbative.Simulation
public import Papers.arxiv_2401_08550.Perturbative.SpectralGap
public import Papers.arxiv_2401_08550.Rules

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbative Hamiltonian Embedding and Composition Rules

Formalizes the perturbative Hamiltonian embedding theorem (`thm:perturbative-thm`,
`main.tex:319-356`, `appendix.tex:97-141`) and the four perturbative composition rules
(`appendix.tex:147-163`), and re-exports the spectral-gap, Schrieffer-Wolff, simulation-error,
interaction-picture, `qDRIFT`, and Trotter-bound submodules under `Papers.«arxiv-2401.08550»`.

## Main declarations

- `Papers.«arxiv-2401.08550».perturbative_embedding_of_spectral_bounds`,
  `perturbative_embedding_asymptotic_with`, `perturbative_embedding_asymptotic`,
  `perturbative_embedding_arbitrarily_accurate` (`thm:perturbative-thm`).
- `Papers.«arxiv-2401.08550».perturbative_addition`, `perturbative_multiplication`,
  `perturbative_composition`, `perturbative_tensorProduct` (`appendix.tex:147-163`).

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `main.tex:319-356` (`\label{thm:perturbative-thm}`) and `appendix.tex:97-141`:
  `perturbative_embedding_of_spectral_bounds`, `perturbative_embedding_asymptotic`,
  `perturbative_embedding_arbitrarily_accurate`.
- `appendix.tex:147-163`: `perturbative_addition`, `perturbative_multiplication`,
  `perturbative_composition`, `perturbative_tensorProduct`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. Perturbative Hamiltonian Embedding Theorem (`thm:perturbative-thm`) -/

/-- Quantitative perturbative embedding theorem (`thm:perturbative-thm` / `thm:dir-rotation`):
for `H = g • Hpen + Q` with `(V * Vᴴ) * Hpen = 0` and Weyl gap `Δ = g * lam1 + Δ₀ > 0` satisfying
`‖(1 - V * Vᴴ) * Q * (V * Vᴴ)‖ / Δ < 1 / 16`, `H` is a witnessed `(q, 2√2 κ, 5‖R‖κ)`-embedding
of `A = Vᴴ * Q * V` via `V`. -/
theorem perturbative_embedding_of_spectral_bounds {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hQ : Q.IsHermitian) (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0)
    {A : TargetOp ι} (hVA : Vᴴ * Q * V = A) {lamMaxA Δ₀ lam1 g : ℝ} (hg : 0 ≤ g)
    (hΔ : 0 < g * lam1 + Δ₀)
    (hQ_S : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hQ_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ₀) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q y, y⟫_ℂ)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * Q * (V * Vᴴ)‖ / (g * lam1 + Δ₀) < 1 / 16) :
    let H := (g : ℂ) • Hpen + Q
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let κ := ‖R‖ / (g * lam1 + Δ₀)
    ∃ U : QubitOp q, IsEmbeddingWith q (2 * Real.sqrt 2 * κ) (5 * ‖R‖ * κ) H A V U := by
  intro H R κ
  have hH : H.IsHermitian := isHermitian_perturbativeHam hQ hHpen g
  have hVA_H : Vᴴ * H * V = A :=
    (isometry_conjTranspose_mul_perturbativeHam_mul hV hPH Q g).trans hVA
  obtain ⟨hS_le, hSperp_ge⟩ := weyl_spectral_gap_ge hV hHpen hPH hg hQ_S hQ_Sperp hHpen_Sperp
  have hR_eq : (1 - V * Vᴴ) * H * (V * Vᴴ) = R :=
    offDiag_perturbativeHam_eq (isHermitian_isometry_proj V) hHpen hPH g
  have hκ' : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / (g * lam1 + Δ₀) < 1 / 16 := by
    rwa [hR_eq]
  have hEmb := schriefferWolff_isEmbeddingWith hV hH hVA_H hΔ hS_le hSperp_ge hκ'
  simpa only [hR_eq] using hEmb

private lemma rayleigh_abs_le_opNorm {q : ℕ} (Q : QubitOp q)
    (z : EuclideanSpace ℂ (QubitBasis q)) :
    |RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q z, z⟫_ℂ| ≤ ‖Q‖ * ‖z‖ ^ 2 := by
  have h1 : |RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q z, z⟫_ℂ| ≤
      ‖⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q z, z⟫_ℂ‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q z, z⟫_ℂ‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q z‖ * ‖z‖ :=
    norm_inner_le_norm _ _
  have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q z‖ ≤ ‖Q‖ * ‖z‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using (Matrix.toEuclideanCLM (𝕜 := ℂ) Q).le_opNorm z
  calc |RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q z, z⟫_ℂ|
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q z‖ * ‖z‖ := h1.trans h2
    _ ≤ (‖Q‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg z)
    _ = ‖Q‖ * ‖z‖ ^ 2 := by ring

/-- Witnessed asymptotic form of `thm:perturbative-thm` (`main.tex:351-353`): when `Hpen` vanishes
on `range V` and has spectral gap `lam1 > 0` on `(range V)ᗮ`, for all `g ≥ g₀` there exists a
witnessed `(q, η, ε)`-embedding of `A = Vᴴ * Q * V` into `g • Hpen + Q` along `V` with
`η ≤ C₁ / g` and `ε ≤ C₂ * ‖R‖ / g`. -/
theorem perturbative_embedding_asymptotic_with {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hQ : Q.IsHermitian) (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0)
    {A : TargetOp ι} (hVA : Vᴴ * Q * V = A) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) :
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam1
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / lam1
    let C₂ := 10 * ‖R‖ / lam1
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ g : ℝ, g₀ ≤ g → ∃ (η ε : ℝ) (U : QubitOp q),
        η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
          IsEmbeddingWith q η ε ((g : ℂ) • Hpen + Q) A V U := by
  intro R g₀ C₁ C₂
  have hg₀_pos : 0 < g₀ := div_pos (by positivity) hlam1
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  refine ⟨hg₀_pos, hC₁_nn, hC₂_nn, fun g hg ↦ ?_⟩
  have hg_pos : 0 < g := hg₀_pos.trans_le hg
  have hglam : 32 * ‖R‖ + 4 * ‖Q‖ + 1 ≤ g * lam1 := (div_le_iff₀ hlam1).mp hg
  set Δ := g * lam1 + (-2 * ‖Q‖)
  have hΔ_half : g * lam1 / 2 ≤ Δ := by dsimp [Δ]; linarith [norm_nonneg R]
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (half_pos (mul_pos hg_pos hlam1)) hΔ_half
  have h16R : 16 * ‖R‖ < Δ := by dsimp [Δ]; linarith [norm_nonneg R, norm_nonneg Q]
  have hκ_lt : ‖R‖ / Δ < 1 / 16 := (div_lt_iff₀ hΔ_pos).mpr (by linarith)
  have hQ_S : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q x, x⟫_ℂ ≤ ‖Q‖ * ‖x‖ ^ 2 :=
    fun x _ ↦ (le_abs_self _).trans (rayleigh_abs_le_opNorm Q x)
  have hQ_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (‖Q‖ + (-2 * ‖Q‖)) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q y, y⟫_ℂ := by
    intro y _
    have hle := neg_abs_le (RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Q y, y⟫_ℂ)
    linarith [rayleigh_abs_le_opNorm Q y]
  obtain ⟨U, hEmb⟩ := perturbative_embedding_of_spectral_bounds hV hQ hHpen hPH hVA hg_pos.le
    hΔ_pos hQ_S hQ_Sperp hHpen_Sperp hκ_lt
  set κ := ‖R‖ / Δ
  have hκ_le : κ ≤ 2 * ‖R‖ / (g * lam1) := by
    have hinv : 1 / Δ ≤ 1 / (g * lam1 / 2) :=
      one_div_le_one_div_of_le (half_pos (mul_pos hg_pos hlam1)) hΔ_half
    calc κ = ‖R‖ * (1 / Δ) := div_eq_mul_one_div _ _
      _ ≤ ‖R‖ * (1 / (g * lam1 / 2)) := mul_le_mul_of_nonneg_left hinv (norm_nonneg R)
      _ = 2 * ‖R‖ / (g * lam1) := by ring
  have hη_le : 2 * Real.sqrt 2 * κ ≤ C₁ / g := by
    calc 2 * Real.sqrt 2 * κ ≤ 2 * Real.sqrt 2 * (2 * ‖R‖ / (g * lam1)) := by gcongr
      _ = C₁ / g := by dsimp [C₁]; ring
  have hε_le : 5 * ‖R‖ * κ ≤ C₂ * ‖R‖ / g := by
    calc 5 * ‖R‖ * κ ≤ 5 * ‖R‖ * (2 * ‖R‖ / (g * lam1)) := by gcongr
      _ = C₂ * ‖R‖ / g := by dsimp [C₂]; ring
  exact ⟨2 * Real.sqrt 2 * κ, 5 * ‖R‖ * κ, U, hη_le, hε_le, hEmb⟩

/-- Existential asymptotic form of `thm:perturbative-thm` (`main.tex:351-353`). -/
theorem perturbative_embedding_asymptotic {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hQ : Q.IsHermitian) (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0)
    {A : TargetOp ι} (hVA : Vᴴ * Q * V = A) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) :
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam1
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / lam1
    let C₂ := 10 * ‖R‖ / lam1
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ g : ℝ, g₀ ≤ g → ∃ η ε : ℝ, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
        IsEmbedding q η ε ((g : ℂ) • Hpen + Q) A := by
  obtain ⟨hg₀, hC₁, hC₂, hmain⟩ :=
    perturbative_embedding_asymptotic_with hV hQ hHpen hPH hVA hlam1 hHpen_Sperp
  refine ⟨hg₀, hC₁, hC₂, fun g hg ↦ ?_⟩
  rcases hmain g hg with ⟨η, ε, _, hη, hε, hEmb⟩
  exact ⟨η, ε, hη, hε, hEmb.toIsEmbedding⟩

/-- Arbitrarily small embedding errors via large penalty coefficient `g` (`appendix.tex:138-141`).
-/
theorem perturbative_embedding_arbitrarily_accurate {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hQ : Q.IsHermitian) (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0)
    {A : TargetOp ι} (hVA : Vᴴ * Q * V = A) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : ℝ) (η ε : ℝ), 0 < g ∧ η ≤ δ ∧ ε ≤ δ ∧
      IsEmbedding q η ε ((g : ℂ) • Hpen + Q) A := by
  obtain ⟨hg₀, hC₁, hC₂, hmain⟩ :=
    perturbative_embedding_asymptotic hV hQ hHpen hPH hVA hlam1 hHpen_Sperp
  set R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
  set C₁ := 4 * Real.sqrt 2 * ‖R‖ / lam1
  set C₂ := 10 * ‖R‖ / lam1
  set g := max ((32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam1) ((C₁ + C₂ * ‖R‖ + 1) / δ)
  have hg₀_le : (32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam1 ≤ g := le_max_left _ _
  have hg_pos : 0 < g := hg₀.trans_le hg₀_le
  have hg_num : C₁ + C₂ * ‖R‖ + 1 ≤ g * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  rcases hmain g hg₀_le with ⟨η, ε, hη, hε, hEmb⟩
  have hηδ : η ≤ δ := hη.trans ((div_le_iff₀ hg_pos).mpr (by
    have : 0 ≤ C₂ * ‖R‖ := mul_nonneg hC₂ (norm_nonneg R)
    linarith))
  have hεδ : ε ≤ δ := hε.trans ((div_le_iff₀ hg_pos).mpr (by linarith))
  exact ⟨g, η, ε, hg_pos, hηδ, hεδ, hEmb⟩

/-! ### 2. Perturbative Composition Rules (`appendix.tex:147-163`) -/

/-- Perturbative addition rule (`appendix.tex:150`): if `Q₁, Q₂` compress to `A₁, A₂` along the
same penalty subspace `range V` where `Hpen` vanishes with gap `lam1 > 0` on `(range V)ᗮ`, then
for sufficiently large `g`, `(g : ℂ) • Hpen + Q₁ + Q₂` perturbatively embeds `A₁ + A₂` along `V`.
-/
theorem perturbative_addition {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q₁ Q₂ Hpen : QubitOp q}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) (hHpen : Hpen.IsHermitian)
    (hPH : (V * Vᴴ) * Hpen = 0) {A₁ A₂ : TargetOp ι}
    (hVA₁ : Vᴴ * Q₁ * V = A₁) (hVA₂ : Vᴴ * Q₂ * V = A₂) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) :
    let R := (1 - V * Vᴴ) * (Q₁ + Q₂) * (V * Vᴴ)
    let g₀ := (32 * ‖R‖ + 4 * ‖Q₁ + Q₂‖ + 1) / lam1
    0 < g₀ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ (η ε : ℝ) (U : QubitOp q),
      η ≤ (4 * Real.sqrt 2 * ‖R‖ / lam1) / g ∧
        ε ≤ (10 * ‖R‖ / lam1) * ‖R‖ / g ∧
        IsEmbeddingWith q η ε ((g : ℂ) • Hpen + Q₁ + Q₂) (A₁ + A₂) V U := by
  have hQ_herm : (Q₁ + Q₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hQ₁.eq, hQ₂.eq]
  have hVA : Vᴴ * (Q₁ + Q₂) * V = A₁ + A₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, hVA₁, hVA₂]
  obtain ⟨hg₀, _, _, hmain⟩ :=
    perturbative_embedding_asymptotic_with hV hQ_herm hHpen hPH hVA hlam1 hHpen_Sperp
  refine ⟨hg₀, fun g hg ↦ ?_⟩
  simpa only [add_assoc] using hmain g hg

/-- Perturbative scalar multiplication rule (`appendix.tex:151`): for any `α : ℝ`, scaling `Q` by
`α` scales the target Hamiltonian to `(α : ℂ) • A` on the same penalty subspace `range V`. -/
theorem perturbative_multiplication {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hQ : Q.IsHermitian) (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0)
    {A : TargetOp ι} (hVA : Vᴴ * Q * V = A) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hHpen_Sperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) (α : ℝ) :
    let R := (1 - V * Vᴴ) * ((α : ℂ) • Q) * (V * Vᴴ)
    let g₀ := (32 * ‖R‖ + 4 * ‖(α : ℂ) • Q‖ + 1) / lam1
    0 < g₀ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ (η ε : ℝ) (U : QubitOp q),
      η ≤ (4 * Real.sqrt 2 * ‖R‖ / lam1) / g ∧
        ε ≤ (10 * ‖R‖ / lam1) * ‖R‖ / g ∧
        IsEmbeddingWith q η ε ((g : ℂ) • Hpen + (α : ℂ) • Q) ((α : ℂ) • A) V U := by
  have hQ_herm : ((α : ℂ) • Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQ.eq]
  have hVA' : Vᴴ * ((α : ℂ) • Q) * V = (α : ℂ) • A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, hVA]
  obtain ⟨hg₀, _, _, hmain⟩ :=
    perturbative_embedding_asymptotic_with hV hQ_herm hHpen hPH hVA' hlam1 hHpen_Sperp
  exact ⟨hg₀, hmain⟩

/-- Perturbative composition rule (`appendix.tex:152-156`): for penalty Hamiltonians `Hpen₁, Hpen₂`
vanishing on `range V₁, range V₂` with gaps `lam1, lam2 > 0`, `g • (Hpen₁ ⊗ 1 + 1 ⊗ Hpen₂) +
(Q₁ ⊗ 1 + 1 ⊗ Q₂)` perturbatively embeds `A₁ ⊗ 1 + 1 ⊗ A₂` along `kronIsometry V₁ V₂` with
effective penalty gap `min lam1 lam2`. -/
theorem perturbative_composition {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} (hV₁ : IsIsometry V₁)
    {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ} (hV₂ : IsIsometry V₂)
    {Q₁ Hpen₁ : QubitOp q₁} (hQ₁ : Q₁.IsHermitian) (hHpen₁ : Hpen₁.IsHermitian)
    (hPH₁ : (V₁ * V₁ᴴ) * Hpen₁ = 0)
    {Q₂ Hpen₂ : QubitOp q₂} (hQ₂ : Q₂.IsHermitian) (hHpen₂ : Hpen₂.IsHermitian)
    (hPH₂ : (V₂ * V₂ᴴ) * Hpen₂ = 0)
    {A₁ : TargetOp ι₁} (hVA₁ : V₁ᴴ * Q₁ * V₁ = A₁)
    {A₂ : TargetOp ι₂} (hVA₂ : V₂ᴴ * Q₂ * V₂ = A₂)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hS₁ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V₁))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₁ y, y⟫_ℂ)
    (hS₂ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V₂))ᗮ,
      lam2 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₂ y, y⟫_ℂ) :
    let V := kronIsometry V₁ V₂
    let Hpen := kronQubit Hpen₁ 1 + kronQubit 1 Hpen₂
    let Q := kronQubit Q₁ 1 + kronQubit 1 Q₂
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let lam := min lam1 lam2
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / lam
    let C₂ := 10 * ‖R‖ / lam
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ g : ℝ, g₀ ≤ g → ∃ (η ε : ℝ) (U : QubitOp (q₁ + q₂)),
        η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
          IsEmbeddingWith (q₁ + q₂) η ε ((g : ℂ) • Hpen + Q) (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) V U := by
  intro V Hpen Q
  have hV := kronIsometry_isIsometry hV₁ hV₂
  obtain ⟨hHpen_herm, hPH, hHpen_Sperp⟩ :=
    kronQubit_penalty_gap_ge hV₁ hV₂ hHpen₁ hPH₁ hHpen₂ hPH₂ hlam1.le hlam2.le hS₁ hS₂
  have hQ_herm : Q.IsHermitian :=
    Matrix.IsHermitian.add (isHermitian_kronQubit hQ₁ Matrix.isHermitian_one)
      (isHermitian_kronQubit Matrix.isHermitian_one hQ₂)
  have hVA : Vᴴ * Q * V = A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂ := by
    simp only [V, Q, Matrix.mul_add, Matrix.add_mul,
      kronIsometry_conjTranspose_mul_kronQubit_mul, Matrix.mul_one, hV₁.eq, hV₂.eq, hVA₁, hVA₂]
  exact perturbative_embedding_asymptotic_with hV hQ_herm hHpen_herm hPH hVA
    (lt_min hlam1 hlam2) hHpen_Sperp

/-- Perturbative tensor product rule (`appendix.tex:157-162`): `g • (Hpen₁ ⊗ 1 + 1 ⊗ Hpen₂) +
(Q₁ ⊗ Q₂)` perturbatively embeds `A₁ ⊗ A₂` along `kronIsometry V₁ V₂` with gap `min lam1 lam2`.
-/
theorem perturbative_tensorProduct {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} (hV₁ : IsIsometry V₁)
    {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ} (hV₂ : IsIsometry V₂)
    {Q₁ Hpen₁ : QubitOp q₁} (hQ₁ : Q₁.IsHermitian) (hHpen₁ : Hpen₁.IsHermitian)
    (hPH₁ : (V₁ * V₁ᴴ) * Hpen₁ = 0)
    {Q₂ Hpen₂ : QubitOp q₂} (hQ₂ : Q₂.IsHermitian) (hHpen₂ : Hpen₂.IsHermitian)
    (hPH₂ : (V₂ * V₂ᴴ) * Hpen₂ = 0)
    {A₁ : TargetOp ι₁} (hVA₁ : V₁ᴴ * Q₁ * V₁ = A₁)
    {A₂ : TargetOp ι₂} (hVA₂ : V₂ᴴ * Q₂ * V₂ = A₂)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hS₁ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V₁))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₁ y, y⟫_ℂ)
    (hS₂ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V₂))ᗮ,
      lam2 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₂ y, y⟫_ℂ) :
    let V := kronIsometry V₁ V₂
    let Hpen := kronQubit Hpen₁ 1 + kronQubit 1 Hpen₂
    let Q := kronQubit Q₁ Q₂
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let lam := min lam1 lam2
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / lam
    let C₂ := 10 * ‖R‖ / lam
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ g : ℝ, g₀ ≤ g → ∃ (η ε : ℝ) (U : QubitOp (q₁ + q₂)),
        η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
          IsEmbeddingWith (q₁ + q₂) η ε ((g : ℂ) • Hpen + Q) (A₁ ⊗ₖ A₂) V U := by
  intro V Hpen Q
  have hV := kronIsometry_isIsometry hV₁ hV₂
  obtain ⟨hHpen_herm, hPH, hHpen_Sperp⟩ :=
    kronQubit_penalty_gap_ge hV₁ hV₂ hHpen₁ hPH₁ hHpen₂ hPH₂ hlam1.le hlam2.le hS₁ hS₂
  have hQ_herm : Q.IsHermitian := isHermitian_kronQubit hQ₁ hQ₂
  have hVA : Vᴴ * Q * V = A₁ ⊗ₖ A₂ := by
    simp only [V, Q, kronIsometry_conjTranspose_mul_kronQubit_mul, hVA₁, hVA₂]
  exact perturbative_embedding_asymptotic_with hV hQ_herm hHpen_herm hPH hVA
    (lt_min hlam1 hlam2) hHpen_Sperp

end

end Papers.arxiv_2401_08550
