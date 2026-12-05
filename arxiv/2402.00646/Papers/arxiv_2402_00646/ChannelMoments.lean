module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_00646.ChannelEstimation
import PaperLib.Probability.RandomMatrix.ComplexGaussianQuartic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Second-Order and Fourth-Order EU Channel Moments (Lemma 1 & Appendix A)

Formalizes the Euclidean squared 2-norm `channelNormSq` on `Fin L → ℂ`, random-matrix quartic
identities on spatially correlated AP-to-RIS channels (Appendix A), and exact second-order and
fourth-order moments of the aggregated BD-RIS AP-to-EU channel `g_{mj}^E` (Section II.A and
Appendix A) for `arXiv:2402.00646v1`.

## Main declarations

* `Papers.arxiv_2402_00646.channelNormSq`,
  `Papers.arxiv_2402_00646.ofReal_channelNormSq_eq_dotProduct`,
  `Papers.arxiv_2402_00646.channelNormSq_eq_euclideanNorm_sq`:
  squared Euclidean 2-norm `∑ l, ‖v l‖ ^ 2` and its equivalence with `star v ⬝ᵥ v` and `PiLp 2`.
* `Papers.arxiv_2402_00646.effectiveCascadedCov_sq_trace_im_eq_zero`,
  `Papers.arxiv_2402_00646.effectiveCascadedCov_sq_trace_re_nonneg`:
  reality and non-negativity of `\mathrm{tr}((\bar{\Theta}_{mj})^2)`.
* `Papers.arxiv_2402_00646.integral_mul_conjTranspose_mul_apRisChannelConjLaw`,
  `Papers.arxiv_2402_00646.integral_normSq_trace_apRisChannelConjLaw`:
  exact quartic random-matrix moment `\mathbb{E}[X^H M X X^H N X]` and squared-trace moment
  `\mathbb{E}[|\mathrm{tr}(X^H M X)|^2]` under `apRisChannelConjLaw`.
* `Papers.arxiv_2402_00646.integral_channelNormSq_euAggregatedChannel`,
  `Papers.arxiv_2402_00646.integral_channelNormSq_sq_euAggregatedChannel`:
  exact second-order and fourth-order Euclidean norm moments of `g_{mj}^E`, together with the
  Appendix A component decompositions (`integral_direct_normSq_sq`, `integral_cross_inner_normSq`,
  `integral_cascaded_normSq_sq`, `integral_two_mul_direct_cascaded_normSq`).

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section II.A, lines 479–495;
  Appendix A, lines 952–1073):
  * `Lemma:2ndand4thmoment`, `eq:2ndand4thmoment`:
    `integral_channelNormSq_euAggregatedChannel`, `integral_channelNormSq_sq_euAggregatedChannel`.
  * `lemma:EXMXXNX` (`appendix:A`): `integral_mul_conjTranspose_mul_apRisChannelConjLaw`.
  * `eq:Ex_gmjue4`, `eq:Ex_a^2`, `eq:Ex_b^2`, `eq:Ex_d^2`, `eq:Ex_ls`, `eq:Ex_2ad`:
    `integral_direct_normSq_sq`, `integral_cross_inner_normSq`, `integral_cascaded_normSq_sq`,
    `integral_normSq_trace_apRisChannelConjLaw`, `integral_two_mul_direct_cascaded_normSq`.

## Formalization Notes

* In `arXiv:2402.00646v1`, Appendix A, `eq:Ex_2ad` (line 1066) writes
  `\mathbb{E}\{2 a d\} = L^2 \beta_{mj}^E \mathrm{tr}(\Theta^H \Omega_m \Theta \Psi_j)`, omitting
  the factor `2` on the right-hand side (`integral_two_mul_direct_cascaded_normSq` proves the exact
  value `2 L^2 \beta_{mj}^E \mathrm{tr}(\Theta^H \Omega_m \Theta \Psi_j)`). Substituting the exact
  value with factor `2` into `eq:Ex_gmjue4` yields the stated fourth-moment identity in
  `eq:2ndand4thmoment`, which holds without modification.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_00646

/-! ### 1. Euclidean Squared Norm and Cascaded Covariance Trace Properties -/

/-- Squared Euclidean 2-norm `‖v‖₂² = ∑ l, ‖v l‖ ^ 2` of a channel vector `v : Fin L → ℂ`. -/
@[expose] noncomputable def channelNormSq {L : ℕ} (v : Fin L → ℂ) : ℝ := ∑ l : Fin L, ‖v l‖ ^ 2

@[simp] theorem channelNormSq_def {L : ℕ} (v : Fin L → ℂ) :
    channelNormSq v = ∑ l : Fin L, ‖v l‖ ^ 2 := rfl

/-- The squared Euclidean 2-norm `channelNormSq v` is non-negative. -/
theorem channelNormSq_nonneg {L : ℕ} (v : Fin L → ℂ) : 0 ≤ channelNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Coercing `channelNormSq v` to `ℂ` equals the Hermitian inner product `star v ⬝ᵥ v`. -/
theorem ofReal_channelNormSq_eq_dotProduct {L : ℕ} (v : Fin L → ℂ) :
    (channelNormSq v : ℂ) = star v ⬝ᵥ v := by
  simp only [channelNormSq_def, Complex.ofReal_sum, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- `channelNormSq v` agrees with the squared `L²` Euclidean norm `‖WithLp.toLp 2 v‖ ^ 2`. -/
theorem channelNormSq_eq_euclideanNorm_sq {L : ℕ} (v : Fin L → ℂ) :
    channelNormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin L))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma effectiveCascadedCov_eq {N : ℕ} (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    effectiveCascadedCov Θ Ωm Ψj = Θᴴ * Ωm * Θ * Ψj :=
  Matrix.ext fun i j ↦ effectiveCascadedCov_apply Θ Ωm Ψj i j

/-- When `Ωm` and `Ψj` are Hermitian, `tr((effectiveCascadedCov Θ Ωm Ψj)²)` has zero imaginary
part. -/
theorem effectiveCascadedCov_sq_trace_im_eq_zero {N : ℕ} {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.IsHermitian) (hΨ : Ψj.IsHermitian) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.im = 0 := by
  let A : Matrix (Fin N) (Fin N) ℂ := Θᴴ * Ωm * Θ
  have hA : Aᴴ = A := by simp [A, Matrix.conjTranspose_mul, hΩ.eq, Matrix.mul_assoc]
  have hconj : star (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace =
      (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace := by
    rw [effectiveCascadedCov_eq, ← Matrix.trace_conjTranspose]
    change ((A * Ψj * (A * Ψj))ᴴ).trace = (A * Ψj * (A * Ψj)).trace
    simp only [Matrix.conjTranspose_mul, hA, hΨ.eq]
    rw [show Ψj * A * (Ψj * A) = Ψj * (A * Ψj * A) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm Ψj (A * Ψj * A)]
    simp [Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.mp hconj

/-- When `Ωm` and `Ψj` are positive semidefinite, `tr((effectiveCascadedCov Θ Ωm Ψj)²) ≥ 0`. -/
theorem effectiveCascadedCov_sq_trace_re_nonneg {N : ℕ} {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re := by
  let A : Matrix (Fin N) (Fin N) ℂ := Θᴴ * Ωm * Θ
  have hA : A.PosSemidef := by simpa [A, Matrix.mul_assoc] using hΩ.conjTranspose_mul_mul_same Θ
  let S : Matrix (Fin N) (Fin N) ℂ := CFC.sqrt Ψj
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Ψj)).isHermitian.eq
  have hS_sq : S * S = Ψj := CFC.sqrt_mul_sqrt_self Ψj (Matrix.nonneg_iff_posSemidef.mpr hΨ)
  let M : Matrix (Fin N) (Fin N) ℂ := S * A * S
  have hM_psd : M.PosSemidef := by
    rw [show M = Sᴴ * A * S by simp [M, hS_herm]]; exact hA.conjTranspose_mul_mul_same S
  have hMM_psd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have htr : (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace =
      (Mᴴ * M).trace := by
    rw [effectiveCascadedCov_eq, hM_psd.isHermitian.eq]
    change (A * Ψj * (A * Ψj)).trace = (S * A * S * (S * A * S)).trace
    rw [← hS_sq,
      show A * (S * S) * (A * (S * S)) = (A * S) * (S * A * S * S) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm (A * S) (S * A * S * S)]
    simp [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hMM_psd.diag_nonneg).1

/-! ### 2. Quartic Random-Matrix Moments on AP-to-RIS Channels (Appendix A) -/

private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℂ) :
    A = ∑ i : m, ∑ j : n, (A i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq']

private lemma integral_matrix_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M K : ℕ}
    (F : Ω → Matrix (Fin M) (Fin K) ℂ) (A : Matrix (Fin M) (Fin K) ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hA : ∀ i j, ∫ ω, F ω i j ∂μ = A i j) : ∫ ω, F ω ∂μ = A := by
  rw [funext fun ω ↦ matrix_eq_sum_single (F ω), integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (matrix_eq_sum_single A).symm
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul_const, hA i j]

theorem integrable_mul_four_of_memLp_four {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedField 𝕜] {f₀ f₁ f₂ f₃ : Ω → 𝕜}
    (h₀ : MemLp f₀ 4 μ) (h₁ : MemLp f₁ 4 μ) (h₂ : MemLp f₂ 4 μ) (h₃ : MemLp f₃ 4 μ) :
    Integrable (fun x ↦ f₀ x * f₁ x * f₂ x * f₃ x) μ := by
  have h44 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h22 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two, inv_one]
  simpa only [Pi.mul_def, mul_assoc] using memLp_one_iff_integrable.mp
    ((h₀.mul h₁ (hpqr := ⟨h44⟩)).mul (h₂.mul h₃ (hpqr := ⟨h44⟩)) (hpqr := ⟨h22⟩))

private lemma quad_entry_mul_eq_sum {L N : ℕ} (Mmat Nmat : Matrix (Fin N) (Fin N) ℂ)
    (H_adj : Matrix (Fin L) (Fin N) ℂ) (l₁ k₁ k₂ l₂ : Fin L) :
    (H_adj * Mmat * H_adjᴴ) l₁ k₁ * (H_adj * Nmat * H_adjᴴ) k₂ l₂ =
      ∑ d : Fin N, ∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N,
        (Mmat a b * Nmat c d) *
          (H_adj l₁ a * star (H_adj k₁ b) * H_adj k₂ c * star (H_adj l₂ d)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_quad_entry_mul_apRis (L N : ℕ)
    (R Mmat Nmat : Matrix (Fin N) (Fin N) ℂ) (l₁ k₁ k₂ l₂ : Fin L) :
    Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      (H_adj * Mmat * H_adjᴴ) l₁ k₁ * (H_adj * Nmat * H_adjᴴ) k₂ l₂)
      (apRisChannelConjLaw L N R) := by
  rw [funext fun H_adj ↦ quad_entry_mul_eq_sum Mmat Nmat H_adj l₁ k₁ k₂ l₂]
  refine integrable_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
      (integrable_mul_four_of_memLp_four
        (memLp_apRisChannelConjLaw_apply L N R l₁ a 4 (by simp))
        (memLp_apRisChannelConjLaw_apply L N R k₁ b 4 (by simp)).star
        (memLp_apRisChannelConjLaw_apply L N R k₂ c 4 (by simp))
        (memLp_apRisChannelConjLaw_apply L N R l₂ d 4 (by simp)).star).const_mul _

/-- Quartic matrix products `H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ)` are Bochner
integrable under `apRisChannelConjLaw L N R`. -/
theorem integrable_mul_conjTranspose_mul_apRisChannelConjLaw (L N : ℕ)
    (R Mmat Nmat : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      (H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ) : Matrix (Fin L) (Fin L) ℂ))
      (apRisChannelConjLaw L N R) := by
  rw [funext fun H_adj ↦ matrix_eq_sum_single (H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ))]
  refine integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ ?_
  rw [funext fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ show
    ((H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ)) l₁ l₂) •
      Matrix.single l₁ l₂ (1 : ℂ) =
    (∑ k : Fin L, (H_adj * Mmat * H_adjᴴ) l₁ k * (H_adj * Nmat * H_adjᴴ) k l₂) •
      Matrix.single l₁ l₂ (1 : ℂ) by rw [Matrix.mul_apply]]
  exact (integrable_finsetSum _ fun k _ ↦
    integrable_quad_entry_mul_apRis L N R Mmat Nmat l₁ k k l₂).smul_const _

private lemma hasLaw_star_row_apRis (L N : ℕ) (R : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    HasLaw (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) R) (apRisChannelConjLaw L N R) := by
  rw [apRisChannelConjLaw_def]
  have h := hasLaw_star_row_complexGaussianMatrix L N 0 R l
  rwa [show (star ((0 : Matrix (Fin L) (Fin N) ℂ) l) : Fin N → ℂ) = 0 by ext a; simp] at h

private lemma quad_entry_eq_bilinear {L N : ℕ} (Mmat : Matrix (Fin N) (Fin N) ℂ)
    (H_adj : Matrix (Fin L) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    (H_adj * Mmat * H_adjᴴ) l₁ l₂ = star (star (H_adj l₁)) ⬝ᵥ (Mmat *ᵥ star (H_adj l₂)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_quad_diag_apRis (L N : ℕ) (R Mmat : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    Integrable (fun X : Matrix (Fin L) (Fin N) ℂ ↦ (X * Mmat * Xᴴ) l l)
      (apRisChannelConjLaw L N R) := by
  have hlaw := hasLaw_star_row_apRis L N R l
  have hq : (fun X : Matrix (Fin L) (Fin N) ℂ ↦ (X * Mmat * Xᴴ) l l) =
      (fun z : Fin N → ℂ ↦ star z ⬝ᵥ Mmat *ᵥ z) ∘ fun X ↦ star (X l) := by
    funext X; simp [Function.comp_apply, quad_entry_eq_bilinear]
  have hint0 : Integrable (fun z : Fin N → ℂ ↦ star z ⬝ᵥ Mmat *ᵥ z)
      ((apRisChannelConjLaw L N R).map (fun X ↦ star (X l))) := by
    rw [hlaw.map_eq]; exact integrable_quadForm_properComplexGaussianMeasure R Mmat
  rw [hq]; exact hint0.comp_aemeasurable hlaw.aemeasurable

private lemma integral_quad_diag_apRis (L N : ℕ) {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) (Mmat : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    ∫ X : Matrix (Fin L) (Fin N) ℂ, (X * Mmat * Xᴴ) l l ∂apRisChannelConjLaw L N R =
      (Mmat * R).trace := by
  have hlaw := hasLaw_star_row_apRis L N R l
  have hq : (fun X : Matrix (Fin L) (Fin N) ℂ ↦ (X * Mmat * Xᴴ) l l) =
      fun X ↦ (fun z : Fin N → ℂ ↦ star z ⬝ᵥ Mmat *ᵥ z) (star (X l)) := by
    funext X; simp [quad_entry_eq_bilinear]
  rw [hq, ← integral_map hlaw.aemeasurable
    (by fun_prop : Continuous fun z : Fin N → ℂ ↦ star z ⬝ᵥ Mmat *ᵥ z).aestronglyMeasurable,
    hlaw.map_eq, integral_quadForm_properComplexGaussianMeasure hR Mmat, Matrix.trace_mul_comm]

private lemma integral_quad_entry_mul_offdiag (L N : ℕ) (R Mmat Nmat : Matrix (Fin N) (Fin N) ℂ)
    {l₁ l₂ : Fin L} (hl : l₁ ≠ l₂) (k : Fin L) :
    ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
        (H_adj * Mmat * H_adjᴴ) l₁ k * (H_adj * Nmat * H_adjᴴ) k l₂
        ∂apRisChannelConjLaw L N R = 0 := by
  rw [apRisChannelConjLaw_def]
  let μ := complexGaussianMatrix L N 0 R
  have hiind := iIndepFun_row_complexGaussianMatrix L N 0 R
  have hmeas_row : ∀ i : Fin L, Measurable fun X : Matrix (Fin L) (Fin N) ℂ ↦ X i :=
    fun i ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  by_cases hk : k = l₁
  · subst hk
    have hexp : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        (H_adj * Mmat * H_adjᴴ) k k * (H_adj * Nmat * H_adjᴴ) k l₂) =
        fun H_adj ↦ ∑ d : Fin N,
          ((H_adj * Mmat * H_adjᴴ) k k * (H_adj * Nmat) k d) * star (H_adj l₂ d) := by
      funext H_adj
      rw [show (H_adj * Nmat * H_adjᴴ) k l₂ = ∑ d : Fin N, (H_adj * Nmat) k d * star (H_adj l₂ d)
        by simp [Matrix.mul_apply, Matrix.conjTranspose_apply], Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_d (d : Fin N) : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        ((H_adj * Mmat * H_adjᴴ) k k * (H_adj * Nmat) k d) * star (H_adj l₂ d)) μ := by
      have hd_eq : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
          ((H_adj * Mmat * H_adjᴴ) k k * (H_adj * Nmat) k d) * star (H_adj l₂ d)) =
          fun H_adj ↦ ∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N, (Mmat a b * Nmat c d) *
            (H_adj k a * star (H_adj k b) * H_adj k c * star (H_adj l₂ d)) := by
        funext H_adj
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hd_eq]
      exact integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_finsetSum _ fun a _ ↦ (integrable_mul_four_of_memLp_four
          (memLp_apply_complexGaussianMatrix L N 0 R k a 4 (by simp))
          (memLp_apply_complexGaussianMatrix L N 0 R k b 4 (by simp)).star
          (memLp_apply_complexGaussianMatrix L N 0 R k c 4 (by simp))
          (memLp_apply_complexGaussianMatrix L N 0 R l₂ d 4 (by simp)).star).const_mul _
    rw [hexp, integral_finsetSum _ fun d _ ↦ hint_d d]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    let f₁ : (Fin N → ℂ) → ℂ := fun r ↦
      (∑ b : Fin N, (∑ a : Fin N, r a * Mmat a b) * star (r b)) * (∑ c : Fin N, r c * Nmat c d)
    let f₂ : (Fin N → ℂ) → ℂ := fun r ↦ star (r d)
    have hf₁ : Measurable f₁ := by fun_prop
    have hf₂ : Measurable f₂ := by fun_prop
    have hind : IndepFun (fun X : Matrix (Fin L) (Fin N) ℂ ↦ f₁ (X k))
        (fun X : Matrix (Fin L) (Fin N) ℂ ↦ f₂ (X l₂)) μ :=
      (hiind.indepFun hl).comp hf₁ hf₂
    have hint₁ : Integrable (fun X : Matrix (Fin L) (Fin N) ℂ ↦ f₁ (X k)) μ := by
      have heq₁ : (fun X : Matrix (Fin L) (Fin N) ℂ ↦ f₁ (X k)) =
          fun X ↦ ∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N,
            (Mmat a b * Nmat c d) * (X k a * star (X k b) * X k c * 1) := by
        funext X; simp only [f₁, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq₁]
      exact integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_finsetSum _ fun a _ ↦ (integrable_mul_four_of_memLp_four
          (memLp_apply_complexGaussianMatrix L N 0 R k a 4 (by simp))
          (memLp_apply_complexGaussianMatrix L N 0 R k b 4 (by simp)).star
          (memLp_apply_complexGaussianMatrix L N 0 R k c 4 (by simp))
          (memLp_const (1 : ℂ))).const_mul _
    have hint₂ : Integrable (fun X : Matrix (Fin L) (Fin N) ℂ ↦ f₂ (X l₂)) μ :=
      (memLp_apply_complexGaussianMatrix L N 0 R l₂ d 1 (by simp)).star.integrable le_rfl
    have hpt : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        ((H_adj * Mmat * H_adjᴴ) k k * (H_adj * Nmat) k d) * star (H_adj l₂ d)) =
        fun X ↦ f₁ (X k) * f₂ (X l₂) := by funext X; simp [f₁, f₂, Matrix.mul_apply]
    rw [hpt, hind.integral_fun_mul_eq_mul_integral hint₁.aestronglyMeasurable
      hint₂.aestronglyMeasurable]
    have hz : ∫ X : Matrix (Fin L) (Fin N) ℂ, f₂ (X l₂) ∂μ = 0 := by
      simpa [f₂, μ, integral_apply_complexGaussianMatrix] using
        Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          (integrable_apply_complexGaussianMatrix L N 0 R l₂ d)
    rw [hz, mul_zero]
  · let S : Finset (Fin L) := {l₁}
    let T : Finset (Fin L) := {k, l₂}
    have hST : Disjoint S T := by rw [Finset.disjoint_singleton_left]; simp [T, Ne.symm hk, hl]
    have hind_ST := hiind.indepFun_finset S T hST hmeas_row
    have hexp : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        (H_adj * Mmat * H_adjᴴ) l₁ k * (H_adj * Nmat * H_adjᴴ) k l₂) =
        fun H_adj ↦ ∑ a : Fin N,
          H_adj l₁ a * ((Mmat * H_adjᴴ) a k * (H_adj * Nmat * H_adjᴴ) k l₂) := by
      funext H_adj
      rw [show (H_adj * Mmat * H_adjᴴ) l₁ k = ∑ a : Fin N, H_adj l₁ a * (Mmat * H_adjᴴ) a k by
        rw [Matrix.mul_assoc, Matrix.mul_apply], Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_a (a : Fin N) : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        H_adj l₁ a * ((Mmat * H_adjᴴ) a k * (H_adj * Nmat * H_adjᴴ) k l₂)) μ := by
      have ha_eq : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
          H_adj l₁ a * ((Mmat * H_adjᴴ) a k * (H_adj * Nmat * H_adjᴴ) k l₂)) =
          fun H_adj ↦ ∑ d : Fin N, ∑ c : Fin N, ∑ b : Fin N, (Mmat a b * Nmat c d) *
            (H_adj l₁ a * star (H_adj k b) * H_adj k c * star (H_adj l₂ d)) := by
        funext H_adj
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [ha_eq]
      exact integrable_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun c _ ↦
        integrable_finsetSum _ fun b _ ↦ (integrable_mul_four_of_memLp_four
          (memLp_apply_complexGaussianMatrix L N 0 R l₁ a 4 (by simp))
          (memLp_apply_complexGaussianMatrix L N 0 R k b 4 (by simp)).star
          (memLp_apply_complexGaussianMatrix L N 0 R k c 4 (by simp))
          (memLp_apply_complexGaussianMatrix L N 0 R l₂ d 4 (by simp)).star).const_mul _
    rw [hexp, integral_finsetSum _ fun a _ ↦ hint_a a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    let g₁ : (S → Fin N → ℂ) → ℂ := fun u ↦ u ⟨l₁, Finset.mem_singleton_self l₁⟩ a
    let g₂ : (T → Fin N → ℂ) → ℂ := fun v ↦
      (∑ b : Fin N, Mmat a b * star (v ⟨k, Finset.mem_insert_self k {l₂}⟩ b)) *
        ∑ d : Fin N, (∑ c : Fin N, v ⟨k, Finset.mem_insert_self k {l₂}⟩ c * Nmat c d) *
          star (v ⟨l₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self l₂)⟩ d)
    have hg₁ : Measurable g₁ := by fun_prop
    have hg₂ : Measurable g₂ := by fun_prop
    have hind : IndepFun (fun X : Matrix (Fin L) (Fin N) ℂ ↦ g₁ (fun i : S ↦ X i.1))
        (fun X : Matrix (Fin L) (Fin N) ℂ ↦ g₂ (fun j : T ↦ X j.1)) μ :=
      hind_ST.comp hg₁ hg₂
    have hint₁ : Integrable (fun X : Matrix (Fin L) (Fin N) ℂ ↦ g₁ (fun i : S ↦ X i.1)) μ :=
      integrable_apply_complexGaussianMatrix L N 0 R l₁ a
    have hint₂ : Integrable (fun X : Matrix (Fin L) (Fin N) ℂ ↦ g₂ (fun j : T ↦ X j.1)) μ := by
      have heq₂ : (fun X : Matrix (Fin L) (Fin N) ℂ ↦ g₂ (fun j : T ↦ X j.1)) =
          fun X ↦ ∑ d : Fin N, ∑ c : Fin N, ∑ b : Fin N,
            (Mmat a b * Nmat c d) * (1 * star (X k b) * X k c * star (X l₂ d)) := by
        funext X; simp only [g₂, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq₂]
      exact integrable_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun c _ ↦
        integrable_finsetSum _ fun b _ ↦ (integrable_mul_four_of_memLp_four
          (memLp_const (1 : ℂ))
          (memLp_apply_complexGaussianMatrix L N 0 R k b 4 (by simp)).star
          (memLp_apply_complexGaussianMatrix L N 0 R k c 4 (by simp))
          (memLp_apply_complexGaussianMatrix L N 0 R l₂ d 4 (by simp)).star).const_mul _
    have hpt : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        H_adj l₁ a * ((Mmat * H_adjᴴ) a k * (H_adj * Nmat * H_adjᴴ) k l₂)) =
        fun X ↦ g₁ (fun i : S ↦ X i.1) * g₂ (fun j : T ↦ X j.1) := by
      funext X; simp [g₁, g₂, Matrix.mul_apply]
    have hz : ∫ X : Matrix (Fin L) (Fin N) ℂ, g₁ (fun i : S ↦ X i.1) ∂μ = 0 :=
      integral_apply_complexGaussianMatrix L N 0 R l₁ a
    rw [hpt, hind.integral_fun_mul_eq_mul_integral hint₁.aestronglyMeasurable
      hint₂.aestronglyMeasurable, hz, zero_mul]

private lemma integral_quad_entry_mul_diag (L N : ℕ) {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) (Mmat Nmat : Matrix (Fin N) (Fin N) ℂ) (l k : Fin L) :
    ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
        (H_adj * Mmat * H_adjᴴ) l k * (H_adj * Nmat * H_adjᴴ) k l
        ∂apRisChannelConjLaw L N R =
      (Mmat * R * Nmat * R).trace +
        if k = l then (R * Mmat).trace * (R * Nmat).trace else 0 := by
  have htr_comm : (R * Mmat * R * Nmat).trace = (Mmat * R * Nmat * R).trace := by
    rw [show R * Mmat * R * Nmat = R * (Mmat * R * Nmat) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm R (Mmat * R * Nmat)]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hlaw := hasLaw_star_row_apRis L N R k
    have hpt : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        (H_adj * Mmat * H_adjᴴ) k k * (H_adj * Nmat * H_adjᴴ) k k) =
        fun H_adj ↦ (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ Mmat *ᵥ z) * (star z ⬝ᵥ Nmat *ᵥ z))
          (star (H_adj k)) := by funext H_adj; simp [quad_entry_eq_bilinear]
    rw [hpt, ← integral_map hlaw.aemeasurable
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦
        (star z ⬝ᵥ Mmat *ᵥ z) * (star z ⬝ᵥ Nmat *ᵥ z)).aestronglyMeasurable, hlaw.map_eq,
      integral_quadForm_mul_quadForm_properComplexGaussianMeasure hR Mmat Nmat, htr_comm]
  · simp only [hkl, ↓reduceIte, add_zero]
    have hexp : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        (H_adj * Mmat * H_adjᴴ) l k * (H_adj * Nmat * H_adjᴴ) k l) =
        fun H_adj ↦ ∑ d : Fin N, ∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N,
          (Mmat a b * Nmat c d) * ((H_adj l a * star (H_adj l d)) *
            (H_adj k c * star (H_adj k b))) := by
      funext H_adj; rw [quad_entry_mul_eq_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_abcd (a b c d : Fin N) : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
        (Mmat a b * Nmat c d) * ((H_adj l a * star (H_adj l d)) *
          (H_adj k c * star (H_adj k b)))) (apRisChannelConjLaw L N R) := by
      rw [show (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
          (Mmat a b * Nmat c d) * ((H_adj l a * star (H_adj l d)) *
            (H_adj k c * star (H_adj k b)))) =
          fun H_adj ↦ (Mmat a b * Nmat c d) *
            (H_adj l a * star (H_adj l d) * H_adj k c * star (H_adj k b)) by funext _; ring]
      exact (integrable_mul_four_of_memLp_four
        (memLp_apRisChannelConjLaw_apply L N R l a 4 (by simp))
        (memLp_apRisChannelConjLaw_apply L N R l d 4 (by simp)).star
        (memLp_apRisChannelConjLaw_apply L N R k c 4 (by simp))
        (memLp_apRisChannelConjLaw_apply L N R k b 4 (by simp)).star).const_mul _
    have hval_abcd (a b c d : Fin N) :
        ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
            (H_adj l a * star (H_adj l d)) * (H_adj k c * star (H_adj k b))
            ∂apRisChannelConjLaw L N R = R d a * R b c := by
      have hind_row : IndepFun (fun X : Matrix (Fin L) (Fin N) ℂ ↦ X l)
          (fun X : Matrix (Fin L) (Fin N) ℂ ↦ X k) (apRisChannelConjLaw L N R) := by
        rw [apRisChannelConjLaw_def]
        exact (iIndepFun_row_complexGaussianMatrix L N 0 R).indepFun (Ne.symm hkl)
      have hf₁ : Measurable (fun r : Fin N → ℂ ↦ r a * star (r d)) := by fun_prop
      have hf₂ : Measurable (fun r : Fin N → ℂ ↦ r c * star (r b)) := by fun_prop
      have hind : IndepFun (fun X : Matrix (Fin L) (Fin N) ℂ ↦ X l a * star (X l d))
          (fun X : Matrix (Fin L) (Fin N) ℂ ↦ X k c * star (X k b))
          (apRisChannelConjLaw L N R) :=
        hind_row.comp hf₁ hf₂
      rw [hind.integral_fun_mul_eq_mul_integral
        (integrable_apRisChannelConjLaw_mul_conj L N R l l a d).aestronglyMeasurable
        (integrable_apRisChannelConjLaw_mul_conj L N R k k c b).aestronglyMeasurable,
        integral_apRisChannelConjLaw_mul_conj L N hR l l a d,
        integral_apRisChannelConjLaw_mul_conj L N hR k k c b,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [hexp, integral_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ hint_abcd a b c d]
    simp_rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun a _ ↦ hint_abcd _ _ c _,
      integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ hint_abcd _ b _ _,
      integral_finsetSum _ fun a _ ↦ hint_abcd a _ _ _, integral_const_mul, hval_abcd, ← htr_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Quartic Matrix Expectation on Spatially Correlated AP-to-RIS Channels**: for `R.PosSemidef`
and deterministic matrices `Mmat, Nmat : Matrix (Fin N) (Fin N) ℂ`, the expectation of
`H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ)` under `apRisChannelConjLaw L N R` equals
`((L : ℂ) * (Mmat * R * Nmat * R).trace + (R * Mmat).trace * (R * Nmat).trace) • 1`. -/
theorem integral_mul_conjTranspose_mul_apRisChannelConjLaw (L N : ℕ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    (Mmat Nmat : Matrix (Fin N) (Fin N) ℂ) :
    ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
        (H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ) : Matrix (Fin L) (Fin L) ℂ)
        ∂apRisChannelConjLaw L N R =
      ((L : ℂ) * (Mmat * R * Nmat * R).trace + (R * Mmat).trace * (R * Nmat).trace) •
        (1 : Matrix (Fin L) (Fin L) ℂ) := by
  have hsum (l₁ l₂ : Fin L) : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      (H_adj * Mmat * H_adjᴴ * (H_adj * Nmat * H_adjᴴ)) l₁ l₂) =
      fun H_adj ↦ ∑ k : Fin L, (H_adj * Mmat * H_adjᴴ) l₁ k * (H_adj * Nmat * H_adjᴴ) k l₂ :=
    funext fun _ ↦ Matrix.mul_apply
  refine integral_matrix_eq _ _ (fun l₁ l₂ ↦ ?_) (fun l₁ l₂ ↦ ?_)
  · rw [hsum l₁ l₂]
    exact integrable_finsetSum _ fun k _ ↦
      integrable_quad_entry_mul_apRis L N R Mmat Nmat l₁ k k l₂
  · rw [hsum l₁ l₂, integral_finsetSum _ fun k _ ↦
      integrable_quad_entry_mul_apRis L N R Mmat Nmat l₁ k k l₂]
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
      simp_rw [integral_quad_entry_mul_diag L N hR Mmat Nmat l₁]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ l₁]
      simp
    · simp only [Matrix.smul_apply, Matrix.one_apply, hl, ↓reduceIte, smul_eq_mul, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ integral_quad_entry_mul_offdiag L N R Mmat Nmat hl k

/-- The squared trace norm `‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2` is integrable under
`apRisChannelConjLaw L N R`. -/
theorem integrable_normSq_trace_apRisChannelConjLaw (L N : ℕ)
    (R Mmat : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ ‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2)
      (apRisChannelConjLaw L N R) := by
  have hpt : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ ‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2) =
      fun H_adj ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmatᴴ * H_adjᴴ) l₂ l₂).re := by
    funext H_adj
    rw [norm_sq_eq_mul_star_re,
      show star (H_adj * Mmat * H_adjᴴ).trace = (H_adj * Mmatᴴ * H_adjᴴ).trace by
        rw [← Matrix.trace_conjTranspose]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hpt]
  exact Complex.reCLM.integrable_comp (integrable_finsetSum _ fun l₁ _ ↦
    integrable_finsetSum _ fun l₂ _ ↦ integrable_quad_entry_mul_apRis L N R Mmat Mmatᴴ l₁ l₁ l₂ l₂)

/-- **Squared-Trace Moment on AP-to-RIS Channels**: for `R.PosSemidef` and Hermitian `Mmat`,
`∫ H_adj, ‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2 ∂apRisChannelConjLaw L N R` equals
`L * (Mmat * R * Mmat * R).trace.re + L ^ 2 * ((Mmat * R).trace.re) ^ 2`. -/
theorem integral_normSq_trace_apRisChannelConjLaw (L N : ℕ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {Mmat : Matrix (Fin N) (Fin N) ℂ} (hM : Mmat.IsHermitian) :
    ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
        ‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2 ∂apRisChannelConjLaw L N R =
      (L : ℝ) * (Mmat * R * Mmat * R).trace.re +
        (L : ℝ) ^ 2 * ((Mmat * R).trace.re) ^ 2 := by
  have hpt : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ ‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2) =
      fun H_adj ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmat * H_adjᴴ) l₂ l₂).re := by
    funext H_adj
    rw [norm_sq_eq_mul_star_re,
      show star (H_adj * Mmat * H_adjᴴ).trace = (H_adj * Mmat * H_adjᴴ).trace by
        rw [← Matrix.trace_conjTranspose]; simp [Matrix.conjTranspose_mul, hM.eq, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hint_sum : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      ∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmat * H_adjᴴ) l₂ l₂)
      (apRisChannelConjLaw L N R) :=
    integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
      integrable_quad_entry_mul_apRis L N R Mmat Mmat l₁ l₁ l₂ l₂
  have hpair (l₁ l₂ : Fin L) :
      ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
          (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmat * H_adjᴴ) l₂ l₂
          ∂apRisChannelConjLaw L N R =
        (if l₁ = l₂ then (Mmat * R * Mmat * R).trace else 0) +
          (Mmat * R).trace * (Mmat * R).trace := by
    by_cases hl : l₁ = l₂
    · subst hl; simp only [↓reduceIte]
      have hlaw := hasLaw_star_row_apRis L N R l₁
      have heq : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
          (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmat * H_adjᴴ) l₁ l₁) =
          fun H_adj ↦ (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ Mmat *ᵥ z) * (star z ⬝ᵥ Mmat *ᵥ z))
            (star (H_adj l₁)) := by funext H_adj; simp [quad_entry_eq_bilinear]
      rw [heq, ← integral_map hlaw.aemeasurable
        (by fun_prop : Continuous fun z : Fin N → ℂ ↦
          (star z ⬝ᵥ Mmat *ᵥ z) * (star z ⬝ᵥ Mmat *ᵥ z)).aestronglyMeasurable, hlaw.map_eq,
        integral_quadForm_mul_quadForm_properComplexGaussianMeasure hR Mmat Mmat,
        show (R * Mmat * R * Mmat).trace = (Mmat * R * Mmat * R).trace by
          rw [show R * Mmat * R * Mmat = R * (Mmat * R * Mmat) by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm R (Mmat * R * Mmat)], Matrix.trace_mul_comm R Mmat]
    · simp only [hl, ↓reduceIte, zero_add]
      have hind_row : IndepFun (fun X : Matrix (Fin L) (Fin N) ℂ ↦ star (X l₁))
          (fun X : Matrix (Fin L) (Fin N) ℂ ↦ star (X l₂)) (apRisChannelConjLaw L N R) := by
        rw [apRisChannelConjLaw_def]
        exact (iIndepFun_star_row_complexGaussianMatrix L N 0 R).indepFun hl
      have hq (l : Fin L) : (fun X : Matrix (Fin L) (Fin N) ℂ ↦ (X * Mmat * Xᴴ) l l) =
          (fun z : Fin N → ℂ ↦ star z ⬝ᵥ Mmat *ᵥ z) ∘ fun X ↦ star (X l) := by
        funext X; simp [Function.comp_apply, quad_entry_eq_bilinear]
      have hind : IndepFun (fun X : Matrix (Fin L) (Fin N) ℂ ↦ (X * Mmat * Xᴴ) l₁ l₁)
          (fun X : Matrix (Fin L) (Fin N) ℂ ↦ (X * Mmat * Xᴴ) l₂ l₂)
          (apRisChannelConjLaw L N R) := by
        rw [hq l₁, hq l₂]; exact hind_row.comp (by fun_prop) (by fun_prop)
      rw [hind.integral_fun_mul_eq_mul_integral
        (integrable_quad_diag_apRis L N R Mmat l₁).aestronglyMeasurable
        (integrable_quad_diag_apRis L N R Mmat l₂).aestronglyMeasurable,
        integral_quad_diag_apRis L N hR Mmat l₁, integral_quad_diag_apRis L N hR Mmat l₂]
  rw [hpt, ← RCLike.re_eq_complex_re, integral_re hint_sum, RCLike.re_eq_complex_re,
    integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
      integrable_quad_entry_mul_apRis L N R Mmat Mmat l₁ l₁ l₂ l₂]
  have hsum_int : (∑ l₁ : Fin L, ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
      ∑ l₂ : Fin L, (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmat * H_adjᴴ) l₂ l₂
      ∂apRisChannelConjLaw L N R) =
      (L : ℂ) * (Mmat * R * Mmat * R).trace +
        (L : ℂ) ^ 2 * ((Mmat * R).trace * (Mmat * R).trace) := by
    have h1 (l₁ : Fin L) :
        (∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
          ∑ l₂ : Fin L, (H_adj * Mmat * H_adjᴴ) l₁ l₁ * (H_adj * Mmat * H_adjᴴ) l₂ l₂
          ∂apRisChannelConjLaw L N R) =
          (Mmat * R * Mmat * R).trace + (L : ℂ) * ((Mmat * R).trace * (Mmat * R).trace) := by
      rw [integral_finsetSum _ fun l₂ _ ↦
        integrable_quad_entry_mul_apRis L N R Mmat Mmat l₁ l₁ l₂ l₂]
      simp_rw [hpair l₁]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ l₁]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [h1]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [hsum_int]
  have hconj : star (Mmat * R).trace = (Mmat * R).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hR.isHermitian.eq, hM.eq,
      Matrix.trace_mul_comm]
  have him : (Mmat * R).trace.im = 0 := Complex.conj_eq_iff_im.mp hconj
  simp [Complex.add_re, Complex.mul_re, him, sq]

/-! ### 3. Second-Order and Fourth-Order Aggregated EU Channel Moments (Lemma 1 & Appendix A) -/

private lemma integral_fst_prob {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (ν : Measure β)
    [SFinite μ] [IsProbabilityMeasure ν] (f : α → E) :
    ∫ p : α × β, f p.1 ∂μ.prod ν = ∫ x : α, f x ∂μ := by
  rw [integral_fun_fst, probReal_univ, one_smul]

private lemma integral_snd_prob {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) {ν : Measure β}
    [IsProbabilityMeasure μ] [SFinite ν] (g : β → E) :
    ∫ p : α × β, g p.2 ∂μ.prod ν = ∫ y : β, g y ∂ν := by
  rw [integral_fun_snd, probReal_univ, one_smul]

theorem posSemidef_smul_one (L : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (((β : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))).PosSemidef := by
  rw [show ((β : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) = β • (1 : Matrix (Fin L) (Fin L) ℂ) by
    ext i j; simp [Complex.real_smul]]
  exact Matrix.PosDef.one.posSemidef.smul hβ

private lemma channelNormSq_cascaded_eq_quadForm {L N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_adj : Matrix (Fin L) (Fin N) ℂ) (z : Fin N → ℂ) :
    (channelNormSq (H_adj *ᵥ (Θ *ᵥ z)) : ℂ) =
      star z ⬝ᵥ ((Θᴴ * H_adjᴴ * H_adj * Θ) *ᵥ z) := by
  rw [ofReal_channelNormSq_eq_dotProduct, Matrix.mulVec_mulVec, Matrix.star_mulVec,
    Matrix.conjTranspose_mul, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]
  simp [Matrix.mul_assoc]

private lemma trace_cascaded_quad_eq {L N : ℕ} (Θ Ψj : Matrix (Fin N) (Fin N) ℂ)
    (H_adj : Matrix (Fin L) (Fin N) ℂ) :
    (Ψj * (Θᴴ * H_adjᴴ * H_adj * Θ)).trace = (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ).trace := by
  calc (Ψj * (Θᴴ * H_adjᴴ * H_adj * Θ)).trace
      = ((Ψj * Θᴴ * H_adjᴴ) * (H_adj * Θ)).trace := by simp [Matrix.mul_assoc]
    _ = ((H_adj * Θ) * (Ψj * Θᴴ * H_adjᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ).trace := by simp [Matrix.mul_assoc]

private lemma trace_cascaded_sq_eq {L N : ℕ} (Θ Ψj : Matrix (Fin N) (Fin N) ℂ)
    (H_adj : Matrix (Fin L) (Fin N) ℂ) :
    (Ψj * (Θᴴ * H_adjᴴ * H_adj * Θ) * Ψj * (Θᴴ * H_adjᴴ * H_adj * Θ)).trace =
      (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ * (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ)).trace := by
  calc (Ψj * (Θᴴ * H_adjᴴ * H_adj * Θ) * Ψj * (Θᴴ * H_adjᴴ * H_adj * Θ)).trace
      = ((Ψj * Θᴴ * H_adjᴴ) * (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ * H_adj * Θ)).trace := by
          simp [Matrix.mul_assoc]
    _ = ((H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ * H_adj * Θ) * (Ψj * Θᴴ * H_adjᴴ)).trace :=
          Matrix.trace_mul_comm _ _
    _ = (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ * (H_adj * (Θ * Ψj * Θᴴ) * H_adjᴴ)).trace := by
          simp [Matrix.mul_assoc]

private lemma trace_effectiveCascadedCov_comm {N : ℕ} (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    (Θ * Ψj * Θᴴ * Ωm).trace = (effectiveCascadedCov Θ Ωm Ψj).trace := by
  calc (Θ * Ψj * Θᴴ * Ωm).trace = ((Θ * Ψj) * (Θᴴ * Ωm)).trace := by simp [Matrix.mul_assoc]
    _ = ((Θᴴ * Ωm) * (Θ * Ψj)).trace := Matrix.trace_mul_comm _ _
    _ = (effectiveCascadedCov Θ Ωm Ψj).trace := by
          rw [effectiveCascadedCov_eq]; simp [Matrix.mul_assoc]

private lemma trace_effectiveCascadedCov_sq_comm {N : ℕ} (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    (Θ * Ψj * Θᴴ * Ωm * (Θ * Ψj * Θᴴ) * Ωm).trace =
      (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace := by
  calc (Θ * Ψj * Θᴴ * Ωm * (Θ * Ψj * Θᴴ) * Ωm).trace
      = (Θ * (Ψj * Θᴴ * Ωm * Θ * Ψj * Θᴴ * Ωm)).trace := by simp [Matrix.mul_assoc]
    _ = ((Ψj * Θᴴ * Ωm * Θ * Ψj * Θᴴ * Ωm) * Θ).trace := Matrix.trace_mul_comm _ _
    _ = (Ψj * (Θᴴ * Ωm * Θ * Ψj * Θᴴ * Ωm * Θ)).trace := by simp [Matrix.mul_assoc]
    _ = ((Θᴴ * Ωm * Θ * Ψj * Θᴴ * Ωm * Θ) * Ψj).trace := Matrix.trace_mul_comm _ _
    _ = (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace := by
          rw [effectiveCascadedCov_eq]; simp [Matrix.mul_assoc]

theorem integrable_channelNormSq_properComplexGaussian (L : ℕ)
    (C : Matrix (Fin L) (Fin L) ℂ) :
    Integrable (fun v : Fin L → ℂ ↦ channelNormSq v) (properComplexGaussianMeasure 0 C) := by
  rw [funext fun v : Fin L → ℂ ↦ show channelNormSq v = ∑ l : Fin L, ‖v l - (0 : Fin L → ℂ) l‖ ^ 2
    by simp [channelNormSq_def]]
  exact integrable_finsetSum _ fun l _ ↦
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 C l

theorem integral_channelNormSq_properComplexGaussian (L : ℕ)
    {C : Matrix (Fin L) (Fin L) ℂ} (hC : C.PosSemidef) :
    ∫ v : Fin L → ℂ, channelNormSq v ∂properComplexGaussianMeasure 0 C = C.trace.re := by
  rw [funext fun v : Fin L → ℂ ↦ show channelNormSq v = ∑ l : Fin L, ‖v l - (0 : Fin L → ℂ) l‖ ^ 2
    by simp [channelNormSq_def],
    integral_finsetSum _ fun l _ ↦ integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 C l]
  simp_rw [integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC]
  simp [Matrix.trace, Matrix.diag, Complex.re_sum]

private lemma integrable_channelNormSq_sq_properComplexGaussian (L : ℕ)
    (C : Matrix (Fin L) (Fin L) ℂ) :
    Integrable (fun v : Fin L → ℂ ↦ channelNormSq v ^ 2) (properComplexGaussianMeasure 0 C) := by
  rw [funext fun v : Fin L → ℂ ↦ show channelNormSq v ^ 2 =
    ((star v ⬝ᵥ ((1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ v)) *
      (star v ⬝ᵥ ((1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ v))).re by
    rw [Matrix.one_mulVec, ← ofReal_channelNormSq_eq_dotProduct, ← Complex.ofReal_mul,
      Complex.ofReal_re, sq]]
  exact Complex.reCLM.integrable_comp (integrable_quadForm_mul_quadForm_properComplexGaussianMeasure
    C 1 1)

private lemma integral_channelNormSq_sq_smul_one (L : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ v : Fin L → ℂ, channelNormSq v ^ 2
        ∂properComplexGaussianMeasure (0 : Fin L → ℂ) ((γ : ℂ) • 1) =
      (L : ℝ) * ((L : ℝ) + 1) * γ ^ 2 := by
  rw [funext fun v : Fin L → ℂ ↦ show channelNormSq v ^ 2 =
    ‖star v ⬝ᵥ ((1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ v)‖ ^ 2 by
    rw [Matrix.one_mulVec, ← ofReal_channelNormSq_eq_dotProduct, Complex.norm_real,
      Real.norm_of_nonneg (channelNormSq_nonneg v)],
    integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure
      (posSemidef_smul_one L hγ) Matrix.isHermitian_one]
  simp only [Matrix.mul_one, smul_mul_smul_comm, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [show ((γ : ℂ) * (γ : ℂ) * (L : ℂ)).re = γ * γ * (L : ℝ) by norm_cast,
    show ((γ : ℂ) * (L : ℂ)).re = γ * (L : ℝ) by norm_cast]
  ring

theorem memLp_cascaded_coord_apply (L N : ℕ) (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l) p
      ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by
  have heq : (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l) =
      fun r ↦ ∑ a : Fin N, ∑ b : Fin N, Θ a b * (r.1 l a * r.2 b) := by
    funext r; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
  have hpqr : (2 * p)⁻¹ + (2 * p)⁻¹ = p⁻¹ := by
    rw [← two_mul, show 2 * p = 2 * p from rfl,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ ?_
  have h1 := (memLp_apRisChannelConjLaw_apply L N Ωm l a (2 * p) h2p).comp_fst
    (risEuChannelLaw N Ψj)
  have h2 : MemLp (fun z : Fin N → ℂ ↦ z b) (2 * p) (risEuChannelLaw N Ψj) := by
    rw [risEuChannelLaw_def]; exact memLp_apply_properComplexGaussianMeasure 0 Ψj b (2 * p) h2p
  exact (h1.mul (h2.comp_snd (apRisChannelConjLaw L N Ωm)) (hpqr := ⟨hpqr⟩)).const_mul (Θ a b)

private lemma cascaded_coord_mul_conj_eq_sum {L N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) (l₁ l₂ : Fin L) :
    (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂) =
      ∑ b : Fin N, ∑ d : Fin N, ∑ a : Fin N, ∑ c : Fin N,
        (Θ a c * star (Θ b d)) *
          ((r.1 l₁ a * star (r.1 l₂ b)) * ((r.2 c - 0) * star (r.2 d - 0))) := by
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', sub_zero, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem integrable_cascaded_coord_mul_conj (L N : ℕ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂))
      ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by
  rw [funext fun r ↦ cascaded_coord_mul_conj_eq_sum Θ r l₁ l₂]
  refine integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun d _ ↦
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ ?_
  have hz : Integrable (fun z : Fin N → ℂ ↦ (z c - 0) * star (z d - 0))
      (risEuChannelLaw N Ψj) := by
    rw [risEuChannelLaw_def]
    exact integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) Ψj c d
  exact ((integrable_apRisChannelConjLaw_mul_conj L N Ωm l₁ l₂ a b).mul_prod hz).const_mul _

theorem integral_cascaded_coord_mul_conj (L N : ℕ)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    ∫ r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂)
        ∂(apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj) =
      if l₁ = l₂ then ((effectiveCascadedCov Θ Ωm Ψj).trace.re : ℂ) else 0 := by
  have hint_term (a b c d : Fin N) :
      Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        (Θ a c * star (Θ b d)) *
          ((r.1 l₁ a * star (r.1 l₂ b)) * ((r.2 c - 0) * star (r.2 d - 0))))
        ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by
    have hz : Integrable (fun z : Fin N → ℂ ↦ (z c - 0) * star (z d - 0))
        (risEuChannelLaw N Ψj) := by
      rw [risEuChannelLaw_def]
      exact integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) Ψj c d
    exact ((integrable_apRisChannelConjLaw_mul_conj L N Ωm l₁ l₂ a b).mul_prod hz).const_mul _
  have hval_term (a b c d : Fin N) :
      ∫ r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
          (r.1 l₁ a * star (r.1 l₂ b)) * ((r.2 c - 0) * star (r.2 d - 0))
          ∂(apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj) =
        (if l₁ = l₂ then Ωm b a else 0) * Ψj c d := by
    rw [integral_prod_mul (μ := apRisChannelConjLaw L N Ωm) (ν := risEuChannelLaw N Ψj)
      (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l₁ a * star (H_adj l₂ b))
      (fun z : Fin N → ℂ ↦ (z c - 0) * star (z d - 0)),
      integral_apRisChannelConjLaw_mul_conj L N hΩ l₁ l₂ a b, risEuChannelLaw_def]
    exact congrArg _ (integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) hΨ c d)
  rw [funext fun r ↦ cascaded_coord_mul_conj_eq_sum Θ r l₁ l₂,
    integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun d _ ↦
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ hint_term a b c d]
  simp_rw [integral_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun c _ ↦ hint_term _ _ _ d,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ hint_term a _ _ _,
    integral_finsetSum _ fun c _ ↦ hint_term _ _ c _, integral_const_mul, hval_term]
  by_cases hl : l₁ = l₂
  · subst hl; simp only [↓reduceIte]
    rw [← effectiveCascadedCov_trace_eq_ofReal hΩ.isHermitian hΨ.isHermitian Θ,
      effectiveCascadedCov_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    calc (∑ b : Fin N, ∑ a : Fin N, ∑ c : Fin N, Θ a c * star (Θ b d) * (Ωm b a * Ψj c d))
        = ∑ b : Fin N, ∑ c : Fin N, ∑ a : Fin N, Θ a c * star (Θ b d) * (Ωm b a * Ψj c d) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N, Θ a c * star (Θ b d) * (Ωm b a * Ψj c d) :=
          Finset.sum_comm
      _ = ∑ c : Fin N, ∑ a : Fin N, ∑ b : Fin N, star (Θ b d) * Ωm b a * Θ a c * Ψj c d := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · simp [hl]

private lemma integrable_cascaded_normSq (L N : ℕ) (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)))
      ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by
  rw [funext fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    show channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) =
      ∑ l : Fin L, ((r.1 *ᵥ (Θ *ᵥ r.2)) l * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l)).re by
      simp only [channelNormSq_def]
      exact Finset.sum_congr rfl fun _ _ ↦ norm_sq_eq_mul_star_re _]
  exact integrable_finsetSum _ fun l _ ↦
    Complex.reCLM.integrable_comp (integrable_cascaded_coord_mul_conj L N Θ Ωm Ψj l l)

private lemma integral_cascaded_normSq (L N : ℕ) {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2))
        ∂(apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj) =
      (L : ℝ) * (effectiveCascadedCov Θ Ωm Ψj).trace.re := by
  have hint_sum : Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      ∑ l : Fin L, (r.1 *ᵥ (Θ *ᵥ r.2)) l * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l))
      ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) :=
    integrable_finsetSum _ fun l _ ↦ integrable_cascaded_coord_mul_conj L N Θ Ωm Ψj l l
  rw [funext fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    show channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) =
      (∑ l : Fin L, (r.1 *ᵥ (Θ *ᵥ r.2)) l * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l)).re by
      simp only [channelNormSq_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ norm_sq_eq_mul_star_re _,
    ← RCLike.re_eq_complex_re, integral_re hint_sum, RCLike.re_eq_complex_re,
    integral_finsetSum _ fun l _ ↦ integrable_cascaded_coord_mul_conj L N Θ Ωm Ψj l l]
  simp_rw [integral_cascaded_coord_mul_conj L N hΩ hΨ Θ]
  simp

theorem integrable_cascaded_coord_apply (L N : ℕ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l)
      ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) :=
  (memLp_cascaded_coord_apply L N Θ Ωm Ψj l 1 (by simp)).integrable le_rfl

theorem integral_cascaded_coord_apply (L N : ℕ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    ∫ r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        (r.1 *ᵥ (Θ *ᵥ r.2)) l ∂(apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj) = 0 := by
  have hint (a b : Fin N) :
      Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ Θ a b * (r.1 l a * r.2 b))
        ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by
    have h2 : Integrable (fun z : Fin N → ℂ ↦ z b) (risEuChannelLaw N Ψj) := by
      rw [risEuChannelLaw_def]
      exact (memLp_apply_properComplexGaussianMeasure 0 Ψj b 1 (by simp)).integrable le_rfl
    exact ((memLp_apRisChannelConjLaw_apply L N Ωm l a 1 (by simp)).integrable le_rfl).mul_prod h2
      |>.const_mul _
  rw [funext fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ show (r.1 *ᵥ (Θ *ᵥ r.2)) l =
    ∑ a : Fin N, ∑ b : Fin N, Θ a b * (r.1 l a * r.2 b) by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [integral_const_mul, integral_prod_mul (μ := apRisChannelConjLaw L N Ωm)
    (ν := risEuChannelLaw N Ψj) (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l a)
    (fun z : Fin N → ℂ ↦ z b), apRisChannelConjLaw_def, integral_apply_complexGaussianMatrix]
  simp

theorem integral_apply_properComplexGaussianMeasure_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (i : ι) :
    ∫ z : ι → ℂ, z i ∂properComplexGaussianMeasure (0 : ι → ℂ) C = 0 := by
  have hint : Integrable (id : (ι → ℂ) → (ι → ℂ)) (properComplexGaussianMeasure 0 C) :=
    integrable_pi_iff.mpr fun j ↦
      (memLp_apply_properComplexGaussianMeasure 0 C j 1 (by simp)).integrable le_rfl
  simpa [integral_id_properComplexGaussianMeasure] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i).integral_comp_comm hint

/-- `channelNormSq (euAggregatedChannel Θ hE H_adj z)` is integrable under
`euChannelProductLaw L N βmjE Ωm Ψj`. -/
theorem integrable_channelNormSq_euAggregatedChannel (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2))
      (euChannelProductLaw L N βmjE Ωm Ψj) := by
  have hexp : (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2)) =
      fun p ↦ (channelNormSq p.1 + channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) +
        ∑ l : Fin L, 2 * (star (p.1 l) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l).re := by
    funext p; simp only [channelNormSq_def, euAggregatedChannel_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [euChannelProductLaw_def, euDirectChannelLaw_def, hexp]
  refine (((integrable_channelNormSq_properComplexGaussian L _).comp_fst _).add
    ((integrable_cascaded_normSq L N Θ Ωm Ψj).comp_snd _)).add
    (integrable_finsetSum _ fun l _ ↦ (Complex.reCLM.integrable_comp ?_).const_mul 2)
  exact ((memLp_apply_properComplexGaussianMeasure 0 _ l 1 (by simp)).star.integrable
    le_rfl).mul_prod (integrable_cascaded_coord_apply L N Θ Ωm Ψj l)

/-- **Second-Order Moment of the Aggregated BD-RIS AP-to-EU Channel** (Lemma 1, Eq. (4a)):
for `0 ≤ βmjE`, `Ωm.PosSemidef`, and `Ψj.PosSemidef`,
`∫ p, ‖g_{mj}^E‖² ∂euChannelProductLaw = L * effectiveEuGain βmjE Θ Ωm Ψj`. -/
theorem integral_channelNormSq_euAggregatedChannel (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2)
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      (L : ℝ) * effectiveEuGain βmjE Θ Ωm Ψj := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1)
  let μ₂ := (apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)
  have hexp : (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2)) =
      fun p ↦ (channelNormSq p.1 + channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) +
        2 * (∑ l : Fin L, star (p.1 l) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l).re := by
    funext p
    simp only [channelNormSq_def, euAggregatedChannel_apply, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hint_a : Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq p.1) (μ₁.prod μ₂) :=
    (integrable_channelNormSq_properComplexGaussian L _).comp_fst μ₂
  have hint_d : Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) (μ₁.prod μ₂) :=
    (integrable_cascaded_normSq L N Θ Ωm Ψj).comp_snd μ₁
  have hint_ad : Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq p.1 + channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) (μ₁.prod μ₂) :=
    hint_a.add hint_d
  have hint_cross (l : Fin L) :
      Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        star (p.1 l) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l) (μ₁.prod μ₂) :=
    ((memLp_apply_properComplexGaussianMeasure 0 _ l 1 (by simp)).star.integrable
      le_rfl).mul_prod (integrable_cascaded_coord_apply L N Θ Ωm Ψj l)
  have hint_cross_sum : Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      ∑ l : Fin L, star (p.1 l) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun l _ ↦ hint_cross l
  have hint_cross2 : Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      2 * (∑ l : Fin L, star (p.1 l) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l).re) (μ₁.prod μ₂) :=
    (Complex.reCLM.integrable_comp hint_cross_sum).const_mul 2
  have hcross_zero :
      ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
          (∑ l : Fin L, star (p.1 l) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l) ∂μ₁.prod μ₂ = 0 := by
    rw [integral_finsetSum _ fun l _ ↦ hint_cross l]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [integral_prod_mul (μ := μ₁) (ν := μ₂) (fun h : Fin L → ℂ ↦ star (h l))
        (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l),
        integral_cascaded_coord_apply L N Θ Ωm Ψj l, mul_zero]
  rw [euChannelProductLaw_def, euDirectChannelLaw_def]
  change ∫ p, channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ∂μ₁.prod μ₂ = _
  rw [hexp, integral_add hint_ad hint_cross2, integral_add hint_a hint_d,
    integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hint_cross_sum,
    RCLike.re_eq_complex_re, hcross_zero, Complex.zero_re, mul_zero, add_zero,
    integral_fst_prob μ₂ channelNormSq,
    integral_snd_prob μ₁ (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2))),
    integral_channelNormSq_properComplexGaussian L (posSemidef_smul_one L hβ),
    integral_cascaded_normSq L N hΩ hΨ Θ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, effectiveEuGain_def]
  norm_cast; ring

/-- **Appendix A Direct-Link Fourth-Moment Component** (`eq:Ex_a^2`):
`∫ p, ‖h_{mj}^E‖⁴ ∂euChannelProductLaw = L * (L + 1) * βmjE ^ 2`. -/
theorem integral_direct_normSq_sq (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    (Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        channelNormSq p.1 ^ 2 ∂euChannelProductLaw L N βmjE Ωm Ψj =
      (L : ℝ) * ((L : ℝ) + 1) * βmjE ^ 2 := by
  rw [euChannelProductLaw_def, euDirectChannelLaw_def]
  rw [integral_fst_prob ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj))
    (fun h : Fin L → ℂ ↦ channelNormSq h ^ 2)]
  exact integral_channelNormSq_sq_smul_one L hβ

private lemma cross_inner_normSq_eq_sum {L : ℕ} (v w : Fin L → ℂ) :
    ‖star v ⬝ᵥ w‖ ^ 2 =
      (∑ l₂ : Fin L, ∑ l₁ : Fin L,
        ((v l₂ - 0) * star (v l₁ - 0)) * (w l₁ * star (w l₂))).re := by
  rw [norm_sq_eq_mul_star_re]
  congr 1; simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, sub_zero,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_cross_inner_normSq (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      ‖star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))‖ ^ 2)
      (euChannelProductLaw L N βmjE Ωm Ψj) := by
  rw [euChannelProductLaw_def, euDirectChannelLaw_def,
    funext fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      cross_inner_normSq_eq_sum p.1 (p.2.1 *ᵥ (Θ *ᵥ p.2.2))]
  exact Complex.reCLM.integrable_comp (integrable_finsetSum _ fun l₂ _ ↦
    integrable_finsetSum _ fun l₁ _ ↦
      (integrable_mul_conj_sub_properComplexGaussianMeasure 0 _ l₂ l₁).mul_prod
        (integrable_cascaded_coord_mul_conj L N Θ Ωm Ψj l₁ l₂))

/-- **Appendix A Cross Inner-Product Moment Component** (`eq:Ex_b^2`):
`∫ p, ‖(h_{mj}^E)ᴴ H_mᴴ Θ z_j‖² ∂euChannelProductLaw =
L * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re`. -/
theorem integral_cross_inner_normSq (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        ‖star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))‖ ^ 2
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      (L : ℝ) * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1)
  let μ₂ := (apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)
  have hint_pair (l₂ l₁ : Fin L) :
      Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        ((p.1 l₂ - 0) * star (p.1 l₁ - 0)) *
          ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₁ * star ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂))) (μ₁.prod μ₂) :=
    (integrable_mul_conj_sub_properComplexGaussianMeasure 0 _ l₂ l₁).mul_prod
      (integrable_cascaded_coord_mul_conj L N Θ Ωm Ψj l₁ l₂)
  rw [euChannelProductLaw_def, euDirectChannelLaw_def]
  change ∫ p, ‖star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))‖ ^ 2 ∂μ₁.prod μ₂ = _
  rw [funext fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    cross_inner_normSq_eq_sum p.1 (p.2.1 *ᵥ (Θ *ᵥ p.2.2)), ← RCLike.re_eq_complex_re,
    integral_re (integrable_finsetSum _ fun l₂ _ ↦ integrable_finsetSum _ fun l₁ _ ↦
      hint_pair l₂ l₁), RCLike.re_eq_complex_re,
    integral_finsetSum _ fun l₂ _ ↦ integrable_finsetSum _ fun l₁ _ ↦ hint_pair l₂ l₁]
  have hsum : (∑ l₂ : Fin L, ∫ p, ∑ l₁ : Fin L,
      ((p.1 l₂ - 0) * star (p.1 l₁ - 0)) *
        ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₁ * star ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂)) ∂μ₁.prod μ₂) =
      (L : ℂ) * (βmjE : ℂ) * ((effectiveCascadedCov Θ Ωm Ψj).trace.re : ℂ) := by
    have hterm (l₂ : Fin L) : (∫ p, ∑ l₁ : Fin L,
        ((p.1 l₂ - 0) * star (p.1 l₁ - 0)) *
          ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₁ * star ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂)) ∂μ₁.prod μ₂) =
        (βmjE : ℂ) * ((effectiveCascadedCov Θ Ωm Ψj).trace.re : ℂ) := by
      rw [integral_finsetSum _ fun l₁ _ ↦ hint_pair l₂ l₁, Finset.sum_eq_single l₂]
      · have hprod := integral_prod_mul (μ := μ₁) (ν := μ₂)
          (fun h : Fin L → ℂ ↦ (h l₂ - (0 : Fin L → ℂ) l₂) * star (h l₂ - (0 : Fin L → ℂ) l₂))
          (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
            (r.1 *ᵥ (Θ *ᵥ r.2)) l₂ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂))
        change (∫ p, ((p.1 l₂ - (0 : Fin L → ℂ) l₂) * star (p.1 l₂ - (0 : Fin L → ℂ) l₂)) *
            ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂ * star ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂)) ∂μ₁.prod μ₂) = _
        rw [hprod, integral_mul_conj_sub_properComplexGaussianMeasure 0 (posSemidef_smul_one L hβ),
          integral_cascaded_coord_mul_conj L N hΩ hΨ Θ]
        simp
      · intro l₁ _ hl₁
        rw [integral_prod_mul (μ := μ₁) (ν := μ₂)
          (fun h : Fin L → ℂ ↦ (h l₂ - 0) * star (h l₁ - 0))
          (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
            (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂)),
          integral_cascaded_coord_mul_conj L N hΩ hΨ Θ,
          ite_eq_right_iff.mpr fun h ↦ (hl₁ h).elim, mul_zero]
      · intro hl₂; exact (hl₂ (Finset.mem_univ _)).elim
    simp_rw [hterm]; simp [Finset.sum_const, mul_assoc]
  rw [hsum]; norm_cast

private lemma integrable_cascaded_normSq_sq_prod (L N : ℕ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) ^ 2)
      ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by
  have hexp : (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) ^ 2) =
      fun r ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₁) *
          (r.1 *ᵥ (Θ *ᵥ r.2)) l₂ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂)).re := by
    funext r
    have h1 : (channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) : ℂ) =
        ∑ l : Fin L, (r.1 *ᵥ (Θ *ᵥ r.2)) l * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l) := by
      rw [ofReal_channelNormSq_eq_dotProduct]; simp [dotProduct, mul_comm]
    rw [sq, ← Complex.ofReal_re (channelNormSq _ * channelNormSq _), Complex.ofReal_mul, h1,
      Finset.sum_mul]
    exact congrArg Complex.re <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  exact Complex.reCLM.integrable_comp (integrable_finsetSum _ fun l₁ _ ↦
    integrable_finsetSum _ fun l₂ _ ↦ integrable_mul_four_of_memLp_four
      (memLp_cascaded_coord_apply L N Θ Ωm Ψj l₁ 4 (by simp))
      (memLp_cascaded_coord_apply L N Θ Ωm Ψj l₁ 4 (by simp)).star
      (memLp_cascaded_coord_apply L N Θ Ωm Ψj l₂ 4 (by simp))
      (memLp_cascaded_coord_apply L N Θ Ωm Ψj l₂ 4 (by simp)).star)

/-- **Appendix A Cascaded-Link Fourth-Moment Component** (`eq:Ex_d^2` and `eq:Ex_ls`):
`∫ p, ‖H_mᴴ Θ z_j‖⁴ ∂euChannelProductLaw =
L * (L + 1) * (((effectiveCascadedCov Θ Ωm Ψj).trace.re) ^ 2 +
  (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re)`. -/
theorem integral_cascaded_normSq_sq (L N : ℕ) (βmjE : ℝ)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) ^ 2
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      (L : ℝ) * ((L : ℝ) + 1) *
        (((effectiveCascadedCov Θ Ωm Ψj).trace.re) ^ 2 +
          (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
  let Mmat : Matrix (Fin N) (Fin N) ℂ := Θ * Ψj * Θᴴ
  have hM_herm : Mmat.IsHermitian :=
    (by rw [show Mmat = (Θᴴ)ᴴ * Ψj * Θᴴ by simp [Mmat]]; exact hΨ.conjTranspose_mul_mul_same Θᴴ
      : Mmat.PosSemidef).isHermitian
  rw [euChannelProductLaw_def]
  rw [integral_snd_prob (euDirectChannelLaw L βmjE)
    (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) ^ 2),
    integral_prod _ (integrable_cascaded_normSq_sq_prod L N Θ Ωm Ψj)]
  have hinner (H_adj : Matrix (Fin L) (Fin N) ℂ) :
      ∫ z : Fin N → ℂ, channelNormSq (H_adj *ᵥ (Θ *ᵥ z)) ^ 2 ∂risEuChannelLaw N Ψj =
        ((H_adj * Mmat * H_adjᴴ * (H_adj * Mmat * H_adjᴴ)).trace).re +
          ‖(H_adj * Mmat * H_adjᴴ).trace‖ ^ 2 := by
    let Amat : Matrix (Fin N) (Fin N) ℂ := Θᴴ * H_adjᴴ * H_adj * Θ
    have hA_herm : Amat.IsHermitian := by
      rw [show Amat = (H_adj * Θ)ᴴ * (H_adj * Θ) by
        simp [Amat, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
    rw [risEuChannelLaw_def, funext fun z : Fin N → ℂ ↦ show channelNormSq (H_adj *ᵥ (Θ *ᵥ z)) ^ 2 =
      ‖star z ⬝ᵥ (Amat *ᵥ z)‖ ^ 2 by
      rw [← channelNormSq_cascaded_eq_quadForm, Complex.norm_real,
        Real.norm_of_nonneg (channelNormSq_nonneg _)],
      integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure hΨ hA_herm,
      trace_cascaded_quad_eq Θ Ψj H_adj, trace_cascaded_sq_eq Θ Ψj H_adj]
    have hMH_herm : (H_adj * Mmat * H_adjᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM_herm.eq]; simp [Matrix.mul_assoc]
    have hconj : star (H_adj * Mmat * H_adjᴴ).trace = (H_adj * Mmat * H_adjᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, hMH_herm.eq]
    have him : (H_adj * Mmat * H_adjᴴ).trace.im = 0 := Complex.conj_eq_iff_im.mp hconj
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, sq]
  simp_rw [hinner]
  have htr_eq : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      (H_adj * Mmat * H_adjᴴ * (H_adj * Mmat * H_adjᴴ)).trace) =
      fun H_adj ↦ ∑ l : Fin L, ∑ k : Fin L,
        (H_adj * Mmat * H_adjᴴ) l k * (H_adj * Mmat * H_adjᴴ) k l := by
    funext _; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hint_t1_c : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      (H_adj * Mmat * H_adjᴴ * (H_adj * Mmat * H_adjᴴ)).trace) (apRisChannelConjLaw L N Ωm) := by
    rw [htr_eq]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_quad_entry_mul_apRis L N Ωm Mmat Mmat l k k l
  have hint_t1 : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦
      ((H_adj * Mmat * H_adjᴴ * (H_adj * Mmat * H_adjᴴ)).trace).re)
      (apRisChannelConjLaw L N Ωm) :=
    Complex.reCLM.integrable_comp hint_t1_c
  rw [integral_add hint_t1 (integrable_normSq_trace_apRisChannelConjLaw L N Ωm Mmat),
    integral_normSq_trace_apRisChannelConjLaw L N hΩ hM_herm]
  have ht1 : ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
      ((H_adj * Mmat * H_adjᴴ * (H_adj * Mmat * H_adjᴴ)).trace).re
      ∂apRisChannelConjLaw L N Ωm =
      (L : ℝ) ^ 2 * (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re +
        (L : ℝ) * ((effectiveCascadedCov Θ Ωm Ψj).trace.re) ^ 2 := by
    rw [← RCLike.re_eq_complex_re, integral_re hint_t1_c, RCLike.re_eq_complex_re, htr_eq,
      integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_quad_entry_mul_apRis L N Ωm Mmat Mmat l k k l]
    have hsum_val : (∑ l : Fin L, ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
        ∑ k : Fin L, (H_adj * Mmat * H_adjᴴ) l k * (H_adj * Mmat * H_adjᴴ) k l
        ∂apRisChannelConjLaw L N Ωm) =
        (L : ℂ) ^ 2 * (Mmat * Ωm * Mmat * Ωm).trace +
          (L : ℂ) * ((Ωm * Mmat).trace * (Ωm * Mmat).trace) := by
      have hterm_l (l : Fin L) : (∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
          ∑ k : Fin L, (H_adj * Mmat * H_adjᴴ) l k * (H_adj * Mmat * H_adjᴴ) k l
          ∂apRisChannelConjLaw L N Ωm) =
          (L : ℂ) * (Mmat * Ωm * Mmat * Ωm).trace + (Ωm * Mmat).trace * (Ωm * Mmat).trace := by
        rw [integral_finsetSum _ fun k _ ↦ integrable_quad_entry_mul_apRis L N Ωm Mmat Mmat l k k l]
        simp_rw [integral_quad_entry_mul_diag L N hΩ Mmat Mmat l]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ l]
        simp
      simp_rw [hterm_l]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_val, Matrix.trace_mul_comm Ωm Mmat, trace_effectiveCascadedCov_comm Θ Ωm Ψj,
      trace_effectiveCascadedCov_sq_comm Θ Ωm Ψj]
    have him : (effectiveCascadedCov Θ Ωm Ψj).trace.im = 0 :=
      effectiveCascadedCov_trace_im_eq_zero hΩ.isHermitian hΨ.isHermitian Θ
    simp [Complex.add_re, Complex.mul_re, him, sq]
  rw [ht1, trace_effectiveCascadedCov_comm Θ Ωm Ψj, trace_effectiveCascadedCov_sq_comm Θ Ωm Ψj]
  ring

/-- **Appendix A Direct-Cascaded Product Moment Component** (`eq:Ex_2ad`):
`∫ p, 2 * (‖h_{mj}^E‖² * ‖H_mᴴ Θ z_j‖²) ∂euChannelProductLaw =
2 * L ^ 2 * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re`
(preserving the factor `2` omitted on the right-hand side of `eq:Ex_2ad` in
`arXiv:2402.00646v1`). -/
theorem integral_two_mul_direct_cascaded_normSq (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        2 * (channelNormSq p.1 * channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      2 * (L : ℝ) ^ 2 * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re := by
  rw [euChannelProductLaw_def, euDirectChannelLaw_def, integral_const_mul,
    integral_prod_mul (μ := properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1))
      (ν := (apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj))
      (fun h : Fin L → ℂ ↦ channelNormSq h)
      (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2))),
    integral_channelNormSq_properComplexGaussian L (posSemidef_smul_one L hβ),
    integral_cascaded_normSq L N hΩ hΨ Θ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, show ((βmjE : ℂ) * (L : ℂ)).re = βmjE * (L : ℝ) by norm_cast]
  ring

private lemma euAggregatedChannel_normSq_sq_decomp {L N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hE : Fin L → ℂ) (H_adj : Matrix (Fin L) (Fin N) ℂ) (z : Fin N → ℂ) :
    let a := channelNormSq hE
    let b := star hE ⬝ᵥ (H_adj *ᵥ (Θ *ᵥ z))
    let d := channelNormSq (H_adj *ᵥ (Θ *ᵥ z))
    channelNormSq (euAggregatedChannel Θ hE H_adj z) ^ 2 =
      (a ^ 2 + 2 * ‖b‖ ^ 2 + d ^ 2 + 2 * (a * d)) +
        (2 * (b * b).re + 4 * (a + d) * b.re) := by
  intro a b d
  have hnorm : channelNormSq (euAggregatedChannel Θ hE H_adj z) = a + d + 2 * b.re := by
    simp only [a, b, d, channelNormSq_def, euAggregatedChannel_apply, dotProduct, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm, show (b * b).re = b.re ^ 2 - b.im ^ 2 by simp [Complex.mul_re, sq],
    show ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  ring

private lemma integral_b_sq_euChannel_eq_zero (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) * (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))))
      (euChannelProductLaw L N βmjE Ωm Ψj) ∧
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) * (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))
        ∂euChannelProductLaw L N βmjE Ωm Ψj = 0 := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1)
  let μ₂ := (apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)
  have hexp : (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) * (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))) =
      fun p ↦ ∑ l₁ : Fin L, ∑ l₂ : Fin L, (star ((p.1 l₁ - 0) * (p.1 l₂ - 0))) *
        ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₁ * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂) := by
    funext p
    simp only [dotProduct, Pi.star_apply, star_mul', sub_zero, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint (l₁ l₂ : Fin L) :
      Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        (star ((p.1 l₁ - 0) * (p.1 l₂ - 0))) *
          ((p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₁ * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l₂)) (μ₁.prod μ₂) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_mul_sub_properComplexGaussianMeasure 0 _ l₁ l₂)).mul_prod
      ((memLp_cascaded_coord_apply L N Θ Ωm Ψj l₁ 2 (by simp)).integrable_mul
        (memLp_cascaded_coord_apply L N Θ Ωm Ψj l₂ 2 (by simp)))
  rw [euChannelProductLaw_def, euDirectChannelLaw_def]
  change Integrable _ (μ₁.prod μ₂) ∧ ∫ p, _ ∂μ₁.prod μ₂ = 0
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint l₁ l₂, ?_⟩
  rw [integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint l₁ l₂]
  refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
  rw [integral_finsetSum _ fun l₂ _ ↦ hint l₁ l₂]
  refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
  rw [integral_prod_mul (μ := μ₁) (ν := μ₂)
    (fun h : Fin L → ℂ ↦ star ((h l₁ - 0) * (h l₂ - 0)))
    (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * (r.1 *ᵥ (Θ *ᵥ r.2)) l₂)]
  have hz : ∫ h : Fin L → ℂ, star ((h l₁ - 0) * (h l₂ - 0)) ∂μ₁ = 0 := by
    have hc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (integrable_mul_sub_properComplexGaussianMeasure 0 ((βmjE : ℂ) • 1) l₁ l₂)
    have h0 := integral_mul_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
      (posSemidef_smul_one L hβ) l₁ l₂
    change ∫ h : Fin L → ℂ, (Complex.conjCLE.toContinuousLinearMap)
        ((h l₁ - (0 : Fin L → ℂ) l₁) * (h l₂ - (0 : Fin L → ℂ) l₂)) ∂μ₁ = 0
    rw [hc]
    change star (∫ h : Fin L → ℂ, (h l₁ - (0 : Fin L → ℂ) l₁) * (h l₂ - (0 : Fin L → ℂ) l₂)
        ∂μ₁) = 0
    rw [h0, star_zero]
  rw [hz, zero_mul]

private lemma integral_odd_cross_euChannel_eq_zero (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      ((channelNormSq p.1 : ℂ) + (channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ)) *
        (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))))
      (euChannelProductLaw L N βmjE Ωm Ψj) ∧
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        ((channelNormSq p.1 : ℂ) + (channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ)) *
          (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))
        ∂euChannelProductLaw L N βmjE Ωm Ψj = 0 := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1)
  let μ₂ := (apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)
  have hexp : (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      ((channelNormSq p.1 : ℂ) + (channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ)) *
        (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))) =
      fun p ↦ (∑ l : Fin L, ((channelNormSq p.1 : ℂ) * star (p.1 l)) *
          (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l) +
        (∑ l : Fin L, star (p.1 l) *
          ((channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l)) := by
    funext p
    simp only [dotProduct, Pi.star_apply, add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint1 (l : Fin L) :
      Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        ((channelNormSq p.1 : ℂ) * star (p.1 l)) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l) (μ₁.prod μ₂) := by
    have h1 : Integrable (fun h : Fin L → ℂ ↦ (channelNormSq h : ℂ) * star (h l)) μ₁ := by
      rw [funext fun h : Fin L → ℂ ↦ show (channelNormSq h : ℂ) * star (h l) =
        ∑ k : Fin L, star (h k) * h k * star (h l) * 1 by
        rw [ofReal_channelNormSq_eq_dotProduct]; simp [dotProduct, Finset.sum_mul, mul_assoc]]
      exact integrable_finsetSum _ fun k _ ↦ integrable_mul_four_of_memLp_four
        (memLp_apply_properComplexGaussianMeasure 0 _ k 4 (by simp)).star
        (memLp_apply_properComplexGaussianMeasure 0 _ k 4 (by simp))
        (memLp_apply_properComplexGaussianMeasure 0 _ l 4 (by simp)).star (memLp_const 1)
    exact h1.mul_prod (integrable_cascaded_coord_apply L N Θ Ωm Ψj l)
  have hint2 (l : Fin L) :
      Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        star (p.1 l) *
          ((channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l))
        (μ₁.prod μ₂) := by
    have h2 : Integrable (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        (channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) : ℂ) * (r.1 *ᵥ (Θ *ᵥ r.2)) l) μ₂ := by
      rw [funext fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        show (channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) : ℂ) * (r.1 *ᵥ (Θ *ᵥ r.2)) l =
          ∑ k : Fin L, star ((r.1 *ᵥ (Θ *ᵥ r.2)) k) * (r.1 *ᵥ (Θ *ᵥ r.2)) k *
            (r.1 *ᵥ (Θ *ᵥ r.2)) l * 1 by
        rw [ofReal_channelNormSq_eq_dotProduct]; simp [dotProduct, Finset.sum_mul, mul_assoc]]
      exact integrable_finsetSum _ fun k _ ↦ integrable_mul_four_of_memLp_four
        (memLp_cascaded_coord_apply L N Θ Ωm Ψj k 4 (by simp)).star
        (memLp_cascaded_coord_apply L N Θ Ωm Ψj k 4 (by simp))
        (memLp_cascaded_coord_apply L N Θ Ωm Ψj l 4 (by simp)) (memLp_const 1)
    exact ((memLp_apply_properComplexGaussianMeasure 0 _ l 1 (by simp)).star.integrable
      le_rfl).mul_prod h2
  rw [euChannelProductLaw_def, euDirectChannelLaw_def]
  change Integrable _ (μ₁.prod μ₂) ∧ ∫ p, _ ∂μ₁.prod μ₂ = 0
  rw [hexp]
  have hs1 := integrable_finsetSum Finset.univ fun l _ ↦ hint1 l
  have hs2 := integrable_finsetSum Finset.univ fun l _ ↦ hint2 l
  refine ⟨hs1.add hs2, ?_⟩
  rw [integral_add hs1 hs2, integral_finsetSum _ fun l _ ↦ hint1 l,
    integral_finsetSum _ fun l _ ↦ hint2 l]
  have hz1 : (∑ l : Fin L, ∫ p, ((channelNormSq p.1 : ℂ) * star (p.1 l)) *
      (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l ∂μ₁.prod μ₂) = 0 := Finset.sum_eq_zero fun l _ ↦ by
    rw [integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun h : Fin L → ℂ ↦ (channelNormSq h : ℂ) * star (h l))
      (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l),
      integral_cascaded_coord_apply L N Θ Ωm Ψj l, mul_zero]
  have hz2 : (∑ l : Fin L, ∫ p, star (p.1 l) *
      ((channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ) * (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) l)
      ∂μ₁.prod μ₂) = 0 := Finset.sum_eq_zero fun l _ ↦ by
    rw [integral_prod_mul (μ := μ₁) (ν := μ₂) (fun h : Fin L → ℂ ↦ star (h l))
      (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        (channelNormSq (r.1 *ᵥ (Θ *ᵥ r.2)) : ℂ) * (r.1 *ᵥ (Θ *ᵥ r.2)) l)]
    have hstar0 : ∫ h : Fin L → ℂ, star (h l) ∂μ₁ = 0 := by
      simpa [μ₁, integral_apply_properComplexGaussianMeasure_zero] using
        Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          ((memLp_apply_properComplexGaussianMeasure 0 ((βmjE : ℂ) • 1) l 1 (by simp)).integrable
            le_rfl)
    rw [hstar0, zero_mul]
  rw [hz1, hz2, add_zero]

/-- **Fourth-Order Moment of the Aggregated BD-RIS AP-to-EU Channel** (Lemma 1, Eq. (4b),
`eq:2ndand4thmoment` and `eq:Ex_gmjue4`): for `0 ≤ βmjE`, `Ωm.PosSemidef`, and `Ψj.PosSemidef`,
`∫ p, ‖g_{mj}^E‖⁴ ∂euChannelProductLaw =
L * (L + 1) * (effectiveEuGain βmjE Θ Ωm Ψj ^ 2 + (effectiveCascadedCov Θ Ωm Ψj ^ 2).trace.re)`
and the integrand is Bochner integrable. -/
theorem integrable_and_integral_channelNormSq_sq_euAggregatedChannel (L N : ℕ)
    {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ^ 2)
      (euChannelProductLaw L N βmjE Ωm Ψj) ∧
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ^ 2
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      (L : ℝ) * ((L : ℝ) + 1) *
        (effectiveEuGain βmjE Θ Ωm Ψj ^ 2 +
          (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
  let μ := euChannelProductLaw L N βmjE Ωm Ψj
  let f_a2 := fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ channelNormSq p.1 ^ 2
  let f_b2 := fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    2 * ‖star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))‖ ^ 2
  let f_d2 := fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) ^ 2
  let f_2ad := fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    2 * (channelNormSq p.1 * channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))
  let f_bsq := fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    2 * ((star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) * (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))).re
  let f_odd := fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
    4 * (((channelNormSq p.1 : ℂ) + (channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ)) *
      (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))).re
  have hdec : (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ^ 2) =
      fun p ↦ ((f_a2 p + f_b2 p) + (f_d2 p + f_2ad p)) + (f_bsq p + f_odd p) := by
    funext p; have hd := euAggregatedChannel_normSq_sq_decomp Θ p.1 p.2.1 p.2.2
    have hre : (((channelNormSq p.1 : ℂ) + (channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2)) : ℂ)) *
        (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2)))).re =
        (channelNormSq p.1 + channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2))) *
          (star p.1 ⬝ᵥ (p.2.1 *ᵥ (Θ *ᵥ p.2.2))).re := by
      rw [← Complex.ofReal_add, Complex.re_ofReal_mul]
    dsimp only [f_a2, f_b2, f_d2, f_2ad, f_bsq, f_odd]; rw [hd, hre]; ring
  have hint_a2 : Integrable f_a2 μ := by
    rw [show μ = _ by exact euChannelProductLaw_def L N βmjE Ωm Ψj, euDirectChannelLaw_def]
    exact (integrable_channelNormSq_sq_properComplexGaussian L _).comp_fst _
  have hint_b2 : Integrable f_b2 μ := (integrable_cross_inner_normSq L N βmjE Θ Ωm Ψj).const_mul 2
  have hint_d2 : Integrable f_d2 μ := by
    rw [show μ = _ by exact euChannelProductLaw_def L N βmjE Ωm Ψj]
    exact (integrable_cascaded_normSq_sq_prod L N Θ Ωm Ψj).comp_snd _
  have hint_2ad : Integrable f_2ad μ := by
    rw [show μ = _ by exact euChannelProductLaw_def L N βmjE Ωm Ψj, euDirectChannelLaw_def]
    exact ((integrable_channelNormSq_properComplexGaussian L _).mul_prod
      (integrable_cascaded_normSq L N Θ Ωm Ψj)).const_mul 2
  obtain ⟨hint_bsq_c, hbsq_zero⟩ := integral_b_sq_euChannel_eq_zero L N hβ Θ Ωm Ψj
  obtain ⟨hint_odd_c, hodd_zero⟩ := integral_odd_cross_euChannel_eq_zero L N βmjE Θ Ωm Ψj
  have hint_bsq : Integrable f_bsq μ := (Complex.reCLM.integrable_comp hint_bsq_c).const_mul 2
  have hint_odd : Integrable f_odd μ := (Complex.reCLM.integrable_comp hint_odd_c).const_mul 4
  have hint_ab : Integrable (fun p ↦ f_a2 p + f_b2 p) μ := hint_a2.add hint_b2
  have hint_dd : Integrable (fun p ↦ f_d2 p + f_2ad p) μ := hint_d2.add hint_2ad
  have hint_abdd : Integrable (fun p ↦ (f_a2 p + f_b2 p) + (f_d2 p + f_2ad p)) μ :=
    hint_ab.add hint_dd
  have hint_rem : Integrable (fun p ↦ f_bsq p + f_odd p) μ := hint_bsq.add hint_odd
  change Integrable _ μ ∧ ∫ p, channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ^ 2 ∂μ = _
  rw [hdec]
  refine ⟨hint_abdd.add hint_rem, ?_⟩
  rw [integral_add hint_abdd hint_rem, integral_add hint_ab hint_dd,
    integral_add hint_a2 hint_b2, integral_add hint_d2 hint_2ad, integral_add hint_bsq hint_odd]
  have hrem1 : (∫ p, f_bsq p ∂μ) = 0 := by
    dsimp only [f_bsq]; rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hint_bsq_c,
      RCLike.re_eq_complex_re, hbsq_zero, Complex.zero_re, mul_zero]
  have hrem2 : (∫ p, f_odd p ∂μ) = 0 := by
    dsimp only [f_odd]; rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hint_odd_c,
      RCLike.re_eq_complex_re, hodd_zero, Complex.zero_re, mul_zero]
  have hb2_val : (∫ p, f_b2 p ∂μ) =
      2 * ((L : ℝ) * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
    dsimp only [f_b2]; rw [integral_const_mul]
    exact congrArg (2 * ·) (integral_cross_inner_normSq L N hβ hΩ hΨ Θ)
  rw [hrem1, hrem2, add_zero, add_zero, hb2_val]
  dsimp only [f_a2, f_d2, f_2ad, μ]
  rw [integral_direct_normSq_sq L N hβ Ωm Ψj, integral_cascaded_normSq_sq L N βmjE hΩ hΨ Θ,
    integral_two_mul_direct_cascaded_normSq L N hβ hΩ hΨ Θ, effectiveEuGain_def]
  ring

/-- `channelNormSq (euAggregatedChannel Θ hE H_adj z) ^ 2` is integrable under
`euChannelProductLaw L N βmjE Ωm Ψj`. -/
theorem integrable_channelNormSq_sq_euAggregatedChannel (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ^ 2)
      (euChannelProductLaw L N βmjE Ωm Ψj) :=
  (integrable_and_integral_channelNormSq_sq_euAggregatedChannel L N hβ hΩ hΨ Θ).1

/-- **Fourth-Order Moment of the Aggregated BD-RIS AP-to-EU Channel** (Lemma 1, Eq. (4b),
`eq:2ndand4thmoment` and `eq:Ex_gmjue4`): for `0 ≤ βmjE`, `Ωm.PosSemidef`, and `Ψj.PosSemidef`,
`∫ p, ‖g_{mj}^E‖⁴ ∂euChannelProductLaw =
L * (L + 1) * (effectiveEuGain βmjE Θ Ωm Ψj ^ 2 + (effectiveCascadedCov Θ Ωm Ψj ^ 2).trace.re)`. -/
theorem integral_channelNormSq_sq_euAggregatedChannel (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        channelNormSq (euAggregatedChannel Θ p.1 p.2.1 p.2.2) ^ 2
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      (L : ℝ) * ((L : ℝ) + 1) *
        (effectiveEuGain βmjE Θ Ωm Ψj ^ 2 +
          (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) :=
  (integrable_and_integral_channelNormSq_sq_euAggregatedChannel L N hβ hΩ hΨ Θ).2

end Papers.arxiv_2402_00646
