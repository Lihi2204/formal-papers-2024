module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v2),
   https://arxiv.org/abs/2406.06514v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2406_06514.CertificateControl
public import Papers.arxiv_2406_06514.PosteriorAnalysis

import Papers.arxiv_2406_06514.CompoundKernels

/-!
# Affine Posterior Factorizations and Robust SOCP Bridges

Formalization of Appendix B.2 and the kernel/RF second-order cone
program instantiation of Appendix D.1 of `arXiv:2406.06514v2`
(*Random Features Approximation for Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024)
under standard Lean axioms:

1. **Affine Dense (AD) kernel posterior factorizations (`adk*`)**:
   `adkTrainMatrix`, `adkMeanFactor`, `adkVarMatrix`, `adkStdMatrix`, exact affine mean and
   quadratic variance identities, homogeneity-plus-continuity PSD theorem for `adkVarMatrix`,
   Euclidean norm SOCP representation `gpPosteriorStd (adKernel κ) s reg (x, u) = ‖Ω_ADK y‖₂`,
   and `blrCcfSocpFeasible` closed convexity and unique minimum-norm control optimality.
2. **Affine Dot Product (ADP) kernel posterior factorizations (`adp*`)**:
   `adpTrainMatrix`, `adpMeanFactor`, `adpVarMatrix`, `adpStdMatrix`, mean/variance/PSD/SOCP
   identities, and `blrCcfSocpFeasible` bridge.
3. **Random-feature ADP and AD posterior factorizations (`adpRf*`, `adRf*`)**:
   `adpStateMatrix`, `adpRfMeanFactor`, `adpRfVarMatrix`, `adpRfStdMatrix`, `adStateMatrix`,
   `adRfMeanFactor`, `adRfVarMatrix`, `adRfStdMatrix`, exact linear/quadratic/SOCP factorizations
   with the corrected single-`λ_N` variance matrix, and `rfCcfSocpFeasible` unique optimality.

## Main declarations

* `Papers.arxiv_2406_06514.adkTrainMatrix`, `Papers.arxiv_2406_06514.adkMeanFactor`,
  `Papers.arxiv_2406_06514.adkVarMatrix`, `Papers.arxiv_2406_06514.adkStdMatrix`,
  `Papers.arxiv_2406_06514.gpPosteriorMean_adKernel_eq_inner`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_adKernel_eq_quad`,
  `Papers.arxiv_2406_06514.adkVarMatrix_posSemidef`,
  `Papers.arxiv_2406_06514.gpPosteriorStd_adKernel_eq_norm`,
  `Papers.arxiv_2406_06514.existsUnique_minNorm_blrCcfSocp_adKernel`.
* `Papers.arxiv_2406_06514.adpTrainMatrix`, `Papers.arxiv_2406_06514.adpMeanFactor`,
  `Papers.arxiv_2406_06514.adpVarMatrix`, `Papers.arxiv_2406_06514.adpStdMatrix`,
  `Papers.arxiv_2406_06514.gpPosteriorMean_adpKernel_eq_inner`,
  `Papers.arxiv_2406_06514.gpPosteriorVar_adpKernel_eq_quad`,
  `Papers.arxiv_2406_06514.adpVarMatrix_posSemidef`,
  `Papers.arxiv_2406_06514.gpPosteriorStd_adpKernel_eq_norm`,
  `Papers.arxiv_2406_06514.existsUnique_minNorm_blrCcfSocp_adpKernel`.
* `Papers.arxiv_2406_06514.adpStateMatrix`, `Papers.arxiv_2406_06514.adpRfMeanFactor`,
  `Papers.arxiv_2406_06514.adpRfVarMatrix`, `Papers.arxiv_2406_06514.adpRfStdMatrix`,
  `Papers.arxiv_2406_06514.rfPosteriorMean_adpBasis_eq_inner`,
  `Papers.arxiv_2406_06514.rfPosteriorVar_adpBasis_eq_quad`,
  `Papers.arxiv_2406_06514.adpRfVarMatrix_posSemidef`,
  `Papers.arxiv_2406_06514.rfPosteriorStd_adpBasis_eq_norm`,
  `Papers.arxiv_2406_06514.existsUnique_minNorm_rfCcfSocp_adpBasis`.
* `Papers.arxiv_2406_06514.adStateMatrix`, `Papers.arxiv_2406_06514.adRfMeanFactor`,
  `Papers.arxiv_2406_06514.adRfVarMatrix`, `Papers.arxiv_2406_06514.adRfStdMatrix`,
  `Papers.arxiv_2406_06514.rfPosteriorMean_adBasis_eq_inner`,
  `Papers.arxiv_2406_06514.rfPosteriorVar_adBasis_eq_quad`,
  `Papers.arxiv_2406_06514.adRfVarMatrix_posSemidef`,
  `Papers.arxiv_2406_06514.rfPosteriorStd_adBasis_eq_norm`,
  `Papers.arxiv_2406_06514.existsUnique_minNorm_rfCcfSocp_adBasis`,
  `Papers.arxiv_2406_06514.affinePosteriors_joint_domain_inhabited`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v2`), Appendix B.2
  (`affinenessinu`) and Appendix D.1 (`sec:BLR-SOCP`).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Finset InnerProductSpace Matrix Real
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2406_06514

/-! ### 1. Matrix Quadratic Form, Homogeneity-Continuity PSD, and CFC Square-Root Helpers -/

section Helpers

private lemma dotProduct_mulVec_mulVec {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (v w : Fin q → ℝ) :
    dotProduct (T *ᵥ v) (B *ᵥ (T *ᵥ w)) = dotProduct v ((Tᵀ * B * T) *ᵥ w) := by
  calc
    dotProduct (T *ᵥ v) (B *ᵥ (T *ᵥ w))
        = dotProduct (Tᵀ *ᵥ (B *ᵥ (T *ᵥ w))) v := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct v ((Tᵀ * B * T) *ᵥ w) := by
          rw [dotProduct_comm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma isSymm_transpose_mul_symm_mul {p q : ℕ}
    (T : Matrix (Fin p) (Fin q) ℝ) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    (Tᵀ * B * T).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hB.eq, Matrix.mul_assoc]

private lemma gram_add_smul_isSymm_of_symm {S : Type*} {N : ℕ} {k : S → S → ℝ}
    (hk : ∀ a b, k a b = k b a) (s : Fin N → S) (reg : ℝ) :
    (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := by
  ext i j
  simp [hk (s j) (s i), Matrix.one_apply, eq_comm]

private lemma inv_isSymm_of_isSymm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]

private lemma dotProduct_inv_symm_mulVec {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (z w : Fin N → ℝ) :
    dotProduct z (M⁻¹ *ᵥ w) = dotProduct (M⁻¹ *ᵥ z) w := by
  have hMinv : M⁻¹ᵀ = M⁻¹ := (inv_isSymm_of_isSymm hM).eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMinv]

private lemma posSemidef_of_dotProduct_augControl {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hG : G.IsSymm)
    (hquad : ∀ u : EuclideanSpace ℝ (Fin m),
      0 ≤ dotProduct (augControl u).ofLp (G *ᵥ (augControl u).ofLp)) :
    G.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hG)
    fun v ↦ ?_
  rw [star_trivial]
  by_cases hv : v (Fin.last m) = 0
  · let e : Fin (m + 1) → ℝ := Pi.single (Fin.last m) 1
    let A : ℝ := dotProduct v (G *ᵥ v)
    let B : ℝ := dotProduct e (G *ᵥ v)
    let C : ℝ := dotProduct e (G *ᵥ e)
    have hpoly : ∀ t : ℝ, t ≠ 0 → 0 ≤ A + 2 * B * t + C * t ^ 2 := fun t ht ↦ by
      let u : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun i : Fin m ↦ v (Fin.castSucc i) / t)
      have hw : v + t • e = t • (augControl u).ofLp := by
        ext i
        induction i using Fin.lastCases with
        | last => simp [e, hv]
        | cast j =>
          have hej : e (Fin.castSucc j) = 0 := by simp [e, Fin.castSucc_ne_last]
          simp [hej, u, mul_div_cancel₀ _ ht]
      have hpos : 0 ≤ dotProduct (v + t • e) (G *ᵥ (v + t • e)) := by
        rw [hw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc]
        exact mul_nonneg (mul_self_nonneg t) (hquad u)
      have hsym : dotProduct v (G *ᵥ e) = B := by
        dsimp only [B]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq, dotProduct_comm]
      have hexp : dotProduct (v + t • e) (G *ᵥ (v + t • e)) = A + 2 * B * t + C * t ^ 2 := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
        dsimp only [A, B, C]
        ring
      linarith
    by_contra hneg
    push Not at hneg
    set M : ℝ := |B| + |C| + 1
    have hM : 0 < M := by positivity
    let t : ℝ := min (1 / 2) ((-A) / (4 * M))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) (by positivity))
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ (-A) / (4 * M) := min_le_right _ _
    have ht_sq : t ^ 2 ≤ t := by nlinarith
    have hquad_pos := hpoly t ht_pos.ne'
    have hBt : 2 * B * t ≤ 2 * |B| * t := by
      have := mul_le_mul_of_nonneg_right (le_abs_self B) ht_pos.le
      linarith
    have hCt : C * t ^ 2 ≤ |C| * t := by
      calc C * t ^ 2 ≤ |C| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)
        _ ≤ |C| * t := mul_le_mul_of_nonneg_left ht_sq (abs_nonneg C)
    have hsum_le : 2 * |B| * t + |C| * t ≤ 2 * M * t := by
      have hB1 : |B| ≤ M := by dsimp [M]; linarith [abs_nonneg C]
      have hC1 : |C| ≤ M := by dsimp [M]; linarith [abs_nonneg B]
      nlinarith
    have hMt : 2 * M * t ≤ (-A) / 2 := by
      have h4M : 4 * M * t ≤ -A := (le_div_iff₀' (by positivity)).mp ht_le2
      linarith
    linarith
  · let c : ℝ := v (Fin.last m)
    let u : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ v (Fin.castSucc i) / c)
    have hv_eq : v = c • (augControl u).ofLp := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [c]
      | cast j =>
        change v (Fin.castSucc j) = c * (augControl u).ofLp (Fin.castSucc j)
        rw [augControl_castSucc]
        dsimp only [u]
        exact (mul_div_cancel₀ _ hv).symm
    rw [hv_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg c) (hquad u)

private lemma norm_cfcSqrt_mulVec_eq {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (hG : G.PosSemidef)
    (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 (CFC.sqrt G *ᵥ v)‖ = Real.sqrt (dotProduct v (G *ᵥ v)) := by
  let Ω : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt G
  have hΩ_psd : Ω.PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hΩT : Ωᵀ = Ω := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hΩ_psd.isHermitian.eq
  have hΩ_sq : Ω * Ω = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hsq : ‖WithLp.toLp 2 (Ω *ᵥ v)‖ ^ 2 = dotProduct v (G *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc (∑ i : Fin p, (Ω *ᵥ v) i ^ 2)
        = dotProduct (Ω *ᵥ v) (Ω *ᵥ v) := by
          simp only [dotProduct, sq]
      _ = dotProduct v (Ωᵀ *ᵥ (Ω *ᵥ v)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            dotProduct_comm]
      _ = dotProduct v ((Ω * Ω) *ᵥ v) := by
          rw [hΩT, Matrix.mulVec_mulVec]
      _ = dotProduct v (G *ᵥ v) := by rw [hΩ_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma inner_toLp_mulVec_augControl {m p : ℕ} (w : Fin p → ℝ)
    (T : Matrix (Fin p) (Fin (m + 1)) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 (Tᵀ *ᵥ w), augControl u⟫_ℝ = dotProduct w (T *ᵥ (augControl u).ofLp) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hdot : dotProduct (Tᵀ *ᵥ w) (augControl u).ofLp =
      dotProduct w (T *ᵥ (augControl u).ofLp) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  simpa only [dotProduct, mul_comm] using hdot

private lemma posSemidef_smul_transpose_mul_inv_mul {N p q : ℕ}
    (Φ : Matrix (Fin N) (Fin q) ℝ) (T : Matrix (Fin q) (Fin p) ℝ)
    {reg : ℝ} (hreg : 0 ≤ reg) :
    (reg • (Tᵀ * (Φᵀ * Φ + reg • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ * T)).PosSemidef := by
  rcases hreg.eq_or_lt with rfl | hreg_pos
  · rw [zero_smul]
    exact Matrix.PosSemidef.zero
  · have hΦ : (Φᵀ * Φ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self Φ
    have hA : (Φᵀ * Φ + reg • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
      posDef_gram_add_smul_one hΦ hreg_pos
    have hAinv : ((Φᵀ * Φ + reg • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹).PosSemidef :=
      hA.inv.posSemidef
    have hAsymm : (Φᵀ * Φ + reg • (1 : Matrix (Fin q) (Fin q) ℝ)).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hTsymm : (Tᵀ * (Φᵀ * Φ + reg • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ * T).IsSymm :=
      isSymm_transpose_mul_symm_mul T (inv_isSymm_of_isSymm hAsymm)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hTsymm.smul reg)) fun v ↦ ?_
    rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← dotProduct_mulVec_mulVec]
    exact mul_nonneg hreg_pos.le (by
      simpa only [star_trivial] using hAinv.dotProduct_mulVec_nonneg (T *ᵥ v))

end Helpers

/-! ### 2. Affine Dense (AD) Kernel Posterior Factorization -/

section AffineDenseKernelPosterior

/-- Training cross-kernel factor matrix
`k_train = blkdiag(y₁ᵀ, …, y_Nᵀ) [M(x₁, x)ᵀ … M(x_N, x)ᵀ]ᵀ` in `Matrix (Fin N) (Fin (m + 1)) ℝ`
for the AD kernel (`affinenessinu`). -/
def adkTrainMatrix {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (x : V) :
    Matrix (Fin N) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∑ l : Fin (m + 1), (augControl (s i).2).ofLp l * adKernelMatrix κ (s i).1 x l j

/-- Entrywise evaluation of `adkTrainMatrix`. -/
@[simp, grind =]
lemma adkTrainMatrix_apply {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (x : V) (i : Fin N) (j : Fin (m + 1)) :
    adkTrainMatrix κ s x i j =
      ∑ l : Fin (m + 1), (augControl (s i).2).ofLp l * adKernelMatrix κ (s i).1 x l j :=
  rfl

private lemma adkTrainMatrix_mulVec {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (x : V) (u : EuclideanSpace ℝ (Fin m)) :
    adkTrainMatrix κ s x *ᵥ (augControl u).ofLp = kernelEvalVec (adKernel κ) s (x, u) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, adkTrainMatrix_apply, kernelEvalVec_apply, adKernel_def,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Control-affine posterior mean coefficient vector `Ξ_ADK` in
`EuclideanSpace ℝ (Fin (m + 1))` for the AD kernel (`affinenessinu`). -/
noncomputable def adkMeanFactor {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : V) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2
    ((adkTrainMatrix κ s x)ᵀ *ᵥ
      ((kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ z))

/-- Unfolding equation for `adkMeanFactor`. -/
lemma adkMeanFactor_def {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : V) :
    adkMeanFactor κ s z reg x = WithLp.toLp 2 ((adkTrainMatrix κ s x)ᵀ *ᵥ
      ((kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ z)) :=
  rfl

/-- Posterior variance quadratic-form matrix
`G_ADK(x) = M(x, x) - k_trainᵀ (K + reg • I)⁻¹ k_train` for the AD kernel (`affinenessinu`). -/
noncomputable def adkVarMatrix {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : V) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  adKernelMatrix κ x x -
    (adkTrainMatrix κ s x)ᵀ *
      (kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
      adkTrainMatrix κ s x

/-- Unfolding equation for `adkVarMatrix`. -/
lemma adkVarMatrix_def {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : V) :
    adkVarMatrix κ s reg x = adKernelMatrix κ x x - (adkTrainMatrix κ s x)ᵀ *
      (kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
      adkTrainMatrix κ s x :=
  rfl

/-- SOCP matrix square-root factor `Ω_ADK(x) = CFC.sqrt (adkVarMatrix κ s reg x)` for the AD
kernel (`affinenessinu`). -/
noncomputable def adkStdMatrix {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : V) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  CFC.sqrt (adkVarMatrix κ s reg x)

/-- Unfolding equation for `adkStdMatrix`. -/
lemma adkStdMatrix_def {V : Type*} [Sub V] {N m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : V) :
    adkStdMatrix κ s reg x = CFC.sqrt (adkVarMatrix κ s reg x) :=
  rfl

private lemma adKernel_symm_of_posSemidef {V : Type*} [AddCommGroup V] {m : ℕ}
    {κ : Fin (m + 1) → V → ℝ} (hκ : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (a b : V × EuclideanSpace ℝ (Fin m)) :
    adKernel κ a b = adKernel κ b a := by
  simp only [adKernel_def, dotProduct, mulVec, adKernelMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have heven : κ i (a.1 - b.1) = κ i (b.1 - a.1) := by
      simpa only [neg_sub] using ((hκ i).sub_neg_eq (a.1 - b.1)).symm
    simp only [↓reduceIte, add_zero, heven]
    ring
  · simp only [hij, Ne.symm hij, ↓reduceIte, zero_add]
    ring

/-- Exact control-affine factorization of `gpPosteriorMean` for the AD kernel (`affinenessinu`). -/
theorem gpPosteriorMean_adKernel_eq_inner {V : Type*} [AddCommGroup V] {N m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (hκ : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : V)
    (u : EuclideanSpace ℝ (Fin m)) :
    gpPosteriorMean (adKernel κ) s z reg (x, u) =
      ⟪adkMeanFactor κ s z reg x, augControl u⟫_ℝ := by
  let M := kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hM : M.IsSymm := gram_add_smul_isSymm_of_symm (adKernel_symm_of_posSemidef hκ) s reg
  rw [gpPosteriorMean_def, adkMeanFactor_def, inner_toLp_mulVec_augControl,
    adkTrainMatrix_mulVec]
  exact dotProduct_inv_symm_mulVec hM z (kernelEvalVec (adKernel κ) s (x, u))

/-- Exact quadratic-form factorization of `gpPosteriorVar` for the AD kernel (`affinenessinu`). -/
theorem gpPosteriorVar_adKernel_eq_quad {V : Type*} [Sub V] {N m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : V)
    (u : EuclideanSpace ℝ (Fin m)) :
    gpPosteriorVar (adKernel κ) s reg (x, u) =
      dotProduct (augControl u).ofLp (adkVarMatrix κ s reg x *ᵥ (augControl u).ofLp) := by
  let M := kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  rw [gpPosteriorVar_def, adKernel_def, ← adkTrainMatrix_mulVec κ s x u,
    dotProduct_mulVec_mulVec (adkTrainMatrix κ s x) M⁻¹ (augControl u).ofLp (augControl u).ofLp,
    ← dotProduct_sub, ← Matrix.sub_mulVec, adkVarMatrix_def]

/-- Symmetry of the AD kernel posterior variance matrix `adkVarMatrix κ s reg x`. -/
theorem adkVarMatrix_isSymm {V : Type*} [AddCommGroup V] {N m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (hκ : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : V) :
    (adkVarMatrix κ s reg x).IsSymm := by
  have hdiag : (adKernelMatrix κ x x).IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, mul_comm]
  have hM : (kernelGramMatrix (adKernel κ) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm :=
    gram_add_smul_isSymm_of_symm (adKernel_symm_of_posSemidef hκ) s reg
  have hMinv := inv_isSymm_of_isSymm hM
  rw [adkVarMatrix_def]
  exact Matrix.IsSymm.sub hdiag (isSymm_transpose_mul_symm_mul (adkTrainMatrix κ s x) hMinv)

/-- Positive semidefiniteness of `adkVarMatrix κ s reg x` for `0 < reg` and normalized PSD
shift-invariant kernels (`affinenessinu`). -/
theorem adkVarMatrix_posSemidef {V : Type*} [AddCommGroup V] {N m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (hκ : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (hnorm : ∀ i, κ i 0 = 1) (s : Fin N → V × EuclideanSpace ℝ (Fin m)) {reg : ℝ}
    (hreg : 0 < reg) (x : V) :
    (adkVarMatrix κ s reg x).PosSemidef := by
  refine posSemidef_of_dotProduct_augControl _ (adkVarMatrix_isSymm κ hκ s reg x) fun u ↦ ?_
  rw [← gpPosteriorVar_adKernel_eq_quad]
  exact gpPosteriorVar_nonneg (posSemidef_adKernel κ hκ hnorm) s hreg (x, u)

/-- Exact second-order cone Euclidean norm representation
`gpPosteriorStd (adKernel κ) s reg (x, u) = ‖Ω_ADK(x) [uᵀ, 1]ᵀ‖₂` (`affinenessinu`). -/
theorem gpPosteriorStd_adKernel_eq_norm {V : Type*} [AddCommGroup V] {N m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (hκ : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (hnorm : ∀ i, κ i 0 = 1) (s : Fin N → V × EuclideanSpace ℝ (Fin m)) {reg : ℝ}
    (hreg : 0 < reg) (x : V) (u : EuclideanSpace ℝ (Fin m)) :
    gpPosteriorStd (adKernel κ) s reg (x, u) =
      ‖WithLp.toLp 2 (adkStdMatrix κ s reg x *ᵥ (augControl u).ofLp)‖ := by
  rw [gpPosteriorStd_def, gpPosteriorVar_adKernel_eq_quad, adkStdMatrix_def,
    norm_cfcSqrt_mulVec_eq _ (adkVarMatrix_posSemidef κ hκ hnorm s hreg x)]

/-- Unique minimum-norm optimal control for the AD-kernel `BLR-CCF-SOCP` (`sec:BLR-SOCP`). -/
theorem existsUnique_minNorm_blrCcfSocp_adKernel {V : Type*} [AddCommGroup V] {N m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (hκ : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (hnorm : ∀ i, κ i 0 = 1) (s : Fin N → V × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    {reg : ℝ} (hreg : 0 < reg) (x : V) (β αCx : ℝ) (hβ : 0 ≤ β)
    (hne : (blrCcfSocpFeasible (fun u ↦ gpPosteriorMean (adKernel κ) s z reg (x, u))
      (fun u ↦ gpPosteriorStd (adKernel κ) s reg (x, u)) β αCx).Nonempty) :
    ∃! uStar,
      uStar ∈ blrCcfSocpFeasible (fun u ↦ gpPosteriorMean (adKernel κ) s z reg (x, u))
        (fun u ↦ gpPosteriorStd (adKernel κ) s reg (x, u)) β αCx ∧
      IsMinOn (fun u ↦ ‖u‖ ^ 2)
        (blrCcfSocpFeasible (fun u ↦ gpPosteriorMean (adKernel κ) s z reg (x, u))
          (fun u ↦ gpPosteriorStd (adKernel κ) s reg (x, u)) β αCx) uStar :=
  existsUnique_minNorm_blrCcfSocp _ _ β αCx
    (gpPosteriorMean_adKernel_eq_inner κ hκ s z reg x)
    (gpPosteriorStd_adKernel_eq_norm κ hκ hnorm s hreg x) hβ hne

end AffineDenseKernelPosterior

/-! ### 3. Affine Dot Product (ADP) Kernel Posterior Factorization -/

section AffineDotProductKernelPosterior

/-- Training cross-kernel factor matrix `k_train` in `Matrix (Fin N) (Fin (m + 1)) ℝ` for the
ADP kernel, with entry `(i, j) = (augControl uᵢ)ⱼ * kⱼ(xᵢ, x)`. -/
def adpTrainMatrix {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (x : X) :
    Matrix (Fin N) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ (augControl (s i).2).ofLp j * k j (s i).1 x

/-- Entrywise evaluation of `adpTrainMatrix`. -/
@[simp, grind =]
lemma adpTrainMatrix_apply {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (x : X) (i : Fin N) (j : Fin (m + 1)) :
    adpTrainMatrix k s x i j = (augControl (s i).2).ofLp j * k j (s i).1 x :=
  rfl

private lemma adpTrainMatrix_mulVec {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (x : X) (u : EuclideanSpace ℝ (Fin m)) :
    adpTrainMatrix k s x *ᵥ (augControl u).ofLp = kernelEvalVec (adpKernel k) s (x, u) := by
  ext i
  simp [Matrix.mulVec, dotProduct, adpKernel_def]

/-- Control-affine posterior mean coefficient vector `Ξ_ADP` for the ADP kernel. -/
noncomputable def adpMeanFactor {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2
    ((adpTrainMatrix k s x)ᵀ *ᵥ
      ((kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ z))

/-- Unfolding equation for `adpMeanFactor`. -/
lemma adpMeanFactor_def {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X) :
    adpMeanFactor k s z reg x = WithLp.toLp 2 ((adpTrainMatrix k s x)ᵀ *ᵥ
      ((kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ z)) :=
  rfl

/-- Posterior variance quadratic-form matrix
`G_ADP(x) = diag(k₁(x, x), …, k_{m+1}(x, x)) - k_trainᵀ (K + reg • I)⁻¹ k_train`
for the ADP kernel. -/
noncomputable def adpVarMatrix {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (fun i : Fin (m + 1) ↦ k i x x) -
    (adpTrainMatrix k s x)ᵀ *
      (kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
      adpTrainMatrix k s x

/-- Unfolding equation for `adpVarMatrix`. -/
lemma adpVarMatrix_def {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    adpVarMatrix k s reg x = Matrix.diagonal (fun i : Fin (m + 1) ↦ k i x x) -
      (adpTrainMatrix k s x)ᵀ *
        (kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
        adpTrainMatrix k s x :=
  rfl

/-- SOCP matrix square-root factor `Ω_ADP(x) = CFC.sqrt (adpVarMatrix k s reg x)` for the ADP
kernel. -/
noncomputable def adpStdMatrix {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  CFC.sqrt (adpVarMatrix k s reg x)

/-- Unfolding equation for `adpStdMatrix`. -/
lemma adpStdMatrix_def {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    adpStdMatrix k s reg x = CFC.sqrt (adpVarMatrix k s reg x) :=
  rfl

private lemma adpKernel_symm_of_posSemidef {X : Type*} {m : ℕ} {k : Fin (m + 1) → X → X → ℝ}
    (hk : ∀ i, Matrix.PosSemidef (k i)) (a b : X × EuclideanSpace ℝ (Fin m)) :
    adpKernel k a b = adpKernel k b a := by
  simp only [adpKernel_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : k i a.1 b.1 = k i b.1 a.1 := by
    simpa only [star_trivial] using (hk i).isHermitian.apply b.1 a.1
  rw [hsym]
  ring

/-- Exact control-affine factorization of `gpPosteriorMean` for the ADP kernel. -/
theorem gpPosteriorMean_adpKernel_eq_inner {X : Type*} {N m : ℕ}
    (k : Fin (m + 1) → X → X → ℝ) (hk : ∀ i, Matrix.PosSemidef (k i))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    gpPosteriorMean (adpKernel k) s z reg (x, u) =
      ⟪adpMeanFactor k s z reg x, augControl u⟫_ℝ := by
  let M := kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hM : M.IsSymm := gram_add_smul_isSymm_of_symm (adpKernel_symm_of_posSemidef hk) s reg
  rw [gpPosteriorMean_def, adpMeanFactor_def, inner_toLp_mulVec_augControl,
    adpTrainMatrix_mulVec]
  exact dotProduct_inv_symm_mulVec hM z (kernelEvalVec (adpKernel k) s (x, u))

/-- Exact quadratic-form factorization of `gpPosteriorVar` for the ADP kernel. -/
theorem gpPosteriorVar_adpKernel_eq_quad {X : Type*} {N m : ℕ}
    (k : Fin (m + 1) → X → X → ℝ) (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    gpPosteriorVar (adpKernel k) s reg (x, u) =
      dotProduct (augControl u).ofLp (adpVarMatrix k s reg x *ᵥ (augControl u).ofLp) := by
  let M := kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hdiag : adpKernel k (x, u) (x, u) =
      dotProduct (augControl u).ofLp
        (Matrix.diagonal (fun i : Fin (m + 1) ↦ k i x x) *ᵥ (augControl u).ofLp) := by
    simp only [adpKernel_def, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [gpPosteriorVar_def, hdiag, ← adpTrainMatrix_mulVec k s x u,
    dotProduct_mulVec_mulVec (adpTrainMatrix k s x) M⁻¹ (augControl u).ofLp (augControl u).ofLp,
    ← dotProduct_sub, ← Matrix.sub_mulVec, adpVarMatrix_def]

/-- Symmetry of the ADP kernel posterior variance matrix `adpVarMatrix k s reg x`. -/
theorem adpVarMatrix_isSymm {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (hk : ∀ i, Matrix.PosSemidef (k i)) (s : Fin N → X × EuclideanSpace ℝ (Fin m))
    (reg : ℝ) (x : X) :
    (adpVarMatrix k s reg x).IsSymm := by
  have hdiag : (Matrix.diagonal (fun i : Fin (m + 1) ↦ k i x x)).IsSymm :=
    Matrix.isSymm_diagonal _
  have hM : (kernelGramMatrix (adpKernel k) s + reg • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm :=
    gram_add_smul_isSymm_of_symm (adpKernel_symm_of_posSemidef hk) s reg
  have hMinv := inv_isSymm_of_isSymm hM
  rw [adpVarMatrix_def]
  exact Matrix.IsSymm.sub hdiag (isSymm_transpose_mul_symm_mul (adpTrainMatrix k s x) hMinv)

/-- Positive semidefiniteness of `adpVarMatrix k s reg x` for `0 < reg` and PSD component
kernels `k i`. -/
theorem adpVarMatrix_posSemidef {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (hk : ∀ i, Matrix.PosSemidef (k i)) (s : Fin N → X × EuclideanSpace ℝ (Fin m))
    {reg : ℝ} (hreg : 0 < reg) (x : X) :
    (adpVarMatrix k s reg x).PosSemidef := by
  refine posSemidef_of_dotProduct_augControl _ (adpVarMatrix_isSymm k hk s reg x) fun u ↦ ?_
  rw [← gpPosteriorVar_adpKernel_eq_quad]
  exact gpPosteriorVar_nonneg (posSemidef_adpKernel k hk) s hreg (x, u)

/-- Exact second-order cone Euclidean norm representation
`gpPosteriorStd (adpKernel k) s reg (x, u) = ‖Ω_ADP(x) [uᵀ, 1]ᵀ‖₂`. -/
theorem gpPosteriorStd_adpKernel_eq_norm {X : Type*} {N m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (hk : ∀ i, Matrix.PosSemidef (k i)) (s : Fin N → X × EuclideanSpace ℝ (Fin m))
    {reg : ℝ} (hreg : 0 < reg) (x : X) (u : EuclideanSpace ℝ (Fin m)) :
    gpPosteriorStd (adpKernel k) s reg (x, u) =
      ‖WithLp.toLp 2 (adpStdMatrix k s reg x *ᵥ (augControl u).ofLp)‖ := by
  rw [gpPosteriorStd_def, gpPosteriorVar_adpKernel_eq_quad, adpStdMatrix_def,
    norm_cfcSqrt_mulVec_eq _ (adpVarMatrix_posSemidef k hk s hreg x)]

/-- Unique minimum-norm optimal control for the ADP-kernel `BLR-CCF-SOCP` (`sec:BLR-SOCP`). -/
theorem existsUnique_minNorm_blrCcfSocp_adpKernel {X : Type*} {N m : ℕ}
    (k : Fin (m + 1) → X → X → ℝ) (hk : ∀ i, Matrix.PosSemidef (k i))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) {reg : ℝ} (hreg : 0 < reg)
    (x : X) (β αCx : ℝ) (hβ : 0 ≤ β)
    (hne : (blrCcfSocpFeasible (fun u ↦ gpPosteriorMean (adpKernel k) s z reg (x, u))
      (fun u ↦ gpPosteriorStd (adpKernel k) s reg (x, u)) β αCx).Nonempty) :
    ∃! uStar,
      uStar ∈ blrCcfSocpFeasible (fun u ↦ gpPosteriorMean (adpKernel k) s z reg (x, u))
        (fun u ↦ gpPosteriorStd (adpKernel k) s reg (x, u)) β αCx ∧
      IsMinOn (fun u ↦ ‖u‖ ^ 2)
        (blrCcfSocpFeasible (fun u ↦ gpPosteriorMean (adpKernel k) s z reg (x, u))
          (fun u ↦ gpPosteriorStd (adpKernel k) s reg (x, u)) β αCx) uStar :=
  existsUnique_minNorm_blrCcfSocp _ _ β αCx
    (gpPosteriorMean_adpKernel_eq_inner k hk s z reg x)
    (gpPosteriorStd_adpKernel_eq_norm k hk s hreg x) hβ hne

end AffineDotProductKernelPosterior

/-! ### 4. Random-Feature ADP Posterior Factorization -/

section AdpRfPosterior

/-- Block-diagonal state feature matrix `Ψ_ADP(x) = blkdiag(ψ₁(x), …, ψ_{m+1}(x))` in
`Matrix (Fin ((m + 1) * D)) (Fin (m + 1)) ℝ` (`affinenessinu`). -/
def adpStateMatrix {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) : Matrix (Fin ((m + 1) * D)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r j ↦
    let ir := (finProdFinEquiv (m := m + 1) (n := D)).symm r
    if ir.1 = j then (ψ j x).ofLp ir.2 else 0

/-- Block-coordinate evaluation of `adpStateMatrix`. -/
@[simp, grind =]
lemma adpStateMatrix_apply {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)) (x : X) (i j : Fin (m + 1)) (d : Fin D) :
    adpStateMatrix ψ x (finProdFinEquiv (i, d)) j =
      if i = j then (ψ j x).ofLp d else 0 := by
  dsimp only [adpStateMatrix]
  rw [Matrix.of_apply, Equiv.symm_apply_apply]

private lemma adpStateMatrix_mulVec {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)) (x : X) (u : EuclideanSpace ℝ (Fin m)) :
    adpStateMatrix ψ x *ᵥ (augControl u).ofLp = (adpBasis ψ x u).ofLp := by
  ext r
  obtain ⟨⟨i, d⟩, rfl⟩ := (finProdFinEquiv (m := m + 1) (n := D)).surjective r
  simp [Matrix.mulVec, dotProduct, adpBasis_apply, mul_comm]

/-- Control-affine posterior mean coefficient vector `Ξ_ADPRF` in
`EuclideanSpace ℝ (Fin (m + 1))` (`affinenessinu`). -/
noncomputable def adpRfMeanFactor {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
    fun q ↦ adpBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  WithLp.toLp 2
    ((adpStateMatrix ψ x)ᵀ *ᵥ
      ((Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ))⁻¹ *ᵥ (Φᵀ *ᵥ z)))

/-- Unfolding equation for `adpRfMeanFactor`. -/
lemma adpRfMeanFactor_def {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X) :
    adpRfMeanFactor ψ s z reg x =
      let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
        fun q ↦ adpBasis ψ q.1 q.2
      let Φ := featureDesignMatrix φ s
      WithLp.toLp 2
        ((adpStateMatrix ψ x)ᵀ *ᵥ
          ((Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ))⁻¹ *ᵥ
            (Φᵀ *ᵥ z))) :=
  rfl

/-- Posterior variance quadratic-form matrix
`G_ADPRF(x) = reg • Ψ_ADP(x)ᵀ (Φᵀ Φ + reg • I)⁻¹ Ψ_ADP(x)` (`affinenessinu`, corrected single
`reg` scaling matching `rfPosteriorVar`). -/
noncomputable def adpRfVarMatrix {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
    fun q ↦ adpBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  reg • ((adpStateMatrix ψ x)ᵀ *
    (Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ))⁻¹ *
    adpStateMatrix ψ x)

/-- Unfolding equation for `adpRfVarMatrix`. -/
lemma adpRfVarMatrix_def {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    adpRfVarMatrix ψ s reg x =
      let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
        fun q ↦ adpBasis ψ q.1 q.2
      let Φ := featureDesignMatrix φ s
      reg • ((adpStateMatrix ψ x)ᵀ *
        (Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ))⁻¹ *
        adpStateMatrix ψ x) :=
  rfl

/-- SOCP matrix square-root factor `Ω_ADPRF(x) = CFC.sqrt (adpRfVarMatrix ψ s reg x)`. -/
noncomputable def adpRfStdMatrix {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  CFC.sqrt (adpRfVarMatrix ψ s reg x)

/-- Unfolding equation for `adpRfStdMatrix`. -/
lemma adpRfStdMatrix_def {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    adpRfStdMatrix ψ s reg x = CFC.sqrt (adpRfVarMatrix ψ s reg x) :=
  rfl

/-- Exact control-affine factorization of `rfPosteriorMean` for `adpBasis ψ` (`affinenessinu`). -/
theorem rfPosteriorMean_adpBasis_eq_inner {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z reg (x, u) =
      ⟪adpRfMeanFactor ψ s z reg x, augControl u⟫_ℝ := by
  rw [rfPosteriorMean_def, adpRfMeanFactor_def, inner_toLp_mulVec_augControl,
    adpStateMatrix_mulVec]
  exact dotProduct_comm _ _

/-- Exact quadratic-form factorization of `rfPosteriorVar` for `adpBasis ψ` (`affinenessinu`). -/
theorem rfPosteriorVar_adpBasis_eq_quad {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    rfPosteriorVar (fun q ↦ adpBasis ψ q.1 q.2) s reg (x, u) =
      dotProduct (augControl u).ofLp (adpRfVarMatrix ψ s reg x *ᵥ (augControl u).ofLp) := by
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
    fun q ↦ adpBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  let A := Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ)
  rw [rfPosteriorVar_def, adpRfVarMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  dsimp only [φ]
  rw [← adpStateMatrix_mulVec ψ x u, dotProduct_mulVec_mulVec (adpStateMatrix ψ x) A⁻¹]

/-- Symmetry of the ADP random-feature posterior variance matrix `adpRfVarMatrix ψ s reg x`. -/
theorem adpRfVarMatrix_isSymm {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    (adpRfVarMatrix ψ s reg x).IsSymm := by
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
    fun q ↦ adpBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  let A := Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ)
  have hA : A.IsSymm := by
    ext i j
    simp [A, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  have hAinv := inv_isSymm_of_isSymm hA
  rw [adpRfVarMatrix_def]
  exact (isSymm_transpose_mul_symm_mul (adpStateMatrix ψ x) hAinv).smul reg

/-- Positive semidefiniteness of `adpRfVarMatrix ψ s reg x` for all `0 ≤ reg`. -/
theorem adpRfVarMatrix_posSemidef {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) {reg : ℝ} (hreg : 0 ≤ reg) (x : X) :
    (adpRfVarMatrix ψ s reg x).PosSemidef := by
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
    fun q ↦ adpBasis ψ q.1 q.2
  let Φ : Matrix (Fin N) (Fin ((m + 1) * D)) ℝ := featureDesignMatrix φ s
  have h : (reg • ((adpStateMatrix ψ x)ᵀ *
      (Φᵀ * Φ + reg • (1 : Matrix (Fin ((m + 1) * D)) (Fin ((m + 1) * D)) ℝ))⁻¹ *
      adpStateMatrix ψ x)).PosSemidef :=
    posSemidef_smul_transpose_mul_inv_mul Φ (adpStateMatrix ψ x) hreg
  simpa only [adpRfVarMatrix_def] using h

/-- Exact second-order cone Euclidean norm representation
`rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s reg (x, u) = ‖Ω_ADPRF(x) [uᵀ, 1]ᵀ‖₂`
(`affinenessinu`). -/
theorem rfPosteriorStd_adpBasis_eq_norm {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) {reg : ℝ} (hreg : 0 ≤ reg) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s reg (x, u) =
      ‖WithLp.toLp 2 (adpRfStdMatrix ψ s reg x *ᵥ (augControl u).ofLp)‖ := by
  rw [rfPosteriorStd_def, rfPosteriorVar_adpBasis_eq_quad, adpRfStdMatrix_def,
    norm_cfcSqrt_mulVec_eq _ (adpRfVarMatrix_posSemidef ψ s hreg x)]

/-- Unique minimum-norm optimal control for the ADP random-feature `RF-CCF-SOCP`. -/
theorem existsUnique_minNorm_rfCcfSocp_adpBasis {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) {reg : ℝ} (hreg : 0 ≤ reg)
    (x : X) (β ε ν ι Δ αCx : ℝ) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hι : 0 ≤ ι)
    (hne : (rfCcfSocpFeasible
      (fun u ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z reg (x, u))
      (fun u ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s reg (x, u))
      β ε ν ι Δ αCx).Nonempty) :
    ∃! uStar,
      uStar ∈ rfCcfSocpFeasible
        (fun u ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z reg (x, u))
        (fun u ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s reg (x, u))
        β ε ν ι Δ αCx ∧
      IsMinOn (fun u ↦ ‖u‖ ^ 2)
        (rfCcfSocpFeasible
          (fun u ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z reg (x, u))
          (fun u ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s reg (x, u))
          β ε ν ι Δ αCx) uStar :=
  existsUnique_minNorm_rfCcfSocp _ _ β ε ν ι Δ αCx
    (rfPosteriorMean_adpBasis_eq_inner ψ s z reg x)
    (rfPosteriorStd_adpBasis_eq_norm ψ s hreg x) hβ hε hν hι hne

end AdpRfPosterior

/-! ### 5. Random-Feature AD Posterior Factorization -/

section AdRfPosterior

/-- Dense state feature matrix `Ψ_AD(x) = [ψ₁(x) … ψ_{m+1}(x)]` in
`Matrix (Fin D) (Fin (m + 1)) ℝ` (`affinenessinu`). -/
def adStateMatrix {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) : Matrix (Fin D) (Fin (m + 1)) ℝ :=
  Matrix.of fun d j ↦ (ψ j x).ofLp d

/-- Entrywise evaluation of `adStateMatrix`. -/
@[simp, grind =]
lemma adStateMatrix_apply {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)) (x : X) (d : Fin D) (j : Fin (m + 1)) :
    adStateMatrix ψ x d j = (ψ j x).ofLp d :=
  rfl

private lemma adStateMatrix_mulVec {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)) (x : X) (u : EuclideanSpace ℝ (Fin m)) :
    adStateMatrix ψ x *ᵥ (augControl u).ofLp = (adBasis ψ x u).ofLp := by
  ext d
  simp [Matrix.mulVec, dotProduct, adBasis_apply, mul_comm]

/-- Control-affine posterior mean coefficient vector `Ξ_ADRF` in
`EuclideanSpace ℝ (Fin (m + 1))` (`affinenessinu`). -/
noncomputable def adRfMeanFactor {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
    fun q ↦ adBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  WithLp.toLp 2
    ((adStateMatrix ψ x)ᵀ *ᵥ
      ((Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ (Φᵀ *ᵥ z)))

/-- Unfolding equation for `adRfMeanFactor`. -/
lemma adRfMeanFactor_def {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X) :
    adRfMeanFactor ψ s z reg x =
      let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
        fun q ↦ adBasis ψ q.1 q.2
      let Φ := featureDesignMatrix φ s
      WithLp.toLp 2
        ((adStateMatrix ψ x)ᵀ *ᵥ
          ((Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ (Φᵀ *ᵥ z))) :=
  rfl

/-- Posterior variance quadratic-form matrix
`G_ADRF(x) = reg • Ψ_AD(x)ᵀ (Φᵀ Φ + reg • I)⁻¹ Ψ_AD(x)` (`affinenessinu`, corrected single
`reg` scaling matching `rfPosteriorVar`). -/
noncomputable def adRfVarMatrix {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
    fun q ↦ adBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  reg • ((adStateMatrix ψ x)ᵀ *
    (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *
    adStateMatrix ψ x)

/-- Unfolding equation for `adRfVarMatrix`. -/
lemma adRfVarMatrix_def {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    adRfVarMatrix ψ s reg x =
      let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
        fun q ↦ adBasis ψ q.1 q.2
      let Φ := featureDesignMatrix φ s
      reg • ((adStateMatrix ψ x)ᵀ *
        (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *
        adStateMatrix ψ x) :=
  rfl

/-- SOCP matrix square-root factor `Ω_ADRF(x) = CFC.sqrt (adRfVarMatrix ψ s reg x)`. -/
noncomputable def adRfStdMatrix {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  CFC.sqrt (adRfVarMatrix ψ s reg x)

/-- Unfolding equation for `adRfStdMatrix`. -/
lemma adRfStdMatrix_def {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    adRfStdMatrix ψ s reg x = CFC.sqrt (adRfVarMatrix ψ s reg x) :=
  rfl

/-- Exact control-affine factorization of `rfPosteriorMean` for `adBasis ψ` (`affinenessinu`). -/
theorem rfPosteriorMean_adBasis_eq_inner {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) (reg : ℝ) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z reg (x, u) =
      ⟪adRfMeanFactor ψ s z reg x, augControl u⟫_ℝ := by
  rw [rfPosteriorMean_def, adRfMeanFactor_def, inner_toLp_mulVec_augControl,
    adStateMatrix_mulVec]
  exact dotProduct_comm _ _

/-- Exact quadratic-form factorization of `rfPosteriorVar` for `adBasis ψ` (`affinenessinu`). -/
theorem rfPosteriorVar_adBasis_eq_quad {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    rfPosteriorVar (fun q ↦ adBasis ψ q.1 q.2) s reg (x, u) =
      dotProduct (augControl u).ofLp (adRfVarMatrix ψ s reg x *ᵥ (augControl u).ofLp) := by
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
    fun q ↦ adBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  let A := Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)
  rw [rfPosteriorVar_def, adRfVarMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  dsimp only [φ]
  rw [← adStateMatrix_mulVec ψ x u, dotProduct_mulVec_mulVec (adStateMatrix ψ x) A⁻¹]

/-- Symmetry of the AD random-feature posterior variance matrix `adRfVarMatrix ψ s reg x`. -/
theorem adRfVarMatrix_isSymm {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (reg : ℝ) (x : X) :
    (adRfVarMatrix ψ s reg x).IsSymm := by
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
    fun q ↦ adBasis ψ q.1 q.2
  let Φ := featureDesignMatrix φ s
  let A := Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)
  have hA : A.IsSymm := by
    ext i j
    simp [A, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  have hAinv := inv_isSymm_of_isSymm hA
  rw [adRfVarMatrix_def]
  exact (isSymm_transpose_mul_symm_mul (adStateMatrix ψ x) hAinv).smul reg

/-- Positive semidefiniteness of `adRfVarMatrix ψ s reg x` for all `0 ≤ reg`. -/
theorem adRfVarMatrix_posSemidef {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) {reg : ℝ} (hreg : 0 ≤ reg) (x : X) :
    (adRfVarMatrix ψ s reg x).PosSemidef := by
  let φ : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D) :=
    fun q ↦ adBasis ψ q.1 q.2
  let Φ : Matrix (Fin N) (Fin D) ℝ := featureDesignMatrix φ s
  have h : (reg • ((adStateMatrix ψ x)ᵀ *
      (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *
      adStateMatrix ψ x)).PosSemidef :=
    posSemidef_smul_transpose_mul_inv_mul Φ (adStateMatrix ψ x) hreg
  simpa only [adRfVarMatrix_def] using h

/-- Exact second-order cone Euclidean norm representation
`rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s reg (x, u) = ‖Ω_ADRF(x) [uᵀ, 1]ᵀ‖₂`
(`affinenessinu`). -/
theorem rfPosteriorStd_adBasis_eq_norm {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) {reg : ℝ} (hreg : 0 ≤ reg) (x : X)
    (u : EuclideanSpace ℝ (Fin m)) :
    rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s reg (x, u) =
      ‖WithLp.toLp 2 (adRfStdMatrix ψ s reg x *ᵥ (augControl u).ofLp)‖ := by
  rw [rfPosteriorStd_def, rfPosteriorVar_adBasis_eq_quad, adRfStdMatrix_def,
    norm_cfcSqrt_mulVec_eq _ (adRfVarMatrix_posSemidef ψ s hreg x)]

/-- Unique minimum-norm optimal control for the AD random-feature `RF-CCF-SOCP`. -/
theorem existsUnique_minNorm_rfCcfSocp_adBasis {X : Type*} {N m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ) {reg : ℝ} (hreg : 0 ≤ reg)
    (x : X) (β ε ν ι Δ αCx : ℝ) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hι : 0 ≤ ι)
    (hne : (rfCcfSocpFeasible
      (fun u ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z reg (x, u))
      (fun u ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s reg (x, u))
      β ε ν ι Δ αCx).Nonempty) :
    ∃! uStar,
      uStar ∈ rfCcfSocpFeasible
        (fun u ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z reg (x, u))
        (fun u ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s reg (x, u))
        β ε ν ι Δ αCx ∧
      IsMinOn (fun u ↦ ‖u‖ ^ 2)
        (rfCcfSocpFeasible
          (fun u ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z reg (x, u))
          (fun u ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s reg (x, u))
          β ε ν ι Δ αCx) uStar :=
  existsUnique_minNorm_rfCcfSocp _ _ β ε ν ι Δ αCx
    (rfPosteriorMean_adBasis_eq_inner ψ s z reg x)
    (rfPosteriorStd_adBasis_eq_norm ψ s hreg x) hβ hε hν hι hne

end AdRfPosterior

/-! ### 6. Non-Degenerate Joint Domain Inhabitation -/

section DomainInhabitation

private lemma kernelGramMatrix_posSemidef_of_posSemidef {S : Type*} {N : ℕ}
    {k : S → S → ℝ} (hk : Matrix.PosSemidef k) (s : Fin N → S) :
    (kernelGramMatrix k s).PosSemidef := by
  have hk_sum := TauCeti.posSemidef_iff_finite_sum.mp hk
  have hsym : (kernelGramMatrix k s).IsSymm := by
    ext i j
    simpa only [Matrix.transpose_apply, kernelGramMatrix_apply, star_trivial] using
      hk_sum.1 (s j) (s i)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v ↦ ?_
  rw [star_trivial]
  simpa only [dotProduct, mulVec, kernelGramMatrix_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, star_trivial] using hk_sum.2 s v

private lemma abs_gpPosteriorMean_le_of_posSemidef {S : Type*} {N : ℕ}
    {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    (s : Fin N → S) (z : Fin N → ℝ) (qTest : S) :
    |gpPosteriorMean k s z 1 qTest| ≤
      ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 (kernelEvalVec k s qTest)‖ := by
  let K : Matrix (Fin N) (Fin N) ℝ := kernelGramMatrix k s
  let B : Matrix (Fin N) (Fin N) ℝ := K + (1 : Matrix (Fin N) (Fin N) ℝ)
  let w : Fin N → ℝ := kernelEvalVec k s qTest
  let y : Fin N → ℝ := B⁻¹ *ᵥ w
  have hK : K.PosSemidef := kernelGramMatrix_posSemidef_of_posSemidef hk s
  have hB : B.PosDef := by
    simpa only [one_smul] using posDef_gram_add_smul_one hK (show (0 : ℝ) < 1 by norm_num)
  have hInv : Invertible B := hB.isUnit.invertible
  have hBy : B *ᵥ y = w := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
  have hK_nonneg : 0 ≤ dotProduct y (K *ᵥ y) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg y
  have hdot_le : dotProduct y y ≤ dotProduct y w := by
    have hB_eq : dotProduct y w = dotProduct y (K *ᵥ y) + dotProduct y y := by
      rw [← hBy]
      simp [B, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
    linarith
  have hy_norm : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 w‖ := by
    have hdot_sq : ‖WithLp.toLp 2 y‖ ^ 2 = dotProduct y y := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    have hinner_eq : ⟪WithLp.toLp 2 y, WithLp.toLp 2 w⟫_ℝ = dotProduct y w := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hinner_le : dotProduct y w ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 w‖ := by
      rw [← hinner_eq]
      exact (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 w))).2
    have hsq_le : ‖WithLp.toLp 2 y‖ ^ 2 ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 w‖ := by
      linarith
    rcases (norm_nonneg (WithLp.toLp 2 y)).eq_or_lt with hy0 | hy_pos
    · rw [← hy0]
      exact norm_nonneg _
    · nlinarith
  have hmean_eq : gpPosteriorMean k s z 1 qTest = ⟪WithLp.toLp 2 z, WithLp.toLp 2 y⟫_ℝ := by
    rw [gpPosteriorMean_def]
    simp [B, K, y, w, PiLp.inner_apply, dotProduct, mul_comm]
  calc |gpPosteriorMean k s z 1 qTest|
      = |⟪WithLp.toLp 2 z, WithLp.toLp 2 y⟫_ℝ| := by rw [hmean_eq]
    _ ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 w‖ :=
        mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)

/-- Non-degenerate joint intended-domain inhabitation on `V = EuclideanSpace ℝ (Fin 2)` (`N = 2`,
`m = 1`, `D = 2`, `reg = 1`, `β = 1`, `αCx = -100`, `x = 0`): simultaneously certifies positive
semidefiniteness of `adkVarMatrix`, `adpVarMatrix`, `adpRfVarMatrix`, and `adRfVarMatrix`, along
with `0 ≠ u` feasibility and unique minimum-norm optimal controls for all four BLR/RF SOCP
theorems. -/
theorem affinePosteriors_joint_domain_inhabited :
    let κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i v ↦ Real.cos (v.ofLp i)
    let k : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i a b ↦ κ i (a - b)
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i v ↦ WithLp.toLp 2 ![Real.sin (v.ofLp i), Real.cos (v.ofLp i)]
    let s : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      ![((0 : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![1]),
        (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0])]
    let z : Fin 2 → ℝ := ![1, 2]
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    s 0 ≠ s 1 ∧
      z ≠ 0 ∧
      0 ≠ u ∧
      (adkVarMatrix κ s 1 x).PosSemidef ∧
      (adpVarMatrix k s 1 x).PosSemidef ∧
      (adpRfVarMatrix ψ s 1 x).PosSemidef ∧
      (adRfVarMatrix ψ s 1 x).PosSemidef ∧
      u ∈ blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adKernel κ) s z 1 (x, v))
        (fun v ↦ gpPosteriorStd (adKernel κ) s 1 (x, v)) 1 (-100) ∧
      u ∈ blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adpKernel k) s z 1 (x, v))
        (fun v ↦ gpPosteriorStd (adpKernel k) s 1 (x, v)) 1 (-100) ∧
      u ∈ rfCcfSocpFeasible
        (fun v ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z 1 (x, v))
        (fun v ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100) ∧
      u ∈ rfCcfSocpFeasible
        (fun v ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z 1 (x, v))
        (fun v ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100) ∧
      (∃! uStar,
        uStar ∈ blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adKernel κ) s z 1 (x, v))
          (fun v ↦ gpPosteriorStd (adKernel κ) s 1 (x, v)) 1 (-100) ∧
        IsMinOn (fun v ↦ ‖v‖ ^ 2)
          (blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adKernel κ) s z 1 (x, v))
            (fun v ↦ gpPosteriorStd (adKernel κ) s 1 (x, v)) 1 (-100)) uStar) ∧
      (∃! uStar,
        uStar ∈ blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adpKernel k) s z 1 (x, v))
          (fun v ↦ gpPosteriorStd (adpKernel k) s 1 (x, v)) 1 (-100) ∧
        IsMinOn (fun v ↦ ‖v‖ ^ 2)
          (blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adpKernel k) s z 1 (x, v))
            (fun v ↦ gpPosteriorStd (adpKernel k) s 1 (x, v)) 1 (-100)) uStar) ∧
      (∃! uStar,
        uStar ∈ rfCcfSocpFeasible
          (fun v ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z 1 (x, v))
          (fun v ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100) ∧
        IsMinOn (fun v ↦ ‖v‖ ^ 2)
          (rfCcfSocpFeasible
            (fun v ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z 1 (x, v))
            (fun v ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100))
          uStar) ∧
      (∃! uStar,
        uStar ∈ rfCcfSocpFeasible
          (fun v ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z 1 (x, v))
          (fun v ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100) ∧
        IsMinOn (fun v ↦ ‖v‖ ^ 2)
          (rfCcfSocpFeasible
            (fun v ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z 1 (x, v))
            (fun v ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100))
          uStar) := by
  intro κ k ψ s z x u
  have hψ_inner : ∀ (i : Fin 2) (a b : EuclideanSpace ℝ (Fin 2)),
      ⟪ψ i a, ψ i b⟫_ℝ = k i a b := by
    intro i a b
    simp only [ψ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, k, κ, PiLp.sub_apply, Real.cos_sub]
    ring
  have hψ_norm : ∀ (i : Fin 2) (a : EuclideanSpace ℝ (Fin 2)), ‖ψ i a‖ = 1 := by
    intro i a
    have hsq : ‖ψ i a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hψ_inner i a a]
      simp [k, κ]
    nlinarith [norm_nonneg (ψ i a)]
  have hk_psd : ∀ i : Fin 2, Matrix.PosSemidef (k i) :=
    fun i ↦ TauCeti.posSemidef_of_inner_eq (hψ_inner i)
  have hκ0 : ∀ i : Fin 2, κ i 0 = 1 := fun i ↦ by simp [κ]
  have hs_ne : s 0 ≠ s 1 := by
    intro h
    have h0 :=
      congr_arg (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ q.1.ofLp 0) h
    norm_num [s] at h0
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [z] at h0
  have hu_ne : 0 ≠ u := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [u] at h0
  have hz_norm : ‖WithLp.toLp 2 z‖ ≤ 3 := by
    have hsq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [z]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 z)]
  have haug_le : ∀ q ∈ ({s 0, s 1, (x, u)} :
      Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      ∀ i : Fin 2, |(augControl q.2).ofLp i| ≤ 1 := by
    intro q hq i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [augControl_last]
      norm_num
    · rcases hq with rfl | rfl | rfl <;>
        simp [augControl_castSucc, s, u, Fin.eq_zero]
  have hmul1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := by
    intro a b ha0 ha1 hb0 hb1
    nlinarith
  have hnorm_u : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u]
    nlinarith [norm_nonneg u]
  have had_ker_psd : Matrix.PosSemidef (adKernel κ) := posSemidef_adKernel κ hk_psd hκ0
  have hadp_ker_psd : Matrix.PosSemidef (adpKernel k) := posSemidef_adpKernel k hk_psd
  let k_ad_rf : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun a b ↦ ⟪adBasis ψ a.1 a.2, adBasis ψ b.1 b.2⟫_ℝ
  have had_rf_psd : Matrix.PosSemidef k_ad_rf :=
    TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
  have had_bound : ∀ a ∈ ({s 0, s 1, (x, u)} :
      Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      |adKernel κ a (x, u)| ≤ 4 := by
    intro a ha
    rw [adKernel_apply]
    calc |∑ i : Fin 2, ∑ j : Fin 2,
            (augControl a.2).ofLp i * adKernelMatrix κ a.1 x i j * (augControl u).ofLp j|
        ≤ ∑ i : Fin 2, ∑ j : Fin 2,
            |(augControl a.2).ofLp i * adKernelMatrix κ a.1 x i j * (augControl u).ofLp j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h1 : |(augControl a.2).ofLp i| ≤ 1 := haug_le a ha i
          have h2 : |(augControl u).ofLp j| ≤ 1 := haug_le (x, u) (by simp) j
          have h3 : |adKernelMatrix κ a.1 x i j| ≤ 1 := by
            by_cases hij : i = j
            · subst hij; rw [adKernelMatrix_apply_diag]; exact Real.abs_cos_le_one _
            · rw [adKernelMatrix_apply_offDiag κ a.1 x hij, abs_mul]
              exact hmul1 (abs_nonneg _) (Real.abs_cos_le_one _)
                (abs_nonneg _) (Real.abs_cos_le_one _)
          exact hmul1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (hmul1 (abs_nonneg _) h1 (abs_nonneg _) h3) (abs_nonneg _) h2
      _ = 4 := by norm_num
  have hadp_bound : ∀ a ∈ ({s 0, s 1, (x, u)} :
      Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      |adpKernel k a (x, u)| ≤ 4 := by
    intro a ha
    rw [adpKernel_def]
    calc |∑ i : Fin 2, (augControl a.2).ofLp i * k i a.1 x * (augControl u).ofLp i|
        ≤ ∑ i : Fin 2, |(augControl a.2).ofLp i * k i a.1 x * (augControl u).ofLp i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact hmul1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (hmul1 (abs_nonneg _) (haug_le a ha i) (abs_nonneg _) (Real.abs_cos_le_one _))
            (abs_nonneg _) (haug_le (x, u) (by simp) i)
      _ ≤ 4 := by norm_num
  have had_rf_bound : ∀ a ∈ ({s 0, s 1, (x, u)} :
      Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      |k_ad_rf a (x, u)| ≤ 4 := by
    intro a ha
    dsimp only [k_ad_rf]
    rw [inner_adBasis_eq]
    calc |∑ i : Fin 2, ∑ j : Fin 2,
            (augControl a.2).ofLp i * ⟪ψ i a.1, ψ j x⟫_ℝ * (augControl u).ofLp j|
        ≤ ∑ i : Fin 2, ∑ j : Fin 2,
            |(augControl a.2).ofLp i * ⟪ψ i a.1, ψ j x⟫_ℝ * (augControl u).ofLp j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h3 : |⟪ψ i a.1, ψ j x⟫_ℝ| ≤ 1 := by
            calc |⟪ψ i a.1, ψ j x⟫_ℝ|
                ≤ ‖ψ i a.1‖ * ‖ψ j x‖ := abs_real_inner_le_norm _ _
              _ = 1 * 1 := by rw [hψ_norm, hψ_norm]
              _ = 1 := one_mul 1
          exact hmul1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (hmul1 (abs_nonneg _) (haug_le a ha i) (abs_nonneg _) h3)
            (abs_nonneg _) (haug_le (x, u) (by simp) j)
      _ = 4 := by norm_num
  have heval_le : ∀ {ker : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) → ℝ},
      Matrix.PosSemidef ker →
      (∀ a ∈ ({s 0, s 1, (x, u)} :
        Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))), |ker a (x, u)| ≤ 4) →
      |gpPosteriorMean ker s z 1 (x, u)| ≤ 18 ∧ gpPosteriorStd ker s 1 (x, u) ≤ 2 := by
    intro ker hker hbd
    have hw_norm : ‖WithLp.toLp 2 (kernelEvalVec ker s (x, u))‖ ≤ 6 := by
      have hsq : ‖WithLp.toLp 2 (kernelEvalVec ker s (x, u))‖ ^ 2 ≤ 6 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, Fin.sum_univ_two, kernelEvalVec_apply]
        have h0 := sq_le_sq' (by linarith [hbd (s 0) (by simp), abs_nonneg (ker (s 0) (x, u))])
          (hbd (s 0) (by simp))
        have h1 := sq_le_sq' (by linarith [hbd (s 1) (by simp), abs_nonneg (ker (s 1) (x, u))])
          (hbd (s 1) (by simp))
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (kernelEvalVec ker s (x, u)))]
    have hmean : |gpPosteriorMean ker s z 1 (x, u)| ≤ 18 :=
      (abs_gpPosteriorMean_le_of_posSemidef hker s z (x, u)).trans
        (by nlinarith [norm_nonneg (WithLp.toLp 2 z),
          norm_nonneg (WithLp.toLp 2 (kernelEvalVec ker s (x, u)))])
    have hvar : gpPosteriorVar ker s 1 (x, u) ≤ 4 :=
      (gpPosteriorVar_le_kernel_diag hker s (by norm_num) (x, u)).trans
        ((le_abs_self _).trans (hbd (x, u) (by simp)))
    have hstd : gpPosteriorStd ker s 1 (x, u) ≤ 2 := by
      rw [gpPosteriorStd_def]
      calc Real.sqrt (gpPosteriorVar ker s 1 (x, u))
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hvar
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact ⟨hmean, hstd⟩
  have had_m := heval_le had_ker_psd had_bound
  have hadp_m := heval_le hadp_ker_psd hadp_bound
  have had_rf_m := heval_le had_rf_psd had_rf_bound
  have hu_adk : u ∈ blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adKernel κ) s z 1 (x, v))
      (fun v ↦ gpPosteriorStd (adKernel κ) s 1 (x, v)) 1 (-100) := by
    rw [mem_blrCcfSocpFeasible_iff]
    linarith [(abs_le.mp had_m.1).2, had_m.2]
  have hu_adpk : u ∈ blrCcfSocpFeasible (fun v ↦ gpPosteriorMean (adpKernel k) s z 1 (x, v))
      (fun v ↦ gpPosteriorStd (adpKernel k) s 1 (x, v)) 1 (-100) := by
    rw [mem_blrCcfSocpFeasible_iff]
    linarith [(abs_le.mp hadp_m.1).2, hadp_m.2]
  have hu_adprf : u ∈ rfCcfSocpFeasible
      (fun v ↦ rfPosteriorMean (fun q ↦ adpBasis ψ q.1 q.2) s z 1 (x, v))
      (fun v ↦ rfPosteriorStd (fun q ↦ adpBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100) := by
    rw [mem_rfCcfSocpFeasible_iff,
      rfPosteriorMean_eq_gpPosteriorMean _ (adpKernel k) (fun a b ↦ by
        rw [inner_adpBasis_eq, adpKernel_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hψ_inner]) s z (by norm_num) (x, u),
      rfPosteriorStd_def, rfPosteriorVar_eq_gpPosteriorVar _ (adpKernel k) (fun a b ↦ by
        rw [inner_adpBasis_eq, adpKernel_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hψ_inner]) s (by norm_num) (x, u),
      ← gpPosteriorStd_def, hnorm_u]
    linarith [(abs_le.mp hadp_m.1).2, hadp_m.2]
  have hu_adrf : u ∈ rfCcfSocpFeasible
      (fun v ↦ rfPosteriorMean (fun q ↦ adBasis ψ q.1 q.2) s z 1 (x, v))
      (fun v ↦ rfPosteriorStd (fun q ↦ adBasis ψ q.1 q.2) s 1 (x, v)) 1 1 1 1 1 (-100) := by
    rw [mem_rfCcfSocpFeasible_iff,
      rfPosteriorMean_eq_gpPosteriorMean _ k_ad_rf (fun _ _ ↦ rfl) s z (by norm_num) (x, u),
      rfPosteriorStd_def,
      rfPosteriorVar_eq_gpPosteriorVar _ k_ad_rf (fun _ _ ↦ rfl) s (by norm_num) (x, u),
      ← gpPosteriorStd_def, hnorm_u]
    linarith [(abs_le.mp had_rf_m.1).2, had_rf_m.2]
  refine ⟨hs_ne, hz_ne, hu_ne,
    adkVarMatrix_posSemidef κ hk_psd hκ0 s (by norm_num) x,
    adpVarMatrix_posSemidef k hk_psd s (by norm_num) x,
    adpRfVarMatrix_posSemidef ψ s (by norm_num) x,
    adRfVarMatrix_posSemidef ψ s (by norm_num) x,
    hu_adk, hu_adpk, hu_adprf, hu_adrf,
    existsUnique_minNorm_blrCcfSocp_adKernel κ hk_psd hκ0 s z (by norm_num) x 1 (-100)
      (by norm_num) ⟨u, hu_adk⟩,
    existsUnique_minNorm_blrCcfSocp_adpKernel k hk_psd s z (by norm_num) x 1 (-100)
      (by norm_num) ⟨u, hu_adpk⟩,
    existsUnique_minNorm_rfCcfSocp_adpBasis ψ s z (by norm_num) x 1 1 1 1 1 (-100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨u, hu_adprf⟩,
    existsUnique_minNorm_rfCcfSocp_adBasis ψ s z (by norm_num) x 1 1 1 1 1 (-100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨u, hu_adrf⟩⟩

end DomainInhabitation

end Papers.arxiv_2406_06514
