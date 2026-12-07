module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.SemiNormal
public import Papers.arxiv_2405_18363.HouseholderQRFL

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concrete Floating-Point Semi-Normal Equations Bounds (Algorithm 3.1)

Concrete floating-point step and recognition bounds complementing
`Papers.arxiv_2405_18363.SemiNormal`:

1. **Concrete Algorithm 3.1 forward error (`semiNormalForwardErrorC2MN`,
   `semiNormal_fl_forward_error_bound`, `semiNormal_fl_qr_forward_error_bound`)**: derives the
   Theorem 3.1 relative forward error bound directly from `flHouseholderQR`,
   `FloatingPoint.flResidual`, `FloatingPoint.flMatVec`, `FloatingPoint.flForwardSub`,
   `FloatingPoint.flBackSub`, and `FloatingPoint.flVecAdd`, with
   `semiNormal_fl_qr_forward_error_bound` eliminating all external Householder QR perturbation
   hypotheses `E`/`R_hat` (Higham Theorem 19.4).
2. **Concrete recognition corollaries (`semiNormal_perturbed_solve_recognition_unitNorm`,
   `semiNormal_fl_qr_recognition_le`)**: instantiates `semiNormal_perturbed_solve_recognition_le`
   for `‖A‖₂ = 1` under `SemiNormalUnitNormRecognitionCond A b u_r` and derives both the
   `< u⁻¹` (`O(u²)`) and `< u_r⁻¹` (`O(u)`) recognition bounds end-to-end from `flHouseholderQR`,
   `flForwardSub`, and `flBackSub`.

## Source correspondence

- `main_final.tex`: Section 3.1–3.2 (`lines 225–287`) and Section 3.3 (Algorithm 3.1, Theorem 3.1,
  `lines 292–365`).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

private lemma toEuclideanLin_mul_apply_fl {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma one_toEuclideanLin_apply_fl {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma isUnit_transpose_mul_self_of_isUnit_fl {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) : IsUnit (Rᵀ * R) := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  exact (Matrix.isUnit_iff_isUnit_det (Rᵀ * R)).mpr
    (by rw [Matrix.det_mul, Matrix.det_transpose]; exact hdetR.mul hdetR)

/-- Explicit positive polynomial constant $c_2(m, n)$ for the concrete floating-point
semi-normal bound (`semiNormal_fl_forward_error_bound`), capturing the $m$-term inner products
in `fl(Aᵀ r̂_i)`. -/
@[expose] def semiNormalForwardErrorC2MN (c_r : ℝ) (m n : ℕ) : ℝ :=
  (48 * c_r + 96) * ((m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 + 1)

theorem semiNormalForwardErrorC2MN_pos {c_r : ℝ} (hcr : 0 ≤ c_r) (m n : ℕ) :
    0 < semiNormalForwardErrorC2MN c_r m n := by
  unfold semiNormalForwardErrorC2MN; positivity

/-- **Unit-norm recognition corollary at $x_i = x^*$**: when $\|A\|_2 = 1$,
`SemiNormalUnitNormRecognitionCond A b u_r` ($\kappa_2(A)^2 \|r^*\|_2 / \|x^*\|_2 < u_r^{-1}$)
implies $\mathcal{O}(u)$ relative error in the two-triangular-solve update
$\delta \widetilde{x}_i - \delta \widehat{x}_i$. -/
theorem semiNormal_perturbed_solve_recognition_unitNorm {m n : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R) (hAnorm : ‖A‖ = 1)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat)
    (b h_i : EuclideanSpace ℝ (Fin m)) (δx_hat : EuclideanSpace ℝ (Fin n)) {c u u_r : ℝ}
    (hc : 0 ≤ c) (hu : 0 < u) (hur : 0 < u_r)
    (hlt : c * ((m * n : ℕ) : ℝ) * u < 1) (hltn : (n : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u *
        Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hΔR₁ : ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hΔR₂ : ‖ΔR₂‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2)
    (hsolve : ((R_hatᵀ + ΔR₁) * (R_hat + ΔR₂)).toEuclideanLin δx_hat = Aᵀ.toEuclideanLin h_i)
    (hh : ‖h_i‖ ≤ u_r * ‖trueResidual A b‖) (hx : trueSol A b ≠ 0)
    (hrec_ur : SemiNormalUnitNormRecognitionCond A b u_r) :
    let δx_tilde : EuclideanSpace ℝ (Fin n) :=
      (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin h_i)
    let γn := FloatingPoint.triGammaConst n u
    ‖δx_tilde - δx_hat‖ ≤
      120 * Real.sqrt n * γn * u_r * rectCondNumber A ^ 2 * ‖trueResidual A b‖ ∧
      ‖WithLp.ofLp (δx_tilde - δx_hat)‖ / ‖trueSol A b‖ ≤ ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ∧
      ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) ∧
      ((n : ℝ) * u ≤ 1 / 2 →
        ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 240 * Real.sqrt n * (n : ℝ) * u) := by
  have hrec : SemiNormalRecognitionCond A b u_r :=
    (semiNormalRecognitionCond_iff_unitNorm hAnorm b u_r).mpr hrec_ur
  obtain ⟨habs, -, hrel⟩ := semiNormal_perturbed_solve_recognition_le hQ hR hA hQ_tilde hAE b h_i
    δx_hat hc hu hur.le hlt hltn hE hquad hΔR₁ hΔR₂ hβ hsolve hh
  exact ⟨by simpa only [hAnorm, div_one] using habs, hrel hur hx hrec⟩

/-- **Concrete floating-point Algorithm 3.1 forward error bound**: derives Theorem 3.1 directly
from `FloatingPoint.flResidual`, `FloatingPoint.flMatVec`, `FloatingPoint.flForwardSub`,
`FloatingPoint.flBackSub`, and `FloatingPoint.flVecAdd` given the Householder QR factor `R_hat`. -/
theorem semiNormal_fl_forward_error_bound {m n : ℕ} (hn1 : 1 ≤ n)
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat)
    (hR_ut : R_hat.IsUpperTriangular) (hdiag : ∀ i, R_hat i i ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (x_i : EuclideanSpace ℝ (Fin n))
    (δ_r η_r : Fin m → Fin n → ℝ) (ζ_r : Fin m → ℝ) (δ_k η_k : Fin n → Fin m → ℝ)
    (δ₁ η₁ δ₂ η₂ : Fin n → Fin n → ℝ) (ζ₁ ζ₂ δ_e : Fin n → ℝ) {c u u_r : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2) (hur : 0 ≤ u_r)
    (hmn_u : c * ((m * n : ℕ) : ℝ) * u ≤ 1 / 2) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (h2n_ur : 2 * (n : ℝ) * u_r ≤ 1 / 2) (hmu_r : (m : ℝ) * u_r ≤ 1 / 2)
    (hn2_ur : 4 * (n : ℝ) ^ 2 * u_r ≤ 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u *
        Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2)
    (hδr : ∀ i j, |δ_r i j| ≤ u_r) (hηr : ∀ i j, |η_r i j| ≤ u_r) (hζr : ∀ i, |ζ_r i| ≤ u_r)
    (hδk : ∀ i j, |δ_k i j| ≤ u_r) (hηk : ∀ i j, |η_k i j| ≤ u_r)
    (hδ₁ : ∀ i j, |δ₁ i j| ≤ u) (hη₁ : ∀ i j, |η₁ i j| ≤ u) (hζ₁ : ∀ i, |ζ₁ i| ≤ u)
    (hδ₂ : ∀ i j, |δ₂ i j| ≤ u) (hη₂ : ∀ i j, |η₂ i j| ≤ u) (hζ₂ : ∀ i, |ζ₂ i| ≤ u)
    (hδe : ∀ i, |δ_e i| ≤ u) :
    let r_hat : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (FloatingPoint.flResidual b.ofLp A x_i.ofLp δ_r η_r ζ_r)
    let rhs : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flMatVec Aᵀ r_hat.ofLp δ_k η_k)
    let y : Fin n → ℝ := FloatingPoint.flForwardSub R_hatᵀ rhs.ofLp δ₁ η₁ ζ₁
    let δx_hat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flBackSub R_hat y δ₂ η₂ ζ₂)
    let x_next : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flVecAdd x_i.ofLp δx_hat.ofLp δ_e)
    ‖trueSol A b - x_next‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x_i‖ / ‖trueSol A b‖) +
      2 * u * (‖x_next‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2MN 2 m n * u_r * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x_i‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖)) := by
  intro r_hat rhs y δx_hat x_next
  have hlt_n : (n : ℝ) * u < 1 := by linarith
  have hunit : IsUnit R_hat := (Matrix.isUnit_iff_isUnit_det R_hat).mpr <| Ne.isUnit <| by
    rw [Matrix.det_of_isUpperTriangular hR_ut]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  obtain ⟨ΔR₁, ΔR₂, -, -, hΔR₁, hΔR₂, hpert_tri⟩ :=
    exists_backwardError_semiNormal_triangular_solves hR_ut hdiag rhs δ₁ η₁ δ₂ η₂ ζ₁ ζ₂ hu hlt_n
      hδ₁ hη₁ hζ₁ hδ₂ hη₂ hζ₂
  let f : EuclideanSpace ℝ (Fin m) := r_hat - lsSystemResidual A b x_i
  let k₁ : EuclideanSpace ℝ (Fin n) := rhs - Aᵀ.toEuclideanLin r_hat
  let k₂ : EuclideanSpace ℝ (Fin n) :=
    (R_hatᵀ * R_hat).toEuclideanLin δx_hat - (Aᵀ.toEuclideanLin r_hat + k₁)
  let e : EuclideanSpace ℝ (Fin n) := x_next - (x_i + δx_hat)
  have hf_raw := FloatingPoint.norm_sub_flResidual_le b.ofLp A x_i.ofLp δ_r η_r ζ_r hur hn1
    (by linarith) hδr hηr hζr
  have hf : ‖f‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde 2 n u_r * (‖A‖ * ‖x_i‖ + ‖b‖) := by
    have hneg : ‖WithLp.toLp 2 (FloatingPoint.flResidual b.ofLp A x_i.ofLp δ_r η_r ζ_r) -
        (b - A.toEuclideanLin x_i)‖ =
        ‖WithLp.toLp 2 ((b.ofLp - A *ᵥ x_i.ofLp) -
          FloatingPoint.flResidual b.ofLp A x_i.ofLp δ_r η_r ζ_r)‖ := by
      rw [← norm_neg]; congr 1; apply WithLp.ofLp_injective 2; simp
    simpa only [f, lsSystemResidual_def, r_hat, hneg] using hf_raw
  have hk₁_raw := FloatingPoint.norm_transpose_mulVec_sub_flMatVec_le A r_hat.ofLp δ_k η_k hur
    (by linarith) hδk hηk
  have hk₁ : ‖k₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst m u_r *
      ‖A‖ * ‖semiNormalPerturbedResidual A b x_i f‖ := by
    have hneg : ‖rhs - Aᵀ.toEuclideanLin r_hat‖ =
        ‖WithLp.toLp 2 (Aᵀ *ᵥ r_hat.ofLp - FloatingPoint.flMatVec Aᵀ r_hat.ofLp δ_k η_k)‖ := by
      rw [← norm_neg]; congr 1; apply WithLp.ofLp_injective 2; simp [rhs, Matrix.toEuclideanLin]
    have hrhat_eq : semiNormalPerturbedResidual A b x_i f = r_hat := by
      rw [semiNormalPerturbedResidual_def]; dsimp only [f]; exact add_sub_cancel _ _
    simpa only [k₁, hneg, hrhat_eq] using hk₁_raw
  have hδx_eq : δx_hat = semiNormalPerturbedCorrection A R_hat b x_i f (k₁ + k₂) := by
    have hdet : IsUnit (R_hatᵀ * R_hat).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_isUnit_fl hunit)
    rw [semiNormalPerturbedCorrection_def, semiNormalPerturbedResidual_def,
      show lsSystemResidual A b x_i + f = r_hat by dsimp only [f]; exact add_sub_cancel _ _]
    have h1 : Aᵀ.toEuclideanLin r_hat + (k₁ + k₂) = (R_hatᵀ * R_hat).toEuclideanLin δx_hat := by
      dsimp only [k₂]; abel
    rw [h1, ← toEuclideanLin_mul_apply_fl, Matrix.nonsing_inv_mul _ hdet,
      one_toEuclideanLin_apply_fl]
  have he_raw : ‖e‖ ≤ u * ‖x_i + δx_hat‖ := by
    simpa only [e, x_next] using FloatingPoint.norm_flVecAdd_sub_le x_i.ofLp δx_hat.ofLp δ_e hu hδe
  have he : ‖e‖ ≤ 2 * u * ‖semiNormalPerturbedStep A R_hat b x_i f (k₁ + k₂) e‖ := by
    have hx_eq : x_next = semiNormalPerturbedStep A R_hat b x_i f (k₁ + k₂) e := by
      rw [semiNormalPerturbedStep_def, ← hδx_eq]; dsimp only [e]; abel
    have hsub : x_i + δx_hat = x_next - e := by dsimp only [e]; abel
    have hle1 : ‖e‖ ≤ u * (‖x_next‖ + ‖e‖) :=
      he_raw.trans (mul_le_mul_of_nonneg_left (hsub ▸ norm_sub_le x_next e) hu)
    have hle2 : (1 - u) * ‖e‖ ≤ u * ‖x_next‖ := by linarith
    have hle3 : (1 / 2 : ℝ) * ‖e‖ ≤ (1 - u) * ‖e‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e)
    rw [← hx_eq]; linarith
  have hpert' : ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin
      (semiNormalPerturbedCorrection A R_hat b x_i f (k₁ + k₂)) =
      Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k₁ := by
    rw [← hδx_eq, semiNormalPerturbedResidual_def,
      show lsSystemResidual A b x_i + f = r_hat by dsimp only [f]; exact add_sub_cancel _ _]
    exact hpert_tri.trans (by dsimp only [k₁]; abel)
  have hC₂ : 48 * (2 : ℝ) * (n : ℝ) ^ 2 + 96 * (m : ℝ) * (n : ℝ) ≤
      semiNormalForwardErrorC2MN 2 m n := by
    unfold semiNormalForwardErrorC2MN
    nlinarith [sq_nonneg (n : ℝ),
      mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg n)]
  have hmain := semiNormal_forward_error_general (c_e := 2) hQ hR hA hQ_tilde hAE hx x_i f k₁ k₂ e
    hc (by norm_num) hu hur hmn_u hnu hmu_r h2n_ur (by linarith) hC₂ hE hquad
    hΔR₁ hΔR₂ hβ hpert' hf hk₁ he
  rwa [semiNormalPerturbedStep_def, ← hδx_eq,
    show x_i + δx_hat + e = x_next by dsimp [e]; abel] at hmain

private lemma exists_thin_qr_of_mulVec_injective_sn {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ IsUnit R ∧ A = Q * R := by
  obtain ⟨Q, R, hQ, hR, -, hA_qr, hrank⟩ := Matrix.exists_thin_qr_factorization hnm A
  have hA_lin : Function.Injective A.mulVecLin := fun x y hxy ↦ hA hxy
  have hArank : A.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hA_lin, Module.finrank_pi, Fintype.card_fin]
  have hpos := hrank hArank
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr <| Ne.isUnit <| by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  exact ⟨Q, R, hQ, hR, hR_unit, hA_qr⟩

private lemma isUpperTriangular_diag_ne_zero_of_isUnit_sn {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_ut : R.IsUpperTriangular) (hR : IsUnit R) (i : Fin n) : R i i ≠ 0 := by
  have hdet : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
  rw [Matrix.det_of_isUpperTriangular hR_ut] at hdet
  exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)

private lemma l2_opNorm_transpose_eq_sn {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- **End-to-end concrete Algorithm 3.1 forward error bound**: computes the `R_hat` factor via
`flHouseholderQR A ρ_qr` (Higham Theorem 19.4, `c = 150`) and the refinement step via
`flResidual`, `flMatVec`, `flForwardSub`, `flBackSub`, and `flVecAdd`, eliminating all external QR
perturbation hypotheses `E`, `Q_tilde`, `R_hat`, and `κ₂(R_hat)`. -/
theorem semiNormal_fl_qr_forward_error_bound {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (x_i : EuclideanSpace ℝ (Fin n))
    (ρ_qr : HouseholderQRRound m n) (δ_r η_r : Fin m → Fin n → ℝ) (ζ_r : Fin m → ℝ)
    (δ_k η_k : Fin n → Fin m → ℝ) (δ₁ η₁ δ₂ η₂ : Fin n → Fin n → ℝ)
    (ζ₁ ζ₂ δ_e : Fin n → ℝ) {u u_r : ℝ}
    (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2) (hur : 0 ≤ u_r)
    (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8)
    (hmn_u : 150 * ((m * n : ℕ) : ℝ) * u ≤ 1 / 2) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (h2n_ur : 2 * (n : ℝ) * u_r ≤ 1 / 2) (hmu_r : (m : ℝ) * u_r ≤ 1 / 2)
    (hn2_ur : 4 * (n : ℝ) ^ 2 * u_r ≤ 1)
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hβ_tri : Real.sqrt n * FloatingPoint.triGammaConst n u * (3 * rectCondNumber A) ≤ 1 / 2)
    (hρ_qr : ρ_qr.BoundedBy u)
    (hδr : ∀ i j, |δ_r i j| ≤ u_r) (hηr : ∀ i j, |η_r i j| ≤ u_r) (hζr : ∀ i, |ζ_r i| ≤ u_r)
    (hδk : ∀ i j, |δ_k i j| ≤ u_r) (hηk : ∀ i j, |η_k i j| ≤ u_r)
    (hδ₁ : ∀ i j, |δ₁ i j| ≤ u) (hη₁ : ∀ i j, |η₁ i j| ≤ u) (hζ₁ : ∀ i, |ζ₁ i| ≤ u)
    (hδ₂ : ∀ i j, |δ₂ i j| ≤ u) (hη₂ : ∀ i j, |η₂ i j| ≤ u) (hζ₂ : ∀ i, |ζ₂ i| ≤ u)
    (hδe : ∀ i, |δ_e i| ≤ u) :
    let R_hat : Matrix (Fin n) (Fin n) ℝ := (flHouseholderQR A ρ_qr).2.submatrix (Fin.castLE hnm) id
    let r_hat : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (FloatingPoint.flResidual b.ofLp A x_i.ofLp δ_r η_r ζ_r)
    let rhs : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flMatVec Aᵀ r_hat.ofLp δ_k η_k)
    let y : Fin n → ℝ := FloatingPoint.flForwardSub R_hatᵀ rhs.ofLp δ₁ η₁ ζ₁
    let δx_hat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flBackSub R_hat y δ₂ η₂ ζ₂)
    let x_next : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flVecAdd x_i.ofLp δx_hat.ofLp δ_e)
    ‖trueSol A b - x_next‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 150 m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x_i‖ / ‖trueSol A b‖) +
      2 * u * (‖x_next‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2MN 2 m n * u_r * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x_i‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖)) := by
  intro R_hat r_hat rhs y δx_hat x_next
  have hlt : 150 * ((m * n : ℕ) : ℝ) * u < 1 := by linarith only [hmn_u]
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu hlt
  obtain ⟨Q, R, hQ, -, hR, hA_eq⟩ := exists_thin_qr_of_mulVec_injective_sn hnm hA
  obtain ⟨-, hQ₁, hR₁_ut, hAE₀, hE₀_frob⟩ :=
    flHouseholderQR_thin_backward_error hnm A ρ_qr hu hm4 hlt hρ_qr
  set α := Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ_nn) (rectCondNumber_nonneg A)
  have hα_lt : α < 1 := by nlinarith only [hα_nn, hquad]
  have hquad_card : 2 * (Real.sqrt ↑(Fintype.card (Fin n)) *
        FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) +
      (Real.sqrt ↑(Fintype.card (Fin n)) * FloatingPoint.gammaTilde 150 (m * n) u *
        rectCondNumber A) ^ 2 < 1 := by
    simpa only [Fintype.card_fin] using hquad
  obtain ⟨hR₁_unit, -⟩ := Matrix.isUnit_and_l2_opNorm_inv_le_of_perturbed_qr hQ hR hA_eq hQ₁ hAE₀
    hγ_nn hE₀_frob (by simpa only [Fintype.card_fin] using hα_lt)
  have hdiag : ∀ i, R_hat i i ≠ 0 :=
    isUpperTriangular_diag_ne_zero_of_isUnit_sn hR₁_ut hR₁_unit
  have hκ_R₁_4α := Matrix.l2CondNumber_le_one_add_four_mul_of_perturbed_qr hQ hR hA_eq hQ₁ hAE₀
    hγ_nn hE₀_frob hquad_card
  have hκ_R₁ : R_hat.l2CondNumber ≤ 3 * rectCondNumber A := by
    have h4α : 1 + 4 * (Real.sqrt ↑(Fintype.card (Fin n)) *
        FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) ≤ 3 := by
      simp only [Fintype.card_fin]
      nlinarith only [hα_nn, hquad]
    exact hκ_R₁_4α.trans (mul_le_mul_of_nonneg_right h4α (rectCondNumber_nonneg A))
  have htri_nn : 0 ≤ Real.sqrt n * FloatingPoint.triGammaConst n u :=
    mul_nonneg (Real.sqrt_nonneg _)
      (FloatingPoint.triGammaConst_nonneg hu (by linarith only [hnu]))
  have hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hκ_R₁ htri_nn).trans hβ_tri
  exact semiNormal_fl_forward_error_bound hn1 hQ hR hA_eq hQ₁ hAE₀ hR₁_ut hdiag hx x_i
    δ_r η_r ζ_r δ_k η_k δ₁ η₁ δ₂ η₂ ζ₁ ζ₂ δ_e (by norm_num) hu hu_half hur hmn_u hnu
    h2n_ur hmu_r hn2_ur hE₀_frob hquad hβ hδr hηr hζr hδk hηk hδ₁ hη₁ hζ₁ hδ₂ hη₂ hζ₂ hδe

/-- **End-to-end concrete semi-normal recognition corollary**: for `R_hat` from `flHouseholderQR`,
`y = flForwardSub R_hatᵀ (Aᵀ h_i)`, and `δx_hat = flBackSub R_hat y`, proves both the `< u⁻¹`
(`O(u²)`) and weaker `< u_r⁻¹` (`O(u)`) recognition bounds directly from IEEE-style floating-point
operations without external `E`, `R_hat`, or `ΔR₁`/`ΔR₂` hypotheses. -/
theorem semiNormal_fl_qr_recognition_le {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b h_i : EuclideanSpace ℝ (Fin m)) (ρ_qr : HouseholderQRRound m n)
    (δ₁ η₁ δ₂ η₂ : Fin n → Fin n → ℝ) (ζ₁ ζ₂ : Fin n → ℝ) {u u_r : ℝ}
    (hu : 0 < u) (hur : 0 ≤ u_r) (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8)
    (hlt : 150 * ((m * n : ℕ) : ℝ) * u < 1) (hltn : (n : ℝ) * u < 1)
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hβ_tri : Real.sqrt n * FloatingPoint.triGammaConst n u * (3 * rectCondNumber A) ≤ 1 / 2)
    (hh : ‖h_i‖ ≤ u_r * ‖trueResidual A b‖) (hρ_qr : ρ_qr.BoundedBy u)
    (hδ₁ : ∀ i j, |δ₁ i j| ≤ u) (hη₁ : ∀ i j, |η₁ i j| ≤ u) (hζ₁ : ∀ i, |ζ₁ i| ≤ u)
    (hδ₂ : ∀ i j, |δ₂ i j| ≤ u) (hη₂ : ∀ i j, |η₂ i j| ≤ u) (hζ₂ : ∀ i, |ζ₂ i| ≤ u) :
    let R_hat : Matrix (Fin n) (Fin n) ℝ := (flHouseholderQR A ρ_qr).2.submatrix (Fin.castLE hnm) id
    let y : Fin n → ℝ := FloatingPoint.flForwardSub R_hatᵀ (Aᵀ.toEuclideanLin h_i).ofLp δ₁ η₁ ζ₁
    let δx_hat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flBackSub R_hat y δ₂ η₂ ζ₂)
    let δx_tilde : EuclideanSpace ℝ (Fin n) :=
      (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin h_i)
    let γn := FloatingPoint.triGammaConst n u
    ‖δx_tilde - δx_hat‖ ≤
      120 * Real.sqrt n * γn * u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) ∧
      (trueSol A b ≠ 0 → u_r ≤ u ^ 2 → SemiNormalRecognitionCond A b u →
        ‖WithLp.ofLp (δx_tilde - δx_hat)‖ / ‖trueSol A b‖ ≤ ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ∧
        ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) * u ∧
        (Real.sqrt n * γn ≤ 1 → ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * u)) ∧
      (0 < u_r → trueSol A b ≠ 0 → SemiNormalRecognitionCond A b u_r →
        ‖WithLp.ofLp (δx_tilde - δx_hat)‖ / ‖trueSol A b‖ ≤ ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ∧
        ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) ∧
        ((n : ℝ) * u ≤ 1 / 2 →
          ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 240 * Real.sqrt n * (n : ℝ) * u)) := by
  intro R_hat y δx_hat δx_tilde γn
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu.le hlt
  obtain ⟨Q, R, hQ, -, hR, hA_eq⟩ := exists_thin_qr_of_mulVec_injective_sn hnm hA
  obtain ⟨-, hQ₁, hR₁_ut, hAE₀, hE₀_frob⟩ :=
    flHouseholderQR_thin_backward_error hnm A ρ_qr hu.le hm4 hlt hρ_qr
  set α := Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ_nn) (rectCondNumber_nonneg A)
  have hα_lt : α < 1 := by nlinarith only [hα_nn, hquad]
  have hquad_card : 2 * (Real.sqrt ↑(Fintype.card (Fin n)) *
        FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) +
      (Real.sqrt ↑(Fintype.card (Fin n)) * FloatingPoint.gammaTilde 150 (m * n) u *
        rectCondNumber A) ^ 2 < 1 := by
    simpa only [Fintype.card_fin] using hquad
  obtain ⟨hR₁_unit, -⟩ := Matrix.isUnit_and_l2_opNorm_inv_le_of_perturbed_qr hQ hR hA_eq hQ₁ hAE₀
    hγ_nn hE₀_frob (by simpa only [Fintype.card_fin] using hα_lt)
  have hdiag : ∀ i, R_hat i i ≠ 0 :=
    isUpperTriangular_diag_ne_zero_of_isUnit_sn hR₁_ut hR₁_unit
  have hκ_R₁_4α := Matrix.l2CondNumber_le_one_add_four_mul_of_perturbed_qr hQ hR hA_eq hQ₁ hAE₀
    hγ_nn hE₀_frob hquad_card
  have hκ_R₁ : R_hat.l2CondNumber ≤ 3 * rectCondNumber A := by
    have h4α : 1 + 4 * (Real.sqrt ↑(Fintype.card (Fin n)) *
        FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A) ≤ 3 := by
      simp only [Fintype.card_fin]
      nlinarith only [hα_nn, hquad]
    exact hκ_R₁_4α.trans (mul_le_mul_of_nonneg_right h4α (rectCondNumber_nonneg A))
  have htri_nn : 0 ≤ Real.sqrt n * FloatingPoint.triGammaConst n u :=
    mul_nonneg (Real.sqrt_nonneg _) (FloatingPoint.triGammaConst_nonneg hu.le hltn)
  have hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hκ_R₁ htri_nn).trans hβ_tri
  obtain ⟨ΔR₁, ΔR₂, -, -, hΔR₁, hΔR₂, hpert_tri⟩ :=
    exists_backwardError_semiNormal_triangular_solves hR₁_ut hdiag (Aᵀ.toEuclideanLin h_i)
      δ₁ η₁ δ₂ η₂ ζ₁ ζ₂ hu.le hltn hδ₁ hη₁ hζ₁ hδ₂ hη₂ hζ₂
  have hΔR₁_t : ‖ΔR₁ᵀ‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖ := by
    simpa only [l2_opNorm_transpose_eq_sn] using hΔR₁
  have hpert' : ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin δx_hat = Aᵀ.toEuclideanLin h_i :=
    hpert_tri
  exact semiNormal_perturbed_solve_recognition_le hQ hR hA_eq hQ₁ hAE₀ b h_i δx_hat
    (by norm_num) hu hur hlt hltn hE₀_frob hquad hΔR₁_t hΔR₂ hβ hpert' hh

end Papers.arxiv_2405_18363
