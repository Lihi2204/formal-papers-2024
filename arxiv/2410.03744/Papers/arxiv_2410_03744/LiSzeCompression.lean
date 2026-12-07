module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.LiSzeBoundary

import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Compression and Boundary Step for the Li–Sze Equivalence

Proves the inductive boundary compression step
`mem_higherRankNumericalRange_succ_of_realPart_eig_eq_zero`: assuming `0 ∈ liSzeSet (k + 1) _ A`,
`λ_{k+1}(Re(A)) = 0`, and the rank-`k` inclusion `0 ∈ liSzeSet k _ B → 0 ∈ Λ_k(B)` on smaller
matrices, compressing `A` onto `{v₁, Im(A) v₁}ᗮ` yields `0 ∈ Λ_{k+1}(A)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped InnerProductSpace

private lemma entry_conjTranspose_mul {N p : ℕ} (V : Matrix (Fin N) (Fin p) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) (a b : Fin p)
    (hx : ∀ i, V i a = x.ofLp i) (hy : ∀ i, V i b = y.ofLp i) :
    (Vᴴ * V) a b = ⟪x, y⟫_ℂ := by
  simp only [Matrix.mul_apply, conjTranspose_apply, hx, hy, PiLp.inner_apply, RCLike.inner_apply,
    ← RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma entry_conjTranspose_mul_mul {N p : ℕ} (V : Matrix (Fin N) (Fin p) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (x y : EuclideanSpace ℂ (Fin N)) (a b : Fin p)
    (hx : ∀ i, V i a = x.ofLp i) (hy : ∀ i, V i b = y.ofLp i) :
    (Vᴴ * M * V) a b = ⟪x, M.toEuclideanLin y⟫_ℂ := by
  simp only [Matrix.mul_apply, conjTranspose_apply, hx, hy, PiLp.inner_apply, RCLike.inner_apply,
    ← RCLike.star_def]
  have hMy : (M.toEuclideanLin y).ofLp = M *ᵥ y.ofLp := rfl
  simp only [hMy, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_comp_eq {N m : ℕ} (Q : Matrix (Fin N) (Fin m) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (x y : EuclideanSpace ℂ (Fin m)) :
    ⟪Q.toEuclideanLin x, M.toEuclideanLin (Q.toEuclideanLin y)⟫_ℂ =
      ⟪x, (Qᴴ * M * Q).toEuclideanLin y⟫_ℂ := by
  have hxy (v : EuclideanSpace ℂ (Fin m)) : (Q.toEuclideanLin v).ofLp = Q *ᵥ v.ofLp := rfl
  have hM (w : EuclideanSpace ℂ (Fin N)) : (M.toEuclideanLin w).ofLp = M *ᵥ w.ofLp := rfl
  have hQMQ : ((Qᴴ * M * Q).toEuclideanLin y).ofLp = (Qᴴ * M * Q) *ᵥ y.ofLp := rfl
  have h1 : ⟪Q.toEuclideanLin x, M.toEuclideanLin (Q.toEuclideanLin y)⟫_ℂ =
      star x.ofLp ⬝ᵥ (Qᴴ * M * Q) *ᵥ y.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, hxy, hM]
    have h0 : ∑ i : Fin N, (M *ᵥ (Q *ᵥ y.ofLp)) i * star ((Q *ᵥ x.ofLp) i) =
        star (Q *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (Q *ᵥ y.ofLp)) := by
      simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h0, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, hQMQ, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isHermitian_conjTranspose_mul_mul {N m : ℕ} (Q : Matrix (Fin N) (Fin m) ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) : (Qᴴ * M * Q).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
    Matrix.mul_assoc]

private lemma realPartMatrix_conjTranspose_mul_mul {N m : ℕ} (Q : Matrix (Fin N) (Fin m) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    realPartMatrix (Qᴴ * A * Q) = Qᴴ * realPartMatrix A * Q := by
  rw [realPartMatrix_def, realPartMatrix_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma imagPartMatrix_conjTranspose_mul_mul {N m : ℕ} (Q : Matrix (Fin N) (Fin m) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    imagPartMatrix (Qᴴ * A * Q) = Qᴴ * imagPartMatrix A * Q := by
  rw [imagPartMatrix_def, imagPartMatrix_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma exp_smul_conjTranspose_mul_mul {N m : ℕ} (Q : Matrix (Fin N) (Fin m) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • (Qᴴ * A * Q) +
      Complex.exp (-(Complex.I * (θ : ℂ))) • (Qᴴ * A * Q)ᴴ =
      Qᴴ * (Complex.exp (Complex.I * (θ : ℂ)) • A +
        Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ) * Q := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc Qᴴ Aᴴ Q]

private lemma re_inner_nonneg_of_last_eigenvalue_nonneg {N : ℕ} (hN : 0 < N)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (hlast : 0 ≤ hM.eigenvalues₀ ⟨N - 1, by simpa using Nat.sub_lt hN zero_lt_one⟩)
    (y : EuclideanSpace ℂ (Fin N)) :
    0 ≤ RCLike.re ⟪y, M.toEuclideanLin y⟫_ℂ := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hM
  rw [← hT y y, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace_fin y]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  have hle : i ≤ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := Nat.le_pred_of_lt i.isLt
  have hanti := hT.eigenvalues_antitone finrank_euclideanSpace_fin hle
  rw [eigenvalues₀_fin_eq hM ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩] at hanti
  exact hlast.trans (by simpa using hanti)

private lemma imagPart_eq_zero_of_liSzeSet_top {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet N (by simpa using Nat.sub_lt hN zero_lt_one) A) :
    imagPartMatrix A = 0 := by
  let G := imagPartMatrix A
  have hT_G := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_imagPartMatrix A)
  have hsign (θ : ℝ) (c : ℂ)
      (hmat : Complex.exp (Complex.I * (θ : ℂ)) • A +
        Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ = c • G)
      (y : EuclideanSpace ℂ (Fin N)) :
      0 ≤ RCLike.re ⟪y, (c • G).toEuclideanLin y⟫_ℂ := by
    have hrot := (mem_liSzeSet_iff).mp h0 θ
    simp only [mul_zero, star_zero, add_zero, Complex.zero_re] at hrot
    have hM : (c • G).IsHermitian := by
      rw [← hmat]; exact isHermitian_exp_smul_add_conjTranspose A θ
    have hlast : 0 ≤ hM.eigenvalues₀ ⟨N - 1, by simpa using Nat.sub_lt hN zero_lt_one⟩ := by
      have hc : (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀
          ⟨N - 1, by simpa using Nat.sub_lt hN zero_lt_one⟩ =
          hM.eigenvalues₀ ⟨N - 1, by simpa using Nat.sub_lt hN zero_lt_one⟩ := by
        congr 1
      rwa [← hc]
    exact re_inner_nonneg_of_last_eigenvalue_nonneg hN hM hlast y
  have hneg2 : ∀ y, 0 ≤ RCLike.re ⟪y, ((-2 : ℂ) • G).toEuclideanLin y⟫_ℂ :=
    hsign (Real.pi / 2) (-2) (by
      rw [exp_smul_add_conjTranspose_eq_two_smul, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ext i j; simp [G])
  have hpos2 : ∀ y, 0 ≤ RCLike.re ⟪y, ((2 : ℂ) • G).toEuclideanLin y⟫_ℂ :=
    hsign (-(Real.pi / 2)) 2 (by
      rw [exp_smul_add_conjTranspose_eq_two_smul, Real.cos_neg, Real.cos_pi_div_two,
        Real.sin_neg, Real.sin_pi_div_two]
      ext i j; simp [G])
  rw [← Matrix.forall_inner_toEuclideanLin_eq_zero_iff]
  intro y
  have h1 := hneg2 y
  have h2 := hpos2 y
  rw [map_smul, LinearMap.smul_apply, inner_smul_right] at h1 h2
  have hre : RCLike.re ⟪y, G.toEuclideanLin y⟫_ℂ = 0 := by
    have h1' : RCLike.re ((-2 : ℂ) * ⟪y, G.toEuclideanLin y⟫_ℂ) =
        (-2 : ℝ) * RCLike.re ⟪y, G.toEuclideanLin y⟫_ℂ := by simp
    have h2' : RCLike.re ((2 : ℂ) * ⟪y, G.toEuclideanLin y⟫_ℂ) =
        (2 : ℝ) * RCLike.re ⟪y, G.toEuclideanLin y⟫_ℂ := by simp
    linarith
  have him : (⟪y, G.toEuclideanLin y⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪y, G.toEuclideanLin y⟫_ℂ = ⟪y, G.toEuclideanLin y⟫_ℂ :=
      (inner_conj_symm (G.toEuclideanLin y) y).trans (hT_G y y)
    have him' := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him'
    linarith
  exact Complex.ext hre him

private lemma isometry_of_conjTranspose_mul_self_eq_one {N m : ℕ}
    (Q : Matrix (Fin N) (Fin m) ℂ) (hQ1 : Qᴴ * Q = 1) (x : EuclideanSpace ℂ (Fin m)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have h1 : ⟪Q.toEuclideanLin x, Q.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    have hxy (v : EuclideanSpace ℂ (Fin m)) : (Q.toEuclideanLin v).ofLp = Q *ᵥ v.ofLp := rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, hxy]
    have h0 : ∑ i : Fin N, (Q *ᵥ x.ofLp) i * star ((Q *ᵥ x.ofLp) i) =
        star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) := by
      simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h0, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ1, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : RCLike.re (RCLike.ofReal (‖Q.toEuclideanLin x‖ ^ 2) : ℂ) =
      RCLike.re (RCLike.ofReal (‖x‖ ^ 2) : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K] using congrArg RCLike.re h1
  rw [RCLike.ofReal_re, RCLike.ofReal_re] at h2
  nlinarith [norm_nonneg (Q.toEuclideanLin x), norm_nonneg x]

private lemma compression_liSze_of_imag_zero {N k m : ℕ} (hk1 : 1 ≤ k) (hk : k < N)
    (hm_eq : m = N - 1) {A : Matrix (Fin N) (Fin N) ℂ}
    (Q : Matrix (Fin N) (Fin m) ℂ) (hQ1 : Qᴴ * Q = 1)
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) A) :
    (0 : ℂ) ∈ liSzeSet k (by simpa using (by omega : k - 1 < m)) (Qᴴ * A * Q) := by
  have hkm : k - 1 < m := by omega
  simp only [mem_liSzeSet_iff, mul_zero, star_zero, add_zero, Complex.zero_re]
  intro θ
  let Hθ := Complex.exp (Complex.I * (θ : ℂ)) • A + Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ
  have hHθ : Hθ.IsHermitian := isHermitian_exp_smul_add_conjTranspose A θ
  let Bθ := Complex.exp (Complex.I * (θ : ℂ)) • (Qᴴ * A * Q) +
    Complex.exp (-(Complex.I * (θ : ℂ))) • (Qᴴ * A * Q)ᴴ
  have hBθ : Bθ.IsHermitian := isHermitian_exp_smul_add_conjTranspose (Qᴴ * A * Q) θ
  have hBθ_eq : Bθ = Qᴴ * Hθ * Q := exp_smul_conjTranspose_mul_mul Q A θ
  let ι_Q : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    { toLinearMap := Q.toEuclideanLin
      norm_map' := isometry_of_conjTranspose_mul_self_eq_one Q hQ1 }
  have hST : ∀ x : EuclideanSpace ℂ (Fin m),
      ⟪Bθ.toEuclideanLin x, x⟫_ℂ = ⟪Hθ.toEuclideanLin (ι_Q x), ι_Q x⟫_ℂ := fun x ↦ by
    rw [isSymmetric_toEuclideanLin_iff.mpr hBθ x x,
      isSymmetric_toEuclideanLin_iff.mpr hHθ (ι_Q x) (ι_Q x), hBθ_eq]
    exact (inner_toEuclideanLin_comp_eq Q Hθ x x).symm
  have hinter := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    (isSymmetric_toEuclideanLin_iff.mpr hHθ) (isSymmetric_toEuclideanLin_iff.mpr hBθ)
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin ι_Q hST (by omega : m ≤ N) ⟨k - 1, hkm⟩
  have hidx : Fin.cast (Nat.add_sub_of_le (by omega : m ≤ N))
      ((⟨k - 1, hkm⟩ : Fin m).addNat (N - m)) = ⟨k, hk⟩ := by
    ext; simp [hm_eq]; omega
  rw [hidx, eigenvalues₀_fin_eq hHθ ⟨k, hk⟩, eigenvalues₀_fin_eq hBθ ⟨k - 1, hkm⟩] at hinter
  have h0θ := (mem_liSzeSet_iff).mp h0 θ
  simp only [mul_zero, star_zero, add_zero, Complex.zero_re] at h0θ
  have h1 : (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀
      ⟨(k + 1) - 1, by simpa using hk⟩ =
      hHθ.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩) := by
    congr 2
  have h2 : hBθ.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm ⟨k - 1, hkm⟩) =
      (isHermitian_exp_smul_add_conjTranspose (Qᴴ * A * Q) θ).eigenvalues₀
        ⟨k - 1, by simpa using hkm⟩ := by
    congr 2
  rw [h1] at h0θ
  rw [← h2]
  exact h0θ.trans hinter

private lemma compression_liSze_of_imag_ne_zero_sin_ne_zero {N k m : ℕ} (hk1 : 1 ≤ k)
    (hkN : k + 1 < N) (hm_eq : m = N - 2) {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using (by omega : k < N)) A)
    {v₁ : EuclideanSpace ℂ (Fin N)}
    (hv₁_H : (realPartMatrix A).toEuclideanLin v₁ = 0)
    (hv₁_G : ⟪v₁, (imagPartMatrix A).toEuclideanLin v₁⟫_ℂ = 0)
    (hg₁_ne : (imagPartMatrix A).toEuclideanLin v₁ ≠ 0)
    (Q : Matrix (Fin N) (Fin m) ℂ) (hQ1 : Qᴴ * Q = 1)
    (hQ_orth_v₁ : ∀ w : EuclideanSpace ℂ (Fin m), ⟪v₁, Q.toEuclideanLin w⟫_ℂ = 0)
    (hQ_orth_g₁ : ∀ w : EuclideanSpace ℂ (Fin m),
      ⟪(imagPartMatrix A).toEuclideanLin v₁, Q.toEuclideanLin w⟫_ℂ = 0)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    0 ≤ (isHermitian_cos_sub_sin (Qᴴ * A * Q) θ).eigenvalues₀
      ⟨k - 1, by simpa using (by omega : k - 1 < m)⟩ := by
  have hk : k < N := by omega
  have hkm : k - 1 < m := by omega
  let H := realPartMatrix A
  let G := imagPartMatrix A
  let X : Matrix (Fin N) (Fin N) ℂ := (Real.cos θ : ℂ) • H - (Real.sin θ : ℂ) • G
  have hX : X.IsHermitian := isHermitian_cos_sub_sin A θ
  have hT_X := isSymmetric_toEuclideanLin_iff.mpr hX
  let B : Matrix (Fin m) (Fin m) ℂ := Qᴴ * X * Q
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul Q hX
  have hB_eig_congr : (isHermitian_cos_sub_sin (Qᴴ * A * Q) θ).eigenvalues₀
      ⟨k - 1, by simpa using hkm⟩ =
      hB.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm ⟨k - 1, hkm⟩) := by
    congr 2
    rw [realPartMatrix_conjTranspose_mul_mul, imagPartMatrix_conjTranspose_mul_mul]
    simp only [B, X, H, G, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hB_eig_congr]
  by_contra hlt
  have hB_neg : hB.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm ⟨k - 1, hkm⟩) < 0 :=
    lt_of_not_ge hlt
  let hT_B := isSymmetric_toEuclideanLin_iff.mpr hB
  let bB := hT_B.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m))
  let μB := hT_B.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m))
  have hμB_neg : μB ⟨k - 1, hkm⟩ < 0 := by
    have heq := eigenvalues₀_fin_eq hB ⟨k - 1, hkm⟩
    change μB ⟨k - 1, hkm⟩ = hB.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm ⟨k - 1, hkm⟩)
      at heq
    rwa [heq]
  let s_D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ k - 1 ≤ (i : ℕ)
  let s_lt : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k - 1
  have hs_lt_eq : s_lt = Finset.univ.image (Fin.castLE hkm.le) := by
    ext i
    simp only [s_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hs_lt_card : s_lt.card = k - 1 := by
    rw [hs_lt_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hkm.le), Finset.card_fin]
  have hs_D_card : s_D.card = m - (k - 1) := by
    have hu : s_lt ∪ s_D = Finset.univ := by
      ext i
      simp only [s_lt, s_D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge (i : ℕ) (k - 1))
    have hd : Disjoint s_lt s_D := Finset.disjoint_left.mpr fun i h1 h2 ↦
      absurd (Finset.mem_filter.mp h1).2 (not_lt_of_ge (Finset.mem_filter.mp h2).2)
    have hsum : s_lt.card + s_D.card = m := by
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
    omega
  let W_D : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := bB.spanIndices (s_D : Set (Fin m))
  have hW_D_dim : Module.finrank ℂ W_D = m - (k - 1) := by
    rw [bB.finrank_spanIndices s_D, hs_D_card]
  have hW_D_neg : ∀ w ∈ W_D, w ≠ 0 → RCLike.re ⟪w, B.toEuclideanLin w⟫_ℂ < 0 := by
    intro w hw hw_ne
    have hle := hT_B.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace_fin
      (fun i hi ↦ by
        have hle' : (⟨k - 1, hkm⟩ : Fin m) ≤ i :=
          Fin.mk_le_mk.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        exact hT_B.eigenvalues_antitone finrank_euclideanSpace_fin hle') hw
    rw [← hT_B w w]
    have hns : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    exact lt_of_le_of_lt hle (mul_neg_of_neg_of_pos hμB_neg hns)
  have hW_D_nonpos : ∀ w ∈ W_D, RCLike.re ⟪w, B.toEuclideanLin w⟫_ℂ ≤ 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp
    · exact (hW_D_neg w hw hw0).le
  let g₁ : EuclideanSpace ℂ (Fin N) := G.toEuclideanLin v₁
  have hg₁_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁_ne
  let u₂ : EuclideanSpace ℂ (Fin N) := ((‖g₁‖⁻¹ : ℝ) : ℂ) • g₁
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg₁_pos.le),
      inv_mul_cancel₀ hg₁_pos.ne']
  have hv₁_u₂ : ⟪v₁, u₂⟫_ℂ = 0 := by
    rw [inner_smul_right, show ⟪v₁, g₁⟫_ℂ = 0 from hv₁_G, mul_zero]
  have hu₂_v₁ : ⟪u₂, v₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hv₁_u₂, map_zero]
  have hQ_orth_u₂ : ∀ w : EuclideanSpace ℂ (Fin m), ⟪u₂, Q.toEuclideanLin w⟫_ℂ = 0 := fun w ↦ by
    rw [inner_smul_left, hQ_orth_g₁ w, mul_zero]
  have hQ_u₂_orth : ∀ w : EuclideanSpace ℂ (Fin m), ⟪Q.toEuclideanLin w, u₂⟫_ℂ = 0 := fun w ↦ by
    rw [← inner_conj_symm, hQ_orth_u₂ w, map_zero]
  have hQ_v₁_orth : ∀ w : EuclideanSpace ℂ (Fin m), ⟪Q.toEuclideanLin w, v₁⟫_ℂ = 0 := fun w ↦ by
    rw [← inner_conj_symm, hQ_orth_v₁ w, map_zero]
  let a : ℝ := -Real.sin θ * ‖g₁‖
  have ha_ne : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hsin) hg₁_pos.ne'
  have hXv₁ : X.toEuclideanLin v₁ = (a : ℂ) • u₂ := by
    have hX_split : X.toEuclideanLin v₁ =
        (Real.cos θ : ℂ) • H.toEuclideanLin v₁ - (Real.sin θ : ℂ) • G.toEuclideanLin v₁ := by
      simp [X, map_sub, map_smul]
    rw [hX_split, hv₁_H, smul_zero, zero_sub]
    dsimp only [a, u₂, g₁]
    rw [smul_smul, ← Complex.ofReal_mul]
    have hmul : -Real.sin θ * ‖g₁‖ * ‖g₁‖⁻¹ = -Real.sin θ := by
      rw [mul_assoc, mul_inv_cancel₀ hg₁_pos.ne', mul_one]
    rw [hmul, Complex.ofReal_neg, neg_smul]
  have huu : ⟪u₂, u₂⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₂_norm, RCLike.ofReal_one, one_pow]
  have hv₁Xv₁ : ⟪v₁, X.toEuclideanLin v₁⟫_ℂ = 0 := by
    rw [hXv₁, inner_smul_right, hv₁_u₂, mul_zero]
  have hv₁Xu₂ : ⟪v₁, X.toEuclideanLin u₂⟫_ℂ = (a : ℂ) := by
    rw [← hT_X v₁ u₂, hXv₁, inner_smul_left, Complex.conj_ofReal, huu, mul_one]
  have hu₂Xv₁ : ⟪u₂, X.toEuclideanLin v₁⟫_ℂ = (a : ℂ) := by
    rw [hXv₁, inner_smul_right, huu, mul_one]
  have hv₁XQ : ∀ w, ⟪v₁, X.toEuclideanLin (Q.toEuclideanLin w)⟫_ℂ = 0 := fun w ↦ by
    rw [← hT_X v₁ _, hXv₁, inner_smul_left, hQ_orth_u₂ w, mul_zero]
  have hQXv₁ : ∀ w, ⟪Q.toEuclideanLin w, X.toEuclideanLin v₁⟫_ℂ = 0 := fun w ↦ by
    rw [hXv₁, inner_smul_right, hQ_u₂_orth w, mul_zero]
  let b_u : ℝ := RCLike.re ⟪u₂, X.toEuclideanLin u₂⟫_ℂ
  have hu₂Xu₂ : ⟪u₂, X.toEuclideanLin u₂⟫_ℂ = (b_u : ℂ) := by
    have him : (⟪u₂, X.toEuclideanLin u₂⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪u₂, X.toEuclideanLin u₂⟫_ℂ = ⟪u₂, X.toEuclideanLin u₂⟫_ℂ :=
        (inner_conj_symm (X.toEuclideanLin u₂) u₂).trans (hT_X u₂ u₂)
      have him' := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him'
      linarith
    exact Complex.ext rfl him
  let ℓ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ ⟪u₂, X.toEuclideanLin (Q.toEuclideanLin w)⟫_ℂ
      map_add' := fun w₁ w₂ ↦ by simp only [map_add, inner_add_right]
      map_smul' := fun c w ↦ by
        simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply] }
  have hQXu₂ : ∀ w, ⟪Q.toEuclideanLin w, X.toEuclideanLin u₂⟫_ℂ = starRingEnd ℂ (ℓ w) := fun w ↦ by
    rw [← hT_X (Q.toEuclideanLin w) u₂, ← inner_conj_symm]
    rfl
  let c₁ : ℂ := ((-((b_u + 1) / (2 * a)) : ℝ) : ℂ)
  let c₂ : ℂ := ((a⁻¹ : ℝ) : ℂ)
  let Φ : ℂ × ↥W_D →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    { toFun := fun sw ↦ (c₁ * sw.1 - c₂ * ℓ sw.2.1) • v₁ + sw.1 • u₂ + Q.toEuclideanLin sw.2.1
      map_add' := fun sw₁ sw₂ ↦ by
        ext i
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r sw ↦ by
        ext i
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, w⟩ hsw
    have hu₂_dot : ⟪u₂, Φ (s, w)⟫_ℂ = 0 := by rw [hsw, inner_zero_right]
    have hs0 : s = 0 := by
      change ⟪u₂, (c₁ * s - c₂ * ℓ w.1) • v₁ + s • u₂ + Q.toEuclideanLin w.1⟫_ℂ = 0 at hu₂_dot
      rwa [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hu₂_v₁,
        hQ_orth_u₂ w.1, mul_zero, zero_add, add_zero, huu, mul_one] at hu₂_dot
    subst hs0
    have hQ_dot : ⟪Q.toEuclideanLin w.1, Φ (0, w)⟫_ℂ = 0 := by rw [hsw, inner_zero_right]
    change ⟪Q.toEuclideanLin w.1, (c₁ * 0 - c₂ * ℓ w.1) • v₁ + (0 : ℂ) • u₂ +
      Q.toEuclideanLin w.1⟫_ℂ = 0 at hQ_dot
    rw [inner_add_right, inner_add_right, inner_smul_right, zero_smul, inner_zero_right, add_zero,
      hQ_v₁_orth w.1, mul_zero, zero_add] at hQ_dot
    have hw_norm : ‖Q.toEuclideanLin w.1‖ = 0 := norm_eq_zero.mpr (inner_self_eq_zero.mp hQ_dot)
    rw [isometry_of_conjTranspose_mul_self_eq_one Q hQ1] at hw_norm
    exact Prod.ext rfl (Subtype.ext (norm_eq_zero.mp hw_norm))
  have hΦ_neg : ∀ sw : ℂ × ↥W_D, sw ≠ 0 →
      RCLike.re ⟪Φ sw, X.toEuclideanLin (Φ sw)⟫_ℂ < 0 := by
    rintro ⟨s, w⟩ hne
    let α : ℂ := c₁ * s - c₂ * ℓ w.1
    have hinner : ⟪Φ (s, w), X.toEuclideanLin (Φ (s, w))⟫_ℂ =
        starRingEnd ℂ α * (s * (a : ℂ)) + starRingEnd ℂ s * (α * (a : ℂ)) +
          starRingEnd ℂ s * (s * (b_u : ℂ)) +
          (starRingEnd ℂ s * ℓ w.1 + s * starRingEnd ℂ (ℓ w.1)) +
          ⟪w.1, B.toEuclideanLin w.1⟫_ℂ := by
      change ⟪α • v₁ + s • u₂ + Q.toEuclideanLin w.1,
        X.toEuclideanLin (α • v₁ + s • u₂ + Q.toEuclideanLin w.1)⟫_ℂ = _
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hv₁Xv₁, hv₁Xu₂, hu₂Xv₁, hv₁XQ w.1, hQXv₁ w.1, hu₂Xu₂, hQXu₂ w.1,
        inner_toEuclideanLin_comp_eq Q X w.1 w.1, mul_zero, add_zero, zero_add]
      have hℓ : ℓ w.1 = ⟪u₂, X.toEuclideanLin (Q.toEuclideanLin w.1)⟫_ℂ := rfl
      rw [← hℓ]
      dsimp only [B]
      ring
    have hαa : α * (a : ℂ) = -(((b_u + 1) / 2 : ℝ) : ℂ) * s - ℓ w.1 := by
      simp only [α, c₁, c₂]
      push_cast
      field_simp [ha_ne]
    have hss : starRingEnd ℂ s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    have hre1 : (starRingEnd ℂ α * (s * (a : ℂ)) + starRingEnd ℂ s * (α * (a : ℂ))).re =
        -(b_u + 1) * ‖s‖ ^ 2 - 2 * (starRingEnd ℂ s * ℓ w.1).re := by
      have hconj : starRingEnd ℂ α * (s * (a : ℂ)) =
          starRingEnd ℂ (starRingEnd ℂ s * (α * (a : ℂ))) := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
        ring
      rw [hconj, Complex.add_re, Complex.conj_re, hαa]
      have hs_mul : starRingEnd ℂ s * (-(((b_u + 1) / 2 : ℝ) : ℂ) * s - ℓ w.1) =
          -(((b_u + 1) / 2 : ℝ) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ s * ℓ w.1 := by
        rw [mul_sub, ← mul_assoc, mul_comm (starRingEnd ℂ s), mul_assoc, hss]
      rw [hs_mul]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hre2 : (starRingEnd ℂ s * (s * (b_u : ℂ))).re = b_u * ‖s‖ ^ 2 := by
      rw [← mul_assoc, hss, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hre3 : (starRingEnd ℂ s * ℓ w.1 + s * starRingEnd ℂ (ℓ w.1)).re =
        2 * (starRingEnd ℂ s * ℓ w.1).re := by
      have hc : s * starRingEnd ℂ (ℓ w.1) = starRingEnd ℂ (starRingEnd ℂ s * ℓ w.1) := by
        simp
      rw [hc, Complex.add_re, Complex.conj_re]
      ring
    have hre_tot : RCLike.re ⟪Φ (s, w), X.toEuclideanLin (Φ (s, w))⟫_ℂ =
        -‖s‖ ^ 2 + RCLike.re ⟪w.1, B.toEuclideanLin w.1⟫_ℂ := by
      change (⟪Φ (s, w), X.toEuclideanLin (Φ (s, w))⟫_ℂ).re = _
      rw [hinner, Complex.add_re, Complex.add_re, Complex.add_re, hre1, hre2, hre3]
      change _ = -‖s‖ ^ 2 + (⟪w.1, B.toEuclideanLin w.1⟫_ℂ).re
      ring
    rw [hre_tot]
    by_cases hs0 : s = 0
    · have hw_ne : w.1 ≠ 0 := fun hw0 ↦ hne (Prod.ext hs0 (Subtype.ext hw0))
      have hB_lt := hW_D_neg w.1 w.2 hw_ne
      rw [hs0, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add]
      exact hB_lt
    · have hs_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0)
      have hB_le := hW_D_nonpos w.1 w.2
      linarith
  have hX_eig_nn : 0 ≤ hX.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩) := by
    have hrot := (mem_liSzeSet_iff).mp h0 θ
    simp only [mul_zero, star_zero, add_zero, Complex.zero_re] at hrot
    have h2X : ((2 : ℝ) : ℂ) • X = Complex.exp (Complex.I * (θ : ℂ)) • A +
        Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ := by
      have h2_c : ((2 : ℝ) : ℂ) = 2 := by norm_num
      rw [h2_c]
      exact (exp_smul_add_conjTranspose_eq_two_smul A θ).symm
    have hS : (((2 : ℝ) : ℂ) • X).IsHermitian := by
      rw [h2X]; exact isHermitian_exp_smul_add_conjTranspose A θ
    have hcongr : (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀
        ⟨(k + 1) - 1, by simpa using hk⟩ =
        hS.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩) := by
      congr 2; exact h2X.symm
    rw [hcongr, eigenvalues₀_smul_nonneg hX zero_le_two] at hrot
    exact nonneg_of_mul_nonneg_right hrot zero_lt_two
  obtain ⟨V_top, hV_dim, hV_low⟩ :=
    hT_X.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace_fin ⟨k, hk⟩
  have hΦ_dim : Module.finrank ℂ (LinearMap.range Φ) = N - k := by
    rw [← (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq, Module.finrank_prod, Module.finrank_self,
      hW_D_dim, hm_eq]
    omega
  have hlt_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) <
      Module.finrank ℂ V_top + Module.finrank ℂ (LinearMap.range Φ) := by
    rw [finrank_euclideanSpace_fin, hV_dim, hΦ_dim, Fin.val_mk]
    omega
  obtain ⟨y, hy_mem, hy_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.inf_ne_bot_of_finrank_lt hlt_dim)
  obtain ⟨hyV, hyΦ⟩ := Submodule.mem_inf.mp hy_mem
  obtain ⟨sw, rfl⟩ := LinearMap.mem_range.mp hyΦ
  have hsw_ne : sw ≠ 0 := fun h ↦ hy_ne (by simp [h])
  have hy_norm_pos : 0 < ‖Φ sw‖ := norm_pos_iff.mpr hy_ne
  let u : EuclideanSpace ℂ (Fin N) := ((‖Φ sw‖⁻¹ : ℝ) : ℂ) • Φ sw
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm_pos.le),
      inv_mul_cancel₀ hy_norm_pos.ne']
  have hge : 0 ≤ RCLike.re ⟪X.toEuclideanLin u, u⟫_ℂ := by
    rw [← eigenvalues₀_fin_eq hX ⟨k, hk⟩] at hX_eig_nn
    exact hX_eig_nn.trans (hV_low u (Submodule.smul_mem _ _ hyV) hu1)
  have hu_eq : RCLike.re ⟪u, X.toEuclideanLin u⟫_ℂ =
      (‖Φ sw‖ ^ 2)⁻¹ * RCLike.re ⟪Φ sw, X.toEuclideanLin (Φ sw)⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul]
    have hmul : RCLike.re (((‖Φ sw‖⁻¹ * ‖Φ sw‖⁻¹ : ℝ) : ℂ) *
          ⟪Φ sw, X.toEuclideanLin (Φ sw)⟫_ℂ) =
        (‖Φ sw‖⁻¹ * ‖Φ sw‖⁻¹) * RCLike.re ⟪Φ sw, X.toEuclideanLin (Φ sw)⟫_ℂ := by simp
    rw [hmul, ← mul_inv, ← sq]
  rw [hT_X u u] at hge
  have hy_nonneg : 0 ≤ RCLike.re ⟪Φ sw, X.toEuclideanLin (Φ sw)⟫_ℂ := by
    rw [hu_eq] at hge
    exact nonneg_of_mul_nonneg_right hge (inv_pos.mpr (sq_pos_of_pos hy_norm_pos))
  exact absurd (hΦ_neg sw hsw_ne) (not_lt_of_ge hy_nonneg)

private lemma compression_liSze_of_imag_ne_zero {N k m : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 < N)
    (hm_eq : m = N - 2) {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using (by omega : k < N)) A)
    {v₁ : EuclideanSpace ℂ (Fin N)}
    (hv₁_H : (realPartMatrix A).toEuclideanLin v₁ = 0)
    (hv₁_G : ⟪v₁, (imagPartMatrix A).toEuclideanLin v₁⟫_ℂ = 0)
    (hg₁_ne : (imagPartMatrix A).toEuclideanLin v₁ ≠ 0)
    (Q : Matrix (Fin N) (Fin m) ℂ) (hQ1 : Qᴴ * Q = 1)
    (hQ_orth_v₁ : ∀ w : EuclideanSpace ℂ (Fin m), ⟪v₁, Q.toEuclideanLin w⟫_ℂ = 0)
    (hQ_orth_g₁ : ∀ w : EuclideanSpace ℂ (Fin m),
      ⟪(imagPartMatrix A).toEuclideanLin v₁, Q.toEuclideanLin w⟫_ℂ = 0) :
    (0 : ℂ) ∈ liSzeSet k (by simpa using (by omega : k - 1 < m)) (Qᴴ * A * Q) := by
  have hkm : k - 1 < m := by omega
  simp only [mem_liSzeSet_iff, mul_zero, star_zero, add_zero, Complex.zero_re]
  intro θ
  let Bmat := Qᴴ * A * Q
  have hcos_nn : 0 ≤ (isHermitian_cos_sub_sin Bmat θ).eigenvalues₀ ⟨k - 1, by simpa using hkm⟩ := by
    by_cases hsin : Real.sin θ ≠ 0
    · exact compression_liSze_of_imag_ne_zero_sin_ne_zero hk1 hkN hm_eq h0 hv₁_H hv₁_G
        hg₁_ne Q hQ1 hQ_orth_v₁ hQ_orth_g₁ hsin
    · rw [not_ne_iff] at hsin
      by_contra hlt
      let v : ℝ := (isHermitian_cos_sub_sin Bmat θ).eigenvalues₀ ⟨k - 1, by simpa using hkm⟩
      have hv_neg : v < 0 := lt_of_not_ge hlt
      let HB := realPartMatrix Bmat
      let GB := imagPartMatrix Bmat
      let M_ent : ℝ := ∑ i : Fin m, ∑ j : Fin m, (‖HB i j‖ + ‖GB i j‖) + 1
      have hM_pos : 0 < M_ent := by
        have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (‖HB i j‖ + ‖GB i j‖) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have h_le_M : ∀ i j : Fin m, ‖HB i j‖ ≤ M_ent ∧ ‖GB i j‖ ≤ M_ent := fun i j ↦ by
        have h1 : ‖HB i j‖ + ‖GB i j‖ ≤ ∑ j' : Fin m, (‖HB i j'‖ + ‖GB i j'‖) :=
          Finset.single_le_sum (f := fun j' ↦ ‖HB i j'‖ + ‖GB i j'‖)
            (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        have h2 : ∑ j' : Fin m, (‖HB i j'‖ + ‖GB i j'‖) ≤
            ∑ i' : Fin m, ∑ j' : Fin m, (‖HB i' j'‖ + ‖GB i' j'‖) :=
          Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, (‖HB i' j'‖ + ‖GB i' j'‖))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
        exact ⟨by linarith [norm_nonneg (GB i j)], by linarith [norm_nonneg (HB i j)]⟩
      let f_err : ℝ → ℝ := fun t ↦
        (Fintype.card (Fin m) : ℝ) * ((|Real.cos t - Real.cos θ| + |Real.sin t - Real.sin θ|) *
          M_ent)
      have hf_cont : ContinuousAt f_err θ := Continuous.continuousAt (continuous_const.mul
        (((Real.continuous_cos.sub continuous_const).abs.add
          ((Real.continuous_sin.sub continuous_const).abs)).mul continuous_const))
      have hf_θ : f_err θ = 0 := by simp [f_err]
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hf_cont (-v / 2) (by linarith)
      let δ : ℝ := min (δ₀ / 2) 1
      have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
      have hδ_lt_pi : δ < Real.pi :=
        lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le one_lt_two Real.two_le_pi)
      have hsin_pert : Real.sin (θ + δ) ≠ 0 := by
        rw [Real.sin_add, hsin, zero_mul, zero_add]
        have hcos_ne : Real.cos θ ≠ 0 := by
          intro hc; have h1 := Real.cos_sq_add_sin_sq θ; rw [hc, hsin] at h1; norm_num at h1
        exact mul_ne_zero hcos_ne (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi).ne'
      have hge_pert := compression_liSze_of_imag_ne_zero_sin_ne_zero hk1 hkN hm_eq h0
        hv₁_H hv₁_G hg₁_ne Q hQ1 hQ_orth_v₁ hQ_orth_g₁ hsin_pert
      have hdiff := (isHermitian_cos_sub_sin Bmat (θ + δ)).abs_eigenvalues₀_sub_le_of_entry_le
        (isHermitian_cos_sub_sin Bmat θ) (ε := (|Real.cos (θ + δ) - Real.cos θ| +
          |Real.sin (θ + δ) - Real.sin θ|) * M_ent) (fun i j ↦ by
          have hent : ((Real.cos (θ + δ) : ℂ) • HB - (Real.sin (θ + δ) : ℂ) • GB) i j -
              ((Real.cos θ : ℂ) • HB - (Real.sin θ : ℂ) • GB) i j =
              ((Real.cos (θ + δ) - Real.cos θ : ℝ) : ℂ) * HB i j -
                ((Real.sin (θ + δ) - Real.sin θ : ℝ) : ℂ) * GB i j := by
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]; ring
          change ‖((Real.cos (θ + δ) : ℂ) • HB - (Real.sin (θ + δ) : ℂ) • GB) i j -
            ((Real.cos θ : ℂ) • HB - (Real.sin θ : ℂ) • GB) i j‖ ≤ _
          rw [hent]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          have h1 := mul_le_mul_of_nonneg_left (h_le_M i j).1
            (abs_nonneg (Real.cos (θ + δ) - Real.cos θ))
          have h2 := mul_le_mul_of_nonneg_left (h_le_M i j).2
            (abs_nonneg (Real.sin (θ + δ) - Real.sin θ))
          linarith) ⟨k - 1, by simpa using hkm⟩
      have hdist : dist (θ + δ) θ < δ₀ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have herr_lt : f_err (θ + δ) < -v / 2 := by
        have hd := hδ₀ hdist
        rw [hf_θ, Real.dist_eq, sub_zero, abs_of_nonneg] at hd
        · exact hd
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hM_pos.le)
      have hlt0 := (abs_lt.mp (lt_of_le_of_lt hdiff herr_lt)).2
      linarith
  have h2B : Complex.exp (Complex.I * (θ : ℂ)) • Bmat +
      Complex.exp (-(Complex.I * (θ : ℂ))) • Bmatᴴ =
      ((2 : ℝ) : ℂ) • ((Real.cos θ : ℂ) • realPartMatrix Bmat -
        (Real.sin θ : ℂ) • imagPartMatrix Bmat) := exp_smul_add_conjTranspose_eq_two_smul Bmat θ
  have hS : (((2 : ℝ) : ℂ) • ((Real.cos θ : ℂ) • realPartMatrix Bmat -
      (Real.sin θ : ℂ) • imagPartMatrix Bmat)).IsHermitian := by
    rw [← h2B]; exact isHermitian_exp_smul_add_conjTranspose Bmat θ
  have hcongr : (isHermitian_exp_smul_add_conjTranspose Bmat θ).eigenvalues₀
      ⟨k - 1, by simpa using hkm⟩ = hS.eigenvalues₀ ⟨k - 1, by simpa using hkm⟩ := by
    congr 1
  rw [hcongr, eigenvalues₀_smul_nonneg (isHermitian_cos_sub_sin Bmat θ) zero_le_two]
  exact mul_nonneg zero_le_two hcos_nn

/-- Inductive boundary step for the Li–Sze characterization on `Fin N`: assuming the rank-`k`
inclusion `0 ∈ LiSze_k(B) → 0 ∈ Λ_k(B)` for all smaller matrices, any matrix `A` with
`0 ∈ LiSze_{k+1}(A)` and `λ_{k+1}(Re(A)) = 0` satisfies `0 ∈ Λ_{k+1}(A)`. -/
theorem mem_higherRankNumericalRange_succ_of_realPart_eig_eq_zero {k : ℕ} (hk1 : 1 ≤ k)
    (ih : ∀ {m : ℕ} (hm : k - 1 < m) (B : Matrix (Fin m) (Fin m) ℂ),
      (0 : ℂ) ∈ liSzeSet k (by simpa using hm) B → (0 : ℂ) ∈ higherRankNumericalRange k B)
    {N : ℕ} (hk : k < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) A)
    (hlam : (isHermitian_realPartMatrix A).eigenvalues₀
      (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩) = 0) :
    (0 : ℂ) ∈ higherRankNumericalRange (k + 1) A := by
  have hlam' : (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_realPartMatrix A)).eigenvalues
      finrank_euclideanSpace_fin ⟨k, hk⟩ = 0 := by
    rw [eigenvalues₀_fin_eq (isHermitian_realPartMatrix A) ⟨k, hk⟩]
    exact hlam
  obtain ⟨v₁, hv₁_norm, hv₁_H, hv₁_G⟩ := exists_unit_ker_realPart_imagPart_zero hk h0 hlam'
  let H := realPartMatrix A
  let G := imagPartMatrix A
  let g₁ : EuclideanSpace ℂ (Fin N) := G.toEuclideanLin v₁
  let S_span : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ {v₁, g₁}
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := S_spanᗮ
  let m : ℕ := Module.finrank ℂ M
  let bM : OrthonormalBasis (Fin m) ℂ M := stdOrthonormalBasis ℂ M
  let Q : Matrix (Fin N) (Fin m) ℂ := Matrix.of fun i j ↦ (bM j : EuclideanSpace ℂ (Fin N)).ofLp i
  have hQ1 : Qᴴ * Q = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Q]
    have hinner : (∑ i : Fin N, star ((bM j₁ : EuclideanSpace ℂ (Fin N)).ofLp i) *
        (bM j₂ : EuclideanSpace ℂ (Fin N)).ofLp i) = ⟪bM j₁, bM j₂⟫_ℂ := by
      change _ = ⟪(bM j₁ : EuclideanSpace ℂ (Fin N)), (bM j₂ : EuclideanSpace ℂ (Fin N))⟫_ℂ
      simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner]
    by_cases hj : j₁ = j₂
    · subst hj; rw [bM.inner_eq_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [bM.inner_eq_zero hj, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  have h_ofLp_sum : ∀ (s : Finset (Fin m)) (f : Fin m → EuclideanSpace ℂ (Fin N)) (i : Fin N),
      (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := fun s f i ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ihs => simp only [Finset.sum_cons, PiLp.add_apply, ihs]
  have hQ_mem : ∀ w : EuclideanSpace ℂ (Fin m), Q.toEuclideanLin w ∈ M := by
    intro w
    have hsum : Q.toEuclideanLin w = ∑ j : Fin m, w.ofLp j • (bM j : EuclideanSpace ℂ (Fin N)) := by
      apply WithLp.ofLp_injective 2
      ext i
      change (Q *ᵥ w.ofLp) i = (∑ j : Fin m, w.ofLp j • (bM j : EuclideanSpace ℂ (Fin N))).ofLp i
      rw [h_ofLp_sum]
      simp only [mulVec, dotProduct, Q, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bM j).2
  have hQ_orth_v₁ : ∀ w : EuclideanSpace ℂ (Fin m), ⟪v₁, Q.toEuclideanLin w⟫_ℂ = 0 := fun w ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert v₁ {g₁})) (hQ_mem w)
  have hQ_orth_g₁ : ∀ w : EuclideanSpace ℂ (Fin m), ⟪g₁, Q.toEuclideanLin w⟫_ℂ = 0 := fun w ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert_of_mem v₁ (Set.mem_singleton g₁))) (hQ_mem w)
  have hW_ex : ∃ W : Matrix (Fin m) (Fin k) ℂ,
      Wᴴ * W = 1 ∧ Wᴴ * (Qᴴ * A * Q) * W = 0 := by
    by_cases hg₁ : g₁ = 0
    · have hv₁_ne : v₁ ≠ 0 := by
        intro h0v; rw [h0v, norm_zero] at hv₁_norm; exact zero_ne_one hv₁_norm
      have hS_eq : S_span = Submodule.span ℂ {v₁} := by
        dsimp only [S_span]; rw [hg₁, Set.pair_comm, Submodule.span_insert_zero]
      have hS_dim : Module.finrank ℂ S_span = 1 := by
        rw [hS_eq]; exact finrank_span_singleton hv₁_ne
      have hm_eq : m = N - 1 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal S_span
        rw [finrank_euclideanSpace_fin, hS_dim] at hadd
        change 1 + m = N at hadd; omega
      have h0Q := compression_liSze_of_imag_zero hk1 hk hm_eq Q hQ1 h0
      obtain ⟨W, hW1, hWA⟩ := (mem_higherRankNumericalRange_iff).mp (ih (by omega) (Qᴴ * A * Q) h0Q)
      rw [zero_smul] at hWA
      exact ⟨W, hW1, hWA⟩
    · have hkN : k + 1 < N := by
        by_contra hge
        have hEq : k + 1 = N := by omega
        have h0' : (0 : ℂ) ∈ liSzeSet N (by simpa using (by omega : N - 1 < N)) A := by
          subst hEq; exact h0
        have hG0 := imagPart_eq_zero_of_liSzeSet_top (by omega : 0 < N) h0'
        apply hg₁
        change (imagPartMatrix A).toEuclideanLin v₁ = 0
        rw [hG0, map_zero, LinearMap.zero_apply]
      have hlin : LinearIndependent ℂ ![v₁, g₁] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0_dot : ⟪v₁, ∑ i : Fin 2, c i • ![v₁, g₁] i⟫_ℂ = 0 := by
          rw [hc, inner_zero_right]
        rw [Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_smul_right] at h0_dot
        dsimp at h0_dot
        rw [show ⟪v₁, g₁⟫_ℂ = 0 from hv₁_G, mul_zero, add_zero] at h0_dot
        have hvv : ⟪v₁, v₁⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hv₁_norm, RCLike.ofReal_one, one_pow]
        rw [hvv, mul_one] at h0_dot
        have hc1 : c 1 = 0 := by
          rw [Fin.sum_univ_two, h0_dot, zero_smul, zero_add] at hc
          exact (smul_eq_zero.mp hc).resolve_right hg₁
        intro i; fin_cases i <;> assumption
      have hrange : Set.range ![v₁, g₁] = {v₁, g₁} := by
        ext x
        simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hS_eq : S_span = Submodule.span ℂ (Set.range ![v₁, g₁]) := by
        dsimp only [S_span]; rw [hrange]
      have hS_dim : Module.finrank ℂ S_span = 2 := by
        rw [hS_eq, finrank_span_eq_card hlin, Fintype.card_fin]
      have hm_eq : m = N - 2 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal S_span
        rw [finrank_euclideanSpace_fin, hS_dim] at hadd
        change 2 + m = N at hadd; omega
      have h0Q := compression_liSze_of_imag_ne_zero hk1 hkN hm_eq h0 hv₁_H hv₁_G hg₁ Q hQ1
        hQ_orth_v₁ hQ_orth_g₁
      obtain ⟨W, hW1, hWA⟩ := (mem_higherRankNumericalRange_iff).mp (ih (by omega) (Qᴴ * A * Q) h0Q)
      rw [zero_smul] at hWA
      exact ⟨W, hW1, hWA⟩
  obtain ⟨W, hW1, hWA⟩ := hW_ex
  let V : Matrix (Fin N) (Fin (k + 1)) ℂ :=
    Matrix.of fun i j ↦ Fin.cases (v₁.ofLp i) (fun j' ↦ (Q * W) i j') j
  let col : Fin k → EuclideanSpace ℂ (Fin m) := fun j' ↦ WithLp.toLp 2 (fun r ↦ W r j')
  have hV0 : ∀ i, V i 0 = v₁.ofLp i := fun _ ↦ rfl
  have hVs : ∀ j' i, V i j'.succ = (Q.toEuclideanLin (col j')).ofLp i := fun _ _ ↦ rfl
  have hVs' : ∀ j' i, V i j'.succ = (Q * W) i j' := fun _ _ ↦ rfl
  refine (mem_higherRankNumericalRange_iff).mpr ⟨V, ?_, ?_⟩
  · ext a b
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero =>
        rw [entry_conjTranspose_mul V v₁ v₁ 0 0 hV0 hV0, Matrix.one_apply_eq,
          inner_self_eq_norm_sq_to_K, hv₁_norm, RCLike.ofReal_one, one_pow]
      | succ j' =>
        rw [entry_conjTranspose_mul V v₁ (Q.toEuclideanLin (col j')) 0 j'.succ hV0 (hVs j'),
          hQ_orth_v₁ (col j'), Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
    | succ i' =>
      induction b using Fin.cases with
      | zero =>
        rw [entry_conjTranspose_mul V (Q.toEuclideanLin (col i')) v₁ i'.succ 0 (hVs i') hV0,
          ← inner_conj_symm, hQ_orth_v₁ (col i'), map_zero,
          Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      | succ j' =>
        have hmul : (Vᴴ * V) i'.succ j'.succ = ((Q * W)ᴴ * (Q * W)) i' j' := by
          simp only [Matrix.mul_apply, conjTranspose_apply, hVs']
        have hQWW : (Q * W)ᴴ * (Q * W) = 1 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q W, hQ1, Matrix.one_mul,
            hW1]
        rw [hmul, hQWW, Matrix.one_apply, Matrix.one_apply]
        simp [Fin.succ_inj]
  · have hT_H := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_realPartMatrix A)
    have hT_G := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_imagPartMatrix A)
    have hA_split : A.toEuclideanLin = H.toEuclideanLin + Complex.I • G.toEuclideanLin := by
      ext x i
      change (A *ᵥ x.ofLp) i = (H *ᵥ x.ofLp) i + Complex.I * (G *ᵥ x.ofLp) i
      have hmat := matrix_eq_realPart_add_I_imagPart A
      conv_lhs => rw [hmat]
      simp [H, G, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hv₁_Av₁ : ⟪v₁, A.toEuclideanLin v₁⟫_ℂ = 0 := by
      rw [hA_split, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
        hv₁_H, hv₁_G, inner_zero_right, mul_zero, add_zero]
    have hv₁_AQ : ∀ w, ⟪v₁, A.toEuclideanLin (Q.toEuclideanLin w)⟫_ℂ = 0 := fun w ↦ by
      rw [hA_split, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
        ← hT_H v₁ _, hv₁_H, inner_zero_left, zero_add, ← hT_G v₁ _, hQ_orth_g₁ w, mul_zero]
    have hQ_Av₁ : ∀ w, ⟪Q.toEuclideanLin w, A.toEuclideanLin v₁⟫_ℂ = 0 := fun w ↦ by
      rw [hA_split, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
        hv₁_H, inner_zero_right, zero_add, ← inner_conj_symm (Q.toEuclideanLin w) g₁, hQ_orth_g₁ w,
        map_zero, mul_zero]
    ext a b
    rw [zero_smul, Matrix.zero_apply]
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rw [entry_conjTranspose_mul_mul V A v₁ v₁ 0 0 hV0 hV0, hv₁_Av₁]
      | succ j' =>
        rw [entry_conjTranspose_mul_mul V A v₁ _ 0 j'.succ hV0 (hVs j'), hv₁_AQ]
    | succ i' =>
      induction b using Fin.cases with
      | zero => rw [entry_conjTranspose_mul_mul V A _ v₁ i'.succ 0 (hVs i') hV0, hQ_Av₁]
      | succ j' =>
        have hij : (Vᴴ * A * V) i'.succ j'.succ = ((Q * W)ᴴ * A * (Q * W)) i' j' := by
          simp only [Matrix.mul_apply, conjTranspose_apply, hVs']
        have hcomp : (Q * W)ᴴ * A * (Q * W) = 0 := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
          simpa [Matrix.mul_assoc] using hWA
        rw [hij, hcomp, Matrix.zero_apply]

end Papers.arxiv_2410_03744
