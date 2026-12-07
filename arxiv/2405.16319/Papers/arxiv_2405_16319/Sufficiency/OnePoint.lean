module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.CompletePick

import PaperLib.Analysis.OperatorDilation.Parrott
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Linear Dependence Restrictions and One-Point Pick Extensions

This module formalizes the linear-dependence propagation lemma of Section 4.2 and the Parrott
one-point Pick extension characterization of Section 4.2 and Appendix A in McCullough and Tsikalas,
*"The complete Pick property for pairs of kernels and Shimorin's factorization"*
(`arXiv:2405.16319`), under standard Lean axioms:

1. **Gram positive definiteness and single-entry contractive Pick targets**:
   `gram_posDef_of_linearIndependent` proves that linearly independent kernel columns have a
   strictly positive-definite finite Gram matrix, and `exists_pos_pickMatrix_single_posSemidef`
   constructs a strictly positive scalar target `δ > 0` supported at a single node `j` whose Pick
   matrix is positive semidefinite.
2. **Linear dependence propagation for complete Pick pairs**:
   `linearDependent_left_of_isCompletePickPair` proves that if `(k, ℓ)` is a complete Pick pair
   and `ℓ_{z_last} = ∑ i, c i • ℓ_{z_i}` with `ℓ_{z_i}` linearly independent, then for every `j`
   with `c j ≠ 0`, `k_{z_j}` is a scalar multiple of `k_{z_last}`.
3. **One-point Pick extension characterization via Parrott's lemma** (Lemma 4.6 (boringonepoint) and
   Appendix A (1stap)): `exists_pickMatrix_snoc_posSemidef_iff` proves that when
   `ℓ_{z_1}, …, ℓ_{z_n}, ℓ_{z_new}` are linearly independent and `pickMatrix k ℓ z W ⪰ 0`, a
   contractive one-point extension `W_new` exists if and only if the Schur-complement Pick matrix
   `pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W` is positive semidefinite.

## Main declarations

* `Papers.arxiv_2405_16319.gram_posDef_of_linearIndependent`,
  `Papers.arxiv_2405_16319.exists_pos_pickMatrix_single_posSemidef`.
* `Papers.arxiv_2405_16319.linearDependent_left_of_isCompletePickPair`.
* `Papers.arxiv_2405_16319.exists_pickMatrix_snoc_posSemidef_iff`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Lemma 4.4 (deplemma), Eq. (4.3) (elldep), Eq. (4.4) (kdep):
  `exists_pos_pickMatrix_single_posSemidef`, `linearDependent_left_of_isCompletePickPair`.
* Lemma 4.6 (boringonepoint), Appendix A (1stap) (Eq. (A.1) (RWdecomp), Eq. (A.2) (QperpRPperp),
  Eq. (A.3) (RWcompl)): `exists_pickMatrix_snoc_posSemidef_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder Submodule

/-! ### 1. Positivity, Feature-Span, and Gram Helpers -/

section Helpers

variable {X : Type*}

private lemma psd_re_diag_nonneg {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1

private lemma psd_im_diag_zero {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma psd_conj_apply {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    conj (k z w) = k w z := by
  simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma isHermitian_pickMatrix {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) {m N : ℕ}
    (z : Fin m → X) (W : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    (pickMatrix k ℓ z W).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.conjTranspose_apply, pickMatrix_apply, RCLike.star_def, map_sub, map_mul,
    psd_conj_apply hℓ, psd_conj_apply hk]
  have h1 : conj ((1 : Matrix (Fin N) (Fin N) ℂ) b a) = (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
    obtain rfl | hab := eq_or_ne a b
    · simp
    · simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)]
  have h2 : conj ((W j * (W i)ᴴ) b a) = (W i * (W j)ᴴ) a b := by
    simpa [RCLike.star_def, Matrix.conjTranspose_apply] using
      congrFun₂ (Matrix.conjTranspose_mul (W j) (W i)ᴴ) a b
  rw [h1, h2]

private lemma posSemidef_of_isHermitian_re_dotProduct {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hH : M.IsHermitian) (hre : ∀ c : ι → ℂ, 0 ≤ (star c ⬝ᵥ M *ᵥ c).re) :
    M.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun c ↦ RCLike.nonneg_iff.mpr
    ⟨hre c, RCLike.conj_eq_iff_im.mp (by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : conj (M j i) = M i j := by simpa [RCLike.star_def] using hH.apply i j
      rw [hij]; ring)⟩⟩

private lemma pickMatrix_dotProduct_mulVec {k ℓ : X → X → ℂ} {m N : ℕ}
    (z : Fin m → X) (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (c : Fin m × Fin N → ℂ) :
    star c ⬝ᵥ pickMatrix k ℓ z W *ᵥ c =
      (∑ p : Fin m × Fin N, ∑ q : Fin m × Fin N,
          conj (c p) * (ℓ (z p.1) (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * c q) -
        ∑ p : Fin m × Fin N, ∑ q : Fin m × Fin N,
          conj (c p) * (k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2) * c q := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pickMatrix_apply]; ring

private lemma kolmogorovFeature_linearComb_eq_zero_iff {k : X → X → ℂ}
    (hk : Matrix.PosSemidef k) {ι : Type*} (s : Finset ι) (z : ι → X) (c : ι → ℂ) :
    (∑ i ∈ s, c i • hk.kolmogorovFeature (z i)) = 0 ↔
      ∀ x : X, ∑ i ∈ s, c i * k x (z i) = 0 := by
  refine ⟨fun h0 x ↦ ?_, fun h0 ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
  · simpa only [inner_zero_right, inner_sum, inner_smul_right,
      Matrix.PosSemidef.inner_kolmogorovFeature] using
      congrArg (fun v ↦ ⟪hk.kolmogorovFeature x, v⟫_ℂ) h0
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, Finset.sum_eq_zero fun i _ ↦ by
      rw [inner_smul_left, inner_sum, show ∑ j ∈ s,
        ⟪hk.kolmogorovFeature (z i), c j • hk.kolmogorovFeature (z j)⟫_ℂ = 0 by
          simpa only [inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature] using h0 (z i),
        mul_zero], map_zero]

private lemma linearIndependent_kolmogorovFeature_iff {k : X → X → ℂ}
    (hk : Matrix.PosSemidef k) {ι : Type*} (z : ι → X) :
    LinearIndependent ℂ (fun i ↦ hk.kolmogorovFeature (z i)) ↔
      LinearIndependent ℂ (fun i (x : X) ↦ k x (z i)) := by
  rw [linearIndependent_iff', linearIndependent_iff']
  refine forall_congr' fun s ↦ forall_congr' fun c ↦ ?_
  rw [kolmogorovFeature_linearComb_eq_zero_iff,
    show (∀ x : X, ∑ i ∈ s, c i * k x (z i) = 0) ↔
      (∑ i ∈ s, c i • (fun x : X ↦ k x (z i)) = 0) from
      ⟨fun h ↦ funext fun x ↦ by simpa [Finset.sum_apply] using h x,
        fun h x ↦ by simpa [Finset.sum_apply] using congrFun h x⟩]

/-- If `k` is a positive-semidefinite kernel on `X` and the columns `x ↦ k x (z i)` are linearly
independent over `ℂ`, then the finite Gram matrix `[k (z i) (z j)]` is strictly positive
definite. -/
theorem gram_posDef_of_linearIndependent {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    {m : ℕ} {z : Fin m → X} (hli : LinearIndependent ℂ (fun i (x : X) ↦ k x (z i))) :
    (Matrix.of fun i j : Fin m ↦ k (z i) (z j)).PosDef := by
  have hgram : Matrix.gram ℂ (fun i ↦ hk.kolmogorovFeature (z i)) =
      Matrix.of fun i j : Fin m ↦ k (z i) (z j) := by
    ext i j; simp [Matrix.gram_apply, Matrix.PosSemidef.inner_kolmogorovFeature]
  exact hgram ▸ Matrix.posDef_gram_of_linearIndependent
    ((linearIndependent_kolmogorovFeature_iff hk z).mpr hli)

/-- If `k` and `ℓ` are positive-semidefinite kernels on `X` and `z : Fin m → X` has linearly
independent `ℓ`-columns, then for every index `j : Fin m` there exists `δ > 0` such that the
scalar Pick matrix with target `δ` at `j` and `0` elsewhere is positive semidefinite. -/
theorem exists_pos_pickMatrix_single_posSemidef {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) {m : ℕ} {z : Fin m → X}
    (hℓ_li : LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (z i))) (j : Fin m) :
    ∃ δ : ℝ, 0 < δ ∧
      (pickMatrix k ℓ z (fun i ↦ Matrix.of fun _ _ : Fin 1 ↦
        if i = j then (δ : ℂ) else 0)).PosSemidef := by
  let Gℓ : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b ↦ ℓ (z a) (z b)
  have hGℓ_pd : Gℓ.PosDef := gram_posDef_of_linearIndependent hℓ hℓ_li
  let μ : ℝ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ hGℓ_pd.isHermitian.eigenvalues
  have hμ_pos : 0 < μ :=
    (Finset.lt_inf'_iff ⟨j, Finset.mem_univ j⟩).mpr fun i _ ↦ hGℓ_pd.eigenvalues_pos i
  let oneM : Matrix (Fin m) (Fin m) ℂ := 1
  have hGℓ_lb : (Gℓ - (μ : ℂ) • oneM).PosSemidef := by
    let U := hGℓ_pd.isHermitian.eigenvectorUnitary
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hGℓ_pd.isHermitian.eigenvalues) -
        (μ : ℂ) • oneM).PosSemidef := by
      have heq : Matrix.diagonal (RCLike.ofReal ∘ hGℓ_pd.isHermitian.eigenvalues) -
          (μ : ℂ) • oneM =
          Matrix.diagonal fun i ↦ ((hGℓ_pd.isHermitian.eigenvalues i - μ : ℝ) : ℂ) := by
        ext a b; obtain rfl | hab := eq_or_ne a b
        · simp [oneM]
        · simp [oneM, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [heq, Matrix.posSemidef_diagonal_iff]
      exact fun i ↦ RCLike.nonneg_iff.mpr
        ⟨by simpa using Finset.inf'_le hGℓ_pd.isHermitian.eigenvalues (Finset.mem_univ i), by simp⟩
    have hspec : Gℓ = (U : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hGℓ_pd.isHermitian.eigenvalues) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hGℓ_pd.isHermitian.spectral_theorem
    have hU_one : (U : Matrix (Fin m) (Fin m) ℂ) * ((μ : ℂ) • oneM) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = (μ : ℂ) • oneM := by
      change (U : Matrix (Fin m) (Fin m) ℂ) * ((μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = (μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        show (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 from
          Unitary.coe_mul_star_self U]
    have hsub : Gℓ - (μ : ℂ) • oneM = (U : Matrix (Fin m) (Fin m) ℂ) *
        (Matrix.diagonal (RCLike.ofReal ∘ hGℓ_pd.isHermitian.eigenvalues) - (μ : ℂ) • oneM) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by rw [mul_sub, sub_mul, ← hspec, hU_one]
    exact hsub ▸ hdiag.mul_mul_conjTranspose_same _
  let K : ℝ := (k (z j) (z j)).re
  have hK_nonneg : 0 ≤ K := psd_re_diag_nonneg hk (z j)
  let δ : ℝ := √(μ / (K + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hμ_pos (by linarith))
  have hδ_sq : δ ^ 2 * K ≤ μ := by
    rw [Real.sq_sqrt (div_nonneg hμ_pos.le (by linarith)), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : 0 < K + 1)]; nlinarith
  let W : Fin m → Matrix (Fin 1) (Fin 1) ℂ :=
    fun i ↦ Matrix.of fun _ _ ↦ if i = j then (δ : ℂ) else 0
  refine ⟨δ, hδ_pos, posSemidef_of_isHermitian_re_dotProduct (isHermitian_pickMatrix hk hℓ z W)
    fun v ↦ ?_⟩
  let x : Fin m → ℂ := fun a ↦ v (a, 0)
  have hquad : star v ⬝ᵥ pickMatrix k ℓ z W *ᵥ v =
      star x ⬝ᵥ Gℓ *ᵥ x - (((δ ^ 2 * K : ℝ) : ℂ) * ((‖x j‖ ^ 2 : ℝ) : ℂ)) := by
    rw [pickMatrix_dotProduct_mulVec]
    have h1 : (∑ p : Fin m × Fin 1, ∑ q : Fin m × Fin 1,
          conj (v p) * (ℓ (z p.1) (z q.1) * (1 : Matrix (Fin 1) (Fin 1) ℂ) p.2 q.2) * v q) =
        star x ⬝ᵥ Gℓ *ᵥ x := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.one_apply_eq, dotProduct,
        Matrix.mulVec, Pi.star_apply, RCLike.star_def, Gℓ, Matrix.of_apply, Finset.mul_sum,
        mul_assoc, one_mul, x]
    have h2 : (∑ p : Fin m × Fin 1, ∑ q : Fin m × Fin 1,
          conj (v p) * (k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2) * v q) =
        (((δ ^ 2 * K : ℝ) : ℂ) * ((‖x j‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
      rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [W, Matrix.mul_apply, ha]) (fun h ↦ absurd (Finset.mem_univ j) h),
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [W, Matrix.mul_apply, hb])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [W, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.conjTranspose_apply, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
      have hkj : k (z j) (z j) = (K : ℂ) := Complex.ext rfl (psd_im_diag_zero hk (z j))
      have hxj : conj (x j) * x j = ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc conj (v (j, 0)) * (k (z j) (z j) * ((δ : ℂ) * (δ : ℂ))) * v (j, 0)
          = ((δ ^ 2 * K : ℝ) : ℂ) * (conj (x j) * x j) := by rw [hkj]; push_cast; ring
        _ = ((δ ^ 2 * K : ℝ) : ℂ) * ((‖x j‖ ^ 2 : ℝ) : ℂ) := by rw [hxj]
    rw [h1, h2]
  have hlb : 0 ≤ (star x ⬝ᵥ (Gℓ - (μ : ℂ) • oneM) *ᵥ x).re := hGℓ_lb.re_dotProduct_nonneg x
  have hsub_val : (star x ⬝ᵥ (Gℓ - (μ : ℂ) • oneM) *ᵥ x).re =
      (star x ⬝ᵥ Gℓ *ᵥ x).re - μ * ∑ a : Fin m, ‖x a‖ ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
      show oneM *ᵥ x = x from Matrix.one_mulVec x, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    congr 2; simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsub_val] at hlb
  rw [hquad, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, sub_nonneg]
  have hj_le : ‖x j‖ ^ 2 ≤ ∑ a : Fin m, ‖x a‖ ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ sq_nonneg ‖x a‖) (Finset.mem_univ j)
  nlinarith [mul_le_mul_of_nonneg_right hδ_sq (sq_nonneg ‖x j‖),
    mul_le_mul_of_nonneg_left hj_le hμ_pos.le]

end Helpers

/-! ### 2. Linear Dependence Propagation for Complete Pick Pairs -/

section DepLemma

variable {X : Type*}

/-- If `(k, ℓ)` is a complete Pick pair on `X`, `z : Fin m → X` has linearly independent
`ℓ`-columns, and `ℓ_{z_last} = ∑ i, c i * ℓ_{z_i}`, then for every `j` with `c j ≠ 0`, `k_{z_j}`
is a scalar multiple of `k_{z_last}`. -/
theorem linearDependent_left_of_isCompletePickPair {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) {m : ℕ} {z : Fin m → X} {z_last : X}
    (hℓ_li : LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (z i))) {c : Fin m → ℂ}
    (hℓ_dep : ∀ x : X, ℓ x z_last = ∑ i : Fin m, c i * ℓ x (z i)) {j : Fin m} (hcj : c j ≠ 0) :
    ∃ d : ℂ, ∀ x : X, k x (z j) = d * k x z_last := by
  rcases isCompletePickPair_iff.mp hcp with ⟨hk, hℓ, hcp_int⟩
  obtain ⟨δ, hδ_pos, hP⟩ := exists_pos_pickMatrix_single_posSemidef hk hℓ hℓ_li j
  let W : Fin m → Matrix (Fin 1) (Fin 1) ℂ :=
    fun i ↦ Matrix.of fun _ _ ↦ if i = j then (δ : ℂ) else 0
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp_int m 1 z W hP
  let φ : X → ℂ := fun x ↦ Φ x 0 0
  have hφ_int (i : Fin m) : φ (z i) = if i = j then (δ : ℂ) else 0 := by
    simpa [φ, W] using congrFun₂ (hΦ_int i) 0 0
  let z' : Fin (m + 1) → X := Fin.snoc z z_last
  let a : Fin (m + 1) → ℂ := Fin.snoc c (-1)
  let idx0 : Fin (m + 1) → X × Fin 1 := fun i ↦ (z' i, 0)
  have hℓ_zero (x : X) : ∑ i : Fin (m + 1), a i * ℓ x (z' i) = 0 := by
    rw [Fin.sum_univ_castSucc]; simp only [a, z', Fin.snoc_castSucc, Fin.snoc_last, neg_one_mul]
    exact sub_eq_zero.mpr (hℓ_dep x).symm
  have hquad_nonneg :
      0 ≤ (star a ⬝ᵥ (matrixMultiplierDefect k ℓ Φ).submatrix idx0 idx0 *ᵥ a).re :=
    (hΦ_psd.submatrix idx0).re_dotProduct_nonneg a
  have hℓ_part : ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), conj (a r) * ℓ (z' r) (z' s) * a s = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [show (∑ s : Fin (m + 1), conj (a r) * ℓ (z' r) (z' s) * a s) =
        conj (a r) * ∑ s : Fin (m + 1), a s * ℓ (z' r) (z' s) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring,
        hℓ_zero (z' r), mul_zero]
  have hk_part : (∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        conj (a r) * (k (z' r) (z' s) * (Φ (z' r) * (Φ (z' s))ᴴ) 0 0) * a s).re =
      ‖∑ r : Fin (m + 1), (a r * conj (φ (z' r))) • hk.kolmogorovFeature (z' r)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, RCLike.star_def,
      map_mul, starRingEnd_self_apply, φ]
    ring
  have hquad_eq : (star a ⬝ᵥ (matrixMultiplierDefect k ℓ Φ).submatrix idx0 idx0 *ᵥ a).re =
      -‖∑ r : Fin (m + 1), (a r * conj (φ (z' r))) • hk.kolmogorovFeature (z' r)‖ ^ 2 := by
    have hsplit : star a ⬝ᵥ (matrixMultiplierDefect k ℓ Φ).submatrix idx0 idx0 *ᵥ a =
        (∑ r : Fin (m + 1), ∑ s : Fin (m + 1), conj (a r) * ℓ (z' r) (z' s) * a s) -
          ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
            conj (a r) * (k (z' r) (z' s) * (Φ (z' r) * (Φ (z' s))ᴴ) 0 0) * a s := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, matrixMultiplierDefect_apply,
        Matrix.one_apply_eq, mul_one, Pi.star_apply, RCLike.star_def, Finset.mul_sum, mul_sub,
        sub_mul, Finset.sum_sub_distrib, mul_assoc, idx0]
    rw [hsplit, hℓ_part, zero_sub, Complex.neg_re, hk_part]
  rw [hquad_eq] at hquad_nonneg
  have hvec0 : (∑ r : Fin (m + 1), (a r * conj (φ (z' r))) • hk.kolmogorovFeature (z' r)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hsum_x := (kolmogorovFeature_linearComb_eq_zero_iff hk Finset.univ z'
    (fun r ↦ a r * conj (φ (z' r)))).mp hvec0
  have hdenom : c j * (δ : ℂ) ≠ 0 := mul_ne_zero hcj (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
  refine ⟨conj (φ z_last) / (c j * (δ : ℂ)), fun x ↦ ?_⟩
  have hx := hsum_x x
  rw [Fin.sum_univ_castSucc] at hx
  simp only [a, z', Fin.snoc_castSucc, Fin.snoc_last, neg_one_mul, hφ_int] at hx
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    at hx
  simp only [↓reduceIte, Complex.conj_ofReal] at hx
  have heq : (c j * (δ : ℂ)) * k x (z j) = conj (φ z_last) * k x z_last := by
    linear_combination hx
  calc k x (z j) = (c j * (δ : ℂ))⁻¹ * ((c j * (δ : ℂ)) * k x (z j)) := by
        rw [inv_mul_cancel_left₀ hdenom]
    _ = (conj (φ z_last) / (c j * (δ : ℂ))) * k x z_last := by rw [heq, div_eq_mul_inv]; ring

end DepLemma

/-! ### 3. One-Point Pick Extension via Parrott's Lemma (Appendix A) -/

section OnePointExtension

variable {X : Type*}

private lemma norm_apply_le_of_opNorm_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1) (x : E) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)

private def prodOrthoEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    E ≃ₗᵢ[ℂ] WithLp 2 (↥K × ↥Kᗮ) where
  toFun v := WithLp.toLp 2 (K.orthogonalProjectionOnto v, Kᗮ.orthogonalProjectionOnto v)
  invFun p := (p.fst : E) + (p.snd : E)
  left_inv v := K.starProjection_add_starProjection_orthogonal v
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [map_add, K.orthogonalProjectionOnto_mem_subspace_eq_self p.fst,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal p.snd.2])
    (by simp [map_add, Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self p.snd,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (show (p.fst : E) ∈ Kᗮᗮ from K.orthogonal_orthogonal.symm ▸ p.fst.2)])
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection v K).symm

@[simp] private lemma prodOrthoEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    prodOrthoEquiv K v =
      WithLp.toLp 2 (K.orthogonalProjectionOnto v, Kᗮ.orthogonalProjectionOnto v) := rfl

@[simp] private lemma prodOrthoEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (p : WithLp 2 (↥K × ↥Kᗮ)) :
    (prodOrthoEquiv K).symm p = (p.fst : E) + (p.snd : E) := rfl

private def featVec {E : Type*} [NormedAddCommGroup E]
    (f : X → E) {m N : ℕ} (z : Fin m → X) (p : Fin m × Fin N) : PiLp 2 (fun _ : Fin N ↦ E) :=
  WithLp.toLp 2 (Pi.single p.2 (f (z p.1)))

private def featSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : X → E) {m N : ℕ} (z : Fin m → X) : Submodule ℂ (PiLp 2 (fun _ : Fin N ↦ E)) :=
  Submodule.span ℂ (Set.range (featVec f z))

private lemma linearIndependent_featVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {k : X → X → ℂ} (f : X → E) (hf : ∀ x y, ⟪f x, f y⟫_ℂ = k x y)
    {m N : ℕ} (z : Fin m → X) (hli : LinearIndependent ℂ (fun i (x : X) ↦ k x (z i))) :
    LinearIndependent ℂ (featVec (N := N) f z) := by
  have hli_f : LinearIndependent ℂ (fun i ↦ f (z i)) := by
    rw [linearIndependent_iff'] at hli ⊢
    intro s c hc; refine hli s c (funext fun x ↦ ?_)
    simpa [inner_sum, inner_smul_right, hf, Finset.sum_apply] using
      congrArg (fun v ↦ ⟪f x, v⟫_ℂ) hc
  rw [Fintype.linearIndependent_iff] at hli_f ⊢
  intro c hc ⟨i, α⟩
  have hcoord := congrArg (fun v : PiLp 2 (fun _ : Fin N ↦ E) ↦ v.ofLp α) hc
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply,
    Fintype.sum_prod_type] at hcoord
  have hsimp : (∑ i' : Fin m, ∑ α' : Fin N, (c (i', α') • featVec f z (i', α')).ofLp α) =
      ∑ i' : Fin m, c (i', α) • f (z i') := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · simp [featVec]
    · intro β _ hβ; simp [featVec, hβ.symm]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hsimp] at hcoord
  exact hli_f (fun i' ↦ c (i', α)) hcoord i

private lemma target_mem_featSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : X → E) {m N : ℕ} (z : Fin m → X) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin m) (α : Fin N) :
    (WithLp.toLp 2 fun β : Fin N ↦ (W i)ᴴ β α • f (z i) : PiLp 2 (fun _ : Fin N ↦ E)) ∈
      featSpan f z := by
  have heq : (WithLp.toLp 2 fun β : Fin N ↦ (W i)ᴴ β α • f (z i) : PiLp 2 (fun _ : Fin N ↦ E)) =
      ∑ β : Fin N, (W i)ᴴ β α • featVec f z (i, β) := by
    refine WithLp.ofLp_injective 2 <| funext fun γ ↦ ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single γ]
    · simp [featVec]
    · intro β _ hβ; simp [featVec, hβ.symm]
    · intro h; exact absurd (Finset.mem_univ γ) h
  rw [heq]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, β), rfl⟩)

private lemma pickMatrix_posSemidef_iff_exists_contraction_on_span
    {Ek Eℓ : Type*} [NormedAddCommGroup Ek] [InnerProductSpace ℂ Ek]
    [NormedAddCommGroup Eℓ] [InnerProductSpace ℂ Eℓ]
    {k ℓ : X → X → ℂ} (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ)
    (fk : X → Ek) (fℓ : X → Eℓ)
    (hfk : ∀ x y, ⟪fk x, fk y⟫_ℂ = k x y) (hfℓ : ∀ x y, ⟪fℓ x, fℓ y⟫_ℂ = ℓ x y)
    {m N : ℕ} (z : Fin m → X) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hℓ_li : LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (z i))) :
    (pickMatrix k ℓ z W).PosSemidef ↔
      ∃ R : featSpan (N := N) fℓ z →L[ℂ] featSpan (N := N) fk z, ‖R‖ ≤ 1 ∧
        ∀ (i : Fin m) (α : Fin N),
          (R ⟨featVec fℓ z (i, α), Submodule.subset_span ⟨(i, α), rfl⟩⟩ :
            PiLp 2 (fun _ : Fin N ↦ Ek)) =
            WithLp.toLp 2 fun β : Fin N ↦ (W i)ᴴ β α • fk (z i) := by
  have heℓ_li := linearIndependent_featVec (N := N) fℓ hfℓ z hℓ_li
  obtain ⟨Bℓ, hBℓ_eq⟩ : ∃ Bℓ : Module.Basis (Fin m × Fin N) ℂ (featSpan (N := N) fℓ z),
      ∀ p, Bℓ p = ⟨featVec fℓ z p, Submodule.subset_span ⟨p, rfl⟩⟩ :=
    ⟨Module.Basis.span heℓ_li, Module.Basis.span_apply heℓ_li⟩
  have : FiniteDimensional ℂ (featSpan (N := N) fℓ z) := Module.Finite.of_basis Bℓ
  obtain ⟨R₀, hR₀_apply⟩ : ∃ R₀ : featSpan (N := N) fℓ z →L[ℂ] featSpan (N := N) fk z,
      ∀ i α, (R₀ ⟨featVec fℓ z (i, α), Submodule.subset_span ⟨(i, α), rfl⟩⟩ :
          PiLp 2 (fun _ : Fin N ↦ Ek)) =
        WithLp.toLp 2 fun β : Fin N ↦ (W i)ᴴ β α • fk (z i) :=
    ⟨(Bℓ.constr ℂ fun p ↦ ⟨_, target_mem_featSpan fk z W p.1 p.2⟩).toContinuousLinearMap,
      fun i α ↦ by rw [← hBℓ_eq (i, α)]; simp⟩
  have hinner_diff (c : Fin m × Fin N → ℂ) :
      ‖∑ p : Fin m × Fin N, c p • Bℓ p‖ ^ 2 - ‖R₀ (∑ p : Fin m × Fin N, c p • Bℓ p)‖ ^ 2 =
        (star c ⬝ᵥ pickMatrix k ℓ z W *ᵥ c).re := by
    have h1 : ⟪∑ p : Fin m × Fin N, c p • Bℓ p, ∑ q : Fin m × Fin N, c q • Bℓ q⟫_ℂ =
        ∑ p : Fin m × Fin N, ∑ q : Fin m × Fin N,
          conj (c p) * (ℓ (z p.1) (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * c q := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_left, inner_smul_right]
      have hin : ⟪(Bℓ p : PiLp 2 (fun _ : Fin N ↦ Eℓ)), (Bℓ q : PiLp 2 (fun _ : Fin N ↦ Eℓ))⟫_ℂ =
          ℓ (z p.1) (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 := by
        rw [hBℓ_eq p, hBℓ_eq q, PiLp.inner_apply, Finset.sum_eq_single p.2
          (fun β _ hβ ↦ by simp [featVec, hβ]) (fun h ↦ absurd (Finset.mem_univ p.2) h)]
        by_cases hpq : p.2 = q.2
        · rw [show (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 = 1 by rw [hpq, Matrix.one_apply_eq],
            mul_one]
          simp only [featVec, WithLp.ofLp_toLp, Pi.single_apply, hpq, ↓reduceIte, hfℓ]
        · simp [featVec, hpq, Matrix.one_apply_ne hpq]
      change conj (c p) *
        (c q * ⟪(Bℓ p : PiLp 2 (fun _ : Fin N ↦ Eℓ)), (Bℓ q : PiLp 2 (fun _ : Fin N ↦ Eℓ))⟫_ℂ) = _
      rw [hin]; ring
    have h2 : ⟪R₀ (∑ p : Fin m × Fin N, c p • Bℓ p), R₀ (∑ q : Fin m × Fin N, c q • Bℓ q)⟫_ℂ =
        ∑ p : Fin m × Fin N, ∑ q : Fin m × Fin N,
          conj (c p) * (k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2) * c q := by
      rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
      have hin : ⟪(R₀ (Bℓ p) : PiLp 2 (fun _ : Fin N ↦ Ek)),
            (R₀ (Bℓ q) : PiLp 2 (fun _ : Fin N ↦ Ek))⟫_ℂ =
          k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2 := by
        rw [hBℓ_eq p, hBℓ_eq q, hR₀_apply p.1 p.2, hR₀_apply q.1 q.2, PiLp.inner_apply]
        simp only [inner_smul_left, inner_smul_right, hfk, Matrix.mul_apply,
          Matrix.conjTranspose_apply, RCLike.star_def, starRingEnd_self_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      change conj (c p) *
        (c q * ⟪(R₀ (Bℓ p) : PiLp 2 (fun _ : Fin N ↦ Ek)),
          (R₀ (Bℓ q) : PiLp 2 (fun _ : Fin N ↦ Ek))⟫_ℂ) = _
      rw [hin]; ring
    rw [pickMatrix_dotProduct_mulVec, Complex.sub_re,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h1, h2]
    rfl
  refine ⟨fun hP ↦ ⟨R₀, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_, hR₀_apply⟩,
    fun ⟨R, hR_norm, hR_apply⟩ ↦ ?_⟩
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Bℓ.sum_repr v]
    have hdiff := hinner_diff (fun p ↦ Bℓ.repr v p)
    have hnn := hP.re_dotProduct_nonneg (fun p ↦ Bℓ.repr v p); rw [RCLike.re_to_complex] at hnn
    linarith
  · have hR_eq : R = R₀ := ContinuousLinearMap.ext fun v ↦ by
      rw [← Bℓ.sum_repr v, map_sum, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, map_smul, hBℓ_eq p]; congr 1
      exact Subtype.ext ((hR_apply p.1 p.2).trans (hR₀_apply p.1 p.2).symm)
    subst hR_eq
    refine posSemidef_of_isHermitian_re_dotProduct (isHermitian_pickMatrix hk hℓ z W) fun c ↦ ?_
    rw [← hinner_diff c, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_of_opNorm_le_one hR_norm _) 2

private lemma starProjection_orthogonal_last_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {κ : X → X → ℂ} (f : X → E) (hf : ∀ x y, ⟪f x, f y⟫_ℂ = κ x y)
    {n N : ℕ} (z' : Fin (n + 1) → X) (hκ_ne : κ (z' (Fin.last n)) (z' (Fin.last n)) ≠ 0)
    {K : Submodule ℂ (featSpan (N := N) f z')} [K.HasOrthogonalProjection]
    (hK : K = Submodule.span ℂ (Set.range fun α : Fin N ↦
      (⟨featVec f z' (Fin.last n, α), Submodule.subset_span ⟨(Fin.last n, α), rfl⟩⟩ :
        featSpan f z')))
    (v : featSpan (N := N) f z') :
    (Kᗮ.starProjection v : PiLp 2 (fun _ : Fin N ↦ E)) =
      WithLp.toLp 2 fun β : Fin N ↦
        (v : PiLp 2 (fun _ : Fin N ↦ E)).ofLp β -
          (⟪f (z' (Fin.last n)), (v : PiLp 2 (fun _ : Fin N ↦ E)).ofLp β⟫_ℂ /
            κ (z' (Fin.last n)) (z' (Fin.last n))) • f (z' (Fin.last n)) := by
  let x₀ : X := z' (Fin.last n)
  let c (β : Fin N) : ℂ := ⟪f x₀, (v : PiLp 2 (fun _ : Fin N ↦ E)).ofLp β⟫_ℂ / κ x₀ x₀
  let d_sub : featSpan (N := N) f z' := ∑ β : Fin N,
    c β • ⟨featVec f z' (Fin.last n, β), Submodule.subset_span ⟨(Fin.last n, β), rfl⟩⟩
  let u : featSpan (N := N) f z' := v - d_sub
  have hd_coord (γ : Fin N) : (d_sub : PiLp 2 (fun _ : Fin N ↦ E)).ofLp γ = c γ • f x₀ := by
    rw [show (d_sub : PiLp 2 (fun _ : Fin N ↦ E)) =
        ∑ β : Fin N, c β • featVec f z' (Fin.last n, β) by simp [d_sub],
      WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single γ
        (fun β _ hβ ↦ by simp [featVec, hβ.symm]) (fun h ↦ absurd (Finset.mem_univ γ) h)]
    simp [featVec, x₀]
  have hu_coord (γ : Fin N) : (u : PiLp 2 (fun _ : Fin N ↦ E)).ofLp γ =
      (v : PiLp 2 (fun _ : Fin N ↦ E)).ofLp γ - c γ • f x₀ := by
    change (v : PiLp 2 (fun _ : Fin N ↦ E)).ofLp γ -
      (d_sub : PiLp 2 (fun _ : Fin N ↦ E)).ofLp γ = _; rw [hd_coord]
  have hu_mem : u ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal, hK]; intro w hw
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, u⟫_ℂ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
    rintro _ ⟨α, rfl⟩
    change ⟪featVec f z' (Fin.last n, α), (u : PiLp 2 (fun _ : Fin N ↦ E))⟫_ℂ = 0
    rw [PiLp.inner_apply, Finset.sum_eq_single α (fun β _ hβ ↦ by simp [featVec, hβ])
      (fun h ↦ absurd (Finset.mem_univ α) h)]
    simp only [featVec, Pi.single_eq_same, hu_coord, inner_sub_right, inner_smul_right, hf, c, x₀,
      div_mul_cancel₀ _ hκ_ne, sub_self]
  have hv_sub_u : v - u ∈ Kᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal, show v - u = d_sub from sub_sub_cancel v d_sub, hK]
    exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  rw [congrArg Subtype.val (Submodule.eq_starProjection_of_mem_orthogonal hu_mem hv_sub_u)]
  exact WithLp.ofLp_injective 2 <| funext hu_coord

private lemma re_inner_starProjection_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    (⟪K.starProjection v, v⟫_ℂ).re = ‖K.starProjection v‖ ^ 2 := by
  simpa [RCLike.re_to_complex, Submodule.coe_orthogonalProjectionOnto_apply] using
    K.re_inner_starProjection_eq_normSq v

private lemma exists_contraction_eq_on_subspace_and_orthProj
    {Hℓ Hk : Type*} [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [FiniteDimensional ℂ Hℓ]
    [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [FiniteDimensional ℂ Hk]
    (P_sub : Submodule ℂ Hℓ) (Q_sub : Submodule ℂ Hk) (R₀ : Hℓ →L[ℂ] Hk)
    (hcol_le : ∀ x : Hℓ, x ∈ P_sub → ‖R₀ x‖ ≤ ‖x‖)
    (hrow_le : ‖Q_sub.starProjection ∘L R₀‖ ≤ 1) :
    ∃ R_ext : Hℓ →L[ℂ] Hk, ‖R_ext‖ ≤ 1 ∧ (∀ x ∈ P_sub, R_ext x = R₀ x) ∧
      ∀ x : Hℓ, Q_sub.starProjection (R_ext x) = Q_sub.starProjection (R₀ x) := by
  let e_dom := prodOrthoEquiv P_sub
  let e_cod := prodOrthoEquiv Q_sub
  let A : ↥P_sub →L[ℂ] ↥Q_sub := Q_sub.orthogonalProjectionOnto ∘L R₀ ∘L P_sub.subtypeL
  let B : ↥P_subᗮ →L[ℂ] ↥Q_sub := Q_sub.orthogonalProjectionOnto ∘L R₀ ∘L P_subᗮ.subtypeL
  let C : ↥P_sub →L[ℂ] ↥Q_subᗮ := Q_subᗮ.orthogonalProjectionOnto ∘L R₀ ∘L P_sub.subtypeL
  have hcol (x : ↥P_sub) : ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hAx : A x = Q_sub.orthogonalProjectionOnto (R₀ x.1) := rfl
    have hCx : C x = Q_subᗮ.orthogonalProjectionOnto (R₀ x.1) := rfl
    rw [hAx, hCx, ← Submodule.norm_sq_eq_add_norm_sq_projection (R₀ x.1) Q_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcol_le x.1 x.2) 2
  have hrow : ∀ y : ↥Q_sub, ‖A.adjoint y‖ ^ 2 + ‖B.adjoint y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hrow_norm :
        ‖A ∘L WithLp.fstL 2 ℂ ↥P_sub ↥P_subᗮ + B ∘L WithLp.sndL 2 ℂ ↥P_sub ↥P_subᗮ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        have hp_eq : (((A ∘L WithLp.fstL 2 ℂ ↥P_sub ↥P_subᗮ +
            B ∘L WithLp.sndL 2 ℂ ↥P_sub ↥P_subᗮ) p : ↥Q_sub) : Hk) =
            (Q_sub.starProjection ∘L R₀) (e_dom.symm p) := by
          simp [A, B, e_dom, Submodule.coe_orthogonalProjectionOnto_apply]
        change ‖(((A ∘L WithLp.fstL 2 ℂ ↥P_sub ↥P_subᗮ +
            B ∘L WithLp.sndL 2 ℂ ↥P_sub ↥P_subᗮ) p : ↥Q_sub) : Hk)‖ ≤ 1 * ‖p‖
        rw [one_mul, hp_eq, ← e_dom.symm.norm_map p]
        exact norm_apply_le_of_opNorm_le_one hrow_le (e_dom.symm p)
    simpa only [one_pow, one_mul] using
      (ContinuousLinearMap.opNorm_comp_fstL_add_comp_sndL_le_iff A B zero_le_one).mp hrow_norm
  obtain ⟨D, hD_norm⟩ := ContinuousLinearMap.exists_blockOp_22_opNorm_le_one A B C hcol hrow
  let R_ext : Hℓ →L[ℂ] Hk :=
    Q_sub.subtypeL ∘L (A ∘L P_sub.orthogonalProjectionOnto + B ∘L P_subᗮ.orthogonalProjectionOnto) +
      Q_subᗮ.subtypeL ∘L (C ∘L P_sub.orthogonalProjectionOnto +
        D ∘L P_subᗮ.orthogonalProjectionOnto)
  have hR_ext_apply (v : Hℓ) :
      R_ext v = e_cod.symm (ContinuousLinearMap.blockOp A B C D (e_dom v)) := by
    simp [R_ext, e_cod, e_dom, add_assoc]
  refine ⟨R_ext, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [one_mul, hR_ext_apply v, e_cod.symm.norm_map, ← e_dom.norm_map v]
    exact norm_apply_le_of_opNorm_le_one hD_norm (e_dom v)
  · have hp1 : P_sub.orthogonalProjectionOnto x = ⟨x, hx⟩ :=
      P_sub.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
    have hp2 : P_subᗮ.orthogonalProjectionOnto x = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (show x ∈ P_subᗮᗮ from (Submodule.orthogonal_orthogonal P_sub).symm ▸ hx)
    simp only [R_ext, add_apply, ContinuousLinearMap.comp_apply, hp1, hp2, map_zero, add_zero,
      A, C, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact Q_sub.starProjection_add_starProjection_orthogonal (R₀ x)
  · have hf : (e_cod (R_ext x)).fst =
        Q_sub.orthogonalProjectionOnto (R₀ (e_dom.symm (e_dom x))) := by
      rw [hR_ext_apply x, e_cod.apply_symm_apply]; simp [A, B, e_dom]
    rw [e_dom.symm_apply_apply] at hf
    exact congrArg Subtype.val (by simpa [e_cod] using hf)

private lemma schurPick_dotProduct_eq_norm_sq_sub
    {Ek Eℓ : Type*} [NormedAddCommGroup Ek] [InnerProductSpace ℂ Ek]
    [NormedAddCommGroup Eℓ] [InnerProductSpace ℂ Eℓ]
    {k ℓ : X → X → ℂ} (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ)
    (fk : X → Ek) (fℓ : X → Eℓ)
    (hfk : ∀ x y, ⟪fk x, fk y⟫_ℂ = k x y) (hfℓ : ∀ x y, ⟪fℓ x, fℓ y⟫_ℂ = ℓ x y)
    {n N : ℕ} {z : Fin n → X} {z_new : X} {z' : Fin (n + 1) → X}
    (hz'_cast : ∀ i : Fin n, z' i.castSucc = z i)
    (W : Fin n → Matrix (Fin N) (Fin N) ℂ) (W_new : Matrix (Fin N) (Fin N) ℂ)
    (Bℓ : Module.Basis (Fin (n + 1) × Fin N) ℂ (featSpan (N := N) fℓ z'))
    (hBℓ_eq : ∀ p, Bℓ p = ⟨featVec fℓ z' p, Submodule.subset_span ⟨p, rfl⟩⟩)
    (RW_op : featSpan (N := N) fℓ z' →L[ℂ] featSpan (N := N) fk z')
    (hRW_apply : ∀ (i : Fin (n + 1)) (α : Fin N),
      (RW_op (Bℓ (i, α)) : PiLp 2 (fun _ : Fin N ↦ Ek)) =
        WithLp.toLp 2 fun β : Fin N ↦
          (Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) W W_new i)ᴴ β α • fk (z' i))
    (Q_sub : Submodule ℂ (featSpan (N := N) fk z')) [Q_sub.HasOrthogonalProjection]
    (hQ_eq : ∀ v : featSpan (N := N) fk z',
      (Q_sub.starProjection v : PiLp 2 (fun _ : Fin N ↦ Ek)) =
        WithLp.toLp 2 fun β : Fin N ↦
          (v : PiLp 2 (fun _ : Fin N ↦ Ek)).ofLp β -
            (⟪fk z_new, (v : PiLp 2 (fun _ : Fin N ↦ Ek)).ofLp β⟫_ℂ / k z_new z_new) • fk z_new)
    (L_sub : Submodule ℂ (featSpan (N := N) fℓ z')) [L_sub.HasOrthogonalProjection]
    (hL_eq : ∀ v : featSpan (N := N) fℓ z',
      (L_sub.starProjection v : PiLp 2 (fun _ : Fin N ↦ Eℓ)) =
        WithLp.toLp 2 fun β : Fin N ↦
          (v : PiLp 2 (fun _ : Fin N ↦ Eℓ)).ofLp β -
            (⟪fℓ z_new, (v : PiLp 2 (fun _ : Fin N ↦ Eℓ)).ofLp β⟫_ℂ / ℓ z_new z_new) • fℓ z_new)
    (c : Fin n × Fin N → ℂ) :
    ‖L_sub.starProjection (∑ p : Fin n × Fin N, c p • Bℓ (p.1.castSucc, p.2))‖ ^ 2 -
        ‖Q_sub.starProjection
          (RW_op (∑ p : Fin n × Fin N, c p • Bℓ (p.1.castSucc, p.2)))‖ ^ 2 =
      (star c ⬝ᵥ pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W *ᵥ c).re := by
  set v : featSpan (N := N) fℓ z' :=
    ∑ p : Fin n × Fin N, c p • Bℓ (p.1.castSucc, p.2) with hv_def
  have h1 : ⟪L_sub.starProjection v, v⟫_ℂ = ∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
      conj (c p) * (schurKernel ℓ z_new (z p.1) (z q.1) *
        (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * c q := by
    rw [hv_def, map_sum, sum_inner]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right]
    have hin : ⟪L_sub.starProjection (Bℓ (p.1.castSucc, p.2)), Bℓ (q.1.castSucc, q.2)⟫_ℂ =
        schurKernel ℓ z_new (z p.1) (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 := by
      change ⟪(L_sub.starProjection (Bℓ (p.1.castSucc, p.2)) : PiLp 2 (fun _ : Fin N ↦ Eℓ)),
        (Bℓ (q.1.castSucc, q.2) : PiLp 2 (fun _ : Fin N ↦ Eℓ))⟫_ℂ = _
      rw [hL_eq, hBℓ_eq, hBℓ_eq, PiLp.inner_apply, Finset.sum_eq_single q.2
        (fun β _ hβ ↦ by simp [featVec, hβ]) (fun h ↦ absurd (Finset.mem_univ q.2) h)]
      by_cases hpq : p.2 = q.2
      · rw [show (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 = 1 by rw [hpq, Matrix.one_apply_eq],
          mul_one]
        simp only [featVec, WithLp.ofLp_toLp, Pi.single_apply, hpq, ↓reduceIte, hz'_cast,
          inner_sub_left, inner_smul_left, hfℓ, schurKernel_apply, map_div₀, psd_conj_apply hℓ]
        ring
      · simp [featVec, Ne.symm hpq, Matrix.one_apply_ne hpq]
    change conj (c p) *
      (c q * ⟪L_sub.starProjection (Bℓ (p.1.castSucc, p.2)), Bℓ (q.1.castSucc, q.2)⟫_ℂ) = _
    rw [hin]; ring
  have hRW_v : RW_op v =
      ∑ p : Fin n × Fin N, c p • RW_op (Bℓ (p.1.castSucc, p.2)) := by
    rw [hv_def, map_sum]; simp only [map_smul]
  have h2 : ⟪Q_sub.starProjection (RW_op v), RW_op v⟫_ℂ =
      ∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
        conj (c p) * (schurKernel k z_new (z p.1) (z q.1) *
          (W p.1 * (W q.1)ᴴ) p.2 q.2) * c q := by
    rw [hRW_v, map_sum, sum_inner]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right]
    have hin : ⟪Q_sub.starProjection (RW_op (Bℓ (p.1.castSucc, p.2))),
          RW_op (Bℓ (q.1.castSucc, q.2))⟫_ℂ =
        schurKernel k z_new (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2 := by
      change ⟪(Q_sub.starProjection (RW_op (Bℓ (p.1.castSucc, p.2))) : PiLp 2 (fun _ : Fin N ↦ Ek)),
        (RW_op (Bℓ (q.1.castSucc, q.2)) : PiLp 2 (fun _ : Fin N ↦ Ek))⟫_ℂ = _
      rw [hQ_eq, hRW_apply, hRW_apply, PiLp.inner_apply]
      simp only [hz'_cast, Fin.snoc_castSucc, inner_sub_left, inner_smul_left, inner_smul_right,
        hfk, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, map_div₀, map_mul,
        starRingEnd_self_apply, psd_conj_apply hk, schurKernel_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    change conj (c p) * (c q * ⟪Q_sub.starProjection (RW_op (Bℓ (p.1.castSucc, p.2))),
      RW_op (Bℓ (q.1.castSucc, q.2))⟫_ℂ) = _
    rw [hin]; ring
  rw [pickMatrix_dotProduct_mulVec, Complex.sub_re, ← re_inner_starProjection_self L_sub v,
    ← re_inner_starProjection_self Q_sub (RW_op v), h1, h2]

private lemma exists_pickMatrix_snoc_posSemidef_iff_of_feature
    {Ek Eℓ : Type*} [NormedAddCommGroup Ek] [InnerProductSpace ℂ Ek]
    [NormedAddCommGroup Eℓ] [InnerProductSpace ℂ Eℓ]
    {k ℓ : X → X → ℂ} (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) (fk : X → Ek) (fℓ : X → Eℓ)
    (hfk : ∀ x y, ⟪fk x, fk y⟫_ℂ = k x y) (hfℓ : ∀ x y, ⟪fℓ x, fℓ y⟫_ℂ = ℓ x y)
    {n N : ℕ} {z : Fin n → X} {z_new : X} {W : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hP : (pickMatrix k ℓ z W).PosSemidef)
    (hℓ_li : LinearIndependent ℂ (Fin.snoc (fun i (x : X) ↦ ℓ x (z i)) (fun x : X ↦ ℓ x z_new))) :
    (∃ W_new : Matrix (Fin N) (Fin N) ℂ,
        (pickMatrix k ℓ (Fin.snoc z z_new) (Fin.snoc W W_new)).PosSemidef) ↔
      (pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W).PosSemidef := by
  obtain ⟨z', hz'⟩ : ∃ z' : Fin (n + 1) → X, z' = Fin.snoc z z_new := ⟨_, rfl⟩
  have hz'_last : z' (Fin.last n) = z_new := by simp [hz']
  have hz'_cast (i : Fin n) : z' i.castSucc = z i := by simp [hz']
  have hℓ_li' : LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (z' i)) := by
    have heq : (fun i (x : X) ↦ ℓ x (z' i)) =
        Fin.snoc (fun i (x : X) ↦ ℓ x (z i)) (fun x : X ↦ ℓ x z_new) := by
      ext i x; refine Fin.lastCases ?_ ?_ i <;> simp [hz']
    exact heq ▸ hℓ_li
  have hℓ_li_init : LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (z i)) := by
    simpa only [Function.comp_def, hz'_cast] using
      hℓ_li'.comp Fin.castSucc (Fin.castSucc_injective n)
  have hℓ_new_ne : ℓ z_new z_new ≠ 0 := fun h0 ↦ by
    have hlast := hℓ_li'.ne_zero (Fin.last n); rw [hz'_last] at hlast
    exact hlast (funext fun x ↦ (posSemidef_eq_zero_of_diag_eq_zero hℓ h0 x).2)
  have heℓ_li := linearIndependent_featVec (N := N) fℓ hfℓ z' hℓ_li'
  obtain ⟨Bℓ, hBℓ_eq⟩ : ∃ Bℓ : Module.Basis (Fin (n + 1) × Fin N) ℂ (featSpan (N := N) fℓ z'),
      ∀ p, Bℓ p = ⟨featVec fℓ z' p, Submodule.subset_span ⟨p, rfl⟩⟩ :=
    ⟨Module.Basis.span heℓ_li, Module.Basis.span_apply heℓ_li⟩
  have : FiniteDimensional ℂ (featSpan (N := N) fℓ z') := Module.Finite.of_basis Bℓ
  have : FiniteDimensional ℂ (featSpan (N := N) fk z') :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range (featVec (N := N) fk z'))
  obtain ⟨RW, hRW_apply⟩ :
      ∃ RW : Matrix (Fin N) (Fin N) ℂ → (featSpan (N := N) fℓ z' →L[ℂ] featSpan (N := N) fk z'),
        ∀ (W_new : Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (α : Fin N),
          (RW W_new (Bℓ (i, α)) : PiLp 2 (fun _ : Fin N ↦ Ek)) =
            WithLp.toLp 2 fun β : Fin N ↦
              (Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) W W_new i)ᴴ β α • fk (z' i) :=
    ⟨fun W_new ↦ (Bℓ.constr ℂ fun p ↦
        ⟨WithLp.toLp 2 fun β : Fin N ↦
          (Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) W W_new p.1)ᴴ β p.2 • fk (z' p.1),
          target_mem_featSpan fk z' (Fin.snoc W W_new) p.1 p.2⟩).toContinuousLinearMap,
      fun _ _ _ ↦ by simp⟩
  have hRW_iff (W_new : Matrix (Fin N) (Fin N) ℂ) :
      (pickMatrix k ℓ (Fin.snoc z z_new) (Fin.snoc W W_new)).PosSemidef ↔ ‖RW W_new‖ ≤ 1 := by
    rw [← hz', pickMatrix_posSemidef_iff_exists_contraction_on_span hk hℓ fk fℓ hfk hfℓ z'
      (Fin.snoc W W_new) hℓ_li']
    refine ⟨?_, fun hle ↦ ⟨RW W_new, hle, fun i α ↦ by rw [← hBℓ_eq]; exact hRW_apply W_new i α⟩⟩
    rintro ⟨R, hR_le, hR_app⟩
    have hEq : R = RW W_new := ContinuousLinearMap.ext fun v ↦ by
      rw [← Bℓ.sum_repr v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, map_smul]; congr 1
      rw [Subtype.ext_iff, hRW_apply, hBℓ_eq]; exact hR_app p.1 p.2
    exact hEq ▸ hR_le
  obtain ⟨P_sub, hP_sub_def⟩ : ∃ P_sub : Submodule ℂ (featSpan (N := N) fℓ z'),
      P_sub = Submodule.span ℂ (Set.range fun p : Fin n × Fin N ↦ Bℓ (p.1.castSucc, p.2)) :=
    ⟨_, rfl⟩
  obtain ⟨K_last, hK_last_def⟩ : ∃ K_last : Submodule ℂ (featSpan (N := N) fk z'),
      K_last = Submodule.span ℂ (Set.range fun α : Fin N ↦
        (⟨featVec fk z' (Fin.last n, α), Submodule.subset_span ⟨(Fin.last n, α), rfl⟩⟩ :
          featSpan fk z')) := ⟨_, rfl⟩
  obtain ⟨L_last, hL_last_def⟩ : ∃ L_last : Submodule ℂ (featSpan (N := N) fℓ z'),
      L_last = Submodule.span ℂ (Set.range fun α : Fin N ↦
        (⟨featVec fℓ z' (Fin.last n, α), Submodule.subset_span ⟨(Fin.last n, α), rfl⟩⟩ :
          featSpan fℓ z')) := ⟨_, rfl⟩
  have : K_lastᗮ.HasOrthogonalProjection := inferInstance
  have : L_lastᗮ.HasOrthogonalProjection := inferInstance
  have : L_lastᗮᗮ.HasOrthogonalProjection := inferInstance
  have hQ_eq (v : featSpan (N := N) fk z') :
      (K_lastᗮ.starProjection v : PiLp 2 (fun _ : Fin N ↦ Ek)) =
        WithLp.toLp 2 fun β : Fin N ↦
          (v : PiLp 2 (fun _ : Fin N ↦ Ek)).ofLp β -
            (⟪fk z_new, (v : PiLp 2 (fun _ : Fin N ↦ Ek)).ofLp β⟫_ℂ / k z_new z_new) •
              fk z_new := by
    simpa only [hz'_last] using
      starProjection_orthogonal_last_span fk hfk z' (hz'_last.symm ▸ hk_diag z_new) hK_last_def v
  have hL_eq (v : featSpan (N := N) fℓ z') :
      (L_lastᗮ.starProjection v : PiLp 2 (fun _ : Fin N ↦ Eℓ)) =
        WithLp.toLp 2 fun β : Fin N ↦
          (v : PiLp 2 (fun _ : Fin N ↦ Eℓ)).ofLp β -
            (⟪fℓ z_new, (v : PiLp 2 (fun _ : Fin N ↦ Eℓ)).ofLp β⟫_ℂ / ℓ z_new z_new) •
              fℓ z_new := by
    simpa only [hz'_last] using
      starProjection_orthogonal_last_span fℓ hfℓ z' (hz'_last.symm ▸ hℓ_new_ne) hL_last_def v
  have hQ_RW_last (W_new : Matrix (Fin N) (Fin N) ℂ) (α : Fin N) :
      K_lastᗮ.starProjection (RW W_new (Bℓ (Fin.last n, α))) = 0 := by
    refine Subtype.ext (WithLp.ofLp_injective 2 <| funext fun β ↦ ?_)
    rw [hQ_eq, hRW_apply]
    simp only [hz'_last, Fin.snoc_last, inner_smul_right, hfk,
      mul_div_cancel_right₀ _ (hk_diag z_new), sub_self, Submodule.coe_zero, WithLp.ofLp_zero,
      Pi.zero_apply]
  have hQRW_norm_iff (W_new : Matrix (Fin N) (Fin N) ℂ) :
      ‖K_lastᗮ.starProjection ∘L RW W_new‖ ≤ 1 ↔
        (pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W).PosSemidef := by
    have hQL : K_lastᗮ.starProjection ∘L RW W_new =
        K_lastᗮ.starProjection ∘L RW W_new ∘L L_lastᗮ.starProjection := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      conv_lhs => rw [← L_lastᗮ.starProjection_add_starProjection_orthogonal v]
      simp only [ContinuousLinearMap.comp_apply, map_add]
      have hmem : L_lastᗮᗮ.starProjection v ∈ Submodule.span ℂ (Set.range fun α : Fin N ↦
          (⟨featVec fℓ z' (Fin.last n, α), Submodule.subset_span ⟨(Fin.last n, α), rfl⟩⟩ :
            featSpan fℓ z')) :=
        hL_last_def ▸ (Submodule.orthogonal_orthogonal L_last).le
          (L_lastᗮᗮ.starProjection_apply_mem v)
      have hvan : K_lastᗮ.starProjection (RW W_new (L_lastᗮᗮ.starProjection v)) = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦ K_lastᗮ.starProjection (RW W_new y) = 0)
          ?_ (by rw [map_zero, map_zero])
          (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [map_smul, map_smul, ha, smul_zero]) hmem
        rintro _ ⟨α, rfl⟩; dsimp only; rw [← hBℓ_eq]; exact hQ_RW_last W_new α
      rw [hvan, add_zero]
    have hinner_id := schurPick_dotProduct_eq_norm_sq_sub hk hℓ fk fℓ hfk hfℓ hz'_cast W W_new
      Bℓ hBℓ_eq (RW W_new) (hRW_apply W_new) K_lastᗮ hQ_eq L_lastᗮ hL_eq
    refine ⟨fun hle ↦ posSemidef_of_isHermitian_re_dotProduct
      (isHermitian_pickMatrix (posSemidef_schurKernel hk (hk_diag z_new))
        (posSemidef_schurKernel hℓ hℓ_new_ne) z W) fun c ↦ ?_,
      fun hS_psd ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_⟩
    · rw [← hinner_id c, sub_nonneg]
      set v : featSpan (N := N) fℓ z' := ∑ p : Fin n × Fin N, c p • Bℓ (p.1.castSucc, p.2)
      rw [show K_lastᗮ.starProjection (RW W_new v) =
        (K_lastᗮ.starProjection ∘L RW W_new) (L_lastᗮ.starProjection v) by
          simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T v) hQL]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_of_opNorm_le_one hle _) 2
    · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      set c : Fin n × Fin N → ℂ := fun p ↦ Bℓ.repr u (p.1.castSucc, p.2)
      set v : featSpan (N := N) fℓ z' := ∑ p : Fin n × Fin N, c p • Bℓ (p.1.castSucc, p.2)
      set w_last : featSpan (N := N) fℓ z' :=
        ∑ α : Fin N, Bℓ.repr u (Fin.last n, α) • Bℓ (Fin.last n, α)
      have hu_eq : u = v + w_last := by
        conv_lhs => rw [← Bℓ.sum_repr u]
        rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        congr 1; simp [v, c, Fintype.sum_prod_type]
      have hw_L : L_lastᗮ.starProjection w_last = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
          hL_last_def]
        exact Submodule.sum_mem _ fun α _ ↦
          Submodule.smul_mem _ _ (hBℓ_eq _ ▸ Submodule.subset_span ⟨α, rfl⟩)
      have hLu : L_lastᗮ.starProjection u = L_lastᗮ.starProjection v := by
        rw [hu_eq, map_add, hw_L, add_zero]
      have hQu : (K_lastᗮ.starProjection ∘L RW W_new) u = K_lastᗮ.starProjection (RW W_new v) := by
        simp only [ContinuousLinearMap.comp_apply, hu_eq, map_add, show
          K_lastᗮ.starProjection (RW W_new w_last) = 0 by
            simp only [w_last, map_sum, map_smul, hQ_RW_last, smul_zero, Finset.sum_const_zero],
          add_zero]
      rw [hQu]
      have hdiff := hinner_id c
      have hnn := hS_psd.re_dotProduct_nonneg c; rw [RCLike.re_to_complex] at hnn
      have hproj_le : ‖L_lastᗮ.starProjection v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← hLu]
        exact pow_le_pow_left₀ (norm_nonneg _) (L_lastᗮ.norm_starProjection_apply_le u) 2
      linarith
  refine ⟨?_, fun hS_psd ↦ ?_⟩
  · rintro ⟨W_new, hP_ext⟩
    exact (hQRW_norm_iff W_new).mp <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul K_lastᗮ.starProjection_norm_le ((hRW_iff W_new).mp hP_ext)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · obtain ⟨R_init, hR_init_le, hR_init_app⟩ :=
      (pickMatrix_posSemidef_iff_exists_contraction_on_span hk hℓ fk fℓ hfk hfℓ z W
        hℓ_li_init).mp hP
    have hcol_le (y : featSpan (N := N) fℓ z') (hy : y ∈ P_sub) : ‖RW 0 y‖ ≤ ‖y‖ := by
      have hex_comb : ∃ c : Fin n × Fin N → ℂ,
          y = ∑ p : Fin n × Fin N, c p • Bℓ (p.1.castSucc, p.2) := by
        rw [hP_sub_def] at hy
        refine Submodule.span_induction
          (p := fun (u : featSpan (N := N) fℓ z') _ ↦
            ∃ c : Fin n × Fin N → ℂ, u = ∑ p, c p • Bℓ (p.1.castSucc, p.2))
          ?_ ⟨0, by simp⟩
          (fun a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩ ↦
            ⟨ca + cb, by simp [ha, hb, add_smul, Finset.sum_add_distrib]⟩)
          (fun r a _ ⟨ca, ha⟩ ↦ ⟨r • ca, by simp [ha, mul_smul, Finset.smul_sum]⟩) hy
        rintro _ ⟨q, rfl⟩
        exact ⟨Pi.single q 1, by
          rw [Finset.sum_eq_single q (fun p _ hp ↦ by simp [hp])
            (fun h ↦ absurd (Finset.mem_univ q) h)]; simp⟩
      obtain ⟨c, hy_eq⟩ := hex_comb
      let v₀ : featSpan (N := N) fℓ z :=
        ∑ p : Fin n × Fin N, c p • ⟨featVec fℓ z p, Submodule.subset_span ⟨p, rfl⟩⟩
      have hv₀_eq : (y : PiLp 2 (fun _ : Fin N ↦ Eℓ)) = (v₀ : PiLp 2 (fun _ : Fin N ↦ Eℓ)) := by
        simp only [hy_eq, v₀, Submodule.coe_sum, SetLike.val_smul]
        exact Finset.sum_congr rfl fun ⟨i, α⟩ _ ↦ by rw [hBℓ_eq]; simp [featVec, hz'_cast]
      have hRW_eq : (RW 0 y : PiLp 2 (fun _ : Fin N ↦ Ek)) =
          (R_init v₀ : PiLp 2 (fun _ : Fin N ↦ Ek)) := by
        simp only [hy_eq, v₀, map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul]
        exact Finset.sum_congr rfl fun ⟨i, α⟩ _ ↦ by rw [hRW_apply, hR_init_app]; simp [hz'_cast]
      change ‖(RW 0 y : PiLp 2 (fun _ : Fin N ↦ Ek))‖ ≤ ‖(y : PiLp 2 (fun _ : Fin N ↦ Eℓ))‖
      rw [hRW_eq, hv₀_eq]; exact norm_apply_le_of_opNorm_le_one hR_init_le v₀
    obtain ⟨R_ext, hR_ext_norm, hR_ext_on_P, hQ_R_ext⟩ :=
      exists_contraction_eq_on_subspace_and_orthProj P_sub K_lastᗮ (RW 0) hcol_le
        ((hQRW_norm_iff 0).mpr hS_psd)
    let W_new : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun α β ↦
      conj (⟪fk z_new, (R_ext (Bℓ (Fin.last n, α)) : PiLp 2 (fun _ : Fin N ↦ Ek)).ofLp β⟫_ℂ /
        k z_new z_new)
    have hR_ext_eq_RW : R_ext = RW W_new := ContinuousLinearMap.ext fun v ↦ by
      rw [← Bℓ.sum_repr v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun ⟨i, α⟩ _ ↦ ?_
      rw [map_smul, map_smul]; congr 1
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · have hQ0 : (K_lastᗮ.starProjection (R_ext (Bℓ (Fin.last n, α))) :
            PiLp 2 (fun _ : Fin N ↦ Ek)) = 0 := by rw [hQ_R_ext, hQ_RW_last]; rfl
        apply Subtype.ext; refine WithLp.ofLp_injective 2 <| funext fun β ↦ ?_
        have hcoord := congrArg (fun u : PiLp 2 (fun _ : Fin N ↦ Ek) ↦ u.ofLp β)
          (hQ_eq (R_ext (Bℓ (Fin.last n, α))))
        rw [hQ0, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
        rw [hRW_apply]
        simpa [hz'_last, W_new, Matrix.conjTranspose_apply, RCLike.star_def] using
          sub_eq_zero.mp hcoord.symm
      · rw [hR_ext_on_P _ (hP_sub_def ▸ Submodule.subset_span ⟨(i₀, α), rfl⟩)]
        apply Subtype.ext; rw [hRW_apply, hRW_apply]; simp
    exact ⟨W_new, (hRW_iff W_new).mpr (hR_ext_eq_RW ▸ hR_ext_norm)⟩

/-- **One-point Pick extension characterization**: suppose `k` and `ℓ` are positive-semidefinite
scalar kernels with `k x x ≠ 0` everywhere, `pickMatrix k ℓ z W` is positive semidefinite, and the
extended family `ℓ_{z_1}, …, ℓ_{z_n}, ℓ_{z_new}` is linearly independent. Then there exists an
`N × N` matrix `W_new` extending `W` at `z_new` with positive-semidefinite Pick matrix if and only
if the one-point Schur-complement Pick matrix
`pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W` is positive semidefinite. -/
theorem exists_pickMatrix_snoc_posSemidef_iff {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) (hk_diag : ∀ x, k x x ≠ 0)
    {n N : ℕ} {z : Fin n → X} {z_new : X} {W : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hP : (pickMatrix k ℓ z W).PosSemidef)
    (hℓ_li : LinearIndependent ℂ (Fin.snoc (fun i (x : X) ↦ ℓ x (z i)) (fun x : X ↦ ℓ x z_new))) :
    (∃ W_new : Matrix (Fin N) (Fin N) ℂ,
        (pickMatrix k ℓ (Fin.snoc z z_new) (Fin.snoc W W_new)).PosSemidef) ↔
      (pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W).PosSemidef :=
  exists_pickMatrix_snoc_posSemidef_iff_of_feature hk hℓ hk_diag
    hk.kolmogorovFeature hℓ.kolmogorovFeature
    (Matrix.PosSemidef.inner_kolmogorovFeature hk)
    (Matrix.PosSemidef.inner_kolmogorovFeature hℓ) hP hℓ_li

end OnePointExtension

end Papers.arxiv_2405_16319
