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

public import Papers.arxiv_2405_16319.Defs

import Papers.arxiv_2405_16319.Caratheodory.Fourier

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Preliminaries for the Maximal Disc Theorem for the Bergman Kernel

Regular-kernel, iterated Schur-complement, and iterated right-hand limit preliminaries for the
maximal complete-Pick disc theorem for `bergmanKernel`: nonvanishing and positivity of
`bergmanKernel`, Gram-determinant characterization of kernel column linear independence, leading
principal minors and scaled Szegő witness for `IsRegularHolomorphicKernelOn`, and iterated Schur
complement limits (`iterSchurKernel`, `iterCoeffSchur`, `iterCoeffKernel`, `IteratedLimitRight`).

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`: Definition 8.6 (regdef) and Lemma 8.8 (lemma1).
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319
open Complex Filter InnerProductSpace Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Bergman Kernel Positivity and Column Linear Independence -/

private lemma one_sub_mul_conj_ne_zero_of_ball {r : ℝ} (hr1 : r ≤ 1)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    1 - z * starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
  have hz' : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans_le hr1
  have hw' : ‖w‖ < 1 := (mem_ball_zero_iff.mp hw).trans_le hr1
  have h1 : ‖z * starRingEnd ℂ w‖ = 1 := by
    rw [show z * starRingEnd ℂ w = 1 from (sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1; nlinarith [norm_nonneg z, norm_nonneg w]

/-- The Bergman kernel does not vanish on `ball (0 : ℂ) r × ball (0 : ℂ) r` whenever `r ≤ 1`. -/
theorem bergmanKernel_ne_zero {r : ℝ} (hr1 : r ≤ 1) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r)
    (hw : w ∈ ball (0 : ℂ) r) : bergmanKernel z w ≠ 0 := by
  rw [bergmanKernel_apply]; exact inv_ne_zero (pow_ne_zero 2
    (one_sub_mul_conj_ne_zero_of_ball hr1 hz hw))
private lemma posSemidef_szego_ball_of_le_one {r : ℝ} (hr1 : r ≤ 1) :
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ (1 - z.1 * starRingEnd ℂ w.1)⁻¹) := by
  let f : ball (0 : ℂ) r → ball (0 : ℂ) 1 :=
    fun z ↦ ⟨z.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp z.2).trans_le hr1)⟩
  have heq : (fun z w : ball (0 : ℂ) r ↦ (1 - z.1 * starRingEnd ℂ w.1)⁻¹) =
      Matrix.submatrix (Matrix.of fun z w : ball (0 : ℂ) 1 ↦
        conj (TauCeti.druryArvesonKernel ℂ z w)) f f := by
    ext z w; simp only [Matrix.submatrix_apply, Matrix.of_apply, TauCeti.druryArvesonKernel_def,
      map_inv₀, map_sub, map_one, RCLike.inner_apply', map_mul, starRingEnd_self_apply, mul_comm, f]
  exact heq ▸ ((TauCeti.posSemidef_druryArvesonKernel ℂ (E := ℂ)).conj).submatrix f

/-- The Bergman kernel is positive semidefinite on `Metric.ball (0 : ℂ) r` whenever `r ≤ 1`. -/
theorem posSemidef_bergmanKernel_ball {r : ℝ} (hr1 : r ≤ 1) :
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1) := by
  have heq : (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1) = fun z w : ball (0 : ℂ) r ↦
      (1 - z.1 * starRingEnd ℂ w.1)⁻¹ * (1 - z.1 * starRingEnd ℂ w.1)⁻¹ := by
    ext z w; simp [bergmanKernel_apply, sq]
  exact heq ▸ posSemidef_mul' (posSemidef_szego_ball_of_le_one hr1)
    (posSemidef_szego_ball_of_le_one hr1)
private lemma posSemidef_conj_apply {X : Type*} {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    (z w : X) : starRingEnd ℂ (k z w) = k w z := by
  simpa [RCLike.star_def] using hk.isHermitian.apply w z
private lemma posSemidef_re_diag_nonneg {X : Type*} {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    (x : X) : 0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1
private lemma posSemidef_im_diag_zero {X : Type*} {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    (x : X) : (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2
private lemma posSemidef_re_diag_pos {X : Type*} {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    {x : X} (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (posSemidef_re_diag_nonneg hk x) fun h0 ↦
    hx (Complex.ext h0.symm (posSemidef_im_diag_zero hk x))

/-- For a positive-semidefinite kernel `k` on `X`, linear independence of the kernel columns
`w ↦ k w (z i)` (`i : Fin n`) is equivalent to nonvanishing of `det [k (z i) (z j)]`. -/
theorem linearIndependent_kernel_iff_det_ne_zero {X : Type*} {k : X → X → ℂ}
    (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X) :
    LinearIndependent ℂ (fun i : Fin n ↦ fun w : X ↦ k w (z i)) ↔
      (Matrix.of fun i j : Fin n ↦ k (z i) (z j)).det ≠ 0 := by
  let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ k (z i) (z j)
  have hG_psd : G.PosSemidef := hk.submatrix z
  rw [← hG_psd.posDef_iff_det_ne_zero]
  constructor
  · intro hli; rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG_psd.isHermitian, fun c hc ↦
      lt_of_le_of_ne (hG_psd.dotProduct_mulVec_nonneg c) fun h0 ↦ hc ?_⟩
    have hsum_zero : ∑ i : Fin n, ∑ j : Fin n, star (c i) * k (z i) (z j) * c j = 0 := by
      simpa only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
        mul_assoc] using h0.symm
    have hnorm0 : ‖∑ j : Fin n, c j • hk.kolmogorovFeature (z j)‖ ^ 2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hinner : ⟪∑ j : Fin n, c j • hk.kolmogorovFeature (z j),
            ∑ i : Fin n, c i • hk.kolmogorovFeature (z i)⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, star (c i) * k (z i) (z j) * c j := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          Matrix.PosSemidef.inner_kolmogorovFeature, RCLike.star_def, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hinner, hsum_zero, map_zero]
    have hv0 : ∑ j : Fin n, c j • hk.kolmogorovFeature (z j) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hfun0 : ∑ j : Fin n, c j • (fun w : X ↦ k w (z j)) = 0 := by
      ext w; have h1 := congrArg (fun u ↦ ⟪u, hk.kolmogorovFeature w⟫_ℂ) hv0
      simp only [inner_zero_left, sum_inner, inner_smul_left,
        Matrix.PosSemidef.inner_kolmogorovFeature] at h1
      have h2 := congrArg (starRingEnd ℂ) h1
      simp only [map_sum, map_mul, starRingEnd_self_apply, posSemidef_conj_apply hk, map_zero] at h2
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
    exact funext fun j ↦ (Fintype.linearIndependent_iff.mp hli) c hfun0 j
  · intro hpd; rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
    have hc_ne : c ≠ 0 := fun h0 ↦ hne fun i ↦ by rw [h0]; rfl
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hc_ne
    have hrow (i : Fin n) : (G *ᵥ c) i = 0 := by
      simpa [Matrix.mulVec, dotProduct, G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using congrFun hc (z i)
    have hquad0 : star c ⬝ᵥ G *ᵥ c = 0 := by simp [dotProduct, hrow]
    rw [hquad0] at hpos; exact lt_irrefl _ hpos

/-! ### 2. Regular Holomorphic Kernels and Scaled Szegő Witness -/

/-- Every leading principal submatrix of a positive-semidefinite double power series is positive
semidefinite. -/
theorem posSemidef_coeff_of_hasSum {r : ℝ} (hr : 0 < r) {K : ℂ → ℂ → ℂ} {C : ℕ → ℕ → ℂ}
    (hpsd : Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1))
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w))
    (N : ℕ) : (Matrix.of fun i j : Fin N ↦ C i.1 j.1).PosSemidef := by
  refine posSemidef_coeff_of_posSemidef_doubleSeries hr
    (fun z hz w hw ↦ (hsum z hz w hw).summable) ?_ N
  have heq : (fun z w : ball (0 : ℂ) r ↦
      ∑' p : ℕ × ℕ, C p.1 p.2 * z.1 ^ p.1 * starRingEnd ℂ (w.1 ^ p.2)) =
      fun z w : ball (0 : ℂ) r ↦ K z.1 w.1 := by ext z w; exact (hsum z.1 z.2 w.1 w.2).tsum_eq
  exact heq ▸ hpsd

/-- Every leading principal submatrix of the coefficient matrix of a regular holomorphic kernel is
positive definite. -/
theorem IsRegularHolomorphicKernelOn.coeff_posDef {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) ↦ ℓc i.1 j.1).PosDef :=
  (posSemidef_coeff_of_hasSum hℓ.radius_pos hℓ.posSemidef
    (fun _ hz _ hw ↦ hℓ.hasSum hz hw) (n + 1)).posDef_iff_det_ne_zero.mpr (hℓ.coeff_det_ne_zero n)

/-- For a positive-semidefinite double power-series kernel on `ball (0 : ℂ) r`, nonvanishing of all
principal minors of `ℓc` is equivalent to nonvanishing of all leading principal minors. -/
theorem isRegularHolomorphicKernelOn_iff_leading_det {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ} :
    IsRegularHolomorphicKernelOn r ℓ ℓc ↔
      0 < r ∧ Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ∧
        (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
          HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ z w)) ∧
        (∃ δ > 0, δ ≤ r ∧ ∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z →
          (∀ i, z i ∈ ball (0 : ℂ) δ) →
          LinearIndependent ℂ (fun i : Fin n ↦ fun w : ball (0 : ℂ) r ↦ ℓ w.1 (z i))) ∧
        (∀ n : ℕ, (Matrix.of fun i j : Fin (n + 1) ↦ ℓc i.1 j.1).det ≠ 0) := by
  refine ⟨fun hℓ ↦ ⟨hℓ.radius_pos, hℓ.posSemidef, fun _ hz _ hw ↦ hℓ.hasSum hz hw,
    hℓ.exists_ball_linearIndependent, hℓ.coeff_det_ne_zero⟩, ?_⟩
  rintro ⟨hr, hpsd, hsum, hli, hlead⟩
  refine isRegularHolomorphicKernelOn_iff.mpr ⟨hr, hpsd, hsum, hli, fun m s hs ↦ ?_⟩
  let N : ℕ := Finset.univ.sup s
  have hA_pd : (Matrix.of fun i j : Fin (N + 1) ↦ ℓc i.1 j.1).PosDef :=
    (posSemidef_coeff_of_hasSum hr hpsd hsum (N + 1)).posDef_iff_det_ne_zero.mpr (hlead N)
  let e : Fin (m + 1) → Fin (N + 1) :=
    fun i ↦ ⟨s i, Nat.lt_succ_of_le (Finset.le_sup (f := s) (Finset.mem_univ i))⟩
  have hsub_pd := hA_pd.submatrix (e := e) (fun i j hij ↦ hs (congrArg Fin.val hij))
  exact hsub_pd.posSemidef.posDef_iff_det_ne_zero.mp hsub_pd

/-- The scaled Szegő kernel `ℓ(z, w) = (1 - 2 * z * conj w)⁻¹` with diagonal coefficients
`ℓc i j = if i = j then 2 ^ i else 0` is a regular holomorphic kernel on
`Metric.ball (0 : ℂ) (1 / Real.sqrt 2)`. -/
theorem isRegularHolomorphicKernelOn_scaledSzego :
    IsRegularHolomorphicKernelOn (1 / Real.sqrt 2) (fun z w ↦ (1 - 2 * z * starRingEnd ℂ w)⁻¹)
      (fun i j ↦ if i = j then (2 : ℂ) ^ i else 0) := by
  have hr_pos : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hnorm_lt (z w : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 2))
      (hw : w ∈ ball (0 : ℂ) (1 / Real.sqrt 2)) : ‖2 * z * starRingEnd ℂ w‖ < 1 := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hrr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, hsq]
    have hprod : ‖z‖ * ‖w‖ < 1 / 2 :=
      hrr ▸ mul_lt_mul'' (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hw)
        (norm_nonneg z) (norm_nonneg w)
    linarith
  have hpsd : Matrix.PosSemidef
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ (1 - 2 * z.1 * starRingEnd ℂ w.1)⁻¹) := by
    let f : ball (0 : ℂ) (1 / Real.sqrt 2) → ball (0 : ℂ) 1 := fun z ↦ ⟨(Real.sqrt 2 : ℂ) * z.1, by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have hz : ‖z.1‖ < (Real.sqrt 2)⁻¹ := by simpa [one_div] using mem_ball_zero_iff.mp z.2
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      exact (mul_lt_mul_of_pos_left hz hpos).trans_eq (mul_inv_cancel₀ hpos.ne')⟩
    have heq : (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ (1 - 2 * z.1 * starRingEnd ℂ w.1)⁻¹) =
        Matrix.submatrix (Matrix.of fun z w : ball (0 : ℂ) 1 ↦
          (1 - z.1 * starRingEnd ℂ w.1)⁻¹) f f := by
      ext z w; simp only [Matrix.submatrix_apply, Matrix.of_apply, f, map_mul, Complex.conj_ofReal]
      have h2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
        rw [← Complex.ofReal_mul, hsq]; norm_num
      congr 2; linear_combination -h2 * z.1 * starRingEnd ℂ w.1
    exact heq ▸ (posSemidef_szego_ball_of_le_one le_rfl).submatrix f
  refine isRegularHolomorphicKernelOn_iff.mpr ⟨hr_pos, hpsd, ?_, ?_, ?_⟩
  · intro z hz w hw
    have hdiag : HasSum (fun i : ℕ ↦ (2 : ℂ) ^ i * z ^ i * starRingEnd ℂ (w ^ i))
        (1 - 2 * z * starRingEnd ℂ w)⁻¹ :=
      (hasSum_geometric_of_norm_lt_one (hnorm_lt z w hz hw)).congr_fun fun i ↦ by
        rw [map_pow, mul_pow, mul_pow]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun i : ℕ ↦ (i, i)))
      (fun ⟨a, b⟩ hp ↦ by
        by_contra hnot; apply hp
        have hne : a ≠ b := fun h ↦ hnot ⟨a, by simp [h]⟩
        simp [hne])]
    let e := Equiv.ofInjective (fun i : ℕ ↦ (i, i)) fun a b h ↦ (Prod.mk.inj h).1
    refine e.hasSum_iff.mp (hdiag.congr_fun fun i ↦ ?_)
    have he : (e i).1 = (i, i) := rfl
    change (if (e i).1.1 = (e i).1.2 then (2 : ℂ) ^ (e i).1.1 else 0) *
      z ^ (e i).1.1 * starRingEnd ℂ (w ^ (e i).1.2) = (2 : ℂ) ^ i * z ^ i * starRingEnd ℂ (w ^ i)
    simp only [he, ↓reduceIte, map_pow]
  · refine ⟨1 / Real.sqrt 2, hr_pos, le_rfl, fun n z hinj hz ↦ ?_⟩
    rw [linearIndependent_kernel_iff_det_ne_zero hpsd (fun i ↦ ⟨z i, hz i⟩)]
    have hG_psd : (Matrix.of fun i j : Fin n ↦
        (1 - 2 * z i * starRingEnd ℂ (z j))⁻¹).PosSemidef := hpsd.submatrix (fun i ↦ ⟨z i, hz i⟩)
    rw [← hG_psd.posDef_iff_det_ne_zero, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG_psd.isHermitian, fun c hc ↦ lt_of_le_of_ne (hG_psd.dotProduct_mulVec_nonneg c)
      fun h0 ↦ hc ?_⟩
    have hsum_k : HasSum (fun k : ℕ ↦ (2 : ℂ) ^ k *
        (∑ i : Fin n, star (c i) * (z i) ^ k) * (∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k))
        (star c ⬝ᵥ (Matrix.of fun i j : Fin n ↦ (1 - 2 * z i * starRingEnd ℂ (z j))⁻¹) *ᵥ c) := by
      have htot := hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
        hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦
          (((hasSum_geometric_of_norm_lt_one (hnorm_lt (z i) (z j) (hz i) (hz j))).congr_fun
            fun k ↦ by rw [mul_pow, mul_pow]).mul_left (star (c i))).mul_right (c j)
      have hrhs : ∑ i : Fin n, ∑ j : Fin n,
            star (c i) * (1 - 2 * z i * starRingEnd ℂ (z j))⁻¹ * c j =
          star c ⬝ᵥ (Matrix.of fun i j : Fin n ↦ (1 - 2 * z i * starRingEnd ℂ (z j))⁻¹) *ᵥ c := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
          mul_assoc]
      rw [hrhs] at htot; refine htot.congr_fun fun k ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← h0] at hsum_k
    have hre_k : HasSum (fun k : ℕ ↦
        (2 : ℝ) ^ k * ‖∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k‖ ^ 2) 0 := by
      have hzero : Complex.reCLM (0 : ℂ) = 0 := map_zero _
      refine (hzero ▸ Complex.reCLM.hasSum hsum_k).congr_fun fun k ↦ ?_
      have hconj : ∑ i : Fin n, star (c i) * (z i) ^ k =
          starRingEnd ℂ (∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k) := by
        simp only [map_sum, map_mul, map_pow, starRingEnd_self_apply, Complex.star_def]
      rw [Complex.reCLM_apply, hconj, mul_assoc, Complex.conj_mul',
        show (2 : ℂ) ^ k * ((‖∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k‖ : ℂ) ^ 2) =
          (((2 : ℝ) ^ k * ‖∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k‖ ^ 2 : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re]
    have hcoeff (k : ℕ) : ∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k = 0 := by
      have hle := hre_k.summable.le_tsum k fun m _ ↦ by positivity
      rw [hre_k.tsum_eq] at hle
      have h0' : (2 : ℝ) ^ k * ‖∑ j : Fin n, c j * (starRingEnd ℂ (z j)) ^ k‖ ^ 2 = 0 :=
        le_antisymm hle (by positivity)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0').resolve_left (by positivity)))
    let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde fun i ↦ starRingEnd ℂ (z i)
    have hVt_det : V.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
      exact fun i j hij ↦ hinj ((starRingEnd ℂ).injective hij)
    have hVc : V.transpose *ᵥ c = 0 := by
      ext k; simpa [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, mul_comm] using hcoeff k
    have h1 := congrArg (V.transpose⁻¹ *ᵥ ·) hVc
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hVt_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  · intro m s hs
    have hdiag : (Matrix.of fun i j : Fin (m + 1) ↦ if s i = s j then (2 : ℂ) ^ (s i) else 0) =
        Matrix.diagonal fun i : Fin (m + 1) ↦ (2 : ℂ) ^ (s i) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h, hs.ne h]
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (s i) two_ne_zero

/-! ### 3. Pointwise and Coefficient Iterated Schur Complements -/

/-- The `n`-th iterated pointwise Schur complement of `ℓ` along `u : ℕ → ℂ`. -/
def iterSchurKernel (ℓ : ℂ → ℂ → ℂ) (u : ℕ → ℂ) : ℕ → ℂ → ℂ → ℂ
  | 0 => ℓ
  | n + 1 => schurKernel (iterSchurKernel ℓ u n) (u n)
@[simp, grind =] theorem iterSchurKernel_zero (ℓ : ℂ → ℂ → ℂ) (u : ℕ → ℂ) (z w : ℂ) :
    iterSchurKernel ℓ u 0 z w = ℓ z w := by rfl
@[simp, grind =] theorem iterSchurKernel_succ (ℓ : ℂ → ℂ → ℂ) (u : ℕ → ℂ) (n : ℕ) (z w : ℂ) :
    iterSchurKernel ℓ u (n + 1) z w = schurKernel (iterSchurKernel ℓ u n) (u n) z w := by rfl

/-- The `n`-th iterated Schur complement `ℓ^{(n)}_{i, j}` of the coefficient matrix `ℓc`. -/
def iterCoeffSchur (ℓc : ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, i, j => ℓc i j
  | n + 1, i, j => iterCoeffSchur ℓc n i j -
      iterCoeffSchur ℓc n i n * iterCoeffSchur ℓc n n j / iterCoeffSchur ℓc n n n
@[simp, grind =] theorem iterCoeffSchur_zero (ℓc : ℕ → ℕ → ℂ) (i j : ℕ) :
    iterCoeffSchur ℓc 0 i j = ℓc i j := by rfl
@[simp, grind =] theorem iterCoeffSchur_succ (ℓc : ℕ → ℕ → ℂ) (n i j : ℕ) :
    iterCoeffSchur ℓc (n + 1) i j = iterCoeffSchur ℓc n i j -
      iterCoeffSchur ℓc n i n * iterCoeffSchur ℓc n n j / iterCoeffSchur ℓc n n n := by rfl

/-- Double power series kernel `ℓ^{(n)}(z, w)` formed from `iterCoeffSchur ℓc n` for `i, j ≥ n`. -/
def iterCoeffKernel (ℓc : ℕ → ℕ → ℂ) (n : ℕ) (z w : ℂ) : ℂ := ∑' p : ℕ × ℕ,
  if n ≤ p.1 ∧ n ≤ p.2 then iterCoeffSchur ℓc n p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2) else 0
theorem iterCoeffKernel_def (ℓc : ℕ → ℕ → ℂ) (n : ℕ) (z w : ℂ) :
    iterCoeffKernel ℓc n z w = ∑' p : ℕ × ℕ, if n ≤ p.1 ∧ n ≤ p.2 then
      iterCoeffSchur ℓc n p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2) else 0 := by rfl

/-- `iterCoeffSchur ℓc n i j = 0` whenever `i < n ∨ j < n` and earlier pivots are nonzero. -/
theorem iterCoeffSchur_eq_zero_of_lt {ℓc : ℕ → ℕ → ℂ} {n i j : ℕ}
    (hpivot : ∀ m < n, iterCoeffSchur ℓc m m m ≠ 0) (hij : i < n ∨ j < n) :
    iterCoeffSchur ℓc n i j = 0 := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    have hp' : ∀ m < n, iterCoeffSchur ℓc m m m ≠ 0 := fun m hm ↦ hpivot m (Nat.lt_succ_of_lt hm)
    have hpn : iterCoeffSchur ℓc n n n ≠ 0 := hpivot n (Nat.lt_succ_self n)
    rw [iterCoeffSchur_succ]; rcases hij with hi | hj
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [ih hp' (Or.inl hi'), ih hp' (Or.inl hi'), zero_mul, zero_div, sub_zero]
      · rw [mul_div_cancel_left₀ _ hpn, sub_self]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · rw [ih hp' (Or.inr hj'), ih hp' (Or.inr hj'), mul_zero, zero_div, sub_zero]
      · rw [mul_div_cancel_right₀ _ hpn, sub_self]
private lemma posDef_finOne_diag_pos {A : Matrix (Fin 1) (Fin 1) ℂ} (hA : A.PosDef) :
    0 < (A 0 0).re ∧ (A 0 0).im = 0 ∧ A 0 0 ≠ 0 := by
  have hne : A 0 0 ≠ 0 := fun h0 ↦ by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (x := fun _ ↦ 1)
      (fun h ↦ one_ne_zero (congrFun h 0))
    simp [dotProduct, Matrix.mulVec, h0] at hpos
  exact ⟨posSemidef_re_diag_pos hA.posSemidef hne, posSemidef_im_diag_zero hA.posSemidef 0, hne⟩

/-- Positive definiteness of shifted principal submatrices, positivity of pivots, and Hermitian
symmetry of `iterCoeffSchur ℓc n` when all leading principal submatrices of `ℓc` are `PosDef`. -/
theorem iterCoeffSchur_posDef_shifted {ℓc : ℕ → ℕ → ℂ}
    (hpd : ∀ N : ℕ, (Matrix.of fun i j : Fin (N + 1) ↦ ℓc i.1 j.1).PosDef) :
    ∀ n : ℕ,
      (∀ m : ℕ,
        (Matrix.of fun i j : Fin (m + 1) ↦ iterCoeffSchur ℓc n (n + i.1) (n + j.1)).PosDef) ∧
      (0 < (iterCoeffSchur ℓc n n n).re ∧ (iterCoeffSchur ℓc n n n).im = 0 ∧
        iterCoeffSchur ℓc n n n ≠ 0) ∧
      (∀ i j : ℕ, starRingEnd ℂ (iterCoeffSchur ℓc n j i) = iterCoeffSchur ℓc n i j) := by
  intro n; induction n with
  | zero =>
    refine ⟨fun m ↦ by simpa using hpd m, by simpa using posDef_finOne_diag_pos (hpd 0),
      fun i j ↦ by
        simpa [RCLike.star_def] using (hpd (max i j)).isHermitian.apply ⟨i, by omega⟩ ⟨j, by omega⟩⟩
  | succ n ih =>
    rcases ih with ⟨ih_pd, ⟨_, _, ih_ne⟩, ih_herm⟩
    have hstep_pd (m : ℕ) :
        (Matrix.of fun i j : Fin (m + 1) ↦
          iterCoeffSchur ℓc (n + 1) (n + 1 + i.1) (n + 1 + j.1)).PosDef := by
      let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
        Matrix.of fun i j ↦ iterCoeffSchur ℓc n (n + i.1) (n + j.1)
      let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j ↦ iterCoeffSchur ℓc (n + 1) (n + 1 + i.1) (n + 1 + j.1)
      have hS_herm : S.IsHermitian := by
        ext i j; simp only [Matrix.conjTranspose_apply, S, Matrix.of_apply, iterCoeffSchur_succ,
          RCLike.star_def, map_sub, map_div₀, map_mul, ih_herm]; ring
      rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hS_herm, fun x hx ↦ ?_⟩
      let s : ℂ := ∑ j : Fin (m + 1), iterCoeffSchur ℓc n n (n + 1 + j.1) * x j
      let x₀ : ℂ := -s / iterCoeffSchur ℓc n n n
      let y : Fin (m + 2) → ℂ := Fin.cons x₀ x
      have hy_ne : y ≠ 0 := fun hy0 ↦ hx (funext fun j ↦ by simpa [y] using congrFun hy0 j.succ)
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (ih_pd (m + 1))).2 (x := y) hy_ne
      have hs_star : star s =
          ∑ i : Fin (m + 1), star (x i) * iterCoeffSchur ℓc n (n + 1 + i.1) n := by
        simp only [s, star_sum, star_mul', Complex.star_def, ih_herm]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hidx (k : Fin (m + 1)) : n + (k.1 + 1) = n + 1 + k.1 := by omega
      have hrow0 : (A *ᵥ y) 0 = iterCoeffSchur ℓc n n n * x₀ + s := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp only [A, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_succ, y, Fin.cons_zero,
          Fin.cons_succ, hidx, s]
      have hrowS (i : Fin (m + 1)) : (A *ᵥ y) i.succ = iterCoeffSchur ℓc n (n + 1 + i.1) n * x₀ +
          ∑ j : Fin (m + 1), iterCoeffSchur ℓc n (n + 1 + i.1) (n + 1 + j.1) * x j := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp only [A, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_succ, hidx, y,
          Fin.cons_zero, Fin.cons_succ]
      have hAy : star y ⬝ᵥ A *ᵥ y =
          star x₀ * iterCoeffSchur ℓc n n n * x₀ + star x₀ * s + star s * x₀ +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              star (x i) * iterCoeffSchur ℓc n (n + 1 + i.1) (n + 1 + j.1) * x j := by
        have h1 : ∑ i : Fin (m + 1), star (x i) *
            (iterCoeffSchur ℓc n (n + 1 + i.1) n * x₀ +
              ∑ j : Fin (m + 1), iterCoeffSchur ℓc n (n + 1 + i.1) (n + 1 + j.1) * x j) =
            star s * x₀ + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              star (x i) * iterCoeffSchur ℓc n (n + 1 + i.1) (n + 1 + j.1) * x j := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum,
            ← mul_assoc]; rw [hs_star]
        rw [dotProduct, Fin.sum_univ_succ]
        simp only [Pi.star_apply, y, Fin.cons_zero, Fin.cons_succ, hrow0, hrowS]
        rw [h1, mul_add, ← mul_assoc]; ring
      have hSx : star x ⬝ᵥ S *ᵥ x =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            star (x i) * iterCoeffSchur ℓc n (n + 1 + i.1) (n + 1 + j.1) * x j) -
          star s * s / iterCoeffSchur ℓc n n n := by
        simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, iterCoeffSchur_succ,
          Pi.star_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · rw [hs_star]; dsimp only [s]; rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have heq : star x ⬝ᵥ S *ᵥ x = star y ⬝ᵥ A *ᵥ y := by
        rw [hAy, hSx]
        have hx₀_star : star x₀ = -star s / iterCoeffSchur ℓc n n n := by
          simp only [x₀, star_div₀, star_neg, Complex.star_def, ih_herm]
        rw [hx₀_star]; dsimp only [x₀]; field_simp [ih_ne]; ring
      rwa [heq]
    refine ⟨hstep_pd, by simpa using posDef_finOne_diag_pos (hstep_pd 0), fun i j ↦ by
      simp only [iterCoeffSchur_succ, map_sub, map_div₀, map_mul, ih_herm]; ring⟩

/-- Diagonal Schur pivots of a regular holomorphic kernel are strictly positive real numbers. -/
theorem IsRegularHolomorphicKernelOn.iterCoeffSchur_pivot_pos {r : ℝ} {ℓ : ℂ → ℂ → ℂ}
    {ℓc : ℕ → ℕ → ℂ} (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ) :
    0 < (iterCoeffSchur ℓc n n n).re ∧ (iterCoeffSchur ℓc n n n).im = 0 ∧
      iterCoeffSchur ℓc n n n ≠ 0 :=
  (iterCoeffSchur_posDef_shifted (fun N ↦ hℓ.coeff_posDef N) n).2.1

/-- Monotonicity of diagonal entries under one coefficient Schur step. -/
theorem re_iterCoeffSchur_succ_diag_le {ℓc : ℕ → ℕ → ℂ}
    (hpd : ∀ N : ℕ, (Matrix.of fun i j : Fin (N + 1) ↦ ℓc i.1 j.1).PosDef) (n k : ℕ) :
    (iterCoeffSchur ℓc (n + 1) k k).re ≤ (iterCoeffSchur ℓc n k k).re := by
  rcases iterCoeffSchur_posDef_shifted hpd n with ⟨_, ⟨hre_pos, him0, _⟩, hherm⟩
  rw [iterCoeffSchur_succ, Complex.sub_re]
  have hnum : iterCoeffSchur ℓc n k n * iterCoeffSchur ℓc n n k =
      ((‖iterCoeffSchur ℓc n k n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hherm n k, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hden : iterCoeffSchur ℓc n n n = ((iterCoeffSchur ℓc n n n).re : ℂ) :=
    Complex.ext (by simp) him0
  rw [hnum, hden, ← Complex.ofReal_div, Complex.ofReal_re]
  linarith [div_nonneg (sq_nonneg ‖iterCoeffSchur ℓc n k n‖) hre_pos.le]

/-- Monotonicity of diagonal entries under iterated coefficient Schur complements. -/
theorem re_iterCoeffSchur_diag_le_zero {ℓc : ℕ → ℕ → ℂ}
    (hpd : ∀ N : ℕ, (Matrix.of fun i j : Fin (N + 1) ↦ ℓc i.1 j.1).PosDef) (n k : ℕ) :
    (iterCoeffSchur ℓc n k k).re ≤ (ℓc k k).re := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (re_iterCoeffSchur_succ_diag_le hpd n k).trans ih

/-- Absolute convergence of `iterCoeffKernel ℓc n` on `ball (0 : ℂ) r × ball (0 : ℂ) r`. -/
theorem hasSum_iterCoeffKernel {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    HasSum (fun p : ℕ × ℕ ↦
      if n ≤ p.1 ∧ n ≤ p.2 then iterCoeffSchur ℓc n p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)
      else 0) (iterCoeffKernel ℓc n z w) := by
  have hpd := fun N ↦ hℓ.coeff_posDef N
  have hdiag_le (k : ℕ) :
      0 ≤ (iterCoeffSchur ℓc n k k).re ∧ (iterCoeffSchur ℓc n k k).re ≤ (ℓc k k).re := by
    refine ⟨?_, re_iterCoeffSchur_diag_le_zero hpd n k⟩
    by_cases hk : n ≤ k
    · have hsub := (iterCoeffSchur_posDef_shifted hpd n).1 (k - n)
      simpa [Nat.add_sub_cancel' hk] using
        posSemidef_re_diag_nonneg hsub.posSemidef ⟨k - n, by omega⟩
    · simp [iterCoeffSchur_eq_zero_of_lt (j := k)
        (fun m _ ↦ (hℓ.iterCoeffSchur_pivot_pos m).2.2) (Or.inl (Nat.lt_of_not_ge hk))]
  have hoff_le (i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) :
      ‖iterCoeffSchur ℓc n i j‖ ≤ Real.sqrt (ℓc i i).re * Real.sqrt (ℓc j j).re := by
    have hM := ((iterCoeffSchur_posDef_shifted hpd n).1 (max (i - n) (j - n))).posSemidef
    have hcs := hM.normSq_le ⟨i - n, by omega⟩ ⟨j - n, by omega⟩
    simp only [Matrix.of_apply, Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hj,
      RCLike.normSq_eq_def'] at hcs
    have hi_le := hdiag_le i; have hj_le := hdiag_le j
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (hi_le.1.trans hi_le.2), Real.sq_sqrt (hj_le.1.trans hj_le.2)]
    exact hcs.trans (mul_le_mul hi_le.2 hj_le.2 hj_le.1 (hi_le.1.trans hi_le.2))
  set ρ : ℝ := max ‖z‖ ‖w‖; set R : ℝ := (ρ + r) / 2 with hR_def
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left (norm_nonneg z)
  have hρ_lt : ρ < r := max_lt (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hw)
  have hR_pos : 0 < R := by rw [hR_def]; linarith
  have hRmem : (R : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hR_def]; linarith
  obtain ⟨B, hB⟩ :=
    (hℓ.hasSum hRmem hRmem).summable.norm.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨(0, 0), rfl⟩)
  set q : ℝ := ρ / R
  have hq_nn : 0 ≤ q := div_nonneg hρ_nn hR_pos.le
  have hq_lt : q < 1 := (div_lt_one hR_pos).mpr (by rw [hR_def]; linarith)
  have hgeom : Summable fun p : ℕ × ℕ ↦ B * q ^ p.1 * q ^ p.2 := by
    have hs := summable_geometric_of_lt_one hq_nn hq_lt
    exact ((hs.mul_of_nonneg hs (fun _ ↦ pow_nonneg hq_nn _) (fun _ ↦ pow_nonneg hq_nn _)).mul_left
      B).congr fun p ↦ by ring
  refine (Summable.of_norm_bounded hgeom fun p ↦ ?_).hasSum
  split_ifs with hp
  · have hdiag_B (k : ℕ) : (ℓc k k).re * R ^ (2 * k) ≤ B := by
      have h1 : ‖ℓc k k * (R : ℂ) ^ k * starRingEnd ℂ ((R : ℂ) ^ k)‖ ≤ B := hB ⟨(k, k), rfl⟩
      rw [norm_mul, norm_mul, map_pow, Complex.conj_ofReal, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, mul_assoc, ← pow_add, ← two_mul] at h1
      exact le_trans (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (by positivity)) h1
    have hfac (k : ℕ) : Real.sqrt (ℓc k k).re * ρ ^ k ≤ Real.sqrt B * q ^ k := by
      have hnn : 0 ≤ (ℓc k k).re := (hdiag_le k).1.trans (hdiag_le k).2
      have hsqrt_le : Real.sqrt (ℓc k k).re * R ^ k ≤ Real.sqrt B := by
        refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg B)).mp ?_
        rw [mul_pow, Real.sq_sqrt hnn, Real.sq_sqrt hB_nn, ← pow_mul, mul_comm k 2]; exact hdiag_B k
      rw [show ρ = q * R from (div_mul_cancel₀ ρ hR_pos.ne').symm, mul_pow,
        show Real.sqrt (ℓc k k).re * (q ^ k * R ^ k) = (Real.sqrt (ℓc k k).re * R ^ k) * q ^ k by
          ring]
      exact mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg hq_nn k)
    have hzρ : ‖z‖ ^ p.1 ≤ ρ ^ p.1 := pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) _
    have hwρ : ‖w‖ ^ p.2 ≤ ρ ^ p.2 := pow_le_pow_left₀ (norm_nonneg w) (le_max_right _ _) _
    calc ‖iterCoeffSchur ℓc n p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)‖
        = ‖iterCoeffSchur ℓc n p.1 p.2‖ * ‖z‖ ^ p.1 * ‖w‖ ^ p.2 := by
          rw [norm_mul, norm_mul, map_pow, norm_pow, norm_pow, RCLike.norm_conj]
      _ ≤ (Real.sqrt (ℓc p.1 p.1).re * Real.sqrt (ℓc p.2 p.2).re) * ρ ^ p.1 * ρ ^ p.2 :=
          mul_le_mul (mul_le_mul (hoff_le p.1 p.2 hp.1 hp.2) hzρ (by positivity) (by positivity))
            hwρ (by positivity) (by positivity)
      _ = (Real.sqrt (ℓc p.1 p.1).re * ρ ^ p.1) * (Real.sqrt (ℓc p.2 p.2).re * ρ ^ p.2) := by ring
      _ ≤ (Real.sqrt B * q ^ p.1) * (Real.sqrt B * q ^ p.2) :=
          mul_le_mul (hfac p.1) (hfac p.2) (by positivity) (by positivity)
      _ = B * q ^ p.1 * q ^ p.2 := by rw [mul_mul_mul_comm, Real.mul_self_sqrt hB_nn]; ring
  · rw [norm_zero]; positivity

/-- At `n = 0`, `iterCoeffKernel ℓc 0` agrees with `ℓ` on `ball (0 : ℂ) r × ball (0 : ℂ) r`. -/
theorem iterCoeffKernel_zero_eq {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    iterCoeffKernel ℓc 0 z w = ℓ z w := by
  have h1 := hasSum_iterCoeffKernel hℓ 0 hz hw
  have heq : (fun p : ℕ × ℕ ↦ if 0 ≤ p.1 ∧ 0 ≤ p.2 then
      iterCoeffSchur ℓc 0 p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2) else 0) =
      fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2) := by ext p; simp
  rw [heq] at h1; exact h1.unique (hℓ.hasSum hz hw)

/-! ### 4. General One-Step Coefficient Schur Limit and Iterated Right-Hand Limits -/

/-- One-step coefficient Schur complement of `C : ℕ → ℕ → ℂ` with respect to pivot index `k`. -/
def coeffSchurStep (C : ℕ → ℕ → ℂ) (k i j : ℕ) : ℂ := C i j - C i k * C k j / C k k
theorem coeffSchurStep_def (C : ℕ → ℕ → ℂ) (k i j : ℕ) :
    coeffSchurStep C k i j = C i j - C i k * C k j / C k k := by rfl
/-- Vanishing below `k + 1` of `coeffSchurStep C k` when `C` vanishes below `k` and `C k k ≠ 0`. -/
theorem coeffSchurStep_eq_zero_of_lt {C : ℕ → ℕ → ℂ} {k : ℕ}
    (hvan : ∀ i j, i < k ∨ j < k → C i j = 0) (hk : C k k ≠ 0)
    {i j : ℕ} (hij : i < k + 1 ∨ j < k + 1) : coeffSchurStep C k i j = 0 := by
  rw [coeffSchurStep_def]; rcases hij with hi | hj
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [hvan i j (Or.inl hi'), hvan i k (Or.inl hi'), zero_mul, zero_div, sub_zero]
    · rw [mul_div_cancel_left₀ _ hk, sub_self]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [hvan i j (Or.inr hj'), hvan k j (Or.inr hj'), mul_zero, zero_div, sub_zero]
    · rw [mul_div_cancel_right₀ _ hk, sub_self]
private lemma half_radius_mem_ball {r : ℝ} (hr : 0 < r) : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
  exact half_lt_self hr
private lemma tendsto_ofReal_pow_zero {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun t : ℝ ↦ (t : ℂ) ^ m := Complex.continuous_ofReal.pow m
  simpa [zero_pow hm] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
private lemma pow_div_pow_eq_pow_sub {K : Type*} [Field K] {x : K} (hx : x ≠ 0) {a b : ℕ}
    (h : b ≤ a) : x ^ a / x ^ b = x ^ (a - b) := by rw [div_eq_mul_inv, ← pow_sub₀ x hx h]
private lemma tendsto_tsum_of_power_bound {ρ : ℝ} (hρ : 0 < ρ)
    {D : ℕ × ℕ → ℂ} {e : ℕ × ℕ → ℕ} (hdom : Summable fun p : ℕ × ℕ ↦ ‖D p‖ * ρ ^ e p) :
    Tendsto (fun t : ℝ ↦ ∑' p : ℕ × ℕ, D p * (t : ℂ) ^ e p)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' p : ℕ × ℕ, if e p = 0 then D p else 0)) := by
  refine tendsto_tsum_of_dominated_convergence hdom (fun p ↦ ?_) ?_
  · by_cases he : e p = 0
    · simp [he]
    · simp only [he, ↓reduceIte]; simpa using tendsto_const_nhds.mul (tendsto_ofReal_pow_zero he)
  · filter_upwards [Ioo_mem_nhdsGT hρ] with t ht p
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)

/-- Diagonal rescaled right-hand limit `K(t, t) / t ^ (2 * k) → C k k` as `t → 0⁺`. -/
theorem tendsto_diag_div_pow_of_vanishing_lt {r : ℝ} (hr : 0 < r) {K : ℂ → ℂ → ℂ}
    {C : ℕ → ℕ → ℂ} {k : ℕ} (hvan : ∀ i j, i < k ∨ j < k → C i j = 0)
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w)) :
    Tendsto (fun t : ℝ ↦ K (t : ℂ) (t : ℂ) / (t : ℂ) ^ (2 * k)) (𝓝[>] (0 : ℝ)) (𝓝 (C k k)) := by
  have hρ_pos : 0 < r / 2 := half_pos hr
  have hdom : Summable fun p : ℕ × ℕ ↦ ‖C p.1 p.2‖ * (r / 2) ^ ((p.1 - k) + (p.2 - k)) := by
    have hs := (hsum _ (half_radius_mem_ball hr) _ (half_radius_mem_ball hr)).summable.norm
    refine (hs.div_const ((r / 2) ^ (2 * k))).congr fun p ↦ ?_
    by_cases hp : k ≤ p.1 ∧ k ≤ p.2
    · rw [norm_mul, norm_mul, map_pow, Complex.conj_ofReal, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, mul_assoc, ← pow_add, mul_div_assoc,
        pow_div_pow_eq_pow_sub hρ_pos.ne' (by omega : 2 * k ≤ p.1 + p.2),
        show p.1 + p.2 - 2 * k = (p.1 - k) + (p.2 - k) by omega]
    · simp [hvan p.1 p.2 (by omega)]
  have heq_ev : (fun t : ℝ ↦ K (t : ℂ) (t : ℂ) / (t : ℂ) ^ (2 * k)) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ ∑' p : ℕ × ℕ, C p.1 p.2 * (t : ℂ) ^ ((p.1 - k) + (p.2 - k)) := by
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with t ht
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; linarith [ht.2]
    rw [← (hsum _ ht_mem _ ht_mem).tsum_eq, ← tsum_div_const]; refine tsum_congr fun p ↦ ?_
    by_cases hp : k ≤ p.1 ∧ k ≤ p.2
    · rw [map_pow, Complex.conj_ofReal, mul_assoc, ← pow_add, mul_div_assoc,
        pow_div_pow_eq_pow_sub (Complex.ofReal_ne_zero.mpr ht.1.ne') (by omega : 2 * k ≤ p.1 + p.2),
        show p.1 + p.2 - 2 * k = (p.1 - k) + (p.2 - k) by omega]
    · simp [hvan p.1 p.2 (by omega)]
  have htsum_eq : (∑' p : ℕ × ℕ, if (p.1 - k) + (p.2 - k) = 0 then C p.1 p.2 else 0) = C k k := by
    rw [tsum_eq_single (k, k)]; · simp
    · rintro ⟨a, b⟩ hab; split_ifs with h1
      · by_cases h2 : k ≤ a ∧ k ≤ b
        · exact absurd (Prod.ext (by omega) (by omega)) hab
        · exact hvan a b (by omega)
      · rfl
  rw [← htsum_eq]; exact (tendsto_tsum_of_power_bound hρ_pos hdom).congr' heq_ev.symm

private lemma tendsto_slice_div_pow {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ} {A : ℕ × ℕ → ℂ}
    {idx : ℕ × ℕ → ℕ} {emb : ℕ → ℕ × ℕ} {k : ℕ} (hemb : Function.Injective emb)
    (hrange : ∀ p : ℕ × ℕ, idx p = k → p ∈ Set.range emb)
    (hvan : ∀ p : ℕ × ℕ, idx p < k → A p = 0) (hidx : ∀ i, idx (emb i) = k)
    (hsum : ∀ u ∈ ball (0 : ℂ) r, HasSum (fun p : ℕ × ℕ ↦ A p * u ^ idx p) (G u)) :
    Summable (fun i : ℕ ↦ A (emb i)) ∧
      Tendsto (fun t : ℝ ↦ G (t : ℂ) / (t : ℂ) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, A (emb i))) := by
  have hρ_pos : 0 < r / 2 := half_pos hr; have hρ_mem := half_radius_mem_ball hr
  have hsumm_emb : Summable (fun i : ℕ ↦ A (emb i)) := by
    have hs := ((hsum _ hρ_mem).summable.comp_injective hemb).div_const (((r / 2 : ℝ) : ℂ) ^ k)
    have hne : ((r / 2 : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
    exact hs.congr fun i ↦ by dsimp; rw [hidx i, mul_div_cancel_right₀ _ hne]
  refine ⟨hsumm_emb, ?_⟩
  have hdom : Summable fun p : ℕ × ℕ ↦ ‖A p‖ * (r / 2) ^ (idx p - k) := by
    refine ((hsum _ hρ_mem).summable.norm.div_const ((r / 2) ^ k)).congr fun p ↦ ?_
    by_cases hp : k ≤ idx p
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, mul_div_assoc,
        pow_div_pow_eq_pow_sub hρ_pos.ne' hp]
    · simp [hvan p (Nat.lt_of_not_ge hp)]
  have heq_ev : (fun t : ℝ ↦ G (t : ℂ) / (t : ℂ) ^ k) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ ∑' p : ℕ × ℕ, A p * (t : ℂ) ^ (idx p - k) := by
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with t ht
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; linarith [ht.2]
    rw [← (hsum _ ht_mem).tsum_eq, ← tsum_div_const]; refine tsum_congr fun p ↦ ?_
    by_cases hp : k ≤ idx p
    · rw [mul_div_assoc, pow_div_pow_eq_pow_sub (Complex.ofReal_ne_zero.mpr ht.1.ne') hp]
    · simp [hvan p (Nat.lt_of_not_ge hp)]
  have htsum_eq : (∑' p : ℕ × ℕ, if idx p - k = 0 then A p else 0) = ∑' i : ℕ, A (emb i) := by
    have hsupp : Function.support (fun p : ℕ × ℕ ↦ if idx p - k = 0 then A p else 0) ⊆
        Set.range emb := fun p hp ↦ by
      by_cases h1 : idx p = k
      · exact hrange p h1
      · exfalso; apply hp; by_cases h2 : k ≤ idx p
        · have hne : idx p - k ≠ 0 := by omega
          simp [hne]
        · simp [hvan p (Nat.lt_of_not_ge h2)]
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let e := Equiv.ofInjective emb hemb; rw [← e.tsum_eq]
    exact tsum_congr fun i ↦ by have he : (e i).1 = emb i := rfl; simp [he, hidx i]
  rw [← htsum_eq]; exact (tendsto_tsum_of_power_bound hρ_pos hdom).congr' heq_ev.symm

/-- General one-step Schur complement limit: if `K` has convergent double power series `C` on
`ball (0 : ℂ) r` with `C i j = 0` for `i < k ∨ j < k` and `C k k ≠ 0`, then `coeffSchurStep C k`
is summable on `ball (0 : ℂ) r` and equals the `t → 0⁺` limit of `schurKernel K (t : ℂ)`. -/
theorem hasSum_and_tendsto_schurKernel_of_vanishing_lt {r : ℝ} (hr : 0 < r) {K : ℂ → ℂ → ℂ}
    {C : ℕ → ℕ → ℂ} {k : ℕ} (hvan : ∀ i j, i < k ∨ j < k → C i j = 0) (hk : C k k ≠ 0)
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    Summable (fun p : ℕ × ℕ ↦ coeffSchurStep C k p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) ∧
      Tendsto (fun t : ℝ ↦ schurKernel K (t : ℂ) z w) (𝓝[>] (0 : ℝ))
        (𝓝 (∑' p : ℕ × ℕ, coeffSchurStep C k p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2))) := by
  obtain ⟨hsumR, hR_lim'⟩ := tendsto_slice_div_pow hr (G := fun u ↦ K z (starRingEnd ℂ u))
    (A := fun p ↦ C p.1 p.2 * z ^ p.1) (idx := Prod.snd) (emb := fun i ↦ (i, k))
    (fun a b h ↦ (Prod.mk.inj h).1) (fun p hb ↦ ⟨p.1, Prod.ext rfl hb.symm⟩)
    (fun p hp ↦ by simp [hvan p.1 p.2 (Or.inr hp)]) (fun _ ↦ rfl) fun u hu ↦ by
      have hu' : starRingEnd ℂ u ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff] using hu
      exact (hsum z hz _ hu').congr_fun fun p ↦ by simp [map_pow]
  have hR_lim : Tendsto (fun t : ℝ ↦ K z (t : ℂ) / (t : ℂ) ^ k) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : ℕ, C i k * z ^ i)) := by simpa [Complex.conj_ofReal] using hR_lim'
  obtain ⟨hsumL, hL_lim⟩ := tendsto_slice_div_pow hr (G := fun u ↦ K u w)
    (A := fun p ↦ C p.1 p.2 * starRingEnd ℂ (w ^ p.2)) (idx := Prod.fst) (emb := fun j ↦ (k, j))
    (fun a b h ↦ (Prod.mk.inj h).2) (fun p ha ↦ ⟨p.2, Prod.ext ha.symm rfl⟩)
    (fun p hp ↦ by simp [hvan p.1 p.2 (Or.inl hp)]) (fun _ ↦ rfl)
    fun u hu ↦ (hsum u hu w hw).congr_fun fun p ↦ by ring
  have hD_lim := tendsto_diag_div_pow_of_vanishing_lt hr hvan hsum
  have hprod_summ : Summable fun p : ℕ × ℕ ↦
      (C p.1 k * z ^ p.1) * (C k p.2 * starRingEnd ℂ (w ^ p.2)) :=
    Summable.of_norm ((hsumR.norm.mul_of_nonneg hsumL.norm
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm)
  have hdiv : HasSum (fun p : ℕ × ℕ ↦
      (C p.1 k * C k p.2 / C k k) * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
      ((∑' i : ℕ, C i k * z ^ i) * (∑' j : ℕ, C k j * starRingEnd ℂ (w ^ j)) / C k k) :=
    ((hsumR.hasSum.mul hsumL.hasSum hprod_summ).div_const (C k k)).congr_fun fun p ↦ by ring
  have hdiff : HasSum (fun p : ℕ × ℕ ↦ coeffSchurStep C k p.1 p.2 * z ^ p.1 *
      starRingEnd ℂ (w ^ p.2))
      (K z w - (∑' i : ℕ, C i k * z ^ i) * (∑' j : ℕ, C k j * starRingEnd ℂ (w ^ j)) / C k k) :=
    ((hsum z hz w hw).sub hdiv).congr_fun fun p ↦ by simp only [coeffSchurStep_def]; ring
  refine ⟨hdiff.summable, ?_⟩; rw [hdiff.tsum_eq]
  have heq_ev : (fun t : ℝ ↦ schurKernel K (t : ℂ) z w) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ K z w - (K z (t : ℂ) / (t : ℂ) ^ k) * (K (t : ℂ) w / (t : ℂ) ^ k) /
        (K (t : ℂ) (t : ℂ) / (t : ℂ) ^ (2 * k)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    simp only [schurKernel_apply]
    rw [div_mul_div_comm, ← pow_add, ← two_mul,
      div_div_div_cancel_right₀ (pow_ne_zero (2 * k) htne)]
  exact (tendsto_const_nhds.sub ((hR_lim.mul hL_lim).div hD_lim hk)).congr' heq_ev.symm

private lemma iterCoeffSchur_trunc_step {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ) :
    let C : ℕ → ℕ → ℂ := fun i j ↦ if n ≤ i ∧ n ≤ j then iterCoeffSchur ℓc n i j else 0
    (∀ i j, i < n ∨ j < n → C i j = 0) ∧ C n n ≠ 0 ∧
      (∀ u ∈ ball (0 : ℂ) r, ∀ v ∈ ball (0 : ℂ) r,
        HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * u ^ p.1 * starRingEnd ℂ (v ^ p.2))
          (iterCoeffKernel ℓc n u v)) ∧
      (∀ z w : ℂ, (∑' p : ℕ × ℕ, coeffSchurStep C n p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) =
        iterCoeffKernel ℓc (n + 1) z w) := by
  intro C
  have hvan (i j : ℕ) (hij : i < n ∨ j < n) : C i j = 0 := by
    have : ¬ (n ≤ i ∧ n ≤ j) := by omega
    simp [C, this]
  have hCnn : C n n ≠ 0 := by simp [C, (hℓ.iterCoeffSchur_pivot_pos n).2.2]
  refine ⟨hvan, hCnn, fun u hu v hv ↦ (hasSum_iterCoeffKernel hℓ n hu hv).congr_fun fun p ↦ by
    dsimp only [C]; split_ifs <;> simp, fun z w ↦ ?_⟩
  rw [iterCoeffKernel_def]; refine tsum_congr fun ⟨i, j⟩ ↦ ?_
  by_cases h1 : n + 1 ≤ i ∧ n + 1 ≤ j
  · have h0 : n ≤ i ∧ n ≤ j := ⟨by omega, by omega⟩
    simp [coeffSchurStep_def, C, h1, h0, iterCoeffSchur_succ]
  · have hlt : i < n + 1 ∨ j < n + 1 := by omega
    simp only [h1, ↓reduceIte, coeffSchurStep_eq_zero_of_lt hvan hCnn hlt, zero_mul]

/-- For a regular holomorphic kernel `ℓ` on `ball (0 : ℂ) r` and every `n : ℕ`, the one-point Schur
complement of `iterCoeffKernel ℓc n` at `t > 0` converges pointwise to `iterCoeffKernel ℓc (n + 1)`
as `t → 0⁺`. -/
theorem tendsto_schurKernel_iterCoeffKernel {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    Tendsto (fun t : ℝ ↦ schurKernel (iterCoeffKernel ℓc n) (t : ℂ) z w)
      (𝓝[>] (0 : ℝ)) (𝓝 (iterCoeffKernel ℓc (n + 1) z w)) := by
  obtain ⟨hvan, hCnn, hsum_C, htsum⟩ := iterCoeffSchur_trunc_step hℓ n
  exact htsum z w ▸
    (hasSum_and_tendsto_schurKernel_of_vanishing_lt hℓ.radius_pos hvan hCnn hsum_C hz hw).2

/-- Predicate asserting that `F : (Fin n → ℝ) → ℂ` converges to `L : ℂ` under the `n`-fold iterated
right-hand limit `lim_{u_{n-1} → 0⁺} ⋯ lim_{u_0 → 0⁺} F u = L`. -/
def IteratedLimitRight : ∀ (n : ℕ), ((Fin n → ℝ) → ℂ) → ℂ → Prop
  | 0, F, L => F Fin.elim0 = L
  | n + 1, F, L => ∃ G : ℝ → ℂ,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), IteratedLimitRight n (fun v ↦ F (Fin.snoc v t)) (G t)) ∧
      Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 L)

@[simp] theorem iteratedLimitRight_zero (F : (Fin 0 → ℝ) → ℂ) (L : ℂ) :
    IteratedLimitRight 0 F L ↔ F Fin.elim0 = L := by rfl
theorem iteratedLimitRight_succ (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℂ) (L : ℂ) :
    IteratedLimitRight (n + 1) F L ↔ ∃ G : ℝ → ℂ,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), IteratedLimitRight n (fun v ↦ F (Fin.snoc v t)) (G t)) ∧
      Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 L) := by rfl

private lemma iteratedLimitRight_binop {n : ℕ} (op : ℂ → ℂ → ℂ)
    (hop : ∀ {G₁ G₂ : ℝ → ℂ} {L₁ L₂ : ℂ}, Tendsto G₁ (𝓝[>] 0) (𝓝 L₁) →
      Tendsto G₂ (𝓝[>] 0) (𝓝 L₂) → Tendsto (fun t ↦ op (G₁ t) (G₂ t)) (𝓝[>] 0) (𝓝 (op L₁ L₂)))
    {F₁ F₂ : (Fin n → ℝ) → ℂ} {L₁ L₂ : ℂ}
    (h₁ : IteratedLimitRight n F₁ L₁) (h₂ : IteratedLimitRight n F₂ L₂) :
    IteratedLimitRight n (fun u ↦ op (F₁ u) (F₂ u)) (op L₁ L₂) := by
  induction n generalizing L₁ L₂ with
  | zero => exact congrArg₂ op h₁ h₂
  | succ _ ih =>
    rcases h₁ with ⟨G₁, hG₁, hlim₁⟩; rcases h₂ with ⟨G₂, hG₂, hlim₂⟩
    refine ⟨fun t ↦ op (G₁ t) (G₂ t), ?_, hop hlim₁ hlim₂⟩
    filter_upwards [hG₁, hG₂] with _ ht₁ ht₂; exact ih ht₁ ht₂

/-- Division of `IteratedLimitRight` families with nonzero denominator limit. -/
theorem iteratedLimitRight_div {n : ℕ} {F₁ F₂ : (Fin n → ℝ) → ℂ} {L₁ L₂ : ℂ}
    (h₁ : IteratedLimitRight n F₁ L₁) (h₂ : IteratedLimitRight n F₂ L₂) (hL₂ : L₂ ≠ 0) :
    IteratedLimitRight n (fun u ↦ F₁ u / F₂ u) (L₁ / L₂) := by
  induction n generalizing L₁ L₂ with
  | zero => exact congrArg₂ (· / ·) h₁ h₂
  | succ _ ih =>
    rcases h₁ with ⟨G₁, hG₁, hlim₁⟩; rcases h₂ with ⟨G₂, hG₂, hlim₂⟩
    refine ⟨fun t ↦ G₁ t / G₂ t, ?_, hlim₁.div hlim₂ hL₂⟩
    filter_upwards [hG₁, hG₂, hlim₂.eventually (isOpen_ne.mem_nhds hL₂)] with _ ht₁ ht₂ hne
    exact ih ht₁ ht₂ hne

/-- Extend a tuple `u : Fin n → ℝ` to a sequence `ℕ → ℂ` (padded with `0` beyond `n`). -/
def finRealToSeq {n : ℕ} (u : Fin n → ℝ) (m : ℕ) : ℂ := if h : m < n then (u ⟨m, h⟩ : ℂ) else 0
theorem finRealToSeq_def {n : ℕ} (u : Fin n → ℝ) (m : ℕ) :
    finRealToSeq u m = if h : m < n then (u ⟨m, h⟩ : ℂ) else 0 := by rfl
/-- `iterSchurKernel ℓ u n` depends only on the first `n` entries of `u`. -/
theorem iterSchurKernel_congr_seq {ℓ : ℂ → ℂ → ℂ} {u v : ℕ → ℂ} {n : ℕ}
    (h : ∀ m < n, u m = v m) : iterSchurKernel ℓ u n = iterSchurKernel ℓ v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext z w; simp [iterSchurKernel_succ, ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm),
      h n (Nat.lt_succ_self n)]
/-- One-step upgrade of an `m`-fold iterated right-hand Schur-complement limit along a pivot `k`. -/
theorem iteratedLimitRight_succ_of_vanishing_lt {r : ℝ} (hr : 0 < r) {ℓ K : ℂ → ℂ → ℂ}
    {C : ℕ → ℕ → ℂ} {m k : ℕ} (hvan : ∀ i j, i < k ∨ j < k → C i j = 0) (hk : C k k ≠ 0)
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w))
    (hil : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      IteratedLimitRight m (fun u : Fin m → ℝ ↦ iterSchurKernel ℓ (finRealToSeq u) m z w) (K z w))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    IteratedLimitRight (m + 1)
      (fun u : Fin (m + 1) → ℝ ↦ iterSchurKernel ℓ (finRealToSeq u) (m + 1) z w)
      (∑' p : ℕ × ℕ, coeffSchurStep C k p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) := by
  have hD := tendsto_diag_div_pow_of_vanishing_lt hr hvan hsum
  have hdiag_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), K (t : ℂ) (t : ℂ) ≠ 0 := by
    filter_upwards [hD.eventually (isOpen_ne.mem_nhds hk)] with t ht h0; rw [h0, zero_div] at ht
    exact ht rfl
  refine ⟨fun t : ℝ ↦ schurKernel K (t : ℂ) z w, ?_,
    (hasSum_and_tendsto_schurKernel_of_vanishing_lt hr hvan hk hsum hz hw).2⟩
  filter_upwards [Ioo_mem_nhdsGT hr, hdiag_ev] with t ht hdiag_ne
  have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hcongr (v : Fin m → ℝ) (a b : ℂ) : iterSchurKernel ℓ (finRealToSeq (Fin.snoc v t)) m a b =
      iterSchurKernel ℓ (finRealToSeq v) m a b :=
    congrFun₂ (iterSchurKernel_congr_seq fun q hq ↦ by
      simp only [finRealToSeq, hq, Nat.lt_succ_of_lt hq, ↓reduceDIte]
      have hidx : (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) = (⟨q, hq⟩ : Fin m).castSucc := rfl
      rw [hidx, Fin.snoc_castSucc]) a b
  have hfun : (fun v : Fin m → ℝ ↦ iterSchurKernel ℓ (finRealToSeq (Fin.snoc v t)) (m + 1) z w) =
      fun v ↦ iterSchurKernel ℓ (finRealToSeq v) m z w -
        iterSchurKernel ℓ (finRealToSeq v) m z (t : ℂ) *
          iterSchurKernel ℓ (finRealToSeq v) m (t : ℂ) w /
          iterSchurKernel ℓ (finRealToSeq v) m (t : ℂ) (t : ℂ) := by
    funext v; have hlast : finRealToSeq (Fin.snoc v t) m = (t : ℂ) := by
      simp only [finRealToSeq, Nat.lt_succ_self, ↓reduceDIte]
      have hidx : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hidx, Fin.snoc_last]
    simp only [iterSchurKernel_succ, schurKernel_apply, hlast, hcongr v]
  rw [hfun, schurKernel_apply]
  exact iteratedLimitRight_binop (· - ·) (fun h1 h2 ↦ h1.sub h2) (hil z hz w hw)
    (iteratedLimitRight_div
      (iteratedLimitRight_binop (· * ·) (fun h1 h2 ↦ h1.mul h2)
        (hil z hz (t : ℂ) ht_mem) (hil (t : ℂ) ht_mem w hw))
      (hil (t : ℂ) ht_mem (t : ℂ) ht_mem) hdiag_ne)

/-- For a regular holomorphic kernel `ℓ` on `ball (0 : ℂ) r`, `iterSchurKernel ℓ (finRealToSeq u) n`
converges pointwise to `iterCoeffKernel ℓc n` under the `n`-fold iterated right-hand limit. -/
theorem tendsto_iterSchurKernel_iterCoeffKernel {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ) :
    ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      IteratedLimitRight n (fun u : Fin n → ℝ ↦ iterSchurKernel ℓ (finRealToSeq u) n z w)
        (iterCoeffKernel ℓc n z w) := by
  induction n with
  | zero => intro z hz w hw; exact (iterCoeffKernel_zero_eq hℓ hz hw).symm
  | succ n ih =>
    intro z hz w hw; obtain ⟨hvan, hCnn, hsum_C, htsum⟩ := iterCoeffSchur_trunc_step hℓ n
    exact htsum z w ▸
      iteratedLimitRight_succ_of_vanishing_lt hℓ.radius_pos hvan hCnn hsum_C ih hz hw

end Papers.arxiv_2405_16319
