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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2405_16319.Caratheodory.Fourier

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Weighted Feature-Map Realization and Adjoint Block Action for Diagonal Holomorphic Kernels

Weighted `ℓ²(ℕ^g)` feature-map realization of diagonal holomorphic kernels, isometric Kolmogorov
embedding, finite-block adjoint action of Carathéodory block matrices, and construction of
contractive matrix-valued multipliers from uniformly contractive Carathéodory block matrices for
McCullough and Tsikalas, *"The complete Pick property for pairs of kernels and Shimorin's
factorization"* (`arXiv:2405.16319v3`).

## Main declarations
* `memℓp_diagFeatureSeq`, `diagFeatureVec`, `diagFeatureVec_apply`,
  `inner_diagFeatureVec_eq_diagSeriesKernel`, `norm_sq_diagFeatureVec`,
  `IsDiagHolomorphicKernelOn.inner_diagFeatureVec`, `diagFeatureIsometry`,
  `diagFeatureIsometry_kolmogorovFeature`.
* `mulVec_caratheodoryBlockMatrix_single`, `summable_matrix_of_contractive_caratheodory`,
  `summable_phi_of_contractive_caratheodory`, `summable_conjTranspose_powerSeries_entry`,
  `conjTranspose_powerSeries_entry`,
  `posSemidef_matrixMultiplierDefect_of_contractive_caratheodory`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Eq. (2.3) (anotherlab): `diagFeatureVec`, `inner_diagFeatureVec_eq_diagSeriesKernel`,
  `IsDiagHolomorphicKernelOn.inner_diagFeatureVec`, `diagFeatureIsometry`.
* Eq. (2.7) (adjexp): `mulVec_caratheodoryBlockMatrix_single`.
* Eq. (2.9) (Phidef), Eq. (2.8) (formalPhidef): `summable_matrix_of_contractive_caratheodory`,
  `summable_phi_of_contractive_caratheodory`,
  `posSemidef_matrixMultiplierDefect_of_contractive_caratheodory`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

section WeightedFeatureMap
variable {g : ℕ}

private lemma summable_coeff_mul_norm_pow_two {c : (Fin g → ℕ) → ℝ} {z : Fin g → ℂ}
    (hz : z ∈ Complex.diagConvDomain c) :
    Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j) :=
  (Complex.reCLM.summable (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hz hz)).congr
    fun a ↦ by
      change ((c a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (z j)) ^ a j).re = _
      have hp : (∏ j : Fin g, (z j * starRingEnd ℂ (z j)) ^ a j) =
          ((∏ j : Fin g, ‖z j‖ ^ (2 * a j) : ℝ) : ℂ) := by
        push_cast; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
      rw [hp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a nonnegative multi-sequence `c : (Fin g → ℕ) → ℝ` and `z ∈ Complex.diagConvDomain c`, the
weighted conjugate monomial family `a ↦ √(c a) * ∏ j, conj (z j) ^ a j` belongs to `ℓ²(ℕ^g)`. -/
theorem memℓp_diagFeatureSeq {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a) {z : Fin g → ℂ}
    (hz : z ∈ Complex.diagConvDomain c) :
    Memℓp (fun a : Fin g → ℕ ↦
      ((Real.sqrt (c a) : ℝ) : ℂ) * ∏ j : Fin g, star (z j) ^ a j) 2 := by
  refine memℓp_gen ((summable_coeff_mul_norm_pow_two hz).congr fun a ↦ ?_)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_prod, mul_pow, Real.sq_sqrt (hc a)]
  congr 1; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_pow, norm_star, ← pow_mul, mul_comm]

/-- The weighted `ℓ²(ℕ^g)` feature vector `E_z = (√(c a) * ∏ j, conj (z j) ^ a j)_{a ∈ ℕ^g}`
associated with a nonnegative sequence `c` and a point `z ∈ Complex.diagConvDomain c`. -/
def diagFeatureVec (c : (Fin g → ℕ) → ℝ) (hc : ∀ a, 0 ≤ c a) (z : Fin g → ℂ)
    (hz : z ∈ Complex.diagConvDomain c) : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 :=
  ⟨fun a ↦ ((Real.sqrt (c a) : ℝ) : ℂ) * ∏ j : Fin g, star (z j) ^ a j,
    memℓp_diagFeatureSeq hc hz⟩

/-- Coordinate evaluation of `diagFeatureVec`. -/
@[simp]
theorem diagFeatureVec_apply (c : (Fin g → ℕ) → ℝ) (hc : ∀ a, 0 ≤ c a) (z : Fin g → ℂ)
    (hz : z ∈ Complex.diagConvDomain c) (a : Fin g → ℕ) :
    diagFeatureVec c hc z hz a =
      ((Real.sqrt (c a) : ℝ) : ℂ) * ∏ j : Fin g, star (z j) ^ a j := by rfl

/-- The `ℓ²(ℕ^g)` inner product of `diagFeatureVec c hc z hz` and `diagFeatureVec c hc w hw`
recovers `Complex.diagSeriesKernel c z w`. -/
theorem inner_diagFeatureVec_eq_diagSeriesKernel {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    {z w : Fin g → ℂ} (hz : z ∈ Complex.diagConvDomain c) (hw : w ∈ Complex.diagConvDomain c) :
    ⟪diagFeatureVec c hc z hz, diagFeatureVec c hc w hw⟫_ℂ =
      Complex.diagSeriesKernel c z w := by
  rw [lp.inner_eq_tsum, Complex.diagSeriesKernel_def]
  refine tsum_congr fun a ↦ ?_
  simp only [diagFeatureVec_apply, RCLike.inner_apply, Complex.star_def, map_mul, map_prod,
    map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
  have hsq : ((Real.sqrt (c a) : ℝ) : ℂ) * ((Real.sqrt (c a) : ℝ) : ℂ) = (c a : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc a)]
  have hpr : (∏ j : Fin g, z j ^ a j) * (∏ j : Fin g, (starRingEnd ℂ) (w j) ^ a j) =
      ∏ j : Fin g, (z j * (starRingEnd ℂ) (w j)) ^ a j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
  calc (((Real.sqrt (c a) : ℝ) : ℂ) * ∏ j, (starRingEnd ℂ) (w j) ^ a j) *
        (((Real.sqrt (c a) : ℝ) : ℂ) * ∏ j, z j ^ a j)
      = (((Real.sqrt (c a) : ℝ) : ℂ) * ((Real.sqrt (c a) : ℝ) : ℂ)) *
          ((∏ j, z j ^ a j) * (∏ j, (starRingEnd ℂ) (w j) ^ a j)) := by ring
    _ = (c a : ℂ) * ∏ j, (z j * (starRingEnd ℂ) (w j)) ^ a j := by rw [hsq, hpr]

/-- Squared `ℓ²` norm of `diagFeatureVec c hc z hz` as the diagonal value of
`Complex.diagSeriesKernel c`. -/
theorem norm_sq_diagFeatureVec {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a) {z : Fin g → ℂ}
    (hz : z ∈ Complex.diagConvDomain c) :
    ‖diagFeatureVec c hc z hz‖ ^ 2 = (Complex.diagSeriesKernel c z z).re := by
  rw [← RCLike.re_eq_complex_re, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_diagFeatureVec_eq_diagSeriesKernel hc hz hz, RCLike.re_eq_complex_re]

/-- For a diagonal holomorphic kernel `k` on `Ω` with coefficients `kc`, inner products of
`diagFeatureVec` reproduce `k z w` for all `z, w ∈ Ω`. -/
theorem IsDiagHolomorphicKernelOn.inner_diagFeatureVec {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) {z w : Fin g → ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ⟪diagFeatureVec kc (fun a ↦ (hk.coeff_pos a).le) z (hk.subset_diagConvDomain hz),
      diagFeatureVec kc (fun a ↦ (hk.coeff_pos a).le) w (hk.subset_diagConvDomain hw)⟫_ℂ =
        k z w := by
  rw [inner_diagFeatureVec_eq_diagSeriesKernel, ← hk.eq_diagSeriesKernel hz hw]

/-- Canonical linear isometry from the Kolmogorov reproducing-kernel Hilbert space of a diagonal
holomorphic kernel `k` on `Ω` into `ℓ²(ℕ^g)`, sending each kernel feature vector at `z ∈ Ω` to
`diagFeatureVec kc _ z.1 _`. -/
def diagFeatureIsometry {Ω : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {kc : (Fin g → ℕ) → ℝ} (hk : IsDiagHolomorphicKernelOn Ω k kc) :
    hk.posSemidef.KolmogorovSpace →ₗᵢ[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2 :=
  hk.posSemidef.kolmogorovIsometry
    (fun z : Ω ↦ diagFeatureVec kc (fun a ↦ (hk.coeff_pos a).le) z.1
      (hk.subset_diagConvDomain z.2))
    (fun z w ↦ hk.inner_diagFeatureVec z.2 w.2)

/-- `diagFeatureIsometry` maps the canonical Kolmogorov feature vector at `z : Ω` to
`diagFeatureVec`. -/
@[simp]
theorem diagFeatureIsometry_kolmogorovFeature {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (z : Ω) :
    diagFeatureIsometry hk (hk.posSemidef.kolmogorovFeature z) =
      diagFeatureVec kc (fun a ↦ (hk.coeff_pos a).le) z.1 (hk.subset_diagConvDomain z.2) :=
  hk.posSemidef.kolmogorovIsometry_apply _ _ z

end WeightedFeatureMap

section AdjointBlockAction
variable {g : ℕ}

/-- Action of `caratheodoryBlockMatrix kc ℓc c` on a vector concentrated on a single multi-index
block `b ∈ F`: the `(a, i)`-entry equals `√(kc a / ℓc b) * ((c (b - a)).mulVec h) i` when `a ≤ b`
and `0` otherwise. -/
theorem mulVec_caratheodoryBlockMatrix_single (kc ℓc : (Fin g → ℕ) → ℝ)
    {J : ℕ} {F : Finset (Fin g → ℕ)} [DecidableEq (Fin g → ℕ)]
    (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) (b : F) (h : Fin J → ℂ) (a : F) (i : Fin J) :
    ((caratheodoryBlockMatrix kc ℓc (F := F) c).mulVec
        (fun q : F × Fin J ↦ if q.1 = b then h q.2 else 0)) (a, i) =
      if a.1 ≤ b.1 then ((Real.sqrt (kc a.1 / ℓc b.1) : ℝ) : ℂ) * ((c (b.1 - a.1)).mulVec h) i
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, caratheodoryBlockMatrix_apply]
    split_ifs with hab
    · simp only [Finset.mul_sum, mul_assoc]
    · simp
  · intro b' _ hb'; simp [hb']
  · intro hnb; exact (hnb (Finset.mem_univ b)).elim

/-- Uniform contractivity of `caratheodoryBlockMatrix kc ℓc cExt` over all finite subsets `G`
implies square-summability of `‖cExt a i j‖ ^ 2 / ℓc a` for every matrix entry `(i, j)`. -/
theorem summable_matrix_of_contractive_caratheodory {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a) {J : ℕ}
    {cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ}
    (hG : ∀ G : Finset (Fin g → ℕ),
      ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ∀ i j : Fin J, Summable fun a : Fin g → ℕ ↦ ‖cExt a i j‖ ^ 2 / ℓc a := by
  intro i j; classical
  refine summable_of_sum_le (c := 1 / kc 0)
    (fun a ↦ div_nonneg (sq_nonneg _) (hℓ_pos a).le) fun S ↦ ?_
  let G : Finset (Fin g → ℕ) := insert 0 S
  have hnorm_adj :
      ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.toEuclideanLin.toContinuousLinearMap‖ ≤
        1 := by
    have hadj :
        (caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.toEuclideanLin.toContinuousLinearMap =
          (caratheodoryBlockMatrix kc ℓc (F := G)
            cExt).toEuclideanLin.toContinuousLinearMap.adjoint := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
      change ⟪(caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.toEuclideanLin u, v⟫_ℂ =
        ⟪(caratheodoryBlockMatrix kc ℓc (F := G)
          cExt).toEuclideanLin.toContinuousLinearMap.adjoint u, v⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪(caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.toEuclideanLin u, v⟫_ℂ =
        ⟪u, (caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin v⟫_ℂ
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hadj, ContinuousLinearMap.adjoint.norm_map]; exact hG G
  let v : EuclideanSpace ℂ (G × Fin J) :=
    WithLp.toLp 2 (Pi.single (⟨0, Finset.mem_insert_self 0 S⟩, i) (1 : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single (⟨0, Finset.mem_insert_self 0 S⟩, i)]
    · simp [v]
    · intro p _ hp; simp [v, hp]
    · simp
  have hle1 : ∑ p : G × Fin J,
      ‖((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp) p‖ ^ 2 ≤ 1 := by
    have h1 := ContinuousLinearMap.le_of_opNorm_le _ hnorm_adj v
    rw [hv_norm, mul_one] at h1
    have h2 :
        ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.toEuclideanLin.toContinuousLinearMap v‖ ^ 2
          ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (one_pow 2)
    rwa [EuclideanSpace.norm_sq_eq] at h2
  have hrow : ∑ a ∈ S, kc 0 * (‖cExt a i j‖ ^ 2 / ℓc a) ≤ 1 := by
    have hinj : Function.Injective (fun a : S ↦ (⟨a.1, Finset.mem_insert_of_mem a.2⟩, j) :
        S → G × Fin J) := fun a b h ↦ Subtype.ext (congrArg (fun p : G × Fin J ↦ p.1.1) h)
    have hterm (a : Fin g → ℕ) (ha : a ∈ S) : kc 0 * (‖cExt a i j‖ ^ 2 / ℓc a) =
        ‖((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp)
          (⟨a, Finset.mem_insert_of_mem ha⟩, j)‖ ^ 2 := by
      have hentry : ((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp)
          (⟨a, Finset.mem_insert_of_mem ha⟩, j) =
          star (((Real.sqrt (kc 0 / ℓc a) : ℝ) : ℂ) * cExt a i j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, v, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          caratheodoryBlockMatrix_apply]
        have h0a : (0 : Fin g → ℕ) ≤ a := fun _ ↦ Nat.zero_le _
        have ha0 : a - 0 = a := funext fun _ ↦ Nat.sub_zero _
        rw [ite_eq_left_iff.mpr fun h ↦ (h h0a).elim, ha0]
      rw [hentry, norm_star, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg (hk_pos 0).le (hℓ_pos a).le)]; ring
    calc ∑ a ∈ S, kc 0 * (‖cExt a i j‖ ^ 2 / ℓc a)
        = ∑ a : S, kc 0 * (‖cExt a.1 i j‖ ^ 2 / ℓc a.1) := (Finset.sum_coe_sort S _).symm
      _ = ∑ a : S, ‖((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp)
            (⟨a.1, Finset.mem_insert_of_mem a.2⟩, j)‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ hterm a.1 a.2
      _ = ∑ p ∈ (Finset.univ : Finset S).image
            (fun a : S ↦ (⟨a.1, Finset.mem_insert_of_mem a.2⟩, j)),
            ‖((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp) p‖ ^ 2 :=
          (Finset.sum_image (f := fun p : G × Fin J ↦
            ‖((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp) p‖ ^ 2)
            fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ ∑ p : G × Fin J, ‖((caratheodoryBlockMatrix kc ℓc (F := G) cExt)ᴴ.mulVec v.ofLp) p‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ 1 := hle1
  rw [← Finset.mul_sum] at hrow
  exact (le_div_iff₀' (hk_pos 0)).mpr hrow

/-- Uniform contractivity of `caratheodoryBlockMatrix kc ℓc cExt` over all finite subsets `G`
implies absolute convergence of the matrix power series `∑' a, z^a • (cExt a)ᴴ` at every point
`z ∈ Ω` whenever `Ω ⊆ Complex.diagConvDomain ℓc`. -/
theorem summable_phi_of_contractive_caratheodory {Ω : Set (Fin g → ℂ)}
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hΩℓ : Ω ⊆ Complex.diagConvDomain ℓc) {J : ℕ}
    {cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ}
    (hG : ∀ G : Finset (Fin g → ℕ),
      ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    {z : Fin g → ℂ} (hz : z ∈ Ω) :
    Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ := by
  have hℓsum := summable_coeff_mul_norm_pow_two (hΩℓ hz)
  have hentry (i j : Fin J) :
      Summable fun a : Fin g → ℕ ↦ ((∏ r : Fin g, z r ^ a r) • (cExt a)ᴴ) i j := by
    have hc_sum := summable_matrix_of_contractive_caratheodory hk_pos hℓ_pos hG j i
    have h_entry_sum :
        Summable fun a : Fin g → ℕ ↦ (∏ r : Fin g, z r ^ a r) * star (cExt a j i) := by
      refine Summable.of_norm_bounded (hℓsum.add hc_sum) fun a ↦ ?_
      change ‖(∏ r : Fin g, z r ^ a r) * star (cExt a j i)‖ ≤
        ℓc a * ∏ r : Fin g, ‖z r‖ ^ (2 * a r) + ‖cExt a j i‖ ^ 2 / ℓc a
      rw [norm_mul, norm_prod, norm_star]
      have hprod_sq : (∏ r : Fin g, ‖z r ^ a r‖) ^ 2 = ∏ r : Fin g, ‖z r‖ ^ (2 * a r) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [norm_pow, ← pow_mul, mul_comm]
      have h2ab : 2 * ((Real.sqrt (ℓc a) * ∏ r : Fin g, ‖z r ^ a r‖) *
          (‖cExt a j i‖ / Real.sqrt (ℓc a))) ≤ (Real.sqrt (ℓc a) * ∏ r : Fin g, ‖z r ^ a r‖) ^ 2 +
            (‖cExt a j i‖ / Real.sqrt (ℓc a)) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (ℓc a) * ∏ r : Fin g, ‖z r ^ a r‖ -
          ‖cExt a j i‖ / Real.sqrt (ℓc a))]
      have hsq1 : (Real.sqrt (ℓc a) * ∏ r : Fin g, ‖z r ^ a r‖) ^ 2 =
          ℓc a * ∏ r : Fin g, ‖z r‖ ^ (2 * a r) := by
        rw [mul_pow, Real.sq_sqrt (hℓ_pos a).le, hprod_sq]
      have hsq2 : (‖cExt a j i‖ / Real.sqrt (ℓc a)) ^ 2 = ‖cExt a j i‖ ^ 2 / ℓc a := by
        rw [div_pow, Real.sq_sqrt (hℓ_pos a).le]
      have hcancel : (Real.sqrt (ℓc a) * ∏ r : Fin g, ‖z r ^ a r‖) *
          (‖cExt a j i‖ / Real.sqrt (ℓc a)) = (∏ r : Fin g, ‖z r ^ a r‖) * ‖cExt a j i‖ := by
        have hne : Real.sqrt (ℓc a) ≠ 0 := (Real.sqrt_pos.mpr (hℓ_pos a)).ne'
        field_simp [hne]
      have hnn : 0 ≤ (∏ r : Fin g, ‖z r ^ a r‖) * ‖cExt a j i‖ :=
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
      linarith
    exact h_entry_sum.congr fun a ↦ by simp [Matrix.conjTranspose_apply]
  change Summable fun a : Fin g → ℕ ↦
    (fun i j : Fin J ↦ ((∏ r : Fin g, z r ^ a r) • (cExt a)ᴴ) i j)
  rw [Pi.summable]; intro i; rw [Pi.summable]; exact hentry i

private lemma matrix_tsum_apply {ι : Type*} {J : ℕ} (f : ι → Matrix (Fin J) (Fin J) ℂ)
    (hf : Summable f) (i j : Fin J) : (∑' a : ι, f a) i j = ∑' a : ι, f a i j := by
  let L₁ : Matrix (Fin J) (Fin J) ℂ →L[ℂ] (Fin J → ℂ) := ContinuousLinearMap.proj (R := ℂ) i
  let L₂ : (Fin J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) j
  exact (L₂.comp L₁).map_tsum hf

private lemma box_tendsto_atTop :
    Tendsto (fun M ↦ Fintype.piFinset fun _ : Fin g ↦ Finset.range M) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun T ↦
    ⟨T.sup multiLen + 1, fun M hM b hb ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_range]; intro j
      have h1 : b j ≤ multiLen b := apply_le_multiLen b j
      have h2 : multiLen b ≤ T.sup multiLen := Finset.le_sup (f := multiLen) hb; omega⟩

/-- Entrywise summability of the conjugate-transpose power series `∑' u, conj(z)^u * cExt u i j`
whenever `∑' a, z^a • (cExt a)ᴴ` is summable. -/
theorem summable_conjTranspose_powerSeries_entry {J : ℕ}
    {cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ} {z : Fin g → ℂ}
    (hsum : Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ) (i j : Fin J) :
    Summable fun u : Fin g → ℕ ↦ (∏ r : Fin g, star (z r) ^ u r) * cExt u i j := by
  have hs1 : Summable fun u : Fin g → ℕ ↦ ((∏ r : Fin g, z r ^ u r) • (cExt u)ᴴ) j i :=
    Pi.summable.mp (Pi.summable.mp hsum j) i
  refine (Complex.conjCLE.toContinuousLinearMap.summable hs1).congr fun u ↦ ?_
  change starRingEnd ℂ (((∏ r : Fin g, z r ^ u r) • (cExt u)ᴴ) j i) = _
  simp [Matrix.conjTranspose_apply]

/-- Entrywise formula for `(∑' a, z^a • (cExt a)ᴴ)ᴴ` as `∑' u, conj(z)^u * cExt u i j`. -/
theorem conjTranspose_powerSeries_entry {J : ℕ}
    {cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ} {z : Fin g → ℂ}
    (hsum : Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ) (i j : Fin J) :
    ((∑' a : Fin g → ℕ, (∏ r : Fin g, z r ^ a r) • (cExt a)ᴴ)ᴴ) i j =
      ∑' u : Fin g → ℕ, (∏ r : Fin g, star (z r) ^ u r) * cExt u i j := by
  rw [Matrix.conjTranspose_apply, matrix_tsum_apply _ hsum j i, Complex.star_def]
  have hs1 : Summable fun u : Fin g → ℕ ↦ ((∏ r : Fin g, z r ^ u r) • (cExt u)ᴴ) j i :=
    Pi.summable.mp (Pi.summable.mp hsum j) i
  have hmap := Complex.conjCLE.toContinuousLinearMap.map_tsum hs1
  change (Complex.conjCLE.toContinuousLinearMap)
      (∑' u : Fin g → ℕ, ((∏ r : Fin g, z r ^ u r) • (cExt u)ᴴ) j i) = _
  rw [hmap]
  exact tsum_congr fun u ↦ by
    change starRingEnd ℂ (((∏ r : Fin g, z r ^ u r) • (cExt u)ᴴ) j i) = _
    simp [Matrix.conjTranspose_apply]

/-- If `caratheodoryBlockMatrix kc ℓc cExt` is a contraction on every finite subset `G`, then
`Φ(z) = ∑' a, z^a • (cExt a)ᴴ` has positive-semidefinite multiplier defect kernel from `k` to `ℓ`
on `Ω`. -/
theorem posSemidef_matrixMultiplierDefect_of_contractive_caratheodory
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    {J : ℕ} {cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ}
    (hG : ∀ G : Finset (Fin g → ℕ),
      ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z ↦ ∑' a : Fin g → ℕ, (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef := by
  classical
  set Φ : Ω → Matrix (Fin J) (Fin J) ℂ :=
    fun z ↦ ∑' a : Fin g → ℕ, (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ
  have hΦ_sum (z : Ω) : Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ :=
    summable_phi_of_contractive_caratheodory hk.coeff_pos hℓ.coeff_pos
      hℓ.subset_diagConvDomain hG z.2
  have hΦadj_sum (z : Ω) (i j : Fin J) := summable_conjTranspose_powerSeries_entry (hΦ_sum z) i j
  have hΦadj_entry (z : Ω) (i j : Fin J) := conjTranspose_powerSeries_entry (hΦ_sum z) i j
  have hherm : (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1) Φ).IsHermitian := by
    ext ⟨z, i⟩ ⟨w, j⟩
    have hks : star (k w.1 z.1) = k z.1 w.1 := hk.posSemidef.isHermitian.apply z w
    have hℓs : star (ℓ w.1 z.1) = ℓ z.1 w.1 := hℓ.posSemidef.isHermitian.apply z w
    have h1s : star ((1 : Matrix (Fin J) (Fin J) ℂ) j i) = (1 : Matrix (Fin J) (Fin J) ℂ) i j := by
      simp [Matrix.one_apply, eq_comm]
    have hΦs : star ((Φ w * (Φ z)ᴴ) j i) = (Φ z * (Φ w)ᴴ) i j := by
      have h := congrFun₂ (show (Φ w * (Φ z)ᴴ)ᴴ = Φ z * (Φ w)ᴴ by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) i j
      simpa [Matrix.conjTranspose_apply] using h
    simp only [Matrix.conjTranspose_apply, matrixMultiplierDefect_apply, star_sub, star_mul',
      hks, hℓs, h1s, hΦs]
  refine TauCeti.posSemidef_of_support_posSemidef _ hherm fun v₀ ↦ ?_
  let S : Finset (Ω × Fin J) := v₀.support
  let M_v : Matrix S S ℂ := Matrix.of fun p q ↦
    matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) Φ p.1 q.1
  have hMv_herm : M_v.IsHermitian := hherm.submatrix Subtype.val
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMv_herm fun cv ↦ RCLike.nonneg_iff.mpr ⟨?_,
    Complex.conj_eq_iff_im.mp (by
      change starRingEnd ℂ (star cv ⬝ᵥ M_v.mulVec cv) = star cv ⬝ᵥ M_v.mulVec cv
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
        starRingEnd_self_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hk' : starRingEnd ℂ (M_v k j) = M_v j k := by
        simpa [Complex.star_def] using hMv_herm.apply j k
      rw [hk']; ring)⟩
  let v : (Ω × Fin J) → ℂ := fun p ↦ if hp : p ∈ S then cv ⟨p, hp⟩ else 0
  have hquad_eq : (star cv ⬝ᵥ M_v.mulVec cv).re =
      (∑ p ∈ S, ∑ q ∈ S, star (v p) * matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1)
        (fun z w : Ω ↦ ℓ z.1 w.1) Φ p q * v q).re := by
    congr 1; simp only [dotProduct, Matrix.mulVec, M_v, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      simp [v, q.2, mul_assoc]
  change 0 ≤ (star cv ⬝ᵥ M_v.mulVec cv).re
  rw [hquad_eq]
  let box (M : ℕ) : Finset (Fin g → ℕ) := Fintype.piFinset fun _ : Fin g ↦ Finset.range M
  have hbox_shift (a : Fin g → ℕ) :
      Tendsto (fun M ↦ (box M).filter fun u ↦ a + u ∈ box M) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun T ↦ ⟨T.sup multiLen + multiLen a + 1, fun M hM u hu ↦ by
      simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have h1 : u j ≤ multiLen u := apply_le_multiLen u j
        have h2 : multiLen u ≤ T.sup multiLen := Finset.le_sup (f := multiLen) hu; omega
      · have h1 : u j ≤ multiLen u := apply_le_multiLen u j
        have h2 : a j ≤ multiLen a := apply_le_multiLen a j
        have h3 : multiLen u ≤ T.sup multiLen := Finset.le_sup (f := multiLen) hu
        change a j + u j < M; omega⟩
  let u_M (M : ℕ) : EuclideanSpace ℂ (box M × Fin J) := WithLp.toLp 2 fun bj ↦
    ∑ p ∈ S, if p.2 = bj.2 then
      v p * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) * ∏ r : Fin g, star (p.1.1 r) ^ bj.1.1 r else 0
  have hnorm_uM (M : ℕ) : ‖u_M M‖ ^ 2 =
      (∑ p ∈ S, ∑ q ∈ S, star (v p) * ((∑ b ∈ box M, (ℓc b : ℂ) *
        ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ b r) *
          (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2) * v q).re := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_eq : (∑ bj : box M × Fin J, star ((u_M M).ofLp bj) * (u_M M).ofLp bj) =
        ∑ p ∈ S, ∑ q ∈ S, star (v p) * ((∑ b ∈ box M, (ℓc b : ℂ) *
          ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ b r) *
            (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2) * v q := by
      trans ∑ p ∈ S, ∑ q ∈ S, ∑ bj : box M × Fin J,
          (if p.2 = bj.2 then star (v p) * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) *
            ∏ r : Fin g, p.1.1 r ^ bj.1.1 r else 0) *
          (if q.2 = bj.2 then v q * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) *
            ∏ r : Fin g, star (q.1.1 r) ^ bj.1.1 r else 0)
      · trans ∑ bj : box M × Fin J, ∑ p ∈ S, ∑ q ∈ S,
            star (if p.2 = bj.2 then v p * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) *
              ∏ r : Fin g, star (p.1.1 r) ^ bj.1.1 r else 0) *
            (if q.2 = bj.2 then v q * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) *
              ∏ r : Fin g, star (q.1.1 r) ^ bj.1.1 r else 0)
        · refine Finset.sum_congr rfl fun bj _ ↦ ?_
          change star (∑ p ∈ S, _) * (∑ q ∈ S, _) = _
          rw [star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun bj _ ↦ ?_
          by_cases hp : p.2 = bj.2 <;> by_cases hq : q.2 = bj.2 <;> simp [hp, hq]
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Fintype.sum_prod_type]
        by_cases hpq : p.2 = q.2
        · rw [hpq, Matrix.one_apply_eq, mul_one, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_coe_sort (box M)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single q.2]
          · simp only [↓reduceIte]
            have hsq : ((Real.sqrt (ℓc b.1) : ℝ) : ℂ) * ((Real.sqrt (ℓc b.1) : ℝ) : ℂ) =
                (ℓc b.1 : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hℓ.coeff_pos b.1).le]
            have hpr : (∏ r : Fin g, (p.1.1 r) ^ b.1 r) * (∏ r : Fin g, star (q.1.1 r) ^ b.1 r) =
                ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ b.1 r := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
            calc (star (v p) * ((Real.sqrt (ℓc b.1) : ℝ) : ℂ) * ∏ r, p.1.1 r ^ b.1 r) *
                  (v q * ((Real.sqrt (ℓc b.1) : ℝ) : ℂ) * ∏ r, star (q.1.1 r) ^ b.1 r)
                = star (v p) * ((((Real.sqrt (ℓc b.1) : ℝ) : ℂ) *
                    ((Real.sqrt (ℓc b.1) : ℝ) : ℂ)) * ((∏ r, p.1.1 r ^ b.1 r) *
                    (∏ r, star (q.1.1 r) ^ b.1 r))) * v q := by ring
              _ = _ := by rw [hsq, hpr]
          · intro j _ hjp; simp [Ne.symm hjp]
          · intro hnp; exact (hnp (Finset.mem_univ _)).elim
        · rw [Matrix.one_apply_ne hpq]
          simp only [mul_zero, zero_mul]
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with h1 h2
          · exact (hpq (h1.trans h2.symm)).elim
          all_goals simp
    rw [← hsum_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun bj _ ↦ ?_
    change ‖(u_M M).ofLp bj‖ ^ 2 = (star ((u_M M).ofLp bj) * (u_M M).ofLp bj).re
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hlim_uM : Tendsto (fun M ↦ ‖u_M M‖ ^ 2) atTop
      (𝓝 (∑ p ∈ S, ∑ q ∈ S, star (v p) *
        (ℓ p.1.1 q.1.1 * (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2) * v q).re) := by
    simp_rw [hnorm_uM]
    refine Complex.continuous_re.continuousAt.tendsto.comp <|
      tendsto_finsetSum S fun p _ ↦ tendsto_finsetSum S fun q _ ↦ ?_
    have hL := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
      (hℓ.subset_diagConvDomain p.1.2)
      (hℓ.subset_diagConvDomain q.1.2)).hasSum.comp (box_tendsto_atTop (g := g))
    rw [hℓ.eq_diagSeriesKernel p.1.2 q.1.2, Complex.diagSeriesKernel_def]
    exact (tendsto_const_nhds.mul (hL.mul tendsto_const_nhds)).mul tendsto_const_nhds
  have hbound_A (A : Finset (Fin g → ℕ)) :
      (∑ p ∈ S, ∑ q ∈ S, star (v p) *
        ((∑ a ∈ A, (kc a : ℂ) * ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r) *
          (Φ p.1 * (Φ q.1)ᴴ) p.2 q.2) * v q).re ≤
      (∑ p ∈ S, ∑ q ∈ S, star (v p) *
        (ℓ p.1.1 q.1.1 * (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2) * v q).re := by
    have hA_eq :
        (∑ p ∈ S, ∑ q ∈ S, star (v p) *
          ((∑ a ∈ A, (kc a : ℂ) * ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r) *
            (Φ p.1 * (Φ q.1)ᴴ) p.2 q.2) * v q).re =
        ∑ a ∈ A, ∑ i : Fin J,
          ‖((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ p ∈ S, v p * (∏ r : Fin g, star (p.1.1 r) ^ a r) *
            (Φ p.1)ᴴ i p.2‖ ^ 2 := by
      have hcomplex :
          (∑ a ∈ A, ∑ i : Fin J,
            star (((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ p ∈ S, v p *
              (∏ r : Fin g, star (p.1.1 r) ^ a r) * (Φ p.1)ᴴ i p.2) *
            (((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ q ∈ S, v q *
              (∏ r : Fin g, star (q.1.1 r) ^ a r) * (Φ q.1)ᴴ i q.2)) =
          ∑ p ∈ S, ∑ q ∈ S, star (v p) *
            ((∑ a ∈ A, (kc a : ℂ) * ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r) *
              (Φ p.1 * (Φ q.1)ᴴ) p.2 q.2) * v q := by
        trans ∑ p ∈ S, ∑ q ∈ S, ∑ a ∈ A, ∑ i : Fin J,
            star (v p) * ((kc a : ℂ) * ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r) *
              (Φ p.1 p.2 i * (Φ q.1)ᴴ i q.2) * v q
        · trans ∑ a ∈ A, ∑ p ∈ S, ∑ q ∈ S, ∑ i : Fin J,
              star (v p) * ((kc a : ℂ) * ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r) *
                (Φ p.1 p.2 i * (Φ q.1)ᴴ i q.2) * v q
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            trans ∑ i : Fin J, ∑ p ∈ S, ∑ q ∈ S,
                star (((Real.sqrt (kc a) : ℝ) : ℂ) *
                  (v p * (∏ r : Fin g, star (p.1.1 r) ^ a r) * (Φ p.1)ᴴ i p.2)) *
                (((Real.sqrt (kc a) : ℝ) : ℂ) *
                  (v q * (∏ r : Fin g, star (q.1.1 r) ^ a r) * (Φ q.1)ᴴ i q.2))
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [star_mul', star_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by simp only [star_mul']
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              have hsq : ((Real.sqrt (kc a) : ℝ) : ℂ) * ((Real.sqrt (kc a) : ℝ) : ℂ) =
                  (kc a : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hk.coeff_pos a).le]
              have hpr : (∏ r : Fin g, (p.1.1 r) ^ a r) * (∏ r : Fin g, star (q.1.1 r) ^ a r) =
                  ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r := by
                rw [← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
              have hΦ : star ((Φ p.1)ᴴ i p.2) = Φ p.1 p.2 i := by simp [Matrix.conjTranspose_apply]
              simp only [star_mul', star_prod, star_pow, Complex.star_def, Complex.conj_ofReal,
                starRingEnd_self_apply] at hΦ ⊢
              calc ((Real.sqrt (kc a) : ℝ) : ℂ) * (((starRingEnd ℂ) (v p) * ∏ x, p.1.1 x ^ a x) *
                    (starRingEnd ℂ) ((Φ p.1)ᴴ i p.2)) * (((Real.sqrt (kc a) : ℝ) : ℂ) *
                    ((v q * ∏ x, (starRingEnd ℂ) (q.1.1 x) ^ a x) * (Φ q.1)ᴴ i q.2))
                  = (starRingEnd ℂ) (v p) * ((((Real.sqrt (kc a) : ℝ) : ℂ) *
                      ((Real.sqrt (kc a) : ℝ) : ℂ)) * ((∏ r, p.1.1 r ^ a r) *
                      (∏ r, star (q.1.1 r) ^ a r))) *
                      ((starRingEnd ℂ) ((Φ p.1)ᴴ i p.2) * (Φ q.1)ᴴ i q.2) * v q := by
                    simp only [Complex.star_def]; ring
                _ = _ := by rw [hsq, hpr, hΦ]; simp only [Complex.star_def]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← hcomplex, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let w : ℂ := ((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ p ∈ S,
        v p * (∏ r : Fin g, star (p.1.1 r) ^ a r) * (Φ p.1)ᴴ i p.2
      change (star w * w).re = ‖w‖ ^ 2
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hA_eq]
    let lhs_M (M : ℕ) : ℝ := ∑ a ∈ A, ∑ i : Fin J,
      ‖((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ p ∈ S, v p * (∏ r : Fin g, star (p.1.1 r) ^ a r) *
        ∑ u ∈ (box M).filter (fun u ↦ a + u ∈ box M),
          (∏ r : Fin g, star (p.1.1 r) ^ u r) * cExt u i p.2‖ ^ 2
    have hlim_lhs : Tendsto lhs_M atTop (𝓝 (∑ a ∈ A, ∑ i : Fin J,
        ‖((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ p ∈ S, v p * (∏ r : Fin g, star (p.1.1 r) ^ a r) *
          (Φ p.1)ᴴ i p.2‖ ^ 2)) := by
      refine tendsto_finsetSum A fun a _ ↦ tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      refine ((tendsto_const_nhds.mul (tendsto_finsetSum S fun p _ ↦
        tendsto_const_nhds.mul ?_)).norm).pow 2
      rw [hΦadj_entry p.1 i p.2]
      exact (hΦadj_sum p.1 i p.2).hasSum.comp (hbox_shift a)
    have hev_le : ∀ᶠ M in atTop, lhs_M M ≤ ‖u_M M‖ ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop (A.sup multiLen + 1)] with M hM
      have hA_sub : A ⊆ box M := fun a ha ↦ by
        simp only [box, Fintype.mem_piFinset, Finset.mem_range]; intro j
        have h1 : a j ≤ multiLen a := apply_le_multiLen a j
        have h2 : multiLen a ≤ A.sup multiLen := Finset.le_sup (f := multiLen) ha; omega
      have hCu_le :
          ‖(caratheodoryBlockMatrix kc ℓc (F := box M) cExt).toEuclideanLin.toContinuousLinearMap
            (u_M M)‖ ^ 2 ≤ ‖u_M M‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (by simpa using (caratheodoryBlockMatrix kc ℓc (F := box M)
            cExt).toEuclideanLin.toContinuousLinearMap.le_of_opNorm_le (hG (box M)) (u_M M)) 2
      refine le_trans ?_ hCu_le
      rw [EuclideanSpace.norm_sq_eq]
      have hentry (a : Fin g → ℕ) (ha : a ∈ A) (i : Fin J) :
          ((caratheodoryBlockMatrix kc ℓc (F := box M) cExt).mulVec (u_M M).ofLp)
            (⟨a, hA_sub ha⟩, i) =
          ((Real.sqrt (kc a) : ℝ) : ℂ) * ∑ p ∈ S, v p * (∏ r : Fin g, star (p.1.1 r) ^ a r) *
            ∑ u ∈ (box M).filter (fun u ↦ a + u ∈ box M),
              (∏ r : Fin g, star (p.1.1 r) ^ u r) * cExt u i p.2 := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, caratheodoryBlockMatrix_apply,
          u_M]
        trans ∑ b ∈ box M, if a ≤ b then ∑ p ∈ S,
            ((Real.sqrt (kc a) : ℝ) : ℂ) * cExt (b - a) i p.2 * v p *
              ∏ r : Fin g, star (p.1.1 r) ^ b r else 0
        · rw [← Finset.sum_coe_sort (box M)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs with hab
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_eq_single p.2]
            · simp only [↓reduceIte]
              have hcancel : ((Real.sqrt (kc a / ℓc b.1) : ℝ) : ℂ) *
                  ((Real.sqrt (ℓc b.1) : ℝ) : ℂ) = ((Real.sqrt (kc a) : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, Real.sqrt_div (hk.coeff_pos a).le,
                  div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hℓ.coeff_pos b.1)).ne']
              calc ((Real.sqrt (kc a / ℓc b.1) : ℝ) : ℂ) * cExt (b.1 - a) i p.2 *
                    (v p * ((Real.sqrt (ℓc b.1) : ℝ) : ℂ) * ∏ r, star (p.1.1 r) ^ b.1 r)
                  = (((Real.sqrt (kc a / ℓc b.1) : ℝ) : ℂ) * ((Real.sqrt (ℓc b.1) : ℝ) : ℂ)) *
                      cExt (b.1 - a) i p.2 * v p * ∏ r, star (p.1.1 r) ^ b.1 r := by ring
                _ = _ := by rw [hcancel]
            · intro j _ hjp; simp [Ne.symm hjp]
            · intro hnp; exact (hnp (Finset.mem_univ _)).elim
          · simp
        · rw [← Finset.sum_filter, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_bij (fun b _ ↦ b - a) ?_ ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_filter] at hb ⊢
            refine ⟨?_, ?_⟩
            · simp only [box, Fintype.mem_piFinset, Finset.mem_range] at hb ⊢
              exact fun j ↦ lt_of_le_of_lt (Nat.sub_le _ _) (hb.1 j)
            · rw [show a + (b - a) = b from funext fun j ↦ Nat.add_sub_of_le (hb.2 j)]
              exact hb.1
          · intro b₁ hb₁ b₂ hb₂ heq
            simp only [Finset.mem_filter] at hb₁ hb₂; funext j
            have h1 : a j ≤ b₁ j := hb₁.2 j
            have h2 : a j ≤ b₂ j := hb₂.2 j
            have h3 := congr_fun heq j; dsimp at h3; omega
          · intro u hu; simp only [Finset.mem_filter] at hu
            exact ⟨a + u, Finset.mem_filter.mpr ⟨hu.2, fun _ ↦ Nat.le_add_right _ _⟩,
              funext fun _ ↦ Nat.add_sub_cancel_left _ _⟩
          · intro b hb; simp only [Finset.mem_filter] at hb
            have hpow : (∏ r : Fin g, star (p.1.1 r) ^ b r) =
                (∏ r : Fin g, star (p.1.1 r) ^ a r) *
                  (∏ r : Fin g, star (p.1.1 r) ^ (b - a) r) := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
              rw [← pow_add, Pi.sub_apply, Nat.add_sub_of_le (hb.2 r)]
            rw [hpow]; ring
      have hinj : Function.Injective (fun p : A × Fin J ↦ (⟨p.1.1, hA_sub p.1.2⟩, p.2) :
          A × Fin J → box M × Fin J) := fun _ _ h ↦
        Prod.ext (Subtype.ext (congrArg (fun x : box M × Fin J ↦ x.1.1) h))
          (congrArg (fun x : box M × Fin J ↦ x.2) h)
      calc lhs_M M
          = ∑ p : A × Fin J, ‖((caratheodoryBlockMatrix kc ℓc (F := box M) cExt).mulVec
              (u_M M).ofLp) (⟨p.1.1, hA_sub p.1.2⟩, p.2)‖ ^ 2 := by
            rw [Fintype.sum_prod_type]; dsimp only [lhs_M]; rw [← Finset.sum_coe_sort A]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [hentry a.1 a.2 i]
        _ = ∑ q ∈ (Finset.univ : Finset (A × Fin J)).image
              (fun p : A × Fin J ↦ (⟨p.1.1, hA_sub p.1.2⟩, p.2)),
              ‖((caratheodoryBlockMatrix kc ℓc (F := box M) cExt).mulVec (u_M M).ofLp) q‖ ^ 2 :=
            (Finset.sum_image (f := fun q : box M × Fin J ↦
              ‖((caratheodoryBlockMatrix kc ℓc (F := box M) cExt).mulVec (u_M M).ofLp) q‖ ^ 2)
              fun _ _ _ _ h ↦ hinj h).symm
        _ ≤ ∑ q : box M × Fin J,
              ‖((caratheodoryBlockMatrix kc ℓc (F := box M) cExt).mulVec (u_M M).ofLp) q‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_uM hev_le
  have hlim_k : Tendsto (fun N ↦ (∑ p ∈ S, ∑ q ∈ S, star (v p) *
        ((∑ a ∈ box N, (kc a : ℂ) * ∏ r : Fin g, (p.1.1 r * star (q.1.1 r)) ^ a r) *
          (Φ p.1 * (Φ q.1)ᴴ) p.2 q.2) * v q).re) atTop
      (𝓝 (∑ p ∈ S, ∑ q ∈ S, star (v p) * (k p.1.1 q.1.1 * (Φ p.1 * (Φ q.1)ᴴ) p.2 q.2) *
        v q).re) := by
    refine Complex.continuous_re.continuousAt.tendsto.comp <|
      tendsto_finsetSum S fun p _ ↦ tendsto_finsetSum S fun q _ ↦ ?_
    have hK := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
      (hk.subset_diagConvDomain p.1.2)
      (hk.subset_diagConvDomain q.1.2)).hasSum.comp (box_tendsto_atTop (g := g))
    rw [hk.eq_diagSeriesKernel p.1.2 q.1.2, Complex.diagSeriesKernel_def]
    exact (tendsto_const_nhds.mul (hK.mul tendsto_const_nhds)).mul tendsto_const_nhds
  have hle_final := le_of_tendsto hlim_k (Eventually.of_forall fun N ↦ hbound_A (box N))
  have hsum_split : (∑ p ∈ S, ∑ q ∈ S, star (v p) * matrixMultiplierDefect
        (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) Φ p q * v q) =
      (∑ p ∈ S, ∑ q ∈ S, star (v p) * (ℓ p.1.1 q.1.1 * (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2) *
        v q) -
      (∑ p ∈ S, ∑ q ∈ S, star (v p) * (k p.1.1 q.1.1 * (Φ p.1 * (Φ q.1)ᴴ) p.2 q.2) * v q) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by
      rw [matrixMultiplierDefect_apply]; ring
  rw [hsum_split, Complex.sub_re]; linarith

end AdjointBlockAction
end Papers.arxiv_2405_16319
