module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v1),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2409_04131.AxialTable
public import Papers.arxiv_2409_04131.StochasticIdentities

import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Anisotropic Scalar Multipliers, Flag Hypervolumes, and Incompressible Distortions

Complete formalization of Section 6 (L559–L566) and Supplemental Material §§1–2 (L724–L845) of
A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic identities for random
isotropic fields* (`arXiv:2409.04131v1`, *Phys. Rev. Fluids* 10, L022602), together with an
explicit intended-domain non-vacuity construction on `O(3)`:

1. **Anisotropic scalar multiplier invariance (Section 6, L559–L566)**: for any nonzero scalar
   `c ≠ 0`, `s_k(c A) = |c|^k s_k(A)` and `leadingMinorIdentityProduct σ (c • A)` is invariant
   under scalar rescaling. Consequently, `B = f(A) A` satisfies every stochastic identity of
   Eq. (8) whenever `A` is isotropic and `f(A) ≠ 0` almost surely, even when `f(A)` is
   anisotropic and breaks `O(d)` isotropy.
2. **Geometric flag-hypervolume interpretation (Supplemental Material §1, L726–L773)**: for any
   ordered orthonormal frame `E ∈ O(d)`, the nested `k`-parallelotope hypervolumes
   `V_k(A; E) = s_k(A E)` satisfy `V_1(A; I) = s_1`, `V_2(A; I) = s_2 = ‖A e_1 × A e_2‖` in
   `ℝ^3`, and have a joint law independent of the choice of orthonormal flag `E ∈ O(d)` under
   isotropy.
3. **Axisymmetric incompressible distortions (Supplemental Material §2, L831–L845)**: adding
   traceless axisymmetric strain `Diag(a, -a/2, -a/2)`, `Diag(-a/2, a, -a/2)`, or
   `Diag(-a/2, -a/2, a)` to an isotropic `3 × 3` tensor preserves axial symmetry around the
   corresponding coordinate axis and therefore keeps all six Table 2 identities for that axis
   (including `⟨s_1 s_2^{-2} s_3⟩ = 1` for `x`-stretch and `⟨s_1^{-2} s_2⟩ = 1` for `z`-stretch)
   identically equal to `1` for every distortion amplitude `a : ℝ`.
4. **Joint intended-domain non-vacuity**: the Haar orbit law of `diag(1, 2, 4)` under
   `TauCeti.orthogonalGroupMeasure 3` is a non-degenerate `O(3)`-isotropic probability measure
   supported on invertible `3 × 3` matrices.

## Main declarations

* `Papers.arxiv_2409_04131.leadingMinorSq_smul`, `leadingMinorSqrt_smul`,
  `leadingMinorIdentityProduct_smul`, `leadingMinorIdentity_anisotropic_scalar_multiplier`,
  `exists_anisotropic_scalar_multiplier_nonIsotropic`: scale invariance of Eq. (8) and
  non-isotropic `B = f(A) A` witness.
* `Papers.arxiv_2409_04131.flagHypervolume`, `flagHypervolumesTuple`,
  `flagHypervolume_two_finThree_eq_norm_crossProduct`,
  `flagHypervolumesTuple_law_eq_of_isIsotropic`, `flagHypervolume_identity_of_isIsotropic`:
  orthonormal flag hypervolumes and `O(d)`-invariance of their joint distribution.
* `Papers.arxiv_2409_04131.incompressibleStretchX`, `incompressibleStretchY`,
  `incompressibleStretchZ`, `isAxiallySymmetricMatrixLaw_add_incompressibleStretchX`,
  `table2_row1_x_add_incompressibleStretchX`, `table2_row1_z_add_incompressibleStretchZ`:
  incompressible cylindrical distortions preserving axial symmetry and Table 2 identities.
* `Papers.arxiv_2409_04131.exists_nondegenerate_isotropic_matrixLaw`: joint inhabitation of
  `IsProbabilityMeasure μ ∧ IsIsotropicMatrixLaw μ ∧ ∀ᵐ A ∂μ, A.det ≠ 0` in `3 × 3`.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v1`):
  - Section 6 (L559–L566) -> `leadingMinorIdentityProduct_smul`,
    `leadingMinorIdentity_anisotropic_scalar_multiplier`,
    `exists_anisotropic_scalar_multiplier_nonIsotropic`
  - Supplemental Material §1 (L726–L773) -> `flagHypervolume`, `flagHypervolumesTuple`,
    `flagHypervolume_two_finThree_eq_norm_crossProduct`,
    `flagHypervolumesTuple_law_eq_of_isIsotropic`, `flagHypervolume_identity_of_isIsotropic`
  - Supplemental Material §2 (L831–L845) -> `incompressibleStretchX`,
    `incompressibleStretchY`, `incompressibleStretchZ`,
    `isAxiallySymmetricMatrixLaw_add_incompressibleStretchX`,
    `table2_row1_x_add_incompressibleStretchX`, `table2_row1_z_add_incompressibleStretchZ`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. Anisotropic scalar multipliers `B = f(A) A` (Section 6, L559–L566) -/

section AnisotropicMultiplier

variable {d : ℕ}

/-- Rescaling `A ↦ c • A` multiplies the `k`-th leading principal minor of `gramMatrix A` by
`(c ^ 2) ^ k`. -/
theorem leadingMinorSq_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : k ≤ d) :
    leadingMinorSq (gramMatrix (c • A)) k hk =
      (c ^ 2) ^ k * leadingMinorSq (gramMatrix A) k hk := by
  rw [leadingMinorSq_def, leadingMinorSq_def, gramMatrix_smul,
    Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalSubmatrix_smul, Matrix.det_smul]
  simp only [Fintype.card_fin]

/-- Rescaling `A ↦ c • A` multiplies `s_k(A)` by `|c| ^ k`. -/
theorem leadingMinorSqrt_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : k ≤ d) :
    leadingMinorSqrt (gramMatrix (c • A)) k hk =
      |c| ^ k * leadingMinorSqrt (gramMatrix A) k hk := by
  rw [leadingMinorSqrt_def, leadingMinorSqrt_def, ← leadingMinorSq_def, ← leadingMinorSq_def,
    leadingMinorSq_smul, Real.sqrt_mul (by positivity),
    show (c ^ 2) ^ k = (|c| ^ k) ^ 2 by rw [← sq_abs, ← pow_mul, mul_comm 2 k, pow_mul],
    Real.sqrt_sq (pow_nonneg (abs_nonneg c) k)]

private lemma abel_sum_nat (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (f k - f (k + 1))) + ((n : ℝ) + 1) * f n =
      ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
    push_cast
    linarith

private lemma leadingMinorIdentity_homogeneity_sum {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (∑ k : Fin n, ((k.val : ℝ) + 1) *
      ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
        (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) +
    ((n : ℝ) + 1) * (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) = 0 := by
  let g : Fin (n + 1) → ℝ := fun i ↦ ((i.val : ℝ) + 1) - (((σ i).val : ℝ) + 1)
  have hsum_g : (∑ i : Fin (n + 1), g i) = 0 := by
    simp only [g, Finset.sum_sub_distrib]
    have hperm : (∑ i : Fin (n + 1), (((σ i).val : ℝ) + 1)) =
        ∑ i : Fin (n + 1), ((i.val : ℝ) + 1) :=
      Equiv.sum_comp σ (fun i : Fin (n + 1) ↦ ((i.val : ℝ) + 1))
    linarith
  let f : ℕ → ℝ := fun i ↦ if h : i < n + 1 then g ⟨i, h⟩ else 0
  have htel :
      (∑ k : Fin n, ((k.val : ℝ) + 1) * (g ⟨k.val, by omega⟩ - g ⟨k.val + 1, by omega⟩)) +
        ((n : ℝ) + 1) * g ⟨n, by omega⟩ =
      ∑ i : Fin (n + 1), g i := by
    have h1 :
        (∑ k : Fin n, ((k.val : ℝ) + 1) * (g ⟨k.val, by omega⟩ - g ⟨k.val + 1, by omega⟩)) =
        ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (f k - f (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1) * (f k - f (k + 1))) n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hklt : k.val < n := k.isLt
      simp only [f, show k.val < n + 1 by omega, show k.val + 1 < n + 1 by omega, ↓reduceDIte]
    have h2 : g ⟨n, by omega⟩ = f n := by
      simp only [f, show n < n + 1 by omega, ↓reduceDIte]
    have h3 : (∑ i : Fin (n + 1), g i) = ∑ i ∈ Finset.range (n + 1), f i := by
      rw [← Fin.sum_univ_eq_sum_range f (n + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f, i.isLt, ↓reduceDIte]
    rw [h1, h2, h3]
    exact abel_sum_nat n f
  have hrew :
      (∑ k : Fin n, ((k.val : ℝ) + 1) *
        ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
          (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) =
      ∑ k : Fin n, ((k.val : ℝ) + 1) * (g ⟨k.val, by omega⟩ - g ⟨k.val + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g]
    push_cast
    ring
  rw [hrew]
  have hlast : ((n : ℝ) + 1) * (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) =
      ((n : ℝ) + 1) * g ⟨n, by omega⟩ := by
    simp only [g]
  rw [hlast]
  linarith

/-- For every nonzero scalar `c ≠ 0`, the Eq. (8) integrand `leadingMinorIdentityProduct σ` is
invariant under `A ↦ c • A`. -/
theorem leadingMinorIdentityProduct_smul {c : ℝ} (hc : c ≠ 0) (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    leadingMinorIdentityProduct σ (c • A) = leadingMinorIdentityProduct σ A := by
  cases d with
  | zero => simp
  | succ n =>
    have habs : 0 < |c| := abs_pos.mpr hc
    rw [leadingMinorIdentityProduct_succ, leadingMinorIdentityProduct_succ]
    simp_rw [leadingMinorSqrt_smul c A]
    have hprod :
        (∏ k : Fin n, (|c| ^ (k.val + 1) * leadingMinorSqrt (gramMatrix A) (k.val + 1) (by omega)) ^
          ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
            (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) =
        |c| ^ (∑ k : Fin n, ((k.val : ℝ) + 1) *
          ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
            (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) *
        ∏ k : Fin n, leadingMinorSqrt (gramMatrix A) (k.val + 1) (by omega) ^
          ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
            (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1) := by
      simp_rw [Real.mul_rpow (pow_nonneg habs.le _) (leadingMinorSqrt_nonneg _ _ _)]
      rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos habs]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_natCast |c| (k.val + 1), ← Real.rpow_mul habs.le]
      push_cast
      rfl
    have hlast :
        (|c| ^ (n + 1) * leadingMinorSqrt (gramMatrix A) (n + 1) le_rfl) ^
          (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) =
        |c| ^ (((n : ℝ) + 1) * (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1))) *
          leadingMinorSqrt (gramMatrix A) (n + 1) le_rfl ^
            (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) := by
      rw [Real.mul_rpow (pow_nonneg habs.le (n + 1)) (leadingMinorSqrt_nonneg _ _ _),
        ← Real.rpow_natCast |c| (n + 1), ← Real.rpow_mul habs.le]
      push_cast
      rfl
    rw [hprod, hlast]
    set e₁ := ∑ k : Fin n, ((k.val : ℝ) + 1) *
      ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
        (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)
    set e₂ := ((n : ℝ) + 1) * (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1))
    set p₁ := ∏ k : Fin n, leadingMinorSqrt (gramMatrix A) (k.val + 1) (by omega) ^
      ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
        (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)
    set p₂ := leadingMinorSqrt (gramMatrix A) (n + 1) le_rfl ^
      (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1))
    calc
      (|c| ^ e₁ * p₁) * (|c| ^ e₂ * p₂)
        = (|c| ^ e₁ * |c| ^ e₂) * (p₁ * p₂) := by ring
      _ = |c| ^ (e₁ + e₂) * (p₁ * p₂) := by rw [← Real.rpow_add habs]
      _ = p₁ * p₂ := by
          have he : e₁ + e₂ = 0 := leadingMinorIdentity_homogeneity_sum σ
          rw [he, Real.rpow_zero, one_mul]

/-- **Section 6 remark (L559–L566)**: if `μ` is `SO(d)`-invariant (in particular, `O(d)`-isotropic)
and supported on nonsingular matrices, and `f : Matrix (Fin d) (Fin d) ℝ → ℝ` is any measurable
scalar multiplier with `f A ≠ 0` almost surely, then `B = f(A) A` satisfies Eq. (8) for every
permutation `σ ∈ S_d`. -/
theorem leadingMinorIdentity_anisotropic_scalar_multiplier
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hSO : IsSOInvariant μ)
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf_meas : Measurable f) (hf_ne : ∀ᵐ A ∂μ, f A ≠ 0)
    (σ : Equiv.Perm (Fin d)) :
    (∫ B, leadingMinorIdentityProduct σ B ∂(Measure.map (fun A ↦ f A • A) μ)) = 1 := by
  have hmap_meas : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ f A • A :=
    hf_meas.smul measurable_id
  rw [integral_map hmap_meas.aemeasurable
    (measurable_leadingMinorIdentityProduct σ).aestronglyMeasurable]
  have hae : (fun A ↦ leadingMinorIdentityProduct σ (f A • A)) =ᵐ[μ]
      leadingMinorIdentityProduct σ := by
    filter_upwards [hf_ne] with A hA
    exact leadingMinorIdentityProduct_smul hA σ A
  rw [integral_congr_ae hae]
  exact leadingMinorIdentity_of_isSOInvariant hdet hSO σ

end AnisotropicMultiplier

/-! ### 2. Geometric flag-hypervolume interpretation (Supplemental Material §1, L726–L773) -/

section FlagHypervolumes

variable {d : ℕ}

/-- The `k`-dimensional parallelotope hypervolume `V_k(A; E) = s_k((A E)ᵀ (A E))` of the image
under `A` of the first `k` vectors of the orthonormal frame represented by `E`. -/
@[expose] noncomputable def flagHypervolume (A : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) : ℝ :=
  leadingMinorSqrt (gramMatrix (A * E)) k hk

theorem flagHypervolume_def (A E : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    flagHypervolume A E k hk = leadingMinorSqrt (gramMatrix (A * E)) k hk := rfl

/-- In the standard orthonormal basis `E = 1`, `V_k(A; 1) = s_k(Aᵀ A)` (`L = s_1`, `S = s_2`, …). -/
@[simp]
theorem flagHypervolume_stdBasis (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    flagHypervolume A 1 k hk = leadingMinorSqrt (gramMatrix A) k hk := by
  rw [flagHypervolume_def, Matrix.mul_one]

/-- For an orthogonal frame `E ∈ O(d)`, `V_k(A; E) = s_k(Eᵀ Γ E)`. -/
theorem flagHypervolume_eq_orth_conj (A : Matrix (Fin d) (Fin d) ℝ)
    {E : Matrix (Fin d) (Fin d) ℝ} (_hE : E ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (k : ℕ) (hk : k ≤ d) :
    flagHypervolume A E k hk = leadingMinorSqrt (Eᵀ * gramMatrix A * E) k hk := by
  rw [flagHypervolume_def, gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᵀ A E, ← gramMatrix_def, ← Matrix.mul_assoc Eᵀ (gramMatrix A) E]

/-- In `ℝ^3`, the 2D flag hypervolume `S = V_2(A; 1)` equals the Euclidean norm
`‖(A e₁) × (A e₂)‖` of the cross product of the first two transformed basis vectors. -/
theorem flagHypervolume_two_finThree_eq_norm_crossProduct (A : Matrix (Fin 3) (Fin 3) ℝ) :
    flagHypervolume A 1 2 (by omega) =
      ‖WithLp.toLp 2 (crossProduct (Aᵀ 0) (Aᵀ 1))‖ := by
  rw [flagHypervolume_stdBasis, leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def,
    Matrix.det_fin_two, Matrix.leadingPrincipalSubmatrix_apply,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply,
    Matrix.leadingPrincipalSubmatrix_apply]
  change Real.sqrt (gramMatrix A 0 0 * gramMatrix A 1 1 - gramMatrix A 0 1 * gramMatrix A 1 0) =
    ‖WithLp.toLp 2 (crossProduct (Aᵀ 0) (Aᵀ 1))‖
  have hlagrange :
      gramMatrix A 0 0 * gramMatrix A 1 1 - gramMatrix A 0 1 * gramMatrix A 1 0 =
        ‖WithLp.toLp 2 (crossProduct (Aᵀ 0) (Aᵀ 1))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, gramMatrix_def, Matrix.mul_apply, crossProduct,
      LinearMap.mk₂_apply]
    ring
  rw [hlagrange, Real.sqrt_sq (norm_nonneg _)]

/-- The `d`-tuple `(V_1(A; E), ..., V_d(A; E))` of nested flag hypervolumes for an orthonormal
frame `E`. -/
@[expose] noncomputable def flagHypervolumesTuple (E : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  fun i ↦ flagHypervolume A E (i.val + 1) (Nat.succ_le_of_lt i.isLt)

theorem flagHypervolumesTuple_def (E A : Matrix (Fin d) (Fin d) ℝ) :
    flagHypervolumesTuple E A =
      fun i : Fin d ↦ flagHypervolume A E (i.val + 1) (Nat.succ_le_of_lt i.isLt) := rfl

theorem measurable_flagHypervolumesTuple (E : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (flagHypervolumesTuple E) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hgram : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ gramMatrix (A * E) := by
    rw [show (fun A : Matrix (Fin d) (Fin d) ℝ ↦ gramMatrix (A * E)) =
      fun A ↦ (A * E)ᵀ * (A * E) by funext A; exact gramMatrix_def _]
    fun_prop
  exact (measurable_leadingMinorSqrt (i.val + 1) (Nat.succ_le_of_lt i.isLt)).comp hgram

/-- **Supplemental Material §1 (L752–L756)**: for any `O(d)`-isotropic random linear operator
`μ`, the joint probability distribution of the flag hypervolumes `(V_1, ..., V_d)` is completely
independent of the choice of orthonormal flag `E ∈ O(d)`. -/
theorem flagHypervolumesTuple_law_eq_of_isIsotropic
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} (hiso : IsIsotropicMatrixLaw μ)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : E ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Measure.map (flagHypervolumesTuple E) μ = Measure.map (flagHypervolumesTuple 1) μ := by
  let TE : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Eᵀ * A * E
  have hTE_meas : Measurable TE :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hcomp : flagHypervolumesTuple E = flagHypervolumesTuple 1 ∘ TE := by
    funext A i
    simp only [Function.comp_apply, flagHypervolumesTuple_def, flagHypervolume_stdBasis,
      flagHypervolume_eq_orth_conj A hE, gramMatrix_conj_orthogonal hE, TE]
  rw [hcomp, ← Measure.map_map (measurable_flagHypervolumesTuple 1) hTE_meas,
    (isIsotropicMatrixLaw_iff μ).mp hiso E hE]

/-- **Supplemental Material §1 (L768–L772)**: for every orthonormal flag `E ∈ O(d)` and every
permutation `σ ∈ S_d`, the flag hypervolumes `V_k(A; E)` satisfy Eq. (8), generating the
`(d! - 1)` continuous `d(d-1)/2`-parameter families of identities. -/
theorem flagHypervolume_identity_of_isIsotropic
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : E ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) :
    (∫ A, leadingMinorIdentityProduct σ (A * E) ∂μ) = 1 := by
  have hgram_eq (A : Matrix (Fin d) (Fin d) ℝ) :
      gramMatrix (A * E) = gramMatrix (Eᵀ * A * E) := by
    rw [gramMatrix_conj_orthogonal hE, gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ A E, ← gramMatrix_def, ← Matrix.mul_assoc Eᵀ (gramMatrix A) E]
  have hident_eq (A : Matrix (Fin d) (Fin d) ℝ) :
      leadingMinorIdentityProduct σ (A * E) = leadingMinorIdentityProduct σ (Eᵀ * A * E) := by
    cases d with
    | zero => simp
    | succ n =>
      rw [leadingMinorIdentityProduct_succ, leadingMinorIdentityProduct_succ, hgram_eq A]
  have hint_congr :
      (∫ A, leadingMinorIdentityProduct σ (A * E) ∂μ) =
        ∫ A, leadingMinorIdentityProduct σ (Eᵀ * A * E) ∂μ :=
    integral_congr_ae (ae_of_all _ hident_eq)
  rw [hint_congr]
  exact leadingMinorIdentity_rotated_frame hdet hiso.isSOInvariant hE σ

end FlagHypervolumes

/-! ### 3. Axisymmetric incompressible distortions (Supplemental Material §2, L831–L845) -/

section IncompressibleDistortions

/-- Incompressible cylindrical stretch `Diag(a, -a/2, -a/2)` along the `x`-axis. -/
noncomputable def incompressibleStretchX (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a, -a / 2, -a / 2]

/-- Incompressible cylindrical stretch `Diag(-a/2, a, -a/2)` along the `y`-axis. -/
noncomputable def incompressibleStretchY (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-a / 2, a, -a / 2]

/-- Incompressible cylindrical stretch `Diag(-a/2, -a/2, a)` along the `z`-axis. -/
noncomputable def incompressibleStretchZ (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-a / 2, -a / 2, a]

theorem trace_incompressibleStretchX_eq_zero (a : ℝ) :
    Matrix.trace (incompressibleStretchX a) = 0 := by
  simp only [incompressibleStretchX, Matrix.trace_diagonal, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

theorem trace_incompressibleStretchY_eq_zero (a : ℝ) :
    Matrix.trace (incompressibleStretchY a) = 0 := by
  simp only [incompressibleStretchY, Matrix.trace_diagonal, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

theorem trace_incompressibleStretchZ_eq_zero (a : ℝ) :
    Matrix.trace (incompressibleStretchZ a) = 0 := by
  simp only [incompressibleStretchZ, Matrix.trace_diagonal, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

private lemma conj_incompressibleStretchX_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : R *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 0 1).ofLp)
    (a : ℝ) :
    Rᵀ * incompressibleStretchX a * R = incompressibleStretchX a := by
  have hR_mem_orth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hR_orth : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR_mem_orth
  have hR_mul_tr : R * Rᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hR_mem_orth
  have hcol0 : ∀ i : Fin 3, R i 0 = (EuclideanSpace.single 0 1).ofLp i := by
    intro i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix i
  have h00 : R 0 0 = 1 := by simpa using hcol0 0
  have hrow0_norm : R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1 := by
    have h0 := congrFun (congrFun hR_mul_tr 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h0
  have h01 : R 0 1 = 0 := by nlinarith [h00, sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  have h02 : R 0 2 = 0 := by nlinarith [h00, sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  have hstretch : incompressibleStretchX a =
      (-a / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (3 * a / 2) • Matrix.single 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [incompressibleStretchX]; ring
  have hsingle : Rᵀ * Matrix.single (0 : Fin 3) 0 1 * R = Matrix.single 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h02]
  rw [hstretch, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_orth, hsingle]

private lemma conj_incompressibleStretchY_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : R *ᵥ (EuclideanSpace.single 1 1).ofLp = (EuclideanSpace.single 1 1).ofLp)
    (a : ℝ) :
    Rᵀ * incompressibleStretchY a * R = incompressibleStretchY a := by
  have hR_mem_orth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hR_orth : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR_mem_orth
  have hR_mul_tr : R * Rᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hR_mem_orth
  have hcol1 : ∀ i : Fin 3, R i 1 = (EuclideanSpace.single 1 1).ofLp i := by
    intro i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix i
  have h11 : R 1 1 = 1 := by simpa using hcol1 1
  have hrow1_norm : R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2 = 1 := by
    have h1 := congrFun (congrFun hR_mul_tr 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h1
  have h10 : R 1 0 = 0 := by nlinarith [h11, sq_nonneg (R 1 0), sq_nonneg (R 1 2)]
  have h12 : R 1 2 = 0 := by nlinarith [h11, sq_nonneg (R 1 0), sq_nonneg (R 1 2)]
  have hstretch : incompressibleStretchY a =
      (-a / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (3 * a / 2) • Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [incompressibleStretchY]; ring
  have hsingle : Rᵀ * Matrix.single (1 : Fin 3) 1 1 * R = Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h10, h11, h12]
  rw [hstretch, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_orth, hsingle]

private lemma conj_incompressibleStretchZ_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : R *ᵥ (EuclideanSpace.single 2 1).ofLp = (EuclideanSpace.single 2 1).ofLp)
    (a : ℝ) :
    Rᵀ * incompressibleStretchZ a * R = incompressibleStretchZ a := by
  have hR_mem_orth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hR_orth : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR_mem_orth
  have hR_mul_tr : R * Rᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hR_mem_orth
  have hcol2 : ∀ i : Fin 3, R i 2 = (EuclideanSpace.single 2 1).ofLp i := by
    intro i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix i
  have h22 : R 2 2 = 1 := by simpa using hcol2 2
  have hrow2_norm : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
    have h2 := congrFun (congrFun hR_mul_tr 2) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h2
  have h20 : R 2 0 = 0 := by nlinarith [h22, sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have h21 : R 2 1 = 0 := by nlinarith [h22, sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have hstretch : incompressibleStretchZ a =
      (-a / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (3 * a / 2) • Matrix.single 2 2 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [incompressibleStretchZ]; ring
  have hsingle : Rᵀ * Matrix.single (2 : Fin 3) 2 1 * R = Matrix.single 2 2 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h20, h21, h22]
  rw [hstretch, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_orth, hsingle]

private lemma isAxiallySymmetricMatrixLaw_add_of_comm
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} (hSO : IsSOInvariant μ)
    {u : EuclideanSpace ℝ (Fin 3)} (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      R *ᵥ u.ofLp = u.ofLp → Rᵀ * D * R = D) :
    IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ A + D) μ) u := by
  rw [isAxiallySymmetricMatrixLaw_iff]
  intro R hR hfix
  let Tadd : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun A ↦ A + D
  let TR : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun A ↦ Rᵀ * A * R
  have hadd_meas : Measurable Tadd := (continuous_id.add continuous_const).measurable
  have hR_meas : Measurable TR :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hcomp : TR ∘ Tadd = Tadd ∘ TR := by
    funext A
    simp only [Function.comp_apply, TR, Tadd, Matrix.mul_add, Matrix.add_mul, hcomm R hR hfix]
  rw [Measure.map_map hR_meas hadd_meas, hcomp, ← Measure.map_map hadd_meas hR_meas,
    (isSOInvariant_iff μ).mp hSO R hR]

/-- **Supplemental Material §2 (L840–L845)**: adding the `x`-axis incompressible cylindrical
stretch `Diag(a, -a/2, -a/2)` to an `SO(3)`-invariant (or `O(3)`-isotropic) tensor law preserves
`x`-axial symmetry for every `a : ℝ`. -/
theorem isAxiallySymmetricMatrixLaw_add_incompressibleStretchX
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} (hSO : IsSOInvariant μ) (a : ℝ) :
    IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ A + incompressibleStretchX a) μ)
      (EuclideanSpace.single 0 1) :=
  isAxiallySymmetricMatrixLaw_add_of_comm hSO (incompressibleStretchX a)
    (fun _ hR hfix ↦ conj_incompressibleStretchX_eq hR hfix a)

/-- Adding `Diag(-a/2, a, -a/2)` preserves `y`-axial symmetry for every `a : ℝ`. -/
theorem isAxiallySymmetricMatrixLaw_add_incompressibleStretchY
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} (hSO : IsSOInvariant μ) (a : ℝ) :
    IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ A + incompressibleStretchY a) μ)
      (EuclideanSpace.single 1 1) :=
  isAxiallySymmetricMatrixLaw_add_of_comm hSO (incompressibleStretchY a)
    (fun _ hR hfix ↦ conj_incompressibleStretchY_eq hR hfix a)

/-- Adding `Diag(-a/2, -a/2, a)` preserves `z`-axial symmetry for every `a : ℝ`. -/
theorem isAxiallySymmetricMatrixLaw_add_incompressibleStretchZ
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} (hSO : IsSOInvariant μ) (a : ℝ) :
    IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ A + incompressibleStretchZ a) μ)
      (EuclideanSpace.single 2 1) :=
  isAxiallySymmetricMatrixLaw_add_of_comm hSO (incompressibleStretchZ a)
    (fun _ hR hfix ↦ conj_incompressibleStretchZ_eq hR hfix a)

/-- Under the `x`-axis incompressible distortion `B = A + Diag(a, -a/2, -a/2)` of an isotropic
field, `⟨s_1 s_2^{-2} s_3⟩ = 1` remains identically `1` for every distortion parameter `a : ℝ`. -/
theorem table2_row1_x_add_incompressibleStretchX
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hSO : IsSOInvariant μ) (a : ℝ)
    (hdet : ∀ᵐ B ∂(Measure.map (fun A ↦ A + incompressibleStretchX a) μ), B.det ≠ 0) :
    (∫ B, leadingMinorSqrt (gramMatrix B) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix B) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix B) 3 le_rfl
      ∂(Measure.map (fun A ↦ A + incompressibleStretchX a) μ)) = 1 := by
  have hadd_meas : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A + incompressibleStretchX a :=
    (continuous_id.add continuous_const).measurable
  have hprob : IsProbabilityMeasure (Measure.map (fun A ↦ A + incompressibleStretchX a) μ) :=
    ⟨by rw [Measure.map_apply hadd_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact table2_row1_x hdet (isAxiallySymmetricMatrixLaw_add_incompressibleStretchX hSO a)

/-- Under the `z`-axis incompressible distortion `B = A + Diag(-a/2, -a/2, a)` of an isotropic
field, `⟨s_1^{-2} s_2⟩ = 1` remains identically `1` for every distortion parameter `a : ℝ`. -/
theorem table2_row1_z_add_incompressibleStretchZ
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hSO : IsSOInvariant μ) (a : ℝ)
    (hdet : ∀ᵐ B ∂(Measure.map (fun A ↦ A + incompressibleStretchZ a) μ), B.det ≠ 0) :
    (∫ B, (leadingMinorSqrt (gramMatrix B) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix B) 2 (by omega)
      ∂(Measure.map (fun A ↦ A + incompressibleStretchZ a) μ)) = 1 := by
  have hadd_meas : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A + incompressibleStretchZ a :=
    (continuous_id.add continuous_const).measurable
  have hprob : IsProbabilityMeasure (Measure.map (fun A ↦ A + incompressibleStretchZ a) μ) :=
    ⟨by rw [Measure.map_apply hadd_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact table2_row1_z hdet (isAxiallySymmetricMatrixLaw_add_incompressibleStretchZ hSO a)

end IncompressibleDistortions

/-! ### 4. Joint intended-domain non-vacuity and non-isotropic `B = f(A) A` witness -/

section NonVacuityAndWitnesses

private noncomputable def orbitEmbedDiag124 (g : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Matrix.diagonal ![1, 2, 4] * (g : Matrix (Fin 3) (Fin 3) ℝ)

private lemma continuous_orbitEmbedDiag124 : Continuous orbitEmbedDiag124 := by
  have hval : Continuous fun g : Matrix.orthogonalGroup (Fin 3) ℝ ↦
      (g : Matrix (Fin 3) (Fin 3) ℝ) := continuous_subtype_val
  exact (hval.matrix_transpose.mul continuous_const).mul hval

private noncomputable def haarOrbitDiag124 : Measure (Matrix (Fin 3) (Fin 3) ℝ) :=
  let ν : Measure (Matrix.orthogonalGroup (Fin 3) ℝ) :=
    (TauCeti.orthogonalGroupMeasure 3 Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure 3
  Measure.map orbitEmbedDiag124 ν

private lemma haarOrbitDiag124_isProbability : IsProbabilityMeasure haarOrbitDiag124 := by
  let ν : Measure (Matrix.orthogonalGroup (Fin 3) ℝ) :=
    (TauCeti.orthogonalGroupMeasure 3 Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure 3
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul]
    have huniv_ne : TauCeti.orthogonalGroupMeasure 3 Set.univ ≠ 0 :=
      (isOpen_univ.measure_pos (TauCeti.orthogonalGroupMeasure 3) Set.univ_nonempty).ne'
    exact ENNReal.inv_mul_cancel huniv_ne (measure_ne_top _ _)
  exact ⟨by rw [haarOrbitDiag124, Measure.map_apply continuous_orbitEmbedDiag124.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma haarOrbitDiag124_isIsotropic : IsIsotropicMatrixLaw haarOrbitDiag124 := by
  rw [isIsotropicMatrixLaw_iff]
  intro O hO
  let gO : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨O, hO⟩
  let TO : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun A ↦ Oᵀ * A * O
  have hTO_meas : Measurable TO :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hcomp : TO ∘ orbitEmbedDiag124 = orbitEmbedDiag124 ∘ (fun g ↦ g * gO) := by
    funext g
    simp only [Function.comp_apply, TO, orbitEmbedDiag124, Submonoid.coe_mul, gO,
      Matrix.transpose_mul, Matrix.mul_assoc]
  have : (TauCeti.orthogonalGroupMeasure 3).IsMulRightInvariant :=
    (TauCeti.orthogonalGroupMeasure 3).isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure
  have hright_mp : MeasurePreserving (fun g : Matrix.orthogonalGroup (Fin 3) ℝ ↦ g * gO)
      (TauCeti.orthogonalGroupMeasure 3) (TauCeti.orthogonalGroupMeasure 3) :=
    MeasureTheory.measurePreserving_mul_right (TauCeti.orthogonalGroupMeasure 3) gO
  have hright_map :
      Measure.map (fun g : Matrix.orthogonalGroup (Fin 3) ℝ ↦ g * gO)
        ((TauCeti.orthogonalGroupMeasure 3 Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure 3) =
      (TauCeti.orthogonalGroupMeasure 3 Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure 3 := by
    ext s hs
    rw [Measure.map_apply (continuous_mul_const gO).measurable hs]
    simp only [smul_apply, smul_eq_mul]
    congr 1
    have hmp := congrArg (fun m ↦ m s) hright_mp.map_eq
    rw [Measure.map_apply (continuous_mul_const gO).measurable hs] at hmp
    exact hmp
  rw [haarOrbitDiag124, Measure.map_map hTO_meas continuous_orbitEmbedDiag124.measurable,
    hcomp, ← Measure.map_map continuous_orbitEmbedDiag124.measurable
      (continuous_mul_const gO).measurable, hright_map]

private lemma haarOrbitDiag124_det_ne_zero : ∀ᵐ A ∂haarOrbitDiag124, A.det ≠ 0 := by
  have hmset : MeasurableSet {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).measurableSet.compl
  rw [haarOrbitDiag124, ae_map_iff continuous_orbitEmbedDiag124.measurable.aemeasurable hmset]
  refine ae_of_all _ fun g ↦ ?_
  have hg_orth : (g : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := g.2
  have hg_mul : (g : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    rwa [Matrix.mem_orthogonalGroup_iff] at hg_orth
  have hdet_g : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det * (g : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    calc
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det * (g : Matrix (Fin 3) (Fin 3) ℝ).det
        = (g : Matrix (Fin 3) (Fin 3) ℝ).det * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det := by ring
      _ = ((g : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).det :=
          (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hg_mul, Matrix.det_one]
  have hdiag_det : (Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ)).det = 8 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  change (orbitEmbedDiag124 g).det ≠ 0
  rw [orbitEmbedDiag124, Matrix.det_mul, Matrix.det_mul, hdiag_det]
  have h1 : ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det * 8) * (g : Matrix (Fin 3) (Fin 3) ℝ).det =
      8 * ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det * (g : Matrix (Fin 3) (Fin 3) ℝ).det) := by ring
  rw [h1, hdet_g, mul_one]
  norm_num

/-- **Joint intended-domain non-vacuity**: there exists a non-degenerate `O(3)`-isotropic
probability distribution on `Matrix (Fin 3) (Fin 3) ℝ` supported on nonsingular matrices (namely
the Haar orbit of `diag(1, 2, 4)`), so all isotropic stochastic identities in the formalization
are jointly non-vacuous. -/
theorem exists_nondegenerate_isotropic_matrixLaw :
    ∃ μ : Measure (Matrix (Fin 3) (Fin 3) ℝ),
      IsProbabilityMeasure μ ∧ IsIsotropicMatrixLaw μ ∧ (∀ᵐ A ∂μ, A.det ≠ 0) :=
  ⟨haarOrbitDiag124, haarOrbitDiag124_isProbability, haarOrbitDiag124_isIsotropic,
    haarOrbitDiag124_det_ne_zero⟩

/-- **Section 6 non-isotropy witness (L559–L566)**: there exist an isotropic nonsingular law `μ`
and a measurable nonvanishing scalar multiplier `f : Matrix (Fin 3) (Fin 3) ℝ → ℝ` such that
`B = f(A) A` satisfies every stochastic identity of Eq. (8), yet the pushforward law of `B` is
not `O(3)`-isotropic. -/
theorem exists_anisotropic_scalar_multiplier_nonIsotropic :
    ∃ (μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsIsotropicMatrixLaw μ ∧ (∀ᵐ A ∂μ, A.det ≠ 0) ∧
      Measurable f ∧ (∀ A, f A ≠ 0) ∧
      (∀ σ : Equiv.Perm (Fin 3),
        (∫ B, leadingMinorIdentityProduct σ B ∂(Measure.map (fun A ↦ f A • A) μ)) = 1) ∧
      ¬IsIsotropicMatrixLaw (Measure.map (fun A ↦ f A • A) μ) := by
  let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun A ↦ if 0 < A 0 1 then 2 else 1
  have h01_cont : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 1 :=
    (continuous_apply 1).comp (continuous_apply 0)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const h01_cont.measurable)
      measurable_const measurable_const
  have hf_ne : ∀ A, f A ≠ 0 := by
    intro A
    dsimp only [f]
    split_ifs <;> norm_num
  have hprob := haarOrbitDiag124_isProbability
  have hiso := haarOrbitDiag124_isIsotropic
  have hdet := haarOrbitDiag124_det_ne_zero
  refine ⟨haarOrbitDiag124, f, hprob, hiso, hdet, hf_meas, hf_ne, ?_, ?_⟩
  · intro σ
    exact leadingMinorIdentity_anisotropic_scalar_multiplier hdet hiso.isSOInvariant hf_meas
      (ae_of_all _ hf_ne) σ
  · intro hisoB
    let reflX : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
    have hreflX_orth : reflX ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [reflX, Matrix.mul_apply, Fin.sum_univ_three]
    let S : Set (Matrix (Fin 3) (Fin 3) ℝ) := {B | 0 < B 0 1 ∧ Matrix.trace B = 7}
    have htr_cont : Continuous (Matrix.trace : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
      rw [show (Matrix.trace : Matrix (Fin 3) (Fin 3) ℝ → ℝ) =
        fun B ↦ ∑ i : Fin 3, B i i by funext B; rfl]
      fun_prop
    have hS_meas : MeasurableSet S :=
      (measurableSet_lt measurable_const h01_cont.measurable).inter
        ((isClosed_eq htr_cont continuous_const).measurableSet)
    have hf_meas' : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ f A • A :=
      hf_meas.smul measurable_id
    have hS_zero : (Measure.map (fun A ↦ f A • A) haarOrbitDiag124) S = 0 := by
      rw [Measure.map_apply hf_meas' hS_meas, haarOrbitDiag124,
        Measure.map_apply continuous_orbitEmbedDiag124.measurable (hS_meas.preimage hf_meas')]
      have hempty :
          orbitEmbedDiag124 ⁻¹' ((fun A ↦ f A • A) ⁻¹' S) = ∅ := by
        ext g
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, S, Set.mem_ofPred_eq,
          not_and]
        intro hpos
        have htr_orb : Matrix.trace (orbitEmbedDiag124 g) = 7 := by
          have hg_orth : (g : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := g.2
          have hg_mul : (g : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
            rwa [Matrix.mem_orthogonalGroup_iff] at hg_orth
          calc
            Matrix.trace (orbitEmbedDiag124 g)
              = Matrix.trace ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
                  (Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ) *
                    (g : Matrix (Fin 3) (Fin 3) ℝ))) := by
                  simp only [orbitEmbedDiag124, Matrix.mul_assoc]
            _ = Matrix.trace ((Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ) *
                  (g : Matrix (Fin 3) (Fin 3) ℝ)) *
                  (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ)) := by
                  rw [Matrix.mul_assoc, hg_mul, Matrix.mul_one]
            _ = 7 := by
                  simp [Matrix.trace, Fin.sum_univ_three]
                  norm_num
        have hA01 : 0 < (orbitEmbedDiag124 g) 0 1 := by
          by_cases hle : (orbitEmbedDiag124 g) 0 1 ≤ 0
          · have hf1 : f (orbitEmbedDiag124 g) = 1 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)
            simp only [Matrix.smul_apply, smul_eq_mul, hf1, one_mul] at hpos
            linarith
          · exact lt_of_not_ge hle
        have hf2 : f (orbitEmbedDiag124 g) = 2 := ite_eq_left_iff.mpr fun h ↦ absurd hA01 h
        simp only [Matrix.trace_smul, smul_eq_mul, hf2, htr_orb]
        norm_num
      rw [hempty, measure_empty]
    have hrefl_eq :
        Measure.map (fun B ↦ reflXᵀ * B * reflX) (Measure.map (fun A ↦ f A • A) haarOrbitDiag124) =
          Measure.map (fun A ↦ f A • A) haarOrbitDiag124 :=
      (isIsotropicMatrixLaw_iff _).mp hisoB reflX hreflX_orth
    have hrefl_meas : Measurable fun B : Matrix (Fin 3) (Fin 3) ℝ ↦ reflXᵀ * B * reflX :=
      ((continuous_const.mul continuous_id).mul continuous_const).measurable
    have hS_pos : (Measure.map (fun A ↦ f A • A) haarOrbitDiag124) S ≠ 0 := by
      rw [← hrefl_eq, Measure.map_apply hrefl_meas hS_meas,
        Measure.map_apply hf_meas' (hS_meas.preimage hrefl_meas), haarOrbitDiag124,
        Measure.map_apply continuous_orbitEmbedDiag124.measurable
          ((hS_meas.preimage hrefl_meas).preimage hf_meas')]
      intro hzero
      let U : Set (Matrix.orthogonalGroup (Fin 3) ℝ) :=
        {g | (orbitEmbedDiag124 g) 0 1 < 0}
      have hU_open : IsOpen U :=
        isOpen_lt (h01_cont.comp continuous_orbitEmbedDiag124) continuous_const
      have hU_nonempty : U.Nonempty := by
        let g0 : Matrix.orthogonalGroup (Fin 3) ℝ :=
          ⟨adjPlaneRotation (d := 3) ⟨0, by omega⟩ (-Real.pi / 4),
            adjPlaneRotation_mem_orthogonalGroup ⟨0, by omega⟩ (-Real.pi / 4)⟩
        refine ⟨g0, ?_⟩
        simp only [U, Set.mem_ofPred_eq, orbitEmbedDiag124, g0]
        have hcos : Real.cos (-Real.pi / 4) = Real.sqrt 2 / 2 := by
          rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
        have hsin : Real.sin (-Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
        simp [adjPlaneRotation_def, planeRotation_apply, Matrix.mul_apply, Fin.sum_univ_three,
          hcos, hsin]
      have hU_sub : U ⊆ orbitEmbedDiag124 ⁻¹'
          ((fun A ↦ f A • A) ⁻¹' ((fun B ↦ reflXᵀ * B * reflX) ⁻¹' S)) := by
        intro g hg
        simp only [U, Set.mem_ofPred_eq] at hg
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
        have hf1 : f (orbitEmbedDiag124 g) = 1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hg.le)
        have htr_orb : Matrix.trace (orbitEmbedDiag124 g) = 7 := by
          have hg_orth : (g : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := g.2
          have hg_mul : (g : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
            rwa [Matrix.mem_orthogonalGroup_iff] at hg_orth
          calc
            Matrix.trace (orbitEmbedDiag124 g)
              = Matrix.trace ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
                  (Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ) *
                    (g : Matrix (Fin 3) (Fin 3) ℝ))) := by
                  simp only [orbitEmbedDiag124, Matrix.mul_assoc]
            _ = Matrix.trace ((Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ) *
                  (g : Matrix (Fin 3) (Fin 3) ℝ)) *
                  (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ)) := by
                  rw [Matrix.mul_assoc, hg_mul, Matrix.mul_one]
            _ = 7 := by
                  simp [Matrix.trace, Fin.sum_univ_three]
                  norm_num
        refine ⟨?_, ?_⟩
        · simpa [hf1, reflX, Matrix.mul_apply, Fin.sum_univ_three] using hg
        · simpa [hf1, reflX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] using htr_orb
      have hU_meas_pos :
          ((TauCeti.orthogonalGroupMeasure 3 Set.univ)⁻¹ •
            TauCeti.orthogonalGroupMeasure 3) U ≠ 0 := by
        simp only [smul_apply, smul_eq_mul, mul_ne_zero_iff, ENNReal.inv_ne_zero]
        exact ⟨measure_ne_top _ _, (hU_open.measure_pos _ hU_nonempty).ne'⟩
      exact hU_meas_pos (measure_mono_null hU_sub hzero)
    exact hS_pos hS_zero

end NonVacuityAndWitnesses

end Papers.arxiv_2409_04131
