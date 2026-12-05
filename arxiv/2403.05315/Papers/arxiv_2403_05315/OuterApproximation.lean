module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Chebyshev centers and radii for sets induced by quadratic matrix inequalities",
   arXiv:2403.05315v2, https://arxiv.org/abs/2403.05315v2, DOI:
   https://doi.org/10.1007/s00498-025-00424-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05315.ChebyshevPrelims
public import Papers.arxiv_2403_05315.QmiSets

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Outer Approximations, Chebyshev Centers, and Radii of QMI-Induced Sets

Formalizes the outer-approximation theory for sets induced by quadratic matrix inequalities (QMIs)
and their two-sided linear images with respect to arbitrary matrix norms and unitarily invariant
norms:

- **Truncation-padding and padded singular-value vectors**: `truncPad` and
  `Matrix.singularValuesPad`, matching the source notation `x_{[k]}` and `\sigma_{[k]}(M)`.
- **Contraction balls, two-sided contraction sets, and two-sided QMI sets**:
  `Matrix.contractionBall`, `Matrix.twoSidedContractionSet`, and `Matrix.twoSidedQmiSet`, together
  with compactness, convexity, central symmetry, and affine-translation decompositions.
- **Triple-product gauge majorization and Minkowski difference of contractions**:
  `Matrix.apply_singularValuesPad_mul_mul_le`, `Matrix.lem_maj`, `Matrix.lem_x_sub_x`, and
  `Matrix.twoSidedContractionSet_sub_self`.
- **Chebyshev centers, radii, and diameters**: `Matrix.lem_cheball_a` and `Matrix.lem_cheball_b`
  for `L \mathcal{S} R`; `Matrix.th_1_center_and_diam`, `Matrix.th_1_rad`, and
  `Matrix.th_1_unique_common_center` for `\mathcal{Z}_p(\Pi)` (`\Pi \in \pmb{\Pi}_{q,p}^-`); and
  `Matrix.prop_3_7_center_and_diam` and `Matrix.prop_3_7_rad` for `\Theta_L \mathcal{Z}_p(\Pi)
  \Theta_R`.
- **Concrete witnesses**: spectral Chebyshev radius `4 = max {2, 3, 4}` for the 3D ellipsoid
  `Matrix.ellipsoidPi`, a `3 × 1 × 3` rectangular witness (`min p q = 1 < 3 = min l r`) for
  `Matrix.lem_cheball_b`, and non-diagonal coupled center and Frobenius uniqueness on
  `Matrix.coupledPi`.

## Main declarations

- **Truncation-padding and padded singular values**: `truncPad`, `truncPad_def`,
  `truncPad_apply`, `truncPad_self`, `Matrix.singularValuesPad`,
  `Matrix.singularValuesPad_def`, `Matrix.singularValuesPad_apply`,
  `Matrix.singularValuesPad_nonneg`, `Matrix.singularValuesPad_antitone`,
  `Matrix.singularValuesPad_eq_zero_of_min_le`, `Matrix.singularValuesPad_eq_truncPad`,
  `Matrix.singularValuesPad_transpose`.
- **Contraction and QMI image sets**: `Matrix.contractionBall`, `Matrix.contractionBall_def`,
  `Matrix.mem_contractionBall_iff`, `Matrix.mem_contractionBall_iff_l2_opNorm_le_one`,
  `Matrix.zero_mem_contractionBall`, `Matrix.neg_mem_contractionBall`,
  `Matrix.isCompact_contractionBall`, `Matrix.convex_contractionBall`,
  `Matrix.twoSidedContractionSet`, `Matrix.twoSidedContractionSet_def`,
  `Matrix.mem_twoSidedContractionSet_iff`, `Matrix.zero_mem_twoSidedContractionSet`,
  `Matrix.neg_mem_twoSidedContractionSet`, `Matrix.isCompact_twoSidedContractionSet`,
  `Matrix.convex_twoSidedContractionSet`, `Matrix.qmiSet_eq_vadd_twoSidedContractionSet`,
  `Matrix.twoSidedQmiSet`, `Matrix.twoSidedQmiSet_def`, `Matrix.mem_twoSidedQmiSet_iff`,
  `Matrix.twoSidedQmiSet_eq_vadd_twoSidedContractionSet`, `Matrix.isCompact_twoSidedQmiSet`,
  `Matrix.convex_twoSidedQmiSet`.
- **Auxiliary lemmas and outer Chebyshev characterizations**:
  `Matrix.apply_singularValuesPad_mul_mul_le`, `Matrix.lem_maj`, `Matrix.lem_x_sub_x`,
  `Matrix.twoSidedContractionSet_sub_self`, `Matrix.lem_cheball_a`, `Matrix.lem_cheball_b`,
  `Matrix.th_1_center_and_diam`, `Matrix.th_1_rad`, `Matrix.th_1_unique_common_center`,
  `Matrix.prop_3_7_center_and_diam`, `Matrix.prop_3_7_rad`.
- **Concrete witnesses**: `Matrix.chebyshevRadius_opSeminorm_ellipsoidPi`,
  `Matrix.rectThreeOneL`, `Matrix.rectOneThreeR`, `Matrix.rectThreeOneThree_lem_cheball_b_witness`,
  `Matrix.coupledPi_outer_witness`.

## Source correspondence

Corresponds to Section 3 (lines 455–581 and 729–746) of A. Shakouri, H. J. van Waarde, and
M. K. Camlibel, *Chebyshev centers and radii for sets induced by quadratic matrix inequalities*
(`arXiv:2403.05315`, `sn-article.tex`):

- `x_{[k]}` and `\sigma_{[k]}(M)` (Section 2.1): `truncPad`, `Matrix.singularValuesPad`.
- `\label{lem:maj}`: `Matrix.apply_singularValuesPad_mul_mul_le`, `Matrix.lem_maj`.
- `\label{lem:x-x}`: `Matrix.lem_x_sub_x`, `Matrix.twoSidedContractionSet_sub_self`.
- `\label{lem:cheball}` (`\label{lem:cheball-c}`, `\label{lem:cheball-a}`):
  `Matrix.lem_cheball_a`, `Matrix.lem_cheball_b`.
- `\label{th:1}` and `\label{eq:chebcent}`: `Matrix.th_1_center_and_diam`, `Matrix.th_1_rad`,
  `Matrix.th_1_unique_common_center`.
- `\label{prop:3.7}` parts `(1)`–`(3)` (`\label{eq:prop:3.7-1}`, `\label{eq:prop:3.7-2}`,
  `\label{eq:prop:3.7-3}`): `Matrix.prop_3_7_center_and_diam`, `Matrix.prop_3_7_rad`.
- Ellipsoid spectral Chebyshev radius example (line 484):
  `Matrix.chebyshevRadius_opSeminorm_ellipsoidPi`.
-/

@[expose] public section

noncomputable section

open Module Set
open scoped InnerProductSpace MatrixOrder Pointwise

namespace Papers.arxiv_2403_05315

open Metric TauCeti.UnitarilyInvariantSeminorm Matrix

/-! ### 1. Truncation-Padding and Padded Singular Values -/

/-- Truncates or zero-pads `x : Fin n → ℝ` to a vector in `Fin k → ℝ`, returning `x ⟨i, hi⟩` for
`i < n` and `0` for `n ≤ i`. -/
def truncPad (n k : ℕ) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun (i : Fin k) ↦ if hi : (i : ℕ) < n then x ⟨i, hi⟩ else 0

/-- Definitional expansion of `truncPad`. -/
theorem truncPad_def (n k : ℕ) (x : Fin n → ℝ) :
    truncPad n k x = fun (i : Fin k) ↦ if hi : (i : ℕ) < n then x ⟨i, hi⟩ else 0 := rfl

@[simp, grind =]
theorem truncPad_apply (n k : ℕ) (x : Fin n → ℝ) (i : Fin k) :
    truncPad n k x i = if hi : (i : ℕ) < n then x ⟨i, hi⟩ else 0 := rfl

/-- Truncating-padding `x : Fin n → ℝ` to its own length `n` returns `x`. -/
theorem truncPad_self (n : ℕ) (x : Fin n → ℝ) : truncPad n n x = x := by
  ext i
  simp [i.isLt]


/-- Length-`k` vector `\sigma_{[k]}(M)` of ordered singular values of `M : Matrix (Fin m) (Fin n) ℝ`
(truncated when `k ≤ min m n` and padded with trailing zeros when `min m n < k`). -/
def singularValuesPad {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) : Fin k → ℝ :=
  fun (i : Fin k) ↦ M.toEuclideanLin.singularValues i

/-- Definitional expansion of `Matrix.singularValuesPad`. -/
theorem singularValuesPad_def {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    singularValuesPad k M = fun (i : Fin k) ↦ M.toEuclideanLin.singularValues i := rfl

@[simp, grind =]
theorem singularValuesPad_apply {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin k) :
    singularValuesPad k M i = M.toEuclideanLin.singularValues i := rfl

/-- Every coordinate of `Matrix.singularValuesPad k M` is nonnegative. -/
theorem singularValuesPad_nonneg {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin k) :
    0 ≤ singularValuesPad k M i :=
  M.toEuclideanLin.singularValues_nonneg i

/-- `Matrix.singularValuesPad k M` is antitone (nonincreasing). -/
theorem singularValuesPad_antitone {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singularValuesPad k M) :=
  fun _ _ hij ↦ M.toEuclideanLin.singularValues_antitone hij

private lemma singularValues_toEuclideanLin_eq_zero_of_min_le {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : min m n ≤ i) :
    M.toEuclideanLin.singularValues i = 0 := by
  rcases min_le_iff.mp hi with hm | hn
  · exact M.toEuclideanLin.singularValues_of_finrank_le_right
      (by simpa [finrank_euclideanSpace] using hm)
  · exact M.toEuclideanLin.singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hn)

/-- Coordinates of `Matrix.singularValuesPad k M` at indices `min m n ≤ i` vanish. -/
theorem singularValuesPad_eq_zero_of_min_le {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin k} (hi : min m n ≤ i) :
    singularValuesPad k M i = 0 :=
  singularValues_toEuclideanLin_eq_zero_of_min_le M hi

/-- `Matrix.singularValuesPad k M` coincides with `truncPad (min m n) k` applied to the
unpadded singular-value vector `singularValuesPad (min m n) M`. -/
theorem singularValuesPad_eq_truncPad {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    singularValuesPad k M = truncPad (min m n) k (singularValuesPad (min m n) M) := by
  ext i
  rw [truncPad_apply]
  split_ifs with hi
  · rfl
  · exact singularValuesPad_eq_zero_of_min_le M (Nat.le_of_not_lt hi)

/-- Transposing a real matrix preserves `Matrix.singularValuesPad`. -/
@[simp, grind =]
theorem singularValuesPad_transpose {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    singularValuesPad k Mᵀ = singularValuesPad k M := by
  ext i
  simp

/-! ### 2. Contraction Balls, Two-Sided Contraction Sets, and Two-Sided QMI Sets -/

/-- The closed Euclidean contraction ball `{S : Matrix (Fin p) (Fin q) ℝ | S * Sᵀ ≤ 1}`. -/
def contractionBall (p q : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ) :=
  {S | S * Sᵀ ≤ 1}

/-- Definitional expansion of `Matrix.contractionBall`. -/
theorem contractionBall_def (p q : ℕ) :
    contractionBall p q = {S | S * Sᵀ ≤ 1} := rfl

@[simp, grind =]
theorem mem_contractionBall_iff {p q : ℕ} {S : Matrix (Fin p) (Fin q) ℝ} :
    S ∈ contractionBall p q ↔ S * Sᵀ ≤ 1 := Iff.rfl

open scoped Matrix.Norms.L2Operator in
/-- A matrix belongs to `Matrix.contractionBall p q` if and only if its Euclidean operator norm is
at most `1`. -/
theorem mem_contractionBall_iff_l2_opNorm_le_one {p q : ℕ} {S : Matrix (Fin p) (Fin q) ℝ} :
    S ∈ contractionBall p q ↔ ‖S‖ ≤ 1 :=
  (l2_opNorm_le_one_iff_mul_transpose_le_one S).symm

private lemma contractionBall_eq_seminormClosedBall (p q : ℕ) :
    contractionBall p q = Metric.seminormClosedBall (opSeminorm p q) 0 1 := by
  open scoped Matrix.Norms.L2Operator in
  ext S
  rw [mem_contractionBall_iff_l2_opNorm_le_one, Metric.mem_seminormClosedBall, sub_zero,
    opSeminorm_apply]

/-- The zero matrix belongs to `Matrix.contractionBall p q`. -/
theorem zero_mem_contractionBall (p q : ℕ) :
    (0 : Matrix (Fin p) (Fin q) ℝ) ∈ contractionBall p q := by
  rw [contractionBall_eq_seminormClosedBall]
  exact Metric.self_mem_seminormClosedBall (opSeminorm p q) 0 zero_le_one

/-- `Matrix.contractionBall p q` is symmetric under negation. -/
theorem neg_mem_contractionBall {p q : ℕ} {S : Matrix (Fin p) (Fin q) ℝ}
    (hS : S ∈ contractionBall p q) :
    -S ∈ contractionBall p q := by
  rw [contractionBall_eq_seminormClosedBall, Metric.mem_seminormClosedBall, sub_zero] at hS ⊢
  rwa [map_neg_eq_map]

/-- `Matrix.contractionBall p q` is compact in `Matrix (Fin p) (Fin q) ℝ`. -/
theorem isCompact_contractionBall (p q : ℕ) : IsCompact (contractionBall p q) := by
  rw [contractionBall_eq_seminormClosedBall]
  exact Metric.isCompact_seminormClosedBall (opSeminorm p q) (fun _ ↦ opSeminorm_eq_zero_iff.mp) 0 1

/-- `Matrix.contractionBall p q` is convex over `ℝ`. -/
theorem convex_contractionBall (p q : ℕ) : Convex ℝ (contractionBall p q) := by
  rw [contractionBall_eq_seminormClosedBall]
  exact Metric.convex_seminormClosedBall (opSeminorm p q) 0 1

private def twoSidedMulLinearMap {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] Matrix (Fin l) (Fin r) ℝ where
  toFun S := L * S * R
  map_add' S₁ S₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c S := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The two-sided linear image `L \mathcal{S} R = \{L * S * R : S * Sᵀ ≤ 1\}` of the Euclidean
contraction ball. -/
def twoSidedContractionSet {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) : Set (Matrix (Fin l) (Fin r) ℝ) :=
  (fun S ↦ L * S * R) '' contractionBall p q

/-- Definitional expansion of `Matrix.twoSidedContractionSet`. -/
theorem twoSidedContractionSet_def {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    twoSidedContractionSet L R = (fun S ↦ L * S * R) '' contractionBall p q := rfl

@[simp, grind =]
theorem mem_twoSidedContractionSet_iff {l p q r : ℕ} {L : Matrix (Fin l) (Fin p) ℝ}
    {R : Matrix (Fin q) (Fin r) ℝ} {X : Matrix (Fin l) (Fin r) ℝ} :
    X ∈ twoSidedContractionSet L R ↔ ∃ S ∈ contractionBall p q, L * S * R = X := Iff.rfl

/-- The zero matrix belongs to `Matrix.twoSidedContractionSet L R`. -/
theorem zero_mem_twoSidedContractionSet {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    (0 : Matrix (Fin l) (Fin r) ℝ) ∈ twoSidedContractionSet L R :=
  ⟨0, zero_mem_contractionBall p q, by simp⟩

/-- `Matrix.twoSidedContractionSet L R` is symmetric under negation. -/
theorem neg_mem_twoSidedContractionSet {l p q r : ℕ} {L : Matrix (Fin l) (Fin p) ℝ}
    {R : Matrix (Fin q) (Fin r) ℝ} {X : Matrix (Fin l) (Fin r) ℝ}
    (hX : X ∈ twoSidedContractionSet L R) :
    -X ∈ twoSidedContractionSet L R := by
  obtain ⟨S, hS, rfl⟩ := mem_twoSidedContractionSet_iff.mp hX
  exact ⟨-S, neg_mem_contractionBall hS, by simp⟩

/-- `Matrix.twoSidedContractionSet L R` is compact in `Matrix (Fin l) (Fin r) ℝ`. -/
theorem isCompact_twoSidedContractionSet {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    IsCompact (twoSidedContractionSet L R) :=
  (isCompact_contractionBall p q).image
    (twoSidedMulLinearMap L R).continuous_of_finiteDimensional

/-- `Matrix.twoSidedContractionSet L R` is convex over `ℝ`. -/
theorem convex_twoSidedContractionSet {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    Convex ℝ (twoSidedContractionSet L R) :=
  (convex_contractionBall p q).linear_image (twoSidedMulLinearMap L R)

/-- For `M ∈ Matrix.PiSetStrict q p`, `Matrix.qmiSet q p M` decomposes as the translate by
`Matrix.qmiCenter M` of `Matrix.twoSidedContractionSet ((-M₂₂)⁻¹/²) ((M|M₂₂)¹/²)`. -/
theorem qmiSet_eq_vadd_twoSidedContractionSet {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    qmiSet q p M =
      qmiCenter M +ᵥ
        twoSidedContractionSet (CFC.sqrt (-M.toBlocks₂₂))⁻¹ (CFC.sqrt (schurComplement₂₂ M)) := by
  rw [qmiSet_eq_vadd_contraction_image hM, twoSidedContractionSet_def, contractionBall_def]

/-- The two-sided linear image `\Theta_L \mathcal{Z}_p(M) \Theta_R` of `Matrix.qmiSet q p M`. -/
def twoSidedQmiSet {q p l r : ℕ} (ΘL : Matrix (Fin l) (Fin p) ℝ)
    (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    Set (Matrix (Fin l) (Fin r) ℝ) :=
  (fun Z ↦ ΘL * Z * ΘR) '' qmiSet q p M

/-- Definitional expansion of `Matrix.twoSidedQmiSet`. -/
theorem twoSidedQmiSet_def {q p l r : ℕ} (ΘL : Matrix (Fin l) (Fin p) ℝ)
    (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    twoSidedQmiSet ΘL M ΘR = (fun Z ↦ ΘL * Z * ΘR) '' qmiSet q p M := rfl

@[simp, grind =]
theorem mem_twoSidedQmiSet_iff {q p l r : ℕ} {ΘL : Matrix (Fin l) (Fin p) ℝ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} {ΘR : Matrix (Fin q) (Fin r) ℝ}
    {Y : Matrix (Fin l) (Fin r) ℝ} :
    Y ∈ twoSidedQmiSet ΘL M ΘR ↔ ∃ Z ∈ qmiSet q p M, ΘL * Z * ΘR = Y := Iff.rfl

/-- For `M ∈ Matrix.PiSetStrict q p`, `Matrix.twoSidedQmiSet ΘL M ΘR` equals the translate by
`ΘL * qmiCenter M * ΘR` of the two-sided contraction set with outer factors
`ΘL * (CFC.sqrt (-M₂₂))⁻¹` and `CFC.sqrt (M|M₂₂) * ΘR`. -/
theorem twoSidedQmiSet_eq_vadd_twoSidedContractionSet {q p l r : ℕ}
    (ΘL : Matrix (Fin l) (Fin p) ℝ) {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSetStrict q p) (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    twoSidedQmiSet ΘL M ΘR =
      (ΘL * qmiCenter M * ΘR) +ᵥ
        twoSidedContractionSet (ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹)
          (CFC.sqrt (schurComplement₂₂ M) * ΘR) := by
  ext Y
  simp only [mem_twoSidedQmiSet_iff, Set.mem_vadd_set, vadd_eq_add, mem_twoSidedContractionSet_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨S, hS, rfl⟩ := (prop_qmi_c hM Z).mp hZ
    refine ⟨_, ⟨S, hS, rfl⟩, ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    refine ⟨qmiCenter M + (CFC.sqrt (-M.toBlocks₂₂))⁻¹ * S * CFC.sqrt (schurComplement₂₂ M),
      (prop_qmi_c hM _).mpr ⟨S, hS, rfl⟩, ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- For `M ∈ Matrix.PiSetStrict q p`, `Matrix.twoSidedQmiSet ΘL M ΘR` is compact. -/
theorem isCompact_twoSidedQmiSet {q p l r : ℕ} (ΘL : Matrix (Fin l) (Fin p) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    IsCompact (twoSidedQmiSet ΘL M ΘR) :=
  (isCompact_qmiSet hM).image (twoSidedMulLinearMap ΘL ΘR).continuous_of_finiteDimensional

/-- For `M ∈ Matrix.PiSet q p`, `Matrix.twoSidedQmiSet ΘL M ΘR` is convex over `ℝ`. -/
theorem convex_twoSidedQmiSet {q p l r : ℕ} (ΘL : Matrix (Fin l) (Fin p) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p)
    (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    Convex ℝ (twoSidedQmiSet ΘL M ΘR) :=
  (prop_qmi_a hM).2.linear_image (twoSidedMulLinearMap ΘL ΘR)

/-! ### 3. Auxiliary Lemmas: Triple-Product Majorization, Difference Set, and Contraction Radii -/

/-- For any `k : ℕ` and any symmetric gauge `g` on `Fin k → ℝ`, the length-`k` padded singular
values of `L * S * R` satisfy `g (σ_{[k]}(L * S * R)) ≤ g (σ_{[k]}(L) * σ_{[k]}(S) * σ_{[k]}(R))`.
-/
theorem apply_singularValuesPad_mul_mul_le {l p q r k : ℕ}
    {g : Seminorm ℝ (Fin k → ℝ)} (hg : g.IsSymmetricGauge)
    (L : Matrix (Fin l) (Fin p) ℝ) (S : Matrix (Fin p) (Fin q) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    g (singularValuesPad k (L * S * R)) ≤
      g (singularValuesPad k L * singularValuesPad k S * singularValuesPad k R) :=
  hg.apply_singularValues_mul_mul_le L S R

/-- Symmetric gauge upper bound on the `min l r` padded singular values of a triple matrix product
`L * S * R`. -/
theorem lem_maj {l p q r : ℕ}
    {g : Seminorm ℝ (Fin (min l r) → ℝ)} (hg : g.IsSymmetricGauge)
    (L : Matrix (Fin l) (Fin p) ℝ) (S : Matrix (Fin p) (Fin q) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    g (singularValuesPad (min l r) (L * S * R)) ≤
      g (singularValuesPad (min l r) L * singularValuesPad (min l r) S *
        singularValuesPad (min l r) R) :=
  apply_singularValuesPad_mul_mul_le hg L S R

/-- The Minkowski difference of the Euclidean contraction ball with itself equals twice the
contraction ball: `contractionBall n m - contractionBall n m = (2 : ℝ) • contractionBall n m`. -/
theorem lem_x_sub_x (n m : ℕ) :
    contractionBall n m - contractionBall n m = (2 : ℝ) • contractionBall n m := by
  ext Z
  simp only [Set.mem_sub, Set.mem_smul_set]
  constructor
  · rintro ⟨X, hX, Y, hY, rfl⟩
    have hX_blk :
        (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ
          (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
      (posSemidef_fromBlocks_one_iff_mul_transpose_le_one X).mpr (mem_contractionBall_iff.mp hX)
    have hY_blk :
        (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-Y) (-Y)ᵀ
          (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
      (posSemidef_fromBlocks_one_iff_mul_transpose_le_one (-Y)).mpr
        (mem_contractionBall_iff.mp (neg_mem_contractionBall hY))
    have havg : ((1 / 2 : ℝ) • (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ 1 +
        fromBlocks 1 (-Y) (-Y)ᵀ 1)).PosSemidef :=
      (hX_blk.add hY_blk).smul (by positivity)
    have hblk_eq :
        (1 / 2 : ℝ) • (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ 1 +
          fromBlocks 1 (-Y) (-Y)ᵀ 1) =
        fromBlocks 1 ((1 / 2 : ℝ) • (X - Y)) ((1 / 2 : ℝ) • (X - Y))ᵀ 1 := by
      rw [fromBlocks_add, fromBlocks_smul, transpose_smul, transpose_sub, transpose_neg,
        ← sub_eq_add_neg, ← sub_eq_add_neg]
      have hhalf : (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + 1) = 1 := by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      have hhalf' : (1 / 2 : ℝ) • ((1 : Matrix (Fin m) (Fin m) ℝ) + 1) = 1 := by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [hhalf, hhalf']
    rw [hblk_eq] at havg
    refine ⟨(1 / 2 : ℝ) • (X - Y), mem_contractionBall_iff.mpr
      ((posSemidef_fromBlocks_one_iff_mul_transpose_le_one _).mp havg), ?_⟩
    module
  · rintro ⟨X, hX, rfl⟩
    refine ⟨X, hX, -X, neg_mem_contractionBall hX, ?_⟩
    module

/-- The Minkowski difference of `Matrix.twoSidedContractionSet L R` with itself equals twice
`Matrix.twoSidedContractionSet L R`. -/
theorem twoSidedContractionSet_sub_self {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    twoSidedContractionSet L R - twoSidedContractionSet L R =
      (2 : ℝ) • twoSidedContractionSet L R := by
  let φ := twoSidedMulLinearMap L R
  have himg_sub : (φ '' contractionBall p q) - (φ '' contractionBall p q) =
      φ '' (contractionBall p q - contractionBall p q) := by
    ext X
    simp only [Set.mem_sub, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨S₁, hS₁, rfl⟩, _, ⟨S₂, hS₂, rfl⟩, rfl⟩
      exact ⟨S₁ - S₂, ⟨S₁, hS₁, S₂, hS₂, rfl⟩, map_sub φ S₁ S₂⟩
    · rintro ⟨_, ⟨S₁, hS₁, S₂, hS₂, rfl⟩, rfl⟩
      exact ⟨φ S₁, ⟨S₁, hS₁, rfl⟩, φ S₂, ⟨S₂, hS₂, rfl⟩, (map_sub φ S₁ S₂).symm⟩
  have himg_smul : φ '' ((2 : ℝ) • contractionBall p q) =
      (2 : ℝ) • (φ '' contractionBall p q) := by
    ext X
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨φ S, ⟨S, hS, rfl⟩, (map_smul φ (2 : ℝ) S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨(2 : ℝ) • S, ⟨S, hS, rfl⟩, map_smul φ (2 : ℝ) S⟩
  change (φ '' contractionBall p q) - (φ '' contractionBall p q) =
    (2 : ℝ) • (φ '' contractionBall p q)
  rw [himg_sub, lem_x_sub_x, himg_smul]

/-- For any seminorm `N` on `Matrix (Fin l) (Fin r) ℝ`, `0` is a Chebyshev center of
`Matrix.twoSidedContractionSet L R`, the Chebyshev radius equals the eccentricity about `0`, and
the diameter equals twice the Chebyshev radius. -/
theorem lem_cheball_a {l p q r : ℕ} (N : Seminorm ℝ (Matrix (Fin l) (Fin r) ℝ))
    (L : Matrix (Fin l) (Fin p) ℝ) (R : Matrix (Fin q) (Fin r) ℝ) :
    (0 : Matrix (Fin l) (Fin r) ℝ) ∈ Metric.chebyshevCenters N (twoSidedContractionSet L R) ∧
      Metric.seminormChebyshevRadius N (twoSidedContractionSet L R) =
        Metric.seminormEccentricity N (twoSidedContractionSet L R) 0 ∧
      Metric.seminormDiam N (twoSidedContractionSet L R) =
        2 * Metric.seminormChebyshevRadius N (twoSidedContractionSet L R) := by
  have hne : (twoSidedContractionSet L R).Nonempty := ⟨0, zero_mem_twoSidedContractionSet L R⟩
  have hcomp : IsCompact (twoSidedContractionSet L R) := isCompact_twoSidedContractionSet L R
  have hneg : ∀ X ∈ twoSidedContractionSet L R, -X ∈ twoSidedContractionSet L R :=
    fun _ ↦ neg_mem_twoSidedContractionSet
  exact ⟨Metric.zero_mem_chebyshevCenters_of_neg_mem N hne hcomp hneg,
    Metric.seminormChebyshevRadius_eq_seminormEccentricity_zero_of_neg_mem N hne hcomp hneg,
    Metric.seminormDiam_eq_two_mul_seminormChebyshevRadius_of_neg_mem N hne hcomp hneg⟩

private lemma singularValuesPad_le_one_of_mem_contractionBall {p q : ℕ} (k : ℕ)
    {S : Matrix (Fin p) (Fin q) ℝ} (hS : S ∈ contractionBall p q) (i : Fin k) :
    singularValuesPad k S i ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm : ‖S‖ ≤ 1 := mem_contractionBall_iff_l2_opNorm_le_one.mp hS
  rw [singularValuesPad_apply]
  calc S.toEuclideanLin.singularValues i
      ≤ S.toEuclideanLin.singularValues 0 :=
        S.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
    _ = ‖S.toEuclideanLin.toContinuousLinearMap‖ :=
        S.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero.symm
    _ = ‖S‖ := by rw [l2_opNorm_def]; rfl
    _ ≤ 1 := hnorm

private def rectDiag (p q : ℕ) (f : ℕ → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then f i.1 else 0

private lemma rectDiag_mul (p q r : ℕ) (f g : ℕ → ℝ) :
    rectDiag p q f * rectDiag q r g =
      rectDiag p r (fun t ↦ if t < q then f t * g t else 0) := by
  ext i j
  rw [Matrix.mul_apply]
  dsimp only [rectDiag, Matrix.of_apply]
  by_cases hij : i.1 = j.1
  · by_cases hjq : j.1 < q
    · simp only [hij, ↓reduceIte, hjq]
      rw [Finset.sum_eq_single ⟨j.1, hjq⟩]
      · simp
      · intro b _ hb
        have hne : j.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
        simp [hne]
      · exact fun hb ↦ absurd (Finset.mem_univ _) hb
    · simp only [hij, ↓reduceIte, hjq]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [show j.1 ≠ b.1 from fun h ↦ hjq (h ▸ b.2)]
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ ↦ by
      by_cases hib : i.1 = b.1
      · simp [show b.1 ≠ j.1 from fun h ↦ hij (hib.trans h)]
      · simp [hib]

private lemma sigmaMatrix_eq_rectDiag {m n : ℕ} {D : FullSVD m n} {M : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD M) :
    D.sigmaMatrix = rectDiag m n (fun t ↦ M.toEuclideanLin.singularValues t) := by
  ext i j
  simp only [FullSVD.sigmaMatrix_apply, rectDiag, Matrix.of_apply]
  split_ifs with hij
  · exact hD.singularValues_eq ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
  · rfl

private def truncatedContractionDiag (p q k : ℕ) : Matrix (Fin p) (Fin q) ℝ :=
  rectDiag p q (fun t ↦ if t < min k (min p q) then 1 else 0)

private lemma truncatedContractionDiag_mul_transpose_le_one (p q k : ℕ) :
    truncatedContractionDiag p q k * (truncatedContractionDiag p q k)ᵀ ≤ 1 := by
  have htr : (truncatedContractionDiag p q k)ᵀ =
      rectDiag q p (fun t ↦ if t < min k (min p q) then 1 else 0) := by
    ext j i
    simp only [truncatedContractionDiag, rectDiag, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i.1 = j.1
    · simp [h]
    · simp [h, Ne.symm h]
  have hdiff : (1 : Matrix (Fin p) (Fin p) ℝ) -
      truncatedContractionDiag p q k * (truncatedContractionDiag p q k)ᵀ =
      Matrix.diagonal (fun i : Fin p ↦
        1 - if i.1 < q then (if i.1 < min k (min p q) then (1 : ℝ) else 0) *
          (if i.1 < min k (min p q) then 1 else 0) else 0) := by
    rw [htr, truncatedContractionDiag, rectDiag_mul]
    ext i₁ i₂
    by_cases h12 : i₁ = i₂
    · subst h12
      simp [rectDiag]
    · have hne : i₁.1 ≠ i₂.1 := fun h ↦ h12 (Fin.ext h)
      simp [rectDiag, h12, hne]
  rw [Matrix.le_iff, hdiff]
  refine PosSemidef.diagonal fun i ↦ ?_
  split_ifs <;> norm_num

private lemma orthogonal_mul_truncatedContractionDiag_mem_contractionBall {p q : ℕ} (k : ℕ)
    {VL : Matrix (Fin p) (Fin p) ℝ} (hVL : VL ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    {UR : Matrix (Fin q) (Fin q) ℝ} (hUR : UR ∈ Matrix.orthogonalGroup (Fin q) ℝ) :
    VL * truncatedContractionDiag p q k * URᵀ ∈ contractionBall p q := by
  let sigS := truncatedContractionDiag p q k
  have hUR_gram : URᵀ * UR = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hUR
  have hVL_gram : VL * VLᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hVL
  rw [mem_contractionBall_iff]
  have hprod :
      (VL * sigS * URᵀ) * (VL * sigS * URᵀ)ᵀ = VL * (sigS * sigSᵀ) * VLᵀ := by
    calc (VL * sigS * URᵀ) * (VL * sigS * URᵀ)ᵀ
        = VL * sigS * (URᵀ * UR) * sigSᵀ * VLᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = VL * (sigS * sigSᵀ) * VLᵀ := by
            rw [hUR_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.le_iff, hprod]
  have hdiff : (1 : Matrix (Fin p) (Fin p) ℝ) - VL * (sigS * sigSᵀ) * VLᵀ =
      (VLᵀ)ᵀ * (1 - sigS * sigSᵀ) * VLᵀ := by
    rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVL_gram]
  have hpsd := Matrix.le_iff.mp (truncatedContractionDiag_mul_transpose_le_one p q k)
  rw [hdiff]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hpsd.conjTranspose_mul_mul_same VLᵀ

private lemma sigmaMatrix_mul_truncatedContractionDiag_mul_sigmaMatrix {l p q r : ℕ}
    {DL : FullSVD l p} {L : Matrix (Fin l) (Fin p) ℝ} (hDL : DL.IsFullSVD L)
    {DR : FullSVD q r} {R : Matrix (Fin q) (Fin r) ℝ} (hDR : DR.IsFullSVD R) :
    DL.sigmaMatrix * truncatedContractionDiag p q (min l r) * DR.sigmaMatrix =
      (FullSVD.mk DL.U (singularValuesPad (min l r) L * singularValuesPad (min l r) R)
        DR.V).sigmaMatrix := by
  rw [sigmaMatrix_eq_rectDiag hDL, sigmaMatrix_eq_rectDiag hDR, truncatedContractionDiag,
    rectDiag_mul, rectDiag_mul]
  ext a d
  simp only [rectDiag, Matrix.of_apply, FullSVD.sigmaMatrix_apply, Pi.mul_apply,
    singularValuesPad_apply]
  by_cases had : a.1 = d.1
  · have hdl : d.1 < l := had ▸ a.2
    simp only [had, ↓reduceIte, ↓reduceDIte]
    by_cases hdq : d.1 < q
    · by_cases hdp : d.1 < p
      · simp [hdq, hdp, hdl]
      · have hp_le : p ≤ d.1 := Nat.le_of_not_lt hdp
        simp [hdq, hdp, singularValues_toEuclideanLin_eq_zero_of_min_le L
          ((min_le_right l p).trans hp_le)]
    · have hq_le : q ≤ d.1 := Nat.le_of_not_lt hdq
      simp [hdq, singularValues_toEuclideanLin_eq_zero_of_min_le R
        ((min_le_left q r).trans hq_le)]
  · simp [had]

/-- For any unitarily invariant seminorm `N` on `l × r` real matrices and any
`L : Matrix (Fin l) (Fin p) ℝ`, `R : Matrix (Fin q) (Fin r) ℝ`, the Chebyshev radius of
`Matrix.twoSidedContractionSet L R` equals
`matrixGauge N (singularValuesPad (min l r) L * singularValuesPad (min l r) R)`. -/
theorem lem_cheball_b {l p q r : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin l)))
    (L : Matrix (Fin l) (Fin p) ℝ) (R : Matrix (Fin q) (Fin r) ℝ) :
    Metric.seminormChebyshevRadius N.toMatrixSeminorm (twoSidedContractionSet L R) =
      matrixGauge N (singularValuesPad (min l r) L * singularValuesPad (min l r) R) := by
  let w : Fin (min l r) → ℝ := singularValuesPad (min l r) L * singularValuesPad (min l r) R
  have hne : (twoSidedContractionSet L R).Nonempty := ⟨0, zero_mem_twoSidedContractionSet L R⟩
  have hcomp : IsCompact (twoSidedContractionSet L R) := isCompact_twoSidedContractionSet L R
  rw [(lem_cheball_a N.toMatrixSeminorm L R).2.1]
  refine le_antisymm ?_ ?_
  · refine Metric.seminormEccentricity_le N.toMatrixSeminorm hne fun X hX ↦ ?_
    obtain ⟨S, hS, rfl⟩ := mem_twoSidedContractionSet_iff.mp hX
    rw [zero_sub, map_neg_eq_map,
      toMatrixSeminorm_eq_matrixGauge_singularValues N]
    refine (lem_maj (isSymmetricGauge_matrixGauge N) L S R).trans ?_
    refine (isSymmetricGauge_matrixGauge N).apply_le_of_abs_le fun i ↦ ?_
    have hLi : 0 ≤ singularValuesPad (min l r) L i := singularValuesPad_nonneg (min l r) L i
    have hSi : 0 ≤ singularValuesPad (min l r) S i := singularValuesPad_nonneg (min l r) S i
    have hRi : 0 ≤ singularValuesPad (min l r) R i := singularValuesPad_nonneg (min l r) R i
    have hSi1 : singularValuesPad (min l r) S i ≤ 1 :=
      singularValuesPad_le_one_of_mem_contractionBall (min l r) hS i
    rw [Pi.abs_apply, Pi.abs_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      abs_of_nonneg (mul_nonneg (mul_nonneg hLi hSi) hRi),
      abs_of_nonneg (mul_nonneg hLi hRi)]
    calc singularValuesPad (min l r) L i * singularValuesPad (min l r) S i *
          singularValuesPad (min l r) R i
        ≤ singularValuesPad (min l r) L i * 1 * singularValuesPad (min l r) R i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSi1 hLi) hRi
      _ = singularValuesPad (min l r) L i * singularValuesPad (min l r) R i := by rw [mul_one]
  · let DL := canonicalFullSVD L
    have hDL : DL.IsFullSVD L := isFullSVD_canonicalFullSVD L
    let DR := canonicalFullSVD R
    have hDR : DR.IsFullSVD R := isFullSVD_canonicalFullSVD R
    let sigS := truncatedContractionDiag p q (min l r)
    let S₀ : Matrix (Fin p) (Fin q) ℝ := DL.V * sigS * DR.Uᵀ
    have hS₀ : S₀ ∈ contractionBall p q :=
      orthogonal_mul_truncatedContractionDiag_mem_contractionBall (min l r) hDL.2.1 hDR.1
    have hX₀ : L * S₀ * R ∈ twoSidedContractionSet L R := ⟨S₀, hS₀, rfl⟩
    let D₀ : FullSVD l r := ⟨DL.U, w, DR.V⟩
    have hD₀ : D₀.IsFullSVD (L * S₀ * R) := by
      have hVL : DL.Vᵀ * DL.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hDL.2.1
      have hUR : DR.Uᵀ * DR.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hDR.1
      refine ⟨hDL.1, hDR.2.1,
        fun i ↦ mul_nonneg (singularValuesPad_nonneg _ L i) (singularValuesPad_nonneg _ R i),
        fun i j hij ↦ mul_le_mul (singularValuesPad_antitone _ L hij)
          (singularValuesPad_antitone _ R hij) (singularValuesPad_nonneg _ R j)
          (singularValuesPad_nonneg _ L i), ?_⟩
      calc L * S₀ * R
          = (DL.U * DL.sigmaMatrix * DL.Vᵀ) * (DL.V * sigS * DR.Uᵀ) *
              (DR.U * DR.sigmaMatrix * DR.Vᵀ) := by
              conv_lhs => rw [hDL.2.2.2.2, hDR.2.2.2.2, FullSVD.eval_def, FullSVD.eval_def]
        _ = DL.U * DL.sigmaMatrix * (DL.Vᵀ * DL.V) * sigS * (DR.Uᵀ * DR.U) *
              DR.sigmaMatrix * DR.Vᵀ := by simp only [Matrix.mul_assoc]
        _ = DL.U * (DL.sigmaMatrix * sigS * DR.sigmaMatrix) * DR.Vᵀ := by
              rw [hVL, hUR, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D₀.eval := by
              rw [FullSVD.eval_def,
                sigmaMatrix_mul_truncatedContractionDiag_mul_sigmaMatrix hDL hDR]
    have hnorm_eq : N.toMatrixSeminorm (0 - (L * S₀ * R)) = matrixGauge N w := by
      rw [zero_sub, map_neg_eq_map, toMatrixSeminorm_eq_matrixGauge_singularValues N]
      congr 1
      ext i
      exact (hD₀.singularValues_eq i).symm
    rw [← hnorm_eq]
    exact Metric.apply_sub_le_seminormEccentricity N.toMatrixSeminorm hcomp 0 hX₀

/-! ### 4. Main Outer Approximation Theorems for QMI-Induced Sets and Two-Sided Images -/

/-- For `M ∈ Matrix.PiSetStrict q p` and any seminorm `N` on `Matrix (Fin p) (Fin q) ℝ`,
`Matrix.qmiCenter M` is a Chebyshev center of `Matrix.qmiSet q p M` and the diameter equals twice
the Chebyshev radius. -/
theorem th_1_center_and_diam {q p : ℕ} (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ))
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    qmiCenter M ∈ Metric.chebyshevCenters N (qmiSet q p M) ∧
      Metric.seminormDiam N (qmiSet q p M) =
        2 * Metric.seminormChebyshevRadius N (qmiSet q p M) := by
  have hcheb := lem_cheball_a N (CFC.sqrt (-M.toBlocks₂₂))⁻¹ (CFC.sqrt (schurComplement₂₂ M))
  rw [qmiSet_eq_vadd_twoSidedContractionSet hM, Metric.chebyshevCenters_vadd,
    Metric.seminormDiam_vadd, Metric.seminormChebyshevRadius_vadd]
  exact ⟨⟨0, hcheb.1, add_zero (qmiCenter M)⟩, hcheb.2.2⟩

/-- For `M ∈ Matrix.PiSetStrict q p` and any unitarily invariant seminorm `N` on `p × q` real
matrices, the Chebyshev radius of `Matrix.qmiSet q p M` equals
`matrixGauge N (σ_{[k]}((-M₂₂)⁻¹/²) * σ_{[k]}((M|M₂₂)¹/²))` with `k = min p q`. -/
theorem th_1_rad {q p : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)))
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    Metric.seminormChebyshevRadius N.toMatrixSeminorm (qmiSet q p M) =
      matrixGauge N
        (singularValuesPad (min p q) (CFC.sqrt (-M.toBlocks₂₂))⁻¹ *
          singularValuesPad (min p q) (CFC.sqrt (schurComplement₂₂ M))) := by
  rw [qmiSet_eq_vadd_twoSidedContractionSet hM, Metric.seminormChebyshevRadius_vadd, lem_cheball_b]

/-- For `M ∈ Matrix.PiSetStrict q p`, `Matrix.qmiCenter M` is the unique Frobenius Chebyshev center
of `Matrix.qmiSet q p M` and the unique common Chebyshev center across all unitarily invariant
matrix norms. -/
theorem th_1_unique_common_center {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    Metric.chebyshevCenters (frobeniusSeminorm p q) (qmiSet q p M) = {qmiCenter M} ∧
      (⋂ N ∈ {N : TauCeti.UnitarilyInvariantSeminorm ℝ
          (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) |
          ∀ A, N.toMatrixSeminorm A = 0 → A = 0},
        Metric.chebyshevCenters N.toMatrixSeminorm (qmiSet q p M)) = {qmiCenter M} := by
  have hX : (qmiSet q p M).Nonempty := ⟨qmiCenter M, qmiCenter_mem_qmiSet hM⟩
  have hcomp : IsCompact (qmiSet q p M) := isCompact_qmiSet hM
  obtain ⟨_, _, huniq⟩ := unique_chebyshevCenter_frobenius hX hcomp
  have hc_frob : qmiCenter M ∈ Metric.chebyshevCenters (frobeniusSeminorm p q) (qmiSet q p M) :=
    (th_1_center_and_diam (frobeniusSeminorm p q) hM).1
  have hfrob_set :
      Metric.chebyshevCenters (frobeniusSeminorm p q) (qmiSet q p M) = {qmiCenter M} := by
    ext C
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hC ↦ (huniq C hC).trans (huniq (qmiCenter M) hc_frob).symm,
      fun hC ↦ hC ▸ hc_frob⟩
  refine ⟨hfrob_set, ?_⟩
  ext C
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hC
    let NF := TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))
    have hNF_pos : ∀ A : Matrix (Fin p) (Fin q) ℝ, NF.toMatrixSeminorm A = 0 → A = 0 := by
      intro A hA
      rw [← frobeniusSeminorm_def, frobeniusSeminorm_eq_zero_iff] at hA
      exact hA
    have hCF : C ∈ Metric.chebyshevCenters (frobeniusSeminorm p q) (qmiSet q p M) := by
      rw [frobeniusSeminorm_def]
      exact hC NF hNF_pos
    rwa [hfrob_set, Set.mem_singleton_iff] at hCF
  · rintro rfl N _
    exact (th_1_center_and_diam N.toMatrixSeminorm hM).1

/-- For `M ∈ Matrix.PiSetStrict q p` and any seminorm `N` on `Matrix (Fin l) (Fin r) ℝ`,
`ΘL * qmiCenter M * ΘR` is a Chebyshev center of `Matrix.twoSidedQmiSet ΘL M ΘR` and the diameter
equals twice the Chebyshev radius. -/
theorem prop_3_7_center_and_diam {q p l r : ℕ} (N : Seminorm ℝ (Matrix (Fin l) (Fin r) ℝ))
    (ΘL : Matrix (Fin l) (Fin p) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    ΘL * qmiCenter M * ΘR ∈ Metric.chebyshevCenters N (twoSidedQmiSet ΘL M ΘR) ∧
      Metric.seminormDiam N (twoSidedQmiSet ΘL M ΘR) =
        2 * Metric.seminormChebyshevRadius N (twoSidedQmiSet ΘL M ΘR) := by
  have hcheb := lem_cheball_a N (ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹)
    (CFC.sqrt (schurComplement₂₂ M) * ΘR)
  rw [twoSidedQmiSet_eq_vadd_twoSidedContractionSet ΘL hM ΘR, Metric.chebyshevCenters_vadd,
    Metric.seminormDiam_vadd, Metric.seminormChebyshevRadius_vadd]
  exact ⟨⟨0, hcheb.1, add_zero (ΘL * qmiCenter M * ΘR)⟩, hcheb.2.2⟩

/-- For `M ∈ Matrix.PiSetStrict q p` and any unitarily invariant seminorm `N` on `l × r` real
matrices, the Chebyshev radius of `Matrix.twoSidedQmiSet ΘL M ΘR` equals
`matrixGauge N (σ_{[k]}(ΘL * (-M₂₂)⁻¹/²) * σ_{[k]}((M|M₂₂)¹/² * ΘR))` with `k = min l r`. -/
theorem prop_3_7_rad {q p l r : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin l)))
    (ΘL : Matrix (Fin l) (Fin p) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    Metric.seminormChebyshevRadius N.toMatrixSeminorm (twoSidedQmiSet ΘL M ΘR) =
      matrixGauge N
        (singularValuesPad (min l r) (ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹) *
          singularValuesPad (min l r) (CFC.sqrt (schurComplement₂₂ M) * ΘR)) := by
  rw [twoSidedQmiSet_eq_vadd_twoSidedContractionSet ΘL hM ΘR, Metric.seminormChebyshevRadius_vadd,
    lem_cheball_b]

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma frobeniusSeminorm_eq_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSeminorm m n A = √(∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  have hD := isOrderedThinSVD_canonicalThinSVD A
  rw [frobeniusSeminorm_def,
    toMatrixSeminorm_eq_matrixGauge_singularValues,
    matrixGauge_frobenius_apply]
  congr 1
  rw [← hD.1.sum_sq_eq_sum_sq_entries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hD.singularValues_eq k]

/-- For the 3D ellipsoid QMI `Matrix.ellipsoidPi` (`z₀² / 4 + z₁² / 9 + z₂² / 16 ≤ 1` with
semi-axes `2, 3, 4`), `0` is a spectral Chebyshev center, the spectral Chebyshev radius equals the
largest semi-axis `4 = max 2 (max 3 4)`, and the spectral diameter equals `8`. -/
theorem chebyshevRadius_opSeminorm_ellipsoidPi :
    (0 : Matrix (Fin 3) (Fin 1) ℝ) ∈
        Metric.chebyshevCenters (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) ∧
      Metric.seminormChebyshevRadius (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) = 4 ∧
      Metric.seminormChebyshevRadius (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) = max 2 (max 3 4) ∧
      Metric.seminormDiam (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) = 8 := by
  open scoped Matrix.Norms.L2Operator in
  have hstrict := ellipsoidPi_mem_piSetStrict
  have hcomp : IsCompact (qmiSet 1 3 ellipsoidPi) := isCompact_qmiSet hstrict
  have hcenter_zero : qmiCenter ellipsoidPi = 0 := by
    rw [qmiCenter_def, ellipsoidPi_def, toBlocks_fromBlocks₂₁, Matrix.mul_zero]
  have hth1 := th_1_center_and_diam (opSeminorm 3 1) hstrict
  rw [hcenter_zero] at hth1
  have hrad_ecc :
      Metric.seminormChebyshevRadius (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) =
        Metric.seminormEccentricity (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) 0 :=
    ((Metric.mem_chebyshevCenters_iff_seminormEccentricity_eq (opSeminorm 3 1) hcomp).mp
      hth1.1).symm
  have hne : (qmiSet 1 3 ellipsoidPi).Nonempty :=
    ⟨0, hcenter_zero ▸ qmiCenter_mem_qmiSet hstrict⟩
  have hrad : Metric.seminormChebyshevRadius (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) = 4 := by
    rw [hrad_ecc]
    refine le_antisymm ?_ ?_
    · refine Metric.seminormEccentricity_le (opSeminorm 3 1) hne fun Z hZ ↦ ?_
      rw [zero_sub, map_neg_eq_map, opSeminorm_apply, l2_opNorm_def]
      have hZ_ineq := (mem_qmiSet_ellipsoidPi_iff Z).mp hZ
      have hZ_sum : Z 0 0 ^ 2 + Z 1 0 ^ 2 + Z 2 0 ^ 2 ≤ 16 := by
        nlinarith [sq_nonneg (Z 0 0), sq_nonneg (Z 1 0)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
        Fin.sum_univ_three, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hv0 : ∀ i : Fin 3, (Z.toEuclideanLin v) i = Z i 0 * v 0 := fun i ↦ by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hv0 0, hv0 1, hv0 2]
      calc (Z 0 0 * v 0) ^ 2 + (Z 1 0 * v 0) ^ 2 + (Z 2 0 * v 0) ^ 2
          = (Z 0 0 ^ 2 + Z 1 0 ^ 2 + Z 2 0 ^ 2) * v 0 ^ 2 := by ring
        _ ≤ 16 * v 0 ^ 2 := mul_le_mul_of_nonneg_right hZ_sum (sq_nonneg _)
        _ = 4 ^ 2 * v 0 ^ 2 := by norm_num
    · let Z₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 2 then 4 else 0
      have hZ₀_mem : Z₀ ∈ qmiSet 1 3 ellipsoidPi := by
        rw [mem_qmiSet_ellipsoidPi_iff]
        simp only [Z₀, Matrix.of_apply, Fin.isValue]
        norm_num
      have hle := Metric.apply_sub_le_seminormEccentricity (opSeminorm 3 1) hcomp 0 hZ₀_mem
      rw [zero_sub, map_neg_eq_map, opSeminorm_apply] at hle
      have hentry : |(Z₀ 2 0)| ≤ ‖Z₀‖ := by
        simpa only [Real.norm_eq_abs] using norm_apply_le_l2_opNorm Z₀ 2 0
      have hZ₀20 : |(Z₀ 2 0)| = 4 := by simp [Z₀]
      linarith
  refine ⟨hth1.1, hrad, ?_, ?_⟩
  · rw [hrad]; norm_num
  · rw [hth1.2, hrad]; norm_num

/-- Left `3 × 1` outer factor for the rectangular `min p q = 1 < 3 = min l r` witness. -/
def rectThreeOneL : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 3 else 0

/-- Definitional expansion of `Matrix.rectThreeOneL`. -/
theorem rectThreeOneL_def :
    rectThreeOneL = Matrix.of fun i _ ↦ if i.1 = 0 then 3 else 0 := rfl

/-- Right `1 × 3` outer factor for the rectangular `min p q = 1 < 3 = min l r` witness. -/
def rectOneThreeR : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 2 else 0

/-- Definitional expansion of `Matrix.rectOneThreeR`. -/
theorem rectOneThreeR_def :
    rectOneThreeR = Matrix.of fun _ j ↦ if j.1 = 0 then 2 else 0 := rfl

/-- Rectangular `3 × 1 × 3` witness (`min 1 1 = 1 < 3 = min 3 3`) verifying trailing zero-padding
of `singularValuesPad 3` and confirming `Matrix.lem_cheball_b` evaluates to `6`. -/
theorem rectThreeOneThree_lem_cheball_b_witness :
    min 1 1 < min 3 3 ∧
      singularValuesPad 3 rectThreeOneL 1 = 0 ∧
      singularValuesPad 3 rectThreeOneL 2 = 0 ∧
      Metric.seminormChebyshevRadius (frobeniusSeminorm 3 3)
        (twoSidedContractionSet rectThreeOneL rectOneThreeR) = 6 ∧
      matrixGauge (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
        (singularValuesPad 3 rectThreeOneL * singularValuesPad 3 rectOneThreeR) = 6 := by
  have hpad1 : singularValuesPad 3 rectThreeOneL 1 = 0 :=
    singularValuesPad_eq_zero_of_min_le rectThreeOneL (by decide)
  have hpad2 : singularValuesPad 3 rectThreeOneL 2 = 0 :=
    singularValuesPad_eq_zero_of_min_le rectThreeOneL (by decide)
  have hne : (twoSidedContractionSet rectThreeOneL rectOneThreeR).Nonempty :=
    ⟨0, zero_mem_twoSidedContractionSet rectThreeOneL rectOneThreeR⟩
  have hcomp : IsCompact (twoSidedContractionSet rectThreeOneL rectOneThreeR) :=
    isCompact_twoSidedContractionSet rectThreeOneL rectOneThreeR
  have hrad :
      Metric.seminormChebyshevRadius (frobeniusSeminorm 3 3)
        (twoSidedContractionSet rectThreeOneL rectOneThreeR) = 6 := by
    rw [(lem_cheball_a (frobeniusSeminorm 3 3) rectThreeOneL rectOneThreeR).2.1]
    refine le_antisymm ?_ ?_
    · refine Metric.seminormEccentricity_le (frobeniusSeminorm 3 3) hne fun X hX ↦ ?_
      obtain ⟨S, hS, rfl⟩ := mem_twoSidedContractionSet_iff.mp hX
      have hS_sq : S 0 0 ^ 2 ≤ 1 := by
        have hpos := (Matrix.le_iff.mp (mem_contractionBall_iff.mp hS)).dotProduct_mulVec_nonneg
          (fun _ ↦ 1)
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
          Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, star_trivial] at hpos
        nlinarith
      rw [zero_sub, map_neg_eq_map, frobeniusSeminorm_eq_sqrt_sum_sq]
      have hsum :
          (∑ i : Fin 3, ∑ j : Fin 3, (rectThreeOneL * S * rectOneThreeR) i j ^ 2) =
            36 * S 0 0 ^ 2 := by
        simp only [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_one,
          rectThreeOneL_def, rectOneThreeR_def, Matrix.of_apply, Fin.isValue]
        norm_num
        ring
      rw [hsum, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · have h1_mem :
          rectThreeOneL * (1 : Matrix (Fin 1) (Fin 1) ℝ) * rectOneThreeR ∈
            twoSidedContractionSet rectThreeOneL rectOneThreeR :=
        ⟨1, by rw [mem_contractionBall_iff, transpose_one, Matrix.mul_one], rfl⟩
      have hle := Metric.apply_sub_le_seminormEccentricity (frobeniusSeminorm 3 3) hcomp 0 h1_mem
      rw [zero_sub, map_neg_eq_map, frobeniusSeminorm_eq_sqrt_sum_sq] at hle
      have hsum1 :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (rectThreeOneL * (1 : Matrix (Fin 1) (Fin 1) ℝ) * rectOneThreeR) i j ^ 2) = 36 := by
        simp only [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_one,
          rectThreeOneL_def, rectOneThreeR_def, Matrix.of_apply, Matrix.one_apply_eq, Fin.isValue]
        norm_num
      have hsqrt36 : √(36 : ℝ) = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsum1, hsqrt36] at hle
      exact hle
  have hgauge :
      matrixGauge (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
        (singularValuesPad 3 rectThreeOneL * singularValuesPad 3 rectOneThreeR) = 6 := by
    have hb := lem_cheball_b
      (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      rectThreeOneL rectOneThreeR
    rw [← frobeniusSeminorm_def] at hb
    exact hb.symm.trans hrad
  exact ⟨by decide, hpad1, hpad2, hrad, hgauge⟩

/-- Non-diagonal coupled `2 × 2` QMI witness `Matrix.coupledPi` verifying nonzero center
`qmiCenter coupledPi ≠ 0`, positive Chebyshev radius, universal Chebyshev center membership across
all seminorms, and uniqueness of `qmiCenter coupledPi` both for the Frobenius norm and across all
unitarily invariant matrix norms. -/
theorem coupledPi_outer_witness :
    qmiCenter coupledPi ≠ 0 ∧
      0 < Metric.seminormChebyshevRadius (frobeniusSeminorm 2 2) (qmiSet 2 2 coupledPi) ∧
      (∀ N : Seminorm ℝ (Matrix (Fin 2) (Fin 2) ℝ),
        qmiCenter coupledPi ∈ Metric.chebyshevCenters N (qmiSet 2 2 coupledPi)) ∧
      Metric.chebyshevCenters (frobeniusSeminorm 2 2) (qmiSet 2 2 coupledPi) =
        {qmiCenter coupledPi} ∧
      (⋂ N ∈ {N : TauCeti.UnitarilyInvariantSeminorm ℝ
          (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) |
          ∀ A, N.toMatrixSeminorm A = 0 → A = 0},
        Metric.chebyshevCenters N.toMatrixSeminorm (qmiSet 2 2 coupledPi)) =
        {qmiCenter coupledPi} := by
  have hstrict := coupledPi_mem_piSetStrict
  have huniq := th_1_unique_common_center hstrict
  have hcenter_ne : qmiCenter coupledPi ≠ 0 := by
    intro h0
    have hpd : (-coupledPi.toBlocks₂₂).PosDef := (mem_piSetStrict_iff.mp hstrict).2
    have hunit : IsUnit coupledPi.toBlocks₂₂ := by simpa only [neg_neg] using hpd.isUnit.neg
    have hdet : IsUnit coupledPi.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).mp hunit
    have hmul : (-coupledPi.toBlocks₂₂) * qmiCenter coupledPi = coupledPi.toBlocks₂₁ := by
      rw [qmiCenter_def, ← Matrix.mul_assoc]
      have hinv : (-coupledPi.toBlocks₂₂) * (-coupledPi.toBlocks₂₂⁻¹) = 1 := by
        rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg, mul_nonsing_inv _ hdet]
      rw [hinv, Matrix.one_mul]
    rw [h0, Matrix.mul_zero] at hmul
    have hsymm : coupledPi.IsSymm := PiSet.isSymm (PiSetStrict_subset_PiSet hstrict)
    have h12 : coupledPi.toBlocks₁₂ = 0 := by
      have ht := congrArg Matrix.transpose hmul.symm
      rw [transpose_zero] at ht
      rw [← fromBlocks_toBlocks coupledPi, isSymm_fromBlocks_iff] at hsymm
      rwa [← hsymm.2.1, transpose_transpose] at ht
    exact coupledPi_toBlocks₁₂_ne_zero h12
  have hrad_pos :
      0 < Metric.seminormChebyshevRadius (frobeniusSeminorm 2 2) (qmiSet 2 2 coupledPi) := by
    obtain ⟨_, Z, hZ, hZ_ne⟩ := coupledPi_qmiSet_nontrivial
    have hc := (th_1_center_and_diam (frobeniusSeminorm 2 2) hstrict).1
    have hle := (Metric.mem_chebyshevCenters.mp hc) Z hZ
    have hpos : 0 < frobeniusSeminorm 2 2 (qmiCenter coupledPi - Z) := by
      refine lt_of_le_of_ne (apply_nonneg _ _) fun h0 ↦ hZ_ne ?_
      exact (sub_eq_zero.mp (frobeniusSeminorm_eq_zero_iff.mp h0.symm)).symm
    exact hpos.trans_le hle
  exact ⟨hcenter_ne, hrad_pos, fun N ↦ (th_1_center_and_diam N hstrict).1, huniq.1, huniq.2⟩

end Witnesses


end Papers.arxiv_2403_05315

end
