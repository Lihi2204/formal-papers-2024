module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Order
import TauCeti.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Matrix Square-Root Scaling and Compact-Loewner Slutsky Transfer

This module develops matrix square-root scaling and compact-Loewner Slutsky transfer results under
standard Lean axioms for network least-squares variance estimation:

1. **Positive scalar homogeneity of `CFC.sqrt` and `(CFC.sqrt ·)⁻¹`** (`cfc_sqrt_smul_pos`,
   `inv_cfc_sqrt_smul_pos`): for `0 < a` and a positive semidefinite real matrix `M`,
   `CFC.sqrt (a • M) = Real.sqrt a • CFC.sqrt M` and
   `(CFC.sqrt (a • M))⁻¹ = (Real.sqrt a)⁻¹ • (CFC.sqrt M)⁻¹`.
2. **Compactness and strict positivity on symmetric Loewner intervals** (`loewnerInterval`,
   `isClosed_loewnerInterval`, `isCompact_loewnerInterval`, `isBounded_loewnerInterval`,
   `posDef_of_mem_loewnerInterval`, `posDef_cfc_sqrt_of_mem_loewnerInterval`,
   `isUnit_det_cfc_sqrt_of_mem_loewnerInterval`): for `0 < c`, the Loewner interval
   `[c⁻¹ • 1, c • 1]` is closed, bounded, and compact, and every matrix in it is positive
   definite with positive-definite square root and unit determinant.
3. **Uniform continuity of inverse square roots on Loewner intervals**
   (`continuousOn_inv_cfc_sqrt_posDef`, `uniformContinuousOn_inv_cfc_sqrt_loewnerInterval`):
   the map `A ↦ (CFC.sqrt A)⁻¹` is continuous on the positive-definite cone and uniformly
   continuous on every Loewner interval `[c⁻¹ • 1, c • 1]`.
4. **Compact-Loewner inverse square-root convergence in probability and Slutsky transfer**
   (`tendstoInMeasure_inv_cfc_sqrt_sub_inv_cfc_sqrt`,
   `tendstoInDistribution_inv_cfc_sqrt_mul_of_loewner`): when deterministic positive-definite
   matrices `M n` stay inside `[c⁻¹ • 1, c • 1]` without converging to a single limit and random
   symmetric matrices `Mhat n` converge to `M n` entrywise in probability,
   `(CFC.sqrt (Mhat n))⁻¹ - (CFC.sqrt (M n))⁻¹ → 0` in probability and
   `(CFC.sqrt (Mhat n))⁻¹ * CFC.sqrt (M n)` preserves standard multivariate Gaussian convergence
   in distribution.

## Source correspondence

Supports the variance-estimator Slutsky step in Jing Lei, Kehui Chen, and Haeun Moon,
"Least Squares Inference for Data with Network Dependency" (`arXiv:2404.01977v1`, `OLSnetwork.tex`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2404_01977

/-! ### 1. Positive Scalar Homogeneity of Matrix Square Roots -/

section Scaling

local instance instNonUnitalCFCRealMatrix {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma smul_inv_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (B : Matrix ι ι ℝ) : (r • B)⁻¹ = r⁻¹ • B⁻¹ := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  · by_cases hB : IsUnit B.det
    · by_cases hr : r = 0
      · simp [hr]
      · have h1 : (r⁻¹ • B⁻¹) * (r • B) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
            Matrix.nonsing_inv_mul _ hB]
        have hunit : IsUnit (r • B).det := by
          rw [Matrix.det_smul]
          exact (IsUnit.pow _ (Ne.isUnit hr)).mul hB
        calc
          (r • B)⁻¹ = 1 * (r • B)⁻¹ := (Matrix.one_mul _).symm
          _ = ((r⁻¹ • B⁻¹) * (r • B)) * (r • B)⁻¹ := by rw [h1]
          _ = r⁻¹ • B⁻¹ := Matrix.mul_nonsing_inv_cancel_right _ _ hunit
    · have hdet0 : B.det = 0 := by simpa [isUnit_iff_ne_zero] using hB
      have hrB : ¬ IsUnit (r • B).det := by
        rw [Matrix.det_smul, hdet0, mul_zero]
        simp
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hrB, Matrix.nonsing_inv_apply_not_isUnit _ hB,
        smul_zero]

/-- Positive scalar homogeneity of the continuous-functional-calculus square root on positive
semidefinite real matrices: `CFC.sqrt (a • M) = Real.sqrt a • CFC.sqrt M` for `0 < a`. -/
theorem cfc_sqrt_smul_pos {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    CFC.sqrt (a • M) = Real.sqrt a • CFC.sqrt M := by
  classical
  have hsqrt_nonneg : 0 ≤ Real.sqrt a • CFC.sqrt M :=
    ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).smul (Real.sqrt_nonneg a)).nonneg
  have haM_nonneg : 0 ≤ a • M := (hM.smul ha.le).nonneg
  rw [CFC.sqrt_eq_iff (a • M) (Real.sqrt a • CFC.sqrt M) haM_nonneg hsqrt_nonneg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ha.le,
    CFC.sqrt_mul_sqrt_self M hM.nonneg]

/-- Positive scalar homogeneity of the inverse matrix square root on positive semidefinite real
matrices: `(CFC.sqrt (a • M))⁻¹ = (Real.sqrt a)⁻¹ • (CFC.sqrt M)⁻¹` for `0 < a`. -/
theorem inv_cfc_sqrt_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} (ha : 0 < a)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (CFC.sqrt (a • M))⁻¹ = (Real.sqrt a)⁻¹ • (CFC.sqrt M)⁻¹ := by
  rw [cfc_sqrt_smul_pos ha hM, smul_inv_matrix]

end Scaling

/-! ### 2. Compactness and Positivity on Symmetric Loewner Intervals -/

section LoewnerInterval

/-- The symmetric Loewner order interval `{A | c⁻¹ • 1 ≤ A ∧ A ≤ c • 1}` in
`Matrix (Fin p) (Fin p) ℝ`. -/
@[expose]
def loewnerInterval (p : ℕ) (c : ℝ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {A | c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A ∧ A ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ)}

/-- Definitional unfolding of `loewnerInterval`. -/
theorem loewnerInterval_def (p : ℕ) (c : ℝ) :
    loewnerInterval p c =
      {A : Matrix (Fin p) (Fin p) ℝ | c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A ∧
        A ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ)} :=
  rfl

/-- Membership characterization for `loewnerInterval`. -/
@[simp, grind =]
theorem mem_loewnerInterval_iff {p : ℕ} {c : ℝ} {A : Matrix (Fin p) (Fin p) ℝ} :
    A ∈ loewnerInterval p c ↔
      c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A ∧ A ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ) :=
  Iff.rfl

/-- Every symmetric Loewner interval `[c⁻¹ • 1, c • 1]` is closed. -/
theorem isClosed_loewnerInterval (p : ℕ) (c : ℝ) : IsClosed (loewnerInterval p c) :=
  isClosed_Icc

/-- Every symmetric Loewner interval `[c⁻¹ • 1, c • 1]` is compact. -/
theorem isCompact_loewnerInterval (p : ℕ) (c : ℝ) : IsCompact (loewnerInterval p c) :=
  isCompact_Icc

/-- Every symmetric Loewner interval `[c⁻¹ • 1, c • 1]` is bounded. -/
theorem isBounded_loewnerInterval (p : ℕ) (c : ℝ) : Bornology.IsBounded (loewnerInterval p c) :=
  (isCompact_loewnerInterval p c).isBounded

/-- For `0 < c`, every matrix in `loewnerInterval p c` is positive definite. -/
theorem posDef_of_mem_loewnerInterval {p : ℕ} {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ loewnerInterval p c) : A.PosDef := by
  have h1 : (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hc)
  have hdiff : (A - c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := hA.1
  simpa only [add_sub_cancel] using h1.add_posSemidef hdiff

/-- For `0 < c`, the square root of every matrix in `loewnerInterval p c` is positive definite. -/
theorem posDef_cfc_sqrt_of_mem_loewnerInterval {p : ℕ} {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ loewnerInterval p c) : (CFC.sqrt A).PosDef :=
  (posDef_of_mem_loewnerInterval hc hA).posDef_cfc_sqrt

/-- For `0 < c`, the square root of every matrix in `loewnerInterval p c` has unit determinant. -/
theorem isUnit_det_cfc_sqrt_of_mem_loewnerInterval {p : ℕ} {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ loewnerInterval p c) : IsUnit (CFC.sqrt A).det :=
  isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_of_mem_loewnerInterval hc hA).det_pos.ne'

private lemma loewnerInterval_subset_double {p : ℕ} {c : ℝ} (hc : 0 < c) :
    loewnerInterval p c ⊆ loewnerInterval p (2 * c) := by
  intro A hA
  refine ⟨le_trans ?_ hA.1, le_trans hA.2 ?_⟩
  · rw [Matrix.le_iff, ← sub_smul]
    have hcoeff : 0 ≤ c⁻¹ - (2 * c)⁻¹ := by
      rw [show c⁻¹ - (2 * c)⁻¹ = (2 * c)⁻¹ by field_simp [hc.ne']; ring]
      positivity
    exact Matrix.PosSemidef.one.smul hcoeff
  · rw [Matrix.le_iff, ← sub_smul, show 2 * c - c = c by ring]
    exact Matrix.PosSemidef.one.smul hc.le

private lemma opNorm_cfc_sqrt_le_of_mem_loewnerInterval {p : ℕ} {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ loewnerInterval p c) :
    ‖CFC.sqrt A‖ ≤ Real.sqrt c := by
  have hA_psd : A.PosSemidef := (posDef_of_mem_loewnerInterval hc hA).posSemidef
  have hAc : A ≤ algebraMap ℝ (Matrix (Fin p) (Fin p) ℝ) c := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hA.2
  have hnorm_A : ‖A‖ ≤ c := by
    rw [← cfc_id' ℝ A hA_psd.isHermitian.isSelfAdjoint]
    refine norm_cfc_le hc.le fun t ht ↦ ?_
    have h1 : 0 ≤ t :=
      (StarOrderedRing.nonneg_iff_spectrum_nonneg _ hA_psd.isHermitian.isSelfAdjoint).1
        hA_psd.nonneg t ht
    have h2 : t ≤ c :=
      (le_algebraMap_iff_spectrum_le (ha := hA_psd.isHermitian.isSelfAdjoint)).1 hAc t ht
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have hsq : ‖CFC.sqrt A‖ ^ 2 ≤ c := by
    have hh : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
    calc
      ‖CFC.sqrt A‖ ^ 2 = ‖CFC.sqrt A‖ * ‖CFC.sqrt A‖ := sq _
      _ = ‖(CFC.sqrt A)ᴴ * CFC.sqrt A‖ := (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
      _ = ‖CFC.sqrt A * CFC.sqrt A‖ := by rw [hh]
      _ = ‖A‖ := by rw [CFC.sqrt_mul_sqrt_self A hA_psd.nonneg]
      _ ≤ c := hnorm_A
  exact Real.le_sqrt_of_sq_le hsq

end LoewnerInterval

/-! ### 3. Continuity and Uniform Continuity of Inverse Matrix Square Roots -/

section Continuity

/-- Continuity of `A ↦ (CFC.sqrt A)⁻¹` on the open cone of positive-definite real matrices. -/
theorem continuousOn_inv_cfc_sqrt_posDef (p : ℕ) :
    ContinuousOn (fun A : Matrix (Fin p) (Fin p) ℝ ↦ (CFC.sqrt A)⁻¹) {A | A.PosDef} := by
  intro A hA
  exact hA.tendsto_inv_cfc_sqrt continuousWithinAt_id
    (eventually_mem_nhdsWithin.mono fun _ hB ↦ hB.posSemidef)

/-- Uniform continuity of `A ↦ (CFC.sqrt A)⁻¹` on every symmetric Loewner interval
`[c⁻¹ • 1, c • 1]` with `0 < c`. -/
theorem uniformContinuousOn_inv_cfc_sqrt_loewnerInterval (p : ℕ) {c : ℝ} (hc : 0 < c) :
    UniformContinuousOn (fun A : Matrix (Fin p) (Fin p) ℝ ↦ (CFC.sqrt A)⁻¹)
      (loewnerInterval p c) :=
  (isCompact_loewnerInterval p c).uniformContinuousOn_of_continuous
    ((continuousOn_inv_cfc_sqrt_posDef p).mono fun _ hA ↦ posDef_of_mem_loewnerInterval hc hA)

end Continuity

/-! ### 4. Compact-Loewner Inverse Square-Root Slutsky Transfer -/

section SlutskyTransfer

private lemma isHermitian_sub_smul_one_of_isSymm {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (r : ℝ) : (B - r • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  simp [Matrix.IsSymm, hB.eq]

private lemma isHermitian_smul_one_sub_of_isSymm {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (r : ℝ) : (r • (1 : Matrix (Fin p) (Fin p) ℝ) - B).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  simp [Matrix.IsSymm, hB.eq]

private lemma mem_loewnerInterval_double_and_norm_sub_le {p : ℕ} {c η : ℝ} (hc : 0 < c)
    (hη_nn : 0 ≤ η) (hη_hi : (p : ℝ) * η ≤ c) (hη_lo : (p : ℝ) * η ≤ (2 * c)⁻¹)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ loewnerInterval p c) (hB : B.IsSymm)
    (hdiff : ∀ r s, |B r s - A r s| ≤ η) :
    B ∈ loewnerInterval p (2 * c) ∧ ‖B - A‖ ≤ (p : ℝ) * η := by
  have hlin : ∀ v : EuclideanSpace ℝ (Fin p),
      ‖Matrix.toEuclideanLin (B - A) v‖ ≤ (p : ℝ) * η * ‖v‖ := fun v ↦ by
    simpa only [Fintype.card_fin] using
      Matrix.norm_toEuclideanLin_le_of_entry_le_square
        (fun r s ↦ by simpa only [Real.norm_eq_abs, Matrix.sub_apply] using hdiff r s) v
  have hop : ‖B - A‖ ≤ (p : ℝ) * η := by
    rw [Matrix.cstar_norm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖Matrix.toEuclideanLin (B - A) v‖ ≤ (p : ℝ) * η * ‖v‖
      exact hlin v
  refine ⟨⟨?_, ?_⟩, hop⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_sub_smul_one_of_isSymm hB (2 * c)⁻¹, fun x ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hv_sq : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, dotProduct, sq]
    have hquad_abs : |x ⬝ᵥ (B - A) *ᵥ x| ≤ (p : ℝ) * η * (x ⬝ᵥ x) := by
      have hinner : x ⬝ᵥ (B - A) *ᵥ x =
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) v⟫ := by
        simpa [v] using (Matrix.inner_toEuclideanCLM (B - A) v v).symm
      rw [hinner, ← Real.norm_eq_abs]
      calc
        ‖⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) v⟫‖
            ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * ((p : ℝ) * η * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
          change ‖Matrix.toEuclideanLin (B - A) v‖ ≤ (p : ℝ) * η * ‖v‖
          exact hlin v
        _ = (p : ℝ) * η * ‖v‖ ^ 2 := by ring
        _ = (p : ℝ) * η * (x ⬝ᵥ x) := by rw [hv_sq]
    have hx_nn : 0 ≤ x ⬝ᵥ x := hv_sq ▸ sq_nonneg ‖v‖
    have hA_lo : 0 ≤ x ⬝ᵥ (A - c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x := by
      simpa only [star_trivial] using hA.1.dotProduct_mulVec_nonneg x
    have hquad_ge : -((p : ℝ) * η * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (B - A) *ᵥ x :=
      (abs_le.mp hquad_abs).1
    have hsplit : x ⬝ᵥ (B - (2 * c)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x =
        x ⬝ᵥ (A - c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x + x ⬝ᵥ (B - A) *ᵥ x +
          (c⁻¹ - (2 * c)⁻¹) * (x ⬝ᵥ x) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      ring
    have hcoeff : c⁻¹ - (2 * c)⁻¹ = (2 * c)⁻¹ := by
      field_simp [hc.ne']
      ring
    simp only [star_trivial]
    rw [hsplit, hcoeff]
    have hterm : 0 ≤ ((2 * c)⁻¹ - (p : ℝ) * η) * (x ⬝ᵥ x) :=
      mul_nonneg (sub_nonneg.mpr hη_lo) hx_nn
    linarith
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_smul_one_sub_of_isSymm hB (2 * c), fun x ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hv_sq : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, dotProduct, sq]
    have hquad_abs : |x ⬝ᵥ (B - A) *ᵥ x| ≤ (p : ℝ) * η * (x ⬝ᵥ x) := by
      have hinner : x ⬝ᵥ (B - A) *ᵥ x =
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) v⟫ := by
        simpa [v] using (Matrix.inner_toEuclideanCLM (B - A) v v).symm
      rw [hinner, ← Real.norm_eq_abs]
      calc
        ‖⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) v⟫‖
            ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * ((p : ℝ) * η * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
          change ‖Matrix.toEuclideanLin (B - A) v‖ ≤ (p : ℝ) * η * ‖v‖
          exact hlin v
        _ = (p : ℝ) * η * ‖v‖ ^ 2 := by ring
        _ = (p : ℝ) * η * (x ⬝ᵥ x) := by rw [hv_sq]
    have hx_nn : 0 ≤ x ⬝ᵥ x := hv_sq ▸ sq_nonneg ‖v‖
    have hA_hi : 0 ≤ x ⬝ᵥ (c • (1 : Matrix (Fin p) (Fin p) ℝ) - A) *ᵥ x := by
      simpa only [star_trivial] using hA.2.dotProduct_mulVec_nonneg x
    have hquad_le : x ⬝ᵥ (B - A) *ᵥ x ≤ (p : ℝ) * η * (x ⬝ᵥ x) :=
      (abs_le.mp hquad_abs).2
    have hsplit : x ⬝ᵥ ((2 * c) • (1 : Matrix (Fin p) (Fin p) ℝ) - B) *ᵥ x =
        x ⬝ᵥ (c • (1 : Matrix (Fin p) (Fin p) ℝ) - A) *ᵥ x - x ⬝ᵥ (B - A) *ᵥ x +
          c * (x ⬝ᵥ x) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      ring
    simp only [star_trivial]
    rw [hsplit]
    have hterm : 0 ≤ (c - (p : ℝ) * η) * (x ⬝ᵥ x) :=
      mul_nonneg (sub_nonneg.mpr hη_hi) hx_nn
    linarith

/-- **Compact-Loewner convergence in probability of inverse matrix square roots**: if deterministic
matrices `M n` stay inside `[c⁻¹ • 1, c • 1]` for `n ≥ 1` and random symmetric matrices `Mhat n`
converge entrywise in probability to `M n`, then `(CFC.sqrt (Mhat n))⁻¹ - (CFC.sqrt (M n))⁻¹ → 0`
in probability in the `ℓ²` operator norm. -/
theorem tendstoInMeasure_inv_cfc_sqrt_sub_inv_cfc_sqrt {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {c : ℝ} (hc : 0 < c) {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ n, 0 < n → M n ∈ loewnerInterval p c)
    {Mhat : ∀ n, Ω n → Matrix (Fin p) (Fin p) ℝ} (hMhat_symm : ∀ n ω, (Mhat n ω).IsSymm)
    (hMhat_prob : ∀ r s ε, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Mhat n ω r s - M n r s|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖})
      atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_inv_cfc_sqrt_loewnerInterval p (by positivity : 0 < 2 * c)) ε hε
  let denom : ℝ := 2 * ((p : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  let η : ℝ := min (δ / denom) (min c (2 * c)⁻¹ / denom)
  have hη_pos : 0 < η := lt_min (div_pos hδ_pos hdenom_pos)
    (div_pos (lt_min hc (inv_pos.mpr (by positivity))) hdenom_pos)
  have hp_lt_denom : (p : ℝ) < denom := by dsimp [denom]; linarith
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpη_lt_δ : (p : ℝ) * η < δ := by
    calc
      (p : ℝ) * η ≤ (p : ℝ) * (δ / denom) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hp_nonneg
      _ < denom * (δ / denom) :=
        mul_lt_mul_of_pos_right hp_lt_denom (div_pos hδ_pos hdenom_pos)
      _ = δ := mul_div_cancel₀ δ hdenom_pos.ne'
  have hη_le_min : η ≤ min c (2 * c)⁻¹ / denom := min_le_right _ _
  have hpη_le_c : (p : ℝ) * η ≤ c := by
    have h1 : η ≤ c / denom := hη_le_min.trans
      (div_le_div_of_nonneg_right (min_le_left _ _) hdenom_pos.le)
    calc
      (p : ℝ) * η ≤ (p : ℝ) * (c / denom) := mul_le_mul_of_nonneg_left h1 hp_nonneg
      _ ≤ denom * (c / denom) :=
        mul_le_mul_of_nonneg_right hp_lt_denom.le (div_nonneg hc.le hdenom_pos.le)
      _ = c := mul_div_cancel₀ c hdenom_pos.ne'
  have hpη_le_inv : (p : ℝ) * η ≤ (2 * c)⁻¹ := by
    have h1 : η ≤ (2 * c)⁻¹ / denom := hη_le_min.trans
      (div_le_div_of_nonneg_right (min_le_right _ _) hdenom_pos.le)
    calc
      (p : ℝ) * η ≤ (p : ℝ) * ((2 * c)⁻¹ / denom) := mul_le_mul_of_nonneg_left h1 hp_nonneg
      _ ≤ denom * ((2 * c)⁻¹ / denom) :=
        mul_le_mul_of_nonneg_right hp_lt_denom.le (by positivity)
      _ = (2 * c)⁻¹ := mul_div_cancel₀ _ hdenom_pos.ne'
  have hsum_lim : Tendsto
      (fun n ↦ ∑ idx : Fin p × Fin p,
        (P n).real {ω | η ≤ |Mhat n ω idx.1 idx.2 - M n idx.1 idx.2|})
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin p × Fin p))
        fun idx _ ↦ hMhat_prob idx.1 idx.2 η hη_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hMn_double : M n ∈ loewnerInterval p (2 * c) :=
    loewnerInterval_subset_double hc (hM n hn_pos)
  have hsub : {ω | ε ≤ ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖} ⊆
      ⋃ idx : Fin p × Fin p, {ω | η ≤ |Mhat n ω idx.1 idx.2 - M n idx.1 idx.2|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists] at hω ⊢
    by_contra! hlt
    obtain ⟨hMhat_mem, hnorm_le⟩ := mem_loewnerInterval_double_and_norm_sub_le hc hη_pos.le
      hpη_le_c hpη_le_inv (hM n hn_pos) (hMhat_symm n ω) fun r s ↦ (hlt r s).le
    have hdist_lt : dist (Mhat n ω) (M n) < δ :=
      (dist_eq_norm (Mhat n ω) (M n)).symm ▸ hnorm_le.trans_lt hpη_lt_δ
    have hres : ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖ < ε := by
      rw [← dist_eq_norm]
      exact hδ (Mhat n ω) hMhat_mem (M n) hMn_double hdist_lt
    exact not_le_of_gt hres hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

private lemma measurable_inv_cfc_sqrt_mulVec {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Mhat : Ω → Matrix (Fin p) (Fin p) ℝ} (B : Matrix (Fin p) (Fin p) ℝ)
    {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hMhat : ∀ r s, Measurable (fun ω ↦ Mhat ω r s)) (hZ : Measurable Z) :
    Measurable (fun ω ↦ WithLp.toLp 2 (((CFC.sqrt (Mhat ω))⁻¹ * B) *ᵥ (Z ω).ofLp)) := by
  have hMhat_meas : Measurable Mhat := Matrix.measurable_iff.mpr hMhat
  have hsqrt_meas : Measurable (CFC.sqrt : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) :=
    CFC.measurable_sqrt
  have hinv_meas : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ (CFC.sqrt A)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp hsqrt_meas
  have hmul_cont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A * B) :=
    continuous_id.matrix_mul continuous_const
  have hact_cont : Continuous
      (fun q : Matrix (Fin p) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
        WithLp.toLp 2 (q.1 *ᵥ q.2.ofLp)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      ((continuous_fst (X := Matrix (Fin p) (Fin p) ℝ)
        (Y := EuclideanSpace ℝ (Fin p))).matrix_mulVec
        ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp continuous_snd))
  exact hact_cont.measurable.comp
    ((hmul_cont.measurable.comp (hinv_meas.comp hMhat_meas)).prodMk hZ)

private lemma eventually_norm_ge_measureReal_le_of_tendstoInDistribution {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)} (hZ_meas : ∀ n, Measurable (Z n))
    (hZ : TendstoInDistribution Z atTop id P (multivariateGaussian 0 1))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ R > 0, ∀ᶠ n in atTop, (P n).real {ω | R ≤ ‖Z n ω‖} ≤ γ := by
  let γ' : ℝ := min γ (1 / 2)
  have hγ'_pos : 0 < γ' := lt_min hγ (by norm_num)
  have hunion :
      (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin p)) ((m : ℝ) + 1)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    exact ⟨m, by linarith⟩
  have hmono :
      Monotone (fun m : ℕ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) ((m : ℝ) + 1)) :=
    fun m n hmn ↦ Metric.ball_subset_ball (by gcongr)
  have hlim : Tendsto
      (fun m : ℕ ↦
        (multivariateGaussian 0 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) ((m : ℝ) + 1)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, hunion, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := multivariateGaussian 0 1) hmono
  have hlt1 : 1 - ENNReal.ofReal γ' < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hγ'_pos).ne'
  obtain ⟨m, hm⟩ := (hlim.eventually (Ioi_mem_nhds hlt1)).exists
  let R : ℝ := (m : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, ?_⟩
  let F : Set (EuclideanSpace ℝ (Fin p)) := {z | R ≤ ‖z‖}
  have hF_eq : F = (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R)ᶜ := by
    ext z
    simp [F, R, Metric.mem_ball, dist_zero_right]
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hF_lt : (multivariateGaussian 0 1) F < ENNReal.ofReal γ' := by
    rw [hF_eq, measure_compl Metric.isOpen_ball.measurableSet (measure_ne_top _ _), measure_univ]
    have hadd : (1 : ℝ≥0∞) < ENNReal.ofReal γ' +
        (multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)) (Metric.ball 0 R) := by
      rw [add_comm]
      exact ENNReal.lt_add_of_sub_lt_right (Or.inl ENNReal.one_ne_top) hm
    exact ENNReal.sub_lt_of_lt_add ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hadd
  have hlimsup :
      limsup (fun n ↦ ((P n).map (Z n)) F) atTop ≤ (multivariateGaussian 0 1) F := by
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ.tendsto hF_closed
  filter_upwards [eventually_lt_of_limsup_lt (hlimsup.trans_lt hF_lt)] with n hn
  have hmap_eq : (P n).real {ω | R ≤ ‖Z n ω‖} = ((P n).map (Z n)).real F := by
    rw [MeasureTheory.map_measureReal_apply (hZ_meas n) hF_closed.measurableSet]
    rfl
  rw [hmap_eq]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le).trans_eq
    (ENNReal.toReal_ofReal hγ'_pos.le)).trans (min_le_left γ (1 / 2))

/-- **Compact-Loewner matrix square-root Slutsky theorem**: if deterministic positive-definite
matrices `M n` stay inside `[c⁻¹ • 1, c • 1]` for `n ≥ 1`, random symmetric matrices `Mhat n`
converge entrywise in probability to `M n`, and `Z n` converges in distribution to the standard
multivariate Gaussian `multivariateGaussian 0 1`, then
`WithLp.toLp 2 (((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *ᵥ (Z n ω).ofLp)` also converges in
distribution to `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_inv_cfc_sqrt_mul_of_loewner {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {c : ℝ} (hc : 0 < c) {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ n, 0 < n → M n ∈ loewnerInterval p c)
    {Mhat : ∀ n, Ω n → Matrix (Fin p) (Fin p) ℝ} (hMhat_symm : ∀ n ω, (Mhat n ω).IsSymm)
    (hMhat_meas : ∀ n r s, Measurable (fun ω ↦ Mhat n ω r s))
    (hMhat_prob : ∀ r s ε, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Mhat n ω r s - M n r s|}) atTop (𝓝 0))
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)} (hZ_meas : ∀ n, Measurable (Z n))
    (hZ : TendstoInDistribution Z atTop id P (multivariateGaussian 0 1)) :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 (((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *ᵥ (Z n ω).ofLp))
      atTop id P (multivariateGaussian 0 1) := by
  let Y : ∀ n, Ω n → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ WithLp.toLp 2 (((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *ᵥ (Z n ω).ofLp)
  have hY_aem : ∀ n, AEMeasurable (Y n) (P n) := fun n ↦
    (measurable_inv_cfc_sqrt_mulVec (CFC.sqrt (M n)) (hMhat_meas n) (hZ_meas n)).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hZ hY_aem fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro γ hγ
  obtain ⟨R, hR_pos, hR⟩ :=
    eventually_norm_ge_measureReal_le_of_tendstoInDistribution hZ_meas hZ (half_pos hγ)
  let δ : ℝ := ε / (R * (Real.sqrt c + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmat_lim :=
    tendstoInMeasure_inv_cfc_sqrt_sub_inv_cfc_sqrt hc hM hMhat_symm hMhat_prob δ hδ_pos
  filter_upwards [eventually_ge_atTop 1, hR,
    (Metric.tendsto_nhds.mp hmat_lim) (γ / 2) (half_pos hγ)] with n hn hRn hmat_n
  have hn_pos : 0 < n := hn
  have hMn_pd : (M n).PosDef := posDef_of_mem_loewnerInterval hc (hM n hn_pos)
  have hMn_inv_mul : (CFC.sqrt (M n))⁻¹ * CFC.sqrt (M n) = 1 :=
    hMn_pd.inv_cfc_sqrt_mul_cfc_sqrt
  have hMn_sqrt_norm : ‖CFC.sqrt (M n)‖ ≤ Real.sqrt c :=
    opNorm_cfc_sqrt_le_of_mem_loewnerInterval hc (hM n hn_pos)
  have hdiff_eq (ω : Ω n) : Y n ω - Z n ω =
      WithLp.toLp 2
        ((((CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹) * CFC.sqrt (M n)) *ᵥ
          (Z n ω).ofLp) := by
    ext i
    have hvec : ((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *ᵥ (Z n ω).ofLp - (Z n ω).ofLp =
        (((CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹) * CFC.sqrt (M n)) *ᵥ
          (Z n ω).ofLp := by
      calc
        ((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *ᵥ (Z n ω).ofLp - (Z n ω).ofLp
            = ((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n) - 1) *ᵥ (Z n ω).ofLp := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = ((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n) -
              (CFC.sqrt (M n))⁻¹ * CFC.sqrt (M n)) *ᵥ (Z n ω).ofLp := by
              rw [hMn_inv_mul]
        _ = (((CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹) * CFC.sqrt (M n)) *ᵥ
              (Z n ω).ofLp := by
              rw [Matrix.sub_mul]
    simpa only [Y, PiLp.sub_apply, Pi.sub_apply] using congrFun hvec i
  have hsub : {ω | ε ≤ dist (Y n ω) (Z n ω)} ⊆
      {ω | δ ≤ ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖} ∪ {ω | R ≤ ‖Z n ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rcases hlt with ⟨hmat_lt, hZ_lt⟩
    have hdist_le : dist (Y n ω) (Z n ω) ≤
        ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖ * ‖CFC.sqrt (M n)‖ * ‖Z n ω‖ := by
      rw [dist_eq_norm, hdiff_eq ω]
      have h1 : ‖(WithLp.toLp 2
          ((((CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹) * CFC.sqrt (M n)) *ᵥ
            (Z n ω).ofLp) : EuclideanSpace ℝ (Fin p))‖ ≤
          ‖((CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹) * CFC.sqrt (M n)‖ * ‖Z n ω‖ :=
        Matrix.l2_opNorm_mulVec _ (Z n ω)
      have h2 : ‖((CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹) * CFC.sqrt (M n)‖ ≤
          ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖ * ‖CFC.sqrt (M n)‖ :=
        Matrix.l2_opNorm_mul _ _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hprod_lt : dist (Y n ω) (Z n ω) < ε := by
      have h3 : ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖ * ‖CFC.sqrt (M n)‖ * ‖Z n ω‖ ≤
          δ * Real.sqrt c * R := by
        have h12 : ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖ * ‖CFC.sqrt (M n)‖ ≤
            δ * Real.sqrt c :=
          mul_le_mul hmat_lt.le hMn_sqrt_norm (norm_nonneg _) hδ_pos.le
        exact mul_le_mul h12 hZ_lt.le (norm_nonneg _) (mul_nonneg hδ_pos.le (Real.sqrt_nonneg c))
      have h4 : δ * Real.sqrt c * R < ε := by
        have hsc : Real.sqrt c < Real.sqrt c + 1 := lt_add_one _
        calc
          δ * Real.sqrt c * R = (ε / (Real.sqrt c + 1)) * Real.sqrt c := by
            dsimp [δ]; field_simp [hR_pos.ne']
          _ < (ε / (Real.sqrt c + 1)) * (Real.sqrt c + 1) :=
            mul_lt_mul_of_pos_left hsc (div_pos hε (by positivity))
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact hdist_le.trans_lt (h3.trans_lt h4)
    exact not_le_of_gt hprod_lt hω
  have hmat_n' : (P n).real {ω | δ ≤ ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖} < γ / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hmat_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc
    (P n).real {ω | ε ≤ dist (Y n ω) (Z n ω)}
        ≤ (P n).real
            ({ω | δ ≤ ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖} ∪
              {ω | R ≤ ‖Z n ω‖}) := measureReal_mono hsub
    _ ≤ (P n).real {ω | δ ≤ ‖(CFC.sqrt (Mhat n ω))⁻¹ - (CFC.sqrt (M n))⁻¹‖} +
          (P n).real {ω | R ≤ ‖Z n ω‖} := measureReal_union_le _ _
    _ < γ / 2 + γ / 2 := add_lt_add_of_lt_of_le hmat_n' hRn
    _ = γ := add_halves γ

end SlutskyTransfer

end Papers.arxiv_2404_01977
