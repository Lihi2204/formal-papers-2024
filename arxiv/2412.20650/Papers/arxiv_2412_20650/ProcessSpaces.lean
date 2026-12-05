module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Standing Euclidean-Matrix Helpers and Process Spaces for Mean-Field Backward LQ Control

This module formalizes the Euclidean/matrix action helpers and the deterministic and stochastic
function spaces in Section 2 (`lines 201–210`) of Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`).

## Main declarations

- **Matrix–vector helpers**: `Papers.arxiv_2412_20650.matVecMul`,
  `Papers.arxiv_2412_20650.matVecCLM`, `Papers.arxiv_2412_20650.norm_matVecMul_le`,
  `Papers.arxiv_2412_20650.inner_matVecMul_left`,
  `Papers.arxiv_2412_20650.inner_matVecMul_right`,
  `Papers.arxiv_2412_20650.inner_matVecMul_symm`,
  `Papers.arxiv_2412_20650.posSemidef_inner_matVecMul_nonneg`,
  `Papers.arxiv_2412_20650.posDef_inner_matVecMul_pos`.
- **Deterministic & stochastic spaces (`lines 204–210`)**:
  `Papers.arxiv_2412_20650.MemDetLinfty`, `Papers.arxiv_2412_20650.IsUniformlyPosDefOn`,
  `Papers.arxiv_2412_20650.MemAtTimeL2`, `Papers.arxiv_2412_20650.IsProgMeasurableOn`,
  `Papers.arxiv_2412_20650.MemProgressiveL2`, `Papers.arxiv_2412_20650.MemContinuousL2`,
  `Papers.arxiv_2412_20650.expectedProcess`, `Papers.arxiv_2412_20650.expectedTimeEnergy`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 2 (`lines 201–210`): matrix inner product, Frobenius norm, uniform positive
    definiteness ($S \gg 0$), and the spaces $\mathcal{L}^\infty(0, T; \mathbb{M})$,
    $\mathcal{L}^2_{\mathcal{F}_T}$, $\mathcal{L}^2_{\mathbb{F}}(0, T; \mathbb{M})$, and
    $\mathcal{S}^2_{\mathbb{F}}(0, T; \mathbb{M})$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Euclidean-Matrix Action & Inner Product Helpers -/

section MatrixVectorHelpers

/-- Matrix-vector multiplication acting on `EuclideanSpace ℝ (Fin m)` and returning
`EuclideanSpace ℝ (Fin n)`. -/
def matVecMul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ (WithLp.equiv 2 (Fin m → ℝ) x))

/-- Definitional expansion of `matVecMul`. -/
theorem matVecMul_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul M x =
      (WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ (WithLp.equiv 2 (Fin m → ℝ) x)) := by rfl

/-- Coordinatewise evaluation of `matVecMul`. -/
@[simp, grind =] theorem matVecMul_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) : (matVecMul M x).ofLp i = (M *ᵥ x.ofLp) i := by rfl

/-- Additivity of `matVecMul` in the vector argument. -/
@[simp] theorem matVecMul_add {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : matVecMul M (x + y) = matVecMul M x + matVecMul M y := by
  ext i; simp [Matrix.mulVec_add]

/-- Subtraction compatibility of `matVecMul` in the vector argument. -/
@[simp] theorem matVecMul_sub {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : matVecMul M (x - y) = matVecMul M x - matVecMul M y := by
  ext i; simp [Matrix.mulVec_sub]

/-- Negation compatibility of `matVecMul` in the vector argument. -/
@[simp] theorem matVecMul_neg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : matVecMul M (-x) = -matVecMul M x := by
  ext i; simp [Matrix.mulVec_neg]

/-- Scalar multiplication compatibility of `matVecMul` in the vector argument. -/
@[simp] theorem matVecMul_smul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : matVecMul M (c • x) = c • matVecMul M x := by
  ext i; simp [Matrix.mulVec_smul]

/-- `matVecMul` sends the zero vector to zero. -/
@[simp] theorem matVecMul_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    matVecMul M (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext i; simp

/-- `matVecMul` of the zero matrix vanishes. -/
@[simp] theorem zero_matVecMul {n m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul (0 : Matrix (Fin n) (Fin m) ℝ) x = 0 := by ext i; simp

/-- `matVecMul` of the identity matrix acts as the identity. -/
@[simp] theorem one_matVecMul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by ext i; simp

/-- Additivity of `matVecMul` in the matrix argument. -/
theorem add_matVecMul {n m : ℕ} (M N : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul (M + N) x = matVecMul M x + matVecMul N x := by ext i; simp [Matrix.add_mulVec]

/-- Subtraction compatibility of `matVecMul` in the matrix argument. -/
theorem sub_matVecMul {n m : ℕ} (M N : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul (M - N) x = matVecMul M x - matVecMul N x := by ext i; simp [Matrix.sub_mulVec]

/-- Negation compatibility of `matVecMul` in the matrix argument. -/
theorem neg_matVecMul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul (-M) x = -matVecMul M x := by ext i; simp [Matrix.neg_mulVec]

/-- Scalar compatibility of `matVecMul` in the matrix argument. -/
theorem smul_matVecMul {n m : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : matVecMul (c • M) x = c • matVecMul M x := by
  ext i; simp [Matrix.smul_mulVec]

/-- Associativity of matrix multiplication with `matVecMul`. -/
theorem matVecMul_matVecMul {n k m : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul M (matVecMul N x) = matVecMul (M * N) x := by
  ext i
  change (M *ᵥ (N *ᵥ x.ofLp)) i = ((M * N) *ᵥ x.ofLp) i
  rw [Matrix.mulVec_mulVec]

/-- Transpose-adjoint identity on the left factor of the Euclidean inner product. -/
theorem inner_matVecMul_left {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪matVecMul M x, y⟫_ℝ = ⟪x, matVecMul Mᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matVecMul_def,
    WithLp.equiv_symm_apply, WithLp.equiv_apply, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

/-- Transpose-adjoint identity on the right factor of the Euclidean inner product. -/
theorem inner_matVecMul_right {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, matVecMul M y⟫_ℝ = ⟪matVecMul Mᵀ x, y⟫_ℝ :=
  (inner_matVecMul_left Mᵀ x y).symm.trans (by simp)

/-- Symmetry of the bilinear form `⟪matVecMul S ·, ·⟫_ℝ` for a symmetric matrix `S`. -/
theorem inner_matVecMul_symm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪matVecMul S x, y⟫_ℝ = ⟪x, matVecMul S y⟫_ℝ := by
  simpa [hS.eq] using inner_matVecMul_left S x y

/-- Norm bound `‖matVecMul M x‖ ≤ ‖M‖ * ‖x‖` in the Frobenius matrix norm. -/
theorem norm_matVecMul_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ‖matVecMul M x‖ ≤ ‖M‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
  have hrow (i : Fin n) : ((M *ᵥ x.ofLp) i) ^ 2 ≤ (∑ j : Fin m, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (M i)) x
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm, EuclideanSpace.real_norm_sq_eq]
      using hsq
  have hsum_norm : ∑ i : Fin n, ∑ j : Fin m, (M i j) ^ 2 = ‖M‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, ‖M i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hdef : ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin m, ‖M i j‖ ^ (2 : ℝ) := by
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    rw [hdef]
    simp [Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : Fin n, ((matVecMul M x).ofLp i) ^ 2
        = ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2 := by simp
    _ ≤ ∑ i : Fin n, (∑ j : Fin m, (M i j) ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin n, ∑ j : Fin m, (M i j) ^ 2) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]
    _ = ‖M‖ ^ 2 * ‖x‖ ^ 2 := by rw [hsum_norm]

/-- Bundled continuous linear map associated with `matVecMul M`. -/
def matVecCLM {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := matVecMul M
      map_add' := matVecMul_add M
      map_smul' := fun c x ↦ by simp [matVecMul_smul] }
    ‖M‖ (norm_matVecMul_le M)

/-- Pointwise evaluation of `matVecCLM`. -/
@[simp, grind =] theorem matVecCLM_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : matVecCLM M x = matVecMul M x := by rfl

/-- Operator norm bound `‖matVecCLM M‖ ≤ ‖M‖`. -/
theorem norm_matVecCLM_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ‖matVecCLM M‖ ≤ ‖M‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg M) (norm_matVecMul_le M)

/-- Joint continuity of `(M, x) ↦ matVecMul M x`. -/
@[fun_prop] theorem continuous_matVecMul {n m : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin m) ↦
      matVecMul p.1 p.2) := by
  have hpi : Continuous (fun p : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin m) ↦
      p.1 *ᵥ p.2.ofLp) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_fst.matrix_elem i j).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_snd)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hpi

/-- Nonnegativity of `⟪matVecMul S x, x⟫_ℝ` for positive semidefinite `S`. -/
theorem posSemidef_inner_matVecMul_nonneg {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪matVecMul S x, x⟫_ℝ := by
  have h := hS.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, matVecMul_def, dotProduct_comm] using h

/-- Strict positivity of `⟪matVecMul S x, x⟫_ℝ` for positive definite `S`. -/
theorem posDef_inner_matVecMul_pos {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ⟪matVecMul S x, x⟫_ℝ := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  have h := hS.dotProduct_mulVec_pos hx'
  simp only [star_trivial] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, matVecMul_def, dotProduct_comm] using h

/-- Characterization of `PosSemidef` via `⟪matVecMul S x, x⟫_ℝ ≥ 0`. -/
theorem posSemidef_iff_isSymm_and_inner_nonneg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    S.PosSemidef ↔ S.IsSymm ∧ ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪matVecMul S x, x⟫_ℝ := by
  refine ⟨fun h ↦ ⟨h.1, fun x ↦ posSemidef_inner_matVecMul_nonneg h x⟩, fun ⟨hSymm, hnn⟩ ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun x ↦ ?_
  simpa [EuclideanSpace.inner_eq_star_dotProduct, matVecMul_def, dotProduct_comm] using
    hnn (WithLp.toLp 2 x)

/-- Characterization of `PosDef` via `⟪matVecMul S x, x⟫_ℝ > 0`. -/
theorem posDef_iff_isSymm_and_inner_pos {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    S.PosDef ↔ S.IsSymm ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪matVecMul S x, x⟫_ℝ := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx ↦ posDef_inner_matVecMul_pos h hx⟩, fun ⟨hSymm, hpos⟩ ↦ ?_⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSymm, fun x hx ↦ ?_⟩
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h ↦
    hx (by ext i; exact congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) h)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, matVecMul_def, dotProduct_comm] using
    hpos (WithLp.toLp 2 x) hx'

end MatrixVectorHelpers

/-! ### 2. Deterministic & Stochastic Process Spaces -/

section DetSpaces

section MemDetLinfty

variable {E : Type*} [NormedAddCommGroup E]

/-- Deterministic essentially bounded Borel-measurable functions on `[0, T]`, modeling
$\mathcal{L}^\infty(0, T; \mathbb{M})$. -/
@[expose] def MemDetLinfty (T : ℝ≥0) (v : ℝ → E) : Prop :=
  StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict v) ∧
    MemLp v ⊤ (volume.restrict (Icc (0 : ℝ) T))

/-- Definitional expansion of `MemDetLinfty`. -/
theorem memDetLinfty_def (T : ℝ≥0) (v : ℝ → E) :
    MemDetLinfty T v =
      (StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict v) ∧
        MemLp v ⊤ (volume.restrict (Icc (0 : ℝ) T))) := by rfl

/-- Characterization of `MemDetLinfty`. -/
@[simp, grind =] theorem memDetLinfty_iff (T : ℝ≥0) (v : ℝ → E) :
    MemDetLinfty T v ↔
      StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict v) ∧
        MemLp v ⊤ (volume.restrict (Icc (0 : ℝ) T)) := by rfl

/-- Characterization of `MemDetLinfty` via Borel measurability on `[0, T]` and an almost-everywhere
norm bound. -/
theorem memDetLinfty_iff_exists_ae_norm_le (T : ℝ≥0) (v : ℝ → E) :
    MemDetLinfty T v ↔
      StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict v) ∧
        ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖v t‖ ≤ C := by
  constructor
  · rintro ⟨hsm, hlp⟩
    refine ⟨hsm, (eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ?_).elim fun C hC ↦
      ⟨(C : ℝ), C.coe_nonneg, hC⟩⟩
    rw [← eLpNorm_exponent_top hlp.aestronglyMeasurable]
    exact hlp.eLpNorm_lt_top
  · rintro ⟨hsm, C, _, hC⟩
    refine ⟨hsm, memLp_top_of_bound ?_ C hC⟩
    have hae : AEStronglyMeasurable (Function.extend Subtype.val ((Icc (0 : ℝ) T).domRestrict v)
        fun _ ↦ (0 : E)) (volume.restrict (Icc (0 : ℝ) T)) :=
      ((MeasurableEmbedding.subtype_coe measurableSet_Icc).stronglyMeasurable_extend hsm
        stronglyMeasurable_const).aestronglyMeasurable
    refine hae.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change Function.extend Subtype.val ((Icc (0 : ℝ) T).domRestrict v) (fun _ ↦ (0 : E))
      (Subtype.val (⟨t, ht⟩ : Icc (0 : ℝ) T)) = v t
    rw [Subtype.coe_injective.extend_apply]; rfl

/-- Extracts an a.e. uniform norm bound from `MemDetLinfty`. -/
theorem MemDetLinfty.exists_ae_norm_le {T : ℝ≥0} {v : ℝ → E} (hv : MemDetLinfty T v) :
    ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖v t‖ ≤ C :=
  ((memDetLinfty_iff_exists_ae_norm_le T v).mp hv).2

/-- Strong measurability on `Set.Iic T` induced by `MemDetLinfty`. -/
theorem MemDetLinfty.stronglyMeasurable_Iic {T : ℝ≥0} {v : ℝ → E} (hv : MemDetLinfty T v) :
    StronglyMeasurable (fun t : Set.Iic T ↦ v (t : ℝ)) := by
  let incl : Set.Iic T → Icc (0 : ℝ) T := fun t ↦
    ⟨(t : ℝ), ⟨t.1.coe_nonneg, NNReal.coe_le_coe.mpr t.2⟩⟩
  have hincl : Measurable incl :=
    (NNReal.continuous_coe.measurable.comp measurable_subtype_coe).subtype_mk
  exact hv.1.comp_measurable hincl

/-- Zero belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_zero (T : ℝ≥0) :
    MemDetLinfty T (0 : ℝ → E) := ⟨stronglyMeasurable_const, MemLp.zero⟩

/-- Constant functions belong to `MemDetLinfty T`. -/
theorem memDetLinfty_const (T : ℝ≥0) (c : E) :
    MemDetLinfty T (fun _ ↦ c) :=
  ⟨stronglyMeasurable_const,
    memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (.of_forall fun _ ↦ le_rfl)⟩

/-- Closure of `MemDetLinfty T` under addition. -/
theorem MemDetLinfty.add {T : ℝ≥0} {u v : ℝ → E}
    (hu : MemDetLinfty T u) (hv : MemDetLinfty T v) : MemDetLinfty T (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

/-- Closure of `MemDetLinfty T` under negation. -/
theorem MemDetLinfty.neg {T : ℝ≥0} {v : ℝ → E}
    (hv : MemDetLinfty T v) : MemDetLinfty T (-v) := ⟨hv.1.neg, hv.2.neg⟩

/-- Closure of `MemDetLinfty T` under subtraction. -/
theorem MemDetLinfty.sub {T : ℝ≥0} {u v : ℝ → E}
    (hu : MemDetLinfty T u) (hv : MemDetLinfty T v) : MemDetLinfty T (u - v) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

/-- Closure of `MemDetLinfty T` under scalar multiplication. -/
theorem MemDetLinfty.smul [NormedSpace ℝ E] {T : ℝ≥0} (c : ℝ) {v : ℝ → E} (hv : MemDetLinfty T v) :
    MemDetLinfty T (fun t ↦ c • v t) := ⟨hv.1.const_smul c, hv.2.const_smul c⟩

/-- Functions continuous on `[0, T]` belong to `MemDetLinfty T`. -/
theorem memDetLinfty_of_continuousOn
    {T : ℝ≥0} {v : ℝ → E} (hv : ContinuousOn v (Icc (0 : ℝ) T)) : MemDetLinfty T v := by
  have hcont : Continuous ((Icc (0 : ℝ) T).domRestrict v) :=
    continuousOn_iff_continuous_domRestrict.mp hv
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hv).isBounded.exists_norm_le
  refine (memDetLinfty_iff_exists_ae_norm_le T v).mpr ⟨hcont.stronglyMeasurable, max C 0,
    le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hC (v t) (mem_image_of_mem v ht)).trans (le_max_left _ _)

/-- Closure of `MemDetLinfty T` under matrix multiplication. -/
theorem MemDetLinfty.mul {n k m : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin n) (Fin k) ℝ} {N : ℝ → Matrix (Fin k) (Fin m) ℝ}
    (hM : MemDetLinfty T M) (hN : MemDetLinfty T N) :
    MemDetLinfty T (fun t ↦ M t * N t) := by
  obtain ⟨CM, hCM0, hCM⟩ := hM.exists_ae_norm_le
  obtain ⟨CN, hCN0, hCN⟩ := hN.exists_ae_norm_le
  refine (memDetLinfty_iff_exists_ae_norm_le T _).mpr ⟨?_, CM * CN, mul_nonneg hCM0 hCN0, ?_⟩
  · exact (continuous_fst.matrix_mul continuous_snd).comp_stronglyMeasurable (hM.1.prodMk hN.1)
  · filter_upwards [hCM, hCN] with t htM htN
    exact (Matrix.frobenius_norm_mul (M t) (N t)).trans (mul_le_mul htM htN (norm_nonneg _) hCM0)

/-- Closure of `MemDetLinfty T` under matrix transpose. -/
theorem MemDetLinfty.transpose {n m : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} (hM : MemDetLinfty T M) :
    MemDetLinfty T (fun t ↦ (M t)ᵀ) := by
  obtain ⟨C, hC0, hC⟩ := hM.exists_ae_norm_le
  refine (memDetLinfty_iff_exists_ae_norm_le T _).mpr
    ⟨continuous_id.matrix_transpose.comp_stronglyMeasurable hM.1, C, hC0, ?_⟩
  filter_upwards [hC] with t ht; simpa using ht

/-- Matrix inversion preserves strong measurability on `[0, T]` via `Matrix.inv_def`. -/
theorem stronglyMeasurable_domRestrict_matrix_inv {n : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict M)) :
    StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict (fun t ↦ (M t)⁻¹)) := by
  have hdet : Measurable (fun t : Icc (0 : ℝ) T ↦ (M t).det) :=
    continuous_id.matrix_det.measurable.comp hM.measurable
  have hdet_sm : StronglyMeasurable (fun t : Icc (0 : ℝ) T ↦ ((M t).det)⁻¹) :=
    hdet.inv.stronglyMeasurable
  have hadj_sm : StronglyMeasurable (fun t : Icc (0 : ℝ) T ↦ (M t).adjugate) :=
    continuous_id.matrix_adjugate.comp_stronglyMeasurable hM
  have heq : ((Icc (0 : ℝ) T).domRestrict (fun t ↦ (M t)⁻¹)) =
      fun t : Icc (0 : ℝ) T ↦ ((M t).det)⁻¹ • (M t).adjugate := by
    ext t i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact hdet_sm.smul hadj_sm

/-- `MemDetLinfty` closure under pointwise matrix inversion given an almost-everywhere bound on
`(M t)⁻¹`. -/
theorem MemDetLinfty.inv_of_ae_norm_le {n : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : MemDetLinfty T M)
    (hinv : ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖(M t)⁻¹‖ ≤ C) :
    MemDetLinfty T (fun t ↦ (M t)⁻¹) :=
  (memDetLinfty_iff_exists_ae_norm_le T _).mpr
    ⟨stronglyMeasurable_domRestrict_matrix_inv hM.1, hinv⟩

/-- Functions in `MemDetLinfty T` are integrable on `[0, T]`. -/
theorem MemDetLinfty.integrableOn
    {T : ℝ≥0} {v : ℝ → E} (hv : MemDetLinfty T v) : IntegrableOn v (Icc (0 : ℝ) T) :=
  (hv.2.mono_exponent le_top).integrable le_rfl

end MemDetLinfty

/-- Uniform positive definiteness (`S ≫ 0`) on `[0, T]` (`lines 204–205` of `main.tex`). -/
@[expose] def IsUniformlyPosDefOn {k : ℕ} (T : ℝ≥0) (S : ℝ → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t).IsSymm) ∧
    ∃ α > 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ x : EuclideanSpace ℝ (Fin k),
      α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ

/-- Definitional expansion of `IsUniformlyPosDefOn`. -/
theorem isUniformlyPosDefOn_def {k : ℕ} (T : ℝ≥0) (S : ℝ → Matrix (Fin k) (Fin k) ℝ) :
    IsUniformlyPosDefOn T S = ((∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t).IsSymm) ∧
      ∃ α > 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ x : EuclideanSpace ℝ (Fin k),
        α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ) := by rfl

/-- Characterization of `IsUniformlyPosDefOn`. -/
@[simp, grind =] theorem isUniformlyPosDefOn_iff {k : ℕ} (T : ℝ≥0)
    (S : ℝ → Matrix (Fin k) (Fin k) ℝ) :
    IsUniformlyPosDefOn T S ↔ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t).IsSymm) ∧
      ∃ α > 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ x : EuclideanSpace ℝ (Fin k),
        α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ := by rfl

/-- Equivalence of `IsUniformlyPosDefOn` with a.e. positive semidefiniteness of `S t - α • 1`. -/
theorem isUniformlyPosDefOn_iff_ae_posSemidef {k : ℕ} (T : ℝ≥0)
    (S : ℝ → Matrix (Fin k) (Fin k) ℝ) :
    IsUniformlyPosDefOn T S ↔
      ∃ α : ℝ, α > 0 ∧ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t - α • 1).PosSemidef := by
  constructor
  · rintro ⟨hSymm, α, hα, hquad⟩
    refine ⟨α, hα, ?_⟩
    filter_upwards [hSymm, hquad] with t htSymm htQuad
    refine (posSemidef_iff_isSymm_and_inner_nonneg (S t - α • 1)).mpr
      ⟨htSymm.sub (Matrix.isSymm_one.smul α), fun x ↦ ?_⟩
    rw [sub_matVecMul, smul_matVecMul, one_matVecMul, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial]
    linarith [htQuad x]
  · rintro ⟨α, hα, hpsd⟩
    have hSymm : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t).IsSymm := by
      filter_upwards [hpsd] with t ht
      have hadd : (S t - α • 1 + α • 1).IsSymm := ht.1.add (Matrix.isSymm_one.smul α)
      simpa only [sub_add_cancel] using hadd
    refine ⟨hSymm, α, hα, ?_⟩
    filter_upwards [hpsd] with t ht x
    have hnn := posSemidef_inner_matVecMul_nonneg ht x
    rw [sub_matVecMul, smul_matVecMul, one_matVecMul, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial] at hnn
    linarith

/-- For a continuous symmetric matrix-valued function on `[0, T]` with `k > 0`, pointwise positive
definiteness on `[0, T]` implies `IsUniformlyPosDefOn T S`. -/
theorem isUniformlyPosDefOn_of_continuousOn {k : ℕ} [NeZero k] {T : ℝ≥0}
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hcont : ContinuousOn S (Icc (0 : ℝ) T))
    (hSymm : ∀ t ∈ Icc (0 : ℝ) T, (S t).IsSymm) (hpd : ∀ t ∈ Icc (0 : ℝ) T, (S t).PosDef) :
    IsUniformlyPosDefOn T S := by
  let K : Set (Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin k)) :=
    Set.univ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1
  have hK_ne : K.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single (0 : Fin k) 1
    have he0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]; simp [e0]
    exact ⟨(⟨0, ⟨le_rfl, T.coe_nonneg⟩⟩, e0), Set.mem_univ _, he0⟩
  let Φ : Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin k) → ℝ := fun p ↦ ⟪matVecMul (S p.1) p.2, p.2⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    (continuous_matVecMul.comp (((continuousOn_iff_continuous_domRestrict.mp hcont).comp
      continuous_fst).prodMk continuous_snd)).inner continuous_snd
  obtain ⟨p₀, hp₀K, hp₀_min⟩ :=
    (isCompact_univ.prod (isCompact_sphere 0 1)).exists_isMinOn hK_ne hΦ_cont.continuousOn
  have hp₀_ne : p₀.2 ≠ 0 := fun h0 ↦ by have hs : dist p₀.2 0 = 1 := hp₀K.2; simp [h0] at hs
  refine ⟨(ae_restrict_mem measurableSet_Icc).mono hSymm, Φ p₀,
    posDef_inner_matVecMul_pos (hpd p₀.1 p₀.1.2) hp₀_ne, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin k) := (‖x‖⁻¹) • x
    have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnx.ne']
    have hmin : Φ p₀ ≤ Φ (⟨t, ht⟩, u) :=
      hp₀_min (show (⟨t, ht⟩, u) ∈ K from ⟨Set.mem_univ _, hu_sphere⟩)
    have hscale : Φ (⟨t, ht⟩, u) = (‖x‖ ^ 2)⁻¹ * ⟪matVecMul (S t) x, x⟫_ℝ := by
      simp only [Φ, u, matVecMul_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [hscale] at hmin
    have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
    calc Φ p₀ * ‖x‖ ^ 2
        ≤ ((‖x‖ ^ 2)⁻¹ * ⟪matVecMul (S t) x, x⟫_ℝ) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hsq_pos.le
      _ = ⟪matVecMul (S t) x, x⟫_ℝ := by
          rw [mul_assoc, mul_comm _ (‖x‖ ^ 2), ← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]

private lemma exists_seq_mem_and_tendsto_Icc {T : ℝ≥0} (hT : 0 < T)
    {P : ℝ → Prop} (hP : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), P s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Icc (0 : ℝ) T ∧ P (s n)) ∧ Tendsto s atTop (𝓝 t) := by
  let A : Set ℝ := {s ∈ Icc (0 : ℝ) T | P s}
  have hA_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), s ∈ A := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hP] with s hs hps; exact ⟨hs, hps⟩
  have hball (n : ℕ) : ∃ s ∈ A, s ∈ Metric.ball t (1 / (n + 1 : ℝ)) := by
    have hpos : 0 < volume (Icc (0 : ℝ) T ∩ Metric.ball t (1 / (n + 1 : ℝ))) := by
      rw [Real.ball_eq_Ioo]
      have hab : 0 < (T : ℝ) := hT
      have hlo : max (0 : ℝ) (t - 1 / (n + 1 : ℝ)) < min (T : ℝ) (t + 1 / (n + 1 : ℝ)) := by
        have h1 : (0 : ℝ) ≤ t := ht.1; have h2 : t ≤ (T : ℝ) := ht.2
        have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        simp only [lt_min_iff, max_lt_iff]; exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub : Ioo (max (0 : ℝ) (t - 1 / (n + 1 : ℝ))) (min (T : ℝ) (t + 1 / (n + 1 : ℝ))) ⊆
          Icc (0 : ℝ) T ∩ Ioo (t - 1 / (n + 1 : ℝ)) (t + 1 / (n + 1 : ℝ)) := fun y hy ↦
        ⟨⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩,
          (le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hlo
    have hmeas : volume.restrict (Icc (0 : ℝ) T) (Metric.ball t (1 / (n + 1 : ℝ))) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm]; exact hpos.ne'
    have hnot : ¬ ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
        s ∉ Metric.ball t (1 / (n + 1 : ℝ)) := fun hnull ↦ by
      apply hmeas; rw [ae_iff] at hnull; convert hnull using 2; ext x; simp
    by_contra hnone; push Not at hnone
    exact hnot (hA_ae.mono fun s hs ↦ hnone s hs)
  choose s hsA hsB using hball
  refine ⟨s, hsA, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hsB n).trans (lt_of_le_of_lt ?_ hN)⟩
  gcongr

private lemma exists_seq_tendsto_Icc {X : Type*} [TopologicalSpace X] {T : ℝ≥0} (hT : 0 < T)
    {S : ℝ → X} (hcont : ContinuousOn S (Icc (0 : ℝ) T)) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), P s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ s : ℕ → ℝ, (∀ n, P (s n)) ∧ Tendsto (fun n ↦ S (s n)) atTop (𝓝 (S t)) := by
  obtain ⟨s, hs, hs_lim⟩ := exists_seq_mem_and_tendsto_Icc hT hP ht
  exact ⟨s, fun n ↦ (hs n).2, (hcont t ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
      (.of_forall fun n ↦ (hs n).1))⟩

/-- For a continuous matrix function on `[0, T]` with `0 < T`, `IsUniformlyPosDefOn T S` gives a
uniform coercivity bound everywhere on `[0, T]`. -/
theorem IsUniformlyPosDefOn.forall_mem_Icc_of_continuousOn {k : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hS : IsUniformlyPosDefOn T S)
    (hcont : ContinuousOn S (Icc (0 : ℝ) T)) :
    ∃ α > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin k),
      α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ := by
  obtain ⟨_, α, hα, hquad⟩ := hS
  refine ⟨α, hα, fun t ht x ↦ ?_⟩
  obtain ⟨s, hs, hS_lim⟩ := exists_seq_tendsto_Icc hT hcont hquad ht
  have hval_lim : Tendsto (fun n ↦ ⟪matVecMul (S (s n)) x, x⟫_ℝ) atTop
      (𝓝 ⟪matVecMul (S t) x, x⟫_ℝ) :=
    ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
      continuous_const).tendsto (S t) |>.comp hS_lim
  exact ge_of_tendsto hval_lim (.of_forall fun n ↦ hs n x)

/-- Continuity-based characterization of `IsUniformlyPosDefOn` when `0 < T`. -/
theorem isUniformlyPosDefOn_iff_of_continuousOn {k : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hcont : ContinuousOn S (Icc (0 : ℝ) T)) :
    IsUniformlyPosDefOn T S ↔
      (∀ t ∈ Icc (0 : ℝ) T, (S t).IsSymm) ∧
        ∃ α > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin k),
          α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ := by
  refine ⟨fun hS ↦ ?_, fun ⟨hSymm, α, hα, hquad⟩ ↦
    ⟨(ae_restrict_mem measurableSet_Icc).mono hSymm, α, hα,
      (ae_restrict_mem measurableSet_Icc).mono hquad⟩⟩
  obtain ⟨α, hα, hquad⟩ := hS.forall_mem_Icc_of_continuousOn hT hcont
  refine ⟨fun t ht ↦ ?_, α, hα, hquad⟩
  obtain ⟨s, hs, hS_lim⟩ := exists_seq_tendsto_Icc hT hcont hS.1 ht
  have hST_lim : Tendsto (fun n ↦ (S (s n))ᵀ) atTop (𝓝 (S t)ᵀ) :=
    continuous_id.matrix_transpose.tendsto (S t) |>.comp hS_lim
  rw [show (fun n ↦ (S (s n))ᵀ) = fun n ↦ S (s n) from funext fun n ↦ (hs n).eq] at hST_lim
  exact (tendsto_nhds_unique hS_lim hST_lim).symm

/-- If `IsUniformlyPosDefOn T S` holds, then `S t` is a.e. a unit with `‖(S t)⁻¹‖ ≤ √k / α`. -/
theorem IsUniformlyPosDefOn.ae_isUnit_and_inv_norm_le {k : ℕ} {T : ℝ≥0}
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hS : IsUniformlyPosDefOn T S) :
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (S t)) ∧
      ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖(S t)⁻¹‖ ≤ C := by
  obtain ⟨hSymm, α, hα, hquad⟩ := hS
  have hpd_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t).PosDef := by
    filter_upwards [hSymm, hquad] with t htSymm htQuad
    refine (posDef_iff_isSymm_and_inner_pos (S t)).mpr ⟨htSymm, fun x hx ↦ ?_⟩
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    exact lt_of_lt_of_le (mul_pos hα hpos) (htQuad x)
  have hunit_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (S t) :=
    hpd_ae.mono fun t ht ↦ ht.isUnit
  refine ⟨hunit_ae, Real.sqrt k / α, by positivity, ?_⟩
  filter_upwards [hunit_ae, hquad] with t htUnit htQuad
  have hcol (j : Fin k) : ‖matVecMul (S t)⁻¹ (EuclideanSpace.single j 1)‖ ≤ 1 / α := by
    let y : EuclideanSpace ℝ (Fin k) := matVecMul (S t)⁻¹ (EuclideanSpace.single j 1)
    by_cases hy : y = 0
    · simpa [y, hy] using div_nonneg zero_le_one hα.le
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hSy : matVecMul (S t) y = EuclideanSpace.single j 1 := by
        rw [matVecMul_matVecMul, Matrix.mul_nonsing_inv (S t) (Matrix.isUnit_iff_isUnit_det _ |>.mp
          htUnit), one_matVecMul]
      have hcs : α * ‖y‖ ^ 2 ≤ ‖y‖ := by
        calc α * ‖y‖ ^ 2 ≤ ⟪matVecMul (S t) y, y⟫_ℝ := htQuad y
          _ = ⟪EuclideanSpace.single j (1 : ℝ), y⟫_ℝ := by rw [hSy]
          _ ≤ ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin k))‖ * ‖y‖ :=
              real_inner_le_norm _ _
          _ = ‖y‖ := by simp
      have hle : α * ‖y‖ ≤ 1 := by nlinarith
      rwa [le_div_iff₀ hα, mul_comm]
  have hsum : ∑ i : Fin k, ∑ j : Fin k, ((S t)⁻¹ i j) ^ 2 ≤ (k : ℝ) * (1 / α) ^ 2 := by
    have hswap : ∑ i : Fin k, ∑ j : Fin k, ((S t)⁻¹ i j) ^ 2 =
        ∑ j : Fin k, ‖matVecMul (S t)⁻¹ (EuclideanSpace.single j 1)‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heval : (matVecMul (S t)⁻¹ (EuclideanSpace.single j 1)).ofLp i = (S t)⁻¹ i j := by
        simp [matVecMul_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single]
      rw [heval]
    rw [hswap]
    calc ∑ j : Fin k, ‖matVecMul (S t)⁻¹ (EuclideanSpace.single j 1)‖ ^ 2
        ≤ ∑ _ : Fin k, (1 / α) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
      _ = (k : ℝ) * (1 / α) ^ 2 := by simp
  have hnorm_sq : ‖(S t)⁻¹‖ ^ 2 = ∑ i : Fin k, ∑ j : Fin k, ((S t)⁻¹ i j) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ‖(S t)⁻¹ i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num [Real.norm_eq_abs, sq_abs]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  simpa [one_div, inv_pow, div_eq_mul_inv] using hsum

/-- If `MemDetLinfty T S` and `IsUniformlyPosDefOn T S`, then `(fun t ↦ (S t)⁻¹)` belongs to
`MemDetLinfty T` and is `IsUniformlyPosDefOn T`. -/
theorem IsUniformlyPosDefOn.memDetLinfty_inv {k : ℕ} {T : ℝ≥0}
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hSm : MemDetLinfty T S) (hS : IsUniformlyPosDefOn T S) :
    MemDetLinfty T (fun t ↦ (S t)⁻¹) :=
  hSm.inv_of_ae_norm_le hS.ae_isUnit_and_inv_norm_le.2

end DetSpaces

section ProcessSpaces

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

section MemAtTimeL2

variable [NormedAddCommGroup E]

/-- Random variable belonging to $\mathcal{L}^2_{\mathcal{F}_t}(\Omega; E)$
(`line 207` of `main.tex`). -/
@[expose] def MemAtTimeL2 (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) (ζ : Ω → E) : Prop :=
  StronglyMeasurable[ℱ t] ζ ∧ MemLp ζ 2 P

/-- Definitional expansion of `MemAtTimeL2`. -/
theorem memAtTimeL2_def
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) (ζ : Ω → E) :
    MemAtTimeL2 ℱ P t ζ = (StronglyMeasurable[ℱ t] ζ ∧ MemLp ζ 2 P) := by rfl

/-- Characterization of `MemAtTimeL2`. -/
@[simp, grind =] theorem memAtTimeL2_iff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0)
    (ζ : Ω → E) :
    MemAtTimeL2 ℱ P t ζ ↔ StronglyMeasurable[ℱ t] ζ ∧ MemLp ζ 2 P := by rfl

/-- Zero belongs to `MemAtTimeL2 ℱ P t`. -/
theorem memAtTimeL2_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) :
    MemAtTimeL2 ℱ P t (0 : Ω → E) := ⟨stronglyMeasurable_zero, MemLp.zero⟩

/-- Constant random variables belong to `MemAtTimeL2 ℱ P t`. -/
theorem memAtTimeL2_const
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℝ≥0) (c : E) :
    MemAtTimeL2 ℱ P t (fun _ ↦ c) := ⟨stronglyMeasurable_const, memLp_const c⟩

/-- Closure of `MemAtTimeL2` under addition. -/
theorem MemAtTimeL2.add
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t : ℝ≥0} {ξ η : Ω → E}
    (hξ : MemAtTimeL2 ℱ P t ξ) (hη : MemAtTimeL2 ℱ P t η) : MemAtTimeL2 ℱ P t (ξ + η) :=
  ⟨hξ.1.add hη.1, hξ.2.add hη.2⟩

/-- Closure of `MemAtTimeL2` under negation. -/
theorem MemAtTimeL2.neg
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t : ℝ≥0} {ξ : Ω → E}
    (hξ : MemAtTimeL2 ℱ P t ξ) : MemAtTimeL2 ℱ P t (-ξ) := ⟨hξ.1.neg, hξ.2.neg⟩

/-- Closure of `MemAtTimeL2` under subtraction. -/
theorem MemAtTimeL2.sub
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t : ℝ≥0} {ξ η : Ω → E}
    (hξ : MemAtTimeL2 ℱ P t ξ) (hη : MemAtTimeL2 ℱ P t η) : MemAtTimeL2 ℱ P t (ξ - η) :=
  ⟨hξ.1.sub hη.1, hξ.2.sub hη.2⟩

/-- Closure of `MemAtTimeL2` under scalar multiplication. -/
theorem MemAtTimeL2.smul
    [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t : ℝ≥0} (c : ℝ) {ξ : Ω → E}
    (hξ : MemAtTimeL2 ℱ P t ξ) : MemAtTimeL2 ℱ P t (fun ω ↦ c • ξ ω) :=
  ⟨hξ.1.const_smul c, hξ.2.const_smul c⟩

/-- Action of a matrix on `MemAtTimeL2`. -/
theorem MemAtTimeL2.matVecMul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t : ℝ≥0} {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) {ξ : Ω → EuclideanSpace ℝ (Fin m)}
    (hξ : MemAtTimeL2 ℱ P t ξ) :
    MemAtTimeL2 ℱ P t (fun ω ↦ Papers.arxiv_2412_20650.matVecMul M (ξ ω)) := by
  refine ⟨(matVecCLM M).continuous.comp_stronglyMeasurable hξ.1, ?_⟩
  refine hξ.2.of_le_mul (c := ‖M‖) ((matVecCLM M).continuous.comp_aestronglyMeasurable
    hξ.2.aestronglyMeasurable) (.of_forall fun ω ↦ norm_matVecMul_le M (ξ ω))

/-- Monotonicity of `MemAtTimeL2` with respect to filtration time. -/
theorem MemAtTimeL2.mono_time
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s t : ℝ≥0} (hst : s ≤ t) {ζ : Ω → E}
    (hζ : MemAtTimeL2 ℱ P s ζ) : MemAtTimeL2 ℱ P t ζ := ⟨hζ.1.mono (ℱ.mono hst), hζ.2⟩

/-- Coordinate projection preserves `MemAtTimeL2`. -/
theorem MemAtTimeL2.coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t : ℝ≥0} {d : ℕ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : MemAtTimeL2 ℱ P t ξ) (i : Fin d) :
    MemAtTimeL2 ℱ P t (fun ω ↦ (ξ ω).ofLp i) :=
  ⟨(PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable hξ.1,
    hξ.2.of_le ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      hξ.2.aestronglyMeasurable) (.of_forall fun ω ↦ PiLp.norm_apply_le (ξ ω) i)⟩

end MemAtTimeL2

section IsProgMeasurableOn

variable [TopologicalSpace E]

/-- Strong progressive measurability on the finite horizon `[0, T]`. -/
@[expose] def IsProgMeasurableOn
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) : Prop :=
  ∀ t ≤ T, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
    (fun p : Set.Iic t × Ω ↦ v p.1.1 p.2)

/-- Definitional expansion of `IsProgMeasurableOn`. -/
theorem isProgMeasurableOn_def
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) :
    IsProgMeasurableOn ℱ T v =
      ∀ t ≤ T, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Set.Iic t × Ω ↦ v p.1.1 p.2) := by rfl

/-- Characterization of `IsProgMeasurableOn`. -/
@[simp, grind =] theorem isProgMeasurableOn_iff (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (v : ℝ≥0 → Ω → E) :
    IsProgMeasurableOn ℱ T v ↔
      ∀ t ≤ T, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Set.Iic t × Ω ↦ v p.1.1 p.2) := by rfl

/-- Zero is progressively measurable on `[0, T]`. -/
theorem isProgMeasurableOn_zero [Zero E] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsProgMeasurableOn ℱ T (0 : ℝ≥0 → Ω → E) := fun _ _ ↦ stronglyMeasurable_zero

/-- Deterministic constants are progressively measurable on `[0, T]`. -/
theorem isProgMeasurableOn_const (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (c : E) :
    IsProgMeasurableOn ℱ T (fun _ _ ↦ c) := fun _ _ ↦ stronglyMeasurable_const

/-- Closure of `IsProgMeasurableOn` under addition. -/
theorem IsProgMeasurableOn.add
    [Add E] [ContinuousAdd E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (hu : IsProgMeasurableOn ℱ T u) (hv : IsProgMeasurableOn ℱ T v) :
    IsProgMeasurableOn ℱ T (u + v) := fun t ht ↦ (hu t ht).add (hv t ht)

/-- Closure of `IsProgMeasurableOn` under negation. -/
theorem IsProgMeasurableOn.neg
    [Neg E] [ContinuousNeg E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : IsProgMeasurableOn ℱ T v) : IsProgMeasurableOn ℱ T (-v) := fun t ht ↦ (hv t ht).neg

/-- Closure of `IsProgMeasurableOn` under subtraction. -/
theorem IsProgMeasurableOn.sub
    [Sub E] [ContinuousSub E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (hu : IsProgMeasurableOn ℱ T u) (hv : IsProgMeasurableOn ℱ T v) :
    IsProgMeasurableOn ℱ T (u - v) := fun t ht ↦ (hu t ht).sub (hv t ht)

/-- Closure of `IsProgMeasurableOn` under scalar multiplication. -/
theorem IsProgMeasurableOn.smul
    [SMul ℝ E] [ContinuousConstSMul ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (c : ℝ)
    {v : ℝ≥0 → Ω → E} (hv : IsProgMeasurableOn ℱ T v) :
    IsProgMeasurableOn ℱ T (fun t ω ↦ c • v t ω) := fun t ht ↦ (hv t ht).const_smul c

/-- Restriction of `IsProgMeasurableOn` to shorter horizons. -/
theorem IsProgMeasurableOn.mono
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (hST : S ≤ T) {v : ℝ≥0 → Ω → E}
    (hv : IsProgMeasurableOn ℱ T v) : IsProgMeasurableOn ℱ S v := fun t ht ↦ hv t (ht.trans hST)

/-- Fixed-time `ℱ t`-measurability of `IsProgMeasurableOn`. -/
theorem IsProgMeasurableOn.stronglyMeasurable_eval
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : IsProgMeasurableOn ℱ T v) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (v t) := by
  have hm : @Measurable Ω (Set.Iic t × Ω) (ℱ t) (Subtype.instMeasurableSpace.prod (ℱ t))
      (fun ω ↦ (⟨t, le_rfl⟩, ω)) := measurable_const.prodMk measurable_id
  exact (hv t ht).comp_measurable hm

/-- Joint strong measurability on `[0, T] × Ω`. -/
theorem IsProgMeasurableOn.stronglyMeasurable_uncurry
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : IsProgMeasurableOn ℱ T v) :
    StronglyMeasurable (fun p : Set.Iic T × Ω ↦ v p.1.1 p.2) :=
  (hv T le_rfl).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))

/-- Coordinate projections preserve `IsProgMeasurableOn`. -/
theorem IsProgMeasurableOn.coord
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d : ℕ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hv : IsProgMeasurableOn ℱ T v) (i : Fin d) :
    IsProgMeasurableOn ℱ T (fun t ω ↦ (v t ω).ofLp i) := fun t ht ↦
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable (hv t ht)

/-- Coordinatewise characterization of `IsProgMeasurableOn`. -/
theorem isProgMeasurableOn_of_forall_coord
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d : ℕ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin d, IsProgMeasurableOn ℱ T (fun t ω ↦ (v t ω).ofLp i)) :
    IsProgMeasurableOn ℱ T v := by
  intro t ht
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hpi : StronglyMeasurable[m] (fun p : Set.Iic t × Ω ↦ (v p.1.1 p.2).ofLp) := by
    let _ : MeasurableSpace (Fin d → ℝ) := MeasurableSpace.pi
    have _ : BorelSpace (Fin d → ℝ) := inferInstance
    have hmeas : @Measurable (Set.Iic t × Ω) (Fin d → ℝ) m MeasurableSpace.pi
        (fun p : Set.Iic t × Ω ↦ (v p.1.1 p.2).ofLp) :=
      measurable_pi_iff.mpr fun i ↦ (hv i t ht).measurable
    exact hmeas.stronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi

/-- Strongly predictable processes are `IsProgMeasurableOn`. -/
theorem isProgMeasurableOn_of_isStronglyPredictable
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : IsStronglyPredictable ℱ v) : IsProgMeasurableOn ℱ T v := by
  intro t _
  have hincl : @Measurable (Set.Iic t × Ω) (ℝ≥0 × Ω)
      (Subtype.instMeasurableSpace.prod (ℱ t)) ℱ.predictable (fun p ↦ (p.1.1, p.2)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map,
      ℱ.predictable_eq_generateFrom_elementarySets]
    refine MeasurableSpace.generateFrom_le ?_
    intro u hu
    rcases (ℱ.mem_elementarySets_iff.mp hu) with ⟨A, hA, rfl⟩ | ⟨s, r, A, hA, rfl⟩
    · change MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)] _
      have hpre2 : (fun p : Set.Iic t × Ω ↦ (p.1.1, p.2)) ⁻¹' ({⊥} ×ˢ A) =
          (Subtype.val ⁻¹' {0}) ×ˢ A := by ext p; simp
      rw [hpre2]
      exact (measurable_subtype_coe (measurableSet_singleton 0)).prod (ℱ.mono bot_le _ hA)
    · change MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)] _
      by_cases hst : s ≤ t
      · have hpre : (fun p : Set.Iic t × Ω ↦ (p.1.1, p.2)) ⁻¹' (Ioc s r ×ˢ A) =
            (Subtype.val ⁻¹' Ioc s r) ×ˢ A := by ext p; simp
        rw [hpre]
        exact (measurable_subtype_coe measurableSet_Ioc).prod (ℱ.mono hst _ hA)
      · have hlt : t < s := lt_of_not_ge hst
        have hpre : (fun p : Set.Iic t × Ω ↦ (p.1.1, p.2)) ⁻¹' (Ioc s r ×ˢ A) = ∅ := by
          ext p
          simp only [mem_preimage, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
          intro hs _; exact absurd (hs.1.trans_le p.1.2) (not_lt_of_ge hlt.le)
        rw [hpre]
        exact @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (ℱ t))
  exact hv.comp_measurable hincl

private lemma ae_le_timeMeasure (T : ℝ≥0) : ∀ᵐ t ∂timeMeasure T, t ≤ T := by
  rw [ae_iff]
  have heq : {a : ℝ≥0 | ¬ a ≤ T} = (Iic T)ᶜ := by rfl
  rw [heq, timeMeasure_apply T measurableSet_Iic.compl]
  have hdis : (Iic T)ᶜ ∩ Ioc 0 T = ∅ := by
    ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, mem_Ioc, mem_empty_iff_false,
      iff_false, not_and]
    intro h1 _ h2; exact h1 h2
  rw [hdis, image_empty, measure_empty]

/-- Almost-everywhere strong measurability on `(timeMeasure T).prod P` induced by
`IsProgMeasurableOn`. -/
theorem IsProgMeasurableOn.aestronglyMeasurable_prod
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : IsProgMeasurableOn ℱ T v) :
    AEStronglyMeasurable (Function.uncurry v) ((timeMeasure T).prod P) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact .of_subsingleton_cod
  obtain ⟨e₀⟩ := hE
  let extSet : Set (ℝ≥0 × Ω) := Set.Iic T ×ˢ Set.univ
  have hextSet : MeasurableSet extSet := measurableSet_Iic.prod MeasurableSet.univ
  let e : Set.Iic T × Ω ≃ᵐ extSet :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
      invFun := fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).subtype_mk
      measurable_invFun := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe) }
  have hv_sub : StronglyMeasurable (fun q : extSet ↦ v q.1.1 q.1.2) :=
    hv.stronglyMeasurable_uncurry.comp_measurable e.symm.measurable
  have hf_ext : StronglyMeasurable
      (Function.extend Subtype.val (fun q : extSet ↦ v q.1.1 q.1.2) fun _ ↦ e₀) :=
    (MeasurableEmbedding.subtype_coe hextSet).stronglyMeasurable_extend
      hv_sub stronglyMeasurable_const
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure T)
  refine hf_ext.aestronglyMeasurable.congr ?_
  filter_upwards [hae_le] with p hp
  have hmem : p ∈ extSet := ⟨hp, trivial⟩
  change Function.extend Subtype.val (fun q : extSet ↦ v q.1.1 q.1.2) (fun _ ↦ e₀)
    (Subtype.val (⟨p, hmem⟩ : extSet)) = v p.1 p.2
  rw [Subtype.coe_injective.extend_apply]

end IsProgMeasurableOn

section L2Spaces

variable [NormedAddCommGroup E]

/-- Progressively measurable $L^2$ stochastic processes on `[0, T]`, modeling
$\mathcal{L}^2_{\mathbb{F}}(0, T; \mathbb{M})$ (`line 209` of `main.tex`). -/
@[expose] def MemProgressiveL2 (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (v : ℝ≥0 → Ω → E) : Prop :=
  IsProgMeasurableOn ℱ T v ∧ MemLp (Function.uncurry v) 2 ((timeMeasure T).prod P)

/-- Definitional expansion of `MemProgressiveL2`. -/
theorem memProgressiveL2_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) :
    MemProgressiveL2 ℱ P T v =
      (IsProgMeasurableOn ℱ T v ∧ MemLp (Function.uncurry v) 2 ((timeMeasure T).prod P)) := by rfl

/-- Characterization of `MemProgressiveL2`. -/
@[simp, grind =] theorem memProgressiveL2_iff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (v : ℝ≥0 → Ω → E) :
    MemProgressiveL2 ℱ P T v ↔
      IsProgMeasurableOn ℱ T v ∧ MemLp (Function.uncurry v) 2 ((timeMeasure T).prod P) := by rfl

/-- Zero belongs to `MemProgressiveL2`. -/
theorem memProgressiveL2_zero
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    MemProgressiveL2 ℱ P T (0 : ℝ≥0 → Ω → E) := ⟨isProgMeasurableOn_zero ℱ T, MemLp.zero⟩

/-- Deterministic constants belong to `MemProgressiveL2`. -/
theorem memProgressiveL2_const
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) (c : E) :
    MemProgressiveL2 ℱ P T (fun _ _ ↦ c) := ⟨isProgMeasurableOn_const ℱ T c, memLp_const c⟩

/-- Closure of `MemProgressiveL2` under addition. -/
theorem MemProgressiveL2.add
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (u + v) := ⟨hu.1.add hv.1, hu.2.add hv.2⟩

/-- Closure of `MemProgressiveL2` under negation. -/
theorem MemProgressiveL2.neg
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : MemProgressiveL2 ℱ P T v) : MemProgressiveL2 ℱ P T (-v) := ⟨hv.1.neg, hv.2.neg⟩

/-- Closure of `MemProgressiveL2` under subtraction. -/
theorem MemProgressiveL2.sub
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (u - v) := ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

/-- Closure of `MemProgressiveL2` under scalar multiplication. -/
theorem MemProgressiveL2.smul
    [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} (c : ℝ)
    {v : ℝ≥0 → Ω → E} (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (fun t ω ↦ c • v t ω) := ⟨hv.1.smul c, hv.2.const_smul c⟩

/-- Action of a deterministic `MemDetLinfty` matrix function on a `MemProgressiveL2` process. -/
theorem MemProgressiveL2.matVecMul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} (hM : MemDetLinfty T M)
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (fun t : ℝ≥0 ↦ fun ω : Ω ↦
      Papers.arxiv_2412_20650.matVecMul (M (t : ℝ)) (v t ω)) := by
  have hprog : IsProgMeasurableOn ℱ T
      (fun t : ℝ≥0 ↦ fun ω : Ω ↦ Papers.arxiv_2412_20650.matVecMul (M (t : ℝ)) (v t ω)) := by
    intro t ht
    let incl : Set.Iic t × Ω → Icc (0 : ℝ) T := fun p ↦
      ⟨(p.1.1 : ℝ), ⟨p.1.1.coe_nonneg, NNReal.coe_le_coe.mpr (p.1.2.trans ht)⟩⟩
    have hincl : @Measurable (Set.Iic t × Ω) (Icc (0 : ℝ) T)
        (Subtype.instMeasurableSpace.prod (ℱ t)) inferInstance incl :=
      (NNReal.continuous_coe.measurable.comp
        (measurable_subtype_coe.comp measurable_fst)).subtype_mk
    have hM_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Set.Iic t × Ω ↦ M (p.1.1 : ℝ)) :=
      hM.1.comp_measurable hincl
    exact continuous_matVecMul.comp_stronglyMeasurable (hM_sm.prodMk (hv.1 t ht))
  refine ⟨hprog, ?_⟩
  obtain ⟨C, _, hC_ae⟩ := hM.exists_ae_norm_le
  have haesm : AEStronglyMeasurable
      (Function.uncurry fun t : ℝ≥0 ↦ fun ω : Ω ↦
        Papers.arxiv_2412_20650.matVecMul (M (t : ℝ)) (v t ω))
      ((timeMeasure T).prod P) := hprog.aestronglyMeasurable_prod
  have hM_time_ae : ∀ᵐ t : ℝ≥0 ∂timeMeasure T, ‖M (t : ℝ)‖ ≤ C := by
    have h_Ioc : ∀ᵐ r : ℝ ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) T), ‖M r‖ ≤ C :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hC_ae
    have h_map : ∀ᵐ r : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T), ‖M r‖ ≤ C := by
      rwa [map_coe_timeMeasure T]
    exact ae_of_ae_map NNReal.continuous_coe.aemeasurable h_map
  have hprod_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ‖Function.uncurry (fun t : ℝ≥0 ↦ fun ω : Ω ↦
        Papers.arxiv_2412_20650.matVecMul (M (t : ℝ)) (v t ω)) p‖ ≤
          ‖C * ‖Function.uncurry v p‖‖ := by
    have h1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖M (p.1 : ℝ)‖ ≤ C :=
      Measure.quasiMeasurePreserving_fst.ae hM_time_ae
    filter_upwards [h1] with p hp
    have hC0 : 0 ≤ C := (norm_nonneg (M (p.1 : ℝ))).trans hp
    rw [Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
    exact (norm_matVecMul_le (M (p.1 : ℝ)) (v p.1 p.2)).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  exact (hv.2.norm.const_mul C).of_le haesm hprod_ae

/-- Coordinatewise characterization of `MemProgressiveL2` for `EuclideanSpace ℝ (Fin d)`. -/
theorem memProgressiveL2_iff_forall_coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {d : ℕ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    MemProgressiveL2 ℱ P T v ↔
      ∀ i : Fin d, MemProgressiveL2 ℱ P T (fun t ω ↦ (v t ω).ofLp i) := by
  constructor
  · intro ⟨hprog, hmem⟩ i
    refine ⟨hprog.coord i, ?_⟩
    refine hmem.of_le ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      hmem.aestronglyMeasurable) (.of_forall fun p ↦ PiLp.norm_apply_le (v p.1 p.2) i)
  · intro h
    have hprog : IsProgMeasurableOn ℱ T v := isProgMeasurableOn_of_forall_coord fun i ↦ (h i).1
    refine ⟨hprog, ?_⟩
    have haesm : AEStronglyMeasurable (Function.uncurry v) ((timeMeasure T).prod P) :=
      hprog.aestronglyMeasurable_prod
    have hsum_lp : MemLp (fun p : ℝ≥0 × Ω ↦ ∑ i : Fin d, ‖(v p.1 p.2).ofLp i‖) 2
        ((timeMeasure T).prod P) :=
      memLp_finsetSum Finset.univ fun i _ ↦ (h i).2.norm
    refine hsum_lp.of_le haesm (.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, EuclideanSpace.norm_eq,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _⟩

/-- Continuous $L^2$-supremum adapted processes on `[0, T]`, modeling
$\mathcal{S}^2_{\mathbb{F}}(0, T; \mathbb{M})$ (`line 210` of `main.tex`). -/
@[expose] def MemContinuousL2 (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (Y : ℝ≥0 → Ω → E) : Prop :=
  IsProgMeasurableOn ℱ T Y ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) 2 P

/-- Definitional expansion of `MemContinuousL2`. -/
theorem memContinuousL2_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (Y : ℝ≥0 → Ω → E) :
    MemContinuousL2 ℱ P T Y = (IsProgMeasurableOn ℱ T Y ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) 2 P) := by rfl

/-- Characterization of `MemContinuousL2`. -/
@[simp, grind =] theorem memContinuousL2_iff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (Y : ℝ≥0 → Ω → E) :
    MemContinuousL2 ℱ P T Y ↔
      IsProgMeasurableOn ℱ T Y ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧
        MemLp (fun ω ↦ sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) 2 P := by rfl

/-- Zero belongs to `MemContinuousL2`. -/
theorem memContinuousL2_zero
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    MemContinuousL2 ℱ P T (0 : ℝ≥0 → Ω → E) := by
  refine ⟨isProgMeasurableOn_zero ℱ T, .of_forall fun _ ↦ continuousOn_const, ?_⟩
  have heq : (fun ω ↦ sSup ((fun t ↦ ‖(0 : ℝ≥0 → Ω → E) t ω‖) '' Icc 0 T)) = 0 := by
    ext ω
    have himg : ((fun _ : ℝ≥0 ↦ (0 : ℝ)) '' Icc 0 T) = {0} := by
      ext r; simp only [mem_image, mem_Icc, exists_and_right, mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨⟨0, le_rfl, zero_le⟩, hr.symm⟩⟩
    simp [himg]
  rw [heq]; exact MemLp.zero

private lemma continuous_norm_image_sSup_nonneg
    {T : ℝ≥0} {f : ℝ≥0 → E} (hf : ContinuousOn f (Icc 0 T)) :
    0 ≤ sSup ((fun t ↦ ‖f t‖) '' Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖f t‖ ≤ sSup ((fun t ↦ ‖f t‖) '' Icc 0 T) := by
  have hbdd : BddAbove ((fun t ↦ ‖f t‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  refine ⟨(norm_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
    fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩⟩

private lemma aesm_sSup_norm_Icc
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {Y : ℝ≥0 → Ω → E}
    (hprog : IsProgMeasurableOn ℱ T Y) (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) P := by
  let dyTime : ℕ → ℕ → ℝ≥0 := fun k j ↦
    ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k
  let dyPair (p : ℕ × ℕ) : ℝ≥0 := dyTime p.1 p.2
  have hdy_le (k j : ℕ) : dyTime k j ≤ T := by
    dsimp [dyTime]; rw [div_le_iff₀ (by positivity)]
    simpa [mul_comm] using mul_le_mul_right
      (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T
  let supD : Ω → ℝ := fun ω ↦ ⨆ n : ℕ, ‖Y (dyPair (Nat.unpair n)) ω‖
  have hmeas_n (n : ℕ) : StronglyMeasurable (fun ω ↦ ‖Y (dyPair (Nat.unpair n)) ω‖) :=
    ((hprog.stronglyMeasurable_eval (hdy_le _ _)).mono (ℱ.le _)).norm
  have hae_eq : (fun ω ↦ sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) =ᵐ[P] supD := by
    filter_upwards [hcont] with ω hω
    have hbdd : BddAbove ((fun t ↦ ‖Y t ω‖) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hω.norm).bddAbove
    have hbdd_sup : BddAbove (range fun n : ℕ ↦ ‖Y (dyPair (Nat.unpair n)) ω‖) := by
      refine ⟨sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T), ?_⟩
      rintro _ ⟨n, rfl⟩
      exact le_csSup hbdd ⟨dyPair (Nat.unpair n), ⟨zero_le, hdy_le _ _⟩, rfl⟩
    apply le_antisymm
    · refine csSup_le ⟨‖Y 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hω.norm t ht) ε hε
      let t_real : Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
      obtain ⟨x, hx_dist, hx_mem⟩ :=
        Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
      obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
      have hx_eq : (⟨(dyadicPoint T.coe_nonneg k j).1,
          (dyadicPoint T.coe_nonneg k j).2.1⟩ : ℝ≥0) = dyTime k j := by
        ext; dsimp [dyTime]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
        simp [coe_dyadicPoint, mul_div_assoc]
      have hdist : dist (dyTime k j) t < δ := by
        have h1 : |((dyadicPoint T.coe_nonneg k j : Icc (0 : ℝ) T) : ℝ) - (t_real : ℝ)| < δ := by
          simpa only [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hx_dist
        have h2 : ((dyTime k j : ℝ≥0) : ℝ) = (dyadicPoint T.coe_nonneg k j : ℝ) := by
          rw [← hx_eq]; rfl
        rw [NNReal.dist_eq, h2]
        exact h1
      have hclose' := Real.dist_eq _ _ ▸ hclose ⟨zero_le, hdy_le k j⟩ hdist
      have hle_sup : ‖Y (dyTime k j) ω‖ ≤ supD ω := by
        have hnp : dyPair (Nat.unpair (Nat.pair k j.val)) = dyTime k j := by
          simp [dyPair, Nat.unpair_pair]
        rw [← hnp]
        exact le_ciSup hbdd_sup (Nat.pair k j.val)
      linarith [(abs_lt.mp hclose').1]
    · refine ciSup_le fun n ↦ le_csSup hbdd ⟨dyPair (Nat.unpair n), ⟨zero_le, hdy_le _ _⟩, rfl⟩
  exact (Measurable.iSup fun n ↦ (hmeas_n n).measurable).aestronglyMeasurable.congr hae_eq.symm

/-- Closure of `MemContinuousL2` under addition. -/
theorem MemContinuousL2.add
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → E}
    (hX : MemContinuousL2 ℱ P T X) (hY : MemContinuousL2 ℱ P T Y) :
    MemContinuousL2 ℱ P T (X + Y) := by
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ (X + Y) t ω) (Icc 0 T) := by
    filter_upwards [hX.2.1, hY.2.1] with ω hXω hYω; exact hXω.add hYω
  refine ⟨hX.1.add hY.1, hcont, (hX.2.2.add hY.2.2).of_le
    (aesm_sSup_norm_Icc (hX.1.add hY.1) hcont) ?_⟩
  filter_upwards [hX.2.1, hY.2.1] with ω hXω hYω
  have hnn_sum : 0 ≤ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T) +
      sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T) :=
    add_nonneg (continuous_norm_image_sSup_nonneg hXω).1 (continuous_norm_image_sSup_nonneg hYω).1
  have hadd : ContinuousOn (fun t ↦ (X + Y) t ω) (Icc 0 T) := hXω.add hYω
  change ‖sSup ((fun t ↦ ‖(X + Y) t ω‖) '' Icc 0 T)‖ ≤
    ‖sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T) + sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)‖
  rw [Real.norm_of_nonneg (continuous_norm_image_sSup_nonneg hadd).1,
    Real.norm_of_nonneg hnn_sum]
  refine csSup_le ⟨‖(X + Y) 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (norm_add_le (X t ω) (Y t ω)).trans (add_le_add
    ((continuous_norm_image_sSup_nonneg hXω).2 t ht)
    ((continuous_norm_image_sSup_nonneg hYω).2 t ht))

/-- Closure of `MemContinuousL2` under negation. -/
theorem MemContinuousL2.neg
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {Y : ℝ≥0 → Ω → E}
    (hY : MemContinuousL2 ℱ P T Y) : MemContinuousL2 ℱ P T (-Y) := by
  refine ⟨hY.1.neg, hY.2.1.mono fun ω hω ↦ hω.neg, ?_⟩
  have heq : (fun ω ↦ sSup ((fun t ↦ ‖(-Y) t ω‖) '' Icc 0 T)) =
      fun ω ↦ sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T) := by ext ω; simp [norm_neg]
  rw [heq]; exact hY.2.2

/-- Closure of `MemContinuousL2` under subtraction. -/
theorem MemContinuousL2.sub
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → E}
    (hX : MemContinuousL2 ℱ P T X) (hY : MemContinuousL2 ℱ P T Y) :
    MemContinuousL2 ℱ P T (X - Y) := by simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Closure of `MemContinuousL2` under scalar multiplication. -/
theorem MemContinuousL2.smul
    [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} (c : ℝ)
    {Y : ℝ≥0 → Ω → E} (hY : MemContinuousL2 ℱ P T Y) :
    MemContinuousL2 ℱ P T (fun t ω ↦ c • Y t ω) := by
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ c • Y t ω) (Icc 0 T) :=
    hY.2.1.mono fun ω hω ↦ hω.const_smul c
  refine ⟨hY.1.smul c, hcont, (hY.2.2.const_smul |c|).of_le
    (aesm_sSup_norm_Icc (hY.1.smul c) hcont) ?_⟩
  filter_upwards [hY.2.1] with ω hω
  have hsmul : ContinuousOn (fun t ↦ c • Y t ω) (Icc 0 T) := hω.const_smul c
  change ‖sSup ((fun t ↦ ‖c • Y t ω‖) '' Icc 0 T)‖ ≤
    ‖|c| * sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)‖
  rw [Real.norm_of_nonneg (continuous_norm_image_sSup_nonneg hsmul).1,
    Real.norm_of_nonneg (mul_nonneg (abs_nonneg c) (continuous_norm_image_sSup_nonneg hω).1)]
  refine csSup_le ⟨‖c • Y 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((continuous_norm_image_sSup_nonneg hω).2 t ht) (abs_nonneg c)

/-- Fixed-time membership in `MemAtTimeL2` for `MemContinuousL2`. -/
theorem MemContinuousL2.memAtTimeL2 {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T t : ℝ≥0} (ht : t ≤ T) {Y : ℝ≥0 → Ω → E} (hY : MemContinuousL2 ℱ P T Y) :
    MemAtTimeL2 ℱ P t (Y t) := by
  refine ⟨hY.1.stronglyMeasurable_eval ht, hY.2.2.of_le
    ((hY.1.stronglyMeasurable_eval ht).mono (ℱ.le t)).aestronglyMeasurable ?_⟩
  filter_upwards [hY.2.1] with ω hcont
  exact ((continuous_norm_image_sSup_nonneg hcont).2 t ⟨zero_le, ht⟩).trans (le_abs_self _)

/-- Inclusion `MemContinuousL2 ℱ P T Y → MemProgressiveL2 ℱ P T Y`. -/
theorem MemContinuousL2.memProgressiveL2 {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {Y : ℝ≥0 → Ω → E} (hY : MemContinuousL2 ℱ P T Y) :
    MemProgressiveL2 ℱ P T Y := by
  refine ⟨hY.1, (hY.2.2.comp_snd (timeMeasure T)).of_le hY.1.aestronglyMeasurable_prod ?_⟩
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure T)
  have hae_cont : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ContinuousOn (fun t ↦ Y t p.2) (Icc 0 T) :=
    Measure.quasiMeasurePreserving_snd.ae hY.2.1
  filter_upwards [hae_le, hae_cont] with p hp hcont
  rw [Function.uncurry_apply_pair]
  exact ((continuous_norm_image_sSup_nonneg hcont).2 p.1 ⟨zero_le, hp⟩).trans (le_abs_self _)

/-- Pointwise expectation process `t ↦ ∫ ω, v t ω ∂P`. -/
def expectedProcess [NormedSpace ℝ E] (P : Measure Ω) (v : ℝ≥0 → Ω → E) (t : ℝ≥0) : E :=
  ∫ ω, v t ω ∂P

/-- Definitional expansion of `expectedProcess`. -/
theorem expectedProcess_def [NormedSpace ℝ E] (P : Measure Ω) (v : ℝ≥0 → Ω → E) :
    expectedProcess P v = fun t ↦ ∫ ω, v t ω ∂P := by rfl

/-- Pointwise evaluation of `expectedProcess`. -/
@[simp, grind =] theorem expectedProcess_apply [NormedSpace ℝ E] (P : Measure Ω) (v : ℝ≥0 → Ω → E)
    (t : ℝ≥0) : expectedProcess P v t = ∫ ω, v t ω ∂P := by rfl

/-- Space-time $L^2$ energy $\mathbb{E}[\int_0^T |v(t)|^2\,dt]$. -/
def expectedTimeEnergy (P : Measure Ω) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) : ℝ :=
  ∫ p, ‖v p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)

/-- Definitional expansion of `expectedTimeEnergy`. -/
theorem expectedTimeEnergy_def (P : Measure Ω) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) :
    expectedTimeEnergy P T v = ∫ p, ‖v p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by rfl

/-- Evaluation of `expectedTimeEnergy`. -/
@[simp, grind =] theorem expectedTimeEnergy_apply (P : Measure Ω) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) :
    expectedTimeEnergy P T v = ∫ p, ‖v p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by rfl

/-- Nonnegativity of `expectedTimeEnergy`. -/
theorem expectedTimeEnergy_nonneg (P : Measure Ω) (T : ℝ≥0) (v : ℝ≥0 → Ω → E) :
    0 ≤ expectedTimeEnergy P T v :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The deterministic expectation process `fun t _ ↦ expectedProcess P v t` of a
`MemProgressiveL2 ℱ P T v` process belongs to `MemProgressiveL2 ℱ P T` when
`[IsProbabilityMeasure P]`. -/
theorem MemProgressiveL2.expectedProcess [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (fun t _ ↦ Papers.arxiv_2412_20650.expectedProcess P v t) := by
  have hsm_Iic :
      StronglyMeasurable (fun t : Set.Iic T ↦
        Papers.arxiv_2412_20650.expectedProcess P v t.1) :=
    hv.1.stronglyMeasurable_uncurry.integral_prod_right'
  have hprog : IsProgMeasurableOn ℱ T
      (fun t _ ↦ Papers.arxiv_2412_20650.expectedProcess P v t) := by
    intro t ht
    have hmap : @Measurable (Set.Iic t × Ω) (Set.Iic T)
        (Subtype.instMeasurableSpace.prod (ℱ t)) Subtype.instMeasurableSpace
        (fun p ↦ ⟨p.1.1, p.1.2.trans ht⟩) :=
      (measurable_subtype_coe.comp measurable_fst).subtype_mk
    exact hsm_Iic.comp_measurable hmap
  refine ⟨hprog, ?_⟩
  have haesm : AEStronglyMeasurable
      (Function.uncurry fun t (_ : Ω) ↦ Papers.arxiv_2412_20650.expectedProcess P v t)
      ((timeMeasure T).prod P) :=
    hprog.aestronglyMeasurable_prod
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  have hv_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖v p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    have h1 : MemLp (fun p : ℝ≥0 × Ω ↦ ‖Function.uncurry v p‖ ^ (2 : ℝ)) 1
        ((timeMeasure T).prod P) := by
      simpa using hv.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [Function.uncurry] using memLp_one_iff_integrable.mp h1
  have hv_one_ae : ∀ᵐ t ∂timeMeasure T, Integrable (fun ω ↦ v t ω) P :=
    (memLp_one_iff_integrable.mp (hv.2.mono_exponent one_le_two)).prod_right_ae
  have htime_le : ∀ᵐ t ∂timeMeasure T,
      ‖Papers.arxiv_2412_20650.expectedProcess P v t‖ ^ 2 ≤ ∫ ω, ‖v t ω‖ ^ 2 ∂P := by
    filter_upwards [hv_one_ae, hv_int.prod_right_ae] with t ht1 ht2
    have hsq_comp : (fun ω ↦ (‖v t ω‖) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ ‖v t ω‖) := by rfl
    have hjensen : (∫ ω, ‖v t ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖v t ω‖ ^ 2 ∂P :=
      (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
        (.of_forall fun ω ↦ norm_nonneg (v t ω)) ht1.norm (hsq_comp ▸ ht2)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hjensen
  refine (hv_int.integral_prod_left.comp_fst P).mono' (haesm.norm.pow 2)
    ((Measure.quasiMeasurePreserving_fst.ae htime_le).mono fun p h ↦ ?_)
  change ‖‖Papers.arxiv_2412_20650.expectedProcess P v p.1‖ ^ 2‖ ≤ ∫ y : Ω, ‖v p.1 y‖ ^ 2 ∂P
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h

end L2Spaces

end ProcessSpaces

end Papers.arxiv_2412_20650

end
