module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2410_04475.ChannelEstimation

/-!
# Shared Precoding Matrix, Channel Gram Matrix, Exponential Weight, and Phase-Alignment Carriers

Formalizes the shared Section III linear-algebraic carriers and identities for wideband covariance
and channel Gram matrix eigenvector prediction in `arXiv:2410.04475v1`
(`bare_jrnl.tex`): the multi-antenna channel matrix `H`, wideband
covariance matrix `ℋ = H * Hᴴ`, channel Gram matrix `S = Hᴴ * H`, channel weight matrix `Λ`,
canonical channel weights `χ⁻¹ Hᴴ u`, complex-exponential channel weight models, periodic vs.
interpolated subframe predicates, eigenvector reconstruction, and inner-product phase alignment.

## Main declarations

- `Papers.arxiv_2410_04475.channelMatrix`, `Papers.arxiv_2410_04475.widebandMatrix`,
  `Papers.arxiv_2410_04475.channelGramMatrix`: multi-antenna channel matrix, outer-product
  wideband covariance matrix `H * Hᴴ`, and inner-product channel Gram matrix `gram ℂ h = Hᴴ * H`.
- `Papers.arxiv_2410_04475.linearCombChannel`,
  `Papers.arxiv_2410_04475.channelWeightMatrix`,
  `Papers.arxiv_2410_04475.channelMatrix_eq_mul_channelWeightMatrix_iff`: vector and matrix forms
  of eigenvector decomposition `U = H * Λ` into channel vectors and channel weights.
- `Papers.arxiv_2410_04475.widebandMatrix_mul_channelMatrix_eq_iff`,
  `Papers.arxiv_2410_04475.channelGramMatrix_mul_channelWeightMatrix_eq_iff`,
  `Papers.arxiv_2410_04475.eigenvalue_nonneg_of_widebandMatrix`,
  `Papers.arxiv_2410_04475.eigenvalue_nonneg_of_channelGramMatrix`: matrix-form EVD
  equivalences `ℋ * U = U * Σ`, `S * Λ = Λ * Σ` and nonnegativity of real eigenvalues.
- `Papers.arxiv_2410_04475.canonicalChannelWeight`,
  `Papers.arxiv_2410_04475.linearCombChannel_canonicalChannelWeight_of_eigenvector`,
  `Papers.arxiv_2410_04475.channelGramMatrix_canonicalChannelWeight_of_eigenvector`,
  `Papers.arxiv_2410_04475.norm_sq_eq_mul_norm_sq_canonicalChannelWeight`: canonical weight
  representation of wideband eigenvectors, Gram eigenvalue equation, and norm-square relation
  `‖u‖^2 = χ * ‖λ‖^2`.
- `Papers.arxiv_2410_04475.exponentialWeight`,
  `Papers.arxiv_2410_04475.scaledExponentialWeight`,
  `Papers.arxiv_2410_04475.IsSampleSubframe`,
  `Papers.arxiv_2410_04475.IsInterpolatedSubframe`: closed-form complex exponential weight
  models, periodic SVD sample subframes, and interpolated subframes.
- `Papers.arxiv_2410_04475.phaseShift`, `Papers.arxiv_2410_04475.rawPhaseAlign`,
  `Papers.arxiv_2410_04475.unitPhaseAlign`: phase-alignment carriers for eigenvector calibration.

## Source correspondence

- `evd definition`, `weight sample`, `eigenvector phase align` (`bare_jrnl.tex:486-511`):
  `channelMatrix`, `widebandMatrix`, `widebandMatrix_mul_channelMatrix_eq_iff`,
  `eigenvalue_nonneg_of_widebandMatrix`, `linearCombChannel`, `canonicalChannelWeight`,
  `IsSampleSubframe`, `phaseShift`, `rawPhaseAlign`, `unitPhaseAlign`.
- `linear decompose of eigenvector`, `eigenvalue matrix` (`bare_jrnl.tex:524-539`):
  `channelWeightMatrix`, `channelMatrix_eq_mul_channelWeightMatrix_iff`.
- `channel weight interpolation`, `interpolated subframe`, `predicted eigenvector`
  (`bare_jrnl.tex:554-568`): `exponentialWeight`, `scaledExponentialWeight`,
  `IsInterpolatedSubframe`.
- `channel gram matrix definition`, `channel weight definition`, `channel weight definition ergodic`
  (`bare_jrnl.tex:574-597, 823-832`): `channelGramMatrix`, `conjTranspose_channelMatrix_mul_self`,
  `trace_channelGramMatrix_re`, `channelGramMatrix_canonicalChannelWeight_of_eigenvector`,
  `channelGramMatrix_mul_channelWeightMatrix_eq_iff`, `eigenvalue_nonneg_of_channelGramMatrix`.

## Formalization notes

None in this module (see `Papers/arxiv_2410_04475/README.md` for downstream theorem notes).
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Section 1: Channel Matrix, Wideband Covariance, and Matrix Weight Decomposition -/

/-- Multi-antenna channel matrix `H = [h_1, …, h_{N_r}] : Matrix ι (Fin N_r) ℂ` whose `j`-th column
is the channel vector `h j`. -/
def channelMatrix {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι) :
    Matrix ι (Fin N_r) ℂ :=
  Matrix.of fun i j ↦ (h j).ofLp i

theorem channelMatrix_def {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι) :
    channelMatrix h = Matrix.of fun i j ↦ (h j).ofLp i := by
  rfl

@[simp]
theorem channelMatrix_apply {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (i : ι) (j : Fin N_r) :
    channelMatrix h i j = (h j).ofLp i := by
  rfl

/-- Wideband outer-product covariance matrix `ℋ = H * Hᴴ : Matrix ι ι ℂ`. -/
def widebandMatrix {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  channelMatrix h * (channelMatrix h)ᴴ

theorem widebandMatrix_def {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι) :
    widebandMatrix h = channelMatrix h * (channelMatrix h)ᴴ := by
  rfl

/-- The wideband covariance matrix `H * Hᴴ` is Hermitian. -/
theorem isHermitian_widebandMatrix {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι) :
    (widebandMatrix h).IsHermitian := by
  rw [widebandMatrix_def]
  exact Matrix.isHermitian_mul_conjTranspose_self _

/-- The wideband covariance matrix `H * Hᴴ` is positive semidefinite. -/
theorem posSemidef_widebandMatrix {ι : Type*} [Finite ι] {N_r : ℕ}
    (h : Fin N_r → EuclideanSpace ℂ ι) :
    (widebandMatrix h).PosSemidef := by
  rw [widebandMatrix_def]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Linear combination `∑ j, lam j • h j` of the `N_r` antenna channel vectors. -/
def linearCombChannel {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam : Fin N_r → ℂ) : EuclideanSpace ℂ ι :=
  ∑ j : Fin N_r, lam j • h j

theorem linearCombChannel_def {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam : Fin N_r → ℂ) :
    linearCombChannel h lam = ∑ j : Fin N_r, lam j • h j := by
  rfl

@[simp]
theorem linearCombChannel_apply {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam : Fin N_r → ℂ) (i : ι) :
    (linearCombChannel h lam).ofLp i = ∑ j : Fin N_r, lam j * (h j).ofLp i := by
  simp [linearCombChannel, WithLp.ofLp_sum, WithLp.ofLp_smul]

@[simp]
theorem linearCombChannel_add_left {ι : Type*} {N_r : ℕ}
    (h₁ h₂ : Fin N_r → EuclideanSpace ℂ ι) (lam : Fin N_r → ℂ) :
    linearCombChannel (fun j ↦ h₁ j + h₂ j) lam =
      linearCombChannel h₁ lam + linearCombChannel h₂ lam := by
  simp [linearCombChannel_def, smul_add, Finset.sum_add_distrib]

@[simp]
theorem linearCombChannel_sub_right {ι : Type*} {N_r : ℕ}
    (h : Fin N_r → EuclideanSpace ℂ ι) (lam₁ lam₂ : Fin N_r → ℂ) :
    linearCombChannel h (fun j ↦ lam₁ j - lam₂ j) =
      linearCombChannel h lam₁ - linearCombChannel h lam₂ := by
  simp [linearCombChannel_def, sub_smul, Finset.sum_sub_distrib]

@[simp]
theorem linearCombChannel_smul_right {ι : Type*} {N_r : ℕ}
    (h : Fin N_r → EuclideanSpace ℂ ι) (c : ℂ) (lam : Fin N_r → ℂ) :
    linearCombChannel h (fun j ↦ c * lam j) = c • linearCombChannel h lam := by
  simp [linearCombChannel_def, mul_smul, Finset.smul_sum]

/-- Action of `(channelMatrix h).toEuclideanLin` on `x` equals `linearCombChannel h x.ofLp`. -/
theorem toEuclideanLin_channelMatrix_apply {ι : Type*} {N_r : ℕ}
    (h : Fin N_r → EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ (Fin N_r)) :
    (channelMatrix h).toEuclideanLin x = linearCombChannel h x.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Channel weight matrix `Λ : Matrix (Fin N_r) (Fin N_r) ℂ` whose `r`-th column is the weight
vector `lam r` (`Λ j r = lam r j`). -/
def channelWeightMatrix {N_r : ℕ} (lam : Fin N_r → Fin N_r → ℂ) :
    Matrix (Fin N_r) (Fin N_r) ℂ :=
  Matrix.of fun j r ↦ lam r j

theorem channelWeightMatrix_def {N_r : ℕ} (lam : Fin N_r → Fin N_r → ℂ) :
    channelWeightMatrix lam = Matrix.of fun j r ↦ lam r j := by
  rfl

@[simp]
theorem channelWeightMatrix_apply {N_r : ℕ} (lam : Fin N_r → Fin N_r → ℂ) (j r : Fin N_r) :
    channelWeightMatrix lam j r = lam r j := by
  rfl

/-- Matrix-form equivalence `U = H * Λ` iff every column `u r` equals
`linearCombChannel h (lam r)`. -/
theorem channelMatrix_eq_mul_channelWeightMatrix_iff {ι : Type*} {N_r : ℕ}
    (u h : Fin N_r → EuclideanSpace ℂ ι) (lam : Fin N_r → Fin N_r → ℂ) :
    channelMatrix u = channelMatrix h * channelWeightMatrix lam ↔
      ∀ r : Fin N_r, u r = linearCombChannel h (lam r) := by
  constructor
  · intro hmat r
    ext i
    have hi := congrFun (congrFun hmat i) r
    simpa [Matrix.mul_apply, mul_comm] using hi
  · intro hcol
    ext i r
    simp [hcol r, Matrix.mul_apply, mul_comm]

/-! ### Section 2: Channel Gram Matrix, Canonical Weights, and Phase Alignment -/

section PrecodingFintype
variable {ι : Type*} [Fintype ι] {N_r : ℕ}

/-- Channel Gram matrix `S = gram ℂ h : Matrix (Fin N_r) (Fin N_r) ℂ` with `(j, i)` entry
`⟪h j, h i⟫_ℂ = (h j)ᴴ (h i)`. -/
noncomputable def channelGramMatrix (h : Fin N_r → EuclideanSpace ℂ ι) :
    Matrix (Fin N_r) (Fin N_r) ℂ :=
  Matrix.gram ℂ h

theorem channelGramMatrix_def (h : Fin N_r → EuclideanSpace ℂ ι) :
    channelGramMatrix h = Matrix.gram ℂ h := by
  rfl

@[simp]
theorem channelGramMatrix_apply (h : Fin N_r → EuclideanSpace ℂ ι) (j i : Fin N_r) :
    channelGramMatrix h j i = ⟪h j, h i⟫_ℂ := by
  rfl

/-- Algebraic identity `Hᴴ * H = channelGramMatrix h`. -/
theorem conjTranspose_channelMatrix_mul_self (h : Fin N_r → EuclideanSpace ℂ ι) :
    (channelMatrix h)ᴴ * channelMatrix h = channelGramMatrix h := by
  ext j i
  simp [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The channel Gram matrix is Hermitian. -/
theorem isHermitian_channelGramMatrix (h : Fin N_r → EuclideanSpace ℂ ι) :
    (channelGramMatrix h).IsHermitian :=
  Matrix.isHermitian_gram ℂ h

/-- The channel Gram matrix is positive semidefinite. -/
theorem posSemidef_channelGramMatrix (h : Fin N_r → EuclideanSpace ℂ ι) :
    (channelGramMatrix h).PosSemidef :=
  Matrix.posSemidef_gram ℂ h

/-- Real trace of `channelGramMatrix h` equals total multi-antenna channel power `∑ j, ‖h j‖^2`. -/
theorem trace_channelGramMatrix_re (h : Fin N_r → EuclideanSpace ℂ ι) :
    RCLike.re (channelGramMatrix h).trace = ∑ j : Fin N_r, ‖h j‖ ^ 2 := by
  rw [Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, channelGramMatrix_apply, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Inner product of two channel combinations `linearCombChannel h x` and `linearCombChannel h y`
expressed as the Gram sesquilinear form `⟪x, S y⟫_ℂ`. -/
theorem inner_linearCombChannel (h : Fin N_r → EuclideanSpace ℂ ι)
    (x y : Fin N_r → ℂ) :
    ⟪linearCombChannel h x, linearCombChannel h y⟫_ℂ =
      ⟪WithLp.toLp 2 x, (channelGramMatrix h).toEuclideanLin (WithLp.toLp 2 y)⟫_ℂ := by
  rw [linearCombChannel_def, linearCombChannel_def, sum_inner]
  simp_rw [inner_smul_left, inner_sum, inner_smul_right]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, Finset.mul_sum, mul_left_comm, mul_comm]

/-- Squared Euclidean norm of `linearCombChannel h x` equals `re ⟪x, S x⟫_ℂ`. -/
theorem norm_sq_linearCombChannel (h : Fin N_r → EuclideanSpace ℂ ι) (x : Fin N_r → ℂ) :
    ‖linearCombChannel h x‖ ^ 2 =
      RCLike.re ⟪WithLp.toLp 2 x, (channelGramMatrix h).toEuclideanLin (WithLp.toLp 2 x)⟫_ℂ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_linearCombChannel]

/-- Canonical channel weight `χ⁻¹ * ⟪h j, u⟫_ℂ` associated with an eigenvector `u` of
`widebandMatrix h` with nonzero eigenvalue `χ`. -/
noncomputable def canonicalChannelWeight (h : Fin N_r → EuclideanSpace ℂ ι) (χ : ℂ)
    (u : EuclideanSpace ℂ ι) (j : Fin N_r) : ℂ :=
  χ⁻¹ * ⟪h j, u⟫_ℂ

theorem canonicalChannelWeight_def (h : Fin N_r → EuclideanSpace ℂ ι) (χ : ℂ)
    (u : EuclideanSpace ℂ ι) (j : Fin N_r) :
    canonicalChannelWeight h χ u j = χ⁻¹ * ⟪h j, u⟫_ℂ := by
  rfl

@[simp]
theorem canonicalChannelWeight_apply (h : Fin N_r → EuclideanSpace ℂ ι) (χ : ℂ)
    (u : EuclideanSpace ℂ ι) (j : Fin N_r) :
    canonicalChannelWeight h χ u j = χ⁻¹ * ⟪h j, u⟫_ℂ := by
  rfl

/-- Phase-alignment inner-product factor `Δ(t) = u(t)ᴴ u(t_in) = ⟪u, u_in⟫_ℂ`. -/
noncomputable def phaseShift (u u_in : EuclideanSpace ℂ ι) : ℂ :=
  ⟪u, u_in⟫_ℂ

theorem phaseShift_def (u u_in : EuclideanSpace ℂ ι) : phaseShift u u_in = ⟪u, u_in⟫_ℂ := by
  rfl

@[simp]
theorem phaseShift_apply (u u_in : EuclideanSpace ℂ ι) : phaseShift u u_in = ⟪u, u_in⟫_ℂ := by
  rfl

/-- Raw inner-product phase-aligned vector `⟪u, u_in⟫_ℂ • u`. -/
noncomputable def rawPhaseAlign (u u_in : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  phaseShift u u_in • u

theorem rawPhaseAlign_def (u u_in : EuclideanSpace ℂ ι) :
    rawPhaseAlign u u_in = phaseShift u u_in • u := by
  rfl

/-- Unit-modulus phase-aligned vector `(⟪u, u_in⟫_ℂ / ‖⟪u, u_in⟫_ℂ‖) • u`, preserving norm
whenever `⟪u, u_in⟫_ℂ ≠ 0`. -/
noncomputable def unitPhaseAlign (u u_in : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (phaseShift u u_in / (‖phaseShift u u_in‖ : ℂ)) • u

theorem unitPhaseAlign_def (u u_in : EuclideanSpace ℂ ι) :
    unitPhaseAlign u u_in = (phaseShift u u_in / (‖phaseShift u u_in‖ : ℂ)) • u := by
  rfl

end PrecodingFintype

/-! ### Section 3: Wideband-Gram Operator Factorizations and Canonical Weight Identities -/

section PrecodingEuclideanLin
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N_r : ℕ}

/-- Action of `((channelMatrix h)ᴴ).toEuclideanLin` evaluates channel inner products
`⟪h j, u⟫_ℂ`. -/
@[simp]
theorem toEuclideanLin_conjTranspose_channelMatrix_apply (h : Fin N_r → EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ ι) (j : Fin N_r) :
    (((channelMatrix h)ᴴ).toEuclideanLin u).ofLp j = ⟪h j, u⟫_ℂ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm]

/-- Operator factorization `((channelGramMatrix h).toEuclideanLin) = Hᴴ ∘ₗ H`. -/
theorem toEuclideanLin_channelGramMatrix_eq_comp (h : Fin N_r → EuclideanSpace ℂ ι) :
    (channelGramMatrix h).toEuclideanLin =
      ((channelMatrix h)ᴴ).toEuclideanLin ∘ₗ (channelMatrix h).toEuclideanLin := by
  rw [← conjTranspose_channelMatrix_mul_self]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Operator factorization `((widebandMatrix h).toEuclideanLin) = H ∘ₗ Hᴴ`. -/
theorem toEuclideanLin_widebandMatrix_eq_comp (h : Fin N_r → EuclideanSpace ℂ ι) :
    (widebandMatrix h).toEuclideanLin =
      (channelMatrix h).toEuclideanLin ∘ₗ ((channelMatrix h)ᴴ).toEuclideanLin := by
  rw [widebandMatrix_def]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Action of `(widebandMatrix h).toEuclideanLin` as a sum of rank-one projections
`∑ j, ⟪h j, u⟫_ℂ • h j`. -/
theorem toEuclideanLin_widebandMatrix_apply (h : Fin N_r → EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ ι) :
    (widebandMatrix h).toEuclideanLin u = ∑ j : Fin N_r, ⟪h j, u⟫_ℂ • h j := by
  rw [toEuclideanLin_widebandMatrix_eq_comp, LinearMap.comp_apply,
    toEuclideanLin_channelMatrix_apply, linearCombChannel_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Every eigenvector `u` of `widebandMatrix h` with nonzero eigenvalue `χ ≠ 0` lies in the span
of the columns of `channelMatrix h` via `canonicalChannelWeight h χ u`. -/
theorem linearCombChannel_canonicalChannelWeight_of_eigenvector
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ} {u : EuclideanSpace ℂ ι} (hχ : χ ≠ 0)
    (heig : (widebandMatrix h).toEuclideanLin u = χ • u) :
    linearCombChannel h (canonicalChannelWeight h χ u) = u := by
  rw [linearCombChannel_def]
  simp_rw [canonicalChannelWeight_apply, mul_smul, ← Finset.smul_sum,
    ← toEuclideanLin_widebandMatrix_apply, heig, smul_smul, inv_mul_cancel₀ hχ, one_smul]

/-- The canonical channel weight vector of any eigenvector `u` of `widebandMatrix h` with nonzero
eigenvalue `χ` is an eigenvector of `channelGramMatrix h` with the same eigenvalue `χ`. -/
theorem channelGramMatrix_canonicalChannelWeight_of_eigenvector
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ} {u : EuclideanSpace ℂ ι} (hχ : χ ≠ 0)
    (heig : (widebandMatrix h).toEuclideanLin u = χ • u) :
    (channelGramMatrix h).toEuclideanLin (WithLp.toLp 2 (canonicalChannelWeight h χ u)) =
      χ • WithLp.toLp 2 (canonicalChannelWeight h χ u) := by
  rw [toEuclideanLin_channelGramMatrix_eq_comp, LinearMap.comp_apply,
    toEuclideanLin_channelMatrix_apply,
    linearCombChannel_canonicalChannelWeight_of_eigenvector hχ heig]
  ext j
  simp only [toEuclideanLin_conjTranspose_channelMatrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    canonicalChannelWeight_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hχ, one_mul]

/-- For any eigenvector `u` of `widebandMatrix h` with nonzero real eigenvalue `χ`,
`‖u‖^2 = χ * ‖canonicalChannelWeight h (χ : ℂ) u‖^2`. -/
theorem norm_sq_eq_mul_norm_sq_canonicalChannelWeight
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℝ} {u : EuclideanSpace ℂ ι} (hχ : χ ≠ 0)
    (heig : (widebandMatrix h).toEuclideanLin u = (χ : ℂ) • u) :
    ‖u‖ ^ 2 = χ * ‖WithLp.toLp 2 (canonicalChannelWeight h (χ : ℂ) u)‖ ^ 2 := by
  have hχc : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ
  have hu := linearCombChannel_canonicalChannelWeight_of_eigenvector hχc heig
  have hgram := channelGramMatrix_canonicalChannelWeight_of_eigenvector hχc heig
  calc ‖u‖ ^ 2 = ‖linearCombChannel h (canonicalChannelWeight h (χ : ℂ) u)‖ ^ 2 := by rw [hu]
    _ = RCLike.re ⟪WithLp.toLp 2 (canonicalChannelWeight h (χ : ℂ) u),
          (channelGramMatrix h).toEuclideanLin
            (WithLp.toLp 2 (canonicalChannelWeight h (χ : ℂ) u))⟫_ℂ :=
        norm_sq_linearCombChannel h _
    _ = RCLike.re ⟪WithLp.toLp 2 (canonicalChannelWeight h (χ : ℂ) u),
          (χ : ℂ) • WithLp.toLp 2 (canonicalChannelWeight h (χ : ℂ) u)⟫_ℂ := by rw [hgram]
    _ = χ * ‖WithLp.toLp 2 (canonicalChannelWeight h (χ : ℂ) u)‖ ^ 2 := by
        rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq (𝕜 := ℂ)]

end PrecodingEuclideanLin

/-- Matrix-form eigenvalue decomposition `ℋ * U = U * diag(χ)` holds iff each column `u r` is
an eigenvector of `widebandMatrix h` with eigenvalue `χ r`. -/
theorem widebandMatrix_mul_channelMatrix_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N_r : ℕ}
    (h u : Fin N_r → EuclideanSpace ℂ ι) (χ : Fin N_r → ℂ) :
    widebandMatrix h * channelMatrix u = channelMatrix u * Matrix.diagonal χ ↔
      ∀ r : Fin N_r, (widebandMatrix h).toEuclideanLin (u r) = χ r • u r := by
  constructor
  · intro hmat r
    ext i
    have hi := congrFun (congrFun hmat i) r
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hi
  · intro heig
    ext i r
    have hi := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) (heig r)
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hi

/-- Matrix-form eigenvalue decomposition `S * Λ = Λ * diag(χ)` holds iff each column `lam r` is
an eigenvector of `channelGramMatrix h` with eigenvalue `χ r`. -/
theorem channelGramMatrix_mul_channelWeightMatrix_eq_iff {ι : Type*} [Fintype ι] {N_r : ℕ}
    (h : Fin N_r → EuclideanSpace ℂ ι) (lam : Fin N_r → Fin N_r → ℂ) (χ : Fin N_r → ℂ) :
    channelGramMatrix h * channelWeightMatrix lam = channelWeightMatrix lam * Matrix.diagonal χ ↔
      ∀ r : Fin N_r,
        (channelGramMatrix h).toEuclideanLin (WithLp.toLp 2 (lam r)) =
          χ r • WithLp.toLp 2 (lam r) := by
  constructor
  · intro hmat r
    ext j
    have hj := congrFun (congrFun hmat j) r
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hj
  · intro heig
    ext j r
    have hj := congrArg (fun v : EuclideanSpace ℂ (Fin N_r) ↦ v.ofLp j) (heig r)
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hj

/-- Every real eigenvalue `χ` of `widebandMatrix h` with nonzero eigenvector `u` is nonnegative. -/
theorem eigenvalue_nonneg_of_widebandMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {N_r : ℕ}
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℝ} {u : EuclideanSpace ℂ ι} (hu : u ≠ 0)
    (heig : (widebandMatrix h).toEuclideanLin u = (χ : ℂ) • u) : 0 ≤ χ := by
  have hre_eig :
      RCLike.re ⟪u, (widebandMatrix h).toEuclideanLin u⟫_ℂ = χ * ‖u‖ ^ 2 := by
    rw [heig, inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hre_sum :
      RCLike.re ⟪u, (widebandMatrix h).toEuclideanLin u⟫_ℂ =
        ∑ j : Fin N_r, ‖⟪h j, u⟫_ℂ‖ ^ 2 := by
    rw [toEuclideanLin_widebandMatrix_apply, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (h j) u, RCLike.re_to_complex,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      RCLike.norm_conj]
  have hnonneg : 0 ≤ χ * ‖u‖ ^ 2 := by
    rw [← hre_eig, hre_sum]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  exact nonneg_of_mul_nonneg_left hnonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))

/-- Every real eigenvalue `χ` of `channelGramMatrix h` with nonzero eigenvector `lam` is
nonnegative. -/
theorem eigenvalue_nonneg_of_channelGramMatrix {ι : Type*} [Fintype ι] {N_r : ℕ}
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℝ} {lam : EuclideanSpace ℂ (Fin N_r)}
    (hlam : lam ≠ 0) (heig : (channelGramMatrix h).toEuclideanLin lam = (χ : ℂ) • lam) :
    0 ≤ χ := by
  have hre_eig :
      RCLike.re ⟪lam, (channelGramMatrix h).toEuclideanLin lam⟫_ℂ = χ * ‖lam‖ ^ 2 := by
    rw [heig, inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hnonneg : 0 ≤ χ * ‖lam‖ ^ 2 := by
    rw [← hre_eig, ← norm_sq_linearCombChannel]
    exact sq_nonneg _
  exact nonneg_of_mul_nonneg_left hnonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hlam))

/-! ### Section 4: Complex Exponential Channel Weights and Periodic Sampling Predicates -/

/-- Closed-form `L`-term complex exponential channel weight model
`∑ l : Fin L, b l * exp(i * w l * t)`. -/
noncomputable def exponentialWeight {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ) (t : ℝ) : ℂ :=
  ∑ l : Fin L, b l * Complex.exp (Complex.I * (w l : ℂ) * (t : ℂ))

theorem exponentialWeight_def {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ) (t : ℝ) :
    exponentialWeight b w t =
      ∑ l : Fin L, b l * Complex.exp (Complex.I * (w l : ℂ) * (t : ℂ)) := by
  rfl

@[simp]
theorem exponentialWeight_apply {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ) (t : ℝ) :
    exponentialWeight b w t =
      ∑ l : Fin L, b l * Complex.exp (Complex.I * (w l : ℂ) * (t : ℂ)) := by
  rfl

/-- Cycle-normalized complex exponential weight interpolation
`∑ l : Fin L, b l * exp(i * (w l / T_svd) * t_p)` over SVD sampling period `T_svd`. -/
noncomputable def scaledExponentialWeight {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ)
    (T_svd t_p : ℝ) : ℂ :=
  exponentialWeight b (fun l ↦ w l / T_svd) t_p

theorem scaledExponentialWeight_def {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ) (T_svd t_p : ℝ) :
    scaledExponentialWeight b w T_svd t_p = exponentialWeight b (fun l ↦ w l / T_svd) t_p := by
  rfl

/-- Integer subframe `t` is an SVD sample subframe relative to initial subframe `t_in` and cycle
length `T_svd` (`(t - t_in) % T_svd = 0`). -/
def IsSampleSubframe (t_in : ℤ) (T_svd : ℕ) (t : ℤ) : Prop :=
  (t - t_in) % (T_svd : ℤ) = 0

@[simp]
theorem isSampleSubframe_iff (t_in : ℤ) (T_svd : ℕ) (t : ℤ) :
    IsSampleSubframe t_in T_svd t ↔ (t - t_in) % (T_svd : ℤ) = 0 :=
  Iff.rfl

/-- Integer subframe `t_p` is a non-sample interpolated subframe in `[t_in, t_ed]`. -/
def IsInterpolatedSubframe (t_in t_ed : ℤ) (T_svd : ℕ) (t_p : ℤ) : Prop :=
  (t_p - t_in) % (T_svd : ℤ) ≠ 0 ∧ t_in ≤ t_p ∧ t_p ≤ t_ed

@[simp]
theorem isInterpolatedSubframe_iff (t_in t_ed : ℤ) (T_svd : ℕ) (t_p : ℤ) :
    IsInterpolatedSubframe t_in t_ed T_svd t_p ↔
      (t_p - t_in) % (T_svd : ℤ) ≠ 0 ∧ t_in ≤ t_p ∧ t_p ≤ t_ed :=
  Iff.rfl

/-- Sample subframes and interpolated subframes are mutually exclusive. -/
theorem not_isSampleSubframe_of_isInterpolatedSubframe {t_in t_ed : ℤ} {T_svd : ℕ} {t_p : ℤ}
    (h : IsInterpolatedSubframe t_in t_ed T_svd t_p) :
    ¬ IsSampleSubframe t_in T_svd t_p :=
  h.1

end Papers.arxiv_2410_04475
