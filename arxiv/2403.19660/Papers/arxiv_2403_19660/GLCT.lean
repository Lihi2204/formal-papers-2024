module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Discrete Linear
   Canonical Transform on Graphs: Uncertainty Principle and Sampling", arXiv:2403.19660 (v3),
   https://arxiv.org/abs/2403.19660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos

/-!
# Graph Linear Canonical Transform and Localization Projectors

Foundational operators for graph signal processing in the discrete graph linear canonical
transform (GLCT) domain on canonical finite-dimensional complex Euclidean space
`EuclideanSpace ℂ ι` and unitary matrices `Matrix.unitaryGroup ι ℂ`.

## Main declarations

- **GLCT parameter mapping**: `glctScale`, `glctChirp`, `glctAngle` on
  `Matrix.SpecialLinearGroup (Fin 2) ℝ`, positivity of `glctScale`, exact trigonometric
  identities, and the first-quadrant `Real.arccos` / `Real.arcsin` agreement.
- **Three-stage GLCT factorization**: `glctChirpPhase`, `diagUnitary`, `glctMatrix`,
  `glctInvMatrix`, `glctMatrix_mem_unitaryGroup`, `glctInvMatrix_eq_conjTranspose`,
  `glctMatrix_gfrft_specialization`, and `glctMatrix_gft_specialization`.
- **Vertex and spectral localization projectors**: `vertexProj`, `spectralDiag`,
  `spectralProj`, Hermitian/PSD/idempotent APIs, complement orthogonal identities, and exact
  `Matrix.Norms.L2Operator` norm evaluations.
- **Rectangular sampling operator**: `samplingMatrix`, `samplingMatrix_conjTranspose_mul_self`,
  `samplingMatrix_mul_conjTranspose`, `sampledSignal`, `interpRecovery`, and complement
  Pythagorean norm decomposition.

## Source correspondence

Corresponds to `elsarticle-template.tex` (`arXiv:2403.19660v3`):
- Section 2 (Preliminaries), Subsection 2.1 (Graph Linear Canonical Transform,
  Eqs. (1)–(6), Definition 1, Remarks 1–3, Figures 2–3)
- Subsection 2.3 (Sampling on Graph Signals, Eq. (9))
- Section 3, Subsection 3.1 (Localization in Vertex and Spectral Domains, Eqs. (10)–(11)).

## Formalization Notes

- Section 2.1, Definition 1, Eq. (5) (`elsarticle-template.tex:231–233`, parameter relation
  `α = (2/π) cos⁻¹(a/β) = (2/π) sin⁻¹(b/β)`): `glctAngle` is defined in radians via
  `Complex.arg (a + b * I)` (matching Remark 2's rotation convention `a = cos α, b = sin α`
  without the `2 / π` normalization factor). In the first quadrant `0 ≤ a ∧ 0 ≤ b` it agrees
  with both principal branches (`glctAngle_eq_arccos_of_nonneg` and
  `glctAngle_eq_arcsin_of_nonneg`), while outside the first quadrant `cos⁻¹(a/β)` and
  `sin⁻¹(b/β)` disagree on `SL(2, ℝ)`; see `Counterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2403_19660

/-! ### 1. GLCT Parameter Matrix Relations -/

section ParameterRelations

/-- Scaling parameter `β = √(a² + b²)` associated to a GLCT matrix
`M = [[a, b], [c, d]] ∈ SL(2, ℝ)`. -/
def glctScale (M : SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2)

/-- Definitional formula for `glctScale`. -/
theorem glctScale_def (M : SpecialLinearGroup (Fin 2) ℝ) :
    glctScale M = Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2) := by rfl

/-- Chirp parameter `ξ = (ac + bd) / (a² + b²)` associated to a GLCT matrix `M ∈ SL(2, ℝ)`. -/
def glctChirp (M : SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  (M 0 0 * M 1 0 + M 0 1 * M 1 1) / (M 0 0 ^ 2 + M 0 1 ^ 2)

/-- Definitional formula for `glctChirp`. -/
theorem glctChirp_def (M : SpecialLinearGroup (Fin 2) ℝ) :
    glctChirp M = (M 0 0 * M 1 0 + M 0 1 * M 1 1) / (M 0 0 ^ 2 + M 0 1 ^ 2) := by rfl

/-- Rotation angle `α ∈ (-π, π]` associated to a GLCT matrix `M ∈ SL(2, ℝ)`, defined as
`Complex.arg (a + b * I)` so that `cos α = a / β` and `sin α = b / β` hold globally. -/
def glctAngle (M : SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  Complex.arg ((M 0 0 : ℂ) + (M 0 1 : ℂ) * Complex.I)

/-- Definitional formula for `glctAngle`. -/
theorem glctAngle_def (M : SpecialLinearGroup (Fin 2) ℝ) :
    glctAngle M = Complex.arg ((M 0 0 : ℂ) + (M 0 1 : ℂ) * Complex.I) := by rfl

/-- For any `M ∈ SL(2, ℝ)`, the first-row squared norm `a² + b²` is strictly positive. -/
theorem fst_row_sq_add_sq_pos (M : SpecialLinearGroup (Fin 2) ℝ) :
    0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ)]
    exact M.2
  have hne : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2, zero_mul, zero_mul, sub_zero] at hdet
    norm_num at hdet
  rcases hne with ha | hb
  · positivity
  · positivity

/-- For any `M ∈ SL(2, ℝ)`, the scaling parameter `glctScale M` is strictly positive. -/
theorem glctScale_pos (M : SpecialLinearGroup (Fin 2) ℝ) : 0 < glctScale M :=
  Real.sqrt_pos.mpr (fst_row_sq_add_sq_pos M)

private lemma complex_norm_glctRow_eq_glctScale (M : SpecialLinearGroup (Fin 2) ℝ) :
    ‖(M 0 0 : ℂ) + (M 0 1 : ℂ) * Complex.I‖ = glctScale M := by
  have hz : (M 0 0 : ℂ) + (M 0 1 : ℂ) * Complex.I = ⟨M 0 0, M 0 1⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.norm_eq_sqrt_sq_add_sq, glctScale_def]

private lemma complex_glctRow_ne_zero (M : SpecialLinearGroup (Fin 2) ℝ) :
    (M 0 0 : ℂ) + (M 0 1 : ℂ) * Complex.I ≠ 0 := by
  rw [← norm_ne_zero_iff, complex_norm_glctRow_eq_glctScale]
  exact (glctScale_pos M).ne'

/-- Global cosine identity `cos (glctAngle M) = a / glctScale M` for `M ∈ SL(2, ℝ)`. -/
theorem cos_glctAngle (M : SpecialLinearGroup (Fin 2) ℝ) :
    Real.cos (glctAngle M) = M 0 0 / glctScale M := by
  have hz := Complex.cos_arg (complex_glctRow_ne_zero M)
  rw [← glctAngle_def, complex_norm_glctRow_eq_glctScale] at hz
  simpa using hz

/-- Global sine identity `sin (glctAngle M) = b / glctScale M` for `M ∈ SL(2, ℝ)`. -/
theorem sin_glctAngle (M : SpecialLinearGroup (Fin 2) ℝ) :
    Real.sin (glctAngle M) = M 0 1 / glctScale M := by
  have hz := Complex.sin_arg ((M 0 0 : ℂ) + (M 0 1 : ℂ) * Complex.I)
  rw [← glctAngle_def, complex_norm_glctRow_eq_glctScale] at hz
  simpa using hz

/-- In the upper half-plane (`0 ≤ b`), `glctAngle M = arccos (a / β)` for all `M ∈ SL(2, ℝ)`. -/
theorem glctAngle_eq_arccos_of_nonneg (M : SpecialLinearGroup (Fin 2) ℝ) (hb : 0 ≤ M 0 1) :
    glctAngle M = Real.arccos (M 0 0 / glctScale M) := by
  have hnonneg : 0 ≤ glctAngle M := by
    rw [glctAngle_def, Complex.arg_nonneg_iff]
    simpa using hb
  have hle : glctAngle M ≤ π := Complex.arg_le_pi _
  rw [← cos_glctAngle M, Real.arccos_cos hnonneg hle]

/-- In the right half-plane (`0 ≤ a`), `glctAngle M = arcsin (b / β)` for all `M ∈ SL(2, ℝ)`. -/
theorem glctAngle_eq_arcsin_of_nonneg (M : SpecialLinearGroup (Fin 2) ℝ) (ha : 0 ≤ M 0 0) :
    glctAngle M = Real.arcsin (M 0 1 / glctScale M) := by
  have hcos : 0 ≤ Real.cos (glctAngle M) := by
    rw [cos_glctAngle]
    exact div_nonneg ha (glctScale_pos M).le
  have hmem := (Real.le_cos_iff_mem_Icc zero_le_one
    ⟨(Complex.arg_mem_Ioc _).1.le, Complex.arg_le_pi _⟩).mp hcos
  rw [← glctAngle_def] at hmem
  rw [Real.arccos_zero] at hmem
  rw [← sin_glctAngle M, Real.arcsin_sin hmem.1 hmem.2]

/-- When `M` represents a rotation matrix `[[cos θ, sin θ], [-sin θ, cos θ]]`, `glctScale M = 1`
and `glctChirp M = 0`. -/
theorem glctScale_and_chirp_of_rotation (θ : ℝ)
    (M : SpecialLinearGroup (Fin 2) ℝ)
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]) :
    glctScale M = 1 ∧ glctChirp M = 0 := by
  have h00 : M 0 0 = Real.cos θ := congrFun (congrFun hM 0) 0
  have h01 : M 0 1 = Real.sin θ := congrFun (congrFun hM 0) 1
  have h10 : M 1 0 = -Real.sin θ := congrFun (congrFun hM 1) 0
  have h11 : M 1 1 = Real.cos θ := congrFun (congrFun hM 1) 1
  have hsq : M 0 0 ^ 2 + M 0 1 ^ 2 = 1 := by
    rw [h00, h01, Real.cos_sq_add_sin_sq]
  refine ⟨?_, ?_⟩
  · rw [glctScale_def, hsq, Real.sqrt_one]
  · rw [glctChirp_def, hsq, div_one, h00, h01, h10, h11]
    ring

end ParameterRelations

/-! ### 2. Three-Stage Unitary GLCT Factorization -/

section UnitaryGLCT

/-- Graph chirp multiplication (CM) phase factor `exp (I * (π / 2 * k * ξ))`. -/
def glctChirpPhase (k ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((π / 2 * k * ξ : ℝ) : ℂ))

/-- Definitional formula for `glctChirpPhase`. -/
theorem glctChirpPhase_def (k ξ : ℝ) :
    glctChirpPhase k ξ = Complex.exp (Complex.I * ((π / 2 * k * ξ : ℝ) : ℂ)) := by rfl

/-- Every graph chirp multiplication phase factor lies on the unit circle. -/
@[simp]
theorem norm_glctChirpPhase (k ξ : ℝ) : ‖glctChirpPhase k ξ‖ = 1 := by
  rw [glctChirpPhase_def, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Affine chirp spectral sequence `i ↦ glctChirpPhase (k i) (l * k i + f)`. -/
def glctChirpDiag {ι : Type*} (k : ι → ℝ) (l f : ℝ) : ι → ℂ :=
  fun i ↦ glctChirpPhase (k i) (l * k i + f)

/-- Definitional formula for `glctChirpDiag`. -/
theorem glctChirpDiag_def {ι : Type*} (k : ι → ℝ) (l f : ℝ) :
    glctChirpDiag k l f = fun i ↦ glctChirpPhase (k i) (l * k i + f) := by rfl

/-- Every entry of `glctChirpDiag k l f` lies on the unit circle. -/
@[simp]
theorem norm_glctChirpDiag {ι : Type*} (k : ι → ℝ) (l f : ℝ) (i : ι) :
    ‖glctChirpDiag k l f i‖ = 1 :=
  norm_glctChirpPhase (k i) (l * k i + f)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary diagonal matrix constructed from a unit-modulus spectral function `d : ι → ℂ`. -/
def diagUnitary (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) : unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd i]
    norm_num⟩

/-- Definitional matrix coercion of `diagUnitary`. -/
@[simp]
theorem coe_diagUnitary (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    ((diagUnitary d hd : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = Matrix.diagonal d := by rfl

/-- The three-stage GLCT operator `O^M = Λ^ξ * Q_β * Λ^α * Qᴴ`, parametrized by unitary bases
`Q, Q_β` (or real orthogonal bases, where `Qᴴ = Qᵀ`) and unit-modulus diagonal spectral
multipliers `Λ_α, Λ_ξ`. -/
def glctMatrix (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal Λ_ξ * (Q_β : Matrix ι ι ℂ) * Matrix.diagonal Λ_α *
    ((Q : Matrix ι ι ℂ)ᴴ)

/-- Definitional formula for `glctMatrix`. -/
theorem glctMatrix_def (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ) :
    glctMatrix Q Q_β Λ_α Λ_ξ =
      Matrix.diagonal Λ_ξ * (Q_β : Matrix ι ι ℂ) * Matrix.diagonal Λ_α *
        ((Q : Matrix ι ι ℂ)ᴴ) := by rfl

/-- The inverse GLCT (IGLCT) operator `O^{-M} = Q * Λ^{-α} * Q_βᴴ * Λ^{-ξ}`. -/
def glctInvMatrix (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ) : Matrix ι ι ℂ :=
  (Q : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ star (Λ_α i)) *
    ((Q_β : Matrix ι ι ℂ)ᴴ) * Matrix.diagonal (fun i ↦ star (Λ_ξ i))

/-- Definitional formula for `glctInvMatrix`. -/
theorem glctInvMatrix_def (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ) :
    glctInvMatrix Q Q_β Λ_α Λ_ξ =
      (Q : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ star (Λ_α i)) *
        ((Q_β : Matrix ι ι ℂ)ᴴ) * Matrix.diagonal (fun i ↦ star (Λ_ξ i)) := by rfl

/-- The inverse GLCT matrix equals the conjugate transpose of the forward GLCT matrix. -/
theorem glctInvMatrix_eq_conjTranspose (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ) :
    glctInvMatrix Q Q_β Λ_α Λ_ξ = (glctMatrix Q Q_β Λ_α Λ_ξ)ᴴ := by
  rw [glctInvMatrix_def, glctMatrix_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

/-- When `Q` has real entries (`(Q : Matrix ι ι ℂ)ᴴ = (Q : Matrix ι ι ℂ)ᵀ`),
`glctMatrix` matches the transpose formula `Λ^ξ * Q_β * Λ^α * Qᵀ` literally. -/
theorem glctMatrix_eq_transpose_of_conjTranspose_eq_transpose
    (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ)
    (hQ : (Q : Matrix ι ι ℂ)ᴴ = (Q : Matrix ι ι ℂ)ᵀ) :
    glctMatrix Q Q_β Λ_α Λ_ξ =
      Matrix.diagonal Λ_ξ * (Q_β : Matrix ι ι ℂ) * Matrix.diagonal Λ_α *
        (Q : Matrix ι ι ℂ)ᵀ := by
  rw [glctMatrix_def, hQ]

/-- When `Λ_α` and `Λ_ξ` have unit-modulus entries, `glctMatrix Q Q_β Λ_α Λ_ξ` belongs to
`Matrix.unitaryGroup ι ℂ`. -/
theorem glctMatrix_mem_unitaryGroup (Q Q_β : unitaryGroup ι ℂ)
    (Λ_α Λ_ξ : ι → ℂ) (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1) :
    glctMatrix Q Q_β Λ_α Λ_ξ ∈ unitaryGroup ι ℂ := by
  let Dξ := diagUnitary Λ_ξ hξ
  let Dα := diagUnitary Λ_α hα
  have hprod : ((Dξ * Q_β * Dα * star Q : unitaryGroup ι ℂ) : Matrix ι ι ℂ) ∈
      unitaryGroup ι ℂ := (Dξ * Q_β * Dα * star Q).2
  simpa only [Submonoid.coe_mul, coe_diagUnitary, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, glctMatrix_def, Dξ, Dα] using hprod

/-- Bundled unitary GLCT operator in `Matrix.unitaryGroup ι ℂ`. -/
def glctUnitary (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ)
    (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1) : unitaryGroup ι ℂ :=
  ⟨glctMatrix Q Q_β Λ_α Λ_ξ, glctMatrix_mem_unitaryGroup Q Q_β Λ_α Λ_ξ hα hξ⟩

/-- Definitional matrix coercion of `glctUnitary`. -/
@[simp]
theorem coe_glctUnitary (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ)
    (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1) :
    ((glctUnitary Q Q_β Λ_α Λ_ξ hα hξ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      glctMatrix Q Q_β Λ_α Λ_ξ := by rfl

/-- Left inverse identity `O^{-M} * O^M = 1`. -/
theorem glctInvMatrix_mul_glctMatrix (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ)
    (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1) :
    glctInvMatrix Q Q_β Λ_α Λ_ξ * glctMatrix Q Q_β Λ_α Λ_ξ = 1 := by
  rw [glctInvMatrix_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp (glctMatrix_mem_unitaryGroup Q Q_β Λ_α Λ_ξ hα hξ)

/-- Right inverse identity `O^M * O^{-M} = 1`. -/
theorem glctMatrix_mul_glctInvMatrix (Q Q_β : unitaryGroup ι ℂ) (Λ_α Λ_ξ : ι → ℂ)
    (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1) :
    glctMatrix Q Q_β Λ_α Λ_ξ * glctInvMatrix Q Q_β Λ_α Λ_ξ = 1 := by
  rw [glctInvMatrix_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp (glctMatrix_mem_unitaryGroup Q Q_β Λ_α Λ_ξ hα hξ)

/-- Graph fractional Fourier transform (GFRFT) specialization: when `Q_β = Q` (`β = 1`) and
`Λ_ξ = 1` (`ξ = 0`), the GLCT matrix reduces to `Q * diagonal Λ_α * Qᴴ`. -/
theorem glctMatrix_gfrft_specialization (Q : unitaryGroup ι ℂ) (Λ_α : ι → ℂ) :
    glctMatrix Q Q Λ_α (fun _ ↦ 1) =
      (Q : Matrix ι ι ℂ) * Matrix.diagonal Λ_α * ((Q : Matrix ι ι ℂ)ᴴ) := by
  rw [glctMatrix_def, Matrix.diagonal_one, Matrix.one_mul]

/-- Graph Fourier transform (GFT) specialization: when `Q_β = Q`, `Λ_ξ = 1`, and `Λ_α = Λ` for the
eigenvalues `Λ` of `Vinv = Q * diagonal Λ * Qᴴ`, the GLCT matrix equals `Vinv`. -/
theorem glctMatrix_gft_specialization (Q : unitaryGroup ι ℂ) (Λ : ι → ℂ)
    (Vinv : Matrix ι ι ℂ)
    (hV : Vinv = (Q : Matrix ι ι ℂ) * Matrix.diagonal Λ * (Q : Matrix ι ι ℂ)ᴴ) :
    glctMatrix Q Q Λ (fun _ ↦ 1) = Vinv := by
  rw [glctMatrix_gfrft_specialization, hV]

/-- Forward GLCT `x̂ = O^M x` of a graph signal `x : EuclideanSpace ℂ ι`. -/
def glctTransform (O : unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (O : Matrix ι ι ℂ).toEuclideanLin x

/-- Definitional formula for `glctTransform`. -/
theorem glctTransform_def (O : unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    glctTransform O x = (O : Matrix ι ι ℂ).toEuclideanLin x := by rfl

/-- Inverse GLCT `x = O^{-M} x̂` of a spectral graph signal `xhat : EuclideanSpace ℂ ι`. -/
def iglctTransform (O : unitaryGroup ι ℂ) (xhat : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((O : Matrix ι ι ℂ)ᴴ).toEuclideanLin xhat

/-- Definitional formula for `iglctTransform`. -/
theorem iglctTransform_def (O : unitaryGroup ι ℂ) (xhat : EuclideanSpace ℂ ι) :
    iglctTransform O xhat = ((O : Matrix ι ι ℂ)ᴴ).toEuclideanLin xhat := by rfl

/-- Applying the inverse GLCT to the forward GLCT recovers the original graph signal. -/
@[simp]
theorem iglctTransform_glctTransform (O : unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    iglctTransform O (glctTransform O x) = x := by
  have hO : (O : Matrix ι ι ℂ)ᴴ * (O : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp O.2
  rw [iglctTransform_def, glctTransform_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

/-- Applying the forward GLCT to the inverse GLCT recovers the spectral graph signal. -/
@[simp]
theorem glctTransform_iglctTransform (O : unitaryGroup ι ℂ) (xhat : EuclideanSpace ℂ ι) :
    glctTransform O (iglctTransform O xhat) = xhat := by
  have hO : (O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp O.2
  rw [glctTransform_def, iglctTransform_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

/-- Plancherel norm preservation for `glctTransform`. -/
@[simp]
theorem norm_glctTransform (O : unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖glctTransform O x‖ = ‖x‖ := by
  have heq : glctTransform O x = UnitaryGroup.toLinearIsometryEquiv O x := by
    rw [glctTransform_def, UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  rw [heq, LinearIsometryEquiv.norm_map]

end UnitaryGLCT

/-! ### 3. Vertex-Limiting and Spectral-Limiting Projectors -/

section ProjectorDefs

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal vertex-limiting indicator matrix `D_S` on a vertex subset `S : Finset ι`. -/
def vertexProj (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i ↦ if i ∈ S then (1 : ℂ) else 0)

/-- Definitional formula for `vertexProj`. -/
theorem vertexProj_def (S : Finset ι) :
    vertexProj S = Matrix.diagonal (fun i ↦ if i ∈ S then (1 : ℂ) else 0) := by rfl

@[simp]
theorem vertexProj_apply_eq (S : Finset ι) {i j : ι} :
    vertexProj S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp [vertexProj_def, Matrix.diagonal_apply]

/-- Diagonal spectral mask `Σ_F` on a frequency subset `F : Finset ι`. -/
def spectralDiag (F : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i ↦ if i ∈ F then (1 : ℂ) else 0)

/-- Definitional formula for `spectralDiag`. -/
theorem spectralDiag_def (F : Finset ι) :
    spectralDiag F = Matrix.diagonal (fun i ↦ if i ∈ F then (1 : ℂ) else 0) := by rfl

/-- `vertexProj S` is Hermitian. -/
theorem isHermitian_vertexProj (S : Finset ι) : (vertexProj S).IsHermitian := by
  rw [vertexProj_def]
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  rw [isSelfAdjoint_iff, funext_iff]
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

/-- `vertexProj S` is positive semidefinite. -/
theorem posSemidef_vertexProj (S : Finset ι) : (vertexProj S).PosSemidef := by
  rw [vertexProj_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- `spectralDiag F` is Hermitian. -/
theorem isHermitian_spectralDiag (F : Finset ι) : (spectralDiag F).IsHermitian :=
  isHermitian_vertexProj F

/-- `spectralDiag F` is positive semidefinite. -/
theorem posSemidef_spectralDiag (F : Finset ι) : (spectralDiag F).PosSemidef :=
  posSemidef_vertexProj F

end ProjectorDefs

section Projectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral-limiting orthogonal projector `B^M_F = O^{-M} * Σ_F * O^M`. -/
def spectralProj (O : unitaryGroup ι ℂ) (F : Finset ι) : Matrix ι ι ℂ :=
  ((O : Matrix ι ι ℂ)ᴴ) * spectralDiag F * (O : Matrix ι ι ℂ)

/-- Definitional formula for `spectralProj`. -/
theorem spectralProj_def (O : unitaryGroup ι ℂ) (F : Finset ι) :
    spectralProj O F = ((O : Matrix ι ι ℂ)ᴴ) * spectralDiag F * (O : Matrix ι ι ℂ) := by rfl

/-- `vertexProj S` is idempotent: `D_S * D_S = D_S`. -/
@[simp]
theorem vertexProj_mul_self (S : Finset ι) : vertexProj S * vertexProj S = vertexProj S := by
  rw [vertexProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

/-- Complement sum identity: `D_S + D_{Sᶜ} = 1`. -/
@[simp]
theorem vertexProj_add_compl (S : Finset ι) : vertexProj S + vertexProj Sᶜ = 1 := by
  rw [vertexProj_def, vertexProj_def, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1; funext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Complement product identity: `D_S * D_{Sᶜ} = 0`. -/
@[simp]
theorem vertexProj_mul_compl (S : Finset ι) : vertexProj S * vertexProj Sᶜ = 0 := by
  rw [vertexProj_def, vertexProj_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; funext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Reverse complement product identity: `D_{Sᶜ} * D_S = 0`. -/
@[simp]
theorem compl_mul_vertexProj (S : Finset ι) : vertexProj Sᶜ * vertexProj S = 0 := by
  rw [← compl_compl S]
  simpa only [compl_compl] using vertexProj_mul_compl Sᶜ

/-- `spectralProj O F` is Hermitian. -/
theorem isHermitian_spectralProj (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (spectralProj O F).IsHermitian := by
  rw [spectralProj_def]
  exact Matrix.isHermitian_conjTranspose_mul_mul (O : Matrix ι ι ℂ) (isHermitian_spectralDiag F)

/-- `spectralProj O F` is positive semidefinite. -/
theorem posSemidef_spectralProj (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (spectralProj O F).PosSemidef := by
  rw [spectralProj_def]
  exact (posSemidef_spectralDiag F).conjTranspose_mul_mul_same (O : Matrix ι ι ℂ)

/-- `spectralProj O F` is idempotent: `B^M_F * B^M_F = B^M_F`. -/
@[simp]
theorem spectralProj_mul_self (O : unitaryGroup ι ℂ) (F : Finset ι) :
    spectralProj O F * spectralProj O F = spectralProj O F := by
  have hO : (O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp O.2
  have hD : spectralDiag F * spectralDiag F = spectralDiag F := vertexProj_mul_self F
  calc
    spectralProj O F * spectralProj O F
        = (O : Matrix ι ι ℂ)ᴴ * spectralDiag F * ((O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ) *
            spectralDiag F * (O : Matrix ι ι ℂ) := by
          simp only [spectralProj_def, Matrix.mul_assoc]
    _ = (O : Matrix ι ι ℂ)ᴴ * (spectralDiag F * spectralDiag F) * (O : Matrix ι ι ℂ) := by
          rw [hO, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = spectralProj O F := by rw [hD, spectralProj_def]

/-- Complement sum identity: `B^M_F + B^M_{Fᶜ} = 1`. -/
@[simp]
theorem spectralProj_add_compl (O : unitaryGroup ι ℂ) (F : Finset ι) :
    spectralProj O F + spectralProj O Fᶜ = 1 := by
  have hO : (O : Matrix ι ι ℂ)ᴴ * (O : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp O.2
  have hsum : spectralDiag F + spectralDiag Fᶜ = 1 := vertexProj_add_compl F
  calc
    spectralProj O F + spectralProj O Fᶜ
        = (O : Matrix ι ι ℂ)ᴴ * (spectralDiag F + spectralDiag Fᶜ) * (O : Matrix ι ι ℂ) := by
          simp only [spectralProj_def, Matrix.mul_add, Matrix.add_mul]
    _ = 1 := by rw [hsum, Matrix.mul_one, hO]

/-- Complement product identity: `B^M_F * B^M_{Fᶜ} = 0`. -/
@[simp]
theorem spectralProj_mul_compl (O : unitaryGroup ι ℂ) (F : Finset ι) :
    spectralProj O F * spectralProj O Fᶜ = 0 := by
  have hO : (O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp O.2
  have hmul : spectralDiag F * spectralDiag Fᶜ = 0 := vertexProj_mul_compl F
  calc
    spectralProj O F * spectralProj O Fᶜ
        = (O : Matrix ι ι ℂ)ᴴ * spectralDiag F * ((O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ) *
            spectralDiag Fᶜ * (O : Matrix ι ι ℂ) := by
          simp only [spectralProj_def, Matrix.mul_assoc]
    _ = (O : Matrix ι ι ℂ)ᴴ * (spectralDiag F * spectralDiag Fᶜ) * (O : Matrix ι ι ℂ) := by
          rw [hO, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hmul, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact `L2Operator` norm of `vertexProj S`: `1` when `S.Nonempty` and `0` when `S = ∅`. -/
theorem l2_opNorm_vertexProj (S : Finset ι) :
    ‖vertexProj S‖ = if S.Nonempty then 1 else 0 := by
  rw [vertexProj_def, Matrix.l2_opNorm_diagonal]
  split_ifs with hS
  · refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; split_ifs <;> simp
    · obtain ⟨i₀, hi₀⟩ := hS
      exact le_trans (by simp [hi₀])
        (norm_le_pi_norm (fun i : ι ↦ if i ∈ S then (1 : ℂ) else 0) i₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hzero : (fun i : ι ↦ if i ∈ (∅ : Finset ι) then (1 : ℂ) else 0) = 0 := by
      ext i; simp
    rw [hzero, norm_zero]

/-- Exact `L2Operator` norm of `spectralProj O F`: `1` when `F.Nonempty` and `0` when `F = ∅`. -/
theorem l2_opNorm_spectralProj (O : unitaryGroup ι ℂ) (F : Finset ι) :
    ‖spectralProj O F‖ = if F.Nonempty then 1 else 0 := by
  have hconj : ((star O : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * spectralDiag F *
      ((star O : unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ = spectralProj O F := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rfl
  rw [← hconj, Matrix.l2_opNorm_unitary_conj (star O) (spectralDiag F)]
  exact l2_opNorm_vertexProj F

/-- For any orthogonal projector `P` (`Pᴴ = P` and `P * P = P`), `⟪P x, x⟫_ℂ = ‖P x‖ ^ 2`. -/
theorem inner_toEuclideanLin_self_eq_norm_sq {P : Matrix ι ι ℂ} (hH : P.IsHermitian)
    (hId : P * P = P) (x : EuclideanSpace ℂ ι) :
    ⟪P.toEuclideanLin x, x⟫_ℂ = ((‖P.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
  have hinner := P.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℂ) x
  have h1 : (1 : Matrix ι ι ℂ).toEuclideanLin (P.toEuclideanLin x) = P.toEuclideanLin x := by
    simp [Matrix.toEuclideanLin]
  have hP : Pᴴ * 1 * P = P := by rw [Matrix.mul_one, hH.eq, hId]
  rw [h1, hP] at hinner
  rw [← inner_conj_symm, ← hinner, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

/-- Real part form `re ⟪P x, x⟫_ℂ = ‖P x‖ ^ 2` for any orthogonal projector `P`. -/
theorem re_inner_toEuclideanLin_self_eq_norm_sq {P : Matrix ι ι ℂ} (hH : P.IsHermitian)
    (hId : P * P = P) (x : EuclideanSpace ℂ ι) :
    RCLike.re ⟪P.toEuclideanLin x, x⟫_ℂ = ‖P.toEuclideanLin x‖ ^ 2 := by
  rw [inner_toEuclideanLin_self_eq_norm_sq hH hId x]
  exact Complex.ofReal_re _

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul 2 2 2]
  rfl

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℂ n) :
    (1 : Matrix n n ℂ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin]

private lemma inner_toEuclideanLin_left_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin y⟫_ℂ = ⟪x, (Aᴴ * B).toEuclideanLin y⟫_ℂ := by
  calc
    ⟪A.toEuclideanLin x, B.toEuclideanLin y⟫_ℂ
        = ⟪(Matrix.toEuclideanCLM (𝕜 := ℂ) A) x, B.toEuclideanLin y⟫_ℂ := by
          rw [Matrix.toEuclideanCLM_apply]
    _ = ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint (B.toEuclideanLin y)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ x _).symm
    _ = ⟪x, Aᴴ.toEuclideanLin (B.toEuclideanLin y)⟫_ℂ := by
          rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
    _ = ⟪x, (Aᴴ * B).toEuclideanLin y⟫_ℂ := by rw [toEuclideanLin_mul_apply]

private lemma norm_sq_proj_add_compl {P Q : Matrix ι ι ℂ} (hH : P.IsHermitian)
    (hMul : P * Q = 0) (hSum : P + Q = 1) (x : EuclideanSpace ℂ ι) :
    ‖P.toEuclideanLin x‖ ^ 2 + ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪P.toEuclideanLin x, Q.toEuclideanLin x⟫_ℂ = 0 := by
    rw [inner_toEuclideanLin_left_eq, hH.eq, hMul, map_zero, LinearMap.zero_apply,
      inner_zero_right]
  have hsum : P.toEuclideanLin x + Q.toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, hSum, toEuclideanLin_one_apply]
  have hnorm : ‖P.toEuclideanLin x + Q.toEuclideanLin x‖ ^ 2 =
      ‖P.toEuclideanLin x‖ ^ 2 + ‖Q.toEuclideanLin x‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at hnorm
  exact hnorm.symm

/-- Pythagorean complement energy identity for `vertexProj`:
`‖(vertexProj S) x‖² + ‖(vertexProj Sᶜ) x‖² = ‖x‖²`. -/
theorem norm_sq_vertexProj_add_compl (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    ‖(vertexProj S).toEuclideanLin x‖ ^ 2 + ‖(vertexProj Sᶜ).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 :=
  norm_sq_proj_add_compl (isHermitian_vertexProj S) (vertexProj_mul_compl S)
    (vertexProj_add_compl S) x

/-- Pythagorean complement energy identity for `spectralProj`:
`‖(spectralProj O F) x‖² + ‖(spectralProj O Fᶜ) x‖² = ‖x‖²`. -/
theorem norm_sq_spectralProj_add_compl (O : unitaryGroup ι ℂ) (F : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    ‖(spectralProj O F).toEuclideanLin x‖ ^ 2 + ‖(spectralProj O Fᶜ).toEuclideanLin x‖ ^ 2 =
      ‖x‖ ^ 2 :=
  norm_sq_proj_add_compl (isHermitian_spectralProj O F) (spectralProj_mul_compl O F)
    (spectralProj_add_compl O F) x

end Projectors

/-! ### 4. Rectangular Sampling and Interpolation Operators -/

section SamplingBasic

variable {ι κ : Type*} [DecidableEq ι]

/-- Rectangular sampling matrix `D ∈ ℂ^{|S| × N}` selecting vertices `s : κ → ι`:
`D i j = 1` if `j = s i`, and `0` otherwise. -/
def samplingMatrix (s : κ → ι) : Matrix κ ι ℂ :=
  Matrix.of fun i j ↦ if j = s i then (1 : ℂ) else 0

/-- Definitional formula for `samplingMatrix`. -/
theorem samplingMatrix_def (s : κ → ι) :
    samplingMatrix s = Matrix.of fun i j ↦ if j = s i then (1 : ℂ) else 0 := by rfl

@[simp]
theorem samplingMatrix_apply (s : κ → ι) (i : κ) (j : ι) :
    samplingMatrix s i j = if j = s i then (1 : ℂ) else 0 := by rfl

/-- Applying `samplingMatrix s` to a graph signal `x` extracts the sampled vector `i ↦ x (s i)`. -/
@[simp]
theorem samplingMatrix_mulVec [Fintype ι] (s : κ → ι) (x : ι → ℂ) (i : κ) :
    (samplingMatrix s *ᵥ x) i = x (s i) := by
  simp [Matrix.mulVec, dotProduct]

/-- For an injective sampling sequence `s : κ → ι`, `Dᴴ * D` equals the square vertex-limiting
projector `vertexProj (Finset.univ.image s)`. -/
theorem samplingMatrix_conjTranspose_mul_self [Fintype κ] {s : κ → ι}
    (hs : Function.Injective s) :
    (samplingMatrix s)ᴴ * samplingMatrix s = vertexProj (Finset.univ.image s) := by
  ext i j
  rw [Matrix.mul_apply, vertexProj_apply_eq]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ Finset.univ.image s
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
      have hsum : (∑ x : κ, (if i = s x then (1 : ℂ) else 0) *
          if i = s x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro b _ hbk
          have hne : i ≠ s b := by rw [← hk]; exact fun h ↦ hbk (hs h).symm
          simp [hne]
        · intro hkmem; exact (hkmem (Finset.mem_univ k)).elim
      simpa [hi, samplingMatrix_apply] using hsum
    · have hsum : (∑ x : κ, (if i = s x then (1 : ℂ) else 0) *
          if i = s x then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i ≠ s k := fun h ↦ hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)
        simp [hne]
      simpa [hi, samplingMatrix_apply] using hsum
  · have hsum : (∑ x : κ, (if i = s x then (1 : ℂ) else 0) *
        if j = s x then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : i = s k
      · have h2 : j ≠ s k := fun h ↦ hij (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
    simpa [hij, samplingMatrix_apply] using hsum

/-- For an injective sampling sequence `s : κ → ι`, `D * Dᴴ = 1` on `ℂ^κ`. -/
theorem samplingMatrix_mul_conjTranspose [Fintype ι] [DecidableEq κ] {s : κ → ι}
    (hs : Function.Injective s) :
    samplingMatrix s * (samplingMatrix s)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [samplingMatrix_apply]
  · have hsum : (∑ x : ι, (if x = s i then (1 : ℂ) else 0) *
        if x = s j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : x = s i
      · have h2 : s i ≠ s j := fun h ↦ hij (hs h)
        simp [h1, h2]
      · simp [h1]
    simpa [hij, samplingMatrix_apply] using hsum

end SamplingBasic

section SamplingSignals

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Sampled signal `x_S = D x` produced by a sampling operator `D : Matrix κ ι ℂ`. -/
def sampledSignal (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ κ :=
  D.toEuclideanLin x

/-- Definitional formula for `sampledSignal`. -/
theorem sampledSignal_def (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    sampledSignal D x = D.toEuclideanLin x := by rfl

variable [Fintype κ] [DecidableEq κ]

/-- Interpolated / recovered signal `x_R = R x_S = R D x`. -/
def interpRecovery (R : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  R.toEuclideanLin (sampledSignal D x)

/-- Definitional formula for `interpRecovery`. -/
theorem interpRecovery_def (R : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    interpRecovery R D x = R.toEuclideanLin (sampledSignal D x) := by rfl

/-- `interpRecovery R D x` equals `(R * D).toEuclideanLin x`. -/
@[simp]
theorem interpRecovery_eq_mul (R : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    interpRecovery R D x = (R * D).toEuclideanLin x := by
  rw [interpRecovery_def, sampledSignal_def, toEuclideanLin_mul_apply]

end SamplingSignals

end Papers.arxiv_2403_19660
