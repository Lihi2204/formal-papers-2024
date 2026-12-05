module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl F. Warnick, Frederic Broyde, Lukas
   Jelinek, Miloslav Capek, Evelyne Clavelier, "Generalized Friis Transmission Formula Using
   Active Antenna Available Power and Unnamed Power Gain", arXiv:2401.13775 (v1),
   https://arxiv.org/abs/2401.13775, DOI: https://doi.org/10.1109/TAP.2024.3427400. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.13775/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrix Hermitian Parts, Weighted Cauchy–Schwarz, and Rayleigh Extrema

Linear-algebraic foundations for multiport antenna network power gains:

1. **Hermitian and real-part matrices (`hermitianPart`, `realPart`, `ofRealPart`)**: equivalence
   `H(Z) = Re{Z}` for complex symmetric impedance matrices (`Zᵀ = Z`), quadratic-form real-part
   identities, and positive-definiteness bridges between `ℝ` and `ℂ`.
2. **Weighted quadratic forms & rank-1 Rayleigh maximization (`weightedQuadForm`,
   `rankOneWeightedMatrix`)**: weighted Cauchy–Schwarz inequality for Hermitian positive-definite
   matrices `B`, exact attainment at `B⁻¹ *ᵥ u`, and trace/eigenvalue formulas for the rank-1
   operator `(u uᴴ) B⁻¹`.
3. **Euclidean Rayleigh-quotient extrema (`normSqVec`, `rayleighSup`, `rayleighInf`)**: boundedness,
   nonemptiness, transpose invariance `rayleighSup Kᵀ = rayleighSup K` for all rectangular complex
   matrices `K`, `rayleighInf Kᵀ = rayleighInf K` for square complex matrices, and vanishing of
   `rayleighInf K` when `K` has more columns than rows.

## Main declarations

- `Papers.«arxiv-2401.13775».hermitianPart`, `Papers.«arxiv-2401.13775».realPart`,
  `Papers.«arxiv-2401.13775».ofRealPart`
- `Papers.«arxiv-2401.13775».hermitianPart_eq_ofRealPart_of_isSymm`
- `Papers.«arxiv-2401.13775».weightedQuadForm`, `Papers.«arxiv-2401.13775».weighted_cauchy_schwarz`
- `Papers.«arxiv-2401.13775».rankOneWeightedMatrix`,
  `Papers.«arxiv-2401.13775».trace_rankOneWeightedMatrix`,
  `Papers.«arxiv-2401.13775».eigenvalue_eq_zero_or_weightedQuadForm_of_rankOneWeightedMatrix`
- `Papers.«arxiv-2401.13775».normSqVec`, `Papers.«arxiv-2401.13775».rayleighSup`,
  `Papers.«arxiv-2401.13775».rayleighInf`
- `Papers.«arxiv-2401.13775».rayleighSup_transpose`,
  `Papers.«arxiv-2401.13775».rayleighInf_transpose_of_card_eq`,
  `Papers.«arxiv-2401.13775».rayleighInf_eq_zero_of_card_lt`
-/

public section

namespace Papers.arxiv_2401_13775

open scoped Matrix ComplexOrder

private lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]

section MatrixParts

variable {m n : Type*}

/-- The Hermitian part `H(M) = (M + Mᴴ) / 2` of a complex square matrix `M`. -/
noncomputable def hermitianPart (M : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ)⁻¹ • (M + Mᴴ)

/-- Unfolding lemma for `hermitianPart`. -/
theorem hermitianPart_def (M : Matrix n n ℂ) :
    hermitianPart M = (2 : ℂ)⁻¹ • (M + Mᴴ) := by rfl

@[simp]
theorem hermitianPart_apply (M : Matrix n n ℂ) (i j : n) :
    hermitianPart M i j = (2 : ℂ)⁻¹ * (M i j + star (M j i)) := by rfl

/-- The entrywise real part `Re{M}` of a complex matrix `M`. -/
def realPart (M : Matrix m n ℂ) : Matrix m n ℝ :=
  M.map Complex.re

/-- Unfolding lemma for `realPart`. -/
theorem realPart_def (M : Matrix m n ℂ) :
    realPart M = M.map Complex.re := by rfl

/-- The entrywise real part of a complex matrix embedded back into `ℂ`. -/
noncomputable def ofRealPart (M : Matrix m n ℂ) : Matrix m n ℂ :=
  (realPart M).map Complex.ofReal

/-- Unfolding lemma for `ofRealPart`. -/
theorem ofRealPart_def (M : Matrix m n ℂ) :
    ofRealPart M = (realPart M).map Complex.ofReal := by rfl

@[simp]
theorem realPart_apply (M : Matrix m n ℂ) (i : m) (j : n) :
    realPart M i j = (M i j).re := by rfl

@[simp]
theorem ofRealPart_apply (M : Matrix m n ℂ) (i : m) (j : n) :
    ofRealPart M i j = ((M i j).re : ℂ) := by rfl

/-- `hermitianPart M` is always Hermitian. -/
theorem isHermitian_hermitianPart (M : Matrix n n ℂ) :
    (hermitianPart M).IsHermitian := by
  rw [hermitianPart_def]
  have hsum : (M + Mᴴ).IsHermitian := Matrix.isHermitian_add_transpose_self M
  have hhalf : IsSelfAdjoint ((2 : ℂ)⁻¹) := by
    rw [isSelfAdjoint_iff, star_inv₀]
    norm_num
  exact hsum.smul hhalf

/-- If `M` is complex symmetric (`Mᵀ = M`), then `realPart M` is real symmetric. -/
theorem isSymm_realPart_of_isSymm {M : Matrix n n ℂ} (hM : M.IsSymm) :
    (realPart M).IsSymm := by
  ext i j
  simp only [realPart_apply, Matrix.transpose_apply]
  exact congrArg Complex.re (congrFun (congrFun hM i) j)

/-- If `M` is complex symmetric (`Mᵀ = M`), then `ofRealPart M` is Hermitian. -/
theorem isHermitian_ofRealPart_of_isSymm {M : Matrix n n ℂ} (hM : M.IsSymm) :
    (ofRealPart M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ofRealPart_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg (fun z : ℂ ↦ (z.re : ℂ)) (congrFun (congrFun hM i) j)

/-- For a reciprocal (complex symmetric) matrix `M`, `H(M) = Re{M}`. -/
theorem hermitianPart_eq_ofRealPart_of_isSymm {M : Matrix n n ℂ} (hM : M.IsSymm) :
    hermitianPart M = ofRealPart M := by
  ext i j
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  simp only [hermitianPart_def, ofRealPart_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, Complex.star_def, hij, smul_eq_mul]
  rw [Complex.add_conj]
  push_cast
  ring

/-- If `M` is already Hermitian, then `hermitianPart M = M`. -/
theorem hermitianPart_eq_self_of_isHermitian {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    hermitianPart M = M := by
  rw [hermitianPart_def, hM.eq, ← two_smul ℂ M, smul_smul]
  norm_num

/-- Lifting a real matrix to `ℂ` preserves `PosDef` iff the real matrix is `PosDef`. -/
theorem posDef_map_ofReal_iff [Finite n] {R : Matrix n n ℝ} :
    (R.map Complex.ofReal).PosDef ↔ R.PosDef := by
  have _ : Fintype n := Fintype.ofFinite n
  constructor
  · intro hR
    have hSymm : R.IsSymm := by
      ext i j
      have h := hR.1.apply i j
      simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj] at h
      exact h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
    have hxc : (fun i ↦ (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
    have hpos := hR.re_dotProduct_pos hxc
    have hre : ((star fun i ↦ (x i : ℂ)) ⬝ᵥ (R.map Complex.ofReal *ᵥ fun i ↦ (x i : ℂ))).re =
        star x ⬝ᵥ (R *ᵥ x) := by
      simp [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.map_apply]
    simpa [hre] using hpos
  · intro hR
    have hHerm : (R.map Complex.ofReal).IsHermitian := by
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj]
      exact congrFun (congrFun hR.1.isSymm i) j
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hdecomp : (star x ⬝ᵥ (R.map Complex.ofReal *ᵥ x)).re =
        star (fun i ↦ (x i).re) ⬝ᵥ (R *ᵥ fun i ↦ (x i).re) +
          star (fun i ↦ (x i).im) ⬝ᵥ (R *ᵥ fun i ↦ (x i).im) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hnonneg_re : 0 ≤ star (fun i ↦ (x i).re) ⬝ᵥ (R *ᵥ fun i ↦ (x i).re) :=
      hR.posSemidef.dotProduct_mulVec_nonneg _
    have hnonneg_im : 0 ≤ star (fun i ↦ (x i).im) ⬝ᵥ (R *ᵥ fun i ↦ (x i).im) :=
      hR.posSemidef.dotProduct_mulVec_nonneg _
    rw [Complex.pos_iff]
    refine ⟨?_, ?_⟩
    · rw [hdecomp]
      by_cases hre0 : (fun i ↦ (x i).re) = 0
      · have him0 : (fun i ↦ (x i).im) ≠ 0 := by
          intro him0
          apply hx
          ext i
          exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
        have hpos_im : 0 < star (fun i ↦ (x i).im) ⬝ᵥ (R *ᵥ fun i ↦ (x i).im) :=
          hR.re_dotProduct_pos him0
        linarith
      · have hpos_re : 0 < star (fun i ↦ (x i).re) ⬝ᵥ (R *ᵥ fun i ↦ (x i).re) :=
          hR.re_dotProduct_pos hre0
        linarith
    · have hself : star (star x ⬝ᵥ (R.map Complex.ofReal *ᵥ x)) =
          star x ⬝ᵥ (R.map Complex.ofReal *ᵥ x) := by
        simpa [star_star] using hHerm.star_dotProduct_mulVec_comm x x
      have him := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith

/-- For a complex symmetric matrix `M`, `hermitianPart M` is positive definite iff `realPart M` is
positive definite. -/
theorem posDef_hermitianPart_iff_realPart_of_isSymm [Finite n] {M : Matrix n n ℂ} (hM : M.IsSymm) :
    (hermitianPart M).PosDef ↔ (realPart M).PosDef := by
  rw [hermitianPart_eq_ofRealPart_of_isSymm hM, ofRealPart_def, posDef_map_ofReal_iff]

/-- The real part of the quadratic form `xᴴ M x` equals `xᴴ H(M) x`. -/
theorem re_star_dotProduct_mulVec_hermitianPart [Fintype n] (M : Matrix n n ℂ) (x : n → ℂ) :
    (star x ⬝ᵥ (hermitianPart M *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ x)).re := by
  have hconj : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (Mᴴ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsplit : star x ⬝ᵥ (hermitianPart M *ᵥ x) =
      (2 : ℂ)⁻¹ * (star x ⬝ᵥ (M *ᵥ x) + star (star x ⬝ᵥ (M *ᵥ x))) := by
    rw [hermitianPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, hconj]
  rw [hsplit, Complex.star_def, Complex.add_conj]
  have htwo : (2 : ℂ)⁻¹ * ((2 * (star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) =
      ((star x ⬝ᵥ (M *ᵥ x)).re : ℂ) := by
    push_cast
    ring
  rw [htwo, Complex.ofReal_re]

private theorem star_dotProduct_mulVec_im_eq_zero_of_isHermitian [Fintype n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hself : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    simpa [star_star] using hH.star_dotProduct_mulVec_comm x x
  have him := congrArg Complex.im hself
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem star_dotProduct_mulVec_eq_ofReal_re_of_isHermitian [Fintype n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x : n → ℂ) :
    star x ⬝ᵥ (H *ᵥ x) = ((star x ⬝ᵥ (H *ᵥ x)).re : ℂ) :=
  Complex.ext rfl (star_dotProduct_mulVec_im_eq_zero_of_isHermitian hH x)

end MatrixParts

section WeightedQuadForm

variable {n : Type*} [Fintype n]

/-- The real quadratic form `xᴴ B x` associated with a complex matrix `B`. -/
def weightedQuadForm (B : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (B *ᵥ x)).re

/-- Unfolding lemma for `weightedQuadForm`. -/
theorem weightedQuadForm_def (B : Matrix n n ℂ) (x : n → ℂ) :
    weightedQuadForm B x = (star x ⬝ᵥ (B *ᵥ x)).re := by rfl

@[simp]
theorem weightedQuadForm_zero (B : Matrix n n ℂ) :
    weightedQuadForm B 0 = 0 := by
  simp [weightedQuadForm_def]

@[simp]
theorem weightedQuadForm_smul (B : Matrix n n ℂ) (c : ℂ) (x : n → ℂ) :
    weightedQuadForm B (c • x) = Complex.normSq c * weightedQuadForm B x := by
  have hquad : star (c • x) ⬝ᵥ (B *ᵥ (c • x)) =
      (Complex.normSq c : ℂ) * (star x ⬝ᵥ (B *ᵥ x)) := by
    simp only [Pi.star_def, star_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have h1 : c * (star c * ((fun i ↦ star (x i)) ⬝ᵥ (B *ᵥ x))) =
        (star c * c) * ((fun i ↦ star (x i)) ⬝ᵥ (B *ᵥ x)) := by ring
    rw [h1, star_mul_self_eq_normSq]
  rw [weightedQuadForm_def, weightedQuadForm_def, hquad, Complex.re_ofReal_mul]

/-- If `B` is positive definite, `weightedQuadForm B x > 0` for all `x ≠ 0`. -/
theorem weightedQuadForm_pos {B : Matrix n n ℂ} (hB : B.PosDef) {x : n → ℂ} (hx : x ≠ 0) :
    0 < weightedQuadForm B x :=
  hB.re_dotProduct_pos hx

/-- If `B` is positive definite, `0 ≤ weightedQuadForm B x` for all `x`. -/
theorem weightedQuadForm_nonneg {B : Matrix n n ℂ} (hB : B.PosDef) (x : n → ℂ) :
    0 ≤ weightedQuadForm B x :=
  hB.posSemidef.re_dotProduct_nonneg x

end WeightedQuadForm

section WeightedCauchySchwarz

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma star_inv_mulVec_dotProduct_self {B : Matrix n n ℂ} (hB : B.PosDef) (u : n → ℂ) :
    star (B⁻¹ *ᵥ u) ⬝ᵥ u = ((weightedQuadForm B⁻¹ u : ℝ) : ℂ) := by
  have hHermInv : B⁻¹.IsHermitian := hB.inv.isHermitian
  have hcomm := hHermInv.star_dotProduct_mulVec_comm u u
  have h1 : star (B⁻¹ *ᵥ u) ⬝ᵥ u = star (star u ⬝ᵥ (B⁻¹ *ᵥ u)) := by
    simp [dotProduct, mul_comm]
  rw [h1, hcomm, weightedQuadForm_def]
  exact star_dotProduct_mulVec_eq_ofReal_re_of_isHermitian hHermInv u

/-- Weighted Cauchy–Schwarz inequality for a Hermitian positive-definite matrix `B`:
`|wᴴ u|² ≤ (wᴴ B w) (uᴴ B⁻¹ u)`. -/
theorem weighted_cauchy_schwarz {B : Matrix n n ℂ} (hB : B.PosDef) (w u : n → ℂ) :
    Complex.normSq (star w ⬝ᵥ u) ≤ weightedQuadForm B w * weightedQuadForm B⁻¹ u := by
  let y : n → ℂ := B⁻¹ *ᵥ u
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBy : B *ᵥ y = u := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mulVec]
  have hy_quad : weightedQuadForm B y = weightedQuadForm B⁻¹ u := by
    rw [weightedQuadForm_def, weightedQuadForm_def, hBy]
    have h1 : star y ⬝ᵥ u = star (star u ⬝ᵥ (B⁻¹ *ᵥ u)) := by
      simp [y, dotProduct, mul_comm]
    rw [h1, Complex.star_def, Complex.conj_re]
  have hnonneg : ∀ t : ℝ, 0 ≤ weightedQuadForm B (w - (t • (star u ⬝ᵥ w)) • y) :=
    fun t ↦ weightedQuadForm_nonneg hB _
  have hexpand : ∀ t : ℝ,
      weightedQuadForm B (w - (t • (star u ⬝ᵥ w)) • y) =
        weightedQuadForm B w - 2 * t * Complex.normSq (star w ⬝ᵥ u) +
          t ^ 2 * Complex.normSq (star w ⬝ᵥ u) * weightedQuadForm B y := by
    intro t
    set α : ℂ := t • (star u ⬝ᵥ w)
    have hstar_wu : star (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
      simp [dotProduct, mul_comm]
    have hquad_sub : star (w - α • y) ⬝ᵥ (B *ᵥ (w - α • y)) =
        star w ⬝ᵥ (B *ᵥ w) - star α * (star y ⬝ᵥ (B *ᵥ w)) -
          α * (star w ⬝ᵥ (B *ᵥ y)) + (star α * α) * (star y ⬝ᵥ (B *ᵥ y)) := by
      simp only [Pi.star_def, star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hcross1 : star y ⬝ᵥ (B *ᵥ w) = star (star w ⬝ᵥ u) := by
      rw [← hBy]
      simpa [star_star] using congrArg star (hB.isHermitian.star_dotProduct_mulVec_comm y w)
    have hcross2 : star w ⬝ᵥ (B *ᵥ y) = star w ⬝ᵥ u := by rw [hBy]
    have hα_mul : star α * star (star w ⬝ᵥ u) = ((t * Complex.normSq (star w ⬝ᵥ u) : ℝ) : ℂ) := by
      simp only [α, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal, hstar_wu]
      have h1 : star w ⬝ᵥ u * ↑t * starRingEnd ℂ (star w ⬝ᵥ u) =
          (t : ℂ) * (star (star w ⬝ᵥ u) * (star w ⬝ᵥ u)) := by
        rw [Complex.star_def]; ring
      rw [h1, star_mul_self_eq_normSq, Complex.ofReal_mul]
    have hα_mul2 : α * (star w ⬝ᵥ u) = ((t * Complex.normSq (star w ⬝ᵥ u) : ℝ) : ℂ) := by
      simp only [α, Complex.real_smul]
      have hstar_wu' : star u ⬝ᵥ w = star (star w ⬝ᵥ u) := by rw [← hstar_wu, star_star]
      have h1 : (t : ℂ) * (star u ⬝ᵥ w) * (star w ⬝ᵥ u) =
          (t : ℂ) * (star (star w ⬝ᵥ u) * (star w ⬝ᵥ u)) := by
        rw [hstar_wu']; ring
      rw [h1, star_mul_self_eq_normSq, Complex.ofReal_mul]
    have hα_norm : star α * α = ((t ^ 2 * Complex.normSq (star w ⬝ᵥ u) : ℝ) : ℂ) := by
      simp only [α, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
      have h1 : starRingEnd ℂ (star u ⬝ᵥ w) * (t : ℂ) * ((t : ℂ) * (star u ⬝ᵥ w)) =
          ((t : ℂ) * (t : ℂ)) * (star (star u ⬝ᵥ w) * (star u ⬝ᵥ w)) := by
        rw [Complex.star_def]; ring
      rw [h1, star_mul_self_eq_normSq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← hstar_wu, Complex.star_def, Complex.normSq_conj, sq]
    rw [weightedQuadForm_def, weightedQuadForm_def, weightedQuadForm_def, hquad_sub,
      hcross1, hcross2, hα_mul, hα_mul2, hα_norm]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    ring
  rw [← hy_quad]
  by_cases hA : Complex.normSq (star w ⬝ᵥ u) = 0
  · rw [hA]
    exact mul_nonneg (weightedQuadForm_nonneg hB w) (weightedQuadForm_nonneg hB y)
  · by_cases hY : weightedQuadForm B y = 0
    · have h1 := hnonneg ((weightedQuadForm B w + 1) / (2 * Complex.normSq (star w ⬝ᵥ u)))
      rw [hexpand, hY, mul_zero, add_zero] at h1
      have h2 : 2 * ((weightedQuadForm B w + 1) / (2 * Complex.normSq (star w ⬝ᵥ u))) *
          Complex.normSq (star w ⬝ᵥ u) = weightedQuadForm B w + 1 := by
        field_simp [hA]
      linarith
    · have hYpos : 0 < weightedQuadForm B y :=
        lt_of_le_of_ne (weightedQuadForm_nonneg hB y) (Ne.symm hY)
      have h1 := hnonneg (1 / weightedQuadForm B y)
      rw [hexpand] at h1
      have h2 : 2 * (1 / weightedQuadForm B y) * Complex.normSq (star w ⬝ᵥ u) -
          (1 / weightedQuadForm B y) ^ 2 * Complex.normSq (star w ⬝ᵥ u) *
            weightedQuadForm B y =
          Complex.normSq (star w ⬝ᵥ u) / weightedQuadForm B y := by
        field_simp [hY]
        ring
      have h3 : 0 ≤ weightedQuadForm B w -
          Complex.normSq (star w ⬝ᵥ u) / weightedQuadForm B y := by linarith
      exact (div_le_iff₀ hYpos).mp (sub_nonneg.mp h3)

/-- Equality holds in `weighted_cauchy_schwarz` at `w = B⁻¹ *ᵥ u`. -/
theorem weighted_cauchy_schwarz_eq_at_inv {B : Matrix n n ℂ} (hB : B.PosDef) (u : n → ℂ) :
    Complex.normSq (star (B⁻¹ *ᵥ u) ⬝ᵥ u) =
      weightedQuadForm B (B⁻¹ *ᵥ u) * weightedQuadForm B⁻¹ u := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBmul : B *ᵥ (B⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mulVec]
  have hright1 : weightedQuadForm B (B⁻¹ *ᵥ u) = weightedQuadForm B⁻¹ u := by
    rw [weightedQuadForm_def, weightedQuadForm_def, hBmul]
    have h1 : star (B⁻¹ *ᵥ u) ⬝ᵥ u = star (star u ⬝ᵥ (B⁻¹ *ᵥ u)) := by
      simp [dotProduct, mul_comm]
    rw [h1, Complex.star_def, Complex.conj_re]
  rw [star_inv_mulVec_dotProduct_self hB u, Complex.normSq_ofReal, hright1]

/-- The rank-1 matrix `R = u (B⁻¹ u)ᴴ = (u uᴴ) B⁻¹` appearing in the eigenvalue proof of
receive-beamformer maximization. -/
noncomputable def rankOneWeightedMatrix (B : Matrix n n ℂ) (u : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec u (star (B⁻¹ *ᵥ u))

/-- Unfolding lemma for `rankOneWeightedMatrix`. -/
theorem rankOneWeightedMatrix_def (B : Matrix n n ℂ) (u : n → ℂ) :
    rankOneWeightedMatrix B u = Matrix.vecMulVec u (star (B⁻¹ *ᵥ u)) := by rfl

@[simp]
theorem rankOneWeightedMatrix_apply (B : Matrix n n ℂ) (u : n → ℂ) (i j : n) :
    rankOneWeightedMatrix B u i j = u i * star ((B⁻¹ *ᵥ u) j) := by rfl

/-- Action of `rankOneWeightedMatrix B u` on a vector `x`. -/
theorem rankOneWeightedMatrix_mulVec (B : Matrix n n ℂ) (u x : n → ℂ) :
    rankOneWeightedMatrix B u *ᵥ x = (star (B⁻¹ *ᵥ u) ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneWeightedMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `u` is an eigenvector of `rankOneWeightedMatrix B u` with eigenvalue `uᴴ B⁻¹ u`. -/
theorem rankOneWeightedMatrix_mulVec_self {B : Matrix n n ℂ} (hB : B.PosDef) (u : n → ℂ) :
    rankOneWeightedMatrix B u *ᵥ u = ((weightedQuadForm B⁻¹ u : ℝ) : ℂ) • u := by
  rw [rankOneWeightedMatrix_mulVec, star_inv_mulVec_dotProduct_self hB u]

/-- The trace of `rankOneWeightedMatrix B u` is `uᴴ B⁻¹ u`. -/
theorem trace_rankOneWeightedMatrix {B : Matrix n n ℂ} (hB : B.PosDef) (u : n → ℂ) :
    Matrix.trace (rankOneWeightedMatrix B u) = (weightedQuadForm B⁻¹ u : ℂ) := by
  have htr : Matrix.trace (rankOneWeightedMatrix B u) = star (B⁻¹ *ᵥ u) ⬝ᵥ u := by
    simp only [Matrix.trace, Matrix.diag, rankOneWeightedMatrix_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [htr, star_inv_mulVec_dotProduct_self hB u]

/-- Every eigenvalue of `rankOneWeightedMatrix B u` is either `0` or `uᴴ B⁻¹ u`. -/
theorem eigenvalue_eq_zero_or_weightedQuadForm_of_rankOneWeightedMatrix {B : Matrix n n ℂ}
    (hB : B.PosDef) (u : n → ℂ) {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (heig : rankOneWeightedMatrix B u *ᵥ v = μ • v) :
    μ = 0 ∨ μ = (weightedQuadForm B⁻¹ u : ℂ) := by
  rw [rankOneWeightedMatrix_mulVec] at heig
  by_cases hdot : star (B⁻¹ *ᵥ u) ⬝ᵥ v = 0
  · rw [hdot, zero_smul] at heig
    left
    by_contra hμ
    apply hv
    ext i
    have hi := congrFun heig i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hμ
  · right
    have h1 := congrArg (fun x ↦ star (B⁻¹ *ᵥ u) ⬝ᵥ x) heig
    simp only [dotProduct_smul, smul_eq_mul] at h1
    rw [star_inv_mulVec_dotProduct_self hB u, mul_comm μ] at h1
    exact mul_left_cancel₀ hdot h1.symm

/-- Maximum generalized Rayleigh quotient `sup_{w ≠ 0} |wᴴ u|² / (wᴴ B w) = uᴴ B⁻¹ u`,
achieved at `w = B⁻¹ *ᵥ u` when `u ≠ 0` (and at any `w ≠ 0` when `u = 0`). -/
theorem isGreatest_weightedQuadForm_rankOne [Nonempty n] {B : Matrix n n ℂ} (hB : B.PosDef)
    (u : n → ℂ) :
    IsGreatest
      { r : ℝ | ∃ w : n → ℂ, w ≠ 0 ∧
        r = Complex.normSq (star w ⬝ᵥ u) / weightedQuadForm B w }
      (weightedQuadForm B⁻¹ u) := by
  refine ⟨?_, ?_⟩
  · by_cases hu : u = 0
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      have hw : (Pi.single i₀ (1 : ℂ) : n → ℂ) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 i₀
        simp at this
      exact ⟨Pi.single i₀ 1, hw, by simp [hu]⟩
    · have hw : B⁻¹ *ᵥ u ≠ 0 := fun h0 ↦ hu <| by
        have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
        calc u = (B * B⁻¹) *ᵥ u := by rw [Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mulVec]
          _ = B *ᵥ (B⁻¹ *ᵥ u) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hpos : 0 < weightedQuadForm B (B⁻¹ *ᵥ u) := weightedQuadForm_pos hB hw
      refine ⟨B⁻¹ *ᵥ u, hw, ?_⟩
      rw [weighted_cauchy_schwarz_eq_at_inv hB u, mul_div_cancel_left₀ _ hpos.ne']
  · rintro r ⟨w, hw, rfl⟩
    have hpos : 0 < weightedQuadForm B w := weightedQuadForm_pos hB hw
    exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using weighted_cauchy_schwarz hB w u)

end WeightedCauchySchwarz

section EuclideanRayleigh

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Euclidean norm `∑ i, ‖x i‖²` of a complex vector `x`. -/
def normSqVec (x : n → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

/-- Unfolding lemma for `normSqVec`. -/
theorem normSqVec_def (x : n → ℂ) :
    normSqVec x = ∑ i, Complex.normSq (x i) := by rfl

theorem normSqVec_nonneg (x : n → ℂ) : 0 ≤ normSqVec x :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (x i)

@[simp]
theorem normSqVec_zero : normSqVec (0 : n → ℂ) = 0 := by
  simp [normSqVec_def]

@[simp]
theorem normSqVec_star (x : n → ℂ) : normSqVec (star x) = normSqVec x := by
  simp [normSqVec_def, Complex.normSq_conj]

@[simp]
theorem normSqVec_smul (c : ℂ) (x : n → ℂ) :
    normSqVec (c • x) = Complex.normSq c * normSqVec x := by
  simp [normSqVec_def, Complex.normSq_mul, Finset.mul_sum]

theorem normSqVec_eq_zero_iff (x : n → ℂ) :
    normSqVec x = 0 ↔ x = 0 := by
  rw [normSqVec_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (x i))]
  simp [funext_iff]

theorem normSqVec_pos_iff (x : n → ℂ) :
    0 < normSqVec x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h ↦ (normSqVec_eq_zero_iff x).not.mp h.2,
    fun h ↦ ⟨normSqVec_nonneg x, (normSqVec_eq_zero_iff x).not.mpr h⟩⟩

/-- `star x ⬝ᵥ x` equals `(normSqVec x : ℂ)`. -/
theorem star_dotProduct_self_eq_normSqVec (x : n → ℂ) :
    star x ⬝ᵥ x = (normSqVec x : ℂ) := by
  simp only [normSqVec_def, dotProduct, Pi.star_apply, star_mul_self_eq_normSq, Complex.ofReal_sum]

/-- `normSqVec x` equals the real part of `star x ⬝ᵥ x`. -/
theorem normSqVec_eq_re_star_dotProduct (x : n → ℂ) :
    normSqVec x = (star x ⬝ᵥ x).re := by
  rw [star_dotProduct_self_eq_normSqVec, Complex.ofReal_re]

/-- Standard Euclidean Cauchy–Schwarz inequality `|y ⬝ᵥ z|² ≤ ‖y‖₂² ‖z‖₂²`. -/
theorem normSq_dotProduct_le_mul_normSqVec (y z : m → ℂ) :
    Complex.normSq (y ⬝ᵥ z) ≤ normSqVec y * normSqVec z := by
  classical
  have h1 : Complex.normSq (y ⬝ᵥ z) = Complex.normSq (star (star y) ⬝ᵥ z) := by
    rw [star_star]
  rw [h1, ← normSqVec_star y]
  have hcs := weighted_cauchy_schwarz (Matrix.PosDef.one (n := m) (R := ℂ)) (star y) z
  simpa [weightedQuadForm_def, inv_one, normSqVec_eq_re_star_dotProduct] using hcs

/-- Equality holds in `normSq_dotProduct_le_mul_normSqVec` when `y = star z`. -/
theorem normSq_star_dotProduct_self_eq (z : m → ℂ) :
    Complex.normSq (star z ⬝ᵥ z) = normSqVec (star z) * normSqVec z := by
  rw [star_dotProduct_self_eq_normSqVec, Complex.normSq_ofReal, normSqVec_star]

/-- Supremum of the squared Rayleigh quotient `‖K *ᵥ x‖₂² / ‖x‖₂²` over `x ≠ 0`. -/
noncomputable def rayleighSup (K : Matrix m n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x }

/-- Unfolding lemma for `rayleighSup`. -/
theorem rayleighSup_def (K : Matrix m n ℂ) :
    rayleighSup K =
      sSup { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x } := by rfl

/-- Infimum of the squared Rayleigh quotient `‖K *ᵥ x‖₂² / ‖x‖₂²` over `x ≠ 0`. -/
noncomputable def rayleighInf (K : Matrix m n ℂ) : ℝ :=
  sInf { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x }

/-- Unfolding lemma for `rayleighInf`. -/
theorem rayleighInf_def (K : Matrix m n ℂ) :
    rayleighInf K =
      sInf { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x } := by rfl

private lemma rayleigh_set_empty_of_not_nonempty (hn : ¬ Nonempty n) (K : Matrix m n ℂ) :
    { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x } = ∅ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx
  exact False.elim (hx (funext fun i ↦ False.elim (hn ⟨i⟩)))

/-- Entrywise Frobenius bound `‖K *ᵥ x‖₂² ≤ (∑ i j, ‖K i j‖²) * ‖x‖₂²`. -/
theorem normSqVec_mulVec_le_frobenius (K : Matrix m n ℂ) (x : n → ℂ) :
    normSqVec (K *ᵥ x) ≤ (∑ i, ∑ j, Complex.normSq (K i j)) * normSqVec x := by
  rw [normSqVec_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (K *ᵥ x) i = (fun j ↦ K i j) ⬝ᵥ x := rfl
  rw [hrow]
  exact normSq_dotProduct_le_mul_normSqVec (fun j ↦ K i j) x

/-- Every Rayleigh quotient is bounded above by the squared Frobenius norm. -/
theorem rayleigh_bddAbove (K : Matrix m n ℂ) :
    BddAbove { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x } := by
  refine ⟨∑ i, ∑ j, Complex.normSq (K i j), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact (div_le_iff₀ ((normSqVec_pos_iff x).mpr hx)).mpr (normSqVec_mulVec_le_frobenius K x)

/-- Every Rayleigh quotient is non-negative, hence bounded below by `0`. -/
theorem rayleigh_bddBelow (K : Matrix m n ℂ) :
    BddBelow { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x } := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, _, rfl⟩
  exact div_nonneg (normSqVec_nonneg _) (normSqVec_nonneg _)

/-- When `n` is nonempty, the set of Rayleigh quotients is nonempty. -/
theorem rayleigh_nonempty [Nonempty n] (K : Matrix m n ℂ) :
    { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = normSqVec (K *ᵥ x) / normSqVec x }.Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨normSqVec (K *ᵥ Pi.single i₀ 1) / normSqVec (Pi.single i₀ (1 : ℂ)),
    Pi.single i₀ 1, ?_, rfl⟩
  intro h0
  simpa using congrFun h0 i₀

/-- Upper bound `‖K *ᵥ x‖₂² / ‖x‖₂² ≤ rayleighSup K` for all `x ≠ 0`. -/
theorem rayleigh_le_rayleighSup (K : Matrix m n ℂ) {x : n → ℂ} (hx : x ≠ 0) :
    normSqVec (K *ᵥ x) / normSqVec x ≤ rayleighSup K :=
  le_csSup (rayleigh_bddAbove K) ⟨x, hx, rfl⟩

/-- Lower bound `rayleighInf K ≤ ‖K *ᵥ x‖₂² / ‖x‖₂²` for all `x ≠ 0`. -/
theorem rayleighInf_le_rayleigh (K : Matrix m n ℂ) {x : n → ℂ} (hx : x ≠ 0) :
    rayleighInf K ≤ normSqVec (K *ᵥ x) / normSqVec x :=
  csInf_le (rayleigh_bddBelow K) ⟨x, hx, rfl⟩

/-- `0 ≤ rayleighSup K`. -/
theorem rayleighSup_nonneg (K : Matrix m n ℂ) : 0 ≤ rayleighSup K := by
  by_cases hn : Nonempty n
  · obtain ⟨r, x, _, rfl⟩ := rayleigh_nonempty K
    exact le_trans (div_nonneg (normSqVec_nonneg _) (normSqVec_nonneg _))
      (le_csSup (rayleigh_bddAbove K) ⟨x, ‹_›, rfl⟩)
  · rw [rayleighSup_def, rayleigh_set_empty_of_not_nonempty hn K, Real.sSup_empty]

/-- `0 ≤ rayleighInf K`. -/
theorem rayleighInf_nonneg (K : Matrix m n ℂ) : 0 ≤ rayleighInf K := by
  by_cases hn : Nonempty n
  · exact le_csInf (rayleigh_nonempty K) (fun _ ⟨_, _, hr⟩ ↦
      hr ▸ div_nonneg (normSqVec_nonneg _) (normSqVec_nonneg _))
  · rw [rayleighInf_def, rayleigh_set_empty_of_not_nonempty hn K, Real.sInf_empty]

/-- When `n` is nonempty, `rayleighInf K ≤ rayleighSup K`. -/
theorem rayleighInf_le_rayleighSup [Nonempty n] (K : Matrix m n ℂ) :
    rayleighInf K ≤ rayleighSup K := by
  obtain ⟨r, hr⟩ := rayleigh_nonempty K
  exact le_trans (csInf_le (rayleigh_bddBelow K) hr) (le_csSup (rayleigh_bddAbove K) hr)

private theorem rayleighSup_le_rayleighSup_transpose (K : Matrix m n ℂ) :
    rayleighSup K ≤ rayleighSup Kᵀ := by
  by_cases hn : Nonempty n
  · refine csSup_le (rayleigh_nonempty K) ?_
    rintro r ⟨x, hx, rfl⟩
    have hxpos : 0 < normSqVec x := (normSqVec_pos_iff x).mpr hx
    by_cases hKx : K *ᵥ x = 0
    · simp [hKx, rayleighSup_nonneg]
    · set y : m → ℂ := star (K *ᵥ x)
      have hy : y ≠ 0 := fun hy0 ↦ hKx (by simpa [y] using congrArg star hy0)
      have hypos : 0 < normSqVec y := (normSqVec_pos_iff y).mpr hy
      have hid : y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (Kᵀ *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h1 : (normSqVec (K *ᵥ x)) ^ 2 = Complex.normSq (y ⬝ᵥ (K *ᵥ x)) := by
        have h2 := normSq_star_dotProduct_self_eq (K *ᵥ x)
        rw [normSqVec_star, ← sq] at h2
        exact h2.symm
      have h2 := normSq_dotProduct_le_mul_normSqVec x (Kᵀ *ᵥ y)
      have h3 : normSqVec (Kᵀ *ᵥ y) ≤ rayleighSup Kᵀ * normSqVec y :=
        (div_le_iff₀ hypos).mp (rayleigh_le_rayleighSup Kᵀ hy)
      have hKxpos : 0 < normSqVec (K *ᵥ x) := (normSqVec_pos_iff (K *ᵥ x)).mpr hKx
      have h4 : (normSqVec (K *ᵥ x)) ^ 2 ≤ normSqVec x * (rayleighSup Kᵀ * normSqVec (K *ᵥ x)) :=
        calc (normSqVec (K *ᵥ x)) ^ 2
            = Complex.normSq (y ⬝ᵥ (K *ᵥ x)) := h1
          _ = Complex.normSq (x ⬝ᵥ (Kᵀ *ᵥ y)) := by rw [hid]
          _ ≤ normSqVec x * normSqVec (Kᵀ *ᵥ y) := h2
          _ ≤ normSqVec x * (rayleighSup Kᵀ * normSqVec y) :=
              mul_le_mul_of_nonneg_left h3 (normSqVec_nonneg x)
          _ = normSqVec x * (rayleighSup Kᵀ * normSqVec (K *ᵥ x)) := by rw [normSqVec_star]
      have h5 : normSqVec (K *ᵥ x) ≤ normSqVec x * rayleighSup Kᵀ := by nlinarith
      exact (div_le_iff₀ hxpos).mpr (by linarith)
  · rw [rayleighSup_def, rayleigh_set_empty_of_not_nonempty hn K, Real.sSup_empty]
    exact rayleighSup_nonneg Kᵀ

/-- Transpose invariance of the squared Rayleigh supremum for arbitrary rectangular complex
matrices `K`: `sup_{y ≠ 0} ‖Kᵀ y‖₂² / ‖y‖₂² = sup_{x ≠ 0} ‖K x‖₂² / ‖x‖₂²`. -/
theorem rayleighSup_transpose (K : Matrix m n ℂ) :
    rayleighSup Kᵀ = rayleighSup K :=
  le_antisymm (by simpa using rayleighSup_le_rayleighSup_transpose Kᵀ)
    (rayleighSup_le_rayleighSup_transpose K)

private theorem rayleighInf_eq_zero_of_not_injective {K : Matrix m n ℂ}
    (hinj : ¬ Function.Injective K.mulVec) :
    rayleighInf K = 0 := by
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨x₁, x₂, heq, hne⟩ := hinj
  have hx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hKx : K *ᵥ (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
  exact le_antisymm (by simpa [hKx] using rayleighInf_le_rayleigh K hx) (rayleighInf_nonneg K)

/-- If `K` has strictly more columns than rows (`Fintype.card m < Fintype.card n`), then
`rayleighInf K = 0`. -/
theorem rayleighInf_eq_zero_of_card_lt {K : Matrix m n ℂ}
    (hcard : Fintype.card m < Fintype.card n) :
    rayleighInf K = 0 := by
  refine rayleighInf_eq_zero_of_not_injective fun hinj ↦ ?_
  have hle := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin K) hinj
  simp only [Module.finrank_pi] at hle
  omega

private theorem rayleighInf_eq_inv_rayleighSup_of_isUnit [DecidableEq n] {K : Matrix n n ℂ}
    (hK : IsUnit K) :
    rayleighInf K = (rayleighSup K⁻¹)⁻¹ := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  by_cases hn : Nonempty n
  · have hsup_pos : 0 < rayleighSup K⁻¹ := by
      classical
      obtain ⟨i₀⟩ := hn
      have hx : (Pi.single i₀ (1 : ℂ) : n → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 i₀
      have hKinv_x : K⁻¹ *ᵥ Pi.single i₀ (1 : ℂ) ≠ 0 := fun h0 ↦ hx <| by
        calc (Pi.single i₀ (1 : ℂ) : n → ℂ)
            = (K * K⁻¹) *ᵥ Pi.single i₀ (1 : ℂ) := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
          _ = K *ᵥ (K⁻¹ *ᵥ Pi.single i₀ (1 : ℂ)) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact lt_of_lt_of_le
        (div_pos ((normSqVec_pos_iff _).mpr hKinv_x) ((normSqVec_pos_iff _).mpr hx))
        (rayleigh_le_rayleighSup K⁻¹ hx)
    have hlower : (rayleighSup K⁻¹)⁻¹ ≤ rayleighInf K := by
      refine le_csInf (rayleigh_nonempty K) ?_
      rintro r ⟨x, hx, rfl⟩
      have hKx : K *ᵥ x ≠ 0 := fun h0x ↦ hx <| by
        calc x = (K⁻¹ * K) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
          _ = K⁻¹ *ᵥ (K *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0x, Matrix.mulVec_zero]
      have h1 := rayleigh_le_rayleighSup K⁻¹ hKx
      have hKinvKx : K⁻¹ *ᵥ (K *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [hKinvKx] at h1
      calc (rayleighSup K⁻¹)⁻¹
          ≤ (normSqVec x / normSqVec (K *ᵥ x))⁻¹ :=
            inv_anti₀ (div_pos ((normSqVec_pos_iff x).mpr hx) ((normSqVec_pos_iff _).mpr hKx)) h1
        _ = normSqVec (K *ᵥ x) / normSqVec x := by rw [inv_div]
    have hinf_pos : 0 < rayleighInf K := lt_of_lt_of_le (inv_pos.mpr hsup_pos) hlower
    refine le_antisymm ?_ hlower
    rw [le_inv_comm₀ hinf_pos hsup_pos]
    refine csSup_le (rayleigh_nonempty K⁻¹) ?_
    rintro r ⟨y, hy, rfl⟩
    have hKy : K⁻¹ *ᵥ y ≠ 0 := fun h0y ↦ hy <| by
      calc y = (K * K⁻¹) *ᵥ y := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        _ = K *ᵥ (K⁻¹ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0y, Matrix.mulVec_zero]
    have h1 := rayleighInf_le_rayleigh K hKy
    have hKKy : K *ᵥ (K⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hKKy] at h1
    calc normSqVec (K⁻¹ *ᵥ y) / normSqVec y
        = (normSqVec y / normSqVec (K⁻¹ *ᵥ y))⁻¹ := by rw [inv_div]
      _ ≤ (rayleighInf K)⁻¹ := inv_anti₀ hinf_pos h1
  · rw [rayleighInf_def, rayleigh_set_empty_of_not_nonempty hn K, Real.sInf_empty,
      rayleighSup_def, rayleigh_set_empty_of_not_nonempty hn K⁻¹, Real.sSup_empty, inv_zero]

private theorem isUnit_of_mulVec_injective [DecidableEq n] {A : Matrix n n ℂ}
    (hinj : Function.Injective A.mulVec) : IsUnit A := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Matrix.mulVecLin A) (LinearMap.ker_eq_bot.mpr hinj)
  let G : Matrix n n ℂ := LinearMap.toMatrix' g
  have hGA : G * A = 1 := by
    ext i j
    have h1 := LinearMap.congr_fun hg (Pi.single j 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hcol : Matrix.mulVecLin A (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
      ext r
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm]
    rw [hcol, map_sum] at h1
    simp only [map_smul] at h1
    simpa [G, LinearMap.toMatrix'_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm,
      Pi.single_apply, mul_comm] using congrFun h1 i
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Matrix.det_ne_zero_of_left_inverse hGA

/-- Transpose invariance of the squared Rayleigh infimum when the domain and codomain have the
same finite cardinality (`Fintype.card m = Fintype.card n`). -/
theorem rayleighInf_transpose_of_card_eq (hcard : Fintype.card m = Fintype.card n)
    (K : Matrix m n ℂ) :
    rayleighInf Kᵀ = rayleighInf K := by
  classical
  let e : m ≃ n := Fintype.equivOfCardEq hcard
  let Ksq : Matrix n n ℂ := K.submatrix e.symm id
  have hreidx_K : rayleighInf K = rayleighInf Ksq := by
    simp only [rayleighInf]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    have hnorm : normSqVec (K *ᵥ x) = normSqVec (Ksq *ᵥ x) := by
      simp only [normSqVec_def, Ksq, Matrix.mulVec, Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp e.symm fun i ↦ Complex.normSq ((fun j ↦ K i j) ⬝ᵥ x)).symm
    rw [hnorm]
  have hreidx_Kt : rayleighInf Kᵀ = rayleighInf Ksqᵀ := by
    simp only [rayleighInf]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y ∘ e.symm, fun h0 ↦ hy (funext fun i ↦ by simpa using congrFun h0 (e i)), ?_⟩
      have hny : normSqVec y = normSqVec (y ∘ e.symm) :=
        (Equiv.sum_comp e.symm fun i ↦ Complex.normSq (y i)).symm
      have hnKz : Kᵀ *ᵥ y = Ksqᵀ *ᵥ (y ∘ e.symm) := by
        ext j
        simp only [Matrix.mulVec, Matrix.transpose_apply, Ksq, Matrix.submatrix_apply, id_eq,
          Function.comp_apply, dotProduct]
        exact (Equiv.sum_comp e.symm fun i ↦ K i j * y i).symm
      rw [hny, hnKz]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ e, fun h0 ↦ hz (funext fun i ↦ by simpa using congrFun h0 (e.symm i)), ?_⟩
      have hnz : normSqVec z = normSqVec (z ∘ e) :=
        (Equiv.sum_comp e fun i ↦ Complex.normSq (z i)).symm
      have hnKz : Ksqᵀ *ᵥ z = Kᵀ *ᵥ (z ∘ e) := by
        ext j
        simp only [Matrix.mulVec, Matrix.transpose_apply, Ksq, Matrix.submatrix_apply, id_eq,
          Function.comp_apply, dotProduct]
        refine (Equiv.sum_comp e fun i ↦ K (e.symm i) j * z i).symm.trans ?_
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hnz, hnKz]
  rw [hreidx_K, hreidx_Kt]
  by_cases hunit : IsUnit Ksq
  · have hunit_t : IsUnit Ksqᵀ :=
      (Matrix.isUnit_iff_isUnit_det Ksqᵀ).mpr
        (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det Ksq).mp hunit)
    rw [rayleighInf_eq_inv_rayleighSup_of_isUnit hunit_t,
      rayleighInf_eq_inv_rayleighSup_of_isUnit hunit,
      ← Matrix.transpose_nonsing_inv, rayleighSup_transpose]
  · have hnotinj : ¬ Function.Injective Ksq.mulVec :=
      fun hinj ↦ hunit (isUnit_of_mulVec_injective hinj)
    have hnotinj_t : ¬ Function.Injective Ksqᵀ.mulVec := by
      intro hinj
      apply hunit
      have hunit_t : IsUnit Ksqᵀ := isUnit_of_mulVec_injective hinj
      exact (Matrix.isUnit_iff_isUnit_det Ksq).mpr
        (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det Ksqᵀ).mp hunit_t)
    rw [rayleighInf_eq_zero_of_not_injective hnotinj_t,
      rayleighInf_eq_zero_of_not_injective hnotinj]

end EuclideanRayleigh

end Papers.arxiv_2401_13775
