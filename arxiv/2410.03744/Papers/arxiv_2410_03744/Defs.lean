module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Norm

/-!
# Shared Definitions for Coval Description of Numerical Ranges

Core geometric and matrix definitions used across the formalization of Petr Blaschke's
*Coval description of the boundary of a numerical range and the secondary values of a matrix*
(`arXiv:2410.03744v3`).

## Main declarations

- `Papers.arxiv_2410_03744.ovalDist`: Euclidean distance $r(a) = |z - a|$.
- `Papers.arxiv_2410_03744.pedalCoord`: copolar pedal coordinate
  $p(a) = p + \cos\theta\,\mathrm{Im}(a) - \sin\theta\,\mathrm{Re}(a)$.
- `Papers.arxiv_2410_03744.CovalPole`, `Papers.arxiv_2410_03744.pedalCoordPole`:
  extended complex poles $\mathbb{C}^\star = \mathbb{C} \cup \{z\infty \mid z \in \mathbb{C}\}$
  and extended pedal coordinates $p(z\infty) = p(z) - p$.
- `Papers.arxiv_2410_03744.realPartMatrix`, `Papers.arxiv_2410_03744.imagPartMatrix`,
  `Papers.arxiv_2410_03744.pedalMatrix`: Hermitian real/imaginary parts of a matrix and
  the pedal matrix $p(A) = pI - \frac{e^{i\theta}}{2i}A^* + \frac{e^{-i\theta}}{2i}A$.
- `Papers.arxiv_2410_03744.IsConjugateMatrix`, `Papers.arxiv_2410_03744.nonNormalityTrace`,
  `Papers.arxiv_2410_03744.secondaryPoly`: the conjugate matrix specification $\bar{A}$,
  higher-order non-normality traces $t_k(A)$, and the secondary-value polynomial
  $\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A}))$.

## Source correspondence

- `covalnumrange3rev.tex` §1–§4 (`arXiv:2410.03744v3`): `ovalDist` (L276), `CovalPole` and
  `pedalCoordPole` (L934–941), `pedalMatrix` (`\label{pAdef}`, L1010),
  `IsConjugateMatrix` (L1310–1315), `nonNormalityTrace` (L1344), `secondaryPoly`
  (`\label{antipoleeq}`, L1359, L1957).

## Formalization Notes

None in the core definitions of this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix

/-! ### Oval Distance and Copolar Pedal Coordinates -/

/-- Distance $r(a) = |z - a|$ from a point $z \in \mathbb{C}$ to a pole $a \in \mathbb{C}$. -/
def ovalDist (z a : ℂ) : ℝ := ‖z - a‖

/-- Definitional expansion of `ovalDist`. -/
theorem ovalDist_def (z a : ℂ) : ovalDist z a = ‖z - a‖ := by rfl

@[simp]
theorem ovalDist_self (z : ℂ) : ovalDist z z = 0 := by simp [ovalDist]

@[simp]
theorem ovalDist_zero (z : ℂ) : ovalDist z 0 = ‖z‖ := by simp [ovalDist]

theorem ovalDist_nonneg (z a : ℂ) : 0 ≤ ovalDist z a := norm_nonneg _

theorem ovalDist_sq (z a : ℂ) :
    ovalDist z a ^ 2 = (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 := by
  rw [ovalDist_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Copolar pedal coordinate $p(a) = p + \cos\theta\,\mathrm{Im}(a) - \sin\theta\,\mathrm{Re}(a)$
relative to a line at signed distance $p$ with tangential angle $\theta$. -/
def pedalCoord (p θ : ℝ) (a : ℂ) : ℝ :=
  p + Real.cos θ * a.im - Real.sin θ * a.re

/-- Definitional expansion of `pedalCoord`. -/
theorem pedalCoord_def (p θ : ℝ) (a : ℂ) :
    pedalCoord p θ a = p + Real.cos θ * a.im - Real.sin θ * a.re := by rfl

@[simp]
theorem pedalCoord_zero (p θ : ℝ) : pedalCoord p θ 0 = p := by simp [pedalCoord]

/-- Complex exponential form $p(a) = p + \mathrm{Im}(e^{-i\theta} a)$. -/
theorem pedalCoord_eq_add_im_exp (p θ : ℝ) (a : ℂ) :
    pedalCoord p θ a = p + (Complex.exp (-(Complex.I * (θ : ℂ))) * a).im := by
  have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [pedalCoord_def, hexp]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_sub, add_zero]
  ring

/-- Complex symmetric bilinear form
$(p(a) : \mathbb{C}) = p - \frac{e^{i\theta}}{2i}\bar{a} + \frac{e^{-i\theta}}{2i}a$. -/
theorem ofReal_pedalCoord_eq (p θ : ℝ) (a : ℂ) :
    (pedalCoord p θ a : ℂ) =
      (p : ℂ) - (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) * star a +
        (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) * a := by
  rw [pedalCoord_eq_add_im_exp]
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      star (Complex.exp (-(Complex.I * (θ : ℂ)))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have him : (2 * Complex.I) * ((Complex.exp (-(Complex.I * (θ : ℂ))) * a).im : ℂ) =
      Complex.exp (-(Complex.I * (θ : ℂ))) * a -
        star (Complex.exp (-(Complex.I * (θ : ℂ))) * a) := by
    rw [RCLike.star_def, Complex.sub_conj]
    push_cast; ring
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  apply mul_left_cancel₀ h2i
  calc
    (2 * Complex.I) * ((p + (Complex.exp (-(Complex.I * (θ : ℂ))) * a).im : ℝ) : ℂ)
        = (2 * Complex.I) * (p : ℂ) +
            (2 * Complex.I) * ((Complex.exp (-(Complex.I * (θ : ℂ))) * a).im : ℂ) := by
          push_cast; ring
    _ = (2 * Complex.I) * (p : ℂ) + Complex.exp (-(Complex.I * (θ : ℂ))) * a -
          star (Complex.exp (-(Complex.I * (θ : ℂ)))) * star a := by
        rw [him, star_mul, mul_comm (star a)]; ring
    _ = (2 * Complex.I) *
          ((p : ℂ) - (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) * star a +
            (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) * a) := by
        rw [← h1]
        field_simp [Complex.I_ne_zero]
        ring

/-- Extended complex plane $\mathbb{C}^\star = \mathbb{C} \cup \{z\infty \mid z \in \mathbb{C}\}$
with finite poles and directional poles at infinity. -/
inductive CovalPole : Type where
  | finite : ℂ → CovalPole
  | atInf : ℂ → CovalPole
  deriving DecidableEq

/-- Extended pedal coordinate evaluating finite poles to `pedalCoord p θ z` and poles at infinity
to $p(z\infty) = p(z) - p = \cos\theta\,\mathrm{Im}(z) - \sin\theta\,\mathrm{Re}(z)$. -/
def pedalCoordPole (p θ : ℝ) : CovalPole → ℝ
  | .finite z => pedalCoord p θ z
  | .atInf z => Real.cos θ * z.im - Real.sin θ * z.re

@[simp]
theorem pedalCoordPole_finite (p θ : ℝ) (z : ℂ) :
    pedalCoordPole p θ (.finite z) = pedalCoord p θ z := by rfl

@[simp]
theorem pedalCoordPole_atInf (p θ : ℝ) (z : ℂ) :
    pedalCoordPole p θ (.atInf z) = Real.cos θ * z.im - Real.sin θ * z.re := by rfl

theorem pedalCoordPole_atInf_eq_sub (p θ : ℝ) (z : ℂ) :
    pedalCoordPole p θ (.atInf z) = pedalCoord p θ z - p := by
  simp only [pedalCoordPole_atInf, pedalCoord_def]
  ring

/-! ### Hermitian Parts and Pedal Matrix `p(A)` -/

section RealImagMatrix

variable {n : Type*}

/-- Real (Hermitian) part $\mathrm{Re}(A) = \frac{1}{2}(A + A^*)$ of a complex square matrix. -/
def realPartMatrix (A : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (A + Aᴴ)

/-- Definitional expansion of `realPartMatrix`. -/
theorem realPartMatrix_def (A : Matrix n n ℂ) :
    realPartMatrix A = (1 / 2 : ℂ) • (A + Aᴴ) := by rfl

/-- Imaginary (Hermitian) part $\mathrm{Im}(A) = \frac{1}{2i}(A - A^*)$ of a complex square
matrix. -/
def imagPartMatrix (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / (2 * Complex.I) : ℂ) • (A - Aᴴ)

/-- Definitional expansion of `imagPartMatrix`. -/
theorem imagPartMatrix_def (A : Matrix n n ℂ) :
    imagPartMatrix A = (1 / (2 * Complex.I) : ℂ) • (A - Aᴴ) := by rfl

theorem isHermitian_realPartMatrix (A : Matrix n n ℂ) : (realPartMatrix A).IsHermitian := by
  rw [IsHermitian, realPartMatrix_def, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose]
  simp [add_comm]

theorem isHermitian_imagPartMatrix (A : Matrix n n ℂ) : (imagPartMatrix A).IsHermitian := by
  rw [IsHermitian, imagPartMatrix_def, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose]
  have hstar : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
    simp [div_eq_mul_inv]
  rw [hstar, neg_smul, ← smul_neg, neg_sub]

theorem realPartMatrix_conj_mul_mul [Fintype n] (U A : Matrix n n ℂ) :
    realPartMatrix (star U * A * U) = star U * realPartMatrix A * U := by
  have hstar : (star U * A * U)ᴴ = star U * Aᴴ * U := by
    simp [star_eq_conjTranspose, Matrix.mul_assoc]
  rw [realPartMatrix_def, realPartMatrix_def, hstar]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem imagPartMatrix_conj_mul_mul [Fintype n] (U A : Matrix n n ℂ) :
    imagPartMatrix (star U * A * U) = star U * imagPartMatrix A * U := by
  have hstar : (star U * A * U)ᴴ = star U * Aᴴ * U := by
    simp [star_eq_conjTranspose, Matrix.mul_assoc]
  rw [imagPartMatrix_def, imagPartMatrix_def, hstar]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end RealImagMatrix

section PedalMatrix

variable {n : Type*} [DecidableEq n]

/-- Matrix analogue of the pedal coordinate:
$p(A) = pI - \frac{e^{i\theta}}{2i}A^* + \frac{e^{-i\theta}}{2i}A$. -/
def pedalMatrix (p θ : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (p : ℂ) • (1 : Matrix n n ℂ) -
    (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) • Aᴴ +
    (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) • A

/-- Definitional expansion of `pedalMatrix`. -/
theorem pedalMatrix_def (p θ : ℝ) (A : Matrix n n ℂ) :
    pedalMatrix p θ A =
      (p : ℂ) • (1 : Matrix n n ℂ) -
        (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) • Aᴴ +
        (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) • A := by rfl

/-- Trigonometric decomposition
$p(A) = pI + \cos\theta\,\mathrm{Im}(A) - \sin\theta\,\mathrm{Re}(A)$. -/
theorem pedalMatrix_eq_realPart_imagPart (p θ : ℝ) (A : Matrix n n ℂ) :
    pedalMatrix p θ A =
      (p : ℂ) • (1 : Matrix n n ℂ) + (Real.cos θ : ℂ) • imagPartMatrix A -
        (Real.sin θ : ℂ) • realPartMatrix A := by
  rw [pedalMatrix_def, realPartMatrix_def, imagPartMatrix_def]
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin : (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) /
        (2 * Complex.I) := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    field_simp [Complex.I_ne_zero]
    ring
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hcos, hsin]
  field_simp [Complex.I_ne_zero]
  ring

/-- Rotated-real-part representation
$p(A) = pI + \mathrm{Im}(e^{-i\theta} A)$. -/
theorem pedalMatrix_eq_add_imagPart (p θ : ℝ) (A : Matrix n n ℂ) :
    pedalMatrix p θ A =
      (p : ℂ) • (1 : Matrix n n ℂ) +
        imagPartMatrix (Complex.exp (-(Complex.I * (θ : ℂ))) • A) := by
  rw [pedalMatrix_def, imagPartMatrix_def, conjTranspose_smul, RCLike.star_def,
    ← Complex.exp_conj]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, smul_sub, smul_smul]
  have hexp : Complex.exp (-(-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    congr 1; ring
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hexp]
  ring

/-- `pedalMatrix p θ A` is Hermitian for all `p, θ : ℝ`. -/
theorem isHermitian_pedalMatrix (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).IsHermitian := by
  rw [pedalMatrix_eq_add_imagPart, IsHermitian, conjTranspose_add, conjTranspose_smul,
    conjTranspose_one, (isHermitian_imagPartMatrix _).eq, Complex.star_def, Complex.conj_ofReal]

/-- On a diagonal matrix, `pedalMatrix` is diagonal with entries `(pedalCoord p θ (d i) : ℂ)`. -/
theorem pedalMatrix_diagonal (p θ : ℝ) (d : n → ℂ) :
    pedalMatrix p θ (diagonal d) = diagonal (fun i ↦ (pedalCoord p θ (d i) : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : (diagonal d)ᴴ i i = star (d i) := by
      simp [conjTranspose_apply, diagonal_apply_eq]
    simp only [pedalMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul, hdiag, ofReal_pedalCoord_eq]
    ring
  · simp [pedalMatrix_def, hij]

/-- Unitary similarity commutes with `pedalMatrix`. -/
theorem pedalMatrix_conj_unitary [Fintype n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (p θ : ℝ) (A : Matrix n n ℂ) :
    pedalMatrix p θ (star U * A * U) = star U * pedalMatrix p θ A * U := by
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hstar : (star U * A * U)ᴴ = star U * Aᴴ * U := by
    simp [star_eq_conjTranspose, Matrix.mul_assoc]
  rw [pedalMatrix_def, pedalMatrix_def, hstar]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]

/-- Unitary similarity preserves `det (pedalMatrix p θ A)`. -/
theorem det_pedalMatrix_conj_unitary [Fintype n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ (star U * A * U)).det = (pedalMatrix p θ A).det := by
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [pedalMatrix_conj_unitary hU, det_mul, det_mul, mul_right_comm, ← det_mul, hUU, det_one,
    one_mul]

end PedalMatrix

/-! ### Conjugate Matrix Specification, `t_k(A)`, and Secondary Polynomial -/

section ConjugateMatrix

variable {n : Type*} [Fintype n]

/-- Specification of a conjugate matrix $\bar{A}$ for $A \in M_n(\mathbb{C})$:
$\bar{A}$ commutes with $A$, and maps every $\lambda$-eigenvector of $A$ to a
$\bar{\lambda}$-eigenvector. -/
def IsConjugateMatrix (A Abar : Matrix n n ℂ) : Prop :=
  Commute Abar A ∧ ∀ (v : n → ℂ) (μ : ℂ), A *ᵥ v = μ • v → Abar *ᵥ v = star μ • v

theorem isConjugateMatrix_def (A Abar : Matrix n n ℂ) :
    IsConjugateMatrix A Abar =
      (Commute Abar A ∧ ∀ (v : n → ℂ) (μ : ℂ), A *ᵥ v = μ • v → Abar *ᵥ v = star μ • v) := by
  rfl

@[simp]
theorem isConjugateMatrix_iff {A Abar : Matrix n n ℂ} :
    IsConjugateMatrix A Abar ↔
      Commute Abar A ∧ ∀ (v : n → ℂ) (μ : ℂ), A *ᵥ v = μ • v → Abar *ᵥ v = star μ • v := by
  rfl

end ConjugateMatrix

section MatrixTracesAndNumRange

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Higher-order non-normality traces $t_k(A) = \mathrm{tr}(A^k (A^* - \bar{A}))$. -/
def nonNormalityTrace (k : ℕ) (A Abar : Matrix n n ℂ) : ℂ :=
  (A ^ k * (Aᴴ - Abar)).trace

theorem nonNormalityTrace_def (k : ℕ) (A Abar : Matrix n n ℂ) :
    nonNormalityTrace k A Abar = (A ^ k * (Aᴴ - Abar)).trace := by rfl

/-- The secondary polynomial $x \mapsto \mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A}))$. -/
def secondaryPoly (A Abar : Matrix n n ℂ) : Polynomial ℂ :=
  (A.charmatrix.adjugate * (Aᴴ - Abar).map Polynomial.C).trace

theorem secondaryPoly_def (A Abar : Matrix n n ℂ) :
    secondaryPoly A Abar = (A.charmatrix.adjugate * (Aᴴ - Abar).map Polynomial.C).trace := by rfl

/-- Evaluating `secondaryPoly A Abar` at `x : ℂ` yields
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A}))$. -/
@[simp]
theorem eval_secondaryPoly (A Abar : Matrix n n ℂ) (x : ℂ) :
    (secondaryPoly A Abar).eval x =
      ((x • (1 : Matrix n n ℂ) - A).adjugate * (Aᴴ - Abar)).trace := by
  let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom x
  have htr : (secondaryPoly A Abar).eval x =
      ev (A.charmatrix.adjugate * (Aᴴ - Abar).map Polynomial.C).trace := by
    rw [secondaryPoly_def]; rfl
  rw [htr, show ev (A.charmatrix.adjugate * (Aᴴ - Abar).map Polynomial.C).trace =
      (ev.mapMatrix (A.charmatrix.adjugate * (Aᴴ - Abar).map Polynomial.C)).trace by
    simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      map_sum]]
  rw [map_mul, RingHom.map_adjugate]
  have h1 : ev.mapMatrix A.charmatrix = x • (1 : Matrix n n ℂ) - A := by
    ext i j
    by_cases hij : i = j <;> simp [ev, Matrix.charmatrix, hij]
  have h2 : ev.mapMatrix ((Aᴴ - Abar).map Polynomial.C) = Aᴴ - Abar := by
    ext i j
    simp [ev]
  rw [h1, h2]

/-- Numerical range characterization via the Rayleigh quotient
$\frac{u^* A u}{u^* u}$ on nonzero vectors $u \in \mathbb{C}^n \setminus \{0\}$. -/
theorem mem_numericalRange_iff_rayleighQuotient (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ A.numericalRange ↔ ∃ u : n → ℂ, u ≠ 0 ∧ (star u ⬝ᵥ A *ᵥ u) / (star u ⬝ᵥ u) = z := by
  rw [Matrix.mem_numericalRange_iff_exists_dotProduct]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
      have : x = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hx
    have hdot : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      have hsum : star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_sum]
      rw [hsum, hsq, Complex.ofReal_one]
    exact ⟨x.ofLp, hx_ne, by rw [hdot, div_one]⟩
  · rintro ⟨u, hu, rfl⟩
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 u
    have hv_ne : v ≠ 0 := fun h0 ↦ hu (congrArg WithLp.ofLp h0)
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let x : EuclideanSpace ℂ n := (‖v‖⁻¹ : ℂ) • v
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hvv : star u ⬝ᵥ u = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [v, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    refine ⟨x, hx_norm, ?_⟩
    have hx_of : x.ofLp = (‖v‖⁻¹ : ℂ) • u := rfl
    have hstar : star ((‖v‖⁻¹ : ℂ) • u) = (‖v‖⁻¹ : ℂ) • star u := by
      ext i; simp
    rw [hx_of, hstar, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hvv]
    push_cast
    have hn0 : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    field_simp [hn0]

end MatrixTracesAndNumRange

end Papers.arxiv_2410_03744
