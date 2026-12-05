module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2407_08456.FloquetBloch

import Mathlib.Analysis.Complex.Exponential
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Floquet-Bloch Hyperbolic Factorization and General $O(|h|^p)$ Taylor Remainder Bound

Formalizes the exact hyperbolic factorization of the $4 \times 4$ moving-frame Floquet-Bloch
determinant and the general small-$h$ Taylor remainder framework used to validate the
homogenized dispersion laws of Sections 5.3 (`\eqref{eq:DD_order2}`) and 6.2 (L972) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.det_floquetMatrixModel2_cosh_sinh`: exact hyperbolic factorization
  of the $4 \times 4$ Model 2 (and single-capacity Model 1) Floquet-Bloch determinant.
* `Papers.arxiv_2407_08456.brPolyCoeff2`,
  `Papers.arxiv_2407_08456.brPolyCoeff4`: $O(h^2)$ and $O(h^4)$ Taylor coefficients of the
  reduced hyperbolic bracket.
* `Papers.arxiv_2407_08456.det_floquetMatrixModel2_pow_bound`: general $O(|h|^p)$ ($p \le 6$)
  uniform determinant bound for bounded frequency branches `wT h`.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section `\ref{Sec:BF}` (L307–L323): $4 \times 4$ Model 2 Floquet-Bloch matrix.
  * Sections 5.3 (L827–L829) and 6.2 (L974): small-$h$ Taylor validation machinery.
-/

public section

namespace Papers.arxiv_2407_08456

open Complex

section FloquetFactorization

private lemma det_floquetMatrixModel2_abstract
    (sA sB v0 dA dB ek zA zB eMA eMBq eBp eBm : ℂ)
    (hzA : zA ≠ 0) (hzB : zB ≠ 0) (hek : ek ≠ 0) (heMA : eMA ≠ 0) (heMBq : eMBq ≠ 0) :
    (!![ek, ek, -eBp * (eMBq * zB), -eBm * (eMBq * zB⁻¹);
        (v0 + sA * dA) * ek, (v0 - sA * dA) * ek,
          -(v0 + sB * dB) * (eBp * (eMBq * zB)), -(v0 - sB * dB) * (eBm * (eMBq * zB⁻¹));
        eMA * zA, eMA * zA⁻¹, -eBp, -eBm;
        (v0 + sA * dA) * (eMA * zA), (v0 - sA * dA) * (eMA * zA⁻¹),
          -(v0 + sB * dB) * eBp, -(v0 - sB * dB) * eBm] : Matrix (Fin 4) (Fin 4) ℂ).det =
      4 * eBp * eBm * eMA * eMBq * ek *
        (dA * dB * 2 * sA * sB *
            ((eMA * eMBq * ek⁻¹ + ek * (eMA * eMBq)⁻¹) / 2 -
              ((zA + zA⁻¹) / 2) * ((zB + zB⁻¹) / 2)) -
          (dA ^ 2 * sA ^ 2 + dB ^ 2 * sB ^ 2) * ((zA - zA⁻¹) / 2) * ((zB - zB⁻¹) / 2)) := by
  rw [Matrix.det_fin_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- Exact hyperbolic factorization of the $4 \times 4$ Model 2 Floquet-Bloch determinant
for any $\bar\sigma_A, \bar\sigma_B \neq 0$ (zero branch-root denominators):
$$\det\boldsymbol{M}_2 = 4 \mathrm{e}^{2 m_B \varphi h} \mathrm{e}^{(m_A\varphi + m_B(1-\varphi))h}
\mathrm{e}^{-\mathrm{i}\kappa h} \left[
2 \bar\sigma_A \bar\sigma_B d_A d_B \left(\cosh((\bar{m} + \mathrm{i}\kappa)h) -
\cosh(d_A\varphi h)\cosh(d_B(1-\varphi)h)\right) -
(d_A^2\bar\sigma_A^2 + d_B^2\bar\sigma_B^2)\sinh(d_A\varphi h)\sinh(d_B(1-\varphi)h)\right].$$ -/
theorem det_floquetMatrixModel2_cosh_sinh
    {sigmaA sigmaB : ℝ} (hσA : sigmaA ≠ 0) (hσB : sigmaB ≠ 0)
    (gammaA gammaB vm phi h kappa : ℝ) (omega : ℂ) :
    let g0 : ℝ := phi * gammaA + (1 - phi) * gammaB
    let mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sigmaA)
    let mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sigmaB)
    let dA : ℂ := Complex.sqrt (floquetDeltaModel2 sigmaA gammaA g0 vm omega) / (2 * sigmaA)
    let dB : ℂ := Complex.sqrt (floquetDeltaModel2 sigmaB gammaB g0 vm omega) / (2 * sigmaB)
    let mbar : ℂ := mA * phi + mB * (1 - phi)
    (floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h kappa omega).det =
      4 * Complex.exp ((mB + dB) * phi * h) * Complex.exp ((mB - dB) * phi * h) *
        Complex.exp (mA * phi * h) * Complex.exp (mB * (1 - phi) * h) *
        Complex.exp (-Complex.I * kappa * h) *
        (dA * dB * 2 * sigmaA * sigmaB *
            (Complex.cosh ((mbar + Complex.I * kappa) * h) -
              Complex.cosh (dA * phi * h) * Complex.cosh (dB * (1 - phi) * h)) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) *
            Complex.sinh (dA * phi * h) * Complex.sinh (dB * (1 - phi) * h)) := by
  intro g0 mA mB dA dB mbar
  set v0 : ℂ := -((vm * g0 : ℝ) : ℂ) / 2
  set ek : ℂ := Complex.exp (-Complex.I * kappa * h)
  set zA : ℂ := Complex.exp (dA * phi * h)
  set zB : ℂ := Complex.exp (dB * (1 - phi) * h)
  set eMA : ℂ := Complex.exp (mA * phi * h)
  set eMBq : ℂ := Complex.exp (mB * (1 - phi) * h)
  set eBp : ℂ := Complex.exp ((mB + dB) * phi * h)
  set eBm : ℂ := Complex.exp ((mB - dB) * phi * h)
  have hσAc : (sigmaA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσA
  have hσBc : (sigmaB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσB
  have hrAp : floquetRootModel2 true sigmaA gammaA g0 vm omega = mA + dA := by
    rw [floquetRootModel2_def]; simp [mA, dA]; ring
  have hrAm : floquetRootModel2 false sigmaA gammaA g0 vm omega = mA - dA := by
    rw [floquetRootModel2_def]; simp [mA, dA]; ring
  have hrBp : floquetRootModel2 true sigmaB gammaB g0 vm omega = mB + dB := by
    rw [floquetRootModel2_def]; simp [mB, dB]; ring
  have hrBm : floquetRootModel2 false sigmaB gammaB g0 vm omega = mB - dB := by
    rw [floquetRootModel2_def]; simp [mB, dB]; ring
  have hvA : ∀ s : ℂ, sigmaA * (mA + s) = v0 + sigmaA * s := fun s ↦ by
    dsimp only [mA, v0]; field_simp
  have hvB : ∀ s : ℂ, sigmaB * (mB + s) = v0 + sigmaB * s := fun s ↦ by
    dsimp only [mB, v0]; field_simp
  have heAp : Complex.exp ((mA + dA) * phi * h) = eMA * zA := by
    rw [← Complex.exp_add]; congr 1; ring
  have heAm : Complex.exp ((mA - dA) * phi * h) = eMA * zA⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have heBph : Complex.exp ((mB + dB) * h) = eBp * (eMBq * zB) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have heBmh : Complex.exp ((mB - dB) * h) = eBm * (eMBq * zB⁻¹) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hM : floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h kappa omega =
      !![ek, ek, -eBp * (eMBq * zB), -eBm * (eMBq * zB⁻¹);
         (v0 + sigmaA * dA) * ek, (v0 - sigmaA * dA) * ek,
           -(v0 + sigmaB * dB) * (eBp * (eMBq * zB)), -(v0 - sigmaB * dB) * (eBm * (eMBq * zB⁻¹));
         eMA * zA, eMA * zA⁻¹, -eBp, -eBm;
         (v0 + sigmaA * dA) * (eMA * zA), (v0 - sigmaA * dA) * (eMA * zA⁻¹),
           -(v0 + sigmaB * dB) * eBp, -(v0 - sigmaB * dB) * eBm] := by
    rw [floquetMatrixModel2_def]
    simp only [g0] at *
    rw [hrAp, hrAm, hrBp, hrBm, heAp, heAm, heBph, heBmh]
    have hvAm : (sigmaA : ℂ) * (mA - dA) = v0 - sigmaA * dA := by
      simpa only [sub_eq_add_neg, mul_neg] using hvA (-dA)
    have hvBm : (sigmaB : ℂ) * (mB - dB) = v0 - sigmaB * dB := by
      simpa only [sub_eq_add_neg, mul_neg] using hvB (-dB)
    have hAm' : (mA - dA) * sigmaA = v0 - sigmaA * dA := by rw [mul_comm, hvAm]
    have hAp' : (mA + dA) * sigmaA = v0 + sigmaA * dA := by rw [mul_comm, hvA dA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ek, zA, zB, eMA, eMBq, eBp, eBm, hvA dA, hvAm, hvB dB, hvBm, hAp', hAm']
  have hcoshL : Complex.cosh ((mbar + Complex.I * kappa) * h) =
      (eMA * eMBq * ek⁻¹ + ek * (eMA * eMBq)⁻¹) / 2 := by
    rw [Complex.cosh]
    congr 2
    · rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [mbar]; ring
    · rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]; congr 1
      simp only [mbar]; ring
  have hcoshA : Complex.cosh (dA * phi * h) = (zA + zA⁻¹) / 2 := by
    rw [Complex.cosh, ← Complex.exp_neg]
  have hcoshB : Complex.cosh (dB * (1 - phi) * h) = (zB + zB⁻¹) / 2 := by
    rw [Complex.cosh, ← Complex.exp_neg]
  have hsinhA : Complex.sinh (dA * phi * h) = (zA - zA⁻¹) / 2 := by
    rw [Complex.sinh, ← Complex.exp_neg]
  have hsinhB : Complex.sinh (dB * (1 - phi) * h) = (zB - zB⁻¹) / 2 := by
    rw [Complex.sinh, ← Complex.exp_neg]
  rw [hM, hcoshL, hcoshA, hcoshB, hsinhA, hsinhB]
  exact det_floquetMatrixModel2_abstract sigmaA sigmaB v0 dA dB ek zA zB eMA eMBq eBp eBm
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

private noncomputable def pCosh4 (z : ℂ) : ℂ :=
  1 + z ^ 2 / 2 + z ^ 4 / 24

private noncomputable def pSinh3 (z : ℂ) : ℂ :=
  z + z ^ 3 / 6

private lemma norm_cosh_sub_pCosh4_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cosh z - pCosh4 z‖ ≤ ‖z‖ ^ 6 := by
  have h6p := Complex.exp_bound (x := z) hz (n := 6) (by decide)
  have h6n := Complex.exp_bound (x := -z) (by simpa using hz) (n := 6) (by decide)
  have hp : (∑ m ∈ Finset.range 6, z ^ m / m.factorial) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hn : (∑ m ∈ Finset.range 6, (-z) ^ m / m.factorial) =
      1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hp] at h6p; rw [hn, norm_neg] at h6n
  have hsum : Complex.cosh z - pCosh4 z =
      ((Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
       (Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120))) / 2 := by
    rw [Complex.cosh, pCosh4]; ring
  rw [hsum, norm_div, Complex.norm_ofNat]
  have hadd := norm_add_le
    (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120))
    (Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120))
  have hc : ((Nat.succ 6 : ℝ) * ((Nat.factorial 6 : ℝ) * (6 : ℕ))⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  nlinarith [pow_nonneg (norm_nonneg z) 6]

private lemma norm_sinh_sub_pSinh3_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - pSinh3 z‖ ≤ ‖z‖ ^ 5 := by
  have h5p := Complex.exp_bound (x := z) hz (n := 5) (by decide)
  have h5n := Complex.exp_bound (x := -z) (by simpa using hz) (n := 5) (by decide)
  have hp : (∑ m ∈ Finset.range 5, z ^ m / m.factorial) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hn : (∑ m ∈ Finset.range 5, (-z) ^ m / m.factorial) =
      1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hp] at h5p; rw [hn, norm_neg] at h5n
  have hdiff : Complex.sinh z - pSinh3 z =
      ((Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) -
       (Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24))) / 2 := by
    rw [Complex.sinh, pSinh3]; ring
  rw [hdiff, norm_div, Complex.norm_ofNat]
  have hsub := norm_sub_le
    (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
    (Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24))
  have hc : ((Nat.succ 5 : ℝ) * ((Nat.factorial 5 : ℝ) * (5 : ℕ))⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  nlinarith [pow_nonneg (norm_nonneg z) 5]

private lemma norm_sinh_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z‖ ≤ 2 * ‖z‖ := by
  have h1p := Complex.norm_exp_sub_one_le hz
  have h1n := Complex.norm_exp_sub_one_le (by simpa using hz : ‖-z‖ ≤ 1)
  rw [norm_neg] at h1n
  have hdiff : Complex.sinh z = ((Complex.exp z - 1) - (Complex.exp (-z) - 1)) / 2 := by
    rw [Complex.sinh]; ring
  rw [hdiff, norm_div, Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.exp z - 1) (Complex.exp (-z) - 1)]

private lemma norm_cosh_le_three {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cosh z‖ ≤ 3 := by
  have h1p := Complex.norm_exp_sub_one_le hz
  have h1n := Complex.norm_exp_sub_one_le (by simpa using hz : ‖-z‖ ≤ 1)
  rw [norm_neg] at h1n
  have heqp : ‖Complex.exp z‖ ≤ 1 + 2 * ‖z‖ := by
    calc ‖Complex.exp z‖ = ‖(Complex.exp z - 1) + 1‖ := by ring_nf
      _ ≤ ‖Complex.exp z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ‖z‖ + 1 := by simpa using add_le_add_right h1p 1
      _ = 1 + 2 * ‖z‖ := by ring
  have heqn : ‖Complex.exp (-z)‖ ≤ 1 + 2 * ‖z‖ := by
    calc ‖Complex.exp (-z)‖ = ‖(Complex.exp (-z) - 1) + 1‖ := by ring_nf
      _ ≤ ‖Complex.exp (-z) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ‖z‖ + 1 := by simpa using add_le_add_right h1n 1
      _ = 1 + 2 * ‖z‖ := by ring
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp z) (Complex.exp (-z))]

private lemma norm_cosh_le_exp {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖Complex.cosh z‖ ≤ Real.exp R := by
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  have hp : ‖Complex.exp z‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hR)
  have hn : ‖Complex.exp (-z)‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans (by rwa [norm_neg]))
  linarith [norm_add_le (Complex.exp z) (Complex.exp (-z))]

private lemma norm_sinh_le_exp {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖Complex.sinh z‖ ≤ Real.exp R := by
  rw [Complex.sinh, norm_div, Complex.norm_ofNat]
  have hp : ‖Complex.exp z‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hR)
  have hn : ‖Complex.exp (-z)‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans (by rwa [norm_neg]))
  linarith [norm_sub_le (Complex.exp z) (Complex.exp (-z))]

/-- Coefficient of $h^2$ in the reduced Floquet-Bloch hyperbolic bracket. -/
noncomputable def brPolyCoeff2 (sA sB gA gB vm phi kappa : ℝ) (wT : ℂ) : ℂ :=
  let g0 : ℝ := phi * gA + (1 - phi) * gB
  let mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sA)
  let mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sB)
  let dA2 : ℂ := mA ^ 2 + Complex.I * gA * wT / sA
  let dB2 : ℂ := mB ^ 2 + Complex.I * gB * wT / sB
  let L : ℂ := mA * phi + mB * (1 - phi) + Complex.I * kappa
  sA * sB * (L ^ 2 - dA2 * (phi : ℂ) ^ 2 - dB2 * ((1 - phi : ℝ) : ℂ) ^ 2) -
    (dA2 * sA ^ 2 + dB2 * sB ^ 2) * phi * (1 - phi)

theorem brPolyCoeff2_def (sA sB gA gB vm phi kappa : ℝ) (wT : ℂ) :
    brPolyCoeff2 sA sB gA gB vm phi kappa wT =
      let g0 : ℝ := phi * gA + (1 - phi) * gB
      let mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sA)
      let mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sB)
      let dA2 : ℂ := mA ^ 2 + Complex.I * gA * wT / sA
      let dB2 : ℂ := mB ^ 2 + Complex.I * gB * wT / sB
      let L : ℂ := mA * phi + mB * (1 - phi) + Complex.I * kappa
      sA * sB * (L ^ 2 - dA2 * (phi : ℂ) ^ 2 - dB2 * ((1 - phi : ℝ) : ℂ) ^ 2) -
        (dA2 * sA ^ 2 + dB2 * sB ^ 2) * phi * (1 - phi) := by
  unfold brPolyCoeff2; rfl

/-- Coefficient of $h^4$ in the reduced Floquet-Bloch hyperbolic bracket. -/
noncomputable def brPolyCoeff4 (sA sB gA gB vm phi kappa : ℝ) (wT : ℂ) : ℂ :=
  let g0 : ℝ := phi * gA + (1 - phi) * gB
  let mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sA)
  let mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sB)
  let dA2 : ℂ := mA ^ 2 + Complex.I * gA * wT / sA
  let dB2 : ℂ := mB ^ 2 + Complex.I * gB * wT / sB
  let L : ℂ := mA * phi + mB * (1 - phi) + Complex.I * kappa
  sA * sB * (L ^ 4 / 12 - dA2 ^ 2 * (phi : ℂ) ^ 4 / 12 -
      dB2 ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 4 / 12 -
      dA2 * dB2 * (phi : ℂ) ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 2 / 2) -
    (dA2 * sA ^ 2 + dB2 * sB ^ 2) * phi * (1 - phi) *
      (dA2 * (phi : ℂ) ^ 2 + dB2 * ((1 - phi : ℝ) : ℂ) ^ 2) / 6

theorem brPolyCoeff4_def (sA sB gA gB vm phi kappa : ℝ) (wT : ℂ) :
    brPolyCoeff4 sA sB gA gB vm phi kappa wT =
      let g0 : ℝ := phi * gA + (1 - phi) * gB
      let mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sA)
      let mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sB)
      let dA2 : ℂ := mA ^ 2 + Complex.I * gA * wT / sA
      let dB2 : ℂ := mB ^ 2 + Complex.I * gB * wT / sB
      let L : ℂ := mA * phi + mB * (1 - phi) + Complex.I * kappa
      sA * sB * (L ^ 4 / 12 - dA2 ^ 2 * (phi : ℂ) ^ 4 / 12 -
          dB2 ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 4 / 12 -
          dA2 * dB2 * (phi : ℂ) ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 2 / 2) -
        (dA2 * sA ^ 2 + dB2 * sB ^ 2) * phi * (1 - phi) *
          (dA2 * (phi : ℂ) ^ 2 + dB2 * ((1 - phi : ℝ) : ℂ) ^ 2) / 6 := by
  unfold brPolyCoeff4; rfl

private lemma floquet_poly_bracket_abstract
    (sA sB p q h dA dB dA2 dB2 L : ℂ)
    (hdA2 : dA ^ 2 = dA2) (hdB2 : dB ^ 2 = dB2) :
    dA * dB * 2 * sA * sB *
        (pCosh4 (L * h) - pCosh4 (dA * p * h) * pCosh4 (dB * q * h)) -
      (dA ^ 2 * sA ^ 2 + dB ^ 2 * sB ^ 2) *
        pSinh3 (dA * p * h) * pSinh3 (dB * q * h) =
      dA * dB * ((sA * sB * (L ^ 2 - dA2 * p ^ 2 - dB2 * q ^ 2) -
          (dA2 * sA ^ 2 + dB2 * sB ^ 2) * p * q) * h ^ 2 +
        (sA * sB * (L ^ 4 / 12 - dA2 ^ 2 * p ^ 4 / 12 - dB2 ^ 2 * q ^ 4 / 12 -
            dA2 * dB2 * p ^ 2 * q ^ 2 / 2) -
          (dA2 * sA ^ 2 + dB2 * sB ^ 2) * p * q * (dA2 * p ^ 2 + dB2 * q ^ 2) / 6) * h ^ 4 +
        h ^ 6 * (-(sA * sB * (dA2 * p ^ 2 * dB2 ^ 2 * q ^ 4 / 24 +
            dA2 ^ 2 * p ^ 4 * dB2 * q ^ 2 / 24)) -
          (dA2 * sA ^ 2 + dB2 * sB ^ 2) * p * q * dA2 * dB2 * p ^ 2 * q ^ 2 / 36 -
          h ^ 2 * sA * sB * dA2 ^ 2 * dB2 ^ 2 * p ^ 4 * q ^ 4 / 288)) := by
  have hdA4 : dA ^ 4 = dA2 ^ 2 := by rw [show dA ^ 4 = (dA ^ 2) ^ 2 by ring, hdA2]
  have hdB4 : dB ^ 4 = dB2 ^ 2 := by rw [show dB ^ 4 = (dB ^ 2) ^ 2 by ring, hdB2]
  have h1 : dA * dB * 2 * sA * sB *
      (pCosh4 (L * h) - pCosh4 (dA * p * h) * pCosh4 (dB * q * h)) -
      (dA ^ 2 * sA ^ 2 + dB ^ 2 * sB ^ 2) *
        pSinh3 (dA * p * h) * pSinh3 (dB * q * h) =
      dA * dB * (2 * sA * sB *
        ((1 + (L * h) ^ 2 / 2 + (L * h) ^ 4 / 24) -
          (1 + (dA ^ 2 * p ^ 2 * h ^ 2) / 2 + (dA ^ 4 * p ^ 4 * h ^ 4) / 24) *
          (1 + (dB ^ 2 * q ^ 2 * h ^ 2) / 2 + (dB ^ 4 * q ^ 4 * h ^ 4) / 24)) -
        (dA ^ 2 * sA ^ 2 + dB ^ 2 * sB ^ 2) *
          (p * h + dA ^ 2 * p ^ 3 * h ^ 3 / 6) *
          (q * h + dB ^ 2 * q ^ 3 * h ^ 3 / 6)) := by
    simp only [pCosh4, pSinh3]; ring
  rw [h1, hdA4, hdB4, hdA2, hdB2]
  ring

private lemma floquet_poly_bracket_decomp
    (sA sB gA gB vm phi h kappa : ℝ) (dA dB wT : ℂ)
    (hdA2 : dA ^ 2 = (-((vm * (phi * gA + (1 - phi) * gB) : ℝ) : ℂ) / (2 * sA)) ^ 2 +
      Complex.I * gA * wT / sA)
    (hdB2 : dB ^ 2 = (-((vm * (phi * gA + (1 - phi) * gB) : ℝ) : ℂ) / (2 * sB)) ^ 2 +
      Complex.I * gB * wT / sB) :
    let g0 : ℝ := phi * gA + (1 - phi) * gB
    let mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sA)
    let mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sB)
    let L : ℂ := mA * phi + mB * (1 - phi) + Complex.I * kappa
    let dA2 : ℂ := mA ^ 2 + Complex.I * gA * wT / sA
    let dB2 : ℂ := mB ^ 2 + Complex.I * gB * wT / sB
    dA * dB * 2 * sA * sB *
        (pCosh4 (L * h) - pCosh4 (dA * phi * h) * pCosh4 (dB * (1 - phi) * h)) -
      (dA ^ 2 * sA ^ 2 + dB ^ 2 * sB ^ 2) *
        pSinh3 (dA * phi * h) * pSinh3 (dB * (1 - phi) * h) =
      dA * dB * (brPolyCoeff2 sA sB gA gB vm phi kappa wT * (h : ℂ) ^ 2 +
        brPolyCoeff4 sA sB gA gB vm phi kappa wT * (h : ℂ) ^ 4 +
        (h : ℂ) ^ 6 * (
          -(sA * sB * (dA2 * (phi : ℂ) ^ 2 * dB2 ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 4 / 24 +
            dA2 ^ 2 * (phi : ℂ) ^ 4 * dB2 * ((1 - phi : ℝ) : ℂ) ^ 2 / 24)) -
          (dA2 * sA ^ 2 + dB2 * sB ^ 2) * phi * (1 - phi) *
            dA2 * dB2 * (phi : ℂ) ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 2 / 36 -
          (h : ℂ) ^ 2 * sA * sB *
            dA2 ^ 2 * dB2 ^ 2 * (phi : ℂ) ^ 4 * ((1 - phi : ℝ) : ℂ) ^ 4 / 288)) := by
  intro g0 mA mB L dA2 dB2
  simpa only [brPolyCoeff2_def, brPolyCoeff4_def, Complex.ofReal_sub, Complex.ofReal_one] using
    floquet_poly_bracket_abstract sA sB phi ((1 - phi : ℝ) : ℂ) h dA dB dA2 dB2 L hdA2 hdB2

/-- General $O(|h|^p)$ uniform determinant bound ($p \le 6$) for bounded moving-frame frequency
branches `wT h` whose $O(h^2)$ and $O(h^4)$ Taylor bracket sum is bounded by `C24 * |h| ^ p`. -/
theorem det_floquetMatrixModel2_pow_bound
    {sigmaA sigmaB : ℝ} (hσA : sigmaA ≠ 0) (hσB : sigmaB ≠ 0)
    (gammaA gammaB vm phi kappa : ℝ) (wT : ℝ → ℂ)
    {p : ℕ} (hp_le : p ≤ 6) {C24 : ℝ} (hC24_nn : 0 ≤ C24)
    {R_w : ℝ} (hw_bnd : ∀ h : ℝ, |h| ≤ 1 → ‖wT h‖ ≤ R_w)
    (h24_bnd : ∀ h : ℝ, |h| ≤ 1 →
      ‖brPolyCoeff2 sigmaA sigmaB gammaA gammaB vm phi kappa (wT h) * (h : ℂ) ^ 2 +
        brPolyCoeff4 sigmaA sigmaB gammaA gammaB vm phi kappa (wT h) * (h : ℂ) ^ 4‖ ≤
          C24 * |h| ^ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 →
      ‖(floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h kappa (wT h)).det‖ ≤
        C * |h| ^ p := by
  have hRw_nn : 0 ≤ R_w := (norm_nonneg (wT 0)).trans (hw_bnd 0 (by norm_num))
  set g0 : ℝ := phi * gammaA + (1 - phi) * gammaB
  set mA : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sigmaA)
  set mB : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sigmaB)
  set L : ℂ := mA * phi + mB * (1 - phi) + Complex.I * kappa
  set C_dA2 : ℝ := ‖mA ^ 2‖ + |gammaA| * R_w / |sigmaA|
  set C_dB2 : ℝ := ‖mB ^ 2‖ + |gammaB| * R_w / |sigmaB|
  have hC_dA2_nn : 0 ≤ C_dA2 := add_nonneg (norm_nonneg _) (by positivity)
  have hC_dB2_nn : 0 ≤ C_dB2 := add_nonneg (norm_nonneg _) (by positivity)
  set C_dA : ℝ := Real.sqrt C_dA2
  set C_dB : ℝ := Real.sqrt C_dB2
  have hC_dA_nn : 0 ≤ C_dA := Real.sqrt_nonneg _
  have hC_dB_nn : 0 ≤ C_dB := Real.sqrt_nonneg _
  have hd_bnd : ∀ h : ℝ, |h| ≤ 1 →
      ‖Complex.sqrt (floquetDeltaModel2 sigmaA gammaA g0 vm (wT h)) / (2 * sigmaA)‖ ≤ C_dA ∧
      ‖Complex.sqrt (floquetDeltaModel2 sigmaB gammaB g0 vm (wT h)) / (2 * sigmaB)‖ ≤ C_dB := by
    intro h hh1
    have hsq : ∀ (sJ gJ : ℝ), sJ ≠ 0 →
        ‖Complex.sqrt (floquetDeltaModel2 sJ gJ g0 vm (wT h)) / (2 * sJ)‖ ≤
          Real.sqrt (‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2‖ + |gJ| * R_w / |sJ|) := by
      intro sJ gJ hsJ
      set Δ := floquetDeltaModel2 sJ gJ g0 vm (wT h)
      have hsJc : (sJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsJ
      have hΔ_eq : Δ / (2 * (sJ : ℂ)) ^ 2 =
          (-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2 + Complex.I * gJ * wT h / sJ := by
        dsimp only [Δ]; rw [floquetDeltaModel2_def]; push_cast; field_simp; ring
      have hterm : ‖Complex.I * gJ * wT h / sJ‖ ≤ |gJ| * R_w / |sJ| := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw_bnd h hh1) (abs_nonneg _)) (abs_nonneg _)
      have h2 : ‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2 + Complex.I * gJ * wT h / sJ‖ ≤
          ‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2‖ + |gJ| * R_w / |sJ| :=
        (norm_add_le _ _).trans (add_le_add le_rfl hterm)
      have hΔ_bnd : ‖Δ‖ ≤ (2 * |sJ|) ^ 2 *
          (‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2‖ + |gJ| * R_w / |sJ|) := by
        have h1 : Δ = (2 * (sJ : ℂ)) ^ 2 *
            ((-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2 + Complex.I * gJ * wT h / sJ) := by
          rw [← hΔ_eq]; field_simp
        rw [h1, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real]
        simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left h2 (by positivity)
      have hsqrt_norm : ‖Complex.sqrt Δ‖ = Real.sqrt ‖Δ‖ := by
        have hs2 : ‖Complex.sqrt Δ‖ ^ 2 = ‖Δ‖ := by rw [← norm_pow, Complex.sq_sqrt]
        rw [← hs2, Real.sqrt_sq (norm_nonneg _)]
      have hsqrt2 : Real.sqrt ‖Δ‖ ≤ (2 * |sJ|) *
          Real.sqrt (‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2‖ + |gJ| * R_w / |sJ|) := by
        calc Real.sqrt ‖Δ‖
            ≤ Real.sqrt ((2 * |sJ|) ^ 2 *
                (‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2‖ + |gJ| * R_w / |sJ|)) :=
              Real.sqrt_le_sqrt hΔ_bnd
          _ = (2 * |sJ|) *
                Real.sqrt (‖(-((vm * g0 : ℝ) : ℂ) / (2 * sJ)) ^ 2‖ + |gJ| * R_w / |sJ|) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, hsqrt_norm]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      linarith
    exact ⟨hsq sigmaA gammaA hσA, hsq sigmaB gammaB hσB⟩
  have h0p : (0 : ℝ) ≤ |phi| := abs_nonneg phi
  have h0q : (0 : ℝ) ≤ |1 - phi| := abs_nonneg (1 - phi)
  have h0sA : (0 : ℝ) ≤ |sigmaA| := abs_nonneg sigmaA
  have h0sB : (0 : ℝ) ≤ |sigmaB| := abs_nonneg sigmaB
  have h0_2s : 0 ≤ 2 * |sigmaA| * |sigmaB| := mul_nonneg (mul_nonneg (by norm_num) h0sA) h0sB
  have h0_s2 : 0 ≤ C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2 :=
    add_nonneg (mul_nonneg hC_dA2_nn (sq_nonneg _)) (mul_nonneg hC_dB2_nn (sq_nonneg _))
  set M_arg : ℝ := max (max ‖L‖ (C_dA * |phi|)) (C_dB * |1 - phi|) + 1
  have hM_pos : 0 < M_arg :=
    add_pos_of_nonneg_of_pos (le_trans (norm_nonneg L) ((le_max_left _ _).trans (le_max_left _ _)))
      one_pos
  set h1 : ℝ := min 1 (1 / M_arg)
  have hh1_pos : 0 < h1 := lt_min one_pos (div_pos one_pos hM_pos)
  set E_cosh : ℝ := ‖L‖ ^ 6 + 3 * (C_dA * |phi|) ^ 6 +
    (1 + (C_dA * |phi|) ^ 2 / 2 + (C_dA * |phi|) ^ 4 / 24) * (C_dB * |1 - phi|) ^ 6
  set E_sinh : ℝ := (C_dA * |phi|) ^ 5 * (2 * (C_dB * |1 - phi|)) +
    ((C_dA * |phi|) + (C_dA * |phi|) ^ 3 / 6) * (C_dB * |1 - phi|) ^ 5
  set C1 : ℝ := |sigmaA| * |sigmaB| *
    (C_dA2 * |phi| ^ 2 * C_dB2 ^ 2 * |1 - phi| ^ 4 / 24 +
      C_dA2 ^ 2 * |phi| ^ 4 * C_dB2 * |1 - phi| ^ 2 / 24)
  set C2 : ℝ := (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) * |phi| * |1 - phi| *
    C_dA2 * C_dB2 * |phi| ^ 2 * |1 - phi| ^ 2 / 36
  set C3 : ℝ := |sigmaA| * |sigmaB| * C_dA2 ^ 2 * C_dB2 ^ 2 * |phi| ^ 4 * |1 - phi| ^ 4 / 288
  have hE_cosh_nn : 0 ≤ E_cosh := add_nonneg (add_nonneg (pow_nonneg (norm_nonneg _) 6)
    (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg hC_dA_nn h0p) 6)))
    (mul_nonneg (add_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (by norm_num)))
      (div_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 4) (by norm_num)))
      (pow_nonneg (mul_nonneg hC_dB_nn h0q) 6))
  have hE_sinh_nn : 0 ≤ E_sinh := add_nonneg
    (mul_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 5)
      (mul_nonneg (by norm_num) (mul_nonneg hC_dB_nn h0q)))
    (mul_nonneg (add_nonneg (mul_nonneg hC_dA_nn h0p)
      (div_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 3) (by norm_num)))
      (pow_nonneg (mul_nonneg hC_dB_nn h0q) 5))
  have hC1_nn : 0 ≤ C1 := mul_nonneg (mul_nonneg h0sA h0sB) (add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_dA2_nn (sq_nonneg _))
      (sq_nonneg _)) (pow_nonneg h0q 4)) (by norm_num))
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg h0p 4))
      hC_dB2_nn) (sq_nonneg _)) (by norm_num)))
  have hC2_nn : 0 ≤ C2 := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg h0_s2 h0p) h0q) hC_dA2_nn) hC_dB2_nn) (sq_nonneg _)) (sq_nonneg _))
    (by norm_num)
  have hC3_nn : 0 ≤ C3 := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg h0sA h0sB) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg h0p 4))
    (pow_nonneg h0q 4)) (by norm_num)
  set C_rem : ℝ := C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) * E_cosh +
    (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) * E_sinh + C_dA * C_dB * (C24 + (C1 + C2 + C3))
  set prefBnd : ℝ :=
    4 * Real.exp (‖mB‖ * |phi| + C_dB * |phi| + ‖mB‖ * |phi| + C_dB * |phi| +
      ‖mA‖ * |phi| + ‖mB‖ * |1 - phi| + |kappa|)
  set C_small : ℝ := prefBnd * C_rem
  set C_mat : ℝ := prefBnd *
    (C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) *
        (Real.exp ‖L‖ + Real.exp (C_dA * |phi|) * Real.exp (C_dB * |1 - phi|)) +
      (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) *
        Real.exp (C_dA * |phi|) * Real.exp (C_dB * |1 - phi|))
  have hpref_nn : 0 ≤ prefBnd := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hC_rem_nn : 0 ≤ C_rem := add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hC_dA_nn hC_dB_nn) h0_2s) hE_cosh_nn)
    (mul_nonneg h0_s2 hE_sinh_nn))
    (mul_nonneg (mul_nonneg hC_dA_nn hC_dB_nn)
      (add_nonneg hC24_nn (add_nonneg (add_nonneg hC1_nn hC2_nn) hC3_nn)))
  have hC_small_nn : 0 ≤ C_small := mul_nonneg hpref_nn hC_rem_nn
  have hC_mat_nn : 0 ≤ C_mat := mul_nonneg hpref_nn (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hC_dA_nn hC_dB_nn) h0_2s)
      (add_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))
    (mul_nonneg (mul_nonneg h0_s2 (Real.exp_pos _).le) (Real.exp_pos _).le))
  set C_tot : ℝ := max C_small (C_mat / h1 ^ p)
  refine ⟨C_tot, le_trans hC_small_nn (le_max_left _ _), fun h hh_one ↦ ?_⟩
  obtain ⟨hdA_le, hdB_le⟩ := hd_bnd h hh_one
  set dA : ℂ := Complex.sqrt (floquetDeltaModel2 sigmaA gammaA g0 vm (wT h)) / (2 * sigmaA)
  set dB : ℂ := Complex.sqrt (floquetDeltaModel2 sigmaB gammaB g0 vm (wT h)) / (2 * sigmaB)
  have hdA_sq : dA ^ 2 = mA ^ 2 + Complex.I * gammaA * wT h / sigmaA := by
    have hσAc : (sigmaA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσA
    dsimp only [dA, mA]; rw [div_pow, Complex.sq_sqrt, floquetDeltaModel2_def]; push_cast
    field_simp; ring
  have hdB_sq : dB ^ 2 = mB ^ 2 + Complex.I * gammaB * wT h / sigmaB := by
    have hσBc : (sigmaB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσB
    dsimp only [dB, mB]; rw [div_pow, Complex.sq_sqrt, floquetDeltaModel2_def]; push_cast
    field_simp; ring
  have hdA2_le : ‖dA ^ 2‖ ≤ C_dA2 := by
    rw [hdA_sq]
    have ht : ‖Complex.I * gammaA * wT h / sigmaA‖ ≤ |gammaA| * R_w / |sigmaA| := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw_bnd h hh_one) (abs_nonneg _)) (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add le_rfl ht)
  have hdB2_le : ‖dB ^ 2‖ ≤ C_dB2 := by
    rw [hdB_sq]
    have ht : ‖Complex.I * gammaB * wT h / sigmaB‖ ≤ |gammaB| * R_w / |sigmaB| := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw_bnd h hh_one) (abs_nonneg _)) (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add le_rfl ht)
  have hpref : ‖4 * Complex.exp ((mB + dB) * phi * h) * Complex.exp ((mB - dB) * phi * h) *
      Complex.exp (mA * phi * h) * Complex.exp (mB * (1 - phi) * h) *
      Complex.exp (-Complex.I * kappa * h)‖ ≤ prefBnd := by
    have hre_le : ∀ z : ℂ, z.re ≤ ‖z‖ := Complex.re_le_norm
    have h1_le : ((mB + dB) * phi * h).re ≤ ‖mB‖ * |phi| + C_dB * |phi| := by
      refine (hre_le _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc ‖mB + dB‖ * |phi| * |h| ≤ (‖mB‖ + C_dB) * |phi| * 1 := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add le_rfl hdB_le)
        _ = ‖mB‖ * |phi| + C_dB * |phi| := by ring
    have h2_le : ((mB - dB) * phi * h).re ≤ ‖mB‖ * |phi| + C_dB * |phi| := by
      refine (hre_le _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc ‖mB - dB‖ * |phi| * |h| ≤ (‖mB‖ + C_dB) * |phi| * 1 := by
            gcongr; exact (norm_sub_le _ _).trans (add_le_add le_rfl hdB_le)
        _ = ‖mB‖ * |phi| + C_dB * |phi| := by ring
    have h3_le : (mA * phi * h).re ≤ ‖mA‖ * |phi| := by
      refine (hre_le _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc ‖mA‖ * |phi| * |h| ≤ ‖mA‖ * |phi| * 1 := by gcongr
        _ = _ := mul_one _
    have h4_le : (mB * (1 - (phi : ℂ)) * h).re ≤ ‖mB‖ * |1 - phi| := by
      refine (hre_le _).trans ?_
      rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc ‖mB‖ * |1 - phi| * |h| ≤ ‖mB‖ * |1 - phi| * 1 := by gcongr
        _ = _ := mul_one _
    have h5_le : (-Complex.I * kappa * h).re ≤ |kappa| := by
      refine (hre_le _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |kappa| * |h| ≤ |kappa| * 1 := by gcongr
        _ = _ := mul_one _
    have hpref_norm :
        ‖4 * Complex.exp ((mB + dB) * phi * h) * Complex.exp ((mB - dB) * phi * h) *
          Complex.exp (mA * phi * h) * Complex.exp (mB * (1 - phi) * h) *
          Complex.exp (-Complex.I * kappa * h)‖ =
        4 * (Real.exp ((mB + dB) * phi * h).re * Real.exp ((mB - dB) * phi * h).re *
          Real.exp (mA * phi * h).re * Real.exp (mB * (1 - phi) * h).re *
          Real.exp (-Complex.I * kappa * h).re) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
      ring
    rw [hpref_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h1_le, h2_le, h3_le, h4_le, h5_le])
  by_cases hh1 : |h| ≤ h1
  · have hM_h : M_arg * |h| ≤ 1 := by
      calc M_arg * |h| ≤ M_arg * (1 / M_arg) :=
            mul_le_mul_of_nonneg_left (hh1.trans (min_le_right _ _)) hM_pos.le
        _ = 1 := mul_div_cancel₀ 1 hM_pos.ne'
    have hh6_lep : |h| ^ 6 ≤ |h| ^ p := pow_le_pow_of_le_one (abs_nonneg h) hh_one hp_le
    set zL : ℂ := L * h
    set zA : ℂ := dA * phi * h
    set zB : ℂ := dB * (1 - phi) * h
    have hzL_n : ‖zL‖ ≤ ‖L‖ * |h| := by
      rw [show zL = L * h from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hzA_n : ‖zA‖ ≤ C_dA * |phi| * |h| := by
      rw [show zA = dA * phi * h from rfl, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdA_le h0p) (abs_nonneg h)
    have hzB_n : ‖zB‖ ≤ C_dB * |1 - phi| * |h| := by
      rw [show zB = dB * ((1 - phi : ℝ) : ℂ) * h from by push_cast; rfl, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdB_le h0q) (abs_nonneg h)
    have hL_le : ‖zL‖ ≤ 1 := hzL_n.trans ((mul_le_mul_of_nonneg_right
      ((le_max_left ‖L‖ (C_dA * |phi|)).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right zero_le_one))) (abs_nonneg h)).trans hM_h)
    have hwA_le : ‖zA‖ ≤ 1 := hzA_n.trans ((mul_le_mul_of_nonneg_right
      ((le_max_right ‖L‖ (C_dA * |phi|)).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right zero_le_one))) (abs_nonneg h)).trans hM_h)
    have hwB_le : ‖zB‖ ≤ 1 := hzB_n.trans ((mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg h)).trans hM_h)
    have hsplit :
        dA * dB * 2 * sigmaA * sigmaB * (Complex.cosh zL - Complex.cosh zA * Complex.cosh zB) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) * Complex.sinh zA * Complex.sinh zB =
        (dA * dB * 2 * sigmaA * sigmaB * ((Complex.cosh zL - pCosh4 zL) -
          ((Complex.cosh zA - pCosh4 zA) * Complex.cosh zB +
            pCosh4 zA * (Complex.cosh zB - pCosh4 zB))) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) *
            ((Complex.sinh zA - pSinh3 zA) * Complex.sinh zB +
              pSinh3 zA * (Complex.sinh zB - pSinh3 zB))) +
        (dA * dB * 2 * sigmaA * sigmaB * (pCosh4 zL - pCosh4 zA * pCosh4 zB) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) * pSinh3 zA * pSinh3 zB) := by ring
    have hpCA_le : ‖pCosh4 zA‖ ≤ 1 + (C_dA * |phi|) ^ 2 / 2 + (C_dA * |phi|) ^ 4 / 24 := by
      have hzA1 : ‖zA‖ ≤ C_dA * |phi| :=
        hzA_n.trans (mul_le_of_le_one_right (mul_nonneg hC_dA_nn h0p) hh_one)
      have h1 : ‖pCosh4 zA‖ ≤ 1 + ‖zA‖ ^ 2 / 2 + ‖zA‖ ^ 4 / 24 := by
        rw [pCosh4]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (by simp) ?_)) ?_) <;>
          rw [norm_div, norm_pow, Complex.norm_ofNat]
      exact h1.trans (add_le_add (add_le_add le_rfl
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzA1 2) (by norm_num)))
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzA1 4) (by norm_num)))
    have hpSA_le : ‖pSinh3 zA‖ ≤ ((C_dA * |phi|) + (C_dA * |phi|) ^ 3 / 6) * |h| := by
      have h1 : ‖pSinh3 zA‖ ≤ ‖zA‖ + ‖zA‖ ^ 3 / 6 := by
        rw [pSinh3]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_div, norm_pow, Complex.norm_ofNat]
      have hh2 : |h| ^ 2 ≤ 1 := by rw [sq_abs]; exact (sq_le_one_iff_abs_le_one h).mpr hh_one
      calc ‖pSinh3 zA‖ ≤ ‖zA‖ + ‖zA‖ ^ 3 / 6 := h1
        _ ≤ (C_dA * |phi| * |h|) + (C_dA * |phi| * |h|) ^ 3 / 6 :=
            add_le_add hzA_n (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hzA_n 3) (by norm_num))
        _ = (C_dA * |phi|) * |h| + (C_dA * |phi|) ^ 3 / 6 * (|h| ^ 2 * |h|) := by ring
        _ ≤ (C_dA * |phi|) * |h| + (C_dA * |phi|) ^ 3 / 6 * (1 * |h|) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hh2 (abs_nonneg h))
              (div_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 3) (by norm_num)))
        _ = _ := by ring
    have hterm1 : ‖dA * dB * 2 * sigmaA * sigmaB * ((Complex.cosh zL - pCosh4 zL) -
        ((Complex.cosh zA - pCosh4 zA) * Complex.cosh zB +
          pCosh4 zA * (Complex.cosh zB - pCosh4 zB)))‖ ≤
        C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) * E_cosh * |h| ^ p := by
      have hcL : ‖Complex.cosh zL - pCosh4 zL‖ ≤ ‖L‖ ^ 6 * |h| ^ 6 :=
        (norm_cosh_sub_pCosh4_le hL_le).trans (by
          calc ‖zL‖ ^ 6 ≤ (‖L‖ * |h|) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hzL_n 6
            _ = ‖L‖ ^ 6 * |h| ^ 6 := by ring)
      have hcA : ‖Complex.cosh zA - pCosh4 zA‖ ≤ (C_dA * |phi|) ^ 6 * |h| ^ 6 :=
        (norm_cosh_sub_pCosh4_le hwA_le).trans (by
          calc ‖zA‖ ^ 6 ≤ (C_dA * |phi| * |h|) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hzA_n 6
            _ = (C_dA * |phi|) ^ 6 * |h| ^ 6 := by ring)
      have hcB : ‖Complex.cosh zB - pCosh4 zB‖ ≤ (C_dB * |1 - phi|) ^ 6 * |h| ^ 6 :=
        (norm_cosh_sub_pCosh4_le hwB_le).trans (by
          calc ‖zB‖ ^ 6 ≤ (C_dB * |1 - phi| * |h|) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hzB_n 6
            _ = (C_dB * |1 - phi|) ^ 6 * |h| ^ 6 := by ring)
      have hsub : ‖(Complex.cosh zL - pCosh4 zL) -
          ((Complex.cosh zA - pCosh4 zA) * Complex.cosh zB +
            pCosh4 zA * (Complex.cosh zB - pCosh4 zB))‖ ≤ E_cosh * |h| ^ 6 := by
        refine (norm_sub_le _ _).trans ((add_le_add hcL (norm_add_le _ _)).trans ?_)
        rw [norm_mul, norm_mul]
        have h1 : ‖Complex.cosh zA - pCosh4 zA‖ * ‖Complex.cosh zB‖ ≤
            3 * (C_dA * |phi|) ^ 6 * |h| ^ 6 := by
          calc _ ≤ ((C_dA * |phi|) ^ 6 * |h| ^ 6) * 3 :=
                mul_le_mul hcA (norm_cosh_le_three hwB_le) (norm_nonneg _)
                  (mul_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 6)
                    (pow_nonneg (abs_nonneg _) 6))
            _ = _ := by ring
        have h2 : ‖pCosh4 zA‖ * ‖Complex.cosh zB - pCosh4 zB‖ ≤
            (1 + (C_dA * |phi|) ^ 2 / 2 + (C_dA * |phi|) ^ 4 / 24) *
              (C_dB * |1 - phi|) ^ 6 * |h| ^ 6 := by
          calc _ ≤ (1 + (C_dA * |phi|) ^ 2 / 2 + (C_dA * |phi|) ^ 4 / 24) *
                  ((C_dB * |1 - phi|) ^ 6 * |h| ^ 6) :=
                mul_le_mul hpCA_le hcB (norm_nonneg _)
                  (add_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (by norm_num)))
                    (div_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 4) (by norm_num)))
            _ = _ := by ring
        calc _ ≤ ‖L‖ ^ 6 * |h| ^ 6 +
              (3 * (C_dA * |phi|) ^ 6 * |h| ^ 6 +
                (1 + (C_dA * |phi|) ^ 2 / 2 + (C_dA * |phi|) ^ 4 / 24) *
                  (C_dB * |1 - phi|) ^ 6 * |h| ^ 6) := add_le_add le_rfl (add_le_add h1 h2)
          _ = E_cosh * |h| ^ 6 := by dsimp only [E_cosh]; ring
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcoef : ‖dA‖ * ‖dB‖ * 2 * |sigmaA| * |sigmaB| ≤
          C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) := by
        have hm := mul_le_mul hdA_le hdB_le (norm_nonneg _) hC_dA_nn
        calc _ = (‖dA‖ * ‖dB‖) * (2 * |sigmaA| * |sigmaB|) := by ring
          _ ≤ (C_dA * C_dB) * (2 * |sigmaA| * |sigmaB|) := mul_le_mul_of_nonneg_right hm h0_2s
          _ = _ := by ring
      calc _ ≤ (C_dA * C_dB * (2 * |sigmaA| * |sigmaB|)) * (E_cosh * |h| ^ 6) :=
            mul_le_mul hcoef hsub (norm_nonneg _) (mul_nonneg (mul_nonneg hC_dA_nn hC_dB_nn) h0_2s)
        _ = (C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) * E_cosh) * |h| ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh6_lep
            (mul_nonneg (mul_nonneg (mul_nonneg hC_dA_nn hC_dB_nn) h0_2s) hE_cosh_nn)
    have hterm2 : ‖(dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) *
        ((Complex.sinh zA - pSinh3 zA) * Complex.sinh zB +
          pSinh3 zA * (Complex.sinh zB - pSinh3 zB))‖ ≤
        (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) * E_sinh * |h| ^ p := by
      have hsA : ‖Complex.sinh zA - pSinh3 zA‖ ≤ (C_dA * |phi|) ^ 5 * |h| ^ 5 :=
        (norm_sinh_sub_pSinh3_le hwA_le).trans (by
          calc ‖zA‖ ^ 5 ≤ (C_dA * |phi| * |h|) ^ 5 := pow_le_pow_left₀ (norm_nonneg _) hzA_n 5
            _ = (C_dA * |phi|) ^ 5 * |h| ^ 5 := by ring)
      have hsB : ‖Complex.sinh zB - pSinh3 zB‖ ≤ (C_dB * |1 - phi|) ^ 5 * |h| ^ 5 :=
        (norm_sinh_sub_pSinh3_le hwB_le).trans (by
          calc ‖zB‖ ^ 5 ≤ (C_dB * |1 - phi| * |h|) ^ 5 := pow_le_pow_left₀ (norm_nonneg _) hzB_n 5
            _ = (C_dB * |1 - phi|) ^ 5 * |h| ^ 5 := by ring)
      have hsBn : ‖Complex.sinh zB‖ ≤ 2 * (C_dB * |1 - phi|) * |h| := by
        calc ‖Complex.sinh zB‖ ≤ 2 * ‖zB‖ := norm_sinh_le_two_mul hwB_le
          _ ≤ 2 * (C_dB * |1 - phi| * |h|) := mul_le_mul_of_nonneg_left hzB_n (by norm_num)
          _ = _ := by ring
      have hcof : ‖dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2‖ ≤
          C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; refine mul_le_mul hdA2_le ?_ (norm_nonneg _) hC_dA2_nn
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul]; refine mul_le_mul hdB2_le ?_ (norm_nonneg _) hC_dB2_nn
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hprod : ‖(Complex.sinh zA - pSinh3 zA) * Complex.sinh zB +
          pSinh3 zA * (Complex.sinh zB - pSinh3 zB)‖ ≤ E_sinh * |h| ^ 6 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 : ‖Complex.sinh zA - pSinh3 zA‖ * ‖Complex.sinh zB‖ ≤
            (C_dA * |phi|) ^ 5 * (2 * (C_dB * |1 - phi|)) * |h| ^ 6 := by
          calc _ ≤ ((C_dA * |phi|) ^ 5 * |h| ^ 5) * (2 * (C_dB * |1 - phi|) * |h|) :=
                mul_le_mul hsA hsBn (norm_nonneg _)
                  (mul_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 5)
                    (pow_nonneg (abs_nonneg _) 5))
            _ = _ := by ring
        have h2 : ‖pSinh3 zA‖ * ‖Complex.sinh zB - pSinh3 zB‖ ≤
            ((C_dA * |phi|) + (C_dA * |phi|) ^ 3 / 6) * (C_dB * |1 - phi|) ^ 5 * |h| ^ 6 := by
          calc _ ≤ (((C_dA * |phi|) + (C_dA * |phi|) ^ 3 / 6) * |h|) *
                  ((C_dB * |1 - phi|) ^ 5 * |h| ^ 5) :=
                mul_le_mul hpSA_le hsB (norm_nonneg _) (mul_nonneg
                  (add_nonneg (mul_nonneg hC_dA_nn h0p)
                    (div_nonneg (pow_nonneg (mul_nonneg hC_dA_nn h0p) 3) (by norm_num)))
                  (abs_nonneg _))
            _ = _ := by ring
        calc _ ≤ (C_dA * |phi|) ^ 5 * (2 * (C_dB * |1 - phi|)) * |h| ^ 6 +
              ((C_dA * |phi|) + (C_dA * |phi|) ^ 3 / 6) * (C_dB * |1 - phi|) ^ 5 * |h| ^ 6 :=
            add_le_add h1 h2
          _ = E_sinh * |h| ^ 6 := by dsimp only [E_sinh]; ring
      rw [norm_mul]
      calc _ ≤ (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) * (E_sinh * |h| ^ 6) :=
            mul_le_mul hcof hprod (norm_nonneg _) h0_s2
        _ = (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) * E_sinh * |h| ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh6_lep (mul_nonneg h0_s2 hE_sinh_nn)
    have hterm3 :
        ‖dA * dB * 2 * sigmaA * sigmaB * (pCosh4 zL - pCosh4 zA * pCosh4 zB) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) * pSinh3 zA * pSinh3 zB‖ ≤
        C_dA * C_dB * (C24 + (C1 + C2 + C3)) * |h| ^ p := by
      have hdecomp := floquet_poly_bracket_decomp sigmaA sigmaB gammaA gammaB vm phi h kappa dA dB
        (wT h) hdA_sq hdB_sq
      change dA * dB * 2 * sigmaA * sigmaB * (pCosh4 zL - pCosh4 zA * pCosh4 zB) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) * pSinh3 zA * pSinh3 zB = _ at hdecomp
      rw [hdecomp, norm_mul, norm_mul]
      set dA2 : ℂ := mA ^ 2 + Complex.I * gammaA * wT h / sigmaA
      set dB2 : ℂ := mB ^ 2 + Complex.I * gammaB * wT h / sigmaB
      have hdA2' : ‖dA2‖ ≤ C_dA2 := by simpa [dA2, ← hdA_sq] using hdA2_le
      have hdB2' : ‖dB2‖ ≤ C_dB2 := by simpa [dB2, ← hdB_sq] using hdB2_le
      have hphi_c : ‖(phi : ℂ)‖ = |phi| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hq_c : ‖((1 - phi : ℝ) : ℂ)‖ = |1 - phi| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hsA_c : ‖(sigmaA : ℂ)‖ = |sigmaA| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hsB_c : ‖(sigmaB : ℂ)‖ = |sigmaB| := by rw [Complex.norm_real, Real.norm_eq_abs]
      set T1 : ℂ := -(sigmaA * sigmaB *
        (dA2 * (phi : ℂ) ^ 2 * dB2 ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 4 / 24 +
          dA2 ^ 2 * (phi : ℂ) ^ 4 * dB2 * ((1 - phi : ℝ) : ℂ) ^ 2 / 24))
      set T2 : ℂ := (dA2 * sigmaA ^ 2 + dB2 * sigmaB ^ 2) * phi * (1 - phi) *
        dA2 * dB2 * (phi : ℂ) ^ 2 * ((1 - phi : ℝ) : ℂ) ^ 2 / 36
      set T3 : ℂ := (h : ℂ) ^ 2 * sigmaA * sigmaB *
        dA2 ^ 2 * dB2 ^ 2 * (phi : ℂ) ^ 4 * ((1 - phi : ℝ) : ℂ) ^ 4 / 288
      have hT1_le : ‖T1‖ ≤ C1 := by
        dsimp only [T1, C1]; rw [norm_neg, norm_mul, norm_mul, hsA_c, hsB_c]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (mul_nonneg h0sA h0sB) <;>
          simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, hphi_c, hq_c] <;> gcongr
      have hT2_le : ‖T2‖ ≤ C2 := by
        dsimp only [T2, C2]
        have hc1 : ‖dA2 * (sigmaA : ℂ) ^ 2 + dB2 * (sigmaB : ℂ) ^ 2‖ ≤
            C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            simp only [norm_mul, norm_pow, hsA_c, hsB_c] <;> gcongr
        have hq' : ‖(1 : ℂ) - phi‖ = |1 - phi| := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, hphi_c, hq', hq_c]; gcongr
      have hT3_le : ‖T3‖ ≤ C3 := by
        dsimp only [T3, C3]
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, hphi_c, hq_c, hsA_c, hsB_c]
        have hh2 : |h| ^ 2 ≤ 1 := by rw [sq_abs]; exact (sq_le_one_iff_abs_le_one h).mpr hh_one
        calc |h| ^ 2 * |sigmaA| * |sigmaB| * ‖dA2‖ ^ 2 * ‖dB2‖ ^ 2 * |phi| ^ 4 *
              |1 - phi| ^ 4 / 288
            ≤ 1 * |sigmaA| * |sigmaB| * C_dA2 ^ 2 * C_dB2 ^ 2 * |phi| ^ 4 *
                |1 - phi| ^ 4 / 288 := by gcongr
          _ = _ := by ring
      have h6_bnd : ‖(h : ℂ) ^ 6 * (T1 - T2 - T3)‖ ≤ (C1 + C2 + C3) * |h| ^ p := by
        have h123 : ‖T1 - T2 - T3‖ ≤ C1 + C2 + C3 := (norm_sub_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add hT1_le hT2_le)) hT3_le)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm (|h| ^ 6)]
        exact (mul_le_mul_of_nonneg_right h123 (pow_nonneg (abs_nonneg h) 6)).trans
          (mul_le_mul_of_nonneg_left hh6_lep (add_nonneg (add_nonneg hC1_nn hC2_nn) hC3_nn))
      have hsum_246 :
          ‖brPolyCoeff2 sigmaA sigmaB gammaA gammaB vm phi kappa (wT h) * (h : ℂ) ^ 2 +
            brPolyCoeff4 sigmaA sigmaB gammaA gammaB vm phi kappa (wT h) * (h : ℂ) ^ 4 +
            (h : ℂ) ^ 6 * (T1 - T2 - T3)‖ ≤ (C24 + (C1 + C2 + C3)) * |h| ^ p := by
        calc ‖_ + _‖
            ≤ ‖brPolyCoeff2 sigmaA sigmaB gammaA gammaB vm phi kappa (wT h) * (h : ℂ) ^ 2 +
                  brPolyCoeff4 sigmaA sigmaB gammaA gammaB vm phi kappa (wT h) * (h : ℂ) ^ 4‖ +
                ‖(h : ℂ) ^ 6 * (T1 - T2 - T3)‖ := norm_add_le _ _
          _ ≤ C24 * |h| ^ p + (C1 + C2 + C3) * |h| ^ p := add_le_add (h24_bnd h hh_one) h6_bnd
          _ = (C24 + (C1 + C2 + C3)) * |h| ^ p := by ring
      calc ‖dA‖ * ‖dB‖ * ‖_ + (h : ℂ) ^ 6 * (T1 - T2 - T3)‖
          ≤ C_dA * C_dB * ((C24 + (C1 + C2 + C3)) * |h| ^ p) :=
            mul_le_mul (mul_le_mul hdA_le hdB_le (norm_nonneg _) hC_dA_nn)
              hsum_246 (norm_nonneg _) (mul_nonneg hC_dA_nn hC_dB_nn)
        _ = C_dA * C_dB * (C24 + (C1 + C2 + C3)) * |h| ^ p := by ring
    rw [det_floquetMatrixModel2_cosh_sinh hσA hσB, norm_mul]
    have hbr_bnd :
        ‖dA * dB * 2 * sigmaA * sigmaB * (Complex.cosh zL - Complex.cosh zA * Complex.cosh zB) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) * Complex.sinh zA * Complex.sinh zB‖ ≤
          C_rem * |h| ^ p := by
      have h12 :
          ‖dA * dB * 2 * sigmaA * sigmaB * ((Complex.cosh zL - pCosh4 zL) -
            ((Complex.cosh zA - pCosh4 zA) * Complex.cosh zB +
              pCosh4 zA * (Complex.cosh zB - pCosh4 zB))) -
            (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) *
              ((Complex.sinh zA - pSinh3 zA) * Complex.sinh zB +
                pSinh3 zA * (Complex.sinh zB - pSinh3 zB))‖ ≤
          (C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) * E_cosh +
            (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) * E_sinh) * |h| ^ p := by
        calc ‖_ - _‖
            ≤ ‖dA * dB * 2 * sigmaA * sigmaB * ((Complex.cosh zL - pCosh4 zL) -
                ((Complex.cosh zA - pCosh4 zA) * Complex.cosh zB +
                  pCosh4 zA * (Complex.cosh zB - pCosh4 zB)))‖ +
              ‖(dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) *
                ((Complex.sinh zA - pSinh3 zA) * Complex.sinh zB +
                  pSinh3 zA * (Complex.sinh zB - pSinh3 zB))‖ := norm_sub_le _ _
          _ ≤ _ + _ := add_le_add hterm1 hterm2
          _ = _ := by ring
      calc ‖_‖
          ≤ _ + _ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ _ + _ := add_le_add h12 hterm3
        _ = C_rem * |h| ^ p := by dsimp only [C_rem]; ring
    calc ‖4 * Complex.exp ((mB + dB) * phi * h) * Complex.exp ((mB - dB) * phi * h) *
          Complex.exp (mA * phi * h) * Complex.exp (mB * (1 - phi) * h) *
          Complex.exp (-Complex.I * kappa * h)‖ *
          ‖dA * dB * 2 * sigmaA * sigmaB *
            (Complex.cosh zL - Complex.cosh zA * Complex.cosh zB) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) * Complex.sinh zA * Complex.sinh zB‖
        ≤ prefBnd * (C_rem * |h| ^ p) := mul_le_mul hpref hbr_bnd (norm_nonneg _) hpref_nn
      _ = C_small * |h| ^ p := by ring
      _ ≤ C_tot * |h| ^ p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg h) p)
  · have hh1_lt : h1 < |h| := lt_of_not_ge hh1
    have hzL_R : ‖L * h‖ ≤ ‖L‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left hh_one (norm_nonneg L)
    have hzA_R : ‖dA * phi * h‖ ≤ C_dA * |phi| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc ‖dA‖ * |phi| * |h| ≤ (C_dA * |phi|) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdA_le h0p) hh_one (abs_nonneg h)
              (mul_nonneg hC_dA_nn h0p)
        _ = _ := mul_one _
    have hzB_R : ‖dB * (1 - (phi : ℂ)) * h‖ ≤ C_dB * |1 - phi| := by
      rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc ‖dB‖ * |1 - phi| * |h| ≤ (C_dB * |1 - phi|) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdB_le h0q) hh_one (abs_nonneg h)
              (mul_nonneg hC_dB_nn h0q)
        _ = _ := mul_one _
    have hbr_mat : ‖dA * dB * 2 * sigmaA * sigmaB *
          (Complex.cosh (L * h) -
            Complex.cosh (dA * phi * h) * Complex.cosh (dB * (1 - phi) * h)) -
          (dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2) *
            Complex.sinh (dA * phi * h) * Complex.sinh (dB * (1 - phi) * h)‖ ≤
        C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) *
            (Real.exp ‖L‖ + Real.exp (C_dA * |phi|) * Real.exp (C_dB * |1 - phi|)) +
          (C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2) *
            Real.exp (C_dA * |phi|) * Real.exp (C_dB * |1 - phi|) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hc1 : ‖dA‖ * ‖dB‖ * 2 * |sigmaA| * |sigmaB| ≤
            C_dA * C_dB * (2 * |sigmaA| * |sigmaB|) := by
          have hm := mul_le_mul hdA_le hdB_le (norm_nonneg _) hC_dA_nn
          calc ‖dA‖ * ‖dB‖ * 2 * |sigmaA| * |sigmaB|
              = (‖dA‖ * ‖dB‖) * (2 * |sigmaA| * |sigmaB|) := by ring
            _ ≤ (C_dA * C_dB) * (2 * |sigmaA| * |sigmaB|) := mul_le_mul_of_nonneg_right hm h0_2s
            _ = _ := by ring
        have hc2 : ‖Complex.cosh (L * h) -
              Complex.cosh (dA * phi * h) * Complex.cosh (dB * (1 - phi) * h)‖ ≤
            Real.exp ‖L‖ + Real.exp (C_dA * |phi|) * Real.exp (C_dB * |1 - phi|) := by
          refine (norm_sub_le _ _).trans (add_le_add (norm_cosh_le_exp hzL_R) ?_)
          rw [norm_mul]
          exact mul_le_mul (norm_cosh_le_exp hzA_R) (norm_cosh_le_exp hzB_R)
            (norm_nonneg _) (Real.exp_pos _).le
        exact mul_le_mul hc1 hc2 (norm_nonneg _) (mul_nonneg (mul_nonneg hC_dA_nn hC_dB_nn) h0_2s)
      · rw [norm_mul, norm_mul]
        have hcof : ‖dA ^ 2 * sigmaA ^ 2 + dB ^ 2 * sigmaB ^ 2‖ ≤
            C_dA2 * |sigmaA| ^ 2 + C_dB2 * |sigmaB| ^ 2 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; refine mul_le_mul hdA2_le ?_ (norm_nonneg _) hC_dA2_nn
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul]; refine mul_le_mul hdB2_le ?_ (norm_nonneg _) hC_dB2_nn
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul hcof (norm_sinh_le_exp hzA_R) (norm_nonneg _) h0_s2)
          (norm_sinh_le_exp hzB_R) (norm_nonneg _) (mul_nonneg h0_s2 (Real.exp_pos _).le)
    have hdet_bnd : ‖(floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h kappa
        (wT h)).det‖ ≤ C_mat := by
      rw [det_floquetMatrixModel2_cosh_sinh hσA hσB, norm_mul]
      exact mul_le_mul hpref hbr_mat (norm_nonneg _) hpref_nn
    have hpow : h1 ^ p ≤ |h| ^ p := pow_le_pow_left₀ hh1_pos.le hh1_lt.le p
    have hdiv_le : C_mat ≤ (C_mat / h1 ^ p) * |h| ^ p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hh1_pos p)]
      exact mul_le_mul_of_nonneg_left hpow hC_mat_nn
    exact hdet_bnd.trans (hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (abs_nonneg h) p)))

end FloquetFactorization

end Papers.arxiv_2407_08456
