module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.DielectricFourierForce

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Section 3.4 (Part 2): Decoupled $\mathcal{O}(M + N)$ Force Formula and Dielectric RBE2D Variance

This module completes Section 3.4 of `arXiv:2405.06333v1` (`new.tex:716--765`):
1. Precomputed parity sums $Y_{\mathrm{odd}}(k_z)$ and $Y_{\mathrm{even}}(k_z)$ (`new.tex:740`),
   machine-checked counterexample `rhorhoMGradLiteral56_ne_rhorhoMGrad` refuting the swapped
   $\bm{k}$/$\widehat{\bm{k}}$ parity brackets in literal Eq. (3.26) (`\label{eq::56}`,
   `new.tex:737`), and the repaired $\mathcal{O}(M + N)$ decoupled identity
   `rhorhoMGrad_eq_decoupled`.
2. Importance-sampled dielectric force estimator $\bm{F}_{\mathrm{Fourier}}^{\mathrm{c}, *}$
   (Eq. 3.23 `\label{eq::important}`, `new.tex:719`) and **unbiasedness + $\mathcal{O}(1/P)$
   variance identity** (`thm_dielectric_rbe_unbiased_and_variance`, `new.tex:763--764`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory ProbabilityTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

/-! ### 3. Decoupled $\mathcal{O}(M + N)$ formula Eq. (3.26) and errata -/

/-- Odd-reflection vertical phase sum $Y_{\mathrm{odd}}(k_z)$ (`new.tex:740`). -/
def dielectricYOdd (H γtop γbot : ℝ) (M : ℕ) (kz : ℝ) : ℂ :=
  ∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
    ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
        Complex.exp (Complex.I * (kz : ℂ) * (((m + 1 + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) +
      (imageFactorMinus γtop γbot (m + 1) : ℂ) *
        Complex.exp (-Complex.I * (kz : ℂ) * ((m : ℝ) : ℂ) * (H : ℂ)))

/-- Even-reflection vertical phase sum $Y_{\mathrm{even}}(k_z)$ (`new.tex:740`). -/
def dielectricYEven (H γtop γbot : ℝ) (M : ℕ) (kz : ℝ) : ℂ :=
  ∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
    ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
        Complex.exp (Complex.I * (kz : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) +
      (imageFactorMinus γtop γbot (m + 1) : ℂ) *
        Complex.exp (-Complex.I * (kz : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)))

/-- Literal decoupled expression printed in Eq. (3.26) (`\label{eq::56}`, `new.tex:735--738`),
where $\overline{Y_{\mathrm{odd}}}$ and $\overline{Y_{\mathrm{even}}}$ are swapped between $\bm{k}$
and $\widehat{\bm{k}}$. -/
def rhorhoMGradLiteral56 (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  let kz := coordZ k
  (q i *
    (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
      ∑ j, (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) *
        (1 + Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ (r j) : ℂ)) *
          dielectricYOdd H γtop γbot M kz + dielectricYEven H γtop γbot M kz)).im) • k +
  (q i *
    (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
      (1 + Complex.exp (2 * Complex.I * (kz : ℂ) * (coordZ (r i) : ℂ)) *
        starRingEnd ℂ (dielectricYOdd H γtop γbot M kz)) *
      structureFactor k q r).im) • k +
  (q i *
    (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
      starRingEnd ℂ (dielectricYEven H γtop γbot M kz) *
      structureFactor k q r).im) • reflectZ k

/-- **Counterexample to literal Eq. (3.26)** (`\label{eq::56}`, `new.tex:737`): at $H = 1, M = 1,
L_x = L_y = 1, L_z = 3 > (M + 1) H = 2$, $\gamma_{\mathrm{top}} = 1/2, \gamma_{\mathrm{bot}} = 0$,
and wavevector $n = (0, 0, 3)$ ($\bm{k} = (0, 0, 2\pi)$), the swapped expression
`rhorhoMGradLiteral56` strictly disagrees with the exact gradient `rhorhoMGrad` of Eq. (3.22). -/
theorem rhorhoMGradLiteral56_ne_rhorhoMGrad :
    let H : ℝ := 1
    let Lx : ℝ := 1
    let Ly : ℝ := 1
    let Lz : ℝ := 3
    let γtop : ℝ := 1 / 2
    let γbot : ℝ := 0
    let M : ℕ := 1
    let q : Fin 2 → ℝ := ![1, -1]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![vec3 0 0 (1 / 4), vec3 0 0 (1 / 2)]
    let k := recipVec3D Lx Ly Lz (0, 0, 3)
    0 < Lx ∧ 0 < Ly ∧ 0 < H ∧ ((M : ℝ) + 1) * H < Lz ∧ |γtop| ≤ 1 ∧ |γbot| ≤ 1 ∧
    IsChargeNeutral q ∧ InOpenSlab H r ∧ PairwiseDistinctMod2D Lx Ly r ∧
    rhorhoMGradLiteral56 k H γtop γbot M q r 0 ≠ rhorhoMGrad k H γtop γbot M q r 0 := by
  intro H Lx Ly Lz γtop γbot M q r k
  have hLx : 0 < Lx := by norm_num
  have hLy : 0 < Ly := by norm_num
  have hH : 0 < H := by norm_num
  have hMLz : ((M : ℝ) + 1) * H < Lz := by norm_num [M, H, Lz]
  have hq : IsChargeNeutral q := by rw [isChargeNeutral_iff, Fin.sum_univ_two]; simp [q]
  have hr_open : InOpenSlab H r := by
    rw [inOpenSlab_iff]; intro i; fin_cases i <;> constructor <;> simp [r, H] <;> norm_num
  have hr_dist : PairwiseDistinctMod2D Lx Ly r := by
    rw [pairwiseDistinctMod2D_iff]
    intro i j n hne h0
    rcases eq_or_ne i j with rfl | hij
    · have hn0 : n ≠ 0 := fun hn ↦ hne ⟨rfl, hn⟩
      have hsh : latticeShift2D Lx Ly n = 0 := by simpa using h0
      have hx : (n.1 : ℝ) * Lx = 0 := by simpa using congrArg coordX hsh
      have hy : (n.2 : ℝ) * Ly = 0 := by simpa using congrArg coordY hsh
      exact hn0 (Prod.ext
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hLx.ne'))
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hLy.ne')))
    · have hz : coordZ (r i - r j + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      fin_cases i <;> fin_cases j <;> simp [r] at hij hz <;> norm_num at hz
  refine ⟨hLx, hLy, hH, hMLz, by norm_num [γtop], by norm_num [γbot], hq, hr_open, hr_dist, ?_⟩
  intro heq
  have hcz := congrArg coordZ heq
  have hk_eq : k = vec3 0 0 (2 * π) := by
    dsimp [k]; rw [recipVec3D_def]; congr 1 <;> norm_num
  have hkz : coordZ k = 2 * π := by rw [hk_eq]; simp
  have hrefz : coordZ (reflectZ k) = -(2 * π) := by rw [coordZ_reflectZ, hkz]
  have heven_empty : (Finset.range M).filter (fun m ↦ Even (m + 1)) = ∅ := by decide
  have hodd_one : (Finset.range M).filter (fun m ↦ ¬Even (m + 1)) = {0} := by decide
  have hy_even : dielectricYEven H γtop γbot M (2 * π) = 0 := by
    simp [dielectricYEven, heven_empty]
  have hy_odd : dielectricYOdd H γtop γbot M (2 * π) = (1 / 2 : ℂ) := by
    rw [dielectricYOdd, hodd_one, Finset.sum_singleton]
    simp only [imageFactorPlus_def, imageFactorMinus_def, γtop, γbot, H]
    norm_num
    have harg : Complex.I * (2 * (π : ℂ)) * 2 = (2 : ℕ) * (2 * (π : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hin0 : ⟪k, r 0⟫ = π / 2 := by rw [hk_eq, inner_eq_coord]; simp [r]; ring
  have hin1 : ⟪k, r 1⟫ = π := by rw [hk_eq, inner_eq_coord]; simp [r]; ring
  have hsf_val : structureFactor k q r = 1 + Complex.I := by
    rw [structureFactor_def, Fin.sum_univ_two, hin0, hin1]
    have hq0 : q 0 = 1 := rfl
    have hq1 : q 1 = -1 := rfl
    rw [hq0, hq1]
    have he1 : Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have he2 : Complex.exp (Complex.I * (π : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [he1, he2]; push_cast; ring
  have hin0p : ⟪k, imagePosPlus H (r 0) 1⟫ = 7 * (π / 2) := by
    rw [hk_eq, inner_eq_coord, coordZ_imagePosPlus, imageZPlus_def]; simp [r, H]; ring
  have hin1p : ⟪k, imagePosPlus H (r 1) 1⟫ = 3 * π := by
    rw [hk_eq, inner_eq_coord, coordZ_imagePosPlus, imageZPlus_def]; simp [r, H]; ring
  have he_m0 : Complex.exp (-Complex.I * (⟪k, r 0⟫ : ℂ)) = -Complex.I := by
    rw [hin0]
    have harg : -Complex.I * ((π / 2 : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have he_p0_neg : Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r 0) 1⟫ : ℂ)) = Complex.I := by
    rw [hin0p]
    have harg : -Complex.I * ((7 * (π / 2) : ℝ) : ℂ) =
        ((π / 2 : ℝ) : ℂ) * Complex.I + (-2 : ℤ) * (2 * (π : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hdsf_eq : ∑ j, (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) *
      (1 + Complex.exp (-2 * Complex.I * (coordZ k : ℂ) * (coordZ (r j) : ℂ)) *
        dielectricYOdd H γtop γbot M (coordZ k) + dielectricYEven H γtop γbot M (coordZ k)) =
      dielectricStructureFactor k H γtop γbot M q r := by
    rw [hkz, hy_even, hy_odd, dielectricStructureFactor_def, Fin.sum_univ_two,
      Fin.sum_univ_two, Finset.sum_range_one, Finset.sum_range_one]
    have hfp : imageFactorPlus γtop γbot 1 = 1 / 2 := by simp [imageFactorPlus_def, γtop, γbot]
    have hfm : imageFactorMinus γtop γbot 1 = 0 := by simp [imageFactorMinus_def, γtop, γbot]
    rw [hfp, hfm, hin0, hin1, hin0p, hin1p]
    have hcz0 : coordZ (r 0) = 1 / 4 := by simp [r]
    have hcz1 : coordZ (r 1) = 1 / 2 := by simp [r]
    rw [hcz0, hcz1]
    have he_7 : Complex.exp (Complex.I * ((7 * (π / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (2 * π : ℝ) * (1 / 4 : ℝ)) := by
      rw [← Complex.exp_add]
      have harg : Complex.I * ((7 * (π / 2) : ℝ) : ℂ) =
          (Complex.I * ((π / 2 : ℝ) : ℂ) + -2 * Complex.I * (2 * π : ℝ) * (1 / 4 : ℝ)) +
            (2 : ℕ) * (2 * (π : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have he_3 : Complex.exp (Complex.I * ((3 * π : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (π : ℂ)) *
          Complex.exp (-2 * Complex.I * (2 * π : ℝ) * (1 / 2 : ℝ)) := by
      rw [← Complex.exp_add]
      have harg : Complex.I * ((3 * π : ℝ) : ℂ) =
          (Complex.I * (π : ℂ) + -2 * Complex.I * (2 * π : ℝ) * (1 / 2 : ℝ)) +
            (2 : ℕ) * (2 * (π : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    rw [he_7, he_3]
    push_cast
    ring
  rw [rhorhoMGradLiteral56, rhorhoMGrad_def] at hcz
  rw [hdsf_eq, heven_empty, hodd_one, Finset.sum_empty, Finset.sum_singleton, zero_mul, add_zero]
    at hcz
  have hfp : imageFactorPlus γtop γbot 1 = 1 / 2 := by simp [imageFactorPlus_def, γtop, γbot]
  have hfm : imageFactorMinus γtop γbot 1 = 0 := by simp [imageFactorMinus_def, γtop, γbot]
  have hq0 : q 0 = 1 := rfl
  have hcz0 : coordZ (r 0) = 1 / 4 := by simp [r]
  have he_2z0 : Complex.exp (2 * Complex.I * (2 * (π : ℂ)) * (1 / 4 : ℂ)) = -1 := by
    have harg : 2 * Complex.I * (2 * (π : ℂ)) * (1 / 4 : ℂ) = (π : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  simp only [coordZ_add, coordZ_smul, hkz, hrefz, hy_even, hy_odd, map_zero, mul_zero, zero_mul,
    Complex.zero_im, zero_smul, add_zero, hfp, hfm, Complex.ofReal_zero, hq0, one_mul, hcz0]
    at hcz
  push_cast at hcz
  rw [he_2z0, he_m0, he_p0_neg, hsf_val] at hcz
  have hc_conj : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.conj_ofReal]
  rw [hc_conj] at hcz
  have him1 : (-Complex.I * (1 + -1 * (1 / 2 : ℂ)) * (1 + Complex.I)).im = (-1 / 2 : ℝ) := by
    have h1 : -Complex.I * (1 + -1 * (1 / 2 : ℂ)) * (1 + Complex.I) =
        ((1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have him2 : ((1 / 2 : ℂ) * Complex.I * (1 + Complex.I)).im = (1 / 2 : ℝ) := by
    have h1 : (1 / 2 : ℂ) * Complex.I * (1 + Complex.I) =
        ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have him0 : (-Complex.I * (1 + Complex.I +
      dielectricStructureFactor k H γtop γbot M q r)).im =
      (-Complex.I * (1 + Complex.I)).im +
        (-Complex.I * dielectricStructureFactor k H γtop γbot M q r).im := by
    rw [mul_add, Complex.add_im]
  have him0_a : (-Complex.I * (1 + Complex.I)).im = (-1 : ℝ) := by
    have h1 : -Complex.I * (1 + Complex.I) = (1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  rw [him1, him2, him0, him0_a] at hcz
  have hpi0 : (2 * π : ℝ) ≠ 0 := by positivity
  exact hpi0 (mul_eq_zero.mp (show (-1 : ℝ) * (2 * π) = 0 by linarith) |>.resolve_left
    (by norm_num))

/-- **Repaired $\mathcal{O}(M + N)$ Decoupled Gradient Identity** (repairing Eq. 3.26
`\label{eq::56}`, `new.tex:735--740`): placing $(1 + \overline{Y_{\mathrm{even}}(k_z)})$ on
$\bm{k}$ and $e^{2\mathsf{i} k_z z_i} \overline{Y_{\mathrm{odd}}(k_z)}$ on $\widehat{\bm{k}}$
decouples the image sum over $l$ from the particle sum over $j$ identically for all $\bm{k}, H,
\gamma_{\mathrm{top}}, \gamma_{\mathrm{bot}}, M, q, r, i$. -/
theorem rhorhoMGrad_eq_decoupled (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    let kz := coordZ k
    rhorhoMGrad k H γtop γbot M q r i =
      (q i *
        (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
          ∑ j, (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) *
            (1 + Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ (r j) : ℂ)) *
              dielectricYOdd H γtop γbot M kz + dielectricYEven H γtop γbot M kz)).im) • k +
      (q i *
        (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
          (1 + starRingEnd ℂ (dielectricYEven H γtop γbot M kz)) *
          structureFactor k q r).im) • k +
      (q i *
        (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
          Complex.exp (2 * Complex.I * (kz : ℂ) * (coordZ (r i) : ℂ)) *
          starRingEnd ℂ (dielectricYOdd H γtop γbot M kz) *
          structureFactor k q r).im) • reflectZ k := by
  intro kz
  have heven_pos : ∀ (v : EuclideanSpace ℝ (Fin 3)) {m : ℕ}, Even (m + 1) →
      ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (Complex.I * (⟪k, imagePosPlus H v (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (Complex.I * (⟪k, imagePosMinus H v (m + 1)⟫ : ℂ))) =
      Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (kz : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (kz : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ))) := by
    intro v m he
    obtain ⟨u, hu⟩ := he
    have hp := ((inner_imagePos_parity k v H (m + 1)).1 ⟨u, hu⟩).1
    have hm := ((inner_imagePos_parity k v H (m + 1)).1 ⟨u, hu⟩).2
    have hd1 : 2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      have : (m + 1 + 1) / 2 = u := by omega
      rw [this]; exact_mod_cast (by omega : 2 * u = m + 1)
    have hd2 : -2 * (((m + 1) / 2 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      have hdiv : (m + 1) / 2 = u := by omega
      have hmul : (2 * u : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * u = m + 1)
      rw [hdiv]; linarith
    rw [hp, hm, hd1, hd2]
    have hex1 : Complex.exp (Complex.I * ((⟪k, v⟫ +
        coordZ k * (((m + 1 : ℕ) : ℝ) * H) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
          Complex.exp (Complex.I * (kz : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) := by
      rw [← Complex.exp_add]; dsimp [kz]; congr 1; push_cast; ring
    have hex2 : Complex.exp (Complex.I * ((⟪k, v⟫ +
        coordZ k * (-((m + 1 : ℕ) : ℝ) * H) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
          Complex.exp (-Complex.I * (kz : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) := by
      rw [← Complex.exp_add]; dsimp [kz]; congr 1; push_cast; ring
    rw [hex1, hex2]; ring
  have hodd_pos : ∀ (v : EuclideanSpace ℝ (Fin 3)) {m : ℕ}, ¬Even (m + 1) →
      ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (Complex.I * (⟪k, imagePosPlus H v (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (Complex.I * (⟪k, imagePosMinus H v (m + 1)⟫ : ℂ))) =
      Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
        Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ v : ℂ)) *
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (kz : ℂ) * (((m + 1 + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (kz : ℂ) * ((m : ℝ) : ℂ) * (H : ℂ))) := by
    intro v m ho
    obtain ⟨u, hu⟩ : Odd (m + 1) := Nat.not_even_iff_odd.mp ho
    have hp := ((inner_imagePos_parity k v H (m + 1)).2 ho).1
    have hm := ((inner_imagePos_parity k v H (m + 1)).2 ho).2
    have href : ⟪reflectZ k, v⟫ = ⟪k, v⟫ - 2 * kz * coordZ v := by
      rw [inner_eq_coord, inner_eq_coord, coordX_reflectZ, coordY_reflectZ, coordZ_reflectZ]
      dsimp [kz]; ring
    have hd1 : 2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) := by
      have : (m + 1 + 1) / 2 = u + 1 := by omega
      rw [this]; exact_mod_cast (by omega : 2 * (u + 1) = m + 1 + 1)
    have hd2 : -2 * (((m + 1) / 2 : ℕ) : ℝ) = -(m : ℝ) := by
      have hdiv : (m + 1) / 2 = u := by omega
      have hmul : (2 * u : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : 2 * u = m)
      rw [hdiv]; linarith
    rw [hp, hm, href, hd1, hd2]
    have hex1 : Complex.exp (Complex.I * ((⟪k, v⟫ - 2 * kz * coordZ v +
        coordZ k * (((m + 1 + 1 : ℕ) : ℝ) * H) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
          Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ v : ℂ)) *
          Complex.exp (Complex.I * (kz : ℂ) * (((m + 1 + 1 : ℕ) : ℝ) : ℂ) * (H : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; dsimp [kz]; congr 1; push_cast; ring
    have hex2 : Complex.exp (Complex.I * ((⟪k, v⟫ - 2 * kz * coordZ v +
        coordZ k * (-(m : ℝ) * H) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
          Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ v : ℂ)) *
          Complex.exp (-Complex.I * (kz : ℂ) * ((m : ℝ) : ℂ) * (H : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; dsimp [kz]; congr 1; push_cast; ring
    rw [hex1, hex2]; ring
  have he_sum : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H v (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H v (m + 1)⟫ : ℂ)))) =
      Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) * dielectricYEven H γtop γbot M kz := fun v ↦ by
    rw [dielectricYEven, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ heven_pos v (Finset.mem_filter.mp hm).2
  have ho_sum : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H v (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H v (m + 1)⟫ : ℂ)))) =
      Complex.exp (Complex.I * (⟪k, v⟫ : ℂ)) *
        Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ v : ℂ)) *
        dielectricYOdd H γtop γbot M kz := fun v ↦ by
    rw [dielectricYOdd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ hodd_pos v (Finset.mem_filter.mp hm).2
  have hdsf : dielectricStructureFactor k H γtop γbot M q r =
      ∑ j, (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) *
        (1 + Complex.exp (-2 * Complex.I * (kz : ℂ) * (coordZ (r j) : ℂ)) *
          dielectricYOdd H γtop γbot M kz + dielectricYEven H γtop γbot M kz) := by
    rw [dielectricStructureFactor_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m ↦ Even (m + 1)),
      he_sum (r j), ho_sum (r j)]
    ring
  have heven_conj : (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
      ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) =
      Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
        starRingEnd ℂ (dielectricYEven H γtop γbot M kz) := by
    have hconj_sum : starRingEnd ℂ (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) =
        Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
          starRingEnd ℂ (dielectricYEven H γtop γbot M kz) := by
      rw [he_sum (r i), map_mul, ← Complex.exp_conj]
      simp
    rw [← hconj_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [map_add, map_mul, ← Complex.exp_conj]
  have hodd_conj : (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
      ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) =
      Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
        Complex.exp (2 * Complex.I * (kz : ℂ) * (coordZ (r i) : ℂ)) *
        starRingEnd ℂ (dielectricYOdd H γtop γbot M kz) := by
    have hconj_sum : starRingEnd ℂ (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) =
        Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
          Complex.exp (2 * Complex.I * (kz : ℂ) * (coordZ (r i) : ℂ)) *
          starRingEnd ℂ (dielectricYOdd H γtop γbot M kz) := by
      rw [ho_sum (r i), map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
      congr 2 <;> simp [map_ofNat]
    rw [← hconj_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [map_add, map_mul, ← Complex.exp_conj]
  rw [rhorhoMGrad_def, hdsf, heven_conj, hodd_conj, ← add_smul]
  congr 2
  rw [← mul_add, ← Complex.add_im]
  congr 2
  ring

/-! ### 4. Dielectric RBE estimator Eq. (3.23) and variance -/

/-- Single-wavevector dielectric RBE force summand (reciprocal component of Eq. 3.23
`\label{eq::important}`, `new.tex:719`). -/
def dielectricRBESingleSample (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) : EuclideanSpace ℝ (Fin 3) :=
  let k := recipVec3D Lx Ly Lz n.1;
  (-(2 * π / (Lx * Ly * Lz)) * (rbeNormConst Lx Ly Lz α / ‖k‖ ^ 2)) •
    rhorhoMGrad k H γtop γbot M q r i

/-- Dielectric random batch Fourier force estimator $\bm{F}_{\mathrm{Fourier}}^{\mathrm{c}, *}$
(Eq. 3.23 `\label{eq::important}`, `new.tex:719`). -/
def dielectricRBEForceEstimator (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ)
    {P : ℕ} (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0})
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (P : ℝ)) • (∑ l : Fin P, dielectricRBESingleSample Lx Ly Lz H α γtop γbot M q r i
    (batch l)) + dielectricIBCForce Lx Ly Lz H γtop γbot M q r i

theorem dielectricRBEForceEstimator_def (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ)
    {P : ℕ} (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0})
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    dielectricRBEForceEstimator Lx Ly Lz H α γtop γbot M batch q r i =
      (1 / (P : ℝ)) • (∑ l : Fin P, dielectricRBESingleSample Lx Ly Lz H α γtop γbot M q r i
        (batch l)) + dielectricIBCForce Lx Ly Lz H γtop γbot M q r i := (rfl)

/-- Dielectric random batch force fluctuation
$\bm{\Xi}_{\bm{F}, i}^{\mathrm{c}} = \bm{F}_{\mathrm{Fourier}}^{\mathrm{c}, *}(\bm{r}_i) -
\bm{F}_{\mathrm{Fourier}}^{\mathrm{c}}(\bm{r}_i)$ (`new.tex:763`). -/
def dielectricRBEFluctuation (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ)
    {P : ℕ} (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0})
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  dielectricRBEForceEstimator Lx Ly Lz H α γtop γbot M batch q r i -
    dielectricFourierForce Lx Ly Lz H α γtop γbot M q r i

/-- **Unbiasedness and Exact $\mathcal{O}(1/P)$ Variance of Dielectric RBE2D** (`new.tex:719,
763--764`): for an i.i.d. batch of size $P \ge 1$ sampled from $\mathscr{P}(\bm{k})$, the
dielectric force fluctuation $\bm{\Xi}_{\bm{F}, i}^{\mathrm{c}}$ has zero expectation and exact
$\mathcal{O}(1/P)$ variance formula. -/
theorem thm_dielectric_rbe_unbiased_and_variance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Lx Ly Lz H α γtop γbot : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hα : 0 < α) (M : ℕ) {P : ℕ} (hP : 1 ≤ P)
    (batch : Fin P → Ω → {n : ℤ × ℤ × ℤ // n ≠ 0})
    (hindep : iIndepFun batch μ)
    (hlaw : ∀ l : Fin P, Measure.map (batch l) μ = (rbeWavevectorPMF hLx hLy hLz hα).toMeasure)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    Integrable (fun ω ↦
      dielectricRBEFluctuation Lx Ly Lz H α γtop γbot M (fun l ↦ batch l ω) q r i) μ ∧
    Integrable (fun ω ↦
      ‖dielectricRBEFluctuation Lx Ly Lz H α γtop γbot M (fun l ↦ batch l ω) q r i‖ ^ 2) μ ∧
    (∫ ω, dielectricRBEFluctuation Lx Ly Lz H α γtop γbot M (fun l ↦ batch l ω) q r i ∂μ) = 0 ∧
    (∫ ω, ‖dielectricRBEFluctuation Lx Ly Lz H α γtop γbot M (fun l ↦ batch l ω) q r i‖ ^ 2 ∂μ) =
      (1 / (P : ℝ)) *
        ((4 * π ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2) *
          (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 4 *
              ‖rhorhoMGrad k H γtop γbot M q r i‖ ^ 2) -
          ‖dielectricFourierForce Lx Ly Lz H α γtop γbot M q r i -
            dielectricIBCForce Lx Ly Lz H γtop γbot M q r i‖ ^ 2) := by
  let g1 := dielectricRBESingleSample Lx Ly Lz H α γtop γbot M q r i
  let F_rec := dielectricFourierForce Lx Ly Lz H α γtop γbot M q r i -
    dielectricIBCForce Lx Ly Lz H γtop γbot M q r i
  have hS : 0 < rbeNormConst Lx Ly Lz α := rbeNormConst_pos hLx hLy hLz hα
  let Lmax := max Lx (max Ly Lz)
  have hLmax : 0 < Lmax := lt_max_of_lt_left hLx
  have hk_lb : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0}, 2 * π / Lmax ≤ ‖recipVec3D Lx Ly Lz n.1‖ :=
    fun n ↦ two_pi_div_max_le_recipVec3D_norm hLx hLy hLz n.2
  let C_img := 1 + ∑ m ∈ Finset.range M,
    (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)
  let M_g : ℝ := (2 * π / (Lx * Ly * Lz)) * rbeNormConst Lx Ly Lz α *
    (2 * |q i| * (∑ j, |q j|) * C_img) * (Lmax / (2 * π))
  have hg1_norm_le : ∀ n, ‖g1 n‖ ≤ M_g := fun n ↦ by
    dsimp [g1, dielectricRBESingleSample, M_g]
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ge := hk_lb n
    have hk_pos : 0 < ‖k‖ := (by positivity : 0 < 2 * π / Lmax).trans_le hk_ge
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have hbd := norm_rhorhoMGrad_le k H γtop γbot M q r i
    have hinv_le : 1 / ‖k‖ ≤ Lmax / (2 * π) := by
      calc
        1 / ‖k‖ ≤ 1 / (2 * π / Lmax) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hk_ge
        _ = Lmax / (2 * π) := by field_simp
    calc
      2 * π / (Lx * Ly * Lz) * (rbeNormConst Lx Ly Lz α / ‖k‖ ^ 2) *
          ‖rhorhoMGrad k H γtop γbot M q r i‖
          ≤ 2 * π / (Lx * Ly * Lz) * (rbeNormConst Lx Ly Lz α / ‖k‖ ^ 2) *
              (2 * |q i| * (∑ j, |q j|) * C_img * ‖k‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * π / (Lx * Ly * Lz)) * rbeNormConst Lx Ly Lz α *
            (2 * |q i| * (∑ j, |q j|) * C_img) * (1 / ‖k‖) := by
            field_simp [hk_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv_le (by dsimp [C_img]; positivity)
  have hg1_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖g1 n‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right M_g).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦
        mul_le_mul_of_nonneg_left (hg1_norm_le n) (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hrec_sum : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      let k := recipVec3D Lx Ly Lz n.1
      (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2) • rhorhoMGrad k H γtop γbot M q r i) := by
    have hs_dom := (summable_rbeNormConst hLx hLy hLz hα).mul_left
      ((2 * |q i| * (∑ j, |q j|) * C_img) * (Lmax / (2 * π)))
    refine Summable.of_norm (hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    dsimp only
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ge := hk_lb n
    have hk_pos : 0 < ‖k‖ := (by positivity : 0 < 2 * π / Lmax).trans_le hk_ge
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd := norm_rhorhoMGrad_le k H γtop γbot M q r i
    have hinv_le : 1 / ‖k‖ ≤ Lmax / (2 * π) := by
      calc
        1 / ‖k‖ ≤ 1 / (2 * π / Lmax) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hk_ge
        _ = Lmax / (2 * π) := by field_simp
    calc
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * _
          ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (2 * |q i| * (∑ j, |q j|) * C_img * ‖k‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * |q i| * (∑ j, |q j|) * C_img) * (1 / ‖k‖) *
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by field_simp [hk_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_le (by dsimp [C_img]; positivity)) (Real.exp_pos _).le
  have hg1_exp : (∫ n, g1 n ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) = F_rec := by
    rw [(integral_rbeWavevectorPMF hLx hLy hLz hα g1 hg1_sum).2]
    dsimp [F_rec]
    rw [dielectricFourierForce_def, add_sub_cancel_right, neg_smul, ← hrec_sum.tsum_const_smul,
      ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g1, dielectricRBESingleSample]
    rw [rbeWavevectorProb_def]
    rw [smul_smul, smul_smul, ← neg_smul]
    congr 1
    field_simp [hS.ne']
  let Y := fun n ↦ g1 n - F_rec
  have hY_norm_le : ∀ n, ‖Y n‖ ≤ M_g + ‖F_rec‖ := fun n ↦
    (norm_sub_le _ _).trans (add_le_add (hg1_norm_le n) le_rfl)
  have hY_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖Y n‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right (M_g + ‖F_rec‖)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦
        mul_le_mul_of_nonneg_left (hY_norm_le n) (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hY2_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖(‖Y n‖ ^ 2)‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right
      ((M_g + ‖F_rec‖) ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le n) 2)
          (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hg1_sq_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖(‖g1 n‖ ^ 2)‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right (M_g ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg1_norm_le n) 2)
          (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hY_mean_pmf : (∫ n, Y n ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) = 0 := by
    have hi1 := (integral_rbeWavevectorPMF hLx hLy hLz hα g1 hg1_sum).1
    dsimp [Y]
    rw [integral_sub hi1 (integrable_const _), hg1_exp, integral_const, probReal_univ, one_smul,
      sub_self]
  have hY_var_pmf : (∫ n, ‖Y n‖ ^ 2 ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) =
      (4 * π ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2) *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 4 *
            ‖rhorhoMGrad k H γtop γbot M q r i‖ ^ 2) - ‖F_rec‖ ^ 2 := by
    let p_m := (rbeWavevectorPMF hLx hLy hLz hα).toMeasure
    have hexp_sq : ∀ n, ‖Y n‖ ^ 2 = ‖g1 n‖ ^ 2 - 2 * ⟪F_rec, g1 n⟫ + ‖F_rec‖ ^ 2 := fun n ↦ by
      dsimp [Y]; rw [norm_sub_sq_real, real_inner_comm]
    have hi_g1 := (integral_rbeWavevectorPMF hLx hLy hLz hα g1 hg1_sum).1
    have hi_g1_sq := (integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖g1 n‖ ^ 2) hg1_sq_sum).1
    let innerF := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) F_rec
    have hi_in : Integrable (fun n ↦ 2 * ⟪F_rec, g1 n⟫) p_m :=
      (innerF.integrable_comp hi_g1).const_mul 2
    have hint_in : (∫ n, 2 * ⟪F_rec, g1 n⟫ ∂p_m) = 2 * ‖F_rec‖ ^ 2 := by
      rw [integral_const_mul]
      have hm := innerF.integral_comp_comm hi_g1
      simp only [innerF, InnerProductSpace.toDual_apply_apply] at hm
      rw [hm, hg1_exp, real_inner_self_eq_norm_sq]
    simp_rw [hexp_sq]
    have hi_diff : Integrable (fun n ↦ ‖g1 n‖ ^ 2 - 2 * ⟪F_rec, g1 n⟫) p_m := hi_g1_sq.sub hi_in
    rw [integral_add hi_diff (integrable_const _), integral_sub hi_g1_sq hi_in,
      hint_in, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hg1_sq_val : (∫ n, ‖g1 n‖ ^ 2 ∂p_m) =
        (4 * π ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2) *
          ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 4 *
              ‖rhorhoMGrad k H γtop γbot M q r i‖ ^ 2 := by
      rw [(integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖g1 n‖ ^ 2) hg1_sq_sum).2]
      simp_rw [smul_eq_mul]
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [g1, dielectricRBESingleSample]
      rw [rbeWavevectorProb_def]
      let k := recipVec3D Lx Ly Lz n.1
      have hk_ne : ‖k‖ ≠ 0 := (recipVec3D_norm_pos hLx hLy hLz n.2).ne'
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hS.ne', hLx.ne', hLy.ne', hLz.ne', hk_ne]; ring
    rw [hg1_sq_val]; ring
  let X : Fin P → Ω → EuclideanSpace ℝ (Fin 3) := fun l ω ↦ Y (batch l ω)
  have hbatch_meas : ∀ l, AEMeasurable (batch l) μ :=
    fun l ↦ aemeasurable_of_map_eq_rbeWavevectorPMF hLx hLy hLz hα (hlaw l)
  have hX_indep : iIndepFun X μ := hindep.comp (fun _ ↦ Y) (fun _ ↦ measurable_of_countable Y)
  have hX_int : ∀ l, Integrable (X l) μ := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα Y hY_sum).1
    rw [← hlaw l] at hi; exact hi.comp_aemeasurable (hbatch_meas l)
  have hX_sq_int : ∀ l, Integrable (fun ω ↦ ‖X l ω‖ ^ 2) μ := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖Y n‖ ^ 2) hY2_sum).1
    rw [← hlaw l] at hi; exact hi.comp_aemeasurable (hbatch_meas l)
  have hX_mean : ∀ l, ∫ ω, X l ω ∂μ = 0 := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα Y hY_sum).1
    rw [← hlaw l] at hi
    rw [← integral_map (hbatch_meas l) hi.aestronglyMeasurable, hlaw l, hY_mean_pmf]
  have hX_var : ∀ l, (∫ ω, ‖X l ω‖ ^ 2 ∂μ) =
      (∫ n, ‖Y n‖ ^ 2 ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖Y n‖ ^ 2) hY2_sum).1
    rw [← hlaw l] at hi
    rw [← integral_map (hbatch_meas l) hi.aestronglyMeasurable, hlaw l]
  have hfluct_eq : ∀ ω,
      dielectricRBEFluctuation Lx Ly Lz H α γtop γbot M (fun l ↦ batch l ω) q r i =
        (1 / (P : ℝ)) • ∑ l : Fin P, X l ω := fun ω ↦ by
    dsimp [dielectricRBEFluctuation, dielectricRBEForceEstimator, X, Y, g1, F_rec]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ P, smul_smul, one_div_mul_cancel (by positivity : (P : ℝ) ≠ 0),
      one_smul]
    abel
  have hsum_int : Integrable (fun ω ↦ ∑ l : Fin P, X l ω) μ :=
    integrable_finsetSum _ fun l _ ↦ hX_int l
  have hfluct_int := (hsum_int.smul (1 / (P : ℝ))).congr
    (Eventually.of_forall fun ω ↦ (hfluct_eq ω).symm)
  have hfluct_sq_eq : ∀ ω,
      ‖dielectricRBEFluctuation Lx Ly Lz H α γtop γbot M (fun l ↦ batch l ω) q r i‖ ^ 2 =
        (1 / (P : ℝ)) ^ 2 * ‖∑ l : Fin P, X l ω‖ ^ 2 := fun ω ↦ by
    rw [hfluct_eq ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hsum_sq_int : Integrable (fun ω ↦ ‖∑ l : Fin P, X l ω‖ ^ 2) μ := by
    have hle : ∀ ω, ‖∑ l : Fin P, X l ω‖ ^ 2 ≤ (P : ℝ) * ∑ l : Fin P, ‖X l ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖∑ l : Fin P, X l ω‖ ≤ ∑ l : Fin P, ‖X l ω‖ := norm_sum_le _ _
      have h2 : (∑ l : Fin P, ‖X l ω‖) ^ 2 ≤ (P : ℝ) * ∑ l : Fin P, ‖X l ω‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l : Fin P ↦ ‖X l ω‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    exact ((integrable_finsetSum _ fun l _ ↦ hX_sq_int l).const_mul (P : ℝ)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hsum_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  have hfluct_sq_int := (hsum_sq_int.const_mul ((1 / (P : ℝ)) ^ 2)).congr
    (Eventually.of_forall fun ω ↦ (hfluct_sq_eq ω).symm)
  refine ⟨hfluct_int, hfluct_sq_int, ?_, ?_⟩
  · simp_rw [hfluct_eq]
    rw [integral_smul, integral_finsetSum _ fun l _ ↦ hX_int l]
    simp [hX_mean]
  · simp_rw [hfluct_sq_eq]
    rw [integral_const_mul, integral_norm_sq_sum_iid_zero_mean hX_indep hX_int hX_sq_int hX_mean]
    simp_rw [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hY_var_pmf]
    have hP0 : (P : ℝ) ≠ 0 := by positivity
    dsimp [F_rec]
    field_simp [hP0]

end Papers.arxiv_2405_06333

end

end
