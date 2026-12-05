module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, Chinmay Sharma,
   "Bicomplex Mittag-Leffler Distribution", arXiv:2411.13589, https://arxiv.org/abs/2411.13589.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13589.Distribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-Vacuity Witnesses and Compiled-Source Discrepancy Counterexamples

Provides:
1. Concrete non-degenerate intended-domain inhabitation witnesses proving that the hypotheses of
   Section 2 (`IsValidMLParams`, `IsValidMGFParams`, `α ∈ Multicomplex.multiperplex ℝ 2`,
   $1 + a \notin \mathbb{NC}$) are jointly satisfied on genuinely four-component bicomplex
   parameters $(a, \alpha, t) \in \mathbb{T}^3$ outside $\mathbb{C}$ and $\mathbb{D}_2$.
2. Compiling counterexamples on genuine bicomplex parameters demonstrating why the Stirling
   convergence domain `IsValidMLParams` ($1 + a \notin \mathbb{NC}$ and
   $\|a_k\|\,\mathrm{laplaceRadius}(\alpha_k) < 1$) and the half-line integration domain
   $(0, \infty)$ are essential for the statements in compiled
   `Sintu_1980_23123_12.tex` (`arXiv:2411.13589`, lines 173–457).

## Main declarations

- `intended_domain_nondegenerate_bicomplex_witness`: joint satisfiability of `IsValidMLParams`,
  `IsValidMGFParams`, PDF normalization, MGF (Eq. 2.1), raw moments 1–4 (Eqs. 2.2–2.5), mean,
  and variance on a genuinely four-component bicomplex triple $(a, \alpha, t)$.
- `intended_domain_hyperbolic_witness`: joint satisfiability on a non-real hyperbolic order
  $\alpha = 2 + j \in \mathbb{D}_2 \setminus \mathbb{R}$ and bicomplex $a$.
- `erratum_nullCone_one_add_not_isUnit`, `erratum_neg_one_density_integral_zero`: failure of
  invertibility and normalization when $1 + a \in \mathbb{NC}$.
- `erratum_divergent_outside_convergence_radius`: failure of half-line Bochner integrability
  when $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $1 + a \notin \mathbb{NC}$ hold but
  $\|a_k\|\,\mathrm{laplaceRadius}(\alpha_k) \ge 1$ with $\mathrm{Re}(1 + a_k) \le 0$.
- `erratum_complex_alpha_stirling_radius_gt_one`: failure of `IsValidMLParams` when $\|a\| < 1$
  but $\mathrm{Im}(\alpha_0) \ne 0$ inflates $\mathrm{laplaceRadius}(\alpha_0) > 8 / 5$.
- `erratum_density_non_real_witness`: explicit verification of the paper's non-positivity
  remark (`Sintu_1980_23123_12.tex`, line 224) showing $\mathrm{Im}_j(F(0)) \ne 0$.

## Source correspondence

Compiled source `Sintu_1980_23123_12.tex` (`arXiv:2411.13589`,
lines 173–457).

## Formalization Notes

See `README.md#formalization-notes` for full discussion of each discrepancy.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2411_13589

/-! ### Helper Bounds on `laplaceRadius` -/

private lemma laplaceRadius_le_exp_two_mul_abs_im {z : ℂ} (hz : 0 < z.re) :
    laplaceRadius z ≤ Real.exp (2 * |z.im|) := by
  have hnorm : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hdiv_pos : 0 < z.re / ‖z‖ := div_pos hz hnorm
  have hdiv_le : z.re / ‖z‖ ≤ 1 := (div_le_one hnorm).mpr (Complex.re_le_norm z)
  have hrpow_le : (z.re / ‖z‖) ^ z.re ≤ 1 := Real.rpow_le_one hdiv_pos.le hdiv_le hz.le
  have harg : |z.arg| ≤ 2 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith
  have him_le : z.im * z.arg ≤ 2 * |z.im| := by
    calc
      z.im * z.arg ≤ |z.im * z.arg| := le_abs_self _
      _ = |z.im| * |z.arg| := abs_mul _ _
      _ ≤ |z.im| * 2 := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
      _ = 2 * |z.im| := mul_comm _ _
  rw [laplaceRadius_def]
  calc
    (z.re / ‖z‖) ^ z.re * Real.exp (z.im * z.arg)
        ≤ 1 * Real.exp (z.im * z.arg) :=
          mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
    _ = Real.exp (z.im * z.arg) := one_mul _
    _ ≤ Real.exp (2 * |z.im|) := Real.exp_le_exp.mpr him_le

/-! ### 1. Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete four-component non-degenerate bicomplex parameter triple
$a = \frac{1}{16}(1 + i_1 + i_2 + j)$, $\alpha = 1 + \frac{1}{8} i_1 + \frac{1}{4} i_2 +
\frac{1}{8} j$, $t = -\frac{7}{8} + \frac{1}{8} j$ lying outside $\mathbb{C}$ and $\mathbb{D}_2$,
for which `IsValidMLParams a α`, `IsValidMGFParams a α t`, $1 + a \notin \mathbb{NC}$,
PDF normalization $\int_0^\infty F(x)\,dx = 1$, MGF Eq. (2.1), raw moments 1–4 Eqs. (2.2)–(2.5),
Mean, and Variance all hold simultaneously. -/
theorem intended_domain_nondegenerate_bicomplex_witness :
    let a : Bicomplex := (16 : ℝ)⁻¹ • (1 + i₁ + i₂ + j)
    let α : Bicomplex := 1 + (8 : ℝ)⁻¹ • i₁ + (4 : ℝ)⁻¹ • i₂ + (8 : ℝ)⁻¹ • j
    let t : Bicomplex := (-7 / 8 : ℝ) • 1 + (8 : ℝ)⁻¹ • j
    imI1 a ≠ 0 ∧ imI2 a ≠ 0 ∧ imJ a ≠ 0 ∧
      imI1 α ≠ 0 ∧ imI2 α ≠ 0 ∧ imJ α ≠ 0 ∧
      α ∉ Multicomplex.multiperplex ℝ 2 ∧
      1 + a ∉ nullCone ∧
      IsValidMLParams a α ∧
      IsValidMGFParams a α t ∧
      (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x) = 1 ∧
      bcMGF a α t = (1 + a) * bcCpow (1 - t) (α - 1) * Ring.inverse (a + bcCpow (1 - t) α) ∧
      bcMean a α = 1 - a * α * Ring.inverse (a + 1) ∧
      bcVariance a α =
        1 - a * α * Ring.inverse (a + 1) - a * α ^ 2 * Ring.inverse ((a + 1) ^ 2) := by
  intro a α t
  have ha_im1 : imI1 a ≠ 0 := by simp [a]
  have ha_im2 : imI2 a ≠ 0 := by simp [a]
  have ha_imJ : imJ a ≠ 0 := by simp [a]
  have hα_im1 : imI1 α ≠ 0 := by simp [α]
  have hα_im2 : imI2 α ≠ 0 := by simp [α]
  have hα_imJ : imJ α ≠ 0 := by simp [α]
  have hp0_a : Multicomplex.projℂ 1 0 a = (1 / 8 : ℂ) := by
    rw [projℂ_zero_eq]
    apply Complex.ext
    · simp [a]; norm_num
    · simp [a]
  have hp1_a : Multicomplex.projℂ 1 1 a = (1 / 8 : ℂ) * Complex.I := by
    rw [projℂ_one_eq]
    apply Complex.ext
    · simp [a]
    · simp [a]; norm_num
  have hp0_α : Multicomplex.projℂ 1 0 α = (9 / 8 : ℂ) - (1 / 8 : ℂ) * Complex.I := by
    rw [projℂ_zero_eq]
    apply Complex.ext <;> simp [α] <;> norm_num
  have hp1_α : Multicomplex.projℂ 1 1 α = (7 / 8 : ℂ) + (3 / 8 : ℂ) * Complex.I := by
    rw [projℂ_one_eq]
    apply Complex.ext <;> simp [α] <;> norm_num
  have hp0_t : Multicomplex.projℂ 1 0 t = (-3 / 4 : ℂ) := by
    rw [projℂ_zero_eq]
    apply Complex.ext
    · simp [t]; norm_num
    · simp [t]
  have hp1_t : Multicomplex.projℂ 1 1 t = (-1 : ℂ) := by
    rw [projℂ_one_eq]
    apply Complex.ext
    · simp [t]; norm_num
    · simp [t]
  have hα_not_perplex : α ∉ Multicomplex.multiperplex ℝ 2 := by
    rw [Multicomplex.mem_multiperplex_real_iff 1 α]
    intro hper
    have h0 := hper 0
    rw [hp0_α] at h0
    norm_num at h0
  have h1a_not_nc : 1 + a ∉ nullCone := by
    rw [mem_nullCone_iff_projℂ_eq_zero, map_add, map_one, map_add, map_one, hp0_a, hp1_a]
    push Not
    constructor
    · intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    · intro h
      have hre := congrArg Complex.re h
      norm_num at hre
  have hα0_re : (Multicomplex.projℂ 1 0 α).re = 9 / 8 := by rw [hp0_α]; norm_num
  have hα0_im : (Multicomplex.projℂ 1 0 α).im = -1 / 8 := by rw [hp0_α]; norm_num
  have hα1_re : (Multicomplex.projℂ 1 1 α).re = 7 / 8 := by rw [hp1_α]; norm_num
  have hα1_im : (Multicomplex.projℂ 1 1 α).im = 3 / 8 := by rw [hp1_α]; norm_num
  have hlr0 : laplaceRadius (Multicomplex.projℂ 1 0 α) ≤ 3 := by
    have hpos : 0 < (Multicomplex.projℂ 1 0 α).re := by linarith
    have hle := laplaceRadius_le_exp_two_mul_abs_im hpos
    rw [hα0_im] at hle
    have hexp : Real.exp (2 * |-1 / 8|) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      norm_num
    linarith [Real.exp_one_lt_d9]
  have hlr1 : laplaceRadius (Multicomplex.projℂ 1 1 α) ≤ 3 := by
    have hpos : 0 < (Multicomplex.projℂ 1 1 α).re := by linarith
    have hle := laplaceRadius_le_exp_two_mul_abs_im hpos
    rw [hα1_im] at hle
    have hexp : Real.exp (2 * |3 / 8|) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      norm_num
    linarith [Real.exp_one_lt_d9]
  have hnorm_a0 : ‖Multicomplex.projℂ 1 0 a‖ = 1 / 8 := by
    rw [hp0_a]
    norm_num
  have hnorm_a1 : ‖Multicomplex.projℂ 1 1 a‖ = 1 / 8 := by
    rw [hp1_a, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hml : IsValidMLParams a α := by
    rw [isValidMLParams_iff]
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hnorm_a0]; nlinarith [laplaceRadius_pos (by linarith : 0 < (Multicomplex.projℂ 1 0 α).re)]
    · rw [hnorm_a1]; nlinarith [laplaceRadius_pos (by linarith : 0 < (Multicomplex.projℂ 1 1 α).re)]
  have hmgf : IsValidMGFParams a α t := by
    rw [isValidMGFParams_iff]
    have ht0_eq : (1 - Multicomplex.projℂ 1 0 t).re = 7 / 4 := by
      simp only [Complex.sub_re, Complex.one_re, hp0_t]; norm_num
    have ht1_eq : (1 - Multicomplex.projℂ 1 1 t).re = 2 := by
      simp only [Complex.sub_re, Complex.one_re, hp1_t]; norm_num
    have hp0_ge : (1 : ℝ) ≤ (7 / 4 : ℝ) ^ (9 / 8 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hp1_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
    · rw [ht0_eq, hα0_re, hnorm_a0]
      nlinarith [laplaceRadius_pos (by linarith : 0 < (Multicomplex.projℂ 1 0 α).re)]
    · rw [ht1_eq, hα1_re, hnorm_a1]
      nlinarith [laplaceRadius_pos (by linarith : 0 < (Multicomplex.projℂ 1 1 α).re)]
  exact ⟨ha_im1, ha_im2, ha_imJ, hα_im1, hα_im2, hα_imJ, hα_not_perplex, h1a_not_nc,
    hml, hmgf, integral_bcMLDensityReal hml, bcMGF_eq hmgf, bcMean_eq hml, bcVariance_eq hml⟩

/-- Concrete non-real hyperbolic order $\alpha = 2 + j \in \mathbb{D}_2 \setminus \mathbb{R}$
and bicomplex $a = \frac{1}{4}(i_1 + i_2)$ satisfying `IsValidMLParams a α` and
`bcMGFReal_of_mem_multiperplex` at $t = 0$. -/
theorem intended_domain_hyperbolic_witness :
    let a : Bicomplex := (4 : ℝ)⁻¹ • (i₁ + i₂)
    let α : Bicomplex := (2 : ℝ) • 1 + j
    α ∈ Multicomplex.multiperplex ℝ 2 ∧
      imJ α ≠ 0 ∧
      |imJ α| < rePart α ∧
      ‖a‖ < 1 ∧
      (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x) = 1 ∧
      bcMGFReal a α 0 = (1 + a) * bcRpow 1 (α - 1) * Ring.inverse (a + bcRpow 1 α) := by
  intro a α
  have hα_per : α ∈ Multicomplex.multiperplex ℝ 2 := by
    rw [Multicomplex.mem_multiperplex_real_iff 1 α]
    intro k
    fin_cases k
    · change (Multicomplex.projℂ 1 0 α).im = 0
      rw [projℂ_zero_eq]; simp [α]
    · change (Multicomplex.projℂ 1 1 α).im = 0
      rw [projℂ_one_eq]; simp [α]
  have him : imJ α ≠ 0 := by simp [α]
  have hre : |imJ α| < rePart α := by
    simp only [α, imJ_add, imJ_real_smul, imJ_one, imJ_j, mul_zero, zero_add, abs_one,
      rePart_add, rePart_real_smul, rePart_one, rePart_j, mul_one, add_zero]
    norm_num
  have hnorm : ‖a‖ < 1 := by
    rw [Multicomplex.norm_eq_sup_projℂ]
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ ?_
    fin_cases k
    · change ‖Multicomplex.projℂ 1 0 a‖ < 1
      rw [projℂ_zero_eq]
      have h0 : z1Part a - Complex.I * z2Part a = 0 := by
        apply Complex.ext <;> simp [a]
      rw [h0, norm_zero]
      exact zero_lt_one
    · change ‖Multicomplex.projℂ 1 1 a‖ < 1
      rw [projℂ_one_eq]
      have h1 : z1Part a + Complex.I * z2Part a = (1 / 2 : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [a]
        · simp [a]; norm_num
      rw [h1, norm_mul, Complex.norm_I, mul_one]
      norm_num
  have hmgf_hyp : ∀ k : Fin 2, ‖a‖ < (1 - (0 : ℝ)) ^ (Multicomplex.projℂ 1 k α).re := by
    intro k
    simpa using hnorm
  have hmgf_eq := bcMGFReal_of_mem_multiperplex zero_lt_one hα_per hre hmgf_hyp
  simp only [sub_zero] at hmgf_eq
  exact ⟨hα_per, him, hre, hnorm,
    integral_bcMLDensityReal_of_mem_multiperplex hα_per hre hnorm, hmgf_eq⟩

/-! ### 2. Compiling Counterexamples for Compiled-Source Discrepancies -/

/-- **Erratum 1a (Null-cone singularity of $a + 1$)**: For $\alpha = 1$ and $a = j$, the paper's
explicit hypothesis $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ holds, yet $a + 1 = 1 + j$ lies
in the null cone $\mathbb{NC}$ and is a non-invertible zero divisor (`¬ IsUnit (a + 1)`), so
$(a + 1)^{-1}$ in Eqs. (2.2)–(2.5) and Section 2.7 does not exist in $\mathbb{T}$. -/
theorem erratum_nullCone_one_add_not_isUnit :
    |imJ (1 : Bicomplex)| < rePart (1 : Bicomplex) ∧
      (j + 1) ∈ nullCone ∧
      ¬ IsUnit (j + 1) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [mem_nullCone_iff]
    simp [z1Part_j, z2Part_j]
  · rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]
    push Not
    refine ⟨(1 : Fin 2), ?_⟩
    change Multicomplex.projℂ 1 1 (j + 1) = 0
    rw [projℂ_one_eq]
    simp [z1Part_j, z2Part_j, Complex.I_mul_I]

/-- **Erratum 1b (Degeneracy at $a = -1$)**: For $\alpha = 1$ and $a = -1$,
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ holds, yet $F(t) = 0$ identically so
$\int_0^\infty F(t)\,dt = 0 \ne 1$. -/
theorem erratum_neg_one_density_integral_zero :
    |imJ (1 : Bicomplex)| < rePart (1 : Bicomplex) ∧
      (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal (-1) 1 x) = 0 := by
  refine ⟨by simp, ?_⟩
  have hzero : bcMLDensityReal (-1 : Bicomplex) 1 = fun _ ↦ 0 := by
    funext x
    rw [bicomplex_eq_iff_projℂ]
    simp
  rw [hzero, integral_zero]

/-- **Erratum 2 (Half-line divergence outside the convergence radius)**: Even when
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $1 + a \notin \mathbb{NC}$ is a unit,
taking $\alpha = 1$ and $a = -2$ yields $F(x) = -\mathrm{e}^x$ on $(0, \infty)$, which is not
Bochner integrable on $(0, \infty)$ and whose totalized Bochner integral is $0 \ne 1$. -/
theorem erratum_divergent_outside_convergence_radius :
    let a : Bicomplex := (-2 : ℝ) • 1
    |imJ (1 : Bicomplex)| < rePart (1 : Bicomplex) ∧
      (1 + a) ∉ nullCone ∧
      ¬ IntegrableOn (bcMLDensityReal a 1) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a 1 x) = 0 := by
  intro a
  have hnot : ¬ IntegrableOn (bcMLDensityReal a 1) (Set.Ioi 0) := by
    intro hint
    have hproj := (Multicomplex.integrable_iff_forall_projℂ.mp hint) 0
    have hcongr : IntegrableOn
        (fun x : ℝ ↦ (1 + (-2 : ℂ)) * Complex.exp (-x) *
          Complex.mittagLefflerOne 1 (-(-2 : ℂ) * (x : ℂ) ^ (1 : ℂ))) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun hproj (fun x _ ↦ ?_) measurableSet_Ioi
      rw [projℂ_bcMLDensityReal]
      simp [a]
    exact not_integrableOn_exp_neg_mul_one_of_re_le_zero (by norm_num) (by norm_num) hcongr
  refine ⟨by simp, ?_, hnot, integral_undef hnot⟩
  rw [mem_nullCone_iff]
  simp [a]
  norm_num

/-- **Erratum 3 (Stirling growth factor for complex order $\alpha_0$)**: For
$\alpha = 1 + 4 i_1$ and $a = -\frac{3}{4}$, $|\mathrm{Im}_j(\alpha)| = 0 < 1 = \mathrm{Re}(\alpha)$
and $\|a\| = \frac{3}{4} < 1$, yet $\mathrm{laplaceRadius}(\alpha_0) > \frac{8}{5}$, so
$\|a_0\|\,\mathrm{laplaceRadius}(\alpha_0) > \frac{6}{5} > 1$ and `IsValidMLParams a α` fails. -/
theorem erratum_complex_alpha_stirling_radius_gt_one :
    let a : Bicomplex := (-3 / 4 : ℝ) • 1
    let α : Bicomplex := 1 + (4 : ℝ) • i₁
    |imJ α| < rePart α ∧ ‖a‖ < 1 ∧ ¬ IsValidMLParams a α := by
  intro a α
  have hre : |imJ α| < rePart α := by simp [α]
  have hnorm_a : ‖a‖ = 3 / 4 := by
    rw [Multicomplex.norm_eq_sup_projℂ]
    have hp0 : ‖Multicomplex.projℂ 1 0 a‖ = 3 / 4 := by
      rw [projℂ_zero_eq]; simp [a]
    have hp1 : ‖Multicomplex.projℂ 1 1 a‖ = 3 / 4 := by
      rw [projℂ_one_eq]; simp [a]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k
      · change ‖Multicomplex.projℂ 1 0 a‖ ≤ 3 / 4; rw [hp0]
      · change ‖Multicomplex.projℂ 1 1 a‖ ≤ 3 / 4; rw [hp1]
    · calc
        (3 / 4 : ℝ) = ‖Multicomplex.projℂ 1 0 a‖ := hp0.symm
        _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty
              (fun k ↦ ‖Multicomplex.projℂ 1 k a‖) :=
            Finset.le_sup' (fun k ↦ ‖Multicomplex.projℂ 1 k a‖) (Finset.mem_univ 0)
  have hp0_α : Multicomplex.projℂ 1 0 α = 1 + (4 : ℂ) * Complex.I := by
    rw [projℂ_zero_eq]; simp [α, Complex.real_smul]
  have hlr_gt : 8 / 5 < laplaceRadius (Multicomplex.projℂ 1 0 α) := by
    rw [hp0_α, laplaceRadius_def]
    have hre1 : (1 + (4 : ℂ) * Complex.I).re = 1 := by simp
    have him1 : (1 + (4 : ℂ) * Complex.I).im = 4 := by simp
    have hnorm1_le : ‖1 + (4 : ℂ) * Complex.I‖ ≤ 5 := by
      have hsq : Complex.normSq (1 + (4 : ℂ) * Complex.I) = 17 := by
        simp [Complex.normSq_apply]; norm_num
      rw [Complex.norm_def, hsq, Real.sqrt_le_iff]
      norm_num
    have hnorm1_pos : 0 < ‖1 + (4 : ℂ) * Complex.I‖ := by
      have : (0 : ℝ) < (1 + (4 : ℂ) * Complex.I).re := by simp
      exact lt_of_lt_of_le this (Complex.re_le_norm _)
    have harg_gt : 3 / 4 < (1 + (4 : ℂ) * Complex.I).arg := by
      have hpos_re : 0 < (1 + (4 : ℂ) * Complex.I).re := by simp
      have harg_lt : |(1 + (4 : ℂ) * Complex.I).arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos_re)
      have hpi4_gt : (3 / 4 : ℝ) < Real.pi / 4 := by linarith [Real.pi_gt_three]
      have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
      have htan_mono : StrictMonoOn Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo hθ).ne')
          fun θ hθ ↦ ?_
        rw [interior_Ioo] at hθ
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
        rw [(Real.hasDerivAt_tan hcos.ne').deriv]
        exact one_div_pos.mpr (sq_pos_of_pos hcos)
      have htan_eq : Real.tan (1 + (4 : ℂ) * Complex.I).arg = 4 := by
        rw [Complex.tan_arg, hre1, him1]; norm_num
      have hpi4_lt_arg : Real.pi / 4 < (1 + (4 : ℂ) * Complex.I).arg := by
        by_contra hle
        push Not at hle
        have hmono := htan_mono.monotoneOn
          ⟨(abs_lt.mp harg_lt).1, (abs_lt.mp harg_lt).2⟩
          ⟨by linarith [Real.pi_pos], hpi4_lt⟩ hle
        rw [htan_eq, Real.tan_pi_div_four] at hmono
        linarith
      linarith
    have hexp_gt : 8 < Real.exp (4 * (1 + (4 : ℂ) * Complex.I).arg) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : (8 : ℝ) ≤ Real.exp (3 : ℝ) := by
        have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ Real.exp 1 ^ (3 : ℕ) :=
          pow_le_pow_left₀ zero_le_two h1 3
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow ⊢
        exact hpow
      have h4 : Real.exp (3 : ℝ) < Real.exp (4 * (1 + (4 : ℂ) * Complex.I).arg) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hdiv_ge : (1 / 5 : ℝ) ≤ 1 / ‖1 + (4 : ℂ) * Complex.I‖ := by
      rw [div_le_div_iff₀ (by norm_num) hnorm1_pos]
      linarith
    rw [hre1, him1, Real.rpow_one]
    nlinarith [Real.exp_pos (4 * (1 + (4 : ℂ) * Complex.I).arg)]
  refine ⟨hre, by linarith, fun hml ↦ ?_⟩
  obtain ⟨_, ha0, _⟩ := (isValidMLParams_iff a α).mp hml
  have hnorm_a0 : ‖Multicomplex.projℂ 1 0 a‖ = 3 / 4 := by
    rw [projℂ_zero_eq]; simp [a]
  rw [hnorm_a0] at ha0
  linarith

/-- **Section 2.1 Remark (Non-real / non-positive density values)**: Verifies the paper's
explicit remark (`Sintu_1980_23123_12.tex`, line 224) that $F(x)$ takes values outside $[0, 1]$:
for $a = \frac{1}{2} j$ and $\alpha = 1$, `IsValidMLParams a α` holds and
$\int_0^\infty F(x)\,dx = 1$, yet $\mathrm{Im}_j(\mathrm{bcMLDensityReal}\,(\frac{1}{2} j)\,1\,0) =
\frac{1}{2} \ne 0$. -/
theorem erratum_density_non_real_witness :
    let a : Bicomplex := (2 : ℝ)⁻¹ • j
    let α : Bicomplex := 1
    IsValidMLParams a α ∧
      (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x) = 1 ∧
      imJ (bcMLDensityReal a α 0) = 1 / 2 := by
  intro a α
  have hα_per : α ∈ Multicomplex.multiperplex ℝ 2 := by
    rw [Multicomplex.mem_multiperplex_real_iff 1 α]
    intro k; fin_cases k <;> simp [α]
  have hre : |imJ α| < rePart α := by simp [α]
  have hnorm_a : ‖a‖ < 1 := by
    rw [Multicomplex.norm_eq_sup_projℂ]
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ ?_
    fin_cases k
    · change ‖Multicomplex.projℂ 1 0 a‖ < 1
      rw [projℂ_zero_eq]; simp [a, z1Part_j, z2Part_j]; norm_num
    · change ‖Multicomplex.projℂ 1 1 a‖ < 1
      rw [projℂ_one_eq]; simp [a, z1Part_j, z2Part_j]; norm_num
  have hml : IsValidMLParams a α :=
    (isValidMLParams_of_mem_multiperplex a hα_per).mpr ⟨hre, hnorm_a⟩
  have h0 : bcMLDensityReal a α 0 = 1 + a := by
    rw [bicomplex_eq_iff_projℂ]
    simp [α]
  have himJ : imJ (bcMLDensityReal a α 0) = 1 / 2 := by
    rw [h0]
    simp [a]
  exact ⟨hml, integral_bcMLDensityReal hml, himJ⟩

end Papers.arxiv_2411_13589
