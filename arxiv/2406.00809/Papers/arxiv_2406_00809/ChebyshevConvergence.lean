module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen, "Graph Neural Preconditioners for
   Iterative Solutions of Sparse Linear Systems", arXiv:2406.00809,
   https://arxiv.org/abs/2406.00809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2406_00809.FlexibleGMRES

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chebyshev Ellipse Bounds and Approximately Exponential FGMRES Convergence

Formalization of the Chebyshev polynomial ellipse bound and approximately exponential FGMRES
residual decay from Jie Chen, *Graph Neural Preconditioners for Iterative Solutions of Sparse
Linear Systems* (`arXiv:2406.00809`, Appendix D, `\label{app:exponential}`):

1. **Closed focal ellipse $E(c, d, a)$ in $\mathbb{C}$**: focal-distance definition
   `closedFocalEllipse c d a = {z : ℂ | ‖z - (c - d)‖ + ‖z - (c + d)‖ ≤ 2 * a}` and origin
   exclusion `(0 : ℂ) ∉ closedFocalEllipse c d a` for real parameters $0 < d \le a < c$.
2. **Joukowsky parameterization and Chebyshev ellipse maximum bound**: elliptic radius
   $\rho_a = (a + \sqrt{a^2 - d^2}) / d$, Bernstein semi-major identity
   $(\rho_a + \rho_a^{-1}) / 2 = a / d$, Chebyshev evaluation
   $T_m(a / d) = (\rho_a^m + \rho_a^{-m}) / 2$, and the uniform bound
   $\|T_m((c - z) / d)\| \le T_m(a / d)$ for all $z \in E(c, d, a)$.
3. **Scaled shifted Chebyshev polynomial and minimax bound**: normalized residual polynomial
   $p_m(z) = T_m((c - z) / d) / T_m(c / d) \in \mathcal{P}_m^{(1)}(\mathbb{C})$ and the spectral
   enclosure bound $\epsilon^{(m)}(\Sigma) \le T_m(a / d) / T_m(c / d)$.
4. **Asymptotic convergence factor and FGMRES exponential residual decay**: convergence factor
   $\eta = (a + \sqrt{a^2 - d^2}) / (c + \sqrt{c^2 - d^2}) \in (0, 1)$, non-asymptotic bound
   $T_m(a / d) / T_m(c / d) \le 2 \eta^m$, asymptotic limit
   $(T_m(a / d) / T_m(c / d)) / \eta^m \to 1$ as $m \to \infty$ (for $d < a$), and the resulting
   FGMRES bounds $\|r_m\|_2 \le \kappa_2(Y) (T_m(a / d) / T_m(c / d)) \|r_0\|_2 \le
   2 \kappa_2(Y) \eta^m \|r_0\|_2$.
5. **Non-vacuity check**: explicit `Fin 2` instantiation with $c = 4$, $d = 1$, $a = 2$, and
   eigenvalues $\sigma = (3, 5)$ on a non-symmetric matrix.

## Main declarations

- `Papers.arxiv_2406_00809.closedFocalEllipse`,
  `Papers.arxiv_2406_00809.zero_notMem_closedFocalEllipse_of_lt`.
- `Papers.arxiv_2406_00809.ellipseRadius`,
  `Papers.arxiv_2406_00809.ellipseConvergenceRate`,
  `Papers.arxiv_2406_00809.one_le_ellipseRadius`,
  `Papers.arxiv_2406_00809.bernsteinSemiMajor_ellipseRadius`,
  `Papers.arxiv_2406_00809.eval_chebyshevT_ofReal_div_eq`,
  `Papers.arxiv_2406_00809.norm_eval_chebyshevT_le_of_mem_closedFocalEllipse`.
- `Papers.arxiv_2406_00809.chebyshevShiftedPoly`,
  `Papers.arxiv_2406_00809.chebyshevShiftedPoly_mem_residualPolySet`,
  `Papers.arxiv_2406_00809.minimaxResidualPolyError_le_chebyshev_ratio`.
- `Papers.arxiv_2406_00809.ellipseConvergenceRate_pos`,
  `Papers.arxiv_2406_00809.ellipseConvergenceRate_lt_one`,
  `Papers.arxiv_2406_00809.chebyshev_ratio_le_two_mul_rate_pow`,
  `Papers.arxiv_2406_00809.tendsto_chebyshev_ratio_div_rate_pow`,
  `Papers.arxiv_2406_00809.fgmres_chebyshev_convergence_bound`,
  `Papers.arxiv_2406_00809.fgmres_exponential_convergence_bound`.
- `Papers.arxiv_2406_00809.nonvacuity_chebyshev_fin_two`.

## Source correspondence

- `iclr2025_conference.tex`, Appendix D:
  - Focal ellipse $E(c, d, a)$ excluding the origin: `closedFocalEllipse`,
    `zero_notMem_closedFocalEllipse_of_lt`.
  - Chebyshev maximum bound on $E(c, d, a)$ and Saad Eqn (6.119):
    `ellipseRadius`, `bernsteinSemiMajor_ellipseRadius`,
    `norm_eval_chebyshevT_le_of_mem_closedFocalEllipse`, `chebyshevShiftedPoly`,
    `chebyshevShiftedPoly_mem_residualPolySet`, `minimaxResidualPolyError_le_chebyshev_ratio`.
  - Asymptotic exponential rate and FGMRES residual decay: `ellipseConvergenceRate`,
    `ellipseConvergenceRate_pos`, `ellipseConvergenceRate_lt_one`,
    `chebyshev_ratio_le_two_mul_rate_pow`, `tendsto_chebyshev_ratio_div_rate_pow`,
    `fgmres_chebyshev_convergence_bound`, `fgmres_exponential_convergence_bound`.
-/

public section

namespace Papers.arxiv_2406_00809

open Polynomial Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Closed focal ellipse in the complex plane -/

section FocalEllipse

/-- The closed focal ellipse $E(c, d, a) \subset \mathbb{C}$ with center $c \in \mathbb{C}$,
focal distance $d \in \mathbb{C}$ (foci $c \pm d$), and semi-major axis $a \in \mathbb{R}$,
defined by $\{z \in \mathbb{C} \mid \|z - (c - d)\| + \|z - (c + d)\| \le 2a\}$. -/
def closedFocalEllipse (c d : ℂ) (a : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - (c - d)‖ + ‖z - (c + d)‖ ≤ 2 * a}

/-- Definitional expansion of `closedFocalEllipse`. -/
theorem closedFocalEllipse_def (c d : ℂ) (a : ℝ) :
    closedFocalEllipse c d a = {z : ℂ | ‖z - (c - d)‖ + ‖z - (c + d)‖ ≤ 2 * a} := by rfl

/-- Membership characterization for `closedFocalEllipse`. -/
@[simp, grind =] theorem mem_closedFocalEllipse_iff {c d : ℂ} {a : ℝ} {z : ℂ} :
    z ∈ closedFocalEllipse c d a ↔ ‖z - (c - d)‖ + ‖z - (c + d)‖ ≤ 2 * a := by rfl

/-- When $c, d, a \in \mathbb{R}$ satisfy $0 < d \le a < c$, the closed focal ellipse
$E(c, d, a)$ excludes the origin $0 \in \mathbb{C}$. -/
theorem zero_notMem_closedFocalEllipse_of_lt {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c) :
    (0 : ℂ) ∉ closedFocalEllipse (c : ℂ) (d : ℂ) a := by
  rw [mem_closedFocalEllipse_iff, not_le]
  have h1 : ‖(0 : ℂ) - ((c : ℂ) - (d : ℂ))‖ = c - d := by
    rw [zero_sub, norm_neg, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h2 : ‖(0 : ℂ) - ((c : ℂ) + (d : ℂ))‖ = c + d := by
    rw [zero_sub, norm_neg, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  linarith

end FocalEllipse

/-! ### 2. Joukowsky parameterization and Chebyshev bound on the focal ellipse -/

section JoukowskyChebyshevBound

/-- The outer Joukowsky circle radius $\rho_a = (a + \sqrt{a^2 - d^2}) / d$ corresponding to
semi-major axis $a$ and focal distance $d$. -/
noncomputable def ellipseRadius (d a : ℝ) : ℝ :=
  (a + Real.sqrt (a ^ 2 - d ^ 2)) / d

/-- Definitional expansion of `ellipseRadius`. -/
theorem ellipseRadius_def (d a : ℝ) :
    ellipseRadius d a = (a + Real.sqrt (a ^ 2 - d ^ 2)) / d := by rfl

/-- The asymptotic Chebyshev ellipse convergence factor
$\eta(c, d, a) = (a + \sqrt{a^2 - d^2}) / (c + \sqrt{c^2 - d^2})$. -/
noncomputable def ellipseConvergenceRate (c d a : ℝ) : ℝ :=
  (a + Real.sqrt (a ^ 2 - d ^ 2)) / (c + Real.sqrt (c ^ 2 - d ^ 2))

/-- Definitional expansion of `ellipseConvergenceRate`. -/
theorem ellipseConvergenceRate_def (c d a : ℝ) :
    ellipseConvergenceRate c d a =
      (a + Real.sqrt (a ^ 2 - d ^ 2)) / (c + Real.sqrt (c ^ 2 - d ^ 2)) := by rfl

/-- For $0 < d \le a$, the elliptic radius satisfies $1 \le \rho_a$. -/
theorem one_le_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    1 ≤ ellipseRadius d a := by
  rw [ellipseRadius_def, one_le_div hd]
  have hsqrt : 0 ≤ Real.sqrt (a ^ 2 - d ^ 2) := Real.sqrt_nonneg _
  linarith

/-- For $0 < d < a$, the elliptic radius satisfies $1 < \rho_a$. -/
theorem one_lt_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d < a) :
    1 < ellipseRadius d a := by
  rw [ellipseRadius_def, one_lt_div hd]
  have hsqrt : 0 < Real.sqrt (a ^ 2 - d ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

/-- For $0 < d \le a$, the elliptic radius is strictly positive. -/
theorem ellipseRadius_pos {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    0 < ellipseRadius d a :=
  zero_lt_one.trans_le (one_le_ellipseRadius hd hda)

private lemma ellipseRadius_inv {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    (ellipseRadius d a)⁻¹ = (a - Real.sqrt (a ^ 2 - d ^ 2)) / d := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hsq : Real.sqrt (a ^ 2 - d ^ 2) ^ 2 = a ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have hd0 : d ≠ 0 := hd.ne'
  rw [ellipseRadius_def]
  field_simp
  linear_combination -hsq

/-- The Bernstein semi-major axis $(\rho_a + \rho_a^{-1}) / 2$ of the elliptic radius
$\rho_a = (a + \sqrt{a^2 - d^2}) / d$ equals $a / d$ for $0 < d \le a$. -/
theorem bernsteinSemiMajor_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    Complex.bernsteinSemiMajor (ellipseRadius d a) = a / d := by
  rw [Complex.bernsteinSemiMajor_def, ellipseRadius_inv hd hda, ellipseRadius_def]
  ring

private lemma ofReal_eval_chebyshevT (k : ℤ) (x : ℝ) :
    Complex.ofReal (Polynomial.eval x (Polynomial.Chebyshev.T ℝ k)) =
      Polynomial.eval (x : ℂ) (Polynomial.Chebyshev.T ℂ k) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg n ih =>
    simp [Polynomial.Chebyshev.T_neg, ih]

private lemma joukowsky_ofReal_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    Complex.joukowsky (ellipseRadius d a : ℂ) = ((a / d : ℝ) : ℂ) := by
  have hsemi : ((Complex.bernsteinSemiMajor (ellipseRadius d a) : ℝ) : ℂ) = ((a / d : ℝ) : ℂ) :=
    congr_arg Complex.ofReal (bernsteinSemiMajor_ellipseRadius hd hda)
  rw [Complex.joukowsky_def, ← hsemi, Complex.bernsteinSemiMajor_def]
  push_cast
  rfl

/-- Laurent identity $T_m(a / d) = (\rho_a^m + \rho_a^{-m}) / 2$ in $\mathbb{C}$ for
$0 < d \le a$ and $m \in \mathbb{N}$. -/
theorem eval_chebyshevT_ofReal_div_eq {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (m : ℕ) :
    Complex.ofReal (Polynomial.eval (a / d) (Polynomial.Chebyshev.T ℝ m)) =
      ((ellipseRadius d a : ℂ) ^ m + ((ellipseRadius d a : ℂ) ^ m)⁻¹) / 2 := by
  have hρ0 : (ellipseRadius d a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ellipseRadius_pos hd hda).ne'
  rw [ofReal_eval_chebyshevT, ← joukowsky_ofReal_ellipseRadius hd hda,
    Complex.eval_chebyshevT_joukowsky hρ0 (m : ℤ), zpow_natCast, zpow_neg, zpow_natCast]

/-- For $0 < d \le a$ and $m \in \mathbb{N}$, $T_m(a / d) = (\rho_a^m + \rho_a^{-m}) / 2$ over
$\mathbb{R}$. -/
theorem eval_chebyshevT_real_div_eq {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ m).eval (a / d) =
      (ellipseRadius d a ^ m + (ellipseRadius d a ^ m)⁻¹) / 2 := by
  apply Complex.ofReal_injective
  rw [eval_chebyshevT_ofReal_div_eq hd hda m]
  push_cast
  rfl

/-- For $0 < d \le a$ and $m \in \mathbb{N}$, $T_m(a / d) > 0$. -/
theorem chebyshevT_ofReal_div_pos {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (m : ℕ) :
    0 < (Polynomial.Chebyshev.T ℝ m).eval (a / d) := by
  rw [eval_chebyshevT_real_div_eq hd hda m]
  have hρ : 0 < ellipseRadius d a := ellipseRadius_pos hd hda
  positivity

private lemma bernsteinSemiMajor_le_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Complex.bernsteinSemiMajor x ≤ Complex.bernsteinSemiMajor y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hmul : 1 ≤ x * y := by nlinarith
  have hdiff : Complex.bernsteinSemiMajor y - Complex.bernsteinSemiMajor x =
      (y - x) * (x * y - 1) / (2 * x * y) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]
    field_simp
    ring
  have hnn : 0 ≤ (y - x) * (x * y - 1) / (2 * x * y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hmul))
      (mul_pos (mul_pos two_pos hx0) hy0).le
  linarith

private lemma le_of_bernsteinSemiMajor_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : Complex.bernsteinSemiMajor x ≤ Complex.bernsteinSemiMajor y) : x ≤ y := by
  by_contra! hyx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hmul : 1 < y * x := by nlinarith
  have hdiff : Complex.bernsteinSemiMajor x - Complex.bernsteinSemiMajor y =
      (x - y) * (y * x - 1) / (2 * y * x) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]
    field_simp
    ring
  have hpos : 0 < (x - y) * (y * x - 1) / (2 * y * x) :=
    div_pos (mul_pos (sub_pos.mpr hyx) (sub_pos.mpr hmul)) (mul_pos (mul_pos two_pos hy0) hx0)
  linarith

private lemma exists_outer_joukowsky_preimage (w : ℂ) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ 1 ≤ ‖ζ‖ ∧ ζ ^ 2 - 2 * w * ζ + 1 = 0 ∧ Complex.joukowsky ζ = w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (w ^ 2 - 1)
  let ζ₀ : ℂ := w + s
  have hquad₀ : ζ₀ ^ 2 - 2 * w * ζ₀ + 1 = 0 := by
    dsimp only [ζ₀]
    linear_combination -hs
  have hζ₀ : ζ₀ ≠ 0 := by
    intro h0
    rw [h0] at hquad₀
    norm_num at hquad₀
  have hquad_jouk : ∀ ζ : ℂ, ζ ≠ 0 → ζ ^ 2 - 2 * w * ζ + 1 = 0 → Complex.joukowsky ζ = w := by
    intro ζ hζ hq
    rw [Complex.joukowsky_def]
    field_simp
    linear_combination hq
  by_cases hnorm : 1 ≤ ‖ζ₀‖
  · exact ⟨ζ₀, hζ₀, hnorm, hquad₀, hquad_jouk ζ₀ hζ₀ hquad₀⟩
  · push Not at hnorm
    have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ₀
    have hinv_ne : ζ₀⁻¹ ≠ 0 := inv_ne_zero hζ₀
    have hinv_norm : 1 ≤ ‖ζ₀⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ hζ₀_pos).mpr hnorm.le
    have hquad_inv : (ζ₀⁻¹) ^ 2 - 2 * w * ζ₀⁻¹ + 1 = 0 := by
      have hmul : ζ₀ ^ 2 * ((ζ₀⁻¹) ^ 2 - 2 * w * ζ₀⁻¹ + 1) = ζ₀ ^ 2 - 2 * w * ζ₀ + 1 := by
        field_simp
        ring
      rw [hquad₀] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hζ₀)
    exact ⟨ζ₀⁻¹, hinv_ne, hinv_norm, hquad_inv, hquad_jouk ζ₀⁻¹ hinv_ne hquad_inv⟩

private lemma norm_sub_one_add_norm_add_one_eq_of_quad {w ζ : ℂ} (hζ : ζ ≠ 0)
    (hq : ζ ^ 2 - 2 * w * ζ + 1 = 0) :
    ‖w - 1‖ + ‖w + 1‖ = ‖ζ‖ + ‖ζ‖⁻¹ := by
  have hr_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hr_ne : ‖ζ‖ ≠ 0 := hr_pos.ne'
  have h1 : 2 * ζ * (w - 1) = (ζ - 1) ^ 2 := by
    linear_combination -hq
  have h2 : 2 * ζ * (w + 1) = (ζ + 1) ^ 2 := by
    linear_combination -hq
  have hn1 : ‖w - 1‖ = ‖ζ - 1‖ ^ 2 / (2 * ‖ζ‖) := by
    have hnorm := congr_arg Norm.norm h1
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at hnorm
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr_ne)]
    linarith
  have hn2 : ‖w + 1‖ = ‖ζ + 1‖ ^ 2 / (2 * ‖ζ‖) := by
    have hnorm := congr_arg Norm.norm h2
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at hnorm
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr_ne)]
    linarith
  have hpar : ‖ζ - 1‖ ^ 2 + ‖ζ + 1‖ ^ 2 = 2 * (‖ζ‖ ^ 2 + 1) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  rw [hn1, hn2, ← add_div, hpar]
  field_simp

/-- Maximum modulus bound of the Chebyshev polynomial on the closed focal ellipse:
for $c, d, a \in \mathbb{R}$ with $0 < d \le a$ and any $z \in E(c, d, a)$,
$\|T_m((c - z) / d)\| \le T_m(a / d)$. -/
theorem norm_eval_chebyshevT_le_of_mem_closedFocalEllipse {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a)
    {z : ℂ} (hz : z ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a) (m : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ m).eval (((c : ℂ) - z) / (d : ℂ))‖ ≤
      (Polynomial.Chebyshev.T ℝ m).eval (a / d) := by
  let w : ℂ := ((c : ℂ) - z) / (d : ℂ)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hd_norm : ‖(d : ℂ)‖ = d := by
    rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hw_sub : ‖w - 1‖ = ‖z - ((c : ℂ) - (d : ℂ))‖ / d := by
    have heq : w - 1 = -((z - ((c : ℂ) - (d : ℂ))) / (d : ℂ)) := by
      dsimp only [w]
      field_simp
      ring
    rw [heq, norm_neg, norm_div, hd_norm]
  have hw_add : ‖w + 1‖ = ‖z - ((c : ℂ) + (d : ℂ))‖ / d := by
    have heq : w + 1 = -((z - ((c : ℂ) + (d : ℂ))) / (d : ℂ)) := by
      dsimp only [w]
      field_simp
      ring
    rw [heq, norm_neg, norm_div, hd_norm]
  have hw_sum : ‖w - 1‖ + ‖w + 1‖ ≤ 2 * (a / d) := by
    rw [hw_sub, hw_add, ← add_div]
    have hfocal : ‖z - ((c : ℂ) - (d : ℂ))‖ + ‖z - ((c : ℂ) + (d : ℂ))‖ ≤ 2 * a :=
      mem_closedFocalEllipse_iff.mp hz
    calc (‖z - ((c : ℂ) - (d : ℂ))‖ + ‖z - ((c : ℂ) + (d : ℂ))‖) / d
        ≤ (2 * a) / d := div_le_div_of_nonneg_right hfocal hd.le
      _ = 2 * (a / d) := by ring
  obtain ⟨ζ, hζ0, hζ1, hquad, hjouk⟩ := exists_outer_joukowsky_preimage w
  have hr_sum : ‖ζ‖ + ‖ζ‖⁻¹ ≤ 2 * (a / d) := by
    rw [← norm_sub_one_add_norm_add_one_eq_of_quad hζ0 hquad]
    exact hw_sum
  have hr_semi :
      Complex.bernsteinSemiMajor ‖ζ‖ ≤ Complex.bernsteinSemiMajor (ellipseRadius d a) := by
    rw [bernsteinSemiMajor_ellipseRadius hd hda, Complex.bernsteinSemiMajor_def]
    linarith
  have hr_le : ‖ζ‖ ≤ ellipseRadius d a :=
    le_of_bernsteinSemiMajor_le hζ1 (one_le_ellipseRadius hd hda) hr_semi
  have hrm_one : 1 ≤ ‖ζ‖ ^ m := one_le_pow₀ hζ1
  have hrm_le : ‖ζ‖ ^ m ≤ ellipseRadius d a ^ m :=
    pow_le_pow_left₀ (zero_le_one.trans hζ1) hr_le m
  have hrm_semi :
      Complex.bernsteinSemiMajor (‖ζ‖ ^ m) ≤
        Complex.bernsteinSemiMajor (ellipseRadius d a ^ m) :=
    bernsteinSemiMajor_le_of_one_le hrm_one hrm_le
  have hTm_norm :
      ‖(Polynomial.Chebyshev.T ℂ m).eval w‖ ≤ Complex.bernsteinSemiMajor (‖ζ‖ ^ m) := by
    have heval : (Polynomial.Chebyshev.T ℂ m).eval w = (ζ ^ m + (ζ ^ m)⁻¹) / 2 := by
      rw [← hjouk, Complex.eval_chebyshevT_joukowsky hζ0 (m : ℤ), zpow_natCast, zpow_neg,
        zpow_natCast]
    rw [heval, Complex.bernsteinSemiMajor_def, norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc ‖ζ ^ m + (ζ ^ m)⁻¹‖ ≤ ‖ζ ^ m‖ + ‖(ζ ^ m)⁻¹‖ := norm_add_le _ _
      _ = ‖ζ‖ ^ m + (‖ζ‖ ^ m)⁻¹ := by rw [norm_pow, norm_inv, norm_pow]
  rw [eval_chebyshevT_real_div_eq hd hda m, ← Complex.bernsteinSemiMajor_def]
  exact hTm_norm.trans hrm_semi

end JoukowskyChebyshevBound

/-! ### 3. Scaled shifted Chebyshev polynomial and minimax bound -/

section ScaledChebyshevPoly

/-- The normalized shifted Chebyshev polynomial
$p_m(z) = T_m((c - z) / d) / T_m(c / d) \in \mathbb{C}[X]$. -/
noncomputable def chebyshevShiftedPoly (c d : ℂ) (m : ℕ) : ℂ[X] :=
  Polynomial.C (((Polynomial.Chebyshev.T ℂ m).eval (c / d))⁻¹) *
    (Polynomial.Chebyshev.T ℂ m).comp (Polynomial.C (d⁻¹) * (Polynomial.C c - Polynomial.X))

/-- Definitional expansion of `chebyshevShiftedPoly`. -/
theorem chebyshevShiftedPoly_def (c d : ℂ) (m : ℕ) :
    chebyshevShiftedPoly c d m =
      Polynomial.C (((Polynomial.Chebyshev.T ℂ m).eval (c / d))⁻¹) *
        (Polynomial.Chebyshev.T ℂ m).comp
          (Polynomial.C (d⁻¹) * (Polynomial.C c - Polynomial.X)) := by
  rfl

/-- Evaluation of `chebyshevShiftedPoly c d m` at $z \in \mathbb{C}$. -/
@[simp, grind =] theorem chebyshevShiftedPoly_eval (c d : ℂ) (m : ℕ) (z : ℂ) :
    (chebyshevShiftedPoly c d m).eval z =
      (Polynomial.Chebyshev.T ℂ m).eval ((c - z) / d) /
        (Polynomial.Chebyshev.T ℂ m).eval (c / d) := by
  simp only [chebyshevShiftedPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul, mul_comm]

/-- The shifted Chebyshev polynomial has degree at most $m$. -/
theorem chebyshevShiftedPoly_mem_degreeLE (c d : ℂ) (m : ℕ) :
    chebyshevShiftedPoly c d m ∈ Polynomial.degreeLE ℂ m := by
  rw [Polynomial.mem_degreeLE]
  let q : ℂ[X] := Polynomial.C (d⁻¹) * (Polynomial.C c - Polynomial.X)
  have hq_deg : q.natDegree ≤ 1 := by
    calc q.natDegree
        ≤ (Polynomial.C c - Polynomial.X).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ max (Polynomial.C c).natDegree Polynomial.X.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp
  have hT_deg : (Polynomial.Chebyshev.T ℂ m).natDegree = m := by
    simp [Polynomial.Chebyshev.natDegree_T]
  have hcomp_deg : ((Polynomial.Chebyshev.T ℂ m).comp q).natDegree ≤ m := by
    calc ((Polynomial.Chebyshev.T ℂ m).comp q).natDegree
        ≤ (Polynomial.Chebyshev.T ℂ m).natDegree * q.natDegree := Polynomial.natDegree_comp_le
      _ ≤ m * 1 := by rw [hT_deg]; exact Nat.mul_le_mul_left m hq_deg
      _ = m := Nat.mul_one m
  have htot_deg : (chebyshevShiftedPoly c d m).natDegree ≤ m :=
    (Polynomial.natDegree_C_mul_le _ _).trans hcomp_deg
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr htot_deg)

/-- For real parameters $0 < d < c$, `chebyshevShiftedPoly (c : ℂ) (d : ℂ) m` belongs to the
degree-$m$ normalized residual polynomial set $\mathcal{P}_m^{(1)}(\mathbb{C})$. -/
theorem chebyshevShiftedPoly_mem_residualPolySet {c d : ℝ} (hd : 0 < d) (hdc : d < c) (m : ℕ) :
    chebyshevShiftedPoly (c : ℂ) (d : ℂ) m ∈ Polynomial.residualPolySet ℂ m := by
  rw [Polynomial.mem_residualPolySet_iff]
  refine ⟨chebyshevShiftedPoly_mem_degreeLE (c : ℂ) (d : ℂ) m, ?_⟩
  rw [chebyshevShiftedPoly_eval, sub_zero]
  have hpos : 0 < (Polynomial.Chebyshev.T ℝ m).eval (c / d) :=
    chebyshevT_ofReal_div_pos hd hdc.le m
  have hne : (Polynomial.Chebyshev.T ℂ m).eval ((c : ℂ) / (d : ℂ)) ≠ 0 := by
    have heq : (Polynomial.Chebyshev.T ℂ m).eval ((c : ℂ) / (d : ℂ)) =
        Complex.ofReal (Polynomial.eval (c / d) (Polynomial.Chebyshev.T ℝ m)) := by
      rw [ofReal_eval_chebyshevT, Complex.ofReal_div]
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact div_self hne

/-- **Saad Chebyshev minimax bound**: if every eigenvalue $\sigma_i$ lies in the closed focal
ellipse $E(c, d, a)$ with $0 < d \le a < c$, then
$$\epsilon^{(m)}(\Sigma) \le \frac{T_m(a / d)}{T_m(c / d)}.$$ -/
theorem minimaxResidualPolyError_le_chebyshev_ratio {n : Type*}
    {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    {σ : n → ℂ} (hσ : ∀ i : n, σ i ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a) (m : ℕ) :
    minimaxResidualPolyError σ m ≤
      (Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d) := by
  have hmem := chebyshevShiftedPoly_mem_residualPolySet hd (hda.trans_lt hac) m
  refine (minimaxResidualPolyError_le_of_mem_residualPolySet σ hmem).trans ?_
  have hden_pos : 0 < (Polynomial.Chebyshev.T ℝ m).eval (c / d) :=
    chebyshevT_ofReal_div_pos hd (hda.trans hac.le) m
  have hnum_pos : 0 < (Polynomial.Chebyshev.T ℝ m).eval (a / d) :=
    chebyshevT_ofReal_div_pos hd hda m
  have hden_norm :
      ‖(Polynomial.Chebyshev.T ℂ m).eval ((c : ℂ) / (d : ℂ))‖ =
        (Polynomial.Chebyshev.T ℝ m).eval (c / d) := by
    have heq : (Polynomial.Chebyshev.T ℂ m).eval ((c : ℂ) / (d : ℂ)) =
        Complex.ofReal (Polynomial.eval (c / d) (Polynomial.Chebyshev.T ℝ m)) := by
      rw [ofReal_eval_chebyshevT, Complex.ofReal_div]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  refine Real.iSup_le (fun i ↦ ?_) (div_nonneg hnum_pos.le hden_pos.le)
  rw [chebyshevShiftedPoly_eval, norm_div, hden_norm]
  exact div_le_div_of_nonneg_right
    (norm_eval_chebyshevT_le_of_mem_closedFocalEllipse hd hda (hσ i) m) hden_pos.le

end ScaledChebyshevPoly

/-! ### 4. Exponential convergence rate and FGMRES residual bounds -/

section ExponentialConvergence

/-- For $0 < d \le a$ and $a < c$, the ellipse convergence factor $\eta(c, d, a)$ is strictly
positive. -/
theorem ellipseConvergenceRate_pos {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c) :
    0 < ellipseConvergenceRate c d a := by
  rw [ellipseConvergenceRate_def]
  have ha_pos : 0 < a := hd.trans_le hda
  have hc_pos : 0 < c := ha_pos.trans hac
  have hnum : 0 < a + Real.sqrt (a ^ 2 - d ^ 2) := by positivity
  have hden : 0 < c + Real.sqrt (c ^ 2 - d ^ 2) := by positivity
  exact div_pos hnum hden

/-- For $0 < d \le a < c$, the ellipse convergence factor $\eta(c, d, a)$ satisfies $\eta < 1$. -/
theorem ellipseConvergenceRate_lt_one {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c) :
    ellipseConvergenceRate c d a < 1 := by
  rw [ellipseConvergenceRate_def]
  have ha_pos : 0 < a := hd.trans_le hda
  have hc_pos : 0 < c := ha_pos.trans hac
  have hden : 0 < c + Real.sqrt (c ^ 2 - d ^ 2) := by positivity
  rw [div_lt_one hden]
  have hsqrt_lt : Real.sqrt (a ^ 2 - d ^ 2) < Real.sqrt (c ^ 2 - d ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

private lemma ellipseConvergenceRate_eq_div_ellipseRadius {c d a : ℝ} (hd : 0 < d) :
    ellipseConvergenceRate c d a = ellipseRadius d a / ellipseRadius d c := by
  rw [ellipseConvergenceRate_def, ellipseRadius_def, ellipseRadius_def,
    div_div_div_cancel_right₀ hd.ne']

/-- Non-asymptotic Chebyshev ratio bound: for $0 < d \le a < c$ and every $m \in \mathbb{N}$,
$$\frac{T_m(a / d)}{T_m(c / d)} \le 2 \, \eta(c, d, a)^m.$$ -/
theorem chebyshev_ratio_le_two_mul_rate_pow {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d) ≤
      2 * (ellipseConvergenceRate c d a) ^ m := by
  let ρₐ : ℝ := ellipseRadius d a
  let ρc : ℝ := ellipseRadius d c
  have hρₐ_one : 1 ≤ ρₐ := one_le_ellipseRadius hd hda
  have hρₐ_pos : 0 < ρₐ := zero_lt_one.trans_le hρₐ_one
  have hρc_one : 1 ≤ ρc := one_le_ellipseRadius hd (hda.trans hac.le)
  have hρc_pos : 0 < ρc := zero_lt_one.trans_le hρc_one
  have hρₐm_one : 1 ≤ ρₐ ^ m := one_le_pow₀ hρₐ_one
  have hρₐm_pos : 0 < ρₐ ^ m := pow_pos hρₐ_pos m
  have hρcm_pos : 0 < ρc ^ m := pow_pos hρc_pos m
  have hnum_le : ρₐ ^ m + (ρₐ ^ m)⁻¹ ≤ 2 * ρₐ ^ m := by
    have hinv_le : (ρₐ ^ m)⁻¹ ≤ ρₐ ^ m :=
      ((inv_le_one₀ hρₐm_pos).mpr hρₐm_one).trans hρₐm_one
    linarith
  have hden_ge : ρc ^ m ≤ ρc ^ m + (ρc ^ m)⁻¹ := by
    have hinv_pos : 0 < (ρc ^ m)⁻¹ := inv_pos.mpr hρcm_pos
    linarith
  have hden_tot_pos : 0 < ρc ^ m + (ρc ^ m)⁻¹ := by linarith
  rw [eval_chebyshevT_real_div_eq hd hda m, eval_chebyshevT_real_div_eq hd (hda.trans hac.le) m,
    div_div_div_cancel_right₀ two_ne_zero, ellipseConvergenceRate_eq_div_ellipseRadius hd, div_pow]
  calc (ρₐ ^ m + (ρₐ ^ m)⁻¹) / (ρc ^ m + (ρc ^ m)⁻¹)
      ≤ (2 * ρₐ ^ m) / (ρc ^ m + (ρc ^ m)⁻¹) :=
        div_le_div_of_nonneg_right hnum_le hden_tot_pos.le
    _ ≤ (2 * ρₐ ^ m) / ρc ^ m :=
        div_le_div_of_nonneg_left (by positivity) hρcm_pos hden_ge
    _ = 2 * (ρₐ ^ m / ρc ^ m) := by ring

/-- Asymptotic Chebyshev ratio equivalence: for $0 < d < a < c$,
$$\lim_{m \to \infty} \frac{T_m(a / d) / T_m(c / d)}{\eta(c, d, a)^m} = 1.$$ -/
theorem tendsto_chebyshev_ratio_div_rate_pow {c d a : ℝ} (hd : 0 < d) (hda : d < a) (hac : a < c) :
    Tendsto
      (fun m : ℕ ↦
        ((Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d)) /
          (ellipseConvergenceRate c d a) ^ m)
      atTop (nhds 1) := by
  let ρₐ : ℝ := ellipseRadius d a
  let ρc : ℝ := ellipseRadius d c
  have hρₐ_gt : 1 < ρₐ := one_lt_ellipseRadius hd hda
  have hρₐ_pos : 0 < ρₐ := zero_lt_one.trans hρₐ_gt
  have hρc_gt : 1 < ρc := one_lt_ellipseRadius hd (hda.trans hac)
  have hρc_pos : 0 < ρc := zero_lt_one.trans hρc_gt
  have hdiv_pow : ∀ r : ℝ, 0 < r → ∀ m : ℕ, (r ^ m + (r ^ m)⁻¹) / r ^ m = 1 + (r⁻¹ ^ 2) ^ m := by
    intro r hr m
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    have hq : (r⁻¹ ^ 2) ^ m = (r ^ m)⁻¹ ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow]
    rw [hq]
    field_simp
  have hterm :
      (fun m : ℕ ↦
        ((Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d)) /
          (ellipseConvergenceRate c d a) ^ m) =
      fun m : ℕ ↦ (1 + (ρₐ⁻¹ ^ 2) ^ m) / (1 + (ρc⁻¹ ^ 2) ^ m) := by
    ext m
    rw [eval_chebyshevT_real_div_eq hd hda.le m,
      eval_chebyshevT_real_div_eq hd (hda.trans hac).le m,
      div_div_div_cancel_right₀ two_ne_zero, ellipseConvergenceRate_eq_div_ellipseRadius hd,
      div_pow, ← hdiv_pow ρₐ hρₐ_pos m, ← hdiv_pow ρc hρc_pos m]
    have hρₐm : ρₐ ^ m ≠ 0 := pow_ne_zero m hρₐ_pos.ne'
    have hρcm : ρc ^ m ≠ 0 := pow_ne_zero m hρc_pos.ne'
    have hden_ne : ρc ^ m + (ρc ^ m)⁻¹ ≠ 0 := by positivity
    dsimp only [ρₐ, ρc]
    field_simp
  rw [hterm]
  have hqₐ_nonneg : 0 ≤ ρₐ⁻¹ ^ 2 := sq_nonneg _
  have hqₐ_lt_one : ρₐ⁻¹ ^ 2 < 1 := by
    have hinv : ρₐ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρₐ_gt
    nlinarith [inv_pos.mpr hρₐ_pos]
  have hqc_nonneg : 0 ≤ ρc⁻¹ ^ 2 := sq_nonneg _
  have hqc_lt_one : ρc⁻¹ ^ 2 < 1 := by
    have hinv : ρc⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρc_gt
    nlinarith [inv_pos.mpr hρc_pos]
  have hnum : Tendsto (fun m : ℕ ↦ 1 + (ρₐ⁻¹ ^ 2) ^ m) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one hqₐ_nonneg hqₐ_lt_one)
  have hden : Tendsto (fun m : ℕ ↦ 1 + (ρc⁻¹ ^ 2) ^ m) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one hqc_nonneg hqc_lt_one)
  convert hnum.div hden (by norm_num) using 1
  norm_num

/-- **Chebyshev ellipse FGMRES convergence bound**: under the full-run Hessenberg
diagonalization $Y^{-1} H Y = \mathrm{diag}(\sigma_1, \dots, \sigma_n)$, if all eigenvalues
$\sigma_i$ lie in the closed focal ellipse $E(c, d, a)$ with $0 < d \le a < c$, then for every
$m \in \mathbb{N}$,
$$\|r_m\|_2 \le \kappa_2(Y) \, \frac{T_m(a / d)}{T_m(c / d)} \, \|r_0\|_2.$$ -/
theorem fgmres_chebyshev_convergence_bound {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} [NeZero n] (hn : Fintype.card I = n)
    {A : Matrix I I ℝ} (hA : IsUnit A) {b x₀ : EuclideanSpace ℝ I}
    {Z : Matrix I (Fin n) ℝ} {V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg)
    (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ}
    (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ)
    {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a)
    (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      Y.l2CondNumber *
        ((Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d)) *
        ‖b - A.toEuclideanLin x₀‖ := by
  have hcor := cor_fgmres hn hA hV hH hAZ hres₀ hY hHdiag m
  have hcheb := minimaxResidualPolyError_le_chebyshev_ratio hd hda hac hσ m
  exact hcor.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcheb Y.l2CondNumber_nonneg) (norm_nonneg _))

/-- **Approximately exponential FGMRES residual bound**: under the hypotheses of
`fgmres_chebyshev_convergence_bound`, the $m$-step FGMRES residual satisfies
$$\|r_m\|_2 \le 2 \, \kappa_2(Y) \, \eta(c, d, a)^m \, \|r_0\|_2, \qquad
\eta(c, d, a) = \frac{a + \sqrt{a^2 - d^2}}{c + \sqrt{c^2 - d^2}} \in (0, 1).$$ -/
theorem fgmres_exponential_convergence_bound {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} [NeZero n] (hn : Fintype.card I = n)
    {A : Matrix I I ℝ} (hA : IsUnit A) {b x₀ : EuclideanSpace ℝ I}
    {Z : Matrix I (Fin n) ℝ} {V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg)
    (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ}
    (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ)
    {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a)
    (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      2 * Y.l2CondNumber * (ellipseConvergenceRate c d a) ^ m *
        ‖b - A.toEuclideanLin x₀‖ := by
  have hcheb := fgmres_chebyshev_convergence_bound hn hA hV hH hAZ hres₀ hY hHdiag hd hda hac hσ m
  have hrate := chebyshev_ratio_le_two_mul_rate_pow hd hda hac m
  calc ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖
      ≤ Y.l2CondNumber *
          ((Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d)) *
          ‖b - A.toEuclideanLin x₀‖ := hcheb
    _ ≤ Y.l2CondNumber * (2 * (ellipseConvergenceRate c d a) ^ m) *
          ‖b - A.toEuclideanLin x₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate Y.l2CondNumber_nonneg) (norm_nonneg _)
    _ = 2 * Y.l2CondNumber * (ellipseConvergenceRate c d a) ^ m *
          ‖b - A.toEuclideanLin x₀‖ := by ring

end ExponentialConvergence

/-! ### 5. Concrete `Fin 2` non-vacuity check -/

section NonVacuity

/-- Concrete `Fin 2` non-vacuity witness for the focal ellipse $E(4, 1, 2)$ ($c = 4$, $d = 1$,
$a = 2$) and eigenvalues $\sigma = (3, 5)$ on a non-symmetric matrix
$A = \begin{pmatrix} 3 & 1 \\ 0 & 5 \end{pmatrix}$: verifies origin exclusion
$0 \notin E(4, 1, 2)$, focal-ellipse enclosure $\sigma_i \in E(4, 1, 2)$, convergence factor
$\eta(4, 1, 2) \in (0, 1)$, and the exponential FGMRES residual bound for every
$m \in \mathbb{N}$. -/
theorem nonvacuity_chebyshev_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (Z : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ)
      (Y : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℂ),
      Aᵀ ≠ A ∧ IsUnit A ∧
      σ = ![(3 : ℂ), (5 : ℂ)] ∧
      (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2 ∧
      (∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2) ∧
      0 < ellipseConvergenceRate 4 1 2 ∧
      ellipseConvergenceRate 4 1 2 < 1 ∧
      (∀ m : ℕ,
        ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
          2 * Y.l2CondNumber * (ellipseConvergenceRate 4 1 2) ^ m *
            ‖b - A.toEuclideanLin x₀‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![0, 5]]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := A
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (1 / 2 : ℂ)], ![0, 1]]
  let Yinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -(1 / 2 : ℂ)], ![0, 1]]
  let σ : Fin 2 → ℂ := ![(3 : ℂ), (5 : ℂ)]
  have hAnonsym : Aᵀ ≠ A := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  have hAunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by rw [Matrix.det_fin_two]; simp [A])
  have hV_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hH_hess : H.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> omega
  have hAZ : A * Z = (1 : Matrix (Fin 2) (Fin 2) ℝ) * H := by simp [Z, H]
  have hres₀ : b - A.toEuclideanLin x₀ =
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (EuclideanSpace.single 0 1) := by
    simp [b, x₀]
  have hYYinv : Y * Yinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Yinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hYunit : IsUnit Y := isUnit_iff_exists_inv.mpr ⟨Yinv, hYYinv⟩
  have hH_ℂ : H.map (algebraMap ℝ ℂ) = Matrix.of ![![(3 : ℂ), 1], ![0, 5]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, A]
  have hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ := by
    rw [Matrix.inv_eq_right_inv hYYinv, hH_ℂ]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
    · fin_cases j <;> simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2 := by
    simpa using zero_notMem_closedFocalEllipse_of_lt (c := 4) (d := 1) (a := 2)
      zero_lt_one (by norm_num) (by norm_num)
  have hσ : ∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2 := by
    intro i
    rw [mem_closedFocalEllipse_iff]
    fin_cases i
    · have hσ0 : σ ⟨0, by omega⟩ = 3 := by simp [σ]
      have h2 : ‖(3 : ℂ) - ((4 : ℂ) + (1 : ℂ))‖ = 2 := by
        have heq : (3 : ℂ) - ((4 : ℂ) + (1 : ℂ)) = -((2 : ℝ) : ℂ) := by norm_num
        rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hσ0, h2]
      norm_num
    · have hσ1 : σ ⟨1, by omega⟩ = 5 := by simp [σ]
      have h1 : ‖(5 : ℂ) - ((4 : ℂ) - (1 : ℂ))‖ = 2 := by
        have heq : (5 : ℂ) - ((4 : ℂ) - (1 : ℂ)) = ((2 : ℝ) : ℂ) := by norm_num
        rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hσ1, h1]
      norm_num
  have hrate_pos : 0 < ellipseConvergenceRate 4 1 2 :=
    ellipseConvergenceRate_pos zero_lt_one (by norm_num) (by norm_num)
  have hrate_lt : ellipseConvergenceRate 4 1 2 < 1 :=
    ellipseConvergenceRate_lt_one zero_lt_one (by norm_num) (by norm_num)
  have hbound := fgmres_exponential_convergence_bound (Fintype.card_fin 2) hAunit hV_orth hH_hess
    hAZ hres₀ hYunit hHdiag (c := 4) (d := 1) (a := 2) zero_lt_one (by norm_num) (by norm_num)
    (by simpa using hσ)
  exact ⟨A, b, x₀, Z, H, 1, Y, σ, hAnonsym, hAunit, rfl, hzero, hσ, hrate_pos, hrate_lt, hbound⟩

end NonVacuity

end Papers.arxiv_2406_00809
