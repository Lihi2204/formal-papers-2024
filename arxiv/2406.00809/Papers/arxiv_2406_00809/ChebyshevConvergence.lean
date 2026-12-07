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

Formalization of the Chebyshev ellipse bound and approximately exponential FGMRES decay from Jie
Chen, *Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems*
(`arXiv:2406.00809`, Appendix D), in full complex focal-ellipse
generality ($c, d \in \mathbb{C}$, $\|d\| \le a$, $0 \notin E(c, d, a)$, covering $c > 0$,
$c < 0$, vertical-axis $d \in i\mathbb{R}$, and circular $d = 0$) alongside real positive
specializations ($0 < d \le a < c$):

1. **Closed focal ellipse $E(c, d, a)$ in $\mathbb{C}$**: focal definition
   `closedFocalEllipse c d a`, effective center distance `focalCenterDist c d`, and exact origin
   exclusion `(0 : ℂ) ∉ closedFocalEllipse c d a ↔ a < focalCenterDist c d`.
2. **Joukowsky parameterization and Chebyshev maximum bound**: elliptic radius $\rho_a$, Bernstein
   identity, and $\|T_m((c - z) / d)\| \le T_m(a / \|d\|)$ on $E(c, d, a)$.
3. **Scaled shifted Chebyshev polynomial and minimax bound**: normalized residual polynomials and
   spectral enclosure bound $\epsilon^{(m)}(\Sigma) \le \mathrm{chebyshevEllipseBound}(c, d, a, m)$.
4. **Convergence factor and FGMRES residual decay**: complex factor $\eta(c, d, a) \in [0, 1)$,
   non-asymptotic bounds with $C(c, d)$ (and sharp factor $2$ for collinear parameters and even
   vertical-axis $m$), asymptotic limit $1$ when $\|d\| < a$, and FGMRES residual decay bounds.
5. **Non-vacuity checks**: explicit `Fin 2` witnesses for $c > 0$, $c < 0$, $d = 3i$, and $d = 0$.

## Main declarations & Source correspondence (`iclr2025_conference.tex`, Appendix D)

- Focal ellipse & origin exclusion: `closedFocalEllipse`, `focalCenterDist`,
  `zero_notMem_closedFocalEllipse_iff`, `zero_notMem_closedFocalEllipse_of_lt`.
- Joukowsky & Chebyshev ellipse bound: `ellipseRadius`, `ellipseConvergenceRate`,
  `complexEllipseConvergenceRate`, `norm_eval_chebyshevT_le_of_mem_closedFocalEllipse_complex`,
  `norm_eval_chebyshevT_le_of_mem_closedFocalEllipse`.
- Shifted Chebyshev polynomial & Saad Eqn (6.119): `chebyshevShiftedPoly`, `chebyshevEllipseBound`,
  `minimaxResidualPolyError_le_chebyshev_ratio`, `minimaxResidualPolyError_le_chebyshev_ratio_real`.
- Exponential convergence & FGMRES decay: `chebyshevEllipseConst`,
  `chebyshev_ratio_le_const_mul_rate_pow`, `chebyshev_ratio_le_two_mul_rate_pow`,
  `chebyshev_ratio_le_two_mul_rate_pow_even`, `tendsto_chebyshev_ratio_div_rate_pow`,
  `fgmres_chebyshev_convergence_bound`, `fgmres_exponential_convergence_bound`,
  `fgmres_exponential_convergence_bound_collinear`,
  `fgmres_asymptotic_exponential_convergence_bound`.
- Non-vacuity: `nonvacuity_chebyshev_fin_two`, `nonvacuity_chebyshev_complex_cases_fin_two`.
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

/-- Effective focal semi-distance from the origin `(‖c - d‖ + ‖c + d‖) / 2` for a complex
focal ellipse $E(c, d, a)$ with center $c \in \mathbb{C}$ and focal distance $d \in \mathbb{C}$. -/
noncomputable def focalCenterDist (c d : ℂ) : ℝ :=
  (‖c - d‖ + ‖c + d‖) / 2

/-- Definitional expansion of `focalCenterDist`. -/
theorem focalCenterDist_def (c d : ℂ) :
    focalCenterDist c d = (‖c - d‖ + ‖c + d‖) / 2 := by rfl

/-- The focal radius `‖d‖` never exceeds `focalCenterDist c d`. -/
theorem norm_le_focalCenterDist (c d : ℂ) : ‖d‖ ≤ focalCenterDist c d := by
  rw [focalCenterDist_def]
  have htri : ‖2 * d‖ ≤ ‖c + d‖ + ‖-(c - d)‖ := by
    calc ‖2 * d‖ = ‖(c + d) + (-(c - d))‖ := by ring_nf
      _ ≤ ‖c + d‖ + ‖-(c - d)‖ := norm_add_le _ _
  rw [norm_mul, Complex.norm_ofNat, norm_neg] at htri
  linarith

/-- Origin exclusion characterization: `0 ∉ E(c, d, a)` if and only if
`a < focalCenterDist c d`. -/
theorem zero_notMem_closedFocalEllipse_iff {c d : ℂ} {a : ℝ} :
    (0 : ℂ) ∉ closedFocalEllipse c d a ↔ a < focalCenterDist c d := by
  rw [mem_closedFocalEllipse_iff, not_le, focalCenterDist_def, zero_sub, zero_sub, norm_neg,
    norm_neg]
  constructor <;> intro h <;> linarith

/-- Origin exclusion in the circular case $d = 0$: `0 ∉ E(c, 0, a)` if and only if `a < ‖c‖`. -/
theorem zero_notMem_closedFocalEllipse_zero_iff {c : ℂ} {a : ℝ} :
    (0 : ℂ) ∉ closedFocalEllipse c 0 a ↔ a < ‖c‖ := by
  rw [zero_notMem_closedFocalEllipse_iff, focalCenterDist_def, sub_zero, add_zero]
  ring_nf

/-- In the circular case $d = 0$, `focalCenterDist c 0 = ‖c‖`. -/
theorem focalCenterDist_zero (c : ℂ) : focalCenterDist c 0 = ‖c‖ := by
  rw [focalCenterDist_def, sub_zero, add_zero]; ring

/-- For real parameters $c, d \in \mathbb{R}$ with $|d| \le |c|$ (including $c < 0$ or $d < 0$),
`focalCenterDist (c : ℂ) (d : ℂ) = |c|`. -/
theorem focalCenterDist_ofReal {c d : ℝ} (hdc : |d| ≤ |c|) :
    focalCenterDist (c : ℂ) (d : ℂ) = |c| := by
  rw [focalCenterDist_def, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc] at hdc ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self d).trans hdc)),
      abs_of_nonneg (by linarith [neg_abs_le d])]; ring
  · rw [abs_of_nonpos hc] at hdc ⊢
    rw [abs_of_nonpos (by linarith [neg_abs_le d]),
      abs_of_nonpos (by linarith [le_abs_self d])]; ring

/-- Origin exclusion for real parameters $c, d, a \in \mathbb{R}$ with $|d| \le a < |c|$
(covering both $c > 0$ and $c < 0$, and signed $d \in \mathbb{R}$). -/
theorem zero_notMem_closedFocalEllipse_of_abs_lt {c d a : ℝ} (hda : |d| ≤ a) (hac : a < |c|) :
    (0 : ℂ) ∉ closedFocalEllipse (c : ℂ) (d : ℂ) a := by
  rw [zero_notMem_closedFocalEllipse_iff, focalCenterDist_ofReal (hda.trans hac.le)]; exact hac

/-- For a vertical-axis ellipse ($c \in \mathbb{R}$, $d = i d_0$ with $d_0 \in \mathbb{R}$),
`focalCenterDist (c : ℂ) ((d₀ : ℂ) * Complex.I) = Real.sqrt (c ^ 2 + d₀ ^ 2)`. -/
theorem focalCenterDist_vertical (c d₀ : ℝ) :
    focalCenterDist (c : ℂ) ((d₀ : ℂ) * Complex.I) = Real.sqrt (c ^ 2 + d₀ ^ 2) := by
  have hnorm : ∀ s : ℝ, ‖(c : ℂ) + (s : ℂ) * Complex.I‖ = Real.sqrt (c ^ 2 + s ^ 2) :=
    fun s ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
  have hsub : (c : ℂ) - (d₀ : ℂ) * Complex.I = (c : ℂ) + ((-d₀ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [focalCenterDist_def, hsub, hnorm (-d₀), hnorm d₀, neg_sq]; ring

/-- Origin exclusion for a vertical-axis ellipse ($c \in \mathbb{R}$, $d = i d_0$) when
$a < \sqrt{c^2 + d_0^2}$. -/
theorem zero_notMem_closedFocalEllipse_vertical {c d₀ a : ℝ}
    (h : a < Real.sqrt (c ^ 2 + d₀ ^ 2)) :
    (0 : ℂ) ∉ closedFocalEllipse (c : ℂ) ((d₀ : ℂ) * Complex.I) a := by
  rw [zero_notMem_closedFocalEllipse_iff, focalCenterDist_vertical]; exact h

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

/-- General complex focal-ellipse asymptotic convergence factor
$\eta(c, d, a) = (a + \sqrt{a^2 - \|d\|^2}) / (C_{\mathrm{eff}}(c, d) +
\sqrt{C_{\mathrm{eff}}(c, d)^2 - \|d\|^2})$, where
$C_{\mathrm{eff}}(c, d) = (\|c - d\| + \|c + d\|)/2$.
Specializes to $(a + \sqrt{a^2 - d^2}) / (|c| + \sqrt{c^2 - d^2})$ for real $c, d$, to
$(a + \sqrt{a^2 - d_0^2}) / (|c| + \sqrt{c^2 + d_0^2})$ for vertical-axis $d = i d_0$, and to
$a / \|c\|$ for circular disks $d = 0$. -/
noncomputable def complexEllipseConvergenceRate (c d : ℂ) (a : ℝ) : ℝ :=
  (a + Real.sqrt (a ^ 2 - ‖d‖ ^ 2)) /
    (focalCenterDist c d + Real.sqrt (focalCenterDist c d ^ 2 - ‖d‖ ^ 2))

/-- Definitional expansion of `complexEllipseConvergenceRate`. -/
theorem complexEllipseConvergenceRate_def (c d : ℂ) (a : ℝ) :
    complexEllipseConvergenceRate c d a =
      (a + Real.sqrt (a ^ 2 - ‖d‖ ^ 2)) /
        (focalCenterDist c d + Real.sqrt (focalCenterDist c d ^ 2 - ‖d‖ ^ 2)) := by rfl

/-- For circular disks ($d = 0$, $0 \le a$), `complexEllipseConvergenceRate c 0 a = a / ‖c‖`. -/
theorem complexEllipseConvergenceRate_zero (c : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    complexEllipseConvergenceRate c 0 a = a / ‖c‖ := by
  rw [complexEllipseConvergenceRate_def, focalCenterDist_zero, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sqrt_sq ha, Real.sqrt_sq (norm_nonneg c)]
  by_cases hc : ‖c‖ = 0
  · simp [hc]
  · field_simp

/-- For real parameters $c, d \in \mathbb{R}$ with $|d| \le |c|$ (covering $c < 0$ and $d < 0$),
`complexEllipseConvergenceRate (c : ℂ) (d : ℂ) a` equals
`(a + Real.sqrt (a ^ 2 - d ^ 2)) / (|c| + Real.sqrt (c ^ 2 - d ^ 2))`. -/
theorem complexEllipseConvergenceRate_ofReal {c d : ℝ} (hdc : |d| ≤ |c|) (a : ℝ) :
    complexEllipseConvergenceRate (c : ℂ) (d : ℂ) a =
      (a + Real.sqrt (a ^ 2 - d ^ 2)) / (|c| + Real.sqrt (c ^ 2 - d ^ 2)) := by
  rw [complexEllipseConvergenceRate_def, focalCenterDist_ofReal hdc, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sq_abs]

/-- For real parameters $0 \le d \le a \le c$, `complexEllipseConvergenceRate` agrees with
`ellipseConvergenceRate`. -/
theorem complexEllipseConvergenceRate_ofReal_pos {c d a : ℝ} (hd : 0 ≤ d) (hda : d ≤ a)
    (hac : a ≤ c) :
    complexEllipseConvergenceRate (c : ℂ) (d : ℂ) a = ellipseConvergenceRate c d a := by
  have hdc : |d| ≤ |c| := by
    rw [abs_of_nonneg hd, abs_of_nonneg (hd.trans (hda.trans hac))]; exact hda.trans hac
  rw [complexEllipseConvergenceRate_ofReal hdc, ellipseConvergenceRate_def,
    abs_of_nonneg (hd.trans (hda.trans hac))]

/-- For a vertical-axis ellipse ($c \in \mathbb{R}$, $d = i d_0$ with $d_0 \in \mathbb{R}$),
`complexEllipseConvergenceRate (c : ℂ) ((d₀ : ℂ) * Complex.I) a` equals
`(a + Real.sqrt (a ^ 2 - d₀ ^ 2)) / (|c| + Real.sqrt (c ^ 2 + d₀ ^ 2))`. -/
theorem complexEllipseConvergenceRate_vertical (c d₀ a : ℝ) :
    complexEllipseConvergenceRate (c : ℂ) ((d₀ : ℂ) * Complex.I) a =
      (a + Real.sqrt (a ^ 2 - d₀ ^ 2)) / (|c| + Real.sqrt (c ^ 2 + d₀ ^ 2)) := by
  have hnorm : ‖(d₀ : ℂ) * Complex.I‖ = |d₀| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hsq : Real.sqrt (focalCenterDist (c : ℂ) ((d₀ : ℂ) * Complex.I) ^ 2 -
      ‖(d₀ : ℂ) * Complex.I‖ ^ 2) = |c| := by
    rw [focalCenterDist_vertical, hnorm, sq_abs, Real.sq_sqrt (by positivity)]
    have hsub : c ^ 2 + d₀ ^ 2 - d₀ ^ 2 = c ^ 2 := by ring
    rw [hsub, Real.sqrt_sq_eq_abs]
  rw [complexEllipseConvergenceRate_def, hsq, focalCenterDist_vertical, hnorm, sq_abs, add_comm |c|]

/-- For nonzero $d \in \mathbb{C}$, `complexEllipseConvergenceRate c d a` is the ratio of outer
Joukowsky radii `ellipseRadius ‖d‖ a / ellipseRadius ‖d‖ (focalCenterDist c d)`. -/
theorem complexEllipseConvergenceRate_eq_div_ellipseRadius {c d : ℂ} (hd : d ≠ 0) (a : ℝ) :
    complexEllipseConvergenceRate c d a =
      ellipseRadius ‖d‖ a / ellipseRadius ‖d‖ (focalCenterDist c d) := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [complexEllipseConvergenceRate_def, ellipseRadius_def, ellipseRadius_def,
    div_div_div_cancel_right₀ hd_pos.ne']

/-- For $0 < d \le a$, the elliptic radius satisfies $1 \le \rho_a$. -/
theorem one_le_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    1 ≤ ellipseRadius d a := by
  rw [ellipseRadius_def, one_le_div hd]; linarith [Real.sqrt_nonneg (a ^ 2 - d ^ 2)]

/-- For $0 < d < a$, the elliptic radius satisfies $1 < \rho_a$. -/
theorem one_lt_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d < a) :
    1 < ellipseRadius d a := by
  rw [ellipseRadius_def, one_lt_div hd]
  linarith [Real.sqrt_pos.mpr (show 0 < a ^ 2 - d ^ 2 by nlinarith)]

/-- For $0 < d \le a$, the elliptic radius is strictly positive. -/
theorem ellipseRadius_pos {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) : 0 < ellipseRadius d a :=
  zero_lt_one.trans_le (one_le_ellipseRadius hd hda)

private lemma ellipseRadius_inv {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    (ellipseRadius d a)⁻¹ = (a - Real.sqrt (a ^ 2 - d ^ 2)) / d := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hsq : Real.sqrt (a ^ 2 - d ^ 2) ^ 2 = a ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have hd0 : d ≠ 0 := hd.ne'; rw [ellipseRadius_def]; field_simp; linear_combination -hsq

/-- The Bernstein semi-major axis $(\rho_a + \rho_a^{-1}) / 2$ of the elliptic radius
$\rho_a = (a + \sqrt{a^2 - d^2}) / d$ equals $a / d$ for $0 < d \le a$. -/
theorem bernsteinSemiMajor_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    Complex.bernsteinSemiMajor (ellipseRadius d a) = a / d := by
  rw [Complex.bernsteinSemiMajor_def, ellipseRadius_inv hd hda, ellipseRadius_def]; ring

private lemma ofReal_eval_chebyshevT (k : ℤ) (x : ℝ) :
    Complex.ofReal (Polynomial.eval x (Polynomial.Chebyshev.T ℝ k)) =
      Polynomial.eval (x : ℂ) (Polynomial.Chebyshev.T ℂ k) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 => simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg n ih => simp [Polynomial.Chebyshev.T_neg, ih]

private lemma joukowsky_ofReal_ellipseRadius {d a : ℝ} (hd : 0 < d) (hda : d ≤ a) :
    Complex.joukowsky (ellipseRadius d a : ℂ) = ((a / d : ℝ) : ℂ) := by
  have hsemi : ((Complex.bernsteinSemiMajor (ellipseRadius d a) : ℝ) : ℂ) = ((a / d : ℝ) : ℂ) :=
    congr_arg Complex.ofReal (bernsteinSemiMajor_ellipseRadius hd hda)
  rw [Complex.joukowsky_def, ← hsemi, Complex.bernsteinSemiMajor_def]; push_cast; rfl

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
  apply Complex.ofReal_injective; rw [eval_chebyshevT_ofReal_div_eq hd hda m]; push_cast; rfl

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
  have hdiff : Complex.bernsteinSemiMajor y - Complex.bernsteinSemiMajor x =
      (y - x) * (x * y - 1) / (2 * x * y) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]; field_simp; ring
  have hnn : 0 ≤ (y - x) * (x * y - 1) / (2 * x * y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (by nlinarith))) (by positivity)
  linarith

private lemma le_of_bernsteinSemiMajor_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : Complex.bernsteinSemiMajor x ≤ Complex.bernsteinSemiMajor y) : x ≤ y := by
  by_contra! hyx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hdiff : Complex.bernsteinSemiMajor x - Complex.bernsteinSemiMajor y =
      (x - y) * (y * x - 1) / (2 * y * x) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]; field_simp; ring
  have hpos : 0 < (x - y) * (y * x - 1) / (2 * y * x) :=
    div_pos (mul_pos (sub_pos.mpr hyx) (sub_pos.mpr (by nlinarith))) (by positivity)
  linarith

private lemma exists_outer_joukowsky_preimage (w : ℂ) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ 1 ≤ ‖ζ‖ ∧ ζ ^ 2 - 2 * w * ζ + 1 = 0 ∧ Complex.joukowsky ζ = w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (w ^ 2 - 1)
  let ζ₀ : ℂ := w + s
  have hquad₀ : ζ₀ ^ 2 - 2 * w * ζ₀ + 1 = 0 := by dsimp only [ζ₀]; linear_combination -hs
  have hζ₀ : ζ₀ ≠ 0 := fun h0 ↦ by rw [h0] at hquad₀; norm_num at hquad₀
  have hjouk : ∀ ζ : ℂ, ζ ≠ 0 → ζ ^ 2 - 2 * w * ζ + 1 = 0 → Complex.joukowsky ζ = w := by
    intro ζ hζ hq; rw [Complex.joukowsky_def]; field_simp; linear_combination hq
  by_cases hnorm : 1 ≤ ‖ζ₀‖
  · exact ⟨ζ₀, hζ₀, hnorm, hquad₀, hjouk ζ₀ hζ₀ hquad₀⟩
  · push Not at hnorm
    have hinv_ne : ζ₀⁻¹ ≠ 0 := inv_ne_zero hζ₀
    have hinv_norm : 1 ≤ ‖ζ₀⁻¹‖ := by
      rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hζ₀)).mpr hnorm.le
    have hquad_inv : (ζ₀⁻¹) ^ 2 - 2 * w * ζ₀⁻¹ + 1 = 0 := by
      have hmul : ζ₀ ^ 2 * ((ζ₀⁻¹) ^ 2 - 2 * w * ζ₀⁻¹ + 1) = ζ₀ ^ 2 - 2 * w * ζ₀ + 1 := by
        field_simp; ring
      rw [hquad₀] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hζ₀)
    exact ⟨ζ₀⁻¹, hinv_ne, hinv_norm, hquad_inv, hjouk ζ₀⁻¹ hinv_ne hquad_inv⟩

private lemma norm_sub_one_add_norm_add_one_eq_of_quad {w ζ : ℂ} (hζ : ζ ≠ 0)
    (hq : ζ ^ 2 - 2 * w * ζ + 1 = 0) :
    ‖w - 1‖ + ‖w + 1‖ = ‖ζ‖ + ‖ζ‖⁻¹ := by
  have hr_ne : ‖ζ‖ ≠ 0 := (norm_pos_iff.mpr hζ).ne'
  have hn1 : ‖w - 1‖ = ‖ζ - 1‖ ^ 2 / (2 * ‖ζ‖) := by
    have hnorm := congr_arg Norm.norm (show 2 * ζ * (w - 1) = (ζ - 1) ^ 2 by linear_combination -hq)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at hnorm
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr_ne)]; linarith
  have hn2 : ‖w + 1‖ = ‖ζ + 1‖ ^ 2 / (2 * ‖ζ‖) := by
    have hnorm := congr_arg Norm.norm (show 2 * ζ * (w + 1) = (ζ + 1) ^ 2 by linear_combination -hq)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at hnorm
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr_ne)]; linarith
  have hpar : ‖ζ - 1‖ ^ 2 + ‖ζ + 1‖ ^ 2 = 2 * (‖ζ‖ ^ 2 + 1) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  rw [hn1, hn2, ← add_div, hpar]; field_simp

/-- Maximum modulus bound of the Chebyshev polynomial on a general complex closed focal ellipse:
for any $c, d \in \mathbb{C}$ with $d \ne 0$, $a \in \mathbb{R}$ with $\|d\| \le a$, and any
$z \in E(c, d, a)$, $\|T_m((c - z) / d)\| \le T_m(a / \|d\|)$. -/
theorem norm_eval_chebyshevT_le_of_mem_closedFocalEllipse_complex {c d : ℂ} {a : ℝ}
    (hd : d ≠ 0) (hda : ‖d‖ ≤ a) {z : ℂ} (hz : z ∈ closedFocalEllipse c d a) (m : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ m).eval ((c - z) / d)‖ ≤
      (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) := by
  let w : ℂ := (c - z) / d
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hw_sub : ‖w - 1‖ = ‖z - (c - d)‖ / ‖d‖ := by
    rw [show w - 1 = -((z - (c - d)) / d) by dsimp [w]; field_simp; ring, norm_neg, norm_div]
  have hw_add : ‖w + 1‖ = ‖z - (c + d)‖ / ‖d‖ := by
    rw [show w + 1 = -((z - (c + d)) / d) by dsimp [w]; field_simp; ring, norm_neg, norm_div]
  have hw_sum : ‖w - 1‖ + ‖w + 1‖ ≤ 2 * (a / ‖d‖) := by
    rw [hw_sub, hw_add, ← add_div]
    calc (‖z - (c - d)‖ + ‖z - (c + d)‖) / ‖d‖
        ≤ (2 * a) / ‖d‖ := div_le_div_of_nonneg_right (mem_closedFocalEllipse_iff.mp hz) hd_pos.le
      _ = 2 * (a / ‖d‖) := by ring
  obtain ⟨ζ, hζ0, hζ1, hquad, hjouk⟩ := exists_outer_joukowsky_preimage w
  have hr_sum : ‖ζ‖ + ‖ζ‖⁻¹ ≤ 2 * (a / ‖d‖) :=
    (norm_sub_one_add_norm_add_one_eq_of_quad hζ0 hquad) ▸ hw_sum
  have hr_semi :
      Complex.bernsteinSemiMajor ‖ζ‖ ≤ Complex.bernsteinSemiMajor (ellipseRadius ‖d‖ a) := by
    rw [bernsteinSemiMajor_ellipseRadius hd_pos hda, Complex.bernsteinSemiMajor_def]; linarith
  have hrm_semi : Complex.bernsteinSemiMajor (‖ζ‖ ^ m) ≤
      Complex.bernsteinSemiMajor (ellipseRadius ‖d‖ a ^ m) :=
    bernsteinSemiMajor_le_of_one_le (one_le_pow₀ hζ1) (pow_le_pow_left₀ (zero_le_one.trans hζ1)
      (le_of_bernsteinSemiMajor_le hζ1 (one_le_ellipseRadius hd_pos hda) hr_semi) m)
  have hTm_norm :
      ‖(Polynomial.Chebyshev.T ℂ m).eval w‖ ≤ Complex.bernsteinSemiMajor (‖ζ‖ ^ m) := by
    rw [← hjouk, Complex.eval_chebyshevT_joukowsky hζ0 (m : ℤ), zpow_natCast, zpow_neg,
      zpow_natCast, Complex.bernsteinSemiMajor_def, norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc ‖ζ ^ m + (ζ ^ m)⁻¹‖ ≤ ‖ζ ^ m‖ + ‖(ζ ^ m)⁻¹‖ := norm_add_le _ _
      _ = ‖ζ‖ ^ m + (‖ζ‖ ^ m)⁻¹ := by rw [norm_pow, norm_inv, norm_pow]
  rw [eval_chebyshevT_real_div_eq hd_pos hda m, ← Complex.bernsteinSemiMajor_def]
  exact hTm_norm.trans hrm_semi

/-- Maximum modulus bound of the Chebyshev polynomial on the closed focal ellipse:
for $c, d, a \in \mathbb{R}$ with $0 < d \le a$ and any $z \in E(c, d, a)$,
$\|T_m((c - z) / d)\| \le T_m(a / d)$. -/
theorem norm_eval_chebyshevT_le_of_mem_closedFocalEllipse {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a)
    {z : ℂ} (hz : z ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a) (m : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ m).eval (((c : ℂ) - z) / (d : ℂ))‖ ≤
      (Polynomial.Chebyshev.T ℝ m).eval (a / d) := by
  have hd_norm : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  have h := norm_eval_chebyshevT_le_of_mem_closedFocalEllipse_complex
    (Complex.ofReal_ne_zero.mpr hd.ne') (by rwa [hd_norm]) hz m
  rwa [hd_norm] at h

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
          (Polynomial.C (d⁻¹) * (Polynomial.C c - Polynomial.X)) := by rfl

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
  have hq_deg : q.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  have hcomp_deg : ((Polynomial.Chebyshev.T ℂ m).comp q).natDegree ≤ m :=
    Polynomial.natDegree_comp_le.trans (by
      have hT : (Polynomial.Chebyshev.T ℂ m).natDegree = m := by
        simp [Polynomial.Chebyshev.natDegree_T]
      rw [hT]; exact (Nat.mul_le_mul_left m hq_deg).trans (Nat.mul_one m).le)
  exact Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr ((Polynomial.natDegree_C_mul_le _ _).trans hcomp_deg))

/-- Outer Joukowsky preimage of `c / d` when `d ≠ 0`, `‖d‖ ≤ a`, and `0 ∉ E(c, d, a)`. -/
private lemma exists_outer_joukowsky_preimage_div {c d : ℂ} {a : ℝ}
    (hd : d ≠ 0) (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ ‖ζ‖ = ellipseRadius ‖d‖ (focalCenterDist c d) ∧ 1 < ‖ζ‖ ∧
      Complex.joukowsky ζ = c / d ∧
      ((c / d).im = 0 → ζ.im = 0) ∧
      ∀ m : ℕ, (Polynomial.Chebyshev.T ℂ m).eval (c / d) = (ζ ^ m + (ζ ^ m)⁻¹) / 2 := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hdc : ‖d‖ < focalCenterDist c d := hda.trans_lt (zero_notMem_closedFocalEllipse_iff.mp hzero)
  let ρc : ℝ := ellipseRadius ‖d‖ (focalCenterDist c d)
  obtain ⟨ζ, hζ0, hζ1, hquad, hjouk⟩ := exists_outer_joukowsky_preimage (c / d)
  have hw_sub : ‖c / d - 1‖ = ‖c - d‖ / ‖d‖ := by
    rw [show c / d - 1 = (c - d) / d by field_simp, norm_div]
  have hw_add : ‖c / d + 1‖ = ‖c + d‖ / ‖d‖ := by
    rw [show c / d + 1 = (c + d) / d by field_simp, norm_div]
  have hsemi : Complex.bernsteinSemiMajor ‖ζ‖ = Complex.bernsteinSemiMajor ρc := by
    rw [Complex.bernsteinSemiMajor_def, ← norm_sub_one_add_norm_add_one_eq_of_quad hζ0 hquad,
      hw_sub, hw_add, ← add_div, bernsteinSemiMajor_ellipseRadius hd_pos hdc.le,
      focalCenterDist_def]
    ring
  have hnorm_eq : ‖ζ‖ = ρc := le_antisymm
    (le_of_bernsteinSemiMajor_le hζ1 (one_le_ellipseRadius hd_pos hdc.le) hsemi.le)
    (le_of_bernsteinSemiMajor_le (one_le_ellipseRadius hd_pos hdc.le) hζ1 hsemi.ge)
  have hnorm_gt : 1 < ‖ζ‖ := hnorm_eq ▸ one_lt_ellipseRadius hd_pos hdc
  have hreal : (c / d).im = 0 → ζ.im = 0 := by
    intro him
    have hj_im : (Complex.joukowsky ζ).im = 0 := by rw [hjouk, him]
    have hinv_im : (ζ⁻¹).im = -ζ.im / ‖ζ‖ ^ 2 := by
      rw [Complex.inv_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_eq_norm_sq, div_eq_mul_inv]; ring
    have h1 : (Complex.joukowsky ζ).im = (ζ.im + (ζ⁻¹).im) / 2 := by
      rw [Complex.joukowsky_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.div_ofReal_im, Complex.add_im]
    rw [h1, hinv_im] at hj_im
    have hmul0 : ζ.im * (1 - (‖ζ‖ ^ 2)⁻¹) = 0 := by
      have h2 : ζ.im + -ζ.im / ‖ζ‖ ^ 2 = ζ.im * (1 - (‖ζ‖ ^ 2)⁻¹) := by ring
      linarith
    have hfac : 1 - (‖ζ‖ ^ 2)⁻¹ ≠ 0 := by
      have hinv : (‖ζ‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hfac
  exact ⟨ζ, hζ0, hnorm_eq, hnorm_gt, hjouk, hreal, fun m ↦ by
    rw [← hjouk, Complex.eval_chebyshevT_joukowsky hζ0 (m : ℤ), zpow_natCast, zpow_neg,
      zpow_natCast]⟩

/-- Whenever `d ≠ 0`, `‖d‖ ≤ a`, and `0 ∉ E(c, d, a)`, the denominator `T_m(c / d)` is nonzero
for every `m : ℕ`. -/
theorem eval_chebyshevT_div_ne_zero {c d : ℂ} {a : ℝ} (hd : d ≠ 0) (hda : ‖d‖ ≤ a)
    (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) (m : ℕ) :
    (Polynomial.Chebyshev.T ℂ m).eval (c / d) ≠ 0 := by
  obtain ⟨ζ, _, _, hζgt, _, _, heval⟩ := exists_outer_joukowsky_preimage_div hd hda hzero
  rw [heval m]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · refine div_ne_zero ?_ two_ne_zero
    intro hadd
    have hnorm := congr_arg Norm.norm (eq_neg_of_add_eq_zero_left hadd)
    rw [norm_neg, norm_inv, norm_pow] at hnorm
    have hgt : 1 < ‖ζ‖ ^ m := one_lt_pow₀ hζgt hm.ne'
    have hinv_lt : (‖ζ‖ ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith

/-- For general complex parameters $c, d \in \mathbb{C}$ with $d \ne 0$, $\|d\| \le a$, and
$0 \notin E(c, d, a)$, `chebyshevShiftedPoly c d m` belongs to $\mathcal{P}_m^{(1)}(\mathbb{C})$. -/
theorem chebyshevShiftedPoly_mem_residualPolySet_complex {c d : ℂ} {a : ℝ}
    (hd : d ≠ 0) (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) (m : ℕ) :
    chebyshevShiftedPoly c d m ∈ Polynomial.residualPolySet ℂ m := by
  rw [Polynomial.mem_residualPolySet_iff]
  refine ⟨chebyshevShiftedPoly_mem_degreeLE c d m, ?_⟩
  rw [chebyshevShiftedPoly_eval, sub_zero]
  exact div_self (eval_chebyshevT_div_ne_zero hd hda hzero m)

/-- For real parameters $0 < d < c$, `chebyshevShiftedPoly (c : ℂ) (d : ℂ) m` belongs to the
degree-$m$ normalized residual polynomial set $\mathcal{P}_m^{(1)}(\mathbb{C})$. -/
theorem chebyshevShiftedPoly_mem_residualPolySet {c d : ℝ} (hd : 0 < d) (hdc : d < c) (m : ℕ) :
    chebyshevShiftedPoly (c : ℂ) (d : ℂ) m ∈ Polynomial.residualPolySet ℂ m := by
  have hd_norm : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  exact chebyshevShiftedPoly_mem_residualPolySet_complex (Complex.ofReal_ne_zero.mpr hd.ne')
    hd_norm.le (zero_notMem_closedFocalEllipse_of_lt hd le_rfl hdc) m

/-- Circular-disk normalized residual polynomial $p_m(z) = (1 - z / c)^m$ used in the $d = 0$
limit. -/
private noncomputable def diskResidualPoly (c : ℂ) (m : ℕ) : ℂ[X] :=
  (1 - Polynomial.C (c⁻¹) * Polynomial.X) ^ m

private lemma diskResidualPoly_eval (c : ℂ) (m : ℕ) (z : ℂ) :
    (diskResidualPoly c m).eval z = (1 - c⁻¹ * z) ^ m := by simp [diskResidualPoly]

private lemma diskResidualPoly_mem_residualPolySet (c : ℂ) (m : ℕ) :
    diskResidualPoly c m ∈ Polynomial.residualPolySet ℂ m := by
  rw [Polynomial.mem_residualPolySet_iff]
  refine ⟨?_, by simp [diskResidualPoly_eval]⟩
  rw [Polynomial.mem_degreeLE]
  let q : ℂ[X] := 1 - Polynomial.C (c⁻¹) * Polynomial.X
  have hq_deg : q.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hpow_deg : (q ^ m).natDegree ≤ m :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m hq_deg).trans (Nat.mul_one m).le)
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hpow_deg)

private lemma norm_diskResidualPoly_eval_le {c : ℂ} {a : ℝ} (hc : c ≠ 0)
    {z : ℂ} (hz : z ∈ closedFocalEllipse c 0 a) (m : ℕ) :
    ‖(diskResidualPoly c m).eval z‖ ≤ (a / ‖c‖) ^ m := by
  have hdist : ‖z - c‖ ≤ a := by
    have hf : ‖z - (c - 0)‖ + ‖z - (c + 0)‖ ≤ 2 * a := mem_closedFocalEllipse_iff.mp hz
    rw [sub_zero, add_zero] at hf; linarith
  have h1 : 1 - c⁻¹ * z = (c - z) / c := by field_simp
  rw [diskResidualPoly_eval, h1, norm_pow, norm_div, norm_sub_rev]
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_le_div_of_nonneg_right hdist (norm_nonneg c)) m

/-- Chebyshev upper bound on the minimax residual polynomial error over a general complex focal
ellipse $E(c, d, a)$ excluding the origin:
- for $d \ne 0$, $T_m(a / \|d\|) / \|T_m(c / d)\|$;
- for the circular limit $d = 0$, $(a / \|c\|)^m$. -/
noncomputable def chebyshevEllipseBound (c d : ℂ) (a : ℝ) (m : ℕ) : ℝ :=
  if d = 0 then (a / ‖c‖) ^ m
  else (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) /
    ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖

/-- Definitional expansion of `chebyshevEllipseBound`. -/
theorem chebyshevEllipseBound_def (c d : ℂ) (a : ℝ) (m : ℕ) :
    chebyshevEllipseBound c d a m =
      if d = 0 then (a / ‖c‖) ^ m
      else (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) /
        ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ := by rfl

/-- In the circular case $d = 0$, `chebyshevEllipseBound c 0 a m = (a / ‖c‖) ^ m`. -/
@[simp, grind =] theorem chebyshevEllipseBound_zero (c : ℂ) (a : ℝ) (m : ℕ) :
    chebyshevEllipseBound c 0 a m = (a / ‖c‖) ^ m := by simp [chebyshevEllipseBound_def]

/-- When $d \ne 0$, `chebyshevEllipseBound c d a m` equals
$T_m(a / \|d\|) / \|T_m(c / d)\|$. -/
theorem chebyshevEllipseBound_of_ne_zero {c d : ℂ} (hd : d ≠ 0) (a : ℝ) (m : ℕ) :
    chebyshevEllipseBound c d a m =
      (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) /
        ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ := by simp [chebyshevEllipseBound_def, hd]

private lemma abs_eval_chebyshevT_real (m : ℕ) (x : ℝ) :
    |(Polynomial.Chebyshev.T ℝ m).eval x| = abs ((Polynomial.Chebyshev.T ℝ m).eval |x|) := by
  have heven : ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval (-x) =
      (-1 : ℝ) ^ k * (Polynomial.Chebyshev.T ℝ k).eval x := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simp
      · simp
      · have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        have hrec : ∀ y : ℝ, (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval y =
            2 * y * (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval y -
              (Polynomial.Chebyshev.T ℝ k).eval y := fun y ↦ by
          have hT := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
          rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
            show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega] at hT
          have hTy := congr_arg (Polynomial.eval y) hT
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X] at hTy
          exact hTy
        rw [hrec (-x), hrec x, h1, h0]
        ring
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have h' := congr_arg abs (heven m)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h'
    exact h'.symm

/-- For real parameters $c, d \in \mathbb{R}$ with $d \ne 0$ and $|d| \le a < |c|$
(covering both $c > 0$ and $c < 0$), `chebyshevEllipseBound (c : ℂ) (d : ℂ) a m` equals
$T_m(a / |d|) / T_m(|c| / |d|)$. -/
theorem chebyshevEllipseBound_ofReal {c d a : ℝ} (hd : d ≠ 0) (hda : |d| ≤ a) (hac : a < |c|)
    (m : ℕ) :
    chebyshevEllipseBound (c : ℂ) (d : ℂ) a m =
      (Polynomial.Chebyshev.T ℝ m).eval (a / |d|) /
        (Polynomial.Chebyshev.T ℝ m).eval (|c| / |d|) := by
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hd_norm : ‖(d : ℂ)‖ = |d| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have hden_pos : 0 < (Polynomial.Chebyshev.T ℝ m).eval (|c| / |d|) :=
    chebyshevT_ofReal_div_pos hd_pos (hda.trans hac.le) m
  have hden_norm : ‖(Polynomial.Chebyshev.T ℂ m).eval ((c : ℂ) / (d : ℂ))‖ =
      (Polynomial.Chebyshev.T ℝ m).eval (|c| / |d|) := by
    have heq : (Polynomial.Chebyshev.T ℂ m).eval ((c : ℂ) / (d : ℂ)) =
        Complex.ofReal ((Polynomial.Chebyshev.T ℝ m).eval (c / d)) := by
      rw [ofReal_eval_chebyshevT, Complex.ofReal_div]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_eval_chebyshevT_real, abs_div,
      abs_of_pos hden_pos]
  rw [chebyshevEllipseBound_of_ne_zero hd_ne, hd_norm, hden_norm]

/-- For positive real parameters $0 < d \le a < c$, `chebyshevEllipseBound (c : ℂ) (d : ℂ) a m`
reduces to $T_m(a / d) / T_m(c / d)$. -/
theorem chebyshevEllipseBound_ofReal_pos {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    (m : ℕ) :
    chebyshevEllipseBound (c : ℂ) (d : ℂ) a m =
      (Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d) := by
  have hc_pos : 0 < c := (hd.trans_le hda).trans hac
  rw [chebyshevEllipseBound_ofReal hd.ne' (by rwa [abs_of_nonneg hd.le])
    (by rwa [abs_of_nonneg hc_pos.le]), abs_of_nonneg hd.le, abs_of_nonneg hc_pos.le]

/-- `chebyshevEllipseBound c d a m` is nonnegative whenever `‖d‖ ≤ a`. -/
theorem chebyshevEllipseBound_nonneg {c d : ℂ} {a : ℝ} (hda : ‖d‖ ≤ a) (m : ℕ) :
    0 ≤ chebyshevEllipseBound c d a m := by
  rw [chebyshevEllipseBound_def]
  split_ifs with hd
  · exact pow_nonneg (div_nonneg ((norm_nonneg d).trans hda) (norm_nonneg c)) m
  · exact div_nonneg (chebyshevT_ofReal_div_pos (norm_pos_iff.mpr hd) hda m).le (norm_nonneg _)

/-- **Saad Chebyshev minimax bound** (general complex focal ellipse): if every eigenvalue $\sigma_i$
lies in the closed focal ellipse $E(c, d, a)$ ($c, d \in \mathbb{C}$, $\|d\| \le a$,
$0 \notin E(c, d, a)$), then
$$\epsilon^{(m)}(\Sigma) \le \mathrm{chebyshevEllipseBound}(c, d, a, m),$$
which equals $T_m(a / \|d\|) / \|T_m(c / d)\|$ for $d \ne 0$ and $(a / \|c\|)^m$ for $d = 0$.
This covers $c > 0$, $c < 0$, vertical-axis $d \in i\mathbb{R}$, and circular $d = 0$ ellipses. -/
theorem minimaxResidualPolyError_le_chebyshev_ratio {n : Type*}
    {c d : ℂ} {a : ℝ} (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a)
    {σ : n → ℂ} (hσ : ∀ i : n, σ i ∈ closedFocalEllipse c d a) (m : ℕ) :
    minimaxResidualPolyError σ m ≤ chebyshevEllipseBound c d a m := by
  by_cases hd : d = 0
  · subst hd
    have ha : 0 ≤ a := (norm_nonneg (0 : ℂ)).trans hda
    have hc : c ≠ 0 :=
      norm_pos_iff.mp (ha.trans_lt (zero_notMem_closedFocalEllipse_zero_iff.mp hzero))
    have hpt : ∀ i : n, ‖(diskResidualPoly c m).eval (σ i)‖ ≤ (a / ‖c‖) ^ m :=
      fun i ↦ norm_diskResidualPoly_eval_le hc (hσ i) m
    rw [chebyshevEllipseBound_zero]
    exact (minimaxResidualPolyError_le_of_mem_residualPolySet σ
      (diskResidualPoly_mem_residualPolySet c m) ⟨_, Set.forall_mem_range.mpr hpt⟩).trans
      (Real.iSup_le hpt (pow_nonneg (div_nonneg ha (norm_nonneg c)) m))
  · rw [chebyshevEllipseBound_of_ne_zero hd]
    have hpt : ∀ i : n, ‖(chebyshevShiftedPoly c d m).eval (σ i)‖ ≤
        (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) /
          ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ := fun i ↦ by
      rw [chebyshevShiftedPoly_eval, norm_div]
      exact div_le_div_of_nonneg_right
        (norm_eval_chebyshevT_le_of_mem_closedFocalEllipse_complex hd hda (hσ i) m) (norm_nonneg _)
    exact (minimaxResidualPolyError_le_of_mem_residualPolySet σ
      (chebyshevShiftedPoly_mem_residualPolySet_complex hd hda hzero m)
      ⟨_, Set.forall_mem_range.mpr hpt⟩).trans (Real.iSup_le hpt (div_nonneg
        (chebyshevT_ofReal_div_pos (norm_pos_iff.mpr hd) hda m).le (norm_nonneg _)))

/-- **Saad Chebyshev minimax bound (real positive specialization)**: for $0 < d \le a < c$,
$$\epsilon^{(m)}(\Sigma) \le \frac{T_m(a / d)}{T_m(c / d)}.$$ -/
theorem minimaxResidualPolyError_le_chebyshev_ratio_real {n : Type*}
    {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    {σ : n → ℂ} (hσ : ∀ i : n, σ i ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a) (m : ℕ) :
    minimaxResidualPolyError σ m ≤
      (Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d) := by
  have h := minimaxResidualPolyError_le_chebyshev_ratio
    (by rwa [show ‖(d : ℂ)‖ = d by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]])
    (zero_notMem_closedFocalEllipse_of_lt hd hda hac) hσ m
  rwa [chebyshevEllipseBound_ofReal_pos hd hda hac m] at h

end ScaledChebyshevPoly

/-! ### 4. Exponential convergence rate and FGMRES residual bounds -/

section ExponentialConvergence

/-- For $0 < d \le a$ and $a < c$, the ellipse convergence factor $\eta(c, d, a)$ is strictly
positive. -/
theorem ellipseConvergenceRate_pos {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c) :
    0 < ellipseConvergenceRate c d a := by
  have ha_pos : 0 < a := hd.trans_le hda; have hc_pos : 0 < c := ha_pos.trans hac
  rw [ellipseConvergenceRate_def]; positivity

/-- For $0 < d \le a < c$, the ellipse convergence factor $\eta(c, d, a)$ satisfies $\eta < 1$. -/
theorem ellipseConvergenceRate_lt_one {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c) :
    ellipseConvergenceRate c d a < 1 := by
  have hc_pos : 0 < c := (hd.trans_le hda).trans hac
  rw [ellipseConvergenceRate_def, div_lt_one (by positivity)]
  linarith [Real.sqrt_lt_sqrt (show 0 ≤ a ^ 2 - d ^ 2 by nlinarith)
    (show a ^ 2 - d ^ 2 < c ^ 2 - d ^ 2 by nlinarith)]

/-- For any complex focal ellipse $E(c, d, a)$ with $\|d\| \le a$ and $0 \notin E(c, d, a)$,
the convergence factor satisfies $0 \le \eta(c, d, a)$. -/
theorem complexEllipseConvergenceRate_nonneg {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) :
    0 ≤ complexEllipseConvergenceRate c d a := by
  have ha : 0 ≤ a := (norm_nonneg d).trans hda
  have hdist_pos : 0 < focalCenterDist c d :=
    ha.trans_lt (zero_notMem_closedFocalEllipse_iff.mp hzero)
  rw [complexEllipseConvergenceRate_def]; positivity

/-- When $0 < a$ (automatic whenever $d \ne 0$ and $\|d\| \le a$), $\|d\| \le a$, and
$0 \notin E(c, d, a)$, the convergence factor satisfies $0 < \eta(c, d, a)$. -/
theorem complexEllipseConvergenceRate_pos {c d : ℂ} {a : ℝ}
    (ha : 0 < a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) :
    0 < complexEllipseConvergenceRate c d a := by
  have hdist_pos : 0 < focalCenterDist c d := ha.trans (zero_notMem_closedFocalEllipse_iff.mp hzero)
  rw [complexEllipseConvergenceRate_def]; positivity

/-- For any complex focal ellipse $E(c, d, a)$ with $\|d\| \le a$ and $0 \notin E(c, d, a)$,
the convergence factor satisfies $\eta(c, d, a) < 1$. -/
theorem complexEllipseConvergenceRate_lt_one {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) :
    complexEllipseConvergenceRate c d a < 1 := by
  have hdist_gt : a < focalCenterDist c d := zero_notMem_closedFocalEllipse_iff.mp hzero
  have hdist_pos : 0 < focalCenterDist c d := ((norm_nonneg d).trans hda).trans_lt hdist_gt
  rw [complexEllipseConvergenceRate_def, div_lt_one (by positivity)]
  linarith [Real.sqrt_lt_sqrt (show 0 ≤ a ^ 2 - ‖d‖ ^ 2 by nlinarith [norm_nonneg d])
    (show a ^ 2 - ‖d‖ ^ 2 < focalCenterDist c d ^ 2 - ‖d‖ ^ 2 by nlinarith [norm_nonneg d])]

/-- Non-asymptotic prefactor $C(c, d)$ for the general complex Chebyshev ratio bound:
equals $1$ when $d = 0$, and $2 / (1 - \rho_c^{-2})$ when $d \ne 0$, where
$\rho_c = \mathrm{ellipseRadius}(\|d\|, C_{\mathrm{eff}}(c, d))$. -/
noncomputable def chebyshevEllipseConst (c d : ℂ) : ℝ :=
  if d = 0 then 1 else 2 / (1 - (ellipseRadius ‖d‖ (focalCenterDist c d))⁻¹ ^ 2)

/-- Definitional expansion of `chebyshevEllipseConst`. -/
theorem chebyshevEllipseConst_def (c d : ℂ) :
    chebyshevEllipseConst c d =
      if d = 0 then 1 else 2 / (1 - (ellipseRadius ‖d‖ (focalCenterDist c d))⁻¹ ^ 2) := by rfl

/-- In the circular case $d = 0$, `chebyshevEllipseConst c 0 = 1`. -/
@[simp, grind =] theorem chebyshevEllipseConst_zero (c : ℂ) :
    chebyshevEllipseConst c 0 = 1 := by simp [chebyshevEllipseConst_def]

/-- Whenever `‖d‖ ≤ a` and `0 ∉ E(c, d, a)`, `0 < chebyshevEllipseConst c d`. -/
theorem chebyshevEllipseConst_pos {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) :
    0 < chebyshevEllipseConst c d := by
  rw [chebyshevEllipseConst_def]
  split_ifs with hd
  · exact zero_lt_one
  · have hρc_gt : 1 < ellipseRadius ‖d‖ (focalCenterDist c d) := one_lt_ellipseRadius
      (norm_pos_iff.mpr hd) (hda.trans_lt (zero_notMem_closedFocalEllipse_iff.mp hzero))
    have hinv_pos : 0 < (ellipseRadius ‖d‖ (focalCenterDist c d))⁻¹ :=
      inv_pos.mpr (zero_lt_one.trans hρc_gt)
    have hinv_lt : (ellipseRadius ‖d‖ (focalCenterDist c d))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ hρc_gt
    exact div_pos two_pos (sub_pos.mpr (by nlinarith))

/-- General complex non-asymptotic Chebyshev ratio bound: for any $c, d \in \mathbb{C}$ and
$a \in \mathbb{R}$ with $\|d\| \le a$ and $0 \notin E(c, d, a)$, and every $m \in \mathbb{N}$,
$$\mathrm{chebyshevEllipseBound}(c, d, a, m) \le C(c, d) \, \eta(c, d, a)^m.$$ -/
theorem chebyshev_ratio_le_const_mul_rate_pow {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) (m : ℕ) :
    chebyshevEllipseBound c d a m ≤
      chebyshevEllipseConst c d * (complexEllipseConvergenceRate c d a) ^ m := by
  by_cases hd : d = 0
  · subst hd
    rw [chebyshevEllipseBound_zero, chebyshevEllipseConst_zero,
      complexEllipseConvergenceRate_zero c ((norm_nonneg (0 : ℂ)).trans hda), one_mul]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hdist_gt : a < focalCenterDist c d := zero_notMem_closedFocalEllipse_iff.mp hzero
    obtain ⟨ζc, _, hζc_norm, _, _, _, hT_eq⟩ := exists_outer_joukowsky_preimage_div hd hda hzero
    let ρₐ : ℝ := ellipseRadius ‖d‖ a
    let ρc : ℝ := ellipseRadius ‖d‖ (focalCenterDist c d)
    have hρₐ_one : 1 ≤ ρₐ := one_le_ellipseRadius hd_pos hda
    have hρₐ_pos : 0 < ρₐ := zero_lt_one.trans_le hρₐ_one
    have hρc_gt : 1 < ρc := one_lt_ellipseRadius hd_pos (hda.trans_lt hdist_gt)
    have hρc_pos : 0 < ρc := zero_lt_one.trans hρc_gt
    have hinv_pos : 0 < ρc⁻¹ := inv_pos.mpr hρc_pos
    have h1sub_pos : 0 < 1 - ρc⁻¹ ^ 2 := by
      have hinv_lt : ρc⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρc_gt
      nlinarith
    rw [chebyshevEllipseBound_of_ne_zero hd, chebyshevEllipseConst_def,
      ite_eq_right_iff.mpr (fun h ↦ (hd h).elim),
      complexEllipseConvergenceRate_eq_div_ellipseRadius hd, div_pow]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, norm_one,
        div_one, pow_zero, mul_one]
      rw [le_div_iff₀ h1sub_pos]; nlinarith [sq_pos_of_pos hinv_pos]
    · have hρₐm_pos : 0 < ρₐ ^ m := pow_pos hρₐ_pos m
      have hρcm_pos : 0 < ρc ^ m := pow_pos hρc_pos m
      have hnum_le : (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) ≤ ρₐ ^ m := by
        rw [eval_chebyshevT_real_div_eq hd_pos hda m]
        have hinv_le : (ρₐ ^ m)⁻¹ ≤ ρₐ ^ m :=
          ((inv_le_one₀ hρₐm_pos).mpr (one_le_pow₀ hρₐ_one)).trans (one_le_pow₀ hρₐ_one)
        linarith
      have hden_ge :
          ρc ^ m * (1 - ρc⁻¹ ^ 2) / 2 ≤ ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ := by
        rw [hT_eq m, norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ zero_le_two
        have htri : ρc ^ m - (ρc ^ m)⁻¹ ≤ ‖ζc ^ m + (ζc ^ m)⁻¹‖ := by
          have h1 := norm_sub_le (ζc ^ m + (ζc ^ m)⁻¹) (ζc ^ m)⁻¹
          rw [add_sub_cancel_right, norm_inv, norm_pow, hζc_norm] at h1
          linarith
        have hpow_le : (ρc ^ m)⁻¹ ^ 2 ≤ ρc⁻¹ ^ 2 := by
          have h1 : (ρc ^ m)⁻¹ ≤ ρc⁻¹ :=
            (inv_le_inv₀ hρcm_pos hρc_pos).mpr (le_self_pow₀ hρc_gt.le hm.ne')
          nlinarith [inv_pos.mpr hρcm_pos]
        have heq_sub : ρc ^ m - (ρc ^ m)⁻¹ = ρc ^ m * (1 - (ρc ^ m)⁻¹ ^ 2) := by
          have hne : ρc ^ m ≠ 0 := hρcm_pos.ne'; field_simp
        have hmul_le : ρc ^ m * (1 - ρc⁻¹ ^ 2) ≤ ρc ^ m * (1 - (ρc ^ m)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hρcm_pos.le
        linarith
      calc (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) /
            ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖
          ≤ ρₐ ^ m / (ρc ^ m * (1 - ρc⁻¹ ^ 2) / 2) :=
            div_le_div₀ hρₐm_pos.le hnum_le (by positivity) hden_ge
        _ = (2 / (1 - ρc⁻¹ ^ 2)) * (ρₐ ^ m / ρc ^ m) := by field_simp

/-- In the circular case $d = 0$, the bound is exact:
`chebyshevEllipseBound c 0 a m = (complexEllipseConvergenceRate c 0 a) ^ m`. -/
theorem chebyshev_ratio_eq_rate_pow_of_zero {c : ℂ} {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    chebyshevEllipseBound c 0 a m = (complexEllipseConvergenceRate c 0 a) ^ m := by
  rw [chebyshevEllipseBound_zero, complexEllipseConvergenceRate_zero c ha]

private lemma abs_add_inv_eq_abs_add_abs_inv {x : ℝ} (hx : x ≠ 0) :
    |x + x⁻¹| = |x| + |x|⁻¹ := by
  have hsq : (x + x⁻¹) ^ 2 = (|x| + |x|⁻¹) ^ 2 := by
    calc (x + x⁻¹) ^ 2 = x ^ 2 + 2 * (x * x⁻¹) + (x ^ 2)⁻¹ := by ring
      _ = |x| ^ 2 + 2 * (|x| * |x|⁻¹) + (|x|⁻¹) ^ 2 := by
          rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (abs_ne_zero.mpr hx), inv_pow, sq_abs]
      _ = (|x| + |x|⁻¹) ^ 2 := by ring
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (by positivity)]

private lemma chebyshev_ratio_le_two_of_den_ge {c d : ℂ} {a : ℝ} (hd : d ≠ 0)
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) (m : ℕ)
    (hden_ge : (ellipseRadius ‖d‖ (focalCenterDist c d)) ^ m ≤
      2 * ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖) :
    chebyshevEllipseBound c d a m ≤ 2 * (complexEllipseConvergenceRate c d a) ^ m := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let ρₐ : ℝ := ellipseRadius ‖d‖ a
  let ρc : ℝ := ellipseRadius ‖d‖ (focalCenterDist c d)
  have hρₐ_one : 1 ≤ ρₐ := one_le_ellipseRadius hd_pos hda
  have hρₐm_pos : 0 < ρₐ ^ m := pow_pos (zero_lt_one.trans_le hρₐ_one) m
  have hρcm_pos : 0 < ρc ^ m := pow_pos
    (ellipseRadius_pos hd_pos (hda.trans (zero_notMem_closedFocalEllipse_iff.mp hzero).le)) m
  have hinv_le : (ρₐ ^ m)⁻¹ ≤ ρₐ ^ m :=
    ((inv_le_one₀ hρₐm_pos).mpr (one_le_pow₀ hρₐ_one)).trans (one_le_pow₀ hρₐ_one)
  have hden_pos : 0 < ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ :=
    norm_pos_iff.mpr (eval_chebyshevT_div_ne_zero hd hda hzero m)
  rw [chebyshevEllipseBound_of_ne_zero hd, eval_chebyshevT_real_div_eq hd_pos hda m,
    complexEllipseConvergenceRate_eq_div_ellipseRadius hd, div_pow]
  calc ((ρₐ ^ m + (ρₐ ^ m)⁻¹) / 2) / ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖
      ≤ ρₐ ^ m / ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ ≤ ρₐ ^ m / (ρc ^ m / 2) := div_le_div_of_nonneg_left hρₐm_pos.le (by positivity) (by linarith)
    _ = 2 * (ρₐ ^ m / ρc ^ m) := by ring

/-- Non-asymptotic factor-2 Chebyshev ratio bound for collinear complex parameters
(`d = 0 ∨ (c / d).im = 0`, covering all real parameters $c, d \in \mathbb{R}$ with
$|d| \le a < |c|$, including $c < 0$ and $d < 0$, as well as circular $d = 0$):
$$\mathrm{chebyshevEllipseBound}(c, d, a, m) \le 2 \, \eta(c, d, a)^m.$$ -/
theorem chebyshev_ratio_le_two_mul_rate_pow {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a)
    (hcol : d = 0 ∨ (c / d).im = 0) (m : ℕ) :
    chebyshevEllipseBound c d a m ≤ 2 * (complexEllipseConvergenceRate c d a) ^ m := by
  have hzero_case : d = 0 →
      chebyshevEllipseBound c d a m ≤ 2 * (complexEllipseConvergenceRate c d a) ^ m := by
    rintro rfl
    rw [chebyshev_ratio_eq_rate_pow_of_zero ((norm_nonneg (0 : ℂ)).trans hda) m]
    linarith [pow_nonneg (complexEllipseConvergenceRate_nonneg hda hzero) m]
  rcases hcol with rfl | him
  · exact hzero_case rfl
  · by_cases hd : d = 0
    · exact hzero_case hd
    · obtain ⟨ζc, hζc_ne, hζc_norm, _, _, hζc_im, hT_eq⟩ :=
        exists_outer_joukowsky_preimage_div hd hda hzero
      have hζ_re : ζc = (ζc.re : ℂ) := Complex.ext rfl (by simp [hζc_im him])
      have hζ_re_ne : ζc.re ≠ 0 := fun h0 ↦ hζc_ne (by rw [hζ_re, h0, Complex.ofReal_zero])
      have hζ_abs : |ζc.re| = ellipseRadius ‖d‖ (focalCenterDist c d) := by
        calc |ζc.re| = ‖(ζc.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ = ‖ζc‖ := by rw [← hζ_re]
          _ = ellipseRadius ‖d‖ (focalCenterDist c d) := hζc_norm
      have hρcm_pos : 0 < (ellipseRadius ‖d‖ (focalCenterDist c d)) ^ m := pow_pos
        (ellipseRadius_pos (norm_pos_iff.mpr hd)
          (hda.trans (zero_notMem_closedFocalEllipse_iff.mp hzero).le)) m
      refine chebyshev_ratio_le_two_of_den_ge hd hda hzero m ?_
      rw [hT_eq m, norm_div, Complex.norm_ofNat]
      have heval_re : ζc ^ m + (ζc ^ m)⁻¹ = ((ζc.re ^ m + (ζc.re ^ m)⁻¹ : ℝ) : ℂ) := by
        rw [hζ_re]; push_cast; rfl
      rw [heval_re, Complex.norm_real, Real.norm_eq_abs,
        abs_add_inv_eq_abs_add_abs_inv (pow_ne_zero m hζ_re_ne), abs_pow, hζ_abs]
      linarith [inv_pos.mpr hρcm_pos]

/-- For vertical-axis ellipses ($c \in \mathbb{R}$, $d = i d_0$) and even $m = 2k$, the factor-2
Chebyshev ratio bound also holds without the $(1 - \rho_c^{-2})^{-1}$ penalty. -/
theorem chebyshev_ratio_le_two_mul_rate_pow_even {c d₀ a : ℝ}
    (hda : |d₀| ≤ a) (hzero : a < Real.sqrt (c ^ 2 + d₀ ^ 2)) {m : ℕ} (hm : Even m) :
    chebyshevEllipseBound (c : ℂ) ((d₀ : ℂ) * Complex.I) a m ≤
      2 * (complexEllipseConvergenceRate (c : ℂ) ((d₀ : ℂ) * Complex.I) a) ^ m := by
  let d : ℂ := (d₀ : ℂ) * Complex.I
  have hd_norm : ‖d‖ = |d₀| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hda' : ‖d‖ ≤ a := by rwa [hd_norm]
  have hzero' : (0 : ℂ) ∉ closedFocalEllipse (c : ℂ) d a :=
    zero_notMem_closedFocalEllipse_vertical hzero
  rcases eq_or_ne d₀ 0 with rfl | hd₀
  · exact chebyshev_ratio_le_two_mul_rate_pow hda' hzero' (Or.inl (by simp [d])) m
  · have hd_ne : d ≠ 0 := by simp [d, hd₀, Complex.I_ne_zero]
    rcases hm with ⟨k, rfl⟩
    let ρc : ℝ := ellipseRadius ‖d‖ (focalCenterDist (c : ℂ) d)
    have hρc_pos : 0 < ρc := ellipseRadius_pos (norm_pos_iff.mpr hd_ne)
      (hda'.trans (zero_notMem_closedFocalEllipse_iff.mp hzero').le)
    obtain ⟨ζc, hζc_ne, hζc_norm, _, hjouk, _, hT_eq⟩ :=
      exists_outer_joukowsky_preimage_div hd_ne hda' hzero'
    have hw_re : ((c : ℂ) / d).re = 0 := by
      have hd₀' : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₀
      rw [show (c : ℂ) / d = (-(c / d₀) : ℝ) * Complex.I by
        simp only [d]; rw [Complex.ofReal_neg, Complex.ofReal_div]
        field_simp; rw [Complex.I_sq]; ring]
      simp
    have hζ_re_or : ζc.re = 0 := by
      have hre : (Complex.joukowsky ζc).re = 0 := by rw [hjouk, hw_re]
      have hinv_re : (ζc⁻¹).re = ζc.re / ‖ζc‖ ^ 2 := by
        rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.normSq_eq_norm_sq, div_eq_mul_inv]; ring
      have hj_re : (Complex.joukowsky ζc).re = (ζc.re + (ζc⁻¹).re) / 2 := by
        rw [Complex.joukowsky_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.div_ofReal_re, Complex.add_re]
      rw [hj_re, hinv_re] at hre
      have hmul0 : ζc.re * (1 + (‖ζc‖ ^ 2)⁻¹) = 0 := by
        have h1 : ζc.re + ζc.re / ‖ζc‖ ^ 2 = ζc.re * (1 + (‖ζc‖ ^ 2)⁻¹) := by ring
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_right (by positivity)
    have hζ_eq : ζc = (ζc.im : ℂ) * Complex.I := Complex.ext (by simp [hζ_re_or]) (by simp)
    have hζ_im_ne : ζc.im ≠ 0 := fun h0 ↦
      hζc_ne (by rw [hζ_eq, h0, Complex.ofReal_zero, zero_mul])
    have hζ_abs : |ζc.im| = ρc := by
      calc |ζc.im| = ‖(ζc.im : ℂ) * Complex.I‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        _ = ‖ζc‖ := by rw [← hζ_eq]
        _ = ρc := hζc_norm
    have hζ2k : ζc ^ (k + k) = ((((-1 : ℝ) ^ k * ζc.im ^ (k + k)) : ℝ) : ℂ) := by
      conv_lhs => rw [hζ_eq]
      rw [mul_pow, show (k + k : ℕ) = 2 * k by ring, pow_mul Complex.I 2 k, Complex.I_sq]
      push_cast; ring
    refine chebyshev_ratio_le_two_of_den_ge hd_ne hda' hzero' (k + k) ?_
    rw [hT_eq (k + k), norm_div, Complex.norm_ofNat]
    have hsum_re : ζc ^ (k + k) + (ζc ^ (k + k))⁻¹ =
        ((((-1 : ℝ) ^ k * ζc.im ^ (k + k) +
          ((-1 : ℝ) ^ k * ζc.im ^ (k + k))⁻¹) : ℝ) : ℂ) := by rw [hζ2k]; push_cast; rfl
    have hne_real : (-1 : ℝ) ^ k * ζc.im ^ (k + k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero (k + k) hζ_im_ne)
    rw [hsum_re, Complex.norm_real, Real.norm_eq_abs, abs_add_inv_eq_abs_add_abs_inv hne_real,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, hζ_abs]
    linarith [inv_pos.mpr (pow_pos hρc_pos (k + k))]

/-- Non-asymptotic Chebyshev ratio bound (real positive specialization): for $0 < d \le a < c$
and every $m \in \mathbb{N}$,
$$\frac{T_m(a / d)}{T_m(c / d)} \le 2 \, \eta(c, d, a)^m.$$ -/
theorem chebyshev_ratio_le_two_mul_rate_pow_real {c d a : ℝ} (hd : 0 < d) (hda : d ≤ a)
    (hac : a < c) (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d) ≤
      2 * (ellipseConvergenceRate c d a) ^ m := by
  have hd_norm : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  have him : (((c : ℂ) / (d : ℂ))).im = 0 := by rw [← Complex.ofReal_div, Complex.ofReal_im]
  have h := chebyshev_ratio_le_two_mul_rate_pow (by rwa [hd_norm])
    (zero_notMem_closedFocalEllipse_of_lt hd hda hac) (Or.inr him) m
  rwa [chebyshevEllipseBound_ofReal_pos hd hda hac m,
    complexEllipseConvergenceRate_ofReal_pos hd.le hda hac.le] at h

/-- Asymptotic Chebyshev ratio equivalence (general complex focal ellipse): for any
$c, d \in \mathbb{C}$ and $a \in \mathbb{R}$ with $\|d\| < a$ and $0 \notin E(c, d, a)$
(covering $0 < d < a < c$, $c < 0$, vertical-axis $d \in i\mathbb{R}$, and circular $d = 0$ with
$0 < a < \|c\|$),
$$\lim_{m \to \infty} \frac{\mathrm{chebyshevEllipseBound}(c, d, a, m)}{\eta(c, d, a)^m} = 1.$$ -/
theorem tendsto_chebyshev_ratio_div_rate_pow {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ < a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a) :
    Tendsto
      (fun m : ℕ ↦ chebyshevEllipseBound c d a m / (complexEllipseConvergenceRate c d a) ^ m)
      atTop (nhds 1) := by
  by_cases hd : d = 0
  · subst hd
    have ha : 0 < a := by simpa using hda
    have hrate_pos : 0 < complexEllipseConvergenceRate c 0 a := by
      rw [complexEllipseConvergenceRate_zero c ha.le]
      exact div_pos ha (ha.trans (zero_notMem_closedFocalEllipse_zero_iff.mp hzero))
    rw [show (fun m : ℕ ↦
        chebyshevEllipseBound c 0 a m / (complexEllipseConvergenceRate c 0 a) ^ m) = fun _ ↦ 1
      from funext fun m ↦ by
        rw [chebyshev_ratio_eq_rate_pow_of_zero ha.le m, div_self (pow_ne_zero m hrate_pos.ne')]]
    exact tendsto_const_nhds
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    obtain ⟨ζc, hζc_ne, hζc_norm, _, _, _, hT_eq⟩ :=
      exists_outer_joukowsky_preimage_div hd hda.le hzero
    let ρₐ : ℝ := ellipseRadius ‖d‖ a
    let ρc : ℝ := ellipseRadius ‖d‖ (focalCenterDist c d)
    have hρₐ_gt : 1 < ρₐ := one_lt_ellipseRadius hd_pos hda
    have hρₐ_pos : 0 < ρₐ := zero_lt_one.trans hρₐ_gt
    have hρc_gt : 1 < ρc :=
      one_lt_ellipseRadius hd_pos (hda.trans (zero_notMem_closedFocalEllipse_iff.mp hzero))
    have hρc_pos : 0 < ρc := zero_lt_one.trans hρc_gt
    have hnum_eq : ∀ m : ℕ,
        (Polynomial.Chebyshev.T ℝ m).eval (a / ‖d‖) = ρₐ ^ m * (1 + (ρₐ⁻¹ ^ 2) ^ m) / 2 := by
      intro m
      have hρₐm : ρₐ ^ m ≠ 0 := pow_ne_zero m hρₐ_pos.ne'
      rw [eval_chebyshevT_real_div_eq hd_pos hda.le m,
        show (ρₐ⁻¹ ^ 2) ^ m = (ρₐ ^ m)⁻¹ * (ρₐ ^ m)⁻¹ by
          rw [← pow_mul, mul_comm 2 m, pow_mul, inv_pow, sq],
        mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hρₐm, one_mul]
    have hden_norm_eq : ∀ m : ℕ,
        ‖(Polynomial.Chebyshev.T ℂ m).eval (c / d)‖ =
          (ρc ^ m * ‖1 + (ζc⁻¹ ^ 2) ^ m‖) / 2 := by
      intro m; rw [hT_eq m, norm_div, Complex.norm_ofNat]
      have hmul : ζc ^ m + (ζc ^ m)⁻¹ = ζc ^ m * (1 + (ζc⁻¹ ^ 2) ^ m) := by
        rw [← pow_mul, mul_comm 2 m, pow_mul, inv_pow]
        have hzm : ζc ^ m ≠ 0 := pow_ne_zero m hζc_ne; field_simp
      rw [hmul, norm_mul, norm_pow, hζc_norm]
    have hterm :
        (fun m : ℕ ↦ chebyshevEllipseBound c d a m / (complexEllipseConvergenceRate c d a) ^ m) =
        fun m : ℕ ↦ (1 + (ρₐ⁻¹ ^ 2) ^ m) / ‖1 + (ζc⁻¹ ^ 2) ^ m‖ := by
      ext m
      have hρₐm : ρₐ ^ m ≠ 0 := pow_ne_zero m hρₐ_pos.ne'
      have hρcm : ρc ^ m ≠ 0 := pow_ne_zero m hρc_pos.ne'
      rw [chebyshevEllipseBound_of_ne_zero hd, hnum_eq m, hden_norm_eq m,
        div_div_div_cancel_right₀ two_ne_zero,
        complexEllipseConvergenceRate_eq_div_ellipseRadius hd, div_pow,
        div_eq_mul_inv ((ρₐ ^ m * (1 + (ρₐ⁻¹ ^ 2) ^ m)) / (ρc ^ m * ‖1 + (ζc⁻¹ ^ 2) ^ m‖)),
        inv_div, div_mul_div_comm,
        show (ρₐ ^ m * (1 + (ρₐ⁻¹ ^ 2) ^ m)) * ρc ^ m =
            ρₐ ^ m * ρc ^ m * (1 + (ρₐ⁻¹ ^ 2) ^ m) by ac_rfl,
        show (ρc ^ m * ‖1 + (ζc⁻¹ ^ 2) ^ m‖) * ρₐ ^ m =
            ρₐ ^ m * ρc ^ m * ‖1 + (ζc⁻¹ ^ 2) ^ m‖ by ac_rfl,
        mul_div_mul_left _ _ (mul_ne_zero hρₐm hρcm)]
    rw [hterm]
    have hqₐ_lt : ρₐ⁻¹ ^ 2 < 1 := by
      have hinv : ρₐ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρₐ_gt; nlinarith [inv_pos.mpr hρₐ_pos]
    have hqc_lt : ‖ζc⁻¹ ^ 2‖ < 1 := by
      rw [norm_pow, norm_inv, hζc_norm]
      have hinv : ρc⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρc_gt; nlinarith [inv_pos.mpr hρc_pos]
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hqₐ_lt)
    have hden := (continuous_norm.continuousAt).tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqc_lt))
    rw [show ‖(1 : ℂ) + 0‖ = 1 by simp] at hden
    have hres := hnum.div hden one_ne_zero
    rw [add_zero, div_one] at hres
    exact hres

/-- Asymptotic Chebyshev ratio equivalence (real positive specialization): for $0 < d < a < c$,
$$\lim_{m \to \infty} \frac{T_m(a / d) / T_m(c / d)}{\eta(c, d, a)^m} = 1.$$ -/
theorem tendsto_chebyshev_ratio_div_rate_pow_real {c d a : ℝ}
    (hd : 0 < d) (hda : d < a) (hac : a < c) :
    Tendsto
      (fun m : ℕ ↦
        ((Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d)) /
          (ellipseConvergenceRate c d a) ^ m)
      atTop (nhds 1) := by
  have hd_norm : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  have h := tendsto_chebyshev_ratio_div_rate_pow (c := (c : ℂ)) (d := (d : ℂ)) (a := a)
    (by rwa [hd_norm]) (zero_notMem_closedFocalEllipse_of_lt hd hda.le hac)
  have heq :
      (fun m : ℕ ↦ chebyshevEllipseBound (c : ℂ) (d : ℂ) a m /
        (complexEllipseConvergenceRate (c : ℂ) (d : ℂ) a) ^ m) =
      fun m : ℕ ↦ ((Polynomial.Chebyshev.T ℝ m).eval (a / d) /
        (Polynomial.Chebyshev.T ℝ m).eval (c / d)) / (ellipseConvergenceRate c d a) ^ m := by
    ext m
    rw [chebyshevEllipseBound_ofReal_pos hd hda.le hac m,
      complexEllipseConvergenceRate_ofReal_pos hd.le hda.le hac.le]
  rwa [heq] at h

/-- **Chebyshev ellipse FGMRES convergence bound** (general complex focal ellipse): under the
full-run Hessenberg diagonalization $Y^{-1} H Y = \mathrm{diag}(\sigma_1, \dots, \sigma_n)$, if
all eigenvalues $\sigma_i$ lie in $E(c, d, a)$ with $\|d\| \le a$ and $0 \notin E(c, d, a)$
(covering $c > 0$, $c < 0$, $d \in i\mathbb{R}$, and $d = 0$), then for every $m \in \mathbb{N}$,
$$\|r_m\|_2 \le \kappa_2(Y) \, \mathrm{chebyshevEllipseBound}(c, d, a, m) \, \|r_0\|_2.$$ -/
theorem fgmres_chebyshev_convergence_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [NeZero n] (hn : Fintype.card I = n) {A : Matrix I I ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ I} {Z V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg) (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ} (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ) {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a)
    (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse c d a) (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      Y.l2CondNumber * chebyshevEllipseBound c d a m * ‖b - A.toEuclideanLin x₀‖ :=
  (cor_fgmres hn hA hV hH hAZ hres₀ hY hHdiag m).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (minimaxResidualPolyError_le_chebyshev_ratio hda hzero hσ m) Y.l2CondNumber_nonneg)
      (norm_nonneg _))

/-- **Chebyshev ellipse FGMRES convergence bound (real positive specialization)**:
for $0 < d \le a < c$,
$$\|r_m\|_2 \le \kappa_2(Y) \, \frac{T_m(a / d)}{T_m(c / d)} \, \|r_0\|_2.$$ -/
theorem fgmres_chebyshev_convergence_bound_real {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [NeZero n] (hn : Fintype.card I = n) {A : Matrix I I ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ I} {Z V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg) (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ} (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ) {c d a : ℝ} (hd : 0 < d)
    (hda : d ≤ a) (hac : a < c) (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a)
    (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      Y.l2CondNumber *
        ((Polynomial.Chebyshev.T ℝ m).eval (a / d) / (Polynomial.Chebyshev.T ℝ m).eval (c / d)) *
        ‖b - A.toEuclideanLin x₀‖ := by
  have hd_norm : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  have h := fgmres_chebyshev_convergence_bound hn hA hV hH hAZ hres₀ hY hHdiag
    (by rwa [hd_norm]) (zero_notMem_closedFocalEllipse_of_lt hd hda hac) hσ m
  rwa [chebyshevEllipseBound_ofReal_pos hd hda hac m] at h

/-- **Approximately exponential FGMRES residual bound** (general complex focal ellipse):
under the hypotheses of `fgmres_chebyshev_convergence_bound`, the $m$-step FGMRES residual
satisfies $\|r_m\|_2 \le C(c, d) \, \kappa_2(Y) \, \eta(c, d, a)^m \, \|r_0\|_2$ with
$\eta(c, d, a) < 1$. -/
theorem fgmres_exponential_convergence_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [NeZero n] (hn : Fintype.card I = n) {A : Matrix I I ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ I} {Z V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg) (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ} (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ) {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a)
    (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse c d a) (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      chebyshevEllipseConst c d * Y.l2CondNumber * (complexEllipseConvergenceRate c d a) ^ m *
        ‖b - A.toEuclideanLin x₀‖ := by
  calc ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖
      ≤ Y.l2CondNumber * chebyshevEllipseBound c d a m * ‖b - A.toEuclideanLin x₀‖ :=
        fgmres_chebyshev_convergence_bound hn hA hV hH hAZ hres₀ hY hHdiag hda hzero hσ m
    _ ≤ Y.l2CondNumber * (chebyshevEllipseConst c d * (complexEllipseConvergenceRate c d a) ^ m) *
          ‖b - A.toEuclideanLin x₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (chebyshev_ratio_le_const_mul_rate_pow hda hzero m) Y.l2CondNumber_nonneg)
          (norm_nonneg _)
    _ = chebyshevEllipseConst c d * Y.l2CondNumber *
          (complexEllipseConvergenceRate c d a) ^ m * ‖b - A.toEuclideanLin x₀‖ := by ring

/-- **Factor-2 exponential FGMRES residual bound for collinear parameters**
(`d = 0 ∨ (c / d).im = 0`, covering real parameters with $c > 0$ or $c < 0$, and circular
disks $d = 0$): $\|r_m\|_2 \le 2 \, \kappa_2(Y) \, \eta(c, d, a)^m \, \|r_0\|_2$. -/
theorem fgmres_exponential_convergence_bound_collinear {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} [NeZero n] (hn : Fintype.card I = n) {A : Matrix I I ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ I} {Z V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg) (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ} (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ) {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ ≤ a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a)
    (hcol : d = 0 ∨ (c / d).im = 0) (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse c d a)
    (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      2 * Y.l2CondNumber * (complexEllipseConvergenceRate c d a) ^ m *
        ‖b - A.toEuclideanLin x₀‖ := by
  calc ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖
      ≤ Y.l2CondNumber * chebyshevEllipseBound c d a m * ‖b - A.toEuclideanLin x₀‖ :=
        fgmres_chebyshev_convergence_bound hn hA hV hH hAZ hres₀ hY hHdiag hda hzero hσ m
    _ ≤ Y.l2CondNumber * (2 * (complexEllipseConvergenceRate c d a) ^ m) *
          ‖b - A.toEuclideanLin x₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (chebyshev_ratio_le_two_mul_rate_pow hda hzero hcol m) Y.l2CondNumber_nonneg)
          (norm_nonneg _)
    _ = 2 * Y.l2CondNumber * (complexEllipseConvergenceRate c d a) ^ m *
          ‖b - A.toEuclideanLin x₀‖ := by ring

/-- **Approximately exponential FGMRES residual bound (real positive specialization)**:
for $0 < d \le a < c$, $\|r_m\|_2 \le 2 \, \kappa_2(Y) \, \eta(c, d, a)^m \, \|r_0\|_2$. -/
theorem fgmres_exponential_convergence_bound_real {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [NeZero n] (hn : Fintype.card I = n) {A : Matrix I I ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ I} {Z V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg) (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ} (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ) {c d a : ℝ} (hd : 0 < d)
    (hda : d ≤ a) (hac : a < c) (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse (c : ℂ) (d : ℂ) a)
    (m : ℕ) :
    ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
      2 * Y.l2CondNumber * (ellipseConvergenceRate c d a) ^ m * ‖b - A.toEuclideanLin x₀‖ := by
  have hd_norm : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  have him : (((c : ℂ) / (d : ℂ))).im = 0 := by rw [← Complex.ofReal_div, Complex.ofReal_im]
  have h := fgmres_exponential_convergence_bound_collinear hn hA hV hH hAZ hres₀ hY hHdiag
    (by rwa [hd_norm]) (zero_notMem_closedFocalEllipse_of_lt hd hda hac) (Or.inr him) hσ m
  rwa [complexEllipseConvergenceRate_ofReal_pos hd.le hda hac.le] at h

/-- **Asymptotic exponential FGMRES residual bound** (general complex focal ellipse):
whenever $\|d\| < a$ and $0 \notin E(c, d, a)$ (including vertical-axis $d \in i\mathbb{R}$,
negative $c < 0$, and circular $d = 0$), for every $\varepsilon > 0$ and all sufficiently large $m$,
$$\|r_m\|_2 \le (1 + \varepsilon) \, \kappa_2(Y) \, \eta(c, d, a)^m \, \|r_0\|_2.$$ -/
theorem fgmres_asymptotic_exponential_convergence_bound {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} [NeZero n] (hn : Fintype.card I = n) {A : Matrix I I ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ I} {Z V : Matrix I (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hV : Vᵀ * V = 1) (hH : H.IsUpperHessenberg) (hAZ : A * Z = V * H)
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {Y : Matrix (Fin n) (Fin n) ℂ} {σ : Fin n → ℂ} (hY : IsUnit Y)
    (hHdiag : Y⁻¹ * H.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ) {c d : ℂ} {a : ℝ}
    (hda : ‖d‖ < a) (hzero : (0 : ℂ) ∉ closedFocalEllipse c d a)
    (hσ : ∀ i : Fin n, σ i ∈ closedFocalEllipse c d a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
        (1 + ε) * Y.l2CondNumber * (complexEllipseConvergenceRate c d a) ^ m *
          ‖b - A.toEuclideanLin x₀‖ := by
  have hrate_pos : 0 < complexEllipseConvergenceRate c d a :=
    complexEllipseConvergenceRate_pos ((norm_nonneg d).trans_lt hda) hzero
  have hev : ∀ᶠ m in atTop,
      chebyshevEllipseBound c d a m / (complexEllipseConvergenceRate c d a) ^ m ≤ 1 + ε :=
    (tendsto_chebyshev_ratio_div_rate_pow hda hzero).eventually (Iic_mem_nhds (by linarith))
  refine hev.mono (fun m hm ↦ ?_)
  have hbound : chebyshevEllipseBound c d a m ≤
      (1 + ε) * (complexEllipseConvergenceRate c d a) ^ m :=
    (div_le_iff₀ (pow_pos hrate_pos m)).mp hm
  calc ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖
      ≤ Y.l2CondNumber * chebyshevEllipseBound c d a m * ‖b - A.toEuclideanLin x₀‖ :=
        fgmres_chebyshev_convergence_bound hn hA hV hH hAZ hres₀ hY hHdiag hda.le hzero hσ m
    _ ≤ Y.l2CondNumber * ((1 + ε) * (complexEllipseConvergenceRate c d a) ^ m) *
          ‖b - A.toEuclideanLin x₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound Y.l2CondNumber_nonneg)
          (norm_nonneg _)
    _ = (1 + ε) * Y.l2CondNumber * (complexEllipseConvergenceRate c d a) ^ m *
          ‖b - A.toEuclideanLin x₀‖ := by ring

end ExponentialConvergence

/-! ### 5. Concrete `Fin 2` non-vacuity checks -/

section NonVacuity

private def fin2TriA (a₁₁ a₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a₁₁, 1], ![0, a₂₂]]

private noncomputable def fin2TriY (a₁₁ a₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), ((a₂₂ - a₁₁ : ℝ) : ℂ)⁻¹], ![0, 1]]

private lemma fin2Tri_setup {a₁₁ a₂₂ : ℝ} (h1 : a₁₁ ≠ 0) (h2 : a₂₂ ≠ 0) (hne : a₁₁ ≠ a₂₂) :
    (fin2TriA a₁₁ a₂₂)ᵀ ≠ fin2TriA a₁₁ a₂₂ ∧ IsUnit (fin2TriA a₁₁ a₂₂) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 ∧ (fin2TriA a₁₁ a₂₂).IsUpperHessenberg ∧
    fin2TriA a₁₁ a₂₂ * (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * fin2TriA a₁₁ a₂₂ ∧
    (EuclideanSpace.single 0 (1 : ℝ) -
      (fin2TriA a₁₁ a₂₂).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2))) =
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (EuclideanSpace.single 0 1) ∧
    IsUnit (fin2TriY a₁₁ a₂₂) ∧
    (fin2TriY a₁₁ a₂₂)⁻¹ * (fin2TriA a₁₁ a₂₂).map (algebraMap ℝ ℂ) * fin2TriY a₁₁ a₂₂ =
      Matrix.diagonal ![(a₁₁ : ℂ), (a₂₂ : ℂ)] := by
  let δ : ℂ := ((a₂₂ - a₁₁ : ℝ) : ℂ)⁻¹
  let Yinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -δ], ![0, 1]]
  have hYYinv : fin2TriY a₁₁ a₂₂ * Yinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fin2TriY, Yinv, δ, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiff : (a₂₂ : ℂ) - (a₁₁ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne.symm
  have hA : (fin2TriA a₁₁ a₂₂).map (algebraMap ℝ ℂ) =
      Matrix.of ![![(a₁₁ : ℂ), 1], ![0, (a₂₂ : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fin2TriA]
  refine ⟨fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [fin2TriA] at h01,
    (fin2TriA a₁₁ a₂₂).isUnit_iff_isUnit_det.mpr
      (by rw [Matrix.det_fin_two]; simp [fin2TriA, h1, h2]),
    by simp, by
      rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega,
    by simp, by simp, isUnit_iff_exists_inv.mpr ⟨Yinv, hYYinv⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hYYinv, hA]; ext i j
  fin_cases i <;> fin_cases j
  · simp [fin2TriY, Yinv, δ, Matrix.mul_apply, Fin.sum_univ_two]
  · have h01 : (a₁₁ : ℂ) * ((a₂₂ : ℂ) - (a₁₁ : ℂ))⁻¹ +
        (1 + -(((a₂₂ : ℂ) - (a₁₁ : ℂ))⁻¹ * (a₂₂ : ℂ))) = 0 := by
      rw [show (a₁₁ : ℂ) * ((a₂₂ : ℂ) - (a₁₁ : ℂ))⁻¹ +
          (1 + -(((a₂₂ : ℂ) - (a₁₁ : ℂ))⁻¹ * (a₂₂ : ℂ))) =
        1 - ((a₂₂ : ℂ) - (a₁₁ : ℂ)) * ((a₂₂ : ℂ) - (a₁₁ : ℂ))⁻¹ by ring,
        mul_inv_cancel₀ hdiff, sub_self]
    simpa [fin2TriY, Yinv, δ, Matrix.mul_apply, Fin.sum_univ_two] using h01
  · simp [fin2TriY, Yinv, δ, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [fin2TriY, Yinv, δ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `Fin 2` non-vacuity witness for the focal ellipse $E(4, 1, 2)$ ($c = 4$, $d = 1$,
$a = 2$) and eigenvalues $\sigma = (3, 5)$ on a non-symmetric matrix
$A = \begin{pmatrix} 3 & 1 \\ 0 & 5 \end{pmatrix}$: verifies origin exclusion
$0 \notin E(4, 1, 2)$, focal-ellipse enclosure $\sigma_i \in E(4, 1, 2)$, convergence factor
$\eta(4, 1, 2) \in (0, 1)$, and the exponential FGMRES residual bound for every
$m \in \mathbb{N}$. -/
theorem nonvacuity_chebyshev_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (Z H : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℂ),
      Aᵀ ≠ A ∧ IsUnit A ∧ σ = ![(3 : ℂ), (5 : ℂ)] ∧
      (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2 ∧
      (∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2) ∧
      0 < ellipseConvergenceRate 4 1 2 ∧ ellipseConvergenceRate 4 1 2 < 1 ∧
      (∀ m : ℕ, ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
        2 * Y.l2CondNumber * (ellipseConvergenceRate 4 1 2) ^ m *
          ‖b - A.toEuclideanLin x₀‖) := by
  obtain ⟨hAn, hAu, hV, hH, hAZ, hres, hYu, hdiag⟩ :=
    fin2Tri_setup (a₁₁ := 3) (a₂₂ := 5) (by norm_num) (by norm_num) (by norm_num)
  let σ : Fin 2 → ℂ := ![(3 : ℂ), (5 : ℂ)]
  have hzero := zero_notMem_closedFocalEllipse_of_lt (c := 4) (d := 1) (a := 2)
    zero_lt_one (by norm_num) (by norm_num)
  have hσ : ∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) (1 : ℂ) 2 := by
    intro i; rw [mem_closedFocalEllipse_iff]; fin_cases i
    · rw [show σ ⟨0, by omega⟩ = 3 by simp [σ],
        show (3 : ℂ) - ((4 : ℂ) + 1) = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    · rw [show σ ⟨1, by omega⟩ = 5 by simp [σ],
        show (5 : ℂ) - ((4 : ℂ) - 1) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  exact ⟨fin2TriA 3 5, EuclideanSpace.single 0 1, 0, 1, fin2TriA 3 5, 1, fin2TriY 3 5, σ,
    hAn, hAu, rfl, hzero, hσ,
    ellipseConvergenceRate_pos zero_lt_one (by norm_num) (by norm_num),
    ellipseConvergenceRate_lt_one zero_lt_one (by norm_num) (by norm_num),
    fgmres_exponential_convergence_bound_real (Fintype.card_fin 2) hAu hV hH hAZ hres hYu hdiag
      (c := 4) (d := 1) (a := 2) zero_lt_one (by norm_num) (by norm_num) (by exact_mod_cast hσ)⟩

/-- Concrete `Fin 2` non-vacuity witnesses covering all three additional complex focal-ellipse
regimes:
1. Negative center ($c = -4$, $d = 1$, $a = 2$) with eigenvalues $\sigma = (-3, -5)$;
2. Vertical-axis focal ellipse ($c = 4$, $d = 3i$, $a = 4$) with complex conjugate eigenvalues
   $\sigma = (4 + 3i, 4 - 3i)$ on the non-normal matrix
   $\begin{pmatrix} 4 & 9 \\ -1 & 4 \end{pmatrix}$;
3. Circular disk ($c = 4$, $d = 0$, $a = 2$) with eigenvalues $\sigma = (3, 5)$. -/
theorem nonvacuity_chebyshev_complex_cases_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (Z H : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℂ),
      Aᵀ ≠ A ∧ IsUnit A ∧ (0 : ℂ) ∉ closedFocalEllipse (-4 : ℂ) (1 : ℂ) 2 ∧
      (∀ i : Fin 2, σ i ∈ closedFocalEllipse (-4 : ℂ) (1 : ℂ) 2) ∧
      0 < complexEllipseConvergenceRate (-4 : ℂ) (1 : ℂ) 2 ∧
      complexEllipseConvergenceRate (-4 : ℂ) (1 : ℂ) 2 < 1 ∧
      (∀ m : ℕ, ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
        2 * Y.l2CondNumber * (complexEllipseConvergenceRate (-4 : ℂ) (1 : ℂ) 2) ^ m *
          ‖b - A.toEuclideanLin x₀‖)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (Z H : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℂ),
      Aᵀ ≠ A ∧ IsUnit A ∧ (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) (3 * Complex.I) 4 ∧
      (∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) (3 * Complex.I) 4) ∧
      0 < complexEllipseConvergenceRate (4 : ℂ) (3 * Complex.I) 4 ∧
      complexEllipseConvergenceRate (4 : ℂ) (3 * Complex.I) 4 < 1 ∧
      (∀ m : ℕ, ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
        chebyshevEllipseConst (4 : ℂ) (3 * Complex.I) * Y.l2CondNumber *
          (complexEllipseConvergenceRate (4 : ℂ) (3 * Complex.I) 4) ^ m *
          ‖b - A.toEuclideanLin x₀‖)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (Z H : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℂ),
      Aᵀ ≠ A ∧ IsUnit A ∧ (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) 0 2 ∧
      (∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) 0 2) ∧
      0 < complexEllipseConvergenceRate (4 : ℂ) 0 2 ∧
      complexEllipseConvergenceRate (4 : ℂ) 0 2 < 1 ∧
      (∀ m : ℕ, ‖fgmresResidual A b x₀ (fgmresCompletionZ Z m) (fgmresCompletionH H m) β‖ ≤
        2 * Y.l2CondNumber * (complexEllipseConvergenceRate (4 : ℂ) 0 2) ^ m *
          ‖b - A.toEuclideanLin x₀‖)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hAn, hAu, hV, hH, hAZ, hres, hYu, hdiag⟩ :=
      fin2Tri_setup (a₁₁ := -3) (a₂₂ := -5) (by norm_num) (by norm_num) (by norm_num)
    let σ : Fin 2 → ℂ := ![(-3 : ℂ), (-5 : ℂ)]
    have hzero : (0 : ℂ) ∉ closedFocalEllipse (-4 : ℂ) (1 : ℂ) 2 := by
      exact_mod_cast zero_notMem_closedFocalEllipse_of_abs_lt (c := -4) (d := 1) (a := 2)
        (by norm_num) (by norm_num)
    have hσ : ∀ i : Fin 2, σ i ∈ closedFocalEllipse (-4 : ℂ) (1 : ℂ) 2 := by
      intro i; rw [mem_closedFocalEllipse_iff]; fin_cases i
      · rw [show σ ⟨0, by omega⟩ = -3 by simp [σ],
          show (-3 : ℂ) - ((-4 : ℂ) - 1) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
      · rw [show σ ⟨1, by omega⟩ = -5 by simp [σ],
          show (-5 : ℂ) - ((-4 : ℂ) + 1) = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    have hda : ‖(1 : ℂ)‖ ≤ (2 : ℝ) := by norm_num
    exact ⟨fin2TriA (-3) (-5), EuclideanSpace.single 0 1, 0, 1, fin2TriA (-3) (-5), 1,
      fin2TriY (-3) (-5), σ, hAn, hAu, hzero, hσ,
      complexEllipseConvergenceRate_pos (by norm_num) hzero,
      complexEllipseConvergenceRate_lt_one hda hzero,
      fgmres_exponential_convergence_bound_collinear (c := (-4 : ℂ)) (d := (1 : ℂ)) (a := (2 : ℝ))
        (Fintype.card_fin 2) hAu hV hH hAZ hres hYu hdiag hda hzero (Or.inr (by simp))
        (by simpa [σ] using hσ)⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 : ℝ), 9], ![-1, 4]]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 : ℂ), (3 : ℂ)], ![Complex.I, -Complex.I]]
    let Yinv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(1 / 6 : ℂ), -(Complex.I / 2)], ![(1 / 6 : ℂ), Complex.I / 2]]
    let σ : Fin 2 → ℂ := ![4 + 3 * Complex.I, 4 - 3 * Complex.I]
    have hAn : Aᵀ ≠ A := fun h ↦ by
      have h01 := congr_fun (congr_fun h 0) 1; simp [A] at h01; norm_num at h01
    have hAu : IsUnit A :=
      A.isUnit_iff_isUnit_det.mpr (by rw [Matrix.det_fin_two]; simp [A]; norm_num)
    have hH : A.IsUpperHessenberg := by
      rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
    have hYYinv : Y * Yinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y, Yinv, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
    have hA : A.map (algebraMap ℝ ℂ) = Matrix.of ![![(4 : ℂ), 9], ![-1, 4]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hdiag : Y⁻¹ * A.map (algebraMap ℝ ℂ) * Y = Matrix.diagonal σ := by
      rw [Matrix.inv_eq_right_inv hYYinv, hA]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Yinv, Y, σ, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
    have hzero : (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) (3 * Complex.I) 4 := by
      simpa using zero_notMem_closedFocalEllipse_vertical (c := 4) (d₀ := 3) (a := 4) (by
        rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)
    have hσ : ∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) (3 * Complex.I) 4 := by
      intro i; rw [mem_closedFocalEllipse_iff]
      have h6 : ‖(6 : ℝ) * Complex.I‖ = 6 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by norm_num)]
      fin_cases i
      · rw [show σ ⟨0, by omega⟩ = 4 + 3 * Complex.I by simp [σ],
          show (4 + 3 * Complex.I) - ((4 : ℂ) - 3 * Complex.I) = (6 : ℝ) * Complex.I by
            push_cast; ring,
          show (4 + 3 * Complex.I) - ((4 : ℂ) + 3 * Complex.I) = 0 by ring, norm_zero, h6]
        norm_num
      · rw [show σ ⟨1, by omega⟩ = 4 - 3 * Complex.I by simp [σ],
          show (4 - 3 * Complex.I) - ((4 : ℂ) - 3 * Complex.I) = 0 by ring,
          show (4 - 3 * Complex.I) - ((4 : ℂ) + 3 * Complex.I) = -((6 : ℝ) * Complex.I) by
            push_cast; ring, norm_zero, norm_neg, h6]; norm_num
    have hda : ‖(3 : ℂ) * Complex.I‖ ≤ (4 : ℝ) := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]; norm_num
    exact ⟨A, EuclideanSpace.single 0 1, 0, 1, A, 1, Y, σ, hAn, hAu, hzero, hσ,
      complexEllipseConvergenceRate_pos (by norm_num) hzero,
      complexEllipseConvergenceRate_lt_one hda hzero,
      fgmres_exponential_convergence_bound (V := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Fintype.card_fin 2) hAu (by simp) hH (by simp) (by simp)
        (isUnit_iff_exists_inv.mpr ⟨Yinv, hYYinv⟩) hdiag hda hzero hσ⟩
  · obtain ⟨hAn, hAu, hV, hH, hAZ, hres, hYu, hdiag⟩ :=
      fin2Tri_setup (a₁₁ := 3) (a₂₂ := 5) (by norm_num) (by norm_num) (by norm_num)
    let σ : Fin 2 → ℂ := ![(3 : ℂ), (5 : ℂ)]
    have hzero : (0 : ℂ) ∉ closedFocalEllipse (4 : ℂ) 0 2 := by
      rw [zero_notMem_closedFocalEllipse_zero_iff]; norm_num
    have hσ : ∀ i : Fin 2, σ i ∈ closedFocalEllipse (4 : ℂ) 0 2 := by
      intro i; rw [mem_closedFocalEllipse_iff, sub_zero, add_zero]; fin_cases i
      · rw [show σ ⟨0, by omega⟩ = 3 by simp [σ],
          show (3 : ℂ) - 4 = ((-1 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
      · rw [show σ ⟨1, by omega⟩ = 5 by simp [σ],
          show (5 : ℂ) - 4 = ((1 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    have hda : ‖(0 : ℂ)‖ ≤ (2 : ℝ) := by norm_num
    exact ⟨fin2TriA 3 5, EuclideanSpace.single 0 1, 0, 1, fin2TriA 3 5, 1, fin2TriY 3 5, σ,
      hAn, hAu, hzero, hσ,
      complexEllipseConvergenceRate_pos (by norm_num) hzero,
      complexEllipseConvergenceRate_lt_one hda hzero,
      fgmres_exponential_convergence_bound_collinear (c := (4 : ℂ)) (d := 0) (a := (2 : ℝ))
        (Fintype.card_fin 2) hAu hV hH hAZ hres hYu hdiag hda hzero (Or.inl rfl)
        (by simpa [σ] using hσ)⟩

end NonVacuity

end Papers.arxiv_2406_00809
