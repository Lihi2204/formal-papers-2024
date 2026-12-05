module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Existence
   of solutions for a class of integro-differential equations with the logarithmic Laplacian and
   transport", arXiv:2404.09019, https://arxiv.org/abs/2404.09019, DOI:
   https://doi.org/10.1007/s44007-024-00129-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09019/README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Admissible Nonlinearities and the Nemytskii Operator on $L^2(\mathbb{R})$ (`arXiv:2404.09019`)

This module formalizes the function-space balls, admissible proliferation nonlinearities,
fundamental-theorem-of-calculus Lipschitz estimates, $L^2(\mathbb{R})$ Nemytskii composition
operator, and convolution integral representation from Chen and Vougalter (`arXiv:2404.09019`):

1. **Function-space closed balls**: the closed ball `l2ClosedBall ρ` ($B_\rho \subseteq
   L^2(\mathbb{R})$) with closedness, completeness, and nonemptiness for $\rho \ge 0$, together
   with the derivative closed ball `lInftyDerivClosedBall M` ($D_M \subseteq L^\infty(\mathbb{R})$).
2. **Admissible nonlinearities** (`IsAdmissibleNonlinearity`): real functions $g : \mathbb{R} \to
   \mathbb{R}$ vanishing at $0$, locally absolutely continuous on every compact interval (`∀ a b,
   AbsolutelyContinuousOnInterval g a b`, i.e., $g \in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R})$),
   with derivative $g' \in D_M \subseteq L^\infty(\mathbb{R})$ and not identically zero. Requiring
   local absolute continuity guards Mathlib's totalized `deriv g = 0` default on jump or Cantor
   functions so the fundamental theorem of calculus holds genuinely.
3. **Integral representations and Lipschitz bounds**: interval-integral formulas for $g(w)$,
   $g(w_1) - g(w_2)$, and $g_1(w) - g_2(w)$, yielding global Lipschitz bounds $|g(w)| \le M |w|$,
   $|g(w_1) - g(w_2)| \le M |w_1 - w_2|$, and $|g_1(w) - g_2(w)| \le \|g_1' - g_2'\|_{L^\infty}
   |w|$, as well as $M > 0$.
4. **Nemytskii operator and convolution representation**: the induced composition map
   `nemytskiiL2` on $L^2(\mathbb{R})$, its $L^2$ norm bounds on $u_0 + B_\rho$ ($\rho \le 1$),
   its Lipschitz estimates in both state $v \in L^2(\mathbb{R})$ and derivative $g' \in
   L^\infty(\mathbb{R})$, and the almost-everywhere pointwise convolution integral identity
   $(\mathcal{K} * G)(x) = \int_{-\infty}^{\infty} \mathcal{K}(x - y) g(w(y))\,dy$.
5. **Concrete witnesses and sharpness**: admissibility of $\sin$ and $\frac{1}{2}\sin$ with
   distinct $L^\infty$ derivatives, plus the step-function counterexample `stepAtOne` showing that
   without local absolute continuity Mathlib's totalized `deriv = 0` lies in $D_1$ while the
   fundamental theorem of calculus and growth bound fail.

## Main declarations

* `Papers.arxiv_2404_09019.l2ClosedBall`, `Papers.arxiv_2404_09019.mem_l2ClosedBall_iff`,
  `Papers.arxiv_2404_09019.isClosed_l2ClosedBall`,
  `Papers.arxiv_2404_09019.completeSpace_l2ClosedBall`,
  `Papers.arxiv_2404_09019.nonempty_l2ClosedBall`: closed ball $B_\rho \subseteq L^2(\mathbb{R})$.
* `Papers.arxiv_2404_09019.lInftyDerivClosedBall`,
  `Papers.arxiv_2404_09019.mem_lInftyDerivClosedBall_iff`: closed ball
  $D_M \subseteq L^\infty(\mathbb{R})$.
* `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.derivLp`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.eq_intervalIntegral_deriv`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.sub_eq_intervalIntegral_deriv`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.sub_apply_eq_intervalIntegral_deriv_sub`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.abs_apply_le`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.abs_sub_apply_le`,
  `Papers.arxiv_2404_09019.IsAdmissibleNonlinearity.abs_sub_apply_le_norm_derivLp_sub`:
  admissible nonlinearity predicate, $L^\infty$ derivative class, FTC identities, and pointwise
  bounds.
* `Papers.arxiv_2404_09019.nemytskiiL2`, `Papers.arxiv_2404_09019.coeFn_nemytskiiL2`,
  `Papers.arxiv_2404_09019.norm_nemytskiiL2_le`,
  `Papers.arxiv_2404_09019.norm_nemytskiiL2_add_le_of_mem_l2ClosedBall`,
  `Papers.arxiv_2404_09019.norm_nemytskiiL2_add_sub_le`,
  `Papers.arxiv_2404_09019.norm_nemytskiiL2_sub_le_norm_derivLp_sub`,
  `Papers.arxiv_2404_09019.coeFn_convolutionLp_nemytskiiL2`: $L^2(\mathbb{R})$ Nemytskii
  operator, norm and Lipschitz estimates, and convolution integral representation.
* `Papers.arxiv_2404_09019.isAdmissibleNonlinearity_sin`,
  `Papers.arxiv_2404_09019.isAdmissibleNonlinearity_half_sin`,
  `Papers.arxiv_2404_09019.derivLp_sin_ne_derivLp_half_sin`,
  `Papers.arxiv_2404_09019.stepAtOne`, `Papers.arxiv_2404_09019.deriv_stepAtOne`,
  `Papers.arxiv_2404_09019.not_isAdmissibleNonlinearity_stepAtOne`: concrete smooth witnesses and
  totalized-`deriv` sharpness counterexample.

## Source correspondence

* `main.tex`:
  * `\label{b}` (Eq. 1.9, lines 297–303): `l2ClosedBall`, `mem_l2ClosedBall_iff`,
    `isClosed_l2ClosedBall`, `completeSpace_l2ClosedBall`, `nonempty_l2ClosedBall`.
  * `\label{M}` and Assumption 2 (Eq. 1.11, lines 322–335): `lInftyDerivClosedBall`,
    `mem_lInftyDerivClosedBall_iff`, `IsAdmissibleNonlinearity`, `IsAdmissibleNonlinearity.derivLp`.
  * `\label{h}`, `\label{G12G22}`
    (Eqs. 1.1, 1.8, 1.10, 2.1, 2.13, 3.9): `nemytskiiL2`, `coeFn_nemytskiiL2`,
    `coeFn_convolutionLp_nemytskiiL2`.
  * `\label{Gx}`, `\label{Gl2b}` (Eqs. 2.7–2.9, lines 444–459):
    `IsAdmissibleNonlinearity.eq_intervalIntegral_deriv`,
    `IsAdmissibleNonlinearity.abs_apply_le`, `norm_nemytskiiL2_add_le_of_mem_l2ClosedBall`.
  * `\label{G12i}`, `\label{G12nub}` (Eqs. 2.18–2.19, lines 524–533):
    `IsAdmissibleNonlinearity.sub_eq_intervalIntegral_deriv`,
    `IsAdmissibleNonlinearity.abs_sub_apply_le`, `norm_nemytskiiL2_add_sub_le`.
  * Section 3 unnumbered FTC identity and `\label{g1222l2n}` (lines 641–650):
    `IsAdmissibleNonlinearity.sub_apply_eq_intervalIntegral_deriv_sub`,
    `IsAdmissibleNonlinearity.abs_sub_apply_le_norm_derivLp_sub`,
    `norm_nemytskiiL2_sub_le_norm_derivLp_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution

/-! ### 1. Closed Balls in $L^2(\mathbb{R})$ and $L^\infty(\mathbb{R})$ -/

section ClosedBalls

/-- Closed ball $B_\rho = \{u \in L^2(\mathbb{R}) \mid \|u\|_{L^2(\mathbb{R})} \le \rho\}$ centered
at the origin in the real Hilbert space $L^2(\mathbb{R})$. -/
def l2ClosedBall (ρ : ℝ) : Set (Lp ℝ 2 (volume : Measure ℝ)) :=
  Metric.closedBall 0 ρ

/-- Definitional unfolding of `l2ClosedBall`. -/
theorem l2ClosedBall_def (ρ : ℝ) :
    l2ClosedBall ρ = Metric.closedBall (0 : Lp ℝ 2 (volume : Measure ℝ)) ρ := by rfl

@[simp, grind =]
theorem mem_l2ClosedBall_iff (ρ : ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    u ∈ l2ClosedBall ρ ↔ ‖u‖ ≤ ρ := by
  simp [l2ClosedBall_def]

/-- For every radius $\rho \in \mathbb{R}$, the closed ball $B_\rho \subseteq L^2(\mathbb{R})$ is a
closed subset in the norm topology. -/
theorem isClosed_l2ClosedBall (ρ : ℝ) : IsClosed (l2ClosedBall ρ) := by
  exact Metric.isClosed_closedBall

/-- For every radius $\rho \in \mathbb{R}$, the subtype $B_\rho \subseteq L^2(\mathbb{R})$ is a
complete metric space. -/
theorem completeSpace_l2ClosedBall (ρ : ℝ) : CompleteSpace ↥(l2ClosedBall ρ) := by
  exact (isClosed_l2ClosedBall ρ).completeSpace_coe

/-- Typeclass instance equipping the closed ball $B_\rho \subseteq L^2(\mathbb{R})$ with
completeness. -/
instance instCompleteSpaceL2ClosedBall (ρ : ℝ) : CompleteSpace ↥(l2ClosedBall ρ) :=
  completeSpace_l2ClosedBall ρ

/-- When $\rho \ge 0$, the closed ball $B_\rho \subseteq L^2(\mathbb{R})$ is nonempty, witnessed by
the zero function. -/
theorem nonempty_l2ClosedBall {ρ : ℝ} (hρ : 0 ≤ ρ) : Nonempty ↥(l2ClosedBall ρ) := by
  exact ⟨⟨0, by simpa [mem_l2ClosedBall_iff] using hρ⟩⟩

/-- Closed ball $D_M = \{h \in L^\infty(\mathbb{R}) \mid \|h\|_{L^\infty(\mathbb{R})} \le M\}$
centered at the origin in $L^\infty(\mathbb{R})$. -/
def lInftyDerivClosedBall (M : ℝ) : Set (Lp ℝ ∞ (volume : Measure ℝ)) :=
  Metric.closedBall 0 M

/-- Definitional unfolding of `lInftyDerivClosedBall`. -/
theorem lInftyDerivClosedBall_def (M : ℝ) :
    lInftyDerivClosedBall M = Metric.closedBall (0 : Lp ℝ ∞ (volume : Measure ℝ)) M := by rfl

@[simp, grind =]
theorem mem_lInftyDerivClosedBall_iff (M : ℝ) (h : Lp ℝ ∞ (volume : Measure ℝ)) :
    h ∈ lInftyDerivClosedBall M ↔ ‖h‖ ≤ M := by
  simp [lInftyDerivClosedBall_def]

end ClosedBalls

/-! ### 2. Admissible Nonlinearities and Fundamental Theorem of Calculus Bounds -/

section AdmissibleNonlinearity

/-- Pointwise a.e. norm bound $|h(z)| \le \|h\|_{L^\infty(\mathbb{R})}$ for an element
$h \in L^\infty(\mathbb{R})$. -/
private lemma ae_norm_le_norm_lp_top (h : Lp ℝ ∞ (volume : Measure ℝ)) :
    ∀ᵐ z : ℝ, ‖h z‖ ≤ ‖h‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with z hz
  have htop : eLpNormEssSup h volume = ‖h‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
  rw [htop] at hz
  exact ENNReal.coe_le_coe.mp hz

/-- Criterion placing an a.e. bounded measurable function in `lInftyDerivClosedBall M`. -/
private lemma memLp_top_and_toLp_mem_lInftyDerivClosedBall {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hM : 0 ≤ M) (hf_le : ∀ᵐ z : ℝ, ‖f z‖ ≤ M) :
    ∃ hf : MemLp f ∞ (volume : Measure ℝ), hf.toLp f ∈ lInftyDerivClosedBall M := by
  have hf : MemLp f ∞ (volume : Measure ℝ) := memLp_top_of_bound hf_meas M hf_le
  refine ⟨hf, ?_⟩
  rw [mem_lInftyDerivClosedBall_iff, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  rw [eLpNorm_exponent_top hf_meas]
  exact eLpNormEssSup_le_of_ae_bound hf_le

/-- Admissibility predicate for a proliferation nonlinearity $g : \mathbb{R} \to \mathbb{R}$ with
derivative bound $M \in \mathbb{R}$:
1. $g(0) = 0$;
2. `∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b`, expressing local absolute continuity
   ($g \in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R})$) on every compact interval and guarding
   Mathlib's totalized `deriv g = 0` default on jump or Cantor functions so that the fundamental
   theorem of calculus holds genuinely;
3. `deriv g` belongs to $L^\infty(\mathbb{R})$ with $L^\infty$ class in `lInftyDerivClosedBall M`
   ($\|g'\|_{L^\infty(\mathbb{R})} \le M$);
4. $g$ does not vanish identically on $\mathbb{R}$. -/
def IsAdmissibleNonlinearity (M : ℝ) (g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b) ∧
    (∃ hg' : MemLp (deriv g) ∞ (volume : Measure ℝ),
      hg'.toLp (deriv g) ∈ lInftyDerivClosedBall M) ∧
    (∃ z : ℝ, g z ≠ 0)

/-- Definitional unfolding of `IsAdmissibleNonlinearity`. -/
theorem isAdmissibleNonlinearity_def (M : ℝ) (g : ℝ → ℝ) :
    IsAdmissibleNonlinearity M g =
      (g 0 = 0 ∧
        (∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b) ∧
        (∃ hg' : MemLp (deriv g) ∞ (volume : Measure ℝ),
          hg'.toLp (deriv g) ∈ lInftyDerivClosedBall M) ∧
        (∃ z : ℝ, g z ≠ 0)) := by rfl

@[simp, grind =]
theorem isAdmissibleNonlinearity_iff (M : ℝ) (g : ℝ → ℝ) :
    IsAdmissibleNonlinearity M g ↔
      g 0 = 0 ∧
        (∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b) ∧
        (∃ hg' : MemLp (deriv g) ∞ (volume : Measure ℝ),
          hg'.toLp (deriv g) ∈ lInftyDerivClosedBall M) ∧
        (∃ z : ℝ, g z ≠ 0) := by rfl

section SingleNonlinearity

variable {M : ℝ} {g : ℝ → ℝ}

/-- An admissible nonlinearity vanishes at $0$. -/
theorem IsAdmissibleNonlinearity.map_zero (hg : IsAdmissibleNonlinearity M g) : g 0 = 0 :=
  hg.1

/-- An admissible nonlinearity is absolutely continuous on the compact interval between any two
real endpoints $a$ and $b$. -/
theorem IsAdmissibleNonlinearity.absolutelyContinuousOnInterval
    (hg : IsAdmissibleNonlinearity M g) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b :=
  hg.2.1 a b

/-- Every admissible nonlinearity is continuous on $\mathbb{R}$. -/
theorem IsAdmissibleNonlinearity.continuous (hg : IsAdmissibleNonlinearity M g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hcont : ContinuousOn g (uIcc (x - 1) (x + 1)) :=
    (hg.absolutelyContinuousOnInterval (x - 1) (x + 1)).continuousOn
  rw [uIcc_of_le (by linarith)] at hcont
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The pointwise derivative `deriv g` of an admissible nonlinearity belongs to
$L^\infty(\mathbb{R})$. -/
theorem IsAdmissibleNonlinearity.memLp_deriv (hg : IsAdmissibleNonlinearity M g) :
    MemLp (deriv g) ∞ (volume : Measure ℝ) :=
  let ⟨hg', _⟩ := hg.2.2.1
  hg'

/-- An admissible nonlinearity takes at least one nonzero value on $\mathbb{R}$. -/
theorem IsAdmissibleNonlinearity.exists_ne_zero (hg : IsAdmissibleNonlinearity M g) :
    ∃ z : ℝ, g z ≠ 0 :=
  hg.2.2.2

/-- The $L^\infty(\mathbb{R})$ equivalence class of the derivative `deriv g` of an admissible
nonlinearity. -/
def IsAdmissibleNonlinearity.derivLp (hg : IsAdmissibleNonlinearity M g) :
    Lp ℝ ∞ (volume : Measure ℝ) :=
  hg.memLp_deriv.toLp (deriv g)

/-- Definitional unfolding of `IsAdmissibleNonlinearity.derivLp`. -/
theorem IsAdmissibleNonlinearity.derivLp_def (hg : IsAdmissibleNonlinearity M g) :
    hg.derivLp = hg.memLp_deriv.toLp (deriv g) := by rfl

/-- The $L^\infty(\mathbb{R})$ derivative class of an admissible nonlinearity lies in the closed
ball `lInftyDerivClosedBall M`. -/
theorem IsAdmissibleNonlinearity.derivLp_mem_closedBall (hg : IsAdmissibleNonlinearity M g) :
    hg.derivLp ∈ lInftyDerivClosedBall M := by
  obtain ⟨hg', hmem⟩ := hg.2.2.1
  exact hmem

/-- The $L^\infty(\mathbb{R})$ norm of the derivative class `hg.derivLp` is at most $M$. -/
theorem IsAdmissibleNonlinearity.norm_derivLp_le (hg : IsAdmissibleNonlinearity M g) :
    ‖hg.derivLp‖ ≤ M :=
  (mem_lInftyDerivClosedBall_iff M hg.derivLp).mp hg.derivLp_mem_closedBall

/-- Any derivative bound $M$ admitting an admissible nonlinearity satisfies $0 \le M$. -/
theorem IsAdmissibleNonlinearity.nonneg_bound (hg : IsAdmissibleNonlinearity M g) : 0 ≤ M :=
  (norm_nonneg hg.derivLp).trans hg.norm_derivLp_le

/-- The $L^\infty(\mathbb{R})$ class `hg.derivLp` agrees almost everywhere with `deriv g`. -/
theorem IsAdmissibleNonlinearity.coeFn_derivLp (hg : IsAdmissibleNonlinearity M g) :
    (hg.derivLp : ℝ → ℝ) =ᵐ[volume] deriv g :=
  hg.memLp_deriv.coeFn_toLp

/-- Fundamental theorem of calculus representation $g(w) = \int_0^w g'(z)\,dz$ for an admissible
nonlinearity. -/
theorem IsAdmissibleNonlinearity.eq_intervalIntegral_deriv
    (hg : IsAdmissibleNonlinearity M g) (w : ℝ) :
    g w = ∫ z in (0 : ℝ)..w, deriv g z := by
  have hftc := (hg.absolutelyContinuousOnInterval 0 w).integral_deriv_eq_sub
  rw [hg.map_zero, sub_zero] at hftc
  exact hftc.symm

/-- Fundamental theorem of calculus increment formula $g(w_1) - g(w_2) = \int_{w_2}^{w_1} g'(z)\,dz$
for an admissible nonlinearity. -/
theorem IsAdmissibleNonlinearity.sub_eq_intervalIntegral_deriv
    (hg : IsAdmissibleNonlinearity M g) (w₂ w₁ : ℝ) :
    g w₁ - g w₂ = ∫ z in w₂..w₁, deriv g z :=
  ((hg.absolutelyContinuousOnInterval w₂ w₁).integral_deriv_eq_sub).symm

/-- Global Lipschitz increment estimate $|g(w_1) - g(w_2)| \le M |w_1 - w_2|$ for an admissible
nonlinearity. -/
theorem IsAdmissibleNonlinearity.abs_sub_apply_le
    (hg : IsAdmissibleNonlinearity M g) (w₁ w₂ : ℝ) :
    |g w₁ - g w₂| ≤ M * |w₁ - w₂| := by
  rw [hg.sub_eq_intervalIntegral_deriv w₂ w₁, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hg.coeFn_derivLp, ae_norm_le_norm_lp_top hg.derivLp] with z hz hle _
  exact (hz ▸ hle).trans hg.norm_derivLp_le

/-- Linear growth bound $|g(w)| \le M |w|$ for an admissible nonlinearity. -/
theorem IsAdmissibleNonlinearity.abs_apply_le
    (hg : IsAdmissibleNonlinearity M g) (w : ℝ) :
    |g w| ≤ M * |w| := by
  simpa [hg.map_zero] using hg.abs_sub_apply_le w 0

/-- Because an admissible nonlinearity vanishes at $0$ and is not identically zero, its derivative
bound $M$ is strictly positive. -/
theorem IsAdmissibleNonlinearity.pos_bound (hg : IsAdmissibleNonlinearity M g) : 0 < M := by
  rcases hg.nonneg_bound.eq_or_lt with rfl | hpos
  · obtain ⟨z, hz⟩ := hg.exists_ne_zero
    have hzero : |g z| ≤ 0 := by simpa using hg.abs_apply_le z
    exact False.elim (hz (abs_nonpos_iff.mp hzero))
  · exact hpos

/-- Bundled `LipschitzWith` witness with constant $\langle M, 0 \le M \rangle$ for an admissible
nonlinearity. -/
theorem IsAdmissibleNonlinearity.lipschitzWith (hg : IsAdmissibleNonlinearity M g) :
    LipschitzWith ⟨M, hg.nonneg_bound⟩ g :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact hg.abs_sub_apply_le w₁ w₂

end SingleNonlinearity

section PairNonlinearities

variable {M : ℝ} {g₁ g₂ : ℝ → ℝ}

/-- Integral representation $g_1(w) - g_2(w) = \int_0^w (g_1'(z) - g_2'(z))\,dz$ for the difference
of two admissible nonlinearities. -/
theorem IsAdmissibleNonlinearity.sub_apply_eq_intervalIntegral_deriv_sub
    (hg₁ : IsAdmissibleNonlinearity M g₁) (hg₂ : IsAdmissibleNonlinearity M g₂) (w : ℝ) :
    g₁ w - g₂ w = ∫ z in (0 : ℝ)..w, (deriv g₁ z - deriv g₂ z) := by
  rw [hg₁.eq_intervalIntegral_deriv w, hg₂.eq_intervalIntegral_deriv w,
    ← intervalIntegral.integral_sub
      (hg₁.absolutelyContinuousOnInterval 0 w).intervalIntegrable_deriv
      (hg₂.absolutelyContinuousOnInterval 0 w).intervalIntegrable_deriv]

/-- Pointwise stability bound $|g_1(w) - g_2(w)| \le \|g_1' - g_2'\|_{L^\infty(\mathbb{R})} |w|$
for two admissible nonlinearities in terms of the $L^\infty(\mathbb{R})$ distance between their
derivatives. -/
theorem IsAdmissibleNonlinearity.abs_sub_apply_le_norm_derivLp_sub
    (hg₁ : IsAdmissibleNonlinearity M g₁) (hg₂ : IsAdmissibleNonlinearity M g₂) (w : ℝ) :
    |g₁ w - g₂ w| ≤ ‖hg₁.derivLp - hg₂.derivLp‖ * |w| := by
  rw [hg₁.sub_apply_eq_intervalIntegral_deriv_sub hg₂ w, ← Real.norm_eq_abs]
  simpa only [sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := (0 : ℝ)) (b := w)
      (C := ‖hg₁.derivLp - hg₂.derivLp‖) (f := fun z ↦ deriv g₁ z - deriv g₂ z) (by
        filter_upwards [Lp.coeFn_sub hg₁.derivLp hg₂.derivLp, hg₁.coeFn_derivLp, hg₂.coeFn_derivLp,
          ae_norm_le_norm_lp_top (hg₁.derivLp - hg₂.derivLp)] with z hsub h₁ h₂ hnorm _
        rwa [hsub, Pi.sub_apply, h₁, h₂] at hnorm))

end PairNonlinearities

end AdmissibleNonlinearity

/-! ### 3. Nemytskii Composition Operator on $L^2(\mathbb{R})$ and Convolution Formula -/

section NemytskiiOperator

/-- Nemytskii composition operator $w \mapsto g \circ w$ on $L^2(\mathbb{R})$ associated with an
admissible nonlinearity $g$. -/
def nemytskiiL2 {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (w : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  hg.lipschitzWith.compLp hg.map_zero w

/-- Definitional unfolding of `nemytskiiL2`. -/
theorem nemytskiiL2_def {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    nemytskiiL2 hg w = hg.lipschitzWith.compLp hg.map_zero w := by rfl

/-- Almost-everywhere pointwise representative `(nemytskiiL2 hg w) x = g (w x)` on $\mathbb{R}$. -/
theorem coeFn_nemytskiiL2 {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (nemytskiiL2 hg w : ℝ → ℝ) =ᵐ[volume] fun x ↦ g (w x) :=
  hg.lipschitzWith.coeFn_compLp hg.map_zero w

@[simp]
theorem nemytskiiL2_zero {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) :
    nemytskiiL2 hg 0 = 0 :=
  hg.lipschitzWith.compLp_zero hg.map_zero

/-- Linear growth bound $\|g(w)\|_{L^2(\mathbb{R})} \le M \|w\|_{L^2(\mathbb{R})}$ for the Nemytskii
operator on $L^2(\mathbb{R})$. -/
theorem norm_nemytskiiL2_le {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nemytskiiL2 hg w‖ ≤ M * ‖w‖ :=
  hg.lipschitzWith.norm_compLp_le hg.map_zero w

/-- Norm bound $\|g(u_0 + v)\|_{L^2(\mathbb{R})} \le M (\|u_0\|_{L^2(\mathbb{R})} + 1)$ whenever
$v \in B_\rho$ and $\rho \le 1$. -/
theorem norm_nemytskiiL2_add_le_of_mem_l2ClosedBall {M ρ : ℝ} {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity M g) (hρ1 : ρ ≤ 1)
    (u₀ v : Lp ℝ 2 (volume : Measure ℝ)) (hv : v ∈ l2ClosedBall ρ) :
    ‖nemytskiiL2 hg (u₀ + v)‖ ≤ M * (‖u₀‖ + 1) := by
  have hv1 : ‖v‖ ≤ 1 := ((mem_l2ClosedBall_iff ρ v).mp hv).trans hρ1
  have hsum : ‖u₀ + v‖ ≤ ‖u₀‖ + 1 := (norm_add_le u₀ v).trans (by linarith)
  exact (norm_nemytskiiL2_le hg (u₀ + v)).trans
    (mul_le_mul_of_nonneg_left hsum hg.nonneg_bound)

/-- Global $L^2(\mathbb{R})$ Lipschitz estimate
$\|g(w_1) - g(w_2)\|_{L^2(\mathbb{R})} \le M \|w_1 - w_2\|_{L^2(\mathbb{R})}$ for `nemytskiiL2`. -/
theorem norm_nemytskiiL2_sub_le {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (w₁ w₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nemytskiiL2 hg w₁ - nemytskiiL2 hg w₂‖ ≤ M * ‖w₁ - w₂‖ :=
  hg.lipschitzWith.norm_compLp_sub_le hg.map_zero w₁ w₂

/-- Shifted $L^2(\mathbb{R})$ Lipschitz estimate
$\|g(u_0 + v_1) - g(u_0 + v_2)\|_{L^2(\mathbb{R})} \le M \|v_1 - v_2\|_{L^2(\mathbb{R})}$. -/
theorem norm_nemytskiiL2_add_sub_le {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (u₀ v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nemytskiiL2 hg (u₀ + v₁) - nemytskiiL2 hg (u₀ + v₂)‖ ≤ M * ‖v₁ - v₂‖ := by
  simpa only [add_sub_add_left_eq_sub] using norm_nemytskiiL2_sub_le hg (u₀ + v₁) (u₀ + v₂)

/-- Derivative-stability estimate
$\|g_1(u_0 + v) - g_2(u_0 + v)\|_{L^2(\mathbb{R})} \le
\|g_1' - g_2'\|_{L^\infty(\mathbb{R})} (\|u_0\|_{L^2(\mathbb{R})} + 1)$ for $v \in B_\rho$ with
$\rho \le 1$. -/
theorem norm_nemytskiiL2_sub_le_norm_derivLp_sub {M ρ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAdmissibleNonlinearity M g₁) (hg₂ : IsAdmissibleNonlinearity M g₂)
    (hρ1 : ρ ≤ 1) (u₀ v : Lp ℝ 2 (volume : Measure ℝ)) (hv : v ∈ l2ClosedBall ρ) :
    ‖nemytskiiL2 hg₁ (u₀ + v) - nemytskiiL2 hg₂ (u₀ + v)‖ ≤
      ‖hg₁.derivLp - hg₂.derivLp‖ * (‖u₀‖ + 1) := by
  set w : Lp ℝ 2 (volume : Measure ℝ) := u₀ + v
  have hpointwise : ‖nemytskiiL2 hg₁ w - nemytskiiL2 hg₂ w‖ ≤
      ‖hg₁.derivLp - hg₂.derivLp‖ * ‖w‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (nemytskiiL2 hg₁ w) (nemytskiiL2 hg₂ w),
      coeFn_nemytskiiL2 hg₁ w, coeFn_nemytskiiL2 hg₂ w] with x hsub h₁ h₂
    simp only [hsub, Pi.sub_apply, h₁, h₂, Real.norm_eq_abs]
    exact hg₁.abs_sub_apply_le_norm_derivLp_sub hg₂ (w x)
  have hv1 : ‖v‖ ≤ 1 := ((mem_l2ClosedBall_iff ρ v).mp hv).trans hρ1
  have hw : ‖w‖ ≤ ‖u₀‖ + 1 := (norm_add_le u₀ v).trans (by linarith)
  exact hpointwise.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

/-- Almost-everywhere pointwise integral representation of the $L^2(\mathbb{R})$ convolution of an
$L^1(\mathbb{R})$ kernel $\mathcal{K}$ with `nemytskiiL2 hg w`:
$(\mathcal{K} * g(w))(x) = \int_{-\infty}^{\infty} \mathcal{K}(x - y) g(w(y))\,dy$. -/
theorem coeFn_convolutionLp_nemytskiiL2 {M : ℝ} {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity M g)
    (K : Lp ℝ 1 (volume : Measure ℝ))
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume (nemytskiiL2 hg w) :
      ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ ∫ y : ℝ, (K : ℝ → ℝ) (x - y) * g (w y) := by
  have hf : MemLp (fun y : ℝ ↦ g (w y)) 2 (volume : Measure ℝ) :=
    hg.lipschitzWith.comp_memLp hg.map_zero (Lp.memLp w)
  have hLp : nemytskiiL2 hg w = hf.toLp (fun y : ℝ ↦ g (w y)) :=
    Lp.ext_iff.mpr ((coeFn_nemytskiiL2 hg w).trans hf.coeFn_toLp.symm)
  rw [hLp]
  filter_upwards [TauCeti.convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top
    (L1.integrable_coeFn K) hf] with x hx
  rw [hx, MeasureTheory.convolution_lsmul_swap]
  simp only [smul_eq_mul]

end NemytskiiOperator

/-! ### 4. Concrete Admissible Witnesses and `deriv` Junk-Value Sharpness -/

section Witnesses

/-- The sine function $\sin : \mathbb{R} \to \mathbb{R}$ is an admissible nonlinearity with
derivative bound $M = 1$. -/
theorem isAdmissibleNonlinearity_sin : IsAdmissibleNonlinearity 1 Real.sin := by
  refine ⟨Real.sin_zero,
    fun a b ↦ Real.contDiff_sin.contDiffOn.absolutelyContinuousOnInterval,
    ?_, ⟨Real.pi / 2, by simp⟩⟩
  rw [Real.deriv_sin]
  exact memLp_top_and_toLp_mem_lInftyDerivClosedBall Real.continuous_cos.aestronglyMeasurable
    zero_le_one
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)

/-- The scaled sine function $z \mapsto \frac{1}{2}\sin z$ is an admissible nonlinearity with
derivative bound $M = 1$. -/
theorem isAdmissibleNonlinearity_half_sin :
    IsAdmissibleNonlinearity 1 (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.sin z) := by
  have hderiv :
      deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.sin z) = fun z : ℝ ↦ (1 / 2 : ℝ) * Real.cos z := by
    ext z
    exact ((Real.hasDerivAt_sin z).const_mul (1 / 2 : ℝ)).deriv
  refine ⟨by simp,
    fun a b ↦ (Real.contDiff_sin.contDiffOn.absolutelyContinuousOnInterval).const_mul (1 / 2 : ℝ),
    ?_, ⟨Real.pi / 2, by norm_num⟩⟩
  rw [hderiv]
  refine memLp_top_and_toLp_mem_lInftyDerivClosedBall
    (continuous_const.mul Real.continuous_cos).aestronglyMeasurable zero_le_one
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [Real.abs_cos_le_one z]

/-- The admissible nonlinearities $\sin$ and $\frac{1}{2}\sin$ determine distinct derivative classes
in $L^\infty(\mathbb{R})$, providing non-degenerate distinct inputs for the Lipschitz continuity
bound in $g'$. -/
theorem derivLp_sin_ne_derivLp_half_sin :
    isAdmissibleNonlinearity_sin.derivLp ≠ isAdmissibleNonlinearity_half_sin.derivLp := by
  intro h
  have hbound :=
    isAdmissibleNonlinearity_sin.abs_sub_apply_le_norm_derivLp_sub
      isAdmissibleNonlinearity_half_sin (Real.pi / 2)
  rw [h, sub_self, norm_zero, zero_mul, Real.sin_pi_div_two] at hbound
  norm_num at hbound

/-- Unit Heaviside step function $\mathbf{1}_{[1, \infty)} : \mathbb{R} \to \mathbb{R}$ jumping at
$z = 1$, used to witness the necessity of local absolute continuity in
`IsAdmissibleNonlinearity`. -/
def stepAtOne : ℝ → ℝ :=
  Set.indicator (Set.Ici 1) 1

/-- Definitional unfolding of `stepAtOne`. -/
theorem stepAtOne_def : stepAtOne = Set.indicator (Set.Ici 1) 1 := by rfl

@[simp, grind =]
theorem stepAtOne_apply (z : ℝ) : stepAtOne z = if 1 ≤ z then 1 else 0 := by
  simp [stepAtOne_def, Set.indicator_apply]

/-- The step function `stepAtOne` vanishes at the origin. -/
theorem stepAtOne_zero : stepAtOne 0 = 0 := by
  norm_num [stepAtOne_apply]

/-- The step function `stepAtOne` evaluates to $1$ at $z = 1$. -/
theorem stepAtOne_one : stepAtOne 1 = 1 := by
  norm_num [stepAtOne_apply]

/-- The step function `stepAtOne` does not vanish identically on $\mathbb{R}$. -/
theorem exists_stepAtOne_ne_zero : ∃ z : ℝ, stepAtOne z ≠ 0 :=
  ⟨1, by norm_num [stepAtOne_apply]⟩

/-- Mathlib's totalized pointwise derivative `deriv stepAtOne` vanishes identically on $\mathbb{R}$,
because `stepAtOne` is locally constant away from $1$ and discontinuous (hence non-differentiable,
returning junk value $0$) at $z = 1$. -/
theorem deriv_stepAtOne (z : ℝ) : deriv stepAtOne z = 0 := by
  rcases lt_trichotomy z 1 with hz | rfl | hz
  · have heq : stepAtOne =ᶠ[𝓝 z] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hz] with y hy
      have hnot : ¬ (1 : ℝ) ≤ y := not_le.mpr hy
      simp [stepAtOne_apply, hnot]
    exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq).deriv
  · refine deriv_zero_of_not_differentiableAt fun hdiff ↦ ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hdiff.continuousAt 1 zero_lt_one
    have hdist : dist (1 - δ / 2) (1 : ℝ) < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have hlt := hclose hdist
    have hval : stepAtOne (1 - δ / 2) = 0 := by
      have hnot : ¬ (1 : ℝ) ≤ 1 - δ / 2 := by linarith
      simp [stepAtOne_apply, hnot]
    rw [hval, stepAtOne_one, Real.dist_eq] at hlt
    norm_num at hlt
  · have heq : stepAtOne =ᶠ[𝓝 z] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
      have hle : (1 : ℝ) ≤ y := le_of_lt hy
      simp [stepAtOne_apply, hle]
    exact ((hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq heq).deriv

/-- Because Mathlib's totalized derivative `deriv stepAtOne` vanishes everywhere, its $L^\infty$
equivalence class belongs to `lInftyDerivClosedBall 1` despite the jump at $z = 1$. -/
theorem memLp_deriv_stepAtOne_and_mem_closedBall :
    ∃ hg' : MemLp (deriv stepAtOne) ∞ (volume : Measure ℝ),
      hg'.toLp (deriv stepAtOne) ∈ lInftyDerivClosedBall 1 := by
  have hderiv : deriv stepAtOne = 0 := funext deriv_stepAtOne
  rw [hderiv]
  exact memLp_top_and_toLp_mem_lInftyDerivClosedBall aestronglyMeasurable_zero zero_le_one
    (Eventually.of_forall fun _ ↦ by simp)

/-- The fundamental-theorem-of-calculus identity fails at $w = 1$ for `stepAtOne`:
$\mathrm{stepAtOne}(1) = 1 \ne 0 = \int_0^1 \mathrm{deriv}\,\mathrm{stepAtOne}(z)\,dz$. -/
theorem stepAtOne_one_ne_intervalIntegral_deriv :
    stepAtOne 1 ≠ ∫ z in (0 : ℝ)..1, deriv stepAtOne z := by
  simp [deriv_stepAtOne]

/-- Using the naive totalized derivative bound $\|(\mathrm{stepAtOne})'\|_{L^\infty} = 0$ makes the
linear growth estimate $|\mathrm{stepAtOne}(1)| \le 0 \cdot |1|$ false. -/
theorem not_abs_stepAtOne_one_le_zero : ¬ |stepAtOne 1| ≤ 0 * |(1 : ℝ)| := by
  norm_num [stepAtOne_one]

/-- Despite satisfying `stepAtOne 0 = 0`, `∃ z, stepAtOne z ≠ 0`, and having Mathlib's totalized
derivative in `lInftyDerivClosedBall 1`, `stepAtOne` is rejected by `IsAdmissibleNonlinearity 1`
because it is not locally absolutely continuous. -/
theorem not_isAdmissibleNonlinearity_stepAtOne : ¬ IsAdmissibleNonlinearity 1 stepAtOne :=
  fun hg ↦ stepAtOne_one_ne_intervalIntegral_deriv (hg.eq_intervalIntegral_deriv 1)

end Witnesses

end Papers.arxiv_2404_09019

end
