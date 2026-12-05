module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Potts, "Aggregation-diffusion
   in heterogeneous environments", arXiv:2409.10147 (v1), https://arxiv.org/abs/2409.10147v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10147.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Clump Landscapes, Steady-State Ansätze, and Reduced Energy

Formalizes the single-clump and two-clump resource landscapes, homogeneous and Laplace scale
radii, symmetric single-clump steady-state ansatz, mass normalization condition, boundary
continuity condition, fourth-order reduced energy functional, and Appendix A Laplace-kernel
reduced energy equivalence from Sections 4, 6, and Appendix A of
Jonathan R. Potts, "Aggregation-diffusion in heterogeneous environments" (`arXiv:2409.10147v1`),
under standard Lean axioms.

## Main declarations

- `singleClumpLandscape` and `twoClumpLandscape`: single-clump (`eq:ax_1hump`) and two-clump
  (`eq:ax_2clump`) resource landscapes.
- `homogScaleRadius`, `laplaceScaleRadius`, and `homogMinimizerProfile`: characteristic radii
  $r_0$ (`eq:r0`) and $r_1$ (`eq:r1`), and homogeneous energy minimizer (`eq:ustarx_homr0`).
- `singleClumpAnsatz`: symmetric single-clump steady-state ansatz (`eq:ustarx_1hump`,
  `eq:ustarx_1humpl`), with evenness (`singleClumpAnsatz_even`) and continuity at $\pm 1/n$.
- `singleClumpAlpha0` and `totalMass_singleClumpAnsatz_eq_p_iff`: mass normalization
  (`eq:1hump_alpha0`, `eq:1hump_alpha0l`).
- `singleClumpQ` and `continuous_singleClumpAnsatz_iff`: global continuity condition at $\pm r$
  (`eq:1hump_Qcts`, `eq:1hump_Qctsl`).
- `singleClumpReducedEnergy`, `fourthOrderEnergy_singleClumpAnsatz_eq`, and
  `laplaceEnergy_singleClumpAnsatz_eq`: reduced energy functional (`eq:1hump_energy`) and its
  unified form across both the fourth-order and Laplace-kernel models (Appendix A).

## Source correspondence

- `adh_potts.tex`, Section 4 (`sec:scl`, lines 330–404):
  Equations (`eq:ax_1hump`), (`eq:ustarx_homr0`), (`eq:r0`), (`eq:ustarx_1hump`),
  (`eq:1hump_alpha0`), (`eq:1hump_Qcts`), (`eq:1hump_energy`).
- Section 6 (`sec:ni2`, lines 513–519): Equation (`eq:ax_2clump`).
- Appendix A (`sec:AppA`, lines 569–613): Equations (`eq:r1`), (`eq:ustarx_1humpl`),
  (`eq:1hump_alpha0l`), (`eq:1hump_Qctsl`), (`eq:kmcos1`)–(`eq:kmsin2`), and unified reduced
  energy identity (line 612).
-/

namespace Papers.arxiv_2409_10147

open MeasureTheory Set

public section

/-! ### Single-Clump & Two-Clump Landscapes, Scale Radii, and Profiles -/

/-- Single-clump attractive resource landscape
$A(x) = a_n [1 + \cos(n \pi x)] \mathbf{1}_{|x| < 1/n}$ from Equation (`eq:ax_1hump`). -/
noncomputable def singleClumpLandscape (n : ℕ) (aₙ x : ℝ) : ℝ :=
  if |x| < (n : ℝ)⁻¹ then aₙ * (1 + Real.cos ((n : ℝ) * Real.pi * x)) else 0

theorem singleClumpLandscape_def (n : ℕ) (aₙ x : ℝ) :
    singleClumpLandscape n aₙ x =
      if |x| < (n : ℝ)⁻¹ then aₙ * (1 + Real.cos ((n : ℝ) * Real.pi * x)) else 0 := by
  unfold singleClumpLandscape
  rfl

private lemma singleClumpLandscape_of_lt {n : ℕ} {aₙ x : ℝ} (hx : |x| < (n : ℝ)⁻¹) :
    singleClumpLandscape n aₙ x = aₙ * (1 + Real.cos ((n : ℝ) * Real.pi * x)) := by
  rw [singleClumpLandscape_def, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

private lemma singleClumpLandscape_of_ge {n : ℕ} {aₙ x : ℝ} (hx : (n : ℝ)⁻¹ ≤ |x|) :
    singleClumpLandscape n aₙ x = 0 := by
  rw [singleClumpLandscape_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hx h).elim)]

/-- Symmetry $A(-x) = A(x)$ of `singleClumpLandscape`. -/
theorem singleClumpLandscape_neg (n : ℕ) (aₙ x : ℝ) :
    singleClumpLandscape n aₙ (-x) = singleClumpLandscape n aₙ x := by
  simp [singleClumpLandscape_def]

/-- Two-clump attractive resource landscape
$A(x) = a_4 [1 - \cos(4 \pi x)] \mathbf{1}_{|x| < 1/2}$ from Equation (`eq:ax_2clump`). -/
noncomputable def twoClumpLandscape (a₄ x : ℝ) : ℝ :=
  if |x| < 1 / 2 then a₄ * (1 - Real.cos (4 * Real.pi * x)) else 0

theorem twoClumpLandscape_def (a₄ x : ℝ) :
    twoClumpLandscape a₄ x =
      if |x| < 1 / 2 then a₄ * (1 - Real.cos (4 * Real.pi * x)) else 0 := by
  unfold twoClumpLandscape
  rfl

/-- Symmetry $A(-x) = A(x)$ of `twoClumpLandscape`. -/
theorem twoClumpLandscape_neg (a₄ x : ℝ) :
    twoClumpLandscape a₄ (-x) = twoClumpLandscape a₄ x := by
  simp [twoClumpLandscape_def]

/-- Characteristic aggregation half-width $r_0 = \pi \sqrt{\frac{\gamma \sigma^2}{2(\gamma - 1)}}$
in the fourth-order model from Equation (`eq:r0`). -/
noncomputable def homogScaleRadius (γ sigma : ℝ) : ℝ :=
  Real.pi * Real.sqrt (γ * sigma ^ 2 / (2 * (γ - 1)))

theorem homogScaleRadius_def (γ sigma : ℝ) :
    homogScaleRadius γ sigma = Real.pi * Real.sqrt (γ * sigma ^ 2 / (2 * (γ - 1))) := by
  unfold homogScaleRadius
  rfl

/-- Positivity $r_0 > 0$ for $\gamma > 1$ and $\sigma > 0$. -/
theorem homogScaleRadius_pos {γ sigma : ℝ} (hγ : 1 < γ) (hsigma : 0 < sigma) :
    0 < homogScaleRadius γ sigma := by
  rw [homogScaleRadius_def]
  have hγsub : 0 < γ - 1 := by linarith
  have hrad : 0 < γ * sigma ^ 2 / (2 * (γ - 1)) := by positivity
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr hrad)

/-- Square identity $r_0^2 = \pi^2 \frac{\gamma \sigma^2}{2(\gamma - 1)}$ for $\gamma > 1$ and
$\sigma > 0$. -/
theorem homogScaleRadius_sq {γ sigma : ℝ} (hγ : 1 < γ) (hsigma : 0 < sigma) :
    (homogScaleRadius γ sigma) ^ 2 = Real.pi ^ 2 * (γ * sigma ^ 2 / (2 * (γ - 1))) := by
  rw [homogScaleRadius_def, mul_pow]
  have hγsub : 0 < γ - 1 := by linarith
  rw [Real.sq_sqrt (by positivity)]

/-- Characteristic aggregation half-width $r_1 = \sqrt{\frac{\pi^2}{m^2(\gamma - 1)}}$ in the
Laplace-kernel model from Equation (`eq:r1`). -/
noncomputable def laplaceScaleRadius (m γ : ℝ) : ℝ :=
  Real.sqrt (Real.pi ^ 2 / (m ^ 2 * (γ - 1)))

theorem laplaceScaleRadius_def (m γ : ℝ) :
    laplaceScaleRadius m γ = Real.sqrt (Real.pi ^ 2 / (m ^ 2 * (γ - 1))) := by
  unfold laplaceScaleRadius
  rfl

/-- Positivity $r_1 > 0$ for $m > 0$ and $\gamma > 1$. -/
theorem laplaceScaleRadius_pos {m γ : ℝ} (hm : 0 < m) (hγ : 1 < γ) :
    0 < laplaceScaleRadius m γ := by
  rw [laplaceScaleRadius_def]
  have hγsub : 0 < γ - 1 := by linarith
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square identity $r_1^2 = \frac{\pi^2}{m^2(\gamma - 1)}$ for $m > 0$ and $\gamma > 1$. -/
theorem laplaceScaleRadius_sq {m γ : ℝ} (hm : 0 < m) (hγ : 1 < γ) :
    (laplaceScaleRadius m γ) ^ 2 = Real.pi ^ 2 / (m ^ 2 * (γ - 1)) := by
  rw [laplaceScaleRadius_def]
  have hγsub : 0 < γ - 1 := by linarith
  rw [Real.sq_sqrt (by positivity)]

/-- Homogeneous-landscape ($A(x) = 0$) minimum-energy aggregation profile
$u_\ast(x)|_{A=0} = \frac{p}{2r_0}[1 + \cos(x\pi / r_0)]\mathbf{1}_{|x| < r_0}$
from Equation (`eq:ustarx_homr0`). -/
noncomputable def homogMinimizerProfile (p γ sigma x : ℝ) : ℝ :=
  let r₀ := homogScaleRadius γ sigma
  if |x| < r₀ then (p / (2 * r₀)) * (1 + Real.cos (x * Real.pi / r₀)) else 0

theorem homogMinimizerProfile_def (p γ sigma x : ℝ) :
    homogMinimizerProfile p γ sigma x =
      let r₀ := homogScaleRadius γ sigma
      if |x| < r₀ then (p / (2 * r₀)) * (1 + Real.cos (x * Real.pi / r₀)) else 0 := by
  unfold homogMinimizerProfile
  rfl

/-- Symmetry $u_\ast(-x)|_{A=0} = u_\ast(x)|_{A=0}$ of `homogMinimizerProfile`. -/
theorem homogMinimizerProfile_neg (p γ sigma x : ℝ) :
    homogMinimizerProfile p γ sigma (-x) = homogMinimizerProfile p γ sigma x := by
  simp [homogMinimizerProfile_def, neg_div]

/-- Particular-solution Fourier amplitude
$\alpha_n = \frac{2 a_n}{2(1 - \gamma) + \gamma \sigma^2 n^2 \pi^2}$ in the fourth-order model
from Equation (`eq:alphabet4`). -/
noncomputable def singleClumpFourthOrderModeCoeff (n : ℕ) (aₙ γ sigma : ℝ) : ℝ :=
  2 * aₙ / (2 * (1 - γ) + γ * sigma ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2)

theorem singleClumpFourthOrderModeCoeff_def (n : ℕ) (aₙ γ sigma : ℝ) :
    singleClumpFourthOrderModeCoeff n aₙ γ sigma =
      2 * aₙ / (2 * (1 - γ) + γ * sigma ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) := by
  unfold singleClumpFourthOrderModeCoeff
  rfl

/-- Particular-solution Fourier amplitude
$\alpha_n = \frac{(n^2 \pi^2 + m^2) a_n}{n^2 \pi^2 + m^2 (1 - \gamma)}$ in the Laplace-kernel
model from Equation (`eq:alphabet`). -/
noncomputable def singleClumpLaplaceModeCoeff (n : ℕ) (aₙ m γ : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) * aₙ /
    ((n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))

theorem singleClumpLaplaceModeCoeff_def (n : ℕ) (aₙ m γ : ℝ) :
    singleClumpLaplaceModeCoeff n aₙ m γ =
      ((n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) * aₙ /
        ((n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ)) := by
  unfold singleClumpLaplaceModeCoeff
  rfl

/-! ### Single-Clump Steady-State Ansatz (`eq:ustarx_1hump`, `eq:ustarx_1humpl`) -/

/-- Symmetric single-clump steady-state ansatz $u_\ast(x)$ supported on $[-r, r]$ from
Equations (`eq:ustarx_1hump`) and (`eq:ustarx_1humpl`). -/
noncomputable def singleClumpAnsatz (n : ℕ) (α₀ αₙ Q r₀ r x : ℝ) : ℝ :=
  if |x| ≤ (n : ℝ)⁻¹ ∧ |x| ≤ r then
    α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) + Q * Real.cos (x * Real.pi / r₀)
  else if (n : ℝ)⁻¹ < |x| ∧ |x| ≤ r then
    α₀ + Q * Real.cos (x * Real.pi / r₀)
  else 0

theorem singleClumpAnsatz_def (n : ℕ) (α₀ αₙ Q r₀ r x : ℝ) :
    singleClumpAnsatz n α₀ αₙ Q r₀ r x =
      if |x| ≤ (n : ℝ)⁻¹ ∧ |x| ≤ r then
        α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) + Q * Real.cos (x * Real.pi / r₀)
      else if (n : ℝ)⁻¹ < |x| ∧ |x| ≤ r then
        α₀ + Q * Real.cos (x * Real.pi / r₀)
      else 0 := by
  unfold singleClumpAnsatz
  rfl

private lemma singleClumpAnsatz_of_le_inv_n {n : ℕ} {α₀ αₙ Q r₀ r x : ℝ}
    (hxb : |x| ≤ (n : ℝ)⁻¹) (hxr : |x| ≤ r) :
    singleClumpAnsatz n α₀ αₙ Q r₀ r x =
      α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) + Q * Real.cos (x * Real.pi / r₀) := by
  rw [singleClumpAnsatz_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hxb, hxr⟩).elim)]

private lemma singleClumpAnsatz_of_gt_inv_n {n : ℕ} {α₀ αₙ Q r₀ r x : ℝ}
    (hxb : (n : ℝ)⁻¹ < |x|) (hxr : |x| ≤ r) :
    singleClumpAnsatz n α₀ αₙ Q r₀ r x = α₀ + Q * Real.cos (x * Real.pi / r₀) := by
  rw [singleClumpAnsatz_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hxb h.1).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨hxb, hxr⟩).elim)]

private lemma singleClumpAnsatz_of_gt_r {n : ℕ} {α₀ αₙ Q r₀ r x : ℝ} (hxr : r < |x|) :
    singleClumpAnsatz n α₀ αₙ Q r₀ r x = 0 := by
  rw [singleClumpAnsatz_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hxr h.2).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hxr h.2).elim)]

/-- Evenness $u_\ast(-x) = u_\ast(x)$ of `singleClumpAnsatz`. -/
theorem singleClumpAnsatz_even (n : ℕ) (α₀ αₙ Q r₀ r x : ℝ) :
    singleClumpAnsatz n α₀ αₙ Q r₀ r (-x) = singleClumpAnsatz n α₀ αₙ Q r₀ r x := by
  simp only [singleClumpAnsatz_def, abs_neg]
  have h1 : Real.pi * (n : ℝ) * -x = -(Real.pi * (n : ℝ) * x) := by ring
  have h2 : -x * Real.pi / r₀ = -(x * Real.pi / r₀) := by ring
  rw [h1, h2, Real.cos_neg, Real.cos_neg]

private lemma continuous_if_abs_le {v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : Continuous v) (hva : v a = 0) (hvna : v (-a) = 0) :
    Continuous (fun x ↦ if |x| ≤ a then v x else 0) := by
  have heq : (fun x ↦ if |x| ≤ a then v x else 0) =
      fun x ↦ if x ∈ Icc (-a) a then v x else 0 := by
    ext x
    simp [abs_le]
  rw [heq]
  refine Continuous.if (fun x hx ↦ ?_) hv continuous_zero
  change x ∈ frontier (Icc (-a) a) at hx
  rw [frontier_Icc (by linarith : -a ≤ a)] at hx
  rcases hx with rfl | rfl
  · exact hvna
  · exact hva

/-- Continuity of `singleClumpAnsatz` at $x = 1/n$ for $n > 0$, $r > 0$, $r \neq 1/n$
(since $1 + \cos(\pi) = 0$). -/
theorem singleClumpAnsatz_continuousAt_inv_n {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : 0 < r) (hrn : r ≠ (n : ℝ)⁻¹) (α₀ αₙ Q r₀ : ℝ) :
    ContinuousAt (singleClumpAnsatz n α₀ αₙ Q r₀ r) (n : ℝ)⁻¹ := by
  set b : ℝ := (n : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr hn)
  rcases lt_trichotomy r b with hlt | rfl | hgt
  · have hev : singleClumpAnsatz n α₀ αₙ Q r₀ r =ᶠ[nhds b] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      exact singleClumpAnsatz_of_gt_r (lt_of_lt_of_le hy (le_abs_self y))
    exact hev.continuousAt
  · exact (hrn rfl).elim
  · let f₁ : ℝ → ℝ := fun y ↦
      α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * y)) + Q * Real.cos (y * Real.pi / r₀)
    let f₂ : ℝ → ℝ := fun y ↦ α₀ + Q * Real.cos (y * Real.pi / r₀)
    let g : ℝ → ℝ := fun y ↦ if y ∈ Iic b then f₁ y else f₂ y
    have hf₁ : Continuous f₁ := by fun_prop
    have hf₂ : Continuous f₂ := by fun_prop
    have hf12 : f₁ b = f₂ b := by
      dsimp [f₁, f₂, b]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have harg : Real.pi * (n : ℝ) * (n : ℝ)⁻¹ = Real.pi := by
        rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]
      rw [harg, Real.cos_pi]
      ring
    have hg : Continuous g := by
      refine Continuous.if (fun x hx ↦ ?_) hf₁ hf₂
      change x ∈ frontier (Iic b) at hx
      rw [frontier_Iic] at hx
      rcases hx with rfl
      exact hf12
    have hev : singleClumpAnsatz n α₀ αₙ Q r₀ r =ᶠ[nhds b] g := by
      filter_upwards [Ioo_mem_nhds hb hgt] with y hy
      have hyabs : |y| = y := abs_of_pos hy.1
      have hyr : |y| ≤ r := by
        rw [hyabs]
        exact hy.2.le
      dsimp [g]
      by_cases hyb : y ≤ b
      · have hyb' : |y| ≤ (n : ℝ)⁻¹ := by
          rw [hyabs]
          exact hyb
        rw [singleClumpAnsatz_of_le_inv_n hyb' hyr,
          ite_eq_left_iff.mpr (fun h ↦ (h (mem_Iic.mpr hyb)).elim)]
      · have hyb' : (n : ℝ)⁻¹ < |y| := by
          rw [hyabs]
          exact not_le.mp hyb
        rw [singleClumpAnsatz_of_gt_inv_n hyb' hyr,
          ite_eq_right_iff.mpr (fun h ↦ (hyb (mem_Iic.mp h)).elim)]
    exact hg.continuousAt.congr hev.symm

/-- Continuity of `singleClumpAnsatz` at $x = -1/n$ for $n > 0$, $r > 0$, $r \neq 1/n$. -/
theorem singleClumpAnsatz_continuousAt_neg_inv_n {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : 0 < r) (hrn : r ≠ (n : ℝ)⁻¹) (α₀ αₙ Q r₀ : ℝ) :
    ContinuousAt (singleClumpAnsatz n α₀ αₙ Q r₀ r) (-(n : ℝ)⁻¹) := by
  have hc := singleClumpAnsatz_continuousAt_inv_n hn hr hrn α₀ αₙ Q r₀
  have hcomp : ContinuousAt (fun x ↦ singleClumpAnsatz n α₀ αₙ Q r₀ r (-x)) (-(n : ℝ)⁻¹) := by
    have hneg : ContinuousAt (fun x : ℝ ↦ -x) (-(n : ℝ)⁻¹) := continuous_neg.continuousAt
    have hc' : ContinuousAt (singleClumpAnsatz n α₀ αₙ Q r₀ r) (-(-(n : ℝ)⁻¹)) := by
      simpa using hc
    exact hc'.comp hneg
  have heq : (fun x ↦ singleClumpAnsatz n α₀ αₙ Q r₀ r (-x)) =
      singleClumpAnsatz n α₀ αₙ Q r₀ r :=
    funext fun x ↦ singleClumpAnsatz_even n α₀ αₙ Q r₀ r x
  rwa [heq] at hcomp

/-! ### Mass Normalization (`eq:1hump_alpha0`, `eq:1hump_alpha0l`) -/

/-- Closed-form mass normalization formula for $\alpha_0$ from Equations (`eq:1hump_alpha0`) and
(`eq:1hump_alpha0l`). -/
noncomputable def singleClumpAlpha0 (n : ℕ) (p αₙ Q r₀ r : ℝ) : ℝ :=
  if r < (n : ℝ)⁻¹ then
    p / (2 * r) - αₙ - (αₙ / (Real.pi * (n : ℝ) * r)) * Real.sin (Real.pi * (n : ℝ) * r) -
      (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)
  else
    p / (2 * r) - αₙ / ((n : ℝ) * r) -
      (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)

theorem singleClumpAlpha0_def (n : ℕ) (p αₙ Q r₀ r : ℝ) :
    singleClumpAlpha0 n p αₙ Q r₀ r =
      if r < (n : ℝ)⁻¹ then
        p / (2 * r) - αₙ - (αₙ / (Real.pi * (n : ℝ) * r)) * Real.sin (Real.pi * (n : ℝ) * r) -
          (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)
      else
        p / (2 * r) - αₙ / ((n : ℝ) * r) -
          (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀) := by
  unfold singleClumpAlpha0
  rfl

private lemma integral_cos_mul_symm {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    ∫ x in (-a)..a, Real.cos (ω * x) = 2 * Real.sin (ω * a) / ω := by
  have hd : ∀ x ∈ uIcc (-a) a,
      HasDerivAt (fun y ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun y ↦ ω * y) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x) * ω / ω) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin (ω * x)).comp x hlin).div_const ω
    convert hsin using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun x ↦ Real.cos (ω * x)) volume (-a) a :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_neg, Real.sin_neg]
  ring

private lemma totalMass_eq_intervalIntegral_symm {u : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hsupp : ∀ x, r < |x| → u x = 0) :
    totalMass u = ∫ x in (-r)..r, u x := by
  have hind : u = (Icc (-r) r).indicator u := by
    ext x
    rw [Set.indicator_apply]
    by_cases hx : x ∈ Icc (-r) r
    · simp [hx]
    · have hgt : r < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · exact lt_of_lt_of_le hgt (le_abs_self x)
      simp [hx, hsupp x hgt]
  rw [totalMass_def]
  conv_lhs => rw [hind]
  rw [integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
  exact hg.congr_fun (fun x hx ↦ (h x hx).symm) measurableSet_Ioo

/-- Total mass of `homogMinimizerProfile` equals $p$ for $\gamma > 1$ and $\sigma > 0$. -/
theorem totalMass_homogMinimizerProfile {γ sigma : ℝ} (hγ : 1 < γ) (hsigma : 0 < sigma)
    (p : ℝ) : totalMass (homogMinimizerProfile p γ sigma) = p := by
  set r₀ := homogScaleRadius γ sigma
  have hr₀ : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  rw [totalMass_eq_intervalIntegral_symm hr₀.le]
  · have hcongr : ∀ x ∈ Ioo (-r₀) r₀,
        homogMinimizerProfile p γ sigma x =
          (p / (2 * r₀)) + (p / (2 * r₀)) * Real.cos ((Real.pi / r₀) * x) := by
      intro x hx
      have hxabs : |x| < r₀ := abs_lt.mpr ⟨hx.1, hx.2⟩
      rw [homogMinimizerProfile_def]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hxabs).elim)]
      have harg : x * Real.pi / r₀ = (Real.pi / r₀) * x := by ring
      rw [harg]
      ring
    rw [intervalIntegral_congr_Ioo (by linarith) hcongr]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ p / (2 * r₀)) volume (-r₀) r₀ :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (p / (2 * r₀)) * Real.cos ((Real.pi / r₀) * x))
        volume (-r₀) r₀ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_cos_mul_symm (div_ne_zero Real.pi_ne_zero hr₀.ne') r₀]
    have harg : (Real.pi / r₀) * r₀ = Real.pi := div_mul_cancel₀ Real.pi hr₀.ne'
    rw [harg, Real.sin_pi]
    simp only [smul_eq_mul, mul_zero, zero_div, add_zero]
    have h2r₀ : 2 * r₀ ≠ 0 := by positivity
    calc (r₀ - -r₀) * (p / (2 * r₀)) = (2 * r₀) * (p / (2 * r₀)) := by ring
      _ = p := mul_div_cancel₀ p h2r₀
  · intro x hx
    rw [homogMinimizerProfile_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hx.le h).elim)]

/-- Mass normalization equivalence (`eq:1hump_alpha0`, `eq:1hump_alpha0l`): for $n > 0$, $r_0 > 0$,
and $r > 0$, $\int_{-\infty}^\infty u_\ast(x)\,dx = p$ if and only if
$\alpha_0 = \mathrm{singleClumpAlpha0}$. -/
theorem totalMass_singleClumpAnsatz_eq_p_iff {n : ℕ} (hn : 0 < n) {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (p α₀ αₙ Q : ℝ) :
    totalMass (singleClumpAnsatz n α₀ αₙ Q r₀ r) = p ↔
      α₀ = singleClumpAlpha0 n p αₙ Q r₀ r := by
  set b : ℝ := (n : ℝ)⁻¹
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2r : 2 * r ≠ 0 := by positivity
  rw [totalMass_eq_intervalIntegral_symm hr.le]
  · by_cases hrb : r < b
    · have hcongr : ∀ x ∈ Ioo (-r) r,
          singleClumpAnsatz n α₀ αₙ Q r₀ r x =
            (α₀ + αₙ) + αₙ * Real.cos ((Real.pi * (n : ℝ)) * x) +
              Q * Real.cos ((Real.pi / r₀) * x) := by
        intro x hx
        have hxr : |x| ≤ r := (abs_lt.mpr hx).le
        have hxb : |x| ≤ b := le_trans hxr hrb.le
        rw [singleClumpAnsatz_of_le_inv_n hxb hxr]
        have harg : x * Real.pi / r₀ = (Real.pi / r₀) * x := by ring
        rw [harg]
        ring
      rw [intervalIntegral_congr_Ioo (by linarith) hcongr]
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ α₀ + αₙ) volume (-r) r :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable
          (fun x : ℝ ↦ αₙ * Real.cos ((Real.pi * (n : ℝ)) * x)) volume (-r) r :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi3 : IntervalIntegrable (fun x : ℝ ↦ Q * Real.cos ((Real.pi / r₀) * x))
          volume (-r) r :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_cos_mul_symm (mul_ne_zero hpi hn0) r,
        integral_cos_mul_symm (div_ne_zero hpi hr₀.ne') r]
      have hmass :
          (r - -r) • (α₀ + αₙ) +
            αₙ * (2 * Real.sin (Real.pi * (n : ℝ) * r) / (Real.pi * (n : ℝ))) +
            Q * (2 * Real.sin (Real.pi / r₀ * r) / (Real.pi / r₀)) =
          2 * r * (α₀ + αₙ +
            (αₙ / (Real.pi * (n : ℝ) * r)) * Real.sin (Real.pi * (n : ℝ) * r) +
            (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)) := by
        simp only [smul_eq_mul]
        have harg : Real.pi / r₀ * r = r * Real.pi / r₀ := by ring
        rw [harg]
        field_simp [hpi, hn0, hr₀.ne', hr.ne']
        ring
      rw [hmass, singleClumpAlpha0_def, ite_eq_left_iff.mpr (fun h ↦ (h hrb).elim)]
      constructor
      · intro h
        have hdiv : α₀ + αₙ +
            (αₙ / (Real.pi * (n : ℝ) * r)) * Real.sin (Real.pi * (n : ℝ) * r) +
            (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀) = p / (2 * r) := by
          field_simp [h2r] at h ⊢
          linarith
        linarith
      · intro h
        rw [h]
        field_simp [h2r]
        ring
    · have hbr : b ≤ r := not_lt.mp hrb
      let g₁ : ℝ → ℝ := fun x ↦ α₀ + Q * Real.cos ((Real.pi / r₀) * x)
      let g₂ : ℝ → ℝ := fun x ↦
        if |x| ≤ b then αₙ + αₙ * Real.cos ((Real.pi * (n : ℝ)) * x) else 0
      have hcongr : ∀ x ∈ Ioo (-r) r,
          singleClumpAnsatz n α₀ αₙ Q r₀ r x = g₁ x + g₂ x := by
        intro x hx
        have hxr : |x| ≤ r := (abs_lt.mpr hx).le
        have harg : x * Real.pi / r₀ = (Real.pi / r₀) * x := by ring
        dsimp [g₁, g₂]
        by_cases hxb : |x| ≤ b
        · rw [singleClumpAnsatz_of_le_inv_n hxb hxr, ite_eq_left_iff.mpr (fun h ↦ (h hxb).elim),
            harg]
          ring
        · rw [singleClumpAnsatz_of_gt_inv_n (not_le.mp hxb) hxr,
            ite_eq_right_iff.mpr (fun h ↦ (hxb h).elim), harg]
          ring
      have hg₁_int : IntervalIntegrable g₁ volume (-r) r :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hg₂_eq : g₂ = (Icc (-b) b).indicator
          (fun x ↦ αₙ + αₙ * Real.cos ((Real.pi * (n : ℝ)) * x)) := by
        ext x
        simp [g₂, Set.indicator_apply, abs_le]
      have hg₂_int : IntervalIntegrable g₂ volume (-r) r := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -r ≤ r), hg₂_eq]
        have hcont_in : Continuous (fun x ↦ αₙ + αₙ * Real.cos ((Real.pi * (n : ℝ)) * x)) := by
          fun_prop
        exact (hcont_in.integrableOn_Icc).indicator measurableSet_Icc
      rw [intervalIntegral_congr_Ioo (by linarith) hcongr,
        intervalIntegral.integral_add hg₁_int hg₂_int]
      have hIg₁ : (∫ x in (-r)..r, g₁ x) =
          2 * r * (α₀ + (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)) := by
        dsimp [g₁]
        have hcos_int : IntervalIntegrable (fun x ↦ Q * Real.cos ((Real.pi / r₀) * x))
            volume (-r) r :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        rw [intervalIntegral.integral_add intervalIntegrable_const hcos_int,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          integral_cos_mul_symm (div_ne_zero hpi hr₀.ne') r]
        simp only [smul_eq_mul]
        have harg : Real.pi / r₀ * r = r * Real.pi / r₀ := by ring
        rw [harg]
        field_simp [hpi, hr₀.ne', hr.ne']
        ring
      have hIg₂ : (∫ x in (-r)..r, g₂ x) = 2 * r * (αₙ / ((n : ℝ) * r)) := by
        have hsub_icc : Icc (-r) r ∩ Icc (-b) b = Icc (-b) b :=
          inter_eq_right.mpr fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hcos_int : IntervalIntegrable (fun x ↦ αₙ * Real.cos ((Real.pi * (n : ℝ)) * x))
            volume (-b) b :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        rw [hg₂_eq, intervalIntegral.integral_of_le (by linarith),
          ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc, hsub_icc,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_add intervalIntegrable_const hcos_int,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          integral_cos_mul_symm (mul_ne_zero hpi hn0) b]
        simp only [smul_eq_mul]
        have harg : Real.pi * (n : ℝ) * b = Real.pi := by
          dsimp [b]
          rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]
        rw [harg, Real.sin_pi]
        simp only [mul_zero, zero_div, add_zero]
        dsimp [b]
        field_simp [hn0, hr.ne']
        ring
      rw [hIg₁, hIg₂, singleClumpAlpha0_def, ite_eq_right_iff.mpr (fun h ↦ (hrb h).elim)]
      constructor
      · intro h
        have hdiv : α₀ + αₙ / ((n : ℝ) * r) +
            (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀) = p / (2 * r) := by
          field_simp [h2r] at h ⊢
          linarith
        linarith
      · intro h
        rw [h]
        field_simp [h2r]
        ring
  · intro x hx
    exact singleClumpAnsatz_of_gt_r hx

/-! ### Global Continuity Condition at $\pm r$ (`eq:1hump_Qcts`, `eq:1hump_Qctsl`) -/

/-- Continuity amplitude $Q$ ensuring $u_\ast(\pm r) = 0$ from Equations (`eq:1hump_Qcts`) and
(`eq:1hump_Qctsl`). -/
noncomputable def singleClumpQ (n : ℕ) (α₀ αₙ r₀ r : ℝ) : ℝ :=
  if r < (n : ℝ)⁻¹ then
    -(α₀ + αₙ + αₙ * Real.cos (Real.pi * (n : ℝ) * r)) / Real.cos (r * Real.pi / r₀)
  else
    -α₀ / Real.cos (r * Real.pi / r₀)

theorem singleClumpQ_def (n : ℕ) (α₀ αₙ r₀ r : ℝ) :
    singleClumpQ n α₀ αₙ r₀ r =
      if r < (n : ℝ)⁻¹ then
        -(α₀ + αₙ + αₙ * Real.cos (Real.pi * (n : ℝ) * r)) / Real.cos (r * Real.pi / r₀)
      else
        -α₀ / Real.cos (r * Real.pi / r₀) := by
  unfold singleClumpQ
  rfl

/-- Global continuity equivalence (`eq:1hump_Qcts`, `eq:1hump_Qctsl`): for $n > 0$, $r_0 > 0$,
$r > 0$, and $\cos(r \pi / r_0) \neq 0$, $u_\ast$ is continuous on $\mathbb{R}$ if and only if
$Q = \mathrm{singleClumpQ}$. -/
theorem continuous_singleClumpAnsatz_iff {n : ℕ} (hn : 0 < n) {r₀ r : ℝ}
    (_hr₀ : 0 < r₀) (hr : 0 < r) (α₀ αₙ Q : ℝ)
    (hcos : Real.cos (r * Real.pi / r₀) ≠ 0) :
    Continuous (singleClumpAnsatz n α₀ αₙ Q r₀ r) ↔
      Q = singleClumpQ n α₀ αₙ r₀ r := by
  set b : ℝ := (n : ℝ)⁻¹
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr hn)
  constructor
  · intro hcont
    have hr_val : singleClumpAnsatz n α₀ αₙ Q r₀ r r = 0 := by
      have hadd : ContinuousAt (fun t : ℝ ↦ r + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hadd' : Filter.Tendsto (fun t : ℝ ↦ r + t) (nhdsWithin 0 (Ioi 0)) (nhds r) := by
        simpa using hadd.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Filter.Tendsto (fun t : ℝ ↦ singleClumpAnsatz n α₀ αₙ Q r₀ r (r + t))
          (nhdsWithin 0 (Ioi 0)) (nhds (singleClumpAnsatz n α₀ αₙ Q r₀ r r)) :=
        hcont.continuousAt.tendsto.comp hadd'
      have hzero : Filter.Tendsto (fun t : ℝ ↦ singleClumpAnsatz n α₀ αₙ Q r₀ r (r + t))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [mem_Ioi] at ht
        exact (singleClumpAnsatz_of_gt_r
          (lt_of_lt_of_le (by linarith) (le_abs_self (r + t)))).symm
      exact tendsto_nhds_unique hlim hzero
    have hrabs : |r| = r := abs_of_pos hr
    have hrle : |r| ≤ r := hrabs.le
    rw [singleClumpQ_def]
    by_cases hrb : r < b
    · have hrleb : |r| ≤ (n : ℝ)⁻¹ := by
        rw [hrabs]
        exact hrb.le
      rw [singleClumpAnsatz_of_le_inv_n hrleb hrle] at hr_val
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hrb).elim), eq_div_iff hcos]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hrb h).elim)]
      have hbr : b ≤ r := not_lt.mp hrb
      rcases lt_or_eq_of_le hbr with hlt | rfl
      · have hrgtb : (n : ℝ)⁻¹ < |r| := by
          rw [hrabs]
          exact hlt
        rw [singleClumpAnsatz_of_gt_inv_n hrgtb hrle] at hr_val
        rw [eq_div_iff hcos]
        linarith
      · rw [singleClumpAnsatz_of_le_inv_n hrle hrle] at hr_val
        have harg : Real.pi * (n : ℝ) * b = Real.pi := by
          dsimp [b]
          rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]
        rw [harg, Real.cos_pi] at hr_val
        rw [eq_div_iff hcos]
        linarith
  · intro hQ
    rw [hQ, singleClumpQ_def]
    by_cases hrb : r < b
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hrb).elim)]
      set Q' := -(α₀ + αₙ + αₙ * Real.cos (Real.pi * (n : ℝ) * r)) /
        Real.cos (r * Real.pi / r₀)
      let v : ℝ → ℝ := fun x ↦
        α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) + Q' * Real.cos (x * Real.pi / r₀)
      have hv_cont : Continuous v := by fun_prop
      have hvr : v r = 0 := by
        dsimp [v, Q']
        rw [div_mul_cancel₀ _ hcos]
        ring
      have hvnr : v (-r) = 0 := by
        have hev : v (-r) = v r := by
          simp [v, neg_div]
        rw [hev, hvr]
      have heq : singleClumpAnsatz n α₀ αₙ Q' r₀ r = fun x ↦ if |x| ≤ r then v x else 0 := by
        ext x
        by_cases hxr : |x| ≤ r
        · have hxb : |x| ≤ b := le_trans hxr hrb.le
          rw [singleClumpAnsatz_of_le_inv_n hxb hxr, ite_eq_left_iff.mpr (fun h ↦ (h hxr).elim)]
        · rw [singleClumpAnsatz_of_gt_r (not_le.mp hxr),
            ite_eq_right_iff.mpr (fun h ↦ (hxr h).elim)]
      rw [heq]
      exact continuous_if_abs_le hr.le hv_cont hvr hvnr
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hrb h).elim)]
      have hbr : b ≤ r := not_lt.mp hrb
      set Q' := -α₀ / Real.cos (r * Real.pi / r₀)
      let w : ℝ → ℝ := fun x ↦
        if |x| ≤ b then αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) else 0
      have hw_cont : Continuous w := by
        refine continuous_if_abs_le hb.le (by fun_prop) ?_ ?_
        · have harg : Real.pi * (n : ℝ) * b = Real.pi := by
            dsimp [b]
            rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]
          rw [harg, Real.cos_pi]
          ring
        · have harg : Real.pi * (n : ℝ) * (-b) = -Real.pi := by
            dsimp [b]
            rw [mul_neg, mul_assoc, mul_inv_cancel₀ hn0, mul_one]
          rw [harg, Real.cos_neg, Real.cos_pi]
          ring
      let v : ℝ → ℝ := fun x ↦ α₀ + Q' * Real.cos (x * Real.pi / r₀) + w x
      have hv_cont : Continuous v := (by fun_prop : Continuous fun x ↦
        α₀ + Q' * Real.cos (x * Real.pi / r₀)).add hw_cont
      have hvr : v r = 0 := by
        have hbase : α₀ + Q' * Real.cos (r * Real.pi / r₀) = 0 := by
          dsimp [Q']
          rw [div_mul_cancel₀ _ hcos]
          ring
        have hwr : w r = 0 := by
          dsimp [w]
          rcases lt_or_eq_of_le hbr with hlt | rfl
          · have hrgtb : ¬(|r| ≤ b) := not_le.mpr (lt_of_lt_of_le hlt (le_abs_self r))
            rw [ite_eq_right_iff.mpr (fun h ↦ (hrgtb h).elim)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h (abs_of_pos hr).le).elim)]
            have harg : Real.pi * (n : ℝ) * b = Real.pi := by
              dsimp [b]
              rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]
            rw [harg, Real.cos_pi]
            ring
        dsimp [v]
        linarith
      have hvnr : v (-r) = 0 := by
        have hev : v (-r) = v r := by
          simp [v, w, neg_div]
        rw [hev, hvr]
      have heq : singleClumpAnsatz n α₀ αₙ Q' r₀ r = fun x ↦ if |x| ≤ r then v x else 0 := by
        ext x
        by_cases hxr : |x| ≤ r
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxr).elim)]
          dsimp [v, w]
          by_cases hxb : |x| ≤ b
          · rw [singleClumpAnsatz_of_le_inv_n hxb hxr, ite_eq_left_iff.mpr (fun h ↦ (h hxb).elim)]
            ring
          · rw [singleClumpAnsatz_of_gt_inv_n (not_le.mp hxb) hxr,
              ite_eq_right_iff.mpr (fun h ↦ (hxb h).elim)]
            ring
        · rw [singleClumpAnsatz_of_gt_r (not_le.mp hxr),
            ite_eq_right_iff.mpr (fun h ↦ (hxr h).elim)]
      rw [heq]
      exact continuous_if_abs_le hr.le hv_cont hvr hvnr

/-! ### Reduced Energy Functional (`eq:1hump_energy`) & Appendix A Equivalence -/

/-- Reduced energy functional $E_2[u_\ast]$ (and $E_1[u_\ast]$ in Appendix A) evaluated on
`singleClumpAnsatz` from Equation (`eq:1hump_energy`). -/
noncomputable def singleClumpReducedEnergy (n : ℕ) (aₙ γ α₀ αₙ Q r₀ r : ℝ) : ℝ :=
  let u := singleClumpAnsatz n α₀ αₙ Q r₀ r
  if r < (n : ℝ)⁻¹ then
    ∫ x in (-r)..r, u x * ((1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x))
  else
    (∫ x in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹,
      u x * ((1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x))) +
    2 * ∫ x in (n : ℝ)⁻¹..r, u x * ((1 - γ) * α₀)

theorem singleClumpReducedEnergy_def (n : ℕ) (aₙ γ α₀ αₙ Q r₀ r : ℝ) :
    singleClumpReducedEnergy n aₙ γ α₀ αₙ Q r₀ r =
      let u := singleClumpAnsatz n α₀ αₙ Q r₀ r
      if r < (n : ℝ)⁻¹ then
        ∫ x in (-r)..r,
          u x * ((1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x))
      else
        (∫ x in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹,
          u x * ((1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x))) +
        2 * ∫ x in (n : ℝ)⁻¹..r, u x * ((1 - γ) * α₀) := by
  unfold singleClumpReducedEnergy
  rfl

private lemma iteratedDeriv_two_cos_mode (c ω x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c * Real.cos (ω * y)) x = -ω ^ 2 * (c * Real.cos (ω * x)) := by
  have hd1 : ∀ y, HasDerivAt (fun z ↦ c * Real.cos (ω * z)) (-c * ω * Real.sin (ω * y)) y := by
    intro y
    have hlin : HasDerivAt (fun z ↦ ω * z) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hcos : HasDerivAt (fun z ↦ c * Real.cos (ω * z)) (c * (-Real.sin (ω * y) * ω)) y := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul c
    convert hcos using 1
    ring
  have hd2 : HasDerivAt (fun y ↦ -c * ω * Real.sin (ω * y))
      (-ω ^ 2 * (c * Real.cos (ω * x))) x := by
    have hlin : HasDerivAt (fun z ↦ ω * z) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hsin : HasDerivAt (fun z ↦ -c * ω * Real.sin (ω * z))
        (-c * ω * (Real.cos (ω * x) * ω)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul (-c * ω)
    convert hsin using 1
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun y ↦ c * Real.cos (ω * y)) = fun y ↦ -c * ω * Real.sin (ω * y) :=
    funext fun y ↦ (hd1 y).deriv
  rw [heq]
  exact hd2.deriv

private lemma iteratedDeriv_two_inner_mode (α₀ αₙ Q ω₁ ω₂ x : ℝ) :
    iteratedDeriv 2
      (fun y ↦ α₀ + αₙ * (1 + Real.cos (ω₁ * y)) + Q * Real.cos (ω₂ * y)) x =
      -ω₁ ^ 2 * (αₙ * Real.cos (ω₁ * x)) - ω₂ ^ 2 * (Q * Real.cos (ω₂ * x)) := by
  let f₀ : ℝ → ℝ := fun _ ↦ α₀ + αₙ
  let f₁ : ℝ → ℝ := fun y ↦ αₙ * Real.cos (ω₁ * y)
  let f₂ : ℝ → ℝ := fun y ↦ Q * Real.cos (ω₂ * y)
  have hfn : (fun y ↦ α₀ + αₙ * (1 + Real.cos (ω₁ * y)) + Q * Real.cos (ω₂ * y)) =
      (f₀ + f₁) + f₂ := by
    ext y
    simp only [Pi.add_apply, f₀, f₁, f₂]
    ring
  have hc0 : ContDiff ℝ 2 f₀ := by
    dsimp [f₀]
    fun_prop
  have hc1 : ContDiff ℝ 2 f₁ := by
    dsimp [f₁]
    fun_prop
  have hc01 : ContDiff ℝ 2 (f₀ + f₁) := hc0.add hc1
  have hc2 : ContDiff ℝ 2 f₂ := by
    dsimp [f₂]
    fun_prop
  rw [hfn, iteratedDeriv_add hc01.contDiffAt hc2.contDiffAt,
    iteratedDeriv_add hc0.contDiffAt hc1.contDiffAt,
    iteratedDeriv_two_cos_mode, iteratedDeriv_two_cos_mode]
  have hf₀ : iteratedDeriv 2 f₀ x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [f₀]
  rw [hf₀]
  ring

private lemma iteratedDeriv_two_outer_mode (α₀ Q ω₂ x : ℝ) :
    iteratedDeriv 2 (fun y ↦ α₀ + Q * Real.cos (ω₂ * y)) x =
      -ω₂ ^ 2 * (Q * Real.cos (ω₂ * x)) := by
  let f₀ : ℝ → ℝ := fun _ ↦ α₀
  let f₂ : ℝ → ℝ := fun y ↦ Q * Real.cos (ω₂ * y)
  have hfn : (fun y ↦ α₀ + Q * Real.cos (ω₂ * y)) = f₀ + f₂ := rfl
  have hc0 : ContDiff ℝ 2 f₀ := by
    dsimp [f₀]
    fun_prop
  have hc2 : ContDiff ℝ 2 f₂ := by
    dsimp [f₂]
    fun_prop
  rw [hfn, iteratedDeriv_add hc0.contDiffAt hc2.contDiffAt, iteratedDeriv_two_cos_mode]
  have hf₀ : iteratedDeriv 2 f₀ x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [f₀]
  rw [hf₀]
  ring

/-- Pointwise fourth-order energy potential identity on the inner region $|x| < \min(1/n, r)$. -/
theorem fourthOrderPotential_singleClumpAnsatz_inner {n : ℕ} (_hn : 0 < n) {γ sigma r x : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma)
    (hres : 2 * (1 - γ) + γ * sigma ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0)
    (hx : |x| < (n : ℝ)⁻¹ ∧ |x| < r) (aₙ α₀ Q : ℝ) :
    let r₀ := homogScaleRadius γ sigma
    let αₙ := singleClumpFourthOrderModeCoeff n aₙ γ sigma
    let u := singleClumpAnsatz n α₀ αₙ Q r₀ r
    (1 - γ) * u x - 2 * singleClumpLandscape n aₙ x -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x =
      (1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x) := by
  intro r₀ αₙ u
  let uIn : ℝ → ℝ := fun y ↦
    α₀ + αₙ * (1 + Real.cos ((Real.pi * (n : ℝ)) * y)) + Q * Real.cos ((Real.pi / r₀) * y)
  have hev : u =ᶠ[nhds x] uIn := by
    have hopen : IsOpen {y : ℝ | |y| < (n : ℝ)⁻¹ ∧ |y| < r} :=
      (isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt continuous_abs continuous_const)
    filter_upwards [hopen.mem_nhds hx] with y hy
    dsimp [u, uIn]
    rw [singleClumpAnsatz_of_le_inv_n hy.1.le hy.2.le]
    have harg : y * Real.pi / r₀ = (Real.pi / r₀) * y := by ring
    rw [harg]
  have hd2 : iteratedDeriv 2 u x = iteratedDeriv 2 uIn x := hev.iteratedDeriv_eq 2
  have hux : u x = uIn x := hev.eq_of_nhds
  rw [hux, singleClumpLandscape_of_lt hx.1, hd2]
  dsimp [uIn]
  rw [iteratedDeriv_two_inner_mode]
  have hr₀_pos : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  have hr₀_sq : r₀ ^ 2 = Real.pi ^ 2 * (γ * sigma ^ 2 / (2 * (γ - 1))) :=
    homogScaleRadius_sq hγ hsigma
  have hγsub : 0 < γ - 1 := by linarith
  have hmode₀ : (γ * sigma ^ 2 / 2) * (Real.pi / r₀) ^ 2 = γ - 1 := by
    rw [div_pow, hr₀_sq]
    field_simp [hsigma.ne', hγsub.ne', Real.pi_ne_zero]
  have hmodeₙ : ((1 - γ) + (γ * sigma ^ 2 / 2) * (Real.pi * (n : ℝ)) ^ 2) * αₙ = aₙ := by
    dsimp [αₙ]
    rw [singleClumpFourthOrderModeCoeff_def, ← mul_div_assoc]
    have hnum : ((1 - γ) + (γ * sigma ^ 2 / 2) * (Real.pi * (n : ℝ)) ^ 2) * (2 * aₙ) =
        (2 * (1 - γ) + γ * sigma ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) * aₙ := by ring
    rw [hnum, mul_div_cancel_left₀ aₙ hres]
  have hcos_arg : Real.pi * (n : ℝ) * x = (n : ℝ) * Real.pi * x := by ring
  calc (1 - γ) * (α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) +
          Q * Real.cos (Real.pi / r₀ * x)) -
        2 * (aₙ * (1 + Real.cos ((n : ℝ) * Real.pi * x))) -
        (γ * sigma ^ 2 / 2) *
          (-(Real.pi * (n : ℝ)) ^ 2 * (αₙ * Real.cos (Real.pi * (n : ℝ) * x)) -
           (Real.pi / r₀) ^ 2 * (Q * Real.cos (Real.pi / r₀ * x)))
      = (1 - γ) * (α₀ + αₙ) +
          (((1 - γ) + (γ * sigma ^ 2 / 2) * (Real.pi * (n : ℝ)) ^ 2) * αₙ) *
            Real.cos (Real.pi * (n : ℝ) * x) +
          ((1 - γ) + (γ * sigma ^ 2 / 2) * (Real.pi / r₀) ^ 2) *
            (Q * Real.cos (Real.pi / r₀ * x)) -
          2 * aₙ - 2 * aₙ * Real.cos ((n : ℝ) * Real.pi * x) := by ring
    _ = (1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x) := by
          rw [hmodeₙ, hmode₀, hcos_arg]
          ring

/-- Pointwise fourth-order energy potential identity on the outer region $1/n < |x| < r$. -/
theorem fourthOrderPotential_singleClumpAnsatz_outer {n : ℕ} (_hn : 0 < n) {γ sigma r x : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma) (hx : (n : ℝ)⁻¹ < |x| ∧ |x| < r) (aₙ α₀ Q : ℝ) :
    let r₀ := homogScaleRadius γ sigma
    let αₙ := singleClumpFourthOrderModeCoeff n aₙ γ sigma
    let u := singleClumpAnsatz n α₀ αₙ Q r₀ r
    (1 - γ) * u x - 2 * singleClumpLandscape n aₙ x -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x = (1 - γ) * α₀ := by
  intro r₀ αₙ u
  let uOut : ℝ → ℝ := fun y ↦ α₀ + Q * Real.cos ((Real.pi / r₀) * y)
  have hev : u =ᶠ[nhds x] uOut := by
    have hopen : IsOpen {y : ℝ | (n : ℝ)⁻¹ < |y| ∧ |y| < r} :=
      (isOpen_lt continuous_const continuous_abs).inter
        (isOpen_lt continuous_abs continuous_const)
    filter_upwards [hopen.mem_nhds hx] with y hy
    dsimp [u, uOut]
    rw [singleClumpAnsatz_of_gt_inv_n hy.1 hy.2.le]
    have harg : y * Real.pi / r₀ = (Real.pi / r₀) * y := by ring
    rw [harg]
  have hd2 : iteratedDeriv 2 u x = iteratedDeriv 2 uOut x := hev.iteratedDeriv_eq 2
  have hux : u x = uOut x := hev.eq_of_nhds
  rw [hux, singleClumpLandscape_of_ge hx.1.le, hd2]
  dsimp [uOut]
  rw [iteratedDeriv_two_outer_mode]
  have hr₀_pos : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  have hr₀_sq : r₀ ^ 2 = Real.pi ^ 2 * (γ * sigma ^ 2 / (2 * (γ - 1))) :=
    homogScaleRadius_sq hγ hsigma
  have hγsub : 0 < γ - 1 := by linarith
  have hmode₀ : (γ * sigma ^ 2 / 2) * (Real.pi / r₀) ^ 2 = γ - 1 := by
    rw [div_pow, hr₀_sq]
    field_simp [hsigma.ne', hγsub.ne', Real.pi_ne_zero]
  calc (1 - γ) * (α₀ + Q * Real.cos (Real.pi / r₀ * x)) - 2 * 0 -
        (γ * sigma ^ 2 / 2) * (-(Real.pi / r₀) ^ 2 * (Q * Real.cos (Real.pi / r₀ * x)))
      = (1 - γ) * α₀ +
          ((1 - γ) + (γ * sigma ^ 2 / 2) * (Real.pi / r₀) ^ 2) *
            (Q * Real.cos (Real.pi / r₀ * x)) := by ring
    _ = (1 - γ) * α₀ := by
          rw [hmode₀]
          ring

private lemma integral_singleClumpAnsatz_mul_potential {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : 0 < r) (aₙ γ α₀ αₙ Q r₀ : ℝ) (V : ℝ → ℝ)
    (hV_in : ∀ x, |x| < (n : ℝ)⁻¹ → |x| < r →
      V x = (1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x))
    (hV_out : ∀ x, (n : ℝ)⁻¹ < |x| → |x| < r → V x = (1 - γ) * α₀) :
    (∫ x in (-r)..r, singleClumpAnsatz n α₀ αₙ Q r₀ r x * V x) =
      singleClumpReducedEnergy n aₙ γ α₀ αₙ Q r₀ r := by
  set b : ℝ := (n : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr hn)
  set u := singleClumpAnsatz n α₀ αₙ Q r₀ r
  rw [singleClumpReducedEnergy_def]
  dsimp only
  by_cases hrb : r < b
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hrb).elim)]
    refine intervalIntegral_congr_Ioo (by linarith) fun x hx ↦ ?_
    have hxabs : |x| < r := abs_lt.mpr hx
    rw [hV_in x (lt_trans hxabs hrb) hxabs]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hrb h).elim)]
    have hbr : b ≤ r := not_lt.mp hrb
    let f : ℝ → ℝ := fun x ↦ u x * V x
    let gIn : ℝ → ℝ := fun x ↦
      u x * ((1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x))
    let gOut : ℝ → ℝ := fun x ↦ u x * ((1 - γ) * α₀)
    have h_left_eq : ∀ x ∈ Ioo (-r) (-b), f x = gOut x := by
      intro x hx
      have hxb' : b < |x| := by
        rw [abs_of_neg (by linarith [hx.2] : x < 0)]
        linarith [hx.2]
      have hxr' : |x| < r := by
        rw [abs_of_neg (by linarith [hx.2] : x < 0)]
        linarith [hx.1]
      dsimp [f, gOut]
      rw [hV_out x hxb' hxr']
    have h_mid_eq : ∀ x ∈ Ioo (-b) b, f x = gIn x := by
      intro x hx
      have hxb' : |x| < b := abs_lt.mpr hx
      dsimp [f, gIn]
      rw [hV_in x hxb' (lt_of_lt_of_le hxb' hbr)]
    have h_right_eq : ∀ x ∈ Ioo b r, f x = gOut x := by
      intro x hx
      have hxb' : b < |x| := lt_of_lt_of_le hx.1 (le_abs_self x)
      have hxr' : |x| < r := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      dsimp [f, gOut]
      rw [hV_out x hxb' hxr']
    have hgOut_even : (∫ x in (-r)..(-b), gOut x) = ∫ x in b..r, gOut x := by
      have hneg : (∫ x in b..r, gOut (-x)) = ∫ x in (-r)..(-b), gOut x :=
        intervalIntegral.integral_comp_neg gOut
      have hfun : (fun x ↦ gOut (-x)) = gOut := by
        ext x
        simp [gOut, u, singleClumpAnsatz_even]
      rw [hfun] at hneg
      exact hneg.symm
    have hgOut_int : IntervalIntegrable gOut volume b r := by
      have hcont : IntervalIntegrable
          (fun x ↦ (α₀ + Q * Real.cos (x * Real.pi / r₀)) * ((1 - γ) * α₀)) volume b r :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      refine intervalIntegrable_congr_Ioo hbr hcont fun x hx ↦ ?_
      have hxb' : b < |x| := lt_of_lt_of_le hx.1 (le_abs_self x)
      have hxr' : |x| ≤ r := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
      dsimp [gOut, u]
      rw [singleClumpAnsatz_of_gt_inv_n hxb' hxr']
    have hgIn_int : IntervalIntegrable gIn volume (-b) b := by
      have hcont : IntervalIntegrable (fun x ↦
          (α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) + Q * Real.cos (x * Real.pi / r₀)) *
            ((1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x)))
          volume (-b) b :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      refine intervalIntegrable_congr_Ioo (by linarith) hcont fun x hx ↦ ?_
      have hxb' : |x| ≤ b := (abs_lt.mpr hx).le
      dsimp [gIn, u]
      rw [singleClumpAnsatz_of_le_inv_n hxb' (le_trans hxb' hbr)]
    have hgOut_left_int : IntervalIntegrable gOut volume (-r) (-b) := by
      have hcont : IntervalIntegrable
          (fun x ↦ (α₀ + Q * Real.cos (x * Real.pi / r₀)) * ((1 - γ) * α₀)) volume (-r) (-b) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      refine intervalIntegrable_congr_Ioo (by linarith) hcont fun x hx ↦ ?_
      have hxb' : b < |x| := by
        rw [abs_of_neg (by linarith [hx.2] : x < 0)]
        linarith [hx.2]
      have hxr' : |x| ≤ r := by
        rw [abs_of_neg (by linarith [hx.2] : x < 0)]
        linarith [hx.1]
      dsimp [gOut, u]
      rw [singleClumpAnsatz_of_gt_inv_n hxb' hxr']
    have hf_left_int : IntervalIntegrable f volume (-r) (-b) :=
      intervalIntegrable_congr_Ioo (by linarith) hgOut_left_int h_left_eq
    have hf_mid_int : IntervalIntegrable f volume (-b) b :=
      intervalIntegrable_congr_Ioo (by linarith) hgIn_int h_mid_eq
    have hf_right_int : IntervalIntegrable f volume b r :=
      intervalIntegrable_congr_Ioo hbr hgOut_int h_right_eq
    have hsplit : (∫ x in (-r)..r, f x) =
        (∫ x in (-r)..(-b), f x) + (∫ x in (-b)..b, f x) + (∫ x in b..r, f x) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_left_int.trans hf_mid_int) hf_right_int,
        ← intervalIntegral.integral_add_adjacent_intervals hf_left_int hf_mid_int]
    change (∫ x in (-r)..r, f x) = (∫ x in (-b)..b, gIn x) + 2 * ∫ x in b..r, gOut x
    rw [hsplit, intervalIntegral_congr_Ioo (by linarith) h_left_eq,
      intervalIntegral_congr_Ioo (by linarith) h_mid_eq,
      intervalIntegral_congr_Ioo hbr h_right_eq, hgOut_even]
    ring

/-- Fourth-order reduced energy equivalence (`eq:1hump_energy`): over $(-r, r)$, the fourth-order
energy functional $E_2[u_\ast]$ reduces to `singleClumpReducedEnergy`. -/
theorem fourthOrderEnergy_singleClumpAnsatz_eq {n : ℕ} (hn : 0 < n) {γ sigma r : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma) (hr : 0 < r)
    (hres : 2 * (1 - γ) + γ * sigma ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0)
    (aₙ α₀ Q : ℝ) :
    let r₀ := homogScaleRadius γ sigma
    let αₙ := singleClumpFourthOrderModeCoeff n aₙ γ sigma
    let u := singleClumpAnsatz n α₀ αₙ Q r₀ r
    (∫ x in (-r)..r, u x * ((1 - γ) * u x - 2 * singleClumpLandscape n aₙ x -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x)) =
      singleClumpReducedEnergy n aₙ γ α₀ αₙ Q r₀ r := by
  intro r₀ αₙ u
  exact integral_singleClumpAnsatz_mul_potential hn hr aₙ γ α₀ αₙ Q r₀ _
    (fun x hxb hxr ↦ fourthOrderPotential_singleClumpAnsatz_inner hn hγ hsigma hres
      ⟨hxb, hxr⟩ aₙ α₀ Q)
    (fun x hxb hxr ↦ fourthOrderPotential_singleClumpAnsatz_outer hn hγ hsigma
      ⟨hxb, hxr⟩ aₙ α₀ Q)

private lemma integrable_laplaceKernel_mul_shift {m : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Integrable (fun z ↦ laplaceKernel m z * f z) := by
  have hK : Integrable (laplaceKernel m) := integrable_laplaceKernel m
  refine (hK.norm.const_mul (max C 0)).mono' ?_ ?_
  · exact hK.aestronglyMeasurable.mul hf_meas
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left (le_trans (hC z) (le_max_left C 0)) (abs_nonneg _)

private lemma laplaceConv_const {m : ℝ} (hm : 0 < m) (c x : ℝ) :
    nonlocalConv (laplaceKernel m) (fun _ ↦ c) x = c := by
  rw [nonlocalConv_eq_integral_add (laplaceKernel_neg m)]
  simp_rw [mul_comm _ c]
  rw [integral_const_mul, integral_laplaceKernel hm, mul_one]

private lemma laplaceConv_linear_combo {m : ℝ} (hm : 0 < m) (c₀ c₁ c₂ ω₁ ω₂ x : ℝ) :
    nonlocalConv (laplaceKernel m)
      (fun y ↦ c₀ + c₁ * Real.cos (ω₁ * y) + c₂ * Real.cos (ω₂ * y)) x =
      c₀ + c₁ * nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (ω₁ * y)) x +
        c₂ * nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (ω₂ * y)) x := by
  have h0 : Integrable (fun z ↦ laplaceKernel m z * c₀) :=
    integrable_laplaceKernel_mul_shift aestronglyMeasurable_const (fun _ ↦ le_rfl)
  have h1 : Integrable (fun z ↦ laplaceKernel m z * (c₁ * Real.cos (ω₁ * (x + z)))) :=
    integrable_laplaceKernel_mul_shift
      (by fun_prop : Continuous fun z ↦ c₁ * Real.cos (ω₁ * (x + z))).aestronglyMeasurable
      (fun z ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have h2 : Integrable (fun z ↦ laplaceKernel m z * (c₂ * Real.cos (ω₂ * (x + z)))) :=
    integrable_laplaceKernel_mul_shift
      (by fun_prop : Continuous fun z ↦ c₂ * Real.cos (ω₂ * (x + z))).aestronglyMeasurable
      (fun z ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  rw [nonlocalConv_eq_integral_add (laplaceKernel_neg m)]
  have hsplit : (fun z ↦ laplaceKernel m z *
      (c₀ + c₁ * Real.cos (ω₁ * (x + z)) + c₂ * Real.cos (ω₂ * (x + z)))) =
      fun z ↦ (laplaceKernel m z * c₀ +
        laplaceKernel m z * (c₁ * Real.cos (ω₁ * (x + z)))) +
        laplaceKernel m z * (c₂ * Real.cos (ω₂ * (x + z))) := by
    ext z
    ring
  rw [hsplit, integral_add _ h2, integral_add h0 h1]
  swap
  · exact h0.add h1
  have hc0 : (∫ z, laplaceKernel m z * c₀) = c₀ := by
    simp_rw [mul_comm _ c₀]
    rw [integral_const_mul, integral_laplaceKernel hm, mul_one]
  have hc1 : (∫ z, laplaceKernel m z * (c₁ * Real.cos (ω₁ * (x + z)))) =
      c₁ * nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (ω₁ * y)) x := by
    have hmul : (fun z ↦ laplaceKernel m z * (c₁ * Real.cos (ω₁ * (x + z)))) =
        fun z ↦ c₁ * (laplaceKernel m z * Real.cos (ω₁ * (x + z))) := by
      ext z
      ring
    rw [hmul, integral_const_mul, nonlocalConv_eq_integral_add (laplaceKernel_neg m)]
  have hc2 : (∫ z, laplaceKernel m z * (c₂ * Real.cos (ω₂ * (x + z)))) =
      c₂ * nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (ω₂ * y)) x := by
    have hmul : (fun z ↦ laplaceKernel m z * (c₂ * Real.cos (ω₂ * (x + z)))) =
        fun z ↦ c₂ * (laplaceKernel m z * Real.cos (ω₂ * (x + z))) := by
      ext z
      ring
    rw [hmul, integral_const_mul, nonlocalConv_eq_integral_add (laplaceKernel_neg m)]
  rw [hc0, hc1, hc2]

/-- Mode-wise Laplace energy potential $u_\ast(x) - 2 A(x) - \gamma (K_m \ast u_{\mathrm{mode}})(x)$
evaluated on the inner and outer trigonometric branches of `singleClumpAnsatz` (Appendix A,
Equations (`eq:kmcos1`)–(`eq:kmsin2`)). -/
noncomputable def singleClumpLaplaceModePotential (n : ℕ) (aₙ m γ α₀ αₙ Q r₁ r x : ℝ) : ℝ :=
  let u := singleClumpAnsatz n α₀ αₙ Q r₁ r
  let uIn := fun y ↦ α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * y)) +
    Q * Real.cos (y * Real.pi / r₁)
  let uOut := fun y ↦ α₀ + Q * Real.cos (y * Real.pi / r₁)
  if |x| ≤ (n : ℝ)⁻¹ ∧ |x| ≤ r then
    u x - 2 * singleClumpLandscape n aₙ x - γ * nonlocalConv (laplaceKernel m) uIn x
  else if (n : ℝ)⁻¹ < |x| ∧ |x| ≤ r then
    u x - 2 * singleClumpLandscape n aₙ x - γ * nonlocalConv (laplaceKernel m) uOut x
  else 0

theorem singleClumpLaplaceModePotential_def (n : ℕ) (aₙ m γ α₀ αₙ Q r₁ r x : ℝ) :
    singleClumpLaplaceModePotential n aₙ m γ α₀ αₙ Q r₁ r x =
      let u := singleClumpAnsatz n α₀ αₙ Q r₁ r
      let uIn := fun y ↦ α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * y)) +
        Q * Real.cos (y * Real.pi / r₁)
      let uOut := fun y ↦ α₀ + Q * Real.cos (y * Real.pi / r₁)
      if |x| ≤ (n : ℝ)⁻¹ ∧ |x| ≤ r then
        u x - 2 * singleClumpLandscape n aₙ x - γ * nonlocalConv (laplaceKernel m) uIn x
      else if (n : ℝ)⁻¹ < |x| ∧ |x| ≤ r then
        u x - 2 * singleClumpLandscape n aₙ x - γ * nonlocalConv (laplaceKernel m) uOut x
      else 0 := by
  unfold singleClumpLaplaceModePotential
  rfl

/-- Pointwise Laplace energy potential identity on the inner region $|x| < \min(1/n, r)$
(Appendix A, Equations (`eq:kmcos1`) and (`eq:kmcos2`)). -/
theorem laplacePotential_singleClumpMode_inner {n : ℕ} (_hn : 0 < n) {m γ r x : ℝ}
    (hm : 0 < m) (hγ : 1 < γ)
    (hres : (n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) ≠ 0)
    (hx : |x| < (n : ℝ)⁻¹ ∧ |x| < r) (aₙ α₀ Q : ℝ) :
    let r₁ := laplaceScaleRadius m γ
    let αₙ := singleClumpLaplaceModeCoeff n aₙ m γ
    singleClumpLaplaceModePotential n aₙ m γ α₀ αₙ Q r₁ r x =
      (1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x) := by
  intro r₁ αₙ
  rw [singleClumpLaplaceModePotential_def]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx.1.le, hx.2.le⟩).elim),
    singleClumpAnsatz_of_le_inv_n hx.1.le hx.2.le, singleClumpLandscape_of_lt hx.1]
  have hfn : (fun y ↦ α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * y)) +
      Q * Real.cos (y * Real.pi / r₁)) =
      fun y ↦ (α₀ + αₙ) + αₙ * Real.cos (((n : ℝ) * Real.pi) * y) +
        Q * Real.cos ((Real.pi / r₁) * y) := by
    ext y
    have ha1 : Real.pi * (n : ℝ) * y = ((n : ℝ) * Real.pi) * y := by ring
    have ha2 : y * Real.pi / r₁ = (Real.pi / r₁) * y := by ring
    rw [ha1, ha2]
    ring
  rw [hfn, laplaceConv_linear_combo hm]
  have hcos1 : nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (((n : ℝ) * Real.pi) * y)) x =
      (m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2)) * Real.cos ((n : ℝ) * Real.pi * x) := by
    simpa [mul_assoc] using laplaceConv_cos_pi_mul hm n x
  have hcos2 : nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos ((Real.pi / r₁) * y)) x =
      γ⁻¹ * Real.cos (x * Real.pi / r₁) := by
    have hfun2 : (fun y ↦ Real.cos ((Real.pi / r₁) * y)) =
        fun y ↦ Real.cos (y * Real.pi / r₁) := by
      ext y
      ring_nf
    rw [hfun2]
    simpa [r₁, laplaceScaleRadius_def] using laplaceConv_cos_div_r1 hm hγ x
  rw [hcos1, hcos2]
  have hγ0 : γ ≠ 0 := by linarith
  have hm2 : 0 < m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2 := by positivity
  have h1 : 1 - γ * (m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2)) =
      ((n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ)) / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    field_simp [hm2.ne']
    ring
  have hmodeₙ : (1 - γ * (m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2))) * αₙ = aₙ := by
    dsimp [αₙ]
    rw [h1, singleClumpLaplaceModeCoeff_def, div_mul_div_comm]
    field_simp [hm2.ne', hres]
    ring
  have hcos_arg : Real.pi * (n : ℝ) * x = (n : ℝ) * Real.pi * x := by ring
  calc α₀ + αₙ * (1 + Real.cos (Real.pi * (n : ℝ) * x)) + Q * Real.cos (x * Real.pi / r₁) -
        2 * (aₙ * (1 + Real.cos ((n : ℝ) * Real.pi * x))) -
        γ * (α₀ + αₙ +
          αₙ * ((m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2)) *
            Real.cos ((n : ℝ) * Real.pi * x)) +
          Q * (γ⁻¹ * Real.cos (x * Real.pi / r₁)))
      = (1 - γ) * (α₀ + αₙ) +
          ((1 - γ * (m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2))) * αₙ) *
            Real.cos ((n : ℝ) * Real.pi * x) +
          (1 - γ * γ⁻¹) * (Q * Real.cos (x * Real.pi / r₁)) -
          2 * aₙ - 2 * aₙ * Real.cos ((n : ℝ) * Real.pi * x) := by
        rw [hcos_arg]
        ring
    _ = (1 - γ) * (α₀ + αₙ) - 2 * aₙ - aₙ * Real.cos ((n : ℝ) * Real.pi * x) := by
        rw [hmodeₙ, mul_inv_cancel₀ hγ0]
        ring

/-- Pointwise Laplace energy potential identity on the outer region $1/n < |x| < r$
(Appendix A, Equation (`eq:kmcos2`)). -/
theorem laplacePotential_singleClumpMode_outer {n : ℕ} (_hn : 0 < n) {m γ r x : ℝ}
    (hm : 0 < m) (hγ : 1 < γ) (hx : (n : ℝ)⁻¹ < |x| ∧ |x| < r) (aₙ α₀ Q : ℝ) :
    let r₁ := laplaceScaleRadius m γ
    let αₙ := singleClumpLaplaceModeCoeff n aₙ m γ
    singleClumpLaplaceModePotential n aₙ m γ α₀ αₙ Q r₁ r x = (1 - γ) * α₀ := by
  intro r₁ αₙ
  rw [singleClumpLaplaceModePotential_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hx.1 h.1).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx.1, hx.2.le⟩).elim),
    singleClumpAnsatz_of_gt_inv_n hx.1 hx.2.le, singleClumpLandscape_of_ge hx.1.le]
  have hfn : (fun y ↦ α₀ + Q * Real.cos (y * Real.pi / r₁)) =
      fun y ↦ α₀ + 0 * Real.cos (0 * y) + Q * Real.cos ((Real.pi / r₁) * y) := by
    ext y
    have ha : y * Real.pi / r₁ = (Real.pi / r₁) * y := by ring
    rw [ha]
    ring
  rw [hfn, laplaceConv_linear_combo hm]
  have hcos2 : nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos ((Real.pi / r₁) * y)) x =
      γ⁻¹ * Real.cos (x * Real.pi / r₁) := by
    have hfun2 : (fun y ↦ Real.cos ((Real.pi / r₁) * y)) =
        fun y ↦ Real.cos (y * Real.pi / r₁) := by
      ext y
      ring_nf
    rw [hfun2]
    simpa [r₁, laplaceScaleRadius_def] using laplaceConv_cos_div_r1 hm hγ x
  rw [hcos2]
  have hγ0 : γ ≠ 0 := by linarith
  calc α₀ + Q * Real.cos (x * Real.pi / r₁) - 2 * 0 -
        γ * (α₀ + 0 * nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (0 * y)) x +
          Q * (γ⁻¹ * Real.cos (x * Real.pi / r₁)))
      = (1 - γ) * α₀ + (1 - γ * γ⁻¹) * (Q * Real.cos (x * Real.pi / r₁)) := by ring
    _ = (1 - γ) * α₀ := by
        rw [mul_inv_cancel₀ hγ0]
        ring

/-- Appendix A unified reduced energy identity (line 612): evaluating the Laplace-kernel energy
functional on `singleClumpAnsatz` with $r_1 = \mathrm{laplaceScaleRadius}$ yields the exact same
`singleClumpReducedEnergy` formula as Equation (`eq:1hump_energy`). -/
theorem laplaceEnergy_singleClumpAnsatz_eq {n : ℕ} (hn : 0 < n) {m γ r : ℝ}
    (hm : 0 < m) (hγ : 1 < γ) (hr : 0 < r)
    (hres : (n : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) ≠ 0)
    (aₙ α₀ Q : ℝ) :
    let r₁ := laplaceScaleRadius m γ
    let αₙ := singleClumpLaplaceModeCoeff n aₙ m γ
    let u := singleClumpAnsatz n α₀ αₙ Q r₁ r
    (∫ x in (-r)..r, u x * singleClumpLaplaceModePotential n aₙ m γ α₀ αₙ Q r₁ r x) =
      singleClumpReducedEnergy n aₙ γ α₀ αₙ Q r₁ r := by
  intro r₁ αₙ u
  exact integral_singleClumpAnsatz_mul_potential hn hr aₙ γ α₀ αₙ Q r₁ _
    (fun x hxb hxr ↦ laplacePotential_singleClumpMode_inner hn hm hγ hres ⟨hxb, hxr⟩ aₙ α₀ Q)
    (fun x hxb hxr ↦ laplacePotential_singleClumpMode_outer hn hm hγ ⟨hxb, hxr⟩ aₙ α₀ Q)

end

end Papers.arxiv_2409_10147
