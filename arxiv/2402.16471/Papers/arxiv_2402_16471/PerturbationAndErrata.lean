module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16471.PhaseModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Harmonic Perturbation Analysis, Concrete Witness, and Linearization Errata

Formalizes the three-harmonic normalized parameterization, exact $r = 0$ symmetry identity,
repaired first-order perturbation formulas around $\alpha = \pi / 2$ with quadratic remainder
bounds, the concrete Figure 1(d) witness ($r = 0.12$, $s = -0.12$, $\gamma_2 = 0.2$,
$\gamma_3 = 0.5$), and disproofs of the literal formulas in Eqs. (7)--(10) and the $r = 0$
formula (`arXiv:2402.16471`, Section 2).

## Source correspondence & errata

- `GoingStrong_FINAL.tex:361-368` (`threeHarmonicAmps`, `threeHarmonicShifts`,
  `critD*ThreeHarmonic*`): normalized three-harmonic family around $\beta = \pi / 2 - \alpha$.
- `GoingStrong_FINAL.tex:373-399` (`litApprox*`, `corrApprox*`, `*_remainder`, `erratum_eq*`,
  `critD*three_r_zero`, `critD3Zero_eq_of_r_zero_root`): Eqs. (7) and (9) omit $m = 2, 3$
  factors on $r, s$, leaving an $O(r)$ residual; Eqs. (8) and (10) write $9r$ instead of $8r$
  (derivative $6$ vs. literal $8$); the $r = 0$ formula inherits the literal $\tilde\beta$.
- `GoingStrong_FINAL.tex:344-359,405-413` (`fig1dAmps`, `fig1dShifts`,
  `fig1d_distinct_criticality`, `erratum_fig1d_lit_sign_disproof`): concrete witness showing
  `critD3Zero < 0` and `critD3Pi > 0` while literal Eqs. (5b)/(6b) reverse both signs.
-/

public section

namespace Papers.arxiv_2402_16471

/-! ### Three-harmonic normalized parameterization -/

section ThreeHarmonic

/-- Normalized three-harmonic amplitudes (`GoingStrong_FINAL.tex:362`): $a_1 = 1$, $a_2 = r$,
$a_3 = s$, and $a_m = 0$ for $m > 3$. -/
def threeHarmonicAmps (r s : ℝ) : ℕ → ℝ :=
  fun m ↦ if m = 1 then 1 else if m = 2 then r else if m = 3 then s else 0

/-- Definitional unfolding of `threeHarmonicAmps`. -/
theorem threeHarmonicAmps_def (r s : ℝ) :
    threeHarmonicAmps r s =
      fun m ↦ if m = 1 then 1 else if m = 2 then r else if m = 3 then s else 0 := by rfl

/-- Pointwise evaluation of `threeHarmonicAmps`. -/
@[simp] theorem threeHarmonicAmps_apply (r s : ℝ) (m : ℕ) :
    threeHarmonicAmps r s m =
      if m = 1 then 1 else if m = 2 then r else if m = 3 then s else 0 := by rfl

/-- Normalized three-harmonic phase shifts: $\gamma_2 = g_2$, $\gamma_3 = g_3$, and $0$
elsewhere (in particular $\gamma_1 = 0$). -/
def threeHarmonicShifts (g2 g3 : ℝ) : ℕ → ℝ :=
  fun m ↦ if m = 2 then g2 else if m = 3 then g3 else 0

/-- Definitional unfolding of `threeHarmonicShifts`. -/
theorem threeHarmonicShifts_def (g2 g3 : ℝ) :
    threeHarmonicShifts g2 g3 =
      fun m ↦ if m = 2 then g2 else if m = 3 then g3 else 0 := by rfl

/-- Pointwise evaluation of `threeHarmonicShifts`. -/
@[simp] theorem threeHarmonicShifts_apply (g2 g3 : ℝ) (m : ℕ) :
    threeHarmonicShifts g2 g3 m = if m = 2 then g2 else if m = 3 then g3 else 0 := by rfl

private lemma sum_Icc_three (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 3, f m = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma cos_two_pi_div_two_sub (β g2 : ℝ) :
    Real.cos (2 * (Real.pi / 2 - β) + g2) = -Real.cos (g2 - 2 * β) := by
  rw [show 2 * (Real.pi / 2 - β) + g2 = (g2 - 2 * β) + Real.pi by ring, Real.cos_add_pi]

private lemma cos_three_pi_div_two_sub (β g3 : ℝ) :
    Real.cos (3 * (Real.pi / 2 - β) + g3) = Real.sin (g3 - 3 * β) := by
  rw [show 3 * (Real.pi / 2 - β) + g3 = ((g3 - 3 * β) + Real.pi / 2) + Real.pi by ring,
    Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]

private lemma sin_two_pi_div_two_sub (β g2 : ℝ) :
    Real.sin (2 * (Real.pi / 2 - β) + g2) = -Real.sin (g2 - 2 * β) := by
  rw [show 2 * (Real.pi / 2 - β) + g2 = (g2 - 2 * β) + Real.pi by ring, Real.sin_add_pi]

private lemma sin_three_pi_div_two_sub (β g3 : ℝ) :
    Real.sin (3 * (Real.pi / 2 - β) + g3) = -Real.cos (g3 - 3 * β) := by
  rw [show 3 * (Real.pi / 2 - β) + g3 = ((g3 - 3 * β) + Real.pi / 2) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_add_pi_div_two]

/-- Closed form of `critD1Zero` for the three-harmonic family as a function of $\alpha$. -/
theorem critD1Zero_threeHarmonic (r s g2 g3 α : ℝ) :
    critD1Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) α =
      -Real.cos α - 2 * r * Real.cos (2 * α + g2) - 3 * s * Real.cos (3 * α + g3) := by
  rw [critD1Zero_apply, sum_Icc_three]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply]
  norm_num; ring

/-- Closed form of `critD1Zero` in terms of $\beta = \pi / 2 - \alpha$. -/
theorem critD1Zero_threeHarmonic_sub (r s g2 g3 β : ℝ) :
    critD1Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) (Real.pi / 2 - β) =
      -Real.sin β + 2 * r * Real.cos (g2 - 2 * β) - 3 * s * Real.sin (g3 - 3 * β) := by
  rw [critD1Zero_threeHarmonic, Real.cos_pi_div_two_sub, cos_two_pi_div_two_sub,
    cos_three_pi_div_two_sub]
  ring

/-- Closed form of `critD3Zero` for the three-harmonic family as a function of $\alpha$. -/
theorem critD3Zero_threeHarmonic (r s g2 g3 α : ℝ) :
    critD3Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) α =
      (1 / 6 : ℝ) *
        (Real.cos α + 8 * r * Real.cos (2 * α + g2) + 27 * s * Real.cos (3 * α + g3)) := by
  rw [critD3Zero_apply, sum_Icc_three]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply]
  norm_num

/-- Closed form of `critD3Zero` in terms of $\beta = \pi / 2 - \alpha$. -/
theorem critD3Zero_threeHarmonic_sub (r s g2 g3 β : ℝ) :
    critD3Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) (Real.pi / 2 - β) =
      (1 / 6 : ℝ) *
        (Real.sin β - 8 * r * Real.cos (g2 - 2 * β) + 27 * s * Real.sin (g3 - 3 * β)) := by
  rw [critD3Zero_threeHarmonic, Real.cos_pi_div_two_sub, cos_two_pi_div_two_sub,
    cos_three_pi_div_two_sub]
  ring

/-- Closed form of `critD1Pi` for the three-harmonic family as a function of $\alpha$. -/
theorem critD1Pi_threeHarmonic (r s g2 g3 α : ℝ) :
    critD1Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) α =
      Real.cos α - 2 * r * Real.cos (2 * α + g2) + 3 * s * Real.cos (3 * α + g3) := by
  rw [critD1Pi_apply, sum_Icc_three]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply]
  norm_num; ring

/-- Closed form of `critD1Pi` in terms of $\beta = \pi / 2 - \alpha$. -/
theorem critD1Pi_threeHarmonic_sub (r s g2 g3 β : ℝ) :
    critD1Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) (Real.pi / 2 - β) =
      Real.sin β + 2 * r * Real.cos (g2 - 2 * β) + 3 * s * Real.sin (g3 - 3 * β) := by
  rw [critD1Pi_threeHarmonic, Real.cos_pi_div_two_sub, cos_two_pi_div_two_sub,
    cos_three_pi_div_two_sub]
  ring

/-- Closed form of `critD3Pi` for the three-harmonic family as a function of $\alpha$. -/
theorem critD3Pi_threeHarmonic (r s g2 g3 α : ℝ) :
    critD3Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) α =
      (1 / 6 : ℝ) *
        (-Real.cos α + 8 * r * Real.cos (2 * α + g2) - 27 * s * Real.cos (3 * α + g3)) := by
  rw [critD3Pi_apply, sum_Icc_three]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply]
  norm_num; ring

/-- Closed form of `critD3Pi` in terms of $\beta = \pi / 2 - \alpha$. -/
theorem critD3Pi_threeHarmonic_sub (r s g2 g3 β : ℝ) :
    critD3Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) (Real.pi / 2 - β) =
      -(1 / 6 : ℝ) *
        (Real.sin β + 8 * r * Real.cos (g2 - 2 * β) + 27 * s * Real.sin (g3 - 3 * β)) := by
  rw [critD3Pi_threeHarmonic, Real.cos_pi_div_two_sub, cos_two_pi_div_two_sub,
    cos_three_pi_div_two_sub]
  ring

end ThreeHarmonic

/-! ### Literal Eqs. (7)--(10) vs. repaired first-order linearizations -/

section Linearization

/-- Literal bifurcation shift $\tilde\beta^{(0)} = (r - s\gamma_3)/(1 - 3s)$ in Eq. (7). -/
noncomputable def litApproxBetaZero (r s g3 : ℝ) : ℝ := (r - s * g3) / (1 - 3 * s)

/-- Definitional unfolding of `litApproxBetaZero`. -/
theorem litApproxBetaZero_def :
    litApproxBetaZero = fun r s g3 ↦ (r - s * g3) / (1 - 3 * s) := by rfl

/-- Pointwise evaluation of `litApproxBetaZero`. -/
@[simp] theorem litApproxBetaZero_apply (r s g3 : ℝ) :
    litApproxBetaZero r s g3 = (r - s * g3) / (1 - 3 * s) := by rfl

/-- Literal criticality approximation $\widetilde C^{(0)}$ in Eq. (8). -/
noncomputable def litApproxCritZero (r s g3 : ℝ) : ℝ :=
  9 * r - 27 * s * g3 + (81 * s - 1) * litApproxBetaZero r s g3

/-- Definitional unfolding of `litApproxCritZero`. -/
theorem litApproxCritZero_def :
    litApproxCritZero =
      fun r s g3 ↦ 9 * r - 27 * s * g3 + (81 * s - 1) * litApproxBetaZero r s g3 := by rfl

/-- Pointwise evaluation of `litApproxCritZero`. -/
@[simp] theorem litApproxCritZero_apply (r s g3 : ℝ) :
    litApproxCritZero r s g3 =
      9 * r - 27 * s * g3 + (81 * s - 1) * litApproxBetaZero r s g3 := by rfl

/-- Literal bifurcation shift $\tilde\beta^{(\pi)} = (r + s\gamma_3)/(3s - 1)$ in Eq. (9). -/
noncomputable def litApproxBetaPi (r s g3 : ℝ) : ℝ := (r + s * g3) / (3 * s - 1)

/-- Definitional unfolding of `litApproxBetaPi`. -/
theorem litApproxBetaPi_def :
    litApproxBetaPi = fun r s g3 ↦ (r + s * g3) / (3 * s - 1) := by rfl

/-- Pointwise evaluation of `litApproxBetaPi`. -/
@[simp] theorem litApproxBetaPi_apply (r s g3 : ℝ) :
    litApproxBetaPi r s g3 = (r + s * g3) / (3 * s - 1) := by rfl

/-- Literal criticality approximation $\widetilde C^{(\pi)}$ in Eq. (10). -/
noncomputable def litApproxCritPi (r s g3 : ℝ) : ℝ :=
  9 * r + 27 * s * g3 + (1 - 81 * s) * litApproxBetaPi r s g3

/-- Definitional unfolding of `litApproxCritPi`. -/
theorem litApproxCritPi_def :
    litApproxCritPi =
      fun r s g3 ↦ 9 * r + 27 * s * g3 + (1 - 81 * s) * litApproxBetaPi r s g3 := by rfl

/-- Pointwise evaluation of `litApproxCritPi`. -/
@[simp] theorem litApproxCritPi_apply (r s g3 : ℝ) :
    litApproxCritPi r s g3 =
      9 * r + 27 * s * g3 + (1 - 81 * s) * litApproxBetaPi r s g3 := by rfl

/-- Literal $r = 0$ criticality expression (`GoingStrong_FINAL.tex:397`). -/
noncomputable def litApproxCritZeroR0 (s g3 : ℝ) : ℝ :=
  ((81 * s - 1) / (3 * s - 1) - 27) * g3 * s

/-- Definitional unfolding of `litApproxCritZeroR0`. -/
theorem litApproxCritZeroR0_def :
    litApproxCritZeroR0 = fun s g3 ↦ ((81 * s - 1) / (3 * s - 1) - 27) * g3 * s := by rfl

/-- Pointwise evaluation of `litApproxCritZeroR0`. -/
@[simp] theorem litApproxCritZeroR0_apply (s g3 : ℝ) :
    litApproxCritZeroR0 s g3 = ((81 * s - 1) / (3 * s - 1) - 27) * g3 * s := by rfl

/-- Repaired first-order bifurcation shift $(2r - 3s\gamma_3)/(1 - 9s)$ for $\psi = 0$. -/
noncomputable def corrApproxBetaZero (r s g3 : ℝ) : ℝ := (2 * r - 3 * s * g3) / (1 - 9 * s)

/-- Definitional unfolding of `corrApproxBetaZero`. -/
theorem corrApproxBetaZero_def :
    corrApproxBetaZero = fun r s g3 ↦ (2 * r - 3 * s * g3) / (1 - 9 * s) := by rfl

/-- Pointwise evaluation of `corrApproxBetaZero`. -/
@[simp] theorem corrApproxBetaZero_apply (r s g3 : ℝ) :
    corrApproxBetaZero r s g3 = (2 * r - 3 * s * g3) / (1 - 9 * s) := by rfl

/-- Repaired first-order approximation of $6\,D_{3,\mathrm{lit}}(0; \alpha^{(0)})$. -/
noncomputable def corrApproxCritZero (r s g3 : ℝ) : ℝ :=
  8 * r - 27 * s * g3 + (81 * s - 1) * corrApproxBetaZero r s g3

/-- Definitional unfolding of `corrApproxCritZero`. -/
theorem corrApproxCritZero_def :
    corrApproxCritZero =
      fun r s g3 ↦ 8 * r - 27 * s * g3 + (81 * s - 1) * corrApproxBetaZero r s g3 := by rfl

/-- Pointwise evaluation of `corrApproxCritZero`. -/
@[simp] theorem corrApproxCritZero_apply (r s g3 : ℝ) :
    corrApproxCritZero r s g3 =
      8 * r - 27 * s * g3 + (81 * s - 1) * corrApproxBetaZero r s g3 := by rfl

/-- Repaired first-order bifurcation shift $(2r + 3s\gamma_3)/(9s - 1)$ for $\psi = \pi$. -/
noncomputable def corrApproxBetaPi (r s g3 : ℝ) : ℝ := (2 * r + 3 * s * g3) / (9 * s - 1)

/-- Definitional unfolding of `corrApproxBetaPi`. -/
theorem corrApproxBetaPi_def :
    corrApproxBetaPi = fun r s g3 ↦ (2 * r + 3 * s * g3) / (9 * s - 1) := by rfl

/-- Pointwise evaluation of `corrApproxBetaPi`. -/
@[simp] theorem corrApproxBetaPi_apply (r s g3 : ℝ) :
    corrApproxBetaPi r s g3 = (2 * r + 3 * s * g3) / (9 * s - 1) := by rfl

/-- Repaired first-order approximation of $6\,D_{3,\mathrm{lit}}(\pi; \alpha^{(\pi)})$. -/
noncomputable def corrApproxCritPi (r s g3 : ℝ) : ℝ :=
  8 * r + 27 * s * g3 + (1 - 81 * s) * corrApproxBetaPi r s g3

/-- Definitional unfolding of `corrApproxCritPi`. -/
theorem corrApproxCritPi_def :
    corrApproxCritPi =
      fun r s g3 ↦ 8 * r + 27 * s * g3 + (1 - 81 * s) * corrApproxBetaPi r s g3 := by rfl

/-- Pointwise evaluation of `corrApproxCritPi`. -/
@[simp] theorem corrApproxCritPi_apply (r s g3 : ℝ) :
    corrApproxCritPi r s g3 =
      8 * r + 27 * s * g3 + (1 - 81 * s) * corrApproxBetaPi r s g3 := by rfl

/-- Repaired $r = 0$ first-order criticality formula `24 * g3 * s / (9 * s - 1)`. -/
noncomputable def corrApproxCritZeroR0 (s g3 : ℝ) : ℝ := (24 / (9 * s - 1)) * g3 * s

/-- Definitional unfolding of `corrApproxCritZeroR0`. -/
theorem corrApproxCritZeroR0_def :
    corrApproxCritZeroR0 = fun s g3 ↦ (24 / (9 * s - 1)) * g3 * s := by rfl

/-- Pointwise evaluation of `corrApproxCritZeroR0`. -/
@[simp] theorem corrApproxCritZeroR0_apply (s g3 : ℝ) :
    corrApproxCritZeroR0 s g3 = (24 / (9 * s - 1)) * g3 * s := by rfl

/-- At $r = 0$, `litApproxCritZero 0 s g3` simplifies identically to `litApproxCritZeroR0`. -/
theorem litApproxCritZero_r_zero (s g3 : ℝ) :
    litApproxCritZero 0 s g3 = litApproxCritZeroR0 s g3 := by
  simp only [litApproxCritZero_apply, litApproxBetaZero_apply, litApproxCritZeroR0_apply]
  rw [show 1 - 3 * s = -(3 * s - 1) by ring, show (0 : ℝ) - s * g3 = -(s * g3) by ring,
    neg_div_neg_eq]
  ring

/-- At $r = 0$ and $9s \neq 1$, `corrApproxCritZero 0 s g3` simplifies to `corrApproxCritZeroR0`. -/
theorem corrApproxCritZero_r_zero (s g3 : ℝ) (hs : 9 * s - 1 ≠ 0) :
    corrApproxCritZero 0 s g3 = corrApproxCritZeroR0 s g3 := by
  simp only [corrApproxCritZero_apply, corrApproxBetaZero_apply, corrApproxCritZeroR0_apply]
  rw [show 1 - 9 * s = -(9 * s - 1) by ring,
    show 2 * (0 : ℝ) - 3 * s * g3 = -(3 * s * g3) by ring, neg_div_neg_eq]
  apply mul_right_cancel₀ hs
  rw [add_mul, mul_assoc (81 * s - 1), div_mul_cancel₀ _ hs, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_mul_cancel₀ _ hs]
  ring

/-- At $r = 0$, the repaired $\beta^{(\pi)}$ and $\beta^{(0)}$ shifts coincide identically. -/
theorem corrApproxBetaPi_r_zero (s g3 : ℝ) :
    corrApproxBetaPi 0 s g3 = corrApproxBetaZero 0 s g3 := by
  simp only [corrApproxBetaPi_apply, corrApproxBetaZero_apply]
  rw [show 9 * s - 1 = -(1 - 9 * s) by ring,
    show 2 * (0 : ℝ) + 3 * s * g3 = -(2 * 0 - 3 * s * g3) by ring, neg_div_neg_eq]

/-- At $r = 0$ and $9s \neq 1$, `corrApproxCritPi 0 s g3 = -corrApproxCritZeroR0 s g3`. -/
theorem corrApproxCritPi_r_zero (s g3 : ℝ) (hs : 9 * s - 1 ≠ 0) :
    corrApproxCritPi 0 s g3 = -corrApproxCritZeroR0 s g3 := by
  simp only [corrApproxCritPi_apply, corrApproxBetaPi_apply, corrApproxCritZeroR0_apply]
  apply mul_right_cancel₀ hs
  rw [add_mul, neg_mul, mul_assoc (1 - 81 * s), div_mul_cancel₀ _ hs, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_mul_cancel₀ _ hs]
  ring

private lemma threeHarmonicShifts_zero_zero : threeHarmonicShifts 0 0 = fun _ ↦ (0 : ℝ) := by
  ext m; simp only [threeHarmonicShifts_apply]; split_ifs <;> rfl

/-- Exact evaluation of `litD1Zero` at the literal Eq. (7) point $\alpha = \pi/2 - r$ when
$s = \gamma_2 = \gamma_3 = 0$. -/
theorem litD1Zero_threeHarmonic_litApproxBetaZero (r : ℝ) :
    litD1Zero 3 (threeHarmonicAmps r 0) (fun _ ↦ 0) (Real.pi / 2 - litApproxBetaZero r 0 0) =
      Real.sin r - 2 * r * Real.cos (2 * r) := by
  rw [show litApproxBetaZero r 0 0 = r by simp, ← threeHarmonicShifts_zero_zero,
    litD1Zero_eq_neg, critD1Zero_threeHarmonic_sub]
  simp only [zero_sub, Real.cos_neg, mul_zero, zero_mul, sub_zero]
  ring

private lemma litD1Pi_threeHarmonic_litApproxBetaPi (r : ℝ) :
    litD1Pi 3 (threeHarmonicAmps r 0) (fun _ ↦ 0) (Real.pi / 2 - litApproxBetaPi r 0 0) =
      Real.sin r - 2 * r * Real.cos (2 * r) := by
  rw [show litApproxBetaPi r 0 0 = -r by simp; ring, ← threeHarmonicShifts_zero_zero,
    litD1Pi_eq_neg, critD1Pi_threeHarmonic_sub, show (0 : ℝ) - 2 * -r = 2 * r by ring]
  simp only [Real.sin_neg, mul_zero, zero_mul, add_zero]
  ring

private lemma abs_sin_sub_two_mul_cos_ge {r : ℝ} (hr : |r| ≤ 1 / 3) :
    |r| / 2 ≤ |Real.sin r - 2 * r * Real.cos (2 * r)| := by
  have hcos : 7 / 9 ≤ Real.cos (2 * r) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * r)
    have hsq : r ^ 2 ≤ (1 / 3) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    linarith
  have h2rcos : (14 / 9 : ℝ) * |r| ≤ |2 * r * Real.cos (2 * r)| := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      show |Real.cos (2 * r)| = Real.cos (2 * r) from abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg r]
  have htri : |2 * r * Real.cos (2 * r)| - |Real.sin r| ≤
      |Real.sin r - 2 * r * Real.cos (2 * r)| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub (2 * r * Real.cos (2 * r)) (Real.sin r)
  linarith [Real.abs_sin_le_abs (x := r), abs_nonneg r]

/-- Linear-order mismatch bound for Eqs. (7) and (9): for $|r| \le 1/3$, evaluating
`litD1Zero` or `litD1Pi` at the literal shift leaves a residual bounded below by $|r| / 2$. -/
theorem erratum_eq7_eq9_linear_residual_bound {r : ℝ} (hr : |r| ≤ 1 / 3) :
    |r| / 2 ≤
        |litD1Zero 3 (threeHarmonicAmps r 0) (fun _ ↦ 0)
          (Real.pi / 2 - litApproxBetaZero r 0 0)| ∧
      |r| / 2 ≤
        |litD1Pi 3 (threeHarmonicAmps r 0) (fun _ ↦ 0)
          (Real.pi / 2 - litApproxBetaPi r 0 0)| := by
  rw [litD1Zero_threeHarmonic_litApproxBetaZero, litD1Pi_threeHarmonic_litApproxBetaPi]
  exact ⟨abs_sin_sub_two_mul_cos_ge hr, abs_sin_sub_two_mul_cos_ge hr⟩

/-- Counterexamples refuting the literal linearization formulas in Eqs. (7), (9), and the
$r = 0$ formula (`GoingStrong_FINAL.tex:375,387,397`). -/
theorem erratum_eq7_eq9_linearization_disproof :
    litD1Zero 3 (threeHarmonicAmps (1 / 10) 0) (fun _ ↦ 0)
        (Real.pi / 2 - litApproxBetaZero (1 / 10) 0 0) ≠ 0 ∧
      litD1Pi 3 (threeHarmonicAmps (1 / 10) 0) (fun _ ↦ 0)
        (Real.pi / 2 - litApproxBetaPi (1 / 10) 0 0) ≠ 0 ∧
      litApproxBetaZero 0 (1 / 18) (1 / 10) ≠ corrApproxBetaZero 0 (1 / 18) (1 / 10) ∧
      litApproxBetaPi 0 (1 / 18) (1 / 10) ≠ corrApproxBetaPi 0 (1 / 18) (1 / 10) ∧
      litApproxCritZeroR0 (1 / 18) (1 / 10) ≠ corrApproxCritZeroR0 (1 / 18) (1 / 10) := by
  have hbd := erratum_eq7_eq9_linear_residual_bound (r := 1 / 10) (by norm_num)
  have hpos : (0 : ℝ) < |(1 / 10 : ℝ)| / 2 := by norm_num
  refine ⟨abs_pos.mp (lt_of_lt_of_le hpos hbd.1), abs_pos.mp (lt_of_lt_of_le hpos hbd.2),
    ?_, ?_, ?_⟩
  · simp [litApproxBetaZero_apply, corrApproxBetaZero_apply]; norm_num
  · simp [litApproxBetaPi_apply, corrApproxBetaPi_apply]; norm_num
  · simp [litApproxCritZeroR0_apply, corrApproxCritZeroR0_apply]; norm_num

private lemma abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma abs_sub_sin_le_sq_div_six {x : ℝ} (hx : |x| ≤ 1) :
    |x - Real.sin x| ≤ x ^ 2 / 6 := by
  have h1 := Real.abs_sub_sin_le x
  have h2 : |x| ^ 3 ≤ |x| ^ 2 := by nlinarith [abs_nonneg x, sq_nonneg |x|]
  rw [sq_abs] at h2; linarith

/-- Cubic vs. linear mismatch for Eq. (8) when $s = \gamma_2 = \gamma_3 = 0$: at $\beta = 2r$,
$6\,D_{3,\mathrm{lit}}(0; \pi/2 - 2r)$ matches `corrApproxCritZero r 0 0 = 6r` to $O(r^3)$, whereas
`litApproxCritZero r 0 0 = 8r` differs by at least $|r|$ for $|r| \le 1/10$. -/
theorem erratum_eq8_cubic_vs_linear_mismatch {r : ℝ} (hr : |r| ≤ 1 / 10) :
    |6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaZero r 0 0) -
        corrApproxCritZero r 0 0| ≤ 66 * |r| ^ 3 ∧
      |r| ≤
        |6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
            (Real.pi / 2 - corrApproxBetaZero r 0 0) -
          litApproxCritZero r 0 0| := by
  have hval :
      6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaZero r 0 0) =
        -Real.sin (2 * r) + 8 * r * Real.cos (4 * r) := by
    rw [show corrApproxBetaZero r 0 0 = 2 * r by simp, litD3Zero_eq_neg,
      critD3Zero_threeHarmonic_sub]
    simp only [zero_sub, Real.cos_neg, mul_zero, zero_mul, add_zero]
    ring
  have hcorr : corrApproxCritZero r 0 0 = 6 * r := by simp; ring
  have hlit : litApproxCritZero r 0 0 = 8 * r := by simp; ring
  have hs : |2 * r - Real.sin (2 * r)| ≤ 4 / 3 * |r| ^ 3 := by
    have h1 := Real.abs_sub_sin_le (2 * r)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
    nlinarith [pow_nonneg (abs_nonneg r) 3]
  have hc : |8 * r * (1 - Real.cos (4 * r))| ≤ 64 * |r| ^ 3 := by
    have h1 := abs_one_sub_cos_le (4 * r)
    rw [show (4 * r) ^ 2 / 2 = 8 * |r| ^ 2 by rw [sq_abs]; ring] at h1
    rw [abs_mul, abs_mul, show |(8 : ℝ)| = 8 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * |r| by positivity)]
  have hcubic :
      |6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
            (Real.pi / 2 - corrApproxBetaZero r 0 0) -
          corrApproxCritZero r 0 0| ≤ 66 * |r| ^ 3 := by
    rw [hval, hcorr, show -Real.sin (2 * r) + 8 * r * Real.cos (4 * r) - 6 * r =
      (2 * r - Real.sin (2 * r)) - 8 * r * (1 - Real.cos (4 * r)) by ring]
    linarith [abs_sub (2 * r - Real.sin (2 * r)) (8 * r * (1 - Real.cos (4 * r))),
      pow_nonneg (abs_nonneg r) 3]
  refine ⟨hcubic, ?_⟩
  rw [show 6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
      (Real.pi / 2 - corrApproxBetaZero r 0 0) - litApproxCritZero r 0 0 =
    (6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (Real.pi / 2 - corrApproxBetaZero r 0 0) - corrApproxCritZero r 0 0) - 2 * r by
    rw [hcorr, hlit]; ring]
  have htri := abs_sub_abs_le_abs_sub (2 * r)
    (6 * litD3Zero 3 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (Real.pi / 2 - corrApproxBetaZero r 0 0) - corrApproxCritZero r 0 0)
  rw [abs_sub_comm (2 * r)] at htri
  have h2r : |2 * r| = 2 * |r| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hcube : 66 * |r| ^ 3 ≤ |r| := by
    have hsq : |r| ^ 2 ≤ (1 / 10) ^ 2 := by nlinarith [abs_nonneg r]
    nlinarith [abs_nonneg r]
  linarith

/-- Disproofs of the literal criticality formulas Eqs. (8) and (10) (`GoingStrong_FINAL.tex:381,
391`): the true $r$-derivative at $r = 0$ is $6$, whereas `litApproxCritZero` and `litApproxCritPi`
have slope $8$ and disagree with both `corrApproxCrit*` and `6 * litD3*` at $r = 1/10$. -/
theorem erratum_eq8_eq10_crit_disproof :
    HasDerivAt
        (fun t ↦ 6 * litD3Zero 3 (threeHarmonicAmps t 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaZero t 0 0)) 6 0 ∧
      HasDerivAt
        (fun t ↦ 6 * litD3Pi 3 (threeHarmonicAmps t 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaPi t 0 0)) 6 0 ∧
      litApproxCritZero (1 / 10) 0 0 ≠ corrApproxCritZero (1 / 10) 0 0 ∧
      litApproxCritPi (1 / 10) 0 0 ≠ corrApproxCritPi (1 / 10) 0 0 ∧
      6 * litD3Zero 3 (threeHarmonicAmps (1 / 10) 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaZero (1 / 10) 0 0) ≠
        litApproxCritZero (1 / 10) 0 0 ∧
      6 * litD3Pi 3 (threeHarmonicAmps (1 / 10) 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaPi (1 / 10) 0 0) ≠
        litApproxCritPi (1 / 10) 0 0 := by
  have hfunZ :
      (fun t ↦ 6 * litD3Zero 3 (threeHarmonicAmps t 0) (threeHarmonicShifts 0 0)
        (Real.pi / 2 - corrApproxBetaZero t 0 0)) =
      fun t ↦ -Real.sin (2 * t) + 8 * t * Real.cos (4 * t) := by
    ext t; rw [litD3Zero_eq_neg, critD3Zero_threeHarmonic_sub]
    simp only [show corrApproxBetaZero t 0 0 = 2 * t by simp, zero_sub, Real.cos_neg,
      mul_zero, zero_mul, add_zero]
    ring
  have hfunP :
      (fun t ↦ 6 * litD3Pi 3 (threeHarmonicAmps t 0) (threeHarmonicShifts 0 0)
        (Real.pi / 2 - corrApproxBetaPi t 0 0)) =
      fun t ↦ -Real.sin (2 * t) + 8 * t * Real.cos (4 * t) := by
    ext t
    rw [show corrApproxBetaPi t 0 0 = -2 * t by simp only [corrApproxBetaPi_apply]; ring,
      litD3Pi_eq_neg, critD3Pi_threeHarmonic_sub, show (-2 * t : ℝ) = -(2 * t) by ring,
      show (0 : ℝ) - 2 * -(2 * t) = 4 * t by ring, Real.sin_neg]
    simp only [mul_zero, zero_mul]
    ring
  have hd : HasDerivAt (fun t ↦ -Real.sin (2 * t) + 8 * t * Real.cos (4 * t)) 6 0 := by
    have hd1 := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).sin.neg).congr_deriv
      (show -(Real.cos (2 * 0) * (2 * 1)) = -2 by norm_num)
    have hc4 := (((hasDerivAt_id' (0 : ℝ)).const_mul 4).cos).congr_deriv
      (show -Real.sin (4 * 0) * (4 * 1) = 0 by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 8 * t * Real.cos (4 * t)) 8 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul 8).mul hc4).congr_deriv (by simp)
    exact (hd1.add hd2).congr_deriv (by norm_num)
  have hmm := erratum_eq8_cubic_vs_linear_mismatch (r := 1 / 10) (by norm_num)
  have hneqZ :
      6 * litD3Zero 3 (threeHarmonicAmps (1 / 10) 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaZero (1 / 10) 0 0) ≠
        litApproxCritZero (1 / 10) 0 0 :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < |(1 / 10 : ℝ)|) hmm.2))
  have hneqP :
      6 * litD3Pi 3 (threeHarmonicAmps (1 / 10) 0) (threeHarmonicShifts 0 0)
          (Real.pi / 2 - corrApproxBetaPi (1 / 10) 0 0) ≠
        litApproxCritPi (1 / 10) 0 0 := by
    rw [congrFun (hfunP.trans hfunZ.symm) (1 / 10),
      show litApproxCritPi (1 / 10) 0 0 = litApproxCritZero (1 / 10) 0 0 by simp; ring]
    exact hneqZ
  refine ⟨hfunZ ▸ hd, hfunP ▸ hd, ?_, ?_, hneqZ, hneqP⟩
  · simp [litApproxCritZero_apply, corrApproxCritZero_apply]; norm_num
  · simp [litApproxCritPi_apply, corrApproxCritPi_apply]; norm_num

private lemma abs_corrApproxBeta_bounds {r s g2 g3 : ℝ}
    (hr : |r| ≤ 1 / 20) (hs : |s| ≤ 1 / 20) (hg3 : |g3| ≤ 1 / 20) :
    let M := |r| + |s| + |g2| + |g3|
    |corrApproxBetaZero r s g3| ≤ 4 * M ∧ |corrApproxBetaPi r s g3| ≤ 4 * M ∧
      |corrApproxBetaZero r s g3| ≤ 1 / 4 ∧ |corrApproxBetaPi r s g3| ≤ 1 / 4 := by
  intro M
  have hs_le := abs_le.mp hs
  have hden0 : (11 / 20 : ℝ) ≤ |1 - 9 * s| := by rw [abs_of_pos (by linarith)]; linarith
  have hdenP : (11 / 20 : ℝ) ≤ |9 * s - 1| := by rw [abs_of_neg (by linarith)]; linarith
  have h3sg : |3 * s * g3| ≤ 3 / 20 * |s| := by
    rw [abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]; nlinarith [abs_nonneg s]
  have h2r : |2 * r| = 2 * |r| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hnum0 : |2 * r - 3 * s * g3| ≤ 2 * M := by
    have := abs_sub (2 * r) (3 * s * g3)
    linarith [abs_nonneg r, abs_nonneg s, abs_nonneg g2, abs_nonneg g3]
  have hnumP : |2 * r + 3 * s * g3| ≤ 2 * M := by
    have := abs_add_le (2 * r) (3 * s * g3)
    linarith [abs_nonneg r, abs_nonneg s, abs_nonneg g2, abs_nonneg g3]
  have hb0 : |corrApproxBetaZero r s g3| ≤ 4 * M := by
    rw [corrApproxBetaZero_apply, abs_div]
    exact (div_le_div₀ (by positivity) hnum0 (by norm_num) hden0).trans
      (by linarith [abs_nonneg r, abs_nonneg s, abs_nonneg g2, abs_nonneg g3])
  have hbP : |corrApproxBetaPi r s g3| ≤ 4 * M := by
    rw [corrApproxBetaPi_apply, abs_div]
    exact (div_le_div₀ (by positivity) hnumP (by norm_num) hdenP).trans
      (by linarith [abs_nonneg r, abs_nonneg s, abs_nonneg g2, abs_nonneg g3])
  have h3sg' : |3 * s * g3| ≤ 3 / 400 := by
    rw [abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]; nlinarith [abs_nonneg s, abs_nonneg g3]
  refine ⟨hb0, hbP, ?_, ?_⟩
  · have hnum0' : |2 * r - 3 * s * g3| ≤ 43 / 400 := by
      have := abs_sub (2 * r) (3 * s * g3); linarith
    rw [corrApproxBetaZero_apply, abs_div]
    exact (div_le_div₀ (by norm_num) hnum0' (by norm_num) hden0).trans (by norm_num)
  · have hnumP' : |2 * r + 3 * s * g3| ≤ 43 / 400 := by
      have := abs_add_le (2 * r) (3 * s * g3); linarith
    rw [corrApproxBetaPi_apply, abs_div]
    exact (div_le_div₀ (by norm_num) hnumP' (by norm_num) hdenP).trans (by norm_num)

private lemma three_term_remainder_bound {c1 c2 c3 β r s g2 g3 : ℝ}
    (hg3_small : |g3| ≤ 1 / 20) (hc1 : |c1| ≤ 1) (hc2 : |c2| ≤ 2 / 5) (hc3 : |c3| ≤ 27 / 20)
    (hβ : |β| ≤ 4 * (|r| + |s| + |g2| + |g3|)) (hβ_one : |β| ≤ 1 / 4) :
    |c1 * (β - Real.sin β) - c2 * (1 - Real.cos (g2 - 2 * β)) +
        c3 * ((g3 - 3 * β) - Real.sin (g3 - 3 * β))| ≤
      60 * (|r| + |s| + |g2| + |g3|) ^ 2 := by
  set M := |r| + |s| + |g2| + |g3|
  have hg2 : |g2| ≤ M := by linarith [abs_nonneg r, abs_nonneg s, abs_nonneg g3]
  have hg3 : |g3| ≤ M := by linarith [abs_nonneg r, abs_nonneg s, abs_nonneg g2]
  have hx2 : |g2 - 2 * β| ≤ 9 * M := by
    have := abs_sub g2 (2 * β)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at this; linarith
  have hx3 : |g3 - 3 * β| ≤ 13 * M := by
    have := abs_sub g3 (3 * β)
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num] at this; linarith
  have hx3_one : |g3 - 3 * β| ≤ 1 := by
    have := abs_sub g3 (3 * β)
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num] at this; linarith
  have h1 : |c1 * (β - Real.sin β)| ≤ 8 / 3 * M ^ 2 := by
    rw [abs_mul]
    have hsq : β ^ 2 / 6 ≤ 8 / 3 * M ^ 2 := by rw [← sq_abs β]; nlinarith [abs_nonneg β]
    exact (mul_le_mul hc1 ((abs_sub_sin_le_sq_div_six (by linarith : |β| ≤ 1)).trans hsq)
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have h2 : |c2 * (1 - Real.cos (g2 - 2 * β))| ≤ 81 / 5 * M ^ 2 := by
    rw [abs_mul]
    have hsq : (g2 - 2 * β) ^ 2 / 2 ≤ 81 / 2 * M ^ 2 := by
      rw [← sq_abs (g2 - 2 * β)]; nlinarith [abs_nonneg (g2 - 2 * β)]
    exact (mul_le_mul hc2 ((abs_one_sub_cos_le (g2 - 2 * β)).trans hsq)
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have h3 : |c3 * ((g3 - 3 * β) - Real.sin (g3 - 3 * β))| ≤ 1521 / 40 * M ^ 2 := by
    rw [abs_mul]
    have hsq : (g3 - 3 * β) ^ 2 / 6 ≤ 169 / 6 * M ^ 2 := by
      rw [← sq_abs (g3 - 3 * β)]; nlinarith [abs_nonneg (g3 - 3 * β)]
    exact (mul_le_mul hc3 ((abs_sub_sin_le_sq_div_six hx3_one).trans hsq)
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have htri1 := abs_add_le (c1 * (β - Real.sin β) - c2 * (1 - Real.cos (g2 - 2 * β)))
    (c3 * ((g3 - 3 * β) - Real.sin (g3 - 3 * β)))
  have htri2 := abs_sub (c1 * (β - Real.sin β)) (c2 * (1 - Real.cos (g2 - 2 * β)))
  linarith [sq_nonneg M]

/-- Quadratic remainder bound for `critD1Zero` at the repaired shift `corrApproxBetaZero`. -/
theorem critD1Zero_corrApproxBetaZero_remainder {r s g2 g3 : ℝ}
    (hr : |r| ≤ 1 / 20) (hs : |s| ≤ 1 / 20) (hg3 : |g3| ≤ 1 / 20) :
    |critD1Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
        (Real.pi / 2 - corrApproxBetaZero r s g3)| ≤
      60 * (|r| + |s| + |g2| + |g3|) ^ 2 := by
  obtain ⟨hb0, _, hb0_one, _⟩ := abs_corrApproxBeta_bounds (g2 := g2) hr hs hg3
  have hs_ne : 1 - 9 * s ≠ 0 := by linarith [(abs_le.mp hs).2]
  have hβ : (1 - 9 * s) * corrApproxBetaZero r s g3 = 2 * r - 3 * s * g3 := by
    rw [corrApproxBetaZero_apply, mul_div_cancel₀ _ hs_ne]
  rw [show critD1Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
      (Real.pi / 2 - corrApproxBetaZero r s g3) =
    1 * (corrApproxBetaZero r s g3 - Real.sin (corrApproxBetaZero r s g3)) -
      (2 * r) * (1 - Real.cos (g2 - 2 * corrApproxBetaZero r s g3)) +
      (3 * s) * ((g3 - 3 * corrApproxBetaZero r s g3) -
        Real.sin (g3 - 3 * corrApproxBetaZero r s g3)) by
    rw [critD1Zero_threeHarmonic_sub]; linarith]
  refine three_term_remainder_bound hg3 (by norm_num) ?_ ?_ hb0 hb0_one
  · rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
  · rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]; linarith

/-- Quadratic remainder bound for `critD1Pi` at the repaired shift `corrApproxBetaPi`. -/
theorem critD1Pi_corrApproxBetaPi_remainder {r s g2 g3 : ℝ}
    (hr : |r| ≤ 1 / 20) (hs : |s| ≤ 1 / 20) (hg3 : |g3| ≤ 1 / 20) :
    |critD1Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
        (Real.pi / 2 - corrApproxBetaPi r s g3)| ≤
      60 * (|r| + |s| + |g2| + |g3|) ^ 2 := by
  obtain ⟨_, hbP, _, hbP_one⟩ := abs_corrApproxBeta_bounds (g2 := g2) hr hs hg3
  have hs_ne : 9 * s - 1 ≠ 0 := by linarith [(abs_le.mp hs).2]
  have hβ : (9 * s - 1) * corrApproxBetaPi r s g3 = 2 * r + 3 * s * g3 := by
    rw [corrApproxBetaPi_apply, mul_div_cancel₀ _ hs_ne]
  rw [show critD1Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
      (Real.pi / 2 - corrApproxBetaPi r s g3) =
    (-1) * (corrApproxBetaPi r s g3 - Real.sin (corrApproxBetaPi r s g3)) -
      (2 * r) * (1 - Real.cos (g2 - 2 * corrApproxBetaPi r s g3)) +
      (-3 * s) * ((g3 - 3 * corrApproxBetaPi r s g3) -
        Real.sin (g3 - 3 * corrApproxBetaPi r s g3)) by
    rw [critD1Pi_threeHarmonic_sub]; linarith]
  refine three_term_remainder_bound hg3 (by norm_num) ?_ ?_ hbP hbP_one
  · rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
  · rw [abs_mul, show |(-3 : ℝ)| = 3 by norm_num]; linarith

/-- Quadratic remainder bound for `6 * litD3Zero` vs. `corrApproxCritZero`. -/
theorem litD3Zero_corrApproxCritZero_remainder {r s g2 g3 : ℝ}
    (hr : |r| ≤ 1 / 20) (hs : |s| ≤ 1 / 20) (hg3 : |g3| ≤ 1 / 20) :
    |6 * litD3Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
          (Real.pi / 2 - corrApproxBetaZero r s g3) -
        corrApproxCritZero r s g3| ≤
      60 * (|r| + |s| + |g2| + |g3|) ^ 2 := by
  obtain ⟨hb0, _, hb0_one, _⟩ := abs_corrApproxBeta_bounds (g2 := g2) hr hs hg3
  rw [show 6 * litD3Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
      (Real.pi / 2 - corrApproxBetaZero r s g3) - corrApproxCritZero r s g3 =
    1 * (corrApproxBetaZero r s g3 - Real.sin (corrApproxBetaZero r s g3)) -
      (8 * r) * (1 - Real.cos (g2 - 2 * corrApproxBetaZero r s g3)) +
      (27 * s) * ((g3 - 3 * corrApproxBetaZero r s g3) -
        Real.sin (g3 - 3 * corrApproxBetaZero r s g3)) by
    rw [litD3Zero_eq_neg, critD3Zero_threeHarmonic_sub, corrApproxCritZero_apply]; ring]
  refine three_term_remainder_bound hg3 (by norm_num) ?_ ?_ hb0 hb0_one
  · rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num]; linarith
  · rw [abs_mul, show |(27 : ℝ)| = 27 by norm_num]; linarith

/-- Quadratic remainder bound for `6 * litD3Pi` vs. `corrApproxCritPi`. -/
theorem litD3Pi_corrApproxCritPi_remainder {r s g2 g3 : ℝ}
    (hr : |r| ≤ 1 / 20) (hs : |s| ≤ 1 / 20) (hg3 : |g3| ≤ 1 / 20) :
    |6 * litD3Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
          (Real.pi / 2 - corrApproxBetaPi r s g3) -
        corrApproxCritPi r s g3| ≤
      60 * (|r| + |s| + |g2| + |g3|) ^ 2 := by
  obtain ⟨_, hbP, _, hbP_one⟩ := abs_corrApproxBeta_bounds (g2 := g2) hr hs hg3
  rw [show 6 * litD3Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3)
      (Real.pi / 2 - corrApproxBetaPi r s g3) - corrApproxCritPi r s g3 =
    (-1) * (corrApproxBetaPi r s g3 - Real.sin (corrApproxBetaPi r s g3)) -
      (8 * r) * (1 - Real.cos (g2 - 2 * corrApproxBetaPi r s g3)) +
      (-27 * s) * ((g3 - 3 * corrApproxBetaPi r s g3) -
        Real.sin (g3 - 3 * corrApproxBetaPi r s g3)) by
    rw [litD3Pi_eq_neg, critD3Pi_threeHarmonic_sub, corrApproxCritPi_apply]; ring]
  refine three_term_remainder_bound hg3 (by norm_num) ?_ ?_ hbP hbP_one
  · rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num]; linarith
  · rw [abs_mul, show |(-27 : ℝ)| = 27 by norm_num]; linarith

end Linearization

/-! ### Exact $r = 0$ criticality identity -/

section RZero

/-- When the second harmonic vanishes ($r = 0$), `critD1Pi` is identically `-critD1Zero`
for every phase-shift sequence $\gamma$. -/
theorem critD1Pi_three_r_zero (s : ℝ) (γ : ℕ → ℝ) (α : ℝ) :
    critD1Pi 3 (threeHarmonicAmps 0 s) γ α = -critD1Zero 3 (threeHarmonicAmps 0 s) γ α := by
  rw [critD1Pi_apply, critD1Zero_apply, sum_Icc_three, sum_Icc_three]
  simp only [threeHarmonicAmps_apply]
  norm_num; ring

/-- When the second harmonic vanishes ($r = 0$), `critD3Pi` is identically `-critD3Zero`
for every phase-shift sequence $\gamma$. -/
theorem critD3Pi_three_r_zero (s : ℝ) (γ : ℕ → ℝ) (α : ℝ) :
    critD3Pi 3 (threeHarmonicAmps 0 s) γ α = -critD3Zero 3 (threeHarmonicAmps 0 s) γ α := by
  rw [critD3Pi_apply, critD3Zero_apply, sum_Icc_three, sum_Icc_three]
  simp only [threeHarmonicAmps_apply]
  norm_num; ring

/-- Exact $r = 0$ criticality formula (`GoingStrong_FINAL.tex:397`): at any bifurcation point
`critD1Zero 3 (threeHarmonicAmps 0 s) γ α = 0`, the cubic criticality coefficients equal
$\pm 4 s \cos(3\alpha + \gamma_3)$ (holding unconditionally for any $\gamma_1$). -/
theorem critD3Zero_eq_of_r_zero_root {s : ℝ} {γ : ℕ → ℝ} {α : ℝ}
    (h : critD1Zero 3 (threeHarmonicAmps 0 s) γ α = 0) :
    critD3Zero 3 (threeHarmonicAmps 0 s) γ α = 4 * s * Real.cos (3 * α + γ 3) ∧
      critD3Pi 3 (threeHarmonicAmps 0 s) γ α = -4 * s * Real.cos (3 * α + γ 3) := by
  rw [critD1Zero_apply, sum_Icc_three] at h
  simp only [threeHarmonicAmps_apply] at h
  have hcos1 : Real.cos (α + γ 1) = -(3 * s * Real.cos (3 * α + γ 3)) := by
    norm_num at h; linarith
  have h0 : critD3Zero 3 (threeHarmonicAmps 0 s) γ α = 4 * s * Real.cos (3 * α + γ 3) := by
    rw [critD3Zero_apply, sum_Icc_three]
    simp only [threeHarmonicAmps_apply]
    norm_num; rw [hcos1]; ring
  refine ⟨h0, ?_⟩
  rw [critD3Pi_three_r_zero, h0]; ring

/-- At any nondegenerate $r = 0$ bifurcation point ($s \cos(3\alpha + \gamma_3) \neq 0$), the
in-phase and anti-phase cubic criticality coefficients have strictly opposite signs. -/
theorem distinct_criticality_of_r_zero_root {s : ℝ} {γ : ℕ → ℝ} {α : ℝ}
    (h : critD1Zero 3 (threeHarmonicAmps 0 s) γ α = 0)
    (hne : s * Real.cos (3 * α + γ 3) ≠ 0) :
    critD3Zero 3 (threeHarmonicAmps 0 s) γ α * critD3Pi 3 (threeHarmonicAmps 0 s) γ α < 0 := by
  obtain ⟨h0, hpi⟩ := critD3Zero_eq_of_r_zero_root h
  rw [h0, hpi]
  have hsq : 0 < (4 * s * Real.cos (3 * α + γ 3)) ^ 2 :=
    sq_pos_of_ne_zero (by intro hz; apply hne; linarith)
  linarith [show 4 * s * Real.cos (3 * α + γ 3) * (-4 * s * Real.cos (3 * α + γ 3)) =
    -(4 * s * Real.cos (3 * α + γ 3)) ^ 2 by ring]

end RZero

/-! ### Concrete Figure 1(d) witness (`r = 0.12, s = -0.12, γ₂ = 0.2, γ₃ = 0.5`) -/

section Fig1d

/-- Harmonic amplitudes for Figure 1(d) (`GoingStrong_FINAL.tex:354`): $r = 3/25$, $s = -3/25$. -/
noncomputable def fig1dAmps : ℕ → ℝ := threeHarmonicAmps (3 / 25) (-3 / 25)

/-- Definitional unfolding of `fig1dAmps`. -/
theorem fig1dAmps_def : fig1dAmps = threeHarmonicAmps (3 / 25) (-3 / 25) := by rfl

/-- Pointwise evaluation of `fig1dAmps`. -/
@[simp] theorem fig1dAmps_apply (m : ℕ) :
    fig1dAmps m = threeHarmonicAmps (3 / 25) (-3 / 25) m := by rfl

/-- Harmonic phase shifts for Figure 1(d) (`GoingStrong_FINAL.tex:349`): $\gamma_2 = 1/5$,
$\gamma_3 = 1/2$. -/
noncomputable def fig1dShifts : ℕ → ℝ := threeHarmonicShifts (1 / 5) (1 / 2)

/-- Definitional unfolding of `fig1dShifts`. -/
theorem fig1dShifts_def : fig1dShifts = threeHarmonicShifts (1 / 5) (1 / 2) := by rfl

/-- Pointwise evaluation of `fig1dShifts`. -/
@[simp] theorem fig1dShifts_apply (m : ℕ) :
    fig1dShifts m = threeHarmonicShifts (1 / 5) (1 / 2) m := by rfl

private lemma hasDerivAt_cos_affine (k g α : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (k * x + g)) (-k * Real.sin (k * α + g)) α :=
  ((((hasDerivAt_id' α).const_mul k).add_const g).cos).congr_deriv (by ring)

private lemma hasDerivAt_critD1Zero_threeHarmonic (r s g2 g3 α : ℝ) :
    HasDerivAt (critD1Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3))
      (Real.sin α + 4 * r * Real.sin (2 * α + g2) + 9 * s * Real.sin (3 * α + g3)) α := by
  rw [show critD1Zero 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) =
      fun x ↦ -Real.cos x - 2 * r * Real.cos (2 * x + g2) - 3 * s * Real.cos (3 * x + g3) from
    funext (critD1Zero_threeHarmonic r s g2 g3)]
  exact (((hasDerivAt_id' α).cos.neg.sub
      ((hasDerivAt_cos_affine 2 g2 α).const_mul (2 * r))).sub
    ((hasDerivAt_cos_affine 3 g3 α).const_mul (3 * s))).congr_deriv (by ring)

private lemma hasDerivAt_critD1Pi_threeHarmonic (r s g2 g3 α : ℝ) :
    HasDerivAt (critD1Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3))
      (-Real.sin α + 4 * r * Real.sin (2 * α + g2) - 9 * s * Real.sin (3 * α + g3)) α := by
  rw [show critD1Pi 3 (threeHarmonicAmps r s) (threeHarmonicShifts g2 g3) =
      fun x ↦ Real.cos x - 2 * r * Real.cos (2 * x + g2) + 3 * s * Real.cos (3 * x + g3) from
    funext (critD1Pi_threeHarmonic r s g2 g3)]
  exact (((hasDerivAt_id' α).cos.sub
      ((hasDerivAt_cos_affine 2 g2 α).const_mul (2 * r))).add
    ((hasDerivAt_cos_affine 3 g3 α).const_mul (3 * s))).congr_deriv (by ring)

private lemma fig1d_critD1Zero_endpoints :
    critD1Zero 3 fig1dAmps fig1dShifts (Real.pi / 2 - 23 / 100) < 0 ∧
      0 < critD1Zero 3 fig1dAmps fig1dShifts (Real.pi / 2 - 17 / 100) := by
  rw [fig1dAmps_def, fig1dShifts_def, critD1Zero_threeHarmonic_sub, critD1Zero_threeHarmonic_sub]
  constructor
  · have h1 := Real.sin_ge_sub_cube (x := 23 / 100) (by norm_num)
    have h2 := Real.cos_le_one (1 / 5 - 2 * (23 / 100))
    have h3 : Real.sin (1 / 2 - 3 * (23 / 100)) ≤ -((19 / 100) - (19 / 100) ^ 3 / 6) := by
      rw [show (1 / 2 : ℝ) - 3 * (23 / 100) = -(19 / 100) by norm_num, Real.sin_neg]
      linarith [Real.sin_ge_sub_cube (x := 19 / 100) (by norm_num)]
    linarith
  · have h1 := Real.sin_le (x := 17 / 100) (by norm_num)
    have h2 := Real.one_sub_sq_div_two_le_cos (x := 1 / 5 - 2 * (17 / 100))
    have h3 := Real.le_sin (x := 1 / 2 - 3 * (17 / 100)) (by norm_num)
    linarith

private lemma fig1d_critD1Pi_endpoints :
    0 < critD1Pi 3 fig1dAmps fig1dShifts (Real.pi / 2 - 1 / 50) ∧
      critD1Pi 3 fig1dAmps fig1dShifts (Real.pi / 2 + 2 / 25) < 0 := by
  rw [show Real.pi / 2 + 2 / 25 = Real.pi / 2 - (-2 / 25) by ring, fig1dAmps_def,
    fig1dShifts_def, critD1Pi_threeHarmonic_sub, critD1Pi_threeHarmonic_sub]
  constructor
  · have h1 := Real.sin_ge_sub_cube (x := 1 / 50) (by norm_num)
    have h2 := Real.one_sub_sq_div_two_le_cos (x := 1 / 5 - 2 * (1 / 50))
    have h3 := Real.sin_le (x := 1 / 2 - 3 * (1 / 50)) (by norm_num)
    linarith
  · have h1 : Real.sin (-2 / 25 : ℝ) ≤ -((2 / 25) - (2 / 25) ^ 3 / 6) := by
      rw [show (-2 / 25 : ℝ) = -(2 / 25) by norm_num, Real.sin_neg]
      linarith [Real.sin_ge_sub_cube (x := 2 / 25) (by norm_num)]
    have h2 := Real.cos_le_one (1 / 5 - 2 * (-2 / 25))
    have h3 : (37 / 50 : ℝ) - (37 / 50) ^ 3 / 6 ≤ Real.sin (1 / 2 - 3 * (-2 / 25)) := by
      rw [show (1 / 2 : ℝ) - 3 * (-2 / 25) = 37 / 50 by norm_num]
      exact Real.sin_ge_sub_cube (by norm_num)
    linarith

private lemma cos_ge_of_abs_le {x M : ℝ} (hx : -M ≤ x) (hx' : x ≤ M) :
    1 - M ^ 2 / 2 ≤ Real.cos x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith
  linarith

private lemma fig1d_deriv_critD1Zero_pos {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 2 - 23 / 100) (Real.pi / 2 - 17 / 100)) :
    0 < deriv (critD1Zero 3 fig1dAmps fig1dShifts) α := by
  have hd := (hasDerivAt_critD1Zero_threeHarmonic (3 / 25) (-3 / 25) (1 / 5) (1 / 2) α).deriv
  have hβ1 : 17 / 100 < Real.pi / 2 - α := by linarith [hα.2]
  have hβ2 : Real.pi / 2 - α < 23 / 100 := by linarith [hα.1]
  rw [fig1dAmps_def, fig1dShifts_def, hd,
    show α = Real.pi / 2 - (Real.pi / 2 - α) by ring, Real.sin_pi_div_two_sub,
    sin_two_pi_div_two_sub, sin_three_pi_div_two_sub]
  have hcos1 := cos_ge_of_abs_le (x := Real.pi / 2 - α) (M := 23 / 100) (by linarith) (by linarith)
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans (abs_le.mpr
    ⟨by linarith, by linarith⟩ : |1 / 5 - 2 * (Real.pi / 2 - α)| ≤ 26 / 100))).2
  have hcos2 := cos_ge_of_abs_le (x := 1 / 2 - 3 * (Real.pi / 2 - α)) (M := 19 / 100)
    (by linarith) (by linarith)
  linarith

private lemma fig1d_deriv_critD1Pi_neg {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 2 - 1 / 50) (Real.pi / 2 + 2 / 25)) :
    deriv (critD1Pi 3 fig1dAmps fig1dShifts) α < 0 := by
  have hd := (hasDerivAt_critD1Pi_threeHarmonic (3 / 25) (-3 / 25) (1 / 5) (1 / 2) α).deriv
  have hβ1 : -2 / 25 < Real.pi / 2 - α := by linarith [hα.2]
  have hβ2 : Real.pi / 2 - α < 1 / 50 := by linarith [hα.1]
  rw [fig1dAmps_def, fig1dShifts_def, hd,
    show α = Real.pi / 2 - (Real.pi / 2 - α) by ring, Real.sin_pi_div_two_sub,
    sin_two_pi_div_two_sub, sin_three_pi_div_two_sub]
  have hcos1 := cos_ge_of_abs_le (x := Real.pi / 2 - α) (M := 2 / 25) (by linarith) (by linarith)
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans (abs_le.mpr
    ⟨by linarith, by linarith⟩ : |1 / 5 - 2 * (Real.pi / 2 - α)| ≤ 36 / 100))).1
  have hcos2 := cos_ge_of_abs_le (x := 1 / 2 - 3 * (Real.pi / 2 - α)) (M := 37 / 50)
    (by linarith) (by linarith)
  linarith

private lemma fig1d_critD3Zero_neg_on {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 2 - 23 / 100) (Real.pi / 2 - 17 / 100)) :
    critD3Zero 3 fig1dAmps fig1dShifts α < 0 := by
  have hβ1 : 17 / 100 < Real.pi / 2 - α := by linarith [hα.2]
  have hβ2 : Real.pi / 2 - α < 23 / 100 := by linarith [hα.1]
  rw [show α = Real.pi / 2 - (Real.pi / 2 - α) by ring, fig1dAmps_def, fig1dShifts_def,
    critD3Zero_threeHarmonic_sub]
  have hsin1 := (Real.sin_le (by linarith)).trans hβ2.le
  have hcos := cos_ge_of_abs_le (x := 1 / 5 - 2 * (Real.pi / 2 - α)) (M := 26 / 100)
    (by linarith) (by linarith)
  have hsin2 := (abs_le.mp (Real.abs_sin_le_abs.trans (abs_le.mpr
    ⟨by linarith, by linarith⟩ : |1 / 2 - 3 * (Real.pi / 2 - α)| ≤ 19 / 100))).1
  linarith

private lemma fig1d_critD3Pi_pos_on {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 2 - 1 / 50) (Real.pi / 2 + 2 / 25)) :
    0 < critD3Pi 3 fig1dAmps fig1dShifts α := by
  have hβ1 : -2 / 25 < Real.pi / 2 - α := by linarith [hα.2]
  have hβ2 : Real.pi / 2 - α < 1 / 50 := by linarith [hα.1]
  rw [show α = Real.pi / 2 - (Real.pi / 2 - α) by ring, fig1dAmps_def, fig1dShifts_def,
    critD3Pi_threeHarmonic_sub]
  have hsin1 : Real.sin (Real.pi / 2 - α) ≤ 1 / 50 := by
    rcases le_or_gt (Real.pi / 2 - α) 0 with hneg | hpos
    · exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg (by linarith [Real.two_le_pi])).trans
        (by norm_num)
    · exact (Real.sin_le hpos.le).trans hβ2.le
  have hcos := Real.cos_le_one (1 / 5 - 2 * (Real.pi / 2 - α))
  have hsin2 : (11 / 25 : ℝ) - (37 / 50) ^ 3 / 6 ≤ Real.sin (1 / 2 - 3 * (Real.pi / 2 - α)) := by
    have hcube : (1 / 2 - 3 * (Real.pi / 2 - α)) ^ 3 ≤ (37 / 50 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith [Real.sin_ge_sub_cube (x := 1 / 2 - 3 * (Real.pi / 2 - α)) (by linarith)]
  linarith

/-- Concrete Figure 1(d) witness ($r = 3/25$, $s = -3/25$, $\gamma_2 = 1/5$, $\gamma_3 = 1/2$):
there exist bifurcation points $\alpha_0, \alpha_\pi$ near $\pi/2$ where `critD1Zero` crosses
from negative to positive with `critD3Zero < 0` (continuous/supercritical in-phase transition)
and `critD1Pi` crosses from positive to negative with `critD3Pi > 0` (discontinuous/subcritical
anti-phase transition). -/
theorem fig1d_distinct_criticality :
    ∃ α₀ ∈ Set.Ioo (Real.pi / 2 - 23 / 100) (Real.pi / 2 - 17 / 100),
      ∃ απ ∈ Set.Ioo (Real.pi / 2 - 1 / 50) (Real.pi / 2 + 2 / 25),
        critD1Zero 3 fig1dAmps fig1dShifts α₀ = 0 ∧
        0 < deriv (critD1Zero 3 fig1dAmps fig1dShifts) α₀ ∧
        critD3Zero 3 fig1dAmps fig1dShifts α₀ < 0 ∧
        critD1Pi 3 fig1dAmps fig1dShifts απ = 0 ∧
        deriv (critD1Pi 3 fig1dAmps fig1dShifts) απ < 0 ∧
        0 < critD3Pi 3 fig1dAmps fig1dShifts απ := by
  have hcont0 : ContinuousOn (critD1Zero 3 fig1dAmps fig1dShifts)
      (Set.Icc (Real.pi / 2 - 23 / 100) (Real.pi / 2 - 17 / 100)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_critD1Zero_threeHarmonic (3 / 25) (-3 / 25) (1 / 5) (1 / 2) x).continuousAt
      ).continuousOn
  have hcontP : ContinuousOn (critD1Pi 3 fig1dAmps fig1dShifts)
      (Set.Icc (Real.pi / 2 - 1 / 50) (Real.pi / 2 + 2 / 25)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_critD1Pi_threeHarmonic (3 / 25) (-3 / 25) (1 / 5) (1 / 2) x).continuousAt
      ).continuousOn
  obtain ⟨α₀, hα₀, hzero0⟩ := intermediate_value_Ioo (by linarith) hcont0
    ⟨fig1d_critD1Zero_endpoints.1, fig1d_critD1Zero_endpoints.2⟩
  obtain ⟨απ, hαπ, hzeroP⟩ := intermediate_value_Ioo' (by linarith) hcontP
    ⟨fig1d_critD1Pi_endpoints.2, fig1d_critD1Pi_endpoints.1⟩
  exact ⟨α₀, hα₀, απ, hαπ, hzero0, fig1d_deriv_critD1Zero_pos hα₀,
    fig1d_critD3Zero_neg_on hα₀, hzeroP, fig1d_deriv_critD1Pi_neg hαπ,
    fig1d_critD3Pi_pos_on hαπ⟩

/-- Everywhere on the Figure 1(d) parameter intervals, the literal Eqs. (5b) and (6b)
coefficients satisfy `0 < litD3Zero` and `litD3Pi < 0`, opposite to Figure 1(d). -/
theorem erratum_fig1d_lit_sign_of_mem {α₀ απ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo (Real.pi / 2 - 23 / 100) (Real.pi / 2 - 17 / 100))
    (hαπ : απ ∈ Set.Ioo (Real.pi / 2 - 1 / 50) (Real.pi / 2 + 2 / 25)) :
    0 < litD3Zero 3 fig1dAmps fig1dShifts α₀ ∧
      litD3Pi 3 fig1dAmps fig1dShifts απ < 0 := by
  rw [litD3Zero_eq_neg, litD3Pi_eq_neg]
  exact ⟨neg_pos.mpr (fig1d_critD3Zero_neg_on hα₀),
    neg_lt_zero.mpr (fig1d_critD3Pi_pos_on hαπ)⟩

/-- At the Figure 1(d) bifurcation points $(\alpha_0, \alpha_\pi)$ of
`fig1d_distinct_criticality`, the literal Eqs. (5b) and (6b) coefficients satisfy
`0 < litD3Zero` and `litD3Pi < 0`, contradicting the criticality signs of Figure 1(d). -/
theorem erratum_fig1d_lit_sign_disproof :
    ∃ α₀ ∈ Set.Ioo (Real.pi / 2 - 23 / 100) (Real.pi / 2 - 17 / 100),
      ∃ απ ∈ Set.Ioo (Real.pi / 2 - 1 / 50) (Real.pi / 2 + 2 / 25),
        critD1Zero 3 fig1dAmps fig1dShifts α₀ = 0 ∧
        0 < deriv (critD1Zero 3 fig1dAmps fig1dShifts) α₀ ∧
        critD3Zero 3 fig1dAmps fig1dShifts α₀ < 0 ∧
        0 < litD3Zero 3 fig1dAmps fig1dShifts α₀ ∧
        critD1Pi 3 fig1dAmps fig1dShifts απ = 0 ∧
        deriv (critD1Pi 3 fig1dAmps fig1dShifts) απ < 0 ∧
        0 < critD3Pi 3 fig1dAmps fig1dShifts απ ∧
        litD3Pi 3 fig1dAmps fig1dShifts απ < 0 := by
  obtain ⟨α₀, hα₀, απ, hαπ, h0, hd0, hc0, hp, hdp, hcp⟩ := fig1d_distinct_criticality
  obtain ⟨hl0, hlp⟩ := erratum_fig1d_lit_sign_of_mem hα₀ hαπ
  exact ⟨α₀, hα₀, απ, hαπ, h0, hd0, hc0, hl0, hp, hdp, hcp, hlp⟩

end Fig1d

end Papers.arxiv_2402_16471
