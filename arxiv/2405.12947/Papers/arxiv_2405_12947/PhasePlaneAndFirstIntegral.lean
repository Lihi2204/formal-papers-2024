module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.Basic
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Phase-Plane Equilibria, Stability, and First Integrals

This module establishes the qualitative and quantitative ordinary differential equation theory for
the circle-distance hanging chain equation `IsCatenaryODE` and its $\alpha$-power generalization
`IsPowerCatenaryODE` under standard Lean axioms:

1. **Non-crossing properties and constant circular solutions**: regular solutions never cross the
   origin ($r(s) \ne 0$) or the reference unit circle ($r(s) \ne 1$ for $\alpha \ne 0$), and the
   only positive constant solutions are $r(s) = 1 / (1 + \alpha)$ for $\alpha > -1$ (specializing
   to $r(s) = 1 / 2$ at $\alpha = 1$).
2. **Phase-plane equilibria, linearization, center stability, and saddle instability**: the
   equilibrium point `powerEquilibrium α` $= (1 / (1 + \alpha), 0)$, characterization of zeros of
   `powerPhaseField α` in `phaseDomain`, the Jacobian matrix `powerLinearizationMatrix α` with
   Fréchet derivative `hasFDerivAt_powerPhaseField_equilibrium`, complex characteristic roots
   (purely imaginary center for $\alpha > 0$, real opposite-sign saddle for $\alpha \in (-1, 0)$),
   nonlinear saddle instability `not_isLyapunovStable_powerEquilibrium` for $\alpha \in (-1, 0)$,
   and nonlinear Lyapunov stability `isLyapunovStable_powerEquilibrium` for $\alpha > 0$ via a
   strictly convex logarithmic energy integral on $(0, 1) \times \mathbb{R}$.
3. **First integrals, quadrature formulas, and rational Bernoulli factors**: conservation of
   `powerFirstIntegral α` along trajectories, algebraic first-integral identities
   `power_first_integral`, `catenary_first_integral`, `int_power_first_integral`, and
   `nat_power_first_integral`, exact separable-variable quadrature formulas on monotone arcs
   (`power_quadrature_of_deriv_pos`, `power_quadrature_of_deriv_neg`,
   `catenary_quadrature_of_deriv_pos`, `catenary_quadrature_of_deriv_neg`), and explicit rational
   Bernoulli factor decompositions for $\alpha = -1, -2, -3$.

## Main declarations

- `Papers.arxiv_2405_12947.ne_one_of_isPowerCatenaryODE`,
  `Papers.arxiv_2405_12947.ne_one_of_isCatenaryODE`,
  `Papers.arxiv_2405_12947.ne_zero_of_isPowerCatenaryODE_regular`,
  `Papers.arxiv_2405_12947.ne_zero_of_isCatenaryODE_regular`,
  `Papers.arxiv_2405_12947.isCatenaryODE_const_iff`,
  `Papers.arxiv_2405_12947.isPowerCatenaryODE_const_iff`
- `Papers.arxiv_2405_12947.powerEquilibrium`,
  `Papers.arxiv_2405_12947.powerPhaseField_eq_zero_iff`,
  `Papers.arxiv_2405_12947.powerLinearizationMatrix`,
  `Papers.arxiv_2405_12947.hasFDerivAt_powerPhaseField_equilibrium`,
  `Papers.arxiv_2405_12947.charpoly_powerLinearizationMatrix_roots_pos`,
  `Papers.arxiv_2405_12947.charpoly_powerLinearizationMatrix_roots_neg`,
  `Papers.arxiv_2405_12947.not_isLyapunovStable_powerEquilibrium`,
  `Papers.arxiv_2405_12947.isLyapunovStable_powerEquilibrium`
- `Papers.arxiv_2405_12947.powerFirstIntegral`,
  `Papers.arxiv_2405_12947.hasDerivAt_powerFirstIntegral_comp_eq_zero`,
  `Papers.arxiv_2405_12947.powerFirstIntegral_eq_const_of_isPowerCatenaryODE`,
  `Papers.arxiv_2405_12947.power_first_integral`,
  `Papers.arxiv_2405_12947.catenary_first_integral`,
  `Papers.arxiv_2405_12947.int_power_first_integral`,
  `Papers.arxiv_2405_12947.nat_power_first_integral`,
  `Papers.arxiv_2405_12947.power_quadrature_of_deriv_pos`,
  `Papers.arxiv_2405_12947.power_quadrature_of_deriv_neg`,
  `Papers.arxiv_2405_12947.catenary_quadrature_of_deriv_pos`,
  `Papers.arxiv_2405_12947.catenary_quadrature_of_deriv_neg`,
  `Papers.arxiv_2405_12947.bernoulli_factor_neg_one`,
  `Papers.arxiv_2405_12947.bernoulli_factor_neg_two`,
  `Papers.arxiv_2405_12947.bernoulli_factor_neg_three`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*):
- Section `\label{s2}` (lines 160--238, `\eqref{eqs}`,
  `\eqref{fi}`, `\eqref{eqa}`): non-crossing of $r = 0$ and $r = 1$, uniqueness of the constant
  solution $r = 1 / 2$, phase-plane linearization and center stability at $(1 / 2, 0)$, first
  integral `\eqref{eqa}`, and repaired quadrature formula `\eqref{fi}`.
- Section `\label{s3}` (lines 355--406, `\eqref{eqs2}`, `\eqref{eqa2}`): non-crossing and constant
  solutions $r = 1 / (1 + \alpha)$, equilibrium `powerEquilibrium α`, linearization
  `powerLinearizationMatrix α`, center vs. unstable saddle classification, integer and real-power
  first integrals, and rational Bernoulli decompositions for $\alpha = -1, -2, -3$.

## Formalization Notes

In `arXiv:2405.12947v1` (Section 2, Proposition 2.6, `\eqref{fi}`, line 214), the displayed
quadrature equation omits the factor $r$ outside the square root in the denominator (and writes a
duplicate $dr$ differential, as well as unguarded $r_0 (r_0 - 1)$ sign factors), whereas line 308
in the proof of Theorem 2.8 writes the exact integrand
$1 / (r \sqrt{r^2 (r - 1)^2 - r_0^2 (r_0 - 1)^2})$. The theorems `power_quadrature_of_deriv_pos`,
`power_quadrature_of_deriv_neg`, `catenary_quadrature_of_deriv_pos`, and
`catenary_quadrature_of_deriv_neg` formalize the exact quadrature identity consistent with
`\eqref{eqa}` and line 308.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Set Topology

namespace Papers.arxiv_2405_12947

/-! ### 1. Non-Crossing Properties and Constant Circular Solutions -/

/-- No solution of `IsPowerCatenaryODE α` with $\alpha \ne 0$ can cross or touch the unit circle
$r = 1$: at any point where $r(s) = 1$, the differential equation forces
$0 = \alpha (r'(s)^2 + 1)$, which is impossible since $\alpha \ne 0$ and $r'(s)^2 + 1 > 0$. -/
theorem ne_one_of_isPowerCatenaryODE {α : ℝ} (hα : α ≠ 0) {I : Set ℝ} {r : ℝ → ℝ}
    (hode : IsPowerCatenaryODE α I r) {s : ℝ} (hs : s ∈ I) : r s ≠ 1 := by
  rw [isPowerCatenaryODE_iff] at hode
  intro hr1
  have heq := hode.2 s hs
  rw [hr1] at heq
  have hzero : α * (deriv r s ^ 2 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hα0 | hsq
  · exact hα hα0
  · nlinarith [sq_nonneg (deriv r s)]

/-- No solution of `IsCatenaryODE` ($\alpha = 1$) can attain the value $r(s) = 1$. -/
theorem ne_one_of_isCatenaryODE {I : Set ℝ} {r : ℝ → ℝ}
    (hode : IsCatenaryODE I r) {s : ℝ} (hs : s ∈ I) : r s ≠ 1 :=
  ne_one_of_isPowerCatenaryODE one_ne_zero (isPowerCatenaryODE_one_iff.mpr hode) hs

/-- No solution of `IsPowerCatenaryODE α` can pass through the origin $r(s) = 0$ at a regular
polar point where $r(s)^2 + r'(s)^2 \ne 0$: setting $r(s) = 0$ in the differential equation forces
$r'(s) = 0$. -/
theorem ne_zero_of_isPowerCatenaryODE_regular {α : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hode : IsPowerCatenaryODE α I r) {s : ℝ} (hs : s ∈ I)
    (hreg : r s ^ 2 + deriv r s ^ 2 ≠ 0) : r s ≠ 0 := by
  rw [isPowerCatenaryODE_iff] at hode
  intro hr0
  have heq := hode.2 s hs
  rw [hr0] at heq
  have hdr0 : deriv r s = 0 := by nlinarith
  apply hreg
  rw [hr0, hdr0]
  norm_num

/-- No solution of `IsCatenaryODE` can pass through the origin $r(s) = 0$ at a regular polar point
where $r(s)^2 + r'(s)^2 \ne 0$. -/
theorem ne_zero_of_isCatenaryODE_regular {I : Set ℝ} {r : ℝ → ℝ}
    (hode : IsCatenaryODE I r) {s : ℝ} (hs : s ∈ I)
    (hreg : r s ^ 2 + deriv r s ^ 2 ≠ 0) : r s ≠ 0 :=
  ne_zero_of_isPowerCatenaryODE_regular (isPowerCatenaryODE_one_iff.mpr hode) hs hreg

/-- On any nonempty set $I$, a nonzero constant function $r(s) = c$ ($c \ne 0$) satisfies
`IsCatenaryODE` if and only if $c = 1 / 2$. -/
theorem isCatenaryODE_const_iff {I : Set ℝ} (hI : I.Nonempty) {c : ℝ} (hc : c ≠ 0) :
    IsCatenaryODE I (fun _ ↦ c) ↔ c = 1 / 2 := by
  rw [isCatenaryODE_iff]
  constructor
  · rintro ⟨_, hode⟩
    obtain ⟨s₀, hs₀⟩ := hI
    have heq := hode s₀ hs₀
    simp only [deriv_const', deriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, mul_zero, add_zero, zero_add] at heq
    rcases mul_eq_zero.mp heq with hc2 | hlin
    · exact False.elim (hc (sq_eq_zero_iff.mp hc2))
    · linarith
  · rintro rfl
    refine ⟨contDiffOn_const, fun s _ ↦ ?_⟩
    simp only [deriv_const', deriv_const]
    norm_num

/-- On any nonempty set $I$, a positive constant function $r(s) = c$ ($c > 0$) satisfies
`IsPowerCatenaryODE α` if and only if $-1 < \alpha$ and $c = 1 / (1 + \alpha)$. -/
theorem isPowerCatenaryODE_const_iff {α : ℝ} {I : Set ℝ} (hI : I.Nonempty) {c : ℝ} (hc : 0 < c) :
    IsPowerCatenaryODE α I (fun _ ↦ c) ↔ -1 < α ∧ c = 1 / (1 + α) := by
  rw [isPowerCatenaryODE_iff]
  constructor
  · rintro ⟨_, hode⟩
    obtain ⟨s₀, hs₀⟩ := hI
    have heq := hode s₀ hs₀
    simp only [deriv_const', deriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add] at heq
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have hlin : (α + 1) * c - 1 = 0 := by
      apply mul_right_cancel₀ hc2
      linarith
    have hmul : (1 + α) * c = 1 := by linarith
    have h1α_pos : 0 < 1 + α := by
      by_contra hle
      push Not at hle
      have : (1 + α) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hc.le
      linarith
    exact ⟨by linarith, eq_one_div_of_mul_eq_one_right hmul⟩
  · rintro ⟨hα, rfl⟩
    have h1α : 1 + α ≠ 0 := by linarith
    refine ⟨contDiffOn_const, fun s _ ↦ ?_⟩
    simp only [deriv_const', deriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    have hcancel : (α + 1) * (1 / (1 + α)) = 1 := by
      rw [show α + 1 = 1 + α by ring]
      exact mul_one_div_cancel h1α
    rw [hcancel, sub_self, zero_mul]

/-! ### 2. Phase-Plane Equilibria, Linearization, Center Stability, and Saddle Instability -/

/-- Phase-plane equilibrium point $P_\alpha = (1 / (1 + \alpha), 0)$ of `powerPhaseField α` for
$\alpha > -1$. -/
noncomputable def powerEquilibrium (α : ℝ) : ℝ × ℝ := (1 / (1 + α), 0)

/-- Unfolding identity for `powerEquilibrium`. -/
theorem powerEquilibrium_def (α : ℝ) : powerEquilibrium α = (1 / (1 + α), 0) := by rfl

/-- First coordinate of `powerEquilibrium α`. -/
@[simp, grind =]
theorem powerEquilibrium_fst (α : ℝ) : (powerEquilibrium α).1 = 1 / (1 + α) := by rfl

/-- Second coordinate of `powerEquilibrium α`. -/
@[simp, grind =]
theorem powerEquilibrium_snd (α : ℝ) : (powerEquilibrium α).2 = 0 := by rfl

/-- At $\alpha = 1$, `powerEquilibrium 1` is $(1 / 2, 0)$. -/
@[simp, grind =]
theorem powerEquilibrium_one : powerEquilibrium 1 = (1 / 2, 0) := by
  ext <;> norm_num [powerEquilibrium]

/-- Membership of `powerEquilibrium α` in `phaseDomain` when $-1 < \alpha$ and $\alpha \ne 0$. -/
theorem powerEquilibrium_mem_phaseDomain {α : ℝ} (hα1 : -1 < α) (hα0 : α ≠ 0) :
    powerEquilibrium α ∈ phaseDomain := by
  rw [mem_phaseDomain_iff, powerEquilibrium_fst]
  have hpos : 0 < 1 + α := by linarith
  refine ⟨one_div_pos.mpr hpos, ?_⟩
  intro heq
  have h1 : 1 + α = 1 := by
    rw [one_div, inv_eq_one] at heq
    exact heq
  exact hα0 (by linarith)

/-- Equilibrium value `powerPhaseField α (powerEquilibrium α) = (0, 0)` when $-1 < \alpha$. -/
theorem powerPhaseField_equilibrium {α : ℝ} (hα1 : -1 < α) :
    powerPhaseField α (powerEquilibrium α) = (0, 0) := by
  have h1α : 1 + α ≠ 0 := by linarith
  refine Prod.ext ?_ ?_
  · rw [powerPhaseField_fst, powerEquilibrium_snd]
  · rw [powerPhaseField_snd, powerEquilibrium_fst, powerEquilibrium_snd]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hcancel : (α + 1) * (1 / (1 + α)) = 1 := by
      rw [show α + 1 = 1 + α by ring]
      exact mul_one_div_cancel h1α
    rw [hcancel, sub_self, mul_zero, zero_div]

/-- For $\alpha \ne 0$, a phase point $p$ lies in `phaseDomain` and is a zero of
`powerPhaseField α` if and only if $-1 < \alpha$ and $p = \mathrm{powerEquilibrium}(\alpha)$. -/
theorem powerPhaseField_eq_zero_iff {α : ℝ} (hα : α ≠ 0) {p : ℝ × ℝ} :
    p ∈ phaseDomain ∧ powerPhaseField α p = (0, 0) ↔ -1 < α ∧ p = powerEquilibrium α := by
  constructor
  · rintro ⟨hp, hzero⟩
    rw [mem_phaseDomain_iff] at hp
    rw [Prod.ext_iff, powerPhaseField_fst, powerPhaseField_snd] at hzero
    rcases hzero with ⟨hp2, hp1⟩
    have hsub : p.1 - 1 ≠ 0 := sub_ne_zero.mpr hp.2
    rw [hp2, zero_pow two_ne_zero, mul_zero, add_zero, div_eq_zero_iff] at hp1
    rcases hp1 with hmul | hcontra
    · rcases mul_eq_zero.mp hmul with hp10 | hlin
      · exact False.elim (hp.1.ne' hp10)
      · have hprod : (1 + α) * p.1 = 1 := by linarith
        have h1α_pos : 0 < 1 + α := by
          by_contra hle
          push Not at hle
          linarith [mul_nonpos_of_nonpos_of_nonneg hle hp.1.le]
        exact ⟨by linarith, Prod.ext (eq_one_div_of_mul_eq_one_right hprod) hp2⟩
    · exact False.elim (hsub hcontra)
  · rintro ⟨hα1, rfl⟩
    exact ⟨powerEquilibrium_mem_phaseDomain hα1 hα, powerPhaseField_equilibrium hα1⟩

/-- Linearization matrix $\begin{pmatrix} 0 & 1 \\ -(\alpha + 1)/\alpha & 0 \end{pmatrix}$ of
`powerPhaseField α` at `powerEquilibrium α`. -/
noncomputable def powerLinearizationMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -((α + 1) / α) else 0)

/-- Unfolding identity for `powerLinearizationMatrix`. -/
theorem powerLinearizationMatrix_def (α : ℝ) :
    powerLinearizationMatrix α =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1)
        else (if j = 0 then -((α + 1) / α) else 0) := by rfl

/-- `(0, 0)` entry of `powerLinearizationMatrix α`. -/
@[simp, grind =]
theorem powerLinearizationMatrix_zero_zero (α : ℝ) : powerLinearizationMatrix α 0 0 = 0 := by
  simp [powerLinearizationMatrix]

/-- `(0, 1)` entry of `powerLinearizationMatrix α`. -/
@[simp, grind =]
theorem powerLinearizationMatrix_zero_one (α : ℝ) : powerLinearizationMatrix α 0 1 = 1 := by
  simp [powerLinearizationMatrix]

/-- `(1, 0)` entry of `powerLinearizationMatrix α`. -/
@[simp, grind =]
theorem powerLinearizationMatrix_one_zero (α : ℝ) :
    powerLinearizationMatrix α 1 0 = -((α + 1) / α) := by
  simp [powerLinearizationMatrix]

/-- `(1, 1)` entry of `powerLinearizationMatrix α`. -/
@[simp, grind =]
theorem powerLinearizationMatrix_one_one (α : ℝ) : powerLinearizationMatrix α 1 1 = 0 := by
  simp [powerLinearizationMatrix]

/-- The trace of `powerLinearizationMatrix α` vanishes identically. -/
@[simp, grind =]
theorem trace_powerLinearizationMatrix (α : ℝ) : (powerLinearizationMatrix α).trace = 0 := by
  simp [Matrix.trace_fin_two]

/-- The determinant of `powerLinearizationMatrix α` equals $(\alpha + 1) / \alpha$. -/
@[simp, grind =]
theorem det_powerLinearizationMatrix (α : ℝ) :
    (powerLinearizationMatrix α).det = (α + 1) / α := by
  simp [Matrix.det_fin_two]

/-- At $\alpha = 1$, the `(1, 0)` entry of `powerLinearizationMatrix 1` is `-2`. -/
theorem powerLinearizationMatrix_one_apply_one_zero :
    powerLinearizationMatrix 1 1 0 = -2 := by
  norm_num [powerLinearizationMatrix]

/-- At $\alpha = 1$, the determinant of `powerLinearizationMatrix 1` is `2`. -/
theorem det_powerLinearizationMatrix_one : (powerLinearizationMatrix 1).det = 2 := by
  norm_num

/-- Fréchet derivative of `powerPhaseField α` at `powerEquilibrium α` for $-1 < \alpha$ and
$\alpha \ne 0$: the linearization is given by `ODE.prodMatrixCLM (powerLinearizationMatrix α)`. -/
theorem hasFDerivAt_powerPhaseField_equilibrium {α : ℝ} (hα1 : -1 < α) (hα0 : α ≠ 0) :
    HasFDerivAt (powerPhaseField α) (ODE.prodMatrixCLM (powerLinearizationMatrix α))
      (powerEquilibrium α) := by
  set p₀ := powerEquilibrium α
  have h1α : 1 + α ≠ 0 := by linarith
  have hp₀_fst : p₀.1 = 1 / (1 + α) := rfl
  have hp₀_snd : p₀.2 = 0 := rfl
  have hp₀_sub : p₀.1 - 1 = -α / (1 + α) := by
    rw [hp₀_fst]
    field_simp [h1α]
    ring
  have hsub_ne : p₀.1 - 1 ≠ 0 := by
    rw [hp₀_sub]
    exact div_ne_zero (neg_ne_zero.mpr hα0) h1α
  have hp₀_ne : p₀.1 ≠ 0 := one_div_ne_zero h1α
  have hmul_ne : p₀.1 * (p₀.1 - 1) ≠ 0 := mul_ne_zero hp₀_ne hsub_ne
  let L₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) L₂ p₀ := L₂.hasFDerivAt
  have hterm1_1d : HasDerivAt (fun u : ℝ ↦ u * ((α + 1) * u - 1) / (u - 1))
      (-((α + 1) / α)) p₀.1 := by
    have hn : HasDerivAt (fun u : ℝ ↦ u * ((α + 1) * u - 1))
        (2 * (α + 1) * p₀.1 - 1) p₀.1 := by
      have ha : HasDerivAt (fun u : ℝ ↦ (α + 1) * u - 1) (α + 1) p₀.1 := by
        simpa using ((hasDerivAt_id p₀.1).const_mul (α + 1)).sub_const 1
      refine ((hasDerivAt_id p₀.1).mul ha).congr_deriv ?_
      simp only [id_eq]
      ring
    have hd : HasDerivAt (fun u : ℝ ↦ u - 1) 1 p₀.1 := (hasDerivAt_id p₀.1).sub_const 1
    refine (hn.div hd hsub_ne).congr_deriv ?_
    have hval0 : p₀.1 * ((α + 1) * p₀.1 - 1) = 0 := by
      rw [hp₀_fst, show α + 1 = 1 + α by ring, mul_one_div_cancel h1α, sub_self, mul_zero]
    have hval1 : 2 * (α + 1) * p₀.1 - 1 = 1 := by
      rw [hp₀_fst]
      field_simp [h1α]
      ring
    rw [hval0, zero_mul, sub_zero, hval1, one_mul, hp₀_sub]
    field_simp [hα0, h1α]
    ring
  have hterm1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * ((α + 1) * p.1 - 1) / (p.1 - 1))
      ((-((α + 1) / α)) • L₁) p₀ :=
    hterm1_1d.comp_hasFDerivAt p₀ L₁.hasFDerivAt
  have hcoef_diff : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1))) p₀ := by
    have hn : DifferentiableAt ℝ (fun u : ℝ ↦ (α + 2) * u - 2) p₀.1 :=
      (differentiableAt_id.const_mul (α + 2)).sub_const 2
    have hd : DifferentiableAt ℝ (fun u : ℝ ↦ u * (u - 1)) p₀.1 :=
      differentiableAt_id.mul (differentiableAt_id.sub_const 1)
    exact (hn.div hd hmul_ne).comp p₀ differentiableAt_fst
  have hsq2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p₀ := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        ((↑(2 : ℕ) * p₀.2 ^ (2 - 1)) • L₂) p₀ :=
      (hasDerivAt_pow 2 p₀.2).comp_hasFDerivAt p₀ L₂.hasFDerivAt
    refine h1.congr_fderiv ?_
    simp [hp₀_snd]
  have hterm2 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) p₀ := by
    refine (hcoef_diff.hasFDerivAt.mul hsq2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp [hp₀_snd]
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (powerPhaseField α p).2)
      ((-((α + 1) / α)) • L₁) p₀ := by
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    have hfun : (fun p : ℝ × ℝ ↦ (powerPhaseField α p).2) =
        fun p : ℝ × ℝ ↦ p.1 * ((α + 1) * p.1 - 1) / (p.1 - 1) +
          ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2 := by
      ext p
      exact powerPhaseField_snd α p
    rwa [hfun]
  have hfield : powerPhaseField α = fun p : ℝ × ℝ ↦ (p.2, (powerPhaseField α p).2) := by
    ext p <;> simp [powerPhaseField_fst]
  rw [hfield]
  refine (hf1.prodMk hf2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  ext <;> simp [ODE.prodMatrixCLM_apply, L₁, L₂]

/-- Eigenvalue classification in the center regime ($0 < \alpha$): the complex characteristic roots
of `(powerLinearizationMatrix α).map Complex.ofReal` are precisely the two distinct purely
imaginary numbers $\pm i \sqrt{(\alpha + 1) / \alpha}$. -/
theorem charpoly_powerLinearizationMatrix_roots_pos {α : ℝ} (hα : 0 < α) :
    (Complex.I * ↑(√((α + 1) / α)) ≠ -(Complex.I * ↑(√((α + 1) / α)))) ∧
      ∀ μ : ℂ, ((powerLinearizationMatrix α).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = Complex.I * ↑(√((α + 1) / α)) ∨ μ = -(Complex.I * ↑(√((α + 1) / α))) := by
  set ω : ℝ := √((α + 1) / α)
  have hquot_pos : 0 < (α + 1) / α := div_pos (by linarith) hα
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hquot_pos
  have hω_sq : ω ^ 2 = (α + 1) / α := Real.sq_sqrt hquot_pos.le
  refine ⟨?_, fun μ ↦ ?_⟩
  · intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add, Complex.neg_im] at him
    linarith
  · rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    simp only [powerLinearizationMatrix_zero_zero, powerLinearizationMatrix_zero_one,
      powerLinearizationMatrix_one_zero, powerLinearizationMatrix_one_one, add_zero, zero_add,
      Complex.ofReal_zero, zero_mul, sub_zero, mul_neg, one_mul, sub_neg_eq_add]
    rw [← hω_sq, Complex.ofReal_pow]
    have hfac : μ ^ 2 + (ω : ℂ) ^ 2 =
        (μ - Complex.I * (ω : ℂ)) * (μ + Complex.I * (ω : ℂ)) := by
      calc
        μ ^ 2 + (ω : ℂ) ^ 2 = μ ^ 2 - Complex.I ^ 2 * (ω : ℂ) ^ 2 := by
          rw [Complex.I_sq]; ring
        _ = (μ - Complex.I * (ω : ℂ)) * (μ + Complex.I * (ω : ℂ)) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Eigenvalue classification in the saddle regime ($-1 < \alpha < 0$): the complex characteristic
roots of `(powerLinearizationMatrix α).map Complex.ofReal` are precisely the two distinct real
numbers $\pm \sqrt{-(\alpha + 1) / \alpha}$ of opposite signs. -/
theorem charpoly_powerLinearizationMatrix_roots_neg {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) :
    0 < √(-((α + 1) / α)) ∧
      ∀ μ : ℂ, ((powerLinearizationMatrix α).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ↑(√(-((α + 1) / α))) ∨ μ = -↑(√(-((α + 1) / α))) := by
  set lam : ℝ := √(-((α + 1) / α))
  have hquot_neg : (α + 1) / α < 0 := div_neg_of_pos_of_neg (by linarith) hα0
  have hpos : 0 < -((α + 1) / α) := neg_pos.mpr hquot_neg
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hpos
  have hlam_sq : lam ^ 2 = -((α + 1) / α) := Real.sq_sqrt hpos.le
  refine ⟨hlam_pos, fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [powerLinearizationMatrix_zero_zero, powerLinearizationMatrix_zero_one,
    powerLinearizationMatrix_one_zero, powerLinearizationMatrix_one_one, add_zero, zero_add,
    Complex.ofReal_zero, zero_mul, sub_zero, mul_neg, one_mul, sub_neg_eq_add]
  have hcast : (((α + 1) / α : ℝ) : ℂ) = -(lam : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hlam_sq, Complex.ofReal_neg, neg_neg]
  rw [hcast, ← sub_eq_add_neg, sq_sub_sq, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero,
    or_comm]

/-- **Nonlinear saddle instability**: for every $\alpha \in (-1, 0)$, the equilibrium
`powerEquilibrium α` is Lyapunov unstable for `powerPhaseField α`. -/
theorem not_isLyapunovStable_powerEquilibrium {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) :
    ¬ ODE.IsLyapunovStable (powerPhaseField α) (powerEquilibrium α) := by
  have hc1 : ContDiffAt ℝ 1 (powerPhaseField α) (powerEquilibrium α) :=
    (contDiffOn_powerPhaseField 1).contDiffAt
      (isOpen_phaseDomain.mem_nhds (powerEquilibrium_mem_phaseDomain hα1 hα0.ne))
  have hdet : (powerLinearizationMatrix α).det < 0 := by
    rw [det_powerLinearizationMatrix]
    exact div_neg_of_pos_of_neg (by linarith) hα0
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (powerPhaseField_equilibrium hα1) hc1
    (hasFDerivAt_powerPhaseField_equilibrium hα1 hα0.ne) hdet

/-- Potential component $U_\alpha(u) = -\log u - \alpha \log(1 - u)$ of the center Lyapunov
energy on $(0, 1)$. -/
private noncomputable def centerPotential (α u : ℝ) : ℝ :=
  -Real.log u - α * Real.log (1 - u)

/-- Full logarithmic Lyapunov energy
$L_\alpha(u, v) = -\log u - \alpha \log(1 - u) + \frac{1}{2} \log(1 + (v / u)^2)$ on
$(0, 1) \times \mathbb{R}$. -/
private noncomputable def centerLyapunov (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  centerPotential α p.1 + (1 / 2 : ℝ) * Real.log (1 + (p.2 / p.1) ^ 2)

private lemma hasDerivAt_centerPotential {α u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (centerPotential α) (((1 + α) * u - 1) / (u * (1 - u))) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hlog1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
  have hlog2 : HasDerivAt (fun w ↦ Real.log (1 - w)) (-(1 - u)⁻¹) u := by
    have hd : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (zero_sub 1)
    exact ((Real.hasDerivAt_log h1u.ne').comp u hd).congr_deriv (by ring)
  refine (hlog1.neg.sub (hlog2.const_mul α)).congr_deriv ?_
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_ne : 1 - u ≠ 0 := h1u.ne'
  field_simp [hu_ne, h1u_ne]
  ring

private lemma centerPotential_gt_of_ne {α u : ℝ} (hα : 0 < α) (hu0 : 0 < u) (hu1 : u < 1)
    (hne : u ≠ 1 / (1 + α)) :
    centerPotential α (1 / (1 + α)) < centerPotential α u := by
  set u₀ : ℝ := 1 / (1 + α)
  have h1α : 0 < 1 + α := by linarith
  have hu₀0 : 0 < u₀ := one_div_pos.mpr h1α
  have hu₀1 : u₀ < 1 := by
    rw [div_lt_one h1α]
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (centerPotential α) (Icc u u₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc u u₀) ?_ ?_
      · intro w hw
        have hw0 : 0 < w := lt_of_lt_of_le hu0 hw.1
        have hw1 : w < 1 := lt_of_le_of_lt hw.2 hu₀1
        exact (hasDerivAt_centerPotential hw0 hw1).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro w hw
        have hw0 : 0 < w := hu0.trans hw.1
        have hw1 : w < 1 := hw.2.trans hu₀1
        rw [(hasDerivAt_centerPotential hw0 hw1).deriv]
        have hnum : (1 + α) * w - 1 < 0 := by
          have : (1 + α) * w < (1 + α) * u₀ := mul_lt_mul_of_pos_left hw.2 h1α
          rw [mul_one_div_cancel h1α.ne'] at this
          linarith
        exact div_neg_of_neg_of_pos hnum (mul_pos hw0 (sub_pos.mpr hw1))
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hmono : StrictMonoOn (centerPotential α) (Icc u₀ u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u₀ u) ?_ ?_
      · intro w hw
        have hw0 : 0 < w := lt_of_lt_of_le hu₀0 hw.1
        have hw1 : w < 1 := lt_of_le_of_lt hw.2 hu1
        exact (hasDerivAt_centerPotential hw0 hw1).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro w hw
        have hw0 : 0 < w := hu₀0.trans hw.1
        have hw1 : w < 1 := hw.2.trans hu1
        rw [(hasDerivAt_centerPotential hw0 hw1).deriv]
        have hnum : 0 < (1 + α) * w - 1 := by
          have : (1 + α) * u₀ < (1 + α) * w := mul_lt_mul_of_pos_left hw.1 h1α
          rw [mul_one_div_cancel h1α.ne'] at this
          linarith
        exact div_pos hnum (mul_pos hw0 (sub_pos.mpr hw1))
    exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

private lemma centerLyapunov_gt_of_ne {α : ℝ} (hα : 0 < α) {p : ℝ × ℝ}
    (hp0 : 0 < p.1) (hp1 : p.1 < 1) (hne : p ≠ powerEquilibrium α) :
    centerLyapunov α (powerEquilibrium α) < centerLyapunov α p := by
  have heq0 : centerLyapunov α (powerEquilibrium α) = centerPotential α (1 / (1 + α)) := by
    simp [centerLyapunov, powerEquilibrium]
  rw [heq0]
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + (p.2 / p.1) ^ 2) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
  by_cases hu : p.1 = 1 / (1 + α)
  · have hv : p.2 ≠ 0 := fun hv0 ↦ hne (Prod.ext hu hv0)
    have hquot_pos : 0 < (p.2 / p.1) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hv hp0.ne')
    have hlog_pos : 0 < (1 / 2 : ℝ) * Real.log (1 + (p.2 / p.1) ^ 2) :=
      mul_pos (by norm_num) (Real.log_pos (by linarith))
    dsimp [centerLyapunov]
    rw [hu] at hlog_pos ⊢
    linarith
  · have hU := centerPotential_gt_of_ne hα hp0 hp1 hu
    dsimp [centerLyapunov]
    linarith

private lemma hasDerivWithinAt_centerLyapunov_comp {α : ℝ} {s : Set ℝ} {x : ℝ → ℝ × ℝ} {t : ℝ}
    (hderiv : HasDerivWithinAt x (powerPhaseField α (x t)) s t)
    (hx0 : 0 < (x t).1) (hx1 : (x t).1 < 1) :
    HasDerivWithinAt (fun τ ↦ centerLyapunov α (x τ)) 0 s t := by
  set u := (x t).1
  set v := (x t).2
  have hu_ne : u ≠ 0 := hx0.ne'
  have hu1_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
  have hx1_d : HasDerivWithinAt (fun τ ↦ (x τ).1) v s t := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hderiv
    refine h1.congr_deriv ?_
    simp [v, powerPhaseField_fst]
  have hx2_d : HasDerivWithinAt (fun τ ↦ (x τ).2) ((powerPhaseField α (x t)).2) s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hderiv
  have hpot : HasDerivWithinAt (fun τ ↦ centerPotential α (x τ).1)
      ((((1 + α) * u - 1) / (u * (1 - u))) * v) s t :=
    HasDerivAt.comp_hasDerivWithinAt (h₂ := centerPotential α) t
      (hasDerivAt_centerPotential hx0 hx1) hx1_d
  have hquot : HasDerivWithinAt (fun τ ↦ (x τ).2 / (x τ).1)
      (((powerPhaseField α (x t)).2 * u - v * v) / u ^ 2) s t :=
    hx2_d.div hx1_d hu_ne
  have hsq : HasDerivWithinAt (fun τ ↦ 1 + ((x τ).2 / (x τ).1) ^ 2)
      (2 * (v / u) * (((powerPhaseField α (x t)).2 * u - v * v) / u ^ 2)) s t := by
    have hmul : HasDerivWithinAt (fun τ ↦ ((x τ).2 / (x τ).1) ^ 2)
        (2 * (v / u) * (((powerPhaseField α (x t)).2 * u - v * v) / u ^ 2)) s t := by
      simp_rw [sq]
      exact (hquot.mul hquot).congr_deriv (by ring)
    exact (hmul.const_add (1 : ℝ)).congr_deriv (by ring)
  have hden_pos : 0 < 1 + (v / u) ^ 2 := by positivity
  have hkin : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * Real.log (1 + ((x τ).2 / (x τ).1) ^ 2))
      ((1 / 2 : ℝ) * ((1 + (v / u) ^ 2)⁻¹ *
        (2 * (v / u) * (((powerPhaseField α (x t)).2 * u - v * v) / u ^ 2)))) s t :=
    ((Real.hasDerivAt_log hden_pos.ne').comp_hasDerivWithinAt t hsq).const_mul (1 / 2 : ℝ)
  refine (hpot.add hkin).congr_deriv ?_
  have hden2_ne : u ^ 2 + v ^ 2 ≠ 0 := (by positivity : 0 < u ^ 2 + v ^ 2).ne'
  have h1 : (((1 + α) * u - 1) / (u * (1 - u))) * v =
      -((1 + α) * u - 1) * v / (u * (u - 1)) := by
    rw [show 1 - u = -(u - 1) by ring]
    field_simp [hu_ne, hu1_ne]
  have h2 : (1 / 2 : ℝ) * ((1 + (v / u) ^ 2)⁻¹ *
      (2 * (v / u) * (((powerPhaseField α (x t)).2 * u - v * v) / u ^ 2))) =
      v * ((powerPhaseField α (x t)).2 * u - v ^ 2) / (u * (u ^ 2 + v ^ 2)) := by
    field_simp [hu_ne, hden_pos.ne', hden2_ne]
  rw [h1, h2, powerPhaseField_snd]
  dsimp [u, v]
  have hu_ne' : (x t).1 ≠ 0 := hu_ne
  have hu1_ne' : (x t).1 - 1 ≠ 0 := hu1_ne
  have hden2_ne' : (x t).1 ^ 2 + (x t).2 ^ 2 ≠ 0 := hden2_ne
  have hprod_ne : (x t).1 * ((x t).1 - 1) * ((x t).1 ^ 2 + (x t).2 ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hu_ne' hu1_ne') hden2_ne'
  apply mul_left_cancel₀ hprod_ne
  rw [mul_zero, mul_add]
  have ha : (x t).1 * ((x t).1 - 1) * ((x t).1 ^ 2 + (x t).2 ^ 2) *
      (-((1 + α) * (x t).1 - 1) * (x t).2 / ((x t).1 * ((x t).1 - 1))) =
      -((1 + α) * (x t).1 - 1) * (x t).2 * ((x t).1 ^ 2 + (x t).2 ^ 2) := by
    field_simp [hu_ne', hu1_ne']
  have hb : (x t).1 * ((x t).1 - 1) * ((x t).1 ^ 2 + (x t).2 ^ 2) *
      ((x t).2 * (((x t).1 * ((α + 1) * (x t).1 - 1) / ((x t).1 - 1) +
        ((α + 2) * (x t).1 - 2) / ((x t).1 * ((x t).1 - 1)) * (x t).2 ^ 2) *
        (x t).1 - (x t).2 ^ 2) / ((x t).1 * ((x t).1 ^ 2 + (x t).2 ^ 2))) =
      (x t).2 * ((x t).1 ^ 2 * ((α + 1) * (x t).1 - 1) +
        ((α + 2) * (x t).1 - 2) * (x t).2 ^ 2 -
        ((x t).1 - 1) * (x t).2 ^ 2) := by
    field_simp [hu_ne', hu1_ne', hden2_ne']
  rw [ha, hb]
  ring

private lemma continuousAt_centerLyapunov_equilibrium {α : ℝ} (hα : 0 < α) :
    ContinuousAt (centerLyapunov α) (powerEquilibrium α) := by
  set p₀ := powerEquilibrium α
  have h1α : 0 < 1 + α := by linarith
  have hp₀0 : 0 < p₀.1 := one_div_pos.mpr h1α
  have hp₀1 : p₀.1 < 1 := (div_lt_one h1α).mpr (by linarith)
  have hpot1 : ContinuousAt (fun p : ℝ × ℝ ↦ -Real.log p.1) p₀ :=
    ((Real.continuousAt_log hp₀0.ne').comp continuous_fst.continuousAt).neg
  have hsub1 : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - p.1) p₀ :=
    continuousAt_const.sub continuous_fst.continuousAt
  have hlogsub : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (1 - p.1)) p₀ :=
    (Real.continuousAt_log (sub_pos.mpr hp₀1).ne').comp (f := fun p : ℝ × ℝ ↦ 1 - p.1) hsub1
  have hpot2 : ContinuousAt (fun p : ℝ × ℝ ↦ α * Real.log (1 - p.1)) p₀ :=
    continuousAt_const.mul hlogsub
  have hkin : ContinuousAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + (p.2 / p.1) ^ 2)) p₀ := by
    have hq : ContinuousAt (fun p : ℝ × ℝ ↦ 1 + (p.2 / p.1) ^ 2) p₀ :=
      continuousAt_const.add ((continuous_snd.continuousAt.div continuous_fst.continuousAt
        hp₀0.ne').pow 2)
    have hpos : 1 + (p₀.2 / p₀.1) ^ 2 ≠ 0 := by positivity
    have hlogq : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (1 + (p.2 / p.1) ^ 2)) p₀ :=
      (Real.continuousAt_log hpos).comp (f := fun p : ℝ × ℝ ↦ 1 + (p.2 / p.1) ^ 2) hq
    exact continuousAt_const.mul hlogq
  exact (hpot1.sub hpot2).add hkin

/-- **Nonlinear Lyapunov stability of the center**: for every $0 < \alpha$, the equilibrium
`powerEquilibrium α` is nonlinearly Lyapunov stable for `powerPhaseField α`. -/
theorem isLyapunovStable_powerEquilibrium {α : ℝ} (hα : 0 < α) :
    ODE.IsLyapunovStable (powerPhaseField α) (powerEquilibrium α) := by
  set p₀ := powerEquilibrium α
  have hα1 : -1 < α := by linarith
  refine ⟨powerPhaseField_equilibrium hα1, fun ε hε ↦ ?_⟩
  have h1α : 0 < 1 + α := by linarith
  have hp₀0 : 0 < p₀.1 := one_div_pos.mpr h1α
  have hp₀1 : p₀.1 < 1 := (div_lt_one h1α).mpr (by linarith)
  let r₀ : ℝ := min (ε / 2) (min (p₀.1 / 2) ((1 - p₀.1) / 2))
  have hr₀ : 0 < r₀ := lt_min (half_pos hε)
    (lt_min (half_pos hp₀0) (half_pos (sub_pos.mpr hp₀1)))
  have hr₀_lt_ε : r₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsub_strip : ∀ p ∈ closedBall p₀ r₀, 0 < p.1 ∧ p.1 < 1 := fun p hp ↦ by
    have hd : |p.1 - p₀.1| ≤ r₀ :=
      (le_max_left |p.1 - p₀.1| |p.2 - p₀.2|).trans (mem_closedBall_iff_norm.mp hp)
    have hle1 : r₀ ≤ p₀.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : r₀ ≤ (1 - p₀.1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rcases abs_le.mp hd with ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  let S : Set (ℝ × ℝ) := sphere p₀ r₀
  have hS_comp : IsCompact S := isCompact_sphere p₀ r₀
  have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr hr₀.le
  have hL_contOn : ContinuousOn (centerLyapunov α) (closedBall p₀ r₀) := by
    intro p hp
    obtain ⟨hp0, hp1⟩ := hsub_strip p hp
    have hpot1 : ContinuousAt (fun q : ℝ × ℝ ↦ -Real.log q.1) p :=
      ((Real.continuousAt_log hp0.ne').comp continuous_fst.continuousAt).neg
    have hsub1 : ContinuousAt (fun q : ℝ × ℝ ↦ 1 - q.1) p :=
      continuousAt_const.sub continuous_fst.continuousAt
    have hlogsub : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log (1 - q.1)) p :=
      (Real.continuousAt_log (sub_pos.mpr hp1).ne').comp (f := fun q : ℝ × ℝ ↦ 1 - q.1) hsub1
    have hpot2 : ContinuousAt (fun q : ℝ × ℝ ↦ α * Real.log (1 - q.1)) p :=
      continuousAt_const.mul hlogsub
    have hq : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + (q.2 / q.1) ^ 2) p :=
      continuousAt_const.add ((continuous_snd.continuousAt.div continuous_fst.continuousAt
        hp0.ne').pow 2)
    have hlogq : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log (1 + (q.2 / q.1) ^ 2)) p :=
      (Real.continuousAt_log (by positivity)).comp (f := fun q : ℝ × ℝ ↦ 1 + (q.2 / q.1) ^ 2) hq
    have hkin : ContinuousAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + (q.2 / q.1) ^ 2)) p :=
      continuousAt_const.mul hlogq
    exact ((hpot1.sub hpot2).add hkin).continuousWithinAt
  obtain ⟨q_min, hq_mem, hq_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (hL_contOn.mono sphere_subset_closedBall)
  obtain ⟨hq0, hq1⟩ := hsub_strip q_min (sphere_subset_closedBall hq_mem)
  have hq_ne : q_min ≠ p₀ := by
    intro heq
    have := mem_sphere_iff_norm.mp hq_mem
    rw [heq, sub_self, norm_zero] at this
    exact hr₀.ne this
  have hgap : centerLyapunov α p₀ < centerLyapunov α q_min :=
    centerLyapunov_gt_of_ne hα hq0 hq1 hq_ne
  set m := centerLyapunov α q_min
  have hcont0 := (continuousAt_centerLyapunov_equilibrium hα).tendsto
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.eventually_nhds_iff.mp
    (hcont0.eventually (gt_mem_nhds hgap))
  let δ : ℝ := min δ₁ (r₀ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hr₀)
  refine ⟨δ, hδ, fun T hT x hx hinit t ht ↦ ?_⟩
  have hstay : ∀ τ ∈ Icc 0 t, ‖x τ - p₀‖ < r₀ := by
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := {τ ∈ Icc 0 t | r₀ ≤ ‖x τ - p₀‖}
    have hB_ne : B.Nonempty := hnot
    have hB_closed : IsClosed B := by
      have hsub_cont : ContinuousOn (fun τ ↦ ‖x τ - p₀‖) (Icc 0 t) :=
        ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
      exact hsub_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := ⟨0, fun _ hτ ↦ hτ.1.1⟩
    set τ₁ := sInf B
    have hτ₁_mem : τ₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have h0_lt_r₀ : ‖x 0 - p₀‖ < r₀ :=
      hinit.trans_le ((min_le_right _ _).trans (half_le_self hr₀.le))
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun heq ↦ by
      rw [heq] at h0_lt_r₀
      exact not_le_of_gt h0_lt_r₀ hτ₁_mem.2
    have hτ₁_le : ∀ τ ∈ Ico 0 τ₁, ‖x τ - p₀‖ < r₀ := fun τ hτ ↦ by
      by_contra hge
      push Not at hge
      exact not_le_of_gt hτ.2 (csInf_le hB_bdd ⟨⟨hτ.1, hτ.2.le.trans hτ₁_mem.1.2⟩, hge⟩)
    have hτ₁_eq : ‖x τ₁ - p₀‖ = r₀ := by
      refine le_antisymm ?_ hτ₁_mem.2
      by_contra hgt
      push Not at hgt
      have hcont_norm : ContinuousWithinAt (fun τ ↦ ‖x τ - p₀‖) (Icc 0 τ₁) τ₁ :=
        (((hx.continuousOn.mono (Icc_subset_Icc_right (hτ₁_mem.1.2.trans ht.2))).sub
          continuousOn_const).norm) τ₁ ⟨hτ₁_pos.le, le_rfl⟩
      obtain ⟨η, hη, hη_gt⟩ := Metric.continuousWithinAt_iff.mp hcont_norm
        (‖x τ₁ - p₀‖ - r₀) (sub_pos.mpr hgt)
      let τ' : ℝ := max (τ₁ / 2) (τ₁ - η / 2)
      have hτ'_mem : τ' ∈ Ico 0 τ₁ :=
        ⟨(half_pos hτ₁_pos).le.trans (le_max_left _ _),
         max_lt (half_lt_self hτ₁_pos) (by linarith)⟩
      have hdist : dist τ' τ₁ < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ'_mem.2)]
        have : τ₁ - η / 2 ≤ τ' := le_max_right _ _
        linarith
      have hd := hη_gt ⟨hτ'_mem.1, hτ'_mem.2.le⟩ hdist
      rw [Real.dist_eq] at hd
      have hlt_r₀ := hτ₁_le τ' hτ'_mem
      linarith [(abs_lt.mp hd).1]
    have hx_in_ball : ∀ τ ∈ Icc 0 τ₁, x τ ∈ closedBall p₀ r₀ := fun τ hτ ↦ by
      rw [mem_closedBall_iff_norm]
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact hτ₁_eq.le
      · exact (hτ₁_le τ ⟨hτ.1, hlt⟩).le
    have hL_comp_cont : ContinuousOn (fun τ ↦ centerLyapunov α (x τ)) (Icc 0 τ₁) :=
      hL_contOn.comp (hx.continuousOn.mono (Icc_subset_Icc_right (hτ₁_mem.1.2.trans ht.2)))
        hx_in_ball
    have hd_at : ∀ τ ∈ Ioo 0 τ₁, HasDerivAt (fun s ↦ centerLyapunov α (x s)) 0 τ := fun τ hτ ↦ by
      have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_le (hτ₁_mem.1.2.trans ht.2)⟩
      obtain ⟨hu0, hu1⟩ := hsub_strip (x τ) (hx_in_ball τ ⟨hτ.1.le, hτ.2.le⟩)
      have hxd : HasDerivAt x (powerPhaseField α (x τ)) τ :=
        (hx.hasDerivWithinAt ⟨hτT.1.le, hτT.2.le⟩).hasDerivAt (Icc_mem_nhds hτT.1 hτT.2)
      have hd :=
        hasDerivWithinAt_centerLyapunov_comp (s := univ) hxd.hasDerivWithinAt hu0 hu1
      rw [hasDerivWithinAt_univ] at hd
      exact hd
    have hconst : centerLyapunov α (x τ₁) = centerLyapunov α (x 0) := by
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ₁) hL_comp_cont
        (by rw [interior_Icc]; intro τ hτ
            exact (hd_at τ hτ).differentiableAt.differentiableWithinAt)
        (by rw [interior_Icc]; intro τ hτ; rw [(hd_at τ hτ).deriv])
      have hanti : AntitoneOn (fun τ ↦ centerLyapunov α (x τ)) (Icc 0 τ₁) := by
        intro a ha b hb hab
        have hneg := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ₁) hL_comp_cont.neg
          (by rw [interior_Icc]; intro τ hτ
              exact (hd_at τ hτ).differentiableAt.neg.differentiableWithinAt)
          (by rw [interior_Icc]; intro τ hτ; rw [deriv.neg, (hd_at τ hτ).deriv, neg_zero])
          ha hb hab
        dsimp at hneg
        linarith
      exact le_antisymm (hanti ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le)
        (hmono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le)
    have hxτ₁_S : x τ₁ ∈ S := mem_sphere_iff_norm.mpr hτ₁_eq
    have hge_m : m ≤ centerLyapunov α (x τ₁) := hq_min hxτ₁_S
    have hlt_m : centerLyapunov α (x 0) < m :=
      hδ₁_lt (by rw [dist_eq_norm]; exact hinit.trans_le (min_le_left _ _))
    linarith
  exact (hstay t ⟨ht.1, le_rfl⟩).trans hr₀_lt_ε

/-! ### 3. First Integrals, Quadrature Formulas, and Bernoulli Decompositions -/

/-- Phase-plane first integral
$H_\alpha(u, v) = (u^2 + v^2) / (u^4 |u - 1|^{2 \alpha})$ of `powerPhaseField α`. -/
noncomputable def powerFirstIntegral (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2) / (p.1 ^ 4 * |p.1 - 1| ^ (2 * α))

/-- Unfolding identity for `powerFirstIntegral`. -/
theorem powerFirstIntegral_def (α : ℝ) (p : ℝ × ℝ) :
    powerFirstIntegral α p = (p.1 ^ 2 + p.2 ^ 2) / (p.1 ^ 4 * |p.1 - 1| ^ (2 * α)) := by rfl

private lemma abs_rpow_two_mul {x α : ℝ} :
    |x| ^ (2 * α) = (x ^ 2) ^ α := by
  rw [Real.rpow_mul (abs_nonneg x), Real.rpow_two, sq_abs]

private lemma hasDerivAt_abs_sub_one_rpow_two_mul {α u : ℝ} (hu1 : u ≠ 1) :
    HasDerivAt (fun w ↦ |w - 1| ^ (2 * α))
      (2 * α * (u - 1) * ((u - 1) ^ 2) ^ (α - 1)) u := by
  have hsq_pos : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu1)
  have hsq_d : HasDerivAt (fun w : ℝ ↦ (w - 1) ^ 2) (2 * (u - 1)) u := by
    have hd : HasDerivAt (fun w : ℝ ↦ w - 1) 1 u := (hasDerivAt_id u).sub_const 1
    simp_rw [sq]
    exact (hd.mul hd).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun w : ℝ ↦ ((w - 1) ^ 2) ^ α)
      (2 * α * (u - 1) * ((u - 1) ^ 2) ^ (α - 1)) u := by
    refine (hsq_d.rpow_const (Or.inl hsq_pos.ne')).congr_deriv ?_
    ring
  have heq : (fun w : ℝ ↦ |w - 1| ^ (2 * α)) = fun w : ℝ ↦ ((w - 1) ^ 2) ^ α := by
    ext w
    exact abs_rpow_two_mul
  rw [heq]
  exact hrpow

/-- Along any solution `r` of `IsPowerCatenaryODE α I r` on an open set `I`, the composite first
integral `t ↦ powerFirstIntegral α (r t, deriv r t)` has derivative `0` at every point `s ∈ I` with
`0 < r s` and `r s ≠ 1`. -/
theorem hasDerivAt_powerFirstIntegral_comp_eq_zero {α : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI : IsOpen I) (hode : IsPowerCatenaryODE α I r) {s : ℝ} (hs : s ∈ I)
    (hr0 : 0 < r s) (hr1 : r s ≠ 1) :
    HasDerivAt (fun t ↦ powerFirstIntegral α (r t, deriv r t)) 0 s := by
  have hpair := hasDerivAt_pair_powerPhaseField hI hode hs hr0 hr1
  have hr_d : HasDerivAt r (deriv r s) s := by
    have h1 : HasDerivAt (fun t ↦ (r t, deriv r t).1)
        ((powerPhaseField α (r s, deriv r s)).1) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp s hpair
    refine h1.congr_deriv ?_
    simp [powerPhaseField_fst]
  have hdr_d : HasDerivAt (deriv r) ((powerPhaseField α (r s, deriv r s)).2) s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp s hpair
  set u := r s
  set v := deriv r s
  set v' := (powerPhaseField α (u, v)).2
  have hu_ne : u ≠ 0 := hr0.ne'
  have hu1_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hsq_pos : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero hu1_ne
  have hnum_d : HasDerivAt (fun t ↦ r t ^ 2 + deriv r t ^ 2) (2 * u * v + 2 * v * v') s := by
    have h1 : HasDerivAt (fun t ↦ r t ^ 2) (2 * u * v) s := by
      simp_rw [sq]; exact (hr_d.mul hr_d).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ deriv r t ^ 2) (2 * v * v') s := by
      simp_rw [sq]; exact (hdr_d.mul hdr_d).congr_deriv (by ring)
    exact h1.add h2
  have hp4_d : HasDerivAt (fun t ↦ r t ^ 4) (4 * u ^ 3 * v) s := by
    have h : HasDerivAt (fun t ↦ r t ^ 4) (↑(4 : ℕ) * r s ^ (4 - 1) * v) s := hr_d.pow 4
    refine h.congr_deriv ?_
    dsimp [u]
  have habs_d : HasDerivAt (fun t ↦ |r t - 1| ^ (2 * α))
      (2 * α * (u - 1) * ((u - 1) ^ 2) ^ (α - 1) * v) s := by
    refine ((hasDerivAt_abs_sub_one_rpow_two_mul hr1).comp s hr_d).congr_deriv ?_
    ring
  have hden_d : HasDerivAt (fun t ↦ r t ^ 4 * |r t - 1| ^ (2 * α))
      (4 * u ^ 3 * v * |u - 1| ^ (2 * α) +
        u ^ 4 * (2 * α * (u - 1) * ((u - 1) ^ 2) ^ (α - 1) * v)) s :=
    hp4_d.mul habs_d
  have hden_ne : u ^ 4 * |u - 1| ^ (2 * α) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hu_ne)
      (Real.rpow_pos_of_pos (abs_pos.mpr hu1_ne) (2 * α)).ne'
  refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
  have hrpow_split : |u - 1| ^ (2 * α) = (u - 1) ^ 2 * ((u - 1) ^ 2) ^ (α - 1) := by
    rw [abs_rpow_two_mul]
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add hsq_pos, Real.rpow_one]
  rw [div_eq_zero_iff]
  left
  have hv'_eq : u * (u - 1) * v' = u ^ 2 * ((α + 1) * u - 1) + ((α + 2) * u - 2) * v ^ 2 := by
    dsimp [v']
    rw [powerPhaseField_snd]
    field_simp [hu_ne, hu1_ne]
  rw [hrpow_split]
  linear_combination 2 * v * u ^ 3 * (u - 1) * ((u - 1) ^ 2) ^ (α - 1) * hv'_eq

/-- Constancy of `powerFirstIntegral α (r s, deriv r s)` across any open preconnected set `I` for a
solution of `IsPowerCatenaryODE α I r` staying in `(0, 1) ∪ (1, ∞)`. -/
theorem powerFirstIntegral_eq_const_of_isPowerCatenaryODE {α : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hode : IsPowerCatenaryODE α I r)
    (hdom : ∀ t ∈ I, 0 < r t ∧ r t ≠ 1) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    powerFirstIntegral α (r s₁, deriv r s₁) = powerFirstIntegral α (r s₂, deriv r s₂) := by
  let F : ℝ → ℝ := fun t ↦ powerFirstIntegral α (r t, deriv r t)
  have hd : ∀ t ∈ I, HasDerivAt F 0 t :=
    fun t ht ↦ hasDerivAt_powerFirstIntegral_comp_eq_zero hI_open hode ht (hdom t ht).1
      (hdom t ht).2
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) hs₁ hs₂

/-- **General $\alpha$-power first-integral identity**: along any solution of
`IsPowerCatenaryIVP α r₀ I r` on an open preconnected domain `I`,
$r'(s)^2 r_0^2 |r_0 - 1|^{2 \alpha} = r(s)^2 (r(s)^2 |r(s) - 1|^{2 \alpha} -
r_0^2 |r_0 - 1|^{2 \alpha})$. -/
theorem power_first_integral {α r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP α r₀ I r) {s : ℝ} (hs : s ∈ I) :
    deriv r s ^ 2 * (r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) =
      r s ^ 2 * (r s ^ 2 * |r s - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) := by
  rw [isPowerCatenaryIVP_iff] at hivp
  obtain ⟨h0I, hode, hr0_eq, hdr0, hdom⟩ := hivp
  have hconst := powerFirstIntegral_eq_const_of_isPowerCatenaryODE hI_open hI_conn hode hdom hs h0I
  rw [powerFirstIntegral_def, powerFirstIntegral_def, hr0_eq, hdr0] at hconst
  obtain ⟨hrs0, hrs1⟩ := hdom s hs
  obtain ⟨hr0_pos, hr0_ne1⟩ := hr0_eq ▸ hdom 0 h0I
  have hden_s : r s ^ 4 * |r s - 1| ^ (2 * α) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hrs0.ne')
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hrs1)) _).ne'
  have hden_0 : r₀ ^ 4 * |r₀ - 1| ^ (2 * α) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hr0_pos.ne')
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr0_ne1)) _).ne'
  rw [div_eq_div_iff hden_s hden_0] at hconst
  have hr0_2_ne : r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hr0_pos.ne'
  apply mul_right_cancel₀ hr0_2_ne
  linear_combination hconst

/-- **First-integral identity for circle catenaries** ($\alpha = 1$): along any solution of
`IsCatenaryIVP r₀ I r` on an open preconnected domain `I`,
$r'(s)^2 r_0^2 (r_0 - 1)^2 = r(s)^2 (r(s)^2 (r(s) - 1)^2 - r_0^2 (r_0 - 1)^2)$. -/
theorem catenary_first_integral {r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsCatenaryIVP r₀ I r) {s : ℝ} (hs : s ∈ I) :
    deriv r s ^ 2 * r₀ ^ 2 * (r₀ - 1) ^ 2 =
      r s ^ 2 * (r s ^ 2 * (r s - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2) := by
  have h := power_first_integral hI_open hI_conn (isPowerCatenaryIVP_one_iff.mpr hivp) hs
  have habs : ∀ x : ℝ, |x - 1| ^ (2 * (1 : ℝ)) = (x - 1) ^ 2 := fun x ↦ by
    rw [mul_one, Real.rpow_two, sq_abs]
  rw [habs, habs] at h
  linarith

/-- **Integer-power first-integral identity**: for any integer $m \in \mathbb{Z}$ and any solution
of `IsPowerCatenaryIVP (m : ℝ) r₀ I r` on an open preconnected domain `I`,
$r'(s)^2 r_0^2 (r_0 - 1)^{2 m} = r(s)^2 (r(s)^2 (r(s) - 1)^{2 m} - r_0^2 (r_0 - 1)^{2 m})$. -/
theorem int_power_first_integral {m : ℤ} {r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP (m : ℝ) r₀ I r) {s : ℝ} (hs : s ∈ I) :
    deriv r s ^ 2 * r₀ ^ 2 * (r₀ - 1) ^ (2 * m) =
      r s ^ 2 * (r s ^ 2 * (r s - 1) ^ (2 * m) - r₀ ^ 2 * (r₀ - 1) ^ (2 * m)) := by
  have h := power_first_integral hI_open hI_conn hivp hs
  have hzpow : ∀ x : ℝ, |x - 1| ^ (2 * (m : ℝ)) = (x - 1) ^ (2 * m) := fun x ↦ by
    rw [abs_rpow_two_mul, Real.rpow_intCast, ← zpow_natCast (x - 1) 2, ← zpow_mul, Nat.cast_ofNat]
  rw [hzpow, hzpow] at h
  linarith

/-- **Natural-power first-integral identity**: for any $n \in \mathbb{N}$ and any solution of
`IsPowerCatenaryIVP (n : ℝ) r₀ I r` on an open preconnected domain `I`,
$r'(s)^2 r_0^2 (r_0 - 1)^{2 n} = r(s)^2 (r(s)^2 (r(s) - 1)^{2 n} - r_0^2 (r_0 - 1)^{2 n})$. -/
theorem nat_power_first_integral {n : ℕ} {r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP (n : ℝ) r₀ I r) {s : ℝ} (hs : s ∈ I) :
    deriv r s ^ 2 * r₀ ^ 2 * (r₀ - 1) ^ (2 * n) =
      r s ^ 2 * (r s ^ 2 * (r s - 1) ^ (2 * n) - r₀ ^ 2 * (r₀ - 1) ^ (2 * n)) := by
  have hivp' : IsPowerCatenaryIVP ((n : ℤ) : ℝ) r₀ I r := by rwa [Int.cast_natCast]
  have h := int_power_first_integral hI_open hI_conn hivp' hs
  exact_mod_cast h

/-- **Quadrature formula on strictly increasing arcs**: if `r` solves `IsPowerCatenaryIVP α r₀ I r`
on an open preconnected set `I`, `[a, b] ⊆ I` (`a ≤ b`), and `0 < deriv r s` on `(a, b)`, then
$$\int_{r(a)}^{r(b)} \frac{du}{u \sqrt{u^2 |u - 1|^{2 \alpha} - r_0^2 |r_0 - 1|^{2 \alpha}}}
  = \frac{b - a}{r_0 |r_0 - 1|^\alpha}.$$ -/
theorem power_quadrature_of_deriv_pos {α r₀ a b : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP α r₀ I r) (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hpos : ∀ s ∈ Ioo a b, 0 < deriv r s) :
    (∫ u in r a..r b,
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α)))) =
      (b - a) / (r₀ * |r₀ - 1| ^ α) := by
  have hivp0 := hivp
  rw [isPowerCatenaryIVP_iff] at hivp
  obtain ⟨h0I, hode, hr0_eq, _, hdom⟩ := hivp
  rw [isPowerCatenaryODE_iff] at hode
  set k₀ : ℝ := r₀ * |r₀ - 1| ^ α
  have hr0_mem := hr0_eq ▸ hdom 0 h0I
  have hk₀_pos : 0 < k₀ :=
    mul_pos hr0_mem.1 (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr0_mem.2)) α)
  have hk₀_sq : k₀ ^ 2 = r₀ ^ 2 * |r₀ - 1| ^ (2 * α) := by
    dsimp [k₀]
    rw [mul_pow, ← Real.rpow_natCast (|r₀ - 1| ^ α) 2, ← Real.rpow_mul (abs_nonneg _),
      Nat.cast_ofNat, mul_comm α 2]
  let g : ℝ → ℝ := fun u ↦ 1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - k₀ ^ 2))
  have hr_cont : ContinuousOn r (Icc a b) :=
    hode.1.continuousOn.mono hsub
  have hr_mono : StrictMonoOn r (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hr_cont (by rw [interior_Icc]; exact hpos)
  have hle_r : r a ≤ r b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hr_mono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le
  have himg : r '' Ioo a b = Ioo (r a) (r b) :=
    hr_cont.image_Ioo_of_strictMonoOn hab hr_mono
  have hd_within : ∀ t ∈ Ioo a b, HasDerivWithinAt r (deriv r t) (Ioo a b) t := fun t ht ↦ by
    have hcd : ContDiffAt ℝ 2 r t :=
      hode.1.contDiffAt (hI_open.mem_nhds (hsub (Ioo_subset_Icc_self ht)))
    exact (hcd.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
  have hinj : InjOn r (Ioo a b) := (hr_mono.mono Ioo_subset_Icc_self).injOn
  calc
    (∫ u in r a..r b,
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α))))
        = ∫ u in r a..r b, g u := by simp only [g, hk₀_sq]
    _ = ∫ u in Ioo (r a) (r b), g u := by
        rw [intervalIntegral.integral_of_le hle_r, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫ u in r '' Ioo a b, g u := by rw [← himg]
    _ = ∫ t in Ioo a b, |deriv r t| • g (r t) :=
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_within hinj g
    _ = ∫ _ in Ioo a b, (1 / k₀ : ℝ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hd_pos : 0 < deriv r t := hpos t ht
        have htI : t ∈ I := hsub (Ioo_subset_Icc_self ht)
        have hrt_pos : 0 < r t := (hdom t htI).1
        have hfi := power_first_integral hI_open hI_conn hivp0 htI
        rw [← hk₀_sq] at hfi
        have hdiff_eq : r t ^ 2 * |r t - 1| ^ (2 * α) - k₀ ^ 2 =
            (deriv r t * k₀ / r t) ^ 2 := by
          field_simp [hrt_pos.ne']
          linarith
        have hsqrt_eq : √(r t ^ 2 * |r t - 1| ^ (2 * α) - k₀ ^ 2) =
            deriv r t * k₀ / r t := by
          rw [hdiff_eq, Real.sqrt_sq (by positivity)]
        dsimp [g]
        rw [abs_of_pos hd_pos, hsqrt_eq]
        field_simp [hrt_pos.ne', hd_pos.ne', hk₀_pos.ne']
    _ = (b - a) / k₀ := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab]
        ring

/-- **Quadrature formula on strictly decreasing arcs**: if `r` solves `IsPowerCatenaryIVP α r₀ I r`
on an open preconnected set `I`, `[a, b] ⊆ I` (`a ≤ b`), and `deriv r s < 0` on `(a, b)`, then
$$\int_{r(a)}^{r(b)} \frac{du}{u \sqrt{u^2 |u - 1|^{2 \alpha} - r_0^2 |r_0 - 1|^{2 \alpha}}}
  = -\frac{b - a}{r_0 |r_0 - 1|^\alpha}.$$ -/
theorem power_quadrature_of_deriv_neg {α r₀ a b : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP α r₀ I r) (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hneg : ∀ s ∈ Ioo a b, deriv r s < 0) :
    (∫ u in r a..r b,
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α)))) =
      -(b - a) / (r₀ * |r₀ - 1| ^ α) := by
  have hivp0 := hivp
  rw [isPowerCatenaryIVP_iff] at hivp
  obtain ⟨h0I, hode, hr0_eq, _, hdom⟩ := hivp
  rw [isPowerCatenaryODE_iff] at hode
  set k₀ : ℝ := r₀ * |r₀ - 1| ^ α
  have hr0_mem := hr0_eq ▸ hdom 0 h0I
  have hk₀_pos : 0 < k₀ :=
    mul_pos hr0_mem.1 (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr0_mem.2)) α)
  have hk₀_sq : k₀ ^ 2 = r₀ ^ 2 * |r₀ - 1| ^ (2 * α) := by
    dsimp [k₀]
    rw [mul_pow, ← Real.rpow_natCast (|r₀ - 1| ^ α) 2, ← Real.rpow_mul (abs_nonneg _),
      Nat.cast_ofNat, mul_comm α 2]
  let g : ℝ → ℝ := fun u ↦ 1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - k₀ ^ 2))
  have hr_cont : ContinuousOn r (Icc a b) :=
    hode.1.continuousOn.mono hsub
  have hr_anti : StrictAntiOn r (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hr_cont (by rw [interior_Icc]; exact hneg)
  have hle_r : r b ≤ r a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hr_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le
  have himg : r '' Ioo a b = Ioo (r b) (r a) :=
    hr_cont.image_Ioo_of_strictAntiOn hab hr_anti
  have hd_within : ∀ t ∈ Ioo a b, HasDerivWithinAt r (deriv r t) (Ioo a b) t := fun t ht ↦ by
    have hcd : ContDiffAt ℝ 2 r t :=
      hode.1.contDiffAt (hI_open.mem_nhds (hsub (Ioo_subset_Icc_self ht)))
    exact (hcd.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
  have hinj : InjOn r (Ioo a b) := (hr_anti.mono Ioo_subset_Icc_self).injOn
  have hint_pos : (∫ u in Ioo (r b) (r a), g u) = (b - a) / k₀ := by
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hd_within hinj g]
    calc
      (∫ t in Ioo a b, |deriv r t| • g (r t)) = ∫ _ in Ioo a b, (1 / k₀ : ℝ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hd_neg : deriv r t < 0 := hneg t ht
        have htI : t ∈ I := hsub (Ioo_subset_Icc_self ht)
        have hrt_pos : 0 < r t := (hdom t htI).1
        have hfi := power_first_integral hI_open hI_conn hivp0 htI
        rw [← hk₀_sq] at hfi
        have hdiff_eq : r t ^ 2 * |r t - 1| ^ (2 * α) - k₀ ^ 2 =
            ((-deriv r t) * k₀ / r t) ^ 2 := by
          field_simp [hrt_pos.ne']
          linarith
        have hnonneg : 0 ≤ (-deriv r t) * k₀ / r t :=
          div_nonneg (mul_nonneg (neg_nonneg.mpr hd_neg.le) hk₀_pos.le) hrt_pos.le
        have hsqrt_eq : √(r t ^ 2 * |r t - 1| ^ (2 * α) - k₀ ^ 2) =
            (-deriv r t) * k₀ / r t := by
          rw [hdiff_eq, Real.sqrt_sq hnonneg]
        dsimp [g]
        rw [abs_of_neg hd_neg, hsqrt_eq]
        field_simp [hrt_pos.ne', hd_neg.ne, hk₀_pos.ne']
      _ = (b - a) / k₀ := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab]
        ring
  calc
    (∫ u in r a..r b,
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α))))
        = ∫ u in r a..r b, g u := by simp only [g, hk₀_sq]
    _ = -(∫ u in r b..r a, g u) := intervalIntegral.integral_symm (r b) (r a)
    _ = -(∫ u in Ioo (r b) (r a), g u) := by
        rw [intervalIntegral.integral_of_le hle_r, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = -(b - a) / k₀ := by rw [hint_pos, neg_div]

/-- **Circle-catenary quadrature formula on increasing arcs** ($\alpha = 1$): if `r` solves
`IsCatenaryIVP r₀ I r` on an open preconnected set `I`, `0 ≤ s`, `[0, s] ⊆ I`, and `0 < deriv r t`
on `(0, s)`, then
$$\int_{r_0}^{r(s)} \frac{du}{u \sqrt{u^2 (u - 1)^2 - r_0^2 (r_0 - 1)^2}}
  = \frac{s}{r_0 |r_0 - 1|}.$$ -/
theorem catenary_quadrature_of_deriv_pos {r₀ s : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsCatenaryIVP r₀ I r) (hs : 0 ≤ s) (hsub : Icc 0 s ⊆ I)
    (hpos : ∀ t ∈ Ioo 0 s, 0 < deriv r t) :
    (∫ u in r₀..r s,
        1 / (u * √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2))) =
      s / (r₀ * |r₀ - 1|) := by
  have hp := power_quadrature_of_deriv_pos hI_open hI_conn
    (isPowerCatenaryIVP_one_iff.mpr hivp) hs hsub hpos
  rw [isCatenaryIVP_iff] at hivp
  have habs : ∀ x : ℝ, |x - 1| ^ (2 * (1 : ℝ)) = (x - 1) ^ 2 := fun x ↦ by
    rw [mul_one, Real.rpow_two, sq_abs]
  simpa [hivp.2.2.1, habs, Real.rpow_one] using hp

/-- **Circle-catenary quadrature formula on decreasing arcs** ($\alpha = 1$): if `r` solves
`IsCatenaryIVP r₀ I r` on an open preconnected set `I`, `0 ≤ s`, `[0, s] ⊆ I`, and `deriv r t < 0`
on `(0, s)`, then
$$\int_{r_0}^{r(s)} \frac{du}{u \sqrt{u^2 (u - 1)^2 - r_0^2 (r_0 - 1)^2}}
  = -\frac{s}{r_0 |r_0 - 1|}.$$ -/
theorem catenary_quadrature_of_deriv_neg {r₀ s : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsCatenaryIVP r₀ I r) (hs : 0 ≤ s) (hsub : Icc 0 s ⊆ I)
    (hneg : ∀ t ∈ Ioo 0 s, deriv r t < 0) :
    (∫ u in r₀..r s,
        1 / (u * √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2))) =
      -s / (r₀ * |r₀ - 1|) := by
  have hp := power_quadrature_of_deriv_neg hI_open hI_conn
    (isPowerCatenaryIVP_one_iff.mpr hivp) hs hsub hneg
  rw [isCatenaryIVP_iff] at hivp
  have habs : ∀ x : ℝ, |x - 1| ^ (2 * (1 : ℝ)) = (x - 1) ^ 2 := fun x ↦ by
    rw [mul_one, Real.rpow_two, sq_abs]
  simpa [hivp.2.2.1, habs, Real.rpow_one] using hp

private lemma hasDerivAt_one_div_sq {r : ℝ} (hr0 : r ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ 1 / u ^ 2) (-2 / r ^ 3) r := by
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
  refine ((hasDerivAt_const r (1 : ℝ)).div hp (pow_ne_zero 2 hr0)).congr_deriv ?_
  field_simp [hr0]
  ring

private lemma hasDerivAt_const_div_id {c r : ℝ} (hr0 : r ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u) (-c / r ^ 2) r := by
  have hd := (hasDerivAt_const r c).div (hasDerivAt_id r) hr0
  refine hd.congr_deriv ?_
  simp only [id_eq]
  field_simp [hr0]
  ring

/-- Rational Bernoulli factor decomposition for $\alpha = -1$:
$-1 / (r^2 (r - 1)^{-2}) = -1 - 1 / r^2 - 2 (-1) / r + 0$ for $r \ne 0$ and $r \ne 1$, with
derivative $2 (( -1 + 1 ) r - 1) / (r^3 (r - 1)^{-1})$. -/
theorem bernoulli_factor_neg_one {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    -1 / (r ^ 2 * (r - 1) ^ (-2 : ℤ)) = -1 - 1 / r ^ 2 - 2 * (-1 : ℝ) / r + 0 ∧
      HasDerivAt (fun u : ℝ ↦ -1 - 1 / u ^ 2 - 2 * (-1 : ℝ) / u + 0)
        (2 * (((-1 : ℝ) + 1) * r - 1) / (r ^ 3 * (r - 1) ^ (-1 : ℤ))) r := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  constructor
  · rw [zpow_neg, zpow_two]
    field_simp [hr0, hsub]
    ring
  · have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (-1 : ℝ) / u) (2 / r ^ 2) r := by
      simpa [neg_mul] using hasDerivAt_const_div_id (c := 2 * (-1 : ℝ)) hr0
    refine ((((hasDerivAt_const r (-1 : ℝ)).sub (hasDerivAt_one_div_sq hr0)).sub hd2).add_const
      0).congr_deriv ?_
    rw [zpow_neg_one]
    field_simp [hr0, hsub]
    ring

/-- Rational Bernoulli factor decomposition for $\alpha = -2$:
$-1 / (r^2 (r - 1)^{-4}) = -6 - 1 / r^2 - 2 (-2) / r + (4 r - r^2)$ for $r \ne 0$ and $r \ne 1$,
with derivative $2 ((-2 + 1) r - 1) / (r^3 (r - 1)^{-3})$. -/
theorem bernoulli_factor_neg_two {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    -1 / (r ^ 2 * (r - 1) ^ (-4 : ℤ)) =
        -6 - 1 / r ^ 2 - 2 * (-2 : ℝ) / r + (4 * r - r ^ 2) ∧
      HasDerivAt (fun u : ℝ ↦ -6 - 1 / u ^ 2 - 2 * (-2 : ℝ) / u + (4 * u - u ^ 2))
        (2 * (((-2 : ℝ) + 1) * r - 1) / (r ^ 3 * (r - 1) ^ (-3 : ℤ))) r := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  constructor
  · rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hr0, hsub]
    ring
  · have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (-2 : ℝ) / u) (4 / r ^ 2) r := by
      convert hasDerivAt_const_div_id (c := 2 * (-2 : ℝ)) hr0 using 2
      norm_num
    have hd3 : HasDerivAt (fun u : ℝ ↦ 4 * u - u ^ 2) (4 - 2 * r) r := by
      have h3 := ((hasDerivAt_id r).const_mul 4).sub ((hasDerivAt_id r).pow 2)
      refine h3.congr_deriv ?_
      simp only [id_eq]
      ring
    refine ((((hasDerivAt_const r (-6 : ℝ)).sub (hasDerivAt_one_div_sq hr0)).sub hd2).add
      hd3).congr_deriv ?_
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hr0, hsub]
    ring

/-- Rational Bernoulli factor decomposition for $\alpha = -3$:
$-1 / (r^2 (r - 1)^{-6}) = -15 - 1 / r^2 - 2 (-3) / r + (20 r - 15 r^2 + 6 r^3 - r^4)$ for
$r \ne 0$ and $r \ne 1$, with derivative $2 ((-3 + 1) r - 1) / (r^3 (r - 1)^{-5})$. -/
theorem bernoulli_factor_neg_three {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    -1 / (r ^ 2 * (r - 1) ^ (-6 : ℤ)) =
        -15 - 1 / r ^ 2 - 2 * (-3 : ℝ) / r +
          (20 * r - 15 * r ^ 2 + 6 * r ^ 3 - r ^ 4) ∧
      HasDerivAt
        (fun u : ℝ ↦ -15 - 1 / u ^ 2 - 2 * (-3 : ℝ) / u +
          (20 * u - 15 * u ^ 2 + 6 * u ^ 3 - u ^ 4))
        (2 * (((-3 : ℝ) + 1) * r - 1) / (r ^ 3 * (r - 1) ^ (-5 : ℤ))) r := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  constructor
  · rw [show (-6 : ℤ) = -(6 : ℕ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hr0, hsub]
    ring
  · have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (-3 : ℝ) / u) (6 / r ^ 2) r := by
      convert hasDerivAt_const_div_id (c := 2 * (-3 : ℝ)) hr0 using 2
      norm_num
    have hd3 : HasDerivAt (fun u : ℝ ↦ 20 * u - 15 * u ^ 2 + 6 * u ^ 3 - u ^ 4)
        (20 - 30 * r + 18 * r ^ 2 - 4 * r ^ 3) r := by
      have h3 := ((((hasDerivAt_id r).const_mul 20).sub
        (((hasDerivAt_id r).pow 2).const_mul 15)).add
        (((hasDerivAt_id r).pow 3).const_mul 6)).sub
        ((hasDerivAt_id r).pow 4)
      refine h3.congr_deriv ?_
      simp only [id_eq]
      ring
    refine ((((hasDerivAt_const r (-15 : ℝ)).sub (hasDerivAt_one_div_sq hr0)).sub hd2).add
      hd3).congr_deriv ?_
    rw [show (-5 : ℤ) = -(5 : ℕ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hr0, hsub]
    ring

end Papers.arxiv_2405_12947
