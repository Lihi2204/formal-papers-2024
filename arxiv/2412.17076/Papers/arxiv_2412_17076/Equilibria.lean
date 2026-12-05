module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aymard, "Oscillating Turing
   patterns, chaos and strange attractors in a reaction-diffusion system augmented with self-
   and cross-diffusion terms", arXiv:2412.17076, https://arxiv.org/abs/2412.17076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17076.Model
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation of Equilibria, Linearization, Turing Instability, and Hopf Condition

This module formalizes Section 3.1 (`Bifurcation of equilibria`) of Aymard (`arXiv:2412.17076`),
covering stationary equilibria, homogeneous steady-state classification across the Table 1
parameter regimes, the linearized differential operator $L(\bar{u}_1, \bar{u}_2)$, the discrete
Fourier Laplacian $\Delta_N = F_N^{-1} K F_N$, Turing instability of $(0, 0)$ across all four
diffusion regimes, and the $2 \times 2$ Hopf bifurcation spectral criterion.

## Main declarations

- `IsEquilibrium`, `IsHomogeneousEquilibrium`, `isEquilibrium_const_iff`: stationary equilibria
  (`\label{equilibrium}`) and spatially homogeneous steady states.
- `isHomogeneousEquilibrium_table1Base_iff`, `unique_homogeneousEquilibrium_table1Base_of_sq_lt`,
  `exists_three_homogeneousEquilibria_table1Base_of_sq_gt`: classification of homogeneous steady
  states for `table1Base`, uniqueness of $(0, 0)$ for $C^2 < 12/5$ (including $C \in [-3/2, -1/2]$),
  and emergence of two nontrivial steady states for $C^2 > 12/5$.
- `dR1_du1`, `dR1_du2`, `dR2_du1`, `dR2_du2`, `dMu1_du1`, `dMu1_du2`, `dMu2_du1`, `dMu2_du2`,
  `linearizedOp`, `hasDerivAt_spatialRHS_fst`, `hasDerivAt_spatialRHS_snd`: Jacobian entries and
  linearized spatial operator $L(\bar{u}_1, \bar{u}_2)$ (`\label{L}`) as Gateaux derivative.
- `discreteFourierLaplacian`, `fourierSymbolMatrix`, `discreteFourierLaplacian_pow`,
  `trace_discreteFourierLaplacian`, `det_discreteFourierLaplacian`: similarity invariance of the
  discrete Fourier Laplacian $\Delta_N = F_N^{-1} K F_N$.
- `zeroDispersionMatrix`, `IsHurwitzStable2x2`, `hurwitzStable2x2_iff`,
  `turing_instability_table1Base`, `hopf_spectrum_2x2_iff`: linear dispersion matrix at $(0, 0)$,
  $2 \times 2$ Routh-Hurwitz stability, Turing instability across all four Table 1 regimes, and
  the Hopf bifurcation spectral condition.

## Source correspondence

- `spectral.tex` (`arXiv:2412.17076`, Section 3.1, equations
  `\label{equilibrium}`, `\label{steady}`, `\label{L}`, discrete Laplacian $\Delta_N$, and
  Section 3.1.3).
-/

public section

namespace Papers.arxiv_2412_17076

open Polynomial

private lemma reaction1_eq (p : ModelParams) (u1 u2 : ℝ) :
    reaction1 p u1 u2 = p.η * (u1 + p.a * u2 - p.C * u1 * u2 - u1 * u2 ^ 2) := rfl

private lemma reaction2_eq (p : ModelParams) (u1 u2 : ℝ) :
    reaction2 p u1 u2 = p.η * (p.b * u2 + p.H * u1 + p.C * u1 * u2 + u1 * u2 ^ 2) := rfl

private lemma table1Base_fields (C d11 d22 d12 : ℝ) :
    (table1Base C d11 d22 d12).η = 1 ∧ (table1Base C d11 d22 d12).a = -1 ∧
    (table1Base C d11 d22 d12).b = -3 / 2 ∧ (table1Base C d11 d22 d12).C = C ∧
    (table1Base C d11 d22 d12).H = 3 ∧ (table1Base C d11 d22 d12).d1 = 8 / 100 ∧
    (table1Base C d11 d22 d12).d2 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Stationary Equilibria and Homogeneous Steady States -/

/-- Stationary equilibrium predicate (`\label{equilibrium}`): a spatial profile $(u_1, u_2)$ is an
equilibrium of (`\label{model}`) on $\Omega = [-L_x, L_x]$ when
$\partial_{xx}\mu_i(u_1, u_2) + R_i(u_1, u_2) = 0$ for $i = 1, 2$. -/
def IsEquilibrium (p : ModelParams) (u1 u2 : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-p.Lx) p.Lx,
    deriv (deriv (fun y ↦ chemPot1 p (u1 y) (u2 y))) x +
      reaction1 p (u1 x) (u2 x) = 0) ∧
  (∀ x ∈ Set.Icc (-p.Lx) p.Lx,
    deriv (deriv (fun y ↦ chemPot2 p (u1 y) (u2 y))) x +
      reaction2 p (u1 x) (u2 x) = 0)

/-- Spatially homogeneous steady-state predicate: constants $(\bar{u}_1, \bar{u}_2)$ satisfy
$R_1(\bar{u}_1, \bar{u}_2) = 0$ and $R_2(\bar{u}_1, \bar{u}_2) = 0$. -/
def IsHomogeneousEquilibrium (p : ModelParams) (u1bar u2bar : ℝ) : Prop :=
  reaction1 p u1bar u2bar = 0 ∧ reaction2 p u1bar u2bar = 0

/-- A spatially constant profile $(x \mapsto \bar{u}_1, x \mapsto \bar{u}_2)$ is a stationary
equilibrium iff $(\bar{u}_1, \bar{u}_2)$ is a homogeneous steady state. -/
theorem isEquilibrium_const_iff (p : ModelParams) (u1bar u2bar : ℝ) :
    IsEquilibrium p (fun _ ↦ u1bar) (fun _ ↦ u2bar) ↔
      IsHomogeneousEquilibrium p u1bar u2bar := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-p.Lx) p.Lx := ⟨by linarith [p.hLx], by linarith [p.hLx]⟩
  have hd1 : ∀ x : ℝ, deriv (deriv (fun _ : ℝ ↦ chemPot1 p u1bar u2bar)) x = 0 := by
    intro x
    have h1 : deriv (fun _ : ℝ ↦ chemPot1 p u1bar u2bar) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext y; exact deriv_const y _
    rw [h1]
    exact deriv_const x 0
  have hd2 : ∀ x : ℝ, deriv (deriv (fun _ : ℝ ↦ chemPot2 p u1bar u2bar)) x = 0 := by
    intro x
    have h1 : deriv (fun _ : ℝ ↦ chemPot2 p u1bar u2bar) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext y; exact deriv_const y _
    rw [h1]
    exact deriv_const x 0
  simp only [IsEquilibrium, IsHomogeneousEquilibrium, hd1, hd2, zero_add]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0 h0_mem, h2 0 h0_mem⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ _ ↦ h1, fun _ _ ↦ h2⟩⟩

/-- The origin $(0, 0)$ is always a homogeneous steady state. -/
theorem isHomogeneousEquilibrium_zero (p : ModelParams) :
    IsHomogeneousEquilibrium p 0 0 :=
  ⟨reaction1_zero p, reaction2_zero p⟩

/-- The trivial profile $(0, 0)$ is always a stationary equilibrium. -/
theorem isEquilibrium_zero (p : ModelParams) :
    IsEquilibrium p (fun _ ↦ 0) (fun _ ↦ 0) :=
  (isEquilibrium_const_iff p 0 0).2 (isHomogeneousEquilibrium_zero p)

/-- Any time-independent periodic classical solution is a stationary equilibrium. -/
theorem isEquilibrium_of_isPeriodicClassicalSolution {p : ModelParams} {u1 u2 : ℝ → ℝ} {t0 : ℝ}
    (hsol : IsPeriodicClassicalSolution p (fun _ x ↦ u1 x) (fun _ x ↦ u2 x) t0) :
    IsEquilibrium p u1 u2 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := hsol.pde1 x hx
    simp only [deriv_const'] at h1
    exact h1.symm
  · have h2 := hsol.pde2 x hx
    simp only [deriv_const'] at h2
    exact h2.symm

/-- Exact algebraic characterization of homogeneous steady states for `table1Base C d11 d22 d12`
($\eta = 1$, $a = -1$, $b = -3/2$, $H = 3$):
$(\bar{u}_1, \bar{u}_2)$ is a homogeneous equilibrium iff $\bar{u}_1 = \frac{5}{8}\bar{u}_2$ and
$\bar{u}_2 (\bar{u}_2^2 + C \bar{u}_2 + \frac{3}{5}) = 0$. -/
theorem isHomogeneousEquilibrium_table1Base_iff (C d11 d22 d12 u1 u2 : ℝ) :
    IsHomogeneousEquilibrium (table1Base C d11 d22 d12) u1 u2 ↔
      u1 = (5 / 8 : ℝ) * u2 ∧ u2 * (u2 ^ 2 + C * u2 + 3 / 5) = 0 := by
  unfold IsHomogeneousEquilibrium
  obtain ⟨hη, ha, hb, hC, hH, _, _⟩ := table1Base_fields C d11 d22 d12
  rw [reaction1_eq, reaction2_eq, hη, ha, hb, hC, hH]
  have hr1 : 1 * (u1 + -1 * u2 - C * u1 * u2 - u1 * u2 ^ 2) =
      u1 - u2 - C * u1 * u2 - u1 * u2 ^ 2 := by ring
  have hr2 : 1 * (-3 / 2 * u2 + 3 * u1 + C * u1 * u2 + u1 * u2 ^ 2) =
      -(3 / 2 : ℝ) * u2 + 3 * u1 + C * u1 * u2 + u1 * u2 ^ 2 := by ring
  rw [hr1, hr2]
  constructor
  · rintro ⟨h1, h2⟩
    have hsum : 4 * u1 - (5 / 2 : ℝ) * u2 = 0 := by linarith
    have hu1 : u1 = (5 / 8 : ℝ) * u2 := by linarith
    rw [hu1] at h1
    have hcub : (-5 / 8 : ℝ) * (u2 * (u2 ^ 2 + C * u2 + 3 / 5)) = 0 := by linarith
    have hprod : u2 * (u2 ^ 2 + C * u2 + 3 / 5) = 0 := by linarith
    exact ⟨hu1, hprod⟩
  · rintro ⟨hu1, hprod⟩
    rw [hu1]
    constructor <;> linarith

/-- Uniqueness of the trivial homogeneous steady state $(0, 0)$ whenever $C^2 < 12 / 5$. -/
theorem unique_homogeneousEquilibrium_table1Base_of_sq_lt {C : ℝ} (hC : C ^ 2 < 12 / 5)
    (d11 d22 d12 u1 u2 : ℝ) :
    IsHomogeneousEquilibrium (table1Base C d11 d22 d12) u1 u2 ↔ u1 = 0 ∧ u2 = 0 := by
  rw [isHomogeneousEquilibrium_table1Base_iff]
  constructor
  · rintro ⟨hu1, hprod⟩
    have hquad_pos : 0 < u2 ^ 2 + C * u2 + 3 / 5 := by
      have hsq : 0 ≤ (u2 + C / 2) ^ 2 := sq_nonneg _
      nlinarith
    rcases mul_eq_zero.mp hprod with hu2 | hquad_zero
    · exact ⟨by rw [hu1, hu2, mul_zero], hu2⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num⟩

/-- Uniqueness of $(0, 0)$ across the entire Section 3.1.3 continuation interval
$C \in [-3/2, -1/2]$ (where $C^2 \le 9/4 < 12/5$) and across all four Table 1 regimes. -/
theorem unique_homogeneousEquilibrium_table1Base_of_mem_Icc {C : ℝ}
    (hC : C ∈ Set.Icc (-3 / 2 : ℝ) (-1 / 2)) (d11 d22 d12 u1 u2 : ℝ) :
    IsHomogeneousEquilibrium (table1Base C d11 d22 d12) u1 u2 ↔ u1 = 0 ∧ u2 = 0 := by
  have hsq : C ^ 2 < 12 / 5 := by
    rcases hC with ⟨hlo, hhi⟩
    nlinarith
  exact unique_homogeneousEquilibrium_table1Base_of_sq_lt hsq d11 d22 d12 u1 u2

/-- Pitchfork/saddle-node emergence of two distinct nontrivial homogeneous steady states
$((5/8) u_\pm, u_\pm)$ alongside $(0, 0)$ whenever $C^2 > 12 / 5$. -/
theorem exists_three_homogeneousEquilibria_table1Base_of_sq_gt {C : ℝ} (hC : 12 / 5 < C ^ 2)
    (d11 d22 d12 : ℝ) :
    ∃ u2p u2m : ℝ, 0 < u2p - u2m ∧ u2p ≠ 0 ∧ u2m ≠ 0 ∧
      IsHomogeneousEquilibrium (table1Base C d11 d22 d12) ((5 / 8 : ℝ) * u2p) u2p ∧
      IsHomogeneousEquilibrium (table1Base C d11 d22 d12) ((5 / 8 : ℝ) * u2m) u2m := by
  set disc : ℝ := C ^ 2 - 12 / 5
  have hdisc : 0 < disc := by dsimp [disc]; linarith
  set s : ℝ := Real.sqrt disc
  have hs_pos : 0 < s := Real.sqrt_pos.2 hdisc
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc.le
  refine ⟨(-C + s) / 2, (-C - s) / 2, by linarith, ?_, ?_, ?_, ?_⟩
  · intro hp
    have : s = C := by linarith
    have : s ^ 2 = C ^ 2 := by rw [this]
    dsimp [disc] at hs_sq
    linarith
  · intro hm
    have : s = -C := by linarith
    have : s ^ 2 = C ^ 2 := by rw [this]; ring
    dsimp [disc] at hs_sq
    linarith
  · rw [isHomogeneousEquilibrium_table1Base_iff]
    refine ⟨rfl, ?_⟩
    have hq : ((-C + s) / 2) ^ 2 + C * ((-C + s) / 2) + 3 / 5 = 0 := by
      have : ((-C + s) / 2) ^ 2 + C * ((-C + s) / 2) + 3 / 5 =
          (s ^ 2 - disc) / 4 := by dsimp [disc]; ring
      rw [this, hs_sq, sub_self, zero_div]
    rw [hq, mul_zero]
  · rw [isHomogeneousEquilibrium_table1Base_iff]
    refine ⟨rfl, ?_⟩
    have hq : ((-C - s) / 2) ^ 2 + C * ((-C - s) / 2) + 3 / 5 = 0 := by
      have : ((-C - s) / 2) ^ 2 + C * ((-C - s) / 2) + 3 / 5 =
          (s ^ 2 - disc) / 4 := by dsimp [disc]; ring
      rw [this, hs_sq, sub_self, zero_div]
    rw [hq, mul_zero]

/-- Concrete witness in the inhibitor self-diffusion regime at $C = -1.63$ ($C^2 = 2.6569 > 2.4$),
confirming nontrivial homogeneous steady states exist past $C^2 = 12/5$. -/
theorem exists_nontrivial_homogeneousEquilibrium_sdi :
    ∃ u2p u2m : ℝ, 0 < u2p - u2m ∧ u2p ≠ 0 ∧ u2m ≠ 0 ∧
      IsHomogeneousEquilibrium (paramsSelfDiffusionU2 (-163 / 100)) ((5 / 8 : ℝ) * u2p) u2p ∧
      IsHomogeneousEquilibrium (paramsSelfDiffusionU2 (-163 / 100)) ((5 / 8 : ℝ) * u2m) u2m :=
  exists_three_homogeneousEquilibria_table1Base_of_sq_gt (by norm_num) 0 (5 / 100) 0

/-! ### Linearized Operator $L(\bar{u}_1, \bar{u}_2)$ and Directional Derivative -/

/-- Partial derivative $\partial_{u_1} R_1(u_1, u_2) = \eta (1 - C u_2 - u_2^2)$. -/
def dR1_du1 (p : ModelParams) (_u1 u2 : ℝ) : ℝ :=
  p.η * (1 - p.C * u2 - u2 ^ 2)

/-- Partial derivative $\partial_{u_2} R_1(u_1, u_2) = \eta (a - C u_1 - 2 u_1 u_2)$. -/
def dR1_du2 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.η * (p.a - p.C * u1 - 2 * u1 * u2)

/-- Partial derivative $\partial_{u_1} R_2(u_1, u_2) = \eta (H + C u_2 + u_2^2)$. -/
def dR2_du1 (p : ModelParams) (_u1 u2 : ℝ) : ℝ :=
  p.η * (p.H + p.C * u2 + u2 ^ 2)

/-- Partial derivative $\partial_{u_2} R_2(u_1, u_2) = \eta (b + C u_1 + 2 u_1 u_2)$. -/
def dR2_du2 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.η * (p.b + p.C * u1 + 2 * u1 * u2)

/-- Partial derivative $\partial_{u_1} \mu_1(u_1, u_2) = d_1 + 3 d_{11} u_1^2 + d_{12} u_2^2$. -/
def dMu1_du1 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.d1 + 3 * p.d11 * u1 ^ 2 + p.d12 * u2 ^ 2

/-- Partial derivative $\partial_{u_2} \mu_1(u_1, u_2) = 2 d_{12} u_1 u_2$. -/
def dMu1_du2 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  2 * p.d12 * u1 * u2

/-- Partial derivative $\partial_{u_1} \mu_2(u_1, u_2) = 2 d_{12} u_1 u_2$. -/
def dMu2_du1 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  2 * p.d12 * u1 * u2

/-- Partial derivative $\partial_{u_2} \mu_2(u_1, u_2) = d_2 + 3 d_{22} u_2^2 + d_{12} u_1^2$. -/
def dMu2_du2 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.d2 + 3 * p.d22 * u2 ^ 2 + p.d12 * u1 ^ 2

/-- Pointwise Gateaux derivative of $R_1$ at $(u_1, u_2)$ in direction
$(\delta u_1, \delta u_2)$. -/
theorem hasDerivAt_reaction1_gateaux (p : ModelParams) (u1 u2 du1 du2 : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ reaction1 p (u1 + ε * du1) (u2 + ε * du2))
      (dR1_du1 p u1 u2 * du1 + dR1_du2 p u1 u2 * du2) 0 := by
  let q1 := dR1_du1 p u1 u2 * du1 + dR1_du2 p u1 u2 * du2
  let q2 := -p.η * (p.C * du1 * du2 + 2 * u2 * du1 * du2 + u1 * du2 ^ 2)
  let q3 := -p.η * du1 * du2 ^ 2
  have heq : (fun ε : ℝ ↦ reaction1 p (u1 + ε * du1) (u2 + ε * du2)) =
      fun ε : ℝ ↦ reaction1 p u1 u2 + ε * q1 + ε ^ 2 * q2 + ε ^ 3 * q3 := by
    ext ε
    dsimp only [q1, q2, q3]
    rw [reaction1_eq, reaction1_eq]
    unfold dR1_du1 dR1_du2
    ring
  rw [heq]
  have hd : HasDerivAt (fun ε : ℝ ↦ reaction1 p u1 u2 + ε * q1 + ε ^ 2 * q2 + ε ^ 3 * q3)
      (0 + 1 * q1 + (2 * (0 : ℝ) ^ 1) * q2 + (3 * (0 : ℝ) ^ 2) * q3) 0 :=
    (((hasDerivAt_const 0 (reaction1 p u1 u2)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const q1)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const q2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).mul_const q3)
  simpa using hd

/-- Pointwise Gateaux derivative of $R_2$ at $(u_1, u_2)$ in direction
$(\delta u_1, \delta u_2)$. -/
theorem hasDerivAt_reaction2_gateaux (p : ModelParams) (u1 u2 du1 du2 : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ reaction2 p (u1 + ε * du1) (u2 + ε * du2))
      (dR2_du1 p u1 u2 * du1 + dR2_du2 p u1 u2 * du2) 0 := by
  let q1 := dR2_du1 p u1 u2 * du1 + dR2_du2 p u1 u2 * du2
  let q2 := p.η * (p.C * du1 * du2 + 2 * u2 * du1 * du2 + u1 * du2 ^ 2)
  let q3 := p.η * du1 * du2 ^ 2
  have heq : (fun ε : ℝ ↦ reaction2 p (u1 + ε * du1) (u2 + ε * du2)) =
      fun ε : ℝ ↦ reaction2 p u1 u2 + ε * q1 + ε ^ 2 * q2 + ε ^ 3 * q3 := by
    ext ε
    dsimp only [q1, q2, q3]
    rw [reaction2_eq, reaction2_eq]
    unfold dR2_du1 dR2_du2
    ring
  rw [heq]
  have hd : HasDerivAt (fun ε : ℝ ↦ reaction2 p u1 u2 + ε * q1 + ε ^ 2 * q2 + ε ^ 3 * q3)
      (0 + 1 * q1 + (2 * (0 : ℝ) ^ 1) * q2 + (3 * (0 : ℝ) ^ 2) * q3) 0 :=
    (((hasDerivAt_const 0 (reaction2 p u1 u2)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const q1)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const q2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).mul_const q3)
  simpa using hd

/-- Linearized spatial differential operator $L(\bar{u}_1, \bar{u}_2)$ (`\label{L}`, eq. 411)
acting on a perturbation $(\delta u_1, \delta u_2)$ in one dimension ($\Delta = \partial_{xx}$). -/
noncomputable def linearizedOp (p : ModelParams) (u1bar u2bar du1 du2 : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦
    dR1_du1 p (u1bar x) (u2bar x) * du1 x +
      deriv (deriv (fun y ↦ dMu1_du1 p (u1bar y) (u2bar y) * du1 y)) x +
    dR1_du2 p (u1bar x) (u2bar x) * du2 x +
      deriv (deriv (fun y ↦ dMu1_du2 p (u1bar y) (u2bar y) * du2 y)) x,
   fun x ↦
    dR2_du1 p (u1bar x) (u2bar x) * du1 x +
      deriv (deriv (fun y ↦ dMu2_du1 p (u1bar y) (u2bar y) * du1 y)) x +
    dR2_du2 p (u1bar x) (u2bar x) * du2 x +
      deriv (deriv (fun y ↦ dMu2_du2 p (u1bar y) (u2bar y) * du2 y)) x)

private def Diff3 (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Differentiable ℝ (deriv (deriv f))

private lemma diff3_const (c : ℝ) : Diff3 (fun _ : ℝ ↦ c) := by
  have h1 : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := by ext y; exact deriv_const y c
  have h2 : deriv (deriv (fun _ : ℝ ↦ c)) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [h1]; ext y; exact deriv_const y 0
  exact ⟨differentiable_const c, by rw [h1]; exact differentiable_const 0,
    by rw [h2]; exact differentiable_const 0⟩

private lemma diff3_add {f g : ℝ → ℝ} (hf : Diff3 f) (hg : Diff3 g) :
    Diff3 (fun y ↦ f y + g y) := by
  have h1 : deriv (fun y ↦ f y + g y) = fun y ↦ deriv f y + deriv g y := by
    ext y; exact deriv_add (hf.1 y) (hg.1 y)
  have h2 : deriv (deriv (fun y ↦ f y + g y)) =
      fun y ↦ deriv (deriv f) y + deriv (deriv g) y := by
    rw [h1]; ext y; exact deriv_add (hf.2.1 y) (hg.2.1 y)
  exact ⟨hf.1.add hg.1, by rw [h1]; exact hf.2.1.add hg.2.1,
    by rw [h2]; exact hf.2.2.add hg.2.2⟩

private lemma diff3_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : Diff3 f) :
    Diff3 (fun y ↦ c * f y) := by
  have h1 : deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y := by
    ext y; exact deriv_const_mul c (hf.1 y)
  have h2 : deriv (deriv (fun y ↦ c * f y)) = fun y ↦ c * deriv (deriv f) y := by
    rw [h1]; ext y; exact deriv_const_mul c (hf.2.1 y)
  exact ⟨hf.1.const_mul c, by rw [h1]; exact hf.2.1.const_mul c,
    by rw [h2]; exact hf.2.2.const_mul c⟩

private lemma diff3_mul {f g : ℝ → ℝ} (hf : Diff3 f) (hg : Diff3 g) :
    Diff3 (fun y ↦ f y * g y) := by
  have h1 : deriv (fun y ↦ f y * g y) = fun y ↦ deriv f y * g y + f y * deriv g y := by
    ext y; exact deriv_mul (hf.1 y) (hg.1 y)
  have h1d : Differentiable ℝ (fun y ↦ deriv f y * g y + f y * deriv g y) :=
    (hf.2.1.mul hg.1).add (hf.1.mul hg.2.1)
  have h2 : deriv (deriv (fun y ↦ f y * g y)) =
      fun y ↦ (deriv (deriv f) y * g y + deriv f y * deriv g y) +
        (deriv f y * deriv g y + f y * deriv (deriv g) y) := by
    rw [h1]
    ext y
    have hadd := deriv_add ((hf.2.1 y).mul (hg.1 y)) ((hf.1 y).mul (hg.2.1 y))
    exact hadd.trans (by rw [deriv_mul (hf.2.1 y) (hg.1 y), deriv_mul (hf.1 y) (hg.2.1 y)])
  have h2d : Differentiable ℝ (fun y ↦ (deriv (deriv f) y * g y + deriv f y * deriv g y) +
      (deriv f y * deriv g y + f y * deriv (deriv g) y)) :=
    ((hf.2.2.mul hg.1).add (hf.2.1.mul hg.2.1)).add
      ((hf.2.1.mul hg.2.1).add (hf.1.mul hg.2.2))
  exact ⟨hf.1.mul hg.1, by rw [h1]; exact h1d, by rw [h2]; exact h2d⟩

private lemma deriv_second_add {f g : ℝ → ℝ} (hf : Diff3 f) (hg : Diff3 g) (x : ℝ) :
    deriv (deriv (fun y ↦ f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have h1 : deriv (fun y ↦ f y + g y) = fun y ↦ deriv f y + deriv g y := by
    ext y; exact deriv_add (hf.1 y) (hg.1 y)
  rw [h1]
  exact deriv_add (hf.2.1 x) (hg.2.1 x)

private lemma deriv_second_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : Diff3 f) (x : ℝ) :
    deriv (deriv (fun y ↦ c * f y)) x = c * deriv (deriv f) x := by
  have h1 : deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y := by
    ext y; exact deriv_const_mul c (hf.1 y)
  rw [h1]
  exact deriv_const_mul c (hf.2.1 x)

private lemma hasDerivAt_deriv2_cubic {f0 f1 f2 f3 : ℝ → ℝ}
    (h0 : Diff3 f0) (h1 : Diff3 f1) (h2 : Diff3 f2) (h3 : Diff3 f3) (x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
      deriv (deriv (fun y ↦ ((f0 y + ε * f1 y) + ε ^ 2 * f2 y) + ε ^ 3 * f3 y)) x)
      (deriv (deriv f1) x) 0 := by
  have hexp : (fun ε : ℝ ↦
      deriv (deriv (fun y ↦ ((f0 y + ε * f1 y) + ε ^ 2 * f2 y) + ε ^ 3 * f3 y)) x) =
      fun ε : ℝ ↦ deriv (deriv f0) x + ε * deriv (deriv f1) x +
        ε ^ 2 * deriv (deriv f2) x + ε ^ 3 * deriv (deriv f3) x := by
    ext ε
    have s1 := diff3_add h0 (diff3_const_mul ε h1)
    have s2 := diff3_add s1 (diff3_const_mul (ε ^ 2) h2)
    rw [deriv_second_add s2 (diff3_const_mul (ε ^ 3) h3) x,
      deriv_second_add s1 (diff3_const_mul (ε ^ 2) h2) x,
      deriv_second_add h0 (diff3_const_mul ε h1) x,
      deriv_second_const_mul ε h1 x,
      deriv_second_const_mul (ε ^ 2) h2 x,
      deriv_second_const_mul (ε ^ 3) h3 x]
  rw [hexp]
  have hd : HasDerivAt (fun ε : ℝ ↦ deriv (deriv f0) x + ε * deriv (deriv f1) x +
      ε ^ 2 * deriv (deriv f2) x + ε ^ 3 * deriv (deriv f3) x)
      (0 + 1 * deriv (deriv f1) x +
        (2 * (0 : ℝ) ^ 1) * deriv (deriv f2) x +
        (3 * (0 : ℝ) ^ 2) * deriv (deriv f3) x) 0 :=
    (((hasDerivAt_const 0 _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).mul_const _)
  simpa using hd

private lemma hasDerivAt_chemPot_deriv2 (d1 d11 d12 : ℝ) {u1bar u2bar du1 du2 : ℝ → ℝ}
    (hu1 : Diff3 u1bar) (hu2 : Diff3 u2bar) (hd1 : Diff3 du1) (hd2 : Diff3 du2) (x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
      deriv (deriv (fun y ↦
        d1 * (u1bar y + ε * du1 y) + d11 * (u1bar y + ε * du1 y) ^ 3 +
          d12 * (u2bar y + ε * du2 y) ^ 2 * (u1bar y + ε * du1 y))) x)
      (deriv (deriv (fun y ↦ (d1 + 3 * d11 * u1bar y ^ 2 + d12 * u2bar y ^ 2) * du1 y)) x +
        deriv (deriv (fun y ↦ (2 * d12 * u1bar y * u2bar y) * du2 y)) x) 0 := by
  let a1 : ℝ → ℝ := fun y ↦ (d1 + 3 * d11 * u1bar y ^ 2 + d12 * u2bar y ^ 2) * du1 y
  let a2 : ℝ → ℝ := fun y ↦ (2 * d12 * u1bar y * u2bar y) * du2 y
  let f0 : ℝ → ℝ := fun y ↦
    d1 * u1bar y + d11 * (u1bar y * (u1bar y * u1bar y)) +
      d12 * (u2bar y * u2bar y * u1bar y)
  let f1 : ℝ → ℝ := fun y ↦ a1 y + a2 y
  let f2 : ℝ → ℝ := fun y ↦
    3 * d11 * (u1bar y * (du1 y * du1 y)) +
      d12 * (u1bar y * (du2 y * du2 y) + 2 * (u2bar y * (du1 y * du2 y)))
  let f3 : ℝ → ℝ := fun y ↦
    d11 * (du1 y * (du1 y * du1 y)) + d12 * (du1 y * (du2 y * du2 y))
  have ha1 : Diff3 a1 := by
    have heq : a1 = fun y ↦
        ((d1 * du1 y + 3 * d11 * (u1bar y * u1bar y * du1 y)) +
          d12 * (u2bar y * u2bar y * du1 y)) := by
      ext y; dsimp only [a1]; ring
    rw [heq]
    exact diff3_add
      (diff3_add (diff3_const_mul d1 hd1)
        (diff3_const_mul (3 * d11) (diff3_mul (diff3_mul hu1 hu1) hd1)))
      (diff3_const_mul d12 (diff3_mul (diff3_mul hu2 hu2) hd1))
  have ha2 : Diff3 a2 := by
    have heq : a2 = fun y ↦ 2 * d12 * (u1bar y * u2bar y * du2 y) := by
      ext y; dsimp only [a2]; ring
    rw [heq]
    exact diff3_const_mul (2 * d12) (diff3_mul (diff3_mul hu1 hu2) hd2)
  have hf0 : Diff3 f0 :=
    diff3_add
      (diff3_add (diff3_const_mul d1 hu1)
        (diff3_const_mul d11 (diff3_mul hu1 (diff3_mul hu1 hu1))))
      (diff3_const_mul d12 (diff3_mul (diff3_mul hu2 hu2) hu1))
  have hf1 : Diff3 f1 := diff3_add ha1 ha2
  have hf2 : Diff3 f2 :=
    diff3_add
      (diff3_const_mul (3 * d11) (diff3_mul hu1 (diff3_mul hd1 hd1)))
      (diff3_const_mul d12 (diff3_add (diff3_mul hu1 (diff3_mul hd2 hd2))
        (diff3_const_mul 2 (diff3_mul hu2 (diff3_mul hd1 hd2)))))
  have hf3 : Diff3 f3 :=
    diff3_add
      (diff3_const_mul d11 (diff3_mul hd1 (diff3_mul hd1 hd1)))
      (diff3_const_mul d12 (diff3_mul hd1 (diff3_mul hd2 hd2)))
  have hpoly : (fun ε : ℝ ↦
      deriv (deriv (fun y ↦
        d1 * (u1bar y + ε * du1 y) + d11 * (u1bar y + ε * du1 y) ^ 3 +
          d12 * (u2bar y + ε * du2 y) ^ 2 * (u1bar y + ε * du1 y))) x) =
      fun ε : ℝ ↦
        deriv (deriv (fun y ↦ ((f0 y + ε * f1 y) + ε ^ 2 * f2 y) + ε ^ 3 * f3 y)) x := by
    ext ε
    congr 2
    ext y
    dsimp only [f0, f1, a1, a2, f2, f3]
    ring
  rw [hpoly]
  have hd := hasDerivAt_deriv2_cubic hf0 hf1 hf2 hf3 x
  have hsplit : deriv (deriv f1) x = deriv (deriv a1) x + deriv (deriv a2) x :=
    deriv_second_add ha1 ha2 x
  rwa [hsplit] at hd

/-- Gateaux directional derivative of the first spatial PDE right-hand side
$\partial_{xx}\mu_1(u_1, u_2) + R_1(u_1, u_2)$ at $(\bar{u}_1, \bar{u}_2)$ in direction
$(\delta u_1, \delta u_2)$ equals the first component of
$L(\bar{u}_1, \bar{u}_2)(\delta u_1, \delta u_2)$. -/
theorem hasDerivAt_spatialRHS_fst (p : ModelParams) {u1bar u2bar du1 du2 : ℝ → ℝ}
    (hu1_0 : Differentiable ℝ u1bar) (hu1_1 : Differentiable ℝ (deriv u1bar))
    (hu1_2 : Differentiable ℝ (deriv (deriv u1bar)))
    (hu2_0 : Differentiable ℝ u2bar) (hu2_1 : Differentiable ℝ (deriv u2bar))
    (hu2_2 : Differentiable ℝ (deriv (deriv u2bar)))
    (hd1_0 : Differentiable ℝ du1) (hd1_1 : Differentiable ℝ (deriv du1))
    (hd1_2 : Differentiable ℝ (deriv (deriv du1)))
    (hd2_0 : Differentiable ℝ du2) (hd2_1 : Differentiable ℝ (deriv du2))
    (hd2_2 : Differentiable ℝ (deriv (deriv du2))) (x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
      deriv (deriv (fun y ↦ chemPot1 p (u1bar y + ε * du1 y) (u2bar y + ε * du2 y))) x +
        reaction1 p (u1bar x + ε * du1 x) (u2bar x + ε * du2 x))
      ((linearizedOp p u1bar u2bar du1 du2).1 x) 0 := by
  have hd := (hasDerivAt_chemPot_deriv2 p.d1 p.d11 p.d12
    ⟨hu1_0, hu1_1, hu1_2⟩ ⟨hu2_0, hu2_1, hu2_2⟩
    ⟨hd1_0, hd1_1, hd1_2⟩ ⟨hd2_0, hd2_1, hd2_2⟩ x).add
    (hasDerivAt_reaction1_gateaux p (u1bar x) (u2bar x) (du1 x) (du2 x))
  have hval :
      (deriv (deriv (fun y ↦
        (p.d1 + 3 * p.d11 * u1bar y ^ 2 + p.d12 * u2bar y ^ 2) * du1 y)) x +
        deriv (deriv (fun y ↦ (2 * p.d12 * u1bar y * u2bar y) * du2 y)) x) +
        (dR1_du1 p (u1bar x) (u2bar x) * du1 x + dR1_du2 p (u1bar x) (u2bar x) * du2 x) =
      (linearizedOp p u1bar u2bar du1 du2).1 x := by
    dsimp only [linearizedOp, dMu1_du1, dMu1_du2]
    ring
  rwa [hval] at hd

/-- Gateaux directional derivative of the second spatial PDE right-hand side
$\partial_{xx}\mu_2(u_1, u_2) + R_2(u_1, u_2)$ at $(\bar{u}_1, \bar{u}_2)$ in direction
$(\delta u_1, \delta u_2)$ equals the second component of
$L(\bar{u}_1, \bar{u}_2)(\delta u_1, \delta u_2)$. -/
theorem hasDerivAt_spatialRHS_snd (p : ModelParams) {u1bar u2bar du1 du2 : ℝ → ℝ}
    (hu1_0 : Differentiable ℝ u1bar) (hu1_1 : Differentiable ℝ (deriv u1bar))
    (hu1_2 : Differentiable ℝ (deriv (deriv u1bar)))
    (hu2_0 : Differentiable ℝ u2bar) (hu2_1 : Differentiable ℝ (deriv u2bar))
    (hu2_2 : Differentiable ℝ (deriv (deriv u2bar)))
    (hd1_0 : Differentiable ℝ du1) (hd1_1 : Differentiable ℝ (deriv du1))
    (hd1_2 : Differentiable ℝ (deriv (deriv du1)))
    (hd2_0 : Differentiable ℝ du2) (hd2_1 : Differentiable ℝ (deriv du2))
    (hd2_2 : Differentiable ℝ (deriv (deriv du2))) (x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
      deriv (deriv (fun y ↦ chemPot2 p (u1bar y + ε * du1 y) (u2bar y + ε * du2 y))) x +
        reaction2 p (u1bar x + ε * du1 x) (u2bar x + ε * du2 x))
      ((linearizedOp p u1bar u2bar du1 du2).2 x) 0 := by
  have hd := (hasDerivAt_chemPot_deriv2 p.d2 p.d22 p.d12
    ⟨hu2_0, hu2_1, hu2_2⟩ ⟨hu1_0, hu1_1, hu1_2⟩
    ⟨hd2_0, hd2_1, hd2_2⟩ ⟨hd1_0, hd1_1, hd1_2⟩ x).add
    (hasDerivAt_reaction2_gateaux p (u1bar x) (u2bar x) (du1 x) (du2 x))
  have hval :
      (deriv (deriv (fun y ↦
        (p.d2 + 3 * p.d22 * u2bar y ^ 2 + p.d12 * u1bar y ^ 2) * du2 y)) x +
        deriv (deriv (fun y ↦ (2 * p.d12 * u2bar y * u1bar y) * du1 y)) x) +
        (dR2_du1 p (u1bar x) (u2bar x) * du1 x + dR2_du2 p (u1bar x) (u2bar x) * du2 x) =
      (linearizedOp p u1bar u2bar du1 du2).2 x := by
    have hcomm : (fun y ↦ (2 * p.d12 * u2bar y * u1bar y) * du1 y) =
        fun y ↦ (2 * p.d12 * u1bar y * u2bar y) * du1 y := by
      ext y; ring
    rw [hcomm]
    dsimp only [linearizedOp, dMu2_du1, dMu2_du2]
    ring
  rw [hval] at hd
  convert hd using 1
  ext ε
  congr 3

/-! ### Discrete Fourier Laplacian $\Delta_N = F_N^{-1} K F_N$ -/

/-- Discrete Fourier Laplacian $\Delta_N = F_N^{-1} K F_N$ (eq. 429). -/
noncomputable def discreteFourierLaplacian {N : ℕ}
    (FN K : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  FN⁻¹ * K * FN

/-- Diagonal Fourier symbol matrix $K$ with $K_{mm} = k_m^2$ and $K_{mn} = 0$ for $m \ne n$
(eq. 431). -/
def fourierSymbolMatrix {N : ℕ} (k : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun m ↦ k m ^ 2

/-- Similarity intertwining identity $F_N \Delta_N = K F_N$ when $F_N$ is nonsingular. -/
theorem discreteFourierLaplacian_mul_right {N : ℕ} {FN K : Matrix (Fin N) (Fin N) ℂ}
    (hFN : IsUnit FN.det) :
    FN * discreteFourierLaplacian FN K = K * FN := by
  unfold discreteFourierLaplacian
  calc
    FN * (FN⁻¹ * K * FN) = (FN * (FN⁻¹ * K)) * FN := by simp only [Matrix.mul_assoc]
    _ = K * FN := by rw [Matrix.mul_nonsing_inv_cancel_left (A := FN) K hFN]

/-- Power preservation $\Delta_N^m = F_N^{-1} K^m F_N$ when $F_N$ is nonsingular. -/
theorem discreteFourierLaplacian_pow {N : ℕ} {FN K : Matrix (Fin N) (Fin N) ℂ}
    (hFN : IsUnit FN.det) (m : ℕ) :
    discreteFourierLaplacian FN K ^ m = discreteFourierLaplacian FN (K ^ m) := by
  induction m with
  | zero =>
    unfold discreteFourierLaplacian
    simp only [pow_zero, Matrix.mul_one, Matrix.nonsing_inv_mul _ hFN]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    unfold discreteFourierLaplacian
    calc
      (FN⁻¹ * K ^ m * FN) * (FN⁻¹ * K * FN) =
          FN⁻¹ * (K ^ m * (FN * (FN⁻¹ * K))) * FN := by simp only [Matrix.mul_assoc]
      _ = FN⁻¹ * (K ^ m * K) * FN := by
          rw [Matrix.mul_nonsing_inv_cancel_left (A := FN) K hFN]

/-- Trace invariance $\mathrm{tr}(\Delta_N) = \mathrm{tr}(K)$ when $F_N$ is nonsingular. -/
theorem trace_discreteFourierLaplacian {N : ℕ} {FN K : Matrix (Fin N) (Fin N) ℂ}
    (hFN : IsUnit FN.det) :
    Matrix.trace (discreteFourierLaplacian FN K) = Matrix.trace K := by
  unfold discreteFourierLaplacian
  rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hFN, Matrix.one_mul]

/-- Determinant invariance $\det(\Delta_N) = \det(K)$ when $F_N$ is nonsingular. -/
theorem det_discreteFourierLaplacian {N : ℕ} {FN K : Matrix (Fin N) (Fin N) ℂ}
    (hFN : IsUnit FN.det) :
    Matrix.det (discreteFourierLaplacian FN K) = Matrix.det K := by
  unfold discreteFourierLaplacian
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    FN⁻¹.det * K.det * FN.det = (FN⁻¹.det * FN.det) * K.det := by ring
    _ = K.det := by rw [Matrix.det_nonsing_inv_mul_det (A := FN) hFN, one_mul]

/-- Characteristic polynomial invariance $\chi_{\Delta_N} = \chi_K$ when $F_N$ is nonsingular. -/
theorem charpoly_discreteFourierLaplacian {N : ℕ} {FN K : Matrix (Fin N) (Fin N) ℂ}
    (hFN : IsUnit FN.det) :
    (discreteFourierLaplacian FN K).charpoly = K.charpoly := by
  refine (Matrix.charpoly_eq_of_mul_eq_mul hFN.ne_zero ?_).symm
  exact (discreteFourierLaplacian_mul_right hFN).symm

/-- Trace of $\Delta_N$ with diagonal symbol $K_{mm} = k_m^2$ equals $\sum_m k_m^2$. -/
theorem trace_discreteFourierLaplacian_fourierSymbol {N : ℕ}
    {FN : Matrix (Fin N) (Fin N) ℂ} (hFN : IsUnit FN.det) (k : Fin N → ℂ) :
    Matrix.trace (discreteFourierLaplacian FN (fourierSymbolMatrix k)) = ∑ m, k m ^ 2 := by
  rw [trace_discreteFourierLaplacian hFN, fourierSymbolMatrix, Matrix.trace_diagonal]

/-- Determinant of $\Delta_N$ with diagonal symbol $K_{mm} = k_m^2$ equals $\prod_m k_m^2$. -/
theorem det_discreteFourierLaplacian_fourierSymbol {N : ℕ}
    {FN : Matrix (Fin N) (Fin N) ℂ} (hFN : IsUnit FN.det) (k : Fin N → ℂ) :
    Matrix.det (discreteFourierLaplacian FN (fourierSymbolMatrix k)) = ∏ m, k m ^ 2 := by
  rw [det_discreteFourierLaplacian hFN, fourierSymbolMatrix, Matrix.det_diagonal]

/-! ### Dispersion Matrix at $(0, 0)$, Hurwitz Stability, Turing Instability, and Hopf Condition -/

/-- Fourier-mode dispersion matrix $M(p, \kappa)$ at the homogeneous steady state $(0, 0)$ for
squared wavenumber $\kappa = k^2 \ge 0$, with entries
$(\eta - d_1\kappa, \eta a; \eta H, \eta b - d_2\kappa)$. -/
def zeroDispersionMatrix (p : ModelParams) (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.η - p.d1 * κ, p.η * p.a; p.η * p.H, p.η * p.b - p.d2 * κ]

/-- Trace of the dispersion matrix $M(p, \kappa)$ at $(0, 0)$. -/
theorem trace_zeroDispersionMatrix (p : ModelParams) (κ : ℝ) :
    Matrix.trace (zeroDispersionMatrix p κ) = p.η * (1 + p.b) - (p.d1 + p.d2) * κ := by
  rw [zeroDispersionMatrix, Matrix.trace_fin_two_of]
  ring

private lemma det_fin_two_of (a b c d : ℝ) :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ 0, Fin.sum_univ_two, Matrix.adjugate_fin_two_of]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Determinant of the dispersion matrix $M(p, \kappa)$ at $(0, 0)$. -/
theorem det_zeroDispersionMatrix (p : ModelParams) (κ : ℝ) :
    Matrix.det (zeroDispersionMatrix p κ) =
      (p.η - p.d1 * κ) * (p.η * p.b - p.d2 * κ) - (p.η * p.a) * (p.η * p.H) := by
  rw [zeroDispersionMatrix, det_fin_two_of]

/-- Action of the linearized operator $L(0, 0)$ on a Fourier cosine mode
$(\delta u_1(x), \delta u_2(x)) = (v_1 \cos(k x), v_2 \cos(k x))$ reduces to multiplication by
$M(p, k^2)$. -/
theorem linearizedOp_zero_cos_mode (p : ModelParams) (k v1 v2 x : ℝ) :
    (linearizedOp p (fun _ ↦ 0) (fun _ ↦ 0)
      (fun y ↦ v1 * Real.cos (k * y)) (fun y ↦ v2 * Real.cos (k * y))).1 x =
      (zeroDispersionMatrix p (k ^ 2)).mulVec ![v1, v2] 0 * Real.cos (k * x) ∧
    (linearizedOp p (fun _ ↦ 0) (fun _ ↦ 0)
      (fun y ↦ v1 * Real.cos (k * y)) (fun y ↦ v2 * Real.cos (k * y))).2 x =
      (zeroDispersionMatrix p (k ^ 2)).mulVec ![v1, v2] 1 * Real.cos (k * x) := by
  have hcos1 : ∀ c : ℝ, deriv (fun y : ℝ ↦ c * Real.cos (k * y)) =
      fun y : ℝ ↦ -(c * k) * Real.sin (k * y) := by
    intro c
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ c * Real.cos (k * z))
        (c * (-Real.sin (k * y) * (k * 1))) y :=
      (Real.hasDerivAt_cos (k * y)).comp y ((hasDerivAt_id y).const_mul k) |>.const_mul c
    convert hd.deriv using 1
    ring
  have hcos2 : ∀ c : ℝ, deriv (deriv (fun y : ℝ ↦ c * Real.cos (k * y))) =
      fun y : ℝ ↦ -(c * k ^ 2) * Real.cos (k * y) := by
    intro c
    rw [hcos1 c]
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ -(c * k) * Real.sin (k * z))
        (-(c * k) * (Real.cos (k * y) * (k * 1))) y :=
      (Real.hasDerivAt_sin (k * y)).comp y ((hasDerivAt_id y).const_mul k) |>.const_mul _
    convert hd.deriv using 1
    ring
  have hmu11 : (fun y : ℝ ↦ dMu1_du1 p 0 0 * (v1 * Real.cos (k * y))) =
      fun y : ℝ ↦ (p.d1 * v1) * Real.cos (k * y) := by
    ext y; dsimp only [dMu1_du1]; ring
  have hmu12 : (fun y : ℝ ↦ dMu1_du2 p 0 0 * (v2 * Real.cos (k * y))) =
      fun y : ℝ ↦ 0 := by
    ext y; dsimp only [dMu1_du2]; ring
  have hmu21 : (fun y : ℝ ↦ dMu2_du1 p 0 0 * (v1 * Real.cos (k * y))) =
      fun y : ℝ ↦ 0 := by
    ext y; dsimp only [dMu2_du1]; ring
  have hmu22 : (fun y : ℝ ↦ dMu2_du2 p 0 0 * (v2 * Real.cos (k * y))) =
      fun y : ℝ ↦ (p.d2 * v2) * Real.cos (k * y) := by
    ext y; dsimp only [dMu2_du2]; ring
  have hd0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) x = 0 := by
    have h0' : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext y; exact deriv_const y 0
    rw [h0']
    exact deriv_const x 0
  dsimp only [linearizedOp]
  rw [hmu11, hmu12, hmu21, hmu22, hcos2 (p.d1 * v1), hcos2 (p.d2 * v2), hd0]
  dsimp only [dR1_du1, dR1_du2, dR2_du1, dR2_du2, zeroDispersionMatrix]
  simp only [Matrix.mulVec, Matrix.vec2_dotProduct, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- Hurwitz stability predicate for a $2 \times 2$ real matrix: every complex eigenvalue (root of
`A.charpoly`) has strictly negative real part. -/
def IsHurwitzStable2x2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re < 0

private lemma aeval_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly =
      z ^ 2 - ↑(Matrix.trace A) * z + ↑(Matrix.det A) := by
  have hcp : A.charpoly = X ^ 2 - C (Matrix.trace A) * X + C (Matrix.det A) := by
    rw [Matrix.charpoly, Matrix.det_eq_sum_mul_adjugate_row _ 0, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.det_eq_sum_mul_adjugate_row (α := ℝ) A 0, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne A 0 1 (by decide),
      Matrix.charmatrix_apply_ne A 1 0 (by decide),
      Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_neg, map_mul]
    ring
  rw [hcp]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  rfl

private lemma aeval_charpoly_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔
      z.re ^ 2 - z.im ^ 2 - Matrix.trace A * z.re + Matrix.det A = 0 ∧
      z.im * (2 * z.re - Matrix.trace A) = 0 := by
  rw [aeval_charpoly_fin_two, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Routh-Hurwitz criterion for $2 \times 2$ real matrices: all complex roots of `A.charpoly` have
strictly negative real part iff $\mathrm{tr}(A) < 0$ and $\det(A) > 0$. -/
theorem hurwitzStable2x2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHurwitzStable2x2 A ↔ Matrix.trace A < 0 ∧ 0 < Matrix.det A := by
  set T : ℝ := Matrix.trace A
  set D : ℝ := Matrix.det A
  constructor
  · intro hstab
    set disc : ℝ := T ^ 2 - 4 * D
    by_cases hdisc : 0 ≤ disc
    · set s : ℝ := Real.sqrt disc
      have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc
      set r1 : ℝ := (T + s) / 2
      set r2 : ℝ := (T - s) / 2
      have hz1 : Polynomial.aeval (r1 : ℂ) A.charpoly = 0 := by
        rw [aeval_charpoly_fin_two_iff]
        refine ⟨?_, by simp⟩
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        have : r1 ^ 2 - 0 ^ 2 - T * r1 + D = (s ^ 2 - disc) / 4 := by
          dsimp only [r1, disc]; ring
        rw [this, hs_sq, sub_self, zero_div]
      have hz2 : Polynomial.aeval (r2 : ℂ) A.charpoly = 0 := by
        rw [aeval_charpoly_fin_two_iff]
        refine ⟨?_, by simp⟩
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        have : r2 ^ 2 - 0 ^ 2 - T * r2 + D = (s ^ 2 - disc) / 4 := by
          dsimp only [r2, disc]; ring
        rw [this, hs_sq, sub_self, zero_div]
      have hr1 : r1 < 0 := by simpa using hstab (r1 : ℂ) hz1
      have hr2 : r2 < 0 := by simpa using hstab (r2 : ℂ) hz2
      have hT : T < 0 := by dsimp only [r1, r2] at hr1 hr2; linarith
      have hD_eq : D = r1 * r2 := by
        have : r1 * r2 = (T ^ 2 - s ^ 2) / 4 := by dsimp only [r1, r2]; ring
        rw [this, hs_sq]
        dsimp only [disc]; ring
      exact ⟨hT, by rw [hD_eq]; exact mul_pos_of_neg_of_neg hr1 hr2⟩
    · push Not at hdisc
      have hpos : 0 < 4 * D - T ^ 2 := by dsimp only [disc] at hdisc; linarith
      set ω : ℝ := Real.sqrt (4 * D - T ^ 2) / 2
      have hω_sq : ω ^ 2 = D - T ^ 2 / 4 := by
        have hsq : Real.sqrt (4 * D - T ^ 2) ^ 2 = 4 * D - T ^ 2 := Real.sq_sqrt hpos.le
        have : ω ^ 2 = Real.sqrt (4 * D - T ^ 2) ^ 2 / 4 := by dsimp only [ω]; ring
        rw [this, hsq]; ring
      let z : ℂ := ⟨T / 2, ω⟩
      have hz : Polynomial.aeval z A.charpoly = 0 := by
        rw [aeval_charpoly_fin_two_iff]
        dsimp only [z]
        refine ⟨?_, by ring⟩
        have : (T / 2) ^ 2 - ω ^ 2 - T * (T / 2) + D = (D - T ^ 2 / 4) - ω ^ 2 := by ring
        rw [this, hω_sq, sub_self]
      have hT2 : T / 2 < 0 := hstab z hz
      have hT : T < 0 := by linarith
      have hD : 0 < D := by nlinarith [sq_nonneg T]
      exact ⟨hT, hD⟩
  · rintro ⟨hT, hD⟩ z hz
    rw [aeval_charpoly_fin_two_iff] at hz
    rcases hz with ⟨hre, him⟩
    rcases mul_eq_zero.mp him with hy | hx
    · rw [hy] at hre
      by_contra hnot
      push Not at hnot
      nlinarith
    · linarith

/-- Turing instability of the homogeneous equilibrium $(0, 0)$ across all four Table 1 diffusion
regimes (`table1Base C d11 d22 d12`):
1. For spatially homogeneous perturbations ($\kappa = 0$), $\mathrm{tr}\,M = -1/2 < 0$ and
   $\det M = 3/2 > 0$, so $(0, 0)$ is linearly asymptotically stable.
2. For the third spatial Fourier mode on $[-5, 5]$, $\kappa_3 = (3 \pi / 5)^2$,
   $\det M(p, \kappa_3) < 0$, destabilizing $(0, 0)$ via a stationary Turing bifurcation. -/
theorem turing_instability_table1Base (C d11 d22 d12 : ℝ) :
    Matrix.trace (zeroDispersionMatrix (table1Base C d11 d22 d12) 0) = -1 / 2 ∧
    Matrix.trace (zeroDispersionMatrix (table1Base C d11 d22 d12) 0) < 0 ∧
    Matrix.det (zeroDispersionMatrix (table1Base C d11 d22 d12) 0) = 3 / 2 ∧
    0 < Matrix.det (zeroDispersionMatrix (table1Base C d11 d22 d12) 0) ∧
    IsHurwitzStable2x2 (zeroDispersionMatrix (table1Base C d11 d22 d12) 0) ∧
    Matrix.det (zeroDispersionMatrix (table1Base C d11 d22 d12) ((3 * Real.pi / 5) ^ 2)) < 0 ∧
    ¬ IsHurwitzStable2x2
      (zeroDispersionMatrix (table1Base C d11 d22 d12) ((3 * Real.pi / 5) ^ 2)) := by
  set p := table1Base C d11 d22 d12
  obtain ⟨hη, ha, hb, _, hH, hd1, hd2⟩ := table1Base_fields C d11 d22 d12
  have htr0 : Matrix.trace (zeroDispersionMatrix p 0) = -1 / 2 := by
    rw [trace_zeroDispersionMatrix]
    dsimp only [p]
    rw [hη, hb]
    norm_num
  have hdet0 : Matrix.det (zeroDispersionMatrix p 0) = 3 / 2 := by
    rw [det_zeroDispersionMatrix]
    dsimp only [p]
    rw [hη, ha, hb, hH]
    norm_num
  have hstab0 : IsHurwitzStable2x2 (zeroDispersionMatrix p 0) :=
    (hurwitzStable2x2_iff _).2 ⟨by linarith, by linarith⟩
  set κ3 : ℝ := (3 * Real.pi / 5) ^ 2
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have hk3_lo : (81 / 25 : ℝ) < κ3 := by
    dsimp only [κ3]
    nlinarith
  have hk3_hi : κ3 < 144 / 25 := by
    dsimp only [κ3]
    nlinarith
  have hdet3 : Matrix.det (zeroDispersionMatrix p κ3) < 0 := by
    rw [det_zeroDispersionMatrix]
    have hquad : (p.η - p.d1 * κ3) * (p.η * p.b - p.d2 * κ3) - (p.η * p.a) * (p.η * p.H) =
        (2 / 25 : ℝ) * (κ3 - 3) * (κ3 - 8) - 21 / 50 := by
      dsimp only [p]
      rw [hη, ha, hb, hH, hd1, hd2]
      ring
    rw [hquad]
    have hfac1 : 0 < κ3 - 3 := by linarith
    have hfac2 : κ3 - 8 < 0 := by linarith
    nlinarith
  have hunstab3 : ¬ IsHurwitzStable2x2 (zeroDispersionMatrix p κ3) := by
    intro h
    have hpos := ((hurwitzStable2x2_iff _).1 h).2
    linarith
  exact ⟨htr0, by linarith, hdet0, by linarith, hstab0, hdet3, hunstab3⟩

/-- Hopf bifurcation spectral condition (lines 445–446): a $2 \times 2$ real matrix $A$ possesses a
conjugate pair of nonzero purely imaginary eigenvalues $\pm i \omega$ ($\omega > 0$) iff
$\mathrm{tr}(A) = 0$ and $\det(A) > 0$. -/
theorem hopf_spectrum_2x2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ ω : ℝ, 0 < ω ∧
      Polynomial.aeval (Complex.I * ω) A.charpoly = 0 ∧
      Polynomial.aeval (-(Complex.I * ω)) A.charpoly = 0) ↔
    Matrix.trace A = 0 ∧ 0 < Matrix.det A := by
  constructor
  · rintro ⟨ω, hω, hplus, _⟩
    rw [aeval_charpoly_fin_two_iff] at hplus
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_sub, Complex.mul_im] at hplus
    rcases hplus with ⟨hre, him⟩
    have htr : Matrix.trace A = 0 := by
      have hmul : ω * Matrix.trace A = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hω.ne'
    have hdet : 0 < Matrix.det A := by
      have hdet_eq : Matrix.det A = ω ^ 2 := by linarith
      rw [hdet_eq]
      exact sq_pos_of_pos hω
    exact ⟨htr, hdet⟩
  · rintro ⟨htr, hdet⟩
    set ω : ℝ := Real.sqrt (Matrix.det A)
    have hω : 0 < ω := Real.sqrt_pos.2 hdet
    have hω_sq : ω ^ 2 = Matrix.det A := Real.sq_sqrt hdet.le
    refine ⟨ω, hω, ?_, ?_⟩
    · rw [aeval_charpoly_fin_two_iff]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_sub, Complex.mul_im, htr]
      refine ⟨by linarith, by ring⟩
    · rw [aeval_charpoly_fin_two_iff]
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, Complex.mul_im, htr]
      refine ⟨by linarith, by ring⟩

end Papers.arxiv_2412_17076
