module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Rafael
   Vazquez, Miroslav Krstic, "Gain Scheduling with a Neural Operator for a Transport PDE with
   Nonlinear Recirculation", arXiv:2401.02511 (v1), https://arxiv.org/abs/2401.02511. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02511.OperatorApprox
public import Papers.arxiv_2401_02511.GainOnlyTargetPDE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed-Boundary Lyapunov Estimate and Constants for Gain-Only Scheduling

Formalizes the stability constants and perturbed-boundary `H¹` Lyapunov decay estimate
(`\ref{lemma:lyap_loc_estimate_pbc}`) for the gain-only target system of Section 8
(`\ref{sec:gain-only}`) of `arXiv:2401.02511v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_02511.gainOnlyR0`, `gainOnlyEpsStar`, `gainOnlyPsi0`, `gainOnlyDelta`,
  `gainOnlyRho`, `gainOnlyF`, `gainOnlyM`, `gainOnlyOmega0`, `gainOnlyOmega0Repaired`,
  `gainOnlyEpsStarRepaired`, `gainOnlyFRepaired`, `gainOnlyMRepaired`
- `Papers.arxiv_2401_02511.lemma_lyap_loc_estimate_pbc`

## Source correspondence

- `\label{lemma:lyap_loc_estimate_pbc}`: `gainOnlyR0`, `gainOnlyEpsStar`,
  `lemma_lyap_loc_estimate_pbc`.
- Thresholds for `\label{lemma:loc_exp_stability_target_pbc}`, and
  `\label{theorem:loc_stability_base_exact_k}`: `gainOnlyPsi0`, `gainOnlyDelta`,
  `gainOnlyRho`, `gainOnlyF`, `gainOnlyM`, `gainOnlyOmega0`, `gainOnlyOmega0Repaired`,
  `gainOnlyEpsStarRepaired`, `gainOnlyFRepaired`, `gainOnlyMRepaired`.

## Formalization Notes

- **Small-`c` overshoot in `\ref{theorem:loc_stability_base_exact_k}` (`main.tex:987-1008`)**:
  Claiming `M(c, \breve{B}) = f(\breve{B}) c e^c` for all `c > 0` with `f(\breve{B})` independent
  of `c` forces `M < 1` as `c \to 0^+`, contradicting `\Omega(u(0)) \le M \Omega(u(0))` for
  nonzero solutions (`theorem_loc_stability_base_exact_k_counterexample`). The literal bound
  holds for `c \ge 1` (`theorem_loc_stability_base_exact_k`), and the sharp all-`c > 0` repair
  uses `M_{\mathrm{rep}} = 4 e \rho \delta \max(1, c) e^c`
  (`theorem_loc_stability_base_exact_k_repaired`).
- **Algebraic typos in `\ref{lemma:lyap_loc_estimate_pbc}`
  (`main.tex:1179, 1189, 1191, 1200, 1202`)**: `\eqref{eq:I21_bound_pbc}` drops
  `\bar{\Gamma}_1^2` on `4 \epsilon^2 w_x^2(0, t) V_1(t)`; `main.tex:1189, 1200` factor
  `\epsilon^2` over `\bar{\Omega}^2`; and `main.tex:1191, 1202` write `\bar{\Omega}^2` for
  `\bar{\Omega}_{x1}^2`. We retain `\bar{\Gamma}_1^2`, `\bar{\Omega}_{x1}^2`, and `+ 1` guards
  in `R_1, R_2`, plus the slacked radius `gainOnlyR0 = (1/2) * min R_2 (B_\nu^2 / 8)` so
  `|u(0, t)| < B_\nu` holds strictly (`main.tex:1227`).
- **Typo in `\rho` (`main.tex:1276`) and factor `4` in `M` (`main.tex:1298`)**: `main.tex:1276`
  writes `6 + 4 \bar{l}^2 + 4 \bar{l}^2` instead of `7 + 4 \bar{l}^2 + 4 \bar{l}_x^2`, and
  `main.tex:1298` drops the factor `4` from `\ref{lemma:loc_exp_stability_target_pbc}`
  (`main.tex:1239`).
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. Explicit Gain-Only Stability Thresholds and Asymptotics -/

section GainOnlyConstants

private noncomputable def goAlpha (Bβ Bβν Bβx Bβxν : ℝ) : ℝ := max (max Bβ Bβν) (max Bβx Bβxν)
private noncomputable def goKBar (Bβ : ℝ) : ℝ := Bβ * Real.exp Bβ
private noncomputable def goKBarX (Bβ Bβx : ℝ) : ℝ := Bβx + (Bβ + Bβx) * Bβ * Real.exp Bβ
private noncomputable def goKBarNu (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  let α := goAlpha Bβ Bβν Bβx Bβxν; α * Real.exp α * (1 + α)
private noncomputable def goKBarXNu (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  let α := goAlpha Bβ Bβν Bβx Bβxν; α * Real.exp α * (1 + 2 * α) + α ^ 2 * Real.exp α * (α + 1)
private noncomputable def goLBar (Bβ : ℝ) : ℝ := goKBar Bβ * Real.exp (goKBar Bβ)
private noncomputable def goLBarNu (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  goKBarNu Bβ Bβν Bβx Bβxν * (1 + goLBar Bβ) * Real.exp (goKBar Bβ)
private noncomputable def goLBarX (Bβ Bβx : ℝ) : ℝ :=
  goKBarX Bβ Bβx + goKBar Bβ * goLBar Bβ + goKBarX Bβ Bβx * goLBar Bβ
private noncomputable def goOmegaBar (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  goKBarNu Bβ Bβν Bβx Bβxν * (1 + goLBar Bβ)
private noncomputable def goOmegaBarX1 (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  goKBarNu Bβ Bβν Bβx Bβxν * goLBar Bβ + goKBarXNu Bβ Bβν Bβx Bβxν * (1 + goLBar Bβ)
private noncomputable def goGammaBar (Bβ : ℝ) : ℝ := 1 + goLBar Bβ
private noncomputable def goGammaBar1 (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  1 + goLBar Bβ + goLBarNu Bβ Bβν Bβx Bβxν + goOmegaBar Bβ Bβν Bβx Bβxν * (1 + goLBar Bβ)
private noncomputable def goR1 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  c * Real.exp (-c) / (128 * (goOmegaBar Bβ Bβν Bβx Bβxν ^ 2 + 1))
private noncomputable def goR2 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (goR1 c Bβ Bβν Bβx Bβxν) (c * Real.exp (-c) /
    (32 * (goKBarNu Bβ Bβν Bβx Bβxν ^ 2 + goOmegaBarX1 Bβ Bβν Bβx Bβxν ^ 2 + 1)))

/-- Explicit Lyapunov initial radius `R_0` for `\ref{lemma:lyap_loc_estimate_pbc}` (`M' / 2`). -/
noncomputable def gainOnlyR0 (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (goR2 c Bβ Bβν Bβx Bβxν) (Bν ^ 2 / 8)
lemma gainOnlyR0_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν =
      let α := max (max Bβ Bβν) (max Bβx Bβxν)
      let kBar := Bβ * Real.exp Bβ; let kBarν := α * Real.exp α * (1 + α)
      let kBarXν := α * Real.exp α * (1 + 2 * α) + α ^ 2 * Real.exp α * (α + 1)
      let lBar := kBar * Real.exp kBar; let ΩBar := kBarν * (1 + lBar)
      let ΩBarX1 := kBarν * lBar + kBarXν * (1 + lBar)
      let R1 := c * Real.exp (-c) / (128 * (ΩBar ^ 2 + 1))
      let R2 := min R1 (c * Real.exp (-c) / (32 * (kBarν ^ 2 + ΩBarX1 ^ 2 + 1)))
      (1 / 2 : ℝ) * min R2 (Bν ^ 2 / 8) := by
  simp only [gainOnlyR0, goR2, goR1, goOmegaBarX1, goOmegaBar, goLBar, goKBarXNu, goKBarNu,
    goKBar, goAlpha]

/-- Explicit accuracy threshold `\epsilon^*` for `\ref{lemma:lyap_loc_estimate_pbc}`. -/
noncomputable def gainOnlyEpsStar (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (min 1 (1 / goGammaBar1 Bβ Bβν Bβx Bβxν)) (Real.exp (-c / 2) / (4 * goGammaBar Bβ))
lemma gainOnlyEpsStar_def (c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyEpsStar c Bβ Bβν Bβx Bβxν =
      let α := max (max Bβ Bβν) (max Bβx Bβxν)
      let kBar := Bβ * Real.exp Bβ; let kBarν := α * Real.exp α * (1 + α)
      let lBar := kBar * Real.exp kBar; let lBarν := kBarν * (1 + lBar) * Real.exp kBar
      let ΩBar := kBarν * (1 + lBar); let ΓBar := 1 + lBar
      let ΓBar1 := 1 + lBar + lBarν + ΩBar * (1 + lBar)
      min (min 1 (1 / ΓBar1)) (Real.exp (-c / 2) / (4 * ΓBar)) := by
  simp only [gainOnlyEpsStar, goGammaBar1, goGammaBar, goOmegaBar, goLBarNu, goLBar, goKBarNu,
    goKBar, goAlpha]

/-- Perturbed-boundary target stability threshold `\Psi_0 = (2 e^{-c} / c) R_0`. -/
noncomputable def gainOnlyPsi0 (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  (2 * Real.exp (-c) / c) * gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν
lemma gainOnlyPsi0_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν =
      (2 * Real.exp (-c) / c) * gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν := gainOnlyPsi0.eq_1 ..
/-- Exact-kernel target-to-plant norm upper bound `\delta = 6 + 4 \bar{k}^2 + 4 \bar{k}_x^2`. -/
noncomputable def gainOnlyDelta (Bβ Bβx : ℝ) : ℝ :=
  6 + 4 * goKBar Bβ ^ 2 + 4 * goKBarX Bβ Bβx ^ 2
lemma gainOnlyDelta_def (Bβ Bβx : ℝ) :
    gainOnlyDelta Bβ Bβx =
      let kBar := Bβ * Real.exp Bβ; let kBarX := Bβx + (Bβ + Bβx) * Bβ * Real.exp Bβ
      6 + 4 * kBar ^ 2 + 4 * kBarX ^ 2 := by simp only [gainOnlyDelta, goKBar, goKBarX]
/-- Exact-kernel plant-to-target norm upper bound `\rho = 7 + 4 \bar{l}^2 + 4 \bar{l}_x^2`. -/
noncomputable def gainOnlyRho (Bβ Bβx : ℝ) : ℝ :=
  7 + 4 * goLBar Bβ ^ 2 + 4 * goLBarX Bβ Bβx ^ 2
lemma gainOnlyRho_def (Bβ Bβx : ℝ) :
    gainOnlyRho Bβ Bβx =
      let kBar := Bβ * Real.exp Bβ; let kBarX := Bβx + (Bβ + Bβx) * Bβ * Real.exp Bβ
      let lBar := kBar * Real.exp kBar; let lBarX := kBarX + kBar * lBar + kBarX * lBar
      7 + 4 * lBar ^ 2 + 4 * lBarX ^ 2 := by
  simp only [gainOnlyRho, goLBarX, goLBar, goKBarX, goKBar]
/-- Combined norm-equivalence constant `f(\breve{B}) = 4 \rho \delta` (`c ≥ 1`). -/
noncomputable def gainOnlyF (Bβ Bβx : ℝ) : ℝ := 4 * gainOnlyRho Bβ Bβx * gainOnlyDelta Bβ Bβx
lemma gainOnlyF_def (Bβ Bβx : ℝ) :
    gainOnlyF Bβ Bβx = 4 * gainOnlyRho Bβ Bβx * gainOnlyDelta Bβ Bβx := gainOnlyF.eq_1 ..
/-- Exponential overshoot constant `M(c, \breve{B}) = f(\breve{B}) c e^c` (`c ≥ 1`). -/
noncomputable def gainOnlyM (c Bβ Bβx : ℝ) : ℝ := gainOnlyF Bβ Bβx * c * Real.exp c
lemma gainOnlyM_def (c Bβ Bβx : ℝ) :
    gainOnlyM c Bβ Bβx = gainOnlyF Bβ Bβx * c * Real.exp c := gainOnlyM.eq_1 ..
/-- Plant $H^1$ region of attraction `\Omega_0 = \min(\Psi_0 / \delta, B_\nu^2)` (`c ≥ 1`). -/
noncomputable def gainOnlyOmega0 (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν / gainOnlyDelta Bβ Bβx) (Bν ^ 2)
lemma gainOnlyOmega0_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyOmega0 Bν c Bβ Bβν Bβx Bβxν =
      min (gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν / gainOnlyDelta Bβ Bβx) (Bν ^ 2) :=
  gainOnlyOmega0.eq_1 ..
/-- Repaired region of attraction `\Omega_{0,\mathrm{rep}}` for all `c > 0` via `max 1 c`. -/
noncomputable def gainOnlyOmega0Repaired (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  gainOnlyOmega0 Bν (max 1 c) Bβ Bβν Bβx Bβxν
lemma gainOnlyOmega0Repaired_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyOmega0Repaired Bν c Bβ Bβν Bβx Bβxν =
      gainOnlyOmega0 Bν (max 1 c) Bβ Bβν Bβx Bβxν := gainOnlyOmega0Repaired.eq_1 ..
/-- Repaired accuracy threshold `\epsilon^*_{\mathrm{rep}}` for all `c > 0` via `max 1 c`. -/
noncomputable def gainOnlyEpsStarRepaired (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  gainOnlyEpsStar (max 1 c) Bβ Bβν Bβx Bβxν
lemma gainOnlyEpsStarRepaired_def (c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyEpsStarRepaired c Bβ Bβν Bβx Bβxν =
      gainOnlyEpsStar (max 1 c) Bβ Bβν Bβx Bβxν := gainOnlyEpsStarRepaired.eq_1 ..
/-- Repaired prefactor `f_{\mathrm{rep}}(\breve{B}) = 4 e \rho \delta` for all `c > 0`. -/
noncomputable def gainOnlyFRepaired (Bβ Bβx : ℝ) : ℝ :=
  4 * Real.exp 1 * gainOnlyRho Bβ Bβx * gainOnlyDelta Bβ Bβx
lemma gainOnlyFRepaired_def (Bβ Bβx : ℝ) :
    gainOnlyFRepaired Bβ Bβx = 4 * Real.exp 1 * gainOnlyRho Bβ Bβx * gainOnlyDelta Bβ Bβx :=
  gainOnlyFRepaired.eq_1 ..
/-- Repaired overshoot `M_{\mathrm{rep}}(c, \breve{B}) = f_{\mathrm{rep}} \max(1, c) e^c`. -/
noncomputable def gainOnlyMRepaired (c Bβ Bβx : ℝ) : ℝ :=
  gainOnlyFRepaired Bβ Bβx * max 1 c * Real.exp c
lemma gainOnlyMRepaired_def (c Bβ Bβx : ℝ) :
    gainOnlyMRepaired c Bβ Bβx = gainOnlyFRepaired Bβ Bβx * max 1 c * Real.exp c :=
  gainOnlyMRepaired.eq_1 ..

private lemma goAlpha_nonneg {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    0 ≤ goAlpha Bβ Bβν Bβx Bβxν := h0.trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma goBars_nonneg {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    0 ≤ goKBar Bβ ∧ 0 ≤ goKBarNu Bβ Bβν Bβx Bβxν ∧ 0 ≤ goKBarXNu Bβ Bβν Bβx Bβxν ∧
    0 ≤ goLBar Bβ ∧ 0 ≤ goLBarNu Bβ Bβν Bβx Bβxν ∧ 0 ≤ goOmegaBar Bβ Bβν Bβx Bβxν ∧
    0 ≤ goOmegaBarX1 Bβ Bβν Bβx Bβxν ∧ 1 ≤ goGammaBar Bβ ∧
    1 ≤ goGammaBar1 Bβ Bβν Bβx Bβxν := by
  have hα := goAlpha_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hk : 0 ≤ goKBar Bβ := by dsimp [goKBar]; positivity
  have hkν : 0 ≤ goKBarNu Bβ Bβν Bβx Bβxν := by dsimp [goKBarNu]; positivity
  have hkxν : 0 ≤ goKBarXNu Bβ Bβν Bβx Bβxν := by dsimp [goKBarXNu]; positivity
  have hl : 0 ≤ goLBar Bβ := by dsimp [goLBar]; positivity
  have hlν : 0 ≤ goLBarNu Bβ Bβν Bβx Bβxν := by dsimp [goLBarNu]; positivity
  have hΩ : 0 ≤ goOmegaBar Bβ Bβν Bβx Bβxν := by dsimp [goOmegaBar]; positivity
  have hΩx1 : 0 ≤ goOmegaBarX1 Bβ Bβν Bβx Bβxν := by dsimp [goOmegaBarX1]; positivity
  exact ⟨hk, hkν, hkxν, hl, hlν, hΩ, hΩx1, by dsimp [goGammaBar]; linarith,
    by dsimp [goGammaBar1]; nlinarith⟩

private lemma goBars_mono {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ} (h0 : 0 ≤ Bβ)
    (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    goKBar Bβ ≤ goKBar Bβ' ∧ goKBarNu Bβ Bβν Bβx Bβxν ≤ goKBarNu Bβ' Bβν' Bβx' Bβxν' ∧
    goKBarXNu Bβ Bβν Bβx Bβxν ≤ goKBarXNu Bβ' Bβν' Bβx' Bβxν' ∧ goLBar Bβ ≤ goLBar Bβ' ∧
    goLBarNu Bβ Bβν Bβx Bβxν ≤ goLBarNu Bβ' Bβν' Bβx' Bβxν' ∧
    goOmegaBar Bβ Bβν Bβx Bβxν ≤ goOmegaBar Bβ' Bβν' Bβx' Bβxν' ∧
    goOmegaBarX1 Bβ Bβν Bβx Bβxν ≤ goOmegaBarX1 Bβ' Bβν' Bβx' Bβxν' ∧
    goGammaBar Bβ ≤ goGammaBar Bβ' ∧
    goGammaBar1 Bβ Bβν Bβx Bβxν ≤ goGammaBar1 Bβ' Bβν' Bβx' Bβxν' := by
  have hα0 := goAlpha_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hα := max_le_max (max_le_max h1 h1ν) (max_le_max h1x h1xν)
  have hα' := hα0.trans hα; have h0' := h0.trans h1
  obtain ⟨hk0, hkν0, hkxν0, hl0, _, hΩ0, _, _, _⟩ :=
    goBars_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hk : goKBar Bβ ≤ goKBar Bβ' := by dsimp [goKBar]; gcongr
  have hkν : goKBarNu Bβ Bβν Bβx Bβxν ≤ goKBarNu Bβ' Bβν' Bβx' Bβxν' := by
    dsimp [goKBarNu, goAlpha] at *; gcongr
  have hkxν : goKBarXNu Bβ Bβν Bβx Bβxν ≤ goKBarXNu Bβ' Bβν' Bβx' Bβxν' := by
    dsimp [goKBarXNu, goAlpha] at *; gcongr
  have hk' := hk0.trans hk; have hkν' := hkν0.trans hkν; have hkxν' := hkxν0.trans hkxν
  have hl : goLBar Bβ ≤ goLBar Bβ' := by dsimp [goLBar]; gcongr
  have hl' := hl0.trans hl
  have hlν : goLBarNu Bβ Bβν Bβx Bβxν ≤ goLBarNu Bβ' Bβν' Bβx' Bβxν' := by
    dsimp [goLBarNu]; gcongr
  have hΩ : goOmegaBar Bβ Bβν Bβx Bβxν ≤ goOmegaBar Bβ' Bβν' Bβx' Bβxν' := by
    dsimp [goOmegaBar]; gcongr
  have hΩ' := hΩ0.trans hΩ
  have hΩx1 : goOmegaBarX1 Bβ Bβν Bβx Bβxν ≤ goOmegaBarX1 Bβ' Bβν' Bβx' Bβxν' := by
    dsimp [goOmegaBarX1]; gcongr
  exact ⟨hk, hkν, hkxν, hl, hlν, hΩ, hΩx1, by dsimp [goGammaBar]; linarith,
    by dsimp [goGammaBar1]; gcongr⟩

private lemma goR2_pos {c Bβ Bβν Bβx Bβxν : ℝ} (hc : 0 < c) : 0 < goR2 c Bβ Bβν Bβx Bβxν :=
  lt_min (by dsimp [goR1]; positivity) (by positivity)

private lemma goR2_antitone {c Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ} (hc : 0 < c)
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    goR2 c Bβ' Bβν' Bβx' Bβxν' ≤ goR2 c Bβ Bβν Bβx Bβxν := by
  obtain ⟨_, hkν0, _, _, _, hΩ0, hΩx10, _, _⟩ :=
    goBars_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  obtain ⟨_, hmkν, _, _, _, hmΩ, hmΩx1, _, _⟩ := goBars_mono h0 h1 h1ν h1x h1xν
  exact min_le_min (by dsimp [goR1]; gcongr) (by gcongr)

/-- Upper bound `gainOnlyR0 ≤ Bν² / 16`. -/
lemma gainOnlyR0_le_div_sixteen (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν ≤ Bν ^ 2 / 16 := by
  rw [gainOnlyR0.eq_1]; linarith [min_le_right (goR2 c Bβ Bβν Bβx Bβxν) (Bν ^ 2 / 8)]

/-- Positivity of `gainOnlyR0` for `Bν > 0, c > 0`. -/
lemma gainOnlyR0_pos {Bν c Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (hc : 0 < c) :
    0 < gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_pos (by norm_num) (lt_min (goR2_pos hc) (by positivity))
/-- `gainOnlyR0` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma gainOnlyR0_antitoneOn {Bν c : ℝ} (hc : 0 < c) {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ}
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    gainOnlyR0 Bν c Bβ' Bβν' Bβx' Bβxν' ≤ gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_le_mul_of_nonneg_left (min_le_min (goR2_antitone hc h0 h1 h1ν h1x h1xν) le_rfl)
    (by norm_num)
/-- Decay rate `gainOnlyR0 = O(c * exp(-c))` as `c → ∞`. -/
lemma gainOnlyR0_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) :
    (fun c ↦ gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ c * Real.exp (-c) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / (256 * (goOmegaBar Bβ Bβν Bβx Bβxν ^ 2 + 1)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  rw [Real.norm_of_nonneg (gainOnlyR0_pos hBν hc).le,
    Real.norm_of_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _))
    (by norm_num)).trans_eq (by dsimp [goR1]; field_simp; ring)
/-- Positivity of `gainOnlyEpsStar` when `Bβ ≥ 0`. -/
lemma gainOnlyEpsStar_pos {c Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    0 < gainOnlyEpsStar c Bβ Bβν Bβx Bβxν := by
  obtain ⟨_, _, _, _, _, _, _, hΓ, hΓ1⟩ :=
    goBars_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  exact lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
/-- Upper bound `gainOnlyEpsStar ≤ 1`. -/
lemma gainOnlyEpsStar_le_one (c Bβ Bβν Bβx Bβxν : ℝ) : gainOnlyEpsStar c Bβ Bβν Bβx Bβxν ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)
/-- `gainOnlyEpsStar` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma gainOnlyEpsStar_antitoneOn {c : ℝ} {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ}
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    gainOnlyEpsStar c Bβ' Bβν' Bβx' Bβxν' ≤ gainOnlyEpsStar c Bβ Bβν Bβx Bβxν := by
  obtain ⟨_, _, _, _, _, _, _, hΓ, hΓ1⟩ :=
    goBars_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  obtain ⟨_, _, _, _, _, _, _, hmΓ, hmΓ1⟩ := goBars_mono h0 h1 h1ν h1x h1xν
  exact min_le_min (min_le_min le_rfl (one_div_le_one_div_of_le (by linarith) hmΓ1)) (by gcongr)
/-- Decay rate `gainOnlyEpsStar = O(exp(-c / 2))` as `c → ∞`. -/
lemma gainOnlyEpsStar_isBigO {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    (fun c ↦ gainOnlyEpsStar c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ Real.exp (-c / 2) := by
  have hΓ := (goBars_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0).2.2.2.2.2.2.2.1
  refine Asymptotics.isBigO_iff.mpr ⟨1 / (4 * goGammaBar Bβ), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c _
  rw [Real.norm_of_nonneg (gainOnlyEpsStar_pos h0).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (min_le_right _ _).trans_eq (by ring)
/-- Positivity of `gainOnlyPsi0` for `Bν > 0, c > 0`. -/
lemma gainOnlyPsi0_pos {Bν c Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (hc : 0 < c) :
    0 < gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_pos (div_pos (mul_pos zero_lt_two (Real.exp_pos _)) hc) (gainOnlyR0_pos hBν hc)
/-- `gainOnlyPsi0` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma gainOnlyPsi0_antitoneOn {Bν c : ℝ} (hc : 0 < c) {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ}
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    gainOnlyPsi0 Bν c Bβ' Bβν' Bβx' Bβxν' ≤ gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_le_mul_of_nonneg_left (gainOnlyR0_antitoneOn hc h0 h1 h1ν h1x h1xν) (by positivity)
/-- Decay rate `gainOnlyPsi0 = O(exp(-2 * c))` as `c → ∞`. -/
lemma gainOnlyPsi0_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) :
    (fun c ↦ gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ Real.exp (-2 * c) := by
  have hmul := (Asymptotics.isBigO_refl (fun c : ℝ ↦ 2 * Real.exp (-c) / c) atTop).mul
    (gainOnlyR0_isBigO Bν (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν)
  have h2 : (fun c : ℝ ↦ 2 * Real.exp (-c) / c * (c * Real.exp (-c))) =O[atTop]
      fun c ↦ Real.exp (-2 * c) := by
    refine (Asymptotics.isBigO_const_mul_self 2 (fun c ↦ Real.exp (-2 * c)) atTop).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
    have hc : c ≠ 0 := (zero_lt_one.trans_le hc1).ne'
    rw [show -2 * c = -c + -c by ring, Real.exp_add]; field_simp
  exact (hmul.trans h2).congr' (Eventually.of_forall fun _ ↦ (gainOnlyPsi0_def ..).symm)
    EventuallyEq.rfl
/-- Lower bound `6 ≤ gainOnlyDelta Bβ Bβx`. -/
lemma six_le_gainOnlyDelta (Bβ Bβx : ℝ) : 6 ≤ gainOnlyDelta Bβ Bβx := by
  dsimp [gainOnlyDelta]; nlinarith [sq_nonneg (goKBar Bβ), sq_nonneg (goKBarX Bβ Bβx)]
/-- Positivity of `gainOnlyDelta`. -/
lemma gainOnlyDelta_pos (Bβ Bβx : ℝ) : 0 < gainOnlyDelta Bβ Bβx :=
  lt_of_lt_of_le (by norm_num) (six_le_gainOnlyDelta Bβ Bβx)
/-- Monotonicity of `gainOnlyDelta` on `[0, ∞)^2`. -/
lemma gainOnlyDelta_mono {Bβ Bβ' Bβx Bβx' : ℝ} (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ')
    (h0x : 0 ≤ Bβx) (h1x : Bβx ≤ Bβx') : gainOnlyDelta Bβ Bβx ≤ gainOnlyDelta Bβ' Bβx' := by
  have hk0 : 0 ≤ goKBar Bβ := by dsimp [goKBar]; positivity
  have hkx0 : 0 ≤ goKBarX Bβ Bβx := by dsimp [goKBarX]; positivity
  have h0' := h0.trans h1; have h0x' := h0x.trans h1x
  have hk : goKBar Bβ ≤ goKBar Bβ' := by dsimp [goKBar]; gcongr
  have hkx : goKBarX Bβ Bβx ≤ goKBarX Bβ' Bβx' := by dsimp [goKBarX]; gcongr
  dsimp [gainOnlyDelta]; gcongr
/-- Lower bound `7 ≤ gainOnlyRho Bβ Bβx`. -/
lemma seven_le_gainOnlyRho (Bβ Bβx : ℝ) : 7 ≤ gainOnlyRho Bβ Bβx := by
  dsimp [gainOnlyRho]; nlinarith [sq_nonneg (goLBar Bβ), sq_nonneg (goLBarX Bβ Bβx)]
/-- Positivity of `gainOnlyRho`. -/
lemma gainOnlyRho_pos (Bβ Bβx : ℝ) : 0 < gainOnlyRho Bβ Bβx :=
  lt_of_lt_of_le (by norm_num) (seven_le_gainOnlyRho Bβ Bβx)
/-- Monotonicity of `gainOnlyRho` on `[0, ∞)^2`. -/
lemma gainOnlyRho_mono {Bβ Bβ' Bβx Bβx' : ℝ} (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ')
    (h0x : 0 ≤ Bβx) (h1x : Bβx ≤ Bβx') : gainOnlyRho Bβ Bβx ≤ gainOnlyRho Bβ' Bβx' := by
  have hk0 : 0 ≤ goKBar Bβ := by dsimp [goKBar]; positivity
  have hkx0 : 0 ≤ goKBarX Bβ Bβx := by dsimp [goKBarX]; positivity
  have hl0 : 0 ≤ goLBar Bβ := by dsimp [goLBar]; positivity
  have hlx0 : 0 ≤ goLBarX Bβ Bβx := by dsimp [goLBarX]; positivity
  have h0' := h0.trans h1; have h0x' := h0x.trans h1x
  have hk : goKBar Bβ ≤ goKBar Bβ' := by dsimp [goKBar]; gcongr
  have hkx : goKBarX Bβ Bβx ≤ goKBarX Bβ' Bβx' := by dsimp [goKBarX]; gcongr
  have hk' := hk0.trans hk; have hkx' := hkx0.trans hkx
  have hl : goLBar Bβ ≤ goLBar Bβ' := by dsimp [goLBar]; gcongr
  have hl' := hl0.trans hl
  have hlx : goLBarX Bβ Bβx ≤ goLBarX Bβ' Bβx' := by dsimp [goLBarX]; gcongr
  dsimp [gainOnlyRho]; gcongr
/-- Positivity of `gainOnlyF`. -/
lemma gainOnlyF_pos (Bβ Bβx : ℝ) : 0 < gainOnlyF Bβ Bβx :=
  mul_pos (mul_pos (by norm_num) (gainOnlyRho_pos Bβ Bβx)) (gainOnlyDelta_pos Bβ Bβx)
/-- Positivity of `gainOnlyM` for `c > 0`. -/
lemma gainOnlyM_pos {c : ℝ} (hc : 0 < c) (Bβ Bβx : ℝ) : 0 < gainOnlyM c Bβ Bβx :=
  mul_pos (mul_pos (gainOnlyF_pos Bβ Bβx) hc) (Real.exp_pos c)
/-- Positivity of `gainOnlyOmega0` for `Bν > 0, c > 0`. -/
lemma gainOnlyOmega0_pos {Bν c Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (hc : 0 < c) :
    0 < gainOnlyOmega0 Bν c Bβ Bβν Bβx Bβxν :=
  lt_min (div_pos (gainOnlyPsi0_pos hBν hc) (gainOnlyDelta_pos Bβ Bβx)) (by positivity)
/-- `gainOnlyOmega0` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma gainOnlyOmega0_antitoneOn {Bν c : ℝ} (hBν : 0 < Bν) (hc : 0 < c)
    {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ} (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ')
    (h1ν : Bβν ≤ Bβν') (h0x : 0 ≤ Bβx) (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    gainOnlyOmega0 Bν c Bβ' Bβν' Bβx' Bβxν' ≤ gainOnlyOmega0 Bν c Bβ Bβν Bβx Bβxν :=
  min_le_min (div_le_div₀ (gainOnlyPsi0_pos hBν hc).le
    (gainOnlyPsi0_antitoneOn hc h0 h1 h1ν h1x h1xν) (gainOnlyDelta_pos Bβ Bβx)
    (gainOnlyDelta_mono h0 h1 h0x h1x)) le_rfl
/-- Decay rate `gainOnlyOmega0 = O(exp(-2 * c))` as `c → ∞`. -/
lemma gainOnlyOmega0_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) :
    (fun c ↦ gainOnlyOmega0 Bν c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ Real.exp (-2 * c) := by
  refine (Asymptotics.IsBigO.of_bound (1 / 6) ?_).trans
    (gainOnlyPsi0_isBigO Bν (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  have hp := gainOnlyPsi0_pos (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν hc
  rw [Real.norm_of_nonneg (gainOnlyOmega0_pos hBν hc).le, Real.norm_of_nonneg hp.le]
  exact ((min_le_left _ _).trans (div_le_div_of_nonneg_left hp.le (by norm_num)
    (six_le_gainOnlyDelta Bβ Bβx))).trans_eq (by ring)
/-- Positivity of `gainOnlyOmega0Repaired` for `Bν > 0`. -/
lemma gainOnlyOmega0Repaired_pos {Bν : ℝ} (hBν : 0 < Bν) (c Bβ Bβν Bβx Bβxν : ℝ) :
    0 < gainOnlyOmega0Repaired Bν c Bβ Bβν Bβx Bβxν :=
  gainOnlyOmega0_pos hBν (lt_of_lt_of_le zero_lt_one (le_max_left 1 c))
/-- Decay rate `gainOnlyOmega0Repaired = O(exp(-2 * c))` as `c → ∞`. -/
lemma gainOnlyOmega0Repaired_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) :
    (fun c ↦ gainOnlyOmega0Repaired Bν c Bβ Bβν Bβx Bβxν) =O[atTop]
      fun c ↦ Real.exp (-2 * c) := by
  refine (gainOnlyOmega0_isBigO Bν (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  rw [gainOnlyOmega0Repaired_def, max_eq_right hc1]
/-- Positivity of `gainOnlyEpsStarRepaired` when `Bβ ≥ 0`. -/
lemma gainOnlyEpsStarRepaired_pos {c Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    0 < gainOnlyEpsStarRepaired c Bβ Bβν Bβx Bβxν := gainOnlyEpsStar_pos h0
/-- Decay rate `gainOnlyEpsStarRepaired = O(exp(-c / 2))` as `c → ∞`. -/
lemma gainOnlyEpsStarRepaired_isBigO {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    (fun c ↦ gainOnlyEpsStarRepaired c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ Real.exp (-c / 2) := by
  refine (gainOnlyEpsStar_isBigO (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  rw [gainOnlyEpsStarRepaired_def, max_eq_right hc1]
/-- Positivity of `gainOnlyFRepaired`. -/
lemma gainOnlyFRepaired_pos (Bβ Bβx : ℝ) : 0 < gainOnlyFRepaired Bβ Bβx :=
  mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) (gainOnlyRho_pos Bβ Bβx))
    (gainOnlyDelta_pos Bβ Bβx)
/-- Positivity of `gainOnlyMRepaired` for all `c`. -/
lemma gainOnlyMRepaired_pos (c Bβ Bβx : ℝ) : 0 < gainOnlyMRepaired c Bβ Bβx :=
  mul_pos (mul_pos (gainOnlyFRepaired_pos Bβ Bβx) (lt_of_lt_of_le zero_lt_one (le_max_left 1 c)))
    (Real.exp_pos c)

end GainOnlyConstants

/-! ### 2. Perturbed-Boundary Lyapunov Estimate (`lemma:lyap_loc_estimate_pbc`) -/

section TargetLyapunovPbc

private lemma continuousOn_exp_mul (c : ℝ) : ContinuousOn (fun x ↦ Real.exp (c * x)) (Icc 0 1) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma ii_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable g volume 0 1 :=
  (hg.mono (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable
private lemma slice_x_Icc {g : ℝ → ℝ → ℝ} {t₁ t₂ t : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) (ht : t ∈ Icc t₁ t₂) :
    ContinuousOn (fun x ↦ g x t) (Icc (0 : ℝ) 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩
private lemma slice_u_Ici {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun x ↦ g x t) (Icc (0 : ℝ) 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

/-- Spatial continuity of `w(·, t)` and `∂_x w(·, t)` for the exact backstepping transform. -/
lemma exact_slices_x {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : 0 ≤ t) (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    ContinuousOn (fun x ↦ backsteppingTransform (backsteppingKernel β) u x t) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (fun x ↦ dx (backsteppingTransform (backsteppingKernel β) u) x t)
      (Icc (0 : ℝ) 1) := by
  have h1 : ∀ τ ∈ Icc t t, u 0 τ ∈ Icc (-Bν) Bν := fun _ hτ ↦ (le_antisymm hτ.2 hτ.1).symm ▸ hu0
  exact ⟨slice_x_Icc (backsteppingTransform_exact_continuousOn_box le_rfl ht hβ hsol h1)
      ⟨le_rfl, le_rfl⟩,
    slice_x_Icc (backsteppingTransform_exact_dx_continuousOn_box le_rfl ht hβ hsol h1)
      ⟨le_rfl, le_rfl⟩⟩

/-- Spatial regularity and derivative of a `C²` closed-loop plant solution. -/
lemma plant_dx_info {β kHat u : ℝ → ℝ → ℝ} (hsol : IsClosedLoopPlantSolution β kHat u) :
    ContinuousOn (Function.uncurry (dx u)) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun ξ ↦ u ξ t) (dx u x t) (Icc (0 : ℝ) 1) x := by
  let S := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)
  have hcd := (contDiffOn_succ_iff_fderivWithin
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici 0))).mp
    (hsol.1.of_le (show ((0 : ℕ) : WithTop ℕ∞) + 1 ≤ 2 by norm_num))
  have hdx x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun ξ ↦ u ξ t)
        (fderivWithin ℝ (Function.uncurry u) S (x, t) (1, 0)) (Icc (0 : ℝ) 1) x := by
    have hpath : HasDerivWithinAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) (Icc (0 : ℝ) 1) x :=
      (hasDerivWithinAt_id x (Icc (0 : ℝ) 1)).prodMk
        (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) t)
    exact (hcd.1 (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq x hpath
      (fun _ h ↦ ⟨h, ht⟩) rfl
  have ex x hx t ht : dx u x t = fderivWithin ℝ (Function.uncurry u) S (x, t) (1, 0) :=
    (hdx x hx t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  exact ⟨(hcd.2.2.continuousOn.clm_apply continuousOn_const).congr
      fun p hp ↦ ex p.1 hp.1 p.2 hp.2,
    fun x hx t ht ↦ (ex x hx t ht).symm ▸ hdx x hx t ht⟩

private lemma continuousOn_integral_Icc_param {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) :
    ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..1, g x τ) (Icc t₁ t₂) := by
  let px := Set.projIcc (0 : ℝ) 1 zero_le_one; let pt := Set.projIcc t₁ t₂ ht
  have hpx : Continuous (fun x : ℝ ↦ (px x : ℝ)) := continuous_subtype_val.comp continuous_projIcc
  have hpt : Continuous (fun τ : ℝ ↦ (pt τ : ℝ)) := continuous_subtype_val.comp continuous_projIcc
  have hG : Continuous (Function.uncurry fun τ x ↦ g (px x) (pt τ)) :=
    hg.comp_continuous ((hpx.comp continuous_snd).prodMk (hpt.comp continuous_fst))
      fun q ↦ ⟨(px q.2).2, (pt q.1).2⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := (0 : ℝ)) hG continuous_const).continuousOn.congr fun τ hτ ↦
      intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  simp [px, pt, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem ht hτ]

private lemma cauchy_schwarz_exp_prod_Icc (c : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x| * |g x|) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) *
        (∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2) := by
  have he := continuousOn_exp_mul c
  have hf2 := ii_Icc (he.fun_mul (hf.fun_pow 2)); have hg2 := ii_Icc (he.fun_mul (hg.fun_pow 2))
  have hfg := ii_Icc ((he.fun_mul hf.abs).fun_mul hg.abs)
  set A := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2
  set B := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x| * |g x|
  set C := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hq (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (|f x| - t * |g x|) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
    rw [intervalIntegral.integral_congr (g := fun x ↦ Real.exp (c * x) * f x ^ 2 -
        2 * t * (Real.exp (c * x) * |f x| * |g x|) + t ^ 2 * (Real.exp (c * x) * g x ^ 2))
        (fun _ _ ↦ by rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring),
      intervalIntegral.integral_add (hf2.sub (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hf2 (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn; exact hnn
  rcases eq_or_lt_of_le hB0 with hBz | hBp
  · rw [← hBz]; nlinarith only [hA0, hC0]
  · rcases eq_or_lt_of_le hC0 with hCz | hCp
    · have ht := hq ((A + 1) / (2 * B)); rw [← hCz, mul_zero, add_zero] at ht
      have heq : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith only [ht, heq]
    · have ht := mul_nonneg hC0 (hq (B / C))
      have hid : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
        field_simp; ring
      linarith only [ht, hid]

private lemma cauchy_schwarz_exp_Icc (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) *
        (∫ x in (0 : ℝ)..1, Real.exp (c * x)) := by
  simpa using cauchy_schwarz_exp_prod_Icc c hf (continuousOn_const (c := (1 : ℝ)))

private lemma integral_exp_mul_eq {c : ℝ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x)) = (Real.exp c - 1) / c := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ Real.exp (c * x) / c) (f' := fun x ↦ Real.exp (c * x)) (a := 0) (b := 1)
    (fun x _ ↦ ((((hasDerivAt_id' x).const_mul c).exp).div_const c).congr_deriv (by field_simp))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  simpa [mul_zero, mul_one, Real.exp_zero, sub_div] using h

private lemma integral_exp_mul_le {c : ℝ} (hc : 0 < c) : (Real.exp c - 1) / c ≤ Real.exp c := by
  rw [div_le_iff₀ hc]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-c)) (Real.exp_pos c).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma ibp_exp_sq (c : ℝ) {g gx : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hgx : ContinuousOn gx (Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (gx x) (Icc (0 : ℝ) 1) x) :
    (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x * gx x) =
      (c * Real.exp c / 2) * g 1 ^ 2 - (c / 2) * g 0 ^ 2 -
        c * ((c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2) := by
  have he := continuousOn_exp_mul c
  have hi1 := ii_Icc (((continuousOn_const (c := c)).fun_mul he).fun_mul (hg.fun_pow 2))
  have hi2 := ii_Icc (he.fun_mul (((continuousOn_const (c := (2 : ℝ))).fun_mul hg).fun_mul hgx))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun x ↦ Real.exp (c * x) * g x ^ 2)
    (f' := fun x ↦ c * Real.exp (c * x) * g x ^ 2 + Real.exp (c * x) * (2 * g x * gx x))
    (he.fun_mul (hg.fun_pow 2)) (fun x hx ↦ by
      have he_d : HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul c).exp
      have hg2 := ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).pow 2
      exact (he_d.mul hg2).congr_deriv (by dsimp; ring)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hic : (∫ x in (0 : ℝ)..1, c * Real.exp (c * x) * g x ^ 2) =
      c * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul] at hftc; rw [hic] at hftc
  linear_combination (c / 2) * hftc

private lemma integral_exp_two_sub_decomp (c A : ℝ) {g g0 g1 : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hg0 : ContinuousOn g0 (Icc (0 : ℝ) 1))
    (hg1 : ContinuousOn g1 (Icc (0 : ℝ) 1)) :
    (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x * (g0 x - A * g1 x)) =
      (c / 2) * (∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x * g0 x)) -
      c * A * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x * g1 x := by
  have he := continuousOn_exp_mul c
  have i0 := ii_Icc (he.fun_mul (((continuousOn_const (c := (2 : ℝ))).fun_mul hg).fun_mul hg0))
  have i1 := ii_Icc ((he.fun_mul hg).fun_mul hg1)
  rw [intervalIntegral.integral_congr (g := fun x ↦ Real.exp (c * x) * (2 * g x * g0 x) -
        (2 * A) * (Real.exp (c * x) * g x * g1 x)) (fun _ _ ↦ by ring),
    intervalIntegral.integral_sub i0 (i1.const_mul _), intervalIntegral.integral_const_mul]; ring

/-- Non-negativity of the perturbed-boundary Lyapunov components `V₁, V₂, V₃, V`. -/
lemma lyapVPbc_parts_nonneg {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ lyapVPbc1 c w t ∧ 0 ≤ lyapVPbc2 c w t ∧ 0 ≤ lyapVPbc3 w t ∧ 0 ≤ lyapVPbc c w t := by
  have h1 : 0 ≤ lyapVPbc1 c w t := by
    rw [lyapVPbc1_apply]; exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity)
  have h2 : 0 ≤ lyapVPbc2 c w t := by
    rw [lyapVPbc2_apply]; exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity)
  have h3 : 0 ≤ lyapVPbc3 w t := by rw [lyapVPbc3_apply]; positivity
  exact ⟨h1, h2, h3, by rw [lyapVPbc_apply]; linarith⟩

/-- Lower bound `c ‖w(·, t)‖_{L²}² ≤ 2 V₁(t)` for `c ≥ 0`. -/
lemma c_mul_l2Sq_le_two_lyapVPbc1 {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hw : ContinuousOn (fun x ↦ w x t) (Icc (0 : ℝ) 1)) :
    c * l2Sq (fun x ↦ w x t) ≤ 2 * lyapVPbc1 c w t := by
  rw [l2Sq_apply, lyapVPbc1_apply]
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (ii_Icc (hw.fun_pow 2))
    (ii_Icc ((continuousOn_exp_mul c).fun_mul (hw.fun_pow 2))) fun x hx ↦
      le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (mul_nonneg hc hx.1))
  nlinarith

/-- Upper bound `∫₀¹ e^{cx} f(x)² dx ≤ e^c ‖f‖_{L²}²` for `c ≥ 0`. -/
lemma pbc_integral_exp_sq_le_exp_l2Sq {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) ≤ Real.exp c * l2Sq f := by
  rw [l2Sq_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (ii_Icc ((continuousOn_exp_mul c).fun_mul (hf.fun_pow 2)))
    (ii_Icc ((continuousOn_const (c := Real.exp c)).fun_mul (hf.fun_pow 2))) fun x hx ↦
      (mul_le_mul_of_nonneg_right (exp_mul_le_exp hc hx) (sq_nonneg _)).trans_eq (by ring)

private lemma u0_mem_Ioo_of_lyapVPbc_lt {Bν c : ℝ} (hBν : 0 < Bν) (hc : 0 ≤ c)
    {k u : ℝ → ℝ → ℝ} {t : ℝ} (hV : lyapVPbc c (backsteppingTransform k u) t < Bν ^ 2 / 8) :
    u 0 t ∈ Ioo (-Bν) Bν := by
  set w := backsteppingTransform k u
  obtain ⟨hv1, hv2, _, _⟩ := lyapVPbc_parts_nonneg hc w t
  have hsq : |u 0 t| ^ 2 < Bν ^ 2 := by
    rw [sq_abs, ← backsteppingTransform_exact_zero k u t]
    rw [lyapVPbc_apply, lyapVPbc3_apply] at hV; linarith
  exact abs_lt.mp (by nlinarith [abs_nonneg (u 0 t), hBν])

private lemma lyapVPbc_continuousOn_box {Bν c t₁ t₂ : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) (ht : t₁ ≤ t₂) (ht₁ : 0 ≤ t₁)
    (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (lyapVPbc c (backsteppingTransform (backsteppingKernel β) u)) (Icc t₁ t₂) := by
  let w := backsteppingTransform (backsteppingKernel β) u
  have he : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (c * p.1)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
  have h1c : ContinuousOn (Function.uncurry fun x τ ↦ Real.exp (c * x) * w x τ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (he.mul ((backsteppingTransform_exact_continuousOn_box ht ht₁ hβ hsol hu0).pow 2)).congr
      fun _ _ ↦ rfl
  have h2c : ContinuousOn (Function.uncurry fun x τ ↦ Real.exp (c * x) * dx w x τ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (he.mul ((backsteppingTransform_exact_dx_continuousOn_box ht ht₁ hβ hsol hu0).pow 2)).congr
      fun _ _ ↦ rfl
  have hv1 : ContinuousOn (lyapVPbc1 c w) (Icc t₁ t₂) :=
    ((continuousOn_const (c := c / 2)).fun_mul (continuousOn_integral_Icc_param ht h1c)).congr
      fun _ _ ↦ by rw [lyapVPbc1_apply]
  have hv2 : ContinuousOn (lyapVPbc2 c w) (Icc t₁ t₂) :=
    ((continuousOn_const (c := c / 2)).fun_mul (continuousOn_integral_Icc_param ht h2c)).congr
      fun _ _ ↦ by rw [lyapVPbc2_apply]
  have hu0c : ContinuousOn (fun τ ↦ u 0 τ) (Icc t₁ t₂) :=
    hsol.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, ht₁.trans hτ.1⟩
  have hv3 : ContinuousOn (lyapVPbc3 w) (Icc t₁ t₂) :=
    ((continuousOn_const (c := (1 / 8 : ℝ))).fun_mul (hu0c.fun_pow 2)).congr
      fun τ _ ↦ by dsimp only [w]; rw [lyapVPbc3_apply, backsteppingTransform_exact_zero]
  exact ((hv1.add hv2).add hv3).congr fun _ _ ↦ by rw [lyapVPbc_apply]; rfl

private lemma exists_pos_time_box {Bν : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 < t) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t ∈ Ioo t₁ t₂ ∧ Icc t₁ t₂ ⊆ Ici (0 : ℝ) ∧
      ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Ioo (-Bν) Bν := by
  have h0c : ContinuousOn (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hτ ↦
      ⟨⟨le_rfl, zero_le_one⟩, hτ⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((h0c t ht.le) (isOpen_Ioo.mem_nhds hu0))
  let η := min (t / 2) (δ / 2); have hη : 0 < η := lt_min (half_pos ht) (half_pos hδ_pos)
  have ht1 : 0 < t - η := by linarith [min_le_left (t / 2) (δ / 2)]
  have hsub : Icc (t - η) (t + η) ⊆ Ici (0 : ℝ) := fun _ hτ ↦ (ht1.trans_le hτ.1).le
  refine ⟨t - η, t + η, ht1, ⟨by linarith, by linarith⟩, hsub, fun τ hτ ↦ hδ ⟨?_, hsub hτ⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_right (t / 2) (δ / 2), hτ.1, hτ.2]

private lemma lyapVPbc_hasDerivAt {Bν c : ℝ} (hBν : 0 < Bν) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasRectC11Regularity Bν β) (hsol : IsClosedLoopPlantSolution β kHat u)
    {t : ℝ} (ht : 0 < t) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    let k := backsteppingKernel β; let l := inverseKernel k; let w := backsteppingTransform k u
    let om := omegaTarget Bν k k l w
    let I11 := (c * Real.exp c / 2) * w 1 t ^ 2 - (c / 2) * w 0 t ^ 2 - c * lyapVPbc1 c w t
    let I12 := -c * dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t
    let I21 := (c * Real.exp c / 2) * dx w 1 t ^ 2 - (c / 2) * dx w 0 t ^ 2 - c * lyapVPbc2 c w t
    let I22 := -c * dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t * dx om x t
    HasDerivAt (lyapVPbc c w) (I11 + I12 + (I21 + I22) + (1 / 4 : ℝ) * w 0 t * dx w 0 t) t := by
  intro k l w om I11 I12 I21 I22
  obtain ⟨t₁, t₂, ht₁, ht_oo, hsub, hu0_oo⟩ := exists_pos_time_box hsol.1.continuousOn ht hu0
  have ht_mem := Ioo_subset_Icc_self ht_oo; have ht₁₂ : t₁ ≤ t₂ := ht_oo.1.le.trans ht_oo.2.le
  have hu0_icc (τ) (hτ : τ ∈ Icc t₁ t₂) := Ioo_subset_Icc_self (hu0_oo τ hτ)
  have hw_box := backsteppingTransform_exact_continuousOn_box ht₁₂ ht₁.le hβ.1 hsol hu0_icc
  have hwx_box := backsteppingTransform_exact_dx_continuousOn_box ht₁₂ ht₁.le hβ.1 hsol hu0_icc
  have hwxx_box := backsteppingTransform_exact_dxx_continuousOn_box ht₁₂ ht₁.le hβ.1 hβ.2.1
    hβ.2.2.2.2.1 hsol hu0_icc
  have hOm_box := omegaTarget_exact_continuousOn_box ht₁₂ ht₁.le hBν hβ.1 hβ.2.2.1
    hβ.2.2.2.2.2.1 hsol hu0_icc
  have hOmx_box := dx_omegaTarget_exact_continuousOn_box ht₁₂ ht₁.le hBν hβ hsol hu0_icc
  have hwx0_c : ContinuousOn (fun p : ℝ × ℝ ↦ dx w 0 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    hwx_box.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  let wt : ℝ → ℝ → ℝ := fun x τ ↦ dx w x τ - dx w 0 τ * om x τ
  let wxt : ℝ → ℝ → ℝ := fun x τ ↦ dx (dx w) x τ - dx w 0 τ * dx om x τ
  have he : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (c * p.1)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
  have h1c : ContinuousOn (Function.uncurry fun x τ ↦ Real.exp (c * x) * w x τ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := (he.mul (hw_box.pow 2)).congr fun _ _ ↦ rfl
  have h2c : ContinuousOn (Function.uncurry fun x τ ↦ Real.exp (c * x) * dx w x τ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := (he.mul (hwx_box.pow 2)).congr fun _ _ ↦ rfl
  have h1d : ContinuousOn (Function.uncurry fun x τ ↦ Real.exp (c * x) * (2 * w x τ * wt x τ))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    he.mul ((continuousOn_const.mul hw_box).mul (hwx_box.sub (hwx0_c.mul hOm_box)))
  have h2d : ContinuousOn (Function.uncurry fun x τ ↦ Real.exp (c * x) * (2 * dx w x τ * wxt x τ))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    he.mul ((continuousOn_const.mul hwx_box).mul (hwxx_box.sub (hwx0_c.mul hOmx_box)))
  have hd1 := ((hasDerivWithinAt_integral_right_param_Icc zero_le_one h1c h1d
    (fun x hx τ hτ ↦ (((((backsteppingTransform_exact_hasDerivWithinAt_dt hBν hβ.1 hβ.2.2.1
      hβ.2.2.2.2.2.1 hsol hx (hsub hτ) (hu0_oo τ hτ)).mono hsub)).pow 2).congr_deriv
      (by dsimp [wt, om, l, k, w]; ring)).const_mul (Real.exp (c * x))) ht_mem).const_mul
    (c / 2)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
  have hd2 := ((hasDerivWithinAt_integral_right_param_Icc zero_le_one h2c h2d
    (fun x hx τ hτ ↦ (((((dx_backsteppingTransform_exact_hasDerivWithinAt_dt hBν hβ hsol hx
      (hsub hτ) (hu0_oo τ hτ)).mono hsub)).pow 2).congr_deriv
      (by dsimp [wxt, om, l, k, w]; ring)).const_mul (Real.exp (c * x))) ht_mem).const_mul
    (c / 2)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
  have hd3 := ((((backsteppingTransform_exact_zero_hasDerivWithinAt_dt hBν hβ.1 hβ.2.2.1
    hβ.2.2.2.2.2.1 hsol ht.le hu0).hasDerivAt (Ici_mem_nhds ht)).pow 2).const_mul
    (1 / 8 : ℝ)).congr_deriv (by ring : (1 / 8 : ℝ) * (2 * w 0 t ^ (2 - 1) * dx w 0 t) =
      (1 / 4 : ℝ) * w 0 t * dx w 0 t)
  have hw_x := slice_x_Icc hw_box ht_mem; have hwx_x := slice_x_Icc hwx_box ht_mem
  have hwxx_x := slice_x_Icc hwxx_box ht_mem; have hom_x := slice_x_Icc hOm_box ht_mem
  have homx_x := slice_x_Icc hOmx_box ht_mem
  have hV1_eq : (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * w x t * wt x t) =
      I11 + I12 := by
    have hibp := ibp_exp_sq c hw_x hwx_x fun x hx ↦
      (backsteppingTransform_exact_hasDerivWithinAt_dx hβ.1 hsol hx ht.le
        (hu0_icc t ht_mem)).congr_deriv
        (backsteppingTransform_exact_dx_ibp hβ.1 hsol hx ht.le (hu0_icc t ht_mem)).symm
    rw [← lyapVPbc1_apply] at hibp
    rw [integral_exp_two_sub_decomp c (dx w 0 t) hw_x hwx_x hom_x, hibp]; dsimp [I11, I12]; ring
  have hV2_eq : (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * dx w x t * wxt x t) =
      I21 + I22 := by
    have hibp := ibp_exp_sq c hwx_x hwxx_x fun x hx ↦
      let hd := backsteppingTransform_exact_hasDerivWithinAt_dxx hβ.1 hβ.2.1 hβ.2.2.2.2.1 hsol hx
        ht.le (hu0_icc t ht_mem)
      hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)).symm
    rw [← lyapVPbc2_apply] at hibp
    rw [integral_exp_two_sub_decomp c (dx w 0 t) hwx_x hwxx_x homx_x, hibp]
    dsimp [I21, I22]; ring
  exact (((hd1.congr_deriv hV1_eq).add (hd2.congr_deriv hV2_eq)).add hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by
      rw [lyapVPbc_apply, lyapVPbc1_apply, lyapVPbc2_apply, lyapVPbc3_apply]; rfl)

private lemma pbc_I12_bound {c C : ℝ} (hc : 0 < c) (a : ℝ) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hh : ContinuousOn h (Icc (0 : ℝ) 1))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ C) :
    c * a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x * h x ≤
      (c / 8) * a ^ 2 + 4 * C ^ 2 * Real.exp c *
        ((c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) := by
  have he := continuousOn_exp_mul c
  have hint : |∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x * h x| ≤
      C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x| := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (ii_Icc ((he.mul hf).mul hh)).norm
        (ii_Icc (continuousOn_const.mul (he.mul hf.abs))) fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hbd x hx)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq (by ring)
  have hcs := cauchy_schwarz_exp_Icc c hf; rw [integral_exp_mul_eq hc.ne'] at hcs
  have hI_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left (integral_exp_mul_le hc) hI_nn)
  set S := C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|
  have hq : |a| * S ≤ a ^ 2 / 8 + 2 * S ^ 2 := by
    rw [← sq_abs a]; nlinarith only [sq_nonneg (|a| / 2 - 2 * S)]
  have h1 : a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x * h x ≤ a ^ 2 / 8 + 2 * S ^ 2 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hint (abs_nonneg _)).trans hq))
  have hS2 : 2 * S ^ 2 ≤
      2 * C ^ 2 * Real.exp c * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2 := by
    dsimp only [S]; rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hcs' (sq_nonneg C)]
  linarith only [mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hS2)) hc.le]

private lemma pbc_I22_bound {c Ωx1 Ωx2 : ℝ} (hc : 0 < c) {w_x w_f omx : ℝ → ℝ}
    (hw : ContinuousOn w_f (Icc (0 : ℝ) 1)) (hwx : ContinuousOn w_x (Icc (0 : ℝ) 1))
    (homx : ContinuousOn omx (Icc (0 : ℝ) 1))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |omx x| ≤ Ωx1 * (∫ y in (0 : ℝ)..1, |w_f y|) + Ωx2 * |w_f x|)
    (a : ℝ) :
    c * a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x * omx x ≤
      (c / 4) * a ^ 2 + 4 * Real.exp c * (Ωx2 ^ 2 + Ωx1 ^ 2) * l2Sq w_f *
        ((c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x ^ 2) := by
  set W₁ := ∫ y in (0 : ℝ)..1, |w_f y|; set he := continuousOn_exp_mul c
  set J := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x ^ 2
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have i1 := ii_Icc ((continuousOn_const (c := Ωx1 * W₁)).fun_mul (he.fun_mul hwx.abs))
  have i2 := ii_Icc ((continuousOn_const (c := Ωx2)).fun_mul ((he.fun_mul hwx.abs).fun_mul hw.abs))
  have hOmx_int : |∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x * omx x| ≤
      Ωx1 * W₁ * (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x|) +
        Ωx2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x| * |w_f x| := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul (μ := volume) (r := Ωx1 * W₁),
      ← intervalIntegral.integral_const_mul (μ := volume) (r := Ωx2),
      ← intervalIntegral.integral_add i1 i2]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (ii_Icc ((he.mul hwx).mul homx)).norm (i1.add i2) fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hbd x hx)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq (by ring)
  set P1 := Ωx1 * W₁ * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x|
  set P2 := Ωx2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x| * |w_f x|
  have hW_l2 : W₁ ^ 2 ≤ l2Sq w_f := by simpa [W₁, l2Sq_apply] using cauchy_schwarz_exp_Icc 0 hw
  have hcs_wx := cauchy_schwarz_exp_Icc c hwx; rw [integral_exp_mul_eq hc.ne'] at hcs_wx
  have hcs_wx_exp : (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x|) ^ 2 ≤ Real.exp c * J :=
    hcs_wx.trans ((mul_le_mul_of_nonneg_left (integral_exp_mul_le hc) hJ_nn).trans_eq (by ring))
  have hP1 : P1 ^ 2 ≤ Real.exp c * Ωx1 ^ 2 * l2Sq w_f * J := by
    rw [show P1 ^ 2 = Ωx1 ^ 2 * W₁ ^ 2 *
        (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x|) ^ 2 by dsimp [P1]; ring]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_left hW_l2 (sq_nonneg Ωx1)) hcs_wx_exp
      (sq_nonneg _) (mul_nonneg (sq_nonneg Ωx1) (l2Sq_nonneg _))]
  have hP2 : P2 ^ 2 ≤ Real.exp c * Ωx2 ^ 2 * l2Sq w_f * J := by
    rw [show P2 ^ 2 = Ωx2 ^ 2 *
        (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x| * |w_f x|) ^ 2 by dsimp [P2]; ring]
    linarith only [mul_le_mul_of_nonneg_left ((cauchy_schwarz_exp_prod_Icc c hwx hw).trans
      (mul_le_mul_of_nonneg_left (pbc_integral_exp_sq_le_exp_l2Sq hc.le hw) hJ_nn)) (sq_nonneg Ωx2)]
  have hq : |a| * (P1 + P2) ≤ a ^ 2 / 4 + (P1 + P2) ^ 2 := by
    rw [← sq_abs a]; nlinarith only [sq_nonneg (|a| / 2 - (P1 + P2))]
  have h1 : a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x * omx x ≤
      a ^ 2 / 4 + 2 * Real.exp c * (Ωx2 ^ 2 + Ωx1 ^ 2) * l2Sq w_f * J :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hOmx_int (abs_nonneg _)).trans
        (by linarith only [hq, sq_nonneg (P1 - P2), hP1, hP2])))
  linarith only [mul_le_mul_of_nonneg_left h1 hc.le]

private lemma lyapVPbc_deriv_le {Bν c Bβ Bβν Bβx Bβxν ε : ℝ} (hBν : 0 < Bν) (hc1 : 1 ≤ c)
    (h0 : 0 ≤ Bβ) {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (hε_pos : 0 < ε) (hε_le : ε ≤ gainOnlyEpsStar c Bβ Bβν Bβx Bβxν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : 0 < t)
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν)
    (hV : lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) t ≤
      goR2 c Bβ Bβν Bβx Bβxν) :
    ∃ V' : ℝ, HasDerivAt (lyapVPbc c (backsteppingTransform (backsteppingKernel β) u)) V' t ∧
      V' ≤ -(c / 2) * lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) t := by
  have hc : 0 < c := zero_lt_one.trans_le hc1
  set k := backsteppingKernel β; set l := inverseKernel k; set w := backsteppingTransform k u
  set om := omegaTarget Bν k k l w; have hu0_icc := Ioo_subset_Icc_self hu0
  have hw0_icc : w 0 t ∈ Icc (-Bν) Bν := by
    simpa [w, backsteppingTransform_exact_zero] using hu0_icc
  obtain ⟨hw_t, hwx_t⟩ := exact_slices_x hβ.1.1 hsol ht.le hu0_icc
  have hom_t : ContinuousOn (fun x ↦ om x t) (Icc (0 : ℝ) 1) :=
    slice_x_Icc (omegaTarget_exact_continuousOn_box le_rfl ht.le hBν hβ.1.1 hβ.1.2.2.1
      hβ.1.2.2.2.2.2.1 hsol fun _ hτ ↦ (le_antisymm hτ.2 hτ.1).symm ▸ hu0_icc) ⟨le_rfl, le_rfl⟩
  have homx_t : ContinuousOn (fun x ↦ dx om x t) (Icc (0 : ℝ) 1) :=
    slice_x_Icc (dx_omegaTarget_exact_continuousOn_box le_rfl ht.le hBν hβ.1 hsol
      fun _ hτ ↦ (le_antisymm hτ.2 hτ.1).symm ▸ hu0_icc) ⟨le_rfl, le_rfl⟩
  have hα0 := goAlpha_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  obtain ⟨_, hkν_nn, _, hl_nn, _, hΩ_nn, hΩx1_nn, hΓ_ge, hΓ1_ge⟩ :=
    goBars_nonneg (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hk_nu_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) : |dnu Bν k ξ (w 0 t)| ≤ goKBarNu Bβ Bβν Bβx Bβxν := by
    have hbd := backsteppingKernel_dnu_abs_le hBν hβ.1.1 hβ.1.2.2.1 hβ.1.2.2.2.2.2.1
      (fun r hr η hη ↦ (hβ.2 r hr η hη).1) (fun r hr η hη ↦ (hβ.2 r hr η hη).2.1) hξ hw0_icc
    have hm0 : 0 ≤ max Bβ Bβν := h0.trans (le_max_left _ _)
    have h1 : max Bβ Bβν * ξ ≤ goAlpha Bβ Bβν Bβx Bβxν :=
      (mul_le_of_le_one_right hm0 hξ.2).trans (le_max_left _ _)
    have h2 : max Bβ Bβν ≤ goAlpha Bβ Bβν Bβx Bβxν := le_max_left _ _
    have h3 : 0 ≤ 1 + max Bβ Bβν * ξ := add_nonneg zero_le_one (mul_nonneg hm0 hξ.1)
    refine hbd.trans ?_; dsimp [goKBarNu]; gcongr
  have hk_xnu_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) :
      |dxnu Bν k ξ (w 0 t)| ≤ goKBarXNu Bβ Bβν Bβx Bβxν := by
    have hbd := backsteppingKernel_dxnu_abs_le hBν hβ hξ hw0_icc
    have he := exp_mul_le_exp hα0 hξ
    have hsq : goAlpha Bβ Bβν Bβx Bβxν ^ 2 * ξ ≤ goAlpha Bβ Bβν Bβx Bβxν ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hξ.2
    refine hbd.trans ?_; dsimp [goKBarXNu, goAlpha] at *; gcongr
  have hkerr_c : ContinuousOn (fun ξ ↦ kernelErr k kHat ξ (w 0 t)) (Icc (0 : ℝ) 1) :=
    ((slice_left_continuousOn (backsteppingKernel_continuousOn hβ.1.1) hw0_icc).sub
      (slice_left_continuousOn hkHat hw0_icc)).congr fun _ _ ↦ rfl
  have hdnu_err_eq ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) :
      dnu Bν (kernelErr k kHat) ξ (w 0 t) = dnu Bν k ξ (w 0 t) - dnu Bν kHat ξ (w 0 t) :=
    dnu_sub (backsteppingKernel_hasDerivWithinAt_dnu hBν hβ.1.1 hβ.1.2.2.1
      hβ.1.2.2.2.2.2.1 hξ hw0_icc).differentiableWithinAt
      (hkHat_deriv ξ hξ (w 0 t) hw0_icc).differentiableWithinAt
  have hkerr_nu_c : ContinuousOn (fun ξ ↦ dnu Bν (kernelErr k kHat) ξ (w 0 t)) (Icc (0 : ℝ) 1) :=
    ((slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ.1.1 hβ.1.2.2.1
      hβ.1.2.2.2.2.2.1) hw0_icc).sub (slice_left_continuousOn hkHat_nu hw0_icc)).congr hdnu_err_eq
  have herr0 ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) : |kernelErr k kHat ξ (w 0 t)| ≤ ε := by
    rw [kernelErr_apply]
    linarith [herr ξ hξ (w 0 t) hw0_icc, abs_nonneg (dnu Bν k ξ (w 0 t) - dnu Bν kHat ξ (w 0 t))]
  have herr_nu ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) : |dnu Bν (kernelErr k kHat) ξ (w 0 t)| ≤ ε := by
    rw [hdnu_err_eq ξ hξ]
    linarith [herr ξ hξ (w 0 t) hw0_icc, abs_nonneg (k ξ (w 0 t) - kHat ξ (w 0 t))]
  set W₁ := ∫ y in (0 : ℝ)..1, |w y t|; set Wx₁ := ∫ y in (0 : ℝ)..1, |dx w y t|
  set ΩBar := goOmegaBar Bβ Bβν Bβx Bβxν; set Ωx1 := goOmegaBarX1 Bβ Bβν Bβx Bβxν
  set kBarν := goKBarNu Bβ Bβν Bβx Bβxν; set ΓBar := goGammaBar Bβ
  set ΓBar1 := goGammaBar1 Bβ Bβν Bβx Bβxν
  have hW_l2 : W₁ ^ 2 ≤ l2Sq (fun y ↦ w y t) := by
    simpa [W₁, l2Sq_apply] using cauchy_schwarz_exp_Icc 0 hw_t
  have hWx_l2 : Wx₁ ^ 2 ≤ l2Sq (fun y ↦ dx w y t) := by
    simpa [Wx₁, l2Sq_apply] using cauchy_schwarz_exp_Icc 0 hwx_t
  have hom_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |om x t| ≤ ΩBar * W₁ :=
    omegaTarget_exact_abs_le hBν hβ.1.1 hβ.1.2.2.1 hβ.1.2.2.2.2.2.1 hx hw0_icc hw_t hk_nu_bd
      fun _ hξ ↦ (lemma_l_bound hBν hβ hξ hw0_icc).1
  have homx_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |dx om x t| ≤ Ωx1 * W₁ + kBarν * |w x t| :=
    dx_omegaTarget_exact_abs_le hBν hβ.1 hx hw0_icc hw_t hk_nu_bd hk_xnu_bd
      fun _ hξ ↦ (lemma_l_bound hBν hβ hξ hw0_icc).1
  have hgam_bd : |w 1 t| ≤ ε * ΓBar * W₁ := by
    rw [show w 1 t = gammaBoundary k kHat l w t from
      backsteppingTransform_exact_one hβ.1.1 hkHat hsol ht.le hu0_icc]
    exact gammaBoundary_abs_le hkerr_c (slice_left_continuousOn
      (exactInverseKernel_continuousOn hβ.1.1) hw0_icc) hw_t herr0
      fun _ hξ ↦ (lemma_l_bound hBν hβ hξ hw0_icc).1
  have hgamdot_bd : |gammaDot Bν k kHat l w t| ≤ ε * ΓBar1 * |dx w 0 t| * W₁ + ε * ΓBar * Wx₁ :=
    gammaBoundary_dt_abs_le hkerr_c hkerr_nu_c
      (slice_left_continuousOn (exactInverseKernel_continuousOn hβ.1.1) hw0_icc)
      (slice_left_continuousOn (exactInverseKernel_dnu_continuousOn hBν hβ.1.1 hβ.1.2.2.1
        hβ.1.2.2.2.2.2.1) hw0_icc) hw_t hwx_t hom_t herr0 herr_nu
      (fun _ hξ ↦ (lemma_l_bound hBν hβ hξ hw0_icc).1)
      (fun _ hξ ↦ (lemma_l_bound hBν hβ hξ hw0_icc).2) hom_bd
  obtain ⟨hv1_nn, hv2_nn, hv3_nn, hv_nn⟩ := lyapVPbc_parts_nonneg hc.le w t
  have hc_l2w := c_mul_l2Sq_le_two_lyapVPbc1 hc.le w t hw_t
  have hc_l2wx : c * l2Sq (fun x ↦ dx w x t) ≤ 2 * lyapVPbc2 c w t := by
    simpa [lyapVPbc2_apply, lyapVPbc1_apply] using c_mul_l2Sq_le_two_lyapVPbc1 hc.le (dx w) t hwx_t
  have hl2w_le_2V : l2Sq (fun y ↦ w y t) ≤ 2 * lyapVPbc c w t := by
    have h1 := le_mul_of_one_le_left (l2Sq_nonneg (fun y ↦ w y t)) hc1
    rw [lyapVPbc_apply]; linarith only [h1, hc_l2w, hv2_nn, hv3_nn]
  have hw1_sq : (c * Real.exp c / 2) * w 1 t ^ 2 ≤
      Real.exp c * ε ^ 2 * ΓBar ^ 2 * lyapVPbc1 c w t := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hgam_bd 2; rw [sq_abs, mul_pow, mul_pow] at h1
    have hsq := h1.trans (mul_le_mul_of_nonneg_left hW_l2 (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c * Real.exp c / 2),
      mul_le_mul_of_nonneg_left hc_l2w (by positivity : 0 ≤ Real.exp c / 2 * ε ^ 2 * ΓBar ^ 2)]
  have hI12_bd : -c * dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t ≤
      (c / 8) * dx w 0 t ^ 2 + 8 * Real.exp c * ΩBar ^ 2 * lyapVPbc c w t * lyapVPbc1 c w t := by
    have hb := pbc_I12_bound hc (-dx w 0 t) hw_t hom_t hom_bd
    rw [← lyapVPbc1_apply, neg_sq] at hb
    have hW2 : (ΩBar * W₁) ^ 2 ≤ 2 * ΩBar ^ 2 * lyapVPbc c w t := by
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_left (hW_l2.trans hl2w_le_2V) (sq_nonneg ΩBar)]
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ 4 * Real.exp c)) hv1_nn
    linarith only [hb, hterm, (by ring :
      c * -dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t =
      -c * dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t)]
  have hwx1_sq : (c * Real.exp c / 2) * dx w 1 t ^ 2 ≤
      2 * Real.exp c * ε ^ 2 * ΓBar ^ 2 * lyapVPbc2 c w t +
      4 * Real.exp c * ε ^ 2 * ΓBar1 ^ 2 * lyapVPbc1 c w t * dx w 0 t ^ 2 +
      4 * Real.exp c * ΩBar ^ 2 * lyapVPbc1 c w t * dx w 0 t ^ 2 := by
    have hwx1_abs : |dx w 1 t| ≤
        ε * ΓBar * Wx₁ + (ε * ΓBar1 * |dx w 0 t| * W₁ + ΩBar * |dx w 0 t| * W₁) := by
      rw [dx_backsteppingTransform_exact_one hBν hβ.1.1 hβ.1.2.2.1 hβ.1.2.2.2.2.2.1 hkHat hkHat_nu
        hkHat_deriv hsol ht.le hu0]
      have h2 : |dx w 0 t * om 1 t| ≤ ΩBar * |dx w 0 t| * W₁ := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hom_bd 1 ⟨zero_le_one, le_rfl⟩)
          (abs_nonneg _)).trans_eq (by ring)
      linarith [abs_add_le (gammaDot Bν k kHat l w t) (dx w 0 t * om 1 t), hgamdot_bd, h2]
    set A := ε * ΓBar * Wx₁; set B := ε * ΓBar1 * |dx w 0 t| * W₁; set D := ΩBar * |dx w 0 t| * W₁
    have hsq3 : dx w 1 t ^ 2 ≤ 2 * A ^ 2 + 4 * B ^ 2 + 4 * D ^ 2 := by
      have h0sq := pow_le_pow_left₀ (abs_nonneg _) hwx1_abs 2; rw [sq_abs] at h0sq
      nlinarith only [h0sq, sq_nonneg (A - (B + D)), sq_nonneg (B - D)]
    have hA1 : A ^ 2 ≤ ε ^ 2 * ΓBar ^ 2 * l2Sq (fun y ↦ dx w y t) := by
      dsimp only [A]; rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hWx_l2 (by positivity)
    have hB1 : B ^ 2 ≤ ε ^ 2 * ΓBar1 ^ 2 * dx w 0 t ^ 2 * l2Sq (fun y ↦ w y t) := by
      dsimp only [B]; rw [mul_pow, mul_pow, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hW_l2 (by positivity)
    have hD1 : D ^ 2 ≤ ΩBar ^ 2 * dx w 0 t ^ 2 * l2Sq (fun y ↦ w y t) := by
      dsimp only [D]; rw [mul_pow, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hW_l2 (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hsq3 (by positivity : 0 ≤ c * Real.exp c / 2),
      mul_le_mul_of_nonneg_left hA1 (by positivity : 0 ≤ c * Real.exp c),
      mul_le_mul_of_nonneg_left hc_l2wx (by positivity : 0 ≤ Real.exp c * ε ^ 2 * ΓBar ^ 2),
      mul_le_mul_of_nonneg_left hB1 (by positivity : 0 ≤ 2 * c * Real.exp c),
      mul_le_mul_of_nonneg_left hc_l2w
        (by positivity : 0 ≤ 2 * Real.exp c * ε ^ 2 * ΓBar1 ^ 2 * dx w 0 t ^ 2),
      mul_le_mul_of_nonneg_left hD1 (by positivity : 0 ≤ 2 * c * Real.exp c),
      mul_le_mul_of_nonneg_left hc_l2w
        (by positivity : 0 ≤ 2 * Real.exp c * ΩBar ^ 2 * dx w 0 t ^ 2)]
  have hI22_bd : -c * dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t * dx om x t ≤
      (c / 4) * dx w 0 t ^ 2 + 8 * Real.exp c * (kBarν ^ 2 + Ωx1 ^ 2) * lyapVPbc c w t *
        lyapVPbc2 c w t := by
    have hb := pbc_I22_bound hc hw_t hwx_t homx_t homx_bd (-dx w 0 t)
    rw [← lyapVPbc2_apply, neg_sq] at hb
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl2w_le_2V (by positivity :
        0 ≤ 4 * Real.exp c * (kBarν ^ 2 + Ωx1 ^ 2))) hv2_nn
    linarith only [hb, hterm, (by ring :
      c * -dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t * dx om x t =
      -c * dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t * dx om x t)]
  have hV3_bd : (1 / 4 : ℝ) * w 0 t * dx w 0 t ≤
      (c / 4) * w 0 t ^ 2 + (c / 16) * dx w 0 t ^ 2 := by
    have h1 : (1 / 4 : ℝ) * w 0 t * dx w 0 t ≤
        (1 / 4 : ℝ) * w 0 t ^ 2 + (1 / 16 : ℝ) * dx w 0 t ^ 2 := by
      nlinarith only [sq_nonneg (w 0 t / 2 - dx w 0 t / 4)]
    nlinarith only [h1, hc1, sq_nonneg (w 0 t), sq_nonneg (dx w 0 t)]
  have hV_le_R1 : lyapVPbc c w t ≤ goR1 c Bβ Bβν Bβx Bβxν := hV.trans (min_le_left _ _)
  have hV1_le_V : lyapVPbc1 c w t ≤ lyapVPbc c w t := by
    rw [lyapVPbc_apply]; linarith only [hv2_nn, hv3_nn]
  have hε_G1 : ε ^ 2 * ΓBar1 ^ 2 ≤ 1 := by
    have h2 : ε * ΓBar1 ≤ 1 := (le_div_iff₀ (by linarith : 0 < ΓBar1)).mp
      (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hε_pos.le (by linarith)) h2 2
  have hε_G : Real.exp c * ε ^ 2 * ΓBar ^ 2 ≤ 1 / 16 := by
    have h2 : ε * (4 * ΓBar) ≤ Real.exp (-c / 2) :=
      (le_div_iff₀ (by positivity : 0 < 4 * ΓBar)).mp (hε_le.trans (min_le_right _ _))
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos c).le
    rw [← Real.exp_add, show c + (2 : ℕ) * (-c / 2) = 0 by push_cast; ring, Real.exp_zero] at h4
    linarith only [h4]
  have hR1_eq : Real.exp c * (ΩBar ^ 2 + 1) * goR1 c Bβ Bβν Bβx Bβxν = c / 128 := by
    dsimp only [goR1, ΩBar]; rw [Real.exp_neg]; field_simp
  have hR2_eq : Real.exp c * (kBarν ^ 2 + Ωx1 ^ 2 + 1) *
      (c * Real.exp (-c) / (32 * (kBarν ^ 2 + Ωx1 ^ 2 + 1))) = c / 32 := by
    rw [Real.exp_neg]; field_simp
  have hwx0_le : (-(c / 16) + 4 * Real.exp c * ε ^ 2 * ΓBar1 ^ 2 * lyapVPbc1 c w t +
      4 * Real.exp c * ΩBar ^ 2 * lyapVPbc1 c w t) * dx w 0 t ^ 2 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul
      (by linarith only [hε_G1] : ε ^ 2 * ΓBar1 ^ 2 + ΩBar ^ 2 ≤ ΩBar ^ 2 + 1)
      (hV1_le_V.trans hV_le_R1) hv1_nn (by positivity)) (by positivity : 0 ≤ 4 * Real.exp c)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1, hR1_eq, hc]) (sq_nonneg _)
  have hv1_le : (Real.exp c * ε ^ 2 * ΓBar ^ 2 + 8 * Real.exp c * ΩBar ^ 2 * lyapVPbc c w t - c) *
      lyapVPbc1 c w t ≤ -(c / 2) * lyapVPbc1 c w t := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : ΩBar ^ 2 ≤ ΩBar ^ 2 + 1)
      hV_le_R1 hv_nn (by positivity)) (by positivity : 0 ≤ 8 * Real.exp c)
    exact mul_le_mul_of_nonneg_right (by linarith only [hε_G, h1, hR1_eq, hc1]) hv1_nn
  have hv2_le : (2 * Real.exp c * ε ^ 2 * ΓBar ^ 2 +
      8 * Real.exp c * (kBarν ^ 2 + Ωx1 ^ 2) * lyapVPbc c w t - c) * lyapVPbc2 c w t ≤
      -(c / 2) * lyapVPbc2 c w t := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul
      (by linarith : kBarν ^ 2 + Ωx1 ^ 2 ≤ kBarν ^ 2 + Ωx1 ^ 2 + 1)
      (hV.trans (min_le_right _ _)) hv_nn (by positivity)) (by positivity : 0 ≤ 8 * Real.exp c)
    exact mul_le_mul_of_nonneg_right (by linarith only [hε_G, h1, hR2_eq, hc1]) hv2_nn
  have hv3_le : -(c / 4) * w 0 t ^ 2 ≤ -(c / 2) * lyapVPbc3 w t := by
    rw [lyapVPbc3_apply]; nlinarith only [hc, sq_nonneg (w 0 t)]
  refine ⟨_, lyapVPbc_hasDerivAt hBν hβ.1 hsol ht hu0, ?_⟩
  rw [lyapVPbc_apply]
  linarith only [hw1_sq, hI12_bd, hwx1_sq, hI22_bd, hV3_bd, hwx0_le, hv1_le, hv2_le, hv3_le]

private lemma exists_right_extend_open_pbc {Bν c M' : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hu0 : u 0 t₀ ∈ Ioo (-Bν) Bν)
    (hV0 : lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) t₀ < M') :
    ∃ η > 0, ∀ τ ∈ Icc t₀ (t₀ + η),
      u 0 τ ∈ Ioo (-Bν) Bν ∧
        lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) τ < M' := by
  have h0c : ContinuousOn (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) :=
    hsol.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp ((h0c t₀ ht₀) (isOpen_Ioo.mem_nhds hu0))
  have hu0_box : ∀ τ ∈ Icc t₀ (t₀ + δ₁ / 2), u 0 τ ∈ Ioo (-Bν) Bν := fun τ hτ ↦ hδ₁
    ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]; linarith [hτ.2]),
      ht₀.trans hτ.1⟩
  have hVc := lyapVPbc_continuousOn_box (c := c) hβ hsol (t₁ := t₀) (t₂ := t₀ + δ₁ / 2)
    (by linarith) ht₀ (fun τ hτ ↦ Ioo_subset_Icc_self (hu0_box τ hτ))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hVc t₀ ⟨le_rfl, by linarith⟩) (isOpen_Iio.mem_nhds hV0))
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos), fun τ hτ ↦ ?_⟩
  have hτ1 : τ ∈ Icc t₀ (t₀ + δ₁ / 2) :=
    ⟨hτ.1, hτ.2.trans (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2)])⟩
  refine ⟨hu0_box τ hτ1, hδ₂ ⟨Metric.mem_ball.mpr ?_, hτ1⟩⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
  linarith [hτ.2, min_le_right (δ₁ / 2) (δ₂ / 2)]

/-- Lemma `\ref{lemma:lyap_loc_estimate_pbc}`: local exponential Lyapunov estimate for the
gain-only perturbed-boundary target system (`c ≥ 1`), with `|u(0, t)| < Bν` strictly for all
`t ≥ 0`. -/
theorem lemma_lyap_loc_estimate_pbc {Bν c Bβ Bβν Bβx Bβxν ε : ℝ} (hBν : 0 < Bν) (hc1 : 1 ≤ c)
    (h0 : 0 ≤ Bβ) (_h0ν : 0 ≤ Bβν) (_h0x : 0 ≤ Bβx) (_h0xν : 0 ≤ Bβxν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (hε_pos : 0 < ε) (hε_le : ε ≤ gainOnlyEpsStar c Bβ Bβν Bβx Bβxν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hV0 : lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) 0 ≤
      gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν) :
    (∀ t ∈ Ici (0 : ℝ),
      lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) t ≤
        lyapVPbc c (backsteppingTransform (backsteppingKernel β) u) 0 * Real.exp (-(c / 2) * t)) ∧
    (∀ t ∈ Ici (0 : ℝ), |u 0 t| < Bν) := by
  have hc : 0 < c := zero_lt_one.trans_le hc1
  set w := backsteppingTransform (backsteppingKernel β) u
  set M' := min (goR2 c Bβ Bβν Bβx Bβxν) (Bν ^ 2 / 8)
  have hM'_pos : 0 < M' := lt_min (goR2_pos hc) (by positivity)
  have hR0_eq : gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν = (1 / 2 : ℝ) * M' := gainOnlyR0.eq_1 ..
  have hV0_lt_M' : lyapVPbc c w 0 < M' := by linarith
  have hu0_oo := u0_mem_Ioo_of_lyapVPbc_lt hBν hc.le (hV0_lt_M'.trans_le (min_le_right _ _))
  have hdecay_on : ∀ T : ℝ, 0 ≤ T → (∀ τ ∈ Icc (0 : ℝ) T, u 0 τ ∈ Icc (-Bν) Bν) →
      (∀ s ∈ Ioo (0 : ℝ) T, u 0 s ∈ Ioo (-Bν) Bν ∧ lyapVPbc c w s ≤ goR2 c Bβ Bβν Bβx Bβxν) →
      lyapVPbc c w T ≤ lyapVPbc c w 0 * Real.exp (-(c / 2) * T) := fun T hT hbox hgood ↦ by
    let φ : ℝ → ℝ := fun τ ↦ Real.exp ((c / 2) * τ) * lyapVPbc c w τ
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (lyapVPbc_continuousOn_box hβ.1.1 hsol hT le_rfl hbox)
    have hφ_pt : ∀ s ∈ interior (Icc (0 : ℝ) T), HasDerivAt φ (deriv φ s) s ∧ deriv φ s ≤ 0 :=
      fun s hs ↦ by
        rw [interior_Icc] at hs
        obtain ⟨V', hd, hbd⟩ := lyapVPbc_deriv_le hBν hc1 h0 hβ hkHat hkHat_nu hkHat_deriv
          hε_pos hε_le herr hsol hs.1 (hgood s hs).1 (hgood s hs).2
        have hde : HasDerivAt (fun τ ↦ Real.exp ((c / 2) * τ))
            ((c / 2) * Real.exp ((c / 2) * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (c / 2)).exp
        have hdφ := (hde.mul hd).congr_deriv (by ring :
          (c / 2 * Real.exp (c / 2 * s)) * lyapVPbc c w s + Real.exp (c / 2 * s) * V' =
            (c / 2 * lyapVPbc c w s + V') * Real.exp ((c / 2) * s))
        exact ⟨hdφ.deriv ▸ hdφ, hdφ.deriv.symm ▸ mul_nonpos_of_nonpos_of_nonneg
          (by linarith) (Real.exp_pos _).le⟩
    have hle := (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
      (fun s hs ↦ (hφ_pt s hs).1.differentiableAt.differentiableWithinAt)
      fun s hs ↦ (hφ_pt s hs).2) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    dsimp [φ] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle
    have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(c / 2) * T)).le
    rwa [mul_assoc, mul_comm (lyapVPbc c w T), ← mul_assoc, ← Real.exp_add,
      show (c / 2) * T + -(c / 2) * T = 0 by ring, Real.exp_zero, one_mul] at hm
  let S : Set ℝ := {s ∈ Ici (0 : ℝ) | u 0 s ∉ Ioo (-Bν) Bν ∨ M' ≤ lyapVPbc c w s}
  have hnot_empty : ¬ S.Nonempty := by
    intro hS_ne; have hBdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩; set tStar := sInf S
    obtain ⟨η, hη_pos, hη⟩ := exists_right_extend_open_pbc hβ.1.1 hsol le_rfl hu0_oo hV0_lt_M'
    have htStar_pos : 0 < tStar := hη_pos.trans_le (le_csInf hS_ne fun s hs ↦ by
      by_contra! hslt; have p := hη s ⟨hs.1, by linarith⟩
      rcases hs.2 with h1 | h2 <;> [exact h1 p.1; exact not_lt_of_ge h2 p.2])
    have hico : ∀ τ ∈ Ico (0 : ℝ) tStar, u 0 τ ∈ Ioo (-Bν) Bν ∧ lyapVPbc c w τ < M' :=
      fun τ hτ ↦ by
        by_contra! hbad; by_cases h1 : u 0 τ ∈ Ioo (-Bν) Bν
        · exact absurd (csInf_le hBdd ⟨hτ.1, Or.inr (hbad h1)⟩) hτ.2.not_ge
        · exact absurd (csInf_le hBdd ⟨hτ.1, Or.inl h1⟩) hτ.2.not_ge
    have hu0_tStar : u 0 tStar ∈ Icc (-Bν) Bν := by
      have h0c : ContinuousOn (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) :=
        hsol.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩
      let seq : ℕ → ℝ := fun n ↦ tStar - tStar / ((n : ℝ) + 2)
      have hseq_mem (n : ℕ) : seq n ∈ Ico (0 : ℝ) tStar := ⟨by
        have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [div_le_div_of_nonneg_left htStar_pos.le (by norm_num) hd],
        by dsimp [seq]; linarith [div_pos htStar_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
      have hseq_lim : Tendsto seq atTop (𝓝 tStar) := by
        simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))).const_mul tStar)
      exact isClosed_Icc.mem_of_tendsto ((h0c tStar htStar_pos.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun n ↦ (hseq_mem n).1)))
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hico _ (hseq_mem n)).1)
    have hV_tStar : lyapVPbc c w tStar ≤ lyapVPbc c w 0 * Real.exp (-(c / 2) * tStar) :=
      hdecay_on tStar htStar_pos.le (fun τ hτ ↦ (eq_or_lt_of_le hτ.2).elim
          (fun h ↦ h ▸ hu0_tStar) fun hlt ↦ Ioo_subset_Icc_self (hico τ ⟨hτ.1, hlt⟩).1)
        fun s hs ↦ ⟨(hico s ⟨hs.1.le, hs.2⟩).1,
          (hico s ⟨hs.1.le, hs.2⟩).2.le.trans (min_le_left _ _)⟩
    have hV_tStar_lt : lyapVPbc c w tStar < M' := by
      have hexp := Real.exp_le_one_iff.mpr (by nlinarith [htStar_pos, hc] : -(c / 2) * tStar ≤ 0)
      linarith [mul_le_of_le_one_right (lyapVPbc_parts_nonneg hc.le w 0).2.2.2 hexp]
    obtain ⟨η', hη'_pos, hη'⟩ := exists_right_extend_open_pbc hβ.1.1 hsol htStar_pos.le
      (u0_mem_Ioo_of_lyapVPbc_lt hBν hc.le (hV_tStar_lt.trans_le (min_le_right _ _))) hV_tStar_lt
    linarith [hη'_pos, le_csInf hS_ne fun s hs ↦ by
      by_contra! hlt
      rcases lt_or_ge s tStar with hslt | hsge
      · rcases hs.2 with h1 | h2 <;> [exact h1 (hico s ⟨hs.1, hslt⟩).1;
          exact not_lt_of_ge h2 (hico s ⟨hs.1, hslt⟩).2]
      · rcases hs.2 with h1 | h2 <;> [exact h1 (hη' s ⟨hsge, hlt.le⟩).1;
          exact not_lt_of_ge h2 (hη' s ⟨hsge, hlt.le⟩).2]]
  have hall_good : ∀ t ∈ Ici (0 : ℝ), u 0 t ∈ Ioo (-Bν) Bν ∧ lyapVPbc c w t < M' := fun t ht ↦ by
    by_contra! hbad; by_cases h1 : u 0 t ∈ Ioo (-Bν) Bν
    · exact hnot_empty ⟨t, ht, Or.inr (hbad h1)⟩
    · exact hnot_empty ⟨t, ht, Or.inl h1⟩
  refine ⟨fun t ht ↦ hdecay_on t ht (fun τ hτ ↦ Ioo_subset_Icc_self (hall_good τ hτ.1).1)
    fun s hs ↦ ⟨(hall_good s hs.1.le).1, (hall_good s hs.1.le).2.le.trans (min_le_left _ _)⟩,
    fun t ht ↦ abs_lt.mpr (hall_good t ht).1⟩

end TargetLyapunovPbc

end Papers.arxiv_2401_02511
